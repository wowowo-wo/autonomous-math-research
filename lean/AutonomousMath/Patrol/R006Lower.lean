import R006Post
namespace Four
def Safe (k : Nat) (c : Nat → V) (t : Nat) (x : V) : Nat → Prop
  | 0 => valid k x ∧ k < d (c t) x
  | r+1 => valid k x ∧ k < d (c t) x ∧ k < d (c (t+1)) x ∧
    ∃ y, step x y ∧ Safe k c (t+1) y r

theorem mono {k : Nat} {c : Nat → V} {n m : Nat} (h : m ≤ n) (t : Nat) (x : V)
    (s : Safe k c t x n) : Safe k c t x m := by
  induction m generalizing n t x with
  | zero =>
    cases n with
    | zero => exact s
    | succ n => exact ⟨s.1,s.2.1⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,d,y,e,f⟩ := s
      exact ⟨a,b,d,y,e,ih (by omega : m ≤ n) _ _ f⟩

theorem compact {k : Nat} (P : V → Nat → Prop)
    (dec : ∀ x m n, m ≤ n → P x n → P x m)
    (bound : ∀ x, P x 0 → valid k x)
    (h : ∀ n, ∃ x, P x n) : ∃ x, ∀ n, P x n := by
  classical
  apply Classical.byContradiction
  intro bad
  have fail : ∀ x, ∃ n, ¬ P x n := fun x => Classical.byContradiction fun hn =>
    bad ⟨x, fun n => Classical.byContradiction fun hx => hn ⟨n,hx⟩⟩
  have aux : ∀ l : List V, ∃ n, ∀ x ∈ l, ¬ P x n := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨m,hm⟩ := fail x
      obtain ⟨n,hn⟩ := ih
      refine ⟨m+n, ?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with eq | mem
      · subst y; exact hm (dec x m _ (by omega) py)
      · exact hn y mem (dec y n _ (by omega) py)
  obtain ⟨n,hn⟩ := aux ((List.finRange 4).flatMap fun i => (List.range (2*k+2)).map fun j => (i,j))
  obtain ⟨x,hx⟩ := h n
  apply hn x _ hx
  have b := bound x (dec x 0 _ (by omega) hx)
  refine List.mem_flatMap.mpr ⟨x.1,by simp,List.mem_map.mpr ⟨x.2,List.mem_range.mpr ?_,rfl⟩⟩
  unfold valid at b
  omega

theorem infinite {k : Nat} {c : Nat → V} (finite : ∀ n, ∃ x, Safe k c 0 x n) :
    ∃ f, Legal k f ∧ Avoid k c f := by
  classical
  have start : ∃ x, ∀ n, Safe k c 0 x n :=
    compact _ (fun x _ _ h => mono h _ x) (fun _ h => h.1) finite
  let State := fun t => {x : V // ∀ n, Safe k c t x n}
  have go (t : Nat) (x : State t) : ∃ y : State (t+1), step x.val y.val := by
    have all : ∀ n, ∃ y, step x.val y ∧ Safe k c (t+1) y n :=
      fun n => (x.property (n+1)).2.2.2
    obtain ⟨y,hy⟩ := compact (k:=k) (fun y n => step x.val y ∧ Safe k c (t+1) y n)
      (fun _ _ _ h s => ⟨s.1,mono h _ _ s.2⟩) (fun _ h => h.2.1) all
    exact ⟨⟨y,fun n => (hy n).2⟩,(hy 0).1⟩
  let walk : ∀ t, State t := Nat.rec (motive := State)
    ⟨start.choose,start.choose_spec⟩ (fun t x => (go t x).choose)
  exact ⟨fun t => (walk t).val, fun t => ⟨((walk t).property 0).1,(go t (walk t)).choose_spec⟩,
    fun t => ⟨((walk t).property 1).2.1, ((walk t).property 1).2.2.1⟩⟩



theorem initial (r : Nat) (p : V) : Good r p (Low r p) := by
  obtain ⟨k,h⟩ := p
  simp only [Good]
  split
  next hz =>
    subst h
    exact ⟨k,fun _ _ => ⟨r+1,core_far (by omega) (by omega),by omega,by omega,by omega,by omega⟩⟩
  split
  · right
    exact fun j ne => ⟨(j,r+1),far ne (by omega) (by omega) (by omega) (by omega),
      Or.inl ⟨rfl,by simp,by simp,by dsimp;omega⟩⟩
  exact fun j ne => ⟨(j,r+1),far ne (by omega) (by omega) (by omega) (by omega),
      Or.inl (Or.inl ⟨rfl,by simp,by simp,by dsimp;omega⟩)⟩

theorem inhabit {r p s} (h : Good r p s) : ∃ x, s x := by
  unfold Good at h
  split at h
  · obtain ⟨m,h⟩ := h
    obtain ⟨j,hj⟩ := other m
    obtain ⟨z,a,_⟩ := h _ hj
    exact ⟨_,a⟩
  obtain ⟨i,hi⟩ := other p.1
  split at h
  · rcases h with ⟨m,a,b⟩|z
    · by_cases e : p.1=m
      · subst m;exact ⟨_,(b i hi hi).1⟩
      obtain ⟨_,w,_⟩ := a e;exact ⟨_,w⟩
    obtain ⟨_,w,_⟩ := z i hi;exact ⟨_,w⟩
  obtain ⟨_,w,_⟩ := h i hi;exact ⟨_,w⟩

theorem lower {r : Nat} (hr : 0 < r) {c} (leg : Legal r c) :
    ∃ f, Legal r f ∧ Avoid r c f := by
  have aux : ∀ n t, Good r (c t) (fun x => Safe r c t x n) := by
    intro n
    induction n with
    | zero => intro t; exact initial _ _
    | succ n ih =>
      intro t
      apply goodStep hr (rev (leg t).2) (ih (t+1))
      intro x hx y e a b
      exact ⟨b.1,b.2,a.2,x,e,hx⟩
  exact infinite (fun n => inhabit (aux n 0))

end Four
