import R006Read
namespace Rect

theorem delta_small (n : Nat) (p : V) : dist p (mv p (delta n)) ≤ 1 := by
  unfold delta dist mv
  split <;> dsimp <;> omega

theorem exists_delta {p q : V} (h : dist p q = 1) :
    ∃ d ∈ moves, mv p (delta d) = q := by
  unfold dist at h
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false]
  have e : q.1 = p.1 - 1 ∨ q.1 = p.1 + 1 ∨ q.2 = p.2 - 1 ∨ q.2 = p.2 + 1 := by omega
  rcases e with a|a|a|a
  · exact ⟨1,by simp,Prod.ext (by simp [delta,mv];omega) (by simp [delta,mv];omega)⟩
  · exact ⟨2,by simp,Prod.ext (by simp [delta,mv];omega) (by simp [delta,mv];omega)⟩
  · exact ⟨3,by simp,Prod.ext (by simp [delta,mv];omega) (by simp [delta,mv];omega)⟩
  · exact ⟨4,by simp,Prod.ext (by simp [delta,mv];omega) (by simp [delta,mv];omega)⟩

theorem pairs_forall {α β : Type} {f : α → β → Bool} {a : List α} {b : List β}
    (h : pairs f a b = true) (x : α) (hx : x ∈ a) : ∃ y, f x y = true := by
  induction a generalizing b with
  | nil => simp at hx
  | cons z zs ih =>
    cases b with
    | nil => simp [pairs] at h
    | cons w ws =>
      simp only [pairs,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with e|e
      · exact ⟨w,e.symm ▸ h.1⟩
      · exact ih h.2 e

def fromBoxes (a : Array Box) (t : U) : Group := fun x => ∃ b ∈ a, b.has t x
def Row.group (l : Row) (t : U) : Group := fun x => ∃ s ∈ l, s.box.has t x

theorem part_sound {z : Part} {a : Array Box} {q : Pt} {k : F} {s : Seg}
    {t : U} {n : Nat} (e : k.ev t = n) (hc : z.check a q k s = true) :
    Reach n (q.ev t) (fromBoxes a t) (s.box.has t) := by
  unfold Part.check at hc
  dsimp only at hc
  split at hc
  · contradiction
  next orig eq =>
    obtain ⟨a1,a2⟩ := unand hc
    intro y hy
    have u := shifted (delta z.dir) hy
    exact ⟨_,⟨orig,Array.mem_of_getElem? eq,sub_of a1 u⟩,delta_small _ _,safe_of e a2 u⟩

theorem cut_has (s : Seg) (c : F) {t : U} {p : V} (h : s.box.has t p) :
    ({s with h := c} : Seg).box.has t p ∨ ({s with l := c.shift 1} : Seg).box.has t p := by
  unfold Seg.box at *
  cases eq : s.hor <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true,Box.has,Pt.ev,ev_shift] at * <;> omega

theorem pieces_sound {a : Array Box} {q : Pt} {k : F} {s : Seg} {l : List Part}
    {t : U} {n : Nat} (e : k.ev t = n) (hc : pieces a q k s l = true) :
    Reach n (q.ev t) (fromBoxes a t) (s.box.has t) := by
  induction l generalizing s with
  | nil => simp [pieces] at hc
  | cons z zs ih =>
    simp only [pieces] at hc
    split at hc
    · exact part_sound e hc
    next c _ =>
      obtain ⟨p,r⟩ := unand hc
      intro y hy
      rcases cut_has s c hy with h|h
      · exact part_sound e p y h
      · exact ih r y h

def turnV (n : Nat) (flip swap : Bool) (p : V) : V :=
  let y := if flip then 2*(n:Int)-1-p.2 else p.2
  if swap then (y,p.1) else (p.1,y)

def orientation (n : Nat) (flip swap : Bool) : Iso n where
  toV := turnV n flip swap
  onto := by
    intro p
    refine ⟨turnV n flip false (turnV n false swap p),?_⟩
    cases flip <;> cases swap <;> simp [turnV] <;> apply Prod.ext <;> dsimp <;> omega
  legal := by
    intro x
    cases flip <;> cases swap <;> simp only [turnV,Board,inside,Bool.false_eq_true,ite_true,ite_false] <;> omega
  metric := by
    intro x y
    cases flip <;> cases swap <;> simp only [turnV,dist,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem ev_turn {t : U} {k : F} {n : Nat} (e : k.ev t = n) (p : Pt) (r s : Bool) :
    (p.turn k r s).ev t = turnV n r s (p.ev t) := by
  cases r <;> cases s <;> apply Prod.ext <;> simp [Pt.turn,Pt.ev,turnV,e] <;> omega

theorem turn_has {t : U} {k : F} {n : Nat} (e : k.ev t = n) (r w : Bool)
    {s : Seg} {x : V} (h : s.box.has t x) :
    (s.turn k r w).box.has t (turnV n r w x) := by
  cases r <;> cases w <;> cases hor : s.hor <;>
    simp only [Seg.turn,Seg.box,hor,turnV,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
      Box.has,Pt.ev,ev_sub,ev_shift,ev_add] at h ⊢ <;> omega

theorem app_box (s : Seg) (m : Subst) : (s.app m).box = s.box.app m := by
  cases e : s.hor <;> simp [Seg.box,Seg.app,Pt.app,Box.app,e]

theorem link_sound {q : Pt} {k : F} {σ : Subst} {e : Edge} {nf : Family}
    {source : Row} {h : Hint} {t : U} {n : Nat} (ek : k.ev t = n)
    (ok : link q k σ e nf source h = true) :
    ∃ target ∈ nf, Reach n (q.ev t) (source.group (σ.ev t))
      (image (turnV n e.flip e.swap) (target.group (e.subst.ev t))) := by
  unfold link at ok
  split at ok
  · contradiction
  next target eq =>
    refine ⟨target,Array.mem_of_getElem? eq,?_⟩
    rintro _ ⟨x,⟨s,hs,v⟩,rfl⟩
    obtain ⟨parts,hp⟩ := pairs_forall ok s (by simpa using hs)
    have h' : (s.app e.subst).box.has t x := by simpa only [app_box,app_has] using v
    obtain ⟨y,⟨z,hz,w⟩,d,safe⟩ := pieces_sound ek hp _ (turn_has ek _ _ h')
    obtain ⟨b,hb,rfl⟩ := Array.mem_map.mp hz
    exact ⟨y,⟨b,hb,(app_has b.box σ t y).mp w⟩,d,safe⟩
end Rect
