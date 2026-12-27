import R009Geometry9
namespace Hex.Bands
open Tree
def onRow (y : Int) (p : V) := p.2 == y
def high (p : V) := onRow 0 p || onRow 1 p
def low (p : V) := decide (7 ≤ p.2)
def line (s y : Int) (n : Nat) : List V :=
  (List.range n).map (fun (i : Nat) => (s+i,y))

theorem inside {x : V} {s y : Int} {n : Nat}
    (e : x.2=y) (l : s ≤ x.1) (u : x.1 < s+n) : x ∈ line s y n :=
  List.mem_map.mpr ⟨(x.1-s).toNat,List.mem_range.mpr (by omega),
      Prod.ext (by simp;omega) (by simp [e])⟩

theorem count2 {L K : List V} {p q : V → Bool}
    (nd : L.Nodup) (dis : ∀ x ∈ L, p x → q x → False)
    (sub : ∀ x ∈ L, p x ∨ q x → x ∈ K) :
    L.countP p + L.countP q ≤ K.length := by
  have h : L.countP p + L.countP q = L.countP (fun x => p x || q x) := by
    clear nd sub
    induction L with
    | nil => simp
    | cons x L ih =>
      have z := ih (fun a ha => dis a (by simp [ha]))
      have w := dis x (by simp)
      cases hp : p x <;> cases hq : q x <;>
        simp [hp,hq] at w ⊢ <;> omega
  rw [h,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro x hx
  obtain ⟨e,f⟩ := List.mem_filter.mp hx
  exact sub x e (Bool.or_eq_true_iff.mp f)

structure Cap (L : List V) (n k : Nat) : Prop where
  top : L.countP (onRow 0) + L.countP low ≤ n
  both : L.countP high + L.countP low ≤ 2*n-1
  far : L.countP (onRow 8) = 0
  bottom : L.countP low ≤ k

theorem boxes {L : List V} {s : Int} {n : Nat} {z w : V}
    (nd : L.Nodup) (nz : 2 ≤ n)
    (h : ∀ x ∈ L, x ≠ z → x ≠ w →
      x.2 < 7 ∧ (x.2=0 → s+1 ≤ x.1 ∧ x.1 < s+1+(n-2:Nat)) ∧
      (x.2=1 → s ≤ x.1 ∧ x.1 < s+(n-1:Nat))) :
    L.countP (onRow 0) + L.countP low ≤ n ∧
    L.countP high + L.countP low ≤ 2*n-1 := by
  have a : L.countP (onRow 0) + L.countP low ≤
      (z::w::line (s+1) 0 (n-2)).length := by
    apply count2 nd
    · simp [onRow,low]; intros; omega
    intro x hx e
    simp only [List.mem_cons]
    by_cases u : x=z
    · exact .inl u
    by_cases v : x=w
    · exact .inr (.inl v)
    obtain ⟨b,c,_⟩ := h x hx u v
    simp [onRow,low] at e
    have y : x.2=0 := by omega
    exact .inr (.inr (inside y (c y).1 (c y).2))
  have b : L.countP high + L.countP low ≤
      (z::w::(line (s+1) 0 (n-2) ++ line s 1 (n-1))).length := by
    apply count2 nd
    · simp [high,onRow,low]; intros; omega
    intro x hx e
    simp only [List.mem_cons,List.mem_append]
    by_cases u : x=z
    · exact .inl u
    by_cases v : x=w
    · exact .inr (.inl v)
    obtain ⟨f,c,d⟩ := h x hx u v
    simp [high,onRow,low] at e
    have y : x.2=0 ∨ x.2=1 := by omega
    exact .inr (.inr (y.imp (fun j => inside j (c j).1 (c j).2)
      (fun j => inside j (d j).1 (d j).2)))
  simp [line] at a b
  omega

theorem lowerRow {p : V} {L : List V} (nd : L.Nodup) (a : Reach p L)
    (r : p.2 ≤ 3) : L.countP (onRow 8) = 0 ∧
    L.countP low ≤ (if p.2=3 then 1 else 0) := by
  obtain ⟨g,z,d⟩ := a
  constructor
  · apply List.countP_eq_zero.mpr
    intro x hx
    have := (g x hx).2.1
    simp [onRow]; omega
  split
  · rw [List.countP_eq_length_filter]
    change _ ≤ [z].length
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro x e
    obtain ⟨hx,w⟩ := List.mem_filter.mp e
    simp [low] at w
    exact List.mem_singleton.mpr (tip d hx (by unfold near; omega))
  · apply Nat.le_of_eq
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (g x hx).2.1
    simp [low]; omega

def Shape (p q : V) (s : Int) (n k : Nat) :=
  (p=(s+2,2) ∧ q=(s+3,2) ∧ n=8 ∧ k=0) ∨
  (p=(s+2,2) ∧ (q=(s+2,3) ∨ q=(s+1,3)) ∧ n=7 ∧ k=1) ∨
  (p=(s+1,3) ∧ q=(s+2,3) ∧ n=7 ∧ k=2)

theorem bounds {p q : V} {s : Int} {n k : Nat} {L R : List V}
    (g : Shape p q s n k) (nd : (L++R).Nodup) (a : Reach p L) (b : Reach q R) :
    Cap (L++R) n k := by
  have rows : p.2 ≤ 3 ∧ q.2 ≤ 3 ∧ 2 ≤ n ∧
      (if p.2=3 then 1 else 0) + (if q.2=3 then 1 else 0) = k := by
    rcases g with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl|rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> simp <;> omega
  obtain ⟨e,u⟩ := lowerRow (List.nodup_append.mp nd).1 a rows.1
  obtain ⟨f,v⟩ := lowerRow (List.nodup_append.mp nd).2.1 b rows.2.1
  obtain ⟨_,z,d⟩ := a
  obtain ⟨_,w,h⟩ := b
  have geom (x : V) (hx : x ∈ L++R) (hz : x ≠ z) (hw : x ≠ w) :
      x.2 < 7 ∧ (x.2=0 → s+1 ≤ x.1 ∧ x.1 < s+1+(n-2:Nat)) ∧
      (x.2=1 → s ≤ x.1 ∧ x.1 < s+(n-1:Nat)) := by
    have r : near p x 3 ∨ near q x 3 :=
      (List.mem_append.mp hx).imp (fun l => d _ l hz) (fun m => h _ m hw)
    clear rows u v
    unfold near at r
    rcases g with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl|rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega
  obtain ⟨x,y⟩ := boxes nd rows.2.2.1 geom
  exact ⟨x,y,by rw [List.countP_append,e,f],
    by rw [List.countP_append,← rows.2.2.2]; exact Nat.add_le_add u v⟩
#print axioms bounds
end Hex.Bands
