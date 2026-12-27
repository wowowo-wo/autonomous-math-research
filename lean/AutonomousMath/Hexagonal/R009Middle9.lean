import R009Loss9
namespace Hex.Bands
open Tree
def mid (x : V) := !(high x || low x)
def rim (x : V) := onRow 0 x || onRow 8 x

theorem parts (L : List V) :
    L.countP high + L.countP low + L.countP mid = L.length ∧
    L.countP (onRow 0) + L.countP (onRow 8) = L.countP rim := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hl : high x → low x → False := by simp [high,low,onRow]; intros; omega
    have df : onRow 0 x → onRow 8 x → False := by simp [onRow]; intros;omega
    constructor
    · cases a : high x <;> cases b : low x <;> simp [mid,a,b] at hl ⊢ <;> omega
    · cases a : onRow 0 x <;> cases b : onRow 8 x <;> simp [rim,a,b] at df ⊢ <;> omega

theorem mid_bound {t : Tree} (g : t.Built) (m : 15 ≤ t.mass) (u : t.mass ≤ 16)
    (d : t.degree=4) (r : t.root.2=3 ∨ t.root.2=4) :
    t.cells.countP high + t.cells.countP low ≤ (if t.root.2=3 then 8 else 5) := by
  obtain ⟨_,_,size,sub,dist⟩ := half_limits g m u d
  have lower := List.Sublist.countP_le (p:=mid) sub
  have h := (parts t.halo).1
  have k := (parts t.cells).1
  have l : t.halo.countP low = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (dist x hx).2.1
    simp [low];omega
  unfold mass at u
  split
  · have small : t.halo.countP high ≤ 3 := by
      rw [List.countP_eq_length_filter]
      have eq : (line t.root.1 1 3).length = 3 := by simp [line]
      rw [← eq]
      apply List.Nodup.length_le_of_subset ((List.Nodup.sublist sub g.2).filter _)
      intro x hx
      obtain ⟨hx,w⟩ := List.mem_filter.mp hx
      simp [high,onRow] at w
      have f := dist _ hx
      unfold near at f
      apply inside <;> omega
    omega
  · have small : t.halo.countP high = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have := (dist x hx).2.1
      simp [high,onRow];omega
    omega

theorem edge4 {t : Tree} (g : t.Built) (u : t.mass ≤ 16) (r : t.root.2=4) :
    t.cells.countP rim ≤ 1 := by
  obtain ⟨z,_,hz⟩ := one_tip g.1 (d:=3) u
  rw [List.countP_eq_length_filter]
  change _ ≤ [z].length
  apply List.Nodup.length_le_of_subset (g.2.filter _)
  intro x hx
  obtain ⟨hx,w⟩ := List.mem_filter.mp hx
  simp [rim,onRow] at w
  exact List.mem_singleton.mpr (tip hz hx (by unfold near;omega))

theorem central {a b : Tree} (g : (merge a b).Built) (m : 31 ≤ (merge a b).mass)
    (r : a.root.2=4) (s : b.root.2=4) :
    (merge a b).cells.countP high + (merge a b).cells.countP low ≤ 10 ∧
    (merge a b).cells.countP (onRow 0) + (merge a b).cells.countP (onRow 8) ≤ 2 := by
  obtain ⟨i,j,e,p,q,_,ma,mb,n,da,db⟩ := splitLarge g m
  cases e
  have x := mid_bound p (by omega) (by omega) da (.inr r)
  have y := mid_bound q mb n db (.inr s)
  have e1 := edge4 p (by omega) r
  have e2 := edge4 q n s
  simp [r,s] at x y
  rw [(parts _).2]
  simp only [cells,List.countP_append]
  omega

theorem diagonal {a b : Tree} (g : (merge a b).Built) (m : 31 ≤ (merge a b).mass)
    (r : a.root.2=3 ∧ b.root.2=4 ∨ a.root.2=4 ∧ b.root.2=3) :
    (merge a b).cells.countP high + (merge a b).cells.countP low ≤ 13 := by
  obtain ⟨i,j,e,p,q,_,ma,mb,n,da,db⟩ := splitLarge g m
  cases e
  have x := mid_bound p (by omega) (by omega) da (by omega)
  have y := mid_bound q mb n db (by omega)
  simp only [cells,List.countP_append]
  split at x <;> split at y <;> omega

#print axioms central
#print axioms diagonal
end Hex.Bands
