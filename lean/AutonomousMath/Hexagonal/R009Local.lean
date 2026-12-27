import R009Ranges
namespace Hex
open Tree

def near (p z : V) (d : Nat) : Prop :=
  (z.1 - p.1).natAbs ≤ d ∧ (z.2 - p.2).natAbs ≤ d ∧
    (z.1+z.2 - (p.1+p.2)).natAbs ≤ d

theorem beside {p q x : V} {d : Nat} (e : Adj p q) (b : near q x d) :
    near p x (d+1) := by
  have a : near p q 1 := by
    simp [Adj,dirs,sub] at e
    unfold near;omega
  unfold near at *
  omega
theorem mass_pos (t : Tree) : 0 < t.mass := by
  rw [total];omega
theorem merge_mass (a b : Tree) : (merge a b).mass = b.mass + a.mass := by
  simp [mass,cells]

theorem bounded {t : Tree} (h : t.legal) {d : Nat} (m : t.mass < 2^(d+1)) :
    ∀ x ∈ t.cells, near t.root x d := by
  induction t generalizing d with
  | seed =>
    simp [cells,root,near]
  | merge a b ia ib =>
    have small := h.2.2.2
    have u := mass_pos b
    rw [merge_mass] at m
    intro x e
    rcases List.mem_append.mp e with E|E
    · cases d with
      | zero => omega
      | succ d =>
        rw [Nat.pow_succ _ (d+1)] at m
        exact beside h.2.2.1 (ib h.2.1 (d:=d) (by omega) _ E)
    exact ia h.1 (by omega) _ E

theorem one_tip {t : Tree} (h : t.legal) {d : Nat} (m : t.mass ≤ 2^(d+1)) :
    ∃ z ∈ t.cells, ∀ x ∈ t.cells, x ≠ z → near t.root x d := by
  induction t generalizing d with
  | seed p => exact ⟨p,by simp [cells],by simp [cells]⟩
  | merge a b _ ib =>
    have small := h.2.2.2
    have u := mass_pos b
    rw [merge_mass] at m
    have f : ∃ z ∈ b.cells, ∀ x ∈ b.cells, x ≠ z → near a.root x d := by
      cases d with
      | zero =>
        refine ⟨b.root,root_mem _,?_⟩
        intro x hx ne
        have d1 : b.mass < 2^(0+1) := by omega
        obtain ⟨i,j,_⟩ := bounded h.2.1 d1 x hx
        exact False.elim (ne (Prod.ext (by omega) (by omega)))
      | succ d =>
        rw [Nat.pow_succ _ (d+1)] at m
        obtain ⟨z,hz,p⟩ := ib h.2.1 (d:=d) (by omega)
        exact ⟨_,hz,fun x hx ne => beside h.2.2.1 (p x hx ne)⟩
    obtain ⟨z,hz,p⟩ := f
    refine ⟨z,List.mem_append_left _ hz,?_⟩
    intro x hx ne
    rcases List.mem_append.mp hx with ex|ex
    · exact p x ex ne
    exact bounded h.1 (by omega) _ ex

theorem half_limits {a : Tree} (h : a.Built) (m : 15 ≤ a.mass) (n : a.mass ≤ 16)
    (d : a.degree = 4) :
    (∀ x ∈ a.cells, near a.root x 4) ∧
    (∃ z ∈ a.cells, ∀ x ∈ a.cells, x ≠ z → near a.root x 3) ∧
    11 ≤ a.halo.length ∧ a.halo.Sublist a.cells ∧
    ∀ x ∈ a.halo, near a.root x 2 := by
  refine ⟨bounded h.1 (by omega), one_tip h.1 n,halo_size h m d,halo_sub a,?_⟩
  have aux {t : Tree} (ht : t.legal) {x} (e : x ∈ t.star) : near t.root x 1 := by
    rcases List.mem_append.mp e with f|f
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp f
      exact beside (child ht hb).2 (by simp [near] : near b.root b.root 0)
    rw [List.mem_singleton.mp f];simp [near]
  intro x hx
  rcases List.mem_append.mp hx with z|z
  · obtain ⟨b,hb,v⟩ := List.mem_flatMap.mp z
    obtain ⟨g,a⟩ := child h.1 hb
    exact beside a (aux g v)
  rw [List.mem_singleton.mp z];simp [near]

theorem slab5 {w : Nat} {t : Tree} (h : t.Built) (big : 31 ≤ t.mass)
    (fit : ∀ x ∈ t.cells, Fits w 5 x) :
    ∃ j : Int, (∀ z ∈ t.cells, j+1 ≤ z.1 ∧ z.1 ≤ j+10) ∧
      (∃ a b, t = merge a b ∧ a.root.2=2 ∧ b.root.2=2 ∧
       ((a.root.1=j+5 ∧ b.root.1=j+6) ∨ (a.root.1=j+6 ∧ b.root.1=j+5))) := by
  obtain ⟨a,b,rfl,ha,hb,e,sa,sb,ub,da,db,i,j⟩ := centers h big fit
  have x := (half_limits ha (by omega) (by omega) da).1
  have y := (half_limits hb sb ub db).1
  unfold Interior at i j
  simp [Adj,dirs,sub] at e
  refine ⟨min a.root.1 b.root.1 - 5,?_,a,b,rfl,by omega,by omega,by omega⟩
  intro z hz
  rcases List.mem_append.mp hz with f|f
  · have := (y _ f).1;omega
  have := (x _ f).1;omega

#print axioms Hex.slab5
end Hex
