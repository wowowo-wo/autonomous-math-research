import HellyGap.PlanarEstimates

/-! # The diameter bound on planar bipartite graphs

We use the integer scale `min D ((1+⌊log₂(D/a)⌋)*a)`. A subdivision of a
triangle gives the lower bound when `D ≥ 1024*a`, already for triples.
A square cycle handles the remaining diameters. Both drawings lie in a
`D` by `D` square grid.
-/

namespace HellyGap.Planar

variable {V : Type} {G : SimpleGraph V} {D a : ℕ}

def diameterScale (D a : ℕ) : ℕ := min D ((1+Nat.log 2 (D/a))*a)

/-- The general logarithmic upper bound in the same units as the examples. -/
theorem upper [Finite V] (hg : G.Connected) (ha : 0 < a)
    (hd : G.diam ≤ D) (he : equalGap G ≤ a) :
    hellyGap G ≤ 448*diameterScale D a := by
  let m := Nat.log 2 (D/a)
  have h₁ : D < 2^(m+1)*a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have h₂ : doublings a G.diam ≤ m+1 := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_succ]
    have := Nat.zero_le (2^m)
    omega
  have h := helly_gap_diameter hg ((equal_gap_le_iff hg).mp he)
  refine h.trans ?_
  rw [diameterScale,min_def D]
  split
  · omega
  apply (min_le_right _ _).trans
  have h₃ := Nat.mul_le_mul (show 84*doublings a G.diam+140 ≤ 224*(1+m) by omega)
    (show a+1 ≤ 2*a by omega)
  rw [Nat.mul_mul_mul_comm] at h₃
  exact h₃

private theorem triangle_side (k : ℕ) : 2 * top k + 1 ≤ 2^(k+3) := by
  have := Nat.pow_pos (n := k) (show 0 < 2 by decide)
  unfold top edgeLevel
  rw [pow_add]
  change _ ≤ 2^k*8
  omega

/-- Uniformly subdivide a triangle at the dyadic level three below
`⌊log₂(D/a)⌋`. Both the vertex count and the degree bound follow directly
from the square grid drawing. -/
theorem large (ha : 0 < a) (h : 1024*a ≤ D) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ InGrid G D ∧ G.diam ≤ D ∧ equalGap G ≤ a ∧
      diameterScale D a ≤ 10*tripleGap G := by
  let k := Nat.log 2 (D/a)-3
  let l := max 1 ((a+1)/3)
  have hl : 0 < l := by unfold l; omega
  have ha₁ : l ≤ a := by unfold l; omega
  have ha₂ : a ≤ 4*l := by unfold l; omega
  have eq : 2*l + 2*(l/2) - 1 ≤ a := by unfold l; omega
  have hd : 2^10 ≤ D/a := (Nat.le_div_iff_mul_le ha).mpr h
  have hm := Nat.le_log_of_pow_le (by decide : 1 < 2) hd
  have hk : 7 ≤ k := by unfold k; omega
  have hk' : Nat.log 2 (D/a) = k+3 := by unfold k; omega
  have bound : l*(2*top k+1) ≤ D := by
    have hpow := Nat.pow_log_le_self 2 (show D/a ≠ 0 by omega)
    rw [hk'] at hpow
    rw [mul_comm]
    exact (Nat.mul_le_mul (triangle_side k) ha₁).trans ((Nat.le_div_iff_mul_le ha).mp hpow)
  have c := connected k
  let G := Subdivision.graph (graph k) l
  have cg : G.Connected := Subdivision.connected c hl
  have hdg := subdivide_diam c hl
  rw [graph_diam] at hdg
  refine ⟨_,inferInstance,G,cg,((triangle_grid k).subdivide hl).mono
    ((Nat.mul_le_mul_left l (by omega : top k+1 ≤ 2*top k+1)).trans bound),
    hdg.trans bound,(subdivide_equal c hl (equalRadius_one k)).trans eq,?_⟩
  have ht : l*tripleGap (graph k) ≤ tripleGap G + l/2 := subdivide_triple c hl
  have hs := Nat.mul_le_mul_left l (triangle_triple k)
  rw [Nat.mul_left_comm l 5,Nat.mul_left_comm l 7] at hs
  have hk₁ := Nat.mul_le_mul_left l hk
  rw [Nat.mul_comm l 7] at hk₁
  apply (min_le_right _ _).trans
  rw [hk',Nat.mul_comm]
  apply (Nat.mul_le_mul_right _ ha₂).trans
  rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_add l k 3,Nat.mul_comm l 3]
  omega

private theorem bounded (hD : 2 ≤ D) (ha : 0 < a) (h : D < 1024*a) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ InGrid G D ∧ G.diam ≤ D ∧ equalGap G ≤ a ∧
      diameterScale D a ≤ 10*hellyGap G := by
  let l := min a (D/2)
  have hl : 0 < l := by unfold l; omega
  obtain ⟨he,hu,_⟩ := Cycle.gaps hl
  refine ⟨_,inferInstance,Cycle.graph l,Cycle.connected hl,
    (cycle_grid l).mono (by unfold l; omega),?_,?_,?_⟩
  · rw [Cycle.diam hl]
    unfold l
    omega
  · rw [he]
    exact min_le_left _ _
  have hm : Nat.log 2 (D/a) < 10 :=
    Nat.log_lt_of_lt_pow' (by decide) ((Nat.div_lt_iff_lt_mul ha).mpr h)
  have hs := Nat.mul_le_mul_right a (show 1 + Nat.log 2 (D/a) ≤ 10 by omega)
  rw [hu]
  unfold diameterScale l
  omega

/-- A planar bipartite witness for every diameter and equal-radius budget.
Here planarity is certified by an injective drawing with unit square-grid edges. -/
theorem lower (hD : 2 ≤ D) (ha : 0 < a) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ InGrid G D ∧ G.IsBipartite ∧
      (∀ p, Nat.card (G.neighborSet p) ≤ 4) ∧ Nat.card V ≤ D^2 ∧
      G.diam ≤ D ∧ equalGap G ≤ a ∧ diameterScale D a ≤ 10*hellyGap G ∧
      (1024*a ≤ D → diameterScale D a ≤ 10*tripleGap G) := by
  rcases le_or_gt (1024*a) D with h|h
  · obtain ⟨V,i,G,c,g,d,e,t⟩ := large ha h
    have le : tripleGap G ≤ hellyGap G := tripleGap_le (AllRadii.triples (hellyGap_spec c))
    exact ⟨V,i,G,c,g,g.bipartite,g.degree,g.order,d,e,t.trans (Nat.mul_le_mul_left _ le),
      fun _ => t⟩
  obtain ⟨V,i,G,c,g,d,e,t⟩ := bounded hD ha h
  exact ⟨V,i,G,c,g,g.bipartite,g.degree,g.order,d,e,t,fun h' => (h.not_ge h').elim⟩

end HellyGap.Planar
