import Light.SharpLength
import Light.SharpLeaf

namespace Light.Sharp
open Set MeasureTheory Metric
open scoped ENNReal

theorem realize {S : Set P} (c : Linked S) (hn : S.Nonempty) :
    letI := netMetric c
    ∃ F : P → Net S, (∀ u : Net S, F u.val = u) ∧ Respects S F := by
  classical
  let _ := netMetric c
  obtain ⟨z,hz⟩ := hn
  let F (p : P) : Net S := if h : p ∈ S then ⟨p,h⟩ else ⟨z,hz⟩
  have he (p : P) (hp : p ∈ S) : (F p).val = p := by simp [F,hp]
  refine ⟨F,fun u => by simp [F,u.mem],?_⟩
  intro a b f hf hs
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul]
  apply cost_le
  rw [he _ (hs ⟨x,hx,rfl⟩),he _ (hs ⟨y,hy,rfl⟩)]
  exact .line hf hs hx hy

theorem tree_compact (m : ℕ) (a : ℝ) :
    letI := netMetric (tree_linked m a)
    CompactSpace (Net (tree m a)) := by
  let _ := netMetric (tree_linked m a)
  obtain ⟨F,he,hf⟩ := realize (tree_linked m a)
    ⟨_,base_mem m a a ⟨by linarith [pow_pos (show (0:ℝ)<2 by norm_num) m],
      by linarith [pow_pos (show (0:ℝ)<2 by norm_num) m]⟩⟩
  have eq : F '' tree m a = univ := eq_univ_of_forall fun u => ⟨u.val,u.mem,he u⟩
  exact isCompact_univ_iff.mp (eq ▸ compact_image m a hf)

theorem tree_bound (m : ℕ) (a : ℝ) :
    letI := netMetric (tree_linked m a)
    letI := borel (Net (tree m a))
    letI : BorelSpace (Net (tree m a)) := ⟨rfl⟩
    LinearLength (Net (tree m a)) (((m:ℝ)+1)*2) := by
  let _ := netMetric (tree_linked m a)
  let _ := borel (Net (tree m a))
  let _ : BorelSpace (Net (tree m a)) := ⟨rfl⟩
  intro p R hR
  obtain ⟨F,he,hf⟩ := realize (tree_linked m a) ⟨p.val,p.mem⟩
  let W := Icc (p.val.1-R) (p.val.1+R)
  have hsub : ball p R ⊆ F '' (tree m a ∩ Prod.fst ⁻¹' W) := by
    intro x hx
    refine ⟨x.val,⟨x.mem,?_⟩,he x⟩
    have hu := (cost_lb (tree_linked m a) x p).trans (mem_ball.mp hx).le
    rw [Prod.dist_eq] at hu
    have h := (le_max_left _ _).trans hu
    rw [Real.dist_eq,abs_le] at h
    change x.val.1 ∈ Icc (p.val.1-R) (p.val.1+R)
    exact ⟨by linarith,by linarith⟩
  have hh := (measure_mono hsub).trans (tree_length m a hf (W := W) measurableSet_Icc)
  apply le_trans hh
  apply le_trans (mul_le_mul_right (measure_mono inter_subset_right) _)
  unfold W
  rw [Real.volume_Icc,show p.val.1+R-(p.val.1-R) = 2*R by ring, mul_assoc ((m:ℝ)+1),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ m+1),ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one]

end Light.Sharp
