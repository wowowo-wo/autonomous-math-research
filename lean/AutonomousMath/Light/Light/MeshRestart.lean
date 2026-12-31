import Light.MeshLocalTail

namespace Light.MeshSystem
open Set Metric
variable {X : Type*} [MetricSpace X] (M : MeshSystem X)

/-- Restart at an arbitrary sufficiently short edge and restrict every
descendant route to the same closed ball. The new round j is old round k+j.
Both transverse constants change by the initial edge length, because the
parameter interval is now normalized to length one. -/
theorem restart {o : X} {R : ℝ} {k : ℕ} {x y : X} (edge : M.E k x y)
    (hd : dist x y ≤ M.d k) (small : M.d k ≤ 1) (guard : dist x o + M.d k ≤ R) :
    ∃ N : MeshSystem (closedBall o R), (∀ j, N.d j = M.d (k+j) / M.d k) ∧
      (∀ j, N.E j = guarded (M.E (k+j)) (M.d (k+j)) o R) ∧
      N.τ = M.τ * M.d k ∧ (∀ j, N.ε j = M.ε (k+j) * M.d k) := by
  have pos := M.level_pos k
  have hx : x ∈ closedBall o R := by rw [mem_closedBall];linarith
  have hy : y ∈ closedBall o R := by
    rw [mem_closedBall]
    linarith [dist_triangle_left y o x]
  refine ⟨{
    E := fun j => guarded (M.E (k+j)) (M.d (k+j)) o R
    d := fun j => M.d (k+j)/M.d k
    source := ⟨x,hx⟩
    target := ⟨y,hy⟩
    start := ?_
    replace := ?_
    τ := M.τ * M.d k
    pos := mul_pos M.pos pos
    good := fun j => M.good (k+j)
    ε := fun j => M.ε (k+j) * M.d k
    fine := ?_
    transverse := ?_
  },fun _ => rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  · rw [Nat.add_zero,div_self pos.ne']
    exact ⟨_,.edge ⟨edge,guard⟩ (by norm_num) zero_lt_one (hd.trans small)⟩
  · intro j u v e a b len
    have he : b * M.d k - a * M.d k = M.d (k+j) := by
      rw [← sub_mul,len,div_mul_cancel₀ _ pos.ne']
    obtain ⟨T,hT⟩ := M.replace _ _ _ e.1 _ _ he
    obtain ⟨U,hU,_⟩ := hT.rescale pos small (by rw [he];exact e.2) u.property v.property
    rw [mul_div_cancel_right₀ _ pos.ne',mul_div_cancel_right₀ _ pos.ne'] at hU
    exact ⟨U,hU⟩
  · intro r hr
    obtain ⟨j,hj,h1,h2⟩ := M.fine_after k (min (r*M.d k) (r/M.d k)) (by positivity)
    exact ⟨j,hj,(div_lt_iff₀ pos).mpr (h1.trans_le (min_le_left _ _)),
      (le_div_iff₀ pos).mp (h2.trans (min_le_right _ _))⟩
  · intro j good u v e a b len
    have he : b * M.d k - a * M.d k = M.d (k+j) := by
      rw [← sub_mul,len,div_mul_cancel₀ _ pos.ne']
    obtain ⟨S,p,q,ch,sep,paths⟩ := M.transverse _ good _ _ e.1 _ _ he
    have hg : dist u.val o + (b*M.d k - a*M.d k) ≤ R := by rw [he]; exact e.2
    have hs : S ⊆ closedBall o R := by
      intro z hz
      obtain ⟨_,route,hm⟩ := paths z hz
      exact route.bounded hg hm
    refine ⟨Subtype.val ⁻¹' S,⟨p,hs ch.1⟩,⟨q,hs ch.last_mem⟩,?_,?_,?_⟩
    · rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
      exact ch.restrict_to hs
    · rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
      exact sep
    intro z hz
    obtain ⟨T,hT,hm⟩ := paths z.val hz
    obtain ⟨U,hU,hsub⟩ := hT.rescale pos small hg u.property v.property
    rw [mul_div_cancel_right₀ _ pos.ne',mul_div_cancel_right₀ _ pos.ne'] at hU
    refine ⟨U,hU,?_⟩
    have hm' := hsub _ _ hm z.property
    rw [show (a*M.d k+b*M.d k)/2/M.d k = (a+b)/2 by field_simp] at hm'
    exact hm'
end Light.MeshSystem
