import Light.TwinBridge

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open Filter
/-- The odd replacements can have any positive integral half-length.
Even replacements use the two trees with a common row of leaves. -/
def plan (M : ℕ → ℕ) (j : ℕ) : Pattern :=
  if j%2 = 0 then (tree (j/2+3)).val else line (M (j/2)+1) (by omega)

variable (M : ℕ → ℕ)

theorem even_stage (k : ℕ) :
    plan M (2*k) = (tree (k+3)).val := by
  simp [plan]
  exact congrArg (fun t => (tree (t+3)).val) (show 2*k/2=k by omega)

theorem odd_stage (k : ℕ) :
    plan M (2*k+1) = line (M k+1) (by omega) := by
  simp [plan,show (2*k+1)/2=k by omega]

theorem good_fine (r : ℝ) (hr : 0 < r) :
    ∃ j, (plan M j).n ≤ 2*(plan M j).w ∧ d (plan M) j < r ∧
      1 / ((plan M j).n:ℝ) ≤ r := by
  have h : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => show k ≤ 2*k by omega) tendsto_id
  have a := ((decay (plan M)).comp h).eventually (gt_mem_nhds hr)
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).eventually (gt_mem_nhds hr)
  obtain ⟨k,hk,g⟩ := (a.and b).exists
  refine ⟨2*k,?_,hk,?_⟩
  · rw [even_stage]
    obtain ⟨n,w,_⟩ := (tree (k+3)).property
    have eq := pow_add (2:ℕ) k 3
    have hp : 0 < 2^k := by positivity
    omega
  rw [even_stage,(tree (k+3)).property.1,Nat.cast_pow,Nat.cast_ofNat,
    one_div,← inv_pow,← one_div]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ k+3 by omega)).trans
    (le_of_lt g)

def system : MeshSystem (X (plan M)) where
  E := edge (plan M)
  d := d (plan M)
  source := pt (plan M) src
  target := pt (plan M) dst
  start := by
    have e := (base (plan M)).lift
    exact ⟨_,.edge e (by simp [d]) (dp _ _) e.le⟩
  replace := by
    intro j u v e a b len
    obtain ⟨T,h,_⟩ := e.path len (Nat.zero_le _)
    exact ⟨T,h⟩
  τ := 1/2
  pos := by norm_num
  good j := (plan M j).n ≤ 2*(plan M j).w
  ε j := 1 / ((plan M j).n:ℝ)
  fine := good_fine M
  transverse := by
    intro j hj u v e a b len
    have hn := (plan M j).pos
    have eq : 1 / ((plan M j).n:ℝ) * d (plan M) j = 2 * d (plan M) (j+1) := by
      rw [d]
      field_simp
    rw [eq]
    refine ⟨_,_,_,e.chain,e.span hj,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact e.path len hi

theorem dense : Dense (system M).vertices := by
  intro u
  apply subset_closure
  obtain ⟨j,a,b,e,h⟩ := incident u.property
  refine ⟨_,_,_,e.lift,?_⟩
  exact h.imp (fun g => (congrArg (pt _) g).trans (pt_val u))
    (fun g => (congrArg (pt _) g).trans (pt_val u))

end
end Light.Twin
