import ComponentCosts.TransferUltra

namespace ComponentCosts.Systems

open Observations
open scoped Classical

variable {K L : Type} [Field K] [Field L] {d e : ℕ}

/-- Apply transfer to an input which attains its optimum precisely
at multiples of the source width. -/
theorem width_dvd (hd : 0 < d) (he : 0 < e) (tr : Transfers L e K d) : e ∣ d := by
  let M : AddSubmonoid ℕ :=
    { carrier := {n | e ∣ n}
      zero_mem' := dvd_zero e
      add_mem' := fun a b => dvd_add a b }
  have bad : Obstruction Set.univ ((2 : ℝ)*2) :=
    ⟨1,Set.mem_univ _,4,Set.mem_univ _,5,Set.mem_univ _,by constructor <;> norm_num⟩
  have hμ : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨P,n,_,_,_,_,law⟩ := realize_attainment hμ bad M
  have cmp := compare_of_transfer hμ he tr P
  have hit : e ∈ M := dvd_refl _
  change d ∈ M
  by_contra miss
  rw [(law K).2.2 _ hd,(law L).2.2 _ he,ite_eq_right miss,ite_eq_left hit,
    mul_add,mul_one,show e * (n*d) = d * (n*e) by ac_rfl] at cmp
  simp only [Nat.add_zero] at cmp
  omega

end ComponentCosts.Systems
