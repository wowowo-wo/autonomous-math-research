import Multicoloring.KneserRegular

namespace Multicoloring.Kneser

/-- A profile separating five-regular graphs from the signed-word
construction. Six attains the optimum while twenty does not. -/
theorem six_not_twenty :
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (U : J → Set J),
      (∀ {x y}, y ∈ U x → x ∈ U y) ∧ (∀ x, x ∉ U x) ∧
      (∀ x, (U x).ncard = 5) ∧
      (∀ (K : Type) [Field K], ∀ d, BlockFit K U d (4*d) ↔ 6 ∣ d) ∧
      (∀ (K : Type) [RCLike K], ∀ d, Wiring.Ortho K U d (4*d) ↔ 6 ∣ d) ∧
      (∀ d, Palette U d (4*d) ↔ 6 ∣ d) ∧
      Palette U 6 24 ∧ ¬ BlockFit ℚ U 20 80 := by
  let M : AddSubmonoid ℕ :=
    { carrier := {d | 6 ∣ d}
      zero_mem' := dvd_zero 6
      add_mem' := fun a b => dvd_add a b }
  have mem (d : ℕ) : d ∈ M ↔ 6 ∣ d := Iff.rfl
  have ne : M ≠ ⊥ := by
    intro e
    have m : 6 ∈ M := dvd_refl 6
    rw [e, AddSubmonoid.mem_bot] at m
    exact (by decide : (6 : ℕ) ≠ 0) m
  obtain ⟨J,fj,nj,U,sy,ir,reg,p⟩ := realize_regular M ne
  have alg (K : Type) [Field K] (d) : BlockFit K U d (4*d) ↔ 6 ∣ d := by
    simpa only [lt_self_iff_false, false_or, true_and, mem] using p.1 K d (4*d)
  have col (d) : Palette U d (4*d) ↔ 6 ∣ d := by
    simpa only [lt_self_iff_false, false_or, true_and, mem] using p.2.2 d (4*d)
  refine ⟨J,fj,nj,U,sy,ir,reg,alg,?_,col,(col 6).mpr (dvd_refl 6),
    fun h => (by decide : ¬ (6 : ℕ) ∣ 20) ((alg ℚ 20).mp h)⟩
  intro K _ d
  simpa only [lt_self_iff_false, false_or, true_and, mem] using p.2.1 K d (4*d)

end Multicoloring.Kneser
