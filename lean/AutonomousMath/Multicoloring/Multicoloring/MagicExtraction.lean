import Multicoloring.MagicPartition

namespace Multicoloring.Magic

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {p u v w x y z : Outcome → Module.End K V}

theorem Partition.action (h : Partition p) (b : Outcome → Bool) (i : Outcome) :
    sign p b * p i = signed (b i) (p i) ∧ p i * sign p b = signed (b i) (p i) := by
  unfold sign
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single i, Finset.sum_eq_single i]
  · cases b i <;> simp [signed, h.mul]
  · intro j _ hj
    cases b j <;> simp [signed, h.mul, Ne.symm hj]
  · simp
  · intro j _ hj
    cases b j <;> simp [signed, h.mul, hj]
  · simp

private theorem vanish (h : Partition p) (two : (2 : K) ≠ 0) (b : Outcome → Bool)
    (k : Bool) (i : Outcome) (a : V)
    (eq : signed k (sign p b) a = a) (ne : b i ≠ k) : p i a = 0 := by
  have e := congrArg (fun t => p i t) eq
  have f := LinearMap.congr_fun (h.action b i).2 a
  rw [mul_apply_eq_comp] at f
  have n : -p i a = p i a := by
    cases k <;> cases hb : b i <;> simp [signed, hb] at ne e f <;> simpa [f] using e
  have g : (2 : K) • p i a = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact n
  exact (smul_eq_zero.mp g).resolve_left two

theorem Partition.range (h : Partition p) (two : (2 : K) ≠ 0) (i : Outcome) :
    LinearMap.range (p i) = sector (signed i.1 (sign p fst)) (signed i.2 (sign p snd)) := by
  ext a
  rw [mem_sector]
  constructor
  · rintro ⟨a,rfl⟩
    have aux (b : Outcome → Bool) : signed (b i) (sign p b) (p i a) = p i a := by
      have f := LinearMap.congr_fun (h.action b i).1 a
      rw [mul_apply_eq_comp] at f
      cases hb : b i <;> simp [hb, signed] at f ⊢ <;> simp [f]
    exact ⟨aux fst, aux snd⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨a, ?_⟩
    have eq := LinearMap.congr_fun h.sum a
    rw [LinearMap.sum_apply, Finset.sum_eq_single i] at eq
    · exact eq
    · intro j _ hj
      by_cases e : j.1 = i.1
      · exact vanish h two snd i.2 j a h₂ (fun g => hj (Prod.ext e g))
      · exact vanish h two fst i.1 j a h₁ e
    · simp


private theorem sector_comm (a b : Module.End K V) : sector a b = sector b a :=
  inf_comm _ _

/-- In the first row's two B-positive coordinates, the second column
determines two graphs having invertible opposite slopes. -/
theorem ArrayFit.graph (s : ArrayFit u v w x y z) (two : (2 : K) ≠ 0) :
    ∃ L : LinearMap.range (u (false,false)) ≃ₗ[K] LinearMap.range (u (true,false)),
      ∀ t : V,
        (t ∈ LinearMap.range (y (false,false)) ↔ ∃ a, t = a.val + (L a).val) ∧
        (t ∈ LinearMap.range (y (false,true)) ↔ ∃ a, t = a.val - (L a).val) := by
  rw [s.pu.range two, s.pu.range two]
  simp only [signed]
  refine ⟨s.square.slope, fun t => ?_⟩
  rw [s.py.range two, s.py.range two, ← s.uy.eq s.pu s.py, ← s.vy.eq s.pv s.py]
  simp only [signed, Bool.false_eq_true, ↓reduceIte]
  rw [sector_comm (sign u snd) (sign v snd), sector_comm (sign u snd) (-sign v snd)]
  exact s.square.graph two t

end Multicoloring.Magic
