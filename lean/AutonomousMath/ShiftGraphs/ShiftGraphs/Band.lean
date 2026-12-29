import ShiftGraphs.Phase

/-! # Alternating bands of the difference of the two margins -/
namespace ShiftGraphs

def band (s : ℕ) (u : ℤ) : Fin 2 :=
  ⟨((u / (2*(s:ℤ)+1)) % 2).toNat, by
    have := Int.emod_lt_of_pos (u / (2*(s:ℤ)+1)) (by decide : (0:ℤ)<2)
    omega⟩

theorem bands {s : ℕ} {x y : ℤ} (e : band s x = band s y)
    (h : x ≤ y + 2*s) (k : y ≤ x + 2*s) :
    x / (2*(s:ℤ)+1) = y / (2*(s:ℤ)+1) := by
  let t := 2*(s:ℤ)+1
  have ht : 0 < t := by dsimp [t]; omega
  have b : x/t ≤ y/t + 1 := by
    rw [← Int.ediv_self ht.ne', ← Int.add_ediv_of_dvd_right (dvd_refl t)]
    exact Int.ediv_le_ediv ht (by dsimp [t]; omega)
  have a : y/t ≤ x/t + 1 := by
    rw [← Int.ediv_self ht.ne', ← Int.add_ediv_of_dvd_right (dvd_refl t)]
    exact Int.ediv_le_ediv ht (by dsimp [t]; omega)
  have he : (x/t % 2).toNat = (y/t % 2).toNat := congrArg Fin.val e
  change x/t = y/t
  omega

theorem one_band {s : ℕ} {x y : ℤ} (e : x / (2*(s:ℤ)+1) = y / (2*(s:ℤ)+1)) :
    x ≤ y + 2*s ∧ y ≤ x + 2*s := by
  let t := 2*(s:ℤ)+1
  have ht : 0 < t := by dsimp [t]; omega
  have ax := Int.emod_add_mul_ediv x t
  have ay := Int.emod_add_mul_ediv y t
  change x/t = y/t at e
  rw [e] at ax
  have lx := Int.emod_nonneg x ht.ne'
  have ly := Int.emod_nonneg y ht.ne'
  have ux := Int.emod_lt_of_pos x ht
  have uy := Int.emod_lt_of_pos y ht
  omega

/-- The sum stays constant unless one of the two margins becomes small. -/
structure Stable (s L R U V : ℕ) : Prop where
  eq : ((L:ℤ)-R) / (2*(s:ℤ)+1) = ((U:ℤ)-V) / (2*(s:ℤ)+1)
  paid : L+R=U+V ∨ (L+R ≤ (L-R)+(R-L)+4*s ∧ U+V ≤ (L-R)+(R-L)+4*s)

theorem Stable.span {s L R U V : ℕ} (h : Stable s L R U V) :
    L ≤ U+4*s ∧ U ≤ L+4*s ∧ R ≤ V+4*s ∧ V ≤ R+4*s := by
  obtain ⟨a,b⟩ := one_band h.eq
  rcases h.paid with e|⟨e,f⟩
  · omega
  · have g : L+R ≤ U+V+6*s := by omega
    have t : U+V ≤ L+R+4*s := by omega
    omega

theorem Stable.step {s L R U V X Y : ℕ} {d : ℤ} (h : Stable s L R U V)
    (hd : -(s:ℤ) ≤ d ∧ d ≤ s)
    (l : (U:ℤ) = X+d ∨ (U ≤ s ∧ X ≤ s))
    (r : (V:ℤ)+d = Y ∨ (V ≤ s ∧ Y ≤ s))
    (eq : band s ((U:ℤ)-V) = band s ((X:ℤ)-Y)) : Stable s L R X Y := by
  have e := h.eq.trans (bands eq (by omega) (by omega))
  refine ⟨e, ?_⟩
  have u := one_band h.eq
  have v := one_band e
  have := h.paid
  by_cases t : U+V = X+Y
  · rwa [← t]
  have sm : (U ≤ s ∨ V ≤ s) ∧ (X ≤ s ∨ Y ≤ s) := by omega
  right
  constructor <;> omega

end ShiftGraphs
