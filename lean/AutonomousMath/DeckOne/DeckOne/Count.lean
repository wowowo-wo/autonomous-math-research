import DeckOne.State
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! Bounding the number of answer patterns by the cost of the two branches. -/
namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {I X Y : Type} {T : Triple X} {D : Data T I Y}
variable {U E Z : Finset X} {A : X → X → Prop} {t q b k m : ℕ} {F : Finset I}

def choices (q m : ℕ) : ℕ := ∑ j ∈ range (m+1), q.choose j

theorem choices_le (q m : ℕ) : choices q m ≤ 2^q := by
  let U : Finset (Fin q) := univ
  have h := sum_card_fiberwise_eq_card_filter U.powerset (range (m+1)) card
  have eq : ∀ j, U.powerset.filter (fun w => w.card = j) = powersetCard j U := by
    intro j
    ext W
    simp
  simp only [eq,card_powersetCard,show U.card = q by simp [U]] at h
  rw [choices,h]
  exact (card_filter_le _ _).trans (by simp [U])

def Sparse (D : Data T I Y) (F : Finset I) (E : Finset X) (m : ℕ) :=
  ∀ i ∈ F, (E.filter (D.yes i)).card ≤ m

theorem Sparse.restrict (h : Sparse D F E m) {W : Finset I} (hw : W ⊆ F) :
    Sparse D W E m := fun i hi => h i (hw hi)

theorem Valid.terminal (v : Valid D Z F U A t) (s : Sparse D F E m)
    (e : U ⊆ E) (small : U.card ≤ q) : F.card ≤ choices q m := by
  let f := fun i => U.filter (D.yes i)
  have h : F.card ≤ ((range (m+1)).biUnion fun j => powersetCard j U).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have cnt := (card_le_card (filter_subset_filter (D.yes i) e)).trans (s i hi)
      exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le cnt),
        mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩
    · intro i hi j hj eq
      apply v.recover i hi j hj
      intro x hx
      have := Finset.ext_iff.mp eq x
      simpa [f,hx] using this
  exact h.trans ((card_biUnion_le).trans
    (sum_le_sum fun j _ => by rw [card_powersetCard]; exact Nat.choose_le_choose j small))

section Branch
variable [Fintype Y]

theorem partition_size (D : Data T I Y) (F : Finset I) (p : X) :
    F.card = (miss D F p).card + ∑ y, (hit D F p y).card := by
  have h := sum_card_fiberwise_eq_card_filter
    (F.filter fun i => D.yes i p) (univ : Finset Y) (fun i => D.label i p)
  simp only [filter_filter,mem_univ,and_true] at h
  unfold hit miss
  rw [h,add_comm,card_filter_add_card_filter_not]

theorem add_branch (a h z r : ℕ) :
    (h*a+1)^(r+1)*z + a*((h*a+1)^r*z) ≤ ((h+1)*a+1)^(r+1)*z := by
  calc
    _ = ((h+1)*a+1) * ((h*a+1)^r*z) := by
      rw [pow_succ, Nat.add_mul h 1 a, Nat.one_mul, add_right_comm _ a 1,
        Nat.add_mul (h*a+1) a, ← Nat.mul_assoc (h*a+1), Nat.mul_comm (h*a+1)]
    _ ≤ _ := by
      rw [pow_succ, Nat.mul_comm _ ((h+1)*a+1),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _))

theorem Valid.tally (v : Valid D Z F U A t) (s : Sparse D F E m)
    (rich : Rich T.Rel E q b) (scale : b ≤ t*t) (e : U ⊆ E)
    (cost : budget t A U < (k+1)*b) :
    F.card ≤ (U.card * Fintype.card Y + 1)^k * choices q m := by
  induction U using Finset.strongInductionOn generalizing k F A with
  | _ U ih =>
    by_cases small : U.card ≤ q
    · exact (v.terminal s e small).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    obtain ⟨p,hp,V,B,sub,lt,drop,valid⟩ := v.pivot scale (rich U e (by omega))
    have er := erase_subset p U
    have neg := ih _ (erase_ssubset hp) (v.negative p) (s.restrict (filter_subset _ _))
      (er.trans e) (show budget t A (U.erase p) < (k+1)*b by
        have := v.safe.remove er
        omega)
    have u : U.card = (U.erase p).card + 1 := by rw [card_erase_add_one hp]
    cases k with
    | zero => simp at cost; omega
    | succ k =>
      have lower : budget t B V < (k+1)*b := by
        rw [Nat.add_mul (k+1),Nat.one_mul] at cost
        omega
      have pos : ∀ y, (hit D F p y).card ≤
          ((U.erase p).card * Fintype.card Y + 1)^k * choices q m := by
        intro y
        have branch := ih V ⟨sub, fun h => lt.not_ge (card_le_card h)⟩ (valid y)
          (s.restrict (filter_subset _ _)) (sub.trans e) lower
        exact branch.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _))
      have all := sum_le_sum (s := (univ : Finset Y)) (fun y _ => pos y)
      rw [sum_const_nat (fun _ _ => rfl),card_univ] at all
      rw [partition_size D F p,u]
      exact (Nat.add_le_add neg all).trans (add_branch _ _ _ _)

theorem count (D : Data T I Y) (F : Finset I) (rich : Rich T.Rel E q b)
    (scale : b ≤ t*t) (bp : 0 < b) (s : Sparse D F E m)
    (inj : ∀ i ∈ F, ∀ j ∈ F, (∀ x ∈ E, D.yes i x ↔ D.yes j x) → i = j) :
    F.card ≤ (E.card * Fintype.card Y + 1)^(E.card*(3*t)/b) * choices q m := by
  have v : Valid D ∅ F E (fun _ _ => False) t :=
    ⟨⟨fun _ _ => Iff.rfl,fun _ _ => by simp [near]⟩,
      fun _ _ _ _ _ _ _ => id,fun _ _ _ _ h => h.elim,fun _ hx => False.elim (notMem_empty _ hx),inj⟩
  apply v.tally s rich scale (Subset.refl E)
  exact (Nat.sub_le _ _).trans_lt
    ((Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _))

end Branch
end
end DeckOne
