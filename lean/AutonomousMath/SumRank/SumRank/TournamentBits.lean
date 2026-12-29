import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! # A counting lemma for forbidden bit patterns

A pattern prescribes the values of distinct coordinates. If every bit
string realized some admissible pattern, we could overwrite those
coordinates with arbitrary bits and recover the string from the
overwritten string and the name of the pattern. This gives an injection
missing at least one element of a set of the same size.
-/

namespace SumRank.Tournament
open scoped Classical

variable {I J W : Type}

theorem avoid_pattern [Fintype I] [Fintype J] [Fintype W]
    (allowed : W → Prop) (missing : ∃ w, ¬ allowed w)
    (key : W → J → I) (bit : W → J → Bool)
    (count : Fintype.card W = 2^Fintype.card J)
    (distinct : ∀ (g : I → Bool) (w : W), allowed w →
      (∀ j, g (key w j) = bit w j) → Function.Injective (key w)) :
    ∃ g : I → Bool, ∀ w, allowed w → ¬ ∀ j, g (key w j) = bit w j := by
  by_contra! all
  choose w ok agree using all
  have inj (g) := distinct g (w g) (ok g) (agree g)
  let pack : (I → Bool) × (J → Bool) → W × (I → Bool) :=
    fun p => (w p.1,Function.extend (key (w p.1)) p.2 p.1)
  have encode : Function.Injective pack := by
    rintro ⟨g,u⟩ ⟨h,v⟩ eq
    have names : w g = w h := congrArg Prod.fst eq
    have stored : Function.extend (key (w g)) u g = Function.extend (key (w h)) v h :=
      congrArg Prod.snd eq
    rw [← names] at stored
    apply Prod.ext
    · change g = h
      funext i
      by_cases mem : ∃ j, key (w g) j = i
      · obtain ⟨j,rfl⟩ := mem
        rw [agree g j,names,agree h j]
      have at_i := congrFun stored i
      rwa [Function.extend_apply' _ _ _ mem,Function.extend_apply' _ _ _ mem] at at_i
    change u = v
    funext j
    have at_j := congrFun stored (key (w g) j)
    rwa [(inj g).extend_apply,(inj g).extend_apply] at at_j
  have equal : Fintype.card ((I → Bool) × (J → Bool)) = Fintype.card (W × (I → Bool)) := by
    rw [Fintype.card_prod,Fintype.card_prod,count,Fintype.card_fun (α := J),
      Fintype.card_bool,Nat.mul_comm]
  have onto := ((Fintype.bijective_iff_injective_and_card pack).mpr ⟨encode,equal⟩).2
  obtain ⟨z,no⟩ := missing
  obtain ⟨p,e⟩ := onto (z,fun _ => false)
  have v : w p.1 = z := congrArg Prod.fst e
  exact no (v ▸ ok p.1)

end SumRank.Tournament
