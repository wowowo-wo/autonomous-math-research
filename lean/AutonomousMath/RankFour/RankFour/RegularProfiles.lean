import RankFour.OrbitClass
import RankFour.DyadicSharp
import RankFour.WireProfile

/-! An unconditional graph realization for each admissible monoid.
The converse in OrbitClass concerns systems of signed words only. -/

namespace RankFour.Signed

open Wiring

def Cost (S : AddSubmonoid ℕ) (d r : ℕ) : Prop :=
  4*d < r ∨ (r = 4*d ∧ d ∈ S)

/-- U is the conflict relation. Its complement is the graph used
for the fractional Haemers bound. -/
def RegularProfile (S : AddSubmonoid ℕ) {V : Type} [Finite V] (U : V → Set V) : Prop :=
  (∀ x, x ∉ U x) ∧ (∀ x y, y ∈ U x → x ∈ U y) ∧
  (∀ x, (U x).ncard = 5) ∧
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → fractional K U = 4 ∧
    ∀ d r, 0 < d → (BlockFit K U d r ↔ Cost S d r)) ∧
  (∀ (K : Type) [RCLike K], ∀ d r, 0 < d → (Ortho K U d r ↔ Cost S d r)) ∧
  ∀ d r, 0 < d → ((∃ (K : Type) (_ : Field K), BlockFit K U d r) ↔ Cost S d r)

theorem regular_realization {S : AddSubmonoid ℕ} (hc : ClosedOdd S) :
    ∃ (V : Type) (_ : Finite V) (U : V → Set V), RegularProfile S U := by
  obtain ⟨X,Y,fx,fy,W,neg,unif⟩ := (classification S).mp hc
  obtain ⟨I,T,fi,ft,s,A,fa,p,ir,sy,reg,h,ok⟩ := simultaneous_regular W neg
  have alg (K : Type) [Field K] (two : (2 : K) ≠ 0) (d r : ℕ) (hd : 0 < d) :
      BlockFit K p.adj d r ↔ Cost S d r := by
    rw [ok.1 K two _ _ hd, (h.1 K two).2 d r hd, unif.1 K two]
    rfl
  refine ⟨Vertex A,inferInstance,p.adj,ir,sy,reg,
    fun K _ two => ⟨?_,alg K two⟩,?_,?_⟩
  · have rate := fractional_of_unit_gap (K := K) (U := p.adj) 4 (by
      intro d hd
      refine ⟨(alg K two _ _ hd).mpr (Or.inl (Nat.lt_succ_self _)),?_⟩
      intro r f
      exact ((alg K two _ _ hd).mp f).elim Nat.le_of_lt (fun e => e.1.ge))
    simpa using rate
  · intro K _ d r hd
    rw [ok.2.1 K _ _ hd, h.2.1 K d r hd, unif.2 K]
    rfl
  · intro d r hd
    constructor
    · rintro ⟨K,field,f⟩
      by_cases two : (2 : K) = 0
      · exact Or.inl (ok.2.2 K two _ _ hd f)
      exact (alg K two d r hd).mp f
    · exact fun c => ⟨ℚ,inferInstance,(alg ℚ (by norm_num) d r hd).mpr c⟩

theorem one_block (d : ℕ) :
    Orbit.sizes (fun _ : Unit => d) =
      AddSubmonoid.closure {n | ∃ k, Odd k ∧ k ≤ d ∧ n = d.choose k} := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨_,k,hk,rfl⟩
    by_cases h : k ≤ d
    · exact AddSubmonoid.subset_closure ⟨k,hk,h,rfl⟩
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      exact zero_mem _
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨k,hk,_,rfl⟩
    exact AddSubmonoid.subset_closure ⟨(),k,hk,rfl⟩

/-- Sharpness of the strict numerical threshold on actual finite graphs. -/
theorem regular_sharp {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    let B := (2*p).choose p
    let n := (p-1)*B - 2*p
    ∃ (V : Type) (_ : Finite V) (U : V → Set V) (S : AddSubmonoid ℕ),
      RegularProfile S U ∧
      (∀ d : ℕ, d ∈ S ↔ ∃ a b : ℕ, d = a*(2*p) + b*B) ∧
      0 < n ∧ 2 ∣ n ∧ n + 2*p = (p-1)*B ∧ n ∉ S := by
  obtain ⟨V,fV,U,ok⟩ := regular_realization (Orbit.closed (fun _ : Unit => 2*p))
  refine ⟨V,fV,U,_,ok,?_,?_⟩
  · rw [one_block]
    exact twice_prime_generators hp ho
  · rw [one_block]
    exact twice_prime_sharp hp ho

end RankFour.Signed
