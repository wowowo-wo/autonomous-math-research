import MergeRanks.Square
import MergeRanks.MetricTimes

/-!
# Computing the tests from the observed table

The formulas below mention only labels, ranks and readings. A sufficiently
large set of successful deletions computes each comparison on a larger sample.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


def Adjoin (P : Finset V → ℕ → Prop) (k : ℕ) (U : Finset ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card = k → y ∈ S → x ∉ S → ∀ u ∈ U, P S u →
    ∃ D ⊆ insert x S, u+1 ≤ D.card ∧ ∀ z ∈ D, P ((insert x S).erase z) u

noncomputable def pool (P : Finset V → ℕ → Prop) (k u : ℕ) (T : Finset V) : Finset V := by
  classical
  exact univ.filter (fun z => ∃ S : Finset V, S.card = k ∧ T ⊆ S ∧ z ∈ S ∧ P S u)

theorem mem_pool {P : Finset V → ℕ → Prop} :
    z ∈ pool P k u T ↔ ∃ S : Finset V, S.card = k ∧ T ⊆ S ∧ z ∈ S ∧ P S u := by
  classical
  simp [pool]

def Accept (P : Finset V → ℕ → Prop) (k : ℕ) (U : Finset ℕ) (x y : V) : Prop :=
  (∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → P S (k-1)) ∧
  Adjoin P k U x y ∧ Adjoin P k U y x ∧
  ∀ u ∈ U, 2 ≤ u → (∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ P S u) →
  ∀ T : Finset V, x ∉ T → y ∉ T → T.card = k-2 →
    (pool P k u T).card ≤ k-3+(k-3)/(u-1)

variable {P : Finset V → ℕ → Prop}

omit [Fintype V] in
theorem adjoin_iff (h : Symmetric G) (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k)
    (e : ∀ S : Finset V, S.card = k → ∀ u ∈ U, P S u ↔ Few G S u) :
    Adjoin P k U x y ↔ Addition G k U x y := by
  unfold Adjoin Addition
  refine forall_congr' fun S => forall_congr' fun sk => forall_congr' fun _ =>
    forall_congr' fun nx => forall_congr' fun u => forall_congr' fun ui => ?_
  have a : u+2 ≤ (insert x S).card := by
    rw [card_insert_of_notMem nx,sk]
    have := (hu u ui).2
    omega
  rw [e S sk u ui, few_iff_deletions h a]
  refine forall_congr' fun _ => exists_congr fun D => and_congr_right fun ss =>
    and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => e _ ?_ u ui
  rw [card_erase_of_mem (ss hz),card_insert_of_notMem nx,sk,Nat.add_sub_cancel]

theorem accept_iff (h : Symmetric G) (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) (hi : k-1 ∈ U)
    (e : ∀ S : Finset V, S.card = k → ∀ u ∈ U, P S u ↔ Few G S u) :
    Accept P k U x y ↔ Keep G k U x y := by
  constructor
  · rintro ⟨f,l,r,b⟩
    refine ⟨fun S sk a c => (e S sk _ hi).mp (f S sk a c),
      (adjoin_iff h hu e).mp l, (adjoin_iff h hu e).mp r, ?_⟩
    intro u ui h2 no T nx ny tc B hb good
    apply le_trans _ (b u ui h2 (fun S sk a c p => no S sk a c ((e S sk u ui).mp p))
      T nx ny tc)
    refine card_le_card ?_
    intro i he
    obtain ⟨z,hz,mem⟩ : ∃ z ∈ B, i ∈ T ∨ i = z := by
      rcases mem_union.mp he with a|a
      · obtain ⟨z,hz⟩ := hb
        exact ⟨z,hz,Or.inl a⟩
      exact ⟨i,a,Or.inr rfl⟩
    obtain ⟨S,sk,sub,iz,p⟩ := good z hz
    exact mem_pool.mpr ⟨S,sk,sub,mem.elim (fun t => sub t) (fun t => t.symm ▸ iz),
      (e S sk _ ui).mpr p⟩
  · intro a
    refine ⟨fun S sk i j => (e S sk _ hi).mpr (a.first S sk i j),
      (adjoin_iff h hu e).mpr a.left, (adjoin_iff h hu e).mpr a.right, ?_⟩
    intro u ui h2 no T nx ny tc
    by_cases hp : (pool P k u T).Nonempty
    · apply (card_le_card (subset_union_right (s₁:=T))).trans
      apply a.bound u ui h2 (fun S sk i j p => no S sk i j ((e S sk _ ui).mpr p))
        T nx ny tc _ hp
      intro z hz
      obtain ⟨S,sk,sub,iz,p⟩ := mem_pool.mp hz
      exact ⟨S,sk,sub,iz,(e S sk _ ui).mp p⟩
    simp [not_nonempty_iff_eq_empty.mp hp]

end MergeRanks
