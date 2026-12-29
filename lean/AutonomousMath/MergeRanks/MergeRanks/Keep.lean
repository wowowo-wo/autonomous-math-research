import MergeRanks.Delete
import MergeRanks.Extension

/-!
# Three observable tests for a proposed edge

The extension bound is expressed for every nonempty subset B of the
union of positive extensions. When that union is nonempty we may take
B to be the entire union, and T is then already contained in B.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


def Addition (H : V → V → Prop) (k : ℕ) (U : Finset ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card = k → y ∈ S → x ∉ S →
    ∀ u ∈ U, Few H S u → Few H (insert x S) u

structure Keep (H : V → V → Prop) (k : ℕ) (U : Finset ℕ) (x y : V) : Prop where
  first : ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → Few H S (k-1)
  left : Addition H k U x y
  right : Addition H k U y x
  bound : ∀ u ∈ U, 2 ≤ u →
    (∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few H S u) →
    ∀ T : Finset V, x ∉ T → y ∉ T → T.card = k-2 →
    ∀ B : Finset V, B.Nonempty →
      (∀ z ∈ B, ∃ S : Finset V, S.card = k ∧ T ⊆ S ∧ z ∈ S ∧ Few H S u) →
        (T ∪ B).card ≤ k - 3 + (k - 3)/(u - 1)

omit [Fintype V] in
theorem Keep.swap (h : Keep H k U x y) : Keep H k U y x where
  first S hs a b := h.first S hs b a
  left := h.right
  right := h.left
  bound u hu h2 hno T nx ny :=
    h.bound u hu h2 (fun S hs a b => hno S hs b a) T ny nx

theorem keep_edge (hG : Symmetric G) (hk : 3 ≤ k)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) (ne : x ≠ y) (e : G x y) : Keep G k U x y where
  first S hs a b := by
    have h0 : Few G (S.erase x) (k-1) := fun _ _ => card_image_le.trans_eq
      (by rw [card_erase_of_mem a,hs])
    have h := h0.insert_adj (mem_erase.mpr ⟨ne.symm,b⟩) (hG e)
    rwa [insert_erase a] at h
  left _ _ b _ _ _ hf := hf.insert_adj b (hG e)
  right _ _ a _ _ _ hf := hf.insert_adj a e
  bound u ui h2 no T nx ny tc B hb good := by
    apply extension_bound hG e ne hk (hu u ui).2 h2 no nx ny tc hb
    intro z hz
    obtain ⟨S,_,s,m,p⟩ := good z hz
    exact ⟨S,s,m,p⟩

omit [Fintype V] in
theorem Addition.transfer (h : Addition G k U x y) (hs : Same G H k U)
    (hs' : Same G H (k+1) U) : Addition H k U x y := by
  intro S sk ys nx u ui p
  exact (hs' _ (by rw [card_insert_of_notMem nx,sk]) u ui).mp
    (h S sk ys nx u ui ((hs S sk u ui).mpr p))

/-- The tests depend only on the observed comparisons on k-sets. -/
theorem Keep.transfer (h : Keep G k U x y) (hG : Symmetric G) (hH : Symmetric H)
    (hs : Same G H k U) (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) (hi : k-1 ∈ U) :
    Keep H k U x y where
  first S sk a b := (hs S sk _ hi).mp (h.first S sk a b)
  left := h.left.transfer hs (hs.succ hG hH hu)
  right := h.right.transfer hs (hs.succ hG hH hu)
  bound u ui h2 no T nx ny tc B hb good := by
    apply h.bound u ui h2 (fun S sk a b p => no S sk a b ((hs S sk u ui).mp p))
      T nx ny tc B hb
    intro z hz
    obtain ⟨S,sk,s,m,p⟩ := good z hz
    exact ⟨S,sk,s,m,(hs S sk u ui).mpr p⟩

end MergeRanks
