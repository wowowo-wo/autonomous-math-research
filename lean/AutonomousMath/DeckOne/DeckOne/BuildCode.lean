import DeckOne.BuildGraph

/-! Recovery from the path overlaps, the root image and local neighbour numbers. -/
namespace DeckOne.Build
open Finset SimpleGraph Sum
open scoped Classical
noncomputable section

variable {m k r : ℕ}

/-- Record which entries of the original board lie on the fixed path. -/
def overlap (B : Board m) : (Fin m → Bool) × (Fin m → Bool) :=
  (fun i => decide (i ∈ B i), fun i => decide (∃ j ∈ B i, j.val = i.val + 1))

lemma cross_extend (r : ℕ) (B : Board m) (i j : Fin m)
    (ha : j.val ≠ i.val) (hb : j.val ≠ i.val + 1) :
    (graph r B).Adj (inl i) (inr (extend r j)) ↔ j ∈ B i := by
  change cross B i (extend r j) ↔ _
  constructor
  · rintro (e|e|⟨a,h,e⟩)
    · exact (ha e).elim
    · exact (hb e).elim
    have he : a = j := Fin.ext (congrArg (@Fin.val (m+r)) e)
    exact he ▸ h
  exact fun h => Or.inr (Or.inr ⟨j,h,rfl⟩)

lemma recover {B C : Board m} (ho : overlap B = overlap C)
    (hg : ∀ x y, (graph r B).Adj x y ↔ (graph r C).Adj x y) : B = C := by
  funext i
  ext j
  by_cases ha : j.val = i.val
  · obtain rfl : j = i := Fin.ext ha
    simpa [overlap] using congrFun (congrArg Prod.fst ho) j
  by_cases hb : j.val = i.val + 1
  · have H (D : Board m) : (∃ a ∈ D i, a.val = i.val + 1) ↔ j ∈ D i := by
      constructor
      · rintro ⟨a,h,e⟩
        exact (Fin.ext (e.trans hb.symm) : a = j) ▸ h
      exact fun h => ⟨j,h,hb⟩
    simpa [overlap, H] using congrFun (congrArg Prod.snd ho) i
  rw [← cross_extend r B i j ha hb, ← cross_extend r C i j ha hb]
  exact hg _ _

def parent : Vert m r → Vert m r
  | inl i => inr (extend r i)
  | inr j => if h : j.val - 1 < m then inl ⟨j.val - 1,h⟩ else inr j

lemma parent_right (i : Fin m) (j : Fin (m+r)) (e : j.val = i.val + 1) :
    parent (inr j : Vert m r) = inl i := by
  simp [parent, e]

variable {V : Type} [Fintype V] (H : SimpleGraph V) (hd : ∀ x, H.degree x ≤ k + 2)

def index (x : V) (h : H.degree x ≤ k + 2) : H.neighborSet x ↪ Fin (k+2) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]; exact h))

include hd in
def port (x y : V) : Fin (k+2) :=
  if h : y ∈ H.neighborSet x then index H x (hd x) ⟨y,h⟩ else 0

include hd in
lemma port_inj {x y z : V} (hy : H.Adj x y) (hz : H.Adj x z)
    (hp : port H hd x y = port H hd x z) : y = z := by
  rw [port, port, dite_eq_left (show y ∈ H.neighborSet x from hy),
    dite_eq_left (show z ∈ H.neighborSet x from hz)] at hp
  exact congrArg Subtype.val ((index H x (hd x)).injective hp)

abbrev Code (m r k : ℕ) :=
  ((Fin m → Bool) × (Fin m → Bool)) × Vert m r × (Vert m r → Fin (k+2))

lemma card_code (m r k : ℕ) :
    Fintype.card (Code m r k) = 2^(2*m) * ((2*m+r) * (k+2)^(2*m+r)) := by
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, card_vert, two_mul, pow_add]

variable (hm : 0 < m) {T : SimpleGraph (Vert m r)} (ht : ∀ x, T.degree x ≤ k+2)

include hm ht in
def code {B : Board m} (f : graph r B ≃g T) : Code m r k :=
  (overlap B, f (first hm r), fun x => port T ht (f (parent x)) (f x))

include hm ht in
lemma code_inj (hr : r ≤ 1) {B C : Board m} (f : graph r B ≃g T) (g : graph r C ≃g T)
    (he : code hm ht f = code hm ht g) : B = C := by
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.fst (congrArg Prod.snd he)
  have hc := congrArg Prod.snd (congrArg Prod.snd he)
  have step (x : Vert m r) (hx : ∀ D : Board m, (graph r D).Adj (parent x) x)
      (e : f (parent x) = g (parent x)) : f x = g x := by
    have hp : port T ht (f (parent x)) (f x) = port T ht (g (parent x)) (g x) := congrFun hc x
    have hf := f.map_adj_iff.mpr (hx B)
    rw [e] at hp hf
    exact port_inj T ht hf (g.map_adj_iff.mpr (hx C)) hp
  have hall : ∀ x, f x = g x := by
    refine pathInd hm hr (fun x => f x = g x) hb ?_ ?_
    · intro i hi
      exact step (inl i) (fun _ => Or.inl rfl) hi
    intro i j e hi
    apply step
    · intro D
      rw [parent_right i j e]
      exact Or.inr (Or.inl e)
    rw [parent_right i j e]
    exact hi
  apply recover (r := r) ha
  intro x y
  rw [← f.map_adj_iff, ← g.map_adj_iff, hall x, hall y]

end
end DeckOne.Build
