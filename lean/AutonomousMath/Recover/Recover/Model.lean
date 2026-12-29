import Recover.Basic

/-! # Linear models for hidden graph realizations

A topology allocates one vertex to each label, with room for up to k
additional vertices. A connected graph with k edges and at least one
label fits in this space. Unused slots can remain isolated.

Each model records a topology and a vector of total edge loads. The
equal-load comparison is the one used for path systems by Bodwin.
We need only the distances, so an arbitrary routing with the given
loads suffices even in the presence of ties.
-/

namespace Recover
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {k : ℕ}

/-- Ordered endpoints encode each undirected edge. Repetitions are allowed. -/
abbrev Host (X : Type) (k : ℕ) := Fin k → (X ⊕ Fin k) × (X ⊕ Fin k)

/-- An undirected trail with support E uses each edge of E exactly once. -/
inductive Trail {V : Type} (g : Fin k → V × V) : V → V → Finset (Fin k) → Prop
  | nil (a) : Trail g a a ∅
  | step {a b c} {E : Finset (Fin k)} (i : Fin k)
      (adj : g i = (a,b) ∨ g i = (b,a)) (hi : i ∉ E)
      (rest : Trail g b c E) : Trail g a c (insert i E)

/-- Label distances are minima of trail lengths in a positive-length
graph. Only the component containing the labels is relevant. -/
def Realized (d : Table X) (k : ℕ) : Prop :=
  ∃ (g : Host X k) (w : Fin k → ℝ), (∀ i, 0 < w i) ∧
    ∀ x y, (∃ E, Trail g (.inl x) (.inl y) E ∧ d x y = ∑ i ∈ E, w i) ∧
      ∀ E, Trail g (.inl x) (.inl y) E → d x y ≤ ∑ i ∈ E, w i

namespace Routing

abbrev Family (X : Type) (k : ℕ) := X × X → Finset (Fin k)

/-- Lengths of the prescribed routes depend linearly on the edge lengths. -/
def linear (P : Family X k) : (Fin k → ℝ) →ₗ[ℝ] Table X where
  toFun w x y := ∑ i ∈ P (x,y), w i
  map_add' w v := by
    ext x y
    simp [sum_add_distrib]
  map_smul' c w := by
    ext x y
    simp [mul_sum]

variable [Fintype X]

/-- Number of ordered label pairs routed through each edge. -/
def load (P : Family X k) (i : Fin k) : Fin (Fintype.card X ^ 2 + 1) :=
  ⟨#{q | i ∈ P q}, Nat.lt_succ_of_le (by
    simpa [Fintype.card_prod, pow_two] using
      card_le_univ (univ.filter fun q => i ∈ P q))⟩

theorem total (P : Family X k) (w : Fin k → ℝ) :
    (∑ q, ∑ i ∈ P q, w i) = ∑ i, (load P i).val * w i := by
  have row (q : X × X) : (∑ i ∈ P q, w i) = ∑ i, if i ∈ P q then w i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- Changing the routing with loads fixed preserves every pairwise
length as long as none of them decreases. -/
theorem equal_of_load {P Q : Family X k} (w : Fin k → ℝ) (same : load P = load Q)
    (le : ∀ q, (∑ i ∈ P q, w i) ≤ ∑ i ∈ Q q, w i) :
    ∀ q, (∑ i ∈ P q, w i) = ∑ i ∈ Q q, w i := by
  have eq : (∑ q, ∑ i ∈ P q, w i) = ∑ q, ∑ i ∈ Q q, w i := by
    rw [total, total, same]
  exact fun q => (sum_eq_sum_iff_of_le fun q _ => le q).mp eq q (mem_univ q)

end Routing

variable [Fintype X]

/-- One model for each topology and candidate load vector. -/
abbrev ModelIndex (X : Type) [Fintype X] (k : ℕ) :=
  Host X k × (Fin k → Fin (Fintype.card X ^ 2 + 1))

namespace Routing

def Fits (a : ModelIndex X k) (P : Family X k) : Prop :=
  (∀ q, Trail a.1 (.inl q.1) (.inl q.2) (P q)) ∧ load P = a.2

/-- Infeasible indices can be retained as zero maps. -/
def pick (a : ModelIndex X k) : Family X k :=
  if h : ∃ P, Fits a P then h.choose else fun _ => ∅

theorem fits_pick {a : ModelIndex X k} {P : Family X k} (h : Fits a P) :
    Fits a (pick a) := by
  have ok : ∃ P, Fits a P := ⟨P, h⟩
  rw [pick, dite_eq_left ok]
  exact ok.choose_spec

end Routing

def model (a : ModelIndex X k) : (Fin k → ℝ) →ₗ[ℝ] Table X :=
  Routing.linear (Routing.pick a)

/-- Start with shortest trails and replace them by the representatives
selected using only their topology and loads. -/
theorem model_cover {d : Table X} (h : Realized d k) :
    ∃ a : ModelIndex X k, ∃ w, model a w = d := by
  obtain ⟨g, w, _, h⟩ := h
  have paths (q : X × X) := (h q.1 q.2).1
  let P : Routing.Family X k := fun q => (paths q).choose
  let a : ModelIndex X k := (g, Routing.load P)
  have fits : Routing.Fits a P := ⟨fun q => (paths q).choose_spec.1, rfl⟩
  have rep := Routing.fits_pick fits
  have shortest (q : X × X) : d q.1 q.2 = ∑ i ∈ P q, w i := (paths q).choose_spec.2
  have le (q : X × X) : (∑ i ∈ P q, w i) ≤ ∑ i ∈ Routing.pick a q, w i := by
    rw [← shortest]
    exact (h _ _).2 _ (rep.1 q)
  refine ⟨a, w, ?_⟩
  funext x y
  exact (Routing.equal_of_load w (fits.2.trans rep.2.symm) le (x,y)).symm.trans
    (shortest (x,y)).symm

theorem card_models_exact :
    Fintype.card (ModelIndex X k) =
      ((Fintype.card X + k)^2)^k * (Fintype.card X ^ 2 + 1)^k := by
  simp [ModelIndex, Host, pow_two]

theorem card_models (h1 : 2 ≤ Fintype.card X) (h2 : k ≤ Fintype.card X ^ 2) :
    Fintype.card (ModelIndex X k) ≤ Fintype.card X ^ (9*k) := by
  let n := Fintype.card X
  have large : 2 ≤ n := h1
  have big : n ≤ n^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have twice : n^2 + n^2 ≤ n^3 := by
    rw [← mul_two, show n^3 = n^2 * n by ring]
    exact Nat.mul_le_mul_left _ large
  have topology : n + k ≤ n^3 := (Nat.add_le_add big h2).trans twice
  have loads : n^2 + 1 ≤ n^3 := by omega
  rw [card_models_exact]
  calc
    _ ≤ ((n^3)^2)^k * (n^3)^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left topology 2) k)
        (Nat.pow_le_pow_left loads k)
    _ = n^(9*k) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega

/-- An edgewise potential difference bound extends along a trail. -/
theorem Trail.bound {V : Type} {g : Fin k → V × V} {a b E} (p : Trail g a b E)
    (w : Fin k → ℝ) (f : V → ℝ)
    (step : ∀ i x y, g i = (x,y) ∨ g i = (y,x) → f x ≤ w i + f y) :
    f a ≤ (∑ i ∈ E, w i) + f b := by
  induction p with
  | nil _ => simp
  | step i adj hi _ ih =>
    rw [sum_insert hi, add_assoc]
    exact (step i _ _ adj).trans (add_le_add le_rfl ih)

/-- Every finite metric admits the complete realization, with one
edge allocated to each ordered pair. The loops have unit cost. -/
theorem Metric.realized {d : Table X} (hd : Metric d) :
    Realized d (Fintype.card X ^ 2) := by
  let k := Fintype.card X ^ 2
  let e : X × X ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k, pow_two])
  let g : Host X k := fun i => (.inl (e.symm i).1, .inl (e.symm i).2)
  let w : Fin k → ℝ := fun i =>
    if (e.symm i).1 = (e.symm i).2 then 1 else d (e.symm i).1 (e.symm i).2
  have le (i : Fin k) : d (e.symm i).1 (e.symm i).2 ≤ w i := by
    unfold w
    split
    · rename_i h
      rw [h, hd.diag]
      norm_num
    · exact le_rfl
  refine ⟨g, w, ?_, ?_⟩
  · intro i
    unfold w
    split
    · exact zero_lt_one
    · exact hd.pos (by assumption)
  intro x y
  constructor
  · by_cases he : x = y
    · subst y
      exact ⟨∅, .nil _, by simp [hd.diag]⟩
    · refine ⟨insert (e (x,y)) ∅, .step _ (.inl ?_) (by simp) (.nil _), ?_⟩
      · simp [g]
      · simp [w, he]
  · intro E p
    let f : X ⊕ Fin k → ℝ := Sum.elim (fun z => d z y) (fun _ => 0)
    have step (i : Fin k) (u v : X ⊕ Fin k) (adj : g i = (u,v) ∨ g i = (v,u)) :
        f u ≤ w i + f v := by
      rcases adj with forward | backward
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj forward
        exact (hd.tri _ _ _).trans (add_le_add (le i) le_rfl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj backward
        have rev := le i
        rw [hd.symm] at rev
        exact (hd.tri _ _ _).trans (add_le_add rev le_rfl)
    simpa [f, hd.diag] using p.bound w f step

/- A single identification loses at most one value from the range.
After merging all the edges, every label has the same image. -/
private theorem collapse {V : Type} [Fintype V] [DecidableEq V] (g : Fin k → V × V) (E : Finset (Fin k)) :
    ∃ f : V → V,
      (∀ i ∈ E, f (g i).1 = f (g i).2) ∧
      Fintype.card V ≤ E.card + (univ.image f).card := by
  induction E using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert i E hi ih =>
    obtain ⟨f, hf, hc⟩ := ih
    let u := f (g i).1
    let v := f (g i).2
    let p : V → V := fun x => if x = u then v else x
    refine ⟨p ∘ f, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · change p u = p v
        simp [p]
      · exact congrArg p (hf j hj)
    · have sub : univ.image f ⊆ insert u (univ.image (p ∘ f)) := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        by_cases eq : f z = u
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨z, hz, by simp [p, eq]⟩))
      have size := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_insert_of_notMem hi]
      omega

private theorem Trail.collapsed {V : Type} {g : Fin k → V × V} {a b E} (p : Trail g a b E)
    (f : V → V) (he : ∀ i, f (g i).1 = f (g i).2) :
    f a = f b := by
  induction p with
  | nil _ => rfl
  | step i adj _ _ ih =>
    have h := he i
    rcases adj with e | e <;> rw [e] at h
    · exact h.trans ih
    · exact h.symm.trans ih

/-- A finite connected host with k edges has at most k+1 vertices. -/
theorem Trail.card_connected {V : Type} [Fintype V] {g : Fin k → V × V}
    (conn : ∀ x y, ∃ E, Trail g x y E) : Fintype.card V ≤ k + 1 := by
  obtain ⟨f, hf, hc⟩ := collapse g univ
  have small : (univ.image f).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    obtain ⟨E, p⟩ := conn x y
    exact p.collapsed f fun i => hf i (mem_univ i)
  rw [card_univ, Fintype.card_fin] at hc
  omega

/-- Connecting the labels requires at least n−1 edges, even with
auxiliary vertices and unused slots. -/
theorem Realized.card_le {d : Table X} (h : Realized d k) :
    Fintype.card X ≤ k + 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  obtain ⟨x⟩ := hX
  obtain ⟨g, _, _, h⟩ := h
  obtain ⟨f, hf, hc⟩ := collapse g univ
  let F : Fin k → X ⊕ Fin k := fun i => f (.inr i)
  have sub : univ.image f ⊆ insert (f (.inl x)) (univ.image F) := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    cases z with
    | inl z =>
      obtain ⟨E, p, _⟩ := (h z x).1
      exact mem_insert.mpr (.inl (p.collapsed f fun i => hf i (mem_univ i)))
    | inr i => exact mem_insert.mpr (.inr (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
  have size := (card_le_card sub).trans (card_insert_le _ _)
  have hidden : (univ.image F).card ≤ k := by simpa using card_image_le (s := univ) (f := F)
  rw [Fintype.card_sum, Fintype.card_fin, card_univ, Fintype.card_fin] at hc
  omega

end
end Recover
