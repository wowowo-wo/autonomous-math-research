import Hierarchy.Join
/-! Rows restricted to the reachable vertices of a remaining graph. -/
namespace Hierarchy
open Finset
variable {V : Type*} (G : SimpleGraph V)

noncomputable def cell (W : Finset V) (x : V) : Finset V := by
  classical
  exact W.filter (Route G W x)

variable {G} {A B N W U : Finset V} {x y : V}
theorem cell_mem : y ∈ cell G W x ↔ Route G W x y := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun p => mem_filter.mpr ⟨p.right,p⟩⟩

theorem cell_sub (G : SimpleGraph V) (W : Finset V) (x : V) : cell G W x ⊆ W :=
  fun _ h => (cell_mem.mp h).right

theorem cell_mono (h : A ⊆ B) (G : SimpleGraph V) (x : V) : cell G A x ⊆ cell G B x :=
  fun _ a => cell_mem.mpr ((cell_mem.mp a).mono h)

theorem cell_off (G : SimpleGraph V) (h : x ∉ W) : cell G W x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ a => h (cell_mem.mp a).left

theorem Piece.cell_eq (h : Piece G N U) (hx : x ∈ U) : cell G N x = U :=
  Subset.antisymm (fun _ a => h.closed.follow hx (cell_mem.mp a))
    fun y hy => cell_mem.mpr ((h.joined x hx y hy).mono h.sub)

theorem cell_piece (G : SimpleGraph V) (h : x ∈ W) : Piece G W (cell G W x) := by
  obtain ⟨U,u,hx⟩ := exists_piece G h
  rwa [u.cell_eq hx]

theorem cell_agree (h : A ⊆ B) (hc : ClosedIn G B A) (hx : x ∈ A) :
    cell G B x = cell G A x := by
  refine Subset.antisymm ?_ (cell_mono h G x)
  exact fun _ a => cell_mem.mpr
    (follow_in_piece hc hx (cell_mem.mp a) (Subset.refl _) (fun _ _ b => b))

theorem cell_conflict (h : ¬Disjoint (cell G W x) (cell G W y)) : y ∈ cell G W x := by
  obtain ⟨z,a,b⟩ := not_disjoint_iff.mp h
  exact cell_mem.mpr ((cell_mem.mp a).trans (cell_mem.mp b).symm)

variable [DecidableEq V]
variable (G) (L : V → Finset V) (w c : V → ℝ)
noncomputable def kept (W : Finset V) (x : V) := L x ∩ cell G W x

noncomputable def mass (W : Finset V) : ℝ :=
  ∑ x ∈ W, w x * price c (kept G L W x)

def Covers (N : Finset V) : Prop :=
  ∀ x ∈ N, 0 < w x → ∀ y ∈ N, 0 < w y → ¬ Route G (N \ (L x ∩ L y)) x y

def Light (w : V → ℝ) (W : Finset V) (t : ℝ) : Prop :=
  ∀ U, Piece G W U → price w U ≤ t

/-- A test can use one row on any union of remaining components. -/
def Test (W S : Finset V) : Prop :=
  ∃ z, S ⊆ L z ∧ ∀ i ∈ S, ∀ j ∈ L z, Route G W i j → j ∈ S

def Stable (N W : Finset V) : Prop :=
  ∀ S ⊆ W, Test G L W S → mass G L w c W - mass G L w c (W \ S) ≤ price w N * price c S

omit [DecidableEq V] in
theorem price_mono {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) (h : A ⊆ B) :
    price d A ≤ price d B := sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hd i)

omit [DecidableEq V] in
theorem price_nn {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) (A : Finset V) :
    0 ≤ price d A := sum_nonneg fun i _ => hd i

theorem mass_extend (h : A ⊆ B) :
    mass G L w c A = ∑ x ∈ B, w x * price c (kept G L A x) := by
  apply sum_subset h
  intro i _ hi
  simp [kept, cell_off G hi, price]

theorem mass_nn (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (N : Finset V) :
    0 ≤ mass G L w c N :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (price_nn hc _)

theorem mass_mono (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (h : A ⊆ B) :
    mass G L w c A ≤ mass G L w c B := by
  rw [mass_extend G L w c h]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (price_mono hc (inter_subset_inter (Subset.refl _) (cell_mono h G x))) (hw x)

end Hierarchy
