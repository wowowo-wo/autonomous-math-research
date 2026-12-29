import Hierarchy.Hood
import Hierarchy.Prefix
import Hierarchy.Retain
import Hierarchy.Cut

/-!
# The cut used at a single price scale

The rows remain fixed while the working region shrinks. A small loss in
two disjoint sets is forbidden, even if the sets are disconnected.
-/

namespace Hierarchy
variable {V ι : Type*} [DecidableEq V] [Fintype ι]

def Separated (c : V → ℝ) (w : ι → ℝ) (H : ι → V → Finset V) (W : Finset V)
    (q : ℝ) : Prop :=
  ∀ U ⊆ W, ∀ T ⊆ W, Disjoint U T → ∀ x ∈ U, ∀ y ∈ T,
    q/8 ≤ loss c w H x U ∨ q/8 ≤ loss c w H y T

def LightLoss (c : V → ℝ) (w : ι → ℝ) (H : ι → V → Finset V) (q : ℝ)
    (U : Finset V) : Prop := ∃ x ∈ U, loss c w H x U < q/8

variable {c : V → ℝ} {w : ι → ℝ} {H : ι → V → Finset V} {W U T : Finset V}
  {q : ℝ} {G : SimpleGraph V}

theorem Separated.overlap (inv : Separated c w H W q) (u : U ⊆ W) (t : T ⊆ W)
    (a : LightLoss c w H q U) (b : LightLoss c w H q T) : ¬ Disjoint U T := by
  obtain ⟨x,xu,hx⟩ := a
  obtain ⟨y,yt,hy⟩ := b
  intro d
  exact (inv U u T t d x xu y yt).elim hx.not_ge hy.not_ge

omit [DecidableEq V] in
theorem price_mono_pos {c : V → ℝ} (hc : ∀ x, 0 < c x) (ut : U ⊆ T) :
    price c U ≤ price c T :=
  Finset.sum_le_sum_of_subset_of_nonneg ut (fun x _ _ => (hc x).le)

theorem scale_step (hc : ∀ x, 0 < c x) (hq : 0 < q) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (inv : Separated c w H W q)
    (row : ∀ i, ∀ U ⊆ W, U.Nonempty → Together G U → ∃ v ∈ U, ∀ x ∈ U, v ∈ H i x) :
    ∃ S ⊆ W, price c S ≤ 13*q ∧
      ∀ U, Piece G (W \ S) U → LightLoss c w H q U →
        price c S ≤ 12*q ∧ Separated c w H U (2*q) ∧
        ∀ x ∈ U, 3*q/4 ≤ loss c w H x ∅ := by
  classical
  by_cases all : ∀ S ⊆ W, price c S ≤ 13*q →
      ∃ U, Piece G (W \ S) U ∧ LightLoss c w H q U
  case neg =>
    push Not at all
    obtain ⟨S,sw,b,no⟩ := all
    exact ⟨S,sw,b,fun U p l => (no U p l).elim⟩
  have select (S : Finset V) : ∃ U, S ⊆ W → price c S ≤ 13*q →
      Piece G (W \ S) U ∧ LightLoss c w H q U := by
    by_cases a : S ⊆ W ∧ price c S ≤ 13*q
    · obtain ⟨U,u⟩ := all S a.1 a.2
      exact ⟨U,fun _ _ => u⟩
    exact ⟨∅,fun x y => (a ⟨x,y⟩).elim⟩
  choose F pick using select
  have basic (S) (sw : S ⊆ W) (b : price c S ≤ 13*q) :
      F S ⊆ W ∧ Disjoint (F S) S := by
    have h := (pick S sw b).1.sub
    exact ⟨h.trans Finset.sdiff_subset,Finset.disjoint_left.mpr fun _ a => (Finset.mem_sdiff.mp (h a)).2⟩
  have nest (Y R) (yw : Y ⊆ W) (rw : R ⊆ W)
      (by' : price c Y ≤ 13*q) (br : price c R ≤ 13*q) (d : Disjoint (F Y) R) :
      F Y ⊆ F R := by
    obtain ⟨py,ly⟩ := pick Y yw by'
    obtain ⟨pr,lr⟩ := pick R rw br
    have a := (basic Y yw by').1
    exact pr.nest py.joined (fun _ h => Finset.mem_sdiff.mpr ⟨a h,Finset.disjoint_left.mp d h⟩)
      (inv.overlap (basic R rw br).1 a lr ly)
  have chunks (i : ι) := prefixCut W c q F (H i) hc hq
    (fun S sw b => ⟨(pick S sw (by linarith)).1.ne,basic S sw (by linarith)⟩)
    (fun Y R yr rw br => nest R Y rw (yr.trans rw) (by linarith)
      ((price_mono_pos hc yr).trans (by linarith)) ((basic R rw (by linarith)).2.mono_right yr))
    (fun S sw b => row i (F S) (basic S sw (by linarith)).1
      (pick S sw (by linarith)).1.ne (pick S sw (by linarith)).1.joined)
  choose Q qs qq pp using chunks
  choose p hp pw pre using pp
  obtain ⟨R,rw,br,retain⟩ := roundCuts_of_nbr W c q F (hood G W) w Q
    (fun x => (hc x).le) hq hw hw1 (fun i => ⟨qs i,qq i⟩) basic nest
    (sub_hood G W) (hood_union G W) (hood_sub G W)
    (fun S sw b => (pick S sw b).1.boundary)
    (fun S sw b _ _ d => (pick S sw b).1.joined.side (basic S sw b).1 d)
  have b' : price c R ≤ 13*q := by linarith
  obtain ⟨cost,new⟩ := retainedLoss W (F R) c q w H p (fun i => F (Q i))
    hc hq hw hw1 (basic R rw b').1 hp pw pre retain
  refine ⟨R,rw,b',fun U piece light => ?_⟩
  have same := piece.eq_of_hit (pick R rw b').1 (inv.overlap
    (piece.sub.trans Finset.sdiff_subset) (basic R rw b').1 light (pick R rw b').2)
  rw [same]
  exact ⟨br,new,cost⟩

end Hierarchy
