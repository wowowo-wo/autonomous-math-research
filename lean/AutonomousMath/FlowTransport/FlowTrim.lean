import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
Removing singleton cuts in finite weighted graphs.

Distances are functions so that the terminal metric can vary independently
of the ambient type. Edges are indexed once each, with an arbitrary ordering
of the two endpoints. We use the infimum of extension costs. The argument
works directly with lower bounds and does not require an optimizer.
-/
namespace FlowTrim
noncomputable section

abbrev DistFn (X : Type*) := X → X → ℝ

structure IsPseudo {X : Type*} (d : DistFn X) : Prop where
  refl : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {A V E X Y : Type*}

theorem IsPseudo.pull {d : DistFn X} (h : IsPseudo d) (f : Y → X) :
    IsPseudo (fun x y => d (f x) (f y)) :=
  ⟨fun _ => h.refl _, fun _ _ => h.nonneg _ _, fun _ _ => h.symm _ _,
   fun _ _ _ => h.triangle _ _ _⟩

theorem IsPseudo.add {d r : DistFn X} (h : IsPseudo d) (k : IsPseudo r) :
    IsPseudo (fun x y => d x y + r x y) := by
  refine ⟨fun x => by rw [h.refl, k.refl, add_zero],
    fun x y => add_nonneg (h.nonneg x y) (k.nonneg x y),
    fun x y => by rw [h.symm x y, k.symm x y], ?_⟩
  intro x y z
  linarith only [h.triangle x y z, k.triangle x y z]

theorem IsPseudo.scale {d : DistFn X} (h : IsPseudo d) {t : ℝ} (ht : 0 ≤ t) :
    IsPseudo (fun x y => t * d x y) := by
  refine ⟨fun x => by rw [h.refl, mul_zero], fun x y => mul_nonneg ht (h.nonneg x y),
    fun x y => by rw [h.symm x y], ?_⟩
  intro x y z
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.triangle x y z) ht

def line (g : X → ℝ) : DistFn X := fun u v => |g u - g v|

theorem line_pseudo (g : X → ℝ) : IsPseudo (line g) :=
  ⟨fun x => by simp [line], fun _ _ => abs_nonneg _,
   fun _ _ => abs_sub_comm _ _, fun _ _ _ => abs_sub_le _ _ _⟩

/-- Distance to the collapsed ball and depth inside it. -/
def outer (d : DistFn X) (a : X) (l : ℝ) (x : X) := max (d a x - l) 0
def depth (d : DistFn X) (a : X) (l : ℝ) (x : X) := max (l - d a x) 0

def collapse (d : DistFn X) (a : X) (l : ℝ) : DistFn X :=
  fun x y => min (d x y) (outer d a l x + outer d a l y)

lemma outer_le {d : DistFn X} (h : IsPseudo d) (a : X) (l : ℝ) (x y : X) :
    outer d a l y ≤ outer d a l x + d x y := by
  unfold outer
  refine max_le ?_ (add_nonneg (le_max_right _ _) (h.nonneg _ _))
  linarith only [le_max_left (d a x - l) 0, h.triangle a x y]

/-- The two possible shortcuts in the triangle inequality are controlled
by the one-sided Lipschitz inequalities for distance to the ball. -/
theorem collapse_pseudo {d : DistFn X} (h : IsPseudo d) (a : X) (l : ℝ) :
    IsPseudo (collapse d a l) := by
  have ho (u : X) : 0 ≤ outer d a l u := le_max_right _ _
  unfold collapse
  refine ⟨fun x => by rw [h.refl, min_eq_left (add_nonneg (ho x) (ho x))],
    fun x y => le_min (h.nonneg x y) (add_nonneg (ho x) (ho y)),
    fun x y => by rw [h.symm x y, add_comm (outer d a l x)], ?_⟩
  intro x y z
  have direct := min_le_left (d x z) (outer d a l x + outer d a l z)
  have via := min_le_right (d x z) (outer d a l x + outer d a l z)
  rcases min_choice (d x y) (outer d a l x + outer d a l y) with h₁|h₁ <;>
    rcases min_choice (d y z) (outer d a l y + outer d a l z) with h₂|h₂ <;>
      rw [h₁, h₂]
  · exact direct.trans (h.triangle x y z)
  · linarith only [via, outer_le h a l y x, h.symm x y]
  · linarith only [via, outer_le h a l y z]
  · linarith only [via, ho y]

private lemma depth_difference {d : DistFn X} (h : IsPseudo d) (a : X) (l : ℝ) (x y : X) :
    collapse d a l x y + (depth d a l x - depth d a l y) ≤ d x y := by
  have direct : collapse d a l x y ≤ d x y := min_le_left _ _
  have via : collapse d a l x y ≤ outer d a l x + outer d a l y := min_le_right _ _
  unfold depth
  rcases le_total l (d a x) with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    linarith only [direct, le_max_right (l - d a y) 0]
  unfold outer at via
  rw [max_eq_right (sub_nonpos.mpr hx)] at via
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total l (d a y) with hy | hy
  · rw [max_eq_left (sub_nonneg.mpr hy)] at via
    linarith only [via, le_max_right (l - d a y) 0, h.triangle a x y]
  · rw [max_eq_right (sub_nonpos.mpr hy)] at via
    linarith only [via, le_max_left (l - d a y) 0, h.triangle a x y]

theorem collapse_saving {d : DistFn X} (h : IsPseudo d) (a : X) (l : ℝ) (x y : X) :
    collapse d a l x y + line (depth d a l) x y ≤ d x y := by
  unfold line
  rw [add_comm, ← le_sub_iff_add_le, abs_le]
  constructor
  · linarith only [depth_difference h a l y x, h.symm y x, (collapse_pseudo h a l).symm y x]
  · linarith only [depth_difference h a l x y]

open Classical in
/-- Value one on pairs with exactly one endpoint at a, zero elsewhere. -/
def flag (a x : A) : ℝ := if x = a then 1 else 0

def cut (a : A) : DistFn A := line (flag a)

theorem cut_pseudo (a : A) : IsPseudo (cut a) := line_pseudo _

def trim (q : DistFn A) (a : A) (l : ℝ) : DistFn A :=
  fun x y => q x y - l * cut a x y

def halfSlack (q : DistFn A) (a b c : A) := (q a b + q a c - q b c) / 2

/-- A witness for the minimum over ordered pairs of distinct other terminals. -/
structure IsLeg (q : DistFn A) (a : A) (l : ℝ) : Prop where
  lower : ∀ b c, b ≠ a → c ≠ a → b ≠ c → l ≤ halfSlack q a b c
  attains : ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ l = halfSlack q a b c

lemma other_pair [Fintype A] (hk : 3 ≤ Fintype.card A) (a : A) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  classical
  have hh : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp hh
  exact ⟨b,c,(Finset.mem_erase.mp hb).1,(Finset.mem_erase.mp hc).1,hbc⟩

lemma exists_leg [Fintype A] (hk : 3 ≤ Fintype.card A) (q : DistFn A) (a : A) :
    ∃ l, IsLeg q a l := by
  classical
  let s := Finset.univ.filter (fun p : A × A => p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2)
  obtain ⟨b,c,hb,hc,hbc⟩ := other_pair hk a
  have hs : s.Nonempty := ⟨(b,c), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hc,hbc⟩⟩
  obtain ⟨⟨x,y⟩,hxy,hmin⟩ := Finset.exists_min_image s
    (fun p => halfSlack q a p.1 p.2) hs
  obtain ⟨hx,hy,hne⟩ := (Finset.mem_filter.mp hxy).2
  refine ⟨halfSlack q a x y, ⟨?_, ⟨x,y,hx,hy,hne,rfl⟩⟩⟩
  intro i j hi hj hij
  exact hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj,hij⟩)

def leg [Fintype A] (hk : 3 ≤ Fintype.card A) (q : DistFn A) (a : A) :=
  (exists_leg hk q a).choose

theorem leg_spec [Fintype A] (hk : 3 ≤ Fintype.card A) (q : DistFn A) (a : A) :
    IsLeg q a (leg hk q a) := (exists_leg hk q a).choose_spec

variable {q : DistFn A} {a : A} {l : ℝ}

lemma IsLeg.nonneg (hl : IsLeg q a l) (h : IsPseudo q) : 0 ≤ l := by
  obtain ⟨b,c,_,_,_,he⟩ := hl.attains
  unfold halfSlack at he
  linarith only [he, h.triangle b a c, h.symm b a]

lemma IsLeg.bound (hl : IsLeg q a l) (h : IsPseudo q) {b : A} (hb : b ≠ a) :
    l ≤ q a b := by
  obtain ⟨x,y,hx,hy,hxy,_⟩ := hl.attains
  obtain ⟨c,hc,hbc⟩ : ∃ c, c ≠ a ∧ b ≠ c := by
    by_cases hbx : b = x
    · exact ⟨y,hy,hbx ▸ hxy⟩
    · exact ⟨x,hx,hbx⟩
  have ht := hl.lower b c hb hc hbc
  unfold halfSlack at ht
  linarith only [ht, h.triangle a b c]

lemma depth_terminal (hl : IsLeg q a l) (h : IsPseudo q) (x : A) :
    depth q a l x = l * flag a x := by
  classical
  by_cases hx : x = a
  · subst x
    simp [depth, flag, h.refl, max_eq_left (hl.nonneg h)]
  · simp [depth, flag, hx, max_eq_right (sub_nonpos.mpr (hl.bound h hx))]

lemma collapse_root (hl : IsLeg q a l) (h : IsPseudo q) (y : A) :
    collapse q a l a y = trim q a l a y := by
  classical
  by_cases hy : y = a
  · subst y
    simp [trim, cut, line, (collapse_pseudo h a l).refl, h.refl]
  · have h₀ := hl.nonneg h
    have hy' := hl.bound h hy
    unfold collapse outer
    rw [h.refl, max_eq_right (sub_nonpos.mpr h₀), zero_add,
      max_eq_left (sub_nonneg.mpr hy'), min_eq_right (sub_le_self _ h₀)]
    simp [trim, cut, line, flag, hy]

theorem collapse_terminal (hl : IsLeg q a l) (h : IsPseudo q) :
    collapse q a l = trim q a l := by
  classical
  funext x y
  by_cases hx : x = a
  · subst x
    exact collapse_root hl h y
  by_cases hy : y = a
  · subst y
    rw [(collapse_pseudo h a l).symm, collapse_root hl h x]
    unfold trim
    rw [h.symm a x, (cut_pseudo a).symm a x]
  by_cases hxy : x = y
  · subst y
    simp [trim, cut, line, (collapse_pseudo h a l).refl, h.refl]
  have ht := hl.lower x y hx hy hxy
  unfold halfSlack at ht
  have le : q x y ≤ outer q a l x + outer q a l y := by
    unfold outer
    linarith only [ht, le_max_left (q a x - l) 0, le_max_left (q a y - l) 0]
  unfold collapse
  rw [min_eq_left le]
  simp [trim, cut, line, flag, hx, hy]

theorem trim_pseudo (hl : IsLeg q a l) (h : IsPseudo q) : IsPseudo (trim q a l) :=
  collapse_terminal hl h ▸ collapse_pseudo h a l

/-- A finite family of nonnegatively weighted edges. The ambient type may be
infinite, since finiteness of the vertex set is not needed in this bound. -/
structure Network (A V E : Type*) where
  terminal : A → V
  inj : Function.Injective terminal
  left : E → V
  right : E → V
  cap : E → ℝ
  cap_nonneg : ∀ e, 0 ≤ cap e

namespace Network

variable (G : Network A V E)

def Extends (q : DistFn A) (d : DistFn V) :=
  IsPseudo d ∧ ∀ x y, d (G.terminal x) (G.terminal y) = q x y

theorem collapse_extends (hl : IsLeg q a l) (h : IsPseudo q)
    {d : DistFn V} (hd : G.Extends q d) :
    G.Extends (trim q a l) (collapse d (G.terminal a) l) := by
  refine ⟨collapse_pseudo hd.1 _ _, ?_⟩
  intro x y
  rw [← collapse_terminal hl h]
  simp only [collapse, outer, hd.2]

theorem depth_extends (hl : IsLeg q a l) (h : IsPseudo q)
    {d : DistFn V} (hd : G.Extends q d) :
    G.Extends (fun x y => l * cut a x y) (line (depth d (G.terminal a) l)) := by
  refine ⟨line_pseudo _, ?_⟩
  have eq (x : A) : depth d (G.terminal a) l (G.terminal x) = l * flag a x := by
    unfold depth
    rw [hd.2]
    exact depth_terminal hl h x
  intro x y
  simp only [cut, line, eq, ← mul_sub, abs_mul, abs_of_nonneg (hl.nonneg h)]

variable [Fintype E]

def cost (d : DistFn V) : ℝ := ∑ e : E, G.cap e * d (G.left e) (G.right e)

lemma cost_nonneg {d : DistFn V} (h : IsPseudo d) : 0 ≤ G.cost d :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G.cap_nonneg e) (h.nonneg _ _)

lemma cost_scale (d : DistFn V) (t : ℝ) :
    G.cost (fun x y => t * d x y) = t * G.cost d := by
  unfold cost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _

lemma cost_add (d r : DistFn V) :
    G.cost (fun x y => d x y + r x y) = G.cost d + G.cost r := by
  simp only [cost, mul_add, Finset.sum_add_distrib]

lemma cost_mono {d r : DistFn V} (h : ∀ x y, d x y ≤ r x y) : G.cost d ≤ G.cost r :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h _ _) (G.cap_nonneg e)

def costs (q : DistFn A) : Set ℝ := {t | ∃ d, G.Extends q d ∧ G.cost d = t}

def phi (q : DistFn A) : ℝ := sInf (G.costs q)

lemma costs_nonempty (a : A) (h : IsPseudo q) : (G.costs q).Nonempty := by
  let _ : Nonempty A := ⟨a⟩
  let r := Function.invFun G.terminal
  have hr : Function.LeftInverse r G.terminal := Function.leftInverse_invFun G.inj
  refine ⟨_, (fun x y => q (r x) (r y)), ⟨h.pull r, ?_⟩, rfl⟩
  intro x y
  dsimp
  rw [hr x, hr y]

theorem phi_le_cost {d : DistFn V} (hd : G.Extends q d) : G.phi q ≤ G.cost d := by
  have hb : BddBelow (G.costs q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact G.cost_nonneg hr.1
  exact csInf_le hb ⟨d,hd,rfl⟩

theorem le_phi (a : A) (h : IsPseudo q) {t : ℝ}
    (hc : ∀ d, G.Extends q d → t ≤ G.cost d) : t ≤ G.phi q := by
  apply le_csInf (G.costs_nonempty a h)
  rintro _ ⟨r,hr,rfl⟩
  exact hc r hr

/-- Whenever an extension of least cost is given, its cost equals the
infimum used here. This bridges the two descriptions of extension cost. -/
theorem phi_eq_of_minimum (a : A) (h : IsPseudo q) {d : DistFn V}
    (hd : G.Extends q d) (hmin : ∀ r, G.Extends q r → G.cost d ≤ G.cost r) :
    G.phi q = G.cost d :=
  le_antisymm (G.phi_le_cost hd) (G.le_phi a h hmin)

/-- Summing the pointwise saving weighted by capacities. -/
lemma split_cost (hl : IsLeg q a l) (h : IsPseudo q) (hp : 0 < l) :
    G.phi (trim q a l) + l * G.phi (cut a) ≤ G.phi q := by
  apply G.le_phi a h
  intro d hd
  let r := collapse d (G.terminal a) l
  let g := line (depth d (G.terminal a) l)
  have hr : G.Extends (trim q a l) r := G.collapse_extends hl h hd
  have hg : G.Extends (fun x y => l * cut a x y) g := G.depth_extends hl h hd
  have he : G.Extends (cut a) (fun x y => l⁻¹ * g x y) := by
    refine ⟨hg.1.scale (inv_nonneg.mpr hp.le), ?_⟩
    intro x y
    dsimp only
    rw [hg.2 x y]
    exact inv_mul_cancel_left₀ hp.ne' _
  have hh := G.phi_le_cost he
  rw [G.cost_scale] at hh
  have hu : l * G.phi (cut a) ≤ G.cost g := by
    calc
      _ ≤ l * (l⁻¹ * G.cost g) := mul_le_mul_of_nonneg_left hh hp.le
      _ = G.cost g := mul_inv_cancel_left₀ hp.ne' _
  calc
    _ ≤ G.cost r + G.cost g := add_le_add (G.phi_le_cost hr) hu
    _ = G.cost (fun x y => r x y + g x y) := (G.cost_add r g).symm
    _ ≤ G.cost d := G.cost_mono (collapse_saving hd.1 (G.terminal a) l)

/-- The infima can be added without choosing minimizing extensions. -/
lemma combine_cost (hl : IsLeg q a l) (h : IsPseudo q) (hp : 0 < l) :
    G.phi q ≤ G.phi (trim q a l) + l * G.phi (cut a) := by
  suffices hh : G.phi q - l * G.phi (cut a) ≤ G.phi (trim q a l) by
    exact sub_le_iff_le_add.mp hh
  apply G.le_phi a (trim_pseudo hl h)
  intro d hd
  have hc : (G.phi q - G.cost d) / l ≤ G.phi (cut a) := by
    apply G.le_phi a (cut_pseudo a)
    intro g hg
    have he : G.Extends q (fun x y => d x y + l * g x y) := by
      refine ⟨hd.1.add (hg.1.scale hp.le), ?_⟩
      intro x y
      dsimp only
      rw [hd.2 x y, hg.2 x y]
      exact sub_add_cancel _ _
    have hh := G.phi_le_cost he
    rw [G.cost_add, G.cost_scale] at hh
    rw [div_le_iff₀ hp]
    linarith only [hh]
  rw [div_le_iff₀ hp] at hc
  linarith only [hc]

theorem trim_equality (hl : IsLeg q a l) (h : IsPseudo q) :
    G.phi q = G.phi (trim q a l) + l * G.phi (cut a) := by
  rcases (hl.nonneg h).eq_or_lt with h0 | hp
  · subst l
    have ht : trim q a 0 = q := by funext x y; simp [trim]
    rw [ht, zero_mul, add_zero]
  exact le_antisymm (G.combine_cost hl h hp) (G.split_cost hl h hp)

theorem trimming [Fintype A] (hk : 3 ≤ Fintype.card A) (h : IsPseudo q) (a : A) :
    IsPseudo (trim q a (leg hk q a)) ∧
    G.phi q = G.phi (trim q a (leg hk q a)) + leg hk q a * G.phi (cut a) :=
  ⟨trim_pseudo (leg_spec hk q a) h, G.trim_equality (leg_spec hk q a) h⟩

end Network

/-- Demands are indexed by ordered pairs for convenience. Weight on one
orientation per unordered pair suffices. No positivity of the weights is
needed for the maximizer argument. -/
def pairing [Fintype A] (y q : DistFn A) : ℝ :=
  ∑ i : A, ∑ j : A, y i j * q i j

lemma pairing_scale [Fintype A] (y q : DistFn A) (t : ℝ) :
    pairing y (fun i j => t * q i j) = t * pairing y q := by
  simp only [pairing, Finset.mul_sum, mul_left_comm t]

lemma pairing_split [Fintype A] (y q : DistFn A) (a : A) (l : ℝ) :
    pairing y q = pairing y (trim q a l) + l * pairing y (cut a) := by
  rw [← pairing_scale]
  unfold pairing
  simp only [← Finset.sum_add_distrib, ← mul_add, trim, sub_add_cancel]

def Trimmed [Fintype A] (hk : 3 ≤ Fintype.card A) (q : DistFn A) : Prop :=
  ∀ a, leg hk q a = 0

lemma Trimmed.tight [Fintype A] {hk : 3 ≤ Fintype.card A} (ht : Trimmed hk q) (a : A) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ q a b + q a c = q b c := by
  obtain ⟨b,c,hb,hc,hbc,he⟩ := (leg_spec hk q a).attains
  refine ⟨b,c,hb,hc,hbc,?_⟩
  unfold halfSlack at he
  linarith only [he, ht a]

namespace Network

variable [Fintype A] [Fintype E] (G : Network A V E)

/-- A support bound on the cost-one ball gives the dual inequality for
every pseudometric. The intermediate scale also covers zero-cost extensions. -/
theorem dual_bound {M : ℝ} (hM : 0 < M) (a : A) (y : DistFn A)
    (hmax : ∀ r, IsPseudo r → G.phi r ≤ 1 → pairing y r ≤ M)
    (h : IsPseudo q) : pairing y q ≤ M * G.phi q := by
  rw [mul_comm M, ← div_le_iff₀ hM]
  apply G.le_phi a h
  intro d hd
  by_contra! hsmall
  let t := (G.cost d + pairing y q / M) / 2
  have hdt : G.cost d < t := by unfold t; linarith only [hsmall]
  have htq : t < pairing y q / M := by unfold t; linarith only [hsmall]
  have ht : 0 < t := lt_of_le_of_lt (G.cost_nonneg hd.1) hdt
  have hr : G.Extends (fun i j => t⁻¹ * q i j) (fun i j => t⁻¹ * d i j) :=
    ⟨hd.1.scale (inv_nonneg.mpr ht.le), fun i j => congrArg (t⁻¹ * ·) (hd.2 i j)⟩
  have hu : G.phi (fun i j => t⁻¹ * q i j) ≤ 1 := by
    apply (G.phi_le_cost hr).trans
    rw [G.cost_scale, inv_mul_le_iff₀ ht, mul_one]
    exact hdt.le
  have hh := hmax _ (h.scale (inv_nonneg.mpr ht.le)) hu
  rw [pairing_scale, inv_mul_le_iff₀ ht] at hh
  exact (not_lt_of_ge hh) ((lt_div_iff₀ hM).mp htq)

theorem maximizer_cost_one (a : A) (y : DistFn A) (h : IsPseudo q)
    (hunit : G.phi q ≤ 1)
    (hmax : ∀ r, IsPseudo r → G.phi r ≤ 1 → pairing y r ≤ pairing y q)
    (hpos : 0 < pairing y q) : G.phi q = 1 := by
  have hd := G.dual_bound hpos a y hmax h
  apply le_antisymm hunit
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hd) hpos

/-- If all singleton tests are strict for a supporting functional,
every metric on the exposed face is trimmed. -/
theorem trimmed_of_support (hk : 3 ≤ Fintype.card A) (y : DistFn A)
    (h : IsPseudo q) (hunit : G.phi q ≤ 1) {M : ℝ} (hM : 0 < M)
    (hatt : pairing y q = M)
    (hdual : ∀ r, IsPseudo r → pairing y r ≤ M * G.phi r)
    (hcut : ∀ a, pairing y (cut a) < M * G.phi (cut a)) :
    Trimmed hk q := by
  intro a
  let l := leg hk q a
  have hl : IsLeg q a l := leg_spec hk q a
  apply le_antisymm _ (hl.nonneg h)
  by_contra! hp
  have h₁ := hdual _ (trim_pseudo hl h)
  have h₂ := mul_lt_mul_of_pos_left (hcut a) hp
  have bad : M < M := by
    calc
      M = pairing y (trim q a l) + l * pairing y (cut a) :=
        hatt.symm.trans (pairing_split y q a l)
      _ < M * G.phi (trim q a l) + l * (M * G.phi (cut a)) := add_lt_add_of_le_of_lt h₁ h₂
      _ = M * G.phi q := by rw [G.trim_equality hl h, mul_add, mul_left_comm l]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hunit hM.le
      _ = M := mul_one _
  exact (lt_irrefl _) bad

/-- The greedy tests selected after all normalized singletons are trimmed.
Positivity of singleton costs is the condition needed to normalize them. -/
theorem maximizer_trimmed (hk : 3 ≤ Fintype.card A) (y : DistFn A)
    (h : IsPseudo q) (hunit : G.phi q ≤ 1)
    (hmax : ∀ r, IsPseudo r → G.phi r ≤ 1 → pairing y r ≤ pairing y q)
    (hgt : 1 < pairing y q)
    (hpos : ∀ a, 0 < G.phi (cut a))
    (hpass : ∀ a, pairing y (fun i j => (G.phi (cut a))⁻¹ * cut a i j) ≤ 1) :
    Trimmed hk q := by
  have hM : 0 < pairing y q := lt_trans zero_lt_one hgt
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z⟩ := hA
  refine G.trimmed_of_support hk y h hunit hM rfl
    (fun _ hr => G.dual_bound hM z y hmax hr) ?_
  intro b
  have he := hpass b
  rw [pairing_scale, inv_mul_le_iff₀ (hpos b), mul_one] at he
  exact lt_of_le_of_lt he (by simpa only [one_mul] using mul_lt_mul_of_pos_right hgt (hpos b))

/-- Paths in the underlying undirected graph, using positive-capacity edges. -/
inductive Linked (G : Network A V E) : V → V → Prop
  | refl (x : V) : Linked G x x
  | edge (e : E) (he : 0 < G.cap e) : Linked G (G.left e) (G.right e)
  | symm {x y : V} : Linked G x y → Linked G y x
  | trans {x y z : V} : Linked G x y → Linked G y z → Linked G x z

omit [Fintype A] in
lemma bound_along_path {x y : V} (hxy : G.Linked x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, IsPseudo d → d x y ≤ C * G.cost d := by
  induction hxy with
  | refl x =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro d hd
    rw [hd.refl, one_mul]
    exact G.cost_nonneg hd
  | edge e he =>
    refine ⟨(G.cap e)⁻¹, inv_pos.mpr he, ?_⟩
    intro d hd
    rw [le_inv_mul_iff₀ he]
    unfold cost
    exact Finset.single_le_sum (f := fun i => G.cap i * d (G.left i) (G.right i))
      (fun i _ => mul_nonneg (G.cap_nonneg i) (hd.nonneg _ _)) (Finset.mem_univ e)
  | symm _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨C,hC,fun d hd => (hd.symm _ _).le.trans (h d hd)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨C,hC,h₁⟩ := ih₁
    obtain ⟨D,hD,h₂⟩ := ih₂
    refine ⟨C+D,add_pos hC hD,?_⟩
    intro d hd
    rw [add_mul]
    exact (hd.triangle _ _ _).trans (add_le_add (h₁ d hd) (h₂ d hd))

omit [Fintype A] in
lemma cut_pos_of_linked {a b : A} (hb : b ≠ a) (hp : G.Linked (G.terminal a) (G.terminal b)) :
    0 < G.phi (cut a) := by
  classical
  obtain ⟨C,hC,h⟩ := G.bound_along_path hp
  apply lt_of_lt_of_le (inv_pos.mpr hC)
  apply G.le_phi a (cut_pseudo a)
  intro d hd
  have hc := h d hd.1
  rw [hd.2] at hc
  have he : cut a a b = 1 := by simp [cut, line, flag, hb]
  rw [he] at hc
  rw [← one_div, div_le_iff₀ hC, mul_comm]
  exact hc

/-- The initial normalized singleton tests and a strict gain over one suffice
when the terminals are joined by paths of positive-capacity edges. -/
theorem greedy_trimmed (hk : 3 ≤ Fintype.card A)
    (hc : ∀ a b, G.Linked (G.terminal a) (G.terminal b))
    (y : DistFn A) (h : IsPseudo q) (hunit : G.phi q ≤ 1)
    (hmax : ∀ r, IsPseudo r → G.phi r ≤ 1 → pairing y r ≤ pairing y q)
    (hgt : 1 < pairing y q)
    (hpass : ∀ a, pairing y (fun i j => (G.phi (cut a))⁻¹ * cut a i j) ≤ 1) :
    Trimmed hk q := by
  refine G.maximizer_trimmed hk y h hunit hmax hgt ?_ hpass
  intro a
  obtain ⟨b,_,hb,_⟩ := other_pair hk a
  exact G.cut_pos_of_linked hb (hc a b)

end Network

end
end FlowTrim

#print axioms FlowTrim.collapse_pseudo
#print axioms FlowTrim.collapse_saving
#print axioms FlowTrim.Network.collapse_extends
#print axioms FlowTrim.Network.depth_extends
#print axioms FlowTrim.Network.trimming
#print axioms FlowTrim.Network.maximizer_trimmed
#print axioms FlowTrim.Trimmed.tight
#print axioms FlowTrim.Network.greedy_trimmed
#print axioms FlowTrim.Network.cut_pos_of_linked
