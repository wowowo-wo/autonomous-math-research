import ComponentCosts.Circuit
import ComponentCosts.Incidence
import ComponentCosts.Geometry
import ComponentCosts.Frame
import Mathlib.Tactic.DeriveFintype

/-! A shared configuration for all gates in a finite circuit. -/

namespace ComponentCosts

open Module

inductive Label (ι : Type)
  | x | y | o | j
  | data (i : ι)
  | slope (i : ι)
  | topPt (i : ι)
  | vertical (i : ι)
  deriving Fintype

namespace Label

variable {ι : Type} (F : Circuit ι)

instance [Finite ι] : Finite (Label ι) := by
  let := Fintype.ofFinite ι
  infer_instance

instance : Nonempty (Label ι) := ⟨x⟩

inductive Free : Label ι → Label ι → Label ι → Prop
  | xy : Free x y y
  | oBase : Free o x y
  | iO : Free (data F.one) o o
  | jO : Free j o o
  | jY : Free j y y
  | input (a : ι) : Free (data a) x y

inductive Line : Label ι → Label ι → Label ι → Prop
  | unit : Line y o j
  | input (a : ι) : Line x o (data a)
  | slope₁ (a : ι) : Line x y (slope a)
  | slope₂ (a : ι) : Line j (data a) (slope a)
  | tip₁ (a : ι) : Line (data a) y (topPt a)
  | tip₂ (a : ι) : Line j x (topPt a)
  | vert₁ (a : ι) : Line y o (vertical a)
  | vert₂ (a : ι) : Line (data a) (slope F.one) (vertical a)
  | plus {a b c : ι} (h : F.plus a b c) : Line (topPt a) (slope b) (data c)
  | times {a b c : ι} (h : F.times a b c) : Line (vertical b) (slope a) (data c)
  | check {a b : ι} (h : F.check a b) : Line (data a) y (data b)

def diagram : Tests (Label ι) := ⟨Free F, Line F⟩

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

def place (m : ι → End K E) : Label ι → Submodule K (E × E × E)
  | x => X K E
  | y => Y K E
  | o => O K E
  | j => vert 1
  | data a => wire (m a)
  | slope a => dir (m a)
  | topPt a => tip (m a)
  | vertical a => vert (m a)

variable {F} [FiniteDimensional K E] {m : ι → End K E} {e : ℕ}

theorem place_valid (h : Solves F e m) :
    Valid (diagram F) (finrank K E) e (place m) := by
  obtain ⟨hone,hplus,htimes,hcheck⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro a
    cases a with
    | x => exact dim_X
    | y => exact dim_Y
    | o => exact dim_O
    | j => exact dim_vert
    | data _ => exact dim_wire
    | slope _ => exact dim_dir
    | topPt _ => exact dim_tip
    | vertical _ => exact dim_vert
  · intro a b c ht
    change Free F a b c at ht
    rw [Submodule.disjoint_def]
    rintro ⟨u,v,w⟩ hp hq
    cases ht <;> simp [place,hone] at hp hq <;> simp_all
  · intro a b c ht
    change Line F a b c at ht
    suffices Col (place m a) (place m b) (place m c) ∨
        finrank K ↥(place m a ⊔ place m b ⊔ place m c) ≤ 2 * finrank K E + e by
      exact this.elim (fun h => Nat.le_trans h (Nat.le_add_right _ _)) id
    cases ht with
    | unit =>
      left
      apply colYO.mpr
      rintro ⟨u,v,w⟩ hp
      exact mem_YO.mpr (mem_vert.mp hp).1
    | input a =>
      left
      apply colXO.mpr
      rintro ⟨u,v,w⟩ hp
      exact mem_XO.mpr (mem_wire.mp hp).2
    | slope₁ a => exact .inl (((getDir (A := m a) (P := dir (m a)) dim_dir).mpr rfl).1)
    | slope₂ a => exact .inl (((getDir (A := m a) (P := dir (m a)) dim_dir).mpr rfl).2)
    | tip₁ a => exact .inl (((getTip (A := m a) (P := tip (m a)) dim_tip).mpr rfl).1)
    | tip₂ a => exact .inl (((getTip (A := m a) (P := tip (m a)) dim_tip).mpr rfl).2)
    | vert₁ a => exact .inl (((getVert (A := m a) (P := vert (m a)) dim_vert).mpr rfl).1)
    | vert₂ a =>
      left
      simp only [place,hone]
      exact ((getVert (A := m a) (P := vert (m a)) dim_vert).mpr rfl).2
    | plus h => exact .inl (getAdd.mpr (hplus _ _ _ h))
    | times h => exact .inl (getMul.mpr (htimes _ _ _ h))
    | check h => exact .inr (errorEq.trans (Nat.add_le_add_left (hcheck _ _ h) _))

theorem readData {V : Label ι → Submodule K (E × E × E)}
    (h : Valid (diagram F) (finrank K E) 0 V)
    (hx : V x = X K E) (hy : V y = Y K E) (ho : V o = O K E)
    (hi : V (data F.one) = wire 1) (hj : V j = vert 1) :
    ∃ m : ι → End K E, Solves F 0 m := by
  have line {a b c} (t : Line F a b c) : Col (V a) (V b) (V c) := h.2.2 _ _ _ t
  have excl {a b c} (t : Free F a b c) := h.2.1 _ _ _ t
  have inputs (a : ι) : ∃ A : End K E, V (data a) = wire A := by
    apply getWire (h.1 _)
    · rw [← hx,← hy]
      exact excl (.input a)
    · rw [← hx,← ho]
      exact line (.input a)
  choose m hm using inputs
  have hone : m F.one = 1 := by
    apply getEq.mp
    rw [← hm,hi]
    exact colWireY.mpr le_sup_left
  have hs (a : ι) : V (slope a) = dir (m a) := by
    apply (getDir (h.1 _)).mp
    rw [← hx,← hy,← hj,← hm]
    exact ⟨line (.slope₁ a),line (.slope₂ a)⟩
  have ht (a : ι) : V (topPt a) = tip (m a) := by
    apply (getTip (h.1 _)).mp
    rw [← hx,← hy,← hj,← hm]
    exact ⟨line (.tip₁ a),line (.tip₂ a)⟩
  have hv (a : ι) : V (vertical a) = vert (m a) := by
    apply (getVert (h.1 _)).mp
    have hd : V (slope F.one) = dir 1 := by rw [hs,hone]
    rw [← hy,← ho,← hd,← hm]
    exact ⟨line (.vert₁ a),line (.vert₂ a)⟩
  refine ⟨m,hone,?_,?_,?_⟩
  · intro a b c hab
    apply getAdd.mp
    rw [← ht,← hs,← hm]
    exact line (.plus hab)
  · intro a b c hab
    apply getMul.mp
    rw [← hv,← hs,← hm]
    exact line (.times hab)
  · intro a b hab
    have he : m b = m a := by
      apply getEq.mp
      rw [← hm a,← hm b,← hy]
      exact line (.check hab)
    rw [he, sub_self, LinearMap.range_zero, Submodule.finrank_eq_zero.mpr rfl]

theorem decode {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {d : ℕ} (he : finrank K E = d) (hw : finrank K W = 3 * d)
    {V : Label ι → Submodule K W} (h : Valid (diagram F) d 0 V) :
    ∃ m : ι → End K E, Solves F 0 m := by
  have free {a b c} (t : Free F a b c) := h.2.1 _ _ _ t
  have sep {a b} (t : Free F a b b) : Disjoint (V a) (V b) := by
    simpa using free t
  have xo : Disjoint (V x) (V o) := ((free .oBase).mono_right le_sup_left).symm
  have yo : Disjoint (V y) (V o) := ((free .oBase).mono_right le_sup_right).symm
  have li : V (data F.one) ≤ V x ⊔ V o :=
    (dimensionLine (h.1 _) (h.1 _) xo).mp (h.2.2 _ _ _ (Line.input (F := F) F.one))
  have lj : V j ≤ V y ⊔ V o :=
    (dimensionLine (h.1 _) (h.1 _) yo).mp (h.2.2 _ _ _ (Line.unit (F := F)))
  obtain ⟨g,a,b,c,i,j'⟩ := normalizeFrame he hw (V x) (V y) (V o) (V (data F.one)) (V j)
    (h.1 _) (h.1 _) (h.1 _) (h.1 _) (h.1 _) (sep .xy) (free .oBase)
    ((free (.input F.one)).mono_right le_sup_left) (sep .iO) (sep .jY) (sep .jO) li lj
  subst d
  exact readData (valid_map g.toLinearMap g.injective h) a b c i j'

end Label
end ComponentCosts
