import Rips.Homology
import Rips.Optimal

namespace Rips.Lower
noncomputable section

/-- The indexing category consists of the nonnegative reals. Values at negative
arguments are unused and no maps are required there. -/
structure Persistence (K : Type) [Field K] where
  obj : ℝ → Type
  [add : ∀ t, AddCommGroup (obj t)]
  [mod : ∀ t, Module K (obj t)]
  map : ∀ {s t}, 0 ≤ s → s ≤ t → obj s →ₗ[K] obj t
  refl : ∀ t (ht : 0 ≤ t), map ht le_rfl = LinearMap.id
  trans : ∀ {r s t} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t),
    (map (hr.trans hrs) hst).comp (map hr hrs) = map hr (hrs.trans hst)

attribute [instance] Persistence.add Persistence.mod

variable {K X : Type} [Field K]

def Persistence.Bounded (V : Persistence K) (M : ℕ) : Prop :=
  ∀ t, 0 ≤ t → Module.Finite K (V.obj t) ∧ Module.finrank K (V.obj t) ≤ M

private theorem shift (c t : ℝ) (hc : 1 ≤ c) (ht : 0 ≤ t) : t ≤ c*t :=
  le_mul_of_one_le_left ht hc

structure Interleaving (U V : Persistence K) (c : ℝ) where
  one : 1 ≤ c
  f : ∀ t, 0 ≤ t → U.obj t →ₗ[K] V.obj (c*t)
  g : ∀ t, 0 ≤ t → V.obj t →ₗ[K] U.obj (c*t)
  natural_f : ∀ {s t} (hs : 0 ≤ s) (h : s ≤ t),
    (f t (hs.trans h)).comp (U.map hs h) =
      (V.map (hs.trans (shift c s one hs))
        (mul_le_mul_of_nonneg_left h (zero_le_one.trans one))).comp (f s hs)
  natural_g : ∀ {s t} (hs : 0 ≤ s) (h : s ≤ t),
    (g t (hs.trans h)).comp (V.map hs h) =
      (U.map (hs.trans (shift c s one hs))
        (mul_le_mul_of_nonneg_left h (zero_le_one.trans one))).comp (g s hs)
  gf : ∀ t (ht : 0 ≤ t), (g (c*t) (ht.trans (shift c t one ht))).comp (f t ht) =
    U.map ht ((shift c t one ht).trans (shift c _ one (ht.trans (shift c t one ht))))
  fg : ∀ t (ht : 0 ≤ t), (f (c*t) (ht.trans (shift c t one ht))).comp (g t ht) =
    V.map ht ((shift c t one ht).trans (shift c _ one (ht.trans (shift c t one ht))))

theorem pushH_comp (K : Type) [Field K] (q : ℕ) {S T U : List X → Prop}
    (a : ∀ l, S l → T l) (b : ∀ l, T l → U l) :
    (pushH K q b).comp (pushH K q a) = pushH K q (fun l h => b l (a l h)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (chainBoundaries K q S).mkQ_surjective x
  rfl

theorem pushH_square (K : Type) [Field K] (q : ℕ) {S T U W : List X → Prop}
    (a : ∀ l, S l → T l) (b : ∀ l, T l → W l)
    (c : ∀ l, S l → U l) (d : ∀ l, U l → W l) :
    (pushH K q b).comp (pushH K q a) = (pushH K q d).comp (pushH K q c) :=
  (pushH_comp K q a b).trans (pushH_comp K q c d).symm

variable [LinearOrder X]

def persistent (K : Type) [Field K] (q : ℕ) {J : ℝ → Finset (Finset X)}
    (h : Monotone J) : Persistence K where
  obj t := Homology K q (tuples (J t))
  map _ e := pushH K q (tuples_mono (h e))
  refl t _ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (chainBoundaries K q (tuples (J t))).mkQ_surjective x
    rfl
  trans _ _ _ := pushH_comp K q _ _

theorem by_inclusions (K : Type) [Field K] (q : ℕ) {A B : ℝ → Finset (Finset X)}
    (ha : Monotone A) (hb : Monotone B) {c : ℝ} (hc : 1 ≤ c)
    (h : interleaves A B c) :
    Nonempty (Interleaving (persistent K q ha) (persistent K q hb) c) :=
  ⟨{ one := hc
     f := fun t ht => pushH K q (tuples_mono (h t ht).1)
     g := fun t ht => pushH K q (tuples_mono (h t ht).2)
     natural_f := fun _ _ => pushH_square K q _ _ _ _
     natural_g := fun _ _ => pushH_square K q _ _ _ _
     gf := fun _ _ => pushH_comp K q _ _
     fg := fun _ _ => pushH_comp K q _ _ }⟩

end
end Rips.Lower

namespace Rips.Lower
noncomputable section

theorem vr_mono (X : Type) [Fintype X] [MetricSpace X] : Monotone (vr X) := by
  intro s t h l hl
  obtain ⟨ne,a⟩ := (vr_iff _ _).mp hl
  exact (vr_iff _ _).mpr ⟨ne,fun x hx y hy => (a x hx y hy).trans h⟩

theorem intrinsic_mono (X : Type) [Fintype X] [MetricSpace X] : Monotone (intrinsic X) := by
  intro s t h l hl
  obtain ⟨ne,x,a⟩ := (intrinsic_iff _ _).mp hl
  exact (intrinsic_iff _ _).mpr ⟨ne,x,fun y hy => (a y hy).trans h⟩

theorem upper_persistence (X : Type) [Fintype X] [MetricSpace X] [Nonempty X] [LinearOrder X] :
    ∃ A H S, ∃ h : Approximation X A H S (factor (Fintype.card X)),
      ∀ (K : Type) [Field K] (q : ℕ),
      Nonempty (Interleaving (persistent K q (vr_mono X)) (persistent K q h.grow)
        (factor (Fintype.card X))) ∧
      Nonempty (Interleaving (persistent K q (intrinsic_mono X)) (persistent K q h.grow)
        (factor (Fintype.card X))) := by
  obtain ⟨A,H,S,h⟩ := approximation X
  exact ⟨A,H,S,h,fun K _ q => ⟨by_inclusions K q _ _ h.one h.rips,
    by_inclusions K q _ _ h.one h.cech⟩⟩

end
end Rips.Lower
