import CompletionSets.Transfer

/-! # Transferring all completions along the same correspondence -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

variable {Y Z : Type*}

def pull (s : Z → X) (d : Table X) : Table Z := fun a b => d (s a) (s b)

def Matches (r : ℝ) (s : Z → X) (t : Z → Y) (L U : Table X) (L' U' : Table Y) : Prop :=
  ∀ d, Fits L U d → ∃ q, Fits L' U' q ∧ Within (fun _ _ => r) (pull s d) (pull t q)

theorem Pseudo.pullback {p : Table X} (h : Pseudo p) (s : Z → X) : Pseudo (pull s p) where
  nn _ _ := h.nn _ _
  diag _ := h.diag _
  symm _ _ := h.symm _ _
  tri _ _ _ := h.tri _ _ _

variable {s : Z → X} {t : Z → Y} {L U : Table X} {L' U' : Table Y} {r : ℝ}

theorem descend {p : Table Z} (ht : Function.Surjective t) (h : Pseudo p)
    (B : Sharp L' U') (box : Between (pull t L') p (pull t U'))
    (pos : ∀ a b, t a ≠ t b → 0 < p a b) :
    ∃ q, Fits L' U' q ∧ pull t q = p := by
  choose g hg using ht
  have zero (a : Z) : p a (g (t a)) = 0 := by
    apply le_antisymm _ (h.nn _ _)
    apply (box _ _).2.trans
    simp only [pull,hg,B.top.1.diag,le_refl]
  refine ⟨pull g p,⟨⟨h.pullback g,?_⟩,?_⟩,?_⟩
  · intro x y diff
    exact pos _ _ (by simpa only [hg] using diff)
  · intro x y
    simpa only [pull,hg] using box (g x) (g y)
  funext x y
  change p (g (t x)) (g (t y)) = p x y
  have rev (a : Z) := (h.symm _ _).trans (zero a)
  linarith only [h.tri (g (t x)) x (g (t y)),h.tri x y (g (t y)),h.tri x (g (t x)) y,
    h.tri (g (t x)) (g (t y)) y,zero x,zero y,rev x,rev y]

theorem matched_endpoints (A : Sharp L U) (h : Matches r s t L U L' U') (x y : Z) :
    U (s x) (s y) ≤ U' (t x) (t y) + r ∧ L' (t x) (t y) ≤ L (s x) (s y) + r := by
  obtain ⟨q,f,c⟩ := h U A.top
  refine ⟨(c x y).1.trans (add_le_add_left (f.2 (t x) (t y)).2 _),?_⟩
  apply sub_le_iff_le_add.mp
  apply A.low
  intro d hd
  obtain ⟨z,g,cl⟩ := h d hd
  exact sub_le_iff_le_add.mpr ((g.2 _ _).1.trans (cl x y).2)

theorem matched (ht : Function.Surjective t) (A : Sharp L U) (B : Sharp L' U') (hr : 0 ≤ r)
    (lo : Within (fun _ _ => r) (pull s L) (pull t L'))
    (hi : Within (fun _ _ => r) (pull s U) (pull t U')) : Matches r s t L U L' U' := by
  intro d m
  let H := pull t U'
  let D := pull s d
  let f : Table Z := fun x y => D x y + r
  have metric : Pseudo H := B.top.1.toPseudo.pullback t
  have M : Pseudo D := m.1.toPseudo.pullback s
  have cap (x y : Z) : D x y ≤ H x y + r := (m.2 (s x) (s y)).2.trans (hi x y).1
  have charge : Charge H f := by
    refine ⟨metric,fun x y => add_nonneg (M.nn _ _) hr,fun x y => ?_,?_⟩
    · simp only [f,M.symm x y]
    intro a b e g
    unfold f
    linarith only [M.tri a b e,M.tri a e g,cap b e]
  have box : Between (pull t L') (via H f) H := by
    intro x y
    refine ⟨le_via (B.top.2 _ _).1 ?_,charge.direct _ _⟩
    intro a b
    have lower : L' (t a) (t b) ≤ f a b :=
      (lo a b).2.trans (add_le_add_left (m.2 _ _).1 _)
    exact (B.outer _ (t a) (t b) _).trans
      (add_le_add_left (add_le_add_right lower _) _)
  have close : Within (fun _ _ => r) D (via H f) := by
    intro x y
    refine ⟨sub_le_iff_le_add.mp (le_via (sub_le_iff_le_add.mpr (cap _ _)) ?_),charge.edge _ _⟩
    intro a b
    unfold paid f
    linarith only [M.tri x a b,M.tri x b y,cap x a,cap b y]
  have pos : ∀ x y, t x ≠ t y → 0 < via H f x y := by
    intro x y ne
    have strict : 0 < H x y := B.top.1.pos ne
    rcases hr.eq_or_lt with h|h
    · have q : 0 < U (s x) (s y) := by
        have hi' : H x y ≤ U (s x) (s y) + r := (hi x y).2
        linarith only [hi',h,strict]
      have p := m.1.pos (show s x ≠ s y from fun eq => q.ne (by rw [eq,A.top.1.diag]))
      exact p.trans_le (by simpa only [←h,add_zero,D,pull] using (close x y).1)
    refine (lt_min strict h).trans_le (le_via (min_le_left _ _) ?_)
    intro a b
    apply (min_le_right _ _).trans
    unfold paid f
    linarith only [M.nn a b,metric.nn x a,metric.nn b y]
  obtain ⟨q,g,eq⟩ := descend ht charge.pseudo B box pos
  exact ⟨q,g,by rw [eq]; exact close⟩

theorem correspondence_iff (hs : Function.Surjective s) (ht : Function.Surjective t)
    (A : Sharp L U) (B : Sharp L' U') (hr : 0 ≤ r) :
    Matches r s t L U L' U' ∧ Matches r t s L' U' L U ↔
      Within (fun _ _ => r) (pull s L) (pull t L') ∧ Within (fun _ _ => r) (pull s U) (pull t U') := by
  constructor
  · rintro ⟨f,g⟩
    have a := matched_endpoints A f
    have b := matched_endpoints B g
    exact ⟨fun x y => ⟨(b x y).2,(a x y).2⟩,fun x y => ⟨(a x y).1,(b x y).1⟩⟩
  exact fun ⟨lo,hi⟩ => ⟨matched ht A B hr lo hi,matched hs B A hr lo.rev hi.rev⟩


end
end CompletionSets
