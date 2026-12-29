import DimensionGrowth.Power
import DimensionGrowth.Metric

/-! A finite obstruction for colorings with uniformly bounded components. -/
namespace DimensionGrowth

universe u

variable {A C : Type u} [LinearOrder A] {n : ℕ}

def window (n : ℕ) (s : ℕ → A) : Word A n := fun i => s i

omit [LinearOrder A] in
theorem window_eq {s t : ℕ → A} (h : Agree n s t) : window n s = window n t :=
  funext fun i => h i i.isLt

omit [LinearOrder A] in
theorem step_le (s : ℕ → A) : gap (window n s) (window n (tail s)) ≤ 1 :=
  gap_le.mpr ⟨1,0,le_rfl,by decide,fun _ _ => rfl⟩

def Next (x y : Word A n) : Prop :=
  ∃ s : ℕ → A, Rising (n+1) s ∧ x = window n s ∧ y = window n (tail s)

inductive Run (c : Word A n → C) : ℕ → Word A n → Word A n → Prop
  | nil (x) : Run c 0 x x
  | cons {k x y z} : Next x y → c x = c y → Run c k y z → Run c (k+1) x z

theorem shifted {x y : Word A n} (h : Next x y) (i : Fin n) :
    x i < y i ∧ (∀ j : Fin n, j.val = i.val+1 → x j = y i) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  refine ⟨hs i (i.val+1) (by omega) (by omega),?_⟩
  intro j hj
  simp [window,tail,hj]

theorem separated {c : Word A n → C} {k : ℕ} {x y : Word A n} (h : Run c k x y)
    (hk : 0 < k) (i j : Fin n) (hlt : i.val < j.val+k) : x i < y j := by
  induction h generalizing i j with
  | nil x => omega
  | @cons k x y z h _ t ih =>
    by_cases h0 : k = 0
    · subst k
      cases t
      obtain ⟨s,hs,rfl,rfl⟩ := h
      exact hs i (j.val+1) (by omega) (by omega)
    · by_cases hi : i.val = 0
      · exact (shifted h i).1.trans (ih (by omega) i j (by omega))
      · let l : Fin n := ⟨i.val-1, by omega⟩
        rw [(shifted h l).2 i (by simp [l]; omega)]
        apply ih (by omega)
        dsimp [l]
        omega

def heights (c : Word A n → C) (x : Word A n) : Set (Fin n) :=
  {i | ∃ y, Run c i.val x y}

theorem long_run {c : Word A n → C} {x y : Word A n} (hs : Next x y)
    (hc : c x = c y) (he : heights c x = heights c y) :
    ∃ z, Run c n x z := by
  suffices h : ∀ i, i ≤ n → ∃ z, Run c i x z from h n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨x,.nil x⟩
  | succ i ih =>
    intro hi
    have h : (⟨i,hi⟩ : Fin n) ∈ heights c x := ih (by omega)
    rw [he] at h
    obtain ⟨z,hz⟩ := h
    exact ⟨z,.cons hs hc hz⟩

theorem obstruction [Fintype A] [Fintype C] (k : ℕ)
    (h : tower (Fintype.card (C × Set (Fin (k+1)))) k < Fintype.card A)
    (c : Word A (k+1) → C) :
    ∃ x z, Run c (k+1) x z ∧ gap x z = k+1 := by
  let f := fun s : ℕ → A => (c (window (k+1) s), heights c (window (k+1) s))
  have hl : Local (k+1) f := by
    intro s t he
    simp only [f,window_eq he]
  have np : ¬ Proper (k+1) f := fun hp => (not_le_of_gt h) (alphabet_bound k f hl hp)
  unfold Proper at np
  push Not at np
  obtain ⟨s,hs,he⟩ := np
  have step : Next (window (k+1) s) (window (k+1) (tail s)) := ⟨s,hs,rfl,rfl⟩
  obtain ⟨z,hz⟩ := long_run step (congrArg Prod.fst he) (congrArg Prod.snd he)
  refine ⟨_,z,hz,le_antisymm (gap_le.mpr (Near.full _ _)) ?_⟩
  by_contra! lt
  obtain ⟨i,j,hi,hj,eq⟩ := gap_le.mp (Nat.le_of_lt_succ lt)
  exact (separated hz (by omega) ⟨0+i,by omega⟩ ⟨0+j,by omega⟩ (by dsimp; omega)).ne
    (eq 0 (by omega))

end DimensionGrowth
