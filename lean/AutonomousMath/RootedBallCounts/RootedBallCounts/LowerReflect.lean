import RootedBallCounts.LowerCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-! An elementary finite model of three involutions without short relations.
At a reduced step replace x_i by 2(x_j+x_k)-x_i. Starting from (1,1,1)
the last changed coordinate is the unique maximum. The action modulo N
remembers every reduced word of length at most t whenever 4^t < N. -/

namespace RootedBallCounts.Core.Reflection

theorem different (c : Color) : c+1 ≠ c ∧ c+2 ≠ c := by
  exact (by decide : ∀ c : Color, c+1 ≠ c ∧ c+2 ≠ c) c

theorem split_color (c i : Color) : i = c ∨ i = c+1 ∨ i = c+2 := by
  exact (by decide : ∀ c i : Color, i = c ∨ i = c+1 ∨ i = c+2) c i

def grow : List Color → Color → ℕ
  | [] => fun _ => 1
  | c::w => fun i =>
    if i = c then 2*(grow w (c+1) + grow w (c+2)) - grow w c else grow w i

theorem size (w : List Color) (i : Color) : grow w i ≤ 4^w.length := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons c w ih =>
    have hb := ih (c+1)
    have hd := ih (c+2)
    have hi := ih i
    rw [List.length_cons,Nat.pow_succ,grow]
    dsimp only
    split <;> omega

theorem growth {w : List Color} (hr : Reduced w) :
    (∀ i, 1 ≤ grow w i) ∧
    ∀ c, w.head? = some c → ∀ i, i ≠ c → grow w i < grow w c := by
  induction w with
  | nil => exact ⟨fun _ => le_rfl,fun _ e => by contradiction⟩
  | cons c w ih =>
    obtain ⟨hp,hw⟩ := ih hr.2
    have hn : grow w c ≤ grow w (c+1) ∨ grow w c ≤ grow w (c+2) := by
      cases w with
      | nil => exact Or.inl le_rfl
      | cons b w =>
        have hb : b ≠ c := fun he => hr.1 (congrArg some he)
        have hm := hw b rfl c hb.symm
        rcases split_color c b with h|h|h
        · contradiction
        · exact Or.inl (h ▸ hm.le)
        · exact Or.inr (h ▸ hm.le)
    have p₁ := hp (c+1)
    have p₂ := hp (c+2)
    have hc : grow (c::w) c = 2*(grow w (c+1) + grow w (c+2)) - grow w c := by
      simp [grow]
    constructor
    · intro i
      by_cases e : i = c
      · subst i; omega
      · simpa [grow,e] using hp i
    · intro d hd i hi
      have e : c = d := Option.some.inj hd
      subst d
      have hei : grow (c::w) i = grow w i := by simp [grow,hi]
      rcases split_color c i with h|h|h
      · contradiction
      · rw [hei,h]; omega
      · rw [hei,h]; omega

theorem reflect_bound {w : List Color} {c : Color} (hr : Reduced (c::w)) :
    grow w c ≤ 2*(grow w (c+1) + grow w (c+2)) := by
  have ht := (growth hr).1 c
  simp [grow] at ht
  omega

variable {N : ℕ}
abbrev Vec (N : ℕ) := Color → ZMod N

def alter (c : Color) (x : Vec N) (i : Color) : ZMod N :=
  if i = c then 2*(x (c+1) + x (c+2)) - x c else x i

theorem alter_twice (c : Color) : Function.Involutive (alter (N := N) c) := by
  intro x
  funext i
  by_cases e : i = c
  · subst i
    simp [alter,(different c).1,(different c).2]
  · simp [alter,e]

def step (N : ℕ) (c : Color) : Equiv.Perm (Vec N) :=
  Function.Involutive.toPerm _ (alter_twice c)

def act (N : ℕ) : List Color → Equiv.Perm (Vec N)
  | [] => Equiv.refl _
  | c::w => (act N w).trans (step N c)

theorem act_seed (N : ℕ) {w : List Color} (hr : Reduced w) :
    act N w (fun _ => 1) = fun i => ↑(grow w i) := by
  induction w with
  | nil => funext; simp [act,grow]
  | cons c w ih =>
    change alter c (act N w _) = _
    rw [ih hr.2]
    funext i
    by_cases e : i = c
    · subst i
      simp [alter,grow,Nat.cast_sub (reflect_bound hr)]
    · simp [alter,grow,e]

private theorem seed_eq [NeZero N] {t : ℕ} (hn : 4^t < N)
    {u v : List Color} (hu : Reduced u) (hv : Reduced v) (ul : u.length ≤ t)
    (vl : v.length ≤ t) (he : act N u = act N v) :
    ∀ i, grow u i = grow v i := by
  have h : (fun i => (↑(grow u i) : ZMod N)) = (fun i => ↑(grow v i)) := by
    rw [← act_seed N hu, ← act_seed N hv,he]
  intro i
  have h₁ := (size u i).trans_lt ((Nat.pow_le_pow_right (by decide) ul).trans_lt hn)
  have h₂ := (size v i).trans_lt ((Nat.pow_le_pow_right (by decide) vl).trans_lt hn)
  have eq := congrArg ZMod.val (congrFun h i)
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] using eq

theorem recover_word [NeZero N] {t : ℕ} (hn : 4^t < N)
    {u v : List Color} (hu : Reduced u) (hv : Reduced v) (ul : u.length ≤ t)
    (vl : v.length ≤ t) (he : act N u = act N v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h := seed_eq hn hu hv ul vl he
      have hh := (growth hv).2 b rfl (b+1) (different b).1
      rw [← h,← h] at hh
      exact (lt_irrefl 1 hh).elim
  | cons c u ih =>
    cases v with
    | nil =>
      have h := seed_eq hn hu hv ul vl he
      have hh := (growth hu).2 c rfl (c+1) (different c).1
      rw [h,h] at hh
      exact (lt_irrefl 1 hh).elim
    | cons b v =>
      have hb : c = b := by
        by_contra hne
        have h := seed_eq hn hu hv ul vl he
        have h₁ := (growth hu).2 c rfl b (Ne.symm hne)
        have h₂ := (growth hv).2 b rfl c hne
        rw [h,h] at h₁
        exact lt_asymm h₁ h₂
      subst b
      have he' : act N u = act N v := Equiv.ext (fun x =>
        (step N c).injective (DFunLike.congr_fun he x))
      simp only [List.length_cons] at ul vl
      exact congrArg (List.cons c) (ih hu.2 hv.2 (by omega) (by omega) he')

end RootedBallCounts.Core.Reflection
