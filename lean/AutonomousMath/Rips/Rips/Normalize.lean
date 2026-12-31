import Rips.Cochain
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Dedup

namespace Rips.Lower.Ordered
open Classical Finset
noncomputable section
variable {X K Y : Type} [Field K]

theorem deletion (l : List X) (f : Y → List X → K) (P : (Y → K) → Prop)
    (hz : P 0) (hs : ∀ g h, P g → P h → P (g - h))
    (h : ∀ t : List X, t.length + 1 = l.length → t.Sublist l → P (fun y => f y t)) :
    P (fun y => delta (f y) l) := by
  induction l generalizing f with
  | nil => exact hz
  | cons a l ih =>
    apply hs (fun y => f y l) (fun y => delta (fun t => f y (a::t)) l)
    · exact h l rfl (List.Sublist.cons _ (List.Sublist.refl _))
    apply ih (fun y t => f y (a::t))
    intro t ht hs
    exact h _ (by simp only [List.length_cons]; omega) (hs.cons_cons _)

theorem delta_congr (l : List X) (f g : List X → K)
    (h : ∀ t : List X, t.length + 1 = l.length → t.Sublist l → f t = g t) :
    delta f l = delta g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [delta,delta,h l rfl (List.Sublist.cons _ (List.Sublist.refl _))]
    congr 1
    apply ih
    intro t ht hs
    exact h _ (by simp only [List.length_cons]; omega) (hs.cons_cons _)

theorem delta_add (f g : List X → K) (l : List X) :
    delta (f + g) l = delta f l + delta g l := by
  induction l generalizing f g with
  | nil => simp [delta]
  | cons x xs ih =>
    rw [delta,delta,delta]
    have e := ih (fun t => f (x::t)) (fun t => g (x::t))
    simp only [Pi.add_def] at e ⊢
    rw [e]
    abel

theorem delta_smul (c : K) (f : List X → K) (l : List X) :
    delta (c • f) l = c * delta f l := by
  induction l generalizing f with
  | nil => simp [delta]
  | cons x xs ih =>
    rw [delta,delta]
    have e := ih (fun t => f (x::t))
    simp only [Pi.smul_def,smul_eq_mul] at e ⊢
    rw [e,mul_sub]

def D : (List X → K) →ₗ[K] (List X → K) where
  toFun := delta
  map_add' f g := funext (delta_add f g)
  map_smul' c f := funext (delta_smul c f)

theorem delta_sub (f g : List X → K) (l : List X) :
    delta (f - g) l = delta f l - delta g l :=
  congrFun (map_sub D f g) l

theorem delta_sq (f : List X → K) (l : List X) : delta (delta f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [delta,show (fun t => delta f (a::t)) = f - delta (fun t => f (a::t)) from rfl,
      delta_sub,ih,sub_zero,sub_self]

variable [LinearOrder X]

def cone (a : X) : (List X → K) →ₗ[K] (List X → K) where
  toFun f t := if a ∈ t then 0 else f (a::t)
  map_add' f g := by funext t; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext t; simp only [Pi.smul_apply]; split <;> simp

theorem cone_apply (f : List X → K) (a : X) (l : List X) :
    cone a f l = if a ∈ l then 0 else f (a::l) := rfl

theorem cone_delta (f : List X → K) (a : X) (l : List X)
    (ord : l.Pairwise (· < ·)) (low : ∀ x ∈ l, a ≤ x) :
    cone a (delta f) l = (f - delta (cone a f)) l := by
  rw [cone_apply,Pi.sub_apply]
  split
  next h =>
    cases l with
    | nil => simp at h
    | cons x t =>
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ord
      have eq : a = x := by
        rcases List.mem_cons.mp h with rfl | ha
        · rfl
        exact False.elim ((hx a ha).not_ge (low x (by simp)))
      subst x
      have hn : a ∉ t := fun e => (hx a e).false
      have zero : (fun u => cone a f (a::u)) = 0 := by funext u; simp [cone_apply]
      rw [delta,zero,cone_apply,ite_eq_right hn,show delta (0 : List X → K) t = 0 from
        congrFun (map_zero D) t,sub_zero,sub_self]
  next hn =>
    rw [delta]
    congr 1
    apply delta_congr
    intro t _ hs
    rw [cone_apply,ite_eq_right (fun h => hn (hs.subset h))]

/-- Extend oriented cochains to all tuples by coning the normalized
boundary to the least vertex. The index counts vertices. -/
def normalize : ℕ → (List X → K) →ₗ[K] (List X → K)
  | 0 => LinearMap.id
  | n+1 => LinearMap.pi (fun l : List X =>
      if h : l.toFinset.Nonempty then
        (LinearMap.proj l : (List X → K) →ₗ[K] K).comp
          (D.comp ((normalize n).comp (cone (l.toFinset.min' h))))
      else (LinearMap.proj l : (List X → K) →ₗ[K] K))

theorem norm_step (n : ℕ) (f : List X → K) (l : List X) (h : l.toFinset.Nonempty) :
    normalize (n+1) f l = delta (normalize n (cone (l.toFinset.min' h) f)) l := by
  simp only [normalize,LinearMap.pi_apply,dite_eq_left h]
  rfl

theorem nonempty_of_length {l : List X} {n : ℕ} (h : l.length = n+1) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => simp at h
  | cons x t => exact ⟨x,by simp⟩

theorem normalized (n : ℕ) (l : List X) (hl : l.length = n)
    (f : Y → List X → K) (P : (Y → K) → Prop)
    (hz : P 0) (hs : ∀ g h, P g → P h → P (g - h))
    (h : ∀ t : List X, t.length = n → t.Pairwise (· < ·) → t ⊆ l → P (fun y => f y t)) :
    P (fun y => normalize n (f y) l) := by
  induction n generalizing l f with
  | zero =>
    have e : l = [] := by simpa using hl
    subst l
    exact h _ rfl (by simp) (by simp)
  | succ n ih =>
    have ne := nonempty_of_length hl
    let a := l.toFinset.min' ne
    have ha : a ∈ l := List.mem_toFinset.mp (min'_mem _ _)
    simp only [norm_step n _ l ne]
    apply deletion l (fun y => normalize n (cone a (f y))) P hz hs
    intro t ht ts
    apply ih t (by omega) (fun y => cone a (f y))
    intro u hu ord us
    by_cases e : a ∈ u
    · simp only [cone_apply,ite_eq_left e]
      exact hz
    simp only [cone_apply,ite_eq_right e]
    have sub : u ⊆ l := fun _ hx => ts.subset (us hx)
    refine h (a::u) (by simp [hu]) (List.pairwise_cons.mpr ⟨?_,ord⟩) (List.cons_subset.mpr ⟨ha,sub⟩)
    intro x hx
    exact lt_of_le_of_ne (min'_le _ _ (List.mem_toFinset.mpr (sub hx)))
      (fun eq => e (eq.symm ▸ hx))

theorem normalize_congr (n : ℕ) (l : List X) (hl : l.length = n)
    (f g : List X → K)
    (h : ∀ t : List X, t.length = n → t.Pairwise (· < ·) → t ⊆ l → f t = g t) :
    normalize n f l = normalize n g l := by
  apply normalized n l hl (fun b : Bool => if b then f else g)
    (fun u => u true = u false) rfl
  · intro u v hu hv
    exact congrArg₂ (· - ·) hu hv
  exact h

theorem normalize_id (n : ℕ) (f : List X → K) (l : List X) (hl : l.length = n)
    (ord : l.Pairwise (· < ·)) : normalize n f l = f l := by
  induction n generalizing l f with
  | zero => rfl
  | succ n ih =>
    have ne := nonempty_of_length hl
    let a := l.toFinset.min' ne
    have ha : a ∈ l := List.mem_toFinset.mp (min'_mem _ _)
    have low : ∀ x ∈ l, a ≤ x := fun x hx => min'_le _ _ (List.mem_toFinset.mpr hx)
    rw [norm_step n f l ne]
    refine (delta_congr _ _ (cone a f) (fun t ht hs => ih _ _ (by omega) (ord.sublist hs))).trans ?_
    have e := cone_delta f a l ord low
    rw [cone_apply,ite_eq_left ha,Pi.sub_apply] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem normalize_delta (n : ℕ) (f : List X → K) (l : List X) (hl : l.length = n+1) :
    normalize (n+1) (delta f) l = delta (normalize n f) l := by
  induction n generalizing l f with
  | zero =>
    rw [normalize_id _ _ _ hl (by
      cases l with
      | nil => simp
      | cons x t =>
        simp at hl
        simp [hl])]
    rfl
  | succ n ih =>
    have ne := nonempty_of_length hl
    let a := l.toFinset.min' ne
    rw [norm_step _ _ l ne]
    have e : delta (normalize (n+1) (cone a (delta f))) l =
        delta (normalize (n+1) f - delta (normalize n (cone a f))) l := by
      apply delta_congr
      intro t ht hs
      have len : t.length = n+1 := by omega
      rw [Pi.sub_apply,← ih (cone a f) t len,← Pi.sub_apply,← map_sub]
      apply normalize_congr _ _ len
      intro u hu ord sub
      exact cone_delta _ _ _ ord (fun x hx =>
        min'_le _ _ (List.mem_toFinset.mpr (hs.subset (sub hx))))
    exact e.trans (by rw [delta_sub,delta_sq,sub_zero])

end
end Rips.Lower.Ordered
