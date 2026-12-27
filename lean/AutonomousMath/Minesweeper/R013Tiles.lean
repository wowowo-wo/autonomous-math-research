import R013Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Sevens
open Finset
set_option maxHeartbeats 2200000
abbrev Region := Point → Prop
def box (x y : ℤ) (w h : ℕ) : Region := fun p =>
  x ≤ p.1 ∧ p.1 < x+w ∧ y ≤ p.2 ∧ p.2 < y+h
def Fits (S : Finset Point) (R : Region) := ∀ p ∈ S, R p
def Fill (R : Region) (n : ℕ) := ∀ {u S k}, Layout u S k →
    (∀ p, R p → p ∉ S) → (k%2 = 1 → ∀ p, R p → p ∉ quad u) →
    ∃ T, Layout u T (k+2*n) ∧ ∀ p ∈ T, p ∈ S ∨ R p

theorem avoid {v u : Point} (d : ∀ p ∈ quad v, p ∉ quad u) : ¬ near v u := by
  intro h
  unfold near at h
  apply d (max v.1 u.1,max v.2 u.2) <;> rw [in_quad] <;> dsimp <;> omega

theorem tile (x y : ℤ) (vert : Bool) :
    Fill (box x y (if vert then 2 else 3) (if vert then 3 else 2)) 1 := by
  intro u S k a b c
  cases vert
  · have e : Fits (quad (x,y) ∪ quad (x+1,y)) (box x y 3 2) := by
      intro p hp; simp only [mem_union,in_quad] at hp; unfold box; omega
    refine ⟨_,a.addH (x,y) (disjoint_left.mpr (fun _ h m => b _ (e _ m) h)) ?_,?_⟩
    · intro h
      exact ⟨avoid (fun p hp => c h p (e p (mem_union_left _ hp))),
        avoid (fun p hp => c h p (e p (mem_union_right _ hp)))⟩
    · intro p hp; exact (mem_union.mp hp).imp_right (e p)
  · have e : Fits (quad (x,y) ∪ quad (x,y+1)) (box x y 2 3) := by
      intro p hp; simp only [mem_union,in_quad] at hp; unfold box; omega
    refine ⟨_,a.addV (x,y) (disjoint_left.mpr (fun _ h m => b _ (e _ m) h)) ?_,?_⟩
    · intro h
      exact ⟨avoid (fun p hp => c h p (e p (mem_union_left _ hp))),
        avoid (fun p hp => c h p (e p (mem_union_right _ hp)))⟩
    · intro p hp; exact (mem_union.mp hp).imp_right (e p)

theorem nilFill (R : Region) : Fill R 0 := by
  intro u S k a _ _
  exact ⟨S,a,fun _ h => Or.inl h⟩
theorem glue {P Q R : Region} {i j n : ℕ} (A : Fill P i) (B : Fill Q j)
    (left : ∀ p, P p → R p) (right : ∀ p, Q p → R p)
    (dis : ∀ p, P p → Q p → False) (num : i+j=n) : Fill R n := by
  intro u S k a b c
  obtain ⟨T,hT,w⟩ := A a (fun p h => b p (left p h)) (fun e p h => c e p (left p h))
  obtain ⟨U,hU,z⟩ := B hT (fun p h hp => (w p hp).elim (b p (right p h))
    (fun hh => dis p hh h)) (fun e p h => c (by omega) p (right p h))
  rw [show k+2*n=k+2*i+2*j by omega]
  exact ⟨U,hU,fun p hp => (z p hp).elim (fun h => (w p h).imp_right (left p))
    (fun h => Or.inr (right p h))⟩
theorem across (x y : ℤ) (a b m : ℕ) (h : ∀ z, Fill (box z y a b) 1) :
    Fill (box x y (a*m) b) m := by
  induction m with
  | zero => exact nilFill _
  | succ m ih =>
    rw [Nat.mul_succ]
    apply glue ih (h (x+↑(a*m))) <;> first | rfl | (unfold box; intros; omega)
theorem down (x y : ℤ) (w b m n : ℕ) (h : ∀ z, Fill (box x z w b) n) :
    Fill (box x y w (b*m)) (n*m) := by
  induction m with
  | zero => simp only [Nat.mul_zero]; exact nilFill _
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    apply glue ih (h (y+↑(b*m))) <;> first | rfl | (unfold box; intros; omega)

theorem rectangle (x y : ℤ) (w b u v : ℕ)
    (hw : w=2*u+3*v) (hu : u=0 ∨ b%3=0) (hv : v=0 ∨ b%2=0) :
    ∃ n, Fill (box x y w b) n ∧ 6*n=w*b := by
  have a : ∃ n, Fill (box x y (2*u) b) n ∧ 6*n=2*u*b := by
    rcases hu with rfl|h
    · exact ⟨0,nilFill _,by simp⟩
    · obtain ⟨j,rfl⟩ : ∃ j,b=3*j := ⟨b/3,by omega⟩
      exact ⟨_,down x y (2*u) 3 j u (fun z => across x z 2 3 u (fun t => tile t z true)),by ring⟩
  have d : ∃ n, Fill (box (x+↑(2*u)) y (3*v) b) n ∧ 6*n=3*v*b := by
    rcases hv with rfl|h
    · exact ⟨0,nilFill _,by simp⟩
    · obtain ⟨j,rfl⟩ : ∃ j,b=2*j := ⟨b/2,by omega⟩
      exact ⟨_,down _ y (3*v) 2 j v (fun z => across _ z 3 2 v (fun t => tile t z false)),by ring⟩
  obtain ⟨n,a,ha⟩ := a
  obtain ⟨m,d,hd⟩ := d
  refine ⟨n+m,?_,by rw [Nat.mul_add,ha,hd,hw,Nat.add_mul]⟩
  apply glue a d <;> first | rfl | (unfold box; intros; omega)

def region (w b l q e : ℕ) : Region := fun p =>
  box 0 0 w b p ∨ box w q 2 (b-q) p ∨ box (↑w+2) (↑q+↑(2*e)) (l-2) (b-q-2*e) p

theorem assemble (w b l q e n m : ℕ) (hl : l = 2 ∨ l = 3)
    (he : e ≤ 1) (hb : q+2*e ≤ b)
    (A : Fill (box 0 0 w b) n) (B : Fill (box w (↑q+↑(2*e)) l (b-q-2*e)) m) :
    ∃ u S, Layout u S (e+2*n+2*m) ∧ Fits S (region w b l q e) := by
  let u : Point := (↑w+1,↑q-1)
  have seed : ∃ S, Layout u S e ∧ (∀ p ∈ S, box w q 2 (2*e) p) := by
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
    · exact ⟨∅,Layout.empty,by simp⟩
    · refine ⟨_, Layout.single (↑w,↑q) ?_ ?_, ?_⟩
      · simp [u]
      · unfold near u; dsimp; omega
      · intro p hp; rw [in_quad] at hp; unfold box; dsimp at hp; omega
  obtain ⟨T,ht,st⟩ := seed
  obtain ⟨U,hu,su⟩ := A ht (by
    intro p hp h; have := st p h; unfold box at *; omega) (by
    intro h p hp hq; rw [in_quad] at hq; unfold box at hp; dsimp [u] at hq; omega)
  obtain ⟨S,hs,ss⟩ := B hu (by
    intro p hp h
    rcases su p h with ht' | hx
    · have := st p ht'; unfold box at *; omega
    · unfold box at *; omega) (by
    intro h p hp hq; rw [in_quad] at hq; unfold box at hp; dsimp [u] at hq; omega)
  refine ⟨u,S,hs,?_⟩
  intro p hp
  unfold region box
  rcases ss p hp with ha | ha
  · rcases su p ha with h | h
    · have := st p h; unfold box at this; omega
    · exact Or.inl h
  · unfold box at ha; omega
end Sevens
