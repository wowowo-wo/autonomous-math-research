import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

namespace P14
open Finset
abbrev Pt := ℤ × ℤ
def near (a b : Pt) : Prop :=
  a ≠ b ∧ a.1-1 ≤ b.1 ∧ b.1 ≤ a.1+1 ∧ a.2-1 ≤ b.2 ∧ b.2 ≤ a.2+1
instance (a b : Pt) : Decidable (near a b) := by unfold near; infer_instance

def cnt (s : Finset Pt) (p : Pt) : ℤ :=
  ∑ q ∈ s, if near p q then (1 : ℤ) else 0
def four (M : Finset Pt) (p : Pt) := p ∉ M ∧ cnt M p = 4
def bal (M A : Finset Pt) (p : Pt) : ℤ := if p ∈ M then 8*(6-cnt A p) else 0

theorem doubleCount (M A : Finset Pt) (h : ∀ p ∈ A, four M p) :
    (∑ p ∈ M, cnt A p) = (A.card : ℤ)*4 := by
  unfold cnt
  rw [sum_comm]
  calc
    _ = ∑ _q ∈ A, (4:ℤ) := by
      refine sum_congr rfl ?_
      intro q hq
      rw [← (h q hq).2]
      refine sum_congr rfl ?_
      intro p _
      have hs : near p q ↔ near q p := by
        unfold near
        rw [ne_comm,and_congr_right_iff]
        intro _
        omega
      simp only [hs]
    _ = _ := by simp

def shift (v p : Pt) : Pt := (p.1+v.1,p.2+v.2)
def pre (v p : Pt) : Pt := (p.1-v.1,p.2-v.2)
def div (E S : Pt → ℤ) (p : Pt) :=
  E (shift (1,0) p) - E p + (S (shift (0,1) p) - S p)

lemma cancel (T U : Finset Pt) (v : Pt) (f : Pt → ℤ)
    (hu : U ⊆ T) (hv : U.image (pre v) ⊆ T) (hf : ∀ p ∉ U, f p = 0) :
    (∑ p ∈ T, (f (shift v p) - f p)) = 0 := by
  have hi : Function.Injective (shift v) := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [shift] using h
  have hm : U ⊆ T.image (shift v) := by
    intro p hp
    exact mem_image.mpr ⟨pre v p,hv (mem_image_of_mem _ hp),by simp [pre,shift]⟩
  rw [sum_sub_distrib, ← sum_image hi.injOn, ← sum_subset hm (fun p _ hp => hf p hp),
      ← sum_subset hu (fun p _ hp => hf p hp), sub_self]

theorem strict (M A U : Finset Pt) (E S : Pt → ℤ)
    (nonempty : M.Nonempty) (h : ∀ p ∈ A, four M p)
    (support : ∀ p ∉ U, E p = 0 ∧ S p = 0)
    (weak : ∀ p, 0 ≤ bal M A p - div E S p)
    (strong : ∀ p ∈ M, (∀ q ∈ M, p.2 ≤ q.2 ∧ (q.2 = p.2 → p.1 ≤ q.1)) →
       22 ≤ bal M A p - div E S p) :
    2*A.card < 3*M.card := by
  obtain ⟨r,hr,hy⟩ := exists_min_image M Prod.snd nonempty
  obtain ⟨p,hp,hx⟩ := exists_min_image (M.filter fun q => q.2 = r.2) Prod.fst
    ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨hp,hpy⟩ := mem_filter.mp hp
  have h22 := strong p hp (by
    intro q hq
    exact ⟨hpy.symm ▸ hy q hq,fun he => hx q (mem_filter.mpr ⟨hq,he.trans hpy⟩)⟩)
  let T := M ∪ U ∪ U.image (pre (1,0)) ∪ U.image (pre (0,1))
  have hm : M ⊆ T := by intro a ha; simp [T,ha]
  have hu : U ⊆ T := by intro a ha; simp [T,ha]
  have hd : (∑ a ∈ T, div E S a) = 0 := by
    unfold div
    rw [sum_add_distrib, cancel T U _ E hu (by intro a ha; simp [T,ha])
      (fun a ha => (support a ha).1), cancel T U _ S hu (by intro a ha; simp [T,ha])
      (fun a ha => (support a ha).2), add_zero]
  have hb : (∑ a ∈ T, bal M A a) = 8*(6*(M.card:ℤ)-A.card*4) := by
    rw [← sum_subset hm (fun a _ ha => by simp [bal,ha])]
    calc
      _ = ∑ a ∈ M, 8*(6-cnt A a) := sum_congr rfl (fun a ha => by simp [bal,ha])
      _ = _ := by rw [← mul_sum,sum_sub_distrib,doubleCount M A h]; simp [mul_comm]
  have hsum : 22 ≤ ∑ a ∈ T, (bal M A a - div E S a) :=
    h22.trans (single_le_sum (f := fun a => bal M A a - div E S a)
      (fun a _ => weak a) (hm hp))
  rw [sum_sub_distrib,hb,hd] at hsum
  omega

def strip (k c r : ℕ) : Finset Pt :=
  (((range k ×ˢ range (5*k)) ×ˢ range c).image
    fun z => (5*(z.1.1:ℤ)+z.2+r-2*(z.1.2:ℤ), (z.1.2:ℤ)))

theorem card_strip (k c r : ℕ) (hc : c ≤ 5) :
    (strip k c r).card = k*(5*k)*c := by
  unfold strip
  rw [card_image_iff.mpr]
  · simp
  · rintro ⟨⟨i,j⟩,a⟩ ha ⟨⟨m,n⟩,b⟩ hb he
    simp at ha hb he ⊢
    omega

theorem mem_strip (k c r : ℕ) (hc : c ≤ 5) (x y : ℤ) :
    (x,y) ∈ strip k c r ↔ 0 ≤ y ∧ y < 5*k ∧
      0 ≤ x+2*y-r ∧ x+2*y-r < 5*k ∧ (x+2*y-r)%5 < c := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,j⟩,a⟩,ha,he⟩ := mem_image.mp h
    simp at ha he
    omega
  · intro h
    refine mem_image.mpr ⟨((((x+2*y-r)/5).toNat,y.toNat),((x+2*y-r)%5).toNat), ?_, ?_⟩
    all_goals simp; omega

def witness (k : ℕ) := (strip k 3 7).image (shift (-2,1))

theorem cnt_card (s : Finset Pt) (p : Pt) :
    cnt s p = ((s.filter (near p)).card : ℤ) := by
  unfold cnt
  rw [← sum_filter]
  simp

set_option linter.unusedTactic false in
set_option maxHeartbeats 1200000 in
theorem interior (k : ℕ) (x y : ℤ) (hy : 1 ≤ y) (hy' : y ≤ 5*k)
    (hu : 7 ≤ x+2*y) (hu' : x+2*y < 5*k+7) (hr : 2 ≤ (x+2*y)%5) :
    four (strip (k+2) 2 0) (x,y) := by
  constructor
  · rw [mem_strip _ _ _ (by decide)]
    omega
  rw [cnt_card]
  rcases (show (x+2*y)%5=2 ∨ (x+2*y)%5=3 ∨ (x+2*y)%5=4 by omega) with r|r|r
  · have eq : (strip (k+2) 2 0).filter (near (x,y)) = {(x-1,y),(x,y-1),(x+1,y-1),(x+1,y+1)} := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_strip _ _ _ (by decide : 2 ≤ 5),near,ne_eq,Prod.mk.injEq,
        mem_insert,mem_singleton]
      constructor
      · intro h
        rcases (show a=x-1 ∨ a=x ∨ a=x+1 by omega) with hx|hx|hx <;>
          rcases (show b=y-1 ∨ b=y ∨ b=y+1 by omega) with hyb|hyb|hyb <;>
          subst a <;> subst b <;> omega
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
    rw [eq]
    repeat rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq] <;> omega)]
    simp
  · have eq : (strip (k+2) 2 0).filter (near (x,y)) = {(x-1,y-1),(x,y-1),(x,y+1),(x+1,y+1)} := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_strip _ _ _ (by decide : 2 ≤ 5),near,ne_eq,Prod.mk.injEq,
        mem_insert,mem_singleton]
      constructor
      · intro h
        rcases (show a=x-1 ∨ a=x ∨ a=x+1 by omega) with hx|hx|hx <;>
          rcases (show b=y-1 ∨ b=y ∨ b=y+1 by omega) with hyb|hyb|hyb <;>
          subst a <;> subst b <;> omega
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
    rw [eq]
    repeat rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq] <;> omega)]
    simp
  · have eq : (strip (k+2) 2 0).filter (near (x,y)) = {(x-1,y-1),(x-1,y+1),(x,y+1),(x+1,y)} := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_strip _ _ _ (by decide : 2 ≤ 5),near,ne_eq,Prod.mk.injEq,
        mem_insert,mem_singleton]
      constructor
      · intro h
        rcases (show a=x-1 ∨ a=x ∨ a=x+1 by omega) with hx|hx|hx <;>
          rcases (show b=y-1 ∨ b=y ∨ b=y+1 by omega) with hyb|hyb|hyb <;>
          subst a <;> subst b <;> omega
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
    rw [eq]
    repeat rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq] <;> omega)]
    simp

theorem construction (k : ℕ) :
    ∃ M A : Finset Pt, M.card = 10*(k+2)^2 ∧ A.card = 15*k^2 ∧ ∀ p ∈ A, four M p := by
  refine ⟨strip (k+2) 2 0,witness k,?_,?_,?_⟩
  · rw [card_strip _ _ _ (by decide)]
    ring
  · have hi : Function.Injective (shift (-2,1)) := by
      rintro ⟨x,y⟩ ⟨a,b⟩ h
      simpa [shift] using h
    unfold witness
    rw [card_image_of_injective _ hi,card_strip _ _ _ (by decide)]
    ring
  · intro p hp
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
    rw [mem_strip _ _ _ (by decide)] at h
    apply interior <;> simp <;> omega

theorem sharp (t : ℕ) (ht : 0 < t) :
    ∃ M A : Finset Pt, M.Nonempty ∧ (∀ p ∈ A, four M p) ∧
      (3*t-1)*M.card < 2*t*A.card := by
  obtain ⟨M,A,hm,ha,h⟩ := construction (20*t)
  refine ⟨M,A,?_,h,?_⟩
  · rw [← card_pos,hm]
    have : 0 < (20*t+2)^2 := Nat.pow_pos (by omega)
    omega
  · rw [hm,ha]
    have h₁ : 1 ≤ t := ht
    have h₂ : t ≤ t^2 := by nlinarith
    rw [Nat.sub_mul]
    have h₃ : (3*t)*(10*(20*t+2)^2) < 2*t*(15*(20*t)^2)+1*(10*(20*t+2)^2) := by nlinarith
    have h₄ : 0 < 2*t*(15*(20*t)^2) := by nlinarith
    omega

#print axioms strict
#print axioms sharp

/-- A finite look-up window. Its coordinate system may also be transposed. -/
def win (M B : Finset Pt) (p : Pt) := B.filter (fun v => shift v p ∈ M)

def carrier (M B : Finset Pt) :=
  (M ×ˢ B).image (fun pair => pre pair.2 pair.1)

theorem outside (M B : Finset Pt) (p : Pt) (hp : p ∉ carrier M B) :
    win M B p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hm⟩ := mem_filter.mp hv
  exact hp (mem_image.mpr ⟨(shift v p,v),mem_product.mpr ⟨hm,hv⟩,by simp [pre,shift]⟩)

def left : Finset Pt := ({-2,-1,0,1} : Finset ℤ) ×ˢ ({-2,-1,0,1,2} : Finset ℤ)
def up : Finset Pt := left.image Prod.swap

/-- The empty-window flow vanishes. The two local inequalities remain hypotheses. -/
theorem strict_window (M A : Finset Pt) (F : Finset Pt → ℤ)
    (nonempty : M.Nonempty) (h : ∀ p ∈ A, four M p) (h0 : F ∅ = 0)
    (weak : ∀ p, 0 ≤ bal M A p - div (fun a => F (win M left a))
      (fun a => F ((win M up a).image Prod.swap)) p)
    (strong : ∀ p ∈ M, (∀ q ∈ M, p.2 ≤ q.2 ∧ (q.2 = p.2 → p.1 ≤ q.1)) →
      22 ≤ bal M A p - div (fun a => F (win M left a))
      (fun a => F ((win M up a).image Prod.swap)) p) :
    2*A.card < 3*M.card := by
  refine strict M A (carrier M left ∪ carrier M up) _ _ nonempty h ?_ weak strong
  intro p hp
  simp only [mem_union,not_or] at hp
  simp [outside M left p hp.1,outside M up p hp.2,h0]

#print axioms strict_window


theorem padding (M A : Finset Pt) (h : ∀ p ∈ A, four M p) (d : ℕ) :
    ∃ N : Finset Pt, N.card = M.card + d ∧ ∀ p ∈ A, four N p := by
  induction d with
  | zero => exact ⟨M,rfl,h⟩
  | succ d ih =>
    obtain ⟨N,hn,hN⟩ := ih
    obtain ⟨q,_,hy⟩ := exists_max_image (insert ((0,0):Pt) (N ∪ A)) Prod.snd
      (insert_nonempty _ _)
    let w : Pt := (0,q.2+2)
    have hw : w ∉ N := by
      intro hw
      have := hy w (by simp [hw])
      dsimp [w] at this
      omega
    refine ⟨insert w N,by rw [card_insert_of_notMem hw,hn]; omega,?_⟩
    intro p hp
    obtain ⟨hnp,hc⟩ := hN p hp
    have hyp : p.2 ≤ q.2 := hy p (by simp [hp])
    have hne : p ≠ w := by intro e; rw [e] at hyp; dsimp [w] at hyp; omega
    have hfar : ¬ near p w := by unfold near; dsimp [w]; omega
    refine ⟨by simp [hne,hnp],?_⟩
    unfold cnt at hc ⊢
    rw [sum_insert hw,ite_eq_right hfar,zero_add,hc]

theorem interval (b n : ℕ) (hn : 10*(b+2)^2 ≤ n) :
    ∃ k : ℕ, b ≤ k ∧ 10*(k+2)^2 ≤ n ∧ n < 10*(k+3)^2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨b,le_rfl,le_rfl,by ring_nf; omega⟩
  | succ n _ ih =>
    obtain ⟨k,hk,hl,hu⟩ := ih
    by_cases h : n+1 < 10*(k+3)^2
    · exact ⟨k,hk,by omega,h⟩
    · exact ⟨k+1,by omega,by change 10*(k+3)^2 ≤ n+1; omega,by nlinarith⟩

theorem eventual (t : ℕ) (ht : 0 < t) (n : ℕ) (hn : 10*(24*t+2)^2 ≤ n) :
    ∃ M A : Finset Pt, M.card = n ∧ (∀ p ∈ A, four M p) ∧
      (3*t-1)*n < 2*t*A.card := by
  obtain ⟨k,hk,hl,hu⟩ := interval (24*t) n hn
  obtain ⟨M,A,hm,ha,h⟩ := construction k
  obtain ⟨N,hN,hg⟩ := padding M A h (n-M.card)
  refine ⟨N,A,by omega,hg,?_⟩
  rw [ha,Nat.sub_mul]
  have h₁ : 24*t*k ≤ k*k := Nat.mul_le_mul_right _ hk
  have h₂ : 3*t*n ≤ 3*t*(10*(k+3)^2) := Nat.mul_le_mul_left _ hu.le
  have h₃ : 3*t*n < 2*t*(15*k^2)+n := by nlinarith
  have h₄ : 0 < 2*t*(15*k^2) := Nat.mul_pos (by omega) (Nat.mul_pos (by decide)
    (Nat.pow_pos (by omega)))
  omega

#print axioms eventual
end P14
