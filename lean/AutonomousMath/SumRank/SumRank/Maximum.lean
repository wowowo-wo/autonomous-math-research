import SumRank.Threshold
import SumRank.LevelsMinor

/-! # List errors for the maximum metric

Partition the matched pairs by a coordinate attaining their distance.
On either part, projecting to that coordinate preserves the diagonal
score and can only decrease competing scores.
-/

namespace SumRank
noncomputable section
open Finset
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
  {a b t : ℝ} {m n k : ℕ}

def maxDist (d : X → X → ℝ) (e : Y → Y → ℝ) (x y : X × Y) :=
  max (d x.1 y.1) (e x.2 y.2)

private theorem part_size {M : Fin m → Fin m → ℝ} (gap : Gap M t)
    (h : Lists d n a) (le : a ≤ t) (x y : Fin m → X) (S : Finset (Fin m))
    (same : ∀ i ∈ S, M i i = d (x i) (y i))
    (up : ∀ i j, d (x i) (y j) ≤ M i j) : S.card < n := by
  by_contra! large
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card S by simpa using large)
  let g : Fin n → Fin m := fun i => (f i).1
  have inj : Function.Injective g := fun _ _ eq => f.injective (Subtype.ext eq)
  apply h (x ∘ g) (y ∘ g)
  intro p ne
  have eq : (∑ i, M (g i) (g i)) = ∑ i, d (x (g i)) (y (g i)) :=
    sum_congr rfl fun i _ => same _ (f i).property
  have bound : (∑ i, d (x (g i)) (y (g (p i)))) ≤ ∑ i, M (g i) (g (p i)) :=
    sum_le_sum fun _ _ => up _ _
  exact (le.trans_lt (gap.restrict inj p ne)).trans_le (sub_le_sub eq.le bound)

theorem lists_max (h : Lists d n a) (g : Lists e k b) :
    Lists (maxDist d e) (n+k-1) (max a b) := by
  intro x y gap
  let first i := e (x i).2 (y i).2 ≤ d (x i).1 (y i).1
  have l := part_size gap h (le_max_left _ _) (Prod.fst ∘ x) (Prod.fst ∘ y)
    (univ.filter first) (fun _ hi => max_eq_left (mem_filter.mp hi).2)
    (fun _ _ => le_max_left _ _)
  have r := part_size gap g (le_max_right _ _) (Prod.snd ∘ x) (Prod.snd ∘ y)
    (univ.filter fun i => ¬first i)
    (fun _ hi => max_eq_right (le_of_not_ge (mem_filter.mp hi).2))
    (fun _ _ => le_max_right _ _)
  have total := card_filter_add_card_filter_not (s := univ) first
  rw [card_univ,Fintype.card_fin] at total
  omega

theorem max_errors (p : a ∈ errors d) (q : b ∈ errors e) :
    max a b ∈ errors (maxDist d e) := by
  obtain ⟨nn,n,hn,h⟩ := p
  obtain ⟨_,k,hk,g⟩ := q
  exact ⟨nn.trans (le_max_left _ _),n+k-1,by omega,lists_max h g⟩

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
theorem max_errors_left (nd : ∀ x y, 0 ≤ d x y) (ze : ∀ y, e y y = 0)
    (p : t ∈ errors (maxDist d e)) : t ∈ errors d := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  apply pull_errors (f := fun x => (x,y)) _ p
  intro u v
  exact max_eq_left ((ze y).trans_le (nd u v))

omit [Nonempty Y] in
theorem max_errors_right (ne : ∀ x y, 0 ≤ e x y) (zd : ∀ x, d x x = 0)
    (p : t ∈ errors (maxDist d e)) : t ∈ errors e := by
  obtain ⟨x⟩ := ‹Nonempty X›
  apply pull_errors (f := fun y => (x,y)) _ p
  intro u v
  exact max_eq_right ((zd x).trans_le (ne u v))

variable (nd : ∀ x y, 0 ≤ d x y) (ne : ∀ x y, 0 ≤ e x y)
  (zd : ∀ x, d x x = 0) (ze : ∀ y, e y y = 0)
include nd ne zd ze

theorem maximum (p : IsGLB (errors d) a) (q : IsGLB (errors e) b) :
    IsGLB (errors (maxDist d e)) (max a b) := by
  constructor
  · intro t ht
    exact max_le (p.1 (max_errors_left nd ze ht)) (q.1 (max_errors_right ne zd ht))
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨x,hx,_,lx⟩ := p.exists_between (lt_add_of_pos_right a pos)
  obtain ⟨y,hy,_,ly⟩ := q.exists_between (lt_add_of_pos_right b pos)
  exact (ht (max_errors hx hy)).trans (max_le
    (lx.le.trans (add_le_add_left (le_max_left _ _) _))
    (ly.le.trans (add_le_add_left (le_max_right _ _) _)))

theorem finite_max_iff : (errors (maxDist d e)).Nonempty ↔
    (errors d).Nonempty ∧ (errors e).Nonempty := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨⟨t,max_errors_left nd ze h⟩,⟨t,max_errors_right ne zd h⟩⟩
  rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
  exact ⟨max a b,max_errors p q⟩

end
end SumRank
