import SumRank.Product

/-! # Infimal errors for uniformly bounded list lengths -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {a b : ℝ}

def errors (d : X → X → ℝ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∃ n ≥ 2, Lists d n B}

def swapErrors (d : X → X → ℝ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∃ n ≥ 2, Swaps d n B}

theorem swaps_subset (d : X → X → ℝ) : swapErrors d ⊆ errors d := by
  rintro t ⟨nn,n,hn,g⟩
  exact ⟨nn,n,hn,g.bound⟩

theorem approximate (h : a ∈ errors d) (le : a < b) : b ∈ swapErrors d := by
  obtain ⟨nn,n,_,l⟩ := h
  exact ⟨nn.trans le.le,Bound.swaps l nn le⟩

theorem zero_iff (d : X → X → ℝ) : 0 ∈ errors d ↔ 0 ∈ swapErrors d := by
  refine ⟨?_,fun h => swaps_subset d h⟩
  rintro ⟨_,n,_,g⟩
  obtain ⟨N,h⟩ := zero_test n
  exact ⟨le_rfl,N+2,by omega,Bound.test g le_rfl (h _ (by omega))⟩

theorem same_threshold (d : X → X → ℝ) (a : ℝ) :
    IsGLB (errors d) a ↔ IsGLB (swapErrors d) a := by
  have up {c : ℝ} (s : c ∈ lowerBounds (swapErrors d)) : c ∈ lowerBounds (errors d) := by
    intro x hx
    exact le_of_forall_pos_le_add fun ε pos => s (approximate hx (lt_add_of_pos_right _ pos))
  exact ⟨fun h => ⟨fun _ t => h.1 (swaps_subset d t),fun _ t => h.2 (up t)⟩,
    fun h => ⟨up h.1,fun _ t => h.2 (fun _ z => t (swaps_subset d z))⟩⟩

theorem swap_product (p : a ∈ swapErrors d) (q : b ∈ swapErrors e) :
    a+b ∈ swapErrors (sumDist d e) := by
  obtain ⟨nn,_,_,s⟩ := p
  obtain ⟨nt,_,_,u⟩ := q
  exact ⟨add_nonneg nn nt,s.product u⟩

theorem expensive [Nonempty X] (p : IsGLB (swapErrors d) a) (lt : b < a)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : Fin n → X, ∀ i j, i ≠ j → b < loss (fun s t => d (x s) (y t)) i j := by
  by_cases neg : b < 0
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨fun _ => x,fun _ => x,fun _ _ _ => ?_⟩
    unfold loss
    linarith
  by_contra! bad
  exact lt.not_ge (p.1 (show b ∈ swapErrors d from ⟨le_of_not_gt neg,n,hn,bad⟩))

theorem add_swap [Nonempty X] [Nonempty Y]
    (p : IsGLB (swapErrors d) a) (q : IsGLB (swapErrors e) b) :
    IsGLB (swapErrors (sumDist d e)) (a+b) := by
  constructor
  · rintro t ⟨_,n,hn,g⟩
    apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨x,y,ex⟩ := expensive p (show a-ε/2 < a by linarith) hn
    obtain ⟨u,v,ey⟩ := expensive q (show b-ε/2 < b by linarith) hn
    obtain ⟨i,j,ne,s⟩ := g (fun i => (x i,u i)) (fun i => (y i,v i))
    have h := ex i j ne
    have l := ey i j ne
    unfold loss at h l s
    simp only [sumDist] at s
    linarith
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨x,hx,_,x'⟩ := p.exists_between (show a < a+ε/2 by linarith)
  obtain ⟨y,hy,_,y'⟩ := q.exists_between (show b < b+ε/2 by linarith)
  exact (ht (swap_product hx hy)).trans (by linarith)

theorem additive [Nonempty X] [Nonempty Y]
    (p : IsGLB (errors d) a) (q : IsGLB (errors e) b) :
    IsGLB (errors (sumDist d e)) (a+b) :=
  (same_threshold _ _).mpr (add_swap ((same_threshold _ _).mp p) ((same_threshold _ _).mp q))

theorem pull_errors {f : Y → X} (h : ∀ x y, d (f x) (f y) = e x y)
    (p : a ∈ errors d) : a ∈ errors e := by
  obtain ⟨nn,n,hn,l⟩ := p
  refine ⟨nn,n,hn,fun x y g => l (f ∘ x) (f ∘ y) ?_⟩
  simpa only [Function.comp_apply,h] using g

end
end SumRank
