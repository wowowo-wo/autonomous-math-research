import RootedBallCounts.UpperMinorTheorem

/-! Express the separator input directly in terms of induced subgraphs. -/
namespace RootedBallCounts.Pieces
open Real SimpleGraph Finset
noncomputable section
open scoped Classical

variable {T : ℕ → Type} (M : ∀ n, T n → SimpleGraph (Fin n))
variable {n : ℕ}

def Separator (H : ℝ) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ i : T n, ∃ U W : Finset (Fin n),
    U ∪ W = univ ∧
    (∀ x y, (M n i).Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ W ∧ y ∈ W)) ∧
    3*(U.card-(U ∩ W).card) ≤ 2*n ∧ 3*(W.card-(U ∩ W).card) ≤ 2*n ∧
    ((U ∩ W).card:ℝ) ≤ H * √(n:ℝ) ∧
    member M ((M n i).induce (↑U)) ∧ member M ((M n i).induce (↑W))

private theorem join_child {V A B : Type} [DecidableEq V] [Fintype A] [Fintype B]
    (G : SimpleGraph V) (U W : Finset V)
    (cover : ∀ x, x ∈ U ∨ x ∈ W)
    (edges : ∀ x y, G.Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ W ∧ y ∈ W))
    {L : SimpleGraph A} {R : SimpleGraph B}
    (a : L ≃g G.induce (↑U)) (b : R ≃g G.induce (↑W)) :
    ∃ j : Glue.Join G.Adj L.Adj R.Adj, j.overlap.card ≤ (U ∩ W).card := by
  let f : A ⊕ B → V := Sum.elim (fun x => (a x).val) (fun y => (b y).val)
  have left (x : V) (hx : x ∈ U) : f (.inl (a.symm ⟨x,hx⟩)) = x :=
    congrArg Subtype.val (a.apply_symm_apply _)
  have right (x : V) (hx : x ∈ W) : f (.inr (b.symm ⟨x,hx⟩)) = x :=
    congrArg Subtype.val (b.apply_symm_apply _)
  have onto : Function.Surjective f := by
    intro x
    rcases cover x with hx | hx
    · exact ⟨_,left x hx⟩
    · exact ⟨_,right x hx⟩
  have union (x y : V) : G.Adj x y ↔
      ∃ p q, f p = x ∧ f q = y ∧ Glue.sameSide L.Adj R.Adj p q := by
    constructor
    · intro h
      rcases edges x y h with hU | hW
      · exact ⟨_,_,left _ hU.1,left _ hU.2,a.symm.map_adj_iff.mpr h⟩
      · exact ⟨_,_,right _ hW.1,right _ hW.2,b.symm.map_adj_iff.mpr h⟩
    · rintro ⟨p,q,rfl,rfl,h⟩
      cases p <;> cases q
      · exact a.map_adj_iff.mpr h
      · contradiction
      · contradiction
      · exact b.map_adj_iff.mpr h
  let j : Glue.Join G.Adj L.Adj R.Adj :=
    ⟨f,onto,fun _ _ e => a.injective (Subtype.ext e),
      fun _ _ e => b.injective (Subtype.ext e),union⟩
  refine ⟨j,?_⟩
  apply card_le_card_of_injOn (fun p => j.map (.inl p.1))
  · rintro ⟨x,y⟩ h
    apply mem_inter.mpr
    refine ⟨(a x).property,?_⟩
    change j.map (.inl x) ∈ W
    rw [(j.cross _ _).mp h]
    exact (b y).property
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
    have hy := (j.cross x y).mp hx
    have hv := (j.cross u v).mp hu
    exact Prod.ext (j.left eq) (j.right (hy.symm.trans (eq.trans hv)))

theorem split_of_separator {H : ℝ} {N : ℕ} (hh : 0 ≤ H) (size : 6 ≤ N)
    (big : (40*H)^4 ≤ N) (sep : Separator M H N) :
    Glue.Splits (fun n i => (M n i).Adj) H N := by
  intro n hn
  let k := ⌊H * √(n:ℝ)⌋₊
  have hk : (k:ℝ) ≤ H * √(n:ℝ) := Nat.floor_le (by positivity)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have small : 12*k ≤ n := by
    have pos : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have low : 1 ≤ Glue.root n := by linarith [Glue.root_low n2]
    have large : 40*H ≤ Glue.root n :=
      le_of_pow_le_pow_left₀ (n := 4) (by decide) (Glue.root_nonneg _)
        ((big.trans (Nat.cast_le.mpr hn)).trans_eq (Glue.root_four pos).symm)
    rw [← Glue.root_two] at hk
    have h : 12*(k:ℝ) ≤ n := by
      linarith only [hk,mul_le_mul_of_nonneg_right large (sq_nonneg (Glue.root n)),
        pow_le_pow_right₀ low (show 3 ≤ 4 by decide),Glue.root_four pos,
        Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h
  refine ⟨k,hk,?_⟩
  intro i
  obtain ⟨U,W,cov,edges,u,w,over,⟨l,⟨a⟩⟩,⟨r,⟨b⟩⟩⟩ := sep n hn i
  have cap : (U ∩ W).card ≤ k := Nat.le_floor over
  have eq := card_union_add_card_inter U W
  rw [cov,card_univ,Fintype.card_fin] at eq
  have eu : Fintype.card (↑U : Set (Fin n)) = U.card := by simp
  have ew : Fintype.card (↑W : Set (Fin n)) = W.card := by simp
  let p : Glue.Sizes n k := ⟨(⟨Fintype.card (↑U : Set (Fin n)),by omega⟩,
    ⟨Fintype.card (↑W : Set (Fin n)),by omega⟩),by simp only [Glue.Feasible]; omega⟩
  have cover (x : Fin n) : x ∈ U ∨ x ∈ W :=
    mem_union.mp (by rw [cov]; exact mem_univ _)
  obtain ⟨j,hj⟩ := join_child _ U W cover edges a.symm b.symm
  exact ⟨p,l,r,j,hj.trans cap⟩

end
end RootedBallCounts.Pieces
