import Multicoloring.ArithmeticPowers

/-! A path decomposition from the times of the additions and their inputs. -/

namespace Multicoloring.Arithmetic

open Data

def HasPathDecomposition {V : Type} (U : V → Set V) (b : ℕ) : Prop :=
  ∃ (h : ℕ) (B : Fin (h+1) → Set V),
    (∀ i, (B i).ncard ≤ b) ∧
    (∀ x, ∃ i, x ∈ B i) ∧
    (∀ x y, y ∈ U x → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∀ i j k, i ≤ j → j ≤ k → ∀ x, x ∈ B i → x ∈ B k → x ∈ B j

namespace Path

variable {ι κ : Type} {h : ℕ}
variable (a : ι → Fin (h+1)) (b : κ → Fin (h+1))

def near (n x : Fin (h+1)) : Prop := n.val ≤ x.val ∧ x.val ≤ n.val+1

def bag (n : Fin (h+1)) : Set (Vertex ι κ) := {x |
  match x with
  | .inl _ => True
  | .inr (.inl (.inl i,_,_)) => near n (a i)
  | .inr (.inl (.inr (k,_),_,_)) => b k = n
  | .inr (.inr (.inl (k,_,_))) => b k = n
  | .inr (.inr (.inr k)) => b k = n}

theorem covered (x : Vertex ι κ) : ∃ n, x ∈ bag a b n := by
  rcases x with i|⟨i|⟨k,r⟩,j,l⟩|⟨k,i,c⟩|k
  · exact ⟨0,trivial⟩
  · exact ⟨a i,le_rfl,Nat.le_succ _⟩
  all_goals exact ⟨b k,rfl⟩

theorem convex (i j k : Fin (h+1)) (ij : i ≤ j) (jk : j ≤ k)
    (x : Vertex ι κ) (hi : x ∈ bag a b i) (hk : x ∈ bag a b k) :
    x ∈ bag a b j := by
  rcases x with t|⟨t|⟨l,r⟩,u,v⟩|⟨l,t,c⟩|l <;>
    simp [bag,near] at hi hk ⊢ <;> omega

theorem adjacent (g : Data ι κ) (span : ∀ k i, near (b k) (a (g.D k i)))
    (x y : Vertex ι κ) (edge : y ∈ g.adj x) :
    ∃ n, x ∈ bag a b n ∧ y ∈ bag a b n := by
  let R (u v : Vertex ι κ) := ∃ n, u ∈ bag a b n ∧ v ∈ bag a b n
  have one (l : Label ι κ) (i j p q : Fin 3) : R (port l i j) (port l p q) := by
    rcases l with t|⟨k,r⟩
    · exact ⟨a t,⟨le_rfl,Nat.le_succ _⟩,le_rfl,Nat.le_succ _⟩
    · exact ⟨b k,rfl,rfl⟩
  have sides (k : κ) (i : Fin 3) (c : Bool) (j l : Fin 3) :
      port (g.side k i c) j l ∈ bag a b (b k) := by
    cases c
    · exact span k i
    · exact rfl
  apply g.permits (R := R) (fun {_ _} ⟨i,hj,hk⟩ => ⟨i,hk,hj⟩) _ edge
  constructor
  · exact fun _ _ _ => ⟨0,trivial,trivial⟩
  · intro l i j k _ _
    obtain ⟨n,u⟩ := covered a b (port l i j)
    exact ⟨n,u,trivial⟩
  · exact fun l i j _ => one l i j j i
  · exact fun l => one l _ _ _ _
  · exact fun l => one l _ _ _ _
  · exact fun l => one l _ _ _ _
  · exact ⟨a g.o,trivial,le_rfl,Nat.le_succ _⟩
  · exact fun k _ _ => ⟨b k,rfl,trivial⟩
  · exact fun k i c => ⟨b k,rfl,sides k i c _ _⟩
  · exact fun k i c => ⟨b k,rfl,sides k i (!c) _ _⟩
  all_goals exact fun k => ⟨b k,rfl,rfl⟩

theorem bag_card [Finite ι] [Finite κ] (n : Fin (h+1)) :
    (bag a b n).ncard ≤ 3 + 9 * Nat.card {i // near n (a i)} +
      34 * Nat.card {k // b k = n} := by
  let S := {i // near n (a i)}
  let T := {k // b k = n}
  let f : Vertex S T → ↥(bag a b n)
    | .inl i => ⟨axis i,trivial⟩
    | .inr (.inl (.inl i,j,l)) => ⟨port (.inl i.val) j l,i.property⟩
    | .inr (.inl (.inr (k,r),j,l)) => ⟨port (.inr (k.val,r)) j l,k.property⟩
    | .inr (.inr (.inl (k,j,c))) => ⟨check k.val j c,k.property⟩
    | .inr (.inr (.inr k)) => ⟨mix k.val,k.property⟩
  have onto : Function.Surjective f := by
    rintro ⟨i|⟨t|⟨k,r⟩,j,l⟩|⟨k,j,c⟩|k,hx⟩
    · exact ⟨axis i,rfl⟩
    · exact ⟨port (.inl ⟨t,hx⟩) j l,rfl⟩
    · exact ⟨port (.inr (⟨k,hx⟩,r)) j l,rfl⟩
    · exact ⟨check ⟨k,hx⟩ j c,rfl⟩
    · exact ⟨mix ⟨k,hx⟩,rfl⟩
  rw [← Nat.card_coe_set_eq, ← Data.order]
  exact Nat.card_le_card_of_surjective f onto

theorem local_size (n : Fin (h+1)) :
    Nat.card {i : Fin (h+1) // near n i} ≤ 2 := by
  let f : {i : Fin (h+1) // near n i} → Fin 2 := fun i =>
    ⟨i.val.val - n.val, by have u := i.property; unfold near at u; omega⟩
  have inj : Function.Injective f := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ eq
    have := congrArg Fin.val eq
    simp [near,f] at hi hj this
    exact Subtype.ext (Fin.ext (by simp; omega))
  simpa using Nat.card_le_card_of_injective f inj

theorem gate_size (n : Fin (h+1)) :
    Nat.card {i : Fin h // i.castSucc = n} ≤ 1 := by
  have : Subsingleton {i : Fin h // i.castSucc = n} := by
    constructor
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    exact Subtype.ext (Fin.castSucc_injective h (hi.trans hj.symm))
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr this

theorem chain_path (h : ℕ) : HasPathDecomposition (chain h).adj 55 := by
  refine ⟨h,bag id Fin.castSucc,fun n => ?_,covered _ _,adjacent _ _ _ ?_,convex _ _⟩
  · apply (bag_card _ _ n).trans
    simp only [id_eq]
    have := local_size n
    have := gate_size n
    omega
  · intro k i
    fin_cases i <;> simp [near,chain]
end Path
end Multicoloring.Arithmetic
