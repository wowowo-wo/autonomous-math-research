import LevelTrees.Device

/-! # A two-arm replacement network

A pair index is either on the direct arm or on the second arm. Its two
vertices are consecutive. In the underlying tree every fresh vertex
indexes its own incoming edge. One last edge leads to the old right
endpoint. An extra link from the end of the second arm completes a
second route of the same length.
-/

namespace LevelTrees.Gadget
open scoped Classical
noncomputable section

abbrev Pair (a b : ℕ) := Fin a ⊕ Fin b
abbrev Fresh (a b : ℕ) := Pair a b × Bool
abbrev Edge (a b : ℕ) := Fresh a b ⊕ Unit
abbrev Vertex (a b : ℕ) := Fresh a b ⊕ Bool

variable {a b n : ℕ}

/-- Vertex reached after passing the first k pairs in an arm. -/
def afterPairs (tag : Fin n → Pair a b) : (k : ℕ) → k ≤ n → Vertex a b
  | 0, _ => L _
  | k+1, hk => .inl (tag ⟨k, hk⟩, true)

def prev : Pair a b → Vertex a b
  | .inl i => afterPairs .inl i.val (Nat.le_of_lt i.isLt)
  | .inr i => afterPairs .inr i.val (Nat.le_of_lt i.isLt)

def left : Edge a b → Vertex a b
  | .inl (i, false) => prev i
  | .inl (i, true) => .inl (i, false)
  | .inr _ => afterPairs .inl a le_rfl

def right : Edge a b → Vertex a b
  | .inl x => .inl x
  | .inr _ => R _

def weight (D g e : ℝ) : Edge a b → ℝ
  | .inl (_, true) => D
  | .inl (.inl _, false) => g
  | .inl (.inr _, false) => e
  | .inr _ => g

def past (i j : Fin n) (s t : Bool) : Bool :=
  decide (i.val < j.val ∨ (i.val = j.val ∧ (s = false ∨ t = true)))

/-- The cut at an incoming edge consists of the remaining part of its arm. -/
def cut : Edge a b → Vertex a b → Bool
  | .inr _, .inr t => t
  | .inl (.inl _, _), .inr t => t
  | .inl (.inl i, s), .inl (.inl j, t) => past i j s t
  | .inl (.inr i, s), .inl (.inr j, t) => past i j s t
  | _, _ => false

lemma direct_cut (j : Edge a b) (k : ℕ) (hk : k ≤ a) :
    cut j (afterPairs .inl k hk) =
      match j with
      | .inl (.inl i, _) => decide (i.val < k)
      | _ => false := by
  rcases j with ⟨(i|i),s⟩|⟨⟩ <;> cases k <;>
    simp [afterPairs, L, cut, past]
  rw [Bool.eq_iff_iff]
  simp
  omega

lemma second_cut (j : Edge a b) (k : ℕ) (hk : k ≤ b) :
    cut j (afterPairs .inr k hk) =
      match j with
      | .inl (.inr i, _) => decide (i.val < k)
      | _ => false := by
  rcases j with ⟨(i|i),s⟩|⟨⟩ <;> cases k <;>
    simp [afterPairs, L, cut, past]
  rw [Bool.eq_iff_iff]
  simp
  omega

lemma entry_cut (i j : Fin n) (s : Bool) :
    (decide (i < j) ≠ past i j s false) ↔ (i = j ∧ s = false) := by
  cases s <;> simp [past, Ne, Fin.ext_iff]
  omega

lemma pair_cut (i j : Fin n) (s : Bool) :
    (past i j s false ≠ past i j s true) ↔ (i = j ∧ s = true) := by
  cases s <;> simp [past, Ne, Fin.ext_iff]
  omega

theorem basis (i j : Edge a b) : cut i (left j) ≠ cut i (right j) ↔ i = j := by
  rcases i with ⟨(i|i),s⟩|⟨⟩ <;> rcases j with ⟨(j|j),(_|_)⟩|⟨⟩ <;>
    simp only [left, prev, right, direct_cut, second_cut] <;>
    simp [cut, entry_cut, pair_cut]

/-- Along an arm, equality across every entry edge and every matched pair
propagates the value at the old left endpoint. -/
lemma follow (tag : Fin n → Pair a b) (f : Vertex a b → Bool)
    (hf : ∀ i : Fin n, f (afterPairs tag i.val (Nat.le_of_lt i.isLt)) =
                        f (.inl (tag i, true))) (k : ℕ) (hk : k ≤ n) :
    f (L _) = f (afterPairs tag k hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (hf ⟨k,hk⟩)

theorem span (f : Vertex a b → Bool)
    (hf : ∀ i, f (left i) = f (right i)) : ∀ x y, f x = f y := by
  have h (i : Pair a b) : f (prev i) = f (.inl (i, true)) :=
    (hf (.inl (i,false))).trans (hf (.inl (i,true)))
  have hd := follow Sum.inl f (fun i => h (.inl i))
  have hs := follow Sum.inr f (fun i => h (.inr i))
  have hp (i : Pair a b) : f (L _) = f (prev i) := by
    cases i with
    | inl j => exact hd _ _
    | inr j => exact hs _ _
  have all (x : Vertex a b) : f (L _) = f x := by
    rcases x with ⟨i,(_|_)⟩|(_|_)
    · exact (hp i).trans (hf (.inl (i,false)))
    · exact (hp i).trans (h i)
    · rfl
    · exact (hd a le_rfl).trans (hf (.inr ()))
  exact fun x y => (all x).symm.trans (all y)

end
end LevelTrees.Gadget
