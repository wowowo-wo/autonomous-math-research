import ShiftGraphs.Bit
import ShiftGraphs.Common

/-! # A common central string on each component -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n r a q k : ℕ}

def Visible (n : ℕ) (c : Word A → Fin q) : Prop :=
  ∀ x y, (∀ i, i < n → x i = y i) → c x = c y

def Core (D : A → A → Prop) (n r : ℕ) (c : Word A → Fin q) : Prop :=
  ∀ x y, Valid D n x → Valid D n y → c x = c y →
    ∀ d : ℤ, -(r:ℤ) ≤ d → d ≤ r →
    (∀ i k : ℕ, r ≤ i → i+r < n → (i:ℤ) = k+d → x i = y k) →
    (∀ i k : ℕ, r ≤ k → k+r < n → (i:ℤ) = k+d → x i = y k) →
    ∀ i : ℕ, 5*r ≤ i → i+5*r < n → x i = y i

theorem core_exists (hr : 1 ≤ r) (ha : 4 ≤ a) (hn : 20*r < n)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ r → Proper D j (tower (a + (n-1-4*r)/j))) :
    ∃ c : Word A → Fin (((tower a)^2)^(r*r)), Visible n c ∧ Core D n r c := by
  obtain ⟨c, vis, fold⟩ := tuples hr ha hn h
  refine ⟨c, vis, ?_⟩
  intro x y vx vy eq d dl du f g i hi ht
  rcases lt_trichotomy d 0 with hd|hd|hd
  · let j := (-d).toNat
    have h' (i : ℕ) (hl : r ≤ i) (hu : i+r < n) : x i = y (i+j) :=
      f i (i+j) hl hu (by dsimp [j]; omega)
    rw [h' i (by omega) (by omega)]
    exact (fold y x vy vx eq.symm j (by dsimp [j]; omega) (by dsimp [j]; omega)
      h' i hi ht).symm
  · exact f i i (by omega) (by omega) (by omega)
  · let j := d.toNat
    have h' (i : ℕ) (hl : r ≤ i) (hu : i+r < n) : y i = x (i+j) :=
      (g (i+j) i hl hu (by dsimp [j]; omega)).symm
    rw [h' i (by omega) (by omega)]
    exact fold x y vx vy eq j (by dsimp [j]; omega) (by dsimp [j]; omega) h' i hi ht

theorem same_string {B : Type} {c : Word A → B} {f : Word A → ℕ}
    (hs : Serial D) (hk : k < n)
    (hf : ∀ x, Valid D n x → f x ≤ k)
    (he : ∀ x y, Near D n r x y → c x = c y →
        ∀ i, i < n-k → x (i+f x) = y (i+f y))
    {C : ℕ} (hC : ∀ x y, Valid D n x → Valid D n y → f x+2*k+f y ≤ C) :
    Good D n r C c := by
  intro x y vx p
  have key : Valid D n y ∧ ∀ i, i < n-k → x (i+f x) = y (i+f y) := by
    induction p with
    | refl => exact ⟨vx, fun _ _ => rfl⟩
    | @tail u w _ step ih =>
      obtain ⟨l,d,_,walk⟩ := step.1
      exact ⟨walk.valid.2, fun i hi => (ih.2 i hi).trans (he _ _ step.1 step.2 _ hi)⟩
  have b := hf _ vx
  have b' := hf _ key.1
  exact (common hs vx key.1 (m := n-k) (by omega) (by omega) (by omega) key.2).increase
    (by have := hC x y vx key.1; omega)

theorem upper (hs : Serial D) (hr : 1 ≤ r) (ha : 4 ≤ a) (hn : 20*r < n)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ r → Proper D j (tower (a + (n-1-4*r)/j))) :
    Colors D n r (30*r) (((tower a)^2)^(r*r)) := by
  obtain ⟨c, _, co⟩ := core_exists hr ha hn h
  refine ⟨c, same_string (f := fun _ => 5*r) (k := 10*r) hs (by omega)
    (fun _ _ => by omega) ?_ (fun _ _ _ _ => by omega)⟩
  rintro x y ⟨l,d,hl,p⟩ e i hi
  have := p.disp
  apply co x y p.valid.1 p.valid.2 e d (by omega) (by omega) _ _ (i+5*r) (by omega) (by omega)
  · intro a b lo hi f
    exact p.overlap (by omega) (by omega) f
  · intro a b lo hi f
    exact (p.rev.overlap (by omega) (by omega) (by omega)).symm

end ShiftGraphs
