import Sweep65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h}

theorem sizeArms65 (S : Spider) : S.arms+1≤size65 S := by
  have gen (l : List Nat) (p : ∀ i∈l, 1≤S.len i) : l.length≤(l.map S.len).sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have := p a (by simp)
      have := ih (fun i m => p i (by simp [m]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have q := gen (List.range' 1 S.arms) (by
    intro i u
    obtain ⟨j,v,w⟩ := List.mem_range'.mp u
    apply S.pos <;> omega)
  rw [List.length_range'] at q
  unfold size65 sum
  omega

def layerBudget65 (N : Nat) := N*(N+1)^57*((N+1)^4+29)

def bill65 (F : Frame b) (r : Nat) :=
  let N := cap65 S h
  let M := factory F.L.track F.R.track b.e N
  writes M b.e (r+1) N (lengths65 b) (r+1+(lengths65 b).length+1)*((N+1)^4+29)

theorem billBound65 (F : Frame b) {r : Nat} (u : r≤S.arms) (hh : h≤size65 S) :
    bill65 F r ≤ layerBudget65 (4*size65 S) := by
  have d := sizeArms65 S
  have n : cap65 S h≤4*size65 S := by unfold cap65;omega
  have f := fuelBound65 b u
  have t := Nat.add_le_add_right n 1
  unfold bill65 layerBudget65
  simp only [writeCount]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans f n) (Nat.pow_le_pow_left t 57))
    (Nat.add_le_add_right (Nat.pow_le_pow_left t 4) 29)

def chargeAll65 {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

theorem sumBound65 {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (u : ∀ i∈l, f i≤m) : chargeAll65 l f ≤ l.length*m := by
  unfold chargeAll65
  induction l with
  | nil => simp
  | cons a t ih =>
    have := u a (by simp)
    have := ih (fun i h' => u i (by simp [h']))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def total65 (S : Spider) (h : Nat) :=
  chargeAll65 (books S h) fun b =>
    chargeAll65 (frames b) fun F =>
      chargeAll65 (List.range (S.arms+1)) (bill65 F)

def poly65 (n : Nat) :=
  ((n+1)*(2*(n*n))) * ((n+1)^8 * (n * layerBudget65 (4*n)))

theorem totalBound65 (hh : h≤size65 S) : total65 S h≤poly65 (size65 S) := by
  have d := sizeArms65 S
  have t := Nat.add_le_add_right hh 1
  unfold total65 poly65
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (Nat.le_trans (bookCount S h) (Nat.mul_le_mul t
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul d d)))) (Nat.le_refl _))
  intro b _
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (Nat.le_trans (frameCount b) (Nat.pow_le_pow_left t 8)) (Nat.le_refl _))
  intro F _
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (by rw [List.length_range];exact d) (Nat.le_refl _))
  intro r v
  exact billBound65 F (List.mem_range.mp v |> Nat.le_of_lt_succ) hh

#print axioms totalBound65
end Cooling65.Packing
