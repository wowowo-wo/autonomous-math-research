import R013P14
namespace P14
open Finset

instance decFour (M : Finset Pt) (p : Pt) : Decidable (four M p) := by
  unfold four
  infer_instance

private def neighbors (p : Pt) : Finset Pt :=
  {(p.1+(-1),p.2+(-1)),
   (p.1+0,p.2+(-1)),
   (p.1+1,p.2+(-1)),
   (p.1+(-1),p.2+0),
   (p.1+1,p.2+0),
   (p.1+(-1),p.2+1),
   (p.1+0,p.2+1),
   (p.1+1,p.2+1)}

private lemma mem_neighbors (p q : Pt) : q ∈ neighbors p ↔ near p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,b⟩ := q
  simp only [neighbors, mem_insert, mem_singleton, near, ne_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  · intro h
    rcases (show a=x-1 ∨ a=x ∨ a=x+1 by omega) with hx|hx|hx <;>
      rcases (show b=y-1 ∨ b=y ∨ b=y+1 by omega) with hy|hy|hy <;>
      subst a <;> subst b <;> omega

set_option maxHeartbeats 800000 in
lemma cnt_sum (s : Finset Pt) (p : Pt) :
    cnt s p = ↑(((if (p.1+(-1),p.2+(-1)) ∈ s then 1 else 0) +
      (if (p.1+0,p.2+(-1)) ∈ s then 1 else 0) +
      (if (p.1+1,p.2+(-1)) ∈ s then 1 else 0) +
      (if (p.1+(-1),p.2+0) ∈ s then 1 else 0) +
      (if (p.1+1,p.2+0) ∈ s then 1 else 0) +
      (if (p.1+(-1),p.2+1) ∈ s then 1 else 0) +
      (if (p.1+0,p.2+1) ∈ s then 1 else 0) +
      (if (p.1+1,p.2+1) ∈ s then 1 else 0)) : ℕ) := by
  have he : s.filter (near p) = (neighbors p).filter (· ∈ s) := by
    ext q
    simp only [mem_filter, mem_neighbors, and_comm]
  rw [cnt_card, he]
  congr 1
  have hs : ((neighbors p).filter (· ∈ s)).card =
      ∑ q ∈ neighbors p, if q ∈ s then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hs]
  unfold neighbors
  repeat rw [Finset.sum_insert (by simp [Prod.mk.injEq])]
  rw [Finset.sum_singleton]
  simp only [Nat.add_assoc]

lemma g_le (M A : Finset Pt) (p : Pt) (h : ∀ q ∈ A, four M q) :
    cnt A p ≤ ↑(((if four M (p.1+(-1),p.2+(-1)) then 1 else 0) +
      (if four M (p.1+0,p.2+(-1)) then 1 else 0) +
      (if four M (p.1+1,p.2+(-1)) then 1 else 0) +
      (if four M (p.1+(-1),p.2+0) then 1 else 0) +
      (if four M (p.1+1,p.2+0) then 1 else 0) +
      (if four M (p.1+(-1),p.2+1) then 1 else 0) +
      (if four M (p.1+0,p.2+1) then 1 else 0) +
      (if four M (p.1+1,p.2+1) then 1 else 0)) : ℕ) := by
  have one (q : Pt) : (if q ∈ A then 1 else 0 : ℕ) ≤ (if four M q then 1 else 0) := by
    by_cases ha : q ∈ A
    · simp [ha, h q ha]
    · simp [ha]
  rw [cnt_sum]
  apply Int.ofNat_le.mpr
  repeat' first | apply Nat.add_le_add | apply one

#print axioms cnt_sum
#print axioms g_le
end P14
