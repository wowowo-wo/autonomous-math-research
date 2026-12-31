import Rips.PathStart
import Rips.Chord

namespace Rips.Lower
open Classical Finset
variable {X A : Type} [AddCommGroup A] {G : Graph X A} {u v : X}

theorem insert_sym (s : Sym G) (c : A) : Sym (insertPair G u v c) := by
  rintro x y a (e|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact Or.inl (s e)
  · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl,neg_neg _⟩)

private theorem insert_deg [Fintype X] (c : A) (x : X) :
    deg (insertPair G u v c) x ≤ deg G x + (if x = u then 1 else 0) +
      (if x = v then 1 else 0) := by
  let B := if x = u then ({v} : Finset X) else ∅
  let C := if x = v then ({u} : Finset X) else ∅
  have sub : adj (insertPair G u v c) x ⊆ adj G x ∪ B ∪ C := by
    intro y hy
    obtain ⟨a,e|⟨h,rfl,_⟩|⟨h,rfl,_⟩⟩ := (mem_filter.mp hy).2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,e⟩))
    · exact mem_union_left _ (mem_union_right _ (by simp [B,h]))
    · exact mem_union_right _ (by simp [C,h])
  have b : B.card = if x = u then 1 else 0 := by unfold B; split <;> simp
  have a : C.card = if x = v then 1 else 0 := by unfold C; split <;> simp
  rw [← b,← a]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)

theorem greedy (n d g : ℕ) (small : 2*(4*(d+1)+1)^g < n) (c : Fin (d*n) → A) :
    ∃ G : Graph (Fin n) A, Sym G ∧ Safe G g ∧ (∀ x y, ∃ m, Route G m x y 0) ∧
      ∀ i, ∃ x y, G x y (c i) := by
  let D := 4*(d+1)
  have aux (k : ℕ) (hk : k ≤ d*n) :
      ∃ H : Graph (Fin n) A, Sym H ∧ Safe H g ∧ (∀ x y, ∃ m, Route H m x y 0) ∧
        (∀ x, deg H x ≤ D) ∧ (∑ x, deg H x) ≤ 2*n+2*k ∧
        ∀ i : Fin (d*n), i.val < k → ∃ x y, H x y (c i) := by
    induction k with
    | zero =>
      refine ⟨pathGraph n A,path_sym,path_safe _,path_connected,fun x =>
        (path_degree x).trans (by unfold D; omega),?_,fun i h => by omega⟩
      refine (sum_le_sum (s := univ) fun x _ => path_degree (A := A) x).trans ?_
      simp [Nat.mul_comm]
    | succ k ih =>
      obtain ⟨H,s,safe,con,hd,hs,prev⟩ := ih (by omega)
      have sum : 2 * (∑ x, deg H x) ≤ Fintype.card (Fin n) * D := by
        rw [Fintype.card_fin]
        unfold D
        nlinarith
      obtain ⟨x,y,hx,hy,far⟩ := find_pair H D g (by unfold D; omega) hd sum
        (by rw [Fintype.card_fin]; exact small)
      have ne : x ≠ y := by
        rintro rfl
        exact (Nat.not_lt_zero _) (far (.nil _))
      let i : Fin (d*n) := ⟨k,hk⟩
      refine ⟨insertPair H x y (c i),insert_sym s _,add_safe s safe far _,?_,?_,?_,?_⟩
      · intro a b
        obtain ⟨m,h⟩ := con a b
        exact ⟨m,h.mono (fun _ _ _ e => Or.inl e)⟩
      · intro z
        apply (insert_deg _ _).trans
        by_cases a : z = x
        · subst z; simp [ne]; omega
        by_cases b : z = y
        · subst z; simp [a]; omega
        simpa [a,b] using hd z
      · refine (sum_le_sum fun z _ => insert_deg (G := H) (u := x) (v := y) (c i) z).trans ?_
        rw [sum_add_distrib,sum_add_distrib]
        have ind (a : Fin n) : (∑ z, @ite ℕ (z = a) (Classical.propDecidable _) 1 0) = 1 := by
          rw [sum_eq_single a]
          · exact ite_eq_left rfl
          · exact fun b _ hb => ite_eq_right hb
          · simp
        rw [ind x,ind y]
        omega
      · intro j hj
        by_cases e : j.val < k
        · obtain ⟨a,b,h⟩ := prev j e
          exact ⟨a,b,Or.inl h⟩
        have eq : j = i := Fin.ext (show j.val = k by omega)
        exact ⟨x,y,Or.inr (Or.inl ⟨rfl,rfl,congrArg c eq⟩)⟩
  obtain ⟨H,s,h,p,_,_,last⟩ := aux (d*n) le_rfl
  exact ⟨H,s,h,p,fun i => last i i.isLt⟩

end Rips.Lower
