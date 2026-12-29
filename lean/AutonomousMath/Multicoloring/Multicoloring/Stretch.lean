import Multicoloring.Palette
import Multicoloring.PaletteWalk

/-! Interpolating between disjoint palettes by chains of equality constraints.
For the common-clique link compare Nunley, hexagon:2612.05480v2, Proposition 10.
Here the opposite ends of the chains carry all original conflicts. -/

namespace Multicoloring.Kneser.Stretch

abbrev Vertex (ι : Type) (r k : ℕ) := ι × (Fin (k+1) ⊕ (Fin k × Fin (r-1)))

variable {ι : Type} {U : ι → Set ι} {r k d n : ℕ}

def adj (U : ι → Set ι) (r k : ℕ) (x : Vertex ι r k) : Set (Vertex ι r k) := {y |
  match x.2, y.2 with
  | .inl i, .inl j => y.1 ∈ U x.1 ∧ (i = 0 ∧ j = Fin.last k ∨ i = Fin.last k ∧ j = 0)
  | .inl i, .inr (j,_) => x.1 = y.1 ∧ (i = j.castSucc ∨ i = j.succ)
  | .inr (j,_), .inl i => x.1 = y.1 ∧ (i = j.castSucc ∨ i = j.succ)
  | .inr (i,a), .inr (j,b) => x.1 = y.1 ∧ i = j ∧ a ≠ b}

theorem symm (hs : ∀ {x y}, y ∈ U x → x ∈ U y) {x y : Vertex ι r k}
    (h : y ∈ adj U r k x) : x ∈ adj U r k y := by
  rcases x with ⟨x,i|⟨i,a⟩⟩ <;> rcases y with ⟨y,j|⟨j,b⟩⟩
  · refine ⟨hs h.1, ?_⟩
    rcases h.2 with h|h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · exact ⟨h.1.symm,h.2⟩
  · exact ⟨h.1.symm,h.2⟩
  · exact ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩

theorem irrefl (hi : ∀ x, x ∉ U x) (x : Vertex ι r k) : x ∉ adj U r k x := by
  rcases x with ⟨x,i|⟨i,a⟩⟩
  · exact fun h => hi x h.1
  · exact fun h => h.2.2 rfl

theorem nonisolated (hr : 3 ≤ r) (hk : 0 < k) (x : Vertex ι r k) :
    (adj U r k x).Nonempty := by
  rcases x with ⟨x,i|⟨i,a⟩⟩
  · let a : Fin (r-1) := ⟨0,by omega⟩
    by_cases h : i.val < k
    · exact ⟨(x,.inr (⟨i,h⟩,a)),rfl,Or.inl (Fin.ext rfl)⟩
    · let j : Fin k := ⟨k-1,by omega⟩
      exact ⟨(x,.inr (j,a)),rfl,Or.inr (Fin.ext (by simp [j]; omega))⟩
  · exact ⟨(x,.inl i.castSucc),rfl,Or.inl rfl⟩

theorem order [Finite ι] (hr : 3 ≤ r) :
    Nat.card (Vertex ι r k) = Nat.card ι * (k*r+1) := by
  rw [Vertex, Nat.card_prod, Nat.card_sum, Nat.card_prod]
  simp only [Nat.card_fin, Nat.mul_sub, mul_one]
  have := Nat.mul_le_mul_left k hr
  congr 1
  omega

private theorem assemble (P : ι → Fin (k+1) → Finset (Fin n))
    (C : ι → Fin k → Fin (r-1) → Finset (Fin n))
    (p : ∀ x i, (P x i).card = d) (c : ∀ x i a, (C x i a).card = d)
    (edge : ∀ x y, y ∈ U x → Disjoint (P x 0) (P y (Fin.last k)) ∧
      Disjoint (P x (Fin.last k)) (P y 0))
    (link : ∀ x i a, Disjoint (P x i.castSucc) (C x i a) ∧ Disjoint (P x i.succ) (C x i a))
    (clique : ∀ x i a b, a ≠ b → Disjoint (C x i a) (C x i b)) :
    Palette (adj U r k) d n := by
  refine ⟨fun z => Sum.elim (P z.1) (Function.uncurry (C z.1)) z.2, ?_, ?_⟩
  · rintro ⟨x,i|⟨i,a⟩⟩
    · exact p x i
    · exact c x i a
  rintro ⟨x,i|⟨i,a⟩⟩ ⟨y,j|⟨j,b⟩⟩ h <;> simp only [adj,Set.mem_ofPred_eq] at h
  · rcases h with ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (edge x y h).1
    · exact (edge x y h).2
  · rcases h with ⟨rfl,rfl|rfl⟩
    · exact (link x j b).1
    · exact (link x j b).2
  · rcases h with ⟨rfl,rfl|rfl⟩
    · exact (link x i a).1.symm
    · exact (link x i a).2.symm
  · rcases h with ⟨rfl,rfl,h⟩
    exact clique x i a b h

theorem liftPalette (k : ℕ) (hn : r*d ≤ n) (a : Palette U d n) :
    Palette (adj U r k) d n := by
  classical
  obtain ⟨A,ha,da⟩ := a
  have size (x : ι) : Fintype.card (Fin (r-1) × Fin d) ≤ Fintype.card ↥(A x)ᶜ := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_compl,
      ha,Nat.sub_mul,one_mul]
    omega
  let e (x : ι) := Classical.choice (Function.Embedding.nonempty_of_card_le (size x))
  let col (x : ι) (a : Fin (r-1)) : Fin d ↪ Fin n :=
    ⟨fun j => (e x (a,j)).val, fun _ _ h =>
      congrArg Prod.snd ((e x).injective (Subtype.ext h))⟩
  let C (x a) := Finset.univ.map (col x a)
  apply assemble (fun x _ => A x) (fun x _ => C x) (fun x _ => ha x)
    (by simp [C]) (fun x y h => ⟨da x y h,da x y h⟩)
  · intro x i a
    have dis : Disjoint (A x) (C x a) := by
      apply Finset.disjoint_left.mpr
      intro z hz ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_compl.mp (e x (a,j)).property hz
    exact ⟨dis,dis⟩
  · intro x i a b ne
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨l, _, eq⟩ := Finset.mem_map.mp ht
    exact ne (congrArg Prod.fst ((e x).injective (Subtype.ext eq.symm)))

theorem short (hr : 3 ≤ r) (hk : 0 < k) (hd : d ≤ k) :
    Palette (adj U r k) d (r*d+1) := by
  obtain ⟨P,C,p,ends,c,cl,lk⟩ := palette_walk hr hk hd
  exact assemble (fun _ => P) (fun _ => C) (fun _ => p) (fun _ => c)
    (fun _ _ _ => ⟨ends,ends.symm⟩) (fun _ => lk) (fun _ => cl)

theorem extra (hr : 3 ≤ r) (hk : 0 < k) (a : Palette U k (r*k)) (d : ℕ) :
    Palette (adj U r k) d (r*d+1) := by
  have h := ((liftPalette k le_rfl a).copies (d/k)).add (short hr hk (Nat.mod_lt d hk).le)
  rw [Nat.mul_comm (d/k) k, Nat.div_add_mod, ← Nat.add_assoc,
    Nat.mul_left_comm (d/k) r k, ← Nat.mul_add, Nat.mul_comm (d/k) k, Nat.div_add_mod] at h
  exact h

end Multicoloring.Kneser.Stretch
