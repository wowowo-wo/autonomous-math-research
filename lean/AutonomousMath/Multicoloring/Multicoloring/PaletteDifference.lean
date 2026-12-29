import Multicoloring.KneserRegular
import Mathlib.Order.WellQuasiOrder

/-! Cancellation of comparable colorings with the same excess.
Dickson's lemma applies to the counts of the finitely many color supports. -/
namespace Multicoloring.Kneser

open Finset

variable {ι : Type} {U : ι → Set ι} {r n m d e : ℕ}

private def support (A : ι → Finset (Fin n)) (c : Fin n) : Set ι := {i | c ∈ A i}

private theorem subtract (A : ι → Finset (Fin n)) (B : ι → Finset (Fin m))
    (ha : ∀ i, (A i).card = d) (hb : ∀ i, (B i).card = e)
    (edges : ∀ i j, j ∈ U i → Disjoint (B i) (B j))
    (f : Fin n ↪ Fin m) (same : ∀ c, support B (f c) = support A c) :
    Palette U (e-d) (m-n) := by
  classical
  let s := univ.map f
  let t := sᶜ
  have card : Fintype.card ↥t = m-n := by
    rw [Fintype.card_coe, show t = sᶜ from rfl,card_compl]
    simp [s]
  refine Palette.reindex (Fintype.equivFinOfCardEq card)
    (fun i => (B i).subtype (· ∈ t)) ?_ ?_
  · intro i
    have hit : s ∩ B i = (A i).map f := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx,hb⟩ := mem_inter.mp hx
        obtain ⟨c,_,rfl⟩ := mem_map.mp hx
        exact mem_map.mpr ⟨c,show i ∈ support A c from (same c) ▸
          (show i ∈ support B (f c) from hb),rfl⟩
      · intro hx
        obtain ⟨c,hc,rfl⟩ := mem_map.mp hx
        exact mem_inter.mpr ⟨mem_map.mpr ⟨c,mem_univ _,rfl⟩,
          show i ∈ support B (f c) by rw [same]; exact hc⟩
    have diff : ((B i).filter (· ∈ t)) = B i \ s := by ext; simp [t]
    rw [card_subtype,diff,card_sdiff,hit,card_map,ha,hb]
  · intro i j h
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (edges i j h)
      (mem_subtype.mp hx) (mem_subtype.mp hy)

variable [Finite ι]

theorem cancel (c : ℕ) (H : ∀ d, Palette U d (r*d+c)) :
    ∃ d, 0 < d ∧ Palette U d (r*d) := by
  classical
  choose A size edges using H
  let F (d : ℕ) (s : Set ι) := {x : Fin (r*d+c) // support (A d) x = s}
  let w (d : ℕ) (s : Set ι) := Fintype.card (F d s)
  obtain ⟨a,b,lt,h⟩ := wellQuasiOrdered_le w
  let f (s : Set ι) : F a s ↪ F b s :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (h s))
  let g (x : Fin (r*a+c)) := (f (support (A a) x) ⟨x,rfl⟩).val
  have same (x) : support (A b) (g x) = support (A a) x := (f _ ⟨x,rfl⟩).property
  have inj : Function.Injective g := by
    intro x y e
    have eq := ((same x).symm.trans (congrArg _ e)).trans (same y)
    have hyp (s : Set ι) (z) (p : support (A a) z = s) : (f s ⟨z,p⟩).val = g z := by
      subst s; rfl
    exact congrArg Subtype.val ((f _).injective
      (Subtype.ext ((hyp _ x eq).trans (e.trans (hyp _ y rfl).symm))))
  refine ⟨b-a,Nat.sub_pos_of_lt lt,?_⟩
  have hsub := subtract _ _ (size a) (size b) (edges b) ⟨g,inj⟩ same
  rwa [Nat.add_sub_add_right, ← Nat.mul_sub] at hsub

theorem Profile.nonzero {M : AddSubmonoid ℕ} (p : Profile U r M) : M ≠ ⊥ := by
  obtain ⟨d,hd,h⟩ := cancel (U := U) (r := r) 1
    (fun d => (p.2.2 _ _).mpr (Or.inl (Nat.lt_succ_self _)))
  have mem := (((p.2.2 _ _).mp h).resolve_left (lt_irrefl _)).2
  intro e
  rw [e, AddSubmonoid.mem_bot] at mem
  exact hd.ne' mem

theorem classification (hr : 3 ≤ r) (M : AddSubmonoid ℕ) :
    M ≠ ⊥ ↔ ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (H : J → Set J),
      (∀ {x y}, y ∈ H x → x ∈ H y) ∧ (∀ x, x ∉ H x) ∧
      (∀ x, (H x).Nonempty) ∧ Profile H r M := by
  exact ⟨realize hr M,fun ⟨_,_,_,_,_,_,_,p⟩ => p.nonzero⟩

end Multicoloring.Kneser
