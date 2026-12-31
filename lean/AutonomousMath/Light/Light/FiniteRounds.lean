import Light.FiniteChain

namespace Light
open Set
variable {X : Type*} [MetricSpace X] {a b : X} {δ C r L A : ℝ} {k : ℕ}

/-- The two descendant trees need witnesses only at the finitely many
transverse marks kept by Chain.finite_marks. -/
theorem Layer.finite_marks
    (ih : ∀ (x y : X) (s : ℝ), Rounds δ C r k x y s →
      HasMarks x y (fun _ u v => Rounds δ C r k u v s))
    (h : Layer δ C (Rounds δ C r k) a b L A) :
    HasMarks a b (fun _ u v => Layer δ C (Rounds δ C r k) u v L A) := by
  induction h with
  | @gap a b L hl hd =>
    exact ⟨{a,b},(finite_singleton b).insert _,by simp,by simp,fun _ _ _ _ => .gap hl hd⟩
  | @append a z b A B u v _ _ il ir =>
    obtain ⟨S,hs,ha,hz,left⟩ := il
    obtain ⟨T,ht,_,hb,right⟩ := ir
    refine ⟨S ∪ T,hs.union ht,Or.inl ha,Or.inr hb,?_⟩
    intro U hu haU hbU
    have hzU := hu (Or.inl hz)
    exact .append (left U (subset_union_left.trans hu) haU hzU)
      (right U (subset_union_right.trans hu) hzU hbU)
  | @slit a b x y S L hl tr sep children =>
    obtain ⟨T,ht,hs,hx,hy,keep⟩ := tr.finite_marks
    choose! F hF left using fun z hz => show
        ∃ W : Set X, W.Finite ∧ a ∈ W ∧ z ∈ W ∧
          ∀ (U : Set X) (_ : W ⊆ U) (ha : a ∈ U) (hz : z ∈ U),
            Rounds δ C r k (⟨a,ha⟩ : U) ⟨z,hz⟩ (L/2)
      from ih a z _ (children z (hs hz)).1
    choose! G hG right using fun z hz => show
        ∃ W : Set X, W.Finite ∧ z ∈ W ∧ b ∈ W ∧
          ∀ (U : Set X) (_ : W ⊆ U) (hz : z ∈ U) (hb : b ∈ U),
            Rounds δ C r k (⟨z,hz⟩ : U) ⟨b,hb⟩ (L/2)
      from ih z b _ (children z (hs hz)).2
    let W := T ∪ (⋃ z ∈ T, F z) ∪ (⋃ z ∈ T, G z)
    have hW : W.Finite := (ht.union (ht.biUnion hF)).union (ht.biUnion hG)
    have hf (z : X) (hz : z ∈ T) : F z ⊆ W :=
      fun _ h => Or.inl (Or.inr (mem_iUnion₂.mpr ⟨z,hz,h⟩))
    have hg (z : X) (hz : z ∈ T) : G z ⊆ W :=
      fun _ h => Or.inr (mem_iUnion₂.mpr ⟨z,hz,h⟩)
    refine ⟨W,hW,hf x hx (left x hx).1,hg y hy (right y hy).2.1,?_⟩
    intro U hu ha hb
    have htu : T ⊆ U := fun _ h => hu (Or.inl (Or.inl h))
    refine .slit hl (keep U htu (htu hx) (htu hy)) sep ?_
    intro z hz
    exact ⟨(left z.val hz).2.2 U ((hf _ hz).trans hu) ha z.property,
      (right z.val hz).2.2 U ((hg _ hz).trans hu) z.property hb⟩

/-- One finite set preserves the original rounds on every larger subspace. -/
theorem Rounds.finite_marks (h : Rounds δ C r k a b L) :
    HasMarks a b (fun _ u v => Rounds δ C r k u v L) := by
  induction k generalizing a b L with
  | zero =>
    exact ⟨{a,b},(finite_singleton b).insert _,by simp,by simp,fun _ _ _ _ => ⟨h.1,h.2⟩⟩
  | succ k ih =>
    obtain ⟨B,hB,layer⟩ := h
    obtain ⟨W,hw,ha,hb,keep⟩ := layer.finite_marks (fun _ _ _ h => ih h)
    exact ⟨W,hw,ha,hb,fun U hu hx hy => ⟨B,hB,keep U hu hx hy⟩⟩

theorem Rounds.finite_subspace (h : Rounds δ C r k a b L) :
    ∃ W : Set X, W.Finite ∧ ∃ (ha : a ∈ W) (hb : b ∈ W),
      Rounds δ C r k (⟨a,ha⟩ : W) ⟨b,hb⟩ L := by
  obtain ⟨W,hw,ha,hb,keep⟩ := h.finite_marks
  exact ⟨W,hw,ha,hb,keep W Subset.rfl ha hb⟩
end Light
