import RootedBallCounts.LowerChain

namespace RootedBallCounts.Chain
open SimpleGraph
open scoped Classical

variable {A : Type} {G : SimpleGraph A} {a b : A} {d k : ℕ}

def Outer (a b : A) (u : Cell d k) : V A d k → Prop
  | .inl x => Hit a b x u
  | .inr v => Forward u v ∨ Forward v u

private theorem outer_unique {u : Cell d k} {x y : V A d k}
    (h : Outer a b u x) (j : Outer a b u y) : x = y := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp only [Outer,Hit,Forward] at h j
  · rcases h with h|h <;> rcases j with j|j
    · exact congrArg Sum.inl (h.1.trans j.1.symm)
    · omega
    · omega
    · exact congrArg Sum.inl (h.1.trans j.1.symm)
  · omega
  · omega
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private theorem outer_exists (hd : 3 ≤ d) (a b : A) (u : Cell d k) (h : u.2.val = 0 ∨ u.2.val = 1) :
    ∃ y, Outer a b u y := by
  rcases h with h|h
  · by_cases he : u.1.val = 0
    · exact ⟨.inl a,Or.inl ⟨rfl,he,h⟩⟩
    · refine ⟨.inr (⟨u.1.val - 1,by omega⟩,⟨1,by omega⟩),Or.inr ⟨?_,rfl,h⟩⟩
      simp only; omega
  · by_cases he : u.1.val = k
    · exact ⟨.inl b,Or.inr ⟨rfl,he,h⟩⟩
    · exact ⟨.inr (⟨u.1.val + 1,by omega⟩,0),Or.inl ⟨rfl,h,rfl⟩⟩

private def code (hd : 3 ≤ d) (u : Cell d k) : V A d k → Fin (d+1)
  | .inl _ => if u.2.val = 0 then ⟨1,by omega⟩ else 0
  | .inr v => if u.1 = v.1 then v.2 else if u.2.val = 0 then ⟨1,by omega⟩ else 0

private theorem outer_code (hd : 3 ≤ d) {u : Cell d k} {x : V A d k}
    (h : Outer a b u x) : Pair 0 1 u.2.val (code hd u x).val := by
  rcases x with x|v
  · have h' : u.2.val = 0 ∨ u.2.val = 1 := h.imp And.right And.right |>.imp And.right And.right
    rcases h' with he|he <;> simp [code,he,Pair]
  · have h' : u.2.val = 0 ∨ u.2.val = 1 := by
      simp only [Outer,Forward] at h; omega
    have hn : u.1 ≠ v.1 := by simp only [Outer,Forward] at h; omega
    rcases h' with he|he <;> simp [code,he,Pair,hn]

private theorem inner_code (hd : 3 ≤ d) {u v : Cell d k} (h : Internal u v) :
    code hd u (Sum.inr v : V A d k) = v.2 := by simp [code,h.1]

private theorem split_adj {u : Cell d k} {x : V A d k} :
    (graph G a b d k).Adj (.inr u) x ↔
      (∃ v, x = .inr v ∧ Internal u v) ∨ Outer a b u x := by
  rcases x with x|v <;> simp [graph,edge,Outer]

private theorem code_valid (hd : 3 ≤ d) {u : Cell d k} {x : V A d k}
    (h : (graph G a b d k).Adj (.inr u) x) : code hd u x ≠ u.2 := by
  rcases split_adj.mp h with ⟨v,rfl,hv⟩|hx
  · rw [inner_code hd hv]
    exact hv.2.1.symm
  · have := outer_code hd hx
    unfold Pair at *
    omega

theorem new_degree [Fintype A] (G : SimpleGraph A) (a b : A) (hd : 3 ≤ d) (u : Cell d k) :
    (graph G a b d k).degree (.inr u) = d := by
  let f : (graph G a b d k).neighborSet (.inr u) → {j : Fin (d+1) // j ≠ u.2} :=
    fun y => ⟨code hd u y.val,code_valid hd (G := G) (a := a) (b := b) y.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
      have e' : code hd u x = code hd u y := congrArg Subtype.val e
      apply Subtype.ext
      change (graph G a b d k).Adj (.inr u) x at hx
      change (graph G a b d k).Adj (.inr u) y at hy
      rcases split_adj.mp hx with ⟨v,rfl,hv⟩|hx <;>
        rcases split_adj.mp hy with ⟨w,rfl,hw⟩|hy
      · rw [inner_code hd hv,inner_code hd hw] at e'
        exact congrArg Sum.inr (Prod.ext (hv.1.symm.trans hw.1) e')
      · have hh := outer_code hd hy
        rw [← e',inner_code hd hv] at hh
        exact (hv.2.2 hh).elim
      · have hh := outer_code hd hx
        rw [e',inner_code hd hw] at hh
        exact (hw.2.2 hh).elim
      · exact outer_unique hx hy
    · rintro ⟨j,hj⟩
      by_cases h : Pair 0 1 u.2.val j.val
      · obtain ⟨x,hx⟩ := outer_exists hd a b u (h.imp And.left And.left)
        have he : (graph G a b d k).Adj (.inr u) x := split_adj.mpr (Or.inr hx)
        have hh := outer_code hd hx
        refine ⟨⟨x,he⟩,Subtype.ext ?_⟩
        change code hd u x = j
        unfold Pair at *
        omega
      · have hi : Internal u (u.1,j) := ⟨rfl,hj.symm,h⟩
        exact ⟨⟨.inr (u.1,j),Or.inl hi⟩,Subtype.ext (inner_code (A := A) hd hi)⟩
  rw [← card_neighborSet_eq_degree,Fintype.card_congr (Equiv.ofBijective f hf)]
  rw [Fintype.card_subtype_compl (fun j => j = u.2),Fintype.card_subtype_eq,Fintype.card_fin]
  omega

end RootedBallCounts.Chain
