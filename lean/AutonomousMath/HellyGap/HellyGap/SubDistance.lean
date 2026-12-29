import HellyGap.Subdivision

namespace HellyGap.Subdivision

variable {V : Type} [Finite V] {G : SimpleGraph V} {l : ℕ}

/-- The smaller distance via either end of the subdivided edge. -/
noncomputable def height (G : SimpleGraph V) (l : ℕ) (p : V) : Space G l → ℕ
  | .inl v => l * G.dist p v
  | .inr (e,t) => min (l*G.dist p e.val.1 + (t.val+1))
                       (l*G.dist p e.val.2 + (l-(t.val+1)))

private theorem node_height (hg : G.Connected) (p : V) (e : Edge G) {i : ℕ} (hi : i ≤ l) :
    height G l p (node l e i) =
      min (l*G.dist p e.val.1+i) (l*G.dist p e.val.2+(l-i)) := by
  by_cases a : i = 0
  · subst i
    rw [first,old,height,Nat.add_zero,Nat.sub_zero]
    apply Eq.symm
    apply min_eq_left
    have hh : G.dist p e.val.1 ≤ G.dist p e.val.2 + 1 := by
      rw [← SimpleGraph.dist_eq_one_iff_adj.mpr e.property.1.symm]
      exact hg.dist_triangle
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left l hh
  by_cases b : i < l
  · rw [node,dite_eq_right a,dite_eq_left b,height]
    simp only [Nat.sub_add_cancel (show 1 ≤ i by omega)]
  have eq : i = l := by omega
  subst i
  rw [last (by omega),old,height,Nat.sub_self,Nat.add_zero]
  apply Eq.symm
  apply min_eq_right
  have hh : G.dist p e.val.2 ≤ G.dist p e.val.1 + 1 := by
    rw [← SimpleGraph.dist_eq_one_iff_adj.mpr e.property.1]
    exact hg.dist_triangle
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left l hh

private theorem walk_height (hg : G.Connected) (p : V) {x y : Space G l}
    (w : (graph G l).Walk x y) : height G l p y ≤ height G l p x + w.length := by
  induction w with
  | nil => simp
  | @cons x u y h w ih =>
    have step : height G l p u ≤ height G l p x + 1 := by
      obtain ⟨_,e,i,hi,edge⟩ := h
      rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rw [node_height hg p e hi.le,node_height hg p e (Nat.succ_le_of_lt hi)] <;> omega
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem distance (hg : G.Connected) (hl : 0 < l) (p q : V) :
    (graph G l).dist (old G l p) (old G l q) = l * G.dist p q := by
  obtain ⟨w,hw⟩ := hg.exists_walk_length_eq_dist p q
  obtain ⟨u,hu⟩ := stretch_walk hl w
  obtain ⟨v,hv⟩ := (connected hg hl).exists_walk_length_eq_dist (old G l p) (old G l q)
  apply le_antisymm ((SimpleGraph.dist_le u).trans (hu.trans (by rw [hw])))
  have h := walk_height hg p v
  simpa only [old,height,SimpleGraph.dist_self,Nat.mul_zero,Nat.zero_add] using h.trans
    (Nat.add_le_add_left hv.le _)

theorem dense (G : SimpleGraph V) (hl : 0 < l) (x : Space G l) :
    ∃ p, (graph G l).dist x (old G l p) ≤ l/2 := by
  obtain ⟨p,w,h⟩ := near_old hl x
  exact ⟨p,(SimpleGraph.dist_le w).trans h⟩

end HellyGap.Subdivision
