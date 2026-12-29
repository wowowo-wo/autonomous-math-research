import HellyGap.Graph

/-! An infinite graph with uniformly bounded error on equal radii
and no finite bound on compatible triples. -/
namespace HellyGap.InfiniteTriangle

abbrev V := {p : Point // 0 ≤ p.2 ∧ -p.2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.1-p.2) % 2 = 0}

def G : SimpleGraph V where
  Adj p q := Step p.val q.val
  symm := ⟨fun _ _ e => step_comm e⟩
  loopless := ⟨fun p e => by
    have hs := step_distance (p := p.val) (q := p.val) e
    rw [distance_self] at hs
    omega⟩

def inclusion (k : ℕ) : SimpleGraph.Hom (graph k) G where
  toFun p := ⟨p.val,p.property.1,p.property.2.2⟩
  map_rel' h := h

def cut {k : ℕ} (p : V) (h : p.val.2 ≤ top k) : Vertex k :=
  ⟨p.val,p.property.1,h,p.property.2⟩

private theorem walk_ge {p q : V} (w : G.Walk p q) :
    distance p.val q.val ≤ w.length := by
  induction w with
  | nil => rw [SimpleGraph.Walk.length_nil,distance_self]
  | @cons p v q e w ih =>
    have ht := distance_triangle p.val v.val q.val
    rw [step_distance (p := p.val) (q := v.val) e] at ht
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem realize (p q : V) :
    ∃ w : G.Walk p q, w.length = distance p.val q.val := by
  let k := p.val.2.toNat + q.val.2.toNat
  have ht := top_lower k
  obtain ⟨w,h⟩ := shortest_walk (cut (k := k) p (by omega)) (cut (k := k) q (by omega))
  exact ⟨w.map (inclusion k),(SimpleGraph.Walk.length_map _ _).trans h⟩

theorem connected : G.Connected := by
  have : Nonempty V := ⟨⟨(0,0),by decide⟩⟩
  constructor
  intro p q
  exact ⟨(realize p q).choose⟩

theorem dist (p q : V) : G.dist p q = distance p.val q.val := by
  obtain ⟨w,hw⟩ := realize p q
  obtain ⟨v,hv⟩ := connected.exists_walk_length_eq_dist p q
  exact le_antisymm ((SimpleGraph.dist_le w).trans hw.le) ((walk_ge v).trans hv.le)

theorem isometric {k : ℕ} (p q : Vertex k) :
    G.dist (inclusion k p) (inclusion k q) = (graph k).dist p q := by
  rw [dist,graph_dist]
  rfl

/-- All centers except the one exception are within b+a of the exceptional center.
Thus every input, even an infinite family, reduces to a single finite triangle. -/
theorem larger {a b : ℕ} (h : b ≤ a) : ExceptionalAt G a b 1 := by
  intro I x z pair near
  let k := z.val.2.toNat + b + a
  have ht := top_lower k
  have hz : z.val.2 ≤ top k := by omega
  have hx (i : I) : (x i).val.2 ≤ top k := by
    have hi := near i
    rw [dist,distance_le] at hi
    omega
  let y (i : I) := cut (x i) (hx i)
  obtain ⟨p,hp,hq⟩ := large_exception k h y (cut z hz)
    (fun i j => by rw [← isometric]; exact pair i j)
    (fun i => by rw [← isometric]; exact near i)
  exact ⟨inclusion k p, fun i => (isometric (y i) p).le.trans (hp i),
    (isometric (cut z hz) p).le.trans hq⟩

theorem equal : EqualRadius G 1 := by
  intro I x r h
  obtain ⟨z⟩ := connected.nonempty
  by_cases non : Nonempty I
  · obtain ⟨p,hp,_⟩ := larger (le_refl r) x (x non.some) h (fun i => h i non.some)
    exact ⟨p,hp⟩
  exact ⟨z,fun i => (non ⟨i⟩).elim⟩

theorem obstruction (h : ℕ) :
    ∃ (x : Fin 3 → V) (r : Fin 3 → ℕ),
      (∀ i j, G.dist (x i) (x j) ≤ r i + r j) ∧
      ¬ ∃ p, ∀ i, G.dist (x i) p ≤ r i+h := by
  let k := 2*h+2
  have ht := top_lower k
  obtain ⟨c,base,hc,hb⟩ := anchored_triple k
  let r := three (top k-k) (top k-k) k
  refine ⟨fun i => inclusion k (c i),r,fun i j => (isometric _ _).le.trans (hc i j),?_⟩
  rintro ⟨p,hp⟩
  have far : distance (c 2).val p.val ≤ k+h := (dist _ _).symm.le.trans (hp 2)
  rw [base,distance_le] at far
  have below : p.val.2 ≤ top k := by simp only at far; omega
  have hh := hb h ⟨cut p below, fun i => (isometric _ _).symm.le.trans (hp i)⟩
  have hl := rise_low h
  rw [rise, show (3*(h:Int)+2).toNat = k+h by omega] at hl
  omega

theorem no_gap_bound (h : ℕ) : ¬ AllRadii G h := by
  obtain ⟨x,r,a,b⟩ := obstruction h
  exact fun H => b (H x r a)

end HellyGap.InfiniteTriangle
