import HellyGap.Boxes
import HellyGap.GraphMetric
import HellyGap.Exceptional

/-! # Equal-radius upper bound and three-ball obstruction

We work with ordinary graph distance throughout. The near-center of a
bounded-diameter set gives an equal-radius error of one for every index
type. An explicit triple shows sharpness. One larger exceptional radius
still permits error one. A second triple, consisting
of two equal large balls and one smaller ball, requires arbitrarily
large additive enlargement as the triangles grow.
-/

namespace HellyGap

/-- The diameter condition for an arbitrary family reduces to the
finite nonempty set of distinct centers, unless the family is empty. -/
theorem equal_radius (k : Nat) {I : Type} (c : I → Vertex k) (r : Nat)
    (h : ∀ i j, (graph k).dist (c i) (c j) ≤ r+r) :
    ∃ x : Vertex k, ∀ i, (graph k).dist (c i) x ≤ r+1 := by
  by_cases hi : Nonempty I
  · let p : Set.range c → Point := fun j => j.val.val
    obtain ⟨i⟩ := hi
    let : Nonempty (Set.range c) := ⟨⟨c i,i,rfl⟩⟩
    have hd : ∀ i j, distance (p i) (p j) ≤ r+r := by
      rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
      have hh := h a b
      rw [graph_dist] at hh
      exact hh
    obtain ⟨w,hw,hb⟩ := enclosing_ball p (fun j => j.val.property) r hd
    refine ⟨⟨w,hw⟩, fun j => ?_⟩
    rw [graph_dist]
    exact hb ⟨c j,j,rfl⟩
  exact ⟨⟨(0,0),nil_valid k⟩,fun i => False.elim (hi ⟨i⟩)⟩

theorem equalRadius_one (k : Nat) : EqualRadius (graph k) 1 :=
  fun c r => equal_radius k c r

theorem equal_radius_pairwise (k : Nat) {I : Type} (c : I → Vertex k) (r : Nat)
    (h : ∀ i j, ∃ x, (graph k).dist (c i) x ≤ r ∧ (graph k).dist (c j) x ≤ r) :
    ∃ x, ∀ i, (graph k).dist (c i) x ≤ r+1 :=
  equal_radius k c r ((pairwise_intersection_iff (connected k) c (fun _ => r)).mp h)

/-- Allowing a single larger ball leaves the same bound. The extra
index `none` records this ball even if its center also occurs among the
ordinary centers. -/
theorem large_exception {a b : Nat} (k : Nat) (hba : b ≤ a) :
    ExceptionalAt (graph k) a b 1 := by
  intro I c u comp near
  let v : Option (Set.range c) → Vertex k := fun i => i.elim u Subtype.val
  let r : Option (Set.range c) → Nat := fun i => i.elim a (fun _ => b)
  have hex : ∀ i j o, i = j ∨ r i ≤ r o ∨ r j ≤ r o := by
    rintro (_|i) (_|j) (_|o) <;> simp [r,hba]
  have hd (i j : Option (Set.range c)) :
      distance (v i).val (v j).val ≤ r i+r j := by
    rw [← graph_dist]
    rcases i with _|⟨_,i,rfl⟩ <;> rcases j with _|⟨_,j,rfl⟩
    · rw [SimpleGraph.dist_self]; omega
    · rw [SimpleGraph.dist_comm,Nat.add_comm]; exact near j
    · exact near i
    · exact comp i j
  obtain ⟨w,hw,hx⟩ := enclosing_family (fun i => (v i).val) (fun i => (v i).property) r hex hd
  refine ⟨⟨w,hw⟩, fun i => ?_, ?_⟩
  · rw [graph_dist]
    exact hx (some ⟨c i,i,rfl⟩)
  rw [graph_dist]
  exact hx none

/-- A triple indexed in the displayed order. -/
def three {A : Type} (a b c : A) (i : Fin 3) : A :=
  if i.val = 0 then a else if i.val = 1 then b else c

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem three_compatible {k : Nat} {a b c : Vertex k} {r s : Nat}
    (hab : (graph k).dist a b ≤ r+r) (hac : (graph k).dist a c ≤ r+s)
    (hbc : (graph k).dist b c ≤ r+s) :
    ∀ i j, (graph k).dist (three a b c i) (three a b c j) ≤
      three r r s i + three r r s j := by
  intro i j
  rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl
  · rw [SimpleGraph.dist_self]; omega
  · exact hab
  · exact hac
  · rw [SimpleGraph.dist_comm]; exact hab
  · rw [SimpleGraph.dist_self]; omega
  · exact hbc
  · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact hac
  · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact hbc
  · rw [SimpleGraph.dist_self]; omega

private theorem rise_before {y : Int} (hy : y < 6) : rise y = 0 := by
  rw [rise, marks.eq_1, ite_eq_left (by omega)]
  rfl

private theorem rise_six : rise 6 = 2 := by
  change 2 * (marks 6 : Int) = 2
  rw [marks.eq_1 6, ite_eq_right (by decide)]
  rw [marks.eq_1, ite_eq_left (by decide)]
  rfl

/-- Three radius-four balls force an enlargement by one once the
first marked level appears in the triangle. -/
theorem not_equalRadius_zero {k : Nat} (hk : 1 ≤ k) :
    ¬ EqualRadius (graph k) 0 := by
  have ht : 6 ≤ top k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have := edgeLevel_lower n
    rw [top,edgeLevel_succ]
    omega
  let a : Vertex k := ⟨(4,6), by simp only [Valid]; omega⟩
  let b : Vertex k := ⟨(-4,6), by simp only [Valid]; omega⟩
  let c : Vertex k := ⟨(0,0),nil_valid k⟩
  have hab : (graph k).dist a b ≤ 4+4 := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [a,b,z,rise_six]
    omega
  have hac : (graph k).dist a c ≤ 4+4 := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [a,c,z,rise_six,rise_zero]
    omega
  have hbc : (graph k).dist b c ≤ 4+4 := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [b,c,z,rise_six,rise_zero]
    omega
  intro h
  have hcomp (i j : Fin 3) : (graph k).dist (three a b c i) (three a b c j) ≤ 4+4 := by
    have := three_compatible hab hac hbc i j
    simpa [three] using this
  obtain ⟨x,hx⟩ := h (three a b c) 4 hcomp
  have ha : (graph k).dist a x ≤ 4 := hx 0
  have hb : (graph k).dist b x ≤ 4 := hx 1
  have hc : (graph k).dist c x ≤ 4 := hx 2
  rw [graph_dist,distance_le] at ha hb hc
  simp only [a,b,c,z,rise_zero,rise_six] at ha hb hc
  have := rise_before (show x.val.2 < 6 by omega)
  omega

/-- Two top centers of radius `top k - k` and the bottom corner of
radius `k` give a compatible triple. Any solution with error `h`
forces at least `k - h` marks through height `k + h`. -/
theorem anchored_triple (k : Nat) :
    ∃ c : Fin 3 → Vertex k, (c 2).val = (0,0) ∧ let r := three (top k-k) (top k-k) k
      (∀ i j, (graph k).dist (c i) (c j) ≤ r i + r j) ∧
      ∀ h : Nat, (∃ x, ∀ i, (graph k).dist (c i) x ≤ r i+h) → k ≤ h + marks (k+h) := by
  have ht := top_lower k
  let a : Vertex k := ⟨((top k : Int)-2*k,top k), by simp only [Valid]; omega⟩
  let b : Vertex k := ⟨(-(top k : Int),top k), by simp only [Valid]; omega⟩
  let c : Vertex k := ⟨(0,0),nil_valid k⟩
  have hab : (graph k).dist a b ≤ (top k-k)+(top k-k) := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [a,b,z,rise_top]
    omega
  have hac : (graph k).dist a c ≤ (top k-k)+k := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [a,c,z,rise_top,rise_zero]
    omega
  have hbc : (graph k).dist b c ≤ (top k-k)+k := by
    rw [graph_dist]
    apply distance_le.mpr
    simp only [b,c,z,rise_top,rise_zero]
    omega
  refine ⟨three a b c, rfl, three_compatible hab hac hbc, ?_⟩
  rintro h ⟨x,hx⟩
  have ha : (graph k).dist a x ≤ top k-k+h := hx 0
  have hb : (graph k).dist b x ≤ top k-k+h := hx 1
  have hc : (graph k).dist c x ≤ k+h := hx 2
  rw [graph_dist,distance_le] at ha hb hc
  simp only [a,b,c,z,rise_zero,rise_top] at ha hb hc
  have hl : 2 * (k : Int) ≤ 2*h + rise x.val.2 := by omega
  have hm := marks_mono (show x.val.2.toNat ≤ k+h by omega)
  unfold rise at hl
  omega

theorem triple_bounds (k : Nat) :
    ∃ c : Fin 3 → Vertex k, let r := three (top k-k) (top k-k) k
      (∀ i j, (graph k).dist (c i) (c j) ≤ r i + r j) ∧
      ∀ h : Nat, (∃ x, ∀ i, (graph k).dist (c i) x ≤ r i+h) → k ≤ h + marks (k+h) := by
  obtain ⟨c,_,h⟩ := anchored_triple k
  exact ⟨c,h⟩

/-- Arbitrarily large error is needed even for a triple with two
equal radii and one smaller radius. -/
theorem triple_obstruction (h : Nat) :
    ∃ (c : Fin 3 → Vertex (2*h+2)) (r : Fin 3 → Nat),
      (∀ i j, ∃ x, (graph (2*h+2)).dist (c i) x ≤ r i ∧
        (graph (2*h+2)).dist (c j) x ≤ r j) ∧
      ¬ ∃ x, ∀ i, (graph (2*h+2)).dist (c i) x ≤ r i+h := by
  obtain ⟨c,hc,hb⟩ := triple_bounds (2*h+2)
  refine ⟨c,_,(pairwise_intersection_iff (connected _) c _).mpr hc,?_⟩
  intro hx
  have hh := hb h hx
  have hl := rise_low h
  rw [rise, show (3*(h:Int)+2).toNat = 2*h+2+h by omega] at hl
  omega

theorem not_allRadii (h : Nat) : ¬ AllRadii (graph (2*h+2)) h := by
  obtain ⟨c,r,hp,hb⟩ := triple_obstruction h
  exact fun H => hb (H c r ((pairwise_intersection_iff (connected _) c r).mp hp))

/-- A finite connected graph with optimal equal-radius error one
and unrestricted error strictly larger than any prescribed value. -/
theorem unbounded_gap (h : Nat) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧
      EqualRadius G 1 ∧ ¬ EqualRadius G 0 ∧ ¬ AllRadii G h :=
  ⟨Vertex (2*h+2),inferInstance,graph _,connected _,equalRadius_one _,
    not_equalRadius_zero (by omega),not_allRadii h⟩

end HellyGap
