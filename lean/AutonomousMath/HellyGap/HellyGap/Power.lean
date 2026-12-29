import HellyGap.ExceptionalMajority

/-! Changing the unit of graph distance. All estimates include the rounding error. -/
namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {s r a b h : ℕ}

/-- Adjacent vertices in the power are distinct and at distance at most s. -/
def metricPower (G : SimpleGraph V) (s : ℕ) : SimpleGraph V where
  Adj p q := p ≠ q ∧ G.dist p q ≤ s
  symm := ⟨fun p q a => ⟨a.1.symm, by rw [SimpleGraph.dist_comm]; exact a.2⟩⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

theorem power_connected (hg : G.Connected) (hs : 0 < s) : (metricPower G s).Connected := by
  apply hg.mono
  intro p q h
  exact ⟨h.ne, (SimpleGraph.dist_eq_one_iff_adj.mpr h).le.trans hs⟩

private theorem walk_bound (hg : G.Connected) {p q : V} (w : (metricPower G s).Walk p q) :
    G.dist p q ≤ s * w.length := by
  induction w with
  | nil => simp
  | @cons x y z e w ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.mul_succ,add_comm]
    exact hg.dist_triangle.trans (Nat.add_le_add e.2 ih)

theorem power_dist (hg : G.Connected) (hs : 0 < s) (p q : V) :
    (metricPower G s).dist p q ≤ r ↔ G.dist p q ≤ s * r := by
  have hc := power_connected hg hs
  constructor
  · intro h
    obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist p q
    exact (walk_bound hg w).trans (Nat.mul_le_mul_left _ (hw.le.trans h))
  induction r generalizing p with
  | zero => simp [hc.dist_eq_zero_iff,hg.dist_eq_zero_iff]
  | succ n ih =>
    intro h
    rw [Nat.mul_succ,add_comm] at h
    obtain ⟨x,a,b⟩ := split_distance hg h
    have short : (metricPower G s).dist p x ≤ 1 := by
      by_cases eq : p = x
      · simp [eq]
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr (show (metricPower G s).Adj p x from ⟨eq,a⟩)).le
    rw [SimpleGraph.dist_comm] at b
    exact hc.dist_triangle.trans ((Nat.add_le_add short (ih x b)).trans (by omega))

theorem power_equal (hg : G.Connected) (hs : 0 < s) (H : EqualRadius G (s*h)) :
    EqualRadius (metricPower G s) h := by
  intro I x b hx
  obtain ⟨p,hp⟩ := H x (s*b) fun i j => by
    rw [← mul_add]
    exact (power_dist hg hs _ _).mp (hx i j)
  exact ⟨p, fun i => (power_dist hg hs _ _).mpr (by rw [mul_add]; exact hp i)⟩

theorem power_exception (hg : G.Connected) (hs : 0 < s)
    (H : ExceptionalAt G (s*a) (s*b) (s*h)) :
    ExceptionalAt (metricPower G s) a b h := by
  intro I x z hxx hx
  obtain ⟨p,hp,hz⟩ := H x z
    (fun i j => by rw [← mul_add]; exact (power_dist hg hs _ _).mp (hxx i j))
    (fun i => by rw [← mul_add]; exact (power_dist hg hs _ _).mp (hx i))
  exact ⟨p, fun i => (power_dist hg hs _ _).mpr (by rw [mul_add]; exact hp i),
    (power_dist hg hs _ _).mpr (by rw [mul_add]; exact hz)⟩

theorem power_three (hg : G.Connected) (hs : 0 < s) (H : ThreeBalls G (s*h)) :
    ThreeBalls (metricPower G s) h := by
  intro x y z a b c hxy hxz hyz
  obtain ⟨p,hx,hy,hz⟩ := H x y z (s*a) (s*b) (s*c)
    (by rw [← mul_add]; exact (power_dist hg hs _ _).mp hxy)
    (by rw [← mul_add]; exact (power_dist hg hs _ _).mp hxz)
    (by rw [← mul_add]; exact (power_dist hg hs _ _).mp hyz)
  exact ⟨p,(power_dist hg hs _ _).mpr (by rw [mul_add]; exact hx),
    (power_dist hg hs _ _).mpr (by rw [mul_add]; exact hy),
    (power_dist hg hs _ _).mpr (by rw [mul_add]; exact hz)⟩


private theorem rounded (hs : 0 < s) (a : ℕ) :
    a ≤ s*((a+s-1)/s) ∧ s*((a+s-1)/s) ≤ a+s-1 := by
  have := Nat.mod_add_div (a+s-1) s
  have := Nat.mod_lt (a+s-1) hs
  omega

theorem power_all (hg : G.Connected) (hs : 0 < s) (H : AllRadii G a) (bound : a ≤ s*h) :
    AllRadii (metricPower G s) h := by
  intro I x r hx
  obtain ⟨p,hp⟩ := H x (fun i => s*(r i)) fun i j => by
    rw [← mul_add]
    exact (power_dist hg hs _ _).mp (hx i j)
  refine ⟨p, fun i => (power_dist hg hs _ _).mpr ?_⟩
  rw [mul_add]
  exact (hp i).trans (Nat.add_le_add_left bound _)

/-- A family in the original graph can be tested in the power after
rounding the radii up. This costs at most s-1 in the original metric. -/
theorem of_power_all (hg : G.Connected) (hs : 0 < s) (H : AllRadii (metricPower G s) h) :
    AllRadii G (s*h+(s-1)) := by
  intro I x r hx
  obtain ⟨p,hp⟩ := H x (fun i => (r i+s-1)/s) fun i j => by
    apply (power_dist hg hs _ _).mpr
    rw [mul_add]
    exact (hx i j).trans (Nat.add_le_add (rounded hs _).1 (rounded hs _).1)
  refine ⟨p,fun i => ?_⟩
  have hi := (power_dist hg hs _ _).mp (hp i)
  rw [mul_add] at hi
  have := (rounded hs (r i)).2
  omega

theorem power_gap [Finite V] (hg : G.Connected) (hs : 0 < s) :
    hellyGap G / s ≤ hellyGap (metricPower G s) ∧
    hellyGap (metricPower G s) ≤ (hellyGap G+s-1)/s := by
  have a := hellyGap_le (of_power_all hg hs (hellyGap_spec (power_connected hg hs)))
  refine ⟨?_, hellyGap_le (power_all hg hs (hellyGap_spec hg) (rounded hs _).1)⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hs, Nat.succ_mul, mul_comm _ s]
  omega

end HellyGap
