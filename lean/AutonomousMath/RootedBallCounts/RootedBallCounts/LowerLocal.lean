import RootedBallCounts.LowerPatch

/-! Locality of a rooted induced ball, including when vertices are added. -/

namespace RootedBallCounts.Patch
open SimpleGraph Caterpillar

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {R : ℕ}

/-- Induct by the length of a shortest walk from the center. -/
theorem propagate (hc : G.Connected) (x : A) (p : A → ℕ → Prop)
    (base : p x 0) (step : ∀ u v n, n < R → p u n → G.Adj u v → p v (n+1))
    (y : A) (hy : G.dist x y ≤ R) : p y (G.dist x y) := by
  have aux {u z} (w : G.Walk u z) (e : z = x) (hl : w.length ≤ R) : p u w.length := by
    induction w with
    | nil => exact e.symm ▸ base
    | cons he w ih =>
      rw [Walk.length_cons] at hl ⊢
      exact step _ _ _ hl (ih e (by omega)) he.symm
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist y x
  rw [dist_comm] at hw
  rw [← hw]
  exact aux w rfl (hw.trans_le hy)

theorem next_le {u v : A} (x : A) (he : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 := by
  have := he.diff_dist_adj (u := x)
  omega

/-- For every source vertex in the ball, the injection matches its complete
neighbor set onto that of its image. No global graph homomorphism is assumed. -/
theorem local_match (hg : G.Connected) (hh : H.Connected) (x : A) (f : A ↪ B)
    (locality : ∀ u, G.dist x u ≤ R → ∀ z,
      H.Adj (f u) z ↔ ∃ v, G.Adj u v ∧ f v = z) : Match R G H x (f x) := by
  have fw (u : A) (hu : G.dist x u ≤ R) : H.dist (f x) (f u) ≤ R := by
    refine Nat.le_trans (propagate hg x (fun a n => G.dist x a ≤ n ∧ H.dist (f x) (f a) ≤ n) (by simp)
      ?_ u hu).2 hu
    rintro a b n hn ⟨ha',ih⟩ he
    have ha : G.dist x a ≤ R := by omega
    refine ⟨(next_le x he).trans (Nat.succ_le_succ ha'),?_⟩
    exact (next_le _ ((locality a ha (f b)).mpr ⟨b,he,rfl⟩)).trans (Nat.succ_le_succ ih)
  have bw (z : B) (hz : H.dist (f x) z ≤ R) : ∃ u, G.dist x u ≤ R ∧ f u = z := by
    have aux := propagate hh (f x) (fun b n => ∃ a, G.dist x a ≤ n ∧ f a = b)
      ⟨x,by simp,rfl⟩ (by
        rintro u v n hn ⟨a,ha,rfl⟩ he
        obtain ⟨b,hb,hf⟩ := (locality a (by omega) v).mp he
        exact ⟨b,(next_le x hb).trans (Nat.succ_le_succ ha),hf⟩) z hz
    obtain ⟨u,hu,e⟩ := aux
    exact ⟨u,hu.trans hz,e⟩
  let g : {u // G.dist x u ≤ R} → {z // H.dist (f x) z ≤ R} :=
    fun u => ⟨f u.val,fw u.val u.property⟩
  have hg' : Function.Bijective g := by
    constructor
    · intro a b e
      exact Subtype.ext (f.injective (congrArg Subtype.val e))
    · intro z
      obtain ⟨u,h,e⟩ := bw z.val z.property
      exact ⟨⟨u,h⟩,Subtype.ext e⟩
  refine ⟨⟨Equiv.ofBijective g hg',?_⟩,rfl⟩
  intro a b
  change H.Adj (f a.val) (f b.val) ↔ G.Adj a.val b.val
  rw [locality _ a.property]
  simp [f.injective.eq_iff]

end RootedBallCounts.Patch
