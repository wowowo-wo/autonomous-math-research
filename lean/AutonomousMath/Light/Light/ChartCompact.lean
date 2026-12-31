import Light.ChartSmooth
import Light.ChartRegular

namespace Light.Charts
open Filter Topology Set
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No convergence assumption on the moving centers. The labels f identify
the smoothed compact metric space with the original limit metric space. -/
theorem compact_moving_limit {f : Y ≃ₜ X} {o : Y} (S : Stages X E (f o))
    (hs : Asymptotic f o) (hreg : ∀ p : Y, p ≠ o → Regular E p)
    (x : ℕ → Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hz : Tendsto r atTop (𝓝 0)) : PointedLimit E x r := by
  intro T ht ε he
  by_contra h
  obtain ⟨i,hi,bad⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (not_eventually.mp h))
  obtain ⟨p,_,j,hj,hp⟩ := isCompact_univ.tendsto_subseq
    (x := x ∘ i) (fun _ => mem_univ _)
  let k := i ∘ j
  have hx : Tendsto (x ∘ k) atTop (𝓝 p) := hp
  have hkr : ∀ n, 0 < (r ∘ k) n := fun n => hr _
  have hk0 : Tendsto (r ∘ k) atTop (𝓝 0) := hz.comp (hi.comp hj).tendsto_atTop
  have hk : PointedLimit E (x ∘ k) (r ∘ k) := by
    by_cases hpo : p = o
    · subst p
      exact hs.transfer hx hkr hk0 (S.moving_limit
        (f.continuous.continuousAt.tendsto.comp hx) hkr hk0)
    exact (hreg p hpo).moving_limit hx hkr hk0
  obtain ⟨n,hn⟩ := (hk T ht ε he).exists
  exact bad (j n) hn
end Light.Charts
