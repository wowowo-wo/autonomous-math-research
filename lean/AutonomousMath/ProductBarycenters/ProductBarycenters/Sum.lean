import ProductBarycenters.Relay
namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem Relay.add (hd : Space d) (he : Space e) (rx : Relay d) (ry : Relay e) :
    Relay (addDist d e) := by
  rintro μ ⟨x,y⟩ a b ha hb h
  let f := fun v => e y v + b - (μ.push Prod.snd).avg (fun z => e z v)
  let g := fun u => (μ.push Prod.fst).avg (fun z => d z u) + a - d x u
  have sep (v : Y) (u : X) : f v ≤ g u := by
    have z := h (u,v)
    unfold addDist at z
    rw [μ.add (fun z => d z.1 u) (fun z => e z.2 v)] at z
    simp only [f,g,Law.push]
    linarith
  let c := sSup (Set.range f)
  have hlo (v) : f v ≤ c :=
    le_csSup (show BddAbove (Set.range f) from ⟨g x,by rintro _ ⟨v,rfl⟩; exact sep v x⟩)
      (Set.mem_range_self _)
  have hhi (u) : c ≤ g u :=
    csSup_le ⟨f y,Set.mem_range_self _⟩ (by rintro _ ⟨v,rfl⟩; exact sep v u)
  rcases le_total 0 c with hc|hc
  · exact relay_chain hd he rx ry μ x y a b c ha hb hc
      (fun u => by have k := hhi u; unfold g at k; linarith)
      (fun v => by have k := hlo v; unfold f at k; linarith)
  obtain ⟨p,q,hz,hp,hq,hl⟩ := relay_chain he hd ry rx (μ.push Prod.swap) y x a b (a+b-c)
    ha hb (by linarith)
    (fun v => by
      have k := hlo v
      simp only [f,Law.push,Prod.fst_swap] at k ⊢
      linarith)
    (fun u => by
      have k := hhi u
      simp only [g,Law.push,Prod.snd_swap] at k ⊢
      linarith)
  refine ⟨fun ν t => (p (ν.push Prod.swap) t).swap,fun ν t => q (ν.push Prod.swap) t,?_,
    by simp [hp],hq,?_⟩
  · intro z
    simp [fun w => (hz w).1,fun w => (hz w).2]
  intro α β t s
  have k : Short (addDist d e) (addDist e d) Prod.swap := by
    intro u v
    simp [addDist,add_comm]
  have h' := (hl (α.push Prod.swap) (β.push Prod.swap) t s).trans
    (add_le_add_left (W_map (hd.add he) (he.add hd) k α β) _)
  simpa only [addDist,Prod.fst_swap,Prod.snd_swap,add_comm] using h'
end Split
