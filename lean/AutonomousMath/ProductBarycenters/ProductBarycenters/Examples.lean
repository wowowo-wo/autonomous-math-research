import ProductBarycenters.Projection

namespace Split
variable {X : Type} {d : X → X → ℝ}

theorem tight_two (hd : Space d) (μ : Law X) (x y b : X) (r : ℝ)
    (hs : ∀ f g : X → ℝ, f x = g x → f y = g y → μ.avg f = μ.avg g)
    (hx : r + d b x ≤ μ.avg (fun z => d z x))
    (hy : r + d b y ≤ μ.avg (fun z => d z y)) : r ≤ 0 := by
  have h := hs (fun z => d z x + d z y) (fun _ => d x y)
    (by simp [hd.self]) (by simp [hd.self,hd.symm y x])
  rw [μ.add (fun z => d z x) (fun z => d z y),μ.const] at h
  linarith [hd.tri x b y,hd.symm x b]

theorem tight_real : Tight (fun x y : ℝ => |x-y|) := by
  intro μ b r h
  obtain ⟨n,a,w,_,_,rep⟩ := μ.repr
  let t := ∑ i, |a i|
  have ht (i : Fin n) : |a i| ≤ t :=
    Finset.single_le_sum (f:=fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have eq : μ.avg (fun z => |z - -t| + |z - t|) = 2*t := by
    conv_rhs => rw [← μ.const (2*t)]
    rw [rep,rep]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨l,u⟩ := abs_le.mp (ht i)
    rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr u)]
    congr 1
    linarith
  rw [μ.add (fun z => |z - -t|) (fun z => |z - t|)] at eq
  linarith [h (-t), h t, le_abs_self (b - -t),neg_le_abs (b-t)]

private noncomputable def triple (x y z : X) : Law X where
  avg f := (f x + f y + f z)/3
  repr := by
    have all : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    refine ⟨3,fun i => if i = 0 then x else if i = 1 then y else z,
      fun _ => 1/3,fun _ => by norm_num,?_,?_⟩
    · norm_num [all]
    intro f
    norm_num [all]
    linarith

theorem not_tight_three (hd : Space d) (b x y z : X) {r : ℝ} (hr : 0 < r)
    (hx : d x b = r) (hy : d y b = r) (hz : d z b = r)
    (h : ∀ w, (d x w = r + d b w ∧ d y w = r + d b w) ∨
      (d y w = r + d b w ∧ d z w = r + d b w) ∨
      (d z w = r + d b w ∧ d x w = r + d b w)) : ¬ Tight d := by
  intro ht
  apply (show 0 < r/3 by linarith).not_ge
  apply ht (triple x y z) b
  intro w
  change r/3 + d b w ≤ (d x w + d y w + d z w)/3
  rcases h w with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    linarith [hd.tri b x w,hd.tri b y w,hd.tri b z w,
      hd.symm b x,hd.symm b y,hd.symm b z]

end Split
