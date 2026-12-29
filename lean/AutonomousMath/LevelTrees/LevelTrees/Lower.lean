import LevelTrees.Cost
import LevelTrees.UpperRepair

/-! # Two metrics with the same observations and different optima -/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def requests (m : V → V) := univ.image (fun x => (x,m x))

theorem request_labels {d : Table V} (hd : IsMetric d) {m : V → V}
    (rev : ∀ x, m (m x) = x) {r : V → ℝ} (lab : ∀ x, d x (m x) = r x) :
    Labels d (requests m) r where
  nonneg x := (hd.nn x _).trans_eq (lab x)
  bound p hp := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have h : d x (m x) = r (m x) := (hd.symm _ _).trans (by simpa [rev] using lab (m x))
    exact le_min (lab x).le h.le
  tight x _ := ⟨m x,.inl (mem_image_of_mem _ (mem_univ x)),lab x⟩

theorem opt_pos [Nonempty V] {d : Table V} (hd : IsMetric d)
    {m : V → V} (ne : ∀ x, x ≠ m x) : 0 < opt d (requests m) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨F,serve,best⟩ := (opt_best d (requests m)).1
  have conn : Joined F x (m x) := serve _ (mem_image_of_mem _ (mem_univ x))
  have ex : ∃ p ∈ F, p.1 ≠ p.2 := by
    by_contra! eq
    exact ne x ((conn (fun y => x = y) (fun e he => by rw [eq e he])).mp rfl)
  obtain ⟨p,hp,h⟩ := ex
  rw [← best]
  exact (hd.pos h).trans_le (single_le_sum (f := fun j : V × V => d j.1 j.2)
    (fun _ _ => hd.nn _ _) hp)

theorem matching_gap (n : ℕ) (large : 166024 ≤ n) (ev : Even n) :
    ∃ (X : Type) (_ : Fintype X) (m : X → X) (d t : Table X) (r : X → ℝ),
      Fintype.card X = n ∧ (∀ x, m (m x) = x) ∧ (∀ x, x ≠ m x) ∧
      IsMetric d ∧ IsMetric t ∧ (∀ x, d x (m x) = r x) ∧ (∀ x, t x (m x) = r x) ∧
      (∀ a, 0 < a → Same d t (level r a)) ∧
      0 < opt d (requests m) ∧
      (rounds n:ℝ) * opt d (requests m) ≤ 60 * opt t (requests m) ∧
      0 < potential d r ∧ (rounds n:ℝ) * potential d r ≤ 120 * potential t r := by
  have c4 : Board.count 4 4 = 166024 := by
    norm_num [Board.count,sum_range_succ]
  obtain ⟨X,E,hX,hE,P,seen,sz,ne,cmp⟩ := Board.boards (c4.trans_le large) ev
  have hc := P.N.cheap_metric
  have ht := P.N.full_metric
  have pos := opt_pos hc P.ne
  have prices : (rounds n:ℝ) * opt P.N.cheap (requests P.m) ≤
      60 * opt P.N.full (requests P.m) :=
    (mul_le_mul_of_nonneg_left (P.N.price_upper P.m P.act P.rest P.valid P.cover)
      (Nat.cast_nonneg _)).trans (cmp.trans (mul_le_mul_of_nonneg_left
        (P.N.price_lower P.m P.marks P.used) (by norm_num)))
  have hc' : Labels P.N.cheap (requests P.m) P.label := request_labels hc P.rev P.eq
  have ht' : Labels P.N.full (requests P.m) P.label := request_labels ht P.rev (fun _ => rfl)

  refine ⟨X,hX,P.m,P.N.cheap,P.N.full,P.label,sz,P.rev,P.ne,hc,ht,P.eq,
    fun _ => rfl,seen,pos,prices,pos.trans_le (opt_le_potential hc.upper hc'),?_⟩
  have aux := mul_le_mul_of_nonneg_left (potential_le_twice hc.upper hc')
    (Nat.cast_nonneg (α := ℝ) (rounds n))
  linarith only [prices,aux,opt_le_potential ht.upper ht']

end
end LevelTrees
