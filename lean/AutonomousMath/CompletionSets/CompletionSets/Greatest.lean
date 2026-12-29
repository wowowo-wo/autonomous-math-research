import CompletionSets.Entry
import CompletionSets.Implications

/-! # Sharpness for the greatest completion alone -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}

namespace Line

theorem response {n : ℕ} {v : ℕ → X} (hn : 1 ≤ n) (free : chordless P n v)
    (obs : ∀ i, i < n → P.E (v i) (v (i+1))) :
    ∃ (A B : Data P) (d e : Table X), Changed P A B ∧ Satisfies P A d ∧ Satisfies P B e ∧
      ∀ q, Satisfies P B q → q (v 0) (v n) + ∑ i ∈ range n, P.δ (v i) (v (i+1)) ≤ d (v 0) (v n) := by
  let t : ℕ → Bool := fun _ => false
  let M := ∑ i ∈ range n, long P v t i
  have size : (∑ _i ∈ range n, (1:ℝ)) ≤ M := sum_le_sum fun i _ => long_ge _ _ _ i
  obtain ⟨d,old⟩ := place hn free.1 (fun i _ => long_ge P v t i) (le_refl M)
  obtain ⟨e,new⟩ := place hn free.1 (l := fun _ => 1) (fun _ _ => le_rfl) size
  have h := exact_ok old new free
  have rev (i j : X) (ne : i ≠ j) (m : P.H i j) : close P e d i j := (h i j ne m).symm
  refine ⟨data P old.metric new.metric h,data P new.metric old.metric rev,d,e,?_,
    satisfies old.metric new.metric h,satisfies new.metric old.metric rev,?_⟩
  · intro i j _ _
    have iff : close P e d i j ↔ close P d e i j := and_comm
    by_cases c : close P d e i j
    · simp only [data,ite_eq_left c,ite_eq_left (iff.mpr c)]
      exact ⟨c.1,c.2,c.1,c.2⟩
    simp only [data,ite_eq_right c,ite_eq_right (mt iff.mp c),min_comm (e i j),
      max_comm (e i j)]
    exact ⟨le_add_of_nonneg_right (P.dn _ _),le_add_of_nonneg_right (P.dn _ _),
      le_add_of_nonneg_right (P.dn _ _),le_add_of_nonneg_right (P.dn _ _)⟩
  intro q sq
  apply (add_le_add_left (walk_length sq.1 v n) _).trans
  rw [←sum_add_distrib,old.total]
  apply sum_le_sum
  intro i hi
  have lt := mem_range.mp hi
  have up := (sq.2 _ _ (free.1 i (i+1) (by omega) lt) (obs i lt)).2
  have near : close P e d (v i) (v (i+1)) := (adjacent old new lt).symm
  simp only [data,ite_eq_left near,new.steps i lt] at up
  exact add_le_add_left up _

end Line

def Stable (P : Spec X) (r : ℝ) : Prop :=
  ∀ (A B : Data P) (d e : Table X), Changed P A B → Satisfies P A d → Satisfies P B e →
    Within (fun _ _ => r) (ceiling A) (ceiling B)

theorem stable_iff {r : ℝ} (conn : ∀ A : Data P, Connected A)
    (hr : 0 ≤ r) (bc : Constant P r) :
    Stable P r ↔ ∀ a ∈ pathSums P, a ≤ r := by
  constructor
  · intro stable a ha
    rcases ha with rfl|⟨n,v,free,obs,rfl⟩
    · exact hr
    by_cases sm : n = 0
    · simpa [sm] using hr
    obtain ⟨A,B,d,e,c,f,g,high⟩ := Line.response (by omega) free obs
    linarith only [high _ (ceiling_fit (conn B) g),below (conn A) f (v 0) (v n),
      (stable A B d e c f g (v 0) (v n)).1]
  intro h A B d e c f g
  have transfer := (uniform hr bc).mpr h
  have adjust (C D : Data P) (u w : Table X) (ch : Changed P C D)
      (p : Satisfies P C u) (q : Satisfies P D w) (x y : X) : ceiling C x y ≤ ceiling D x y + r := by
    obtain ⟨s,ss,close⟩ := transfer _ _ _ _ ch (ceiling_fit (conn C) p) q
    by_cases eq : x = y
    · subst y
      simpa only [(ceiling_fit (conn C) p).1.diag,(ceiling_fit (conn D) q).1.diag,zero_add] using hr
    rw [←bc x y eq]
    exact (close x y).1.trans (add_le_add_left (below (conn D) ss x y) _)
  have cr : Changed P B A := by
    intro x y ne ob
    obtain ⟨l,m,u,w⟩ := c x y ne ob
    exact ⟨m,l,w,u⟩
  exact fun x y => ⟨adjust A B d e c f g x y,adjust B A e d cr g f x y⟩
end Pattern

end
end CompletionSets
