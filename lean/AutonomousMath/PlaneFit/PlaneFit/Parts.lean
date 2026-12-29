import PlaneFit.Heavy
import PlaneFit.Mid

/-! Induction hypotheses for a subwalk, with the enclosing scale as a parameter. -/
namespace PlaneFit
open Real
variable {V : Type*} {r τ : V → V → ℝ} {h : V → ℝ}
  {x y u v : V} {l a : Edges V}

noncomputable def oriented (h : V → ℝ) (τ : V → V → ℝ) (i j : V) := τ i j * (h j-h i)

def Estimate (r : V → V → ℝ) (h : V → ℝ) (τ : V → V → ℝ) (a : Edges V) : Prop :=
  ∀ {u v : V}, Goes u v a → ∀ Q : Peak h u a, ∀ t : ℝ, 11*√(total r a)/10 ≤ t →
    |total (oriented h τ) a - Q.sign r τ * (h v-h u)| + Q.extra r ≤ total (credit r h t) a

private theorem root_size {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ab : 4*A ≤ 3*B) :
    11*√A/10 ≤ √B := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  linarith only [sq_sqrt ha,sq_sqrt hb,ab,hb]

variable (M : Control r h τ)
include M

theorem Peak.shift (P : Peak h x l) (p : Goes x y l) (q : Goes u v a)
    (sub : ∀ i ∈ verts u a, i ∈ verts x l)
    (size : 4*total r a ≤ 3*total r l) (iq : Estimate r h τ a)
    {f : ℝ} (hf : 0 ≤ f) (pay : total r l ≤ 4*total r a ∨ P.fine r ≤ f) :
    |total (oriented h τ) a - P.sign r τ * (h v-h u)| ≤
      total (credit r h (√(total r l))) a + P.extra r + f := by
  obtain ⟨Q⟩ := peak_exists h u a
  have nn := total_nn (fun i j => (M.pos i j).le)
  have b := iq q Q _ (root_size (nn a) (nn l) size)
  have c := P.switch M Q p q sub hf pay
  rw [show total (oriented h τ) a - P.sign r τ * (h v-h u) =
    (total (oriented h τ) a - Q.sign r τ * (h v-h u)) +
      (Q.sign r τ - P.sign r τ) * (h v-h u) by ring]
  apply (abs_add_le _ _).trans
  linarith only [b,c]

theorem Peak.increase (P : Peak h x l) (p : Goes x y l) (ne : l ≠ [])
    {t : ℝ} (ht : 11*√(total r l)/10 ≤ t) :
    total (credit r h (√(total r l))) l + 3*P.extra r ≤ total (credit r h t) l := by
  have hp := total_pos M.pos ne
  have hs := sqrt_pos_of_pos hp
  unfold extra
  split
  · rename_i e
    have b := credit_raise M.pos l hs ht
      (fun i j g => (P.cover i (p.edge_mem g).1 j (p.edge_mem g).2).trans e)
    rw [show total r l / √(total r l) = √(total r l) from
      (div_eq_iff hs.ne').mpr (mul_self_sqrt hp.le).symm] at b
    linarith only [b,hs]
  · rw [mul_zero,add_zero]
    exact total_compare l fun i j _ => credit_mono (M.pos i j) hs (by linarith only [ht,hs])

theorem balanced {b : Edges V} (ia : Estimate r h τ a) (ib : Estimate r h τ b)
    (na : a ++ b ≠ []) (sa : total r (a ++ b) ≤ 4*total r a)
    (sb : total r (a ++ b) ≤ 4*total r b) : Estimate r h τ (a ++ b) := by
  intro x y p P t ht
  obtain ⟨u,q,z⟩ := p.split
  have e := total_append r a b
  have left := P.shift M p q (fun i m => (verts_append q z i).mpr (.inl m))
    (by linarith only [sb,e]) ia le_rfl (.inl sa)
  have right := P.shift M p z (fun i m => (verts_append q z i).mpr (.inr m))
    (by linarith only [sa,e]) ib le_rfl (.inl sb)
  apply le_trans _ (P.increase M p na ht)
  rw [total_append,total_append,show ∀ s t k : ℝ,
    s+t-k*(h y-h x) = (s-k*(h u-h x))+(t-k*(h y-h u)) from fun _ _ _ => by ring]
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [left,right]

theorem heavy {b : Edges V} (ia : Estimate r h τ a) (ib : Estimate r h τ b)
    (i j : V) (s : total r (a ++ (i,j)::b) ≤ 2*r i j) :
    Estimate r h τ (a ++ (i,j)::b) := by
  intro x y p P t ht
  obtain ⟨u,q,z⟩ := p.split
  cases z with
  | next tail =>
    have e : total r (a ++ (i,j)::b) = total r a + (r i j + total r b) := by simp
    have ca := total_nn (fun i j => (M.pos i j).le) a
    have cb := total_nn (fun i j => (M.pos i j).le) b
    have left := P.shift M p q (fun k m => (verts_append q (.next tail) k).mpr (.inl m))
      (by linarith only [e,cb,s,M.pos i j]) ia (P.fine_nn M) (.inr le_rfl)
    have right := P.shift M p tail
      (fun k m => (verts_append q (.next tail) k).mpr (.inr (List.mem_cons_of_mem _ m)))
      (by linarith only [e,ca,s,M.pos i j]) ib (P.fine_nn M) (.inr le_rfl)
    have edge : (i,j) ∈ a ++ (i,j)::b := by simp
    have mid := P.central_edge M p edge
    have hlow := credit_lower (h:=h) (M.pos i j)
      (sqrt_le_sqrt (show r i j ≤ total r (a ++ (i,j)::b) by linarith only [e,ca,cb]))
    have h1 := P.heavy_extra M p edge s
    have h2 := P.heavy_fine M p edge s
    have pos := fee_nn (h:=h) (M.pos i j)
    apply le_trans _ (P.increase M p (by simp) ht)
    rw [total_append,total_cons,total_append,total_cons,oriented,
      show ∀ a b k : ℝ, a + (τ i j * (h j-h i) + b) - k*(h y-h x) =
        (a-k*(h i-h x)) + ((τ i j-k)*(h j-h i) + (b-k*(h y-h j))) from
        fun _ _ _ => by ring]
    apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
    linarith only [left,right,h1,h2,hlow,pos,mid,P.extra_nn (r:=r)]

end PlaneFit
