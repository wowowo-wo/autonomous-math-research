import Light.TwinMetric

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

variable {u v : X p} {a b : ℝ}

theorem trace (f : ℕ → X p) (a : ℝ) {n : ℕ} (hn : 0 < n)
    (h : ∀ k < n, edge p j (f k) (f (k+1))) :
    ∃ T, MeshRoute (edge p j) (d p j) a (a+n*d p j) (f 0) (f n) T ∧
      ∀ k ≤ n, (a+k*d p j,f k) ∈ T := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e := h n (by omega)
    have he := MeshRoute.edge e (a:=a+n*d p j) (b:=a+(↑(n+1:ℕ):ℝ)*d p j)
      (by push_cast;ring) (dp p j) e.le
    by_cases h0 : n=0
    · subst n
      simp only [Nat.cast_zero,zero_mul,add_zero] at he
      refine ⟨_,he,?_⟩
      intro k hk
      rcases show k=0 ∨ k=1 by omega with rfl|rfl
      · simpa only [Nat.cast_zero,zero_mul,add_zero] using he.ends.1
      exact he.ends.2
    obtain ⟨S,hS,hk⟩ := ih (by omega) (fun i hi => h i (by omega))
    refine ⟨_,hS.join he,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact Or.inr he.ends.2
    exact Or.inl (hk i (by omega))

def leaf (p : Plan) (j : ℕ) (u v : X p) (i : ℕ) :=
  pt p (cross p j u.val v.val (2*i))

theorem edge.path (e : edge p j u v) (len : b-a = d p j)
    {i : ℕ} (hi : i ≤ (p j).w) :
    ∃ T, MeshRoute (edge p (j+1)) (d p (j+1)) a b u v T ∧
      ((a+b)/2,leaf p j u v i) ∈ T := by
  have hp := (p j).pos
  obtain ⟨T,hT,F⟩ := trace (p:=p) (j:=j+1) (fun k => pt p (branch p j u.val v.val i k)) a
    (n:=2*(p j).n) (by omega) (fun k hk => (E.branch_step e hi hk).lift)
  have ht := F (p j).n (by omega)
  rw [E.left e, E.right e,pt_val,pt_val,Nat.cast_mul,Nat.cast_ofNat,ratio,← len,
    show a+(b-a)=b by ring] at hT
  rw [mid _ _ hi, show a+↑(p j).n*d p (j+1) = (a+b)/2 by linarith [ratio p j]] at ht
  exact ⟨T,hT,ht⟩

end
end Light.Twin
