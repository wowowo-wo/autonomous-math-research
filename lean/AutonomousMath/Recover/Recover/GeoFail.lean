import Recover.GeoRow

/-! # The first failed bound

Test upper bounds in increasing order, followed by lower bounds in decreasing
order. At a correct entry where the first failure occurs, a correct witness leg
would expose a wrong prediction adjacent to the other endpoint.
-/

namespace Recover.Geo

variable {X : Type} {R : X → X → Prop} {A d : Table X} {x y z : X}

structure UpFail (R : X → X → Prop) (A : Table X) (x y : X) : Prop where
  fails : ¬ Upper R A x y
  prior : ∀ u v, A u v < A x y → Upper R A u v

structure LoFail (R : X → X → Prop) (A : Table X) (x y : X) : Prop where
  fails : ¬ Lower R A x y
  upper : ∀ u v, Upper R A u v
  prior : ∀ u v, A x y < A u v → Lower R A u v

def Failed (R : X → X → Prop) (A : Table X) (x y : X) : Prop :=
  UpFail R A x y ∨ LoFail R A x y

theorem Failed.absent (bad : Failed R A x y) : ¬R x y := by
  intro e
  rcases bad with u | l
  · exact u.fails fun _ _ h => (h x y e).le
  · exact l.fails fun _ _ h => (h x y e).ge

theorem UpFail.swap (bad : UpFail R A x y) (symm : ∀ a b, A a b = A b a) :
    UpFail R A y x := by
  refine ⟨?_, fun u v h => bad.prior u v (h.trans_eq (symm y x))⟩
  intro h
  apply bad.fails
  intro e me he
  rw [me.symm, symm]
  exact h e me he

theorem LoFail.swap (bad : LoFail R A x y) (symm : ∀ a b, A a b = A b a) :
    LoFail R A y x := by
  refine ⟨?_, bad.upper, fun u v h => bad.prior u v ((symm x y).trans_lt h)⟩
  intro h
  apply bad.fails
  intro e me he
  rw [me.symm, symm]
  exact h e me he

theorem Failed.swap (bad : Failed R A x y) (symm : ∀ a b, A a b = A b a) :
    Failed R A y x :=
  bad.imp (fun h => h.swap symm) (fun h => h.swap symm)

theorem Upper.tight (up : Upper R A x y) (ag : Respects R A d)
    (correct : A x y = d x y) : Upper R d x y := by
  intro e me he
  rw [← correct]
  exact up e me fun u v h => (he u v h).trans (ag u v h)

theorem Lower.tight (lo : Lower R A x y) (ag : Respects R A d)
    (correct : A x y = d x y) : Lower R d x y := by
  intro e me he
  rw [← correct]
  exact lo e me fun u v h => (he u v h).trans (ag u v h)

variable [Fintype X]

/-- The leg `xz` in a tight sum must be wrong if no measured neighbor of
`x` exposes an error in row `y`. -/
theorem UpFail.wrong (bad : UpFail R A x y) (md : Metric d)
    (rs : ∀ a b, R a b → R b a) (ag : Respects R A d)
    (correct : A x y = d x y) (clear : ∀ w, R x w → A y w = d y w)
    (xz : x ≠ z) (yz : y ≠ z) (sum : d x y = d x z + d z y) :
    A x z ≠ d x z := by
  intro leg
  have first := bad.prior x z (by linarith [md.pos yz.symm])
  obtain ⟨w, hw, wx, eq⟩ := upper_neighbor md rs xz (first.tight ag leg)
  have step : d x w + d y w ≤ d x y := by
    linarith [md.tri w z y, md.symm w y]
  have val := clear w hw
  have earlier := bad.prior y w (by linarith [md.pos wx.symm])
  apply bad.fails
  intro e me he
  have known := (he x w hw).trans (ag x w hw).symm
  linarith [me.tri x w y, me.symm w y, earlier e me he]

/-- A tight difference can use the larger or the smaller summand at `xz`.
In the first case either sign can occur at the next neighbor. -/
theorem LoFail.wrong (bad : LoFail R A x y) (md : Metric d)
    (rs : ∀ a b, R a b → R b a) (ag : Respects R A d)
    (correct : A x y = d x y) (clear : ∀ w, R x w → A y w = d y w)
    (xz : x ≠ z) (yz : y ≠ z)
    (diff : d x z = d x y + d z y ∨ d z y = d x z + d x y) :
    A x z ≠ d x z := by
  intro leg
  have ordinary (w : X) (hw : R x w) (wx : w ≠ x)
      (step : d x w + d x y ≤ d y w) : False := by
    have val := clear w hw
    have earlier := bad.prior y w (by linarith [md.pos wx.symm])
    apply bad.fails
    intro e me he
    have known := (he x w hw).trans (ag x w hw).symm
    linarith [me.tri y x w, me.symm y x, earlier e me he]
  rcases diff with big | small
  · have first := bad.prior x z (by linarith [md.pos yz.symm])
    obtain ⟨w, hw, wx, h | h⟩ := lower_neighbor md rs xz (first.tight ag leg)
    · have val := clear w hw
      have step : d x y + d y w ≤ d x w := by
        linarith [md.tri w z y, md.symm w y]
      apply bad.fails
      intro e me he
      have known := (he x w hw).trans (ag x w hw).symm
      linarith [me.tri x y w, bad.upper y w e me he]
    · exact ordinary w hw wx (by linarith [md.tri w y z, md.symm y w, md.symm z y])
  · obtain ⟨w, hw, wx, h⟩ := upper_neighbor md rs xz ((bad.upper x z).tight ag leg)
    exact ordinary w hw wx (by linarith [md.tri z w y, md.symm y w, md.symm z w])

/-- Outside any certificate, apply the one-row extension lemma to that
certificate to choose a witness with its first leg in the certificate.
Then apply the failure rule at both endpoints. -/
theorem Failed.hidden (bad : Failed R A x y) (md : Metric d)
    (rs : ∀ a b, R a b → R b a) (ag : Respects R A d)
    (symm : ∀ a b, A a b = A b a) (xy : x ≠ y) (correct : A x y = d x y)
    (left : ∀ w, R x w → A y w = d y w) (right : ∀ w, R y w → A x w = d x w)
    {F : Finset (X × X)} (fs : Symmetric F) (cert : Cert d F) (miss : (x,y) ∉ F) :
    ∃ z, (x,z) ∈ F ∧ A y z ≠ d y z ∧ A x z ≠ d x z := by
  let rel := fun u v => (u,v) ∈ F
  have fixed (e : Table X) (me : Metric e) (he : Respects rel d e) : e x y = d x y := by
    rw [cert e me (fun p hp => he _ _ hp)]
  have flip : A y x = d y x := by rw [symm, correct, md.symm]
  rcases bad with upper | lower
  · have tight : Upper rel d x y := fun e me he => (fixed e me he).le
    obtain ⟨z, hz, zx, eq⟩ := upper_neighbor md fs xy tight
    have yz : y ≠ z := by
      intro e
      subst z
      exact miss hz
    refine ⟨z, hz, ?_, upper.wrong md rs ag correct left zx.symm yz eq⟩
    apply (upper.swap symm).wrong md rs ag flip right yz zx.symm
    rw [md.symm y x, md.symm y z, md.symm z x, eq, add_comm]
  · have tight : Lower rel d x y := fun e me he => (fixed e me he).ge
    obtain ⟨z, hz, zx, eq⟩ := lower_neighbor md fs xy tight
    have yz : y ≠ z := by
      intro e
      subst z
      exact miss hz
    refine ⟨z, hz, ?_, lower.wrong md rs ag correct left zx.symm yz eq⟩
    apply (lower.swap symm).wrong md rs ag flip right yz zx.symm
    rw [md.symm y x, md.symm y z, md.symm z x]
    rcases eq with e | e
    · exact Or.inr (by rw [e, add_comm])
    · exact Or.inl (by rw [e, add_comm])

end Recover.Geo
