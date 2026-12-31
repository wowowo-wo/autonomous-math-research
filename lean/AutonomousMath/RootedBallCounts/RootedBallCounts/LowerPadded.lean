import RootedBallCounts.LowerTailDegree
import RootedBallCounts.LowerStretch

/-! Exact order by attaching a path at an arm vertex. -/

namespace RootedBallCounts
open SimpleGraph Patch Caterpillar
open scoped Classical

def SubcubicFamily (n R K : ℕ) : Prop :=
  ∃ T : Fin K → SimpleGraph (Fin n),
    (∀ i, (T i).Connected) ∧
    (∀ i x, (T i).degree x ≤ 3) ∧
    (∀ i j, SameGraphDeck R (T i) (T j)) ∧
    (∀ i j, (T i ≃g T j) → i = j)

namespace Core
variable {A : Type} [Fintype A] [Nonempty A] {P Q : Core A} {h t R : ℕ}

def port (a : A) (h : ℕ) : Site A h := (a,start h 0)

def paddedGraph (P : Core A) (a : A) (h k : ℕ) :=
  Tail.graft (P.stretched h) (port a h) k

theorem padded_deck (jp : P.Joined) (jq : Q.Joined) (fp : P.Free (t+1)) (fq : Q.Free (t+1))
    (hr : 2*R+1 ≤ span h*t) (a : A) (k : ℕ) :
    SameGraphDeck R (P.paddedGraph a h k) (Q.paddedGraph a h k) := by
  have hs := span_condition hr
  have cp := P.connected jp h
  have cq := Q.connected jq h
  let x := port a h
  obtain ⟨e,he⟩ := chart_exists P Q fp fq x.1 x.1
  let f := lift e h
  have hf : f x = x := Prod.ext he.center rfl
  have old (y : Site A h) (hy : (P.stretched h).dist x y ≤ 2*R+1)
      (z : Site A h) :
      (Q.stretched h).Adj (f y) (f z) ↔ (P.stretched h).Adj y z := by
    obtain ⟨p,hp⟩ := cp.exists_walk_length_eq_dist x y
    exact adjacency (y := z) (reached p) he (by omega)
  have deck : SameGraphDeck R (P.stretched h) (Q.stretched h) :=
    equal_deck jp jq fp fq (by omega)
  refine edit_deck cp cq deck (Tail.edit cp x k) (Tail.edit cq x k) f
    (fun y => balls_match jp jq (x := x) (y := y) he (by omega)) old ?_
  intro y hy z
  apply Tail.new_adj f hf
  rintro u v rfl rfl
  exact old u hy v

omit [Nonempty A] in
theorem padded_degree (P : Core A) (a : A) (h k : ℕ) (x) :
    (P.paddedGraph a h k).degree x ≤ 3 :=
  Tail.degree P.degree_bound (P.arm_degree a 0 0) k x

theorem padded_recover (jp : P.Joined) (jq : Q.Joined) {a : A} {k : ℕ}
    (e : P.paddedGraph a h k ≃g Q.paddedGraph a h k) :
    Nonempty (P.bare ≃g Q.bare) := by
  obtain ⟨f⟩ := Tail.recover (P.two h) (Q.two h) e
  exact recover jp jq f

theorem padded_family {K n : ℕ} (P : Fin K → Core A)
    (jp : ∀ i, (P i).Joined) (fp : ∀ i, (P i).Free (t+1))
    (hi : ∀ i j, ((P i).bare ≃g (P j).bare) → i = j)
    (hr : 2*R+1 ≤ span h * t)
    (hn : Fintype.card A * (3*(h+1)+1) ≤ n) : SubcubicFamily n R K := by
  let a : A := Classical.arbitrary A
  let k := n - Fintype.card A * (3*(h+1)+1)
  have card : Fintype.card (Site A h ⊕ Fin k) = n := by
    rw [Fintype.card_sum,Fintype.card_fin,order]
    unfold k
    omega
  let T (i : Fin K) := ((P i).paddedGraph a h k).overFin card
  let e (i : Fin K) : (P i).paddedGraph a h k ≃g T i := ((P i).paddedGraph a h k).overFinIso card
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i
    exact (e i).connected_iff.mp (Tail.connected ((P i).connected (jp i) h) _ _)
  · intro i x
    exact (e i).symm.degree_eq x ▸ (P i).padded_degree a h k ((e i).symm x)
  · intro i j
    exact (SameGraphDeck.of_iso (e i).symm).trans
      ((padded_deck (jp i) (jp j) (fp i) (fp j) hr a k).trans (SameGraphDeck.of_iso (e j)))
  · intro i j f
    obtain ⟨g⟩ := padded_recover (jp i) (jp j) (((e i).trans f).trans (e j).symm)
    exact hi i j g

end Core
end RootedBallCounts
