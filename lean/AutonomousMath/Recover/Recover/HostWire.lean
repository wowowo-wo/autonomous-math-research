import Recover.HostTrail

/-! # A finite network of labels and auxiliary centers

Edges between labels carry the prescribed distance, except for unused
slots encoded as unit loops. Each incidence with an auxiliary center
has length one half. Edges between auxiliary centers have length one.
-/

namespace Recover.Network
open Finset
open scoped Classical
noncomputable section

variable {X C I Z J : Type}

inductive Wire (X C : Type)
  | pair (x y : X)
  | spoke (x : X) (a : C)
  | bridge (a b : C)

namespace Wire

def ends : Wire X C → (X ⊕ C) × (X ⊕ C)
  | .pair x y => (.inl x, .inl y)
  | .spoke x a => (.inl x, .inr a)
  | .bridge a b => (.inr a, .inr b)

def cost (d : Table X) : Wire X C → ℝ
  | .pair x y => if x = y then 1 else d x y
  | .spoke _ _ => 1/2
  | .bridge _ _ => 1

theorem positive {d : Table X} (md : Metric d) (e : Wire X C) : 0 < cost d e := by
  cases e <;> simp only [cost]
  · split
    · exact zero_lt_one
    · exact md.pos (by assumption)
  · norm_num
  · norm_num

def lift : Wire X C → Wire (X ⊕ Z) C
  | .pair x y => .pair (.inl x) (.inl y)
  | .spoke x a => .spoke (.inl x) a
  | .bridge a b => .bridge a b

end Wire

inductive Path (L : I → Wire X C) (d : Table X) : X ⊕ C → X ⊕ C → ℝ → Prop
  | nil (x) : Path L d x x 0
  | edge (i : I) (e : Wire X C) (h : L i = e) :
      Path L d e.ends.1 e.ends.2 (e.cost d)
  | flip {x y a} : Path L d x y a → Path L d y x a
  | cat {x y z a b} : Path L d x y a → Path L d y z b → Path L d x z (a+b)

variable {L : I → Wire X C} {d : Table X} {x y z : X}

theorem Path.lift {L' : J → Wire (X ⊕ Z) C} {d' : Table (X ⊕ Z)}
    (old : ∀ x y, d' (.inl x) (.inl y) = d x y)
    (embed : ∀ i, ∃ j, L' j = (L i).lift)
    {u v : X ⊕ C} {t : ℝ} (p : Path L d u v t) :
    Path L' d' (Sum.map Sum.inl id u) (Sum.map Sum.inl id v) t := by
  induction p with
  | nil _ => exact .nil _
  | edge i e he =>
    obtain ⟨j,hj⟩ := embed i
    rw [he] at hj
    have q := Path.edge (d := d') j _ hj
    cases e <;> simpa [Wire.lift, Wire.ends, Wire.cost, old] using q
  | flip _ ih => exact ih.flip
  | cat _ _ ih jh => exact ih.cat jh

/-- There is a route of exactly the desired length. -/
def Route (L : I → Wire X C) (d : Table X) (x y : X) : Prop :=
  Path L d (.inl x) (.inl y) (d x y)

namespace Route

theorem self (md : Metric d) (x : X) : Route L d x x := by
  unfold Route
  rw [md.diag]
  exact .nil _

theorem direct (md : Metric d) (i : I) (h : L i = .pair x y) : Route L d x y := by
  by_cases same : x = y
  · subst y
    exact self md _
  have p := Path.edge (d := d) i _ h
  simpa only [Route, Wire.ends, Wire.cost, ite_eq_right same] using p

theorem flip (p : Route L d x y) (md : Metric d) : Route L d y x := by
  unfold Route at *
  rw [md.symm y x]
  exact p.flip

theorem via (p : Route L d x z) (q : Route L d z y) (eq : d x y = d x z + d z y) :
    Route L d x y := by
  unfold Route at *
  rw [eq]
  exact p.cat q

theorem star {a : C} (i j : I) (hi : L i = .spoke x a) (hj : L j = .spoke y a)
    (eq : d x y = 1) : Route L d x y := by
  unfold Route
  rw [eq, show (1 : ℝ) = 1/2 + 1/2 by norm_num]
  exact (Path.edge i _ hi).cat (Path.edge j _ hj).flip

theorem bridge {a b : C} (i j k : I)
    (hi : L i = .spoke x a) (hj : L j = .bridge a b) (hk : L k = .spoke y b)
    (eq : d x y = 2) : Route L d x y := by
  unfold Route
  rw [eq, show (2 : ℝ) = 1/2 + 1 + 1/2 by norm_num]
  exact ((Path.edge i _ hi).cat (Path.edge j _ hj)).cat (Path.edge k _ hk).flip

end Route

variable [Fintype I]

def wiring (L : I → Wire X C) (i : Fin (Fintype.card I)) :=
  (L ((Fintype.equivFin I).symm i)).ends

def weights (L : I → Wire X C) (d : Table X) (i : Fin (Fintype.card I)) :=
  (L ((Fintype.equivFin I).symm i)).cost d

theorem Path.reaches {u v : X ⊕ C} {t : ℝ} (p : Path L d u v t) (md : Metric d) :
    Reaches (wiring L) (weights L d) u v t := by
  have pos (i) : 0 < weights L d i := Wire.positive md _
  induction p with
  | nil _ => exact ⟨∅, .nil _, by simp⟩
  | edge i e he =>
    refine ⟨insert (Fintype.equivFin I i) ∅, .step _ (.inl ?_) (by simp) (.nil _), ?_⟩
    · simp [wiring, he]
    · simp [weights, he]
  | flip _ ih => exact ih.flip pos
  | cat _ _ ih jh => exact ih.trans jh pos

end
end Recover.Network
