import Recover.TokenDrop
import Recover.Lottery

/-! # A bound for each compatible input -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

abbrev Certificates (X : Type) := Table X → Finset (X × X)

structure Account (U : Domain X) (P : Goal X) (D : ℕ) where
  p : Predictor U P D
  B : Table X
  F : Certificates X
  cert : ∀ d ∈ U, Symmetric (F d) ∧ Cert d (F d)
  met : AllMetric U
  hd : 0 < D

def Account.bill (k : Account U P D) (S : Domain X) (d : Table X) :=
  100*k.p.funds S d + 4*ordinary k.B d (k.F d) S +
    100*((Fintype.card X:ℝ)/D)*vertex (k.F d) S

variable {k : Account U P D} {d : Table X} {x y : X}

theorem Account.nn (k : Account U P D) (sub : S ⊆ U) (d : Table X) (h : d ∈ S) :
    0 ≤ k.bill S d := by
  unfold bill
  have := k.p.nonneg sub _ h
  have := ordinary_nonneg k.B d (k.F d) S
  have := vertex_nonneg (k.F d) S
  positivity

theorem Account.from_funds (k : Account U P D) (t : T ⊆ S)
    {a : ℝ} (ha : k.p.funds T d + a ≤ k.p.funds S d) :
    k.bill T d + 100*a ≤ k.bill S d := by
  unfold bill
  have := mul_le_mul_of_nonneg_left (vertex_mono (k.F d) t)
    (show 0 ≤ 100*((Fintype.card X:ℝ)/D) by positivity)
  linarith [ordinary_mono k.B d (k.F d) t]

theorem Account.from_token (k : Account U P D) (u : S ⊆ U) (t : T ⊆ S)
    (hd : d ∈ T) (a : ¬Known S x y) (b : Known T x y)
    (c : token k.B d (k.F d) x y) :
    k.bill T d + 4 ≤ k.bill S d := by
  unfold bill
  have := mul_le_mul_of_nonneg_left (vertex_mono (k.F d) t)
    (show 0 ≤ 100*((Fintype.card X:ℝ)/D) by positivity)
  linarith [ordinary_drop t a b c, k.p.mono u t d hd]

theorem Account.from_vertex (k : Account U P D) (u : S ⊆ U) (t : T ⊆ S)
    (hd : d ∈ T) {c : ℝ} (hc : vertex (k.F d) T + c ≤ vertex (k.F d) S) :
    k.bill T d + 100*((Fintype.card X:ℝ)/D)*c ≤ k.bill S d := by
  unfold bill
  have := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 100*((Fintype.card X:ℝ)/D) by positivity)
  linarith [ordinary_mono k.B d (k.F d) t, k.p.mono u t d hd]

def Continue (k : Account U P D) (S : Domain X) : Prop :=
  ∀ T, T ⊆ S → unknown T < unknown S → Plan P T (k.bill T)

theorem resume (go : Continue k S) (u : S ⊆ U) (a : ¬Known S x y) :
    Plan P S (fun d => k.bill S d + 1) := by
  refine .query x y fun d _ =>
    (go _ ask_sub (unknown_lt ask_sub a known_ask)).mono ?_
  intro e he
  have h := k.p.mono u ask_sub e he
  have := k.from_funds ask_sub (a := 0) (by simpa using h)
  linarith

end
end Recover
