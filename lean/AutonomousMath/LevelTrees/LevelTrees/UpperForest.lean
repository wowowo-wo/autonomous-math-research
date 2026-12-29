import LevelTrees.UpperCuts

/-! # Pruning edges without changing the components -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V}

/-- Every purchased edge is the only one crossing some cut. -/
def Forest (E : Edges V) : Prop :=
  ∀ e ∈ E, ∃ c : V → Bool, c e.1 ≠ c e.2 ∧ ∀ g ∈ E, c g.1 ≠ c g.2 → e = g

theorem prune (E : Edges V) : ∃ F, F ⊆ E ∧ Forest F ∧ Serves F E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases red : ∃ a ∈ E, Joined (E.erase a) a.1 a.2
    · obtain ⟨a,ha,alt⟩ := red
      obtain ⟨F,sub,tree,h⟩ := ih _ (erase_ssubset ha)
      exact ⟨F,sub.trans (erase_subset _ _),tree,fun g hg =>
        ((Joined.edge hg).erase_of_redundant alt).of_map h⟩
    refine ⟨E,Subset.rfl,?_,fun _ he => Joined.edge he⟩
    intro a ha
    let c (x) := decide (Joined (E.erase a) a.1 x)
    have sep : c a.1 ≠ c a.2 := fun eq =>
      red ⟨a,ha,(decide_eq_decide.mp eq).mp (Joined.refl _ _)⟩
    refine ⟨c,sep,fun g hg diff => ?_⟩
    by_contra ne
    exact diff (decide_eq_decide.mpr
      ((Joined.edge (mem_erase.mpr ⟨Ne.symm ne,hg⟩)).reach_iff _))


variable [Fintype V]

theorem opt_forest (hd : Metric d) (B : Edges V) :
    ∃ F, Forest F ∧ Serves F B ∧ length d F = opt d B := by
  obtain ⟨E,h,e⟩ := (opt_best d B).1
  obtain ⟨F,sub,forest,conn⟩ := prune E
  have serves : Serves F B := fun _ he => (h _ he).of_map conn
  exact ⟨F,forest,serves,le_antisymm ((length_mono hd sub).trans_eq e)
    ((opt_best _ _).2 _ serves)⟩

theorem potential_forest (hd : Metric d) (r : V → ℝ) :
    ∃ F f, Forest F ∧ Roots F r f ∧ length d F + payment r f = potential d r := by
  obtain ⟨⟨E,f⟩,a,eq⟩ := (potential_best d r).1
  obtain ⟨F,sub,forest,conn⟩ := prune E
  have root : Roots F r f := ⟨fun x => (a.own x).of_map conn,
    fun _ he => a.stable _ (sub he),a.high⟩
  exact ⟨F,f,forest,root,le_antisymm ((add_le_add (length_mono hd sub) le_rfl).trans_eq eq)
    ((potential_best _ _).2 (F,f) root)⟩

end
end LevelTrees.Upper
