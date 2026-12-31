import RootedBallCounts.UpperPieces

/-! The chart with its marked vertex recovers a connected piece after
deletion of visible crossing edges. The two records per directed cut edge
suffice even for a disconnected graph. -/
namespace RootedBallCounts.Pieces
open Finset Encoding
noncomputable section
open scoped Classical

variable {V D I X : Type*} [Fintype V] {E : V → V → Prop} {K : D → V → V → Prop}

namespace View
variable (v : View E K I)

theorem walks (i : I) (x y : V) (hx : v.part x = i)
    (h : Relation.ReflTransGen (Inside E v.part) x y) :
    v.part y = i ∧ Relation.ReflTransGen (v.code.step K i) (v.number i x) (v.number i y) := by
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | @tail z y _ step ih =>
    have edge := (v.step_iff z y).mpr step
    rw [ih.1] at edge
    exact ⟨step.2.symm.trans ih.1, ih.2.tail edge⟩

theorem stay (i : I) (x z : V) (hx : v.part x = i)
    (h : Relation.ReflTransGen (v.code.step K i) (v.number i x) z) :
    ∃ y, v.part y = i ∧ v.number i y = z := by
  induction h with
  | refl => exact ⟨x,hx,rfl⟩
  | @tail u z _ step ih =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := (v.number i).surjective z
    have eq := v.step_iff a b
    rw [ha] at eq
    exact ⟨b, (eq.mp step).2.symm.trans ha, rfl⟩

theorem keep_key (x : V) : v.code.kept K (v.key x) := by
  have ex : ∃ t, v.part t = v.part x := ⟨x,rfl⟩
  have lab : v.code.header (v.part x) =
      some (v.name (v.part x), v.number (v.part x) ex.choose) := dite_eq_left ex
  exact ⟨_,_,lab,(v.walks _ _ _ ex.choose_spec (v.connected _ x ex.choose_spec)).2⟩

theorem key_of_kept (u : I × V) (h : v.code.kept K u) : ∃ x, v.key x = u := by
  obtain ⟨i,z⟩ := u
  obtain ⟨d,t,lab,walk⟩ := h
  change v.label i = some (d,t) at lab
  unfold label at lab
  split at lab
  · next ex =>
    have ht : v.number i ex.choose = t := congrArg Prod.snd (Option.some.inj lab)
    subst t
    obtain ⟨x,hx,hz⟩ := v.stay _ _ _ ex.choose_spec walk
    exact ⟨x,by simp [key,hx,hz]⟩
  · contradiction

theorem recover (m : Message I D V) (eq : v.code = m) :
    ∃ f : V ≃ {u // m.kept K u}, ∀ x y, m.edge K (f x).val (f y).val ↔ E x y := by
  subst m
  let f : V → {u // v.code.kept K u} := fun x => ⟨v.key x, v.keep_key x⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => v.injective (congrArg Subtype.val h), ?_⟩
    intro u
    obtain ⟨x,hx⟩ := v.key_of_kept u.val u.property
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective _ bij,v.edge_iff⟩

end View

abbrev Payload (I D V : Type*) (k : ℕ) :=
  (I → Option (D × V)) × (Fin k → Option (I × V × V)) ×
    (Fin k → Option ((I × V) × (I × V)))

variable {k : ℕ}

def carries (w : Payload I D V k) (m : Message I D V) : Prop :=
  m.header = w.1 ∧ (∀ x, reports some w.2.1 x ↔ x ∈ m.deleted) ∧
    (∀ x, reports some w.2.2 x ↔ x ∈ m.joined)

theorem View.store (v : View E K I) (hk : v.crossing.card ≤ k) :
    ∃ w : Payload I D V k, carries w v.code := by
  obtain ⟨a,ha⟩ := pack some v.code.deleted (card_image_le.trans hk) (fun x _ => ⟨x,rfl⟩)
  obtain ⟨b,hb⟩ := pack some v.code.joined (card_image_le.trans hk) (fun x _ => ⟨x,rfl⟩)
  exact ⟨(v.label,a,b),rfl,ha,hb⟩

omit [Fintype V] in
theorem unique {w : Payload I D V k} {m m' : Message I D V}
    (a : carries w m) (b : carries w m') : m = m' := by
  have h := a.1.trans b.1.symm
  have d : m.deleted = m'.deleted := Finset.ext fun x => (a.2.1 x).symm.trans (b.2.1 x)
  have j : m.joined = m'.joined := Finset.ext fun x => (a.2.2 x).symm.trans (b.2.2 x)
  cases m
  cases m'
  congr 1

/-- A family with at most k directed crossing edges per graph, and at most
card I pieces, is described by a finite alphabet. No graph connectivity or
degree bound is needed. -/
theorem count [Fintype D] [Fintype I] [Fintype X]
    (A : X → V → V → Prop)
    (distinct : ∀ i j, (∃ f : V ≃ V, ∀ x y, A i x y ↔ A j (f x) (f y)) → i = j)
    (v : ∀ i, View (A i) K I) (cuts : ∀ i, (v i).crossing.card ≤ k) :
    Fintype.card X ≤ (Fintype.card D * Fintype.card V + 1)^Fintype.card I *
      ((Fintype.card I * (Fintype.card V * Fintype.card V) + 1)^k *
        (Fintype.card I * Fintype.card V * (Fintype.card I * Fintype.card V) + 1)^k) := by
  choose w hw using fun i => (v i).store (cuts i)
  have inj : Function.Injective w := by
    intro i j eq
    have hi := hw i
    rw [eq] at hi
    have same := unique hi (hw j)
    obtain ⟨a,ha⟩ := (v i).recover _ same
    obtain ⟨b,hb⟩ := (v j).recover _ rfl
    apply distinct
    refine ⟨a.trans b.symm, fun x y => ?_⟩
    rw [← ha, ← hb]
    simp
  simpa only [Payload,Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective w inj

end
end RootedBallCounts.Pieces
