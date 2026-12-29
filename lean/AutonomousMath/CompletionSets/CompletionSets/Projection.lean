import CompletionSets.Transfer

/-! # Greatest approximants and the stability of their choice -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

variable {L U d e : Table X} {r s : ℝ}

def room (L U d : Table X) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x y, L x y ≤ d x y + r ∧ d x y ≤ U x y + r

def project (U d : Table X) (r : ℝ) := via U (added d fun _ => r/2)

theorem room.pass (hr : room L U d r) : Pass L U d (fun _ => r/2) where
  nn _ := by linarith only [hr.1]
  lo x y := by simpa [added,add_assoc] using (hr.2 x y).1
  hi x y := by simpa [added,add_assoc] using (hr.2 x y).2

theorem room.of_fit {p : Table X} (hr : 0 ≤ r) (fit : Fits L U p)
    (h : Within (fun _ _ => r) d p) : room L U d r :=
  ⟨hr,fun x y => ⟨(fit.2 x y).1.trans (h x y).2,
    (h x y).1.trans (add_le_add_left (fit.2 x y).2 _)⟩⟩

theorem projection (B : Sharp L U) (m : Strict d) (h : room L U d r) :
    Fits L U (project U d r) ∧ Within (fun _ _ => r) d (project U d r) ∧
    ∀ q, Fits L U q → Within (fun _ _ => r) d q → ∀ x y, q x y ≤ project U d r x y := by
  have cl : Within (fun _ _ => r) d (project U d r) := by
    simpa only [project,add_halves] using h.pass.close B m.toPseudo
  refine ⟨⟨?_,h.pass.inside B m.toPseudo⟩,cl,?_⟩
  · rcases h.1.eq_or_lt with z|pos
    · refine ⟨(h.pass.charge B m.toPseudo).pseudo,fun {x y} ne => ?_⟩
      exact (m.pos ne).trans_le (by simpa [← z] using (cl x y).1)
    exact h.pass.separated B m.toPseudo pos fun _ _ _ => (add_halves r).ge
  intro q fit close
  apply Pass.greatest fit.1.toPseudo fit.2
  simpa only [add_halves] using close

theorem room_iff (B : Sharp L U) (m : Strict d) (hr : 0 ≤ r) :
    room L U d r ↔ ∃ p, Fits L U p ∧ Within (fun _ _ => r) d p :=
  ⟨fun h => ⟨_,(projection B m h).1,(projection B m h).2.1⟩,
    fun ⟨_,fit,h⟩ => room.of_fit hr fit h⟩

theorem project_le (B : Sharp L U) (m : Strict d) (h : room L U d r)
    {a : ℝ} (ha : 0 ≤ a) (err : ∀ x y, d x y + r ≤ e x y + s + a) (x y : X) :
    project U d r x y ≤ project U e s x y + a := by
  apply sub_le_iff_le_add.mp
  have g := h.pass.charge B m.toPseudo
  unfold project
  apply le_via ((sub_le_self _ ha).trans (g.direct _ _))
  intro u v
  have c := g.step x u v y
  unfold paid added at *
  linarith only [c,err u v]

theorem project_stability (B : Sharp L U) (m : Strict d) (m' : Strict e)
    (h : room L U d r) (h' : room L U e s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cost : Within (fun _ _ => a) d e) (rs : r ≤ s + b) (sr : s ≤ r + b) :
    Within (fun _ _ => a+b) (project U d r) (project U e s) := by
  intro x y
  constructor
  · exact project_le B m h (add_nonneg ha hb)
      (fun u v => by linarith only [rs,(cost u v).1]) x y
  exact project_le B m' h' (add_nonneg ha hb)
    (fun u v => by linarith only [sr,(cost u v).2]) x y

def Nearest (L U d : Table X) (r : ℝ) :=
  room L U d r ∧ ∀ t, room L U d t → r ≤ t

theorem Nearest.exists_of_room (h : room L U d r) : ∃ t, Nearest L U d t := by
  let S := {s : ℝ | room L U d s}
  have low : BddBelow S := ⟨0,fun _ hs => hs.1⟩
  have ne : S.Nonempty := ⟨_,h⟩
  refine ⟨sInf S,⟨le_csInf ne (fun _ hs => hs.1),?_⟩,fun _ hs => csInf_le low hs⟩
  intro x y
  exact ⟨sub_le_iff_le_add'.mp (le_csInf ne fun _ hs => sub_le_iff_le_add'.mpr (hs.2 x y).1),
    sub_le_iff_le_add'.mp (le_csInf ne fun _ hs => sub_le_iff_le_add'.mpr (hs.2 x y).2)⟩

theorem Nearest.radius_le (h : Nearest L U d r) (h' : Nearest L U e s) {a : ℝ}
    (ha : 0 ≤ a) (cost : Within (fun _ _ => a) d e) : r ≤ s+a := by
  refine h.2 _ ⟨add_nonneg h'.1.1 ha,fun x y => ?_⟩
  constructor
  · linarith only [(cost x y).2,(h'.1.2 x y).1]
  linarith only [(cost x y).1,(h'.1.2 x y).2]

theorem nearest_stability (B : Sharp L U) (m : Strict d) (m' : Strict e)
    (h : Nearest L U d r) (h' : Nearest L U e s) {a : ℝ} (ha : 0 ≤ a)
    (cost : Within (fun _ _ => a) d e) :
    Within (fun _ _ => 2*a) (project U d r) (project U e s) := by
  rw [two_mul]
  exact project_stability B m m' h.1 h'.1 ha ha cost
    (h.radius_le h' ha cost) (h'.radius_le h ha cost.rev)

end
end CompletionSets
