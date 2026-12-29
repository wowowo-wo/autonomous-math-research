import ComponentCosts.Point

/-! Projective arithmetic in three block coordinates. All three copies have the
same dimension. No invertibility is required of the data being multiplied. -/

namespace ComponentCosts
open Module Submodule

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

abbrev X (K E : Type) [Field K] [AddCommGroup E] [Module K E] :=
  pt (1 : Module.End K E) 0 0
abbrev Y (K E : Type) [Field K] [AddCommGroup E] [Module K E] :=
  pt (0 : Module.End K E) 1 0
abbrev O (K E : Type) [Field K] [AddCommGroup E] [Module K E] :=
  pt (0 : Module.End K E) 0 1
abbrev wire (A : Module.End K E) := pt A 0 1
abbrev vert (A : Module.End K E) := pt 0 A 1
abbrev dir (A : Module.End K E) := pt A (-1) 0
abbrev tip (A : Module.End K E) := pt A 1 1

variable {x y z : E} {A B : Module.End K E}

@[simp] theorem mem_X : (x,y,z) ∈ X K E ↔ y = 0 ∧ z = 0 := by
  simp [X, mem_pt, eq_comm]

@[simp] theorem mem_Y : (x,y,z) ∈ Y K E ↔ x = 0 ∧ z = 0 := by
  simp [Y, mem_pt, eq_comm]

@[simp] theorem mem_O : (x,y,z) ∈ O K E ↔ x = 0 ∧ y = 0 := by
  simp [O, mem_pt, eq_comm]

@[simp] theorem mem_wire : (x,y,z) ∈ wire A ↔ x = A z ∧ y = 0 := by
  simp [wire, mem_pt, eq_comm]

@[simp] theorem mem_vert : (x,y,z) ∈ vert A ↔ x = 0 ∧ y = A z := by
  simp [vert, mem_pt, eq_comm]

@[simp] theorem mem_tip : (x,y,z) ∈ tip A ↔ x = A z ∧ y = z := by
  simp [tip, mem_pt, eq_comm]

@[simp] theorem mem_dir : (x,y,z) ∈ dir A ↔ x = -(A y) ∧ z = 0 := by
  constructor
  · rintro ⟨v, h⟩
    change (A v, -v, (0 : E)) = (x,y,z) at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    simp
  · rintro ⟨rfl, rfl⟩
    exact mem_pt.mpr ⟨-y, by simp⟩


private theorem colRank {P Q R : Module.End K E}
    (h : Function.Injective P ∨ Function.Injective Q ∨ Function.Injective R) :
    finrank K (pt P Q R) = finrank K E := by
  apply LinearMap.finrank_range_of_inj
  intro u v huv
  change (P u,Q u,R u) = (P v,Q v,R v) at huv
  simp only [Prod.mk.injEq] at huv
  rcases h with h | h | h
  · exact h huv.1
  · exact h huv.2.1
  · exact h huv.2.2

@[simp] theorem dim_X : finrank K (X K E) = finrank K E :=
  colRank (.inl fun _ _ h => h)
@[simp] theorem dim_Y : finrank K (Y K E) = finrank K E :=
  colRank (.inr (.inl fun _ _ h => h))
@[simp] theorem dim_O : finrank K (O K E) = finrank K E :=
  colRank (.inr (.inr fun _ _ h => h))
@[simp] theorem dim_wire : finrank K (wire A) = finrank K E :=
  colRank (.inr (.inr fun _ _ h => h))
@[simp] theorem dim_vert : finrank K (vert A) = finrank K E :=
  colRank (.inr (.inr fun _ _ h => h))
@[simp] theorem dim_tip : finrank K (tip A) = finrank K E :=
  colRank (.inr (.inr fun _ _ h => h))
@[simp] theorem dim_dir : finrank K (dir A) = finrank K E :=
  colRank (.inr (.inl fun _ _ h => neg_injective h))


@[simp] theorem mem_XY : (x,y,z) ∈ X K E ⊔ Y K E ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_X,mem_Y, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.2.2,ha.2,hi.2,add_zero]
  · rintro rfl
    exact mem_sup.mpr ⟨(x,0,0),by simp,(0,y,0),by simp,by simp⟩

@[simp] theorem mem_XO : (x,y,z) ∈ X K E ⊔ O K E ↔ y = 0 := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_X,mem_O, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.2.1,ha.1,hi.2,add_zero]
  · rintro rfl
    exact mem_sup.mpr ⟨(x,0,0),by simp,(0,0,z),by simp,by simp⟩

@[simp] theorem mem_YO : (x,y,z) ∈ Y K E ⊔ O K E ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_Y,mem_O, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.1,ha.1,hi.1,add_zero]
  · rintro rfl
    exact mem_sup.mpr ⟨(0,y,0),by simp,(0,0,z),by simp,by simp⟩

@[simp] theorem mem_wireY : (x,y,z) ∈ wire A ⊔ Y K E ↔ x = A z := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_wire,mem_Y, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.1,← h.2.2,ha.1,hi.1,hi.2,add_zero,add_zero]
  · rintro rfl
    exact mem_sup.mpr ⟨(A z,0,z),by simp,(0,y,0),by simp,by simp⟩

@[simp] theorem mem_vertX : (x,y,z) ∈ vert A ⊔ X K E ↔ y = A z := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_vert,mem_X, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.2.1,← h.2.2,ha.2,hi.1,hi.2,add_zero,add_zero]
  · rintro rfl
    exact mem_sup.mpr ⟨(0,A z,z),by simp,(x,0,0),by simp,by simp⟩

theorem mem_Jwire : (x,y,z) ∈ vert (1 : End K E) ⊔ wire A ↔ x = A (z - y) := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_vert,mem_wire, Prod.mk_add_mk, Prod.mk.injEq, one_apply_eq_self] at *
    rw [← h.1,← h.2.1,← h.2.2,ha.1,ha.2,hi.1,hi.2,zero_add,add_zero,add_sub_cancel_left]
  · rintro rfl
    exact mem_sup.mpr ⟨(0,y,y),by simp,(A (z-y),0,z-y),by simp,by simp⟩

theorem mem_wireD : (x,y,z) ∈ wire A ⊔ dir (1 : End K E) ↔ x = A z - y := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_wire,mem_dir, Prod.mk_add_mk, Prod.mk.injEq, one_apply_eq_self] at *
    rw [← h.1,← h.2.1,← h.2.2,ha.1,ha.2,hi.1,hi.2,zero_add,add_zero,sub_eq_add_neg]
  · rintro rfl
    exact mem_sup.mpr ⟨(A z,0,z),by simp,(-y,y,0),by simp,by simp [sub_eq_add_neg]⟩

theorem mem_tipDir : (x,y,z) ∈ tip A ⊔ dir B ↔ x = A z - B (y - z) := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_tip,mem_dir, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.1,← h.2.1,← h.2.2,ha.1,ha.2,hi.1,hi.2,add_zero,add_sub_cancel_left,sub_eq_add_neg]
  · rintro rfl
    exact mem_sup.mpr ⟨(A z,z,z),by simp,(-B (y-z),y-z,0),by simp,by simp [sub_eq_add_neg]⟩

theorem mem_vertDir : (x,y,z) ∈ vert B ⊔ dir A ↔ x = -A (y - B z) := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ha,⟨i,j,k⟩,hi,h⟩ := mem_sup.mp h
    simp only [mem_vert,mem_dir, Prod.mk_add_mk, Prod.mk.injEq] at *
    rw [← h.1,← h.2.1,← h.2.2,ha.1,ha.2,hi.1,hi.2,zero_add,add_zero,add_sub_cancel_left]
  · rintro rfl
    exact mem_sup.mpr ⟨(0,B z,z),by simp,(-A (y-B z),y-B z,0),by simp,by simp⟩

variable [FiniteDimensional K E]

theorem dimensionLine {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {d : ℕ} {P Q R : Submodule K W}
    (p : finrank K P = d) (q : finrank K Q = d) (h : Disjoint P Q) :
    finrank K ↥(P ⊔ Q ⊔ R) ≤ 2*d ↔ R ≤ P ⊔ Q := by
  have hh := finrank_sup_add_finrank_inf_eq P Q
  rw [h.eq_bot,finrank_bot,p,q] at hh
  constructor
  · intro h'
    have : P ⊔ Q = P ⊔ Q ⊔ R :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left
        (le_antisymm (Submodule.finrank_mono le_sup_left) (by omega))
    exact this ▸ (show R ≤ P ⊔ Q ⊔ R from le_sup_right)
  · intro hr
    rw [sup_eq_left.mpr hr]
    omega

def Col (P Q R : Submodule K (E × E × E)) : Prop :=
  finrank K ↥(P ⊔ Q ⊔ R) ≤ 2 * finrank K E

theorem colXY {P : Submodule K (E × E × E)} :
    Col (X K E) (Y K E) P ↔ P ≤ X K E ⊔ Y K E := by
  unfold Col
  refine dimensionLine dim_X dim_Y ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_X,mem_Y] at *
  simp [ha,hb]

theorem colXO {P : Submodule K (E × E × E)} :
    Col (X K E) (O K E) P ↔ P ≤ X K E ⊔ O K E := by
  unfold Col
  refine dimensionLine dim_X dim_O ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_X,mem_O] at *
  simp [ha,hb]

theorem colYO {P : Submodule K (E × E × E)} :
    Col (Y K E) (O K E) P ↔ P ≤ Y K E ⊔ O K E := by
  unfold Col
  refine dimensionLine dim_Y dim_O ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_Y,mem_O] at *
  simp [ha,hb]

theorem colWireY {P : Submodule K (E × E × E)} :
    Col (wire A) (Y K E) P ↔ P ≤ wire A ⊔ Y K E := by
  unfold Col
  refine dimensionLine dim_wire dim_Y ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_wire,mem_Y] at *
  simp [ha.2,hb]

theorem colVertX {P : Submodule K (E × E × E)} :
    Col (vert A) (X K E) P ↔ P ≤ vert A ⊔ X K E := by
  unfold Col
  refine dimensionLine dim_vert dim_X ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_vert,mem_X] at *
  simp [ha.1,hb]

theorem colJwire {P : Submodule K (E × E × E)} :
    Col (vert (1 : End K E)) (wire A) P ↔ P ≤ vert (1 : End K E) ⊔ wire A := by
  unfold Col
  refine dimensionLine dim_vert dim_wire ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_vert,mem_wire,one_apply_eq_self] at *
  simp [ha.1,hb.2,← ha.2]

theorem colWireDir {P : Submodule K (E × E × E)} :
    Col (wire A) (dir B) P ↔ P ≤ wire A ⊔ dir B := by
  unfold Col
  refine dimensionLine dim_wire dim_dir ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_wire,mem_dir] at *
  simp [ha,hb.2]

theorem colTipDir {P : Submodule K (E × E × E)} :
    Col (tip A) (dir B) P ↔ P ≤ tip A ⊔ dir B := by
  unfold Col
  refine dimensionLine dim_tip dim_dir ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_tip,mem_dir] at *
  simp [ha,hb.2]

theorem colVertDir {P : Submodule K (E × E × E)} :
    Col (vert A) (dir B) P ↔ P ≤ vert A ⊔ dir B := by
  unfold Col
  refine dimensionLine dim_vert dim_dir ?_
  rw [Submodule.disjoint_def]
  rintro ⟨x,y,z⟩ ha hb
  simp only [mem_vert,mem_dir] at *
  simp [ha,hb.2]


theorem getWire {P : Submodule K (E × E × E)}
    (h : finrank K P = finrank K E) (hx : Disjoint P (X K E ⊔ Y K E))
    (hc : Col (X K E) (O K E) P) : ∃ A : End K E, P = wire A := by
  let f := (LinearMap.snd K E E).comp (LinearMap.snd K E (E × E)) |>.comp P.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨x,y,z⟩, hp⟩ hz
    exact Subtype.ext (Submodule.disjoint_def.mp hx _ hp (mem_XY.mpr hz))
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hf,h]
  let g := LinearEquiv.ofBijective f ⟨hf,hs⟩
  let A := (LinearMap.fst K E (E × E)).comp (P.subtype.comp g.symm.toLinearMap)
  refine ⟨A, Submodule.eq_of_le_of_finrank_eq ?_ (h.trans dim_wire.symm)⟩
  rintro ⟨x,y,z⟩ hp
  refine mem_wire.mpr ⟨?_, mem_XO.mp (colXO.mp hc hp)⟩
  change x = ((g.symm (g ⟨(x,y,z),hp⟩)).val).1
  rw [g.symm_apply_apply]

theorem getDir {P : Submodule K (E × E × E)} (h : finrank K P = finrank K E) :
    Col (X K E) (Y K E) P ∧ Col (vert (1 : End K E)) (wire A) P ↔ P = dir A := by
  rw [colXY,colJwire]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (h.trans dim_dir.symm)
    rintro ⟨x,y,z⟩ hp
    have hz := mem_XY.mp (h₁ hp)
    exact mem_dir.mpr ⟨by simpa [hz] using mem_Jwire.mp (h₂ hp),hz⟩
  · rintro rfl
    constructor
    · rintro ⟨x,y,z⟩ hp
      exact mem_XY.mpr (mem_dir.mp hp).2
    · rintro ⟨x,y,z⟩ hp
      obtain ⟨rfl,rfl⟩ := mem_dir.mp hp
      simp [mem_Jwire]

theorem getTip {P : Submodule K (E × E × E)} (h : finrank K P = finrank K E) :
    Col (wire A) (Y K E) P ∧ Col (vert (1 : End K E)) (X K E) P ↔ P = tip A := by
  rw [colWireY,colVertX]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (h.trans dim_tip.symm)
    rintro ⟨x,y,z⟩ hp
    exact mem_tip.mpr ⟨mem_wireY.mp (h₁ hp),mem_vertX.mp (h₂ hp)⟩
  · rintro rfl
    constructor
    · rintro ⟨x,y,z⟩ hp
      exact mem_wireY.mpr (mem_tip.mp hp).1
    · rintro ⟨x,y,z⟩ hp
      exact mem_vertX.mpr (mem_tip.mp hp).2

theorem getVert {P : Submodule K (E × E × E)} (h : finrank K P = finrank K E) :
    Col (Y K E) (O K E) P ∧ Col (wire A) (dir (1 : End K E)) P ↔ P = vert A := by
  rw [colYO,colWireDir]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (h.trans dim_vert.symm)
    rintro ⟨x,y,z⟩ hp
    have hx := mem_YO.mp (h₁ hp)
    have hy := mem_wireD.mp (h₂ hp)
    rw [hx, eq_comm,sub_eq_zero] at hy
    exact mem_vert.mpr ⟨hx,hy.symm⟩
  · rintro rfl
    constructor
    · rintro ⟨x,y,z⟩ hp
      exact mem_YO.mpr (mem_vert.mp hp).1
    · rintro ⟨x,y,z⟩ hp
      obtain ⟨rfl,rfl⟩ := mem_vert.mp hp
      simp [mem_wireD]

theorem getAdd {C : End K E} : Col (tip A) (dir B) (wire C) ↔ C = A + B := by
  rw [colTipDir]
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    have r := mem_tipDir.mp (h (show (C z,0,z) ∈ wire C by simp))
    simpa using r
  · rintro rfl ⟨x,y,z⟩ hp
    obtain ⟨rfl,rfl⟩ := mem_wire.mp hp
    simp [mem_tipDir]

theorem getMul {C : End K E} : Col (vert B) (dir A) (wire C) ↔ C = A * B := by
  rw [colVertDir]
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    have r := mem_vertDir.mp (h (show (C z,0,z) ∈ wire C by simp))
    simpa using r
  · rintro rfl ⟨x,y,z⟩ hp
    obtain ⟨rfl,rfl⟩ := mem_wire.mp hp
    simp [mem_vertDir]

theorem getEq : Col (wire A) (Y K E) (wire B) ↔ B = A := by
  rw [colWireY]
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    exact mem_wireY.mp (h (show (B z,0,z) ∈ wire B by simp))
  · rintro rfl
    exact le_sup_left

theorem errorEq : finrank K ↥(wire A ⊔ Y K E ⊔ wire B) ≤
    2 * finrank K E + finrank K (LinearMap.range (A - B)) := by
  let f := LinearMap.inl K E (E × E)
  let D := (LinearMap.range (A - B)).map f
  have le : wire A ⊔ Y K E ⊔ wire B ≤ wire A ⊔ Y K E ⊔ D := by
    apply sup_le le_sup_left
    rintro ⟨x,y,z⟩ h
    obtain ⟨rfl,rfl⟩ := mem_wire.mp h
    refine mem_sup.mpr ⟨(A z,0,z),by simp,(B z - A z,0,0),?_,by simp⟩
    exact Submodule.mem_map.mpr ⟨(A-B) (-z),⟨-z,rfl⟩,by simp [f,sub_eq_add_neg,add_comm]; rfl⟩
  have a := Submodule.finrank_add_le_finrank_add_finrank (wire A) (Y K E)
  rw [dim_wire,dim_Y] at a
  have b := Submodule.finrank_add_le_finrank_add_finrank (wire A ⊔ Y K E) D
  have hd : finrank K D = finrank K (LinearMap.range (A-B)) :=
    (Submodule.equivMapOfInjective f (by intro u v h; exact congrArg Prod.fst h) _).finrank_eq.symm
  have := Submodule.finrank_mono le
  omega

end ComponentCosts
