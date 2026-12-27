import Reduced
namespace Cooling65.Packing

variable {s : Instance} {J : Plan}

-- An increasing sequence of regular split jobs. No assumptions on the
-- places of the other jobs are built into the sequence.
structure Cuts (s : Instance) (J : Plan) where
  r : Nat
  b : Nat → Nat
  atCut : ∀ z, z<r → b z∈s.ids ∧ Regular s (b z) ∧ Split (J (b z))
  chain : ∀ i j, i<j → j<r → b i≠b j ∧ Before (J (b i)) (J (b j))

variable (C : Cuts s J)

def behind (a z : Nat) := After (J (C.b z)) (J a)

theorem down {a i j : Nat} (ij : i<j) (jr : j<C.r) (past : behind C a j) :
    behind C a i := by
  have ord := (C.chain i j ij jr).2
  have := (C.atCut i (by omega)).2.2
  unfold behind After at *
  unfold Before Split Seg.stop at *
  omega

noncomputable def groupAt (a : Nat) : Nat → Nat := by
  classical
  exact fun n => ((List.range n).filter (fun z => decide (behind C a z))).length

theorem cutIndex (a n : Nat) (nr : n≤C.r) :
    groupAt C a n ≤ n ∧ ∀ j, j<n → (j < groupAt C a n ↔ behind C a j) := by
  classical
  induction n with
  | zero => simp [groupAt]
  | succ n ih =>
    obtain ⟨bd,earlier⟩ := ih (by omega)
    have eq : groupAt C a (n+1) = groupAt C a n + if behind C a n then 1 else 0 := by
      unfold groupAt
      rw [List.range_succ,List.filter_append,List.length_append]
      by_cases h : behind C a n <;> simp [h]
    by_cases last : behind C a n
    · rw [ite_eq_left last] at eq
      have all : groupAt C a n = n := by
        by_cases e : groupAt C a n<n
        · have := (earlier _ e).mpr (down C e nr last)
          omega
        omega
      refine ⟨by omega,?_⟩
      intro j jn
      constructor
      · intro _
        by_cases jn' : j<n
        · exact down C jn' nr last
        rw [show j=n by omega]; exact last
      intro _;omega
    rw [ite_eq_right last] at eq
    refine ⟨by omega,?_⟩
    intro j jn
    by_cases e : j=n
    · subst j
      exact iff_of_false (by omega) last
    rw [eq,Nat.add_zero]
    exact earlier j (by omega)

theorem prevCut (best : Best s J) {a z : Nat} (u : Used s J a)
    (lt : groupAt C a C.r < z) (zr : z<C.r) :
    a≠C.b z ∧ Before (J a) (J (C.b z)) := by
  have index := (cutIndex C a C.r (Nat.le_refl _)).2
  have ne : a≠C.b z := by
    intro eq
    have prev := (C.chain (groupAt C a C.r) z lt zr).2
    have l := (C.atCut (groupAt C a C.r) (by omega)).2.2
    have h : behind C a (groupAt C a C.r) := by
      unfold behind After
      have zz : J a=J (C.b z) := congrArg J eq
      rw [zz]
      unfold Split Before at *
      omega
    have := (index _ (by omega)).mpr h
    omega
  refine ⟨ne,?_⟩
  obtain ⟨hz,rz,sz⟩ := C.atCut z zr
  obtain ⟨ha,ra,used⟩ := u
  have notAfter : ¬After (J (C.b z)) (J a) := fun e => by
    have := (index z zr).mpr e;omega
  have dis := best.1.apart a ha (C.b z) hz ne
  by_cases sa : Split (J a)
  · rcases ordered best ha hz ne ra rz sa sz with h|h
    · exact h
    unfold Split Before After at *
    omega
  unfold Split Independent Apart Before After at *
  omega

noncomputable def grading (best : Best s J) : Grouping s J where
  g := fun i => groupAt C i C.r
  boundary := C.b
  cut := by
    intro i j _ _ _ z _ zj
    have := (cutIndex C j C.r (Nat.le_refl _)).1
    exact C.atCut z (by omega)
  prev := by
    intro i j u _ ij
    have := (cutIndex C j C.r (Nat.le_refl _)).1
    exact prevCut C best u (Nat.lt_succ_self _) (by omega)
  next := by
    intro i j _ _ ij
    obtain ⟨bd,idx⟩ := cutIndex C j C.r (Nat.le_refl _)
    exact (idx (groupAt C i C.r+3) (by omega)).mp (by omega)
  chain := by
    intro i j _ _ z _ zj
    have := (cutIndex C j C.r (Nat.le_refl _)).1
    exact C.chain _ _ (Nat.lt_succ_self _) (by omega)

#print axioms grading
end Cooling65.Packing

