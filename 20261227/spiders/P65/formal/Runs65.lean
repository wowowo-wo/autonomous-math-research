import Holes
namespace Cooling65.Packing

variable (T : Track)

theorem rankDelta {i j : Nat} (ij : i≤j) (hj : j<T.n) :
    T.rank i + (j-i) ≤ T.rank j := by
  induction j with
  | zero => have e : i=0 := by omega
            simp [e]
  | succ j ih =>
    by_cases e : i=j+1
    · simp [e]
    have := T.strict j (j+1) (by omega) hj
    have := ih (by omega) (by omega)
    omega

theorem continuousRanks {i j : Nat} (p : Block T i j) (k : Nat) (lo : i≤k) (hi : k<j) :
    T.rank k = T.rank i+(k-i) := by
  unfold Block at p
  have := rankDelta T lo (by omega)
  have := rankDelta T (show k≤j-1 by omega) (by omega)
  omega

theorem findRun {i x w : Nat} (hi : i<T.n) (eq : T.rank i=x+1)
    (cover : ∀ d, d<w → ∃ j, j<T.n ∧ T.rank j=x+d+1) :
    ∀ d, d<w → i+d<T.n ∧ T.rank (i+d)=x+d+1 := by
  intro d
  induction d with
  | zero => intro;simpa using And.intro hi eq
  | succ d ih =>
    intro hd
    obtain ⟨bd,prev⟩ := ih (by omega)
    obtain ⟨j,bj,next⟩ := cover _ hd
    have lt : i+d<j := by
      by_cases t : j≤i+d
      · have := rankDelta T t bd; omega
      omega
    have := rankDelta T (Nat.le_of_lt lt) bj
    have e : i+d.succ=j := by omega
    rw [e]; exact ⟨bj,next⟩

theorem Holes.block_iff (H : Holes) (s : Seg) (pos : 0<s.w) :
    (∃ i j, Block H.track i j ∧ seg H.track i j=s) ↔
    s.stop≤H.n ∧ Apart s H.a ∧ Apart s H.b := by
  have covers : (∀ d, d<s.w → H.free (s.x+d)) ↔
      s.stop≤H.n ∧ Apart s H.a ∧ Apart s H.b := by
    unfold free Apart Seg.stop
    constructor
    · intro h
      have := h (s.w-1) (by omega)
      by_cases u : H.a.x-s.x<s.w
      · have := h _ u
        by_cases v : H.b.x-s.x<s.w
        · have := h _ v; omega
        omega
      by_cases v : H.b.x-s.x<s.w
      · have := h _ v; omega
      omega
    intro h d hd
    omega
  rw [←covers]
  constructor
  · rintro ⟨i,j,p,rfl⟩ d hd
    change d<j-i at hd
    have l := p.1
    have u := p.2.1
    have := H.track.positive i (by omega)
    have t := continuousRanks H.track p (i+d) (by omega) (by omega)
    apply (H.exactRanks _).mp
    exact ⟨i+d,by omega,by unfold seg; simp only; omega⟩
  intro h
  have cover (d : Nat) (hd : d<s.w) := (H.exactRanks _).mpr (h d hd)
  obtain ⟨i,hi,eq⟩ := cover 0 pos
  simp only [Nat.add_zero] at eq
  obtain ⟨b,m⟩ := findRun H.track hi eq cover (s.w-1) (by omega)
  refine ⟨i,i+s.w,⟨by omega,by omega,?_⟩,?_⟩
  · rw [show i+s.w-1=i+(s.w-1) by omega,m];omega
  cases s
  simp [seg,eq]

#print axioms Holes.block_iff
end Cooling65.Packing
