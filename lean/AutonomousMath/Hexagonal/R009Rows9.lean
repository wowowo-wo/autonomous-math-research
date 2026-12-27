import R009Groups9
namespace Hex.Bands
open Tree
abbrev board := HP 9 32

theorem fill {x : V} (h : Fits 32 9 x) : x ∈ board := by
  unfold Fits at h
  exact List.mem_flatMap.mpr ⟨x.1.toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨x.2.toNat,List.mem_range.mpr (by omega),
      Prod.ext (by simp;omega) (by simp;omega)⟩⟩

set_option maxHeartbeats 2000000 in
theorem boardCounts : board.countP high=64 ∧ board.countP low=64 ∧
    board.countP (onRow 0)=32 ∧ board.countP (onRow 8)=32 := by decide +kernel

variable {L R C : List V} {u v : Totals} {c : Nat}
theorem flipped (h : Side R v) (f : ∀ x ∈ R, Fits 32 9 x) :
    (rev R).countP high=v.across ∧ (rev R).countP low=v.own ∧
    (rev R).countP (onRow 0)=v.away ∧ (rev R).countP (onRow 8)=v.edge := by
  rw [← h.own,← h.across,← h.edge,← h.away]
  simp only [rev,List.countP_map]
  refine ⟨?_,?_,?_,?_⟩ <;> apply List.countP_congr <;> intro x hx <;>
    have := f x hx <;> simp [Fits,rot,high,low,onRow] at this ⊢ <;> try omega
  constructor
  · intro h;have := of_decide_eq_true h;omega
  · intro h;apply decide_eq_true;omega

theorem selectSide (a : Side L u) (b : Side R v) (h : Hub C c)
    (nine : u.n+v.n+c=9) (perm : (L ++ (rev R ++ C)).Perm board) :
    Target u v c ∨ Target v u c := by
  have fit (x : V) (hx : x ∈ R) : Fits 32 9 x := by
    have g : rot x ∈ rev R := List.mem_map.mpr ⟨x,hx,rfl⟩
    have w := hp_mem (perm.mem_iff.mp (List.mem_append_right _ (List.mem_append_left _ g)))
    simpa using rotfit w
  obtain ⟨p,q,r,s⟩ := flipped b fit
  obtain ⟨f,g,i,j⟩ := boardCounts
  rw [← perm.countP_eq,List.countP_append,List.countP_append,a.own,p] at f
  rw [← perm.countP_eq,List.countP_append,List.countP_append,a.across,q] at g
  rw [← perm.countP_eq,List.countP_append,List.countP_append,a.edge,r] at i
  rw [← perm.countP_eq,List.countP_append,List.countP_append,a.away,s] at j
  have w := h.1.total
  exact turn a.bill b.bill nine (by omega) (by omega) (by omega) (by omega) (by omega) h.1.ends

def Covers (L : List V) := ∀ y : Int, 0 ≤ y → y < 32 → (y,1) ∈ L

theorem isolate (b : Side R v) (h : Middle C c) (d : v.d+c=1) (e : v.leak ≤ 1) :
    ∃ l z : Int, ∀ y : Int, (y,1) ∈ rev R ++ C → rest l z y := by
  obtain ⟨W,len,l,f⟩ := b.fringe (by omega)
  have one : ∃ z : Int, ∀ x ∈ W, 31-x.1=z := by
    cases W with
    | nil => exact ⟨0,by simp⟩
    | cons a w =>
      have : w=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len;omega)
      subst w
      exact ⟨31-a.1,fun x hx => by rw [List.mem_singleton.mp hx]⟩
  obtain ⟨z,hit⟩ := one
  have aux : ∃ m : Int, (v.d=1 → m=25-l) ∧
      ∀ y : Int, (y,1) ∈ C → m ≤ y ∧ y ≤ m+6 := by
    by_cases a : c=0
    · exact ⟨25-l,fun _ => rfl,by simp [h.empty a]⟩
    obtain ⟨m,w⟩ := h.width (by omega)
    exact ⟨m,by intro;omega,fun y hy => w _ hy rfl⟩
  obtain ⟨m,n,w⟩ := aux
  refine ⟨m,z,?_⟩
  intro y hy
  rcases List.mem_append.mp hy with r|r
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp r
    simp [rot] at eq
    rcases f x hx (by omega) with a|⟨a,p,q⟩
    · exact .inr (by have := hit x a;omega)
    · exact .inl (by have := n a;omega)
  exact .inl (w y r)
#print axioms selectSide
#print axioms isolate
end Hex.Bands
