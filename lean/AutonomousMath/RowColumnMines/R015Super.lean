import Init
namespace Super

set_option maxHeartbeats 2000000

def total (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => total f n + f (n+1)

def I (a b k : Nat) : Nat := if a ≤ k ∧ k ≤ b then 1 else 0

theorem interval (a b n : Nat) (ha : 1 ≤ a) :
    total (I a b) n = min b n + 1 - a := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih => rw [total, ih]; unfold I; split <;> omega

theorem linear (n : Nat) (f g h : Nat → Nat) (r : Nat)
    (e : ∀ k, 1 ≤ k → k ≤ n → f k + g k + h k = r) :
    total f n + total g n + total h n = n*r := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun k a b => e k a (by omega))
    have := e (n+1) (by omega) (by omega)
    rw [total, total, total, Nat.succ_mul]
    omega

abbrev Board := Nat → Nat → Nat
def legal (M : Board) := ∀ i j, M i j ≤ 1
def row (M : Board) (n i : Nat) := total (M i) n
def col (M : Board) (n j : Nat) := total (fun i => M i j) n
def Shows (M : Board) (n k : Nat) :=
  ∃ i j, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ M i j = 0 ∧ row M n i + col M n j = k

def r (p : Nat) := (p+1)/2
def tri (p i j : Nat) : Nat :=
  if i = p+2 ∨ j = p+2 ∨ (i = p+1 ∧ j = p+1) ∨
    (i = p ∧ j ≤ p) ∨ (i = j ∧ i ≤ r p) ∨
    (r p < j ∧ j ≤ p ∧ j-r p < i ∧ i+(j-r p) ≤ p)
  then 0 else 1

theorem count (p : Nat) (f : Nat → Nat) (a b c d t : Nat)
    (ha : a ≥ 1) (hc : c ≥ 1) (hend : f (p+2) = 0)
    (ht : (min b (p+1)+1-a) + (min d (p+1)+1-c) + t = p+1)
    (e : ∀ k, 1 ≤ k → k ≤ p+1 → f k + I a b k + I c d k = 1) :
    total f (p+2) = t := by
  have s := linear _ _ _ _ _ e
  rw [interval _ _ _ ha, interval _ _ _ hc, Nat.mul_one] at s
  rw [total, hend]
  omega

theorem leftRow {p i : Nat} (hp : p ≥ 3) (hi : 1 ≤ i) (hi' : i ≤ r p) :
    row (tri p) (p+2) i = p+1-i := by
  unfold row
  apply count p _ i i (r p+1) (r p+i-1)
  all_goals try unfold r at *
  all_goals first | omega | (solve | simp [tri]) | skip
  intro k hk hk'
  simp only [tri,I,r]
  grind

theorem leftCol {p i : Nat} (hp : p ≥ 3) (hi : 1 ≤ i) (hi' : i ≤ r p) :
    col (tri p) (p+2) i = p-1 := by
  unfold col
  apply count p _ i i p p
  all_goals try unfold r at *
  all_goals first | omega | (solve | simp [tri]) | skip
  intro k hk hk'
  simp only [tri,I,r]
  grind

theorem rightCol {p j : Nat} (hp : p ≥ 3) (hj : 1 ≤ j) (hj' : j ≤ p/2) :
    col (tri p) (p+2) (r p+j) = 2*j := by
  unfold col
  apply count p _ p p (j+1) (p-j)
  all_goals first | omega | (solve | simp [tri]) | skip
  intro k hk hk'
  simp only [tri,I,r]
  grind

theorem bottom (p : Nat) (hp : p ≥ 3) :
    row (tri p) (p+2) p = 1 ∧ row (tri p) (p+2) (p+1) = p ∧
    col (tri p) (p+2) (p+1) = p ∧ row (tri p) (p+2) (p+2) = 0 ∧
    col (tri p) (p+2) (p+2) = 0 := by
  unfold row col
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply count p _ 1 p 1 0
    all_goals simp [tri,I,r] <;> grind
  · apply count p _ (p+1) (p+1) 1 0
    all_goals simp [tri,I,r] <;> grind
  · apply count p _ (p+1) (p+1) 1 0
    all_goals simp [tri,I,r] <;> grind
  · apply count p _ 1 (p+1) 1 0
    all_goals simp [tri,I,r] <;> grind
  · apply count p _ 1 (p+1) 1 0
    all_goals simp [tri,I,r] <;> grind

theorem allValues (p : Nat) (hp : p ≥ 3) (k : Nat) (hk : k ≤ 2*p) :
    Shows (tri p) (p+2) k := by
  obtain ⟨one,rr,cc,zr,zc⟩ := bottom p hp
  by_cases low : k < 2
  · by_cases h : k = 0
    · exact ⟨p+2,p+2,by omega,by omega,by omega,by omega,by simp [tri],by omega⟩
    · exact ⟨p,p+2,by omega,by omega,by omega,by omega,by simp [tri],by omega⟩
  by_cases h : k ≤ p
  · have v := rightCol (p:=p) (j:=k/2) hp (by omega) (by omega)
    by_cases ev : k = 2*(k/2)
    · exact ⟨p+2,r p+k/2,by omega,by omega,by unfold r; omega,by unfold r; omega,
        by simp [tri],by omega⟩
    · exact ⟨p,r p+k/2,by omega,by omega,by unfold r; omega,by unfold r; omega,
        by simp only [tri,r]; grind,by omega⟩
  by_cases top : k = 2*p
  · exact ⟨p+1,p+1,by omega,by omega,by omega,by omega,by simp [tri],by omega⟩
  by_cases diag : 2*p-k ≤ r p
  · have a := leftRow hp (by omega) diag
    have b := leftCol hp (by omega) diag
    exact ⟨2*p-k,2*p-k,by omega,by omega,by omega,by omega,by simp [tri,diag],by omega⟩
  unfold r at diag
  have a := leftRow (p:=p) (i:=k-p+1) hp (by omega) (by unfold r; omega)
  have b := rightCol (p:=p) (j:=k-p) hp (by omega) (by omega)
  exact ⟨k-p+1,r p+(k-p),by omega,by omega,by unfold r; omega,by unfold r; omega,
    by simp only [tri,r]; grind,by omega⟩

theorem cmp (n : Nat) (f g h l : Nat → Nat)
    (e : ∀ k, 1 ≤ k → k ≤ n → f k + g k ≤ 1 + h k + l k) :
    total f n + total g n ≤ n + total h n + total l n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun k a b => e k a (by omega))
    have := e (n+1) (by omega) (by omega)
    simp only [total]
    omega


theorem plusTotal (n : Nat) (u v : Nat → Nat) :
    total (fun k => u k + v k) n = total u n + total v n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [total]; omega

theorem single (n b c : Nat) (hb : 1 ≤ b) (hb' : b ≤ n) :
    total (fun k => if k=b then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : b ≤ n
    · rw [ih h, ite_eq_right (by omega), Nat.add_zero]
    · have zero : ∀ m, m < b → total (fun k => if k=b then c else 0) m = 0 := by
        intro m
        induction m with
        | zero => simp [total]
        | succ m ih =>
          intro hm
          rw [total, ih (by omega), ite_eq_right (by omega)]
      rw [zero n (by omega), ite_eq_left (by omega), Nat.zero_add]

theorem crossBound (f g : Nat → Nat) (n a b : Nat)
    (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n) (ab : a ≠ b)
    (z : f a = 0) (h : ∀ i, f i ≤ 1) :
    total f n + 2 + g a ≤ n + total g n + f b := by
  have e := cmp n f (fun k => I a a k + I b b k + (if k=a then g a else 0))
    g (fun k => if k=b then f b else 0)
    (by intro k _ _; specialize h k; unfold I; grind)
  rw [plusTotal, plusTotal, single n a _ ha ha', single n b _ hb hb',
    interval _ _ _ ha, interval _ _ _ hb] at e
  omega

theorem small (f : Nat → Nat) (h : ∀ k, f k ≤ 1) (n : Nat) : total f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [total]; specialize h (n+1); omega

theorem width {M : Board} {n k l : Nat} (hn : 5 ≤ n) (h : legal M)
    (a : Shows M n k) (b : Shows M n l) : k ≤ l + (2*n-4) := by
  obtain ⟨i,j,hi,hi',hj,hj',z,rfl⟩ := a
  obtain ⟨u,v,hu,hu',hv,hv',_,rfl⟩ := b
  unfold row col
  by_cases eq : i = u
  · subst u
    have := small (fun t => M t j) (fun t => h t j) n
    omega
  by_cases same : j = v
  · subst v
    have := small (M i) (h i) n
    omega
  have r := crossBound (M i) (M u) n j v hj hj' hv hv' same z (h i)
  have c := crossBound (fun t => M t j) (fun t => M t v) n i u hi hi' hu hu' eq z (fun t => h t j)
  omega

theorem maximum (n : Nat) (hn : 5 ≤ n) :
    (∃ M, legal M ∧ ∀ k, k ≤ 2*n-4 → Shows M n k) ∧
    (∃ M, legal M ∧ ∃ L : List Nat, L.Nodup ∧ L.length = 2*n-3 ∧
      ∀ k ∈ L, Shows M n k) ∧
    (∀ M, legal M → ∀ L : List Nat, L.Nodup → (∀ k ∈ L, Shows M n k) →
      L.length ≤ 2*n-3) := by
  have h : legal (tri (n-2)) := by intro i j; unfold tri; split <;> omega
  have fill (k) (hk : k ≤ 2*n-4) : Shows (tri (n-2)) n k := by
    have s := allValues (n-2) (by omega) k (by omega)
    rwa [show n-2+2 = n by omega] at s
  refine ⟨⟨_,h,fill⟩, ⟨_,h,List.range (2*n-3),List.nodup_range, by simp, ?_⟩, ?_⟩
  · intro k hk
    simp at hk
    exact fill k (by omega)
  intro M hM L distinct shown
  cases e : L.min? with
  | none =>
    have : L = [] := by simpa using e
    simp [this]
  | some a =>
    obtain ⟨ha,lo⟩ := List.min?_eq_some_iff.mp e
    have sub : L ⊆ List.range' a (2*n-3) := by
      intro k hk
      have upper := width hn hM (shown k hk) (shown a ha)
      have lower := lo k hk
      exact List.mem_range'.mpr ⟨k-a,by omega,by omega⟩
    simpa using distinct.length_le_of_subset sub

#print axioms maximum
end Super
