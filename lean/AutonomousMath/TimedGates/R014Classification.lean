import R014Witnesses
import R014Vertical

/- The Boolean witnesses are proved by kernel reduction in Witnesses. The following statements use
   ordinary heights on the entire integer lattice, not a ledger. -/
namespace Cross

abbrev Field := P → Nat

def burn (D : Bag) (h : Field) (p : P) := if D.length ≤ h p then 1 else 0

def incoming (D : Bag) (f : P → Nat) (p : P) :=
  (D.map fun d => f (p.1-d.1, p.2-d.2)).sum

def step (D : Bag) (h : Field) : Field := fun p =>
  h p - D.length * burn D h p + incoming D (burn D h) p

def run (D : Bag) (h : Field) : Nat → Field
  | 0 => h
  | t+1 => step D (run D h t)

def plus (h : Field) (a : P) : Field := fun p => h p + if a = p then 1 else 0

def heights (D : Bag) (u : Ledger) : Field := fun p =>
  u.grains.count p - D.length * u.used.count p

theorem noDup (l : Bag) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a::xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, noDup _⟩
termination_by l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem activeHeight (D : Bag) (hd : 0 < D.length) (u : Ledger) (p : P) :
    p ∈ active D u ↔ D.length ≤ heights D u p := by
  rw [active_iff D hd]
  unfold heights
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem counts (D : Bag) (hd : 0 < D.length) (u : Ledger) (p : P) :
    (active D u).count p = burn D (heights D u) p := by
  have nd : (active D u).Nodup := (noDup _).filter _
  rw [List.nodup_iff_count_eq_ite.mp nd]
  unfold burn
  simp only [activeHeight D hd]

theorem add_delta (D : Bag) (a p : P) :
    (D.map fun d => (a.1+d.1, a.2+d.2)).count p =
      incoming D (fun q => if a = q then 1 else 0) p := by
  induction D with
  | nil => simp [incoming]
  | cons d D ih =>
    unfold incoming at *
    simp only [List.map_cons, List.count_cons, List.sum_cons, ih, beq_iff_eq]
    have h : ((a.1+d.1,a.2+d.2) = p) ↔ a = (p.1-d.1,p.2-d.2) := by
      simp only [Prod.ext_iff]; omega
    simp only [h, Nat.add_comm]

theorem add_in (D : Bag) (f g : Field) (p : P) :
    incoming D (fun q => f q + g q) p = incoming D f p + incoming D g p := by
  induction D with
  | nil => simp [incoming]
  | cons d D ih =>
    unfold incoming at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem deliver (D f : Bag) (p : P) :
    (f.flatMap fun a => D.map fun d => (a.1+d.1, a.2+d.2)).count p =
      incoming D (fun q => f.count q) p := by
  induction f with
  | nil =>
    have h : incoming D (fun _ => 0) p = 0 := by
      induction D with
      | nil => rfl
      | cons d D ih =>
        unfold incoming at *
        simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
    simp only [List.flatMap_nil,List.count_nil,h]
  | cons a f ih =>
    rw [List.flatMap_cons, List.count_append, ih, add_delta, ← add_in]
    congr 1
    funext q
    simp [List.count_cons, Nat.add_comm]

def valid (D : Bag) (u : Ledger) := ∀ p, D.length * u.used.count p ≤ u.grains.count p

theorem advance_eq (D : Bag) (hd : 0 < D.length) (u : Ledger) (ok : valid D u) :
    valid D (advance D u (active D u)) ∧
    heights D (advance D u (active D u)) = step D (heights D u) := by
  have le (p : P) : D.length * burn D (heights D u) p + D.length * u.used.count p ≤ u.grains.count p := by
    have := ok p
    unfold burn heights
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
  constructor
  · intro p
    simp only [advance, List.count_append, counts D hd, Nat.mul_add]
    exact Nat.le_trans (le p) (Nat.le_add_right _ _)
  · funext p
    have := le p
    simp only [step, heights, advance, List.count_append, deliver, counts D hd,
      Nat.mul_add] at *
    have eta : incoming D (fun q => burn D (heights D u) q) p = incoming D (burn D (heights D u)) p := rfl
    omega


def safe (g : Gate) (v : Bool) (p : P) :=
  inside g p && (if v then 0 < p.1 && p.1 < g.xmax else 0 < p.2 && p.2 < g.ymax)

theorem shifted (D : Bag) (h : Field) (t : Nat) :
    run D h (t+1) = run D (step D h) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step D) ih

theorem soundLoop (g : Gate) (v : Bool) (b : P) (D : Bag) (hd : 0 < D.length)
    (u : Ledger) (ok : valid D u) (T : Nat)
    (cert : goodRun.loop g v b D u T = true) :
    (D.length ≤ run D (heights D u) T b) ∧
    (∀ t, t < T → run D (heights D u) t b < D.length) ∧
    (∀ t, t ≤ T → ∀ p, D.length ≤ run D (heights D u) t p → safe g v p = true) := by
  induction T generalizing u with
  | zero =>
    change ((active D u).all (safe g v) && (active D u).contains b) = true at cert
    rw [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at cert
    refine ⟨(activeHeight D hd u b).mp cert.2, by intro t ht; omega, ?_⟩
    intro t ht p hp
    have : t = 0 := by omega
    subst t
    exact cert.1 p ((activeHeight D hd u p).mpr hp)
  | succ T ih =>
    let f := active D u
    change (f.all (safe g v) && (!(f.contains b) &&
      goodRun.loop g v b D (advance D u f) T)) = true at cert
    rw [Bool.and_eq_true, List.all_eq_true, Bool.and_eq_true] at cert
    obtain ⟨ok', step'⟩ := advance_eq D hd u ok
    have recert := ih _ ok' cert.2.2
    rw [step'] at recert
    rw [shifted]
    refine ⟨recert.1, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        apply Nat.lt_of_not_ge
        intro hb
        have hm : f.contains b = true := List.contains_iff_mem.mpr ((activeHeight D hd u b).mpr hb)
        have bad := cert.2.1
        rw [hm] at bad
        contradiction
      | succ t =>
        rw [shifted]
        exact recert.2.1 t (by omega)
    intro t ht p hp
    cases t with
    | zero => exact cert.1 p ((activeHeight D hd u p).mpr hp)
    | succ t =>
      rw [shifted] at hp
      exact recert.2.2 t (by omega) p hp

def box (X Y : Int) (p : P) := 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y
def boundary (X Y : Int) (v : Bool) (p : P) : Prop :=
  box X Y p ∧ if v then p.1 = 0 ∨ p.1 = X else p.2 = 0 ∨ p.2 = Y

def trial (first : Bool) (D : Bag) (h : Field) (X Y : Int) (T : Nat) (v : Bool) (a b : P) : Prop :=
  D.length ≤ run D (plus h a) T b ∧
  (first = true → ∀ t, t < T → run D (plus h a) t b < D.length) ∧
  ∀ t, t ≤ T → ∀ p, boundary X Y v p → run D (plus h a) t p < D.length

def crossing (code : Nat) (first : Bool) : Prop :=
  ∃ (h : Field) (X Y : Int) (T : Nat) (a b l r : P),
    0 < T ∧ (∀ p, h p < (dirs code).length) ∧ (∀ p, ¬box X Y p → h p = 0) ∧
    ((a.2 = 0 ∧ b.2 = Y) ∨ (a.2 = Y ∧ b.2 = 0)) ∧
    0 < a.1 ∧ a.1 < X ∧ 0 < b.1 ∧ b.1 < X ∧
    ((l.1 = 0 ∧ r.1 = X) ∨ (l.1 = X ∧ r.1 = 0)) ∧
    0 < l.2 ∧ l.2 < Y ∧ 0 < r.2 ∧ r.2 < Y ∧
    trial first (dirs code) h X Y T true a b ∧ trial first (dirs code) h X Y T false l r

theorem soundTrial (first : Bool) (g : Gate) (hd : 0 < (dirs g.code).length) (v : Bool)
    (a b : P) (cert : goodRun g v a b = true) :
    trial first (dirs g.code) (fun p => g.base.count p) g.xmax g.ymax g.T v a b := by
  have h := soundLoop g v b _ hd ⟨a :: g.base, []⟩ (by simp [valid]) g.T cert
  have he : heights (dirs g.code) ⟨a :: g.base, []⟩ =
      plus (fun p => g.base.count p) a := by
    funext p
    simp [heights, plus, List.count_cons]
  rw [he] at h
  refine ⟨h.1, fun _ => h.2.1, ?_⟩
  intro t ht p hp
  apply Nat.lt_of_not_ge
  intro he'
  have := h.2.2 t ht p he'
  cases v <;> simp [safe, boundary] at this hp <;> omega

theorem sound (first : Bool) (g : Gate) (h : good g = true) : crossing g.code first := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_cons, List.all_nil, and_true, List.all_eq_true] at h
  obtain ⟨h, hw⟩ := h
  obtain ⟨h, hn⟩ := h
  obtain ⟨h, base⟩ := h
  obtain ⟨h, ⟨l1,l2⟩,r1,r2⟩ := h
  obtain ⟨h, ⟨a1,a2⟩,b1,b2⟩ := h
  obtain ⟨⟨⟨⟨hd,ht⟩,ha⟩,hb⟩,hor⟩ := h
  refine ⟨fun p => g.base.count p, g.xmax, g.ymax, g.T, g.n, g.s, g.w, g.e,
    ht, ?_, ?_, Or.inl ⟨ha,hb⟩, a1, a2, b1, b2, ?_, l1, l2, r1, r2,
    soundTrial first g hd _ _ _ hn, soundTrial first g hd _ _ _ hw⟩
  · intro p
    by_cases hp : p ∈ g.base
    · exact (base p hp).2
    · simpa only [List.count_eq_zero.mpr hp] using hd
  · intro p out
    apply List.count_eq_zero.mpr
    intro hp
    apply out
    have := (base p hp).1
    simpa [inside, box, and_assoc] using this
  · rcases hor with h|⟨h1,h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2,h1⟩

theorem dir35 : dirs 35 = [(-1,1),(1,1),(0,1)] := by decide

def southState (h : Field) (a : P) : South.State :=
  fun t x y => run (dirs 35) (plus h a) t (x,y)

theorem southLaw (h : Field) (stable : ∀ p, h p < (dirs 35).length) (a : P) :
    South.law (southState h a) a.2 := by
  constructor
  · intro x y
    have hs := stable (x,y)
    rw [dir35] at hs
    change h (x,y) < 3 at hs
    change h (x,y) + (if a = (x,y) then 1 else 0) ≤ _
    split
    · next ha => have : y = a.2 := by simp [ha]
                 rw [ite_eq_left this]; omega
    · split <;> omega
  · intro t x y
    unfold southState
    rw [run]
    let H := run (dirs 35) (plus h a) t
    change step (dirs 35) H (x,y) = H (x,y) - 3 * South.fires (H (x,y)) +
        South.fires (H (x-1,y-1)) + South.fires (H (x,y-1)) + South.fires (H (x+1,y-1))
    rw [dir35]
    have eq : x - (-1) = x + 1 := by omega
    simp [step, incoming, burn, South.fires, eq]
    omega

theorem negative (first : Bool) : ¬crossing 35 first := by
  rintro ⟨h,X,Y,T,a,b,l,r,_,stable,_,vert,_,_,_,_,_,l1,l2,r1,r2,hv,hh⟩
  have L := southLaw h stable a
  have R := southLaw h stable l
  have hp := hv.1
  have hq := hh.1
  have hl : (dirs 35).length = 3 := by rw [dir35]; rfl
  rw [hl] at hp hq
  exact South.impossible (x:=b.1) (z:=r.1) (T:=T)
    vert ⟨l1,l2⟩ ⟨r1,r2⟩ L R hp hq

def representatives : List Nat := [35,99,103,115,119,163,227,243,247,255]

theorem classification (code : Nat) (first : Bool) (hc : code ∈ representatives) :
    crossing code first ↔ code ≠ 35 := by
  constructor
  · intro h e
    subst code
    exact negative first h
  · intro h
    simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (h rfl)
    · exact sound first g99 g99_verified
    · exact sound first g103 g103_verified
    · exact sound first g115 g115_verified
    · exact sound first g119 g119_verified
    · exact sound first g163 g163_verified
    · exact sound first g227 g227_verified
    · exact sound first g243 g243_verified
    · exact sound first g247 g247_verified
    · exact sound first g255 g255_verified

#print axioms sound
#print axioms negative
#print axioms classification
end Cross
