import Std

namespace Sevens

def side (a : Nat) := (4*a-1).sqrt + 1
def base (k : Nat) := 2*k + 1 + side (3*k)
def direct (n : Nat) := (n + 1 - (6*n+2).sqrt) / 2
def area (k : Nat) := 3*k + k%2
def obstacle (k : Nat) : Prop :=
  k%2 = 1 ∧ ∃ r : Nat, 3*k+1 = (6*r+4)*(6*r+4)
def bad (k : Nat) : Prop :=
  ∃ r : Nat, 3*k = (6*r+3)*(6*r+3) ∨ 3*k+1 = (6*r+4)*(6*r+4)
def exceptional (n : Nat) : Prop :=
  ∃ r : Nat, n = 24*r*r+36*r+13 ∨ n = 24*r*r+44*r+19

open Classical in
noncomputable def threshold (k : Nat) :=
  2*k+1 + side (area k) + if obstacle k then 1 else 0
open Classical in
noncomputable def answer (n : Nat) :=
  direct n - if exceptional n then 1 else 0

theorem sqrt_lt {a b : Nat} : a.sqrt < b ↔ a < b*b := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt a) (Nat.mul_le_mul h h)
  · intro h
    exact Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt (Nat.sqrt_le a) h)

theorem side_le {a p : Nat} (ha : 0 < a) :
    side a ≤ p ↔ 4*a ≤ p*p := by
  unfold side
  rw [Nat.succ_le_iff, sqrt_lt]
  omega

theorem side_sq {a : Nat} (ha : 0 < a) : 4*a ≤ side a * side a :=
  (side_le ha).mp (Nat.le_refl _)

theorem side_mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    side a ≤ side b := by
  apply (side_le ha).mpr
  have := side_sq (a:=b) (by omega)
  omega

theorem base_gap {k j : Nat} (hp : 0 < k) (h : k < j) :
    base k + 2 ≤ base j := by
  have := side_mono (a:=3*k) (b:=3*j) (by omega) (by omega)
  unfold base
  omega

theorem base_iff {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    base k ≤ n ↔ k ≤ direct n := by
  have hs : 2 ≤ (6*n+2).sqrt := by
    have := @sqrt_lt (6*n+2) 2
    omega
  by_cases h : n < 2*k+1
  · unfold base direct
    omega
  obtain ⟨p, hp⟩ : ∃ p, n = 2*k+1+p := ⟨n-(2*k+1), by omega⟩
  have h1 := @sqrt_lt (6*n+2) (p+3)
  have h2 := @side_le (3*k) p (by omega)
  have e : (p+3)*(p+3) = p*p + 6*p + 9 := by grind
  unfold base direct
  omega

theorem residues (p : Nat) :
    (p*p)%24 = 12 ∧ p%12 = 6 ∨ (p*p)%24 < 12 ∨ 15 < (p*p)%24 := by
  have hf : ∀ u : Fin 24,
      (u.val*u.val)%24 = 12 ∧ u.val%12 = 6 ∨
      (u.val*u.val)%24 < 12 ∨ 15 < (u.val*u.val)%24 := by decide
  have hx := hf ⟨p%24, by omega⟩
  dsimp only at hx
  rw [Nat.mul_mod p p 24]
  omega

theorem step_gap {k : Nat} (hk : 0 < k) :
    side (3*k+1) ≤ side (3*k)+1 := by
  let p := side (3*k)
  have hp : 12*k ≤ p*p := by
    have := side_sq (a:=3*k) (by omega)
    unfold p
    omega
  have ht : 2 ≤ p := by
    have e := @Nat.mul_self_lt_mul_self_iff p 2
    omega
  apply (side_le (by omega : 0 < 3*k+1)).mpr
  have e : (p+1)*(p+1) = p*p + 2*p + 1 := by grind
  change 4*(3*k+1) ≤ (p+1)*(p+1)
  omega

theorem jump {k : Nat} (hk : 0 < k) (ho : k%2 = 1)
    (hlt : side (3*k) < side (3*k+1)) :
    ∃ r, 3*k = (6*r+3)*(6*r+3) := by
  let p := side (3*k)
  have hi := (side_le (a:=3*k+1) (p:=p) (by omega))
  have hlo : 4*(3*k) ≤ p*p := side_sq (by omega)
  have hp : p < side (3*k+1) := hlt
  have hres := residues p
  have e : p*p = 12*k ∧ p%12 = 6 := by omega
  refine ⟨p/12, ?_⟩
  have hev : p = 2*(6*(p/12)+3) := by omega
  have hem : p*p = 4*((6*(p/12)+3)*(6*(p/12)+3)) := by
    conv => lhs; rw [hev]
    grind
  omega

theorem close_side {a h : Nat} (ha : 0 < a)
    (h₁ : a ≤ h*h) (h₂ : h*h ≤ a+1) : side a = 2*h := by
  have hle : side a ≤ 2*h := by
    apply (side_le ha).mpr
    have eq : (2*h)*(2*h) = 4*(h*h) := by grind
    omega
  have hlo := side_sq ha
  by_cases hh' : side a < 2*h
  · have el : (side a+1)*(side a+1) ≤ (2*h)*(2*h) := Nat.mul_le_mul hh' hh'
    have eq : (side a+1)*(side a+1) = side a*side a+2*side a+1 := by grind
    have eq' : (2*h)*(2*h) = 4*(h*h) := by grind
    have sm : side a < 2 := by omega
    have := Nat.mul_self_lt_mul_self sm
    omega
  · omega

theorem first_params {k r : Nat} (h : 3*k = (6*r+3)*(6*r+3)) :
    k = 12*r*r+12*r+3 ∧ side (3*k) = 2*(6*r+3) := by
  have hx : (6*r+3)*(6*r+3) = 36*r*r+36*r+9 := by grind
  have ek : k = 12*r*r+12*r+3 := by grind
  exact ⟨ek, close_side (by omega) (by omega) (by omega)⟩

theorem second_params {k r : Nat} (h : 3*k+1 = (6*r+4)*(6*r+4)) :
    k = 12*r*r+16*r+5 ∧ side (3*k) = 2*(6*r+4) := by
  have hx : (6*r+4)*(6*r+4) = 36*r*r+48*r+16 := by grind
  have ek : k = 12*r*r+16*r+5 := by grind
  exact ⟨ek, close_side (by omega) (by omega) (by omega)⟩

theorem threshold_bad {k : Nat} (hk : 0 < k) (hbad : bad k) :
    threshold k = base k + 1 := by
  rcases hbad with ⟨r,h|h⟩
  · obtain ⟨e,p⟩ := first_params h
    have ho : k%2 = 1 := by rw [e]; rw [Nat.mul_assoc]; omega
    have hq : side (3*k+1) = side (3*k)+1 := by
      have hh := @side_le (3*k+1) (side (3*k)) (by omega)
      have heq : side (3*k)*side (3*k) = 4*(3*k) := by rw [p,h]; grind
      have := step_gap hk
      omega
    have hno : ¬ obstacle k := by
      rintro ⟨_,s,hs⟩
      obtain ⟨_,q⟩ := second_params hs
      omega
    unfold threshold base area
    rw [ite_eq_right hno, ho]
    omega
  · obtain ⟨e,p⟩ := second_params h
    have ho : k%2 = 1 := by rw [e]; rw [Nat.mul_assoc]; omega
    have hob : obstacle k := ⟨ho,r,h⟩
    have hq := close_side (a:=3*k+1) (h:=6*r+4) (by omega) (by omega) (by omega)
    unfold threshold base area
    rw [ite_eq_left hob, ho, hq, p]

theorem threshold_good {k : Nat} (hk : 0 < k) (hgood : ¬ bad k) :
    threshold k = base k := by
  have hno : ¬ obstacle k := by
    rintro ⟨_,r,h⟩
    exact hgood ⟨r, Or.inr h⟩
  unfold threshold base area
  rw [ite_eq_right hno, Nat.add_zero]
  by_cases he : k%2 = 0
  · simp [he]
  · have ho : k%2 = 1 := by omega
    have hk' := side_mono (a:=3*k) (b:=3*k+1) (by omega) (by omega)
    have eq : side (3*k+1) = side (3*k) := by
      by_cases hh : side (3*k) < side (3*k+1)
      · obtain ⟨r,hr⟩ := jump hk ho hh
        exact False.elim (hgood ⟨r,Or.inl hr⟩)
      · omega
    rw [ho, eq]

theorem envelope {k : Nat} (hk : 0 < k) :
    base k ≤ threshold k ∧ threshold k ≤ base k + 1 := by
  by_cases h : bad k
  · rw [threshold_bad hk h]; omega
  · rw [threshold_good hk h]; omega

theorem exceptional_iff {n : Nat} :
    exceptional n ↔ ∃ j, 0 < j ∧ n = base j ∧ bad j := by
  constructor
  · rintro ⟨r,he|he⟩
    · let k := 12*r*r+12*r+3
      have h : 3*k = (6*r+3)*(6*r+3) := by unfold k; grind
      refine ⟨k, by unfold k; omega, ?_, r, Or.inl h⟩
      unfold base
      rw [(first_params h).2, he]
      unfold k
      grind
    · let k := 12*r*r+16*r+5
      have h : 3*k+1 = (6*r+4)*(6*r+4) := by unfold k; grind
      refine ⟨k, by unfold k; omega, ?_, r, Or.inr h⟩
      unfold base
      rw [(second_params h).2, he]
      unfold k
      grind
  · rintro ⟨k,_,rfl,r,h|h⟩
    · obtain ⟨e,p⟩ := first_params h
      refine ⟨r, Or.inl ?_⟩
      unfold base
      rw [p,e]
      grind
    · obtain ⟨e,p⟩ := second_params h
      refine ⟨r, Or.inr ?_⟩
      unfold base
      rw [p,e]
      grind

theorem direct_base {k n : Nat} (hk : 0 < k) (hn : 0 < n) (he : n = base k) :
    direct n = k := by
  have hle := (base_iff hn hk).mp (Nat.le_of_eq he.symm)
  have hlt := base_gap (k:=k) (j:=k+1) hk (by omega)
  have hiff := base_iff hn (k:=k+1) (by omega)
  omega

/-- The inverse of the threshold, including both quadratic families of exceptions. -/
theorem inverse {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    threshold k ≤ n ↔ k ≤ answer n := by
  have hen := envelope hk
  have hiff := base_iff hn hk
  unfold answer
  by_cases h : exceptional n
  · rw [ite_eq_left h]
    obtain ⟨j,hj,he,b⟩ := exceptional_iff.mp h
    have hd := direct_base hj hn he
    by_cases lt : k < j
    · have := base_gap hk lt
      omega
    by_cases gt : j < k
    · omega
    have eq : k = j := by omega
    subst k
    have := threshold_bad hj b
    omega
  · rw [ite_eq_right h]
    by_cases hb : bad k
    · have hne : n ≠ base k := fun he => h (exceptional_iff.mpr ⟨k,hk,he,hb⟩)
      omega
    · rw [threshold_good hk hb, Nat.sub_zero]
      exact hiff

theorem answer_spec {n : Nat} (hn : 0 < n) :
    (0 < answer n → threshold (answer n) ≤ n) ∧
    n < threshold (answer n + 1) := by
  constructor
  · intro hp
    exact (inverse hn hp).mpr (Nat.le_refl _)
  · have h := inverse hn (k:=answer n + 1) (by omega)
    omega

theorem area_mono {k s d : Nat} (h : s%2 = k%2) :
    area k ≤ 3*k+s+d := by
  unfold area
  omega

theorem amgm (w t : Nat) : 4*(w*t) ≤ (w+t)*(w+t) := by
  by_cases h : w ≤ t
  · obtain ⟨u,hu⟩ : ∃ u, t = w+u := ⟨t-w, by omega⟩
    have e : (w+t)*(w+t) = 4*(w*t) + u*u := by rw [hu]; grind
    omega
  · obtain ⟨u,hu⟩ : ∃ u, w = t+u := ⟨w-t, by omega⟩
    have e : (w+t)*(w+t) = 4*(w*t) + u*u := by rw [hu]; grind
    omega

/-- Main numerical lower bound from the cardinalities of the expanded sets. -/
theorem area_bound {k n s d w t W : Nat} (hk : 0 < k) (hs : s%2 = k%2)
    (hbox : 3*k+s+d ≤ w*t) (he : 3*k+s+d+w+t+1 ≤ W)
    (hb : W ≤ n+k+s) : 2*k+1+side (area k)+d ≤ n := by
  have h := area_mono (k:=k) (s:=s) (d:=d) hs
  have hh := amgm w t
  have hle := (side_le (a:=area k) (p:=w+t) (by unfold area; omega)).mpr (by omega)
  omega

/-- The prefix sum for weights repeating 1, -1, 0. -/
def prefixWeight (i : Nat) : Int := if i%3 = 1 then 1 else 0

def mass (x y w t : Nat) : Int :=
  (prefixWeight (x+w) - prefixWeight x)*(prefixWeight (y+t) - prefixWeight y)

structure Domino where
  x : Nat
  y : Nat
  horizontal : Bool

def Domino.weight (d : Domino) : Int :=
  if d.horizontal then mass d.x d.y 3 2 else mass d.x d.y 2 3

theorem prefix_three (x : Nat) : prefixWeight (x+3) = prefixWeight x := by
  unfold prefixWeight
  have e : (x+3)%3 = x%3 := by omega
  rw [e]

theorem weight_zero (d : Domino) : d.weight = 0 := by
  unfold Domino.weight
  split <;> simp [mass, prefix_three]

theorem weight_sum_zero (ds : List Domino) :
    (ds.map Domino.weight).sum = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [weight_zero, ih]

theorem coloring (r y : Nat) (ds : List Domino) :
    mass 0 0 (6*r+4) (6*r+4) ≠ mass 0 y 2 2 + (ds.map Domino.weight).sum := by
  have hh : (6*r+4)%3 = 1 := by omega
  rw [weight_sum_zero]
  simp [mass, prefixWeight, hh]

theorem square_box {w t h : Nat} (harea : h*h ≤ w*t) (hsum : w+t ≤ 2*h) :
    w = h ∧ t = h := by
  have hs := Nat.mul_le_mul hsum hsum
  have hs' : (2*h)*(2*h) = 4*(h*h) := by grind
  have he : w = t := by
    by_cases hh : w ≤ t
    · obtain ⟨u,hu⟩ : ∃ u, t = w+u := ⟨t-w, by omega⟩
      have e : (w+t)*(w+t) = 4*(w*t) + u*u := by rw [hu]; grind
      have hh' := @Nat.mul_self_lt_mul_self_iff u 1
      omega
    · obtain ⟨u,hu⟩ : ∃ u, w = t+u := ⟨w-t, by omega⟩
      have e : (w+t)*(w+t) = 4*(w*t) + u*u := by rw [hu]; grind
      have hh' := @Nat.mul_self_lt_mul_self_iff u 1
      omega
  subst t
  have hlt := @Nat.mul_self_lt_mul_self_iff w h
  omega

/-- Numerical interface for the geometric reduction in Sections 1 and 2.
A rigid square would have a single boundary 2 by 2 block. Rotate that edge
to the left. The last field asks for the additive weight identity of the tiling. -/
structure Expansion (k n : Nat) where
  s : Nat
  d : Nat
  w : Nat
  t : Nat
  W : Nat
  parity : s%2 = k%2
  box : 3*k+s+d ≤ w*t
  growth : 3*k+s+d+w+t+1 ≤ W
  blanks : W ≤ n+k+s
  boundary : ∀ h : Nat, 3*k+1 = h*h → s = 1 → d = 0 → w = h → t = h →
    W = (h+1)*(h+1) → ∃ y : Nat, ∃ ds : List Domino,
      mass 0 0 h h = mass 0 y 2 2 + (ds.map Domino.weight).sum

theorem lower {k n : Nat} (hk : 0 < k) (e : Expansion k n) :
    threshold k ≤ n := by
  obtain ⟨s,d,w,t,W,hs,hbox,hgrowth,hblanks,hboundary⟩ := e
  have hmain := area_bound hk hs hbox hgrowth hblanks
  unfold threshold
  split
  · rename_i hob
    obtain ⟨ho,r,hr⟩ := hob
    let h := 6*r+4
    have ha : area k = h*h := by unfold area; rw [ho]; exact hr
    have hside := close_side (a:=area k) (h:=h) (by unfold area; omega)
      (by omega) (by omega)
    by_cases hle : 2*k+1+side (area k)+1 ≤ n
    · exact hle
    have hh : 3*k+1 = h*h := hr
    obtain ⟨hw,ht⟩ := square_box (h:=h) (w:=w) (t:=t) (by omega) (by omega)
    subst w
    subst t
    have eh : (h+1)*(h+1) = h*h+2*h+1 := by grind
    obtain ⟨y,ds,he⟩ := hboundary h hh (by omega) (by omega) rfl rfl (by omega)
    exact False.elim (coloring r y ds he)
  · omega

theorem display_bound {k n : Nat} (hn : 0 < n) (hk : 0 < k)
    (e : Expansion k n) : k ≤ answer n :=
  (inverse hn hk).mp (lower hk e)

abbrev Point := Int × Int

def neighbors (v : Point) : List Point :=
  let (x,y) := v
  [(x-1,y-1),(x,y-1),(x+1,y-1),(x-1,y),(x+1,y),
   (x-1,y+1),(x,y+1),(x+1,y+1)]

def seven (M : List Point) (v : Point) : Bool :=
  !(M.contains v) && ((neighbors v).filter M.contains).length == 7

def Valid (M V : List Point) (n k : Nat) : Prop :=
  M.Nodup ∧ M.length = n ∧ V.Nodup ∧ V.length = k ∧ V.all (seven M) = true

instance (M V : List Point) (n k : Nat) : Decidable (Valid M V n k) := by
  unfold Valid
  infer_instance

def feasible (n k : Nat) : Prop := ∃ M V : List Point, Valid M V n k

def mine10 : List Point :=
  [(0,0),(1,0),(2,0),(3,0),(0,1),(3,1),(0,2),(1,2),(2,2),(3,2)]

def cell10 : List Point := [(1,1),(2,1)]

def mine27 : List Point :=
  [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),
   (0,1),(3,1),(6,1),
   (0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(6,2),
   (0,3),(3,3),(6,3),
   (0,4),(1,4),(2,4),(3,4),(4,4),(5,4),(6,4)]

def cell27 : List Point := [(1,1),(2,1),(4,1),(5,1),(1,3),(2,3),(4,3),(5,3)]

set_option maxRecDepth 6000 in
theorem ten_two : feasible 10 2 :=
  ⟨mine10, cell10, by decide +kernel⟩

set_option maxRecDepth 6000 in
theorem twentyseven_eight : feasible 27 8 :=
  ⟨mine27, cell27, by decide +kernel⟩

theorem ten_answer : answer 10 = 2 := by
  have h : ¬ exceptional 10 := by
    rintro ⟨r,hr⟩
    omega
  unfold answer
  rw [ite_eq_right h]
  decide +kernel

theorem twentyseven_answer : answer 27 = 8 := by
  have h : ¬ exceptional 27 := by
    rintro ⟨r,hr⟩
    have he : r = 0 := by omega
    subst r
    omega
  unfold answer
  rw [ite_eq_right h]
  decide +kernel

theorem fresh (xs : List Point) : ∃ v : Point, v ∉ xs := by
  have h : ∃ a : Int, ∀ v ∈ xs, v.1 < a := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons u us ih =>
      obtain ⟨a,h⟩ := ih
      refine ⟨max a (u.1+1), ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with he|hm
      · subst v; omega
      · have := h v hm
        omega
  obtain ⟨a,h⟩ := h
  refine ⟨(a,0),?_⟩
  intro hv
  have := h (a,0) hv
  simp at this

theorem unchanged {m v : Point} {M : List Point}
    (hne : v ≠ m) (hfar : m ∉ neighbors v) : seven (m::M) v = seven M v := by
  have hc : ∀ w : Point, w ≠ m → (m::M).contains w = M.contains w := by
    intro w hw
    rw [List.contains_cons]
    have h : (w == m) = false := by simp [hw]
    rw [h]
    rfl
  have he : (neighbors v).filter (m::M).contains = (neighbors v).filter M.contains := by
    apply List.filter_congr
    intro w hw
    exact hc w (by intro e; subst w; exact hfar hw)
  unfold seven
  rw [hc v hne,he]

theorem one_more {n k : Nat} (h : feasible n k) : feasible (n+1) k := by
  obtain ⟨M,V,hM,hsize,hV,hk,hall⟩ := h
  obtain ⟨m,hm⟩ := fresh (M ++ V ++ V.flatMap neighbors)
  simp only [List.mem_append,List.mem_flatMap] at hm
  have hmM : m ∉ M := fun hw => hm (Or.inl (Or.inl hw))
  refine ⟨m::M,V,List.nodup_cons.mpr ⟨hmM,hM⟩,by simp [hsize],hV,hk,?_⟩
  apply List.all_eq_true.mpr
  intro v hv
  have hne : v ≠ m := by intro e; subst v; exact hm (Or.inl (Or.inr hv))
  have hn : m ∉ neighbors v := fun hw => hm (Or.inr ⟨v,hv,hw⟩)
  rw [unchanged hne hn]
  exact List.all_eq_true.mp hall v hv

theorem padding {m n k : Nat} (h : feasible m k) (hle : m ≤ n) : feasible n k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact h
  | succ d ih => exact one_more (ih (by omega))

theorem zero_targets (n : Nat) : feasible n 0 :=
  padding (m:=0) (k:=0) ⟨[],[],by decide⟩ (Nat.zero_le n)

/-- The geometric obligations for the general board theorem are explicit hypotheses. -/
theorem board_iff
    (expand : ∀ {n k : Nat}, 0 < k → feasible n k → Nonempty (Expansion k n))
    (build : ∀ k : Nat, 0 < k → feasible (threshold k) k)
    {n k : Nat} (hn : 0 < n) :
    feasible n k ↔ k ≤ answer n := by
  by_cases hz : k = 0
  · subst k
    exact ⟨fun _ => Nat.zero_le _, fun _ => zero_targets n⟩
  have hk : 0 < k := by omega
  constructor
  · intro h
    obtain ⟨e⟩ := expand hk h
    exact display_bound hn hk e
  · intro h
    exact padding (build k hk) ((inverse hn hk).mpr h)

def family (x rem : Nat) : Prop :=
  x.sqrt*x.sqrt = x ∧ x.sqrt%12 = rem

instance (x rem : Nat) : Decidable (family x rem) := by
  unfold family
  infer_instance

theorem sqrt_square {x y : Nat} (h : x = y*y) : x.sqrt = y := by
  have lo := @sqrt_lt x y
  have hi := @sqrt_lt x (y+1)
  have hh : (y+1)*(y+1) = y*y + 2*y + 1 := by grind
  omega

theorem family_iff {x m : Nat} (hm : m < 12) :
    family x m ↔ ∃ r, x = (12*r+m)*(12*r+m) := by
  constructor
  · rintro ⟨h,hmod⟩
    have hq : 12*(x.sqrt / 12) + m = x.sqrt := by omega
    refine ⟨x.sqrt / 12,?_⟩
    rw [hq,h]
  · rintro ⟨r,hr⟩
    unfold family
    rw [sqrt_square hr]
    exact ⟨hr.symm,by omega⟩

theorem test_iff {n : Nat} :
    (family (6*n+3) 9 ∨ family (6*n+7) 11) ↔ exceptional n := by
  rw [family_iff (by decide : 9 < 12), family_iff (by decide : 11 < 12)]
  constructor
  · rintro (⟨r,hr⟩|⟨r,hr⟩)
    · exact ⟨r,Or.inl (by grind)⟩
    · exact ⟨r,Or.inr (by grind)⟩
  · rintro ⟨r,hr|hr⟩
    · exact Or.inl ⟨r,by grind⟩
    · exact Or.inr ⟨r,by grind⟩

/-- Executable version of the inverse using only integer square roots. -/
def calculate (n : Nat) :=
  direct n - if family (6*n+3) 9 ∨ family (6*n+7) 11 then 1 else 0

theorem calculate_eq (n : Nat) : calculate n = answer n := by
  unfold calculate answer
  by_cases h : exceptional n
  · rw [ite_eq_left (test_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (test_iff.mp e)), ite_eq_right h]

theorem calculate_iff {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    k ≤ calculate n ↔ threshold k ≤ n := by
  rw [calculate_eq]
  exact (inverse hn hk).symm

theorem first_values :
    ((List.range 32).map fun i => calculate (i+1)) =
    [0,0,0,0,0,0,1,1,1,2,2,2,2,3,3,4,4,4,4,5,5,6,6,6,7,7,8,8,8,9,9,10] := by
  decide +kernel

#print axioms inverse
#print axioms calculate_iff
#print axioms display_bound
#print axioms ten_two
#print axioms twentyseven_eight
#print axioms first_values
#print axioms board_iff

end Sevens
