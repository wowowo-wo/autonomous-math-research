import R009Bound
namespace Hex
open Tree
/-- A state lists all occupied cells with the merge histories of the stacks.
    Order may be changed at any time without making a move. -/
inductive Play (board : List V) : List Tree → Prop
  | start : Play board (board.map seed)
  | reorder {s t} : Play board s → s.Perm t → Play board t
  | move {a b t} : Play board (b::a::t) → Adj a.root b.root → b.mass ≤ a.mass →
      Play board (merge a b :: t)

def readout (t : List Tree) := t.map (fun a => (a.root,a.mass))
def support (t : List Tree) := t.flatMap Tree.cells

theorem perm_support {s t : List Tree} (e : s.Perm t) : (support s).Perm (support t) := by
  induction e with
  | nil => exact List.Perm.refl _
  | cons a e ih => exact List.Perm.append (List.Perm.refl a.cells) ih
  | swap a b l =>
    simp only [support,List.flatMap_cons,← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans p q hp hq => exact hp.trans hq

theorem initial (b : List V) : support (b.map seed) = b := by
  induction b with
  | nil => rfl
  | cons a l ih => change a :: support (l.map seed) = _;rw [ih]

theorem conserve {board t} (h : Play board t) : (support t).Perm board := by
  induction h with
  | start => rw [initial]
  | reorder _ e ih => exact (perm_support e).symm.trans ih
  | move _ _ _ ih =>
    simp only [support,List.flatMap_cons,cells,List.append_assoc] at ih ⊢
    exact ih

theorem actual {board t} (h : Play board t) : ∀ a ∈ t, a.legal := by
  induction h with
  | start =>
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    trivial
  | reorder _ e ih => exact fun a ha => ih a (e.mem_iff.mpr ha)
  | @move a b t _ e l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h'
    · exact ⟨ih a (by simp),ih b (by simp),e,l⟩
    exact ih _ (by simp [h'])

theorem valid_stacks {board t} (nd : board.Nodup) (h : Play board t) :
    ∀ a ∈ t, a.Built := by
  intro a ha
  refine ⟨actual h _ ha,?_⟩
  have dis := (conserve h).symm.nodup nd
  clear h
  induction t with
  | nil => simp at ha
  | cons b s ih =>
    have e := List.nodup_append.mp dis
    rcases List.mem_cons.mp ha with rfl|ha
    · exact e.1
    exact ih ha e.2.1

theorem volume (l : List Tree) (h : ∀ a ∈ l, a.Built) :
    (support l).length ≤ 32*l.length := by
  induction l with
  | nil => simp [support]
  | cons a l ih =>
    have x := maximum (h a (by simp))
    have y := ih (fun b hb => h b (by simp [hb]))
    change (a.cells ++ support l).length ≤ _
    rw [List.length_append,List.length_cons]
    unfold mass at x; omega

theorem full (l : List Tree) (h : ∀ a ∈ l, a.Built) (e : 32*l.length ≤ (support l).length) :
    ∀ a ∈ l, a.mass = 32 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have v := maximum (h a (by simp))
    have hl : ∀ b ∈ l,b.Built := fun b hb => h b (by simp [hb])
    have w := volume l hl
    change 32*(l.length+1) ≤ (a.cells ++ support l).length at e
    rw [List.length_append] at e
    unfold mass at v
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hx
    · unfold mass;omega
    exact ih hl (by omega) b hx

theorem bound {board t} (nd : board.Nodup) (h : Play board t) :
    board.length ≤ 32*t.length := by
  rw [← (conserve h).length_eq]
  exact volume t (valid_stacks nd h)

theorem nine {board t} (nd : board.Nodup) (size : board.length = 9*32) (h : Play board t)
    (few : t.length ≤ 9) :
    t.length = 9 ∧ ∀ a ∈ t, a.mass = 32 ∧
      ∃ l r, a = merge l r ∧ l.Built ∧ r.Built ∧ Adj l.root r.root ∧
        l.mass = 16 ∧ r.mass = 16 ∧ l.degree = 4 ∧ r.degree = 4 := by
  have v := bound nd h
  have q := (conserve h).length_eq
  refine ⟨by omega,?_⟩
  intro a ha
  have H := valid_stacks nd h
  have e := full _ H (by omega) a ha
  refine ⟨e,?_⟩
  obtain ⟨l,r,rfl,hl,hr,ad,s,n,p,j,k⟩ := splitLarge (H _ ha) (by omega)
  have u : (l.merge r).mass = r.mass + l.mass := by simp [mass,cells]
  exact ⟨l,r,rfl,hl,hr,ad,s,by omega,j,k⟩

end Hex
