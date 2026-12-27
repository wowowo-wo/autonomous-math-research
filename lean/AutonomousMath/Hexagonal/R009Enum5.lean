import R009Check5
namespace Hex.Five
open Tree

theorem adjOfNbr {x y : V} (h : y ∈ nbr x) : Adj x y := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  unfold Adj
  rw [show sub (add x d) x = d by apply Prod.ext <;> simp [add,sub] <;> omega]
  exact hd

def Enumerated (t : Tree) := ∃ i j, t.mass=i+j ∧
    ((i=16 ∧ j=16) ∨ (i=15 ∧ j=16) ∨ (i=16 ∧ j=15)) ∧ mask t.cells ∈ tiles i j

theorem enumeration (t : Tree) (g : t.Built) (m : 31 ≤ t.mass) (r : Centers t)
    (f : InBox t.cells) : Enumerated t := by
  obtain ⟨a,b,rfl,roots⟩ := r
  obtain ⟨i,j,e,pa,pb,_,sa,sb,ub,da,db⟩ := splitLarge g m
  cases e
  have nd := List.nodup_append.mp g.2
  have fa : InBox a.cells := fun x h => f x (List.mem_append_right _ h)
  have fb : InBox b.cells := fun x h => f x (List.mem_append_left _ h)
  have sat (x : V) (h : x ∈ forbidden) : x ∈ b.star ++ a.star := by
    apply starCover g m
    have z := (List.mem_append.mp h).imp adjOfNbr adjOfNbr
    rcases roots with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact z
    exact z.symm
  have ra (x : V) (hx : x ∈ a.cells) (h : x ∈ forbidden) : x ∈ a.star := by
    rcases List.mem_append.mp (sat x h) with q|q
    · exact False.elim (nd.2.2 _ (b.star_sub.subset q) _ hx rfl)
    exact q
  have rb (x : V) (hx : x ∈ b.cells) (h : x ∈ forbidden) : x ∈ b.star := by
    rcases List.mem_append.mp (sat x h) with q|q
    · exact q
    exact False.elim (nd.2.2 _ hx _ (a.star_sub.subset q) rfl)
  have sides (x : V) (hx : x=(5,2) ∨ x=(6,2)) : x=a.root ∨ x=b.root := by
    rcases roots with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact hx
    exact hx.symm
  have notSelf {c u : Tree} (legal : c.legal) (hu : u ∈ c.kids) : u.root ≠ c.root := by
    have w := (child legal hu).2
    intro eq
    rw [eq] at w
    simp [Adj,dirs,sub] at w
  have ha := half pa fa da (by omega) ra (by
    intro u hu h
    rcases sides _ h with z|z
    · exact notSelf pa.1 hu z
    have k : u.root ∈ a.star := List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    exact nd.2.2 _ b.root_mem _ (a.star_sub.subset k) z.symm)
  have hb := half pb fb db sb rb (by
    intro u hu h
    rcases sides _ h with z|z
    · have k : u.root ∈ b.star := List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact nd.2.2 _ (b.star_sub.subset k) _ a.root_mem z
    exact notSelf pb.1 hu z)
  rw [merge_mass] at m
  have tot := merge_mass a b
  unfold Enumerated
  rcases roots with ⟨l,r⟩|⟨l,r⟩
  · rw [l] at ha
    rw [r] at hb
    refine ⟨a.mass,b.mass,by omega,by omega,?_⟩
    rw [cells,mask_add,Nat.or_comm,← mask_add]
    have p : (a.cells++b.cells).Perm (merge a b).cells := List.perm_append_comm
    exact keep (combineMasks (p.nodup_iff.mpr g.2) (fun x hx => f _ (p.subset hx)) ha hb)
  rw [l] at ha
  rw [r] at hb
  exact ⟨b.mass,a.mass,tot,by omega,keep (combineMasks g.2 f hb ha)⟩

theorem transfer {t : Tree} {p : V → Bool} (f : InBox t.cells)
    (h : Window (hit (mask t.cells)) p t.mass) : Window (occupied t) p t.mass := by
  have eq (x : V) (hx : Fits 12 5 x) : occupied t x = hit (mask t.cells) x := by
    apply Bool.eq_iff_iff.mpr
    rw [occupied,decide_eq_true_eq,hit_iff f hx]
  refine ⟨fun x hx a => h.1 _ hx ((eq _ hx) ▸ a),fun x hx a => h.2.1 _ hx ((eq _ hx) ▸ a),?_,h.2.2.2⟩
  intro x y hx hy a b w
  exact h.2.2.1 x y hx hy ((eq _ hx) ▸ a) ((eq _ hy) ▸ b) w

theorem certified (proof : allPass 15 16 && allPass 16 15 && allPass 16 16) : Twelve := by
  intro t g m r fit
  have f : InBox t.cells := fun x hx => (fit x hx).1
  obtain ⟨i,j,eq,cases',mem⟩ := enumeration t g m r f
  have a : allPass i j := by
    simp only [Bool.and_eq_true_iff] at proof
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact proof.2
    · exact proof.1.1
    exact proof.1.2
  have pass : test t.mass (mask t.cells) := by
    rw [eq]
    exact List.all_eq_true.mp a _ mem
  obtain ⟨p,h⟩ := found pass
  exact ⟨_,transfer f h⟩
#print axioms certified
end Hex.Five
