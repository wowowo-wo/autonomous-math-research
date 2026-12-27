import R010Multi
namespace Sweeps
open Classical
variable {n : Nat} {hn : 4 ≤ n}
noncomputable def cycle (x y z : Bits n) (s : Bits n) : Bits n :=
 if s=x then y else if s=y then z else if s=z then x else s

def plane (i j : Fin n) := multi i (((List.finRange n).erase i).erase j)
def one : Bits n := fun _ => true
theorem plane_ok (hn : 4 ≤ n) {i j : Fin n} (h : i ≠ j) : Builds hn (plane i j) := by
 have nn := (List.nodup_finRange n).erase i
 apply buildMulti hn
 · exact nn.erase j
 · exact fun e => (List.nodup_finRange n).not_mem_erase (List.mem_of_mem_erase e)
 · rw [List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm h)).mpr (List.mem_finRange j)),
       List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]
   omega

theorem plane_twice (i j : Fin n) (s : Bits n) : plane i j (plane i j s) = s := by
 let l := ((List.finRange n).erase i).erase j
 have same : l.all (plane i j s) = l.all s := all_same (by
   intro z hz
   have h : z ≠ i := by
     intro h;subst z;exact (List.nodup_finRange n).not_mem_erase (List.mem_of_mem_erase hz)
   simp [plane,multi,gate,h])
 funext z
 change (if z=i then xor (plane i j s z) (l.all (plane i j s)) else plane i j s z) = s z
 rw [same]; simp [plane,multi,gate,l]; split <;> simp

theorem plane_one (i j : Fin n) : plane i j one = invBit i one := by
 have h : (((List.finRange n).erase i).erase j).all one = true :=
    List.all_eq_true.mpr fun _ _ => rfl
 funext z; simp [plane,multi,gate,h]

theorem plane_support {i j z : Fin n} {s : Bits n} (h : plane i j s ≠ s)
    (hi : z ≠ i) (hj : z ≠ j) : s z = true := by
 have ok : (((List.finRange n).erase i).erase j).all s = true := by
   apply Classical.byContradiction; intro hn
   apply h;funext t;simp [plane,multi,gate,Bool.eq_false_iff.mpr hn]
 exact List.all_eq_true.mp ok z ((List.mem_erase_of_ne hj).mpr
    ((List.mem_erase_of_ne hi).mpr (List.mem_finRange z)))

theorem singleCross {x : Bits n} {a b : Bits n → Bits n}
    (ha : Builds hn a) (hb : Builds hn b)
    (aa : ∀ s, a (a s) = s) (bb : ∀ s, b (b s) = s)
    (ax : a x ≠ x) (bx : b x ≠ x)
    (meet : ∀ s, a s ≠ s → b s ≠ s → s=x) :
    Builds hn (cycle x (a x) (b x)) := by
 have ao : ∀ s, s ≠ x → b s ≠ s → a s = s :=
   fun s h e => Classical.byContradiction fun f => h (meet s f e)
 have bo : ∀ s, s ≠ x → a s ≠ s → b s = s :=
   fun s h e => Classical.byContradiction fun f => h (meet s e f)
 have ab := ao (b x) bx (by rw [bb];exact Ne.symm bx)
 have ba := bo (a x) ax (by rw [aa];exact Ne.symm ax)
 have diff : b x ≠ a x := by intro he; rw [he,aa] at ab;exact ax ab.symm
 apply (((hb.thenDo ha).thenDo hb).thenDo ha).eq
 funext s
 by_cases h : s=x
 · subst s;simp [cycle,ab,bb]
 by_cases y : s=a x
 · subst s;simp [cycle,ax,ba,aa,ab]
 by_cases z : s=b x
 · subst s;simp [cycle,bx,diff,bb,ba,aa]
 simp only [cycle,ite_eq_right h,ite_eq_right y,ite_eq_right z]
 by_cases e : b s = s
 · rw [e]
   by_cases u : a s = s
   · rw [u,e,u]
   · have ne : a s ≠ x := fun eq => y (by rw [←eq,aa])
     rw [bo _ ne (by rw [aa];exact Ne.symm u),aa]
 · have ne : b s ≠ x := fun eq => z (by rw [←eq,bb])
   rw [ao _ ne (by rw [bb]; exact Ne.symm e),bb,ao _ h e]

theorem corner (hn : 4 ≤ n) {i j : Fin n} (ij : i ≠ j) :
    Builds hn (cycle one (invBit i one) (invBit j one)) := by
 obtain ⟨p,hp⟩ := spare [i,j] (by simp;omega)
 obtain ⟨q,hq⟩ := spare [i,j,p] (by simp;omega)
 simp at hp hq
 rw [←plane_one i p,←plane_one j q]
 apply singleCross (plane_ok hn (Ne.symm hp.1)) (plane_ok hn (Ne.symm hq.2.1))
    (plane_twice _ _) (plane_twice _ _)
 · intro h;have he := congrFun h i;rw [plane_one] at he;simp [gate,one] at he
 · intro h;have he := congrFun h j;rw [plane_one] at he;simp [gate,one] at he
 · intro s a b
   funext z
   by_cases h : z=i ∨ z=p
   · exact plane_support b (by grind) (by grind)
   exact plane_support a (by grind) (by grind)
end Sweeps
