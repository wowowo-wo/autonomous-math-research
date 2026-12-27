import R010Three
namespace Sweeps
namespace Count
variable {n : Nat} {A B : Type}

structure Iso (α β : Type) where
 encode : α → β
 decode : β → α
 dec : ∀ a, decode (encode a) = a
 enc : ∀ b, encode (decode b) = b

def split (n : Nat) : Iso (X (n+1)) (Bool × X n) where
 encode x := (x 0, fun i => x i.succ)
 decode u i := if h : i.val=0 then u.1 else u.2 ⟨i.val-1,by omega⟩
 dec := by
   intro x;funext i;split
   · apply congrArg x;apply Fin.ext;simp;omega
   · apply congrArg x;apply Fin.ext;simp;omega
 enc := by
   intro b;apply Prod.ext
   · rfl
   · funext i;simp

def cons {N : Nat} (e : Iso A (Fin N)) : Iso (Bool × A) (Fin (N*2)) where
 encode u := if u.1 then ⟨(e.encode u.2).val+N,by omega⟩ else ⟨(e.encode u.2).val,by omega⟩
 decode i := if h : i.val<N then (false,e.decode ⟨i.val,h⟩) else (true,e.decode ⟨i.val-N,by omega⟩)
 dec := by
   rintro ⟨b,a⟩;cases b
   · simp [e.dec]
   · have h : ¬(e.encode a).val+N<N := by omega
     simp [h,e.dec]
 enc := by
   intro u
   split <;> apply Fin.ext <;> simp [e.enc] <;> omega

def chain {C : Type} (e : Iso A B) (f : Iso B C) : Iso A C :=
 ⟨fun a => f.encode (e.encode a),fun c => e.decode (f.decode c),
   fun a => by rw [f.dec,e.dec],fun c => by rw [e.enc,f.enc]⟩

def count : (n : Nat) → Iso (X n) (Fin (2^n))
 | 0 => ⟨fun _ => ⟨0,by decide⟩,fun _ _ => false,
          fun _ => by funext i;exact Fin.elim0 i,fun i => by apply Fin.ext;dsimp;omega⟩
 | n+1 => by rw [Nat.pow_succ];exact chain (split n) (cons (count n))

def index (k : Nat) : Iso (Index k) (Fin (2^((k+4)-3))) := by
 rw [show k+4-3=k+1 by omega,Nat.pow_succ]
 exact cons (count k)

theorem mapPack {f : X n → X n} (e : Iso A B) (h : Pack A f) : Pack B f := by
 obtain ⟨a,inj,coll⟩ := h
 refine ⟨fun j b => a (e.decode j) b,?_,fun j => coll _⟩
 intro i b j c eq
 obtain ⟨u,v⟩ := inj eq
 exact ⟨by rw [←e.enc i,u,e.enc],v⟩

theorem packIff {f : X n → X n} (e : Iso A B) : Pack A f ↔ Pack B f :=
 ⟨mapPack e,mapPack ⟨e.decode,e.encode,e.enc,e.dec⟩⟩
end Count

theorem attainable (n : Nat) (hn : 4 ≤ n) (f : X n → X n) :
    Achieves hn f ↔ EvenPerm f ∨ Pack (Fin (2^(n-3))) f := by
 obtain ⟨k,h⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
 subst n
 rw [classification,Count.packIff (Count.index k)]

theorem injectiveCase (n : Nat) (hn : 4 ≤ n) (f : X n → X n) (inj : Inject f) :
    Achieves hn f ↔ EvenPerm f := by
 rw [attainable]
 refine ⟨?_,Or.inl⟩
 rintro (h|⟨a,ha,co⟩)
 · exact h
 let i : Fin (2^(n-3)) := ⟨0,Nat.pow_pos (by decide)⟩
 exact False.elim (Bool.false_ne_true (ha (inj (co i))).2)

#print axioms attainable
#print axioms injectiveCase
end Sweeps
