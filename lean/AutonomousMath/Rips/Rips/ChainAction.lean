import Rips.Normalize
import Rips.Coordinates
import Rips.LowerBound

namespace Rips.Lower.Ordered
open Classical Finset
noncomputable section

variable {X K : Type} [Field K] [LinearOrder X] {q : ℕ} {A B : Finset (Finset X)}

/-- Boundary span in the ambient space, before restricting to cycles. -/
def spanB (K : Type) [Field K] (q : ℕ) (A : Finset (Finset X)) :
    Submodule K ((List X → K) → K) :=
  Submodule.span K {b | ∃ l, l.length = q+2 ∧ tuples A l ∧ b = simplexBoundary K l}

theorem tuple_face (l : List X) (hl : l.length = q+1) (hs : tuples A l) : l.toFinset ∈ A := by
  rcases hs.2 with rfl|h
  · simp at hl
  exact h

theorem on_face (c : Complex B) {s : Finset X} (hs : s ∈ B)
    {t : List X} (ht : t.length = q+1) (ord : t.Pairwise (· < ·))
    (sub : ∀ x ∈ t, x ∈ s) : tuples B t :=
  ⟨ord,Or.inr (c.down _ hs _ (nonempty_of_length ht)
    (fun {_} hx => sub _ (List.mem_toFinset.mp hx)))⟩

theorem normalized_boundary (c : Complex B) {s : Finset X} (hs : s ∈ B)
    (l : List X) (hl : l.length = q+2) (sub : ∀ x ∈ l, x ∈ s) :
    (fun f => normalize (q+2) (delta f) l) ∈ spanB K q B := by
  apply normalized (q+2) l hl (fun f : List X → K => delta f)
    (fun u => u ∈ spanB K q B) (Submodule.zero_mem _)
    (fun _ _ => Submodule.sub_mem _)
  intro t ht ord ts
  exact Submodule.subset_span ⟨t,ht,on_face c hs ht ord (fun x hx => sub x (ts hx)),rfl⟩

def lift (q : ℕ) (p : X → X) : (List X → K) →ₗ[K] (List X → K) where
  toFun f l := normalize (q+1) f (l.map p)
  map_add' f g := by funext l; rw [map_add]; rfl
  map_smul' c f := by funext l; rw [map_smul]; rfl

def action (K : Type) [Field K] (q : ℕ) (p : X → X) :
    ((List X → K) → K) →ₗ[K] ((List X → K) → K) where
  toFun z f := z (lift q p f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem action_boundary (p : X → X) (c : Complex B)
    (hp : ∀ s ∈ A, s.image p ∈ B) :
    spanB K q A ≤ (spanB K q B).comap (action K q p) := by
  apply Submodule.span_le.mpr
  rintro b ⟨l,hl,hs,rfl⟩
  have len : (l.map p).length = q+2 := by simp [hl]
  have e : action K q p (simplexBoundary K l) =
      (fun f => normalize (q+2) (delta f) (l.map p)) := by
    funext f
    change delta (fun t => normalize (q+1) f (t.map p)) l = _
    rw [delta_map,normalize_delta _ _ _ len]
  change action K q p (simplexBoundary K l) ∈ spanB K q B
  rw [e]
  apply normalized_boundary c (hp _ (tuple_face l hl hs)) _ len
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,rfl⟩

theorem test_eq (z : chainCycles K q (tuples A)) (f g : List X → K)
    (h : ∀ l : List X, l.length = q+1 → tuples A l → f l = g l) :
    z.val f = z.val g := by
  let L : (List X → K) →ₗ[K] K :=
    { toFun := z.val
      map_add' := z.property.1
      map_smul' := z.property.2.1 }
  have e : L (f-g) = 0 := z.property.2.2.1 _ (fun l hl hs => sub_eq_zero.mpr (h l hl hs))
  rwa [map_sub,sub_eq_zero] at e

theorem action_id (z : chainCycles K q (tuples A)) : action K q id z.val = z.val := by
  funext f
  apply test_eq z (lift q id f) f
  intro l hl hs
  change normalize (q+1) f (l.map id) = _
  rw [List.map_id,normalize_id _ _ _ hl hs.1]

def transport (p : X → X) (c : Complex B) (hp : ∀ s ∈ A, s.image p ∈ B)
    (z : chainCycles K q (tuples A)) : chainCycles K q (tuples B) := by
  refine ⟨action K q p z.val,?_,?_,?_,?_⟩
  · intro f g
    change z.val (lift q p (f+g)) = _
    rw [map_add]
    exact z.property.1 _ _
  · intro d f
    change z.val (lift q p (d • f)) = _
    rw [map_smul]
    exact z.property.2.1 _ _
  · intro f h
    apply z.property.2.2.1 (lift q p f)
    intro l hl hs
    have len : (l.map p).length = q+1 := by simp [hl]
    change normalize (q+1) f (l.map p) = 0
    rw [normalize_congr _ _ len f 0, map_zero]
    · rfl
    intro t ht ord ts
    apply h t ht
    apply on_face c (hp _ (tuple_face l hl hs)) ht ord
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (ts hx)
    exact mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,rfl⟩
  · intro hq f
    refine (test_eq z (lift q p (delta f)) (delta (fun t => normalize q f (t.map p))) ?_).trans
      (z.property.2.2.2 hq _)
    intro l hl _
    rw [delta_map]
    exact normalize_delta q f _ (by simp [hl])

end
end Rips.Lower.Ordered
