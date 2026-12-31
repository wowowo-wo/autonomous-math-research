import RootedBallCounts.Radii

namespace RootedBallCounts
namespace Distances
open Finset

variable {V : Type*} (G : Distances V)

/-- Rooted median data at one selected point. -/
structure Hub (s : ℕ) (p : V) where
  a : V
  b : V
  c : V
  k : ℕ
  weight : k = 5 ∨ k = 9
  ab : G.d a b ≤ 10*s
  bc : G.d b c ≤ 10*s
  ac : G.d a c ≤ 10*s
  opt : G.Best k a b c p
  far : ∀ y, G.Best k a b c y →
    s ≤ 100000 * G.d y a ∧ s ≤ 100000 * G.d y b ∧ s ≤ 100000 * G.d y c

variable {G} {s : ℕ} {p : V}

theorem Eligible.hub (h : G.Eligible s p) : Nonempty (G.Hub s p) := by
  obtain ⟨a,b,c,k,hk,ab,bc,ac,opt,far⟩ := h
  exact ⟨⟨a,b,c,k,hk,ab,bc,ac,opt,far⟩⟩

namespace Hub

variable (m : G.Hub s p)

theorem close {x : V} (hx : G.Best m.k m.a m.b m.c x) :
    G.d x m.a ≤ 40*s := by
  have h := hx m.a
  unfold cost at h
  rw [G.self] at h
  have hab := m.ab
  have hac := m.ac
  rcases m.weight with hk | hk <;> rw [hk] at h <;> omega

variable [Fintype V]

noncomputable def dist (x : V) := G.atBest m.k m.a m.b m.c x

theorem nearest (x : V) : G.NearBest m.k m.a m.b m.c x (m.dist x) :=
  (G.has_near m.k m.a m.b m.c x).choose_spec

theorem le_root (x : V) : m.dist x ≤ G.d x p := (m.nearest x).2 _ m.opt

theorem root_le (x : V) : G.d p x ≤ 80*s + m.dist x := by
  obtain ⟨y,hy,eq⟩ := (m.nearest x).1
  have hp := m.close m.opt
  have h := m.close hy
  have h₁ := G.tri p m.a y
  have h₂ := G.tri p y x
  rw [G.symm m.a y] at h₁
  rw [G.symm y x] at h₂
  omega

theorem lip (x y : V) : m.dist x ≤ m.dist y + G.d x y := by
  obtain ⟨z,hz,eq⟩ := (m.nearest y).1
  have h := (m.nearest x).2 _ hz
  have := G.tri x y z
  omega

end Hub

variable (G) [Fintype V]

/-- A sparse family of rooted charts of each kind, covering at minimal
radius. The second family has absolute overlap at maximal radius plus one. -/
theorem centers (geo : G.Geodesic) (s : ℕ) (hs : 10^7 ≤ s) :
    ∃ A B : Finset V,
      A.card ≤ budget (Fintype.card V) s ∧ B.card ≤ budget (Fintype.card V) s ∧
      (∀ p ∈ A, G.Eligible s p) ∧
      (∀ x, (∃ p ∈ A, G.d p x ≤ 150*s) ∨ (∃ p ∈ B, G.d p x ≤ s)) ∧
      ∀ x, (B.filter (fun p => G.d p x ≤ 2*s+1)).card ≤
        starBound 600001 (600001*3+1) := by
  classical
  let U := univ.filter (G.Eligible s)
  obtain ⟨A,sub,sep,cover⟩ := G.net U (50*s-1)
  let F := univ.filter (fun x => ∀ p ∈ A, 150*s < G.d p x)
  obtain ⟨B,sub',sep',cover'⟩ := G.net F (s-1)
  refine ⟨A,B,G.sparse_budget geo (by omega) ?_,G.sparse_budget geo (by omega) ?_,
    fun _ hp => (mem_filter.mp (sub hp)).2,?_,?_⟩
  · intro x hx y hy ne
    have := sep x hx y hy ne
    omega
  · intro x hx y hy ne
    have := sep' x hx y hy ne
    omega
  · intro x
    by_cases h : ∃ p ∈ A, G.d p x ≤ 150*s
    · exact Or.inl h
    push Not at h
    obtain ⟨p,hp,d⟩ := cover' x (mem_filter.mpr ⟨mem_univ x,h⟩)
    exact Or.inr ⟨p,hp,by omega⟩
  · intro x
    apply G.packing geo s hs
    · intro p hp y hy
      obtain ⟨a,ha,e⟩ := cover y (mem_filter.mpr ⟨mem_univ _,hy⟩)
      have h := (mem_filter.mp (sub' (mem_filter.mp hp).1)).2 a ha
      have t := G.tri a y p
      rw [G.symm y p] at t
      omega
    · intro p hp y hy ne
      obtain ⟨h₁,d₁⟩ := mem_filter.mp hp
      obtain ⟨h₂,d₂⟩ := mem_filter.mp hy
      have l := sep' p h₁ y h₂ ne
      have t := G.tri p x y
      rw [G.symm x y] at t
      omega

end Distances
end RootedBallCounts
