module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06925.Defs
public import Papers.arxiv_2207_06925.FlowPolytope
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cube Flow Polytope Example

Formalization of Section 4 (`EX_TOWARDS_A_CUBE`, `fig_towards_a_cube`) of Jean-Paul Doignon
and Kota Saito, *Adjacencies on random ordering polytopes and flow polytopes*
(`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».CubeNode`, `Papers.«arxiv-2207.06925».cubeDigraph`,
  `Papers.«arxiv-2207.06925».cubeSource`, `Papers.«arxiv-2207.06925».cubeSink`,
  `Papers.«arxiv-2207.06925».cubeCoordArc`, `Papers.«arxiv-2207.06925».cubeProj`,
  `Papers.«arxiv-2207.06925».cubeLift`, `Papers.«arxiv-2207.06925».cubePath`:
  the `d`-stage diamond-chain network, its coordinate projection/lifting maps, and its `s`–`t`
  paths.
- `Papers.«arxiv-2207.06925».affineDim_flowPolytope_cubeDigraph`,
  `Papers.«arxiv-2207.06925».card_extremePoints_cubeDigraph`,
  `Papers.«arxiv-2207.06925».vertexGraph_cubeDigraph_iso_hypercube`,
  `Papers.«arxiv-2207.06925».diam_vertexGraph_cubeDigraph`,
  `Papers.«arxiv-2207.06925».combinatorialPolytope_cubeDigraph`: the flow polytope of
  `cubeDigraph d` (`d ≥ 1`) is an affinely embedded `d`-dimensional `0/1`-cube with `2^d`
  vertices, hypercube adjacency graph, diameter `d`, and the Naddef–Pulleyblank property.

## Source correspondence

- `fig_towards_a_cube`, `EX_TOWARDS_A_CUBE`: `CubeNode`, `cubeDigraph`, `cubeCoordArc`,
  `cubeProj_image_flowPolytope`, `affineDim_flowPolytope_cubeDigraph`,
  `card_extremePoints_cubeDigraph`, `isAdjacentVertices_cubeDigraph_iff`,
  `diam_vertexGraph_cubeDigraph`, `combinatorialPolytope_cubeDigraph`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Auxiliary `netOutflow` expansion and affine-dimension transfer -/

section Helpers

variable {N : Type*}

private lemma netOutflow_zero [Fintype N] {D : Digraph N} (v : N) :
    netOutflow (0 : Arc D → ℝ) v = 0 := by
  rw [show (0 : Arc D → ℝ) = (0 : ℝ) • (0 : Arc D → ℝ) from by ext; simp, netOutflow_smul, zero_mul]

private lemma netOutflow_sum [Fintype N] {D : Digraph N} {ι : Type*} (S : Finset ι)
    (f : ι → Arc D → ℝ) (v : N) :
    netOutflow (∑ i ∈ S, f i) v = ∑ i ∈ S, netOutflow (f i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [netOutflow_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, netOutflow_add, ih]

private lemma netOutflow_eq_sum_sub_sum [Fintype N] [DecidableEq N] {D : Digraph N}
    [Fintype (Arc D)] (x : Arc D → ℝ) (v : N) :
    netOutflow x v = (∑ a : Arc D, if a.1.1 = v then x a else 0) -
      (∑ a : Arc D, if a.1.2 = v then x a else 0) := by
  classical
  have hx : x = ∑ a : Arc D, x a • charVec ({a} : Set (Arc D)) := by
    ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Set.mem_singleton_iff]
    rw [Finset.sum_eq_single b (fun a _ hab ↦ by simp [Ne.symm hab])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]; simp
  conv_lhs => rw [hx, netOutflow_sum]
  simp_rw [netOutflow_smul, netOutflow_charVec_singleton, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by
    by_cases h : a.1.1 = v <;> by_cases h' : a.1.2 = v <;> simp [h, h']

private lemma affineDim_image_of_injective_affine {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (f : E₁ →ᵃ[ℝ] E₂) (hf : Injective f.linear) (Q : Set E₁) :
    Convex.affineDim (f '' Q) = Convex.affineDim Q := by
  rw [Convex.affineDim_def, Convex.affineDim_def,
    show vectorSpan ℝ (f '' Q) = (vectorSpan ℝ Q).map f.linear from
      (f.map_vectorSpan (s := Q)).symm,
    show (vectorSpan ℝ Q).map f.linear = LinearMap.range (f.linear.domRestrict (vectorSpan ℝ Q))
      from by ext y; simp]
  exact LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext (hf (by simpa using h))

private lemma arcSetOfWalk_cast {N : Type*} {D : Digraph N} {u v w : N} (h : v = w)
    (p : ArrowWalk D.AdjHom u v) : arcSetOfWalk (h ▸ p) = arcSetOfWalk p := by subst h; rfl

end Helpers

/-! ### Cube network and cube flow polytope -/

section CubeNetwork

/-- The designated source `s` of `cubeDigraph d`. -/
def cubeSource (d : ℕ) : CubeNode d := .source
/-- The designated sink `t` of `cubeDigraph d`. -/
def cubeSink (d : ℕ) : CubeNode d := .sink
lemma cubeSource_def (d : ℕ) : cubeSource d = CubeNode.source := rfl
lemma cubeSink_def (d : ℕ) : cubeSink d = CubeNode.sink := rfl
theorem cubeSource_ne_cubeSink (d : ℕ) : cubeSource d ≠ cubeSink d := by intro h; cases h

/-- Branch node at stage `k` (`u_k` when `b = true`, `v_k` when `b = false`). -/
def cubeBranch {d : ℕ} (k : Fin d) (b : Bool) : CubeNode d := if b then .u k else .v k
lemma cubeBranch_def {d : ℕ} (k : Fin d) (b : Bool) :
    cubeBranch k b = (if b then CubeNode.u k else CubeNode.v k) := rfl

/-- Entry spine node before stage `k`: `s` for `k = 0`, and `w_{k-1}` for `k > 0`. -/
def cubeEntry {d : ℕ} (k : Fin d) : CubeNode d :=
  if hk : k.1 = 0 then .source else .w ⟨k.1 - 1, by omega⟩
lemma cubeEntry_def {d : ℕ} (k : Fin d) :
    cubeEntry k = (if hk : k.1 = 0 then CubeNode.source else CubeNode.w ⟨k.1 - 1, by omega⟩) :=
  rfl

/-- Exit spine node after stage `k`: `w_k` for `k + 1 < d`, and `t` for `k + 1 = d`. -/
def cubeExit {d : ℕ} (k : Fin d) : CubeNode d :=
  if hk : k.1 + 1 < d then .w ⟨k.1, by omega⟩ else .sink
lemma cubeExit_def {d : ℕ} (k : Fin d) :
    cubeExit k = (if hk : k.1 + 1 < d then CubeNode.w ⟨k.1, by omega⟩ else CubeNode.sink) := rfl

private def cubeLevel {d : ℕ} : CubeNode d → ℕ
  | .source => 0 | .u k => 2 * k.1 + 1 | .v k => 2 * k.1 + 1
  | .w j => 2 * j.1 + 2 | .sink => 2 * d

private lemma cubeLevel_entry {d : ℕ} (k : Fin d) : cubeLevel (cubeEntry k) = 2 * k.1 := by
  rw [cubeEntry_def]; split_ifs with hk <;> simp [cubeLevel, *]; omega
private lemma cubeLevel_branch {d : ℕ} (k : Fin d) (b : Bool) :
    cubeLevel (cubeBranch k b) = 2 * k.1 + 1 := by cases b <;> simp [cubeBranch_def, cubeLevel]
private lemma cubeLevel_exit {d : ℕ} (k : Fin d) : cubeLevel (cubeExit k) = 2 * k.1 + 2 := by
  rw [cubeExit_def]; split_ifs <;> simp [cubeLevel]; omega

private lemma cubeBranch_inj {d : ℕ} {k₁ k₂ : Fin d} {b₁ b₂ : Bool}
    (h : cubeBranch k₁ b₁ = cubeBranch k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> rw [cubeBranch_def, cubeBranch_def] at h
  · simp only [Bool.false_eq_true, ↓reduceIte, CubeNode.v.injEq] at h; exact ⟨h, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [↓reduceIte, CubeNode.u.injEq] at h; exact ⟨h, rfl⟩

private lemma cubeEntry_ne_cubeBranch {d : ℕ} (k₁ k₂ : Fin d) (b : Bool) :
    cubeEntry k₁ ≠ cubeBranch k₂ b := fun h ↦ by
  have hl := congrArg cubeLevel h; rw [cubeLevel_entry, cubeLevel_branch] at hl; omega

private lemma cubeExit_ne_cubeBranch {d : ℕ} (k₁ k₂ : Fin d) (b : Bool) :
    cubeExit k₁ ≠ cubeBranch k₂ b := fun h ↦ by
  have hl := congrArg cubeLevel h; rw [cubeLevel_exit, cubeLevel_branch] at hl; omega

/-- The `d`-stage diamond-chain digraph: for each stage `k : Fin d` and branch `b : Bool`, arcs
run from `cubeEntry k` to `cubeBranch k b` and from `cubeBranch k b` to `cubeExit k`. -/
def cubeDigraph (d : ℕ) : Digraph (CubeNode d) where
  Adj x y := ∃ (k : Fin d) (b : Bool),
    (x = cubeEntry k ∧ y = cubeBranch k b) ∨ (x = cubeBranch k b ∧ y = cubeExit k)
lemma cubeDigraph_def (d : ℕ) : cubeDigraph d = ⟨fun x y ↦ ∃ (k : Fin d) (b : Bool),
    (x = cubeEntry k ∧ y = cubeBranch k b) ∨ (x = cubeBranch k b ∧ y = cubeExit k)⟩ := rfl
@[simp, grind =] theorem cubeDigraph_adj (d : ℕ) (x y : CubeNode d) :
    (cubeDigraph d).Adj x y ↔ ∃ (k : Fin d) (b : Bool),
      (x = cubeEntry k ∧ y = cubeBranch k b) ∨ (x = cubeBranch k b ∧ y = cubeExit k) := .rfl

/-- `cubeDigraph d` is acyclic for every `d : ℕ`. -/
theorem cubeDigraph_isAcyclic (d : ℕ) : (cubeDigraph d).IsAcyclic := by
  have hlt : ∀ {x y : CubeNode d}, (cubeDigraph d).Adj x y → cubeLevel x < cubeLevel y := by
    rintro x y ⟨k, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [cubeLevel_entry, cubeLevel_branch]; omega
    · rw [cubeLevel_branch, cubeLevel_exit]; omega
  have htrans : ∀ {x y : CubeNode d}, Relation.TransGen (cubeDigraph d).Adj x y →
      cubeLevel x < cubeLevel y := fun hxy ↦ by
    induction hxy with | single hadj => exact hlt hadj | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact fun v hv ↦ lt_irrefl (cubeLevel v) (htrans hv)

/-- Entry arc of `cubeDigraph d` at stage `k` into branch `b`. -/
def cubeEntryArc {d : ℕ} (k : Fin d) (b : Bool) : Arc (cubeDigraph d) :=
  ⟨(cubeEntry k, cubeBranch k b), ⟨k, b, Or.inl ⟨rfl, rfl⟩⟩⟩
/-- Exit arc of `cubeDigraph d` at stage `k` out of branch `b`. -/
def cubeExitArc {d : ℕ} (k : Fin d) (b : Bool) : Arc (cubeDigraph d) :=
  ⟨(cubeBranch k b, cubeExit k), ⟨k, b, Or.inr ⟨rfl, rfl⟩⟩⟩
/-- Coordinate arc `(u_{k+1}, w_{k+1})` (for `k + 1 < d`) or `(u_d, t)` (for `k + 1 = d`). -/
def cubeCoordArc {d : ℕ} (k : Fin d) : Arc (cubeDigraph d) := cubeExitArc k true

lemma cubeEntryArc_def {d : ℕ} (k : Fin d) (b : Bool) :
    cubeEntryArc k b = ⟨(cubeEntry k, cubeBranch k b), ⟨k, b, Or.inl ⟨rfl, rfl⟩⟩⟩ := rfl
lemma cubeExitArc_def {d : ℕ} (k : Fin d) (b : Bool) :
    cubeExitArc k b = ⟨(cubeBranch k b, cubeExit k), ⟨k, b, Or.inr ⟨rfl, rfl⟩⟩⟩ := rfl
lemma cubeCoordArc_def {d : ℕ} (k : Fin d) : cubeCoordArc k = cubeExitArc k true := rfl

private lemma cubeEntryArc_inj {d : ℕ} {k₁ k₂ : Fin d} {b₁ b₂ : Bool}
    (h : cubeEntryArc k₁ b₁ = cubeEntryArc k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ :=
  cubeBranch_inj (congrArg (fun a : Arc (cubeDigraph d) ↦ a.1.2) h)
private lemma cubeExitArc_inj {d : ℕ} {k₁ k₂ : Fin d} {b₁ b₂ : Bool}
    (h : cubeExitArc k₁ b₁ = cubeExitArc k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ :=
  cubeBranch_inj (congrArg (fun a : Arc (cubeDigraph d) ↦ a.1.1) h)
private lemma cubeEntryArc_ne_cubeExitArc {d : ℕ} (k₁ k₂ : Fin d) (b₁ b₂ : Bool) :
    cubeEntryArc k₁ b₁ ≠ cubeExitArc k₂ b₂ := fun h ↦
  cubeEntry_ne_cubeBranch k₁ k₂ b₂ (congrArg (fun a : Arc (cubeDigraph d) ↦ a.1.1) h)

/-- Enumeration of the `4d` arcs of `cubeDigraph d`: `false` selects `cubeEntryArc`, `true`
selects `cubeExitArc`. -/
noncomputable def cubeArcEquiv (d : ℕ) : Bool × Fin d × Bool ≃ Arc (cubeDigraph d) :=
  Equiv.ofBijective
    (fun p ↦ if p.1 then cubeExitArc p.2.1 p.2.2 else cubeEntryArc p.2.1 p.2.2)
    ⟨by
      rintro ⟨s₁, k₁, b₁⟩ ⟨s₂, k₂, b₂⟩ h; cases s₁ <;> cases s₂
      · obtain ⟨rfl, rfl⟩ := cubeEntryArc_inj h; rfl
      · exact absurd h (cubeEntryArc_ne_cubeExitArc k₁ k₂ b₁ b₂)
      · exact absurd h.symm (cubeEntryArc_ne_cubeExitArc k₂ k₁ b₂ b₁)
      · obtain ⟨rfl, rfl⟩ := cubeExitArc_inj h; rfl,
     by
      rintro ⟨⟨x, y⟩, k, b, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · exact ⟨⟨false, k, b⟩, Subtype.ext (Prod.ext hx.symm hy.symm)⟩
      · exact ⟨⟨true, k, b⟩, Subtype.ext (Prod.ext hx.symm hy.symm)⟩⟩

@[simp] private lemma cubeArcEquiv_false {d : ℕ} (k : Fin d) (b : Bool) :
    cubeArcEquiv d (false, k, b) = cubeEntryArc k b := rfl
@[simp] private lemma cubeArcEquiv_true {d : ℕ} (k : Fin d) (b : Bool) :
    cubeArcEquiv d (true, k, b) = cubeExitArc k b := rfl

private lemma sum_arc_cubeDigraph {d : ℕ} [Fintype (Arc (cubeDigraph d))]
    (f : Arc (cubeDigraph d) → ℝ) :
    ∑ a : Arc (cubeDigraph d), f a = ∑ k : Fin d, (f (cubeEntryArc k true) +
      f (cubeEntryArc k false) + f (cubeExitArc k true) + f (cubeExitArc k false)) := by
  rw [← (cubeArcEquiv d).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [cubeArcEquiv_true, cubeArcEquiv_false, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma netOutflow_cubeDigraph_eq {d : ℕ} (x : Arc (cubeDigraph d) → ℝ) (v : CubeNode d) :
    netOutflow x v = ∑ k : Fin d,
      ((if cubeEntry k = v then x (cubeEntryArc k true) + x (cubeEntryArc k false) else 0) +
       (if cubeBranch k true = v then x (cubeExitArc k true) - x (cubeEntryArc k true) else 0) +
       (if cubeBranch k false = v then x (cubeExitArc k false) - x (cubeEntryArc k false) else 0) -
       (if cubeExit k = v then x (cubeExitArc k true) + x (cubeExitArc k false) else 0)) := by
  classical
  let _ : Fintype (Arc (cubeDigraph d)) := Fintype.ofFinite _
  rw [netOutflow_eq_sum_sub_sum, sum_arc_cubeDigraph, sum_arc_cubeDigraph,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [cubeEntryArc_def, cubeExitArc_def]
  by_cases h1 : cubeEntry k = v <;> by_cases h2 : cubeBranch k true = v <;>
    by_cases h3 : cubeBranch k false = v <;> by_cases h4 : cubeExit k = v <;>
    simp [h1, h2, h3, h4] <;> ring

private lemma netOutflow_cubeDigraph_source {d : ℕ} (hd : 1 ≤ d) (x : Arc (cubeDigraph d) → ℝ) :
    netOutflow x (cubeSource d) =
      x (cubeEntryArc ⟨0, hd⟩ true) + x (cubeEntryArc ⟨0, hd⟩ false) := by
  rw [netOutflow_cubeDigraph_eq, Finset.sum_eq_single ⟨0, hd⟩]
  · have h4 : cubeExit ⟨0, hd⟩ ≠ CubeNode.source := fun h ↦ by
      have hl := congrArg cubeLevel h; rw [cubeLevel_exit] at hl
      simp only [cubeLevel] at hl; omega
    simp [cubeEntry_def, cubeSource_def, cubeBranch_def, h4]
  · intro k _ hk
    have h1 : cubeEntry k ≠ CubeNode.source := fun h ↦ by
      have hl := congrArg cubeLevel h; rw [cubeLevel_entry] at hl
      change 2 * k.1 = cubeLevel CubeNode.source at hl
      simp only [cubeLevel] at hl
      exact hk (Fin.ext (by dsimp; omega))
    have h4 : cubeExit k ≠ CubeNode.source := fun h ↦ by
      have hl := congrArg cubeLevel h; rw [cubeLevel_exit] at hl
      change 2 * k.1 + 2 = cubeLevel CubeNode.source at hl
      simp only [cubeLevel] at hl; omega
    simp [h1, h4, cubeBranch_def, cubeSource_def]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma netOutflow_cubeDigraph_branch {d : ℕ} (x : Arc (cubeDigraph d) → ℝ)
    (k₀ : Fin d) (b₀ : Bool) :
    netOutflow x (cubeBranch k₀ b₀) = x (cubeExitArc k₀ b₀) - x (cubeEntryArc k₀ b₀) := by
  rw [netOutflow_cubeDigraph_eq, Finset.sum_eq_single k₀]
  · have h1 := cubeEntry_ne_cubeBranch k₀ k₀ b₀; have h4 := cubeExit_ne_cubeBranch k₀ k₀ b₀
    cases b₀
    · simp [cubeBranch_def] at h1 h4 ⊢; simp [h1, h4]
    · simp [cubeBranch_def] at h1 h4 ⊢; simp [h1, h4]
  · intro k _ hk
    have h1 := cubeEntry_ne_cubeBranch k k₀ b₀; have h4 := cubeExit_ne_cubeBranch k k₀ b₀
    have h2 : cubeBranch k true ≠ cubeBranch k₀ b₀ := fun h ↦ hk (cubeBranch_inj h).1
    have h3 : cubeBranch k false ≠ cubeBranch k₀ b₀ := fun h ↦ hk (cubeBranch_inj h).1
    simp [h1, h2, h3, h4]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma netOutflow_cubeDigraph_w {d : ℕ} (x : Arc (cubeDigraph d) → ℝ) (j : Fin (d - 1)) :
    let k₁ : Fin d := ⟨j.1, by omega⟩; let k₂ : Fin d := ⟨j.1 + 1, by omega⟩
    netOutflow x (CubeNode.w j) = (x (cubeEntryArc k₂ true) + x (cubeEntryArc k₂ false)) -
      (x (cubeExitArc k₁ true) + x (cubeExitArc k₁ false)) := by
  let k₁ : Fin d := ⟨j.1, by omega⟩; let k₂ : Fin d := ⟨j.1 + 1, by omega⟩
  rw [netOutflow_cubeDigraph_eq]
  simp only [show ∀ k : Fin d, cubeBranch k true ≠ CubeNode.w j by simp [cubeBranch_def],
    show ∀ k : Fin d, cubeBranch k false ≠ CubeNode.w j by simp [cubeBranch_def],
    ↓reduceIte, add_zero, Finset.sum_sub_distrib]
  have hs1 : (∑ k : Fin d, if cubeEntry k = CubeNode.w j then
      x (cubeEntryArc k true) + x (cubeEntryArc k false) else 0) =
      x (cubeEntryArc k₂ true) + x (cubeEntryArc k₂ false) := by
    rw [Finset.sum_eq_single k₂]
    · simp [cubeEntry_def, k₂]
    · intro k _ hk; have hne : cubeEntry k ≠ CubeNode.w j := fun h ↦ by
        have hl := congrArg cubeLevel h; rw [cubeLevel_entry] at hl
        simp only [cubeLevel] at hl; exact hk (Fin.ext (by dsimp [k₂]; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : (∑ k : Fin d, if cubeExit k = CubeNode.w j then
      x (cubeExitArc k true) + x (cubeExitArc k false) else 0) =
      x (cubeExitArc k₁ true) + x (cubeExitArc k₁ false) := by
    rw [Finset.sum_eq_single k₁]
    · simp [cubeExit_def, show k₁.1 + 1 < d by dsimp [k₁]; omega, k₁]
    · intro k _ hk; have hne : cubeExit k ≠ CubeNode.w j := fun h ↦ by
        have hl := congrArg cubeLevel h; rw [cubeLevel_exit] at hl
        simp only [cubeLevel] at hl; exact hk (Fin.ext (by dsimp [k₁]; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs1, hs2]

/-- The unit `d`-dimensional cube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
lemma unitCube_def (d : ℕ) : unitCube d = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := rfl

/-- Projection from `ℝ^{A(cubeDigraph d)}` onto `ℝ^d` reading off the coordinates
`x(u_1, w_1), ..., x(u_{d-1}, w_{d-1}), x(u_d, t)`. -/
def cubeProj (d : ℕ) : (Arc (cubeDigraph d) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x k := x (cubeCoordArc k); map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma cubeProj_apply {d : ℕ} (x : Arc (cubeDigraph d) → ℝ) (k : Fin d) :
    cubeProj d x k = x (cubeCoordArc k) := rfl

/-- Affine embedding from `ℝ^d` into `ℝ^{A(cubeDigraph d)}` assigning `t_k` to the `u`-arcs at
stage `k` and `1 - t_k` to the `v`-arcs at stage `k`. -/
noncomputable def cubeLift (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] (Arc (cubeDigraph d) → ℝ) where
  toFun t a := let p := (cubeArcEquiv d).symm a; if p.2.2 then t p.2.1 else 1 - t p.2.1
  linear :=
    { toFun := fun t a ↦ let p := (cubeArcEquiv d).symm a; if p.2.2 then t p.2.1 else -t p.2.1
      map_add' := fun _ _ ↦ by ext a; dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_vadd' _ _ := by
    ext a; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> ring

@[simp] theorem cubeLift_apply_cubeEntryArc {d : ℕ} (t : Fin d → ℝ) (k : Fin d) (b : Bool) :
    cubeLift d t (cubeEntryArc k b) = if b then t k else 1 - t k := by
  have heq : (cubeArcEquiv d).symm (cubeEntryArc k b) = (false, k, b) :=
    (cubeArcEquiv d).symm_apply_eq.mpr rfl
  dsimp only [cubeLift, AffineMap.coe_mk]; rw [heq]

@[simp] theorem cubeLift_apply_cubeExitArc {d : ℕ} (t : Fin d → ℝ) (k : Fin d) (b : Bool) :
    cubeLift d t (cubeExitArc k b) = if b then t k else 1 - t k := by
  have heq : (cubeArcEquiv d).symm (cubeExitArc k b) = (true, k, b) :=
    (cubeArcEquiv d).symm_apply_eq.mpr rfl
  dsimp only [cubeLift, AffineMap.coe_mk]; rw [heq]

@[simp] theorem cubeProj_cubeLift (d : ℕ) (t : Fin d → ℝ) : cubeProj d (cubeLift d t) = t := by
  ext k; simp [cubeProj_apply, cubeCoordArc_def]

private lemma cubeLift_linear_injective (d : ℕ) : Injective (cubeLift d).linear := by
  intro t₁ t₂ h; ext k; have h1 := congrFun h (cubeCoordArc k)
  have heq : (cubeArcEquiv d).symm (cubeCoordArc k) = (true, k, true) :=
    (cubeArcEquiv d).symm_apply_eq.mpr rfl
  dsimp only [cubeLift, LinearMap.coe_mk, AddHom.coe_mk] at h1; rw [heq] at h1; simpa using h1

private lemma cubeBranch_ne_source_sink {d : ℕ} (k : Fin d) (b : Bool) :
    cubeBranch k b ≠ cubeSource d ∧ cubeBranch k b ≠ cubeSink d := by
  cases b <;> simp [cubeBranch_def, cubeSource_def, cubeSink_def]

theorem mem_flowPolytope_cubeDigraph_iff {d : ℕ} (hd : 1 ≤ d)
    (x : Arc (cubeDigraph d) → ℝ) :
    x ∈ flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d) ↔
      cubeProj d x ∈ unitCube d ∧ x = cubeLift d (cubeProj d x) := by
  constructor
  · intro hx; rw [flowPolytope_def] at hx; obtain ⟨hx_nn, hx_cons, hx_src⟩ := hx
    have hbranch (k : Fin d) (b : Bool) : x (cubeEntryArc k b) = x (cubeExitArc k b) := by
      have hn := hx_cons (cubeBranch k b) (cubeBranch_ne_source_sink k b).1
        (cubeBranch_ne_source_sink k b).2
      rw [netOutflow_cubeDigraph_branch] at hn; linarith
    have hstage : ∀ (m : ℕ) (hm : m < d),
        x (cubeExitArc ⟨m, hm⟩ true) + x (cubeExitArc ⟨m, hm⟩ false) = 1 := by
      intro m hm; induction m with
      | zero => rw [netOutflow_cubeDigraph_source hd] at hx_src
                rw [← hbranch ⟨0, hm⟩ true, ← hbranch ⟨0, hm⟩ false]; exact hx_src
      | succ m ih =>
        let j : Fin (d - 1) := ⟨m, by omega⟩
        have hw := hx_cons (CubeNode.w j) (by simp [cubeSource_def]) (by simp [cubeSink_def])
        rw [netOutflow_cubeDigraph_w] at hw; have ih' := ih (by omega)
        have h1 := hbranch ⟨m + 1, hm⟩ true; have h2 := hbranch ⟨m + 1, hm⟩ false; linarith
    have heq : x = cubeLift d (cubeProj d x) := by
      ext a; obtain ⟨⟨s, k, b⟩, rfl⟩ := (cubeArcEquiv d).surjective a; have hs := hstage k.1 k.2
      cases s
      · rw [cubeArcEquiv_false, cubeLift_apply_cubeEntryArc]; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, cubeProj_apply, cubeCoordArc_def]
          rw [hbranch k false]; linarith
        · simp only [↓reduceIte, cubeProj_apply, cubeCoordArc_def, hbranch k true]
      · rw [cubeArcEquiv_true, cubeLift_apply_cubeExitArc]; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, cubeProj_apply, cubeCoordArc_def]; linarith
        · simp only [↓reduceIte, cubeProj_apply, cubeCoordArc_def]
    refine ⟨fun k _ ↦ ?_, heq⟩
    simp only [Set.mem_Icc, cubeProj_apply, cubeCoordArc_def]
    exact ⟨hx_nn (cubeExitArc k true), by linarith [hx_nn (cubeExitArc k false), hstage k.1 k.2]⟩
  · rintro ⟨hmem, hxeq⟩; rw [hxeq, flowPolytope_def]; refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
    · obtain ⟨⟨s, k, b⟩, rfl⟩ := (cubeArcEquiv d).surjective a
      have hk := hmem k (Set.mem_univ k); simp only [Set.mem_Icc] at hk
      cases s
      · rw [cubeArcEquiv_false, cubeLift_apply_cubeEntryArc]; cases b <;> simp <;> linarith
      · rw [cubeArcEquiv_true, cubeLift_apply_cubeExitArc]; cases b <;> simp <;> linarith
    · cases v with
      | source => exact absurd rfl hvs | sink => exact absurd rfl hvt
      | u k => change netOutflow (cubeLift d (cubeProj d x)) (cubeBranch k true) = 0
               rw [netOutflow_cubeDigraph_branch]; simp
      | v k => change netOutflow (cubeLift d (cubeProj d x)) (cubeBranch k false) = 0
               rw [netOutflow_cubeDigraph_branch]; simp
      | w j => rw [netOutflow_cubeDigraph_w]; simp
    · rw [netOutflow_cubeDigraph_source hd]; simp

/-- At `d = 0`, `cubeDigraph 0` has no arcs and an empty flow polytope. -/
theorem flowPolytope_cubeDigraph_zero :
    flowPolytope (cubeDigraph 0) (cubeSource 0) (cubeSink 0) = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  rw [flowPolytope_def] at hx; have hs := hx.2.2
  rw [netOutflow_cubeDigraph_eq, Finset.univ_eq_empty, Finset.sum_empty] at hs; norm_num at hs

theorem cubeLift_image_unitCube {d : ℕ} (hd : 1 ≤ d) :
    cubeLift d '' unitCube d = flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d) := by
  ext x; refine ⟨by rintro ⟨t, ht, rfl⟩; rw [mem_flowPolytope_cubeDigraph_iff hd,
    cubeProj_cubeLift]; exact ⟨ht, rfl⟩,
    fun hx ↦ let h := (mem_flowPolytope_cubeDigraph_iff hd x).mp hx; ⟨cubeProj d x, h.1, h.2.symm⟩⟩

theorem cubeProj_image_flowPolytope {d : ℕ} (hd : 1 ≤ d) :
    cubeProj d '' flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d) = unitCube d := by
  rw [← cubeLift_image_unitCube hd, Set.image_image]; ext t; simp

theorem affineDim_unitCube (d : ℕ) : Convex.affineDim (unitCube d) = d := by
  let e : Fin d → (Fin d → ℝ) := fun i ↦ Pi.single i (1 : ℝ)
  have hspan : vectorSpan ℝ (unitCube d) = Submodule.span ℝ (Set.range e) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, -, y, -, rfl⟩
      have hdec : x -ᵥ y = ∑ i : Fin d, (x i - y i) • e i := by
        ext j; simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          e, Pi.single_apply]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
      change x -ᵥ y ∈ Submodule.span ℝ (Set.range e); rw [hdec]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have h0 : (0 : Fin d → ℝ) ∈ unitCube d := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
      have he : e i ∈ unitCube d := fun j _ ↦ by
        rcases eq_or_ne j i with rfl | hji <;> [simp [e]; simp [e, hji]]
      simpa [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ he h0
  rw [Convex.affineDim_def, hspan,
    finrank_span_eq_card (Pi.linearIndependent_single_one (Fin d) ℝ), Fintype.card_fin]

/-- For `1 ≤ d`, the flow polytope of `cubeDigraph d` has affine dimension `d`. -/
theorem affineDim_flowPolytope_cubeDigraph {d : ℕ} (hd : 1 ≤ d) :
    Convex.affineDim (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)) = d := by
  rw [← cubeLift_image_unitCube hd,
    affineDim_image_of_injective_affine (cubeLift d) (cubeLift_linear_injective d),
    affineDim_unitCube]

/-- The canonical `s`–`t` path in `cubeDigraph d` corresponding to `b : Fin d → Bool`. -/
def cubePath (d : ℕ) (b : Fin d → Bool) : Set (Arc (cubeDigraph d)) :=
  {a | ∃ k : Fin d, a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k)}
lemma cubePath_def (d : ℕ) (b : Fin d → Bool) :
    cubePath d b = {a | ∃ k : Fin d, a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k)} := rfl
@[simp, grind =] theorem mem_cubePath_iff (d : ℕ) (b : Fin d → Bool)
    (a : Arc (cubeDigraph d)) :
    a ∈ cubePath d b ↔ ∃ k : Fin d, a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k) := .rfl

private def cubeSpine (d m : ℕ) : CubeNode d :=
  if hm : m < d then cubeEntry ⟨m, hm⟩ else cubeSink d

private lemma exists_walk_cubeSpine {d : ℕ} (hd : 1 ≤ d) (b : Fin d → Bool) :
    ∀ (m : ℕ), m ≤ d → ∃ w : ArrowWalk (cubeDigraph d).AdjHom (cubeSource d) (cubeSpine d m),
      arcSetOfWalk w = {a | ∃ k : Fin d, k.1 < m ∧
        (a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k))}
  | 0, _ => by
    have h0 : cubeSource d = cubeSpine d 0 := by
      simp [cubeSpine, show 0 < d by omega, cubeEntry_def, cubeSource_def]
    refine ⟨h0 ▸ ArrowWalk.nil (cubeSource d), ?_⟩
    rw [arcSetOfWalk_cast h0, arcSetOfWalk_nil]; ext a; simp
  | m + 1, hm => by
    have hm' : m < d := by omega
    let k : Fin d := ⟨m, hm'⟩
    obtain ⟨w, hw⟩ := exists_walk_cubeSpine hd b m hm'.le
    have hs : cubeSpine d m = cubeEntry k := by simp [cubeSpine, hm', k]
    have he : cubeExit k = cubeSpine d (m + 1) := by
      rw [cubeExit_def, cubeSpine]; by_cases h1 : k.1 + 1 < d
      · simp [h1, cubeEntry_def, k]
      · have h2 : ¬ (m + 1 < d) := h1; simp [h1, h2, cubeSink_def]
    let w' : ArrowWalk (cubeDigraph d).AdjHom (cubeSource d) (cubeSpine d (m + 1)) :=
      he ▸ (((hs ▸ w).cons ⟨⟨k, b k, Or.inl ⟨rfl, rfl⟩⟩⟩).cons ⟨⟨k, b k, Or.inr ⟨rfl, rfl⟩⟩⟩)
    refine ⟨w', ?_⟩
    have harc : arcSetOfWalk w' =
        insert (cubeExitArc k (b k)) (insert (cubeEntryArc k (b k)) (arcSetOfWalk w)) := by
      dsimp only [w']; rw [arcSetOfWalk_cast he, arcSetOfWalk_cons, arcSetOfWalk_cons,
        arcSetOfWalk_cast hs]; rfl
    rw [harc, hw]; ext a; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨j, hj, hmem⟩ ↦ ?_⟩
    · rintro (rfl | rfl | ⟨j, hj, hmem⟩)
      · exact ⟨k, Nat.lt_succ_self m, Or.inr rfl⟩
      · exact ⟨k, Nat.lt_succ_self m, Or.inl rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inr (Or.inr ⟨j, hlt, hmem⟩)
      · obtain rfl : j = k := Fin.ext heq; exact hmem.elim (Or.inr ∘ Or.inl) Or.inl

/-- Every `cubePath d b` (`1 ≤ d`) is an `s`–`t` path of `cubeDigraph d`. -/
theorem isSTPath_cubePath {d : ℕ} (hd : 1 ≤ d) (b : Fin d → Bool) :
    IsSTPath (cubeDigraph d) (cubeSource d) (cubeSink d) (cubePath d b) := by
  obtain ⟨w, hw⟩ := exists_walk_cubeSpine hd b d le_rfl
  have hs : cubeSpine d d = cubeSink d := by simp [cubeSpine]
  have heq : arcSetOfWalk (hs ▸ w) = cubePath d b := by
    rw [arcSetOfWalk_cast hs, hw]; ext a; simp only [Set.mem_ofPred_eq, mem_cubePath_iff]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, k.2, hk⟩⟩
  rw [← heq]; exact isSTPath_arcSetOfWalk (cubeDigraph_isAcyclic d) (cubeSource_ne_cubeSink d) _

theorem charVec_cubePath (d : ℕ) (b : Fin d → Bool) :
    charVec (cubePath d b) = cubeLift d (fun k ↦ if b k then 1 else 0) := by
  ext a; obtain ⟨⟨s, k, b'⟩, rfl⟩ := (cubeArcEquiv d).surjective a; cases s
  · have hmem : cubeEntryArc k b' ∈ cubePath d b ↔ b' = b k := by
      constructor
      · rintro ⟨j, hj⟩; rcases hj with h | h
        · obtain ⟨rfl, h2⟩ := cubeEntryArc_inj h; exact h2
        · exact absurd h (cubeEntryArc_ne_cubeExitArc k j b' (b j))
      · exact fun h ↦ ⟨k, Or.inl (congrArg (cubeEntryArc k) h)⟩
    rw [cubeArcEquiv_false]; cases b' <;> cases hbk : b k <;> simp [charVec_apply, hmem, hbk]
  · have hmem : cubeExitArc k b' ∈ cubePath d b ↔ b' = b k := by
      constructor
      · rintro ⟨j, hj⟩; rcases hj with h | h
        · exact absurd h.symm (cubeEntryArc_ne_cubeExitArc j k (b j) b')
        · obtain ⟨rfl, h2⟩ := cubeExitArc_inj h; exact h2
      · exact fun h ↦ ⟨k, Or.inr (congrArg (cubeExitArc k) h)⟩
    rw [cubeArcEquiv_true]; cases b' <;> cases hbk : b k <;> simp [charVec_apply, hmem, hbk]

private lemma decide_charVec_cubeCoordArc (d : ℕ) (b : Fin d → Bool) (k : Fin d) :
    decide (charVec (cubePath d b) (cubeCoordArc k) = 1) = b k := by
  rw [charVec_cubePath d b, cubeCoordArc_def, cubeLift_apply_cubeExitArc]; cases b k <;> simp

theorem cubePath_injective (d : ℕ) : Injective (cubePath d) := fun b₁ b₂ h ↦ by
  ext k; rw [← decide_charVec_cubeCoordArc d b₁ k, ← decide_charVec_cubeCoordArc d b₂ k, h]

theorem isSTPath_cubeDigraph_iff {d : ℕ} (hd : 1 ≤ d) (P : Set (Arc (cubeDigraph d))) :
    IsSTPath (cubeDigraph d) (cubeSource d) (cubeSink d) P ↔
      ∃ b : Fin d → Bool, P = cubePath d b := by
  refine ⟨fun hP ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ isSTPath_cubePath hd b⟩
  classical
  let b : Fin d → Bool := fun k ↦ decide (cubeCoordArc k ∈ P)
  refine ⟨b, charVec_injective ?_⟩
  have hmem := (mem_flowPolytope_cubeDigraph_iff hd (charVec P)).mp (charVec_mem_flowPolytope hP)
  rw [charVec_cubePath d b, hmem.2]; congr 1; ext k; simp [cubeProj_apply, b, charVec_apply]

theorem card_extremePoints_cubeDigraph {d : ℕ} (hd : 1 ≤ d) :
    Nat.card ((flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)).extremePoints ℝ) =
      2 ^ d := by
  rw [thm_geometric_reformulation (cubeDigraph_isAcyclic d)]
  have e : (Fin d → Bool) ≃ {charVec P | (P : Set (Arc (cubeDigraph d)))
      (_ : IsSTPath (cubeDigraph d) (cubeSource d) (cubeSink d) P)} :=
    Equiv.ofBijective
      (fun b ↦ ⟨charVec (cubePath d b), cubePath d b, isSTPath_cubePath hd b, rfl⟩)
      ⟨fun _ _ h ↦ cubePath_injective d (charVec_injective (congrArg Subtype.val h)),
       fun ⟨_, P, hP, hx⟩ ↦ let ⟨b, hb⟩ := (isSTPath_cubeDigraph_iff hd P).mp hP
         ⟨b, Subtype.ext (hb ▸ hx)⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- The `d`-dimensional hypercube graph on `Fin d → Bool`, joining bitvectors at Hamming distance
`1`. -/
def hypercubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj b₁ b₂ := #{i : Fin d | b₁ i ≠ b₂ i} = 1
  symm := ⟨fun _ _ h ↦ by convert h using 2; ext; simp [ne_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

lemma hypercubeGraph_def (d : ℕ) : hypercubeGraph d = ⟨fun b₁ b₂ ↦ #{i : Fin d | b₁ i ≠ b₂ i} = 1,
    ⟨fun _ _ h ↦ by convert h using 2; ext; simp [ne_comm]⟩, ⟨fun _ h ↦ by simp at h⟩⟩ := rfl
@[simp, grind =] theorem hypercubeGraph_adj (d : ℕ) (b₁ b₂ : Fin d → Bool) :
    (hypercubeGraph d).Adj b₁ b₂ ↔ #{i : Fin d | b₁ i ≠ b₂ i} = 1 := .rfl

private lemma edist_hypercubeGraph (d : ℕ) (b₁ b₂ : Fin d → Bool) :
    (hypercubeGraph d).edist b₁ b₂ = (#{i : Fin d | b₁ i ≠ b₂ i} : ℕ∞) := by
  let hd (u v : Fin d → Bool) : ℕ := #{i : Fin d | u i ≠ v i}
  have hlower : ∀ (w : (hypercubeGraph d).Walk b₁ b₂), hd b₁ b₂ ≤ w.length := fun w ↦ by
    induction w with
    | nil => simp [hd]
    | @cons u v z huv _ ih =>
      have hsub : (Finset.univ.filter fun i ↦ u i ≠ z i) ⊆
          (Finset.univ.filter fun i ↦ u i ≠ v i) ∪ (Finset.univ.filter fun i ↦ v i ≠ z i) :=
        fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases heq : u i = v i <;> [exact Or.inr (heq ▸ hi); exact Or.inl heq]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hypercubeGraph_adj] at huv; change hd u z ≤ hd u v + hd v z at hle
      rw [show hd u v = 1 from huv] at hle; simp only [SimpleGraph.Walk.length_cons]; omega
  refine le_antisymm ?_ (le_iInf fun w ↦ by exact_mod_cast hlower w)
  suffices h : ∀ (n : ℕ) (u v : Fin d → Bool), hd u v = n → (hypercubeGraph d).edist u v ≤ n from
    h (hd b₁ b₂) b₁ b₂ rfl
  intro n; induction n with
  | zero =>
    intro u v h0; have heq : u = v := funext fun i ↦ by
      by_contra hne; have hp : 0 < hd u v :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩; omega
    subst heq; simp
  | succ n ih =>
    intro u v hn; obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < hd u v by omega)
    have hi₀_ne : u i₀ ≠ v i₀ := (Finset.mem_filter.mp hi₀).2
    let u' : Fin d → Bool := Function.update u i₀ (v i₀)
    have hadj : (hypercubeGraph d).Adj u u' := by
      rw [hypercubeGraph_adj, show (Finset.univ.filter fun i ↦ u i ≠ u' i) = {i₀} from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u',
          Function.update_apply]; by_cases hi : i = i₀ <;> simp [hi, hi₀_ne]]
      exact Finset.card_singleton i₀
    have hdu' : hd u' v = n := by
      have hfilt : (Finset.univ.filter fun i ↦ u i ≠ v i) =
          insert i₀ (Finset.univ.filter fun i ↦ u' i ≠ v i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u',
          Function.update_apply]; by_cases hi : i = i₀ <;> simp [hi, hi₀_ne]
      have hcard := Finset.card_insert_of_notMem
        (show i₀ ∉ Finset.univ.filter (fun i ↦ u' i ≠ v i) by simp [u'])
      rw [← hfilt] at hcard; dsimp only [hd] at hn ⊢; omega
    calc (hypercubeGraph d).edist u v
        ≤ (hypercubeGraph d).edist u u' + (hypercubeGraph d).edist u' v :=
          SimpleGraph.edist_triangle
      _ = 1 + (hypercubeGraph d).edist u' v := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      _ ≤ 1 + (n : ℕ∞) := add_le_add le_rfl (ih u' v hdu')
      _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; ring

theorem diam_hypercubeGraph (d : ℕ) : (hypercubeGraph d).diam = d := by
  have hediam : (hypercubeGraph d).ediam = (d : ℕ∞) := by
    refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun b₁ b₂ ↦ ?_) ?_
    · rw [edist_hypercubeGraph]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    · have hle := SimpleGraph.edist_le_ediam (G := hypercubeGraph d)
        (u := fun _ : Fin d ↦ false) (v := fun _ : Fin d ↦ true)
      rwa [edist_hypercubeGraph, show (#{i : Fin d | (fun _ ↦ false) i ≠ (fun _ ↦ true) i}) = d
        from by simp] at hle
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

private lemma arc_mem_cubePath_layer {d : ℕ} (b : Fin d → Bool)
    {a : Arc (cubeDigraph d)} (ha : a ∈ cubePath d b) :
    ∃ k : Fin d, (a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k)) ∧
      cubeLevel a.1.1 ≤ 2 * k.1 + 1 ∧ 2 * k.1 + 1 ≤ cubeLevel a.1.2 := by
  obtain ⟨k, rfl | rfl⟩ := ha
  · exact ⟨k, Or.inl rfl, by simp [cubeEntryArc_def, cubeLevel_entry],
      by simp [cubeEntryArc_def, cubeLevel_branch]⟩
  · exact ⟨k, Or.inr rfl, by simp [cubeExitArc_def, cubeLevel_branch],
      by simp [cubeExitArc_def, cubeLevel_exit]⟩

private lemma cubeLevel_le_of_reflTransGen {d : ℕ} {x y : CubeNode d}
    (h : Relation.ReflTransGen (cubeDigraph d).Adj x y) : cubeLevel x ≤ cubeLevel y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj _ =>
    rcases hadj with ⟨k, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have := cubeLevel_entry k; have := cubeLevel_branch k b; omega
    · have := cubeLevel_branch k b; have := cubeLevel_exit k; omega

private lemma reach_cubeExit_cubeEntry {d : ℕ} {i j : Fin d} (hij : i.1 < j.1) :
    Relation.ReflTransGen (cubeDigraph d).Adj (cubeExit i) (cubeEntry j) := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ j.1) (hle : i.1 + 1 ≤ m),
      Relation.ReflTransGen (cubeDigraph d).Adj (cubeExit i) (cubeEntry ⟨m, by omega⟩) from
    h j.1 le_rfl (by omega)
  intro m hm hle; induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hmi : m = i.1 := by omega
      rw [show cubeEntry ⟨m + 1, by omega⟩ = cubeExit i by
        simp [cubeEntry_def, cubeExit_def, show i.1 + 1 < d by omega, hmi]]
    · have hm1 : m < d := by omega
      have h1 : (cubeDigraph d).Adj (cubeEntry ⟨m, hm1⟩) (cubeBranch ⟨m, hm1⟩ true) :=
        ⟨⟨m, hm1⟩, true, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : (cubeDigraph d).Adj (cubeBranch ⟨m, hm1⟩ true) (cubeExit ⟨m, hm1⟩) :=
        ⟨⟨m, hm1⟩, true, Or.inr ⟨rfl, rfl⟩⟩
      have hlink : cubeExit ⟨m, hm1⟩ = cubeEntry ⟨m + 1, by omega⟩ := by
        simp [cubeExit_def, cubeEntry_def, show m + 1 < d by omega]
      exact ((ih (by omega) (by omega)).tail h1).tail (hlink ▸ h2)

private lemma pathAdjCond_cubePath_two_diff {d : ℕ} {b₁ b₂ : Fin d → Bool}
    (hcond : PathAdjCond (cubeDigraph d) (cubeSource d) (cubeSink d)
      (cubePath d b₁) (cubePath d b₂))
    {i j : Fin d} (hij : i.1 < j.1) (hi : b₁ i ≠ b₂ i) (hj : b₁ j ≠ b₂ j) : False := by
  have hid : i.1 + 1 < d := lt_of_le_of_lt hij j.2; let w : CubeNode d := cubeExit i
  have hw_in (b : Fin d → Bool) : ∃ a ∈ cubePath d b, a.1.1 = w ∨ a.1.2 = w :=
    ⟨cubeExitArc i (b i), ⟨i, Or.inr rfl⟩, Or.inr rfl⟩
  rcases hcond w (by simp [w, cubeExit_def, hid, cubeSource_def])
      (by simp [w, cubeExit_def, hid, cubeSink_def]) (hw_in b₁) (hw_in b₂) with hbef | haft
  · obtain ⟨k, hk⟩ := (hbef (cubeExitArc i (b₁ i)) Relation.ReflTransGen.refl).mp ⟨i, Or.inr rfl⟩
    rcases hk with h | h
    · exact cubeEntryArc_ne_cubeExitArc k i (b₂ k) (b₁ i) h.symm
    · obtain ⟨rfl, h2⟩ := cubeExitArc_inj h; exact hi h2
  · obtain ⟨k, hk⟩ :=
      (haft (cubeEntryArc j (b₁ j)) (reach_cubeExit_cubeEntry hij)).mp ⟨j, Or.inl rfl⟩
    rcases hk with h | h
    · obtain ⟨rfl, h2⟩ := cubeEntryArc_inj h; exact hj h2
    · exact cubeEntryArc_ne_cubeExitArc j k (b₁ j) (b₂ k) h

/-- Two vertices of `flowPolytope (cubeDigraph d)` (`1 ≤ d`) are adjacent if and only if their
parameter bitvectors differ in exactly one coordinate. -/
theorem isAdjacentVertices_cubeDigraph_iff {d : ℕ} (hd : 1 ≤ d) (b₁ b₂ : Fin d → Bool) :
    IsAdjacentVertices (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d))
      (charVec (cubePath d b₁)) (charVec (cubePath d b₂)) ↔ (hypercubeGraph d).Adj b₁ b₂ := by
  rw [hypercubeGraph_adj]; by_cases hbeq : b₁ = b₂
  · subst hbeq; exact ⟨fun h ↦ absurd rfl h.2.2.1, fun h ↦ by simp at h⟩
  have hpneq : cubePath d b₁ ≠ cubePath d b₂ := fun h ↦ hbeq (cubePath_injective d h)
  rw [prop_path_adj (cubeDigraph_isAcyclic d) (isSTPath_cubePath hd b₁)
    (isSTPath_cubePath hd b₂) hpneq]
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ b₁ i ≠ b₂ i
  have hSne : S.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have heq : b₁ = b₂ := funext fun i ↦ by
      by_contra hne
      have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hEmp] at him; exact Finset.notMem_empty i him
    exact hbeq heq
  constructor
  · intro hcond; by_contra hne1; change S.card ≠ 1 at hne1
    have hpos : 0 < S.card := hSne.card_pos
    have hgt1 : 1 < S.card := Nat.lt_of_le_of_ne hpos (Ne.symm hne1)
    obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hgt1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact pathAdjCond_cubePath_two_diff hcond hlt
        (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hjS).2
    · exact pathAdjCond_cubePath_two_diff hcond hgt
        (Finset.mem_filter.mp hjS).2 (Finset.mem_filter.mp hiS).2
  · intro hS1 v _ _ hvP hvQ; rw [Finset.card_eq_one] at hS1; obtain ⟨i₀, hi₀⟩ := hS1
    have hdiff_eq (i : Fin d) : b₁ i ≠ b₂ i ↔ i = i₀ := by
      have hm : i ∈ S ↔ i ∈ ({i₀} : Finset (Fin d)) := by rw [← hi₀]
      simpa [S] using hm
    obtain ⟨aP, haP, haPv⟩ := hvP; obtain ⟨aQ, haQ, haQv⟩ := hvQ
    have hk_ne_or : cubeLevel v < 2 * i₀.1 + 1 ∨ 2 * i₀.1 + 1 < cubeLevel v := by
      by_contra hnot; push Not at hnot; have hlev : cubeLevel v = 2 * i₀.1 + 1 := by omega
      have hv_branch : ∃ s : Bool, v = cubeBranch i₀ s := by
        cases v with
        | source => simp [cubeLevel] at hlev
        | sink => simp [cubeLevel] at hlev; omega
        | w j => simp [cubeLevel] at hlev; omega
        | u k => simp only [cubeLevel] at hlev; exact ⟨true, (Fin.ext (by omega) : k = i₀) ▸ rfl⟩
        | v k => simp only [cubeLevel] at hlev; exact ⟨false, (Fin.ext (by omega) : k = i₀) ▸ rfl⟩
      obtain ⟨s, rfl⟩ := hv_branch
      have hbs (b : Fin d → Bool) (a : Arc (cubeDigraph d)) (ha : a ∈ cubePath d b)
          (hav : a.1.1 = cubeBranch i₀ s ∨ a.1.2 = cubeBranch i₀ s) : s = b i₀ := by
        obtain ⟨k, rfl | rfl⟩ := ha
        · rcases hav with h | h
          · exact absurd h (cubeEntry_ne_cubeBranch k i₀ s)
          · obtain ⟨rfl, h2⟩ := cubeBranch_inj h; exact h2.symm
        · rcases hav with h | h
          · obtain ⟨rfl, h2⟩ := cubeBranch_inj h; exact h2.symm
          · exact absurd h (cubeExit_ne_cubeBranch k i₀ s)
      exact ((hdiff_eq i₀).mpr rfl) ((hbs b₁ aP haP haPv).symm.trans (hbs b₂ aQ haQ haQv))
    rcases hk_ne_or with hlt | hgt
    · left; intro a ha_le; have ha_lev := cubeLevel_le_of_reflTransGen ha_le
      have hagree (b : Fin d → Bool) : a ∈ cubePath d b ↔
          ∃ k : Fin d, k.1 < i₀.1 ∧ (a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k)) :=
        ⟨fun h ↦ let ⟨k, hk, _, h2⟩ := arc_mem_cubePath_layer b h; ⟨k, by omega, hk⟩,
         fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
      rw [hagree b₁, hagree b₂]; refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
      have hbk : b₁ k = b₂ k := by
        by_contra hne; exact absurd (congrArg Fin.val ((hdiff_eq k).mp hne)) (Nat.ne_of_lt hk)
      rw [hbk]
    · right; intro a ha_le; have ha_lev := cubeLevel_le_of_reflTransGen ha_le
      have hagree (b : Fin d → Bool) : a ∈ cubePath d b ↔
          ∃ k : Fin d, i₀.1 < k.1 ∧ (a = cubeEntryArc k (b k) ∨ a = cubeExitArc k (b k)) :=
        ⟨fun h ↦ let ⟨k, hk, h1, _⟩ := arc_mem_cubePath_layer b h; ⟨k, by omega, hk⟩,
         fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
      rw [hagree b₁, hagree b₂]; refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
      have hbk : b₁ k = b₂ k := by
        by_contra hne; exact absurd (congrArg Fin.val ((hdiff_eq k).mp hne)) (Nat.ne_of_gt hk)
      rw [hbk]

/-- Graph isomorphism between the vertex graph of `flowPolytope (cubeDigraph d)` (`1 ≤ d`) and
`hypercubeGraph d`. -/
noncomputable def vertexGraph_cubeDigraph_iso_hypercube {d : ℕ} (hd : 1 ≤ d) :
    vertexGraph (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)) ≃g hypercubeGraph d where
  toFun x k := decide (x.1 (cubeCoordArc k) = 1)
  invFun b := ⟨charVec (cubePath d b), by
    rw [thm_geometric_reformulation (cubeDigraph_isAcyclic d)]
    exact ⟨cubePath d b, isSTPath_cubePath hd b, rfl⟩⟩
  left_inv := fun ⟨_, hx⟩ ↦ by
    apply Subtype.ext; rw [thm_geometric_reformulation (cubeDigraph_isAcyclic d)] at hx
    obtain ⟨P, hP, rfl⟩ := hx; obtain ⟨b, rfl⟩ := (isSTPath_cubeDigraph_iff hd P).mp hP
    have heq : (fun k ↦ decide (charVec (cubePath d b) (cubeCoordArc k) = 1)) = b :=
      funext fun k ↦ decide_charVec_cubeCoordArc d b k
    change charVec (cubePath d (fun k ↦ decide (charVec (cubePath d b) (cubeCoordArc k) = 1))) =
      charVec (cubePath d b)
    rw [heq]
  right_inv b := by exact funext fun k ↦ decide_charVec_cubeCoordArc d b k
  map_rel_iff' := by
    intro ⟨_, hx⟩ ⟨_, hy⟩; rw [thm_geometric_reformulation (cubeDigraph_isAcyclic d)] at hx hy
    obtain ⟨Px, hPx, rfl⟩ := hx; obtain ⟨Py, hPy, rfl⟩ := hy
    obtain ⟨bx, rfl⟩ := (isSTPath_cubeDigraph_iff hd Px).mp hPx
    obtain ⟨by_, rfl⟩ := (isSTPath_cubeDigraph_iff hd Py).mp hPy
    change (hypercubeGraph d).Adj (fun k ↦ decide (charVec (cubePath d bx) (cubeCoordArc k) = 1))
        (fun k ↦ decide (charVec (cubePath d by_) (cubeCoordArc k) = 1)) ↔
      IsAdjacentVertices (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d))
        (charVec (cubePath d bx)) (charVec (cubePath d by_))
    simp_rw [decide_charVec_cubeCoordArc]; exact (isAdjacentVertices_cubeDigraph_iff hd bx by_).symm

/-- For `1 ≤ d`, the diameter of the vertex graph of `flowPolytope (cubeDigraph d)` equals `d`. -/
theorem diam_vertexGraph_cubeDigraph {d : ℕ} (hd : 1 ≤ d) :
    (vertexGraph (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d))).diam = d := by
  let e := vertexGraph_cubeDigraph_iso_hypercube hd
  have hediam : (vertexGraph (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d))).ediam =
      (hypercubeGraph d).ediam :=
    le_antisymm
      (SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
        rw [← e.edist_eq u v]; exact SimpleGraph.edist_le_ediam)
      (SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
        rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.edist_eq]
        exact SimpleGraph.edist_le_ediam)
  rw [SimpleGraph.diam, hediam, ← SimpleGraph.diam, diam_hypercubeGraph d]

/-- The flow polytope of `cubeDigraph d` satisfies the Naddef–Pulleyblank combinatorial polytope
midpoint property for every `d : ℕ`. -/
theorem combinatorialPolytope_cubeDigraph {d : ℕ} {x y : Arc (cubeDigraph d) → ℝ}
    (hx : x ∈ (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)).extremePoints ℝ)
    (hy : y ∈ (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)).extremePoints ℝ)
    (hxy : x ≠ y)
    (hnadj : ¬ IsAdjacentVertices (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)) x y) :
    ∃ z ∈ (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)).extremePoints ℝ,
      ∃ w ∈ (flowPolytope (cubeDigraph d) (cubeSource d) (cubeSink d)).extremePoints ℝ,
        z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (z + w) := by
  rw [thm_geometric_reformulation (cubeDigraph_isAcyclic d)] at hx hy ⊢
  obtain ⟨P, hP, rfl⟩ := hx; obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, S, hR, hS, hRP, hRQ, hSP, hSQ, hmid⟩ :=
    rem_np_mt (cubeDigraph_isAcyclic d) hP hQ (fun h ↦ hxy (congrArg charVec h)) hnadj
  exact ⟨charVec R, ⟨R, hR, rfl⟩, charVec S, ⟨S, hS, rfl⟩,
    fun h ↦ hRP (charVec_injective h), fun h ↦ hRQ (charVec_injective h),
    fun h ↦ hSP (charVec_injective h), fun h ↦ hSQ (charVec_injective h), hmid⟩

end CubeNetwork

end Papers.arxiv_2207_06925
