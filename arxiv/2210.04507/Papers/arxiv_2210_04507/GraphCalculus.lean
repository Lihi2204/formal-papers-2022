module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Prey-Predator
   models on graphs", arXiv:2210.04507, https://arxiv.org/abs/2210.04507. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Weighted Graph Calculus and Subgraph Neumann Operators

Weighted graph calculus, integration by parts, discrete Green's identities, and harmonic
(zero-normal-derivative) boundary extension operators on finite weighted simple graphs $G = (V, E)$
with edge weights $w : V \times V \to \mathbb{R}$, vertex measure $\mu : V \to \mathbb{R}$, and
subgraphs $\Omega \subseteq V$ with vertex boundary $\partial\Omega$ and closure
$\bar{\Omega} = \Omega \cup \partial\Omega$.

## Main declarations

- **Global graph calculus**: `graphLaplacian`, `carreDuChamp`, `gradNorm`, `graphIntegral`,
  linearity/symmetry lemmas, `carreDuChamp_self_nonneg`, `sq_gradNorm_eq`, extremum principles
  `graphLaplacian_nonneg_of_isMin` and `graphLaplacian_nonpos_of_isMax`, integration by parts
  `graphIntegral_mul_graphLaplacian_eq_neg`, `carreDuChamp_div_le`, and
  `graphIntegral_one_sub_div_mul_graphLaplacian_le`.
- **Subgraph Neumann calculus**: `vertexBoundary`, `closureVertices`, `closureGraph`,
  `subgraphLaplacian`, `normalDeriv`, `interiorIntegral`, `boundaryIntegral`, `closureIntegral`,
  `interiorIntegral_mul_subgraphLaplacian_eq`, and
  `interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero`.
- **Harmonic boundary extension and connectivity**: `boundaryExtension`,
  `boundaryExtensionLinearMap`, `boundaryExtension_interior`, `normalDeriv_boundaryExtension`,
  `eq_boundaryExtension_iff_normalDeriv_zero`,
  `subgraphLaplacian_boundaryExtension_nonneg_of_isMin`,
  `subgraphLaplacian_boundaryExtension_nonpos_of_isMax`, `le_boundaryExtension_of_forall_le`,
  `boundaryExtension_le_of_forall_le`, `lt_boundaryExtension_of_forall_lt`, and
  `exists_interior_chain_of_closure_connected`.

## Source correspondence

Formalizes weighted graph calculus, integration by parts, reciprocal-difference bounds, subgraph
boundary/closure operators, $\Delta_\Omega$, normal derivatives, discrete Green's identity, and
harmonic boundary extensions in Hu and Lei, *Prey-Predator models on graphs* (`arXiv:2210.04507`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

open Finset

/-! ### Global Weighted Graph Calculus -/

section GlobalCalculus

variable {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)

/-- The weighted graph Laplacian `(Δ_V u)(x) = (μ x)⁻¹ ∑ y ~ x, w y x * (u y - u x)`. -/
noncomputable def graphLaplacian (u : V → ℝ) (x : V) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x)

/-- The discrete carré du champ
`Γ(u, v)(x) = (2 * μ x)⁻¹ ∑ y ~ x, w x y * (u y - u x) * (v y - v x)`. -/
noncomputable def carreDuChamp (u v : V → ℝ) (x : V) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact (2 * μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x)

/-- The discrete gradient norm `|∇ u|(x) = √(Γ(u, u)(x))`. -/
noncomputable def gradNorm (u : V → ℝ) (x : V) : ℝ := Real.sqrt (carreDuChamp G w μ u u x)

/-- The discrete integral `∫_V u dμ = ∑ x : V, μ x * u x`. -/
noncomputable def graphIntegral (u : V → ℝ) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact ∑ x : V, μ x * u x

/-- Unfolding formula for `graphLaplacian` given a `Fintype` neighbor instance. -/
theorem graphLaplacian_def (u : V → ℝ) (x : V) [Fintype (G.neighborSet x)] :
    graphLaplacian G w μ u x = (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x) := by
  dsimp [graphLaplacian]; exact congrArg _ (Finset.sum_congr
    (Finset.ext fun y ↦ by simp only [SimpleGraph.mem_neighborFinset]) (fun _ _ ↦ rfl))

/-- Unfolding formula for `carreDuChamp` given a `Fintype` neighbor instance. -/
theorem carreDuChamp_def (u v : V → ℝ) (x : V) [Fintype (G.neighborSet x)] :
    carreDuChamp G w μ u v x =
      (2 * μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) := by
  dsimp [carreDuChamp]; exact congrArg _ (Finset.sum_congr
    (Finset.ext fun y ↦ by simp only [SimpleGraph.mem_neighborFinset]) (fun _ _ ↦ rfl))

/-- Unfolding formula for `gradNorm`. -/
theorem gradNorm_def (u : V → ℝ) (x : V) :
    gradNorm G w μ u x = Real.sqrt (carreDuChamp G w μ u u x) := rfl

end GlobalCalculus

section GlobalFintype

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)

/-- Sum formula for `graphLaplacian` when `[Fintype V]` and `[DecidableRel G.Adj]` are present. -/
theorem graphLaplacian_eq_sum [DecidableRel G.Adj] (u : V → ℝ) (x : V) :
    graphLaplacian G w μ u x = (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x) :=
  graphLaplacian_def G w μ u x

/-- Sum formula for `carreDuChamp` when `[Fintype V]` and `[DecidableRel G.Adj]` are present. -/
theorem carreDuChamp_eq_sum [DecidableRel G.Adj] (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ u v x =
      (2 * μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) :=
  carreDuChamp_def G w μ u v x

/-- Unfolding formula for `graphIntegral` given `[Fintype V]`. -/
theorem graphIntegral_def (u : V → ℝ) : graphIntegral μ u = ∑ x : V, μ x * u x := by
  dsimp [graphIntegral]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ ↦ rfl)

/-- Sum formula for `graphIntegral` given `[Fintype V]`. -/
theorem graphIntegral_eq_sum (u : V → ℝ) : graphIntegral μ u = ∑ x : V, μ x * u x :=
  graphIntegral_def μ u

private lemma sum_neighborFinset_comm [DecidableRel G.Adj] (F : V → V → ℝ) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, F x y) = ∑ x : V, ∑ y ∈ G.neighborFinset x, F y x := by
  have hfilt : ∀ x : V, G.neighborFinset x = Finset.univ.filter (G.Adj x) :=
    fun x ↦ Finset.ext fun y ↦ by simp
  simp only [hfilt, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : G.Adj x y
  · have h' : G.Adj y x := (G.adj_comm x y).mp h; simp [h, h']
  · have h' : ¬G.Adj y x := fun hxy ↦ h ((G.adj_comm y x).mp hxy); simp [h, h']

end GlobalFintype

section GlobalAPI

variable {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)

@[simp, grind =] theorem graphLaplacian_zero (x : V) : graphLaplacian G w μ 0 x = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def G w μ (0 : V → ℝ) x]; simp
@[simp] theorem graphLaplacian_const (c : ℝ) (x : V) :
    graphLaplacian G w μ (fun _ ↦ c) x = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def G w μ (fun _ ↦ c) x]; simp
@[simp, grind =] theorem graphLaplacian_add (u v : V → ℝ) (x : V) :
    graphLaplacian G w μ (u + v) x = graphLaplacian G w μ u x + graphLaplacian G w μ v x := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [graphLaplacian_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
@[simp, grind =] theorem graphLaplacian_smul (c : ℝ) (u : V → ℝ) (x : V) :
    graphLaplacian G w μ (c • u) x = c * graphLaplacian G w μ u x := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def, graphLaplacian_def, mul_left_comm]
  refine congrArg _ (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
    (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
@[simp, grind =] theorem graphLaplacian_neg (u : V → ℝ) (x : V) :
    graphLaplacian G w μ (-u) x = -graphLaplacian G w μ u x := by
  simpa only [neg_one_smul, neg_one_mul] using graphLaplacian_smul G w μ (-1) u x
@[simp, grind =] theorem graphLaplacian_sub (u v : V → ℝ) (x : V) :
    graphLaplacian G w μ (u - v) x = graphLaplacian G w μ u x - graphLaplacian G w μ v x := by
  rw [sub_eq_add_neg, graphLaplacian_add, graphLaplacian_neg, sub_eq_add_neg]

/-- Symmetry of the carré du champ form `Γ(u, v)(x) = Γ(v, u)(x)`. -/
theorem carreDuChamp_symm (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ u v x = carreDuChamp G w μ v u x := by
  classical
  have hfin := Fintype.ofFinite V; simp only [carreDuChamp_def]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
@[simp, grind =] theorem carreDuChamp_zero_left (v : V → ℝ) (x : V) :
    carreDuChamp G w μ 0 v x = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [carreDuChamp_def G w μ (0 : V → ℝ) v x]; simp
@[simp, grind =] theorem carreDuChamp_zero_right (u : V → ℝ) (x : V) :
    carreDuChamp G w μ u 0 x = 0 := by rw [carreDuChamp_symm, carreDuChamp_zero_left]
@[simp] theorem carreDuChamp_const_left (c : ℝ) (v : V → ℝ) (x : V) :
    carreDuChamp G w μ (fun _ ↦ c) v x = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [carreDuChamp_def G w μ (fun _ ↦ c) v x]; simp
@[simp] theorem carreDuChamp_const_right (u : V → ℝ) (c : ℝ) (x : V) :
    carreDuChamp G w μ u (fun _ ↦ c) x = 0 := by rw [carreDuChamp_symm, carreDuChamp_const_left]
/-- Left additivity of `carreDuChamp`. -/
theorem carreDuChamp_add_left (u₁ u₂ v : V → ℝ) (x : V) :
    carreDuChamp G w μ (u₁ + u₂) v x = carreDuChamp G w μ u₁ v x + carreDuChamp G w μ u₂ v x := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [carreDuChamp_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Right additivity of `carreDuChamp`. -/
theorem carreDuChamp_add_right (u v₁ v₂ : V → ℝ) (x : V) :
    carreDuChamp G w μ u (v₁ + v₂) x = carreDuChamp G w μ u v₁ x + carreDuChamp G w μ u v₂ x := by
  rw [carreDuChamp_symm, carreDuChamp_add_left,
    carreDuChamp_symm G w μ u v₁, carreDuChamp_symm G w μ u v₂]
@[simp, grind =] theorem carreDuChamp_smul_left (c : ℝ) (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ (c • u) v x = c * carreDuChamp G w μ u v x := by
  classical
  have hfin := Fintype.ofFinite V; rw [carreDuChamp_def, carreDuChamp_def, mul_left_comm]
  refine congrArg _ (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
    (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
@[simp, grind =] theorem carreDuChamp_smul_right (c : ℝ) (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ u (c • v) x = c * carreDuChamp G w μ u v x := by
  rw [carreDuChamp_symm, carreDuChamp_smul_left, carreDuChamp_symm]
@[simp, grind =] theorem carreDuChamp_neg_left (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ (-u) v x = -carreDuChamp G w μ u v x := by
  simpa only [neg_one_smul, neg_one_mul] using carreDuChamp_smul_left G w μ (-1) u v x
@[simp, grind =] theorem carreDuChamp_neg_right (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ u (-v) x = -carreDuChamp G w μ u v x := by
  rw [carreDuChamp_symm, carreDuChamp_neg_left, carreDuChamp_symm]
/-- Left subtraction of `carreDuChamp`. -/
theorem carreDuChamp_sub_left (u₁ u₂ v : V → ℝ) (x : V) :
    carreDuChamp G w μ (u₁ - u₂) v x = carreDuChamp G w μ u₁ v x - carreDuChamp G w μ u₂ v x := by
  rw [sub_eq_add_neg, carreDuChamp_add_left, carreDuChamp_neg_left, sub_eq_add_neg]
/-- Right subtraction of `carreDuChamp`. -/
theorem carreDuChamp_sub_right (u v₁ v₂ : V → ℝ) (x : V) :
    carreDuChamp G w μ u (v₁ - v₂) x = carreDuChamp G w μ u v₁ x - carreDuChamp G w μ u v₂ x := by
  rw [sub_eq_add_neg, carreDuChamp_add_right, carreDuChamp_neg_right, sub_eq_add_neg]

/-- Nonnegativity of `Γ(u, u)(x)` under nonnegative weights `w x y` and measure `μ x`. -/
theorem carreDuChamp_self_nonneg (u : V → ℝ) (x : V)
    (hw : ∀ y, G.Adj x y → 0 ≤ w x y) (hμ : 0 ≤ μ x) : 0 ≤ carreDuChamp G w μ u u x := by
  classical
  have hfin := Fintype.ofFinite V; rw [carreDuChamp_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hμ)) (Finset.sum_nonneg fun y hy ↦ ?_)
  rw [show w x y * (u y - u x) * (u y - u x) = w x y * (u y - u x) ^ 2 from by ring]
  exact mul_nonneg (hw y ((G.mem_neighborFinset x y).mp hy)) (sq_nonneg _)

@[simp] theorem gradNorm_nonneg (u : V → ℝ) (x : V) : 0 ≤ gradNorm G w μ u x := Real.sqrt_nonneg _
@[simp, grind =] theorem gradNorm_zero (x : V) : gradNorm G w μ 0 x = 0 := by simp [gradNorm_def]
@[simp] theorem gradNorm_const (c : ℝ) (x : V) :
    gradNorm G w μ (fun _ ↦ c) x = 0 := by simp [gradNorm_def]
@[simp, grind =] theorem gradNorm_neg (u : V → ℝ) (x : V) :
    gradNorm G w μ (-u) x = gradNorm G w μ u x := by simp [gradNorm_def]

/-- Squared gradient norm equals `Γ(u, u)(x)` whenever `Γ(u, u)(x) ≥ 0`. -/
theorem sq_gradNorm_eq_of_nonneg (u : V → ℝ) (x : V) (h : 0 ≤ carreDuChamp G w μ u u x) :
    gradNorm G w μ u x ^ 2 = carreDuChamp G w μ u u x := Real.sq_sqrt h

/-- Squared gradient norm equals `Γ(u, u)(x)` under nonnegative weights and measure. -/
theorem sq_gradNorm_eq (u : V → ℝ) (x : V) (hw : ∀ y, G.Adj x y → 0 ≤ w x y) (hμ : 0 ≤ μ x) :
    gradNorm G w μ u x ^ 2 = carreDuChamp G w μ u u x :=
  Real.sq_sqrt (carreDuChamp_self_nonneg G w μ u x hw hμ)

@[simp, grind =] theorem graphIntegral_zero : graphIntegral μ 0 = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphIntegral_def μ (0 : V → ℝ)]; simp
/-- Additivity of `graphIntegral`. -/
theorem graphIntegral_add (u v : V → ℝ) :
    graphIntegral μ (u + v) = graphIntegral μ u + graphIntegral μ v := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [graphIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem graphIntegral_smul (c : ℝ) (u : V → ℝ) :
    graphIntegral μ (c • u) = c * graphIntegral μ u := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [graphIntegral_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem graphIntegral_neg (u : V → ℝ) :
    graphIntegral μ (-u) = -graphIntegral μ u := by
  simpa only [neg_one_smul, neg_one_mul] using graphIntegral_smul μ (-1) u
/-- Subtraction of `graphIntegral`. -/
theorem graphIntegral_sub (u v : V → ℝ) :
    graphIntegral μ (u - v) = graphIntegral μ u - graphIntegral μ v := by
  rw [sub_eq_add_neg, graphIntegral_add, graphIntegral_neg, sub_eq_add_neg]

/-- Nonnegativity of `graphIntegral` for nonnegative integrand and measure. -/
theorem graphIntegral_nonneg (u : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ graphIntegral μ u := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphIntegral_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hu x)

/-- Monotonicity of `graphIntegral` with respect to a nonnegative measure. -/
theorem graphIntegral_mono (u v : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (huv : ∀ x, u x ≤ v x) :
    graphIntegral μ u ≤ graphIntegral μ v := by
  classical
  have hfin := Fintype.ofFinite V; simp only [graphIntegral_def]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (huv x) (hμ x)

/-- Discrete minimum principle: at a global minimum `x` of `u`, `(Δ_V u)(x) ≥ 0`. -/
theorem graphLaplacian_nonneg_of_isMin (u : V → ℝ) (x : V)
    (hw : ∀ y, G.Adj x y → 0 ≤ w y x) (hμ : 0 ≤ μ x) (hmin : ∀ y, u x ≤ u y) :
    0 ≤ graphLaplacian G w μ u x := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def]
  exact mul_nonneg (inv_nonneg.mpr hμ) (Finset.sum_nonneg fun y hy ↦
    mul_nonneg (hw y ((G.mem_neighborFinset x y).mp hy)) (sub_nonneg.mpr (hmin y)))

/-- Discrete maximum principle: at a global maximum `x` of `u`, `(Δ_V u)(x) ≤ 0`. -/
theorem graphLaplacian_nonpos_of_isMax (u : V → ℝ) (x : V)
    (hw : ∀ y, G.Adj x y → 0 ≤ w y x) (hμ : 0 ≤ μ x) (hmax : ∀ y, u y ≤ u x) :
    graphLaplacian G w μ u x ≤ 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ) (Finset.sum_nonpos fun y hy ↦
    mul_nonpos_of_nonneg_of_nonpos
      (hw y ((G.mem_neighborFinset x y).mp hy)) (sub_nonpos.mpr (hmax y)))

/-- If `u` attains its global minimum at `x` and `(Δ_V u)(x) = 0` with strictly positive weights
and measure, then `u` agrees with `u x` on all neighbors of `x`. -/
theorem eq_of_isMin_of_graphLaplacian_eq_zero (u : V → ℝ) (x : V)
    (hw : ∀ y, G.Adj x y → 0 < w y x) (hμ : 0 < μ x) (hmin : ∀ y, u x ≤ u y)
    (hlap : graphLaplacian G w μ u x = 0) : ∀ y, G.Adj x y → u y = u x := by
  classical
  have hfin := Fintype.ofFinite V; rw [graphLaplacian_def] at hlap
  have hsum := (mul_eq_zero.mp hlap).resolve_left (inv_ne_zero hμ.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y hy ↦
    mul_nonneg (hw y ((G.mem_neighborFinset x y).mp hy)).le (sub_nonneg.mpr (hmin y)))] at hsum
  intro y hadj; exact sub_eq_zero.mp
    ((mul_eq_zero.mp (hsum y ((G.mem_neighborFinset x y).mpr hadj))).resolve_left (hw y hadj).ne')

/-- If `u` attains its global maximum at `x` and `(Δ_V u)(x) = 0` with strictly positive weights
and measure, then `u` agrees with `u x` on all neighbors of `x`. -/
theorem eq_of_isMax_of_graphLaplacian_eq_zero (u : V → ℝ) (x : V)
    (hw : ∀ y, G.Adj x y → 0 < w y x) (hμ : 0 < μ x) (hmax : ∀ y, u y ≤ u x)
    (hlap : graphLaplacian G w μ u x = 0) : ∀ y, G.Adj x y → u y = u x := by
  have hlap' : graphLaplacian G w μ (-u) x = 0 := by simp [hlap]
  intro y hadj; exact neg_inj.mp (eq_of_isMin_of_graphLaplacian_eq_zero G w μ (-u) x hw hμ
    (fun z ↦ neg_le_neg (hmax z)) hlap' y hadj)

/-- Discrete integration by parts on `V`: `∫_V u Δ_V v dμ = - ∫_V Γ(u, v) dμ`. -/
theorem graphIntegral_mul_graphLaplacian_eq_neg
    (hw : ∀ x y, G.Adj x y → w x y = w y x) (hμ : ∀ x, μ x ≠ 0) (u v : V → ℝ) :
    graphIntegral μ (fun x ↦ u x * graphLaplacian G w μ v x) =
      -graphIntegral μ (carreDuChamp G w μ u v) := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [graphIntegral_def, graphLaplacian_def, carreDuChamp_def]
  have hlhs : (∑ x : V, μ x * (u x * ((μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x * (v y - v x)))) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * u x * (v y - v x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; have hx := hμ x
    rw [show μ x * (u x * ((μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x * (v y - v x))) =
      u x * ∑ y ∈ G.neighborFinset x, w y x * (v y - v x) from by field_simp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [hw x y ((G.mem_neighborFinset x y).mp hy)]; ring
  have hrhs : (∑ x : V, μ x * ((2 * μ x)⁻¹ *
        ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x))) =
      2⁻¹ * ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by have hx := hμ x; field_simp
  rw [hlhs, hrhs]
  set S₁ := ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * u x * (v y - v x)
  have hS1_neg : S₁ = -∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * u y * (v y - v x) := by
    dsimp only [S₁]; rw [sum_neighborFinset_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [hw x y ((G.mem_neighborFinset x y).mp hy)]; ring
  have hdiff : (∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x)) =
      (∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * u y * (v y - v x)) - S₁ := by
    simp only [S₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Pointwise reciprocal-difference estimate `Γ(e / u, u)(x) ≤ -(e / M^2) * Γ(u, u)(x)`
for `0 < u ≤ M`, `e ≥ 0`. -/
theorem carreDuChamp_div_le (u : V → ℝ) (x : V) (e M : ℝ)
    (hw : ∀ y, G.Adj x y → 0 ≤ w x y) (hμ : 0 ≤ μ x)
    (hu_pos : ∀ y, 0 < u y) (hu_le : ∀ y, u y ≤ M) (he : 0 ≤ e) :
    carreDuChamp G w μ (fun y ↦ e / u y) u x ≤ -(e / M ^ 2) * carreDuChamp G w μ u u x := by
  classical
  have hfin := Fintype.ofFinite V; simp only [carreDuChamp_def]
  have hM : 0 < M := lt_of_lt_of_le (hu_pos x) (hu_le x)
  rw [show -(e / M ^ 2) * ((2 * μ x)⁻¹ *
      ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (u y - u x)) = (2 * μ x)⁻¹ *
      ∑ y ∈ G.neighborFinset x, -(e / M ^ 2) * (w x y * (u y - u x) * (u y - u x))
    from by rw [mul_left_comm, Finset.mul_sum]]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy ↦ ?_)
    (inv_nonneg.mpr (mul_nonneg two_pos.le hμ))
  have hadj := (G.mem_neighborFinset x y).mp hy
  have hx0 := (hu_pos x).ne'; have hy0 := (hu_pos y).ne'
  rw [show w x y * (e / u y - e / u x) * (u y - u x) =
      -(w x y * e * (u y - u x) ^ 2 / (u x * u y)) from by field_simp; ring,
    show -(e / M ^ 2) * (w x y * (u y - u x) * (u y - u x)) =
      -(w x y * e * (u y - u x) ^ 2 / M ^ 2) from by ring, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (hw y hadj) he) (sq_nonneg _)) (mul_pos (hu_pos x) (hu_pos y))
    (by rw [sq]; exact mul_le_mul (hu_le x) (hu_le y) (hu_pos y).le hM.le)

/-- Global reciprocal-difference integral estimate:
`∫_V (1 - e / u) Δ_V u dμ ≤ -(e / M^2) * ∫_V |∇ u|^2 dμ` for `0 < u ≤ M`, `e > 0`, `M > 0`. -/
theorem graphIntegral_one_sub_div_mul_graphLaplacian_le (u : V → ℝ) (e M : ℝ)
    (hw_symm : ∀ x y, G.Adj x y → w x y = w y x) (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y)
    (hμ : ∀ x, 0 < μ x) (hu_pos : ∀ x, 0 < u x) (hu_le : ∀ x, u x ≤ M)
    (he : 0 < e) (_hM : 0 < M) :
    graphIntegral μ (fun x ↦ (1 - e / u x) * graphLaplacian G w μ u x) ≤
      -(e / M ^ 2) * graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) := by
  have hibp := graphIntegral_mul_graphLaplacian_eq_neg G w μ hw_symm (fun x ↦ (hμ x).ne')
    (fun x ↦ 1 - e / u x) u
  have hcarre :
      carreDuChamp G w μ (fun y ↦ 1 - e / u y) u = -carreDuChamp G w μ (fun y ↦ e / u y) u := by
    ext x; rw [Pi.neg_apply, show (fun y ↦ 1 - e / u y) = (fun _ ↦ (1 : ℝ)) - (fun y ↦ e / u y)
      from rfl, carreDuChamp_sub_left, carreDuChamp_const_left, zero_sub]
  rw [hibp, hcarre, graphIntegral_neg, neg_neg]
  refine (graphIntegral_mono μ _ _ (fun x ↦ (hμ x).le) fun x ↦
    carreDuChamp_div_le G w μ u x e M (hw_nonneg x) (hμ x).le hu_pos hu_le he.le).trans_eq ?_
  rw [show (fun x ↦ -(e / M ^ 2) * carreDuChamp G w μ u u x) =
    (-(e / M ^ 2)) • carreDuChamp G w μ u u from rfl, graphIntegral_smul]; congr 1
  classical
  have hfin := Fintype.ofFinite V; simp only [graphIntegral_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [sq_gradNorm_eq G w μ u x (hw_nonneg x) (hμ x).le]

end GlobalAPI

/-! ### Subgraph Vertex Boundary, Closure Graph, and Discrete Green's Identity -/

section SubgraphTopology

variable {V : Type*} (G : SimpleGraph V) (Ω : Set V)

/-- The vertex boundary `∂Ω = {z ∉ Ω | ∃ y ∈ Ω, G.Adj z y}` of a vertex subset `Ω`. -/
def vertexBoundary : Set V := {z | z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y}
/-- The closure vertex set `barΩ = Ω ∪ ∂Ω`. -/
def closureVertices : Set V := Ω ∪ vertexBoundary G Ω

@[simp, grind =] theorem mem_vertexBoundary_iff (z : V) :
    z ∈ vertexBoundary G Ω ↔ z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y := Iff.rfl
@[simp, grind =] theorem mem_closureVertices_iff (x : V) :
    x ∈ closureVertices G Ω ↔ x ∈ Ω ∨ x ∈ vertexBoundary G Ω := Iff.rfl
/-- `Ω` is a subset of `closureVertices G Ω`. -/
theorem subset_closureVertices : Ω ⊆ closureVertices G Ω := Set.subset_union_left
/-- `vertexBoundary G Ω` is a subset of `closureVertices G Ω`. -/
theorem vertexBoundary_subset_closureVertices : vertexBoundary G Ω ⊆ closureVertices G Ω :=
  Set.subset_union_right
/-- Elements of `vertexBoundary G Ω` do not belong to `Ω`. -/
theorem notMem_of_mem_vertexBoundary {z : V} (hz : z ∈ vertexBoundary G Ω) : z ∉ Ω := hz.1
/-- `Ω` and `vertexBoundary G Ω` are disjoint. -/
theorem disjoint_vertexBoundary : Disjoint Ω (vertexBoundary G Ω) :=
  Set.disjoint_left.mpr fun _ hx hz ↦ hz.1 hx

/-- The closure graph `barΩ` on `closureVertices G Ω`, retaining edges of `G` having at least one
endpoint in `Ω`. -/
def closureGraph : SimpleGraph (closureVertices G Ω) where
  Adj x y := G.Adj x.1 y.1 ∧ (x.1 ∈ Ω ∨ y.1 ∈ Ω)
  symm := ⟨fun _ _ h ↦ ⟨(G.adj_comm _ _).mp h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =] theorem closureGraph_adj (x y : closureVertices G Ω) :
    (closureGraph G Ω).Adj x y ↔ G.Adj x.1 y.1 ∧ (x.1 ∈ Ω ∨ y.1 ∈ Ω) := Iff.rfl

/-- `Fintype` instance for `vertexBoundary G Ω` under decidable adjacency and membership. -/
instance instFintypeVertexBoundary [Fintype V] [DecidableRel G.Adj] [DecidablePred (· ∈ Ω)] :
    Fintype (vertexBoundary G Ω) :=
  Subtype.fintype fun z ↦ z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y

/-- `Fintype` instance for `closureVertices G Ω` under decidable adjacency and membership. -/
instance instFintypeClosureVertices [Fintype V] [DecidableRel G.Adj] [DecidablePred (· ∈ Ω)] :
    Fintype (closureVertices G Ω) :=
  have : DecidablePred (· ∈ vertexBoundary G Ω) :=
    fun z ↦ decidable_of_iff (z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y) Iff.rfl
  Subtype.fintype fun x ↦ x ∈ Ω ∨ x ∈ vertexBoundary G Ω

end SubgraphTopology

section SubgraphDefs

variable {V : Type*} [Finite V] (G : SimpleGraph V) (Ω : Set V) (w : V → V → ℝ) (μ : V → ℝ)

/-- The subgraph Laplacian `Δ_Ω u` on `closureVertices G Ω`. -/
noncomputable def subgraphLaplacian (u : closureVertices G Ω → ℝ) (x : closureVertices G Ω) : ℝ :=
  graphLaplacian (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u x

/-- Unfolding formula for `subgraphLaplacian`. -/
theorem subgraphLaplacian_def (u : closureVertices G Ω → ℝ) (x : closureVertices G Ω) :
    subgraphLaplacian G Ω w μ u x =
      graphLaplacian (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u x := rfl

/-- Sum formula for `subgraphLaplacian` given `[Fintype ((closureGraph G Ω).neighborSet x)]`. -/
theorem subgraphLaplacian_eq_sum (u : closureVertices G Ω → ℝ) (x : closureVertices G Ω)
    [Fintype ((closureGraph G Ω).neighborSet x)] :
    subgraphLaplacian G Ω w μ u x =
      (μ x.1)⁻¹ * ∑ y ∈ (closureGraph G Ω).neighborFinset x, w y.1 x.1 * (u y - u x) :=
  graphLaplacian_def (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u x

/-- The outward normal derivative `(∂u / ∂_Ω n)(z) = ∑ y ∈ Ω, (u z - u y) * (w z y / μ z)`
at `z : closureVertices G Ω`. -/
noncomputable def normalDeriv (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact ∑ y ∈ Finset.univ.filter (fun y : closureVertices G Ω ↦ y.1 ∈ Ω ∧ G.Adj z.1 y.1),
    (u z - u y) * (w z.1 y.1 / μ z.1)

/-- The discrete integral `∫_Ω u dμ` of a function on `closureVertices G Ω` over `Ω`. -/
noncomputable def interiorIntegral (u : closureVertices G Ω → ℝ) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact ∑ x ∈ Finset.univ.filter (fun x : closureVertices G Ω ↦ x.1 ∈ Ω), μ x.1 * u x

/-- The discrete integral `∫_{∂Ω} u dμ` of a function on `closureVertices G Ω` over `∂Ω`. -/
noncomputable def boundaryIntegral (u : closureVertices G Ω → ℝ) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact ∑ z ∈ Finset.univ.filter (fun z : closureVertices G Ω ↦ z.1 ∈ vertexBoundary G Ω),
    μ z.1 * u z

/-- The discrete integral `∫_{barΩ} u dμ` of a function on `closureVertices G Ω` over `barΩ`. -/
noncomputable def closureIntegral (u : closureVertices G Ω → ℝ) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact ∑ x : closureVertices G Ω, μ x.1 * u x

/-- `closureIntegral G Ω μ u` equals `graphIntegral (fun x ↦ μ x.1) u`. -/
theorem closureIntegral_eq_graphIntegral (u : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ u = graphIntegral (fun x : closureVertices G Ω ↦ μ x.1) u := by
  dsimp [closureIntegral, graphIntegral]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ ↦ rfl)

/-- Sum formula for `closureIntegral` over `closureVertices G Ω`. -/
theorem closureIntegral_eq_sum [Fintype (closureVertices G Ω)] (u : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ u = ∑ x : closureVertices G Ω, μ x.1 * u x := by
  dsimp [closureIntegral]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ ↦ rfl)

end SubgraphDefs

/-- Sum formula for `normalDeriv` when `[Fintype V]`, `[DecidableRel G.Adj]`, and
`[DecidablePred (· ∈ Ω)]` are present. -/
theorem normalDeriv_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ω : Set V) [DecidablePred (· ∈ Ω)] (w : V → V → ℝ) (μ : V → ℝ)
    (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) :
    normalDeriv G Ω w μ u z =
      ∑ y ∈ Finset.univ.filter (fun y : closureVertices G Ω ↦ y.1 ∈ Ω ∧ G.Adj z.1 y.1),
        (u z - u y) * (w z.1 y.1 / μ z.1) := by
  dsimp [normalDeriv]
  exact Finset.sum_congr
    (Finset.ext fun y ↦ by simp only [Finset.mem_filter, Finset.mem_univ]) (fun _ _ ↦ rfl)

section SubgraphCalculus

variable {V : Type*} [Finite V] (G : SimpleGraph V) (Ω : Set V) (w : V → V → ℝ) (μ : V → ℝ)

@[simp, grind =] theorem subgraphLaplacian_zero (x : closureVertices G Ω) :
    subgraphLaplacian G Ω w μ 0 x = 0 := graphLaplacian_zero _ _ _ _
@[simp] theorem subgraphLaplacian_const (c : ℝ) (x : closureVertices G Ω) :
    subgraphLaplacian G Ω w μ (fun _ ↦ c) x = 0 := graphLaplacian_const _ _ _ _ _
@[simp, grind =] theorem subgraphLaplacian_add (u v : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) : subgraphLaplacian G Ω w μ (u + v) x =
      subgraphLaplacian G Ω w μ u x + subgraphLaplacian G Ω w μ v x :=
  graphLaplacian_add _ _ _ _ _ _
@[simp, grind =] theorem subgraphLaplacian_sub (u v : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) : subgraphLaplacian G Ω w μ (u - v) x =
      subgraphLaplacian G Ω w μ u x - subgraphLaplacian G Ω w μ v x :=
  graphLaplacian_sub _ _ _ _ _ _
@[simp, grind =] theorem subgraphLaplacian_smul (c : ℝ) (u : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) :
    subgraphLaplacian G Ω w μ (c • u) x = c * subgraphLaplacian G Ω w μ u x :=
  graphLaplacian_smul _ _ _ _ _ _
@[simp, grind =] theorem subgraphLaplacian_neg (u : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) :
    subgraphLaplacian G Ω w μ (-u) x = -subgraphLaplacian G Ω w μ u x :=
  graphLaplacian_neg _ _ _ _ _

/-- Interior-indexed sum formula for `normalDeriv`. -/
theorem normalDeriv_eq_sum_interior [Fintype Ω] [DecidableRel G.Adj]
    (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) :
    normalDeriv G Ω w μ u z = ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1),
      (u z - u ⟨y.1, Or.inl y.2⟩) * (w z.1 y.1 / μ z.1) := by
  classical
  have hfin := Fintype.ofFinite V; dsimp [normalDeriv]
  refine Finset.sum_bij
    (fun y hy ↦ ⟨y.1, by simp only [Finset.mem_filter] at hy; exact hy.2.1⟩)
    (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2)
    (by rintro ⟨y₁, _⟩ _ ⟨y₂, _⟩ _ h; cases h; rfl)
    (fun b hb ↦ ⟨⟨b.1, Or.inl b.2⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact ⟨b.2, hb⟩, rfl⟩)
    (fun y hy ↦ by rw [show (⟨y.1, Or.inl (by simp only [Finset.mem_filter] at hy; exact hy.2.1)⟩ :
      closureVertices G Ω) = y from Subtype.ext rfl])

@[simp, grind =] theorem normalDeriv_zero (z : closureVertices G Ω) :
    normalDeriv G Ω w μ 0 z = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [normalDeriv]; simp
@[simp] theorem normalDeriv_const (c : ℝ) (z : closureVertices G Ω) :
    normalDeriv G Ω w μ (fun _ ↦ c) z = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [normalDeriv]; simp
@[simp, grind =] theorem normalDeriv_add (u v : closureVertices G Ω → ℝ)
    (z : closureVertices G Ω) :
    normalDeriv G Ω w μ (u + v) z = normalDeriv G Ω w μ u z + normalDeriv G Ω w μ v z := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [normalDeriv, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem normalDeriv_smul (c : ℝ) (u : closureVertices G Ω → ℝ)
    (z : closureVertices G Ω) : normalDeriv G Ω w μ (c • u) z = c * normalDeriv G Ω w μ u z := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [normalDeriv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem normalDeriv_neg (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) :
    normalDeriv G Ω w μ (-u) z = -normalDeriv G Ω w μ u z := by
  simpa only [neg_one_smul, neg_one_mul] using normalDeriv_smul G Ω w μ (-1) u z
@[simp, grind =] theorem normalDeriv_sub (u v : closureVertices G Ω → ℝ)
    (z : closureVertices G Ω) :
    normalDeriv G Ω w μ (u - v) z = normalDeriv G Ω w μ u z - normalDeriv G Ω w μ v z := by
  rw [sub_eq_add_neg, normalDeriv_add, normalDeriv_neg, sub_eq_add_neg]

/-- On the vertex boundary `z ∈ ∂Ω`, the subgraph Laplacian equals the negated outward normal
derivative: `Δ_Ω u(z) = -(∂u / ∂_Ω n)(z)`. -/
theorem subgraphLaplacian_eq_neg_normalDeriv (hw : ∀ x y, G.Adj x y → w x y = w y x)
    (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) (hz : z.1 ∈ vertexBoundary G Ω) :
    subgraphLaplacian G Ω w μ u z = -normalDeriv G Ω w μ u z := by
  classical
  have hfin := Fintype.ofFinite V
  rw [subgraphLaplacian_eq_sum, normalDeriv, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have hs : (closureGraph G Ω).neighborFinset z =
      Finset.univ.filter (fun y : closureVertices G Ω ↦ y.1 ∈ Ω ∧ G.Adj z.1 y.1) := by
    ext y; simp only [SimpleGraph.mem_neighborFinset, closureGraph_adj, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hadj, hmem⟩ ↦ ⟨hmem.resolve_left hz.1, hadj⟩, fun ⟨hyΩ, hadj⟩ ↦ ⟨hadj, Or.inr hyΩ⟩⟩
  rw [hs]; refine Finset.sum_congr (Finset.ext fun y ↦ by simp) fun y hy ↦ ?_
  have hadj : G.Adj z.1 y.1 := by simp only [Finset.mem_filter] at hy; exact hy.2.2
  rw [hw z.1 y.1 hadj]; ring

/-- Sum formula for `interiorIntegral` over `Ω`. -/
theorem interiorIntegral_eq_sum [Fintype Ω] (u : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ u = ∑ x : Ω, μ x.1 * u ⟨x.1, Or.inl x.2⟩ := by
  classical
  have hfin := Fintype.ofFinite V; dsimp [interiorIntegral]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, by simp only [Finset.mem_filter] at hx; exact hx.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (by rintro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ h; cases h; rfl)
    (fun b _ ↦ ⟨⟨b.1, Or.inl b.2⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact b.2, rfl⟩)
    (fun x hx ↦ by rw [show (⟨x.1, Or.inl (by simp only [Finset.mem_filter] at hx; exact hx.2)⟩ :
      closureVertices G Ω) = x from Subtype.ext rfl])

@[simp, grind =] theorem interiorIntegral_zero : interiorIntegral G Ω μ 0 = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [interiorIntegral]; simp
/-- Additivity of `interiorIntegral`. -/
theorem interiorIntegral_add (u v : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ (u + v) = interiorIntegral G Ω μ u + interiorIntegral G Ω μ v := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [interiorIntegral, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem interiorIntegral_smul (c : ℝ) (u : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ (c • u) = c * interiorIntegral G Ω μ u := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [interiorIntegral, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem interiorIntegral_neg (u : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ (-u) = -interiorIntegral G Ω μ u := by
  simpa only [neg_one_smul, neg_one_mul] using interiorIntegral_smul G Ω μ (-1) u
/-- Subtraction of `interiorIntegral`. -/
theorem interiorIntegral_sub (u v : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ (u - v) = interiorIntegral G Ω μ u - interiorIntegral G Ω μ v := by
  rw [sub_eq_add_neg, interiorIntegral_add, interiorIntegral_neg, sub_eq_add_neg]

/-- Nonnegativity of `interiorIntegral` for nonnegative integrand and measure on `Ω`. -/
theorem interiorIntegral_nonneg (u : closureVertices G Ω → ℝ)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 ≤ μ x)
    (hu : ∀ x : closureVertices G Ω, x.1 ∈ Ω → 0 ≤ u x) :
    0 ≤ interiorIntegral G Ω μ u := by
  classical
  have hfin := Fintype.ofFinite V
  rw [interiorIntegral]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x.1 x.2) (hu x (Finset.mem_filter.mp hx).2)

/-- Monotonicity of `interiorIntegral` with respect to a nonnegative measure on `Ω`. -/
theorem interiorIntegral_mono (u v : closureVertices G Ω → ℝ)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 ≤ μ x)
    (huv : ∀ x : closureVertices G Ω, x.1 ∈ Ω → u x ≤ v x) :
    interiorIntegral G Ω μ u ≤ interiorIntegral G Ω μ v := by
  classical
  have hfin := Fintype.ofFinite V
  simp only [interiorIntegral]
  exact Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (huv x (Finset.mem_filter.mp hx).2) (hμ x.1 x.2)

@[simp, grind =] theorem closureIntegral_zero : closureIntegral G Ω μ 0 = 0 := by
  simp [closureIntegral_eq_graphIntegral]
/-- Additivity of `closureIntegral`. -/
theorem closureIntegral_add (u v : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ (u + v) = closureIntegral G Ω μ u + closureIntegral G Ω μ v := by
  simp [closureIntegral_eq_graphIntegral, graphIntegral_add]
@[simp, grind =] theorem closureIntegral_smul (c : ℝ) (u : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ (c • u) = c * closureIntegral G Ω μ u := by
  simp [closureIntegral_eq_graphIntegral]
@[simp, grind =] theorem closureIntegral_neg (u : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ (-u) = -closureIntegral G Ω μ u := by
  simp [closureIntegral_eq_graphIntegral]
/-- Subtraction of `closureIntegral`. -/
theorem closureIntegral_sub (u v : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ (u - v) = closureIntegral G Ω μ u - closureIntegral G Ω μ v := by
  simp [closureIntegral_eq_graphIntegral, graphIntegral_sub]

/-- Decomposition of `closureIntegral` into `interiorIntegral` and `boundaryIntegral`. -/
theorem closureIntegral_eq_interiorIntegral_add_boundaryIntegral (u : closureVertices G Ω → ℝ) :
    closureIntegral G Ω μ u = interiorIntegral G Ω μ u + boundaryIntegral G Ω μ u := by
  classical
  have hfin := Fintype.ofFinite V; simp only [closureIntegral, interiorIntegral, boundaryIntegral]
  rw [← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun x ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ x.2, fun _ ↦ trivial⟩
  · rw [Finset.disjoint_filter]; exact fun x _ hxΩ hxbd ↦ hxbd.1 hxΩ

/-- Discrete Green's identity on `Ω`:
`∫_Ω u Δ_Ω v dμ = - ∫_{barΩ} Γ(u, v) dμ + ∫_{∂Ω} u (∂v / ∂_Ω n) dμ`. -/
theorem interiorIntegral_mul_subgraphLaplacian_eq
    (hw : ∀ x y, G.Adj x y → w x y = w y x)
    (hμ : ∀ x ∈ closureVertices G Ω, μ x ≠ 0) (u v : closureVertices G Ω → ℝ) :
    interiorIntegral G Ω μ (fun x ↦ u x * subgraphLaplacian G Ω w μ v x) =
      -closureIntegral G Ω μ
          (carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u v) +
        boundaryIntegral G Ω μ (fun z ↦ u z * normalDeriv G Ω w μ v z) := by
  have hibp := graphIntegral_mul_graphLaplacian_eq_neg (closureGraph G Ω)
    (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) (fun a b h ↦ hw a.1 b.1 h.1) (fun a ↦ hμ a.1 a.2) u v
  rw [← closureIntegral_eq_graphIntegral, ← closureIntegral_eq_graphIntegral] at hibp
  simp only [← subgraphLaplacian_def] at hibp
  rw [closureIntegral_eq_interiorIntegral_add_boundaryIntegral] at hibp
  have hbd : boundaryIntegral G Ω μ (fun x ↦ u x * subgraphLaplacian G Ω w μ v x) =
      -boundaryIntegral G Ω μ (fun z ↦ u z * normalDeriv G Ω w μ v z) := by
    classical
    have hfin := Fintype.ofFinite V; simp only [boundaryIntegral, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [subgraphLaplacian_eq_neg_normalDeriv G Ω w μ hw v z (Finset.mem_filter.mp hz).2]; ring
  linarith

/-- Homogeneous Neumann integration by parts: when `normalDeriv G Ω w μ v = 0` on `∂Ω`,
`∫_Ω u Δ_Ω v dμ = - ∫_{barΩ} Γ(u, v) dμ`. -/
theorem interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero
    (hw : ∀ x y, G.Adj x y → w x y = w y x)
    (hμ : ∀ x ∈ closureVertices G Ω, μ x ≠ 0) (u v : closureVertices G Ω → ℝ)
    (hv : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω → normalDeriv G Ω w μ v z = 0) :
    interiorIntegral G Ω μ (fun x ↦ u x * subgraphLaplacian G Ω w μ v x) =
      -closureIntegral G Ω μ
        (carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u v) := by
  rw [interiorIntegral_mul_subgraphLaplacian_eq G Ω w μ hw hμ u v]
  have hbd : boundaryIntegral G Ω μ (fun z ↦ u z * normalDeriv G Ω w μ v z) = 0 := by
    classical
    have hfin := Fintype.ofFinite V
    exact Finset.sum_eq_zero fun z hz ↦ by
      dsimp only; rw [hv z (Finset.mem_filter.mp hz).2, mul_zero, mul_zero]
  rw [hbd, add_zero]

/-- Reciprocal-difference estimate on `closureGraph G Ω` with homogeneous Neumann boundary
conditions: `∫_Ω (1 - e / u) Δ_Ω u dμ ≤ -(e / M^2) * ∫_{barΩ} |∇ u|^2 dμ`. -/
theorem interiorIntegral_one_sub_div_mul_subgraphLaplacian_le
    (u : closureVertices G Ω → ℝ) (e M : ℝ)
    (hw_symm : ∀ x y, G.Adj x y → w x y = w y x) (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hu_pos : ∀ x : closureVertices G Ω, 0 < u x) (hu_le : ∀ x : closureVertices G Ω, u x ≤ M)
    (he : 0 < e) (hM : 0 < M)
    (hneu : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u z = 0) :
    interiorIntegral G Ω μ (fun x ↦ (1 - e / u x) * subgraphLaplacian G Ω w μ u x) ≤
      -(e / M ^ 2) * closureIntegral G Ω μ
        (fun x ↦ gradNorm (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u x ^ 2) := by
  have hle := graphIntegral_one_sub_div_mul_graphLaplacian_le (closureGraph G Ω)
    (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) u e M
    (fun a b h ↦ hw_symm a.1 b.1 h.1) (fun a b h ↦ hw_nonneg a.1 b.1 h.1)
    (fun a ↦ hμ a.1 a.2) hu_pos hu_le he hM
  rw [← closureIntegral_eq_graphIntegral, ← closureIntegral_eq_graphIntegral] at hle
  simp only [← subgraphLaplacian_def] at hle
  have heq : closureIntegral G Ω μ (fun x ↦ (1 - e / u x) * subgraphLaplacian G Ω w μ u x) =
      interiorIntegral G Ω μ (fun x ↦ (1 - e / u x) * subgraphLaplacian G Ω w μ u x) := by
    rw [closureIntegral_eq_interiorIntegral_add_boundaryIntegral]
    have hbd :
        boundaryIntegral G Ω μ (fun x ↦ (1 - e / u x) * subgraphLaplacian G Ω w μ u x) = 0 := by
      classical
      have hfin := Fintype.ofFinite V
      exact Finset.sum_eq_zero fun z hz ↦ by
        dsimp only
        rw [subgraphLaplacian_eq_neg_normalDeriv G Ω w μ hw_symm u z (Finset.mem_filter.mp hz).2,
          hneu z (Finset.mem_filter.mp hz).2]; ring
    rw [hbd, add_zero]
  rwa [heq] at hle

/-! ### Harmonic Boundary Extension and Interior Maximum Principles -/

/-- Harmonic (zero-normal-derivative) boundary extension of `f : Ω → ℝ` to `closureVertices G Ω`. -/
noncomputable def boundaryExtension (f : Ω → ℝ) (x : closureVertices G Ω) : ℝ := by
  classical
  have hfin := Fintype.ofFinite V
  exact if hx : x.1 ∈ Ω then f ⟨x.1, hx⟩
  else (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1)⁻¹ *
    ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1 * f y

@[simp, grind =] theorem boundaryExtension_interior (f : Ω → ℝ) (x : closureVertices G Ω)
    (hx : x.1 ∈ Ω) : boundaryExtension G Ω w f x = f ⟨x.1, hx⟩ := by
  classical
  simp [boundaryExtension, hx]

/-- Evaluation of `boundaryExtension G Ω w f` on an interior vertex `y : Ω`. -/
theorem boundaryExtension_coe (f : Ω → ℝ) (y : Ω) :
    boundaryExtension G Ω w f ⟨y.1, Or.inl y.2⟩ = f y :=
  boundaryExtension_interior G Ω w f ⟨y.1, Or.inl y.2⟩ y.2

/-- Sum formula for `boundaryExtension` on boundary vertices `z ∉ Ω`. -/
theorem boundaryExtension_boundary_eq_sum [Fintype Ω] [DecidableRel G.Adj]
    (f : Ω → ℝ) (z : closureVertices G Ω) (hz : z.1 ∉ Ω) :
    boundaryExtension G Ω w f z =
      (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1), w z.1 y.1)⁻¹ *
        ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1), w z.1 y.1 * f y := by
  dsimp [boundaryExtension]; rw [dite_eq_right (fun h ↦ absurd h hz)]
  refine congrArg₂ (· * ·) (congrArg (·⁻¹) (Finset.sum_congr ?_ (fun _ _ ↦ rfl)))
    (Finset.sum_congr ?_ (fun _ _ ↦ rfl)) <;>
    exact Finset.ext fun y ↦ by simp only [Finset.mem_filter, Finset.mem_univ]

private lemma normalDeriv_eq_sub_sum [Fintype Ω] [DecidableRel G.Adj]
    (u : closureVertices G Ω → ℝ) (z : closureVertices G Ω) :
    normalDeriv G Ω w μ u z = (μ z.1)⁻¹ *
      (u z * (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1), w z.1 y.1) -
        ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1),
          w z.1 y.1 * u ⟨y.1, Or.inl y.2⟩) := by
  rw [normalDeriv_eq_sum_interior]
  set S := Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1)
  rw [show (∑ y ∈ S, (u z - u ⟨y.1, Or.inl y.2⟩) * (w z.1 y.1 / μ z.1)) =
      (μ z.1)⁻¹ * ∑ y ∈ S, (u z * w z.1 y.1 - w z.1 y.1 * u ⟨y.1, Or.inl y.2⟩)
    from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

omit [Finite V] in
private lemma boundary_neighbor_weight_pos [Fintype Ω] [DecidableRel G.Adj]
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {z : V} (hz : z ∈ vertexBoundary G Ω) :
    0 < ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj z y), w z y.1 := by
  rcases hz.2 with ⟨y₀, hy₀, hadj₀⟩
  exact Finset.sum_pos (fun y hy ↦ hw z y.1 (Finset.mem_filter.mp hy).2)
    ⟨⟨y₀, hy₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩⟩

/-- Vanishing outward normal derivative of `boundaryExtension G Ω w f` at `z ∈ ∂Ω`. -/
theorem normalDeriv_boundaryExtension (f : Ω → ℝ) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (z : closureVertices G Ω) (hz : z.1 ∈ vertexBoundary G Ω) :
    normalDeriv G Ω w μ (boundaryExtension G Ω w f) z = 0 := by
  classical
  have hfin := Fintype.ofFinite V; rw [normalDeriv_eq_sub_sum]
  set S := Finset.univ.filter (fun y : Ω ↦ G.Adj z.1 y.1)
  have hW0 : (∑ y ∈ S, w z.1 y.1) ≠ 0 := (boundary_neighbor_weight_pos G Ω w hw hz).ne'
  have hint : (∑ y ∈ S, w z.1 y.1 * boundaryExtension G Ω w f ⟨y.1, Or.inl y.2⟩) =
      ∑ y ∈ S, w z.1 y.1 * f y := Finset.sum_congr rfl fun y _ ↦ by rw [boundaryExtension_coe]
  rw [hint, boundaryExtension_boundary_eq_sum G Ω w f z hz.1,
    show ((∑ y ∈ S, w z.1 y.1)⁻¹ * ∑ y ∈ S, w z.1 y.1 * f y) * (∑ y ∈ S, w z.1 y.1) -
      ∑ y ∈ S, w z.1 y.1 * f y = 0 from by field_simp; ring, mul_zero]

/-- Characterization of zero outward normal derivative on `∂Ω`: `u` has vanishing normal
derivative on `∂Ω` iff `u` equals the harmonic boundary extension of its restriction to `Ω`. -/
theorem eq_boundaryExtension_iff_normalDeriv_zero
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0)
    (u : closureVertices G Ω → ℝ) :
    (∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω → normalDeriv G Ω w μ u z = 0) ↔
      u = boundaryExtension G Ω w (fun y ↦ u ⟨y.1, Or.inl y.2⟩) := by
  constructor
  · intro h; ext x
    by_cases hx : x.1 ∈ Ω
    · rw [boundaryExtension_interior G Ω w _ x hx]
    · have hx_bd : x.1 ∈ vertexBoundary G Ω := x.2.resolve_left hx
      classical
      have hfin := Fintype.ofFinite V; have hnd := h x hx_bd; rw [normalDeriv_eq_sub_sum] at hnd
      set S := Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1)
      have hW0 : (∑ y ∈ S, w x.1 y.1) ≠ 0 := (boundary_neighbor_weight_pos G Ω w hw hx_bd).ne'
      have hdiff : u x * (∑ y ∈ S, w x.1 y.1) - ∑ y ∈ S, w x.1 y.1 * u ⟨y.1, Or.inl y.2⟩ = 0 :=
        (mul_eq_zero.mp hnd).resolve_left (inv_ne_zero (hμ x.1 hx_bd))
      rw [boundaryExtension_boundary_eq_sum G Ω w _ x hx, ← sub_eq_zero.mp hdiff]
      dsimp only [S] at hW0 ⊢; field_simp
  · intro hu z hz; rw [hu]; exact normalDeriv_boundaryExtension G Ω w μ _ hw z hz

/-- Harmonic boundary extension as an `ℝ`-linear map `(Ω → ℝ) →ₗ[ℝ] (closureVertices G Ω → ℝ)`. -/
noncomputable def boundaryExtensionLinearMap : (Ω → ℝ) →ₗ[ℝ] (closureVertices G Ω → ℝ) where
  toFun := boundaryExtension G Ω w
  map_add' f g := by
    ext x
    classical
    by_cases hx : x.1 ∈ Ω
    · simp [boundaryExtension, hx]
    · simp only [boundaryExtension, hx, ↓reduceDIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    classical
    by_cases hx : x.1 ∈ Ω
    · simp [boundaryExtension, hx]
    · simp only [boundaryExtension, hx, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem boundaryExtensionLinearMap_apply (f : Ω → ℝ) :
    boundaryExtensionLinearMap G Ω w f = boundaryExtension G Ω w f := rfl

/-- Lower bound preservation for `boundaryExtension` from `Ω` to `barΩ`. -/
theorem le_boundaryExtension_of_forall_le (f : Ω → ℝ) (c : ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hf : ∀ y : Ω, c ≤ f y)
    (x : closureVertices G Ω) : c ≤ boundaryExtension G Ω w f x := by
  by_cases hx : x.1 ∈ Ω
  · rw [boundaryExtension_interior G Ω w f x hx]; exact hf ⟨x.1, hx⟩
  · have hx_bd : x.1 ∈ vertexBoundary G Ω := x.2.resolve_left hx
    classical
    have hfin := Fintype.ofFinite V; rw [boundaryExtension_boundary_eq_sum G Ω w f x hx]
    set S := Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1)
    have hW := boundary_neighbor_weight_pos G Ω w hw hx_bd
    have hW0 : (∑ y ∈ S, w x.1 y.1) ≠ 0 := hW.ne'
    have hsum : (∑ y ∈ S, w x.1 y.1) * c ≤ ∑ y ∈ S, w x.1 y.1 * f y := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun y hy ↦
        mul_le_mul_of_nonneg_left (hf y) (hw x.1 y.1 (Finset.mem_filter.mp hy).2).le
    rw [show c = (∑ y ∈ S, w x.1 y.1)⁻¹ * ((∑ y ∈ S, w x.1 y.1) * c) from by field_simp]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW.le)

/-- Upper bound preservation for `boundaryExtension` from `Ω` to `barΩ`. -/
theorem boundaryExtension_le_of_forall_le (f : Ω → ℝ) (c : ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hf : ∀ y : Ω, f y ≤ c)
    (x : closureVertices G Ω) : boundaryExtension G Ω w f x ≤ c := by
  have h := le_boundaryExtension_of_forall_le G Ω w (-f) (-c) hw (fun y ↦ neg_le_neg (hf y)) x
  rw [show boundaryExtension G Ω w (-f) x = -boundaryExtension G Ω w f x
    from congrFun ((boundaryExtensionLinearMap G Ω w).map_neg f) x] at h; linarith

/-- Strict lower bound preservation for `boundaryExtension` from `Ω` to `barΩ`. -/
theorem lt_boundaryExtension_of_forall_lt (f : Ω → ℝ) (c : ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hf : ∀ y : Ω, c < f y)
    (x : closureVertices G Ω) : c < boundaryExtension G Ω w f x := by
  by_cases hx : x.1 ∈ Ω
  · rw [boundaryExtension_interior G Ω w f x hx]; exact hf ⟨x.1, hx⟩
  · have hx_bd : x.1 ∈ vertexBoundary G Ω := x.2.resolve_left hx
    classical
    have hfin := Fintype.ofFinite V; rw [boundaryExtension_boundary_eq_sum G Ω w f x hx]
    set S := Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1)
    have hW := boundary_neighbor_weight_pos G Ω w hw hx_bd
    have hW0 : (∑ y ∈ S, w x.1 y.1) ≠ 0 := hW.ne'
    rcases hx_bd.2 with ⟨y₀, hy₀, hadj₀⟩
    have hsum : (∑ y ∈ S, w x.1 y.1) * c < ∑ y ∈ S, w x.1 y.1 * f y := by
      rw [Finset.sum_mul]; exact Finset.sum_lt_sum_of_nonempty
        ⟨⟨y₀, hy₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩⟩
        fun y hy ↦ mul_lt_mul_of_pos_left (hf y) (hw x.1 y.1 (Finset.mem_filter.mp hy).2)
    rw [show c = (∑ y ∈ S, w x.1 y.1)⁻¹ * ((∑ y ∈ S, w x.1 y.1) * c) from by field_simp]
    exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hW)

/-- Strict upper bound preservation for `boundaryExtension` from `Ω` to `barΩ`. -/
theorem boundaryExtension_lt_of_forall_lt (f : Ω → ℝ) (c : ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hf : ∀ y : Ω, f y < c)
    (x : closureVertices G Ω) : boundaryExtension G Ω w f x < c := by
  have h := lt_boundaryExtension_of_forall_lt G Ω w (-f) (-c) hw (fun y ↦ neg_lt_neg (hf y)) x
  rw [show boundaryExtension G Ω w (-f) x = -boundaryExtension G Ω w f x
    from congrFun ((boundaryExtensionLinearMap G Ω w).map_neg f) x] at h; linarith

/-- Interior minimum principle: `Δ_Ω (boundaryExtension G Ω w f)(x) ≥ 0` at a minimum `x ∈ Ω`. -/
theorem subgraphLaplacian_boundaryExtension_nonneg_of_isMin (f : Ω → ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (x : Ω) (hmin : ∀ y : Ω, f x ≤ f y) :
    0 ≤ subgraphLaplacian G Ω w μ (boundaryExtension G Ω w f) ⟨x.1, Or.inl x.2⟩ := by
  refine graphLaplacian_nonneg_of_isMin (closureGraph G Ω) (fun a b ↦ w a.1 b.1)
    (fun a ↦ μ a.1) (boundaryExtension G Ω w f) ⟨x.1, Or.inl x.2⟩
    (fun y hadj ↦ (hw y.1 x.1 ((G.adj_comm x.1 y.1).mp hadj.1)).le) (hμ x.1 x.2) fun y ↦ ?_
  rw [boundaryExtension_coe]; exact le_boundaryExtension_of_forall_le G Ω w f (f x) hw hmin y

/-- Interior maximum principle: `Δ_Ω (boundaryExtension G Ω w f)(x) ≤ 0` at a maximum `x ∈ Ω`. -/
theorem subgraphLaplacian_boundaryExtension_nonpos_of_isMax (f : Ω → ℝ)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (x : Ω) (hmax : ∀ y : Ω, f y ≤ f x) :
    subgraphLaplacian G Ω w μ (boundaryExtension G Ω w f) ⟨x.1, Or.inl x.2⟩ ≤ 0 := by
  refine graphLaplacian_nonpos_of_isMax (closureGraph G Ω) (fun a b ↦ w a.1 b.1)
    (fun a ↦ μ a.1) (boundaryExtension G Ω w f) ⟨x.1, Or.inl x.2⟩
    (fun y hadj ↦ (hw y.1 x.1 ((G.adj_comm x.1 y.1).mp hadj.1)).le) (hμ x.1 x.2) fun y ↦ ?_
  rw [boundaryExtension_coe]; exact boundaryExtension_le_of_forall_le G Ω w f (f x) hw hmax y

end SubgraphCalculus

/-! ### Effective Interior Walk Connectivity -/

private lemma cons_interior_chain {α : Type*} {R : α → α → Prop} {a c b : α} (hac : R a c) :
    (∃ l : List α, l.head? = some c ∧ l.getLast? = some b ∧ l.IsChain R) →
    ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain R
  | ⟨[], h, _, _⟩ => by simp at h
  | ⟨hd :: tl, hh, hl, hc⟩ => by
    cases Option.some.inj hh; exact ⟨a :: c :: tl, rfl, hl, .cons_cons hac hc⟩

private lemma exists_interior_chain_of_walk_aux {V : Type*} (G : SimpleGraph V) (Ω : Set V) :
    ∀ (n : ℕ) (u v : closureVertices G Ω) (p : (closureGraph G Ω).Walk u v)
      (hu : u.1 ∈ Ω) (hv : v.1 ∈ Ω), p.length ≤ n →
      ∃ l : List Ω, l.head? = some ⟨u.1, hu⟩ ∧ l.getLast? = some ⟨v.1, hv⟩ ∧
        l.IsChain (fun a b ↦ G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1)
  | _, u, _, .nil, hu, hv, _ => ⟨[⟨u.1, hu⟩], rfl, rfl, .singleton _⟩
  | _, u, v, .cons hadj .nil, hu, hv, _ =>
    ⟨[⟨u.1, hu⟩, ⟨v.1, hv⟩], rfl, rfl, .cons_cons (Or.inl hadj.1) (.singleton _)⟩
  | n + 1, u, v, .cons (v := m) hadj (.cons (v := w) hadj2 r), hu, hv, hlen => by
    by_cases hm : m.1 ∈ Ω
    · exact cons_interior_chain (Or.inl hadj.1) (exists_interior_chain_of_walk_aux G Ω n m v
        (.cons hadj2 r) hm hv (Nat.le_of_succ_le_succ hlen))
    · exact cons_interior_chain (Or.inr ⟨m.1, m.2.resolve_left hm, hadj.1, hadj2.1⟩)
        (exists_interior_chain_of_walk_aux G Ω n w v r (hadj2.2.resolve_left hm) hv
          (Nat.le_of_lt (Nat.le_of_succ_le_succ hlen)))

/-- Effective interior walk connectivity when `closureGraph G Ω` is connected. -/
theorem exists_interior_chain_of_closure_connected {V : Type*} (G : SimpleGraph V) (Ω : Set V)
    (hconn : (closureGraph G Ω).Connected) (x y : Ω) :
    ∃ l : List Ω, l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun a b ↦
      G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1) := by
  obtain ⟨p⟩ := hconn ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩
  exact exists_interior_chain_of_walk_aux G Ω p.length _ _ p x.2 y.2 le_rfl

private lemma reflTransGen_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ (xs : List α) (a b : α), xs.head? = some a → xs.getLast? = some b →
      xs.IsChain R → Relation.ReflTransGen R a b
  | [], _, _, h, _, _ => by simp at h
  | [_], a, b, ha, hb, _ => by cases Option.some.inj ha; cases Option.some.inj hb; rfl
  | _ :: y :: tl, a, b, ha, hb, hc => by
    cases Option.some.inj ha; rw [List.isChain_cons_cons] at hc
    exact .head hc.1 (reflTransGen_of_isChain (y :: tl) y b rfl hb hc.2)

/-- Reflexive-transitive closure form of effective interior connectivity. -/
theorem reflTransGen_interiorAdj_of_closure_connected {V : Type*} (G : SimpleGraph V) (Ω : Set V)
    (hconn : (closureGraph G Ω).Connected) (x y : Ω) :
    Relation.ReflTransGen (fun a b : Ω ↦
      G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1) x y := by
  rcases exists_interior_chain_of_closure_connected G Ω hconn x y with ⟨l, h1, h2, h3⟩
  exact reflTransGen_of_isChain l x y h1 h2 h3

end Papers.arxiv_2210_04507
