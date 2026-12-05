module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Subgradient Uncertainty Quantification Foundations and Level-Set Geometry

Functional-analytic and convex-optimization foundations for subgradient uncertainty quantification
on real Hilbert spaces `H` and Bochner spaces `MeasureTheory.Lp E 2 π`: expected objectives,
pointwise `L²_π` subgradients, Hilbert subdifferentials (`Optimization.erealSubdifferential`),
orthogonal truncation onto finite-level basis subspaces, subgradient monotonicity,
`L²_π`-Lipschitz bounds, sublevel/level sets, Hilbert projections, normal cones
(`Optimization.normalCone`), Moreau–Rockafellar decomposition, first-order residuals `rhoEps` and
`BEps`, metric-projection error bounds, and a 2-dimensional `Lp ℝ 2` witness on `Bool`.

## Main declarations

- `Papers.arxiv_2207_02078.expectedObj`, `Papers.arxiv_2207_02078.IsPointwiseSubgrad`,
  `Papers.arxiv_2207_02078.subdiff`, `Papers.arxiv_2207_02078.subdiffOn`,
  `Papers.arxiv_2207_02078.mem_subdiff_expectedObj_of_isPointwiseSubgrad`,
  `Papers.arxiv_2207_02078.basisSubspace`, `Papers.arxiv_2207_02078.truncSubgrad`,
  `Papers.arxiv_2207_02078.truncSubdiff`,
  `Papers.arxiv_2207_02078.truncSubgrad_basisSubspace_eq_sum`,
  `Papers.arxiv_2207_02078.inner_truncSubdiff_le_sub`,
  `Papers.arxiv_2207_02078.sub_le_inner_truncSubdiff`,
  `Papers.arxiv_2207_02078.expectedObj_sub_le_inner_truncSubdiff`,
  `Papers.arxiv_2207_02078.not_truncSubgrad_reversed_ineq`,
  `Papers.arxiv_2207_02078.inner_sub_subdiffOn_nonneg`,
  `Papers.arxiv_2207_02078.IsL2Lipschitz`,
  `Papers.arxiv_2207_02078.abs_expectedObj_sub_le_of_isL2Lipschitz`,
  `Papers.arxiv_2207_02078.norm_le_of_mem_subdiff_of_lipschitz`
- `Papers.arxiv_2207_02078.optVal`, `Papers.arxiv_2207_02078.optSet`,
  `Papers.arxiv_2207_02078.mem_optSet_expectedObj_of_ae_min`,
  `Papers.arxiv_2207_02078.sublevelSet`, `Papers.arxiv_2207_02078.levelSet`,
  `Papers.arxiv_2207_02078.closestInSublevel`, `Papers.arxiv_2207_02078.closestOpt`,
  `Papers.arxiv_2207_02078.mem_levelSet_closestInSublevel_of_notMem`,
  `Papers.arxiv_2207_02078.normalCone_univ`, `Papers.arxiv_2207_02078.normalCone_submodule`,
  `Papers.arxiv_2207_02078.firstOrderResidual`,
  `Papers.arxiv_2207_02078.subdiff_nonempty_of_continuous_convex`,
  `Papers.arxiv_2207_02078.subdiffOn_eq_subdiff_add_normalCone`,
  `Papers.arxiv_2207_02078.rhoEps`, `Papers.arxiv_2207_02078.BEps`,
  `Papers.arxiv_2207_02078.norm_sub_closestInSublevel_le_div_rhoEps`,
  `Papers.arxiv_2207_02078.div_BEps_le_rhoEps`,
  `Papers.arxiv_2207_02078.norm_sub_closestInSublevel_le_infDist_div_eps`,
  `Papers.arxiv_2207_02078.norm_sub_closestInSublevel_le_BEps_div_eps`,
  `Papers.arxiv_2207_02078.norm_sub_closestInSublevel_expectedObj_le_div_rhoEps`,
  `Papers.arxiv_2207_02078.norm_sub_closestInSublevel_expectedObj_le_BEps_div_eps`,
  `Papers.arxiv_2207_02078.exists_nondegenerate_bool_l2_witness`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- `\label{section::AlgoIntro}` (`Definition 2.1`, UQ Problem),
  `\label{eqn::SubgradDef}`: `expectedObj`, `mem_optSet_expectedObj_of_ae_min`,
  `IsPointwiseSubgrad`, `subdiff`, `subdiffOn`,
  `mem_subdiff_expectedObj_of_isPointwiseSubgrad`, `basisSubspace`, `truncSubgrad`, `truncSubdiff`,
  `truncSubgrad_basisSubspace_eq_sum`, `inner_sub_subdiffOn_nonneg`, `IsL2Lipschitz`,
  `abs_expectedObj_sub_le_of_isL2Lipschitz`, `norm_le_of_mem_subdiff_of_lipschitz`.
- Appendix A.1 auxiliary lemma (lines 697–702): `inner_truncSubdiff_le_sub`,
  `sub_le_inner_truncSubdiff`, `expectedObj_sub_le_inner_truncSubdiff`,
  `not_truncSubgrad_reversed_ineq`.
- `\label{sec::GenSubUQ}` (Section 4.1, lines 315–352): `optVal`, `optSet`, `sublevelSet`,
  `levelSet`, `closestInSublevel`, `closestOpt`, `firstOrderResidual`, `rhoEps`, `BEps`.
- `\label{lem::wTechLem}`: `norm_sub_closestInSublevel_le_div_rhoEps`,
  `norm_sub_closestInSublevel_expectedObj_le_div_rhoEps`.
- `\label{lem::Bep}`: `div_BEps_le_rhoEps`, `norm_sub_closestInSublevel_le_infDist_div_eps`,
  `norm_sub_closestInSublevel_le_BEps_div_eps`,
  `norm_sub_closestInSublevel_expectedObj_le_BEps_div_eps`.

## Formalization Notes

- Appendix A.1 (lines 697–702): `E_π(f(x) - f(y)) ≥ ⟨g_x, x - y⟩_π` reverses the convex subgradient
  direction used in line 730; for the convex `1`-Lipschitz function `f(u, θ) = max 0 u` at `x = 0`,
  `y = -1` with `g_x = 1`, `0 < 1` (`not_truncSubgrad_reversed_ineq`). The sound bound
  `E_π(f(x) - f(y)) ≤ ⟨g_x, x - y⟩_π` is proved in `sub_le_inner_truncSubdiff` and
  `expectedObj_sub_le_inner_truncSubdiff`.
- Section 4.1 (`lem::wTechLem`, `lem::Bep`): division by `ρ_ε` and `B_ε` requires `0 < rhoEps`
  (and `0 < BEps` with boundedness above of level-set distances to `optSet`), together with
  `BddBelow (F '' Ω)` and `(optSet F Ω).Nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02078

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

section SubdiffHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential of `F : H → ℝ` at `x : H` on the whole Hilbert space `H`. -/
noncomputable def subdiff (F : H → ℝ) (x : H) : Set H :=
  Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x

theorem subdiff_def (F : H → ℝ) (x : H) :
    subdiff F x = Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x := rfl

@[simp, grind =]
theorem mem_subdiff_iff {F : H → ℝ} {x g : H} :
    g ∈ subdiff F x ↔ ∀ y : H, F x + ⟪g, y - x⟫_ℝ ≤ F y := by
  rw [subdiff_def, Optimization.mem_erealSubdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and]
  refine forall_congr' fun y ↦ ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]

/-- Constrained subdifferential of `F : H → ℝ` relative to `Ω : Set H` at `x : H`. -/
noncomputable def subdiffOn (F : H → ℝ) (Ω : Set H) (x : H) : Set H :=
  Optimization.erealSubdifferential
    (fun y ↦ @ite EReal (y ∈ Ω) (Classical.propDecidable _) (F y : EReal) ⊤) x

theorem subdiffOn_def (F : H → ℝ) (Ω : Set H) (x : H) :
    subdiffOn F Ω x = Optimization.erealSubdifferential
      (fun y ↦ @ite EReal (y ∈ Ω) (Classical.propDecidable _) (F y : EReal) ⊤) x := rfl

@[simp, grind =]
theorem mem_subdiffOn_iff {F : H → ℝ} {Ω : Set H} {x g : H} :
    g ∈ subdiffOn F Ω x ↔ x ∈ Ω ∧ ∀ y ∈ Ω, F x + ⟪g, y - x⟫_ℝ ≤ F y := by
  rw [subdiffOn_def, Optimization.mem_erealSubdifferential_iff]
  by_cases hx : x ∈ Ω
  · simp only [hx, ↓reduceIte, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
    · have hy' := h y; simp only [hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
      exact hy'
    · by_cases hy : y ∈ Ω
      · simp only [hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact h y hy
      · simp only [hy, ↓reduceIte, le_top]
  · simp [hx]

@[simp]
theorem subdiffOn_univ (F : H → ℝ) (x : H) : subdiffOn F univ x = subdiff F x := by
  ext g; simp [mem_subdiffOn_iff, mem_subdiff_iff]

/-- Every global subgradient of `F` at `x ∈ Ω` restricts to a subgradient on `Ω`. -/
theorem subdiff_subset_subdiffOn (F : H → ℝ) {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    subdiff F x ⊆ subdiffOn F Ω x := fun _ hg ↦
  mem_subdiffOn_iff.mpr ⟨hx, fun y _ ↦ mem_subdiff_iff.mp hg y⟩

/-- Monotonicity of the constrained subdifferential on `Ω`. -/
theorem inner_sub_subdiffOn_nonneg {F : H → ℝ} {Ω : Set H} {x₁ x₂ g₁ g₂ : H}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hg₁ : g₁ ∈ subdiffOn F Ω x₁)
    (hg₂ : g₂ ∈ subdiffOn F Ω x₂) : 0 ≤ ⟪g₁ - g₂, x₁ - x₂⟫_ℝ := by
  have h₁ := (mem_subdiffOn_iff.mp hg₁).2 x₂ hx₂
  have h₂ := (mem_subdiffOn_iff.mp hg₂).2 x₁ hx₁
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h₁; rw [inner_sub_left]; linarith

/-- Monotonicity of the global subdifferential on `H`. -/
theorem inner_sub_subdiff_nonneg {F : H → ℝ} {x₁ x₂ g₁ g₂ : H}
    (hg₁ : g₁ ∈ subdiff F x₁) (hg₂ : g₂ ∈ subdiff F x₂) : 0 ≤ ⟪g₁ - g₂, x₁ - x₂⟫_ℝ :=
  inner_sub_subdiffOn_nonneg (mem_univ x₁) (mem_univ x₂)
    (subdiff_subset_subdiffOn F (mem_univ x₁) hg₁)
    (subdiff_subset_subdiffOn F (mem_univ x₂) hg₂)

/-- Every global subgradient of an `L`-Lipschitz functional `F : H → ℝ` has norm at most `L`. -/
theorem norm_le_of_mem_subdiff_of_lipschitz {F : H → ℝ} {x g : H} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ u v : H, |F u - F v| ≤ L * ‖u - v‖) (hg : g ∈ subdiff F x) :
    ‖g‖ ≤ L := by
  by_cases hg0 : g = 0
  · simpa [hg0] using hL
  · have hstep := (mem_subdiff_iff.mp hg) (x + g); have hlip_step := hlip (x + g) x
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hstep
    rw [add_sub_cancel_left] at hlip_step
    have hle := (le_abs_self _).trans hlip_step
    exact le_of_mul_le_mul_right (by nlinarith [sq ‖g‖]) (norm_pos_iff.mpr hg0)

/-- Finite-level subspace spanned by the first `m` vectors of a sequence `B : ℕ → H`. -/
def basisSubspace (B : ℕ → H) (m : ℕ) : Submodule ℝ H := Submodule.span ℝ (B '' Set.Iio m)

theorem basisSubspace_def (B : ℕ → H) (m : ℕ) :
    basisSubspace B m = Submodule.span ℝ (B '' Set.Iio m) := rfl

/-- Finite dimensionality of `basisSubspace B m`. -/
instance instFiniteDimensionalBasisSubspace (B : ℕ → H) (m : ℕ) :
    FiniteDimensional ℝ (basisSubspace B m) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image B)

/-- Completeness of `basisSubspace B m` as a finite-dimensional real subspace. -/
instance instCompleteSpaceBasisSubspace (B : ℕ → H) (m : ℕ) :
    CompleteSpace (basisSubspace B m) := FiniteDimensional.completeSpace ℝ (basisSubspace B m)

/-- Orthogonal truncation of a vector `g : H` onto a completeSpace subspace `V : Submodule ℝ H`. -/
noncomputable def truncSubgrad (V : Submodule ℝ H) [CompleteSpace V] (g : H) : H :=
  (V.orthogonalProjectionOnto g : H)

theorem truncSubgrad_def (V : Submodule ℝ H) [CompleteSpace V] (g : H) :
    truncSubgrad V g = (V.orthogonalProjectionOnto g : H) := rfl

@[simp]
theorem truncSubgrad_eq_starProjection (V : Submodule ℝ H) [CompleteSpace V] (g : H) :
    truncSubgrad V g = V.starProjection g := rfl

/-- Orthogonal truncation lands in the subspace `V`. -/
theorem truncSubgrad_mem (V : Submodule ℝ H) [CompleteSpace V] (g : H) :
    truncSubgrad V g ∈ V := V.starProjection_apply_mem g

/-- Vectors already in `V` are fixed by `truncSubgrad V`. -/
theorem truncSubgrad_eq_self_of_mem {V : Submodule ℝ H} [CompleteSpace V] {v : H} (hv : v ∈ V) :
    truncSubgrad V v = v := V.starProjection_eq_self_iff.mpr hv

/-- Self-adjointness property of `truncSubgrad V` against elements of `V`. -/
theorem inner_truncSubgrad_eq_of_mem_right (V : Submodule ℝ H) [CompleteSpace V] (g : H)
    {u : H} (hu : u ∈ V) : ⟪truncSubgrad V g, u⟫_ℝ = ⟪g, u⟫_ℝ :=
  V.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨u, hu⟩ g

/-- Non-expansiveness of `truncSubgrad V` in norm. -/
theorem norm_truncSubgrad_le (V : Submodule ℝ H) [CompleteSpace V] (g : H) :
    ‖truncSubgrad V g‖ ≤ ‖g‖ := V.norm_starProjection_apply_le g

/-- Truncated subdifferential of `F : H → ℝ` onto a completeSpace subspace `V : Submodule ℝ H`
at `x`. -/
noncomputable def truncSubdiff (V : Submodule ℝ H) [CompleteSpace V] (F : H → ℝ) (x : H) : Set H :=
  truncSubgrad V '' subdiff F x

theorem truncSubdiff_def (V : Submodule ℝ H) [CompleteSpace V] (F : H → ℝ) (x : H) :
    truncSubdiff V F x = truncSubgrad V '' subdiff F x := rfl

@[simp, grind =]
theorem mem_truncSubdiff_iff {V : Submodule ℝ H} [CompleteSpace V] {F : H → ℝ} {x g' : H} :
    g' ∈ truncSubdiff V F x ↔ ∃ g ∈ subdiff F x, truncSubgrad V g = g' := Iff.rfl

/-- Orthogonal expansion of `truncSubgrad (basisSubspace B m) g` along an orthonormal sequence
`B`. -/
theorem truncSubgrad_basisSubspace_eq_sum {B : ℕ → H} (hB : Orthonormal ℝ B) (m : ℕ) (g : H) :
    truncSubgrad (basisSubspace B m) g = ∑ i ∈ Finset.range m, ⟪B i, g⟫_ℝ • B i := by
  rw [truncSubgrad_eq_starProjection]
  have hs_mem : (∑ i ∈ Finset.range m, ⟪B i, g⟫_ℝ • B i) ∈ basisSubspace B m :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hs_mem ?_
  intro w hw
  rw [basisSubspace_def, show B '' Set.Iio m = B '' (Finset.range m : Set ℕ) by ext; simp] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
  rintro _ ⟨j, hj, rfl⟩; have hj' : j ∈ Finset.range m := hj
  rw [inner_sub_left, sum_inner]
  have hsum : ∑ i ∈ Finset.range m, ⟪⟪B i, g⟫_ℝ • B i, B j⟫_ℝ = ⟪g, B j⟫_ℝ := by
    calc ∑ i ∈ Finset.range m, ⟪⟪B i, g⟫_ℝ • B i, B j⟫_ℝ
        = ∑ i ∈ Finset.range m, if i = j then ⟪B i, g⟫_ℝ else 0 := Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_left, orthonormal_iff_ite.mp hB i j]; split_ifs <;> ring
      _ = ⟪g, B j⟫_ℝ := by simp [hj', real_inner_comm]
  linarith

/-- Every `g' ∈ truncSubdiff V F x` satisfies `⟪g', y - x⟫_ℝ ≤ F y - F x` for `x, y ∈ V`. -/
theorem inner_truncSubdiff_le_sub {V : Submodule ℝ H} [CompleteSpace V] {F : H → ℝ}
    {x y g' : H} (hx : x ∈ V) (hy : y ∈ V) (hg' : g' ∈ truncSubdiff V F x) :
    ⟪g', y - x⟫_ℝ ≤ F y - F x := by
  rcases hg' with ⟨g, hg, rfl⟩
  rw [inner_truncSubgrad_eq_of_mem_right V g (V.sub_mem hy hx)]
  linarith [mem_subdiff_iff.mp hg y]

/-- Equivalent form of the truncated subgradient inequality on `V`: `F x - F y ≤ ⟪g', x - y⟫_ℝ`. -/
theorem sub_le_inner_truncSubdiff {V : Submodule ℝ H} [CompleteSpace V] {F : H → ℝ}
    {x y g' : H} (hx : x ∈ V) (hy : y ∈ V) (hg' : g' ∈ truncSubdiff V F x) :
    F x - F y ≤ ⟪g', x - y⟫_ℝ := by
  have h := inner_truncSubdiff_le_sub hx hy hg'
  rw [show y - x = -(x - y) by abel, inner_neg_right] at h; linarith

/-- Truncated subgradients at `x ∈ V` belong to `subdiffOn F V x`. -/
theorem truncSubdiff_subset_subdiffOn {V : Submodule ℝ H} [CompleteSpace V] {F : H → ℝ}
    {x : H} (hx : x ∈ V) : truncSubdiff V F x ⊆ subdiffOn F (V : Set H) x :=
  fun _ hg' ↦ mem_subdiffOn_iff.mpr
    ⟨hx, fun _ hy ↦ by linarith [inner_truncSubdiff_le_sub hx hy hg']⟩

end SubdiffHilbert

section ExpectedObjL2

variable {Θ E : Type*} [MeasurableSpace Θ] (π : Measure Θ) [NormedAddCommGroup E]

/-- Expected objective functional `x ↦ ∫ θ, f (x θ) θ ∂π` on `MeasureTheory.Lp E 2 π`. -/
noncomputable def expectedObj (f : E → Θ → ℝ) (x : Lp E 2 π) : ℝ := ∫ θ, f (x θ) θ ∂π

theorem expectedObj_def (f : E → Θ → ℝ) (x : Lp E 2 π) :
    expectedObj π f x = ∫ θ, f (x θ) θ ∂π := rfl

/-- `L²_π`-Lipschitz continuity of `f : E → Θ → ℝ` with constant `L` on `MeasureTheory.Lp E 2 π`. -/
def IsL2Lipschitz (f : E → Θ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x₁ x₂ : Lp E 2 π,
    MemLp (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) 2 π ∧
    ∫ θ, (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ∂π ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2

theorem isL2Lipschitz_def (f : E → Θ → ℝ) (L : ℝ) :
    IsL2Lipschitz π f L = (0 ≤ L ∧ ∀ x₁ x₂ : Lp E 2 π,
      MemLp (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) 2 π ∧
      ∫ θ, (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ∂π ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2) := rfl

@[simp, grind =]
theorem isL2Lipschitz_iff {f : E → Θ → ℝ} {L : ℝ} :
    IsL2Lipschitz π f L ↔ 0 ≤ L ∧ ∀ x₁ x₂ : Lp E 2 π,
      MemLp (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) 2 π ∧
      ∫ θ, (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ∂π ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2 := Iff.rfl

/-- Under a probability measure `π`, `L²_π`-Lipschitz `f` makes `expectedObj π f` `L`-Lipschitz. -/
theorem abs_expectedObj_sub_le_of_isL2Lipschitz {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L : ℝ} (hlip : IsL2Lipschitz π f L)
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π) (x₁ x₂ : Lp E 2 π) :
    |expectedObj π f x₁ - expectedObj π f x₂| ≤ L * ‖x₁ - x₂‖ := by
  rcases hlip with ⟨hL, hbound⟩; obtain ⟨hmem, hsq_int⟩ := hbound x₁ x₂
  let d : Θ → ℝ := fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ
  have hjensen : (∫ θ, d θ ∂π) ^ 2 ≤ ∫ θ, d θ ^ 2 ∂π :=
    (Even.convexOn_pow ⟨1, rfl⟩).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) ((hint x₁).sub (hint x₂)) hmem.integrable_sq
  rw [expectedObj_def, expectedObj_def, ← integral_sub (hint x₁) (hint x₂)]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
    (by calc |∫ θ, d θ ∂π| ^ 2 = (∫ θ, d θ ∂π) ^ 2 := sq_abs _
      _ ≤ (L * ‖x₁ - x₂‖) ^ 2 := (hjensen.trans hsq_int).trans_eq (by ring))

/-- Continuity of `expectedObj π f` on `Lp E 2 π` for an `L²_π`-Lipschitz objective. -/
theorem continuous_expectedObj_of_isL2Lipschitz {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L : ℝ} (hlip : IsL2Lipschitz π f L)
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π) :
    Continuous (expectedObj π f) := by
  let K : NNReal := ⟨L, hlip.1⟩
  refine (lipschitzWith_iff_dist_le_mul (K := K)).mpr (fun x₁ x₂ ↦ ?_) |>.continuous
  rw [Real.dist_eq, dist_eq_norm]; exact abs_expectedObj_sub_le_of_isL2Lipschitz hlip hint x₁ x₂

/-- Pointwise convexity of `u ↦ f u θ` implies convexity of `expectedObj π f` on `Lp E 2 π`. -/
theorem convexOn_univ_expectedObj [NormedSpace ℝ E] {π : Measure Θ} {f : E → Θ → ℝ}
    (hconv : ∀ᵐ θ ∂π, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π) :
    ConvexOn ℝ univ (expectedObj π f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expectedObj_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
  refine integral_mono_ae (hint (a • x + b • y))
    (((hint x).const_mul a).add ((hint y).const_mul b)) ?_
  filter_upwards [hconv, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y]
    with θ hconvθ hadd ha_smul hb_smul
  have hpt : (a • x + b • y : Lp E 2 π) θ = a • x θ + b • y θ := by
    rw [hadd, Pi.add_apply, ha_smul, hb_smul, Pi.smul_apply, Pi.smul_apply]
  rw [hpt]; exact hconvθ.2 (mem_univ _) (mem_univ _) ha hb hab

variable [InnerProductSpace ℝ E]

/-- Pointwise `π`-almost-everywhere subgradient relation on `MeasureTheory.Lp E 2 π`. -/
def IsPointwiseSubgrad (f : E → Θ → ℝ) (x g : Lp E 2 π) : Prop :=
  ∀ y : Lp E 2 π, ∀ᵐ θ ∂π, ⟪g θ, y θ - x θ⟫_ℝ ≤ f (y θ) θ - f (x θ) θ

theorem isPointwiseSubgrad_def (f : E → Θ → ℝ) (x g : Lp E 2 π) :
    IsPointwiseSubgrad π f x g =
      (∀ y : Lp E 2 π, ∀ᵐ θ ∂π, ⟪g θ, y θ - x θ⟫_ℝ ≤ f (y θ) θ - f (x θ) θ) := rfl

@[simp, grind =]
theorem isPointwiseSubgrad_iff {f : E → Θ → ℝ} {x g : Lp E 2 π} :
    IsPointwiseSubgrad π f x g ↔
      ∀ y : Lp E 2 π, ∀ᵐ θ ∂π, ⟪g θ, y θ - x θ⟫_ℝ ≤ f (y θ) θ - f (x θ) θ := Iff.rfl

/-- Integrating a pointwise `π`-a.e. subgradient yields a subgradient of `expectedObj π f`. -/
theorem mem_subdiff_expectedObj_of_isPointwiseSubgrad {π : Measure Θ} {f : E → Θ → ℝ}
    {x g : Lp E 2 π} (hsub : IsPointwiseSubgrad π f x g)
    (hint : ∀ y : Lp E 2 π, Integrable (fun θ ↦ f (y θ) θ) π) :
    g ∈ subdiff (expectedObj π f) x := by
  rw [mem_subdiff_iff]; intro y; rw [expectedObj_def, expectedObj_def, L2.inner_def]
  have hae : (fun θ ↦ ⟪g θ, (y - x : Lp E 2 π) θ⟫_ℝ) ≤ᵐ[π] fun θ ↦ f (y θ) θ - f (x θ) θ := by
    filter_upwards [Lp.coeFn_sub y x, hsub y] with θ hsub_fn hle
    have hpt : (y - x : Lp E 2 π) θ = y θ - x θ := hsub_fn; rwa [hpt]
  have hint_le := integral_mono_ae (L2.integrable_inner g (y - x)) ((hint y).sub (hint x)) hae
  have hsub_int : ∫ θ, (f (y θ) θ - f (x θ) θ) ∂π =
      ∫ θ, f (y θ) θ ∂π - ∫ θ, f (x θ) θ ∂π := integral_sub (hint y) (hint x)
  change ∫ θ, ⟪g θ, (y - x : Lp E 2 π) θ⟫_ℝ ∂π ≤ ∫ θ, (f (y θ) θ - f (x θ) θ) ∂π at hint_le
  linarith

/-- Truncated subgradient inequality specialized to `expectedObj π f` on `V`. -/
theorem expectedObj_sub_le_inner_truncSubdiff {π : Measure Θ} {f : E → Θ → ℝ}
    {V : Submodule ℝ (Lp E 2 π)} [CompleteSpace V] {x y g' : Lp E 2 π}
    (hx : x ∈ V) (hy : y ∈ V) (hg' : g' ∈ truncSubdiff V (expectedObj π f) x) :
    expectedObj π f x - expectedObj π f y ≤ ⟪g', x - y⟫_ℝ := sub_le_inner_truncSubdiff hx hy hg'

/-- Monotonicity of subgradients specialized to `expectedObj π f` on `Ω`. -/
theorem inner_sub_subdiffOn_expectedObj_nonneg {π : Measure Θ} {f : E → Θ → ℝ}
    {Ω : Set (Lp E 2 π)} {x₁ x₂ g₁ g₂ : Lp E 2 π}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hg₁ : g₁ ∈ subdiffOn (expectedObj π f) Ω x₁)
    (hg₂ : g₂ ∈ subdiffOn (expectedObj π f) Ω x₂) : 0 ≤ ⟪g₁ - g₂, x₁ - x₂⟫_ℝ :=
  inner_sub_subdiffOn_nonneg hx₁ hx₂ hg₁ hg₂

/-- Under `[IsProbabilityMeasure π]`, global subgradients of `expectedObj π f` have norm `≤ L`. -/
theorem norm_le_of_mem_subdiff_expectedObj_of_isL2Lipschitz {π : Measure Θ}
    [IsProbabilityMeasure π] {f : E → Θ → ℝ} {L : ℝ} {x g : Lp E 2 π}
    (hlip : IsL2Lipschitz π f L) (hint : ∀ y : Lp E 2 π, Integrable (fun θ ↦ f (y θ) θ) π)
    (hg : g ∈ subdiff (expectedObj π f) x) : ‖g‖ ≤ L :=
  norm_le_of_mem_subdiff_of_lipschitz hlip.1 (abs_expectedObj_sub_le_of_isL2Lipschitz hlip hint) hg

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Counterexample to the reversed inequality `E_π(f(x) - f(y)) ≥ ⟨g_x, x - y⟩_π` in Appendix A.1:
for the convex `1`-Lipschitz function `f(u, θ) = max 0 u` on `(Unit, Measure.dirac ())` at
`x = 0`, `y = -1`, `g_x = 1` on `V = ⊤`, `expectedObj π f x - expectedObj π f y = 0 < 1 =
⟪g_x, x - y⟫_ℝ`. -/
theorem not_truncSubgrad_reversed_ineq :
    ∃ (π : Measure Unit) (_ : IsProbabilityMeasure π) (f : ℝ → Unit → ℝ)
      (V : Submodule ℝ (Lp ℝ 2 π)) (_ : CompleteSpace V) (x y g' : Lp ℝ 2 π),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Unit, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      x ∈ V ∧ y ∈ V ∧ IsPointwiseSubgrad π f x g' ∧
      g' ∈ truncSubdiff V (expectedObj π f) x ∧
      ¬ (⟪g', x - y⟫_ℝ ≤ expectedObj π f x - expectedObj π f y) := by
  let π : Measure Unit := Measure.dirac ()
  let f : ℝ → Unit → ℝ := fun u _ ↦ max 0 u
  let V : Submodule ℝ (Lp ℝ 2 π) := ⊤
  have hV_comp : CompleteSpace V := (by simp [V] : IsClosed (V : Set (Lp ℝ 2 π))).completeSpace_coe
  let x : Lp ℝ 2 π := Lp.const 2 π (0 : ℝ)
  let y : Lp ℝ 2 π := Lp.const 2 π (-1 : ℝ)
  let g' : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hlip : IsL2Lipschitz π f 1 := by
    refine ⟨zero_le_one, fun x₁ x₂ ↦ ?_⟩
    have hconst : (fun θ : Unit ↦ f (x₁ θ) θ - f (x₂ θ) θ) =
        fun _ ↦ max 0 (x₁ ()) - max 0 (x₂ ()) := by
      funext θ; cases θ; rfl
    have hmem : MemLp (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) 2 π := by
      rw [hconst]; exact memLp_const _
    have hpt_abs : |max 0 (x₁ ()) - max 0 (x₂ ())| ≤ |x₁ () - x₂ ()| := by
      have hpos := le_abs_self (x₁ () - x₂ ())
      have hneg := neg_le_abs (x₁ () - x₂ ())
      rw [abs_le]
      rcases le_total 0 (x₁ ()) with h1 | h1 <;> rcases le_total 0 (x₂ ()) with h2 | h2 <;>
        simp [h1, h2] <;> constructor <;> linarith
    have hsq : (max 0 (x₁ ()) - max 0 (x₂ ())) ^ 2 ≤ (x₁ () - x₂ ()) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpt_abs 2
    have hnorm_sq : ‖x₁ - x₂‖ ^ 2 = (x₁ () - x₂ ()) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun θ : Unit ↦ ⟪(x₁ - x₂ : Lp ℝ 2 π) θ, (x₁ - x₂ : Lp ℝ 2 π) θ⟫_ℝ) =ᵐ[π]
          fun _ ↦ (x₁ () - x₂ ()) ^ 2 := by
        filter_upwards [Lp.coeFn_sub x₁ x₂] with θ hθ
        cases θ; rw [hθ, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, integral_const]; simp [π]
    refine ⟨hmem, ?_⟩
    rw [show (fun θ : Unit ↦ (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2) =
        fun _ ↦ (max 0 (x₁ ()) - max 0 (x₂ ())) ^ 2 from by funext θ; cases θ; rfl,
      integral_const, hnorm_sq]
    simpa [π] using hsq
  have hconv : ∀ θ : Unit, ConvexOn ℝ univ (fun u ↦ f u θ) := by
    intro _
    simp only [ConvexOn, convex_univ, true_and]
    intro a _ b _ s t hs ht hst
    simp only [f, smul_eq_mul, max_le_iff]
    constructor
    · positivity
    · have ha := le_max_right (0 : ℝ) a; have hb := le_max_right (0 : ℝ) b
      nlinarith
  have hpws : IsPointwiseSubgrad π f x g' := fun z ↦ by
    filter_upwards [Lp.coeFn_const 2 π (0 : ℝ), Lp.coeFn_const 2 π (1 : ℝ)] with θ hxθ hgθ
    have h0 : x θ = 0 := hxθ; have h1 : g' θ = 1 := hgθ
    rw [h0, h1]
    simp only [f, RCLike.inner_apply, conj_trivial, sub_zero, max_self, mul_one]
    exact le_max_right 0 (z θ)
  have hint : ∀ z : Lp ℝ 2 π, Integrable (fun θ ↦ f (z θ) θ) π := fun z ↦ by
    have hconst : (fun θ : Unit ↦ f (z θ) θ) = fun _ ↦ max 0 (z ()) := by
      funext θ; cases θ; rfl
    rw [hconst]; exact integrable_const _
  refine ⟨π, Measure.dirac.isProbabilityMeasure, f, V, hV_comp, x, y, g', hlip, hconv,
    trivial, trivial, hpws,
    ⟨g', mem_subdiff_expectedObj_of_isPointwiseSubgrad hpws hint,
      truncSubgrad_eq_self_of_mem trivial⟩, ?_⟩
  have hx_val : expectedObj π f x = 0 := by
    rw [expectedObj_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ)), integral_zero]
    filter_upwards [Lp.coeFn_const 2 π (0 : ℝ)] with θ h; have h0 : x θ = 0 := h; simp [h0, f]
  have hy_val : expectedObj π f y = 0 := by
    rw [expectedObj_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ)), integral_zero]
    filter_upwards [Lp.coeFn_const 2 π (-1 : ℝ)] with θ h
    have hm1 : y θ = -1 := h; simp [hm1, f]
  have hinner : ⟪g', x - y⟫_ℝ = 1 := by
    rw [L2.inner_def, integral_congr_ae (g := fun _ ↦ (1 : ℝ)), integral_const]; · simp [π]
    filter_upwards [Lp.coeFn_const 2 π (1 : ℝ), Lp.coeFn_sub x y,
      Lp.coeFn_const 2 π (0 : ℝ), Lp.coeFn_const 2 π (-1 : ℝ)] with θ hgθ hsub hxθ hyθ
    have h1 : g' θ = 1 := hgθ; have h0 : x θ = 0 := hxθ; have hm1 : y θ = -1 := hyθ
    rw [hsub, Pi.sub_apply, h1, h0, hm1]; norm_num
  rw [hx_val, hy_val, hinner]; norm_num

end ExpectedObjL2

section LevelSetsBasic

variable {H : Type*}

/-- Constrained optimal value `inf_{x ∈ Ω} F(x)` of `F : H → ℝ` over `Ω : Set H`. -/
noncomputable def optVal (F : H → ℝ) (Ω : Set H) : ℝ := sInf (F '' Ω)

theorem optVal_def (F : H → ℝ) (Ω : Set H) : optVal F Ω = sInf (F '' Ω) := rfl

/-- Set of constrained minimizers `{x ∈ Ω | F x = optVal F Ω}` of `F` on `Ω`. -/
def optSet (F : H → ℝ) (Ω : Set H) : Set H := {x ∈ Ω | F x = optVal F Ω}

theorem optSet_def (F : H → ℝ) (Ω : Set H) : optSet F Ω = {x ∈ Ω | F x = optVal F Ω} := rfl

@[simp, grind =]
theorem mem_optSet_iff {F : H → ℝ} {Ω : Set H} {x : H} :
    x ∈ optSet F Ω ↔ x ∈ Ω ∧ F x = optVal F Ω := Iff.rfl

theorem optSet_subset {F : H → ℝ} {Ω : Set H} : optSet F Ω ⊆ Ω := fun _ hx ↦ hx.1

theorem optVal_le_of_mem {F : H → ℝ} {Ω : Set H} (hbdd : BddBelow (F '' Ω))
    {u : H} (hu : u ∈ Ω) : optVal F Ω ≤ F u := csInf_le hbdd (mem_image_of_mem F hu)

/-- Characterization of constrained minimizers when `F '' Ω` is bounded below. -/
theorem mem_optSet_iff_forall_le {F : H → ℝ} {Ω : Set H} (hbdd : BddBelow (F '' Ω)) {x : H} :
    x ∈ optSet F Ω ↔ x ∈ Ω ∧ ∀ y ∈ Ω, F x ≤ F y := by
  refine ⟨fun ⟨hx, hval⟩ ↦ ⟨hx, fun y hy ↦ hval ▸ optVal_le_of_mem hbdd hy⟩,
    fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm ?_ (optVal_le_of_mem hbdd hx)⟩⟩
  exact le_csInf ⟨F x, mem_image_of_mem F hx⟩ (forall_mem_image.mpr hle)

/-- `ε`-sublevel set `{x ∈ Ω | F x - optVal F Ω ≤ ε}` of `F` on `Ω`. -/
def sublevelSet (F : H → ℝ) (Ω : Set H) (ε : ℝ) : Set H := {x ∈ Ω | F x - optVal F Ω ≤ ε}

theorem sublevelSet_def (F : H → ℝ) (Ω : Set H) (ε : ℝ) :
    sublevelSet F Ω ε = {x ∈ Ω | F x - optVal F Ω ≤ ε} := rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {F : H → ℝ} {Ω : Set H} {ε : ℝ} {x : H} :
    x ∈ sublevelSet F Ω ε ↔ x ∈ Ω ∧ F x - optVal F Ω ≤ ε := Iff.rfl

/-- `ε`-level set `{x ∈ Ω | F x - optVal F Ω = ε}` of `F` on `Ω`. -/
def levelSet (F : H → ℝ) (Ω : Set H) (ε : ℝ) : Set H := {x ∈ Ω | F x - optVal F Ω = ε}

theorem levelSet_def (F : H → ℝ) (Ω : Set H) (ε : ℝ) :
    levelSet F Ω ε = {x ∈ Ω | F x - optVal F Ω = ε} := rfl

@[simp, grind =]
theorem mem_levelSet_iff {F : H → ℝ} {Ω : Set H} {ε : ℝ} {x : H} :
    x ∈ levelSet F Ω ε ↔ x ∈ Ω ∧ F x - optVal F Ω = ε := Iff.rfl

theorem levelSet_subset_sublevelSet {F : H → ℝ} {Ω : Set H} {ε : ℝ} :
    levelSet F Ω ε ⊆ sublevelSet F Ω ε := fun _ ⟨hx, heq⟩ ↦ ⟨hx, heq.le⟩

theorem optSet_subset_sublevelSet {F : H → ℝ} {Ω : Set H} {ε : ℝ} (hε : 0 ≤ ε) :
    optSet F Ω ⊆ sublevelSet F Ω ε := fun _ ⟨hx, hval⟩ ↦ ⟨hx, by linarith⟩

theorem nonempty_sublevelSet_of_optSet {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hε : 0 ≤ ε) : (sublevelSet F Ω ε).Nonempty :=
  hopt.mono (optSet_subset_sublevelSet hε)

/-- Convexity of `sublevelSet F Ω ε` when `F` is convex on `Ω`. -/
theorem convex_sublevelSet [AddCommMonoid H] [SMul ℝ H] {F : H → ℝ} {Ω : Set H}
    (hconv : ConvexOn ℝ Ω F) (ε : ℝ) : Convex ℝ (sublevelSet F Ω ε) := by
  intro x ⟨hxΩ, hxε⟩ y ⟨hyΩ, hyε⟩ a b ha hb hab
  refine ⟨hconv.1 hxΩ hyΩ ha hb hab, ?_⟩
  have hF := hconv.2 hxΩ hyΩ ha hb hab; simp only [smul_eq_mul] at hF
  calc F (a • x + b • y) - optVal F Ω ≤ a * F x + b * F y - optVal F Ω := sub_le_sub_right hF _
    _ = a * F x + b * F y - (a + b) * optVal F Ω := by rw [hab, one_mul]
    _ = a * (F x - optVal F Ω) + b * (F y - optVal F Ω) := by ring
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hxε ha)
        (mul_le_mul_of_nonneg_left hyε hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Closedness of `sublevelSet F Ω ε` when `Ω` is closed and `F` is continuous on `Ω`. -/
theorem isClosed_sublevelSet [TopologicalSpace H] {F : H → ℝ} {Ω : Set H} (hclosed : IsClosed Ω)
    (hcont : ContinuousOn F Ω) (ε : ℝ) : IsClosed (sublevelSet F Ω ε) := by
  have heq : sublevelSet F Ω ε = {x ∈ Ω | F x ≤ optVal F Ω + ε} := by
    ext x; simp only [mem_sublevelSet_iff, mem_ofPred_eq, sub_le_iff_le_add']
  exact heq ▸ hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic

/-- Completeness of `sublevelSet F Ω ε` in a completeSpace uniform space when `Ω` is closed. -/
theorem isComplete_sublevelSet [UniformSpace H] [CompleteSpace H] {F : H → ℝ} {Ω : Set H}
    (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω) (ε : ℝ) : IsComplete (sublevelSet F Ω ε) :=
  (isClosed_sublevelSet hclosed hcont ε).isComplete

/-- Convexity of `optSet F Ω` when `F` is convex on `Ω` and `F '' Ω` is bounded below. -/
theorem convex_optSet [AddCommMonoid H] [SMul ℝ H] {F : H → ℝ} {Ω : Set H}
    (hconv : ConvexOn ℝ Ω F) (hbdd : BddBelow (F '' Ω)) : Convex ℝ (optSet F Ω) := by
  intro x ⟨hxΩ, hxval⟩ y ⟨hyΩ, hyval⟩ a b ha hb hab
  have hxy := hconv.1 hxΩ hyΩ ha hb hab
  refine ⟨hxy, le_antisymm ?_ (optVal_le_of_mem hbdd hxy)⟩
  have hF := hconv.2 hxΩ hyΩ ha hb hab; simp only [smul_eq_mul, hxval, hyval] at hF
  exact hF.trans_eq (by rw [← add_mul, hab, one_mul])

/-- Closedness of `optSet F Ω` when `Ω` is closed and `F` is continuous on `Ω`. -/
theorem isClosed_optSet [TopologicalSpace H] {F : H → ℝ} {Ω : Set H} (hclosed : IsClosed Ω)
    (hcont : ContinuousOn F Ω) : IsClosed (optSet F Ω) :=
  hcont.preimage_isClosed_of_isClosed hclosed isClosed_singleton

/-- Completeness of `optSet F Ω` in a completeSpace uniform space when `Ω` is closed. -/
theorem isComplete_optSet [UniformSpace H] [CompleteSpace H] {F : H → ℝ} {Ω : Set H}
    (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω) : IsComplete (optSet F Ω) :=
  (isClosed_optSet hclosed hcont).isComplete

/-- The normal cone `Optimization.normalCone` to the whole space `univ` at any `x : H` is `{0}`. -/
@[simp]
theorem normalCone_univ [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    Optimization.normalCone (univ : Set H) x = {0} := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hself := hv.2 (x + v) (mem_univ _)
    rw [add_sub_cancel_left] at hself; exact real_inner_self_nonpos.mp hself
  · simp [mem_singleton_iff.mp hv, Optimization.mem_normalCone_iff]

/-- The normal cone `Optimization.normalCone` to a linear subspace `V : Submodule ℝ H` at `x ∈ V`
equals `Vᗮ`. -/
theorem normalCone_submodule [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) {x : H} (hx : x ∈ V) :
    Optimization.normalCone (V : Set H) x = (Vᗮ : Set H) := by
  ext v; simp only [Optimization.mem_normalCone_iff, SetLike.mem_coe, Submodule.mem_orthogonal']
  refine ⟨fun hv u hu ↦ ?_, fun hv ↦ ⟨hx, fun z hz ↦ hv (z - x) (V.sub_mem hz hx) ▸ le_rfl⟩⟩
  have h₁ := hv.2 (x + u) (V.add_mem hx hu); have h₂ := hv.2 (x - u) (V.sub_mem hx hu)
  rw [add_sub_cancel_left] at h₁
  rw [show (x - u) - x = -u by abel, inner_neg_right] at h₂; linarith

/-- First-order optimality residual
`inf {‖g + v‖ | g ∈ subdiff F x, v ∈ Optimization.normalCone Ω x}`. -/
noncomputable def firstOrderResidual [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (x : H) : ℝ :=
  sInf {r : ℝ | ∃ g ∈ subdiff F x, ∃ v ∈ Optimization.normalCone Ω x, r = ‖g + v‖}

theorem firstOrderResidual_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (x : H) : firstOrderResidual F Ω x =
      sInf {r : ℝ | ∃ g ∈ subdiff F x, ∃ v ∈ Optimization.normalCone Ω x, r = ‖g + v‖} := rfl

theorem firstOrderResidual_nonneg [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (x : H) : 0 ≤ firstOrderResidual F Ω x := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _

theorem firstOrderResidual_le_norm_add [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → ℝ} {Ω : Set H} {x g v : H} (hg : g ∈ subdiff F x)
    (hv : v ∈ Optimization.normalCone Ω x) :
    firstOrderResidual F Ω x ≤ ‖g + v‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨g, hg, v, hv, rfl⟩

/-- Level-set first-order residual lower bound `ρ_ε = inf_{x ∈ L_ε} firstOrderResidual F Ω x`. -/
noncomputable def rhoEps [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (ε : ℝ) : ℝ := sInf (firstOrderResidual F Ω '' levelSet F Ω ε)

theorem rhoEps_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (ε : ℝ) :
    rhoEps F Ω ε = sInf (firstOrderResidual F Ω '' levelSet F Ω ε) := rfl

theorem rhoEps_nonneg [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (Ω : Set H) (ε : ℝ) : 0 ≤ rhoEps F Ω ε := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨x, _, rfl⟩; exact firstOrderResidual_nonneg F Ω x

theorem rhoEps_le_firstOrderResidual [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → ℝ} {Ω : Set H} {ε : ℝ} {x : H} (hx : x ∈ levelSet F Ω ε) :
    rhoEps F Ω ε ≤ firstOrderResidual F Ω x :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact firstOrderResidual_nonneg F Ω y⟩
    (mem_image_of_mem _ hx)

/-- Maximum distance `B_ε = sup_{x ∈ L_ε} infDist(x, optSet F Ω)` from `L_ε` to `optSet F Ω`. -/
noncomputable def BEps [PseudoMetricSpace H] (F : H → ℝ) (Ω : Set H) (ε : ℝ) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε)

theorem BEps_def [PseudoMetricSpace H] (F : H → ℝ) (Ω : Set H) (ε : ℝ) :
    BEps F Ω ε = sSup ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε) := rfl

theorem infDist_optSet_le_BEps [PseudoMetricSpace H] {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε))
    {x : H} (hx : x ∈ levelSet F Ω ε) : Metric.infDist x (optSet F Ω) ≤ BEps F Ω ε :=
  le_csSup hbddB (mem_image_of_mem _ hx)

end LevelSetsBasic

section CompleteHilbertBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closest point `w^†_ε` to `w : H` in `sublevelSet F Ω ε` via `GameTheory.hilbertProjection`. -/
noncomputable def closestInSublevel (F : H → ℝ) (Ω : Set H) (ε : ℝ)
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (w : H) : H :=
  GameTheory.hilbertProjection (sublevelSet F Ω ε) hne
    (isComplete_sublevelSet hclosed hcont ε) (convex_sublevelSet hconv ε) w

theorem closestInSublevel_def (F : H → ℝ) (Ω : Set H) (ε : ℝ)
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (w : H) : closestInSublevel F Ω ε hne hclosed hcont hconv w =
      GameTheory.hilbertProjection (sublevelSet F Ω ε) hne
        (isComplete_sublevelSet hclosed hcont ε) (convex_sublevelSet hconv ε) w := rfl

theorem closestInSublevel_mem (F : H → ℝ) (Ω : Set H) (ε : ℝ)
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (w : H) :
    closestInSublevel F Ω ε hne hclosed hcont hconv w ∈ sublevelSet F Ω ε :=
  GameTheory.hilbertProjection_mem (sublevelSet F Ω ε) hne
    (isComplete_sublevelSet hclosed hcont ε) (convex_sublevelSet hconv ε) w

theorem norm_sub_closestInSublevel_le {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (w : H) {u : H} (hu : u ∈ sublevelSet F Ω ε) :
    ‖w - closestInSublevel F Ω ε hne hclosed hcont hconv w‖ ≤ ‖w - u‖ := by
  rw [closestInSublevel_def, GameTheory.norm_sub_hilbertProjection_eq_iInf]
  exact ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨u, hu⟩ : sublevelSet F Ω ε)

@[simp]
theorem closestInSublevel_eq_self {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) {w : H} (hw : w ∈ sublevelSet F Ω ε) :
    closestInSublevel F Ω ε hne hclosed hcont hconv w = w :=
  GameTheory.hilbertProjection_eq_self hne
    (isComplete_sublevelSet hclosed hcont ε) (convex_sublevelSet hconv ε) hw

/-- Closest optimal point `y^*(x)` in `optSet F Ω` via `GameTheory.hilbertProjection`. -/
noncomputable def closestOpt (F : H → ℝ) (Ω : Set H)
    (hopt : (optSet F Ω).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (hbdd : BddBelow (F '' Ω)) (x : H) : H :=
  GameTheory.hilbertProjection (optSet F Ω) hopt
    (isComplete_optSet hclosed hcont) (convex_optSet hconv hbdd) x

theorem closestOpt_def (F : H → ℝ) (Ω : Set H)
    (hopt : (optSet F Ω).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (hbdd : BddBelow (F '' Ω)) (x : H) :
    closestOpt F Ω hopt hclosed hcont hconv hbdd x =
      GameTheory.hilbertProjection (optSet F Ω) hopt
        (isComplete_optSet hclosed hcont) (convex_optSet hconv hbdd) x := rfl

theorem closestOpt_mem (F : H → ℝ) (Ω : Set H)
    (hopt : (optSet F Ω).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (hbdd : BddBelow (F '' Ω)) (x : H) :
    closestOpt F Ω hopt hclosed hcont hconv hbdd x ∈ optSet F Ω :=
  GameTheory.hilbertProjection_mem (optSet F Ω) hopt
    (isComplete_optSet hclosed hcont) (convex_optSet hconv hbdd) x

theorem norm_sub_closestOpt_eq_infDist (F : H → ℝ) (Ω : Set H)
    (hopt : (optSet F Ω).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) (hbdd : BddBelow (F '' Ω)) (x : H) :
    ‖x - closestOpt F Ω hopt hclosed hcont hconv hbdd x‖ = Metric.infDist x (optSet F Ω) := by
  rw [closestOpt_def, GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]

/-- Boundary attainment: if `w ∈ Ω` and `w ∉ sublevelSet F Ω ε`, `closestInSublevel ... w` lies in
`levelSet F Ω ε`. -/
theorem mem_levelSet_closestInSublevel_of_notMem {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hne : (sublevelSet F Ω ε).Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn F Ω)
    (hconv : ConvexOn ℝ Ω F) {w : H} (hwΩ : w ∈ Ω) (hwnot : w ∉ sublevelSet F Ω ε) :
    closestInSublevel F Ω ε hne hclosed hcont hconv w ∈ levelSet F Ω ε := by
  set p := closestInSublevel F Ω ε hne hclosed hcont hconv w
  have hp_mem := closestInSublevel_mem F Ω ε hne hclosed hcont hconv w
  refine ⟨hp_mem.1, le_antisymm hp_mem.2 ?_⟩
  by_contra hlt; push Not at hlt
  have hw_gt : ε < F w - optVal F Ω := by by_contra hle; push Not at hle; exact hwnot ⟨hwΩ, hle⟩
  have hwp_pos : 0 < ‖w - p‖ := norm_pos_iff.mpr fun h0 ↦ hwnot (sub_eq_zero.mp h0 ▸ hp_mem)
  let γ : ℝ → H := fun t ↦ (1 - t) • p + t • w
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω :=
    fun t ⟨ht0, ht1⟩ ↦ hconv.1 hp_mem.1 hwΩ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hγ_cont : ContinuousOn (fun t : ℝ ↦ F (γ t) - optVal F Ω) (Icc 0 1) :=
    (hcont.comp (by fun_prop : Continuous γ).continuousOn hγ_mem).sub continuousOn_const
  obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := intermediate_value_Icc zero_le_one hγ_cont
    ⟨(by simpa [γ] using hlt : F (γ 0) - optVal F Ω < ε).le,
      (by simpa [γ] using hw_gt : ε < F (γ 1) - optVal F Ω).le⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by subst h; simp [γ] at ht_eq; linarith
  have hmin := norm_sub_closestInSublevel_le hne hclosed hcont hconv w
    ⟨hγ_mem t ⟨ht0, ht1⟩, ht_eq.le⟩
  have hdiff : w - γ t = (1 - t) • (w - p) := by simp only [γ]; module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at hmin; nlinarith

/-- Moreau–Rockafellar decomposition `subdiffOn F Ω x = subdiff F x + Optimization.normalCone Ω x`
on `H`. -/
theorem subdiffOn_eq_subdiff_add_normalCone {F : H → ℝ} {Ω : Set H}
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F) (hΩ : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) :
    subdiffOn F Ω x =
      {s : H | ∃ g ∈ subdiff F x, ∃ v ∈ Optimization.normalCone Ω x, s = g + v} := by
  ext s; refine ⟨fun hs ↦ ?_, ?_⟩
  · let U : Set (H × ℝ) := {p : H × ℝ | F p.1 < p.2}
    let K : Set (H × ℝ) := (fun u : H ↦ (u, F x + ⟪s, u - x⟫_ℝ)) '' Ω
    have hU_conv : Convex ℝ U :=
      (show U = {p : H × ℝ | p.1 ∈ (univ : Set H) ∧ F p.1 < p.2} by ext; simp [U]) ▸
        hF_conv.convex_strict_epigraph
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
      refine ⟨a • u₁ + b • u₂, hΩ hu₁ hu₂ ha hb hab, Prod.ext rfl ?_⟩
      have hlin : (a • u₁ + b • u₂) - x = a • (u₁ - x) + b • (u₂ - x) := by
        calc (a • u₁ + b • u₂) - x = (a • u₁ + b • u₂) - (a + b) • x := by rw [hab, one_smul]
          _ = a • (u₁ - x) + b • (u₂ - x) := by module
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc F x + (a * ⟪s, u₁ - x⟫_ℝ + b * ⟪s, u₂ - x⟫_ℝ)
          = (a + b) * F x + (a * ⟪s, u₁ - x⟫_ℝ + b * ⟪s, u₂ - x⟫_ℝ) := by rw [hab, one_mul]
        _ = a * (F x + ⟪s, u₁ - x⟫_ℝ) + b * (F x + ⟪s, u₂ - x⟫_ℝ) := by ring
    have hdisj : Disjoint U K := by
      rw [disjoint_left]; rintro ⟨u, t⟩ hut ⟨z, hzΩ, hzeq⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hzeq with ⟨rfl, rfl⟩
      change F z < F x + ⟪s, z - x⟫_ℝ at hut; linarith [(mem_subdiffOn_iff.mp hs).2 z hzΩ]
    obtain ⟨φ, c, hφU, hφK⟩ := geometric_hahn_banach_open hU_conv
      (isOpen_lt (hF_cont.comp continuous_fst) continuous_snd) hK_conv hdisj
    have hKx : c ≤ φ (x, F x) := hφK (x, F x) ⟨x, hx, by simp⟩
    have hUx : φ (x, F x + 1) < c := hφU (x, F x + 1) (by change F x < F x + 1; linarith)
    have hdecomp : ∀ u : H, ∀ t : ℝ, φ (u, t) = φ (u, 0) + t * φ (0, 1) := fun u t ↦ by
      conv_lhs => rw [show (u, t) = (u, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) by simp]
      rw [map_add, map_smul, smul_eq_mul]
    set α : ℝ := φ (0, 1)
    have hα_neg : α < 0 := by linarith [hdecomp x (F x), hdecomp x (F x + 1)]
    have hneg_α_pos : 0 < -α := neg_pos.mpr hα_neg; have hα_ne : α ≠ 0 := ne_of_lt hα_neg
    let g : H := (-α)⁻¹ • (InnerProductSpace.toDual ℝ H).symm
      (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))
    have hg_inner : ∀ w : H, ⟪g, w⟫_ℝ = (-α)⁻¹ * φ (w, 0) :=
      fun w ↦ by simp [g, real_inner_smul_left]
    have hg_sub : g ∈ subdiff F x := mem_subdiff_iff.mpr fun y ↦ by
      suffices hle : ∀ ε > 0, F x + ⟪g, y - x⟫_ℝ ≤ F y + ε by
        by_contra hlt; push Not at hlt
        linarith [hle ((F x + ⟪g, y - x⟫_ℝ - F y) / 2) (by linarith)]
      intro ε hε
      have hyU : φ (y, F y + ε) < c := hφU (y, F y + ε) (by change F y < F y + ε; linarith)
      have hlin_yx : φ (y - x, 0) = φ (y, 0) - φ (x, 0) := by
        rw [show (y - x, (0 : ℝ)) = (y, 0) - (x, 0) by simp, map_sub]
      have hineq : φ (y - x, 0) + α * (F y + ε - F x) < 0 := by
        linarith [hdecomp y (F y + ε), hdecomp x (F x)]
      have hmul := mul_lt_mul_of_pos_left hineq (inv_pos.mpr hneg_α_pos)
      have hsimp : (-α)⁻¹ * (φ (y - x, 0) + α * (F y + ε - F x)) =
          (-α)⁻¹ * φ (y - x, 0) - (F y + ε - F x) := by field_simp [hα_ne]; ring
      rw [mul_zero, hsimp] at hmul; rw [hg_inner (y - x)]; linarith
    have hv_cone : s - g ∈ Optimization.normalCone Ω x :=
      Optimization.mem_normalCone_iff.mpr ⟨hx, fun z hz ↦ by
        have hzK : c ≤ φ (z, F x + ⟪s, z - x⟫_ℝ) := hφK _ ⟨z, hz, rfl⟩
        have hx_le_c : φ (x, F x) ≤ c := by
          by_contra hgt; push Not at hgt
          set δ := (φ (x, F x) - c) / (2 * (|α| + 1))
          have hδ : 0 < δ := by positivity
          have hlt : φ (x, F x + δ) < c := hφU (x, F x + δ) (by change F x < F x + δ; linarith)
          have hstep : φ (x, F x) - c = 2 * (|α| + 1) * δ := by
            dsimp [δ]; field_simp [show (2 : ℝ) * (|α| + 1) ≠ 0 by positivity]
          have h2 : -(|α| + 1) ≤ α := by linarith [neg_abs_le α]
          nlinarith [hdecomp x (F x + δ), hdecomp x (F x), mul_le_mul_of_nonneg_left h2 hδ.le]
        have hlin_zx : φ (z - x, 0) = φ (z, 0) - φ (x, 0) := by
          rw [show (z - x, (0 : ℝ)) = (z, 0) - (x, 0) by simp, map_sub]
        have hz_ge : 0 ≤ φ (z - x, 0) + α * ⟪s, z - x⟫_ℝ := by
          linarith [hdecomp z (F x + ⟪s, z - x⟫_ℝ), hdecomp x (F x)]
        have hmul := mul_nonneg (inv_nonneg.mpr hneg_α_pos.le) hz_ge
        have hsimp : (-α)⁻¹ * (φ (z - x, 0) + α * ⟪s, z - x⟫_ℝ) =
            (-α)⁻¹ * φ (z - x, 0) - ⟪s, z - x⟫_ℝ := by field_simp [hα_ne]; ring
        rw [hsimp] at hmul; rw [inner_sub_left, hg_inner (z - x)]; linarith⟩
    exact ⟨g, hg_sub, s - g, hv_cone, by abel⟩
  · rintro ⟨g, hg, v, hv, rfl⟩
    refine mem_subdiffOn_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
    rw [inner_add_left]
    linarith [mem_subdiff_iff.mp hg y, (Optimization.mem_normalCone_iff.mp hv).2 y hy]

/-- Nonemptiness of `subdiff F x` for every continuous convex `F : H → ℝ` on `H`. -/
theorem subdiff_nonempty_of_continuous_convex {F : H → ℝ}
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F) (x : H) : (subdiff F x).Nonempty := by
  have h0 : (0 : H) ∈ subdiffOn F {x} x :=
    mem_subdiffOn_iff.mpr ⟨mem_singleton x, fun y hy ↦ by rw [mem_singleton_iff.mp hy]; simp⟩
  rw [subdiffOn_eq_subdiff_add_normalCone hF_cont hF_conv (convex_singleton x) (mem_singleton x)]
    at h0
  rcases h0 with ⟨g, hg, _, _, _⟩; exact ⟨g, hg⟩

theorem firstOrderResidual_le_norm_of_mem_subdiffOn {F : H → ℝ} {Ω : Set H}
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F) (hΩ : Convex ℝ Ω)
    {x s : H} (hx : x ∈ Ω) (hs : s ∈ subdiffOn F Ω x) : firstOrderResidual F Ω x ≤ ‖s‖ := by
  rw [subdiffOn_eq_subdiff_add_normalCone hF_cont hF_conv hΩ hx] at hs
  rcases hs with ⟨g, hg, v, hv, rfl⟩; exact firstOrderResidual_le_norm_add hg hv

omit [CompleteSpace H] in
private lemma convex_epigraph_sublevel_dist {F : H → ℝ} {Ω : Set H} {c : ℝ}
    (hconvΩ : ConvexOn ℝ Ω F) (w p : H) :
    Convex ℝ {q : ℝ × ℝ | ∃ u ∈ Ω, F u - c ≤ q.1 ∧ (‖u - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2 ≤ q.2} := by
  rintro ⟨a₁, b₁⟩ ⟨u₁, hu₁, hF₁, hd₁⟩ ⟨a₂, b₂⟩ ⟨u₂, hu₂, hF₂, hd₂⟩ α β hα hβ hαβ
  refine ⟨α • u₁ + β • u₂, hconvΩ.1 hu₁ hu₂ hα hβ hαβ, ?_, ?_⟩
  · have hF_comb := hconvΩ.2 hu₁ hu₂ hα hβ hαβ
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hF_comb hF₁ hF₂ ⊢
    have hlin : α * (F u₁ - c) + β * (F u₂ - c) = α * F u₁ + β * F u₂ - (α + β) * c := by ring
    rw [hαβ, one_mul] at hlin
    linarith [mul_le_mul_of_nonneg_left hF₁ hα, mul_le_mul_of_nonneg_left hF₂ hβ]
  · have hdiff : (α • u₁ + β • u₂) - w = α • (u₁ - w) + β • (u₂ - w) := by
      calc (α • u₁ + β • u₂) - w = (α • u₁ + β • u₂) - (α + β) • w := by rw [hαβ, one_smul]
        _ = α • (u₁ - w) + β • (u₂ - w) := by module
    have hnorm : ‖(α • u₁ + β • u₂) - w‖ ≤ α * ‖u₁ - w‖ + β * ‖u₂ - w‖ := by
      rw [hdiff]; exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
    have hsq_id : (α * ‖u₁ - w‖ + β * ‖u₂ - w‖) ^ 2 =
        α * ‖u₁ - w‖ ^ 2 + β * ‖u₂ - w‖ ^ 2 - α * β * (‖u₁ - w‖ - ‖u₂ - w‖) ^ 2 := by
      rw [show β = 1 - α by linarith]; ring
    have hsq : ‖(α • u₁ + β • u₂) - w‖ ^ 2 ≤ α * ‖u₁ - w‖ ^ 2 + β * ‖u₂ - w‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by nlinarith [hsq_id, mul_nonneg hα hβ, sq_nonneg (‖u₁ - w‖ - ‖u₂ - w‖)])
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hd₁ hd₂ ⊢
    have hlin : α * ((‖u₁ - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2) + β * ((‖u₂ - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2) =
        (α * ‖u₁ - w‖ ^ 2 + β * ‖u₂ - w‖ ^ 2 - (α + β) * ‖p - w‖ ^ 2) / 2 := by ring
    rw [hαβ, one_mul] at hlin
    linarith [mul_le_mul_of_nonneg_left hd₁ hα, mul_le_mul_of_nonneg_left hd₂ hβ]

private lemma exists_pos_smul_mem_subdiffOn_closestInSublevel {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hε : 0 < ε) (hclosed : IsClosed Ω)
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F) (hΩ : Convex ℝ Ω)
    {w : H} (hwΩ : w ∈ Ω) (hwnot : w ∉ sublevelSet F Ω ε) :
    ∃ ζ > (0 : ℝ),
      ζ • (w - closestInSublevel F Ω ε (nonempty_sublevelSet_of_optSet hopt hε.le) hclosed
        hF_cont.continuousOn (hF_conv.subset (subset_univ Ω) hΩ) w) ∈
      subdiffOn F Ω (closestInSublevel F Ω ε (nonempty_sublevelSet_of_optSet hopt hε.le) hclosed
        hF_cont.continuousOn (hF_conv.subset (subset_univ Ω) hΩ) w) := by
  have hne := nonempty_sublevelSet_of_optSet hopt hε.le
  have hconvΩ := hF_conv.subset (subset_univ Ω) hΩ
  set p := closestInSublevel F Ω ε hne hclosed hF_cont.continuousOn hconvΩ w
  have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne hclosed hF_cont.continuousOn
    hconvΩ hwΩ hwnot
  have hdisj : Disjoint (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ))
      {q : ℝ × ℝ | ∃ u ∈ Ω, F u - (optVal F Ω + ε) ≤ q.1 ∧
        (‖u - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2 ≤ q.2} := by
    rw [disjoint_left]; rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩ ⟨u, huΩ, hFu, hdu⟩
    change q₁ < 0 at hq₁; change q₂ < 0 at hq₂
    have hmin := norm_sub_closestInSublevel_le hne hclosed hF_cont.continuousOn hconvΩ w
      ⟨huΩ, by linarith⟩
    rw [norm_sub_rev w p, norm_sub_rev w u] at hmin
    linarith [pow_le_pow_left₀ (norm_nonneg _) hmin 2]
  obtain ⟨ψ, c, hψN, hψA⟩ := geometric_hahn_banach_open ((convex_Iio 0).prod (convex_Iio 0))
    (isOpen_Iio.prod isOpen_Iio) (convex_epigraph_sublevel_dist hconvΩ w p) hdisj
  have hdecomp : ∀ a b : ℝ, ψ (a, b) = a * ψ (1, 0) + b * ψ (0, 1) := fun a b ↦ by
    conv_lhs => rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set lam := ψ (1, 0); set mu := ψ (0, 1)
  have hc0 : c = 0 := by
    refine le_antisymm ?_ ?_
    · have h0 := hψA (0, 0) ⟨p, hp_lvl.1, by linarith [hp_lvl.2], by norm_num⟩
      rw [hdecomp 0 0] at h0; linarith
    · by_contra hlt; push Not at hlt
      have hden_pos : 0 < 2 * (|lam| + |mu| + 1) := by positivity
      set δ := (-c) / (2 * (|lam| + |mu| + 1))
      have hδ : 0 < δ := div_pos (neg_pos.mpr hlt) hden_pos
      have hlt' := hψN (-δ, -δ) ⟨by change -δ < 0; linarith, by change -δ < 0; linarith⟩
      rw [hdecomp (-δ) (-δ)] at hlt'
      have hstep : -c = 2 * (|lam| + |mu| + 1) * δ := by dsimp [δ]; field_simp [ne_of_gt hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self lam) hδ.le,
        mul_le_mul_of_nonneg_left (le_abs_self mu) hδ.le, abs_nonneg lam, abs_nonneg mu]
  have hlam_nonneg : 0 ≤ lam := by
    have hge := hψA (1, 0) ⟨p, hp_lvl.1, by linarith [hp_lvl.2], by norm_num⟩
    rw [hc0, hdecomp 1 0] at hge; linarith
  have hmu_nonneg : 0 ≤ mu := by
    have hge := hψA (0, 1) ⟨p, hp_lvl.1, by linarith [hp_lvl.2], by norm_num⟩
    rw [hc0, hdecomp 0 1] at hge; linarith
  have hnot_both_zero : ¬ (lam = 0 ∧ mu = 0) := fun ⟨hl0, hm0⟩ ↦ by
    have hlt := hψN (-1, -1) ⟨by change (-1 : ℝ) < 0; norm_num, by change (-1 : ℝ) < 0; norm_num⟩
    rw [hc0, hdecomp (-1) (-1), hl0, hm0] at hlt; linarith
  have hA_ineq : ∀ u ∈ Ω,
      0 ≤ lam * (F u - (optVal F Ω + ε)) + mu * ((‖u - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2) := fun u hu ↦ by
    have hge := hψA (F u - (optVal F Ω + ε), (‖u - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2)
      ⟨u, hu, le_rfl, le_rfl⟩
    rw [hc0, hdecomp] at hge; linarith
  have hmu_pos : 0 < mu := by
    rcases hopt with ⟨x₀, hx₀Ω, hx₀val⟩; have h0 := hA_ineq x₀ hx₀Ω; rw [hx₀val] at h0
    refine lt_of_le_of_ne hmu_nonneg fun hm0 ↦ ?_
    rw [← hm0] at h0
    nlinarith [lt_of_le_of_ne hlam_nonneg fun hl0 ↦ hnot_both_zero ⟨hl0.symm, hm0.symm⟩]
  have hlam_pos : 0 < lam := by
    have hw_ineq := hA_ineq w hwΩ; rw [sub_self, norm_zero] at hw_ineq
    have hpw_pos : 0 < ‖p - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hwnot (sub_eq_zero.mp h0 ▸ closestInSublevel_mem F Ω ε hne hclosed hF_cont.continuousOn
        hconvΩ w))
    refine lt_of_le_of_ne hlam_nonneg fun hl0 ↦ ?_; rw [← hl0] at hw_ineq; nlinarith
  refine ⟨mu / lam, div_pos hmu_pos hlam_pos,
    mem_subdiffOn_iff.mpr ⟨hp_lvl.1, fun u huΩ ↦ ?_⟩⟩
  have hquad : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ lam * t * (F u - F p) + mu * (t * ⟪p - w, u - p⟫_ℝ + t ^ 2 / 2 * ‖u - p‖ ^ 2) := by
    intro t ⟨ht0, ht1⟩; let ut := (1 - t) • p + t • u
    have hut_F : F ut ≤ (1 - t) * F p + t * F u := by
      simpa [ut, smul_eq_mul] using
        hconvΩ.2 hp_lvl.1 huΩ (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hut_norm : (‖ut - w‖ ^ 2 - ‖p - w‖ ^ 2) / 2 =
        t * ⟪p - w, u - p⟫_ℝ + t ^ 2 / 2 * ‖u - p‖ ^ 2 := by
      rw [show ut - w = (p - w) + t • (u - p) by simp only [ut]; module, @norm_add_sq_real H,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]; ring
    have hineq_t := hA_ineq ut (hΩ hp_lvl.1 huΩ (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t))
    rw [hut_norm] at hineq_t
    nlinarith [hp_lvl.2, mul_le_mul_of_nonneg_left (by linarith [hp_lvl.2] :
      F ut - (optVal F Ω + ε) ≤ t * (F u - F p)) hlam_pos.le]
  have hlin : 0 ≤ lam * (F u - F p) + mu * ⟪p - w, u - p⟫_ℝ := by
    by_contra hlt; push Not at hlt
    set δ := -(lam * (F u - F p) + mu * ⟪p - w, u - p⟫_ℝ); have hδ : 0 < δ := by linarith
    set t := min (1 / 2) (δ / (mu * (‖u - p‖ ^ 2 + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have hq := hquad t ⟨ht_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hdiv_t := nonneg_of_mul_nonneg_right (hq.trans_eq (by ring :
      lam * t * (F u - F p) + mu * (t * ⟪p - w, u - p⟫_ℝ + t ^ 2 / 2 * ‖u - p‖ ^ 2) =
      t * (lam * (F u - F p) + mu * ⟪p - w, u - p⟫_ℝ + t * (mu * ‖u - p‖ ^ 2 / 2)))) ht_pos
    nlinarith [(le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2)
      (δ / (mu * (‖u - p‖ ^ 2 + 1)))), sq_nonneg ‖u - p‖]
  have hmul := mul_nonneg (inv_nonneg.mpr hlam_pos.le) hlin
  have heq : lam⁻¹ * (lam * (F u - F p) + mu * ⟪p - w, u - p⟫_ℝ) =
      (F u - F p) + (mu / lam) * ⟪p - w, u - p⟫_ℝ := by field_simp [ne_of_gt hlam_pos]
  rw [real_inner_smul_left, show w - p = -(p - w) by abel, inner_neg_left]; linarith

/-- Metric-projection subgradient error bound in terms of `rhoEps F Ω ε` (`lem::wTechLem`). -/
theorem norm_sub_closestInSublevel_le_div_rhoEps {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hε : 0 < ε) (hρ : 0 < rhoEps F Ω ε)
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hΩ : Convex ℝ Ω) {w : H} (hwΩ : w ∈ Ω) :
    let hne := nonempty_sublevelSet_of_optSet hopt hε.le
    let hconvΩ := hF_conv.subset (subset_univ Ω) hΩ
    let p := closestInSublevel F Ω ε hne hclosed hF_cont.continuousOn hconvΩ w
    ‖w - p‖ ≤ (F w - F p) / rhoEps F Ω ε := by
  intro hne hconvΩ p
  by_cases hw_sub : w ∈ sublevelSet F Ω ε
  · simp [p, closestInSublevel_eq_self hne hclosed hF_cont.continuousOn hconvΩ hw_sub]
  · have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne hclosed hF_cont.continuousOn
      hconvΩ hwΩ hw_sub
    obtain ⟨ζ, hζ_pos, hζ_sub⟩ :=
      exists_pos_smul_mem_subdiffOn_closestInSublevel hopt hε hclosed hF_cont hF_conv hΩ hwΩ hw_sub
    change ζ • (w - p) ∈ subdiffOn F Ω p at hζ_sub
    have hrho_le : rhoEps F Ω ε ≤ ‖ζ • (w - p)‖ := (rhoEps_le_firstOrderResidual hp_lvl).trans
      (firstOrderResidual_le_norm_of_mem_subdiffOn hF_cont hF_conv hΩ hp_lvl.1 hζ_sub)
    rw [norm_smul, Real.norm_of_nonneg hζ_pos.le] at hrho_le
    have hw_ineq := (mem_subdiffOn_iff.mp hζ_sub).2 w hwΩ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hw_ineq
    have hprod := mul_le_mul_of_nonneg_right hrho_le (norm_nonneg (w - p))
    exact (le_div_iff₀ hρ).mpr (by nlinarith [sq ‖w - p‖])

/-- Lower bound `ε / BEps F Ω ε ≤ rhoEps F Ω ε` (`lem::Bep`, first claim). -/
theorem div_BEps_le_rhoEps {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hlvl : (levelSet F Ω ε).Nonempty) (hB : 0 < BEps F Ω ε)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε))
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (F '' Ω)) : ε / BEps F Ω ε ≤ rhoEps F Ω ε := by
  have hconvΩ := hF_conv.subset (subset_univ Ω) hΩ
  refine le_csInf (hlvl.image _) ?_; rintro _ ⟨u, hu_lvl, rfl⟩
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty_of_continuous_convex hF_cont hF_conv u
  refine le_csInf ⟨‖g₀ + 0‖, g₀, hg₀, 0, Optimization.zero_mem_normalCone hu_lvl.1, rfl⟩ ?_
  rintro _ ⟨g, hg, v, hv, rfl⟩
  let u_star := closestOpt F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd u
  have hu_star_mem := closestOpt_mem F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd u
  have hg_ineq := mem_subdiff_iff.mp hg u_star
  have hv_ineq := (Optimization.mem_normalCone_iff.mp hv).2 u_star hu_star_mem.1
  have hsum_ineq : ε ≤ ⟪g + v, u - u_star⟫_ℝ := by
    rw [inner_add_left]
    rw [show u_star - u = -(u - u_star) by abel, inner_neg_right] at hg_ineq hv_ineq
    linarith [hu_lvl.2, hu_star_mem.2]
  have hdist_le : ‖u - u_star‖ ≤ BEps F Ω ε :=
    (norm_sub_closestOpt_eq_infDist F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd u).trans_le
      (infDist_optSet_le_BEps hbddB hu_lvl)
  exact (div_le_iff₀ hB).mpr ((hsum_ineq.trans (real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hdist_le (norm_nonneg _)))

/-- Pointwise sublevel-projection error bound via `Metric.infDist w^†_ε (optSet F Ω) / ε`. -/
theorem norm_sub_closestInSublevel_le_infDist_div_eps {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hε : 0 < ε)
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (F '' Ω)) {w : H} (hwΩ : w ∈ Ω) :
    let hne := nonempty_sublevelSet_of_optSet hopt hε.le
    let hconvΩ := hF_conv.subset (subset_univ Ω) hΩ
    let p := closestInSublevel F Ω ε hne hclosed hF_cont.continuousOn hconvΩ w
    ‖w - p‖ ≤ (Metric.infDist p (optSet F Ω) / ε) * (F w - F p) := by
  intro hne hconvΩ p
  by_cases hw_sub : w ∈ sublevelSet F Ω ε
  · simp [p, closestInSublevel_eq_self hne hclosed hF_cont.continuousOn hconvΩ hw_sub]
  · have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne hclosed hF_cont.continuousOn
      hconvΩ hwΩ hw_sub
    obtain ⟨ζ, hζ_pos, hζ_sub⟩ :=
      exists_pos_smul_mem_subdiffOn_closestInSublevel hopt hε hclosed hF_cont hF_conv hΩ hwΩ hw_sub
    change ζ • (w - p) ∈ subdiffOn F Ω p at hζ_sub
    let p_star := closestOpt F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd p
    have hp_star_mem := closestOpt_mem F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd p
    have hp_star_ineq := (mem_subdiffOn_iff.mp hζ_sub).2 p_star hp_star_mem.1
    rw [show p_star - p = -(p - p_star) by abel, inner_neg_right] at hp_star_ineq
    have hcs : ⟪ζ • (w - p), p - p_star⟫_ℝ ≤ ‖ζ • (w - p)‖ * ‖p - p_star‖ := real_inner_le_norm _ _
    rw [norm_smul, Real.norm_of_nonneg hζ_pos.le,
      norm_sub_closestOpt_eq_infDist F Ω hopt hclosed hF_cont.continuousOn hconvΩ hbdd p] at hcs
    have hw_ineq := (mem_subdiffOn_iff.mp hζ_sub).2 w hwΩ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hw_ineq
    have hwp_prod : ‖w - p‖ * ε ≤ Metric.infDist p (optSet F Ω) * (F w - F p) := by
      calc ‖w - p‖ * ε = ε * ‖w - p‖ := mul_comm _ _
        _ ≤ (ζ * ‖w - p‖ * Metric.infDist p (optSet F Ω)) * ‖w - p‖ :=
            mul_le_mul_of_nonneg_right ((by linarith [hp_lvl.2, hp_star_mem.2] :
              ε ≤ ⟪ζ • (w - p), p - p_star⟫_ℝ).trans hcs) (norm_nonneg _)
        _ = Metric.infDist p (optSet F Ω) * (ζ * ‖w - p‖ ^ 2) := by ring
        _ ≤ Metric.infDist p (optSet F Ω) * (F w - F p) :=
            mul_le_mul_of_nonneg_left (by linarith) Metric.infDist_nonneg
    simpa [div_mul_eq_mul_div] using (le_div_iff₀ hε).mpr hwp_prod

/-- Uniform sublevel-projection error bound via `BEps F Ω ε / ε` (`lem::Bep`, outer inequality). -/
theorem norm_sub_closestInSublevel_le_BEps_div_eps {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hopt : (optSet F Ω).Nonempty) (hε : 0 < ε)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε))
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (F '' Ω)) {w : H} (hwΩ : w ∈ Ω) :
    let hne := nonempty_sublevelSet_of_optSet hopt hε.le
    let hconvΩ := hF_conv.subset (subset_univ Ω) hΩ
    let p := closestInSublevel F Ω ε hne hclosed hF_cont.continuousOn hconvΩ w
    ‖w - p‖ ≤ (BEps F Ω ε / ε) * (F w - F p) := by
  intro hne hconvΩ p
  by_cases hw_sub : w ∈ sublevelSet F Ω ε
  · simp [p, closestInSublevel_eq_self hne hclosed hF_cont.continuousOn hconvΩ hw_sub]
  · have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne hclosed hF_cont.continuousOn
      hconvΩ hwΩ hw_sub
    have hmid := norm_sub_closestInSublevel_le_infDist_div_eps hopt hε hclosed hF_cont hF_conv hΩ
      hbdd hwΩ
    change ‖w - p‖ ≤ (Metric.infDist p (optSet F Ω) / ε) * (F w - F p) at hmid
    have hw_gt : 0 ≤ F w - F p := by
      have hw_not_le : ε < F w - optVal F Ω := by
        by_contra hle; push Not at hle; exact hw_sub ⟨hwΩ, hle⟩
      linarith [hp_lvl.2]
    exact hmid.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (infDist_optSet_le_BEps hbddB hp_lvl) hε.le) hw_gt)

end CompleteHilbertBounds

section L2SpecializationsAndWitness

variable {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Specialization of `norm_sub_closestInSublevel_le_div_rhoEps` to `expectedObj π f` on
`Lp E 2 π`. -/
theorem norm_sub_closestInSublevel_expectedObj_le_div_rhoEps {π : Measure Θ}
    [IsProbabilityMeasure π] {f : E → Θ → ℝ} {L ε : ℝ} {Ω : Set (Lp E 2 π)}
    (hlip : IsL2Lipschitz π f L) (hconv : ∀ᵐ θ ∂π, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hopt : (optSet (expectedObj π f) Ω).Nonempty) (hε : 0 < ε)
    (hρ : 0 < rhoEps (expectedObj π f) Ω ε) (hclosed : IsClosed Ω) (hΩ : Convex ℝ Ω)
    {w : Lp E 2 π} (hwΩ : w ∈ Ω) :
    ‖w - closestInSublevel (expectedObj π f) Ω ε (nonempty_sublevelSet_of_optSet hopt hε.le)
        hclosed (continuous_expectedObj_of_isL2Lipschitz hlip hint).continuousOn
        ((convexOn_univ_expectedObj hconv hint).subset (subset_univ Ω) hΩ) w‖ ≤
      (expectedObj π f w - expectedObj π f (closestInSublevel (expectedObj π f) Ω ε
        (nonempty_sublevelSet_of_optSet hopt hε.le) hclosed
        (continuous_expectedObj_of_isL2Lipschitz hlip hint).continuousOn
        ((convexOn_univ_expectedObj hconv hint).subset (subset_univ Ω) hΩ) w)) /
        rhoEps (expectedObj π f) Ω ε :=
  norm_sub_closestInSublevel_le_div_rhoEps (H := Lp E 2 π) hopt hε hρ hclosed
    (continuous_expectedObj_of_isL2Lipschitz hlip hint)
    (convexOn_univ_expectedObj hconv hint) hΩ hwΩ

/-- Specialization of `norm_sub_closestInSublevel_le_BEps_div_eps` to `expectedObj π f` on
`Lp E 2 π`. -/
theorem norm_sub_closestInSublevel_expectedObj_le_BEps_div_eps {π : Measure Θ}
    [IsProbabilityMeasure π] {f : E → Θ → ℝ} {L ε : ℝ} {Ω : Set (Lp E 2 π)}
    (hlip : IsL2Lipschitz π f L) (hconv : ∀ᵐ θ ∂π, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hopt : (optSet (expectedObj π f) Ω).Nonempty) (hε : 0 < ε)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj π f) Ω)) ''
      levelSet (expectedObj π f) Ω ε))
    (hclosed : IsClosed Ω) (hΩ : Convex ℝ Ω) (hbdd : BddBelow (expectedObj π f '' Ω))
    {w : Lp E 2 π} (hwΩ : w ∈ Ω) :
    ‖w - closestInSublevel (expectedObj π f) Ω ε (nonempty_sublevelSet_of_optSet hopt hε.le)
        hclosed (continuous_expectedObj_of_isL2Lipschitz hlip hint).continuousOn
        ((convexOn_univ_expectedObj hconv hint).subset (subset_univ Ω) hΩ) w‖ ≤
      (BEps (expectedObj π f) Ω ε / ε) *
        (expectedObj π f w - expectedObj π f (closestInSublevel (expectedObj π f) Ω ε
          (nonempty_sublevelSet_of_optSet hopt hε.le) hclosed
          (continuous_expectedObj_of_isL2Lipschitz hlip hint).continuousOn
          ((convexOn_univ_expectedObj hconv hint).subset (subset_univ Ω) hΩ) w)) :=
  norm_sub_closestInSublevel_le_BEps_div_eps (H := Lp E 2 π) hopt hε hbddB hclosed
    (continuous_expectedObj_of_isL2Lipschitz hlip hint)
    (convexOn_univ_expectedObj hconv hint) hΩ hbdd hwΩ

private lemma eq_everywhere_of_ae_uniformOn_bool {g₁ g₂ : Bool → ℝ}
    (hae : g₁ =ᵐ[uniformOn (univ : Set Bool)] g₂) (θ : Bool) : g₁ θ = g₂ θ := by
  have hpos : 0 < uniformOn (univ : Set Bool) {θ} := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp
  by_contra hne
  have hnull : uniformOn (univ : Set Bool) {b : Bool | g₁ b ≠ g₂ b} = 0 := hae
  exact hpos.ne' (nonpos_iff_eq_zero.mp
    ((measure_mono (singleton_subset_iff.mpr hne)).trans_eq hnull))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Joint non-vacuity witness on 2-dimensional `MeasureTheory.Lp ℝ 2 π` over `Bool` with uniform
probability measure `uniformOn univ` and non-smooth `1`-Lipschitz convex objective
`f(u, θ) = |u - (if θ then 1 else -1)|`. -/
theorem exists_nondegenerate_bool_l2_witness :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π) (f : ℝ → Bool → ℝ)
      (b₀ b₁ : Lp ℝ 2 π),
      ⟪b₀, b₀⟫_ℝ = 1 ∧ ⟪b₁, b₁⟫_ℝ = 1 ∧ ⟪b₀, b₁⟫_ℝ = 0 ∧
      IsL2Lipschitz π f 1 ∧ (∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      (∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π) ∧
      BddBelow (expectedObj π f '' (univ : Set (Lp ℝ 2 π))) ∧
      (optSet (expectedObj π f) univ).Nonempty ∧
      (levelSet (expectedObj π f) univ 1).Nonempty ∧
      BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj π f) univ)) ''
        levelSet (expectedObj π f) univ 1) ∧
      0 < BEps (expectedObj π f) univ 1 ∧ 0 < rhoEps (expectedObj π f) univ 1 := by
  let π : Measure Bool := uniformOn (univ : Set Bool)
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let c : Bool → ℝ := fun θ ↦ if θ then 1 else -1
  let f : ℝ → Bool → ℝ := fun u θ ↦ |u - c θ|
  have hint_all : ∀ g : Bool → ℝ, Integrable g π := fun g ↦ by
    have h := Finset.integrable_uniformOn_finset (Finset.univ : Finset Bool) g
    rwa [Finset.coe_univ] at h
  have hint_eval : ∀ g : Bool → ℝ, ∫ θ, g θ ∂π = (g true + g false) / 2 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Bool) g
    change ∫ θ, g θ ∂π = (Fintype.card Bool : ℝ)⁻¹ • ∑ x : Bool, g x at h; rw [h]; simp; ring
  let b₀ : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hc_mem : MemLp c 2 π := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by cases θ <;> simp [c])
  let b₁ : Lp ℝ 2 π := hc_mem.toLp c
  have hb₀_pt := eq_everywhere_of_ae_uniformOn_bool (Lp.coeFn_const 2 π (1 : ℝ))
  have hb₁_pt := eq_everywhere_of_ae_uniformOn_bool hc_mem.coeFn_toLp
  have hb₀_sq : ⟪b₀, b₀⟫_ℝ = 1 := by
    rw [L2.inner_def, hint_eval, hb₀_pt true, hb₀_pt false]; norm_num
  have hb₁_sq : ⟪b₁, b₁⟫_ℝ = 1 := by
    rw [L2.inner_def, hint_eval, hb₁_pt true, hb₁_pt false]; simp [c]
  have hb₀₁ : ⟪b₀, b₁⟫_ℝ = 0 := by
    rw [L2.inner_def, hint_eval, hb₀_pt true, hb₀_pt false, hb₁_pt true, hb₁_pt false]; simp [c]
  have hnorm_sq : ∀ z : Lp ℝ 2 π, ‖z‖ ^ 2 = ((z true) ^ 2 + (z false) ^ 2) / 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_eval]; simp [sq]
  have hsub_pt : ∀ x₁ x₂ : Lp ℝ 2 π, ∀ θ : Bool, (x₁ - x₂ : Lp ℝ 2 π) θ = x₁ θ - x₂ θ :=
    fun x₁ x₂ ↦ eq_everywhere_of_ae_uniformOn_bool (Lp.coeFn_sub x₁ x₂)
  have hlip : IsL2Lipschitz π f 1 := by
    refine ⟨zero_le_one, fun x₁ x₂ ↦ ⟨(memLp_two_iff_integrable_sq
      Measurable.of_discrete.aestronglyMeasurable).mpr (hint_all _), ?_⟩⟩
    have hpt : ∀ θ : Bool, (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ≤ (x₁ θ - x₂ θ) ^ 2 := fun θ ↦ by
      have habs : |f (x₁ θ) θ - f (x₂ θ) θ| ≤ |x₁ θ - x₂ θ| := by
        simpa [f] using abs_abs_sub_abs_le_abs_sub (x₁ θ - c θ) (x₂ θ - c θ)
      rw [← sq_abs, ← sq_abs (x₁ θ - x₂ θ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hint_eval, one_pow, one_mul, hnorm_sq (x₁ - x₂), hsub_pt x₁ x₂ true, hsub_pt x₁ x₂ false]
    linarith [hpt true, hpt false]
  have hconv_f : ∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ) := fun θ ↦
    (show (fun u : ℝ ↦ f u θ) = (norm : ℝ → ℝ) ∘ (fun u : ℝ ↦ u - c θ) by ext u; simp [f]) ▸
      convexOn_univ_norm.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (c θ))
  have hint_f : ∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π := fun _ ↦ hint_all _
  have hexp_eval : ∀ x : Lp ℝ 2 π, expectedObj π f x = (|x true - 1| + |x false + 1|) / 2 :=
    fun x ↦ by rw [expectedObj_def, hint_eval]; simp [f, c, sub_neg_eq_add]
  have hexp_nonneg : ∀ x : Lp ℝ 2 π, 0 ≤ expectedObj π f x :=
    fun x ↦ by rw [hexp_eval x]; positivity
  have hb₁_zero : expectedObj π f b₁ = 0 := by
    rw [hexp_eval b₁, hb₁_pt true, hb₁_pt false]; simp [c]
  have hbdd_below : BddBelow (expectedObj π f '' (univ : Set (Lp ℝ 2 π))) :=
    ⟨0, forall_mem_image.mpr fun x _ ↦ hexp_nonneg x⟩
  have hopt_val : optVal (expectedObj π f) univ = 0 :=
    le_antisymm (by linarith [optVal_le_of_mem hbdd_below (mem_univ b₁)])
      (le_csInf ⟨expectedObj π f b₁, mem_image_of_mem _ (mem_univ b₁)⟩
        (forall_mem_image.mpr fun x _ ↦ hexp_nonneg x))
  have hopt_eq : optSet (expectedObj π f) univ = {b₁} := by
    ext x; simp only [mem_optSet_iff, mem_univ, true_and, hopt_val, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hb₁_zero⟩
    rw [hexp_eval x] at hx
    have hxt : x true = 1 := by
      linarith [abs_eq_zero.mp (by linarith [abs_nonneg (x true - 1), abs_nonneg (x false + 1)] :
        |x true - 1| = 0)]
    have hxf : x false = -1 := by
      linarith [abs_eq_zero.mp (by linarith [abs_nonneg (x true - 1), abs_nonneg (x false + 1)] :
        |x false + 1| = 0)]
    have hdiff0 : ‖x - b₁‖ ^ 2 = 0 := by
      rw [hnorm_sq (x - b₁), hsub_pt x b₁ true, hsub_pt x b₁ false, hxt, hxf,
        hb₁_pt true, hb₁_pt false]; simp [c]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  have hopt_ne : (optSet (expectedObj π f) univ).Nonempty := hopt_eq ▸ singleton_nonempty b₁
  have h0_pt := eq_everywhere_of_ae_uniformOn_bool (Lp.coeFn_zero ℝ 2 π)
  have h0_lvl : (0 : Lp ℝ 2 π) ∈ levelSet (expectedObj π f) univ 1 :=
    ⟨mem_univ _, by rw [hexp_eval 0, h0_pt true, h0_pt false, hopt_val]; norm_num⟩
  have hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj π f) univ)) ''
      levelSet (expectedObj π f) univ 1) := by
    refine ⟨2, forall_mem_image.mpr fun x ⟨_, hx_lvl⟩ ↦ ?_⟩
    rw [hopt_eq, Metric.infDist_singleton, dist_eq_norm]
    rw [hexp_eval x, hopt_val, sub_zero] at hx_lvl
    have hsq_le : ‖x - b₁‖ ^ 2 ≤ 2 ^ 2 := by
      rw [hnorm_sq (x - b₁), hsub_pt x b₁ true, hsub_pt x b₁ false, hb₁_pt true, hb₁_pt false]
      have hct : c true = 1 := rfl; have hcf : c false = -1 := rfl
      rw [hct, hcf, sub_neg_eq_add, ← sq_abs (x true - 1), ← sq_abs (x false + 1)]
      nlinarith [abs_nonneg (x true - 1), abs_nonneg (x false + 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq_le
  have hB_pos : 0 < BEps (expectedObj π f) univ 1 := by
    have h0_dist : Metric.infDist (0 : Lp ℝ 2 π) (optSet (expectedObj π f) univ) = 1 := by
      rw [hopt_eq, Metric.infDist_singleton, dist_eq_norm, zero_sub, norm_neg]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [← real_inner_self_eq_norm_sq, hb₁_sq]; norm_num)
    linarith [infDist_optSet_le_BEps hbddB h0_lvl]
  have hρ_pos : 0 < rhoEps (expectedObj π f) univ 1 :=
    lt_of_lt_of_le (div_pos zero_lt_one hB_pos)
      (div_BEps_le_rhoEps hopt_ne ⟨0, h0_lvl⟩ hB_pos hbddB isClosed_univ
        (continuous_expectedObj_of_isL2Lipschitz hlip hint_f)
        (convexOn_univ_expectedObj (Eventually.of_forall hconv_f) hint_f)
        convex_univ hbdd_below)
  exact ⟨π, hprob, f, b₀, b₁, hb₀_sq, hb₁_sq, hb₀₁, hlip, hconv_f, hint_f,
    hbdd_below, hopt_ne, ⟨0, h0_lvl⟩, hbddB, hB_pos, hρ_pos⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- UQ Problem optimality (`Definition 2.1`): if `xStar ∈ Ω` minimizes `θ ↦ f (xStar θ) θ`
`π`-almost everywhere against every `y ∈ Ω`, then `expectedObj π f '' Ω` is bounded below and
`xStar ∈ optSet (expectedObj π f) Ω`. -/
theorem mem_optSet_expectedObj_of_ae_min {π : Measure Θ} {f : E → Θ → ℝ}
    {Ω : Set (Lp E 2 π)} {xStar : Lp E 2 π} (hxStar : xStar ∈ Ω)
    (hint : ∀ y ∈ Ω, Integrable (fun θ ↦ f (y θ) θ) π)
    (hmin : ∀ y ∈ Ω, ∀ᵐ θ ∂π, f (xStar θ) θ ≤ f (y θ) θ) :
    BddBelow (expectedObj π f '' Ω) ∧ xStar ∈ optSet (expectedObj π f) Ω := by
  have hle : ∀ y ∈ Ω, expectedObj π f xStar ≤ expectedObj π f y := fun y hy ↦
    integral_mono_ae (hint xStar hxStar) (hint y hy) (hmin y hy)
  have hbdd : BddBelow (expectedObj π f '' Ω) :=
    ⟨expectedObj π f xStar, forall_mem_image.mpr hle⟩
  exact ⟨hbdd, (mem_optSet_iff_forall_le hbdd).mpr ⟨hxStar, hle⟩⟩

end L2SpecializationsAndWitness

end Papers.arxiv_2207_02078
