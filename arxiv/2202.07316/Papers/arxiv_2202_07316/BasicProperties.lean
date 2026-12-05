module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2202_07316.Defs
public import TauCeti.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Basic Properties of Weak Uniform Convex and Convertible Nonconvex Functions

Formalization of Section 2.1–2.2 of *Optimization Conditions and Decomposable Algorithms for
Convertible Nonconvex Optimization* (`arXiv:2202.07316`):
- Hierarchy among uniform, strong uniform, weak uniform, and ordinary convex functions
  (Definition 2.1), together with equivalence of uniform convexity and Mathlib's `StrongConvexOn`
  for differentiable functions, and the corresponding hierarchy for CN and exact CN functions;
- Proposition 2.1: second-order Hessian characterization of weak and strong uniform convexity on
  `ℝ^d` (forward direction for general `B(z)`, and converse for constant PSD/PD matrices `B`);
- Proposition 2.2: exactness via `X(f) = X(g)`, closedness of `X(g)` and `X(f)` (under continuity),
  and slice infimum identities over `Y_g(x)` and `X_g(y)`;
- Examples 2.1–2.7 illustrating weak/strong/uniform convexity and exact/non-exact CN forms.

## Main declarations

* `Papers.arxiv_2202_07316.isUniformConvexOn_iff_strongConvexOn`: equivalence between
  `IsUniformConvexOn S g` and differentiability on `S` plus `StrongConvexOn S ρ g` for `ρ > 0`.
* `Papers.arxiv_2202_07316.IsUniformConvexOn.isStrongUniformConvexOn`,
  `Papers.arxiv_2202_07316.IsStrongUniformConvexOn.isWeakUniformConvexOn`,
  `Papers.arxiv_2202_07316.IsWeakUniformConvexOn.convexOn`: convexity hierarchy.
* `Papers.arxiv_2202_07316.IsWeakUniformConvexWithOn.hessianMatrix_le`,
  `Papers.arxiv_2202_07316.isWeakUniformConvexWithOn_univ_of_hessianMatrix_ge`: Proposition 2.1.
* `Papers.arxiv_2202_07316.isExactCNFormOn_iff_cnPointSet_eq`,
  `Papers.arxiv_2202_07316.isClosed_cnFeasibleSet`,
  `Papers.arxiv_2202_07316.isClosed_cnPointSet_of_continuous`,
  `Papers.arxiv_2202_07316.cn_eq_sInf_ySlice`,
  `Papers.arxiv_2202_07316.sInf_xSlice_le`: Proposition 2.2.

## Source correspondence

- `main.tex`, Section 2 (lines 177–296 and 346–370): Definition 2.1,
  Examples 2.1–2.3, Proposition 2.1, Definition 2.2, Proposition 2.2, and Examples 2.4–2.7.

## Formalization Notes

1. In Proposition 2.1, `main.tex` states the converse for an arbitrary matrix-valued function
   `B(x, y)` satisfying `dᵀ ∇²g(x, y) d ≥ dᵀ B(x, y) d`; this fails when `B` varies with `(x, y)`
   (e.g. `g(x) = x⁴`, `B(x) = 12 x²`), and holds when `B` is constant.
2. In Proposition 2.2(2), `main.tex` asserts `X(f)` is closed for `S = ℝⁿ` without continuity
   hypotheses on `f`; we include `Continuous f` and `Continuous P.obj`.
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Convexity Hierarchy and Equivalence with `StrongConvexOn` (Definition 2.1) -/

section ConvexityHierarchy

variable {γ : Type*} [Fintype γ]

private lemma dotProduct_self_ofLp_eq_norm_sq (d : EuclideanSpace ℝ γ) :
    d.ofLp ⬝ᵥ d.ofLp = ‖d‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [dotProduct, sq]

/-- A differentiable function on a convex set is `IsUniformConvexOn S g` if and only if it is
differentiable at every point of `S` and `StrongConvexOn S ρ g` for some `ρ > 0`. -/
theorem isUniformConvexOn_iff_strongConvexOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} :
    IsUniformConvexOn S g ↔
      (∀ z ∈ S, DifferentiableAt ℝ g z) ∧ ∃ ρ > 0, StrongConvexOn S ρ g := by
  rw [isUniformConvexOn_def]
  constructor
  · rintro ⟨hS, hdiff, ρ, hρ, hbound⟩
    refine ⟨hdiff, ρ, hρ, hS, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    set z : EuclideanSpace ℝ γ := a • z₁ + b • z₂
    have hz : z ∈ S := hS hz₁ hz₂ ha hb hab
    have h1 := hbound z hz (z₁ - z) (by simpa [z] using hz₁)
    have h2 := hbound z hz (z₂ - z) (by simpa [z] using hz₂)
    simp only [add_sub_cancel, inner_gradient_left] at h1 h2
    have hlin : a * fderiv ℝ g z (z₁ - z) + b * fderiv ℝ g z (z₂ - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      have hvec : a • (z₁ - z) + b • (z₂ - z) = 0 := by
        dsimp [z]
        calc a • (z₁ - (a • z₁ + b • z₂)) + b • (z₂ - (a • z₁ + b • z₂))
            = (1 - (a + b)) • (a • z₁ + b • z₂) := by module
          _ = 0 := by simp [hab]
      rw [hvec, map_zero]
    have hdiff_z₁ : z₁ - z = b • (z₁ - z₂) := by
      have : z₁ = (a + b) • z₁ := by rw [hab, one_smul]
      calc z₁ - (a • z₁ + b • z₂) = (a + b) • z₁ - (a • z₁ + b • z₂) := by rw [← this]
        _ = b • (z₁ - z₂) := by module
    have hdiff_z₂ : z₂ - z = (-a) • (z₁ - z₂) := by
      have : z₂ = (a + b) • z₂ := by rw [hab, one_smul]
      calc z₂ - (a • z₁ + b • z₂) = (a + b) • z₂ - (a • z₁ + b • z₂) := by rw [← this]
        _ = (-a) • (z₁ - z₂) := by module
    have hnorm : a * ‖z₁ - z‖ ^ 2 + b * ‖z₂ - z‖ ^ 2 = a * b * ‖z₁ - z₂‖ ^ 2 := by
      rw [hdiff_z₁, hdiff_z₂, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_neg, abs_of_nonneg ha]
      calc a * (b * ‖z₁ - z₂‖) ^ 2 + b * (a * ‖z₁ - z₂‖) ^ 2
          = a * b * (a + b) * ‖z₁ - z₂‖ ^ 2 := by ring
        _ = a * b * ‖z₁ - z₂‖ ^ 2 := by rw [hab, mul_one]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hsum_g : a * g z + b * g z = g z := by
      calc a * g z + b * g z = (a + b) * g z := by ring
        _ = g z := by rw [hab, one_mul]
    have hquad : a * (ρ / 2 * ‖z₁ - z‖ ^ 2) + b * (ρ / 2 * ‖z₂ - z‖ ^ 2) =
        a * b * (ρ / 2 * ‖z₁ - z₂‖ ^ 2) := by
      calc a * (ρ / 2 * ‖z₁ - z‖ ^ 2) + b * (ρ / 2 * ‖z₂ - z‖ ^ 2)
          = (ρ / 2) * (a * ‖z₁ - z‖ ^ 2 + b * ‖z₂ - z‖ ^ 2) := by ring
        _ = (ρ / 2) * (a * b * ‖z₁ - z₂‖ ^ 2) := by rw [hnorm]
        _ = a * b * (ρ / 2 * ‖z₁ - z₂‖ ^ 2) := by ring
    simp only [smul_eq_mul]
    linarith
  · rintro ⟨hdiff, ρ, hρ, hstrong⟩
    refine ⟨hstrong.1, hdiff, ρ, hρ, fun z hz d hzd ↦ ?_⟩
    have hdf : HasFDerivAt g (fderiv ℝ g z) z := (hdiff z hz).hasFDerivAt
    have h := hstrong.add_add_le_of_hasFDerivWithinAt hz hzd hdf.hasFDerivWithinAt
    rw [add_sub_cancel_left, ← inner_gradient_left] at h
    linarith

/-- Every uniform convex function on `S` is strong uniform convex on `S`. -/
theorem IsUniformConvexOn.isStrongUniformConvexOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} (hg : IsUniformConvexOn S g) :
    IsStrongUniformConvexOn S g := by
  classical
  rw [isUniformConvexOn_def] at hg
  rcases hg with ⟨hS, hdiff, ρ, hρ, hbound⟩
  rw [isStrongUniformConvexOn_def]
  refine ⟨fun _ ↦ ρ • (1 : Matrix γ γ ℝ), ?_⟩
  rw [isStrongUniformConvexWithOn_def]
  have hone : (ρ • (1 : Matrix γ γ ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact mul_pos hρ (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)
  refine ⟨hS, hdiff, fun _ _ ↦ hone, fun z hz d hzd ↦ ?_⟩
  have hmat : d.ofLp ⬝ᵥ ((ρ • (1 : Matrix γ γ ℝ)) *ᵥ d.ofLp) = ρ * ‖d‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, dotProduct_self_ofLp_eq_norm_sq,
      smul_eq_mul]
  rw [hmat]
  have h := hbound z hz d hzd
  linarith

/-- Every strong uniform convex function with witness `B` is weak uniform convex with `B`. -/
theorem IsStrongUniformConvexWithOn.isWeakUniformConvexWithOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} {B : EuclideanSpace ℝ γ → Matrix γ γ ℝ}
    (hg : IsStrongUniformConvexWithOn S g B) :
    IsWeakUniformConvexWithOn S g B := by
  rw [isStrongUniformConvexWithOn_def] at hg
  rw [isWeakUniformConvexWithOn_def]
  exact ⟨hg.1, hg.2.1, fun z hz ↦ (hg.2.2.1 z hz).posSemidef, hg.2.2.2⟩

/-- Every strong uniform convex function on `S` is weak uniform convex on `S`. -/
theorem IsStrongUniformConvexOn.isWeakUniformConvexOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} (hg : IsStrongUniformConvexOn S g) :
    IsWeakUniformConvexOn S g := by
  rw [isStrongUniformConvexOn_def] at hg
  rw [isWeakUniformConvexOn_def]
  rcases hg with ⟨B, hB⟩
  exact ⟨B, hB.isWeakUniformConvexWithOn⟩

/-- Every weak uniform convex function with witness `B` is convex on `S`. -/
theorem IsWeakUniformConvexWithOn.convexOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} {B : EuclideanSpace ℝ γ → Matrix γ γ ℝ}
    (hg : IsWeakUniformConvexWithOn S g B) :
    ConvexOn ℝ S g := by
  rw [isWeakUniformConvexWithOn_def] at hg
  rcases hg with ⟨hS, _, hPSD, hbound⟩
  refine ⟨hS, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ γ := a • z₁ + b • z₂
  have hz : z ∈ S := hS hz₁ hz₂ ha hb hab
  have h1 := hbound z hz (z₁ - z) (by simpa [z] using hz₁)
  have h2 := hbound z hz (z₂ - z) (by simpa [z] using hz₂)
  simp only [add_sub_cancel, inner_gradient_left] at h1 h2
  have hq1 : 0 ≤ (z₁ - z).ofLp ⬝ᵥ (B z *ᵥ (z₁ - z).ofLp) :=
    (hPSD z hz).dotProduct_mulVec_nonneg _
  have hq2 : 0 ≤ (z₂ - z).ofLp ⬝ᵥ (B z *ᵥ (z₂ - z).ofLp) :=
    (hPSD z hz).dotProduct_mulVec_nonneg _
  have hlin : a * fderiv ℝ g z (z₁ - z) + b * fderiv ℝ g z (z₂ - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    have hvec : a • (z₁ - z) + b • (z₂ - z) = 0 := by
      dsimp [z]
      calc a • (z₁ - (a • z₁ + b • z₂)) + b • (z₂ - (a • z₁ + b • z₂))
          = (1 - (a + b)) • (a • z₁ + b • z₂) := by module
        _ = 0 := by simp [hab]
    rw [hvec, map_zero]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hsum_g : a * g z + b * g z = g z := by
    calc a * g z + b * g z = (a + b) * g z := by ring
      _ = g z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith

/-- Every weak uniform convex function on `S` is convex on `S`. -/
theorem IsWeakUniformConvexOn.convexOn {S : Set (EuclideanSpace ℝ γ)}
    {g : EuclideanSpace ℝ γ → ℝ} (hg : IsWeakUniformConvexOn S g) :
    ConvexOn ℝ S g := by
  rw [isWeakUniformConvexOn_def] at hg
  rcases hg with ⟨B, hB⟩
  exact hB.convexOn

end ConvexityHierarchy

section CNHierarchy

variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

/-- A uniform CN form is a strong uniform CN form. -/
theorem IsUniformCNFormOn.isStrongUniformCNFormOn
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsUniformCNFormOn P S₁ S₂ f) :
    IsStrongUniformCNFormOn P S₁ S₂ f := by
  rw [isUniformCNFormOn_def] at h
  rw [isStrongUniformCNFormOn_def]
  exact ⟨h.1, h.2.isStrongUniformConvexOn⟩

/-- A strong uniform CN form is a weak uniform CN form. -/
theorem IsStrongUniformCNFormOn.isWeakUniformCNFormOn
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsStrongUniformCNFormOn P S₁ S₂ f) :
    IsWeakUniformCNFormOn P S₁ S₂ f := by
  rw [isStrongUniformCNFormOn_def] at h
  rw [isWeakUniformCNFormOn_def]
  exact ⟨h.1, h.2.isWeakUniformConvexOn⟩

/-- A uniform CN function is a strong uniform CN function. -/
theorem IsUniformCNOn.isStrongUniformCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsUniformCNOn S₁ f) :
    IsStrongUniformCNOn S₁ f := by
  rw [isUniformCNOn_def] at h
  rw [isStrongUniformCNOn_def]
  rcases h with ⟨m, r, S₂, P, hP⟩
  exact ⟨m, r, S₂, P, hP.isStrongUniformCNFormOn⟩

/-- A strong uniform CN function is a weak uniform CN function. -/
theorem IsStrongUniformCNOn.isWeakUniformCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsStrongUniformCNOn S₁ f) :
    IsWeakUniformCNOn S₁ f := by
  rw [isStrongUniformCNOn_def] at h
  rw [isWeakUniformCNOn_def]
  rcases h with ⟨m, r, S₂, P, hP⟩
  exact ⟨m, r, S₂, P, hP.isWeakUniformCNFormOn⟩

/-- A weak uniform CN function is a CN function. -/
theorem IsWeakUniformCNOn.isCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsWeakUniformCNOn S₁ f) :
    IsCNOn S₁ f := by
  rw [isWeakUniformCNOn_def] at h
  rw [isCNOn_def]
  rcases h with ⟨m, r, S₂, P, hP⟩
  rw [isWeakUniformCNFormOn_def] at hP
  exact ⟨m, r, S₂, P, hP.1⟩

/-- A uniform exact CN function is a strong uniform exact CN function. -/
theorem IsUniformExactCNOn.isStrongUniformExactCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsUniformExactCNOn S₁ f) :
    IsStrongUniformExactCNOn S₁ f := by
  rw [isUniformExactCNOn_def] at h
  rw [isStrongUniformExactCNOn_def]
  rcases h with ⟨m, r, S₂, P, h1, h2⟩
  exact ⟨m, r, S₂, P, h1, h2.isStrongUniformConvexOn⟩

/-- A strong uniform exact CN function is a weak uniform exact CN function. -/
theorem IsStrongUniformExactCNOn.isWeakUniformExactCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsStrongUniformExactCNOn S₁ f) :
    IsWeakUniformExactCNOn S₁ f := by
  rw [isStrongUniformExactCNOn_def] at h
  rw [isWeakUniformExactCNOn_def]
  rcases h with ⟨m, r, S₂, P, h1, h2⟩
  exact ⟨m, r, S₂, P, h1, h2.isWeakUniformConvexOn⟩

/-- A weak uniform exact CN function is an exact CN function. -/
theorem IsWeakUniformExactCNOn.isExactCNOn {S₁ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (h : IsWeakUniformExactCNOn S₁ f) :
    IsExactCNOn S₁ f := by
  rw [isWeakUniformExactCNOn_def] at h
  rw [isExactCNOn_def]
  rcases h with ⟨m, r, S₂, P, h1, _⟩
  exact ⟨m, r, S₂, P, h1⟩

end CNHierarchy

/-! ### 2. Second-Order Hessian Characterization (Proposition 2.1) -/

section SecondOrderCharacterization

variable {γ : Type*} [Fintype γ]

private lemma contDiff_line_restrict {g : EuclideanSpace ℝ γ → ℝ} (hg : ContDiff ℝ 2 g)
    (z d : EuclideanSpace ℝ γ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ g (z + t • d)) :=
  hg.comp (by fun_prop)

private lemma hasDerivAt_line_restrict {g : EuclideanSpace ℝ γ → ℝ} (hg : ContDiff ℝ 2 g)
    (z d : EuclideanSpace ℝ γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (z + s • d)) (⟪∇ g (z + t • d), d⟫_ℝ) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add z
  have hg_diff : DifferentiableAt ℝ g (z + t • d) :=
    (hg.differentiable (by norm_num)) _
  have hcomp : HasDerivAt (g ∘ fun s : ℝ ↦ z + s • d) (fderiv ℝ g (z + t • d) d) t :=
    hg_diff.hasFDerivAt.comp_hasDerivAt t hline
  rwa [inner_gradient_left]

private lemma deriv_line_restrict {g : EuclideanSpace ℝ γ → ℝ} (hg : ContDiff ℝ 2 g)
    (z d : EuclideanSpace ℝ γ) (t : ℝ) :
    deriv (fun s : ℝ ↦ g (z + s • d)) t = ⟪∇ g (z + t • d), d⟫_ℝ :=
  (hasDerivAt_line_restrict hg z d t).deriv

private lemma iteratedDeriv_two_line_restrict [DecidableEq γ]
    {g : EuclideanSpace ℝ γ → ℝ} (hg : ContDiff ℝ 2 g)
    (z d : EuclideanSpace ℝ γ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ g (z + s • d)) t =
      d.ofLp ⬝ᵥ (Optimization.hessianMatrix g (z + t • d) *ᵥ d.ofLp) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv_eq : deriv (fun s : ℝ ↦ g (z + s • d)) =
      fun s : ℝ ↦ ContinuousLinearMap.apply ℝ ℝ d (fderiv ℝ g (z + s • d)) := by
    ext s
    rw [deriv_line_restrict hg z d s, inner_gradient_left]
    rfl
  rw [hderiv_eq]
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add z
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) (z + t • d) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
  have happly : HasDerivAt
      (fun s : ℝ ↦ ContinuousLinearMap.apply ℝ ℝ d (fderiv ℝ g (z + s • d)))
      ((ContinuousLinearMap.apply ℝ ℝ d) (fderiv ℝ (fderiv ℝ g) (z + t • d) d)) t :=
    (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt t hline)
  rw [happly.deriv, ContinuousLinearMap.apply_apply,
    Optimization.fderiv_fderiv_eq_dotProduct_mulVec]

private lemma taylorWithinEval_two_univ (φ : ℝ → ℝ) (t : ℝ) :
    taylorWithinEval φ 2 univ 0 t =
      φ 0 + t * iteratedDeriv 1 φ 0 + (1 / 2 : ℝ) * t ^ 2 * iteratedDeriv 2 φ 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    iteratedDerivWithin_univ, iteratedDeriv_zero, pow_one, Nat.factorial_one,
    smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- **Proposition 2.1 (forward, weak uniform)**: if `g` is $C^2$ and weak uniform convex with
matrix family `B`, then `0 ≤ dᵀ B(z) d ≤ dᵀ ∇²g(z) d` for all `z, d`. -/
theorem IsWeakUniformConvexWithOn.hessianMatrix_le [DecidableEq γ]
    {g : EuclideanSpace ℝ γ → ℝ} {B : EuclideanSpace ℝ γ → Matrix γ γ ℝ}
    (hg : ContDiff ℝ 2 g) (hw : IsWeakUniformConvexWithOn univ g B)
    (z d : EuclideanSpace ℝ γ) :
    0 ≤ d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) ∧
      d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) ≤ d.ofLp ⬝ᵥ (Optimization.hessianMatrix g z *ᵥ d.ofLp) := by
  rw [isWeakUniformConvexWithOn_def] at hw
  rcases hw with ⟨_, _, hPSD, hbound⟩
  refine ⟨(hPSD z (mem_univ z)).dotProduct_mulVec_nonneg d.ofLp, ?_⟩
  set φ : ℝ → ℝ := fun t ↦ g (z + t • d)
  have hφ : ContDiff ℝ 2 φ := contDiff_line_restrict hg z d
  have htay := Real.taylor_tendsto (f := φ) (x₀ := 0) (n := 2)
    convex_univ (mem_univ 0) hφ.contDiffOn
  rw [nhdsWithin_univ] at htay
  have htay_pos : Tendsto (fun t : ℝ ↦ (φ t - taylorWithinEval φ 2 univ 0 t) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using htay.mono_left nhdsWithin_le_nhds
  have hbound_t : ∀ t ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) - iteratedDeriv 2 φ 0) ≤
        (φ t - taylorWithinEval φ 2 univ 0 t) / t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := ht
    have hb : ⟪∇ g z, t • d⟫_ℝ + (1 / 2 : ℝ) * ((t • d.ofLp) ⬝ᵥ (B z *ᵥ (t • d.ofLp))) ≤
        φ t - φ 0 := by
      simpa [φ] using hbound z (mem_univ z) (t • d) (mem_univ _)
    have hgrad : ⟪∇ g z, t • d⟫_ℝ = t * iteratedDeriv 1 φ 0 := by
      rw [iteratedDeriv_one, deriv_line_restrict hg z d 0, zero_smul, add_zero, inner_smul_right]
    have hquad : (t • d.ofLp) ⬝ᵥ (B z *ᵥ (t • d.ofLp)) =
        t ^ 2 * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp)) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [taylorWithinEval_two_univ, le_div_iff₀ (sq_pos_of_pos ht0)]
    rw [hgrad, hquad] at hb
    nlinarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htay_pos
    (mem_of_superset self_mem_nhdsWithin hbound_t)
  rw [iteratedDeriv_two_line_restrict hg z d 0, zero_smul, add_zero] at hlim
  linarith

/-- **Proposition 2.1 (forward, strong uniform)**: if `g` is $C^2$ and strong uniform convex with
matrix family `B`, then `0 < dᵀ B(z) d ≤ dᵀ ∇²g(z) d` for all `z` and `d ≠ 0`. -/
theorem IsStrongUniformConvexWithOn.hessianMatrix_le [DecidableEq γ]
    {g : EuclideanSpace ℝ γ → ℝ} {B : EuclideanSpace ℝ γ → Matrix γ γ ℝ}
    (hg : ContDiff ℝ 2 g) (hs : IsStrongUniformConvexWithOn univ g B)
    (z : EuclideanSpace ℝ γ) {d : EuclideanSpace ℝ γ} (hd : d ≠ 0) :
    0 < d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) ∧
      d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) ≤ d.ofLp ⬝ᵥ (Optimization.hessianMatrix g z *ᵥ d.ofLp) := by
  have hweak := hs.isWeakUniformConvexWithOn.hessianMatrix_le hg z d
  rw [isStrongUniformConvexWithOn_def] at hs
  have hd' : d.ofLp ≠ 0 := fun h ↦ hd (WithLp.ofLp_injective _ (by simpa using h))
  exact ⟨(hs.2.2.1 z (mem_univ z)).dotProduct_mulVec_pos hd', hweak.2⟩

/-- **Proposition 2.1 (converse, constant matrix, weak uniform)**: if `g` is $C^2$, `B` is
positive semidefinite, and `dᵀ B d ≤ dᵀ ∇²g(z) d` for all `z, d`, then `g` is weak uniform convex
on `univ` with constant matrix `B`. -/
theorem isWeakUniformConvexWithOn_univ_of_hessianMatrix_ge [DecidableEq γ]
    {g : EuclideanSpace ℝ γ → ℝ} {B : Matrix γ γ ℝ}
    (hg : ContDiff ℝ 2 g) (hB : B.PosSemidef)
    (hhess : ∀ z d : EuclideanSpace ℝ γ,
      d.ofLp ⬝ᵥ (B *ᵥ d.ofLp) ≤ d.ofLp ⬝ᵥ (Optimization.hessianMatrix g z *ᵥ d.ofLp)) :
    IsWeakUniformConvexWithOn univ g (fun _ ↦ B) := by
  rw [isWeakUniformConvexWithOn_def]
  refine ⟨convex_univ, fun z _ ↦ (hg.differentiable (by norm_num)) z, fun _ _ ↦ hB, ?_⟩
  intro z _ d _
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  set φ : ℝ → ℝ := fun t ↦ g (z + t • d)
  have hφ : ContDiff ℝ 2 φ := contDiff_line_restrict hg z d
  obtain ⟨τ, hτ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := 0) (x := 1)
    (n := 1) zero_ne_one hφ.contDiffOn
  rw [uIoo_of_le zero_le_one] at hτ
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at hrem
  have hu : UniqueDiffWithinAt ℝ (uIcc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_one,
    ((hφ.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin hu)] at hrem
  have hd0 : deriv φ 0 = ⟪∇ g z, d⟫_ℝ := by
    simpa using deriv_line_restrict hg z d 0
  have hd2 : iteratedDeriv 2 φ τ =
      d.ofLp ⬝ᵥ (Optimization.hessianMatrix g (z + τ • d) *ᵥ d.ofLp) :=
    iteratedDeriv_two_line_restrict hg z d τ
  have hbound_τ := hhess (z + τ • d) d
  simp only [sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    pow_one, Nat.factorial_one, smul_eq_mul, one_pow] at hrem
  dsimp [φ] at hrem hd0 hd2
  simp only [zero_smul, add_zero, one_smul] at hrem
  linarith

/-- **Proposition 2.1 (converse, constant matrix, strong uniform)**: if `g` is $C^2$, `B` is
positive definite, and `dᵀ B d ≤ dᵀ ∇²g(z) d` for all `z, d`, then `g` is strong uniform convex
on `univ` with constant matrix `B`. -/
theorem isStrongUniformConvexWithOn_univ_of_hessianMatrix_ge [DecidableEq γ]
    {g : EuclideanSpace ℝ γ → ℝ} {B : Matrix γ γ ℝ}
    (hg : ContDiff ℝ 2 g) (hB : B.PosDef)
    (hhess : ∀ z d : EuclideanSpace ℝ γ,
      d.ofLp ⬝ᵥ (B *ᵥ d.ofLp) ≤ d.ofLp ⬝ᵥ (Optimization.hessianMatrix g z *ᵥ d.ofLp)) :
    IsStrongUniformConvexWithOn univ g (fun _ ↦ B) := by
  have hw := isWeakUniformConvexWithOn_univ_of_hessianMatrix_ge hg hB.posSemidef hhess
  rw [isWeakUniformConvexWithOn_def] at hw
  rw [isStrongUniformConvexWithOn_def]
  exact ⟨hw.1, hw.2.1, fun _ _ ↦ hB, hw.2.2.2⟩

end SecondOrderCharacterization

/-! ### 3. Properties of CN Forms and Slice Sets (Proposition 2.2) -/

section CNProperties

variable {ι κ ιCon : Type*}

/-- **Proposition 2.2(1)**: a CN form `P` of `f` on `S₁ × S₂` is exact if and only if
`cnPointSet P S₁ S₂ f = cnFeasibleSet P S₁ S₂`. -/
theorem isExactCNFormOn_iff_cnPointSet_eq
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} :
    IsExactCNFormOn P S₁ S₂ f ↔
      IsCNFormOn P S₁ S₂ f ∧ cnPointSet P S₁ S₂ f = cnFeasibleSet P S₁ S₂ := by
  rw [isExactCNFormOn_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hexact
    ext z
    simp only [mem_cnPointSet_iff, and_iff_left_iff_imp]
    exact hexact z
  · intro hset z hz
    have hz' : z ∈ cnPointSet P S₁ S₂ f := by rwa [hset]
    exact (mem_cnPointSet_iff.mp hz').2

/-- **Proposition 2.2(2a)**: when `S₁ = univ`, `S₂ = univ`, and all equality constraints `P.eqCon i`
are continuous, `cnFeasibleSet P univ univ` is closed. -/
theorem isClosed_cnFeasibleSet
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    (hcon : ∀ i : ιCon, Continuous (P.eqCon i)) :
    IsClosed (cnFeasibleSet P univ univ) := by
  have heq : cnFeasibleSet P univ univ = ⋂ i : ιCon, {z | P.eqCon i z = 0} := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_eq (hcon i) continuous_const

/-- **Proposition 2.2(2b)**: when `S₁ = univ`, `S₂ = univ`, `f` is continuous, and `P.obj` and all
`P.eqCon i` are continuous, `cnPointSet P univ univ f` is closed. -/
theorem isClosed_cnPointSet_of_continuous [Finite ι] [Finite κ]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f) (hobj : Continuous P.obj)
    (hcon : ∀ i : ιCon, Continuous (P.eqCon i)) :
    IsClosed (cnPointSet P univ univ f) := by
  have heq : cnPointSet P univ univ f =
      cnFeasibleSet P univ univ ∩ {z | f (fstProj z) = P.obj z} := by
    ext z
    simp
  rw [heq]
  exact (isClosed_cnFeasibleSet hcon).inter
    (isClosed_eq (hf.comp continuous_fstProj) hobj)

/-- **Proposition 2.2(2b) (from CN form)**: for any CN form `P` of a continuous function `f` on
`univ ×ˢ univ`, `cnPointSet P univ univ f` is closed (using continuity of the finite-dimensional
convex objective and constraints). -/
theorem isClosed_cnPointSet_of_isCNFormOn [Finite ι] [Finite κ]
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    (hf : Continuous f) : IsClosed (cnPointSet P univ univ f) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [isCNFormOn_def, jointSet_univ_univ] at hcn
  have hobj_c : ConvexOn ℝ univ P.obj := hcn.2.2.2.1
  have hobj : Continuous P.obj :=
    continuousOn_univ.mp (ConvexOn.continuousOn (E := EuclideanSpace ℝ (ι ⊕ κ)) isOpen_univ hobj_c)
  have hcon : ∀ i, Continuous (P.eqCon i) := fun i ↦
    continuousOn_univ.mp
      (ConvexOn.continuousOn (E := EuclideanSpace ℝ (ι ⊕ κ)) isOpen_univ (hcn.2.2.2.2.1 i))
  exact isClosed_cnPointSet_of_continuous hf hobj hcon

/-- **Proposition 2.2(3a)**: for any CN form `P` of `f` on `S₁ × S₂` and `x ∈ S₁`, the minimum
of `P.obj (pairEmb x ·)` over `ySlice P S₁ S₂ x` is attained and equals `f x`. -/
theorem exists_mem_ySlice_obj_eq
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ S₁) :
    ∃ y ∈ ySlice P S₁ S₂ x,
      f x = P.obj (pairEmb x y) ∧
      ∀ y' ∈ ySlice P S₁ S₂ x, f x ≤ P.obj (pairEmb x y') := by
  rw [isCNFormOn_def] at hcn
  rcases hcn.2.2.2.2.2 x hx with ⟨y, hy_feas, hy_eq, hy_min⟩
  exact ⟨y, mem_ySlice_iff.mpr hy_feas, hy_eq, fun y' hy' ↦ hy_min y' (mem_ySlice_iff.mp hy')⟩

/-- **Proposition 2.2(3b)**: `f x = sInf ((fun y ↦ P.obj (pairEmb x y)) '' ySlice P S₁ S₂ x)`. -/
theorem cn_eq_sInf_ySlice
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ S₁) :
    f x = sInf ((fun y ↦ P.obj (pairEmb x y)) '' ySlice P S₁ S₂ x) := by
  obtain ⟨y, hy, hy_eq, hy_min⟩ := exists_mem_ySlice_obj_eq hcn hx
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨P.obj (pairEmb x y), y, hy, rfl⟩ ?_
    rintro _ ⟨y', hy', rfl⟩
    exact hy_min y' hy'
  · rw [hy_eq]
    refine csInf_le ⟨f x, ?_⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hy_min y' hy'

/-- Every primal point `x ∈ xSlice P S₁ S₂ y` lies in `S₁` and satisfies
`f x ≤ P.obj (pairEmb x y)`. -/
theorem le_obj_of_mem_xSlice
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {y : EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι} (hx : x ∈ xSlice P S₁ S₂ y) :
    x ∈ S₁ ∧ f x ≤ P.obj (pairEmb x y) := by
  have hfeas : pairEmb x y ∈ cnFeasibleSet P S₁ S₂ := mem_xSlice_iff.mp hx
  have hxS₁ : x ∈ S₁ := by
    have := (mem_cnFeasibleSet_iff.mp hfeas).1
    simpa using this
  obtain ⟨_, _, _, hy_min⟩ := exists_mem_ySlice_obj_eq hcn hxS₁
  exact ⟨hxS₁, hy_min y (mem_ySlice_iff.mpr hfeas)⟩

/-- **Proposition 2.2(4)**: over any nonempty primal slice `xSlice P S₁ S₂ y` on which `f` is
bounded below,
`sInf (f '' xSlice P S₁ S₂ y) ≤ sInf ((fun x ↦ P.obj (pairEmb x y)) '' xSlice P S₁ S₂ y)`. -/
theorem sInf_xSlice_le
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P S₁ S₂ f)
    {y : EuclideanSpace ℝ κ} (hne : (xSlice P S₁ S₂ y).Nonempty)
    (hbdd : BddBelow (f '' xSlice P S₁ S₂ y)) :
    sInf (f '' xSlice P S₁ S₂ y) ≤
      sInf ((fun x ↦ P.obj (pairEmb x y)) '' xSlice P S₁ S₂ y) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (csInf_le hbdd ⟨x, hx, rfl⟩) (le_obj_of_mem_xSlice hcn hx).2

end CNProperties

/-! ### 4. Examples of Weak/Strong/Uniform Convex and CN Functions (Examples 2.1–2.7) -/

section Examples

private lemma isWeakUniformConvexOn_of_convexOn_differentiable {γ : Type*} [Fintype γ]
    {g : EuclideanSpace ℝ γ → ℝ} (hc : ConvexOn ℝ univ g) (hd : Differentiable ℝ g) :
    IsWeakUniformConvexOn univ g := by
  rw [isWeakUniformConvexOn_def]
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [isWeakUniformConvexWithOn_def]
  refine ⟨convex_univ, fun z _ ↦ hd z, fun _ _ ↦ Matrix.PosSemidef.zero, fun z _ d _ ↦ ?_⟩
  have h := (strongConvexOn_zero.mpr hc).add_add_le_of_hasFDerivWithinAt
    (mem_univ z) (mem_univ (z + d)) (hd z).hasFDerivAt.hasFDerivWithinAt
  rw [add_sub_cancel_left, ← inner_gradient_left] at h
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
  linarith

private lemma convexOn_add {γ : Type*} {f g : EuclideanSpace ℝ γ → ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (fun z ↦ f z + g z) :=
  ⟨convex_univ, fun _ hx _ hy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul, mul_add, add_add_add_comm] using
      add_le_add (hf.2 hx hy ha hb hab) (hg.2 hx hy ha hb hab)⟩

private lemma convexOn_sub_coord {γ : Type*} {f : EuclideanSpace ℝ γ → ℝ}
    (hf : ConvexOn ℝ univ f) (k : γ) :
    ConvexOn ℝ univ (fun z ↦ f z - z k) :=
  ⟨convex_univ, fun z₁ hx z₂ hy a b ha hb hab ↦ by
    have h := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h ⊢
    linarith⟩

private lemma convexOn_smul {γ : Type*} {f : EuclideanSpace ℝ γ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun z ↦ c * f z) :=
  ⟨convex_univ, fun _ hx _ hy a b ha hb hab ↦ by
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
    simp only [smul_eq_mul] at h ⊢
    linarith⟩

private lemma convexOn_coord_mul {γ : Type*} (c : ℝ) (k : γ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ c * z k) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith⟩

private lemma convexOn_even_pow_affine {γ : Type*} {L : EuclideanSpace ℝ γ → ℝ}
    (hadd : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂)
    (hsmul : ∀ (a : ℝ) z, L (a • z) = a * L z) (c : ℝ) {p : ℕ} (hp : Even p) :
    ConvexOn ℝ univ (fun z ↦ (L z - c) ^ p) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hpow := hp.convexOn_pow.2 (mem_univ (L z₁ - c)) (mem_univ (L z₂ - c)) ha hb hab
  have hlin : L (a • z₁ + b • z₂) - c = a * (L z₁ - c) + b * (L z₂ - c) := by
    rw [hadd, hsmul, hsmul]
    calc a * L z₁ + b * L z₂ - c = a * L z₁ + b * L z₂ - (a + b) * c := by rw [hab, one_mul]
      _ = a * (L z₁ - c) + b * (L z₂ - c) := by ring
  simpa only [hlin, smul_eq_mul] using hpow

private lemma differentiable_coord {γ : Type*} (k : γ) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ γ ↦ z k) :=
  fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt

/-! #### Example 2.1: `g(x, y) = (x + y - 1)^2` -/

/-- Objective function `g(x, y) = (x + y - 1)^2` from Example 2.1. -/
def ex2_1_g (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  (z (Sum.inl 0) + z (Sum.inr 0) - 1) ^ 2

/-- **Example 2.1(a)**: `g(x, y) = (x + y - 1)^2` is weak uniform convex on `ℝ × ℝ`. -/
theorem isWeakUniformConvexOn_ex2_1_g : IsWeakUniformConvexOn univ ex2_1_g := by
  refine isWeakUniformConvexOn_of_convexOn_differentiable ?_
    ((((differentiable_coord (Sum.inl 0)).add
      (differentiable_coord (Sum.inr 0))).sub_const 1).pow 2)
  exact convexOn_even_pow_affine (L := fun z ↦ z (Sum.inl 0) + z (Sum.inr 0))
    (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 1 (by decide)

/-- **Example 2.1(b)**: `g(x, y) = (x + y - 1)^2` is not strong uniform convex on `ℝ × ℝ`. -/
theorem not_isStrongUniformConvexOn_ex2_1_g : ¬ IsStrongUniformConvexOn univ ex2_1_g := by
  rw [isStrongUniformConvexOn_def]
  rintro ⟨B, hB⟩
  rw [isStrongUniformConvexWithOn_def] at hB
  rcases hB with ⟨_, _, hPD, hbound⟩
  let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    pairEmb (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![-1])
  have hd : d ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) h
    simp [d] at this
  have hd' : d.ofLp ≠ 0 := fun h ↦ hd (WithLp.ofLp_injective _ (by simpa using h))
  have hpos : 0 < d.ofLp ⬝ᵥ (B 0 *ᵥ d.ofLp) := (hPD 0 (mem_univ 0)).dotProduct_mulVec_pos hd'
  have hb₁ := hbound 0 (mem_univ 0) d (mem_univ _)
  have hb₂ := hbound 0 (mem_univ 0) (-d) (mem_univ _)
  have h0 : ex2_1_g 0 = 1 := by simp [ex2_1_g]
  have hd1 : ex2_1_g (0 + d) = 1 := by simp [ex2_1_g, d]
  have hd2 : ex2_1_g (0 + -d) = 1 := by simp [ex2_1_g, d]
  have hneg : ⟪∇ ex2_1_g 0, -d⟫_ℝ = -⟪∇ ex2_1_g 0, d⟫_ℝ := inner_neg_right _ _
  have hquad_neg : (-d).ofLp ⬝ᵥ (B 0 *ᵥ (-d).ofLp) = d.ofLp ⬝ᵥ (B 0 *ᵥ d.ofLp) := by
    change (-d.ofLp) ⬝ᵥ (B 0 *ᵥ (-d.ofLp)) = _
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [h0, hd1] at hb₁
  rw [h0, hd2, hneg, hquad_neg] at hb₂
  linarith

/-! #### Example 2.2: `g(x, y) = x^4 + y^4` -/

/-- Objective function `g(x, y) = x^4 + y^4` from Example 2.2. -/
def ex2_2_g (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  z (Sum.inl 0) ^ 4 + z (Sum.inr 0) ^ 4

/-- Open quadrant `{z | 0 < s₁ * z (Sum.inl 0) ∧ 0 < s₂ * z (Sum.inr 0)}`. -/
def ex2_2_quadrant (s₁ s₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
  {z | 0 < s₁ * z (Sum.inl 0) ∧ 0 < s₂ * z (Sum.inr 0)}

theorem convex_ex2_2_quadrant (s₁ s₂ : ℝ) : Convex ℝ (ex2_2_quadrant s₁ s₂) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change 0 < s₁ * z₁ (Sum.inl 0) ∧ 0 < s₂ * z₁ (Sum.inr 0) at hz₁
  change 0 < s₁ * z₂ (Sum.inl 0) ∧ 0 < s₂ * z₂ (Sum.inr 0) at hz₂
  change 0 < s₁ * (a * z₁ (Sum.inl 0) + b * z₂ (Sum.inl 0)) ∧
    0 < s₂ * (a * z₁ (Sum.inr 0) + b * z₂ (Sum.inr 0))
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hz₂
  · exact ⟨by linarith [mul_pos ha' hz₁.1, mul_nonneg hb hz₂.1.le],
      by linarith [mul_pos ha' hz₁.2, mul_nonneg hb hz₂.2.le]⟩

private lemma hasGradientAt_ex2_2_g (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    HasGradientAt ex2_2_g
      (WithLp.toLp 2 (Sum.elim (fun _ ↦ 4 * z (Sum.inl 0) ^ 3)
        (fun _ ↦ 4 * z (Sum.inr 0) ^ 3))) z := by
  let p₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))
  let p₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (0 : Fin 1))
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0) ^ 4)
      ((4 * z (Sum.inl 0) ^ 3) • p₁) z := by simpa [p₁] using p₁.hasFDerivAt.pow 4
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inr 0) ^ 4)
      ((4 * z (Sum.inr 0) ^ 3) • p₂) z := by simpa [p₂] using p₂.hasFDerivAt.pow 4
  have hsum : HasFDerivAt ex2_2_g
      ((4 * z (Sum.inl 0) ^ 3) • p₁ + (4 * z (Sum.inr 0) ^ 3) • p₂) z := h1.add h2
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (WithLp.toLp 2 (Sum.elim (fun _ ↦ 4 * z (Sum.inl 0) ^ 3)
        (fun _ ↦ 4 * z (Sum.inr 0) ^ 3))) =
      (4 * z (Sum.inl 0) ^ 3) • p₁ + (4 * z (Sum.inr 0) ^ 3) • p₂ := by
    ext d
    change ⟪WithLp.toLp 2 (Sum.elim (fun _ ↦ 4 * z (Sum.inl 0) ^ 3)
      (fun _ ↦ 4 * z (Sum.inr 0) ^ 3)), d⟫_ℝ = _
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp [p₁, p₂, mul_comm]
  rwa [hclm]

/-- **Example 2.2(a)**: `g(x, y) = x^4 + y^4` is strong uniform convex on every open quadrant
`ex2_2_quadrant s₁ s₂` (covering all `(x, y)` with `x ≠ 0 ∧ y ≠ 0`). -/
theorem isStrongUniformConvexOn_ex2_2_quadrant (s₁ s₂ : ℝ) :
    IsStrongUniformConvexOn (ex2_2_quadrant s₁ s₂) ex2_2_g := by
  classical
  rw [isStrongUniformConvexOn_def]
  let B : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun z ↦ Matrix.diagonal (Sum.elim (fun _ ↦ 4 * z (Sum.inl 0) ^ 2)
      (fun _ ↦ 4 * z (Sum.inr 0) ^ 2))
  refine ⟨B, ?_⟩
  rw [isStrongUniformConvexWithOn_def]
  refine ⟨convex_ex2_2_quadrant s₁ s₂,
    fun z _ ↦ (hasGradientAt_ex2_2_g z).differentiableAt, fun z hz ↦ ?_, fun z _ d _ ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_diagonal _) fun v hv ↦ ?_
    simp only [star_trivial, dotProduct, B, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr]
    have hx : z (Sum.inl 0) ≠ 0 := fun h0 ↦ by have := hz.1; simp [h0] at this
    have hy : z (Sum.inr 0) ≠ 0 := fun h0 ↦ by have := hz.2; simp [h0] at this
    have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra h; push Not at h; apply hv; ext k; rcases k with k | k <;> fin_cases k <;> simp [h]
    rcases hv_ne with hv1 | hv2
    · nlinarith [mul_self_pos.mpr hv1, sq_pos_of_ne_zero hx,
        sq_nonneg (z (Sum.inr 0) * v (Sum.inr 0))]
    · nlinarith [mul_self_pos.mpr hv2, sq_pos_of_ne_zero hy,
        sq_nonneg (z (Sum.inl 0) * v (Sum.inl 0))]
  · rw [(hasGradientAt_ex2_2_g z).gradient]
    simp only [ex2_2_g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, dotProduct, B, Matrix.mulVec_diagonal,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Sum.elim_inl, Sum.elim_inr]
    nlinarith [sq_nonneg (d (Sum.inl 0) * (d (Sum.inl 0) + 2 * z (Sum.inl 0))),
      sq_nonneg (d (Sum.inr 0) * (d (Sum.inr 0) + 2 * z (Sum.inr 0)))]

/-- **Example 2.2(b)**: `g(x, y) = x^4 + y^4` is not uniform convex on `ℝ × ℝ`. -/
theorem not_isUniformConvexOn_ex2_2_g : ¬ IsUniformConvexOn univ ex2_2_g := by
  rw [isUniformConvexOn_def]
  rintro ⟨_, _, ρ, hρ, hbound⟩
  let t : ℝ := min (1 / 2) (ρ / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_le_rho : t ≤ ρ / 4 := min_le_right _ _
  let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := pairEmb (WithLp.toLp 2 ![t]) (WithLp.toLp 2 ![0])
  have hd_norm : ‖d‖ ^ 2 = t ^ 2 := by
    rw [← dotProduct_self_ofLp_eq_norm_sq]; simp [d, dotProduct, Fintype.sum_sum_type, sq]
  have hb := hbound 0 (mem_univ 0) d (mem_univ _)
  rw [(hasGradientAt_ex2_2_g 0).gradient, hd_norm] at hb
  have h0v : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) = 0 := rfl
  have hinner0 : ⟪WithLp.toLp 2
      (Sum.elim (fun _ : Fin 1 ↦ 4 * (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Sum.inl 0) ^ 3)
        (fun _ : Fin 1 ↦ 4 * (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Sum.inr 0) ^ 3)), d⟫_ℝ =
      0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp
  have hg0 : ex2_2_g 0 = 0 := by simp [ex2_2_g]
  have hgd : ex2_2_g (0 + d) = t ^ 4 := by simp [ex2_2_g, d]
  rw [hinner0, hg0, hgd] at hb
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht4_le : t ^ 4 ≤ t ^ 2 * (ρ / 4) := by
    calc t ^ 4 = t ^ 2 * (t * t) := by ring
      _ ≤ t ^ 2 * (1 * (ρ / 4)) := by gcongr
      _ = t ^ 2 * (ρ / 4) := by ring
  nlinarith

/-! #### Example 2.3: Quadratic function `zᵀ A z + cᵀ z` -/

/-- Quadratic function `g(z) = zᵀ A z + cᵀ z` from Example 2.3. -/
def ex2_3_g {γ : Type*} [Fintype γ] (A : Matrix γ γ ℝ) (c : γ → ℝ)
    (z : EuclideanSpace ℝ γ) : ℝ :=
  z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + c ⬝ᵥ z.ofLp

/-- **Example 2.3**: `z ↦ zᵀ A z + cᵀ z` is weak uniform convex on `ℝ^d` whenever `A` is
positive semidefinite. -/
theorem isWeakUniformConvexOn_ex2_3_g {γ : Type*} [Fintype γ]
    {A : Matrix γ γ ℝ} (hA : A.PosSemidef) (c : γ → ℝ) :
    IsWeakUniformConvexOn univ (ex2_3_g A c) := by
  have hd : Differentiable ℝ (ex2_3_g A c) :=
    (Differentiable.fun_sum fun i _ ↦ (differentiable_coord i).mul
      (Differentiable.fun_sum fun j _ ↦ (differentiable_coord j).const_mul (A i j))).add
      (Differentiable.fun_sum fun i _ ↦ (differentiable_coord i).const_mul (c i))
  have hc : ConvexOn ℝ univ (ex2_3_g A c) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hsymmM : A.IsSymm := hA.isHermitian
    have hsymm : z₁.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp) = z₂.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymmM.eq, dotProduct_comm]
    have hpsd : 0 ≤ (z₁.ofLp - z₂.ofLp) ⬝ᵥ (A *ᵥ (z₁.ofLp - z₂.ofLp)) :=
      hA.dotProduct_mulVec_nonneg (z₁.ofLp - z₂.ofLp)
    have hquad : (a • z₁.ofLp + b • z₂.ofLp) ⬝ᵥ (A *ᵥ (a • z₁.ofLp + b • z₂.ofLp)) +
        a * b * ((z₁.ofLp - z₂.ofLp) ⬝ᵥ (A *ᵥ (z₁.ofLp - z₂.ofLp))) =
        a * (z₁.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp)) + b * (z₂.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_add,
        add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hsymm]
      have h1 : a * (a * (z₁.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp)) + b * (z₂.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp))) +
          b * (a * (z₂.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp)) + b * (z₂.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp))) +
          a * b * (z₁.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp) - z₂.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp) -
            (z₂.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp) - z₂.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp))) =
          a * (a + b) * (z₁.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp)) +
            b * (a + b) * (z₂.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp)) := by ring
      rw [h1, hab, mul_one, mul_one]
    have hlin : c ⬝ᵥ (a • z₁.ofLp + b • z₂.ofLp) = a * (c ⬝ᵥ z₁.ofLp) + b * (c ⬝ᵥ z₂.ofLp) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    change (a • z₁.ofLp + b • z₂.ofLp) ⬝ᵥ (A *ᵥ (a • z₁.ofLp + b • z₂.ofLp)) +
        c ⬝ᵥ (a • z₁.ofLp + b • z₂.ofLp) ≤
      a * (z₁.ofLp ⬝ᵥ (A *ᵥ z₁.ofLp) + c ⬝ᵥ z₁.ofLp) +
      b * (z₂.ofLp ⬝ᵥ (A *ᵥ z₂.ofLp) + c ⬝ᵥ z₂.ofLp)
    nlinarith [mul_nonneg ha hb]
  exact isWeakUniformConvexOn_of_convexOn_differentiable hc hd

/-! #### Example 2.4: Multiple weak uniform exact CN forms for `f(x₁, x₂) = 2 x₁ x₂` -/

/-- Objective function `f(x₁, x₂) = 2 x₁ x₂` from Example 2.4. -/
def ex2_4_f (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 * x 1

theorem ex2_4_f_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex2_4_f x = 2 * x 0 * x 1 := by rfl

/-- First CN form `[(x₁ + x₂)^2 - y₁ - y₂ : x₁^2 - y₁, x₂^2 - y₂]` in Example 2.4. -/
def ex2_4_P₁ : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (Fin 2) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1)) ^ 2 - z (Sum.inr 0) - z (Sum.inr 1)
  eqCon i z := z (Sum.inl i) ^ 2 - z (Sum.inr i)
  ineqCon j := j.elim

/-- Second exact CN form `[(x₁ + x₂)^2 - y₁ : x₁^2 + x₂^2 - y₁]` (rescaled by `1/2` in the text's
typo `[0.5(x₁ + x₂)^2 - 0.5 y₁ : x₁^2 + x₂^2 - y₁]`, which equals `x₁ x₂`). -/
def ex2_4_P₂ : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (Fin 1) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1)) ^ 2 - z (Sum.inr 0)
  eqCon _ z := z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2 - z (Sum.inr 0)
  ineqCon j := j.elim

private lemma convexOn_coord_pow_sub {γ : Type*} (k₁ k₂ : γ) {p : ℕ} (hp : Even p) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ p - z k₂) := by
  have h1 := convexOn_even_pow_affine (L := fun z : EuclideanSpace ℝ γ ↦ z k₁)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 hp
  simpa only [sub_zero] using convexOn_sub_coord h1 k₂

/-- **Example 2.4(a)**: `ex2_4_P₁` is a weak uniform exact CN form of `2 x₁ x₂`. -/
theorem isWeakUniformExactCNFormOn_ex2_4_P₁ :
    IsExactCNFormOn ex2_4_P₁ univ univ ex2_4_f ∧
      IsWeakUniformConvexOn (jointSet univ univ) ex2_4_P₁.obj := by
  have hsq := convexOn_even_pow_affine
    (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ z (Sum.inl 0) + z (Sum.inl 1))
    (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 0 (by decide : Even 2)
  have hobj_conv : ConvexOn ℝ univ ex2_4_P₁.obj := by
    simpa only [ex2_4_P₁, sub_zero] using
      convexOn_sub_coord (convexOn_sub_coord hsq (Sum.inr 0)) (Sum.inr 1)
  have hobj_diff : Differentiable ℝ ex2_4_P₁.obj :=
    ((((differentiable_coord (Sum.inl 0)).add (differentiable_coord (Sum.inl 1))).pow 2).sub
      (differentiable_coord (Sum.inr 0))).sub (differentiable_coord (Sum.inr 1))
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) ex2_4_P₁.obj := by
    rw [jointSet_univ_univ]
    exact isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv hobj_diff
  refine ⟨?_, hw_obj⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn, fun i ↦ ?_,
    fun x _ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [jointSet_univ_univ]; exact convexOn_coord_pow_sub (Sum.inl i) (Sum.inr i) (by decide)
  · refine ⟨WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2], ?_, ?_, ?_⟩
    · simp [mem_cnFeasibleSet_iff, ex2_4_P₁, Fin.forall_fin_two]
    · simp [ex2_4_f, ex2_4_P₁]; ring
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have h0 := hy'.2.2 0; have h1 := hy'.2.2 1
      simp only [ex2_4_P₁, pairEmb_apply_inl, pairEmb_apply_inr, sub_eq_zero] at h0 h1
      simp only [ex2_4_f, ex2_4_P₁, pairEmb_apply_inl, pairEmb_apply_inr]; nlinarith
  · rw [mem_cnFeasibleSet_iff] at hz
    have h0 := hz.2.2 0; have h1 := hz.2.2 1
    simp only [ex2_4_P₁, sub_eq_zero] at h0 h1
    simp only [ex2_4_f, ex2_4_P₁, fstProj_apply]; nlinarith

/-- **Example 2.4(b)**: `ex2_4_P₂` is a second weak uniform exact CN form of `2 x₁ x₂`. -/
theorem isWeakUniformExactCNFormOn_ex2_4_P₂ :
    IsExactCNFormOn ex2_4_P₂ univ univ ex2_4_f ∧
      IsWeakUniformConvexOn (jointSet univ univ) ex2_4_P₂.obj := by
  have hsq := convexOn_even_pow_affine
    (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ z (Sum.inl 0) + z (Sum.inl 1))
    (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 0 (by decide : Even 2)
  have hobj_conv : ConvexOn ℝ univ ex2_4_P₂.obj := by
    simpa only [ex2_4_P₂, sub_zero] using convexOn_sub_coord hsq (Sum.inr 0)
  have hobj_diff : Differentiable ℝ ex2_4_P₂.obj :=
    (((differentiable_coord (Sum.inl 0)).add (differentiable_coord (Sum.inl 1))).pow 2).sub
      (differentiable_coord (Sum.inr 0))
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) ex2_4_P₂.obj := by
    rw [jointSet_univ_univ]
    exact isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv hobj_diff
  have hcon_conv : ConvexOn ℝ (jointSet univ univ) (ex2_4_P₂.eqCon 0) := by
    rw [jointSet_univ_univ]
    have h0 := convexOn_even_pow_affine
      (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ z (Sum.inl 0))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
    have h1 := convexOn_even_pow_affine
      (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ z (Sum.inl 1))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
    simpa only [ex2_4_P₂, sub_zero] using convexOn_sub_coord (convexOn_add h0 h1) (Sum.inr 0)
  refine ⟨?_, hw_obj⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn,
    fun i ↦ by fin_cases i; exact hcon_conv, fun x _ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · refine ⟨WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2], ?_, ?_, ?_⟩
    · simp [mem_cnFeasibleSet_iff, ex2_4_P₂]
    · simp [ex2_4_f, ex2_4_P₂]; ring
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have h0 := hy'.2.2 0
      simp only [ex2_4_P₂, pairEmb_apply_inl, pairEmb_apply_inr, sub_eq_zero] at h0
      simp only [ex2_4_f, ex2_4_P₂, pairEmb_apply_inl, pairEmb_apply_inr]; nlinarith
  · rw [mem_cnFeasibleSet_iff] at hz
    have h0 := hz.2.2 0
    simp only [ex2_4_P₂, sub_eq_zero] at h0
    simp only [ex2_4_f, ex2_4_P₂, fstProj_apply]; nlinarith

/-- **Example 2.4(c)**: `f(x₁, x₂) = 2 x₁ x₂` is a weak uniform exact CN function on `ℝ²`. -/
theorem isWeakUniformExactCNOn_ex2_4_f : IsWeakUniformExactCNOn univ ex2_4_f := by
  rw [isWeakUniformExactCNOn_def]
  exact ⟨2, 2, univ, ex2_4_P₁, isWeakUniformExactCNFormOn_ex2_4_P₁.1,
    isWeakUniformExactCNFormOn_ex2_4_P₁.2⟩

/-! #### Example 2.5: Difference of weak uniform convex (DC) functions -/

/-- CN program `[d(z) - y₀ : c(z) - y₀]` representing the DC function `d(z) - c(z)`. -/
def dcCNProgram {γ : Type*} (d c : EuclideanSpace ℝ γ → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (γ ⊕ Fin 1)) (Fin 1) Empty where
  obj z := d (fstProj z) - z (Sum.inr 0)
  eqCon _ z := c (fstProj z) - z (Sum.inr 0)
  ineqCon j := j.elim

/-- **Example 2.5**: any difference `d(z) - c(z)` of weak uniform convex functions on `ℝ^d`
is a weak uniform exact CN function on `ℝ^d`. -/
theorem isWeakUniformExactCNOn_sub_of_isWeakUniformConvexOn {γ : Type*} [Fintype γ]
    {d c : EuclideanSpace ℝ γ → ℝ}
    (hd : IsWeakUniformConvexOn univ d) (hc : IsWeakUniformConvexOn univ c) :
    IsWeakUniformExactCNOn univ (fun z ↦ d z - c z) := by
  have hd_conv : ConvexOn ℝ univ d := hd.convexOn
  have hc_conv : ConvexOn ℝ univ c := hc.convexOn
  rw [isWeakUniformConvexOn_def] at hd
  rcases hd with ⟨Bd, hBd⟩
  rw [isWeakUniformConvexWithOn_def] at hBd
  have hd_diff : Differentiable ℝ d := fun x ↦ hBd.2.1 x (mem_univ x)
  have hfst : (fstProj : EuclideanSpace ℝ (γ ⊕ Fin 1) → EuclideanSpace ℝ γ) = fstProjCLM := by
    ext z; simp
  have hobj_conv : ConvexOn ℝ univ (dcCNProgram d c).obj :=
    convexOn_sub_coord ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simpa only [fstProj_add, fstProj_smul] using
        hd_conv.2 (mem_univ (fstProj z₁)) (mem_univ (fstProj z₂)) ha hb hab⟩ (Sum.inr 0)
  have hobj_diff : Differentiable ℝ (dcCNProgram d c).obj := by
    change Differentiable ℝ (fun z : EuclideanSpace ℝ (γ ⊕ Fin 1) ↦ d (fstProj z) - z (Sum.inr 0))
    simp_rw [hfst]
    exact (hd_diff.comp fstProjCLM.differentiable).sub (differentiable_coord (Sum.inr 0))
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) (dcCNProgram d c).obj := by
    rw [jointSet_univ_univ]
    exact isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv hobj_diff
  have hcon_conv : ConvexOn ℝ (jointSet univ univ) ((dcCNProgram d c).eqCon 0) := by
    rw [jointSet_univ_univ]
    exact convexOn_sub_coord ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simpa only [fstProj_add, fstProj_smul] using
        hc_conv.2 (mem_univ (fstProj z₁)) (mem_univ (fstProj z₂)) ha hb hab⟩ (Sum.inr 0)
  rw [isWeakUniformExactCNOn_def]
  refine ⟨1, 1, univ, dcCNProgram d c, ?_, hw_obj⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn,
    fun i ↦ by fin_cases i; exact hcon_conv, fun x _ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · refine ⟨WithLp.toLp 2 ![c x], ?_, ?_, ?_⟩
    · simp [mem_cnFeasibleSet_iff, dcCNProgram]
    · simp [dcCNProgram]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have h0 := hy'.2.2 0
      simp only [dcCNProgram, fstProj_pairEmb, pairEmb_apply_inr, sub_eq_zero] at h0 ⊢; linarith
  · rw [mem_cnFeasibleSet_iff] at hz
    have h0 := hz.2.2 0; simp only [dcCNProgram, sub_eq_zero] at h0 ⊢; linarith

theorem isWeakUniformCNOn_sub_of_isWeakUniformConvexOn {γ : Type*} [Fintype γ]
    {d c : EuclideanSpace ℝ γ → ℝ}
    (hd : IsWeakUniformConvexOn univ d) (hc : IsWeakUniformConvexOn univ c) :
    IsWeakUniformCNOn univ (fun z ↦ d z - c z) := by
  have hex := isWeakUniformExactCNOn_sub_of_isWeakUniformConvexOn hd hc
  rw [isWeakUniformExactCNOn_def] at hex
  rw [isWeakUniformCNOn_def]
  rcases hex with ⟨m, r, S₂, P, h1, h2⟩
  rw [isExactCNFormOn_def] at h1
  exact ⟨m, r, S₂, P, by rw [isWeakUniformCNFormOn_def]; exact ⟨h1.1, h2⟩⟩

/-! #### Example 2.6: `(x₁ + x₂ - 1)^2 + λ (|x₁|^(1/2) + |x₂|^(1/2))` -/

/-- Nonsmooth objective `f(x₁, x₂) = (x₁ + x₂ - 1)^2 + λ (|x₁|^(1/2) + |x₂|^(1/2))`
from Example 2.6. -/
noncomputable def ex2_6_f (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + x 1 - 1) ^ 2 + lam * (|x 0| ^ ((1 : ℝ) / 2) + |x 1| ^ ((1 : ℝ) / 2))

theorem ex2_6_f_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2_6_f lam x =
      (x 0 + x 1 - 1) ^ 2 + lam * (|x 0| ^ ((1 : ℝ) / 2) + |x 1| ^ ((1 : ℝ) / 2)) := by
  rw [ex2_6_f]

/-- CN program `[(x₁ + x₂ - 1)^2 + λ(y₁ + y₄) : y₁⁴ - y₃, x₁² - y₃, y₂² - y₁,
y₄⁴ - y₆, x₂² - y₆, y₅² - y₄]` from Example 2.6. -/
def ex2_6_P (lam : ℝ) : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) (Fin 6) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + lam * (z (Sum.inr 0) + z (Sum.inr 3))
  eqCon i z :=
    match i with
    | 0 => z (Sum.inr 0) ^ 4 - z (Sum.inr 2)
    | 1 => z (Sum.inl 0) ^ 2 - z (Sum.inr 2)
    | 2 => z (Sum.inr 1) ^ 2 - z (Sum.inr 0)
    | 3 => z (Sum.inr 3) ^ 4 - z (Sum.inr 5)
    | 4 => z (Sum.inl 1) ^ 2 - z (Sum.inr 5)
    | 5 => z (Sum.inr 4) ^ 2 - z (Sum.inr 3)
  ineqCon j := j.elim

private lemma fourth_root_unique {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 4 = v ^ 4) :
    u = v := by
  have h1 : (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : (u - v) * (u + v) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4 <;> linarith
  · nlinarith [sq_nonneg u, sq_nonneg v]

/-- **Example 2.6**: `ex2_6_P lam` is a weak uniform exact CN form of `ex2_6_f lam` on `ℝ²`. -/
theorem isWeakUniformExactCNOn_ex2_6_f (lam : ℝ) :
    IsWeakUniformExactCNOn univ (ex2_6_f lam) := by
  have hsq := convexOn_even_pow_affine
    (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6) ↦ z (Sum.inl 0) + z (Sum.inl 1))
    (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 1 (by decide : Even 2)
  have hobj_conv : ConvexOn ℝ univ (ex2_6_P lam).obj := by
    simpa only [ex2_6_P, mul_add] using
      convexOn_add hsq (convexOn_add (convexOn_coord_mul lam (Sum.inr 0))
        (convexOn_coord_mul lam (Sum.inr 3)))
  have hobj_diff : Differentiable ℝ (ex2_6_P lam).obj :=
    ((((differentiable_coord (Sum.inl 0)).add
      (differentiable_coord (Sum.inl 1))).sub_const 1).pow 2).add
      (((differentiable_coord (Sum.inr 0)).add
        (differentiable_coord (Sum.inr 3))).const_mul lam)
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) (ex2_6_P lam).obj := by
    rw [jointSet_univ_univ]
    exact isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv hobj_diff
  have hcon_conv : ∀ i : Fin 6, ConvexOn ℝ (jointSet univ univ) ((ex2_6_P lam).eqCon i) := by
    rw [jointSet_univ_univ]; intro i; fin_cases i
    · exact convexOn_coord_pow_sub (Sum.inr 0) (Sum.inr 2) (by decide)
    · exact convexOn_coord_pow_sub (Sum.inl 0) (Sum.inr 2) (by decide)
    · exact convexOn_coord_pow_sub (Sum.inr 1) (Sum.inr 0) (by decide)
    · exact convexOn_coord_pow_sub (Sum.inr 3) (Sum.inr 5) (by decide)
    · exact convexOn_coord_pow_sub (Sum.inl 1) (Sum.inr 5) (by decide)
    · exact convexOn_coord_pow_sub (Sum.inr 4) (Sum.inr 3) (by decide)
  rw [isWeakUniformExactCNOn_def]
  refine ⟨6, 6, univ, ex2_6_P lam, ?_, hw_obj⟩
  rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn, hcon_conv, fun x _ ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · let y : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2
      ![|x 0| ^ ((1 : ℝ) / 2), |x 0| ^ ((1 : ℝ) / 4), x 0 ^ 2,
        |x 1| ^ ((1 : ℝ) / 2), |x 1| ^ ((1 : ℝ) / 4), x 1 ^ 2]
    have hrpow4 : ∀ a : ℝ, (|a| ^ (2 : ℝ)⁻¹) ^ 4 = a ^ 2 := fun a ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hrpow2 : ∀ a : ℝ, (|a| ^ (4 : ℝ)⁻¹) ^ 2 = |a| ^ (2 : ℝ)⁻¹ := fun a ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]
      refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;> simp [ex2_6_P, y, hrpow4, hrpow2]
    · simp [ex2_6_f, ex2_6_P, y]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have hc0 := hy'.2.2 0; have hc1 := hy'.2.2 1; have hc2 := hy'.2.2 2
      have hc3 := hy'.2.2 3; have hc4 := hy'.2.2 4; have hc5 := hy'.2.2 5
      simp only [ex2_6_P, pairEmb_apply_inl, pairEmb_apply_inr, sub_eq_zero]
        at hc0 hc1 hc2 hc3 hc4 hc5
      have h0 : (|x 0| ^ ((1 : ℝ) / 2)) ^ 4 = x 0 ^ 2 := by simpa [one_div] using hrpow4 (x 0)
      have h1 : (|x 1| ^ ((1 : ℝ) / 2)) ^ 4 = x 1 ^ 2 := by simpa [one_div] using hrpow4 (x 1)
      have hy0_eq : y' 0 = |x 0| ^ ((1 : ℝ) / 2) :=
        fourth_root_unique (hc2 ▸ sq_nonneg (y' 1)) (Real.rpow_nonneg (abs_nonneg _) _)
          (hc0.trans (hc1.symm.trans h0.symm))
      have hy3_eq : y' 3 = |x 1| ^ ((1 : ℝ) / 2) :=
        fourth_root_unique (hc5 ▸ sq_nonneg (y' 4)) (Real.rpow_nonneg (abs_nonneg _) _)
          (hc3.trans (hc4.symm.trans h1.symm))
      simp [ex2_6_f, ex2_6_P, hy0_eq, hy3_eq]
  · rw [mem_cnFeasibleSet_iff] at hz
    have hc0 := hz.2.2 0; have hc1 := hz.2.2 1; have hc2 := hz.2.2 2
    have hc3 := hz.2.2 3; have hc4 := hz.2.2 4; have hc5 := hz.2.2 5
    simp only [ex2_6_P, sub_eq_zero] at hc0 hc1 hc2 hc3 hc4 hc5
    have hrpow4 : ∀ a : ℝ, (|a| ^ ((1 : ℝ) / 2)) ^ 4 = a ^ 2 := fun a ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hz0 : z (Sum.inr 0) = |z (Sum.inl 0)| ^ ((1 : ℝ) / 2) :=
      fourth_root_unique (hc2 ▸ sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        (hc0.trans (hc1.symm.trans (hrpow4 (z (Sum.inl 0))).symm))
    have hz3 : z (Sum.inr 3) = |z (Sum.inl 1)| ^ ((1 : ℝ) / 2) :=
      fourth_root_unique (hc5 ▸ sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        (hc3.trans (hc4.symm.trans (hrpow4 (z (Sum.inl 1))).symm))
    simp [ex2_6_f, ex2_6_P, hz0, hz3]

/-! #### Example 2.7: `(x₁ + x₂ - 1)^2 + λ ‖(x₁, x₂)‖₀` -/

/-- The $\ell_0$-pseudonorm `‖x‖₀ = #{i | x_i ≠ 0}` on `EuclideanSpace ℝ ι`. -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℕ :=
  by classical exact ((Finset.univ : Finset ι).filter fun i ↦ x i ≠ 0).card

theorem l0Norm_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    (l0Norm x : ℝ) = ∑ i : ι, if x i ≠ 0 then (1 : ℝ) else 0 := by
  classical
  change (((Finset.univ : Finset ι).filter fun i ↦ x i ≠ 0).card : ℝ) = _
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Discontinuous sparse objective `f(x₁, x₂) = (x₁ + x₂ - 1)^2 + λ ‖(x₁, x₂)‖₀`
from Example 2.7. -/
noncomputable def ex2_7_f (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + x 1 - 1) ^ 2 + lam * (l0Norm x : ℝ)

theorem ex2_7_f_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2_7_f lam x = (x 0 + x 1 - 1) ^ 2 + lam * (l0Norm x : ℝ) := by
  rw [ex2_7_f]

/-- CN program from Example 2.7 representing `(x₁ + x₂ - 1)^2 + λ ‖(x₁, x₂)‖₀`. -/
def ex2_7_P (lam : ℝ) : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 4)) (Fin 6) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + lam * (z (Sum.inr 0) ^ 2 + z (Sum.inr 2) ^ 2)
  eqCon i z :=
    match i with
    | 0 => (z (Sum.inl 0) + z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1)
    | 1 => z (Sum.inl 0) ^ 2 + (z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1)
    | 2 => z (Sum.inr 0) ^ 2 - z (Sum.inr 0)
    | 3 => (z (Sum.inl 1) + z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3)
    | 4 => z (Sum.inl 1) ^ 2 + (z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3)
    | 5 => z (Sum.inr 2) ^ 2 - z (Sum.inr 2)
  ineqCon j := j.elim

private lemma l0Norm_fin2_cast (x : EuclideanSpace ℝ (Fin 2)) :
    (l0Norm x : ℝ) = (if x 0 ≠ 0 then (1 : ℝ) else 0) + (if x 1 ≠ 0 then (1 : ℝ) else 0) := by
  classical
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by ext i; fin_cases i <;> simp
  rw [l0Norm, huniv]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]; norm_num

/-- **Example 2.7(a)**: for `λ > 0`, `(x₁ + x₂ - 1)^2 + λ ‖(x₁, x₂)‖₀` is a weak uniform CN
function on `ℝ²` via `ex2_7_P lam`. -/
theorem isWeakUniformCNOn_ex2_7_f {lam : ℝ} (hlam : 0 < lam) :
    IsWeakUniformCNOn univ (ex2_7_f lam) := by
  classical
  have hobj_conv : ConvexOn ℝ univ (ex2_7_P lam).obj := by
    have h1 := convexOn_even_pow_affine
      (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 0) + z (Sum.inl 1))
      (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 1 (by decide : Even 2)
    have h2 := convexOn_even_pow_affine
      (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 0))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
    have h3 := convexOn_even_pow_affine
      (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 2))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
    simpa only [ex2_7_P, sub_zero] using
      convexOn_add h1 (convexOn_smul hlam.le (convexOn_add h2 h3))
  have hobj_diff : Differentiable ℝ (ex2_7_P lam).obj :=
    ((((differentiable_coord (Sum.inl 0)).add
      (differentiable_coord (Sum.inl 1))).sub_const 1).pow 2).add
      ((((differentiable_coord (Sum.inr 0)).pow 2).add
        ((differentiable_coord (Sum.inr 2)).pow 2)).const_mul lam)
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) (ex2_7_P lam).obj := by
    rw [jointSet_univ_univ]
    exact isWeakUniformConvexOn_of_convexOn_differentiable hobj_conv hobj_diff
  have hcon_conv : ∀ i : Fin 6, ConvexOn ℝ (jointSet univ univ) ((ex2_7_P lam).eqCon i) := by
    rw [jointSet_univ_univ]; intro i; fin_cases i
    · exact convexOn_sub_coord (convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 0) + z (Sum.inr 0))
        (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 1 (by decide))
        (Sum.inr 1)
    · have ha := convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 0))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
      have hb := convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 0))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 (by decide : Even 2)
      simpa only [ex2_7_P, sub_zero] using convexOn_sub_coord (convexOn_add ha hb) (Sum.inr 1)
    · exact convexOn_coord_pow_sub (Sum.inr 0) (Sum.inr 0) (by decide)
    · exact convexOn_sub_coord (convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 1) + z (Sum.inr 2))
        (fun _ _ ↦ by simp [add_add_add_comm]) (fun _ _ ↦ by simp [mul_add]) 1 (by decide))
        (Sum.inr 3)
    · have ha := convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 1))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 (by decide : Even 2)
      have hb := convexOn_even_pow_affine
        (L := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 2))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 (by decide : Even 2)
      simpa only [ex2_7_P, sub_zero] using convexOn_sub_coord (convexOn_add ha hb) (Sum.inr 3)
    · exact convexOn_coord_pow_sub (Sum.inr 2) (Sum.inr 2) (by decide)
  rw [isWeakUniformCNOn_def]
  refine ⟨4, 6, univ, ex2_7_P lam, ?_⟩
  rw [isWeakUniformCNFormOn_def]
  refine ⟨?_, hw_obj⟩
  rw [isCNFormOn_def]
  refine ⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn, hcon_conv, fun x _ ↦ ?_⟩
  let b₀ : ℝ := if x 0 ≠ 0 then 1 else 0
  let b₁ : ℝ := if x 1 ≠ 0 then 1 else 0
  let y : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![b₀, (x 0 + b₀ - 1) ^ 2, b₁, (x 1 + b₁ - 1) ^ 2]
  have hb₀_sq : b₀ ^ 2 = b₀ := by dsimp [b₀]; split_ifs <;> norm_num
  have hb₁_sq : b₁ ^ 2 = b₁ := by dsimp [b₁]; split_ifs <;> norm_num
  have hxeq0 : x 0 ^ 2 + (b₀ - 1) ^ 2 = (x 0 + b₀ - 1) ^ 2 := by
    dsimp [b₀]; split_ifs with h <;> simp_all
  have hxeq1 : x 1 ^ 2 + (b₁ - 1) ^ 2 = (x 1 + b₁ - 1) ^ 2 := by
    dsimp [b₁]; split_ifs with h <;> simp_all
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [mem_cnFeasibleSet_iff]
    refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [ex2_7_P, y, hb₀_sq, hb₁_sq, hxeq0, hxeq1]
  · simp [ex2_7_f, ex2_7_P, y, l0Norm_fin2_cast, b₀, b₁]
  · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
    have hc0 := hy'.2.2 0; have hc1 := hy'.2.2 1; have hc3 := hy'.2.2 3; have hc4 := hy'.2.2 4
    simp only [ex2_7_P, pairEmb_apply_inl, pairEmb_apply_inr, sub_eq_zero] at hc0 hc1 hc3 hc4
    have hge0 : b₀ ≤ y' 0 ^ 2 := by
      by_cases hx0 : x 0 = 0
      · simp [b₀, hx0, sq_nonneg]
      · have hprod : x 0 * (y' 0 - 1) = 0 := by linarith [hc0.trans hc1.symm]
        have hy0 : y' 0 = 1 := by
          rcases mul_eq_zero.mp hprod with h | h <;> [exact (hx0 h).elim; linarith]
        simp [b₀, hx0, hy0]
    have hge1 : b₁ ≤ y' 2 ^ 2 := by
      by_cases hx1 : x 1 = 0
      · simp [b₁, hx1, sq_nonneg]
      · have hprod : x 1 * (y' 2 - 1) = 0 := by linarith [hc3.trans hc4.symm]
        have hy2 : y' 2 = 1 := by
          rcases mul_eq_zero.mp hprod with h | h <;> [exact (hx1 h).elim; linarith]
        simp [b₁, hx1, hy2]
    simp only [ex2_7_f, ex2_7_P, pairEmb_apply_inl, pairEmb_apply_inr, l0Norm_fin2_cast]
    dsimp [b₀, b₁] at hge0 hge1
    nlinarith

/-- **Example 2.7(b)**: for `λ ≠ 0`, `ex2_7_P lam` is not an exact CN form of `ex2_7_f lam`
because `(0, 0, 1, 0, 0, 1) ∈ X(g)` gives objective value `1 + λ ≠ 1 = f(0, 0)`. -/
theorem not_isExactCNFormOn_ex2_7_P {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ IsExactCNFormOn (ex2_7_P lam) univ univ (ex2_7_f lam) := by
  rw [isExactCNFormOn_def]
  rintro ⟨_, hexact⟩
  let z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) := pairEmb 0 (WithLp.toLp 2 ![1, 0, 0, 1])
  have hz : z ∈ cnFeasibleSet (ex2_7_P lam) univ univ := by
    rw [mem_cnFeasibleSet_iff]
    refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [z, ex2_7_P]
  have heq := hexact z hz
  suffices lam = 0 from hlam this
  simpa [z, ex2_7_f, ex2_7_P, l0Norm_fin2_cast] using heq

end Examples

end Papers.arxiv_2202_07316
