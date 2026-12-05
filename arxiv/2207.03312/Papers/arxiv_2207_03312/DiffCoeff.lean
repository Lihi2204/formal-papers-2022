module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2207_03312.Defs

import PaperLib.Probability.FunctionalLimit.PathConvergence

/-!
# Diffusion Regularity, Geodesic Distance, and Martingale Diffusion SDEs

This module establishes the uniformly elliptic $C^2$ diffusion coefficient regularity predicates,
the induced one-dimensional Riemannian geodesic distance, and the filtered Itô martingale diffusion
SDE setup on `[0, 1]`:

1. **Uniformly elliptic $C^2$ regularity predicates and benchmarks**:
   - `Papers.«arxiv-2207.03312».IsBoundedC2Coeff` and
     `Papers.«arxiv-2207.03312».IsRegDiffCoeffPair`: $C^2$ coefficients taking values in
     $(\delta, \delta^{-1})$ with $\|\sigma'\|_\infty, \|\sigma''\|_\infty < L$, verified on
     positive (`isBoundedC2Coeff_const_one`, `isBoundedC2Coeff_two_add_sin`), negative, and
     strict-inequality sharpness (`not_isBoundedC2Coeff_arctan_sharp`) benchmarks.
2. **Intrinsic geodesic distance**:
   - `Papers.«arxiv-2207.03312».lampertiDist`: geodesic distance
     $d_\sigma(a, b) = |\int_a^b \sigma(u)^{-1}\,\mathrm{d}u|$, linked to
     `ProbabilityTheory.lampertiTransform` with metric properties and Euclidean equivalence bounds.
3. **Martingale diffusion SDEs and path-space laws**:
   - `Papers.«arxiv-2207.03312».SolvesMartingaleDiffSDE`,
     `Papers.«arxiv-2207.03312».aeUnitIntervalRestrict`, and
     `Papers.«arxiv-2207.03312».processUnitLaw`: strong Itô martingale diffusion solutions on
     $[0, 1]$ and their induced Borel laws on `C(unitInterval, ℝ)`.

## Main declarations

* `Papers.«arxiv-2207.03312».IsBoundedC2Coeff`, `Papers.«arxiv-2207.03312».IsRegDiffCoeffPair`,
  `Papers.«arxiv-2207.03312».isBoundedC2Coeff_of_bounds`,
  `Papers.«arxiv-2207.03312».isBoundedC2Coeff_const_one`,
  `Papers.«arxiv-2207.03312».isBoundedC2Coeff_two_add_sin`,
  `Papers.«arxiv-2207.03312».not_isBoundedC2Coeff_zero`,
  `Papers.«arxiv-2207.03312».not_isBoundedC2Coeff_id`,
  `Papers.«arxiv-2207.03312».not_isBoundedC2Coeff_arctan_sharp`.
* `Papers.«arxiv-2207.03312».lampertiDist`,
  `Papers.«arxiv-2207.03312».lampertiDist_eq_abs_lampertiTransform`,
  `Papers.«arxiv-2207.03312».lampertiDist_triangle`,
  `Papers.«arxiv-2207.03312».lampertiDist_bounds_of_isBoundedC2Coeff`.
* `Papers.«arxiv-2207.03312».SolvesMartingaleDiffSDE`,
  `Papers.«arxiv-2207.03312».brownianIntegrable_comp_of_isBoundedC2Coeff`,
  `Papers.«arxiv-2207.03312».aeUnitIntervalRestrict`,
  `Papers.«arxiv-2207.03312».processUnitLaw`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Martingale diffusion SDEs (ll. 88–102): `SolvesMartingaleDiffSDE`, `aeUnitIntervalRestrict`,
    `processUnitLaw`.
  * Assumption 1 (ll. 106–108): `IsBoundedC2Coeff`, `IsRegDiffCoeffPair`.
  * Geodesic distance (l. 171): `lampertiDist`.
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Uniformly elliptic $C^2$ diffusion coefficient regularity -/

section Regularity

/-- Uniformly elliptic $C^2$ diffusion regularity predicate: $\sigma \in C^2(\mathbb{R})$ satisfies
$0 < \delta \le 1$, $\sigma(u) \in (\delta, \delta^{-1})$ for all $u \in \mathbb{R}$, and
$\max\{\|\sigma'\|_\infty, \|\sigma''\|_\infty\} < L$. -/
def IsBoundedC2Coeff (δ L : ℝ) (σ : ℝ → ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ 2 σ ∧ (∀ u : ℝ, σ u ∈ Set.Ioo δ δ⁻¹) ∧
    BddAbove (Set.range fun u : ℝ ↦ |deriv σ u|) ∧
    sSup (Set.range fun u : ℝ ↦ |deriv σ u|) < L ∧
    BddAbove (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) ∧
    sSup (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) < L

/-- Pairwise uniformly elliptic $C^2$ diffusion regularity predicate: both $\sigma$ and $\eta$
satisfy `IsBoundedC2Coeff δ L`. -/
def IsRegDiffCoeffPair (δ L : ℝ) (σ η : ℝ → ℝ) : Prop :=
  IsBoundedC2Coeff δ L σ ∧ IsBoundedC2Coeff δ L η

/-- Definitional expansion of `IsBoundedC2Coeff`. -/
theorem isBoundedC2Coeff_def (δ L : ℝ) (σ : ℝ → ℝ) :
    IsBoundedC2Coeff δ L σ =
      (0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ 2 σ ∧ (∀ u : ℝ, σ u ∈ Set.Ioo δ δ⁻¹) ∧
        BddAbove (Set.range fun u : ℝ ↦ |deriv σ u|) ∧
        sSup (Set.range fun u : ℝ ↦ |deriv σ u|) < L ∧
        BddAbove (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) ∧
        sSup (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) < L) := by
  rfl

/-- Logical characterization of `IsBoundedC2Coeff`. -/
@[simp, grind =]
theorem isBoundedC2Coeff_iff {δ L : ℝ} {σ : ℝ → ℝ} :
    IsBoundedC2Coeff δ L σ ↔
      0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ 2 σ ∧ (∀ u : ℝ, σ u ∈ Set.Ioo δ δ⁻¹) ∧
        BddAbove (Set.range fun u : ℝ ↦ |deriv σ u|) ∧
        sSup (Set.range fun u : ℝ ↦ |deriv σ u|) < L ∧
        BddAbove (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) ∧
        sSup (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) < L := Iff.rfl

/-- Definitional expansion of `IsRegDiffCoeffPair`. -/
theorem isRegDiffCoeffPair_def (δ L : ℝ) (σ η : ℝ → ℝ) :
    IsRegDiffCoeffPair δ L σ η = (IsBoundedC2Coeff δ L σ ∧ IsBoundedC2Coeff δ L η) := by
  rfl

/-- Logical characterization of `IsRegDiffCoeffPair`. -/
@[simp, grind =]
theorem isRegDiffCoeffPair_iff {δ L : ℝ} {σ η : ℝ → ℝ} :
    IsRegDiffCoeffPair δ L σ η ↔ IsBoundedC2Coeff δ L σ ∧ IsBoundedC2Coeff δ L η := Iff.rfl

/-- Construct `IsBoundedC2Coeff` from explicit uniform derivative bounds `< L`. -/
theorem isBoundedC2Coeff_of_bounds {δ L : ℝ} {σ : ℝ → ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcd : ContDiff ℝ 2 σ) (hrange : ∀ u : ℝ, σ u ∈ Set.Ioo δ δ⁻¹)
    {M₁ M₂ : ℝ} (hM₁ : M₁ < L) (hd₁ : ∀ u : ℝ, |deriv σ u| ≤ M₁)
    (hM₂ : M₂ < L) (hd₂ : ∀ u : ℝ, |deriv (deriv σ) u| ≤ M₂) :
    IsBoundedC2Coeff δ L σ := by
  refine ⟨hδ0, hδ1, hcd, hrange, ?_, ?_, ?_, ?_⟩
  · exact ⟨M₁, Set.forall_mem_range.mpr hd₁⟩
  · exact (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hd₁)).trans_lt hM₁
  · exact ⟨M₂, Set.forall_mem_range.mpr hd₂⟩
  · exact (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hd₂)).trans_lt hM₂

namespace IsBoundedC2Coeff

variable {δ L : ℝ} {σ : ℝ → ℝ}

/-- Lower bound positivity `0 < δ` from `IsBoundedC2Coeff`. -/
theorem delta_pos (h : IsBoundedC2Coeff δ L σ) : 0 < δ := h.1

/-- Upper bound `δ ≤ 1` from `IsBoundedC2Coeff`. -/
theorem delta_le_one (h : IsBoundedC2Coeff δ L σ) : δ ≤ 1 := h.2.1

/-- Strict inequality `δ < 1` forced by `σ 0 ∈ (δ, δ⁻¹)`. -/
theorem delta_lt_one (h : IsBoundedC2Coeff δ L σ) : δ < 1 := by
  rcases h.2.1.eq_or_lt with rfl | hlt
  · have hmem := h.2.2.2.1 0
    simp at hmem
  · exact hlt

/-- `ContDiff ℝ 2 σ` regularity from `IsBoundedC2Coeff`. -/
theorem contDiff_two (h : IsBoundedC2Coeff δ L σ) : ContDiff ℝ 2 σ := h.2.2.1

/-- `ContDiff ℝ 1 σ` regularity from `IsBoundedC2Coeff`. -/
theorem contDiff_one (h : IsBoundedC2Coeff δ L σ) : ContDiff ℝ 1 σ :=
  h.contDiff_two.of_le one_le_two

/-- Continuity of `σ` from `IsBoundedC2Coeff`. -/
theorem continuous (h : IsBoundedC2Coeff δ L σ) : Continuous σ :=
  h.contDiff_two.continuous

/-- Continuity of `deriv σ` from `IsBoundedC2Coeff`. -/
theorem continuous_deriv (h : IsBoundedC2Coeff δ L σ) : Continuous (deriv σ) :=
  h.contDiff_two.continuous_deriv (by decide)

/-- Continuity of `deriv (deriv σ)` from `IsBoundedC2Coeff`. -/
theorem continuous_deriv_deriv (h : IsBoundedC2Coeff δ L σ) : Continuous (deriv (deriv σ)) :=
  (h.contDiff_two.deriv' (n := 1)).continuous_deriv (by decide)

/-- Range containment `σ u ∈ Set.Ioo δ δ⁻¹` from `IsBoundedC2Coeff`. -/
theorem mem_Ioo (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : σ u ∈ Set.Ioo δ δ⁻¹ := h.2.2.2.1 u

/-- Strict positivity `0 < σ u` from `IsBoundedC2Coeff`. -/
theorem pos (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : 0 < σ u :=
  h.delta_pos.trans (h.mem_Ioo u).1

/-- Nonvanishing `σ u ≠ 0` from `IsBoundedC2Coeff`. -/
theorem ne_zero (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : σ u ≠ 0 :=
  (h.pos u).ne'

/-- Pointwise lower bound `δ < σ u` from `IsBoundedC2Coeff`. -/
theorem delta_lt (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : δ < σ u := (h.mem_Ioo u).1

/-- Pointwise upper bound `σ u < δ⁻¹` from `IsBoundedC2Coeff`. -/
theorem lt_delta_inv (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : σ u < δ⁻¹ := (h.mem_Ioo u).2

/-- Boundedness of `|deriv σ|` from `IsBoundedC2Coeff`. -/
theorem bddAbove_abs_deriv (h : IsBoundedC2Coeff δ L σ) :
    BddAbove (Set.range fun u : ℝ ↦ |deriv σ u|) := h.2.2.2.2.1

/-- Uniform first-derivative bound `|deriv σ u| < L` from `IsBoundedC2Coeff`. -/
theorem abs_deriv_lt (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : |deriv σ u| < L :=
  (le_csSup h.bddAbove_abs_deriv (Set.mem_range_self u)).trans_lt h.2.2.2.2.2.1

/-- Boundedness of `|deriv (deriv σ)|` from `IsBoundedC2Coeff`. -/
theorem bddAbove_abs_deriv_deriv (h : IsBoundedC2Coeff δ L σ) :
    BddAbove (Set.range fun u : ℝ ↦ |deriv (deriv σ) u|) := h.2.2.2.2.2.2.1

/-- Uniform second-derivative bound `|deriv (deriv σ) u| < L` from `IsBoundedC2Coeff`. -/
theorem abs_deriv_deriv_lt (h : IsBoundedC2Coeff δ L σ) (u : ℝ) : |deriv (deriv σ) u| < L :=
  (le_csSup h.bddAbove_abs_deriv_deriv (Set.mem_range_self u)).trans_lt h.2.2.2.2.2.2.2

/-- Strict positivity `0 < L` forced by `IsBoundedC2Coeff`. -/
theorem L_pos (h : IsBoundedC2Coeff δ L σ) : 0 < L :=
  (abs_nonneg (deriv σ 0)).trans_lt (h.abs_deriv_lt 0)

end IsBoundedC2Coeff

/-- Benchmark positive witness: constant diffusion `1` satisfies `IsBoundedC2Coeff (1 / 2) 1`. -/
theorem isBoundedC2Coeff_const_one : IsBoundedC2Coeff (1 / 2) 1 (fun _ : ℝ ↦ 1) := by
  refine isBoundedC2Coeff_of_bounds (by norm_num) (by norm_num) contDiff_const
    (fun _ ↦ by constructor <;> norm_num) (M₁ := 0) (by norm_num) (fun _ ↦ by simp)
    (M₂ := 0) (by norm_num) (fun _ ↦ by simp)

/-- Benchmark non-constant positive witness: `u ↦ 2 + Real.sin u` satisfies
`IsBoundedC2Coeff (1 / 4) 2`. -/
theorem isBoundedC2Coeff_two_add_sin :
    IsBoundedC2Coeff (1 / 4) 2 (fun u : ℝ ↦ 2 + Real.sin u) := by
  have hd1 : deriv (fun u : ℝ ↦ 2 + Real.sin u) = Real.cos := by
    ext u
    exact ((Real.hasDerivAt_sin u).const_add 2).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ 2 + Real.sin u)) = fun u ↦ -Real.sin u := by
    rw [hd1]; ext u; exact (Real.hasDerivAt_cos u).deriv
  refine isBoundedC2Coeff_of_bounds (by norm_num) (by norm_num)
    (contDiff_const.add Real.contDiff_sin)
    (fun u ↦ by
      have hs := Real.sin_mem_Icc u
      constructor <;> linarith [hs.1, hs.2, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num])
    (M₁ := 1) (by norm_num) (fun u ↦ by rw [hd1]; exact Real.abs_cos_le_one u)
    (M₂ := 1) (by norm_num) (fun u ↦ by rw [hd2, abs_neg]; exact Real.abs_sin_le_one u)

/-- Benchmark negative witness: the zero function never satisfies `IsBoundedC2Coeff`. -/
theorem not_isBoundedC2Coeff_zero (δ L : ℝ) : ¬ IsBoundedC2Coeff δ L (fun _ : ℝ ↦ 0) :=
  fun h ↦ (h.pos 0).false

/-- Benchmark negative witness: the unbounded identity function never satisfies
`IsBoundedC2Coeff`. -/
theorem not_isBoundedC2Coeff_id (δ L : ℝ) : ¬ IsBoundedC2Coeff δ L id := fun h ↦ by
  have hlt := h.lt_delta_inv (δ⁻¹ + 1)
  dsimp only [id_eq] at hlt
  have hpos : 0 < δ⁻¹ := inv_pos.mpr h.delta_pos
  linarith

/-- Sharpness witness for `‖σ'‖_∞ < L`: `u ↦ 2 + Real.arctan u` has derivative `1` at `0`, so
it fails `IsBoundedC2Coeff (1 / 4) 1`. -/
theorem not_isBoundedC2Coeff_arctan_sharp :
    ¬ IsBoundedC2Coeff (1 / 4) 1 (fun u : ℝ ↦ 2 + Real.arctan u) := by
  intro h
  have hd : deriv (fun u : ℝ ↦ 2 + Real.arctan u) 0 = 1 := by
    rw [((Real.hasDerivAt_arctan 0).const_add 2).deriv]
    norm_num
  have hlt := h.abs_deriv_lt 0
  rw [hd, abs_one] at hlt
  exact lt_irrefl 1 hlt

end Regularity

/-! ### 2. Intrinsic Riemannian geodesic distance -/

section GeodesicDistance

/-- Geodesic distance $d_\sigma(a, b) = \left|\int_a^b \sigma(u)^{-1}\,\mathrm{d}u\right|$ induced
by $\sigma$ on $\mathbb{R}$. -/
noncomputable def lampertiDist (σ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  |∫ u in a..b, (σ u)⁻¹|

/-- Definitional expansion of `lampertiDist`. -/
theorem lampertiDist_def (σ : ℝ → ℝ) (a b : ℝ) :
    lampertiDist σ a b = |∫ u in a..b, (σ u)⁻¹| := by
  rfl

/-- Pointwise evaluation of `lampertiDist`. -/
@[grind =]
theorem lampertiDist_apply (σ : ℝ → ℝ) (a b : ℝ) :
    lampertiDist σ a b = |∫ u in a..b, (σ u)⁻¹| := by
  rfl

/-- Nonnegativity of `lampertiDist`. -/
theorem lampertiDist_nonneg (σ : ℝ → ℝ) (a b : ℝ) : 0 ≤ lampertiDist σ a b :=
  abs_nonneg _

/-- Zero self-distance for `lampertiDist`. -/
@[simp]
theorem lampertiDist_self (σ : ℝ → ℝ) (a : ℝ) : lampertiDist σ a a = 0 := by
  simp [lampertiDist_def]

/-- Symmetry of `lampertiDist`. -/
theorem lampertiDist_symm (σ : ℝ → ℝ) (a b : ℝ) : lampertiDist σ a b = lampertiDist σ b a := by
  rw [lampertiDist_def, lampertiDist_def, intervalIntegral.integral_symm, abs_neg]

/-- Link between `lampertiDist` and `ProbabilityTheory.lampertiTransform` for continuous positive
coefficients $\sigma$. -/
theorem lampertiDist_eq_abs_lampertiTransform {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_pos : ∀ u : ℝ, 0 < σ u) (x₀ a b : ℝ) :
    lampertiDist σ a b = |lampertiTransform σ x₀ b - lampertiTransform σ x₀ a| := by
  have hint : Continuous (fun u ↦ (σ u)⁻¹) := hσ.inv₀ fun u ↦ (hσ_pos u).ne'
  rw [lampertiDist_def, lampertiTransform_apply, lampertiTransform_apply,
    intervalIntegral.integral_interval_sub_left (hint.intervalIntegrable x₀ b)
      (hint.intervalIntegrable x₀ a)]

/-- Triangle inequality for `lampertiDist` under continuous positive `σ`. -/
theorem lampertiDist_triangle {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ_pos : ∀ u : ℝ, 0 < σ u)
    (a b c : ℝ) : lampertiDist σ a c ≤ lampertiDist σ a b + lampertiDist σ b c := by
  rw [lampertiDist_eq_abs_lampertiTransform hσ hσ_pos 0 a c,
    lampertiDist_eq_abs_lampertiTransform hσ hσ_pos 0 a b,
    lampertiDist_eq_abs_lampertiTransform hσ hσ_pos 0 b c]
  exact (abs_sub_le (lampertiTransform σ 0 c) (lampertiTransform σ 0 b)
    (lampertiTransform σ 0 a)).trans_eq (add_comm _ _)

/-- For constant volatility `σ ≡ 1`, `lampertiDist (fun _ ↦ 1) a b = |a - b|`. -/
@[simp]
theorem lampertiDist_const_one (a b : ℝ) : lampertiDist (fun _ ↦ 1) a b = |a - b| := by
  rw [lampertiDist_def]
  simp [abs_sub_comm]

/-- Equivalence of `lampertiDist σ` and Euclidean distance under `IsBoundedC2Coeff δ L σ`:
`δ * |a - b| ≤ lampertiDist σ a b ≤ δ⁻¹ * |a - b|`. -/
theorem lampertiDist_bounds_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (a b : ℝ) :
    δ * |a - b| ≤ lampertiDist σ a b ∧ lampertiDist σ a b ≤ δ⁻¹ * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have hle : b ≤ a := le_of_not_ge hab
    simpa only [lampertiDist_symm σ a b, abs_sub_comm a b] using this b a hle
  have hint : IntervalIntegrable (fun u ↦ (σ u)⁻¹) volume a b :=
    (hσ.continuous.inv₀ hσ.ne_zero).intervalIntegrable a b
  have hnonneg : 0 ≤ ∫ u in a..b, (σ u)⁻¹ :=
    intervalIntegral.integral_nonneg hab fun u _ ↦ (inv_pos.mpr (hσ.pos u)).le
  have hlo : ∫ u in a..b, δ ≤ ∫ u in a..b, (σ u)⁻¹ :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u _ ↦ by
      have h := (inv_lt_inv₀ (inv_pos.mpr hσ.delta_pos) (hσ.pos u)).mpr (hσ.lt_delta_inv u)
      rw [inv_inv] at h
      exact h.le
  have hhi : ∫ u in a..b, (σ u)⁻¹ ≤ ∫ u in a..b, δ⁻¹ :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u _ ↦
      le_of_lt ((inv_lt_inv₀ (hσ.pos u) hσ.delta_pos).mpr (hσ.delta_lt u))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) δ] at hlo
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) δ⁻¹] at hhi
  rw [lampertiDist_def, abs_of_nonneg hnonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact ⟨hlo, hhi⟩

end GeodesicDistance

/-! ### 3. Martingale diffusion SDEs and path-space laws on `[0, 1]` -/

section MartingaleDiffSDE

/-- Martingale diffusion SDE predicate on `[0, 1]`: $M$ is a strongly predictable, $S$-a.s.
continuous process driven by the continuous filtered Brownian motion $(B, \mathcal{F}, S)$ starting
at $x$ and solving $M_t = x + \int_0^t \sigma(M_s)\,\mathrm{d}B_s$ $S$-almost surely for every
$t \in [0, 1]$, with $\sigma(M) \in \mathrm{BrownianIntegrable}$. -/
def SolvesMartingaleDiffSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (S : Measure Ω)
    (hB : IsFilteredPreBrownianReal ℱ B S) (σ : ℝ → ℝ) (x : ℝ)
    (M : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂S, Continuous (fun t ↦ B t ω)) ∧
  IsStronglyPredictable ℱ M ∧
  (∀ᵐ ω ∂S, Continuous (fun t ↦ M t ω)) ∧
  BrownianIntegrable ℱ S (fun t ω ↦ σ (M t ω)) ∧
  (∀ᵐ ω ∂S, M 0 ω = x) ∧
  ∀ t : ℝ≥0, t ≤ 1 →
    ∀ᵐ ω ∂S, M t ω = x + hB.itoIntegral (fun s ω' ↦ σ (M s ω')) t ω

/-- Definitional expansion of `SolvesMartingaleDiffSDE`. -/
theorem solvesMartingaleDiffSDE_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (S : Measure Ω)
    (hB : IsFilteredPreBrownianReal ℱ B S) (σ : ℝ → ℝ) (x : ℝ)
    (M : ℝ≥0 → Ω → ℝ) :
    SolvesMartingaleDiffSDE ℱ B S hB σ x M =
      ((∀ᵐ ω ∂S, Continuous (fun t ↦ B t ω)) ∧
      IsStronglyPredictable ℱ M ∧
      (∀ᵐ ω ∂S, Continuous (fun t ↦ M t ω)) ∧
      BrownianIntegrable ℱ S (fun t ω ↦ σ (M t ω)) ∧
      (∀ᵐ ω ∂S, M 0 ω = x) ∧
      ∀ t : ℝ≥0, t ≤ 1 →
        ∀ᵐ ω ∂S, M t ω = x + hB.itoIntegral (fun s ω' ↦ σ (M s ω')) t ω) := by
  rfl

/-- Logical characterization of `SolvesMartingaleDiffSDE`. -/
@[simp, grind =]
theorem solvesMartingaleDiffSDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω}
    {hB : IsFilteredPreBrownianReal ℱ B S} {σ : ℝ → ℝ} {x : ℝ}
    {M : ℝ≥0 → Ω → ℝ} :
    SolvesMartingaleDiffSDE ℱ B S hB σ x M ↔
      (∀ᵐ ω ∂S, Continuous (fun t ↦ B t ω)) ∧
      IsStronglyPredictable ℱ M ∧
      (∀ᵐ ω ∂S, Continuous (fun t ↦ M t ω)) ∧
      BrownianIntegrable ℱ S (fun t ω ↦ σ (M t ω)) ∧
      (∀ᵐ ω ∂S, M 0 ω = x) ∧
      ∀ t : ℝ≥0, t ≤ 1 →
        ∀ᵐ ω ∂S, M t ω = x + hB.itoIntegral (fun s ω' ↦ σ (M s ω')) t ω := Iff.rfl

/-- Composition of a strongly predictable process `M` with an `IsBoundedC2Coeff` diffusion
coefficient `σ` belongs to `BrownianIntegrable ℱ S`. -/
theorem brownianIntegrable_comp_of_isBoundedC2Coeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S : Measure Ω} [IsFiniteMeasure S]
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsStronglyPredictable ℱ M) :
    BrownianIntegrable ℱ S (fun t ω ↦ σ (M t ω)) := by
  refine ⟨hσ.continuous.comp_stronglyMeasurable hM, fun T ↦ ?_⟩
  refine MemLp.of_bound
    ((hσ.continuous.comp_stronglyMeasurable hM).mono ℱ.predictable_le_prod).aestronglyMeasurable
    (δ⁻¹) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_of_pos (hσ.pos (M p.1 p.2))]
  exact (hσ.lt_delta_inv (M p.1 p.2)).le

namespace SolvesMartingaleDiffSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
  {σ : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ}

/-- Almost-sure sample-path continuity of the driving Brownian motion `B`. -/
theorem ae_continuous_B (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    ∀ᵐ ω ∂S, Continuous (fun t ↦ B t ω) := hM.1

/-- Strong predictability of the diffusion solution `M`. -/
theorem isStronglyPredictable (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    IsStronglyPredictable ℱ M := hM.2.1

/-- Strong adaptedness of the diffusion solution `M`. -/
theorem stronglyAdapted (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    StronglyAdapted ℱ M := hM.isStronglyPredictable.stronglyAdapted

/-- Adaptedness of the diffusion solution `M`. -/
theorem adapted (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    Adapted ℱ M := hM.stronglyAdapted.adapted

/-- Almost-sure path continuity of the diffusion solution `M`. -/
theorem ae_continuous (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    ∀ᵐ ω ∂S, Continuous (fun t ↦ M t ω) := hM.2.2.1

/-- Brownian integrability of the diffusion coefficient along `M`. -/
theorem brownianIntegrable (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    BrownianIntegrable ℱ S (fun t ω ↦ σ (M t ω)) := hM.2.2.2.1

/-- Almost-sure initial condition `M 0 ω = x`. -/
theorem ae_eval_zero (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    ∀ᵐ ω ∂S, M 0 ω = x := hM.2.2.2.2.1

/-- Fixed-time Itô integral identity for `t ≤ 1`. -/
theorem ae_eq_itoIntegral (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) {t : ℝ≥0} (ht : t ≤ 1) :
    ∀ᵐ ω ∂S, M t ω = x + hB.itoIntegral (fun s ω' ↦ σ (M s ω')) t ω :=
  hM.2.2.2.2.2 t ht

/-- Constructor from adaptedness, everywhere path continuity, and `IsBoundedC2Coeff`. -/
theorem of_adapted_continuous {δ L : ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (hcB : ∀ᵐ ω ∂S, Continuous (fun t ↦ B t ω))
    (hMad : Adapted ℱ M) (hMcont : ∀ ω, Continuous (fun t ↦ M t ω))
    (hM0 : ∀ᵐ ω ∂S, M 0 ω = x)
    (hMeq : ∀ t : ℝ≥0, t ≤ 1 →
      ∀ᵐ ω ∂S, M t ω = x + hB.itoIntegral (fun s ω' ↦ σ (M s ω')) t ω) :
    SolvesMartingaleDiffSDE ℱ B S hB σ x M := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hMsp : IsStronglyPredictable ℱ M :=
    (stronglyAdapted_iff_adapted.mpr hMad).isStronglyPredictable_of_continuous hMcont
  exact ⟨hcB, hMsp, .of_forall hMcont,
    brownianIntegrable_comp_of_isBoundedC2Coeff hσ hMsp, hM0, hMeq⟩

end SolvesMartingaleDiffSDE

/-- Canonical restriction of a real process `M : ℝ≥0 → Ω → ℝ` to a path in `C(unitInterval, ℝ)`
(matching `t ↦ M ⟨t.1, t.2.1⟩ ω` on continuous trajectories and defaulting to `0` otherwise). -/
noncomputable def aeUnitIntervalRestrict {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(unitInterval, ℝ) := by
  classical
  exact if h : Continuous (fun t : ℝ≥0 ↦ M t ω) then
    ⟨fun t : unitInterval ↦ M ⟨t.1, t.2.1⟩ ω,
      h.comp (continuous_subtype_val.subtype_mk fun t ↦ t.2.1)⟩
  else 0

/-- Definitional expansion of `aeUnitIntervalRestrict`. -/
theorem aeUnitIntervalRestrict_def {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    aeUnitIntervalRestrict M ω = by
      classical
      exact if h : Continuous (fun t : ℝ≥0 ↦ M t ω) then
        ⟨fun t : unitInterval ↦ M ⟨t.1, t.2.1⟩ ω,
          h.comp (continuous_subtype_val.subtype_mk fun t ↦ t.2.1)⟩
      else 0 := by
  rfl

/-- Pointwise evaluation of `aeUnitIntervalRestrict M ω` whenever `t ↦ M t ω` is continuous. -/
theorem aeUnitIntervalRestrict_apply_of_continuous {Ω : Type*} {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (fun t : ℝ≥0 ↦ M t ω)) (t : unitInterval) :
    aeUnitIntervalRestrict M ω t = M ⟨t.1, t.2.1⟩ ω := by
  classical
  rw [aeUnitIntervalRestrict_def, dite_eq_left hω]
  rfl

/-- Almost-everywhere pathwise agreement of `aeUnitIntervalRestrict M` with `M` on
`unitInterval`. -/
theorem aeUnitIntervalRestrict_ae_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂S, Continuous (fun t : ℝ≥0 ↦ M t ω)) :
    ∀ᵐ ω ∂S, ∀ t : unitInterval, aeUnitIntervalRestrict M ω t = M ⟨t.1, t.2.1⟩ ω :=
  hc.mono fun _ hω t ↦ aeUnitIntervalRestrict_apply_of_continuous hω t

/-- `S`-almost everywhere Borel measurability of
`aeUnitIntervalRestrict M : Ω → C(unitInterval, ℝ)` for an a.s. continuous process `M` with
a.e. measurable marginals. -/
theorem aemeasurable_aeUnitIntervalRestrict {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂S, Continuous (fun t : ℝ≥0 ↦ M t ω))
    (hm : ∀ t : ℝ≥0, AEMeasurable (M t) S) :
    AEMeasurable (aeUnitIntervalRestrict M) S := by
  classical
  have hmeas_eval : ∀ t : unitInterval, AEMeasurable (fun ω ↦ aeUnitIntervalRestrict M ω t) S :=
    fun t ↦ (hm ⟨t.1, t.2.1⟩).congr
      (hc.mono fun _ hω ↦ (aeUnitIntervalRestrict_apply_of_continuous hω t).symm)
  exact (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas_eval t

/-- Canonical law of a process `M : ℝ≥0 → Ω → ℝ` on `(C(unitInterval, ℝ), ℱ)`. -/
noncomputable def processUnitLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) : Measure C(unitInterval, ℝ) :=
  S.map (aeUnitIntervalRestrict M)

/-- Definitional expansion of `processUnitLaw`. -/
theorem processUnitLaw_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) : processUnitLaw S M = S.map (aeUnitIntervalRestrict M) := by
  rfl

/-- `processUnitLaw S M` is a probability measure whenever `S` is a probability measure. -/
instance instIsProbabilityMeasureProcessUnitLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (S : Measure Ω) [IsProbabilityMeasure S] (M : ℝ≥0 → Ω → ℝ) :
    IsProbabilityMeasure (processUnitLaw S M) := by
  rw [processUnitLaw_def]
  infer_instance

/-- Pushforward of `processUnitLaw S M` along `coordProc t` equals `S.map (M ⟨t.1, t.2.1⟩)`. -/
theorem processUnitLaw_map_coordProc {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Measure Ω)
    {M : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂S, Continuous (fun t : ℝ≥0 ↦ M t ω))
    (hm : ∀ t : ℝ≥0, AEMeasurable (M t) S) (t : unitInterval) :
    (processUnitLaw S M).map (coordProc t) = S.map (M ⟨t.1, t.2.1⟩) := by
  rw [processUnitLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_coordProc t).aemeasurable (aemeasurable_aeUnitIntervalRestrict hc hm)]
  exact Measure.map_congr (hc.mono fun _ hω ↦ aeUnitIntervalRestrict_apply_of_continuous hω t)

/-- Pushforward of `processUnitLaw S M` along `gridEval n` equals the finite-dimensional law of
`M` at the grid times. -/
theorem processUnitLaw_map_gridEval {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Measure Ω)
    {M : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂S, Continuous (fun t : ℝ≥0 ↦ M t ω))
    (hm : ∀ t : ℝ≥0, AEMeasurable (M t) S) (n : ℕ) :
    (processUnitLaw S M).map (gridEval n) =
      S.map (fun ω (k : Fin (n + 1)) ↦ M ⟨(gridTime n k).1, (gridTime n k).2.1⟩ ω) := by
  rw [processUnitLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_gridEval n).aemeasurable (aemeasurable_aeUnitIntervalRestrict hc hm)]
  exact Measure.map_congr (hc.mono fun _ hω ↦ funext fun k ↦
    aeUnitIntervalRestrict_apply_of_continuous hω (gridTime n k))

/-- Integration change-of-variables under `processUnitLaw S M`. -/
theorem integral_processUnitLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Measure Ω)
    {M : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂S, Continuous (fun t : ℝ≥0 ↦ M t ω))
    (hm : ∀ t : ℝ≥0, AEMeasurable (M t) S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C(unitInterval, ℝ) → E} (hf : AEStronglyMeasurable f (processUnitLaw S M)) :
    ∫ γ, f γ ∂(processUnitLaw S M) = ∫ ω, f (aeUnitIntervalRestrict M ω) ∂S :=
  integral_map (aemeasurable_aeUnitIntervalRestrict hc hm) hf

/-- `processUnitLaw S M` of any `SolvesMartingaleDiffSDE` solution is a probability measure. -/
theorem SolvesMartingaleDiffSDE.isProbabilityMeasure_processUnitLaw {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω}
    {hB : IsFilteredPreBrownianReal ℱ B S} {σ : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    IsProbabilityMeasure (processUnitLaw S M) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hae : AEMeasurable (aeUnitIntervalRestrict M) S :=
    aemeasurable_aeUnitIntervalRestrict hM.ae_continuous fun t ↦
      ((hM.adapted t).mono (ℱ.le t) le_rfl).aemeasurable
  exact ⟨by rw [processUnitLaw_def, Measure.map_apply_of_aemeasurable hae .univ,
    Set.preimage_univ, measure_univ]⟩

end MartingaleDiffSDE

end

end Papers.arxiv_2207_03312

end
