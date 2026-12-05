module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v1),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00211.SphereQuadratic
public import Mathlib.Topology.MetricSpace.Sequences

import Mathlib.Analysis.MeanInequalities

/-!
# Local Linear Convergence Rate of Projected Gradient Descent on the Sphere

This module formalizes Projected Gradient Descent (PGD) on the unit sphere $\mathcal{S}^{m-1}$,
its tangent-space linearization around a stationary point, and the forward local linear and
locally uniform convergence guarantees for minimizing a symmetric quadratic form
$\frac{1}{2}\mathbf{x}^\top\mathbf{B}\mathbf{x} - \mathbf{b}^\top\mathbf{x}$ over
$\mathcal{S}^{m-1}$ (Vu et al., 2019, Theorem 1, recalled in Appendix C of `arXiv:2202.00211v1`).
Necessary spectral conditions, the homogeneous equivalence, and explicit counterexamples live in
`Papers.arxiv_2202_00211.PGDConvergence`.

## Main declarations

- `Papers.arxiv_2202_00211.pgdStep`, `Papers.arxiv_2202_00211.pgdIter`,
  `Papers.arxiv_2202_00211.norm_pgdIter_eq_one`: spherical PGD step and trajectory iterates.
- `Papers.arxiv_2202_00211.pgdContractionRate`,
  `Papers.arxiv_2202_00211.pgdContractionRate_lt_one_iff`: asymptotic contraction factor
  $\rho_\beta = \max_{1 \le i \le m-1} \frac{|1 - \beta\lambda_i|}{1 - \beta\nu}$.
- `Papers.arxiv_2202_00211.pgdTangentLinearMap`,
  `Papers.arxiv_2202_00211.pgdStep_sub_norm_le`,
  `Papers.arxiv_2202_00211.pgdStep_sub_linear_norm_le`: local Lipschitz bound and quadratic
  remainder estimate for spherical PGD around a stationary point.
- `Papers.arxiv_2202_00211.vuThm1_linearRate`: asymptotic local linear convergence
  $\|\mathbf{x}^{(t)} - \mathbf{x}_*\| \le M \|\mathbf{x}^{(0)} - \mathbf{x}_*\| (\rho_\beta +
  \eta(t))^t$ with $\eta(t) \ge 0$ and $\eta(t) \to 0$.
- `Papers.arxiv_2202_00211.LocallyUniformPGD`,
  `Papers.arxiv_2202_00211.vuThm1_locallyUniform`,
  `Papers.arxiv_2202_00211.vuThm1_exists_stepSize`: locally uniform PGD convergence and
  existence of a locally convergent step size.

## Source correspondence

Corresponds to `icml_arxiv.tex` (Appendix C, ,
lines 924–936).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00211

section PGDAndVuTheorem1

variable {m : ℕ}

/-- One step of Projected Gradient Descent (PGD) with step size $\beta$ for minimizing
$\frac{1}{2}\mathbf{x}^\top\mathbf{B}\mathbf{x} - \mathbf{b}^\top\mathbf{x}$ over
$\mathcal{S}^{m-1}$: $\mathbf{x} \mapsto
\mathcal{P}_{\mathcal{S}^{m-1}}(\mathbf{x} - \beta(\mathbf{B}\mathbf{x} - \mathbf{b}))$.
-/
noncomputable def pgdStep (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  sphereProj hm (x - β • (matrixOp B x - b))

/-- Definitional unfolding of `pgdStep`. -/
theorem pgdStep_def (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    pgdStep hm B b β x = sphereProj hm (x - β • (matrixOp B x - b)) := rfl

/-- $t$-step PGD trajectory starting from $\mathbf{x}^{(0)}$. -/
noncomputable def pgdIter (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => x₀
  | t + 1 => pgdStep hm B b β (pgdIter hm B b β x₀ t)

@[simp, grind =]
theorem pgdIter_zero (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin m)) (β : ℝ) :
    pgdIter hm B b β x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem pgdIter_succ (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin m)) (β : ℝ) (t : ℕ) :
    pgdIter hm B b β x₀ (t + 1) = pgdStep hm B b β (pgdIter hm B b β x₀ t) := rfl

/-- Every iterate `pgdIter ... t` for `t ≥ 1` has unit norm (and for `t = 0` when `‖x₀‖ = 1`). -/
theorem norm_pgdIter_eq_one (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : ‖x₀‖ = 1)
    (t : ℕ) : ‖pgdIter hm B b β x₀ t‖ = 1 := by
  cases t with
  | zero => exact hx₀
  | succ k => exact norm_sphereProj hm _

/-- Asymptotic contraction rate $\rho_\beta = \max_{1 \le i \le m-1} \frac{|1 - \beta\lambda_i|}
{1 - \beta\nu}$ for PGD around a stationary point $\mathbf{x}_*$, guarded by `0` when $m \le 1$. -/
noncomputable def pgdContractionRate {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (β ν : ℝ) : ℝ :=
  if h : 2 ≤ m then
    Finset.sup' Finset.univ
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
      (fun i : Fin (m - 1) ↦ |1 - β * tangentEigenvalues hB hxStar i| / (1 - β * ν))
  else 0

/-- Definitional unfolding of `pgdContractionRate`. -/
theorem pgdContractionRate_def {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (β ν : ℝ) :
    pgdContractionRate hB hxStar β ν =
      if h : 2 ≤ m then
        Finset.sup' Finset.univ
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin (m - 1) ↦ |1 - β * tangentEigenvalues hB hxStar i| / (1 - β * ν))
      else 0 := rfl

/-- `pgdContractionRate` is nonnegative whenever `β * ν < 1`. -/
theorem pgdContractionRate_nonneg {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) {β ν : ℝ} (hβν : β * ν < 1) :
    0 ≤ pgdContractionRate hB hxStar β ν := by
  rw [pgdContractionRate_def]
  split_ifs with hm
  · let i₀ : Fin (m - 1) := ⟨0, by omega⟩
    have h0 : 0 ≤ |1 - β * tangentEigenvalues hB hxStar i₀| / (1 - β * ν) :=
      div_nonneg (abs_nonneg _) (sub_pos.mpr hβν).le
    exact le_trans h0
      (Finset.le_sup' (fun i ↦ |1 - β * tangentEigenvalues hB hxStar i| / (1 - β * ν))
        (Finset.mem_univ i₀))
  · exact le_rfl

/-- Characterization of $\rho_\beta < 1$ when $\beta > 0$ and $\nu < \lambda_{m-1}$:
$\rho_\beta < 1 \iff \beta(\lambda_1 + \nu) < 2$. -/
theorem pgdContractionRate_lt_one_iff {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (hm : 2 ≤ m) {β ν : ℝ}
    (hβ : 0 < β) (hβν : β * ν < 1)
    (hgap : ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩) :
    pgdContractionRate hB hxStar β ν < 1 ↔
      β * (tangentEigenvalues hB hxStar ⟨0, by omega⟩ + ν) < 2 := by
  let lam := tangentEigenvalues hB hxStar
  have hlam_le : ∀ i : Fin (m - 1), lam ⟨m - 2, by omega⟩ ≤ lam i ∧ lam i ≤ lam ⟨0, by omega⟩ :=
    fun i ↦
      ⟨tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)),
        tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (by dsimp; omega))⟩
  have hden_pos : 0 < 1 - β * ν := sub_pos.mpr hβν
  rw [pgdContractionRate_def, dite_eq_left hm]
  constructor
  · intro hlt
    have hi₀ := lt_of_le_of_lt
      (Finset.le_sup' (fun i : Fin (m - 1) ↦ |1 - β * lam i| / (1 - β * ν))
        (Finset.mem_univ ⟨0, by omega⟩)) hlt
    have habs : |1 - β * lam ⟨0, by omega⟩| < 1 - β * ν := (div_lt_one hden_pos).mp hi₀
    linarith [(abs_lt.mp habs).1]
  · intro hsum
    rw [Finset.sup'_lt_iff]
    intro i _
    rw [div_lt_one hden_pos, abs_lt]
    have h1 : β * (lam i + ν) < 2 := by
      have hle_i : lam i ≤ lam ⟨0, by omega⟩ := (hlam_le i).2
      have hmul : β * lam i ≤ β * lam ⟨0, by omega⟩ := mul_le_mul_of_nonneg_left hle_i hβ.le
      linarith
    have h2 : ν < lam i := lt_of_lt_of_le hgap (hlam_le i).1
    have h3 : β * ν < β * lam i := mul_lt_mul_of_pos_left h2 hβ
    constructor <;> linarith

/-- Continuity of `sphereProj` at every nonzero vector. -/
theorem continuousAt_sphereProj (hm : 0 < m) {u₀ : EuclideanSpace ℝ (Fin m)}
    (hu₀ : u₀ ≠ 0) : ContinuousAt (sphereProj hm) u₀ := by
  have hmem : Metric.ball u₀ (‖u₀‖ / 2) ∈ 𝓝 u₀ :=
    Metric.ball_mem_nhds u₀ (half_pos (norm_pos_iff.mpr hu₀))
  have heq : sphereProj hm =ᶠ[𝓝 u₀] fun x ↦ (‖x‖)⁻¹ • x := by
    filter_upwards [hmem] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_ne : x ≠ 0 := by
      intro h0
      subst h0
      simp only [zero_sub, norm_neg] at hx
      linarith [norm_pos_iff.mpr hu₀]
    exact sphereProj_of_ne_zero hm hx_ne
  exact (continuousAt_congr heq).mpr
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hu₀)).smul continuousAt_id)

/-- Exact quadratic remainder bound for normalizing `u₀ + h` around a nonzero vector `u₀`. -/
private lemma norm_normalize_sub_linear_le {u₀ h : EuclideanSpace ℝ (Fin m)}
    (hu₀ : 0 < ‖u₀‖) (hh : ‖h‖ ≤ ‖u₀‖ / 2) :
    ‖(‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
        (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀)‖ ≤
      (8 / ‖u₀‖ ^ 2) * ‖h‖ ^ 2 := by
  let r₀ : ℝ := ‖u₀‖
  let r : ℝ := ‖u₀ + h‖
  have hr₀_pos : 0 < r₀ := hu₀
  have hr_ge : r₀ / 2 ≤ r := by
    have htri : r₀ ≤ r + ‖h‖ := by
      have : u₀ = (u₀ + h) - h := (add_sub_cancel_right u₀ h).symm
      calc r₀ = ‖(u₀ + h) - h‖ := by rw [← this]
        _ ≤ r + ‖h‖ := norm_sub_le _ _
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_diff : |r - r₀| ≤ ‖h‖ := by
    simpa [r, r₀, add_sub_cancel_left] using abs_norm_sub_norm_le (u₀ + h) u₀
  have hscalar : |r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3| ≤ (6 / r₀ ^ 3) * ‖h‖ ^ 2 := by
    have hid : r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3 =
        ⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀)) / (r₀ ^ 3 * r * (r + r₀)) -
          ‖h‖ ^ 2 / (r * r₀ * (r + r₀)) := by
      have hr2 : r ^ 2 - r₀ ^ 2 = 2 * ⟪u₀, h⟫_ℝ + ‖h‖ ^ 2 := by
        dsimp [r, r₀]
        rw [norm_add_sq_real]
        ring
      have hne_r : r ≠ 0 := hr_pos.ne'
      have hne_r₀ : r₀ ≠ 0 := hr₀_pos.ne'
      have hne_sum : r + r₀ ≠ 0 := by linarith
      field_simp [hne_r, hne_r₀, hne_sum]
      nlinarith
    rw [hid]
    have hcs : |⟪u₀, h⟫_ℝ| ≤ r₀ * ‖h‖ := abs_real_inner_le_norm u₀ h
    have hden1 : (3 / 4 : ℝ) * r₀ ^ 5 ≤ r₀ ^ 3 * r * (r + r₀) := by
      have h1 : (3 / 4 : ℝ) * r₀ ^ 2 ≤ r * (r + r₀) := by nlinarith
      have h2 : 0 ≤ r₀ ^ 3 := pow_nonneg hr₀_pos.le 3
      nlinarith
    have hden2 : (3 / 4 : ℝ) * r₀ ^ 3 ≤ r * r₀ * (r + r₀) := by
      have h1 : (3 / 4 : ℝ) * r₀ ^ 2 ≤ r * (r + r₀) := by nlinarith
      nlinarith
    have hnum1 :
        |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀))| ≤ (7 / 2 : ℝ) * r₀ ^ 2 * ‖h‖ ^ 2 := by
      have hr_le : r + 2 * r₀ ≤ (7 / 2 : ℝ) * r₀ := by
        have : r ≤ r₀ + ‖h‖ := norm_add_le u₀ h
        linarith
      calc |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀))|
          = |⟪u₀, h⟫_ℝ| * |r - r₀| * |r + 2 * r₀| := by
            rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ (r₀ * ‖h‖) * ‖h‖ * ((7 / 2 : ℝ) * r₀) := by
            rw [abs_of_pos (a := r + 2 * r₀) (by linarith)]
            gcongr
        _ = (7 / 2 : ℝ) * r₀ ^ 2 * ‖h‖ ^ 2 := by ring
    have ht1 : |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀)) / (r₀ ^ 3 * r * (r + r₀))| ≤
        (14 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 := by
      rw [abs_div, abs_of_pos (a := r₀ ^ 3 * r * (r + r₀)) (by positivity)]
      calc |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀))| / (r₀ ^ 3 * r * (r + r₀))
          ≤ ((7 / 2 : ℝ) * r₀ ^ 2 * ‖h‖ ^ 2) / ((3 / 4 : ℝ) * r₀ ^ 5) :=
            div_le_div₀ (by positivity) hnum1 (by positivity) hden1
        _ = (14 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 := by
            have hne : r₀ ≠ 0 := hr₀_pos.ne'
            field_simp [hne]; ring
    have ht2 : |‖h‖ ^ 2 / (r * r₀ * (r + r₀))| ≤ (4 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (a := r * r₀ * (r + r₀)) (by positivity)]
      calc ‖h‖ ^ 2 / (r * r₀ * (r + r₀))
          ≤ ‖h‖ ^ 2 / ((3 / 4 : ℝ) * r₀ ^ 3) :=
            div_le_div₀ (sq_nonneg _) le_rfl (by positivity) hden2
        _ = (4 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 := by
            have hne : r₀ ≠ 0 := hr₀_pos.ne'
            field_simp [hne]
    calc |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀)) / (r₀ ^ 3 * r * (r + r₀)) -
            ‖h‖ ^ 2 / (r * r₀ * (r + r₀))|
        ≤ |⟪u₀, h⟫_ℝ * ((r - r₀) * (r + 2 * r₀)) / (r₀ ^ 3 * r * (r + r₀))| +
            |‖h‖ ^ 2 / (r * r₀ * (r + r₀))| := abs_sub _ _
      _ ≤ (14 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 + (4 / 3 : ℝ) / r₀ ^ 3 * ‖h‖ ^ 2 :=
          add_le_add ht1 ht2
      _ = (6 / r₀ ^ 3) * ‖h‖ ^ 2 := by ring
  have hvec : r⁻¹ • (u₀ + h) - r₀⁻¹ • u₀ - r₀⁻¹ • (h - (⟪u₀, h⟫_ℝ / r₀ ^ 2) • u₀) =
      (r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3) • u₀ + (r⁻¹ - r₀⁻¹) • h := by
    have hne_r₀ : r₀ ≠ 0 := hr₀_pos.ne'
    rw [smul_add, smul_sub, smul_smul, sub_smul, add_smul, sub_smul]
    have hcoeff : r₀⁻¹ * (⟪u₀, h⟫_ℝ / r₀ ^ 2) = ⟪u₀, h⟫_ℝ / r₀ ^ 3 := by
      field_simp [hne_r₀]
    rw [hcoeff]
    abel
  have hdiff_inv : |r⁻¹ - r₀⁻¹| ≤ (2 / r₀ ^ 2) * ‖h‖ := by
    have hid2 : r⁻¹ - r₀⁻¹ = (r₀ - r) / (r * r₀) := by
      have hne_r : r ≠ 0 := hr_pos.ne'
      have hne_r₀ : r₀ ≠ 0 := hr₀_pos.ne'
      field_simp [hne_r, hne_r₀]
    rw [hid2, abs_div, abs_sub_comm, abs_of_pos (mul_pos hr_pos hr₀_pos)]
    have hden : (1 / 2 : ℝ) * r₀ ^ 2 ≤ r * r₀ := by nlinarith
    calc |r - r₀| / (r * r₀)
        ≤ ‖h‖ / ((1 / 2 : ℝ) * r₀ ^ 2) :=
          div_le_div₀ (norm_nonneg _) hr_diff (mul_pos (by norm_num) (sq_pos_of_pos hr₀_pos)) hden
      _ = (2 / r₀ ^ 2) * ‖h‖ := by
          have hne : r₀ ≠ 0 := hr₀_pos.ne'
          field_simp [hne]
  change ‖r⁻¹ • (u₀ + h) - r₀⁻¹ • u₀ - r₀⁻¹ • (h - (⟪u₀, h⟫_ℝ / r₀ ^ 2) • u₀)‖ ≤
    (8 / r₀ ^ 2) * ‖h‖ ^ 2
  rw [hvec]
  have ht_u₀ : ‖(r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3) • u₀‖ ≤ (6 / r₀ ^ 2) * ‖h‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3| * r₀
        ≤ ((6 / r₀ ^ 3) * ‖h‖ ^ 2) * r₀ :=
          mul_le_mul_of_nonneg_right hscalar hr₀_pos.le
      _ = (6 / r₀ ^ 2) * ‖h‖ ^ 2 := by
          have hne : r₀ ≠ 0 := hr₀_pos.ne'
          field_simp [hne]
  have ht_h : ‖(r⁻¹ - r₀⁻¹) • h‖ ≤ (2 / r₀ ^ 2) * ‖h‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |r⁻¹ - r₀⁻¹| * ‖h‖
        ≤ ((2 / r₀ ^ 2) * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hdiff_inv (norm_nonneg _)
      _ = (2 / r₀ ^ 2) * ‖h‖ ^ 2 := by ring
  calc ‖(r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3) • u₀ + (r⁻¹ - r₀⁻¹) • h‖
      ≤ ‖(r⁻¹ - r₀⁻¹ + ⟪u₀, h⟫_ℝ / r₀ ^ 3) • u₀‖ + ‖(r⁻¹ - r₀⁻¹) • h‖ := norm_add_le _ _
    _ ≤ (6 / r₀ ^ 2) * ‖h‖ ^ 2 + (2 / r₀ ^ 2) * ‖h‖ ^ 2 := add_le_add ht_u₀ ht_h
    _ = (8 / r₀ ^ 2) * ‖h‖ ^ 2 := by ring

/-- Helper decomposition `x - β • (B x - b) = (1 - β ν) x_* + h` around a stationary point. -/
private lemma pgdStep_decomp {B : Matrix (Fin m) (Fin m) ℝ}
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ}
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hβν : β * ν < 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ ≤ (1 - β * ν) / 2) :
    let u₀ : EuclideanSpace ℝ (Fin m) := (1 - β * ν) • xStar
    let h : EuclideanSpace ℝ (Fin m) := (x - xStar) - β • matrixOp B (x - xStar)
    ‖xStar‖ = 1 ∧ ‖u₀‖ = 1 - β * ν ∧ 0 < ‖u₀‖ ∧
      ‖h‖ ≤ (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ ∧ ‖h‖ ≤ ‖u₀‖ / 2 ∧
      x - β • (matrixOp B x - b) = u₀ + h ∧ u₀ + h ≠ 0 ∧ xStar = (‖u₀‖)⁻¹ • u₀ := by
  intro u₀ h
  have hx1 : ‖xStar‖ = 1 := by nlinarith [norm_nonneg xStar]
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  have hu₀_norm : ‖u₀‖ = 1 - β * ν := by
    rw [norm_smul, Real.norm_of_nonneg h1βν.le, hx1, mul_one]
  have hu₀_pos : 0 < ‖u₀‖ := by linarith
  have hh_le : ‖h‖ ≤ (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ := by
    calc ‖(x - xStar) - β • matrixOp B (x - xStar)‖
        ≤ ‖x - xStar‖ + ‖β • matrixOp B (x - xStar)‖ := norm_sub_le _ _
      _ = ‖x - xStar‖ + |β| * ‖matrixOp B (x - xStar)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - xStar‖ + |β| * (‖matrixOp B‖ * ‖x - xStar‖) := by
          gcongr; exact (matrixOp B).le_opNorm _
      _ = (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ := by ring
  have hh_half : ‖h‖ ≤ ‖u₀‖ / 2 := by linarith
  have hstep_eq : x - β • (matrixOp B x - b) = u₀ + h := by
    have hBx : matrixOp B x - b = ν • xStar + matrixOp B (x - xStar) := by
      have : matrixOp B x - b = (matrixOp B xStar - b) + (matrixOp B x - matrixOp B xStar) := by
        abel
      rw [this, hstat, ← map_sub]
    dsimp [u₀, h]; rw [hBx, smul_add, sub_smul, one_smul, mul_smul]; abel
  have huh_ne : u₀ + h ≠ 0 := by
    intro h0
    have hle : ‖u₀‖ ≤ ‖u₀ + h‖ + ‖h‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (u₀ + h) h
    rw [h0, norm_zero, zero_add] at hle; linarith
  have hxStar_eq : xStar = (‖u₀‖)⁻¹ • u₀ := by
    rw [hu₀_norm]; dsimp [u₀]; rw [smul_smul, inv_mul_cancel₀ h1βν.ne', one_smul]
  exact ⟨hx1, hu₀_norm, hu₀_pos, hh_le, hh_half, hstep_eq, huh_ne, hxStar_eq⟩

/-- One-step Lipschitz bound for `pgdStep` around a stationary point `xStar` when `β * ν < 1`. -/
theorem pgdStep_sub_norm_le (hm : 0 < m) {B : Matrix (Fin m) (Fin m) ℝ}
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ}
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hβν : β * ν < 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ ≤ (1 - β * ν) / 2) :
    ‖pgdStep hm B b β x - xStar‖ ≤
      (2 * (1 + |β| * ‖matrixOp B‖) / (1 - β * ν)) * ‖x - xStar‖ := by
  let u₀ : EuclideanSpace ℝ (Fin m) := (1 - β * ν) • xStar
  let d : EuclideanSpace ℝ (Fin m) := x - xStar
  let h : EuclideanSpace ℝ (Fin m) := d - β • matrixOp B d
  obtain ⟨_, hu₀_norm, hu₀_pos, hh_le, _, hstep_eq, huh_ne, hxStar_eq⟩ :=
    pgdStep_decomp hxStar hstat hβν hx
  set r := ‖u₀ + h‖
  set r₀ := ‖u₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr huh_ne
  have hgoal_eq : pgdStep hm B b β x - xStar = r⁻¹ • (u₀ + h) - r₀⁻¹ • u₀ := by
    rw [pgdStep_def, hstep_eq, sphereProj_of_ne_zero hm huh_ne, ← hxStar_eq]
  have hid : r⁻¹ • (u₀ + h) - r₀⁻¹ • u₀ = r₀⁻¹ • h + ((r₀ - r) / (r * r₀)) • (u₀ + h) := by
    have hne_r : r ≠ 0 := hr_pos.ne'
    have hne_r₀ : r₀ ≠ 0 := hu₀_pos.ne'
    have hsc : r⁻¹ - r₀⁻¹ = (r₀ - r) / (r * r₀) := by field_simp [hne_r, hne_r₀]
    rw [smul_add, ← hsc, sub_smul, smul_add, smul_add]
    abel
  rw [hgoal_eq, hid]
  have hdiff_norm : |r₀ - r| ≤ ‖h‖ := by
    simpa [r, r₀, add_sub_cancel_left] using abs_norm_sub_norm_le u₀ (u₀ + h)
  calc ‖r₀⁻¹ • h + ((r₀ - r) / (r * r₀)) • (u₀ + h)‖
      ≤ ‖r₀⁻¹ • h‖ + ‖((r₀ - r) / (r * r₀)) • (u₀ + h)‖ := norm_add_le _ _
    _ = r₀⁻¹ * ‖h‖ + (|r₀ - r| / (r * r₀)) * r := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le),
          Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hr_pos hu₀_pos)]
    _ = r₀⁻¹ * ‖h‖ + r₀⁻¹ * |r₀ - r| := by have hne_r : r ≠ 0 := hr_pos.ne'; field_simp [hne_r]
    _ ≤ r₀⁻¹ * ‖h‖ + r₀⁻¹ * ‖h‖ := by gcongr
    _ = (2 / (1 - β * ν)) * ‖h‖ := by rw [show r₀ = 1 - β * ν from hu₀_norm]; ring
    _ ≤ (2 / (1 - β * ν)) * ((1 + |β| * ‖matrixOp B‖) * ‖d‖) := by gcongr
    _ = (2 * (1 + |β| * ‖matrixOp B‖) / (1 - β * ν)) * ‖x - xStar‖ := by dsimp [d]; ring

/-- Tangent linear approximation operator for PGD around `xStar`:
$A(\mathbf{d}) = \frac{1}{1 - \beta\nu}
(\mathbf{P}\mathbf{d} - \beta \mathbf{P}\mathbf{B}\mathbf{P}\mathbf{d})$. -/
noncomputable def pgdTangentLinearMap (B : Matrix (Fin m) (Fin m) ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (β ν : ℝ)
    (d : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (1 - β * ν)⁻¹ •
    (tangentProj xStar d - β • tangentProj xStar (matrixOp B (tangentProj xStar d)))

/-- Quadratic remainder bound for `pgdStep` on the unit sphere around a stationary point `xStar`. -/
theorem pgdStep_sub_linear_norm_le (hm : 0 < m) {B : Matrix (Fin m) (Fin m) ℝ}
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ}
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hβν : β * ν < 1) {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ^ 2 = 1)
    (hx_close : (1 + |β| * ‖matrixOp B‖) * ‖x - xStar‖ ≤ (1 - β * ν) / 2) :
    ‖(pgdStep hm B b β x - xStar) - pgdTangentLinearMap B xStar β ν (x - xStar)‖ ≤
      ((8 * (1 + |β| * ‖matrixOp B‖) ^ 2) / (1 - β * ν) ^ 2 +
        (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖x - xStar‖ ^ 2 := by
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  let u₀ : EuclideanSpace ℝ (Fin m) := (1 - β * ν) • xStar
  let d : EuclideanSpace ℝ (Fin m) := x - xStar
  let h : EuclideanSpace ℝ (Fin m) := d - β • matrixOp B d
  obtain ⟨hx1, hu₀_norm, hu₀_pos, hh_le, hh_half, hstep_eq, huh_ne, hxStar_eq⟩ :=
    pgdStep_decomp hxStar hstat hβν hx_close
  have hlin_id : (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀) -
      pgdTangentLinearMap B xStar β ν d =
      (-(⟪xStar, d⟫_ℝ * β) / (1 - β * ν)) • tangentProj xStar (matrixOp B xStar) := by
    have hu₀_proj : (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀) =
        (1 - β * ν)⁻¹ • tangentProj xStar h := by
      rw [hu₀_norm]; congr 1; dsimp [u₀]
      rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
      congr 1; congr 1; have hne : 1 - β * ν ≠ 0 := h1βν.ne'; field_simp [hne]
    have hd_decomp : d = ⟪xStar, d⟫_ℝ • xStar + tangentProj xStar d := by
      simp [tangentProj_apply]
    have hproj_h : tangentProj xStar h =
        (tangentProj xStar d - β • tangentProj xStar (matrixOp B (tangentProj xStar d))) -
          (⟪xStar, d⟫_ℝ * β) • tangentProj xStar (matrixOp B xStar) := by
      have hh_eq : h = ⟪xStar, d⟫_ℝ • xStar + tangentProj xStar d -
          (⟪xStar, d⟫_ℝ * β) • matrixOp B xStar - β • matrixOp B (tangentProj xStar d) := by
        conv_lhs =>
          dsimp [h]
          rw [hd_decomp, map_add, map_smul, smul_add, smul_smul, mul_comm β _]
        abel
      rw [hh_eq, map_sub, map_sub, map_add, map_smul, tangentProj_self hxStar, smul_zero,
        zero_add, tangentProj_eq_self_of_mem (tangentProj_mem_tangentSubspace hxStar d),
        map_smul, map_smul]
      abel
    rw [hu₀_proj, hproj_h]
    set T := tangentProj xStar d - β • tangentProj xStar (matrixOp B (tangentProj xStar d))
    change (1 - β * ν)⁻¹ • (T - (⟪xStar, d⟫_ℝ * β) • tangentProj xStar (matrixOp B xStar)) -
      (1 - β * ν)⁻¹ • T = _
    have hcoeff : -((1 - β * ν)⁻¹ * (⟪xStar, d⟫_ℝ * β)) = -(⟪xStar, d⟫_ℝ * β) / (1 - β * ν) := by
      ring
    rw [smul_sub, smul_smul, ← hcoeff, neg_smul]
    abel
  have hα_eq : ⟪xStar, d⟫_ℝ = -(1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    have hnorm : ‖x - xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪xStar, x⟫_ℝ + ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hsub : ⟪xStar, x - xStar⟫_ℝ = ⟪xStar, x⟫_ℝ - ‖xStar‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    dsimp [d]; linarith
  have hnorm_quad := norm_normalize_sub_linear_le hu₀_pos hh_half
  have h1 : ‖(‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
      (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀)‖ ≤
      ((8 * (1 + |β| * ‖matrixOp B‖) ^ 2) / (1 - β * ν) ^ 2) * ‖d‖ ^ 2 := by
    refine le_trans hnorm_quad ?_; rw [hu₀_norm]
    have hsq : ‖h‖ ^ 2 ≤ ((1 + |β| * ‖matrixOp B‖) * ‖d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh_le 2
    calc (8 / (1 - β * ν) ^ 2) * ‖h‖ ^ 2
        ≤ (8 / (1 - β * ν) ^ 2) * ((1 + |β| * ‖matrixOp B‖) * ‖d‖) ^ 2 := by gcongr
      _ = ((8 * (1 + |β| * ‖matrixOp B‖) ^ 2) / (1 - β * ν) ^ 2) * ‖d‖ ^ 2 := by ring
  have h2 : ‖(-(⟪xStar, d⟫_ℝ * β) / (1 - β * ν)) • tangentProj xStar (matrixOp B xStar)‖ ≤
      ((|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖d‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos h1βν]
    have hα_abs : |⟪xStar, d⟫_ℝ| = (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
      rw [hα_eq, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _)]
    have hproj_norm : ‖tangentProj xStar (matrixOp B xStar)‖ ≤ ‖matrixOp B‖ := by
      calc ‖tangentProj xStar (matrixOp B xStar)‖
          ≤ ‖matrixOp B xStar‖ := norm_tangentProj_le hxStar _
        _ ≤ ‖matrixOp B‖ * ‖xStar‖ := (matrixOp B).le_opNorm _
        _ = ‖matrixOp B‖ := by rw [hx1, mul_one]
    calc (|⟪xStar, d⟫_ℝ| * |β| / (1 - β * ν)) * ‖tangentProj xStar (matrixOp B xStar)‖
        ≤ (((1 / 2 : ℝ) * ‖d‖ ^ 2) * |β| / (1 - β * ν)) * ‖matrixOp B‖ := by rw [hα_abs]; gcongr
      _ = ((|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖d‖ ^ 2 := by
          field_simp [h1βν.ne']
  have hgoal_eq : (pgdStep hm B b β x - xStar) - pgdTangentLinearMap B xStar β ν (x - xStar) =
      (‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ - pgdTangentLinearMap B xStar β ν d := by
    rw [pgdStep_def, hstep_eq, sphereProj_of_ne_zero hm huh_ne, ← hxStar_eq]
  have hsplit : (‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
      pgdTangentLinearMap B xStar β ν d =
      ((‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
        (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀)) +
      ((‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀) -
        pgdTangentLinearMap B xStar β ν d) := by abel
  rw [hgoal_eq, hsplit, hlin_id]
  calc ‖((‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
          (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀)) +
        (-(⟪xStar, d⟫_ℝ * β) / (1 - β * ν)) • tangentProj xStar (matrixOp B xStar)‖
      ≤ ‖(‖u₀ + h‖)⁻¹ • (u₀ + h) - (‖u₀‖)⁻¹ • u₀ -
          (‖u₀‖)⁻¹ • (h - (⟪u₀, h⟫_ℝ / ‖u₀‖ ^ 2) • u₀)‖ +
        ‖(-(⟪xStar, d⟫_ℝ * β) / (1 - β * ν)) • tangentProj xStar (matrixOp B xStar)‖ :=
        norm_add_le _ _
    _ ≤ ((8 * (1 + |β| * ‖matrixOp B‖) ^ 2) / (1 - β * ν) ^ 2) * ‖d‖ ^ 2 +
        ((|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖d‖ ^ 2 := add_le_add h1 h2
    _ = ((8 * (1 + |β| * ‖matrixOp B‖) ^ 2) / (1 - β * ν) ^ 2 +
        (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖x - xStar‖ ^ 2 := by dsimp [d]; ring

/-- Operator norm bound on `pgdTangentLinearMap`:
`‖pgdTangentLinearMap B xStar β ν d‖ ≤ pgdContractionRate hB hxStar β ν * ‖d‖`. -/
private lemma norm_pgdTangentLinearMap_le {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (hm : 2 ≤ m)
    {β ν : ℝ} (hβν : β * ν < 1) (d : EuclideanSpace ℝ (Fin m)) :
    ‖pgdTangentLinearMap B xStar β ν d‖ ≤ pgdContractionRate hB hxStar β ν * ‖d‖ := by
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  let b := tangentEigenvectorBasis hB hxStar
  let lam := tangentEigenvalues hB hxStar
  let T := tangentProjectedOperator B hxStar
  let w : EuclideanSpace ℝ (Fin m) := tangentProj xStar d
  have hw_mem : w ∈ sphereTangentSubspace xStar := tangentProj_mem_tangentSubspace hxStar d
  let wSub : sphereTangentSubspace xStar := ⟨w, hw_mem⟩
  let ySub : sphereTangentSubspace xStar := wSub - β • T wSub
  have hrepr : ∀ i : Fin (m - 1), b.repr ySub i = (1 - β * lam i) * b.repr wSub i := fun i ↦ by
    have hTi : b.repr (T wSub) i = lam i * b.repr wSub i := by
      have heig : T (b i) = lam i • b i :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) i
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (T wSub) (b i),
        isSymmetric_tangentProjectedOperator hB hxStar wSub (b i),
        heig, inner_smul_right, real_inner_comm (b i) wSub]
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hTi]
    ring
  let ρ := pgdContractionRate hB hxStar β ν
  have hρ_nonneg : 0 ≤ ρ := pgdContractionRate_nonneg hB hxStar hβν
  have hsq : ‖(1 - β * ν)⁻¹ • ySub‖ ^ 2 ≤ ρ ^ 2 * ‖wSub‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1βν.le), mul_pow,
      ← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq,
      ← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, hrepr]
    have hrate : |1 - β * lam i| / (1 - β * ν) ≤ ρ := by
      dsimp [ρ]
      rw [pgdContractionRate_def, dite_eq_left hm]
      exact Finset.le_sup' (fun j : Fin (m - 1) ↦ |1 - β * lam j| / (1 - β * ν))
        (Finset.mem_univ i)
    have hrate_sq : (|1 - β * lam i| / (1 - β * ν)) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (abs_nonneg _) h1βν.le) hrate 2
    have hid : ((1 - β * ν)⁻¹) ^ 2 * ((1 - β * lam i) * b.repr wSub i) ^ 2 =
        (|1 - β * lam i| / (1 - β * ν)) ^ 2 * (b.repr wSub i) ^ 2 := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, sq_abs]
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hrate_sq (sq_nonneg _)
  have hnorm_y : ‖pgdTangentLinearMap B xStar β ν d‖ ≤ ρ * ‖w‖ := by
    have h1 : ‖(1 - β * ν)⁻¹ • ySub‖ ≤ ρ * ‖wSub‖ :=
      le_of_sq_le_sq (hsq.trans_eq (mul_pow ρ ‖wSub‖ 2).symm)
        (mul_nonneg hρ_nonneg (norm_nonneg wSub))
    have hcoe : (pgdTangentLinearMap B xStar β ν d : EuclideanSpace ℝ (Fin m)) =
        ((1 - β * ν)⁻¹ • ySub : sphereTangentSubspace xStar).1 := rfl
    rw [hcoe]
    exact h1
  exact le_trans hnorm_y (mul_le_mul_of_nonneg_left (norm_tangentProj_le hxStar d) hρ_nonneg)

/-- Inner product of `pgdTangentLinearMap B xStar β ν d` with `xStar` vanishes. -/
theorem inner_xStar_pgdTangentLinearMap (B : Matrix (Fin m) (Fin m) ℝ)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (β ν : ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    ⟪xStar, pgdTangentLinearMap B xStar β ν d⟫_ℝ = 0 := by
  unfold pgdTangentLinearMap
  rw [inner_smul_right, inner_sub_right, inner_smul_right]
  have h1 : ⟪xStar, tangentProj xStar d⟫_ℝ = 0 :=
    (mem_sphereTangentSubspace_iff xStar _).mp (tangentProj_mem_tangentSubspace hxStar d)
  have h2 : ⟪xStar, tangentProj xStar (matrixOp B (tangentProj xStar d))⟫_ℝ = 0 :=
    (mem_sphereTangentSubspace_iff xStar _).mp (tangentProj_mem_tangentSubspace hxStar _)
  rw [h1, h2]
  ring

/-- Inner product of `pgdTangentLinearMap B xStar β ν d` with a tangent eigenvector `w_i`. -/
theorem inner_tangentEigenvector_pgdTangentLinearMap {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1)
    (β ν : ℝ) (d : EuclideanSpace ℝ (Fin m)) (i : Fin (m - 1)) :
    ⟪(tangentEigenvectorBasis hB hxStar i).1, pgdTangentLinearMap B xStar β ν d⟫_ℝ =
      ((1 - β * tangentEigenvalues hB hxStar i) / (1 - β * ν)) *
        ⟪(tangentEigenvectorBasis hB hxStar i).1, d⟫_ℝ := by
  let b := tangentEigenvectorBasis hB hxStar
  let wi := (b i).1
  have hwi_proj : tangentProj xStar wi = wi := tangentProj_eq_self_of_mem (b i).2
  have heig : tangentProj xStar (matrixOp B wi) = tangentEigenvalues hB hxStar i • wi := by
    have h1 := (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
      (finrank_sphereTangentSubspace hxStar) i
    exact congrArg Subtype.val h1
  unfold pgdTangentLinearMap
  dsimp only [wi] at hwi_proj heig
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_tangentProj_comm, hwi_proj,
    inner_tangentProj_comm, hwi_proj, inner_matrixOp_comm hB _ _, inner_tangentProj_comm,
    heig, inner_smul_left, RCLike.conj_to_real]
  ring

/-- AM-GM product bound for `∏_{j=0}^{k-1} (ρ + c * q^j)`. -/
private lemma prod_add_geom_le {ρ c q : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∏ j ∈ Finset.range k, (ρ + c * q ^ j) ≤ (ρ + c / ((1 - q) * k)) ^ k := by
  let s := Finset.range k
  let w : ℕ → ℝ := fun _ ↦ (1 : ℝ) / k
  let z : ℕ → ℝ := fun j ↦ ρ + c * q ^ j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hw_nonneg : ∀ j ∈ s, 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_sum : ∑ j ∈ s, w j = 1 := by
    simp only [s, w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_one_div_cancel hk_pos.ne'
  have hz_nonneg : ∀ j ∈ s, 0 ≤ z j := fun j _ ↦ by positivity
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w z hw_nonneg hw_sum hz_nonneg
  have hprod_eq : (∏ j ∈ s, z j ^ w j) ^ k = ∏ j ∈ s, z j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ z j),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hgeom_sum : ∑ j ∈ s, q ^ j ≤ 1 / (1 - q) := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hgeom_eq : ∀ n : ℕ, (1 - q) * ∑ j ∈ Finset.range n, q ^ j = 1 - q ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
    have hmul : (1 - q) * ∑ j ∈ s, q ^ j = 1 - q ^ k := hgeom_eq k
    have hle1 : (1 - q) * ∑ j ∈ s, q ^ j ≤ 1 := by
      rw [hmul]
      linarith [pow_nonneg hq0 k]
    exact (le_div_iff₀' h1q).mpr hle1
  have harith_le : ∑ j ∈ s, w j * z j ≤ ρ + c / ((1 - q) * k) := by
    have hsum_z : ∑ j ∈ s, z j = k * ρ + c * ∑ j ∈ s, q ^ j := by
      simp [s, z, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
    have hsum_wz : ∑ j ∈ s, w j * z j = (∑ j ∈ s, z j) / k := by
      simp [w, ← Finset.mul_sum, div_eq_inv_mul]
    rw [hsum_wz, hsum_z, add_div, mul_div_cancel_left₀ _ hk_pos.ne']
    have hterm : (c * ∑ j ∈ s, q ^ j) / k ≤ c / ((1 - q) * k) := by
      rw [div_le_div_iff₀ hk_pos (mul_pos (sub_pos.mpr hq1) hk_pos)]
      have h1 : (1 - q) * ∑ j ∈ s, q ^ j ≤ 1 :=
        (le_div_iff₀' (sub_pos.mpr hq1)).mp hgeom_sum
      calc (c * ∑ j ∈ s, q ^ j) * ((1 - q) * k)
          = c * ((1 - q) * ∑ j ∈ s, q ^ j) * k := by ring
        _ ≤ c * 1 * k := by gcongr
        _ = c * k := by ring
    linarith
  rw [← hprod_eq]
  exact pow_le_pow_left₀
    (Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg (hz_nonneg j hj) _)
    (le_trans hamgm harith_le) k

/-- **Vu et al. (2019), Theorem 1 (asymptotic local linear convergence rate)**:
Let $\mathbf{x}_*$ be a stationary point of `sphereQuadObj B b` on $\mathcal{S}^{m-1}$ with
$\nu < \lambda_{m-1}(\mathbf{x}_*)$. For any step size $\beta > 0$ such that
$\beta(\lambda_1(\mathbf{x}_*) + \nu) < 2$, there exist $\delta > 0$, $M > 0$, and an explicit
nonnegative sequence $\eta : \mathbb{N} \to \mathbb{R}$ with $\eta(t) \to 0$ as $t \to \infty$
such that for all initial points $\mathbf{x}^{(0)} \in \mathcal{S}^{m-1}$ with
$\|\mathbf{x}^{(0)} - \mathbf{x}_*\| < \delta$ and all $t \in \mathbb{N}$,
$$\|\mathbf{x}^{(t)} - \mathbf{x}_*\| \le
M \|\mathbf{x}^{(0)} - \mathbf{x}_*\| (\rho_\beta + \eta(t))^t.$$ -/
theorem vuThm1_linearRate {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hgap : ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩)
    (hβ : 0 < β) (hβ_sum : β * (tangentEigenvalues hB hxStar ⟨0, by omega⟩ + ν) < 2) :
    ∃ η : ℕ → ℝ, (∀ t : ℕ, 0 ≤ η t) ∧ Tendsto η atTop (𝓝 0) ∧ ∃ M > 0, ∃ δ > 0,
      ∀ x₀ : EuclideanSpace ℝ (Fin m), ‖x₀‖ ^ 2 = 1 → ‖x₀ - xStar‖ < δ →
        ∀ t : ℕ, ‖pgdIter (by omega) B b β x₀ t - xStar‖ ≤
          M * ‖x₀ - xStar‖ * (pgdContractionRate hB hxStar β ν + η t) ^ t := by
  have hm_pos : 0 < m := by omega
  have hlam_le : tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ ≤
      tangentEigenvalues hB hxStar ⟨0, by omega⟩ :=
    tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (Nat.zero_le _))
  have hβν : β * ν < 1 := by nlinarith
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  let ρ : ℝ := pgdContractionRate hB hxStar β ν
  have hρ_nonneg : 0 ≤ ρ := pgdContractionRate_nonneg hB hxStar hβν
  have hρ_lt : ρ < 1 := (pgdContractionRate_lt_one_iff hB hxStar hm hβ hβν hgap).mpr hβ_sum
  let q : ℝ := (1 + ρ) / 2
  have hρ_lt_q : ρ < q := by dsimp [q]; linarith
  have hq_lt_one : q < 1 := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  let c : ℝ := q - ρ
  have hc_pos : 0 < c := sub_pos.mpr hρ_lt_q
  let L_op : ℝ := 1 + |β| * ‖matrixOp B‖
  have hL_pos : 1 ≤ L_op := by
    dsimp [L_op]; linarith [mul_nonneg (abs_nonneg β) (norm_nonneg (matrixOp B))]
  let C₂ : ℝ := (8 * L_op ^ 2) / (1 - β * ν) ^ 2 + (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν)) + 1
  have hC₂_pos : 0 < C₂ := by positivity
  let δ : ℝ := min ((1 - β * ν) / (2 * L_op)) (c / C₂)
  have hδ_pos : 0 < δ := lt_min (div_pos h1βν (by positivity)) (div_pos hc_pos hC₂_pos)
  let η : ℕ → ℝ := fun t ↦ max (2 * c / ((1 - q) * (t + 1))) (q ^ (t / 3))
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ 2 * c / ((1 - q) * ((t : ℝ) + 1))) atTop (𝓝 0) := by
      have ht : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        ht.const_mul (2 * c / (1 - q))
    have h2 : Tendsto (fun t : ℕ ↦ q ^ (t / 3)) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨3 * b, fun t ht ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
    simpa [η] using h1.max h2
  have hη_pos : ∀ t : ℕ, 0 < η t := fun t ↦
    lt_max_of_lt_left (div_pos (by positivity) (mul_pos (sub_pos.mpr hq_lt_one) (by positivity)))
  have hη_nonneg : ∀ t : ℕ, 0 ≤ η t := fun t ↦ (hη_pos t).le
  let M : ℝ := max 1 (max (q / (ρ + η 1)) (q ^ 2 / (ρ + η 2) ^ 2))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨η, hη_nonneg, hη_tendsto, M, hM_pos, δ, hδ_pos, fun x₀ hx₀ hx₀_ball t ↦ ?_⟩
  have hstep : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ^ 2 = 1 → ‖x - xStar‖ < δ →
      ‖pgdStep hm_pos B b β x - xStar‖ ≤ (ρ + C₂ * ‖x - xStar‖) * ‖x - xStar‖ ∧
        ‖pgdStep hm_pos B b β x - xStar‖ ≤ q * ‖x - xStar‖ := by
    intro x hx hx_lt
    have hx_close : L_op * ‖x - xStar‖ ≤ (1 - β * ν) / 2 := by
      have hle1 : ‖x - xStar‖ ≤ (1 - β * ν) / (2 * L_op) :=
        le_trans hx_lt.le (min_le_left _ _)
      have := (le_div_iff₀' (by positivity : 0 < 2 * L_op)).mp hle1
      linarith
    have hrem := pgdStep_sub_linear_norm_le hm_pos hxStar hstat hβν hx hx_close
    have hlin := norm_pgdTangentLinearMap_le hB hxStar hm hβν (x - xStar)
    have htri : ‖pgdStep hm_pos B b β x - xStar‖ ≤
        ‖pgdTangentLinearMap B xStar β ν (x - xStar)‖ +
          ‖(pgdStep hm_pos B b β x - xStar) - pgdTangentLinearMap B xStar β ν (x - xStar)‖ := by
      simpa using norm_add_le (pgdTangentLinearMap B xStar β ν (x - xStar))
        ((pgdStep hm_pos B b β x - xStar) - pgdTangentLinearMap B xStar β ν (x - xStar))
    have hC₂_ge : (8 * L_op ^ 2) / (1 - β * ν) ^ 2 + (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν)) ≤
        C₂ := by dsimp [C₂]; linarith
    have h1 : ‖pgdStep hm_pos B b β x - xStar‖ ≤ (ρ + C₂ * ‖x - xStar‖) * ‖x - xStar‖ := by
      have hsq : ((8 * L_op ^ 2) / (1 - β * ν) ^ 2 +
          (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν))) * ‖x - xStar‖ ^ 2 ≤
          C₂ * ‖x - xStar‖ * ‖x - xStar‖ := by
        have := mul_le_mul_of_nonneg_right hC₂_ge (sq_nonneg ‖x - xStar‖)
        linarith [show C₂ * ‖x - xStar‖ ^ 2 = C₂ * ‖x - xStar‖ * ‖x - xStar‖ by ring]
      linarith [show (ρ + C₂ * ‖x - xStar‖) * ‖x - xStar‖ =
        ρ * ‖x - xStar‖ + C₂ * ‖x - xStar‖ * ‖x - xStar‖ by ring]
    have h2 : ‖pgdStep hm_pos B b β x - xStar‖ ≤ q * ‖x - xStar‖ := by
      have hle2 : ‖x - xStar‖ ≤ c / C₂ := le_trans hx_lt.le (min_le_right _ _)
      have hC₂_le : C₂ * ‖x - xStar‖ ≤ c := (le_div_iff₀' hC₂_pos).mp hle2
      have hρc : ρ + C₂ * ‖x - xStar‖ ≤ q := by have hc_def : c = q - ρ := rfl; linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hρc (norm_nonneg _))
    exact ⟨h1, h2⟩
  have hiter_bound : ∀ k : ℕ, ‖pgdIter hm_pos B b β x₀ k‖ ^ 2 = 1 ∧
      ‖pgdIter hm_pos B b β x₀ k - xStar‖ < δ ∧
      ‖pgdIter hm_pos B b β x₀ k - xStar‖ ≤ q ^ k * ‖x₀ - xStar‖ := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, hx₀_ball, by simp⟩
    | succ k ih =>
        rcases ih with ⟨hsph_k, hball_k, hq_k⟩
        have hst := hstep _ hsph_k hball_k
        refine ⟨norm_sq_sphereProj hm_pos _, ?_, ?_⟩
        · calc ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖
              ≤ q * ‖pgdIter hm_pos B b β x₀ k - xStar‖ := hst.2
            _ ≤ 1 * ‖pgdIter hm_pos B b β x₀ k - xStar‖ :=
                mul_le_mul_of_nonneg_right hq_lt_one.le (norm_nonneg _)
            _ < δ := by simpa using hball_k
        · calc ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖
              ≤ q * ‖pgdIter hm_pos B b β x₀ k - xStar‖ := hst.2
            _ ≤ q * (q ^ k * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left hq_k hq_pos.le
            _ = q ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ']; ring
  have hprod_bound : ∀ k : ℕ, ‖pgdIter hm_pos B b β x₀ k - xStar‖ ≤
      ‖x₀ - xStar‖ * ∏ j ∈ Finset.range k, (ρ + c * q ^ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rcases hiter_bound k with ⟨hsph_k, hball_k, hq_k⟩
        have hst := (hstep _ hsph_k hball_k).1
        have hC₂_le : C₂ * ‖pgdIter hm_pos B b β x₀ k - xStar‖ ≤ c * q ^ k := by
          have h1 : C₂ * ‖pgdIter hm_pos B b β x₀ k - xStar‖ ≤
              C₂ * (q ^ k * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left hq_k hC₂_pos.le
          have h2 : C₂ * ‖x₀ - xStar‖ ≤ c :=
            (le_div_iff₀' hC₂_pos).mp (le_trans hx₀_ball.le (min_le_right _ _))
          calc C₂ * ‖pgdIter hm_pos B b β x₀ k - xStar‖
              ≤ C₂ * (q ^ k * ‖x₀ - xStar‖) := h1
            _ = (C₂ * ‖x₀ - xStar‖) * q ^ k := by ring
            _ ≤ c * q ^ k := mul_le_mul_of_nonneg_right h2 (pow_nonneg hq_pos.le k)
        rw [Finset.prod_range_succ]
        have hnonneg2 : 0 ≤ ‖x₀ - xStar‖ * ∏ j ∈ Finset.range k, (ρ + c * q ^ j) :=
          mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ ↦ by positivity)
        calc ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖
            ≤ (ρ + C₂ * ‖pgdIter hm_pos B b β x₀ k - xStar‖) *
                ‖pgdIter hm_pos B b β x₀ k - xStar‖ := hst
          _ ≤ (ρ + c * q ^ k) * (‖x₀ - xStar‖ * ∏ j ∈ Finset.range k, (ρ + c * q ^ j)) :=
              mul_le_mul (by linarith) ih (norm_nonneg _) (by positivity)
          _ = ‖x₀ - xStar‖ * ((∏ j ∈ Finset.range k, (ρ + c * q ^ j)) * (ρ + c * q ^ k)) := by
              ring
  have hM_mul : ∀ y : ℝ, 0 ≤ y → y ≤ M * y :=
    fun y hy ↦ le_mul_of_one_le_left hy (le_max_left _ _)
  have hM_from_unit : ‖pgdIter hm_pos B b β x₀ t - xStar‖ ≤ ‖x₀ - xStar‖ * (ρ + η t) ^ t →
      ‖pgdIter hm_pos B b β x₀ t - xStar‖ ≤ M * ‖x₀ - xStar‖ * (ρ + η t) ^ t := by
    intro hle
    have hnn : 0 ≤ ‖x₀ - xStar‖ * (ρ + η t) ^ t :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [hη_pos t]) t)
    linarith [hM_mul _ hnn,
      show M * (‖x₀ - xStar‖ * (ρ + η t) ^ t) = M * ‖x₀ - xStar‖ * (ρ + η t) ^ t by ring]
  rcases eq_or_lt_of_le hρ_nonneg with hρ0 | hρ_pos
  · by_cases ht3 : t ≤ 2
    · interval_cases t
      · simp only [pgdIter_zero, pow_zero, mul_one]; exact hM_mul _ (norm_nonneg _)
      · have h1 : ‖pgdIter hm_pos B b β x₀ 1 - xStar‖ ≤ q * ‖x₀ - xStar‖ := by
          simpa using (hiter_bound 1).2.2
        have hmul : q ≤ M * (ρ + η 1) := (div_le_iff₀ (by linarith [hη_pos 1])).mp
          (le_trans (le_max_left _ _) (le_max_right _ _))
        calc ‖pgdIter hm_pos B b β x₀ 1 - xStar‖ ≤ q * ‖x₀ - xStar‖ := h1
          _ ≤ M * ‖x₀ - xStar‖ * (ρ + η 1) ^ 1 := by
              rw [pow_one]
              calc q * ‖x₀ - xStar‖ ≤ (M * (ρ + η 1)) * ‖x₀ - xStar‖ :=
                    mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
                _ = M * ‖x₀ - xStar‖ * (ρ + η 1) := by ring
      · have hmul : q ^ 2 ≤ M * (ρ + η 2) ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos (by linarith [hη_pos 2]))).mp
            (le_trans (le_max_right _ _) (le_max_right _ _))
        calc ‖pgdIter hm_pos B b β x₀ 2 - xStar‖ ≤ q ^ 2 * ‖x₀ - xStar‖ := (hiter_bound 2).2.2
          _ ≤ (M * (ρ + η 2) ^ 2) * ‖x₀ - xStar‖ :=
              mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
          _ = M * ‖x₀ - xStar‖ * (ρ + η 2) ^ 2 := by ring
    · push Not at ht3
      have hprod := hprod_bound t
      have hρ_zero : ρ = 0 := hρ0.symm
      have hc_eq : c = q := by dsimp [c]; linarith
      have hgeom_prod : ∏ j ∈ Finset.range t, (ρ + c * q ^ j) =
          q ^ (∑ j ∈ Finset.range t, (j + 1)) := by
        simp only [hρ_zero, hc_eq, zero_add]
        rw [Finset.prod_congr rfl (fun j _ ↦ (pow_succ' q j).symm), Finset.prod_pow_eq_pow_sum]
      have hsum_ge : t * (t / 3) ≤ ∑ j ∈ Finset.range t, (j + 1) := by
        have hsum_id : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        have hsum_t := hsum_id t
        have hdiv : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
        have hnat : 2 * (t * (t / 3)) ≤ t * (t + 1) := by
          calc 2 * (t * (t / 3)) = t * (2 * (t / 3)) := by ring
            _ ≤ t * (t + 1) := Nat.mul_le_mul_left t (by omega)
        omega
      have hq_pow : q ^ (∑ j ∈ Finset.range t, (j + 1)) ≤ (q ^ (t / 3)) ^ t := by
        rw [← pow_mul, mul_comm (t / 3) t]
        exact pow_le_pow_of_le_one hq_pos.le hq_lt_one.le hsum_ge
      have hq_le_η : (q ^ (t / 3)) ^ t ≤ (ρ + η t) ^ t := by
        rw [hρ_zero, zero_add]
        exact pow_le_pow_left₀ (pow_nonneg hq_pos.le _) (le_max_right _ _) t
      refine hM_from_unit ?_
      rw [hgeom_prod] at hprod
      exact le_trans hprod (mul_le_mul_of_nonneg_left (le_trans hq_pow hq_le_η) (norm_nonneg _))
  · by_cases ht0 : t = 0
    · subst ht0; simp only [pgdIter_zero, pow_zero, mul_one]; exact hM_mul _ (norm_nonneg _)
    · have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hamgm := prod_add_geom_le hρ_nonneg hc_pos.le hq_pos.le hq_lt_one ht_pos
      have hrate_le : ρ + c / ((1 - q) * t) ≤ ρ + η t := by
        have ht_le : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
          have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_pos; linarith
        have ht_cast_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
        have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
        have hdiv : c / ((1 - q) * t) ≤ 2 * c / ((1 - q) * ((t : ℝ) + 1)) := by
          have heq : c / ((1 - q) * t) = 2 * c / ((1 - q) * (2 * (t : ℝ))) := by
            have ht_ne : (t : ℝ) ≠ 0 := ht_cast_pos.ne'
            have h1q_ne : 1 - q ≠ 0 := h1q.ne'
            field_simp [ht_ne, h1q_ne]
          rw [heq]
          exact div_le_div_of_nonneg_left (by positivity)
            (mul_pos h1q (by positivity)) (mul_le_mul_of_nonneg_left ht_le h1q.le)
        linarith [show 2 * c / ((1 - q) * ((t : ℝ) + 1)) ≤ η t from le_max_left _ _]
      have hpow_le : (ρ + c / ((1 - q) * t)) ^ t ≤ (ρ + η t) ^ t :=
        pow_le_pow_left₀ (by positivity) hrate_le t
      exact hM_from_unit (le_trans (hprod_bound t)
        (mul_le_mul_of_nonneg_left (le_trans hamgm hpow_le) (norm_nonneg _)))

/-- Locally uniform convergence of PGD iterates `pgdIter hm B b β` to `xStar` on the unit
sphere $\mathcal{S}^{m-1} = \{\mathbf{x} : \|\mathbf{x}\|_2^2 = 1\}$. -/
def LocallyUniformPGD (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b xStar : EuclideanSpace ℝ (Fin m)) (β : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∃ T₀ : ℕ,
    ∀ x₀ : EuclideanSpace ℝ (Fin m), ‖x₀‖ ^ 2 = 1 → ‖x₀ - xStar‖ < δ →
      ∀ t ≥ T₀, ‖pgdIter hm B b β x₀ t - xStar‖ < ε

/-- Definitional unfolding of `LocallyUniformPGD`. -/
theorem locallyUniformPGD_def (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (b xStar : EuclideanSpace ℝ (Fin m)) (β : ℝ) :
    LocallyUniformPGD hm B b xStar β ↔
      ∃ δ > 0, ∀ ε > 0, ∃ T₀ : ℕ,
        ∀ x₀ : EuclideanSpace ℝ (Fin m), ‖x₀‖ ^ 2 = 1 → ‖x₀ - xStar‖ < δ →
          ∀ t ≥ T₀, ‖pgdIter hm B b β x₀ t - xStar‖ < ε := Iff.rfl

/-- **Vu et al. (2019), Theorem 1 (locally uniform convergence)**:
Under $\nu < \lambda_{m-1}(\mathbf{x}_*)$, $\beta > 0$, and
$\beta(\lambda_1(\mathbf{x}_*) + \nu) < 2$, PGD with step size $\beta$ converges locally
uniformly to $\mathbf{x}_*$ on $\mathcal{S}^{m-1}$. -/
theorem vuThm1_locallyUniform {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hgap : ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩)
    (hβ : 0 < β) (hβ_sum : β * (tangentEigenvalues hB hxStar ⟨0, by omega⟩ + ν) < 2) :
    LocallyUniformPGD (by omega) B b xStar β := by
  obtain ⟨η, hη_nonneg, hη, M, hM, δ, hδ, hrate⟩ :=
    vuThm1_linearRate hB hm hxStar hstat hgap hβ hβ_sum
  have hlam_le : tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ ≤
      tangentEigenvalues hB hxStar ⟨0, by omega⟩ :=
    tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (Nat.zero_le _))
  have hβν : β * ν < 1 := by nlinarith
  let ρ := pgdContractionRate hB hxStar β ν
  have hρ_nonneg : 0 ≤ ρ := pgdContractionRate_nonneg hB hxStar hβν
  have hρ_lt : ρ < 1 := (pgdContractionRate_lt_one_iff hB hxStar hm hβ hβν hgap).mpr hβ_sum
  let q := (1 + ρ) / 2
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hq_nonneg : 0 ≤ q := by dsimp [q]; linarith
  have hη_ev : ∃ T₁ : ℕ, ∀ t ≥ T₁, η t ≤ (1 - ρ) / 2 := by
    rw [Metric.tendsto_atTop] at hη
    obtain ⟨T₁, hT₁⟩ := hη ((1 - ρ) / 2) (by linarith)
    refine ⟨T₁, fun t ht ↦ ?_⟩
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hT₁ t ht)).2
    linarith
  obtain ⟨T₁, hT₁⟩ := hη_ev
  have hpow_tendsto : Tendsto (fun t : ℕ ↦ (M * δ) * q ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul (M * δ)
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hpow_tendsto
  obtain ⟨T₂, hT₂⟩ := hpow_tendsto ε hε
  refine ⟨max T₁ T₂, fun x₀ hx₀ hx₀_ball t ht ↦ ?_⟩
  have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
  have hη_le : η t ≤ (1 - ρ) / 2 := hT₁ t ht1
  have hsum_le : ρ + η t ≤ q := by dsimp [q]; linarith
  have hsum_nonneg : 0 ≤ ρ + η t := add_nonneg hρ_nonneg (hη_nonneg t)
  have hpow_le : (ρ + η t) ^ t ≤ q ^ t := pow_le_pow_left₀ hsum_nonneg hsum_le t
  have hT₂_lt : (M * δ) * q ^ t < ε := by
    have h1 := hT₂ t ht2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  calc ‖pgdIter (by omega) B b β x₀ t - xStar‖
      ≤ M * ‖x₀ - xStar‖ * (ρ + η t) ^ t := hrate x₀ hx₀ hx₀_ball t
    _ ≤ M * δ * q ^ t := by
        have h1 : M * ‖x₀ - xStar‖ ≤ M * δ := mul_le_mul_of_nonneg_left hx₀_ball.le hM.le
        exact mul_le_mul h1 hpow_le (pow_nonneg hsum_nonneg t) (mul_nonneg hM.le hδ.le)
    _ < ε := hT₂_lt

/-- **Vu et al. (2019), Theorem 1 (existence of a locally convergent step size)**:
Whenever $\nu < \lambda_{m-1}(\mathbf{x}_*)$, there exists $\beta > 0$ with $\beta\nu \ne 1$ such
that PGD with step size $\beta$ converges locally uniformly to $\mathbf{x}_*$. -/
theorem vuThm1_exists_stepSize {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hgap : ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩) :
    ∃ β > 0, β * ν ≠ 1 ∧ LocallyUniformPGD (by omega) B b xStar β := by
  let lam₁ := tangentEigenvalues hB hxStar ⟨0, by omega⟩
  have hlam_le : tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ ≤ lam₁ :=
    tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (Nat.zero_le _))
  let β : ℝ := (|lam₁ + ν| + 1)⁻¹
  have hβ_pos : 0 < β := by positivity
  have hβ_sum : β * (lam₁ + ν) < 2 := by
    have hle : lam₁ + ν ≤ |lam₁ + ν| := le_abs_self _
    have hden_pos : 0 < |lam₁ + ν| + 1 := by positivity
    calc β * (lam₁ + ν) ≤ β * |lam₁ + ν| := mul_le_mul_of_nonneg_left hle hβ_pos.le
      _ = |lam₁ + ν| / (|lam₁ + ν| + 1) := by dsimp [β]; rw [inv_mul_eq_div]
      _ < 1 := (div_lt_one hden_pos).mpr (by linarith)
      _ < 2 := by norm_num
  have hβν_ne : β * ν ≠ 1 := by
    have : 2 * (β * ν) < β * (lam₁ + ν) := by nlinarith
    linarith
  exact ⟨β, hβ_pos, hβν_ne, vuThm1_locallyUniform hB hm hxStar hstat hgap hβ_pos hβ_sum⟩

end PGDAndVuTheorem1

end Papers.arxiv_2202_00211
