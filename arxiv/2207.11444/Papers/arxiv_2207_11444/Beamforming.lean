module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Abughalwa, H. D. Tuan, D. N. Nguyen, H.
   V. Poor, L. Hanzo, "Finite-Blocklength RIS-Aided Transmit Beamforming", arXiv:2207.11444
   (v1), https://arxiv.org/abs/2207.11444. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2207_11444.Defs

/-!
# Finite-Blocklength RIS-Aided Transmit Beamforming: Beamforming Descent Iteration

This module formalizes Section II-A ("Beamforming descent iteration") of
M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, and L. Hanzo,
*Finite-Blocklength RIS-Aided Transmit Beamforming* (`arXiv:2207.11444v1`).

## Main declarations

- `sqrt_le_half_sqrt_mul_one_add_div`: square-root tangent upper bound `(14)`.
- `log_one_add_normSq_div_ge`: concave quadratic lower bound `(13)` on
  $\ln(1 + |x|^2 / y)$.
- `normSq_div_add_ge`: fractional quadratic lower bound `(16)` on
  $\|x\|^2 / (y + \sigma)$.
- `bfSurrogateObj`: lower-bounding concave quadratic surrogate $\hat{f}_b^{(\kappa)}(\mathbf{w})$
  in `(19)`.
- `weightedSumFblRate_ge_bfSurrogate`, `weightedSumFblRate_eq_bfSurrogate_self`: majorization and
  tightness `(19)`.
- `bfMatrixPsi_posSemidef`, `bfMatrixPsi_add_smul_one_posDef`: positive semidefiniteness of
  $\Psi_b^{(\kappa)}$ and strict positive definiteness of $\Psi_b^{(\kappa)} + \mu I_M$.
- `bfUpdate`, `bfSurrogate_le_bfUpdate`, `exists_bisection_multiplier`: closed-form KKT solution
  `(20)` and existence of the bisection multiplier $\mu > 0$.
- `beamforming_step_nondecreasing`, `beamforming_step_strict_ascent`: monotonicity and strict
  ascent `(10)`.

## Source correspondence

- `TVT_final_21_07_22.tex`, Section II-A, equations `(10)`–`(21)`.

## Formalization Notes

In `TVT_final_21_07_22.tex:469`, the display formula writes $[(\mathcal{H}_k^{(\kappa)})^H]^2$ in
place of $(\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)}$ (whereas equation `(17)` at line
481 uses the correct product $(\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)}$); this module
formalizes the mathematically valid expression and `ErrataVerification.lean` exhibits a
counterexample to the literal misprint.
-/

public section

namespace Papers.arxiv_2207_11444

open scoped BigOperators InnerProductSpace ComplexConjugate ComplexOrder

section ElementaryMajorizations

/-- Tangent upper bound $\sqrt{x} \le \frac{\sqrt{\bar{x}}}{2}(1 + x / \bar{x})$ for all
$x \ge 0$ and $\bar{x} > 0$, from equation `(14)`. -/
theorem sqrt_le_half_sqrt_mul_one_add_div {x xbar : ℝ} (hx : 0 ≤ x) (hxbar : 0 < xbar) :
    Real.sqrt x ≤ (Real.sqrt xbar / 2) * (1 + x / xbar) := by
  have hsxbar : 0 < Real.sqrt xbar := Real.sqrt_pos.mpr hxbar
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt xbar) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.sqrt xbar * Real.sqrt x ≤ xbar + x := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (le_of_lt hxbar)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hrew : Real.sqrt xbar * (1 + x / xbar) = Real.sqrt xbar + (Real.sqrt xbar * x) / xbar := by
    ring
  rw [hrew, ← sub_nonneg]
  have hid : Real.sqrt xbar + Real.sqrt xbar * x / xbar - Real.sqrt x * 2 =
      (xbar + x - 2 * Real.sqrt xbar * Real.sqrt x) / Real.sqrt xbar := by
    have hne : Real.sqrt xbar ≠ 0 := ne_of_gt hsxbar
    have hsqx : Real.sqrt xbar * Real.sqrt xbar = xbar := Real.mul_self_sqrt (le_of_lt hxbar)
    field_simp [hne]
    nlinarith [hsqx]
  rw [hid]
  exact div_nonneg (by linarith) (le_of_lt hsxbar)

/-- Tightness of `(14)` at $x = \bar{x} > 0$. -/
theorem sqrt_eq_half_sqrt_mul_one_add_div_self {xbar : ℝ} (hxbar : 0 < xbar) :
    Real.sqrt xbar = (Real.sqrt xbar / 2) * (1 + xbar / xbar) := by
  have hne : xbar ≠ 0 := ne_of_gt hxbar
  field_simp [hne]
  ring

/-- Concave quadratic lower bound on $\ln(1 + \|z\|^2 / y)$ for $z, \bar{z} \in \mathbb{C}$ and
$y, \bar{y} > 0$, underlying equation `(13)`. -/
theorem log_one_add_normSq_div_ge (z zbar : ℂ) {y ybar : ℝ} (hy : 0 < y) (hybar : 0 < ybar) :
    Real.log (1 + ‖z‖ ^ 2 / y) ≥
      Real.log (1 + ‖zbar‖ ^ 2 / ybar) - ‖zbar‖ ^ 2 / ybar +
        2 * (star zbar * z).re / ybar -
        (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖z‖ ^ 2 + y) := by
  have hby : 0 < ybar + ‖zbar‖ ^ 2 := by positivity
  have hty : 0 < y + ‖z‖ ^ 2 := by positivity
  set u : ℝ := ((ybar + ‖zbar‖ ^ 2) / ybar) * (y / (y + ‖z‖ ^ 2))
  have hu : 0 < u := by positivity
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have h1 : 1 + ‖z‖ ^ 2 / y = (y + ‖z‖ ^ 2) / y := by
    field_simp [ne_of_gt hy]
  have h2 : 1 + ‖zbar‖ ^ 2 / ybar = (ybar + ‖zbar‖ ^ 2) / ybar := by
    field_simp [ne_of_gt hybar]
  have hlogdiff : Real.log (1 + ‖z‖ ^ 2 / y) - Real.log (1 + ‖zbar‖ ^ 2 / ybar) = -Real.log u := by
    rw [h1, h2, ← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    dsimp [u]
    field_simp [ne_of_gt hy, ne_of_gt hybar, ne_of_gt hby, ne_of_gt hty]
  have hsos : 0 ≤ ‖((ybar + ‖zbar‖ ^ 2 : ℝ) : ℂ) * z - ((y + ‖z‖ ^ 2 : ℝ) : ℂ) * zbar‖ ^ 2 :=
    sq_nonneg _
  have hnorm_expand :
      ‖((ybar + ‖zbar‖ ^ 2 : ℝ) : ℂ) * z - ((y + ‖z‖ ^ 2 : ℝ) : ℂ) * zbar‖ ^ 2 =
        (ybar + ‖zbar‖ ^ 2) ^ 2 * ‖z‖ ^ 2 -
          2 * (star zbar * z).re * (ybar + ‖zbar‖ ^ 2) * (y + ‖z‖ ^ 2) +
          ‖zbar‖ ^ 2 * (y + ‖z‖ ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← Complex.sq_norm, ← Complex.sq_norm]
    have hre : (((ybar + ‖zbar‖ ^ 2 : ℝ) : ℂ) * z *
        star (((y + ‖z‖ ^ 2 : ℝ) : ℂ) * zbar)).re =
        (ybar + ‖zbar‖ ^ 2) * (y + ‖z‖ ^ 2) * (star zbar * z).re := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.star_def] at hre ⊢
    rw [hre]
    ring
  have halg : 1 - u ≥
      -‖zbar‖ ^ 2 / ybar + 2 * (star zbar * z).re / ybar -
        (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖z‖ ^ 2 + y) := by
    dsimp [u]
    rw [ge_iff_le, ← sub_nonneg]
    have hid :
        1 - (ybar + ‖zbar‖ ^ 2) / ybar * (y / (y + ‖z‖ ^ 2)) -
          (-‖zbar‖ ^ 2 / ybar + 2 * (star zbar * z).re / ybar -
            (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖z‖ ^ 2 + y)) =
        ((ybar + ‖zbar‖ ^ 2) ^ 2 * ‖z‖ ^ 2 -
          2 * (star zbar * z).re * (ybar + ‖zbar‖ ^ 2) * (y + ‖z‖ ^ 2) +
          ‖zbar‖ ^ 2 * (y + ‖z‖ ^ 2) ^ 2) /
          (ybar * (ybar + ‖zbar‖ ^ 2) * (y + ‖z‖ ^ 2)) := by
      field_simp [ne_of_gt hybar, ne_of_gt hby, ne_of_gt hty]
      ring
    rw [Complex.star_def] at hid hnorm_expand
    rw [hid, ← hnorm_expand]
    exact div_nonneg hsos (by positivity)
  calc
    Real.log (1 + ‖z‖ ^ 2 / y) = Real.log (1 + ‖zbar‖ ^ 2 / ybar) + (-Real.log u) := by
      linarith [hlogdiff]
    _ ≥ Real.log (1 + ‖zbar‖ ^ 2 / ybar) + (1 - u) := by linarith
    _ ≥ Real.log (1 + ‖zbar‖ ^ 2 / ybar) +
        (-‖zbar‖ ^ 2 / ybar + 2 * (star zbar * z).re / ybar -
          (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖z‖ ^ 2 + y)) := by
      exact add_le_add_right halg _
    _ = Real.log (1 + ‖zbar‖ ^ 2 / ybar) - ‖zbar‖ ^ 2 / ybar +
        2 * (star zbar * z).re / ybar -
        (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖z‖ ^ 2 + y) := by
      ring

/-- Tightness of the concave logarithmic bound at $(z, y) = (\bar{z}, \bar{y})$. -/
theorem log_one_add_normSq_div_self (zbar : ℂ) {ybar : ℝ} (hybar : 0 < ybar) :
    Real.log (1 + ‖zbar‖ ^ 2 / ybar) =
      Real.log (1 + ‖zbar‖ ^ 2 / ybar) - ‖zbar‖ ^ 2 / ybar +
        2 * (star zbar * zbar).re / ybar -
        (1 / ybar - 1 / (ybar + ‖zbar‖ ^ 2)) * (‖zbar‖ ^ 2 + ybar) := by
  have hby : ybar + ‖zbar‖ ^ 2 ≠ 0 := by positivity
  have hyne : ybar ≠ 0 := ne_of_gt hybar
  have hzz : (star zbar * zbar).re = ‖zbar‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hzz]
  field_simp [hyne, hby]
  ring

/-- Fractional quadratic lower bound `(16)` on
$\left(\sum_{j \in S} \|x_j\|^2 + \sigma\right) / (y + \sigma)$ for $y, \bar{y} \ge 0$ and
$\sigma > 0$. -/
theorem normSq_div_add_ge {ι : Type*} (S : Finset ι) (x xbar : ι → ℂ)
    {y ybar σ : ℝ} (hy : 0 ≤ y) (hybar : 0 ≤ ybar) (hσ : 0 < σ) :
    ((∑ j ∈ S, ‖x j‖ ^ 2) + σ) / (y + σ) ≥
      (((∑ j ∈ S, ‖xbar j‖ ^ 2) + σ) / (ybar + σ)) *
        (2 * ((∑ j ∈ S, (star (xbar j) * x j).re) + σ) / ((∑ j ∈ S, ‖xbar j‖ ^ 2) + σ) -
          (y + σ) / (ybar + σ)) := by
  set A : ℝ := (∑ j ∈ S, ‖xbar j‖ ^ 2) + σ
  set B : ℝ := ybar + σ
  set Y : ℝ := y + σ
  set X : ℝ := (∑ j ∈ S, ‖x j‖ ^ 2) + σ
  set C : ℝ := (∑ j ∈ S, (star (xbar j) * x j).re) + σ
  have hA : 0 < A := by
    have : 0 ≤ ∑ j ∈ S, ‖xbar j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hB : 0 < B := by linarith
  have hY : 0 < Y := by linarith
  have hsos : 0 ≤ (∑ j ∈ S, ‖(B : ℂ) * x j - (Y : ℂ) * xbar j‖ ^ 2) + σ * (B - Y) ^ 2 := by
    have h1 : 0 ≤ ∑ j ∈ S, ‖(B : ℂ) * x j - (Y : ℂ) * xbar j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ σ * (B - Y) ^ 2 := mul_nonneg (le_of_lt hσ) (sq_nonneg _)
    linarith
  have hexpand :
      (∑ j ∈ S, ‖(B : ℂ) * x j - (Y : ℂ) * xbar j‖ ^ 2) + σ * (B - Y) ^ 2 =
        B ^ 2 * X - 2 * B * Y * C + Y ^ 2 * A := by
    have hterm : ∀ j ∈ S,
        ‖(B : ℂ) * x j - (Y : ℂ) * xbar j‖ ^ 2 =
          B ^ 2 * ‖x j‖ ^ 2 - 2 * B * Y * (star (xbar j) * x j).re + Y ^ 2 * ‖xbar j‖ ^ 2 := by
      intro j _
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal, ← Complex.sq_norm, ← Complex.sq_norm]
      have hre : (((B : ℂ) * x j) * star ((Y : ℂ) * xbar j)).re =
          B * Y * (star (xbar j) * x j).re := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [Complex.star_def] at hre ⊢
      rw [hre]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [A, X, C]
    ring
  rw [ge_iff_le, ← sub_nonneg]
  have hid :
      X / Y - (A / B) * (2 * C / A - Y / B) =
        (B ^ 2 * X - 2 * B * Y * C + Y ^ 2 * A) / (Y * B ^ 2) := by
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hY]
    ring
  rw [hid, ← hexpand]
  exact div_nonneg hsos (by positivity)

/-- Tightness of `(16)` at $(x, y) = (\bar{x}, \bar{y})$. -/
theorem normSq_div_add_self {ι : Type*} (S : Finset ι) (xbar : ι → ℂ)
    {ybar σ : ℝ} (hybar : 0 ≤ ybar) (hσ : 0 < σ) :
    ((∑ j ∈ S, ‖xbar j‖ ^ 2) + σ) / (ybar + σ) =
      (((∑ j ∈ S, ‖xbar j‖ ^ 2) + σ) / (ybar + σ)) *
        (2 * ((∑ j ∈ S, (star (xbar j) * xbar j).re) + σ) / ((∑ j ∈ S, ‖xbar j‖ ^ 2) + σ) -
          (ybar + σ) / (ybar + σ)) := by
  set A : ℝ := (∑ j ∈ S, ‖xbar j‖ ^ 2) + σ
  set B : ℝ := ybar + σ
  have hA : A ≠ 0 := by
    have : 0 ≤ ∑ j ∈ S, ‖xbar j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hB : B ≠ 0 := by linarith
  have hC : (∑ j ∈ S, (star (xbar j) * xbar j).re) + σ = A := by
    dsimp [A]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.star_def, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.sq_norm]
  rw [hC]
  field_simp [hA, hB]
  ring

end ElementaryMajorizations

section BeamformingSurrogate

/-- Rank-one Hermitian outer product $\mathbf{h}^H \mathbf{h} \in \mathbb{C}^{M \times M}$ for a
channel row $\mathbf{h} \in \mathbb{C}^{1 \times M}$, with $(m, m')$-entry
$\overline{\mathbf{h}(m)} \mathbf{h}(m')$. -/
def channelGramMatrix {M : ℕ} (h : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m m' ↦ star (h m) * h m'

lemma channelGramMatrix_def {M : ℕ} (h : Fin M → ℂ) :
    channelGramMatrix h = Matrix.of fun m m' ↦ star (h m) * h m' := by
  unfold channelGramMatrix; rfl

lemma channelGramMatrix_posSemidef {M : ℕ} (h : Fin M → ℂ) :
    (channelGramMatrix h).PosSemidef := by
  simpa [channelGramMatrix, Matrix.vecMulVec, Pi.star_apply] using
    Matrix.posSemidef_vecMulVec_star_self h

lemma inner_toEuclideanLin_channelGramMatrix {M : ℕ} (h : Fin M → ℂ)
    (u v : EuclideanSpace ℂ (Fin M)) :
    ⟪u, (channelGramMatrix h).toEuclideanLin v⟫_ℂ =
      star (channelBeamInner h u) * channelBeamInner h v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, channelBeamInner_def, Finset.mul_sum, Finset.sum_mul, star_sum,
    star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  dsimp [channelGramMatrix]
  ring

lemma re_inner_self_channelGramMatrix {M : ℕ} (h : Fin M → ℂ)
    (w : EuclideanSpace ℂ (Fin M)) :
    (⟪w, (channelGramMatrix h).toEuclideanLin w⟫_ℂ).re = ‖channelBeamInner h w‖ ^ 2 := by
  rw [inner_toEuclideanLin_channelGramMatrix, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.sq_norm]

/-- Channel vector $\mathbf{h}_{k,j}^{(\kappa)} \in \mathbb{C}^M$ representing
$(\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)} \mathbf{w}_j^{(\kappa)}$. -/
noncomputable def channelGramVec {M : ℕ} (h : Fin M → ℂ) (w : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun m ↦ star (h m) * channelBeamInner h w

lemma channelGramVec_apply {M : ℕ} (h : Fin M → ℂ) (w : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    (channelGramVec h w).ofLp m = star (h m) * channelBeamInner h w := by
  unfold channelGramVec; rfl

lemma inner_channelGramVec {M : ℕ} (h : Fin M → ℂ) (wbar w : EuclideanSpace ℂ (Fin M)) :
    ⟪channelGramVec h wbar, w⟫_ℂ = star (channelBeamInner h wbar) * channelBeamInner h w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hL :
      ∑ m : Fin M, w.ofLp m * star (channelGramVec h wbar).ofLp m =
        ∑ m : Fin M, ∑ m' : Fin M,
          (star (h m') * star (wbar.ofLp m')) * (h m * w.ofLp m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change w.ofLp m * star (star (h m) * ∑ m' : Fin M, h m' * wbar.ofLp m') = _
    rw [star_mul, star_sum, Complex.star_def, starRingEnd_self_apply]
    simp only [star_mul, ← Complex.star_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ ↦ by ring
  have hR :
      star (channelBeamInner h wbar) * channelBeamInner h w =
        ∑ m' : Fin M, ∑ m : Fin M,
          (star (h m') * star (wbar.ofLp m')) * (h m * w.ofLp m) := by
    rw [channelBeamInner_def, channelBeamInner_def, star_sum]
    simp only [star_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hL, Finset.sum_comm, hR]

/-- Quadratic coefficient $c_{k,1}^{(\kappa)} = 1 / \alpha_{b,k}^{(\kappa)} -
1 / \beta_{b,k}^{(\kappa)}$ from equation `(13)`. -/
noncomputable def bfCoeffC1 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  1 / interferenceNoise sys wk θk k - 1 / totalPowerNoise sys wk θk k

lemma bfCoeffC1_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    bfCoeffC1 sys wk θk k =
      1 / interferenceNoise sys wk θk k - 1 / totalPowerNoise sys wk θk k := by
  unfold bfCoeffC1; rfl

lemma bfCoeffC1_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ bfCoeffC1 sys wk θk k := by
  unfold bfCoeffC1
  have hα := interferenceNoise_pos hσ wk θk k
  have hβ := totalPowerNoise_pos hσ wk θk k
  have hle := interferenceNoise_le_totalPowerNoise sys wk θk k
  have : 1 / totalPowerNoise sys wk θk k ≤ 1 / interferenceNoise sys wk θk k :=
    one_div_le_one_div_of_le hα hle
  linarith

/-- Linear coefficient $\mathbf{b}_{k,k}^{(\kappa)} =
(\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)} \mathbf{w}_k^{(\kappa)} /
\alpha_{b,k}^{(\kappa)}$ from equation `(13)`. -/
noncomputable def bfCoeffB1 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  ((1 / interferenceNoise sys wk θk k : ℝ) : ℂ) •
    channelGramVec (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)

lemma bfCoeffB1_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    bfCoeffB1 sys wk θk k =
      ((1 / interferenceNoise sys wk θk k : ℝ) : ℂ) •
        channelGramVec (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k) := by
  unfold bfCoeffB1; rfl

/-- Constant coefficient $a_{k,1}^{(\kappa)} = r_{b,k}^{(\kappa)}(\mathbf{w}^{(\kappa)}) -
g_k(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)}) - \sigma c_{k,1}^{(\kappa)}$
from equation `(13)`. -/
noncomputable def bfCoeffA1 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  lblRate sys wk θk k - sinr sys wk θk k - sys.σ * bfCoeffC1 sys wk θk k

/-- Lower-bounding concave quadratic approximation `(13)` of
$r_{b,k}^{(\kappa)}(\mathbf{w}) = r_k(\mathbf{w}, \boldsymbol{\theta}^{(\kappa)})$. -/
theorem lblRate_ge_bfQuadLower {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    lblRate sys w θk k ≥
      bfCoeffA1 sys wk θk k + 2 * (⟪bfCoeffB1 sys wk θk k, w k⟫_ℂ).re -
        bfCoeffC1 sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2 := by
  have hα := interferenceNoise_pos hσ w θk k
  have hαbar := interferenceNoise_pos hσ wk θk k
  have hlog := log_one_add_normSq_div_ge
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w k))
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)) hα hαbar
  have hb : (⟪bfCoeffB1 sys wk θk k, w k⟫_ℂ).re =
      (1 / interferenceNoise sys wk θk k) *
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w k)).re := by
    simp [bfCoeffB1, inner_smul_left, inner_channelGramVec]
  have hβbar : interferenceNoise sys wk θk k +
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)‖ ^ 2 =
      totalPowerNoise sys wk θk k :=
    (totalPowerNoise_eq_interferenceNoise_add sys wk θk k).symm
  have hβ : ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w k)‖ ^ 2 +
      interferenceNoise sys w θk k =
      (∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) +
        sys.σ := by
    rw [add_comm, ← totalPowerNoise_eq_interferenceNoise_add, totalPowerNoise_def]
  rw [lblRate_def, bfCoeffA1, lblRate_def, sinr_def, sinr_def, bfCoeffC1, hb]
  rw [hβbar, hβ] at hlog
  ring_nf at hlog ⊢
  linarith

/-- Tightness of `(13)` at $\mathbf{w} = \mathbf{w}^{(\kappa)}$. -/
theorem lblRate_eq_bfQuadLower_self {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    lblRate sys wk θk k =
      bfCoeffA1 sys wk θk k + 2 * (⟪bfCoeffB1 sys wk θk k, wk k⟫_ℂ).re -
        bfCoeffC1 sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2 := by
  have hαbar := interferenceNoise_pos hσ wk θk k
  have hlog := log_one_add_normSq_div_self
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)) hαbar
  have hb : (⟪bfCoeffB1 sys wk θk k, wk k⟫_ℂ).re =
      (1 / interferenceNoise sys wk θk k) *
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)).re := by
    simp [bfCoeffB1, inner_smul_left, inner_channelGramVec]
  have hβbar : interferenceNoise sys wk θk k +
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)‖ ^ 2 =
      totalPowerNoise sys wk θk k :=
    (totalPowerNoise_eq_interferenceNoise_add sys wk θk k).symm
  have hβ : ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk k)‖ ^ 2 +
      interferenceNoise sys wk θk k =
      (∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2) +
        sys.σ := by
    rw [add_comm, ← totalPowerNoise_eq_interferenceNoise_add, totalPowerNoise_def]
  rw [lblRate_def, bfCoeffA1, lblRate_def, sinr_def, bfCoeffC1, hb]
  rw [hβbar, hβ] at hlog
  ring_nf at hlog ⊢
  linarith

/-- Quadratic coefficient $c_{k,2}^{(\kappa)} = \frac{a \alpha_{b,k}^{(\kappa)}}{
(\beta_{b,k}^{(\kappa)})^2 \sqrt{\upsilon_{b,k}^{(\kappa)}}}$ from equation `(17)`. -/
noncomputable def bfCoeffC2 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  sys.a * interferenceNoise sys wk θk k /
    (totalPowerNoise sys wk θk k ^ 2 * Real.sqrt (dispersion sys wk θk k))

lemma bfCoeffC2_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ bfCoeffC2 sys wk θk k := by
  unfold bfCoeffC2
  have hα := interferenceNoise_pos hσ wk θk k
  have hβ := totalPowerNoise_pos hσ wk θk k
  have hv := Real.sqrt_nonneg (dispersion sys wk θk k)
  positivity

/-- Linear coefficient $\mathbf{b}_{k,j}^{(\kappa)} = \frac{a}{\beta_{b,k}^{(\kappa)}
\sqrt{\upsilon_{b,k}^{(\kappa)}}} (\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)}
\mathbf{w}_j^{(\kappa)}$ for $j \neq k$ from equation `(17)`. -/
noncomputable def bfCoeffB2 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  ((sys.a / (totalPowerNoise sys wk θk k * Real.sqrt (dispersion sys wk θk k)) : ℝ) : ℂ) •
    channelGramVec (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)

lemma bfCoeffB2_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) :
    bfCoeffB2 sys wk θk k j =
      ((sys.a / (totalPowerNoise sys wk θk k * Real.sqrt (dispersion sys wk θk k)) : ℝ) : ℂ) •
        channelGramVec (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j) := by
  unfold bfCoeffB2; rfl

/-- Constant coefficient $a_{k,2}^{(\kappa)}$ from equation `(17)`, with the
factor $a$ restored on the $\sigma$ term so that $a\sqrt{\upsilon_{b,k}^{(\kappa)}(\mathbf{w})}$
is bounded tightly at $\mathbf{w} = \mathbf{w}^{(\kappa)}$. -/
noncomputable def bfCoeffA2 {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  sys.a * (Real.sqrt (dispersion sys wk θk k) / 2) * (1 + 2 / dispersion sys wk θk k) +
    sys.a * sys.σ * (interferenceNoise sys wk θk k /
      (totalPowerNoise sys wk θk k * Real.sqrt (dispersion sys wk θk k))) *
      (-2 / interferenceNoise sys wk θk k + 1 / totalPowerNoise sys wk θk k)

lemma bfCoeffA2_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    bfCoeffA2 sys wk θk k =
      sys.a * (Real.sqrt (dispersion sys wk θk k) / 2) * (1 + 2 / dispersion sys wk θk k) +
        sys.a * sys.σ * (interferenceNoise sys wk θk k /
          (totalPowerNoise sys wk θk k * Real.sqrt (dispersion sys wk θk k))) *
          (-2 / interferenceNoise sys wk θk k + 1 / totalPowerNoise sys wk θk k) := by
  unfold bfCoeffA2; rfl

/-- Upper-bounding convex quadratic approximation `(17)` of
$a\sqrt{\upsilon_{b,k}^{(\kappa)}(\mathbf{w})}$. -/
theorem a_mul_sqrt_dispersion_le_bfQuadUpper {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wk θk k) :
    sys.a * Real.sqrt (dispersion sys w θk k) ≤
      bfCoeffA2 sys wk θk k -
        2 * ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, w j⟫_ℂ).re +
        bfCoeffC2 sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2 := by
  have h1 := sqrt_le_half_sqrt_mul_one_add_div (dispersion_nonneg hσ w θk k) hv
  rw [dispersion_eq_two_mul_one_sub_div hσ w θk k] at h1 ⊢
  set vbar := dispersion sys wk θk k
  set αbar := interferenceNoise sys wk θk k
  set βbar := totalPowerNoise sys wk θk k
  set α := interferenceNoise sys w θk k
  set β := totalPowerNoise sys w θk k
  have hαbar : 0 < αbar := interferenceNoise_pos hσ wk θk k
  have hβbar : 0 < βbar := totalPowerNoise_pos hσ wk θk k
  have hβ : 0 < β := totalPowerNoise_pos hσ w θk k
  have hsv : 0 < Real.sqrt vbar := Real.sqrt_pos.mpr hv
  have hstep1 : Real.sqrt (2 * (1 - α / β)) ≤
      (Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β) := by
    have heq : (Real.sqrt vbar / 2) * (1 + 2 * (1 - α / β) / vbar) =
        (Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β) := by
      have hvne : vbar ≠ 0 := ne_of_gt hv
      have hsvne : Real.sqrt vbar ≠ 0 := ne_of_gt hsv
      have hβne : β ≠ 0 := ne_of_gt hβ
      have hsqv : Real.sqrt vbar ^ 2 = vbar := Real.sq_sqrt (le_of_lt hv)
      field_simp [hvne, hsvne, hβne]
      rw [hsqv]
      ring
    linarith [h1, heq]
  have hfrac := normSq_div_add_ge (Finset.univ.erase k)
    (fun j ↦ channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j))
    (fun j ↦ channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j))
    (y := ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2)
    (ybar := ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  have hb_sum :
      ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, w j⟫_ℂ).re =
        (sys.a / (βbar * Real.sqrt vbar)) *
          ∑ j ∈ Finset.univ.erase k,
            (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)).re := by
    simp only [bfCoeffB2, inner_smul_left, inner_channelGramVec, Complex.mul_re,
      Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Finset.mul_sum]
    rfl
  have hmul_a : sys.a * Real.sqrt (2 * (1 - α / β)) ≤
      sys.a * ((Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β)) :=
    mul_le_mul_of_nonneg_left hstep1 ha
  have hα_def : α = (∑ j ∈ Finset.univ.erase k,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) + sys.σ :=
    interferenceNoise_def sys w θk k
  have hβ_def : β = (∑ j : Fin K,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) + sys.σ :=
    totalPowerNoise_def sys w θk k
  have hαbar_def : αbar = (∑ j ∈ Finset.univ.erase k,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2) + sys.σ :=
    interferenceNoise_def sys wk θk k
  have hβbar_def : βbar = (∑ j : Fin K,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2) + sys.σ :=
    totalPowerNoise_def sys wk θk k
  rw [← hα_def, ← hβ_def, ← hαbar_def, ← hβbar_def] at hfrac
  have hnonneg_c : 0 ≤ sys.a / Real.sqrt vbar := div_nonneg ha (le_of_lt hsv)
  have hscaled := mul_le_mul_of_nonneg_left hfrac hnonneg_c
  rw [hb_sum]
  dsimp only [vbar, αbar, βbar] at hmul_a hscaled ⊢
  have halg :
      sys.a * ((Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β)) -
        (bfCoeffA2 sys wk θk k -
          2 * ((sys.a / (βbar * Real.sqrt vbar)) *
            ∑ j ∈ Finset.univ.erase k,
              (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
                channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)).re) +
          bfCoeffC2 sys wk θk k *
            ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) =
      (sys.a / Real.sqrt vbar) *
        ((αbar / βbar) *
          (2 * ((∑ j ∈ Finset.univ.erase k,
            (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)).re) + sys.σ) /
            αbar - β / βbar) - α / β) := by
    unfold bfCoeffA2 bfCoeffC2
    have hS : ∑ j : Fin K,
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2 = β - sys.σ := by
      linarith [hβ_def]
    rw [hS]
    dsimp only [vbar, αbar, βbar]
    have hαne : interferenceNoise sys wk θk k ≠ 0 := ne_of_gt hαbar
    have hβne : totalPowerNoise sys wk θk k ≠ 0 := ne_of_gt hβbar
    have hsvne : Real.sqrt (dispersion sys wk θk k) ≠ 0 := ne_of_gt hsv
    have hβ0 : β ≠ 0 := ne_of_gt hβ
    field_simp [hαne, hβne, hsvne, hβ0]
    ring
  dsimp only [vbar, αbar, βbar] at halg
  ring_nf at hmul_a hscaled halg ⊢
  linarith [hmul_a, hscaled, halg]

/-- Tightness of `(17)` at $\mathbf{w} = \mathbf{w}^{(\kappa)}$. -/
theorem a_mul_sqrt_dispersion_eq_bfQuadUpper_self {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wk θk k) :
    sys.a * Real.sqrt (dispersion sys wk θk k) =
      bfCoeffA2 sys wk θk k -
        2 * ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, wk j⟫_ℂ).re +
        bfCoeffC2 sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2 := by
  set vbar := dispersion sys wk θk k
  set αbar := interferenceNoise sys wk θk k
  set βbar := totalPowerNoise sys wk θk k
  have hαbar : 0 < αbar := interferenceNoise_pos hσ wk θk k
  have hβbar : 0 < βbar := totalPowerNoise_pos hσ wk θk k
  have hsv : 0 < Real.sqrt vbar := Real.sqrt_pos.mpr hv
  have hdisp : vbar = 2 * (1 - αbar / βbar) :=
    dispersion_eq_two_mul_one_sub_div hσ wk θk k
  have hsum_self :
      ∑ j ∈ Finset.univ.erase k,
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)).re =
      αbar - sys.σ := by
    have h1 : ∀ j ∈ Finset.univ.erase k,
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)).re =
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2 := by
      intro j _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [Finset.sum_congr rfl h1]
    have hα_def := interferenceNoise_def sys wk θk k
    dsimp [αbar]
    linarith
  have hb_sum :
      ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, wk j⟫_ℂ).re =
        (sys.a / (βbar * Real.sqrt vbar)) * (αbar - sys.σ) := by
    have h0 : ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, wk j⟫_ℂ).re =
        (sys.a / (βbar * Real.sqrt vbar)) *
          ∑ j ∈ Finset.univ.erase k,
            (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)).re := by
      simp only [bfCoeffB2, inner_smul_left, inner_channelGramVec, Complex.mul_re,
        Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Finset.mul_sum]
      rfl
    rw [h0, hsum_self]
  have htot :
      ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2 =
        βbar - sys.σ := by
    have hβ_def := totalPowerNoise_def sys wk θk k
    dsimp [βbar]
    linarith
  have hαne : interferenceNoise sys wk θk k ≠ 0 := ne_of_gt hαbar
  have hβne : totalPowerNoise sys wk θk k ≠ 0 := ne_of_gt hβbar
  have hsvne : Real.sqrt (dispersion sys wk θk k) ≠ 0 := ne_of_gt hsv
  have hvne : dispersion sys wk θk k ≠ 0 := ne_of_gt hv
  unfold bfCoeffA2 bfCoeffC2
  rw [hb_sum, htot]
  dsimp only [vbar, αbar, βbar]
  have hv_sq : Real.sqrt (dispersion sys wk θk k) ^ 2 = dispersion sys wk θk k :=
    Real.sq_sqrt (le_of_lt hv)
  have hdisp_mul : dispersion sys wk θk k * totalPowerNoise sys wk θk k =
      2 * (totalPowerNoise sys wk θk k - interferenceNoise sys wk θk k) := by
    change dispersion sys wk θk k =
      2 * (1 - interferenceNoise sys wk θk k / totalPowerNoise sys wk θk k) at hdisp
    rw [hdisp]
    field_simp [hβne]
  rw [← sub_eq_zero]
  field_simp [hαne, hβne, hsvne, hvne]
  rw [hv_sq]
  calc
    sys.a * (dispersion sys wk θk k * 2 * dispersion sys wk θk k *
        totalPowerNoise sys wk θk k ^ 2 -
      (dispersion sys wk θk k * (dispersion sys wk θk k + 2) *
          totalPowerNoise sys wk θk k ^ 2 +
        2 * dispersion sys wk θk k * sys.σ *
          (-(2 * totalPowerNoise sys wk θk k) + interferenceNoise sys wk θk k) -
        2 ^ 2 * dispersion sys wk θk k * totalPowerNoise sys wk θk k *
          (interferenceNoise sys wk θk k - sys.σ) +
        2 * dispersion sys wk θk k * interferenceNoise sys wk θk k *
          (totalPowerNoise sys wk θk k - sys.σ))) =
      sys.a * dispersion sys wk θk k * totalPowerNoise sys wk θk k *
        (dispersion sys wk θk k * totalPowerNoise sys wk θk k -
          2 * (totalPowerNoise sys wk θk k - interferenceNoise sys wk θk k)) := by
      ring
    _ = Real.sqrt (dispersion sys wk θk k) * 2 * dispersion sys wk θk k *
          totalPowerNoise sys wk θk k ^ 2 * 0 := by
      rw [hdisp_mul]
      ring

/-- Combined constant coefficient $a_k^{(\kappa)} = a_{k,1}^{(\kappa)} - a_{k,2}^{(\kappa)}$
from equation `(18)`. -/
noncomputable def bfCoeffA {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  bfCoeffA1 sys wk θk k - bfCoeffA2 sys wk θk k

/-- Combined quadratic coefficient $c_k^{(\kappa)} = c_{k,1}^{(\kappa)} + c_{k,2}^{(\kappa)}$
from equation `(18)`. -/
noncomputable def bfCoeffC {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  bfCoeffC1 sys wk θk k + bfCoeffC2 sys wk θk k

lemma bfCoeffC_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    bfCoeffC sys wk θk k = bfCoeffC1 sys wk θk k + bfCoeffC2 sys wk θk k := by
  unfold bfCoeffC; rfl

lemma bfCoeffC_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ bfCoeffC sys wk θk k :=
  add_nonneg (bfCoeffC1_nonneg hσ wk θk k) (bfCoeffC2_nonneg hσ ha wk θk k)

/-- Combined linear coefficient $\mathbf{b}_{k,j}^{(\kappa)}$ ($j \in \mathcal{K}$) from
equation `(18)`. -/
noncomputable def bfCoeffBEntry {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  if j = k then bfCoeffB1 sys wk θk k else bfCoeffB2 sys wk θk k j

lemma bfCoeffBEntry_def {K M N : ℕ} (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) :
    bfCoeffBEntry sys wk θk k j =
      if j = k then bfCoeffB1 sys wk θk k else bfCoeffB2 sys wk θk k j := by
  unfold bfCoeffBEntry; rfl

/-- Lower-bounding concave quadratic approximation `(18)` of
$\hat{r}_{b,k}^{(\kappa)}(\mathbf{w})$. -/
theorem fblRate_ge_bfQuadLower {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wk θk k) :
    fblRate sys w θk k ≥
      bfCoeffA sys wk θk k + 2 * ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, w j⟫_ℂ).re -
        bfCoeffC sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2 := by
  have h1 := lblRate_ge_bfQuadLower hσ wk w θk k
  have h2 := a_mul_sqrt_dispersion_le_bfQuadUpper hσ ha wk w θk hv
  have hsum : ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, w j⟫_ℂ).re =
      (⟪bfCoeffB1 sys wk θk k, w k⟫_ℂ).re +
        ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, w j⟫_ℂ).re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [bfCoeffBEntry, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [fblRate_def]
  unfold bfCoeffA bfCoeffC
  rw [hsum]
  linarith

/-- Tightness of `(18)` at $\mathbf{w} = \mathbf{w}^{(\kappa)}$. -/
theorem fblRate_eq_bfQuadLower_self {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wk θk k) :
    fblRate sys wk θk k =
      bfCoeffA sys wk θk k + 2 * ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, wk j⟫_ℂ).re -
        bfCoeffC sys wk θk k *
          ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wk j)‖ ^ 2 := by
  have h1 := lblRate_eq_bfQuadLower_self hσ wk θk k
  have h2 := a_mul_sqrt_dispersion_eq_bfQuadUpper_self hσ wk θk hv
  have hsum : ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, wk j⟫_ℂ).re =
      (⟪bfCoeffB1 sys wk θk k, wk k⟫_ℂ).re +
        ∑ j ∈ Finset.univ.erase k, (⟪bfCoeffB2 sys wk θk k j, wk j⟫_ℂ).re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [bfCoeffBEntry, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [fblRate_def]
  unfold bfCoeffA bfCoeffC
  rw [hsum]
  linarith

/-- Aggregated linear vector $\mathbf{b}_k^{(\kappa)} = \sum_{j=1}^K \gamma_j^{(\kappa)}
\mathbf{b}_{j,k}^{(\kappa)}$ from equation `(19)`. -/
noncomputable def bfTotalLinear {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  ∑ j : Fin K, (iterWeight sys wk θk j : ℂ) • bfCoeffBEntry sys wk θk j k

lemma bfTotalLinear_def {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (k : Fin K) :
    bfTotalLinear sys wk θk k =
      ∑ j : Fin K, (iterWeight sys wk θk j : ℂ) • bfCoeffBEntry sys wk θk j k := by
  unfold bfTotalLinear; rfl

/-- Aggregated Hermitian matrix $\Psi_b^{(\kappa)} = \sum_{j=1}^K \gamma_j^{(\kappa)}
c_j^{(\kappa)} (\mathcal{H}_j^{(\kappa)})^H \mathcal{H}_j^{(\kappa)} \in \mathbb{C}^{M \times M}$
from equation `(19)`. -/
noncomputable def bfMatrixPsi {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ j : Fin K, ((iterWeight sys wk θk j * bfCoeffC sys wk θk j : ℝ) : ℂ) •
    channelGramMatrix (cascadedChannel (sys.hBR j) sys.HBR θk)

lemma bfMatrixPsi_def {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) :
    bfMatrixPsi sys wk θk =
      ∑ j : Fin K, ((iterWeight sys wk θk j * bfCoeffC sys wk θk j : ℝ) : ℂ) •
        channelGramMatrix (cascadedChannel (sys.hBR j) sys.HBR θk) := by
  unfold bfMatrixPsi; rfl

/-- Positive semidefiniteness $0 \preceq \Psi_b^{(\kappa)}$ from Section II-A (`line 500`). -/
theorem bfMatrixPsi_posSemidef {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    (bfMatrixPsi sys wk θk).PosSemidef := by
  unfold bfMatrixPsi
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  have hw : 0 ≤ iterWeight sys wk θk j * bfCoeffC sys wk θk j :=
    mul_nonneg (le_of_lt (iterWeight_pos hr j)) (bfCoeffC_nonneg hσ ha wk θk j)
  have hcw : (0 : ℂ) ≤ ((iterWeight sys wk θk j * bfCoeffC sys wk θk j : ℝ) : ℂ) := by
    exact_mod_cast hw
  exact Matrix.PosSemidef.smul (channelGramMatrix_posSemidef _) hcw

/-- Strict positive definiteness $\Psi_b^{(\kappa)} + \mu I_M \succ 0$ for any $\mu > 0$. -/
theorem bfMatrixPsi_add_smul_one_posDef {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) {μ : ℝ} (hμ : 0 < μ) :
    (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  have hcμ : (0 : ℂ) < (μ : ℂ) := by exact_mod_cast hμ
  rw [add_comm]
  exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul hcμ)
    (bfMatrixPsi_posSemidef hσ ha wk θk hr)

/-- Concave quadratic beamforming surrogate $\hat{f}_b^{(\kappa)}(\mathbf{w}) =
\sum_{k=1}^K \gamma_k^{(\kappa)} a_k^{(\kappa)} + 2\sum_{k=1}^K \Re\langle \mathbf{b}_k^{(\kappa)},
\mathbf{w}_k \rangle - \sum_{k=1}^K \mathbf{w}_k^H \Psi_b^{(\kappa)} \mathbf{w}_k$
from equation `(19)`. -/
noncomputable def bfSurrogateObj {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  (∑ k : Fin K, iterWeight sys wk θk k * bfCoeffA sys wk θk k) +
    2 * (∑ k : Fin K, (⟪bfTotalLinear sys wk θk k, w k⟫_ℂ).re) -
    ∑ k : Fin K, (⟪w k, (bfMatrixPsi sys wk θk).toEuclideanLin (w k)⟫_ℂ).re

private lemma bfSurrogateObj_expand {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) :
    bfSurrogateObj sys wk θk w =
      ∑ k : Fin K, iterWeight sys wk θk k *
        (bfCoeffA sys wk θk k + 2 * ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, w j⟫_ℂ).re -
          bfCoeffC sys wk θk k *
            ∑ j : Fin K,
              ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) := by
  unfold bfSurrogateObj bfTotalLinear bfMatrixPsi
  have hlin :
      ∑ k : Fin K, (⟪∑ j : Fin K, (iterWeight sys wk θk j : ℂ) •
        bfCoeffBEntry sys wk θk j k, w k⟫_ℂ).re =
      ∑ k : Fin K, iterWeight sys wk θk k *
        ∑ j : Fin K, (⟪bfCoeffBEntry sys wk θk k j, w j⟫_ℂ).re := by
    simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hquad :
      ∑ k : Fin K, (⟪w k, (∑ j : Fin K,
        ((iterWeight sys wk θk j * bfCoeffC sys wk θk j : ℝ) : ℂ) •
          channelGramMatrix (cascadedChannel (sys.hBR j) sys.HBR θk)).toEuclideanLin (w k)⟫_ℂ).re =
      ∑ k : Fin K, iterWeight sys wk θk k * (bfCoeffC sys wk θk k *
        ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (w j)‖ ^ 2) := by
    simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : (⟪w j, (((iterWeight sys wk θk k * bfCoeffC sys wk θk k : ℝ) : ℂ) •
        channelGramMatrix (cascadedChannel (sys.hBR k) sys.HBR θk)).toEuclideanLin (w j)⟫_ℂ).re =
        (iterWeight sys wk θk k * bfCoeffC sys wk θk k) *
          (⟪w j, (channelGramMatrix (cascadedChannel (sys.hBR k) sys.HBR θk)).toEuclideanLin
            (w j)⟫_ℂ).re := by
      have hvec : (((iterWeight sys wk θk k * bfCoeffC sys wk θk k : ℝ) : ℂ) •
          channelGramMatrix (cascadedChannel (sys.hBR k) sys.HBR θk)).toEuclideanLin (w j) =
          ((iterWeight sys wk θk k * bfCoeffC sys wk θk k : ℝ) : ℂ) •
            (channelGramMatrix (cascadedChannel (sys.hBR k) sys.HBR θk)).toEuclideanLin (w j) := by
        ext m
        simp [Matrix.toEuclideanLin]
      rw [hvec, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hsmul, re_inner_self_channelGramMatrix]
    ring
  rw [hlin, hquad]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_add]
  ring_nf

/-- Global lower-bound property $\hat{f}^{(\kappa)}(\mathbf{w}, \boldsymbol{\theta}^{(\kappa)})
\ge \hat{f}_b^{(\kappa)}(\mathbf{w})$ from equation `(19)`. -/
theorem weightedSumFblRate_ge_bfSurrogate {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wk θk k) :
    weightedSumFblRate sys wk θk w θk ≥ bfSurrogateObj sys wk θk w := by
  rw [bfSurrogateObj_expand, weightedSumFblRate_def, ge_iff_le]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (fblRate_ge_bfQuadLower hσ ha wk w θk (hv k)) (le_of_lt (iterWeight_pos hr k))

/-- Tightness $\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)}) =
\hat{f}_b^{(\kappa)}(\mathbf{w}^{(\kappa)})$ from equation `(19)`. -/
theorem weightedSumFblRate_eq_bfSurrogate_self {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hv : ∀ k : Fin K, 0 < dispersion sys wk θk k) :
    weightedSumFblRate sys wk θk wk θk = bfSurrogateObj sys wk θk wk := by
  rw [bfSurrogateObj_expand, weightedSumFblRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fblRate_eq_bfQuadLower_self hσ wk θk (hv k)]

end BeamformingSurrogate

section BeamformingOptimality

/-- Closed-form ridge/KKT beamforming vector
$\mathbf{w}_k(\mu) = (\Psi_b^{(\kappa)} + \mu I_M)^{-1} \mathbf{b}_k^{(\kappa)}$
from equation `(20)`. -/
noncomputable def bfRidgeVec {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (μ : ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹.toEuclideanLin
    (bfTotalLinear sys wk θk k)

/-- Closed-form beamforming update `(20)`: uses $\mu = 0$ if
$\sum_k \|(\Psi_b^{(\kappa)})^{-1} \mathbf{b}_k^{(\kappa)}\|^2 \le P$
(when $\Psi_b^{(\kappa)} \succ 0$) and the bisection multiplier $\mu > 0$ otherwise. -/
noncomputable def bfUpdate {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (μ : ℝ) : Fin K → EuclideanSpace ℂ (Fin M) :=
  fun k ↦ bfRidgeVec sys wk θk μ k

lemma bfUpdate_def {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (μ : ℝ) (k : Fin K) :
    bfUpdate sys wk θk μ k = bfRidgeVec sys wk θk μ k := by
  unfold bfUpdate; rfl

lemma bfRidgeVec_linear_eq {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    {μ : ℝ} (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (k : Fin K) :
    (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
      (bfRidgeVec sys wk θk μ k) = bfTotalLinear sys wk θk k := by
  unfold bfRidgeVec
  ext m
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),
    Matrix.one_mulVec]

/-- Exact quadratic completion identity for the KKT optimality of `bfRidgeVec`. -/
theorem bfSurrogateObj_sub_ridge_eq {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    {μ : ℝ} (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef) :
    bfSurrogateObj sys wk θk (bfRidgeVec sys wk θk μ) - bfSurrogateObj sys wk θk w =
      (∑ k : Fin K, (⟪w k - bfRidgeVec sys wk θk μ k,
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
          (w k - bfRidgeVec sys wk θk μ k)⟫_ℂ).re) +
        μ * (∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 - ∑ k : Fin K, ‖w k‖ ^ 2) := by
  set Mmat := bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  set wstar := bfRidgeVec sys wk θk μ
  have hherm : Mmat.IsHermitian := hpos.isHermitian
  have hlin : ∀ k : Fin K, Mmat.toEuclideanLin (wstar k) = bfTotalLinear sys wk θk k :=
    fun k ↦ bfRidgeVec_linear_eq sys wk θk hpos k
  have hM_apply : ∀ u : EuclideanSpace ℂ (Fin M),
      (⟪u, Mmat.toEuclideanLin u⟫_ℂ).re =
        (⟪u, (bfMatrixPsi sys wk θk).toEuclideanLin u⟫_ℂ).re + μ * ‖u‖ ^ 2 := by
    intro u
    have hvec : Mmat.toEuclideanLin u =
        (bfMatrixPsi sys wk θk).toEuclideanLin u + (μ : ℂ) • u := by
      ext m
      simp [Mmat, Matrix.toEuclideanLin, Matrix.smul_mulVec]
    have hself : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hvec, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself]
  have hsymm : ∀ k : Fin K, (⟪w k, Mmat.toEuclideanLin (wstar k)⟫_ℂ).re =
      (⟪wstar k, Mmat.toEuclideanLin (w k)⟫_ℂ).re := by
    intro k
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm
    rw [← hT (w k) (wstar k), ← inner_conj_symm (Mmat.toEuclideanLin (w k)) (wstar k),
      Complex.conj_re]
  have hstar_norm : ∀ k : Fin K, (⟪wstar k, Mmat.toEuclideanLin (wstar k)⟫_ℂ).re =
      (⟪bfTotalLinear sys wk θk k, wstar k⟫_ℂ).re := by
    intro k
    rw [hlin k, ← inner_conj_symm (bfTotalLinear sys wk θk k) (wstar k), Complex.conj_re]
  have hb_w : ∀ k : Fin K, (⟪bfTotalLinear sys wk θk k, w k⟫_ℂ).re =
      (⟪wstar k, Mmat.toEuclideanLin (w k)⟫_ℂ).re := by
    intro k
    rw [← hlin k, ← inner_conj_symm (Mmat.toEuclideanLin (wstar k)) (w k),
      Complex.conj_re, hsymm k]
  have hterm : ∀ k : Fin K,
      (⟪w k - wstar k, Mmat.toEuclideanLin (w k - wstar k)⟫_ℂ).re =
        (⟪w k, (bfMatrixPsi sys wk θk).toEuclideanLin (w k)⟫_ℂ).re + μ * ‖w k‖ ^ 2 -
          2 * (⟪bfTotalLinear sys wk θk k, w k⟫_ℂ).re +
          (⟪wstar k, (bfMatrixPsi sys wk θk).toEuclideanLin (wstar k)⟫_ℂ).re +
          μ * ‖wstar k‖ ^ 2 := by
    intro k
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, hsymm k, hM_apply (w k), hM_apply (wstar k), hb_w k]
    linarith [hstar_norm k, hM_apply (wstar k)]
  unfold bfSurrogateObj
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hstar_eq :
      ∑ k : Fin K, (⟪wstar k, (bfMatrixPsi sys wk θk).toEuclideanLin (wstar k)⟫_ℂ).re +
        μ * ∑ k : Fin K, ‖wstar k‖ ^ 2 =
      ∑ k : Fin K, (⟪bfTotalLinear sys wk θk k, wstar k⟫_ℂ).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (hM_apply (wstar k)).symm.trans (hstar_norm k)
  linarith

/-- Global optimality of `bfRidgeVec` for the quadratic beamforming subproblem `(19)` over all
feasible beamformers $\sum_k \|\mathbf{w}_k\|^2 \le P$, covering both
inactive ($\mu = 0$, $\Psi_b^{(\kappa)} \succ 0$) and active ($\mu > 0$, power equality) cases
from equation `(20)`. -/
theorem bfSurrogate_le_bfRidgeVec {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 = sys.P)
    (hfeas : IsBeamformerFeasible sys w) :
    bfSurrogateObj sys wk θk w ≤ bfSurrogateObj sys wk θk (bfRidgeVec sys wk θk μ) := by
  have hdiff := bfSurrogateObj_sub_ridge_eq sys wk w θk hpos
  have hquad : 0 ≤ ∑ k : Fin K, (⟪w k - bfRidgeVec sys wk θk μ k,
      (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
        (w k - bfRidgeVec sys wk θk μ k)⟫_ℂ).re := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hpsd := hpos.posSemidef.dotProduct_mulVec_nonneg (w k - bfRidgeVec sys wk θk μ k)
    have hre : 0 ≤ (star ((w k - bfRidgeVec sys wk θk μ k).ofLp) ⬝ᵥ
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).mulVec
          ((w k - bfRidgeVec sys wk θk μ k).ofLp)).re := (Complex.nonneg_iff.mp hpsd).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
    simpa [dotProduct_comm] using hre
  have hpow : 0 ≤ μ * (∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 - ∑ k : Fin K, ‖w k‖ ^ 2) := by
    rcases hcomp with rfl | heq
    · simp
    · rw [heq]
      rw [isBeamformerFeasible_iff] at hfeas
      exact mul_nonneg hμ_nonneg (sub_nonneg.mpr hfeas)
  linarith

/-- Strict improvement of `bfRidgeVec` over any distinct feasible beamformer $\mathbf{w} \neq
\mathbf{w}^{(\kappa+1)}$. -/
theorem bfSurrogate_lt_bfRidgeVec_of_ne {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (wk w : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 = sys.P)
    (hfeas : IsBeamformerFeasible sys w)
    (hne : w ≠ bfRidgeVec sys wk θk μ) :
    bfSurrogateObj sys wk θk w < bfSurrogateObj sys wk θk (bfRidgeVec sys wk θk μ) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin K, w k₀ ≠ bfRidgeVec sys wk θk μ k₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hdiff := bfSurrogateObj_sub_ridge_eq sys wk w θk hpos
  have hquad_nonneg : ∀ k : Fin K, 0 ≤ (⟪w k - bfRidgeVec sys wk θk μ k,
      (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
        (w k - bfRidgeVec sys wk θk μ k)⟫_ℂ).re := by
    intro k
    have hpsd := hpos.posSemidef.dotProduct_mulVec_nonneg (w k - bfRidgeVec sys wk θk μ k)
    have hre : 0 ≤ (star ((w k - bfRidgeVec sys wk θk μ k).ofLp) ⬝ᵥ
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).mulVec
          ((w k - bfRidgeVec sys wk θk μ k).ofLp)).re := (Complex.nonneg_iff.mp hpsd).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
    simpa [dotProduct_comm] using hre
  have hquad_pos : 0 < (⟪w k₀ - bfRidgeVec sys wk θk μ k₀,
      (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
        (w k₀ - bfRidgeVec sys wk θk μ k₀)⟫_ℂ).re := by
    have hne0 : (w k₀ - bfRidgeVec sys wk θk μ k₀ : Fin M → ℂ) ≠ 0 := by
      intro h0
      apply hk₀
      ext m
      exact sub_eq_zero.mp (congr_fun h0 m)
    have hpd := hpos.dotProduct_mulVec_pos hne0
    have hre : 0 < (star ((w k₀ - bfRidgeVec sys wk θk μ k₀).ofLp) ⬝ᵥ
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).mulVec
          ((w k₀ - bfRidgeVec sys wk θk μ k₀).ofLp)).re := (Complex.pos_iff.mp hpd).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
    simpa [dotProduct_comm] using hre
  have hsum_pos : 0 < ∑ k : Fin K, (⟪w k - bfRidgeVec sys wk θk μ k,
      (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).toEuclideanLin
        (w k - bfRidgeVec sys wk θk μ k)⟫_ℂ).re :=
    Finset.sum_pos' (fun k _ ↦ hquad_nonneg k) ⟨k₀, Finset.mem_univ k₀, hquad_pos⟩
  have hpow : 0 ≤ μ * (∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 - ∑ k : Fin K, ‖w k‖ ^ 2) := by
    rcases hcomp with rfl | heq
    · simp
    · rw [heq]
      rw [isBeamformerFeasible_iff] at hfeas
      exact mul_nonneg hμ_nonneg (sub_nonneg.mpr hfeas)
  linarith

/-- Beamforming iteration monotonicity `(10)`:
$\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa)}) \ge
\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)})$. -/
theorem beamforming_step_nondecreasing {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wk θk k)
    (hfeas_wk : IsBeamformerFeasible sys wk)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfUpdate sys wk θk μ k‖ ^ 2 = sys.P) :
    weightedSumFblRate sys wk θk wk θk ≤
      weightedSumFblRate sys wk θk (bfUpdate sys wk θk μ) θk := by
  have h1 := weightedSumFblRate_eq_bfSurrogate_self hσ wk θk hv
  have h2 := bfSurrogate_le_bfRidgeVec wk wk θk hμ_nonneg hpos hcomp hfeas_wk
  have h3 := weightedSumFblRate_ge_bfSurrogate hσ ha wk (bfUpdate sys wk θk μ) θk hr hv
  unfold bfUpdate at h3 ⊢
  linarith

/-- Strict beamforming ascent `(10)` whenever $\mathbf{w}^{(\kappa+1)} \neq
\mathbf{w}^{(\kappa)}$. -/
theorem beamforming_step_strict_ascent {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wk θk k)
    (hfeas_wk : IsBeamformerFeasible sys wk)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfUpdate sys wk θk μ k‖ ^ 2 = sys.P)
    (hne : bfUpdate sys wk θk μ ≠ wk) :
    weightedSumFblRate sys wk θk wk θk <
      weightedSumFblRate sys wk θk (bfUpdate sys wk θk μ) θk := by
  have h1 := weightedSumFblRate_eq_bfSurrogate_self hσ wk θk hv
  have h2 := bfSurrogate_lt_bfRidgeVec_of_ne wk wk θk hμ_nonneg hpos hcomp hfeas_wk hne.symm
  have h3 := weightedSumFblRate_ge_bfSurrogate hσ ha wk (bfUpdate sys wk θk μ) θk hr hv
  unfold bfUpdate at h3 ⊢
  linarith

private lemma continuousOn_inv_add_smul_one {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) :
    ContinuousOn (fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) (Set.Ioi 0) := by
  have hcont : Continuous fun μ : ℝ ↦ A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hdet_ne : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).det ≠ 0 := by
    intro μ hμ
    have hcμ : (0 : ℂ) < (μ : ℂ) := by exact_mod_cast hμ
    have hpos : (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
      rw [add_comm]
      exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul hcμ) hA
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  have hdet_inv : ContinuousOn
      (fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).det⁻¹) (Set.Ioi 0) :=
    (Continuous.matrix_det hcont).continuousOn.inv₀ hdet_ne
  have hadj : ContinuousOn
      (fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).adjugate) (Set.Ioi 0) :=
    (Continuous.matrix_adjugate hcont).continuousOn
  have heq : Set.EqOn
      ((fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).det⁻¹) •
        (fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).adjugate))
      (fun μ : ℝ ↦ (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹)
      (Set.Ioi 0) := by
    intro μ hμ
    dsimp only [Pi.smul_apply]
    have hunit : IsUnit (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).det :=
      isUnit_iff_ne_zero.mpr (hdet_ne μ hμ)
    rw [Matrix.nonsing_inv_apply _ hunit]
    simp
  exact (hdet_inv.smul hadj).congr heq.symm

private lemma continuousOn_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (T : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of total ridge-beamforming power $\mu \mapsto \sum_k \|(\Psi_b^{(\kappa)} +
\mu I_M)^{-1} \mathbf{b}_k^{(\kappa)}\|^2$ on $(0, \infty)$ for bisection `(21)`. -/
theorem continuousOn_bfRidgeVec_power {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    ContinuousOn (fun μ : ℝ ↦ ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2) (Set.Ioi 0) := by
  have hinv := continuousOn_inv_add_smul_one (bfMatrixPsi sys wk θk)
    (bfMatrixPsi_posSemidef hσ ha wk θk hr)
  refine continuousOn_sum_aux Finset.univ _ _ fun k _ ↦ ?_
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  have hvec : ContinuousOn
      (fun μ : ℝ ↦ fun m : Fin M ↦
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹.mulVec
          (bfTotalLinear sys wk θk k).ofLp m)
      (Set.Ioi 0) := by
    refine continuousOn_pi.mpr fun m ↦ ?_
    change ContinuousOn (fun μ : ℝ ↦ ∑ m' : Fin M,
      (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ m m' *
        (bfTotalLinear sys wk θk k).ofLp m') (Set.Ioi 0)
    refine continuousOn_sum_aux Finset.univ _ _ fun m' _ ↦ ?_
    have hentry : ContinuousOn
        (fun μ : ℝ ↦ (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ m m')
        (Set.Ioi 0) :=
      (Continuous.matrix_elem continuous_id m m').comp_continuousOn hinv
    exact hentry.mul continuousOn_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℂ)).comp_continuousOn hvec

/-- Spectral power upper bound
$\|(\Psi_b^{(\kappa)} + \mu I_M)^{-1} \mathbf{b}_k^{(\kappa)}\| \le \mu^{-1}
\|\mathbf{b}_k^{(\kappa)}\|$ for $\mu > 0$. -/
theorem norm_bfRidgeVec_le {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    ‖bfRidgeVec sys wk θk μ k‖ ≤ ‖bfTotalLinear sys wk θk k‖ / μ := by
  set Mmat := bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  set x := bfRidgeVec sys wk θk μ k
  have hpos : Mmat.PosDef := bfMatrixPsi_add_smul_one_posDef hσ ha wk θk hr hμ
  have hlin : Mmat.toEuclideanLin x = bfTotalLinear sys wk θk k :=
    bfRidgeVec_linear_eq sys wk θk hpos k
  have hM_apply :
      (⟪x, Mmat.toEuclideanLin x⟫_ℂ).re =
        (⟪x, (bfMatrixPsi sys wk θk).toEuclideanLin x⟫_ℂ).re + μ * ‖x‖ ^ 2 := by
    have hvec : Mmat.toEuclideanLin x =
        (bfMatrixPsi sys wk θk).toEuclideanLin x + (μ : ℂ) • x := by
      ext m
      simp [Mmat, Matrix.toEuclideanLin, Matrix.smul_mulVec]
    have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hvec, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself]
  have hpsd : 0 ≤ (⟪x, (bfMatrixPsi sys wk θk).toEuclideanLin x⟫_ℂ).re := by
    have hp := (bfMatrixPsi_posSemidef hσ ha wk θk hr).dotProduct_mulVec_nonneg x
    have hre : 0 ≤ (star x.ofLp ⬝ᵥ (bfMatrixPsi sys wk θk).mulVec x.ofLp).re :=
      (Complex.nonneg_iff.mp hp).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
    simpa [dotProduct_comm] using hre
  have hinner_le : (⟪x, bfTotalLinear sys wk θk k⟫_ℂ).re ≤ ‖x‖ * ‖bfTotalLinear sys wk θk k‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm x (bfTotalLinear sys wk θk k))
  have hinner_eq : (⟪x, Mmat.toEuclideanLin x⟫_ℂ).re = (⟪x, bfTotalLinear sys wk θk k⟫_ℂ).re := by
    rw [hlin]
  have hmu_sq : μ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖bfTotalLinear sys wk θk k‖ := by
    linarith [hM_apply, hpsd, hinner_le, hinner_eq]
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]
    exact div_nonneg (norm_nonneg _) (le_of_lt hμ)
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    rw [le_div_iff₀ hμ]
    nlinarith

/-- Existence of a bisection multiplier $\mu > 0$ satisfying $\sum_{k=1}^K \|(\Psi_b^{(\kappa)}
+ \mu I_M)^{-1} \mathbf{b}_k^{(\kappa)}\|^2 = P$ whenever at some $\mu_0 > 0$ the ridge power
exceeds $P > 0$, formalizing equation `(20)`–`(21)`. -/
theorem exists_bisection_multiplier {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a) (hP : 0 < sys.P)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hgt : sys.P ≤ ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ₀ k‖ ^ 2) :
    ∃ μ > 0, ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2 = sys.P := by
  set B : ℝ := ∑ k : Fin K, ‖bfTotalLinear sys wk θk k‖ ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set μ₁ : ℝ := max (μ₀ + 1) (Real.sqrt (B / sys.P) + 1)
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hμ₀_le_μ₁ : μ₀ ≤ μ₁ := le_trans (by linarith) (le_max_left _ _)
  have hsq : Real.sqrt (B / sys.P) < μ₁ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hB_le : B / sys.P < μ₁ ^ 2 := by
    have hsq2 : (Real.sqrt (B / sys.P)) ^ 2 = B / sys.P :=
      Real.sq_sqrt (div_nonneg hB (le_of_lt hP))
    rw [← hsq2]
    exact pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) two_ne_zero
  have hpow₁ : ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ₁ k‖ ^ 2 ≤ sys.P := by
    have hterm : ∀ k : Fin K, ‖bfRidgeVec sys wk θk μ₁ k‖ ^ 2 ≤
        ‖bfTotalLinear sys wk θk k‖ ^ 2 / μ₁ ^ 2 := by
      intro k
      have hk := norm_bfRidgeVec_le hσ ha wk θk hr hμ₁_pos k
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hk 2
    calc
      ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ₁ k‖ ^ 2
          ≤ ∑ k : Fin K, ‖bfTotalLinear sys wk θk k‖ ^ 2 / μ₁ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = B / μ₁ ^ 2 := by rw [← Finset.sum_div]
      _ ≤ sys.P := by
            rw [div_le_iff₀ (pow_pos hμ₁_pos 2)]
            have hmul := (div_lt_iff₀ hP).mp hB_le
            linarith
  have hcont : ContinuousOn (fun μ : ℝ ↦ ∑ k : Fin K, ‖bfRidgeVec sys wk θk μ k‖ ^ 2)
      (Set.Icc μ₀ μ₁) :=
    (continuousOn_bfRidgeVec_power hσ ha wk θk hr).mono fun μ hμ ↦
      lt_of_lt_of_le hμ₀ hμ.1
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc' hμ₀_le_μ₁ hcont ⟨hpow₁, hgt⟩
  exact ⟨μ, lt_of_lt_of_le hμ₀ hμ_mem.1, hμ_eq⟩

end BeamformingOptimality

end Papers.arxiv_2207_11444

end
