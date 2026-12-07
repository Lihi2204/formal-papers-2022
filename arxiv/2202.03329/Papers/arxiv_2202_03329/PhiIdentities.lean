module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.NuSeries
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import TauCeti.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Analytic Identities and Derivatives for the Mock Theta Function $\phi$

This module formalizes in Lean under standard Lean axioms the bivariate analytic $q$-series
identities for $B_\phi(z; q)$, $A_\phi(z; q)$, and $D_\phi(z; q)$, their specializations at
$z = \pm 1$ relating to Ramanujan's third-order mock theta function $\phi(q)$, and the derivative
formula at $z = 1$ expressing $\left.\frac{\partial}{\partial z}\right|_{z=1}
(A_\phi(z; q) + B_\phi(-z^{-1}; q)) = F_1(q) - F_2(q)$.

## Main declarations

- **Bivariate $B_\phi$ transformation**: `bPhiBivarSeries_eq_tsum_div`, `bPhiBivarSeries_neg_inv`,
  `bPhiBivarSeries_neg_one_eq_mockThetaPhi`.
- **Theta expansion of $D_\phi$**: `dPhiBivarSeries_eq_theta`.
- **Fundamental bivariate identity and specialization**:
  `aPhiBivarSeries_add_bPhiBivarSeries_neg_inv_eq_dPhiBivarSeries`, `aPhiBivarSeries_one_eq`.
- **Derivative at $z = 1$**: `hasDerivAt_dPhiBivarSeries_one`,
  `hasDerivAt_aPhi_add_bPhi_neg_inv_one`.

## Source correspondence

`main.tex` (`arXiv:2202.03329v2`), Section 5
(, lines 555, 562, 570, 587, 631--645): identity `\eqref{eqn_bphiid}`,
$B_\phi(-1; q) = \phi(q)$, `\eqref{phi_ABCD}`, the bivariate identity
$A_\phi(z; q) + B_\phi(-z^{-1}; q) = D_\phi(z; q)$, the Jacobi triple product rewrite of
$D_\phi(z; q)$, and the derivative identity `\eqref{eqn_ddAB1Phi}` in Theorem 5.1.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Topology

namespace Papers.arxiv_2202_03329

open Complex Filter MeasureTheory Metric Real TauCeti

/-! ### Part 1: Bivariate $B_\phi$ Transformation and Specialization to $\phi(q)$ -/

private lemma nsq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma norm_bPhiL_term_le {q w : ℂ} {r : ℝ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ ≤ r) (n : ℕ) :
    ‖w ^ n * q ^ (2 * n + 1) * qPochhammer q (q ^ 2) n‖ ≤
      ‖q‖ * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) * r ^ n := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hwq
  have h1 : w ^ n * q ^ (2 * n + 1) = q * (w * q ^ 2) ^ n := by ring
  rw [h1, norm_mul, norm_mul, norm_pow]
  have h2 := QCalculus.norm_qPochhammer_le_exp q (nsq_lt_one hq) n
  have h3 : ‖w * q ^ 2‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hwq n
  calc
    ‖q‖ * ‖w * q ^ 2‖ ^ n * ‖qPochhammer q (q ^ 2) n‖
      ≤ ‖q‖ * r ^ n * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) := by gcongr
    _ = ‖q‖ * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) * r ^ n := by ring

private lemma summable_bPhiL {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ w ^ n * q ^ (2 * n + 1) * qPochhammer q (q ^ 2) n :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hwq).mul_left _)
    (norm_bPhiL_term_le hq le_rfl)

private lemma norm_bPhiR_term_le {q w : ℂ} {r : ℝ} (hq : ‖q‖ < 1) (hr1 : r < 1)
    (hwq : ‖w * q ^ 2‖ ≤ r) (n : ℕ) :
    ‖(-w) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (w * q ^ 2) (q ^ 2) (n + 1)‖ ≤
      (‖q‖ / qPochhammerInf r ‖q ^ 2‖) * r ^ n := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hwq
  obtain ⟨hc0, hc_le⟩ := norm_qP_ge hr0 hr1 (nsq_lt_one hq) hwq (n + 1)
  have hnum : (-w) ^ n * q ^ ((n + 1) ^ 2) = (-1 : ℂ) ^ n * (w * q ^ 2) ^ n * q ^ (n ^ 2 + 1) := by
    rw [show (n + 1) ^ 2 = 2 * n + (n ^ 2 + 1) by ring, pow_add, mul_pow, ← pow_mul,
      neg_eq_neg_one_mul, mul_pow]; ring
  rw [norm_div, hnum, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, pow_succ]
  have hqpow : ‖q‖ ^ (n ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hrpow : ‖w * q ^ 2‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hwq n
  have hnum_le : ‖w * q ^ 2‖ ^ n * (‖q‖ ^ (n ^ 2) * ‖q‖) ≤ ‖q‖ * r ^ n := by
    calc ‖w * q ^ 2‖ ^ n * (‖q‖ ^ (n ^ 2) * ‖q‖) ≤ r ^ n * (1 * ‖q‖) := by gcongr
      _ = ‖q‖ * r ^ n := by ring
  exact (div_le_div₀ (by positivity) hnum_le hc0 hc_le).trans_eq (mul_div_right_comm _ _ _)

private lemma summable_bPhiR {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦
      (-w) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (w * q ^ 2) (q ^ 2) (n + 1) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hwq).mul_left _)
    (norm_bPhiR_term_le hq hwq le_rfl)

private lemma norm_tsum_le_geom {f : ℕ → ℂ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ n : ℕ, ‖f n‖ ≤ C * r ^ n) : ‖∑' n : ℕ, f n‖ ≤ C * (1 - r)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hs := Summable.of_norm_bounded hg hb
  exact (norm_tsum_le_tsum_norm hs.norm).trans <|
    (hs.norm.tsum_le_tsum hb hg).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1])

private lemma bPhiL_qdiff {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ < 1) :
    (1 - w * q ^ 2) * (∑' n : ℕ, w ^ n * q ^ (2 * n + 1) * qPochhammer q (q ^ 2) n) =
      q - w * q ^ 3 *
        (∑' n : ℕ, (w * q ^ 2) ^ n * q ^ (2 * n + 1) * qPochhammer q (q ^ 2) n) := by
  have hs1 := summable_bPhiL hq hwq
  have hwq2 : ‖w * q ^ 2 * q ^ 2‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nsq_lt_one hq).le).trans_lt hwq
  have hs2 := summable_bPhiL hq hwq2
  have hsplit := hs1.tsum_eq_zero_add
  simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, qPochhammer_zero, mul_one] at hsplit
  have hterm : ∀ m : ℕ,
      w ^ (m + 1) * q ^ (2 * (m + 1) + 1) * qPochhammer q (q ^ 2) (m + 1) =
        w * q ^ 2 * (w ^ m * q ^ (2 * m + 1) * qPochhammer q (q ^ 2) m) -
          w * q ^ 3 * ((w * q ^ 2) ^ m * q ^ (2 * m + 1) * qPochhammer q (q ^ 2) m) := fun m ↦ by
    rw [qPochhammer_succ, show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul, ← pow_succ'],
      show w ^ (m + 1) * q ^ (2 * (m + 1) + 1) = w * q ^ 2 * (w ^ m * q ^ (2 * m + 1)) by ring,
      show (w * q ^ 2) ^ m = w ^ m * q ^ (2 * m) by rw [mul_pow, ← pow_mul]]; ring
  rw [tsum_congr hterm, (hs1.mul_left (w * q ^ 2)).tsum_sub (hs2.mul_left (w * q ^ 3)),
    tsum_mul_left, tsum_mul_left] at hsplit
  linear_combination hsplit

private lemma bPhiR_qdiff {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ < 1) :
    (1 - w * q ^ 2) *
        (∑' n : ℕ, (-w) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (w * q ^ 2) (q ^ 2) (n + 1)) =
      q - w * q ^ 3 *
        (∑' n : ℕ, (-(w * q ^ 2)) ^ n * q ^ ((n + 1) ^ 2) /
          qPochhammer (w * q ^ 2 * q ^ 2) (q ^ 2) (n + 1)) := by
  have hsplit := (summable_bPhiR hq hwq).tsum_eq_zero_add
  simp only [pow_zero, one_mul, zero_add, one_pow, pow_one, qPochhammer_one] at hsplit
  have hne : 1 - w * q ^ 2 ≠ 0 := one_sub_ne_zero hwq
  rw [hsplit, mul_add, mul_div_cancel₀ _ hne, ← tsum_mul_left]
  have hterm : ∀ m : ℕ,
      (1 - w * q ^ 2) * ((-w) ^ (m + 1) * q ^ ((m + 1 + 1) ^ 2) /
          qPochhammer (w * q ^ 2) (q ^ 2) (m + 1 + 1)) =
        -(w * q ^ 3) * ((-(w * q ^ 2)) ^ m * q ^ ((m + 1) ^ 2) /
          qPochhammer (w * q ^ 2 * q ^ 2) (q ^ 2) (m + 1)) := fun m ↦ by
    rw [qPochhammer_succ_left (w * q ^ 2) (q ^ 2) (m + 1), mul_div_assoc',
      mul_div_mul_left _ _ hne, mul_div_assoc']
    congr 1
    rw [show (-(w * q ^ 2)) ^ m = (-w) ^ m * q ^ (2 * m) by rw [← neg_mul, mul_pow, ← pow_mul],
      show (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (2 * m + 3) by ring, pow_add, pow_succ]; ring
  rw [tsum_congr hterm, tsum_mul_left]; ring

/-- Bivariate $q$-series transformation expressing `bPhiBivarSeries w q` as a ratio series with
denominators `(w * q ^ 2; q ^ 2)_{n+1}` for `‖q‖ < 1` and `‖w * q ^ 2‖ < 1`. -/
theorem bPhiBivarSeries_eq_tsum_div {q w : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q ^ 2‖ < 1) :
    bPhiBivarSeries w q =
      1 + ∑' n : ℕ, (-w) ^ n * q ^ ((n + 1) ^ 2) /
        TauCeti.qPochhammer (w * q ^ 2) (q ^ 2) (n + 1) := by
  rw [bPhiBivarSeries_def]; congr 1
  let L : ℂ → ℂ := fun u ↦ ∑' n : ℕ, u ^ n * q ^ (2 * n + 1) * qPochhammer q (q ^ 2) n
  let R : ℂ → ℂ := fun u ↦
    ∑' n : ℕ, (-u) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (u * q ^ 2) (q ^ 2) (n + 1)
  let Δ : ℂ → ℂ := fun u ↦ L u - R u
  have hq2 := nsq_lt_one hq
  have hstep : ∀ u : ℂ, ‖u * q ^ 2‖ < 1 → (1 - u * q ^ 2) * Δ u = -u * q ^ 3 * Δ (u * q ^ 2) :=
    fun u hu ↦ by dsimp only [Δ, L, R]; linear_combination bPhiL_qdiff hq hu - bPhiR_qdiff hq hu
  have hiter : ∀ (N : ℕ) (u : ℂ), ‖u * q ^ 2‖ < 1 →
      qPochhammer (u * q ^ 2) (q ^ 2) N * Δ u =
        (-u) ^ N * q ^ (N ^ 2 + 2 * N) * Δ (u * (q ^ 2) ^ N) := by
    intro N; induction N with
    | zero => intro u _; simp [qPochhammer_zero]
    | succ N ih =>
      intro u hu
      have hu2 : ‖u * q ^ 2 * q ^ 2‖ < 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hq2.le).trans_lt hu
      rw [qPochhammer_succ_left,
        show (1 - u * q ^ 2) * qPochhammer (u * q ^ 2 * q ^ 2) (q ^ 2) N * Δ u =
          qPochhammer (u * q ^ 2 * q ^ 2) (q ^ 2) N * ((1 - u * q ^ 2) * Δ u) by ring,
        hstep u hu,
        show qPochhammer (u * q ^ 2 * q ^ 2) (q ^ 2) N * (-u * q ^ 3 * Δ (u * q ^ 2)) =
          -u * q ^ 3 * (qPochhammer (u * q ^ 2 * q ^ 2) (q ^ 2) N * Δ (u * q ^ 2)) by ring,
        ih (u * q ^ 2) hu2,
        show u * q ^ 2 * (q ^ 2) ^ N = u * (q ^ 2) ^ (N + 1) by rw [pow_succ']; ring,
        show (-(u * q ^ 2)) ^ N = (-u) ^ N * q ^ (2 * N) by rw [← neg_mul, mul_pow, ← pow_mul],
        show (N + 1) ^ 2 + 2 * (N + 1) = (N ^ 2 + 2 * N) + (2 * N + 3) by ring, pow_add, pow_succ]
      ring
  set r := ‖w * q ^ 2‖; have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 : 0 < qPochhammerInf r ‖q ^ 2‖ := (norm_qP_ge hr0 hwq hq2 le_rfl 0).1
  set M := (‖q‖ * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) + ‖q‖ / qPochhammerInf r ‖q ^ 2‖) * (1 - r)⁻¹
  have hbd : ∀ N : ℕ, qPochhammerInf r ‖q ^ 2‖ * ‖Δ w‖ ≤ M * r ^ N := fun N ↦ by
    have hleN : ‖w * (q ^ 2) ^ N * q ^ 2‖ ≤ r := by
      rw [show w * (q ^ 2) ^ N * q ^ 2 = (w * q ^ 2) * (q ^ 2) ^ N by ring]
      exact nrm_mul_pow_le hq2 (w * q ^ 2) N
    have hΔN : ‖Δ (w * (q ^ 2) ^ N)‖ ≤ M := (norm_sub_le _ _).trans <|
      (add_le_add (norm_tsum_le_geom hr0 hwq (norm_bPhiL_term_le hq hleN))
        (norm_tsum_le_geom hr0 hwq (norm_bPhiR_term_le hq hwq hleN))).trans_eq (by ring)
    have hpow : ‖(-w) ^ N * q ^ (N ^ 2 + 2 * N)‖ ≤ r ^ N := by
      rw [show (-w) ^ N * q ^ (N ^ 2 + 2 * N) = (-1 : ℂ) ^ N * (w * q ^ 2) ^ N * q ^ (N ^ 2) by
          rw [pow_add, mul_pow, ← pow_mul, neg_eq_neg_one_mul, mul_pow]; ring,
        norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg hr0 N) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 := congrArg norm (hiter N w hwq); rw [norm_mul, norm_mul] at h1
    exact ((mul_le_mul_of_nonneg_right (norm_qP_ge hr0 hwq hq2 le_rfl N).2 (norm_nonneg _)).trans_eq
      h1).trans ((mul_le_mul hpow hΔN (norm_nonneg _) (pow_nonneg hr0 N)).trans_eq (mul_comm _ _))
  have ht : Tendsto (fun N : ℕ ↦ M * r ^ N) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hwq)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right (ge_of_tendsto' ht hbd) hc0))

/-- Specialization of `bPhiBivarSeries_eq_tsum_div` at `w = -z⁻¹`. -/
theorem bPhiBivarSeries_neg_inv {q z : ℂ} (hq : ‖q‖ < 1) (_hz : z ≠ 0)
    (hzq : ‖z⁻¹ * q ^ 2‖ < 1) :
    bPhiBivarSeries (-z⁻¹) q =
      1 + ∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) /
        TauCeti.qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (n + 1) := by
  have hwq : ‖(-z⁻¹) * q ^ 2‖ < 1 := by rwa [neg_mul, norm_neg]
  simpa only [neg_neg] using bPhiBivarSeries_eq_tsum_div hq hwq

/-- Specialization $B_\phi(-1; q) = \phi(q)$ for `‖q‖ < 1`. -/
theorem bPhiBivarSeries_neg_one_eq_mockThetaPhi {q : ℂ} (hq : ‖q‖ < 1) :
    bPhiBivarSeries (-1) q = mockThetaPhi q := by
  have hwq : ‖(-1 : ℂ) * q ^ 2‖ < 1 := by rw [neg_one_mul, norm_neg]; exact nsq_lt_one hq
  rw [bPhiBivarSeries_eq_tsum_div hq hwq, mockThetaPhi_def]
  have hs : Summable fun k : ℕ ↦ q ^ (k ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) k := by
    rw [← summable_nat_add_iff 1]
    exact (summable_bPhiR hq hwq).congr fun n ↦ by simp [neg_neg, one_pow]
  rw [hs.tsum_eq_zero_add]
  simp only [zero_pow two_ne_zero, pow_zero, qPochhammer_zero, div_one, neg_neg, one_pow, one_mul,
    neg_one_mul]

/-! ### Part 2: Theta Expansion of $D_\phi(z; q)$ via Jacobi Triple Product -/

private lemma two_mul_ediv_two_int (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' <| by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' m : ℕ, (f (m + 1 : ℕ) + f (-(m + 1 : ℕ))) := by
  let s : Set ℤ := {n : ℤ | 0 ≤ n}
  have h1 : Summable fun n : ℕ ↦ f (n : ℤ) := hf.comp_injective Int.ofNat_injective
  have h2 : Summable fun m : ℕ ↦ f (-(m + 1 : ℕ)) :=
    hf.comp_injective fun a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega
  have h1s : Summable fun m : ℕ ↦ f ((m + 1 : ℕ) : ℤ) := (summable_nat_add_iff 1).mpr h1
  let e1 : ℕ ≃ s := ⟨fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩, fun x ↦ x.1.toNat,
    fun n ↦ Int.toNat_natCast n, fun x ↦ Subtype.ext (Int.toNat_of_nonneg x.2)⟩
  let e2 : ℕ ≃ (sᶜ : Set ℤ) := ⟨fun m ↦ ⟨-((m + 1 : ℕ) : ℤ), by simp [s]; omega⟩,
    fun x ↦ (-x.1 - 1).toNat, fun m ↦ by dsimp; omega, fun x ↦ by
      have hx : x.1 < 0 := by
        have := x.2; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s] at this; omega
      exact Subtype.ext (by dsimp; omega)⟩
  have hs1 : Summable (f ∘ ((↑) : s → ℤ)) := hf.comp_injective Subtype.val_injective
  have hs2 : Summable (f ∘ ((↑) : (sᶜ : Set ℤ) → ℤ)) := hf.comp_injective Subtype.val_injective
  have hsum_eq : (∑' n : ℤ, f n) = (∑' n : ℕ, f (n : ℤ)) + ∑' m : ℕ, f (-(m + 1 : ℕ)) := by
    rw [← hs1.tsum_add_tsum_compl hs2,
      ← e1.tsum_eq (fun x : s ↦ f x.1), ← e2.tsum_eq (fun x : (sᶜ : Set ℤ) ↦ f x.1)]; rfl
  rw [hsum_eq, h1.tsum_eq_zero_add, add_assoc, ← h1s.tsum_add h2]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

private lemma jtp_theta_eq {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-z * q) (q ^ 2) *
        qPochhammerInf (-q / z) (q ^ 2) =
      1 + ∑' n : ℕ, (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2) := by
  have hq2 := nsq_lt_one hq
  have hzq0 : z * q ≠ 0 := mul_ne_zero hz hq0
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 hzq0
  rw [← neg_mul, show -(q ^ 2) / (z * q) = -q / z by field_simp] at hjtp
  rw [← hjtp]
  have hterm : ∀ n : ℤ, (q ^ 2) ^ (n * (n - 1) / 2) * (z * q) ^ n = z ^ n * q ^ (n ^ 2) :=
    fun n ↦ by
      rw [show (q ^ 2) ^ (n * (n - 1) / 2) = (q ^ (2 : ℤ)) ^ (n * (n - 1) / 2) by norm_cast,
        ← zpow_mul, two_mul_ediv_two_int, mul_zpow, mul_comm (z ^ n), ← mul_assoc, ← zpow_add₀ hq0,
        show n * (n - 1) + n = n ^ 2 by ring, mul_comm]
  have hsum : Summable fun n : ℤ ↦ z ^ n * q ^ (n ^ 2) := by
    have hs := (QCalculus.summable_norm_jacobi_triple_product hq2 hzq0).of_norm
    have hEq : ∀ n : ℤ, ‖(q ^ 2) ^ (n * (n - 1) / 2) * (z * q) ^ n‖ =
        ‖(-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1) / 2) * (z * q) ^ n‖ := fun n ↦ by
      symm
      rw [mul_assoc ((-1 : ℂ) ^ n), norm_mul ((-1 : ℂ) ^ n), norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul]
    exact (Summable.of_norm_bounded hs.norm fun n ↦ (hEq n).le).congr hterm
  rw [tsum_congr hterm, tsum_int_split hsum]
  simp only [zpow_zero, zero_pow two_ne_zero, mul_one]; congr 1
  refine tsum_congr fun m ↦ ?_
  rw [zpow_neg, zpow_natCast, show (-((m + 1 : ℕ) : ℤ)) ^ 2 = ((m + 1) ^ 2 : ℕ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) ^ 2 = ((m + 1) ^ 2 : ℕ) by push_cast; ring,
    zpow_natCast, add_mul]

/-- Theta-series expansion of `dPhiBivarSeries z q` via the Jacobi triple product for `‖q‖ < 1`
and `z ≠ 0`. -/
theorem dPhiBivarSeries_eq_theta {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    dPhiBivarSeries z q =
      1 - z * TauCeti.qPochhammerInf (-z * q) (q ^ 2) +
        z * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (-q ^ 2 / z) (q ^ 2)) *
          (1 + ∑' n : ℕ, (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [dPhiBivarSeries_def]; simp [qPochhammerInf_zero_right]
  · rw [dPhiBivarSeries_def, ← jtp_theta_eq hq hq0 hz]; ring

/-! ### Part 3: Fundamental Bivariate Identity and Specialization at `z = 1` -/

private lemma aPhi_term_bound {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖z * q ^ n * qPochhammer (-z * q ^ (n + 1)) q n *
        qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2)‖ ≤ C * ‖q‖ ^ n := by
  have hq2 := nsq_lt_one hq; let R' := max 0 R
  refine ⟨R' * Real.exp (R' / (1 - ‖q‖)) * ((1 + R') * Real.exp (R' / (1 - ‖q ^ 2‖))),
    by positivity, fun z hz n ↦ ?_⟩
  have hz' : ‖z‖ ≤ R' := hz.trans (le_max_right 0 R)
  have ha : ∀ m : ℕ, ‖-z * q ^ m‖ ≤ R' := fun m ↦ by
    rw [norm_mul, norm_neg, ← norm_mul]; exact (nrm_mul_pow_le hq z m).trans hz'
  have h1 : ‖qPochhammer (-z * q ^ (n + 1)) q n‖ ≤ Real.exp (R' / (1 - ‖q‖)) :=
    (QCalculus.norm_qPochhammer_le_exp _ hq n).trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (ha (n + 1)) (sub_pos.mpr hq).le
  have h2 : ‖qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2)‖ ≤
      (1 + R') * Real.exp (R' / (1 - ‖q ^ 2‖)) := by
    refine (norm_qPochhammerInf_le hq2 _).trans
      (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · have := norm_sub_le (1 : ℂ) (-z * q ^ (2 * n + 1)); rw [norm_one] at this
      linarith [ha (2 * n + 1)]
    · exact Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans (ha (2 * n + 1))) (sub_pos.mpr hq2).le
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  calc
    ‖z‖ * ‖q‖ ^ n * ‖qPochhammer (-z * q ^ (n + 1)) q n‖ *
        ‖qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2)‖
      ≤ R' * ‖q‖ ^ n * Real.exp (R' / (1 - ‖q‖)) * ((1 + R') * Real.exp (R' / (1 - ‖q ^ 2‖))) := by
        gcongr
    _ = _ := by ring

private lemma summable_aPhi_term {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ z * q ^ n * qPochhammer (-z * q ^ (n + 1)) q n *
      qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2) := by
  obtain ⟨C, _, hC⟩ := aPhi_term_bound hq ‖z‖
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    (hC z le_rfl)

private lemma aPhi_qdiff {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    (1 + z) * aPhiBivarSeries (z * q ^ 2) q - q * aPhiBivarSeries z q =
      z * q * (1 - q) * qPochhammerInf (-z * q ^ 3) (q ^ 2) - z * q := by
  have hq2 := nsq_lt_one hq
  let w : ℕ → ℂ → ℂ := fun m u ↦ match m with
    | 0 => u * qPochhammerInf (-u * q) (q ^ 2)
    | n + 1 => u * q ^ (n + 1) * qPochhammer (-u * q ^ (n + 1)) q n *
        qPochhammerInf (-u * q ^ (2 * n + 1)) (q ^ 2)
  let P : ℕ → ℂ := fun n ↦
    qPochhammer (-z * q ^ (n + 1)) q n * qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2)
  have halg : ∀ n : ℕ,
      (1 + z) * w n (z * q ^ 2) - q * w (n + 1) z = z * q * (P n - P (n + 1)) := by
    intro n; cases n with
    | zero =>
      dsimp only [w, P]; rw [qPochhammer_zero, qPochhammer_one, one_mul]
      have hsh := qPochhammerInf_eq_mul_shift hq2 (-z * q)
      rw [show -z * q * q ^ 2 = -z * q ^ 3 by ring] at hsh
      rw [show -(z * q ^ 2) * q = -z * q ^ 3 by ring, show 2 * 0 + 1 = 1 by omega,
        show 2 * 1 + 1 = 3 by omega, show (1 : ℕ) + 1 = 2 by omega, pow_one, hsh]; ring
    | succ k =>
      dsimp only [w, P]
      have hsh := qPochhammerInf_eq_mul_shift hq2 (-z * q ^ (2 * k + 3))
      rw [show -z * q ^ (2 * k + 3) * q ^ 2 = -z * q ^ (2 * k + 5) by ring] at hsh
      have hp1 := qPochhammer_succ_left (-z * q ^ (k + 2)) q k
      rw [show -z * q ^ (k + 2) * q = -z * q ^ (k + 3) by ring] at hp1
      have hp2 := qPochhammer_succ (-z * q ^ (k + 3)) q (k + 1)
      have hp3 := qPochhammer_succ (-z * q ^ (k + 3)) q k
      rw [show -z * q ^ (k + 3) * q ^ (k + 1) = -z * q ^ (2 * k + 4) by
        rw [mul_assoc, ← pow_add]; congr 2; ring] at hp2
      rw [show -z * q ^ (k + 3) * q ^ k = -z * q ^ (2 * k + 3) by
        rw [mul_assoc, ← pow_add]; congr 2; ring] at hp3
      rw [show -(z * q ^ 2) * q ^ (k + 1) = -z * q ^ (k + 3) by ring,
        show -(z * q ^ 2) * q ^ (2 * k + 1) = -z * q ^ (2 * k + 3) by ring,
        show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
        show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 2) + 1 = 2 * k + 5 by omega,
        hp1, hp2, hp3, hsh]; ring
  have htel : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((1 + z) * w n (z * q ^ 2) - q * w (n + 1) z)) =
      z * q * (P 0 - P N) := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih, halg N]; ring
  have hsw1 : Summable fun n : ℕ ↦ w (n + 1) z :=
    ((summable_aPhi_term hq z).mul_left q).congr fun n ↦ by dsimp only [w]; rw [pow_succ]; ring
  have hsw2 : Summable fun n : ℕ ↦ w n (z * q ^ 2) := (summable_nat_add_iff 1).mp <|
    ((summable_aPhi_term hq (z * q ^ 2)).mul_left q).congr fun n ↦ by
      dsimp only [w]; rw [pow_succ]; ring
  have htsum1 : (∑' n : ℕ, w (n + 1) z) = aPhiBivarSeries z q := by
    rw [aPhiBivarSeries_def, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [w]; rw [pow_succ]; ring
  have htsum2 : (∑' n : ℕ, w n (z * q ^ 2)) =
      z * q ^ 2 * qPochhammerInf (-z * q ^ 3) (q ^ 2) + aPhiBivarSeries (z * q ^ 2) q := by
    rw [hsw2.tsum_eq_zero_add]; congr 1
    · dsimp only [w]; rw [show -(z * q ^ 2) * q = -z * q ^ 3 by ring]
    · rw [aPhiBivarSeries_def, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [w]; rw [pow_succ]; ring
  have ht_P : Tendsto P atTop (nhds 1) := by
    have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hw1 : Tendsto (fun n : ℕ ↦ -z * q ^ (n + 1)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -z)).mul (hq0.comp (tendsto_add_atTop_nat 1))
    have hw2 : Tendsto (fun n : ℕ ↦ -z * q ^ (2 * n + 1)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -z)).mul
        (hq0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩))
    have ht_fin : Tendsto (fun n : ℕ ↦ qPochhammer (-z * q ^ (n + 1)) q n) atTop (nhds 1) := by
      have h2 := tendsto_qPochhammerInf_of_tendsto_zero hq
        (by simpa using hw1.mul hq0 : Tendsto (fun n ↦ -z * q ^ (n + 1) * q ^ n) atTop (nhds 0))
      have hdiv := (tendsto_qPochhammerInf_of_tendsto_zero hq hw1).div h2 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [h2.eventually_ne one_ne_zero] with n hne
      rw [Pi.div_apply, qPochhammerInf_eq_qPochhammer_mul hq _ n, mul_div_cancel_right₀ _ hne]
    simpa [P] using ht_fin.mul (tendsto_qPochhammerInf_of_tendsto_zero hq2 hw2)
  have ht_lhs := ((hsw2.hasSum.mul_left (1 + z)).sub (hsw1.hasSum.mul_left q)).tendsto_sum_nat
  have heq := tendsto_nhds_unique (by simpa only [htel] using ht_lhs)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht_P))
  rw [htsum1, htsum2] at heq
  have hP0 : P 0 = (1 + z * q) * qPochhammerInf (-z * q ^ 3) (q ^ 2) := by
    dsimp only [P]; rw [qPochhammer_zero, one_mul, mul_zero, zero_add, pow_one,
      qPochhammerInf_eq_mul_shift hq2 (-z * q)]; ring_nf
  rw [hP0] at heq; linear_combination heq

private lemma bMul_term_bound {q : ℂ} (hq : ‖q‖ < 1) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, r₁ ≤ ‖z‖ → ∀ n : ℕ,
      ‖z⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
        qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  have hq2 := nsq_lt_one hq
  obtain ⟨B, hB0, hB⟩ := pow_q2_bd hq r₁⁻¹ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let K := (1 + r₁⁻¹) * Real.exp (r₁⁻¹ / (1 - ‖q ^ 2‖))
  refine ⟨B * ‖q‖ * K, by positivity, fun z hz n ↦ ?_⟩
  have hzi : ‖z⁻¹‖ ≤ r₁⁻¹ := by rw [norm_inv]; exact inv_anti₀ hr₁ hz
  have ha : ‖-z⁻¹ * q ^ (2 * n + 4)‖ ≤ r₁⁻¹ := by
    rw [norm_mul, norm_neg, ← norm_mul]; exact (nrm_mul_pow_le hq z⁻¹ (2 * n + 4)).trans hzi
  have hinf : ‖qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)‖ ≤ K := by
    refine (norm_qPochhammerInf_le hq2 _).trans
      (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · have := norm_sub_le (1 : ℂ) (-z⁻¹ * q ^ (2 * n + 4)); rw [norm_one] at this; linarith
    · exact Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans ha) (sub_pos.mpr hq2).le
  have hpow : ‖z⁻¹‖ ^ n * ‖q‖ ^ ((n + 1) ^ 2) ≤ B * ‖q‖ * (1 / 2 : ℝ) ^ n := by
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_one]
    have hq2n : ‖q‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h1 : ‖z⁻¹‖ ^ n * ‖q‖ ^ (n ^ 2) ≤ B * (1 / 2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hzi.trans (le_max_right 1 r₁⁻¹)) n) (by positivity)).trans (hB n)
    calc ‖z⁻¹‖ ^ n * (‖q‖ ^ (n ^ 2) * ‖q‖ ^ (2 * n) * ‖q‖)
        = (‖z⁻¹‖ ^ n * ‖q‖ ^ (n ^ 2)) * ‖q‖ ^ (2 * n) * ‖q‖ := by ring
      _ ≤ (B * (1 / 2 : ℝ) ^ n) * 1 * ‖q‖ := by gcongr
      _ = B * ‖q‖ * (1 / 2 : ℝ) ^ n := by ring
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖z⁻¹‖ ^ n * ‖q‖ ^ ((n + 1) ^ 2) * ‖qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)‖
      ≤ (B * ‖q‖ * (1 / 2 : ℝ) ^ n) * K := by gcongr
    _ = B * ‖q‖ * K * (1 / 2 : ℝ) ^ n := by ring

private lemma summable_bMul {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℕ ↦
      z⁻¹ ^ n * q ^ ((n + 1) ^ 2) * qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2) := by
  obtain ⟨C, _, hC⟩ := bMul_term_bound hq (norm_pos_iff.mpr hz)
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
    (hC z le_rfl)

private noncomputable def phiAux (q z : ℂ) : ℂ :=
  qPochhammerInf (-q ^ 2 / z) (q ^ 2) * aPhiBivarSeries z q +
    (∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) * qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) -
    (-z * qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q ^ 2 / z) (q ^ 2) +
      z * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
        qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q / z) (q ^ 2))

private lemma phiAux_qdiff {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    phiAux q (z * q ^ 2) = (q / z) * phiAux q z := by
  have hq2 := nsq_lt_one hq
  have hzq2 : z * q ^ 2 ≠ 0 := mul_ne_zero hz (pow_ne_zero 2 hq0)
  have hsh_inv : qPochhammerInf (-q ^ 2 / (z * q ^ 2)) (q ^ 2) =
      ((1 + z) / z) * qPochhammerInf (-q ^ 2 / z) (q ^ 2) := by
    rw [show -q ^ 2 / (z * q ^ 2) = -1 / z by field_simp,
      qPochhammerInf_eq_mul_shift hq2 (-1 / z), show (-1 / z) * q ^ 2 = -q ^ 2 / z by ring,
      show (1 : ℂ) - -1 / z = (1 + z) / z by field_simp; ring]
  have hA : qPochhammerInf (-q ^ 2 / (z * q ^ 2)) (q ^ 2) * aPhiBivarSeries (z * q ^ 2) q -
      (q / z) * (qPochhammerInf (-q ^ 2 / z) (q ^ 2) * aPhiBivarSeries z q) =
      qPochhammerInf (-q ^ 2 / z) (q ^ 2) *
        (q * (1 - q) * qPochhammerInf (-z * q ^ 3) (q ^ 2) - q) := by
    rw [hsh_inv,
      show ((1 + z) / z) * qPochhammerInf (-q ^ 2 / z) (q ^ 2) * aPhiBivarSeries (z * q ^ 2) q -
        (q / z) * (qPochhammerInf (-q ^ 2 / z) (q ^ 2) * aPhiBivarSeries z q) =
        (qPochhammerInf (-q ^ 2 / z) (q ^ 2) / z) *
          ((1 + z) * aPhiBivarSeries (z * q ^ 2) q - q * aPhiBivarSeries z q) by ring,
      aPhi_qdiff hq z]
    field_simp
  have hB : (∑' n : ℕ, (z * q ^ 2)⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
        qPochhammerInf (-(z * q ^ 2)⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) -
      (q / z) * (∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
        qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) =
      q * qPochhammerInf (-q ^ 2 / z) (q ^ 2) := by
    rw [(summable_bMul hq hzq2).tsum_eq_zero_add]
    have h0 : (z * q ^ 2)⁻¹ ^ 0 * q ^ ((0 + 1) ^ 2) *
        qPochhammerInf (-(z * q ^ 2)⁻¹ * q ^ (2 * 0 + 4)) (q ^ 2) =
        q * qPochhammerInf (-q ^ 2 / z) (q ^ 2) := by
      simp only [pow_zero, one_mul, zero_add, one_pow, pow_one, mul_zero]
      congr 2; field_simp
    have hshift : (∑' m : ℕ, (z * q ^ 2)⁻¹ ^ (m + 1) * q ^ ((m + 1 + 1) ^ 2) *
        qPochhammerInf (-(z * q ^ 2)⁻¹ * q ^ (2 * (m + 1) + 4)) (q ^ 2)) =
        (q / z) * ∑' m : ℕ, z⁻¹ ^ m * q ^ ((m + 1) ^ 2) *
          qPochhammerInf (-z⁻¹ * q ^ (2 * m + 4)) (q ^ 2) := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      have harg : -(z * q ^ 2)⁻¹ * q ^ (2 * (m + 1) + 4) = -z⁻¹ * q ^ (2 * m + 4) := by
        rw [show 2 * (m + 1) + 4 = (2 * m + 4) + 2 by omega, pow_add]; field_simp
      have hcoeff : (z * q ^ 2)⁻¹ ^ (m + 1) * q ^ ((m + 1 + 1) ^ 2) =
          (q / z) * (z⁻¹ ^ m * q ^ ((m + 1) ^ 2)) := by
        rw [mul_inv, mul_pow, inv_pow, inv_pow, ← pow_mul,
          show (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (2 * (m + 1) + 1) by ring,
          pow_add q, pow_add q, pow_one, pow_succ z, mul_inv, ← inv_pow]; field_simp
      rw [harg, hcoeff]; ring
    rw [h0, hshift]; ring
  have hsh_zq : qPochhammerInf (-z * q) (q ^ 2) =
      (1 + z * q) * qPochhammerInf (-z * q ^ 3) (q ^ 2) := by
    rw [qPochhammerInf_eq_mul_shift hq2 (-z * q)]; ring_nf
  have hsh_qz : qPochhammerInf (-q / (z * q ^ 2)) (q ^ 2) =
      ((1 + z * q) / (z * q)) * qPochhammerInf (-q / z) (q ^ 2) := by
    rw [show -q / (z * q ^ 2) = -1 / (z * q) by field_simp,
      qPochhammerInf_eq_mul_shift hq2 (-1 / (z * q)),
      show (-1 / (z * q)) * q ^ 2 = -q / z by field_simp,
      show (1 : ℂ) - -1 / (z * q) = (1 + z * q) / (z * q) by field_simp; ring]
  have hD : (-((z * q ^ 2)) * qPochhammerInf (-(z * q ^ 2) * q) (q ^ 2) *
        qPochhammerInf (-q ^ 2 / (z * q ^ 2)) (q ^ 2) +
      (z * q ^ 2) * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
        qPochhammerInf (-(z * q ^ 2) * q) (q ^ 2) * qPochhammerInf (-q / (z * q ^ 2)) (q ^ 2)) -
      (q / z) * (-z * qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q ^ 2 / z) (q ^ 2) +
        z * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
          qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q / z) (q ^ 2)) =
      qPochhammerInf (-q ^ 2 / z) (q ^ 2) *
        (q * (1 - q) * qPochhammerInf (-z * q ^ 3) (q ^ 2)) := by
    rw [show -(z * q ^ 2) * q = -z * q ^ 3 by ring, hsh_inv, hsh_zq, hsh_qz]
    field_simp; ring
  dsimp only [phiAux]; linear_combination hA + hB - hD

private lemma phiAux_neg_sq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phiAux q (-q ^ 2) = 0 := by
  have hq2 := nsq_lt_one hq
  have h1 : -q ^ 2 / (-q ^ 2) = (1 : ℂ) := div_self (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
  have hB : (∑' n : ℕ, (-q ^ 2)⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
      qPochhammerInf (-(-q ^ 2)⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) =
      q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) := by
    rw [← QCalculus.tsum_euler_qPochhammerInf hq2 q, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have harg : -(-q ^ 2)⁻¹ * q ^ (2 * n + 4) = q ^ 2 * (q ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]; field_simp; ring
    have hne : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
      norm_pos_iff.mp ((norm_qP_ge (norm_nonneg _) hq2 hq2 le_rfl n).1.trans_le
        (norm_qP_ge (norm_nonneg _) hq2 hq2 le_rfl n).2)
    have hdiv : qPochhammerInf (q ^ 2 * (q ^ 2) ^ n) (q ^ 2) =
        qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammer (q ^ 2) (q ^ 2) n :=
      (eq_div_iff_mul_eq hne).mpr (by
        rw [mul_comm]; exact (qPochhammerInf_eq_qPochhammer_mul hq2 _ n).symm)
    have hchoose : 2 * n.choose 2 + n = n ^ 2 := by
      have hdvd : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      have hmul : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdvd
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel] at hmul; nlinarith
    have hnum : (-q ^ 2)⁻¹ ^ n * q ^ ((n + 1) ^ 2) =
        q * ((-1 : ℂ) ^ n * (q ^ 2) ^ (n.choose 2) * q ^ n) := by
      rw [mul_assoc ((-1 : ℂ) ^ n), ← pow_mul, ← pow_add, hchoose,
        show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_one,
        inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul]
      field_simp
    rw [harg, hdiv, hnum]; ring
  have hD : (-q ^ 2) * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
      qPochhammerInf (-(-q ^ 2) * q) (q ^ 2) * qPochhammerInf (-q / (-q ^ 2)) (q ^ 2) =
      q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) := by
    have hs1 : qPochhammerInf q⁻¹ (q ^ 2) = (1 - q⁻¹) * qPochhammerInf q (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_shift hq2 q⁻¹]; congr 2; field_simp
    have hs2 : qPochhammerInf q (q ^ 2) = (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_shift hq2 q]; ring_nf
    have hfac : (-q ^ 2) * (1 - q⁻¹) = q * (1 - q) := by field_simp; ring
    rw [show -(-q ^ 2) * q = q ^ 3 by ring, show -q / (-q ^ 2) = q⁻¹ by field_simp, hs1]
    calc
      (-q ^ 2) * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
          qPochhammerInf (q ^ 3) (q ^ 2) * ((1 - q⁻¹) * qPochhammerInf q (q ^ 2))
        = (qPochhammerInf (-q) q * ((1 - q) * qPochhammerInf (q ^ 3) (q ^ 2))) *
            (q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2)) := by
          linear_combination qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2) * hfac
      _ = q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) := by
          rw [← hs2, QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq, one_mul]
  dsimp only [phiAux]
  rw [h1, qPochhammerInf_one_left, zero_mul, mul_zero, zero_add, zero_add, hB, hD, sub_self]

private lemma differentiableOn_phiAux {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (phiAux q) ({(0 : ℂ)}ᶜ) := by
  have hq2 := nsq_lt_one hq
  have hqpinf : Differentiable ℂ (fun w : ℂ ↦ qPochhammerInf w (q ^ 2)) :=
    differentiable_qPochhammerInf_left hq2
  have hqp : ∀ (c : ℂ) (n : ℕ), Differentiable ℂ (fun z : ℂ ↦ qPochhammer (z * c) q n) := by
    intro c n; induction n with
    | zero => simp [qPochhammer_zero]
    | succ k ih =>
      have h1 : (fun z : ℂ ↦ qPochhammer (z * c) q (k + 1)) =
          fun z ↦ qPochhammer (z * c) q k * (1 - z * c * q ^ k) :=
        funext fun z ↦ qPochhammer_succ _ _ _
      rw [h1]
      exact ih.fun_mul
        ((differentiable_const 1).fun_sub ((differentiable_id.mul_const c).mul_const (q ^ k)))
  have haPhi : Differentiable ℂ (fun z : ℂ ↦ aPhiBivarSeries z q) := by
    intro z₀
    obtain ⟨C, _, hC⟩ := aPhi_term_bound hq (‖z₀‖ + 1)
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, z * q ^ n *
        qPochhammer (-z * q ^ (n + 1)) q n * qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2))
        (ball z₀ 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) (fun n ↦ ?_) isOpen_ball
        (fun n w hw ↦ hC w (by
          have := mem_ball_iff_norm.mp hw; have := norm_sub_norm_le w z₀; linarith) n)
      refine ((((differentiable_id.mul_const (q ^ n)).mul ?_).mul ?_)).differentiableOn
      · simpa only [show ∀ z : ℂ, -z * q ^ (n + 1) = z * (-q ^ (n + 1)) by intro z; ring]
          using hqp (-q ^ (n + 1)) n
      · exact hqpinf.comp (differentiable_id.neg.mul_const (q ^ (2 * n + 1)))
    have hda :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).const_mul q
    simpa only [show (fun z ↦ aPhiBivarSeries z q) = fun z ↦ q * ∑' n : ℕ, z * q ^ n *
        qPochhammer (-z * q ^ (n + 1)) q n * qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2) from
        funext fun z ↦ aPhiBivarSeries_def z q] using hda
  have hbMul : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
      qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) ({(0 : ℂ)}ᶜ) := by
    intro z₀ hz₀
    have hr : 0 < ‖z₀‖ / 2 := half_pos (norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hz₀))
    obtain ⟨C, _, hC⟩ := bMul_term_bound hq hr
    have hlo : ∀ w ∈ ball z₀ (‖z₀‖ / 2), ‖z₀‖ / 2 ≤ ‖w‖ := fun w hw ↦ by
      have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_sub_norm_le z₀ w; rw [norm_sub_rev] at h2
      linarith
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
        qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) (ball z₀ (‖z₀‖ / 2)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
        (fun n ↦ ?_) isOpen_ball (fun n w hw ↦ hC w (hlo w hw) n)
      have hinv : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (ball z₀ (‖z₀‖ / 2)) :=
        differentiableOn_id.inv fun w hw ↦ norm_pos_iff.mp (lt_of_lt_of_le hr (hlo w hw))
      exact ((hinv.pow n).mul_const (q ^ ((n + 1) ^ 2))).mul
        (hqpinf.comp_differentiableOn (hinv.neg.mul_const (q ^ (2 * n + 4))))
    exact (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  have hinv_c : ∀ c : ℂ, DifferentiableOn ℂ (fun z : ℂ ↦ c / z) ({(0 : ℂ)}ᶜ) := fun c ↦
    (differentiableOn_const c).div differentiableOn_id fun _ hw ↦ Set.mem_compl_singleton_iff.mp hw
  have hzq : DifferentiableOn ℂ (fun z : ℂ ↦ qPochhammerInf (-z * q) (q ^ 2)) ({(0 : ℂ)}ᶜ) :=
    (hqpinf.comp (differentiable_id.neg.mul_const q)).differentiableOn
  have hA := (hqpinf.comp_differentiableOn (hinv_c (-q ^ 2))).mul haPhi.differentiableOn
  exact (hA.add hbMul).sub
    (((differentiableOn_id.neg.mul hzq).mul (hqpinf.comp_differentiableOn (hinv_c (-q ^ 2)))).add
      ((((differentiableOn_id.mul_const (qPochhammerInf (-q) q)).mul_const
        (qPochhammerInf (q ^ 2) (q ^ 2))).mul hzq).mul
        (hqpinf.comp_differentiableOn (hinv_c (-q)))))

private lemma laurent_integral_const {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({(0 : ℂ)}ᶜ))
    (n : ℤ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * exp (I * (θ : ℂ))) * ((r : ℂ) * exp (I * (θ : ℂ))) ^ (-n)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)) ^ (-n) := by
  let H : ℂ → ℂ := fun w ↦ f w * w ^ (-n)
  have hH : DifferentiableOn ℂ H ({(0 : ℂ)}ᶜ) :=
    hf.mul fun w hw ↦ (differentiableAt_id.zpow
      (Or.inl (Set.mem_compl_singleton_iff.mp hw))).differentiableWithinAt
  have hopen : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hH'_cont : ContinuousOn (deriv H) ({(0 : ℂ)}ᶜ) :=
    (hH.contDiffOn hopen).continuousOn_deriv_of_isOpen hopen le_rfl
  let G : ℝ → ℂ := fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), H ((t : ℂ) * exp (I * (θ : ℂ)))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hG_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G 0 t := by
    intro t ht; have ht0 : 0 < t := ht; let δ := t / 2; have hδ : 0 < δ := half_pos ht0
    let K : Set ℂ := closedBall 0 (3 * t / 2) \ ball 0 (t / 2)
    have hK_sub : K ⊆ {(0 : ℂ)}ᶜ := fun w hw ↦ by
      have := hw.2; rw [mem_ball_zero_iff, not_lt] at this
      exact Set.mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by linarith))
    obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 (3 * t / 2)).diff
      isOpen_ball).exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
    let F : ℝ → ℝ → ℂ := fun s θ ↦ H ((s : ℂ) * exp (I * (θ : ℂ)))
    let F' : ℝ → ℝ → ℂ := fun s θ ↦ deriv H ((s : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))
    have hmemK : ∀ s ∈ ball t δ, ∀ θ : ℝ, ((s : ℂ) * exp (I * (θ : ℂ))) ∈ K := fun s hs θ ↦ by
      have hs1 : |s - t| < t / 2 := Real.dist_eq s t ▸ mem_ball.mp hs
      have hnorm : ‖(s : ℂ) * exp (I * (θ : ℂ))‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(abs_lt.mp hs1).1]),
          mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [mem_closedBall_zero_iff, hnorm]; linarith [(abs_lt.mp hs1).2],
        by rw [mem_ball_zero_iff, not_lt, hnorm]; linarith [(abs_lt.mp hs1).1]⟩
    have hexp_c : Continuous (fun θ : ℝ ↦ exp (I * (θ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
    have hF_cont : ∀ s ∈ ball t δ, Continuous (F s) := fun s hs ↦
      hH.continuousOn.comp_continuous (continuous_const.mul hexp_c)
        fun θ ↦ hK_sub (hmemK s hs θ)
    have hF'_cont : Continuous (F' t) :=
      (hH'_cont.comp_continuous (continuous_const.mul hexp_c)
        fun θ ↦ hK_sub (hmemK t (mem_ball_self hδ) θ)).mul hexp_c
    have hderiv_param : HasDerivAt (fun s : ℝ ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F s θ)
        (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F' t θ) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ M)
        (isOpen_ball.mem_nhds (mem_ball_self hδ)) ?_
        (hF_cont t (mem_ball_self hδ)).integrableOn_Ioc hF'_cont.aestronglyMeasurable ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with s hs
        exact (hF_cont s hs).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ s hs ↦ ?_
        dsimp only [F']
        have h1 : ‖exp (I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, h1, mul_one]
        exact hM _ (hmemK s hs θ)
      · refine Filter.Eventually.of_forall fun θ s hs ↦ ?_
        have hHda := (hH.differentiableAt (hopen.mem_nhds (hK_sub (hmemK s hs θ)))).hasDerivAt
        have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * exp (I * (θ : ℂ))) (exp (I * (θ : ℂ))) s := by
          simpa only [Complex.ofRealCLM_apply, ofReal_one, one_mul] using
            (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (exp (I * (θ : ℂ)))
        simpa only [F, F', Function.comp_def, smul_eq_mul, mul_comm (exp (I * (θ : ℂ)))] using
          hHda.scomp s hlin
    have hint_zero : (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F' t θ) = 0 := by
      rw [← intervalIntegral.integral_of_le h2pi]
      have hderiv_θ : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun u : ℝ ↦ H ((t : ℂ) * exp (I * (u : ℂ))))
            ((I * (t : ℂ)) * F' t θ) θ := fun θ _ ↦ by
        have hHda := (hH.differentiableAt (hopen.mem_nhds
          (hK_sub (hmemK t (mem_ball_self hδ) θ)))).hasDerivAt
        have hexp_d : HasDerivAt (fun u : ℝ ↦ (t : ℂ) * exp (I * (u : ℂ)))
            ((t : ℂ) * (I * exp (I * (θ : ℂ)))) θ := by
          have h1 : HasDerivAt (fun u : ℝ ↦ I * (u : ℂ)) I θ := by
            simpa only [Complex.ofRealCLM_apply, ofReal_one, mul_one] using
              (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
          simpa [mul_comm] using ((Complex.hasDerivAt_exp _).scomp θ h1).const_mul (t : ℂ)
        have hc := hHda.scomp θ hexp_d
        have heq_d : ((t : ℂ) * (I * exp (I * (θ : ℂ)))) •
            deriv H ((t : ℂ) * exp (I * (θ : ℂ))) = (I * (t : ℂ)) * F' t θ := by
          dsimp only [F']; rw [smul_eq_mul]; ring
        simpa only [Function.comp_def, heq_d] using hc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ
        ((hF'_cont.const_mul (I * (t : ℂ))).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul,
        show H ((t : ℂ) * exp (I * ((2 * Real.pi : ℝ) : ℂ))) =
          H ((t : ℂ) * exp (I * ((0 : ℝ) : ℂ))) by
            rw [ofReal_zero, mul_zero, Complex.exp_zero, ofReal_mul, ofReal_ofNat, mul_comm I,
              Complex.exp_two_pi_mul_I], sub_self] at hftc
      exact (mul_eq_zero.mp hftc).resolve_left (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht0.ne'))
    rw [show G = fun s : ℝ ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F s θ from
      funext fun s ↦ intervalIntegral.integral_of_le h2pi, ← hint_zero]
    exact hderiv_param
  have hconst : G r = G 1 :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi ht, (hG_deriv t ht).hasFDerivAt.fderiv]; ext; simp)
      hr zero_lt_one
  simpa only [G, H, ofReal_one, one_mul] using hconst

private lemma exp_I_add_two_pi (θ : ℝ) :
    exp (I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = exp (I * (θ : ℂ)) := by
  rw [ofReal_add, mul_add, Complex.exp_add,
    show I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma phiAux_eq_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    phiAux q z = 0 := by
  have hq2 := nsq_lt_one hq; have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hdiff : DifferentiableOn ℂ (phiAux q) ({(0 : ℂ)}ᶜ) := differentiableOn_phiAux hq
  let a : ℤ → ℂ := fun n ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    phiAux q (exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)) ^ (-n)
  have ha_r : ∀ (n : ℤ) {r : ℝ}, 0 < r →
      a n = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) * ((r : ℂ) * exp (I * (θ : ℂ))) ^ (-n) :=
    fun n r hr ↦ by dsimp only [a]; rw [laurent_integral_const hdiff n hr]
  have ha_rec : ∀ n : ℤ, a (n + 1) = q ^ (2 * n - 1) * a n := fun n ↦ by
    have hr : 0 < ‖q ^ 2‖ := norm_pos_iff.mpr hq20
    set α : ℝ := Complex.arg (q ^ 2)
    have hpolar : (‖q ^ 2‖ : ℂ) * exp (I * (α : ℂ)) = q ^ 2 := by
      simpa only [mul_comm I] using Complex.norm_mul_exp_arg_mul_I (q ^ 2)
    let ψ : ℝ → ℂ := fun θ ↦ phiAux q ((‖q ^ 2‖ : ℂ) * exp (I * (θ : ℂ))) *
      ((‖q ^ 2‖ : ℂ) * exp (I * (θ : ℂ))) ^ (-n)
    have hper : Function.Periodic ψ (2 * Real.pi) := fun θ ↦ by
      dsimp only [ψ]; rw [exp_I_add_two_pi]
    have hshift_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (θ + α) := by
      rw [intervalIntegral.integral_comp_add_right ψ α, zero_add, add_comm (2 * Real.pi) α]
      simpa only [zero_add] using hper.intervalIntegral_add_eq 0 α
    have hpt : ∀ θ : ℝ, ψ (θ + α) =
        q ^ (1 - 2 * n) * (phiAux q (exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)) ^ (-(n + 1))) := by
      intro θ; dsimp only [ψ]
      have harg : (‖q ^ 2‖ : ℂ) * exp (I * ((θ + α : ℝ) : ℂ)) = exp (I * (θ : ℂ)) * q ^ 2 := by
        calc (‖q ^ 2‖ : ℂ) * exp (I * ((θ + α : ℝ) : ℂ))
            = exp (I * (θ : ℂ)) * ((‖q ^ 2‖ : ℂ) * exp (I * (α : ℂ))) := by
              rw [ofReal_add, mul_add, Complex.exp_add]; ring
          _ = exp (I * (θ : ℂ)) * q ^ 2 := by rw [hpolar]
      rw [harg, phiAux_qdiff hq hq0 (Complex.exp_ne_zero _), mul_zpow]
      have hqexp : q * (q ^ 2) ^ (-n) = q ^ (1 - 2 * n) := by
        rw [show (q ^ 2) ^ (-n) = (q ^ (2 : ℤ)) ^ (-n) by norm_cast, ← zpow_mul,
          ← zpow_one_add₀ hq0]; congr 1; ring
      have heexp : (exp (I * (θ : ℂ)))⁻¹ * exp (I * (θ : ℂ)) ^ (-n) =
          exp (I * (θ : ℂ)) ^ (-(n + 1)) := by
        rw [← zpow_neg_one, ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; ring
      calc q / exp (I * (θ : ℂ)) * phiAux q (exp (I * (θ : ℂ))) *
            (exp (I * (θ : ℂ)) ^ (-n) * (q ^ 2) ^ (-n))
          = (q * (q ^ 2) ^ (-n)) * (phiAux q (exp (I * (θ : ℂ))) *
              ((exp (I * (θ : ℂ)))⁻¹ * exp (I * (θ : ℂ)) ^ (-n))) := by rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hqexp, heexp]
    have ha_eq : a n = q ^ (1 - 2 * n) * a (n + 1) := by
      rw [ha_r n hr]; change (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ) = _
      rw [hshift_int]; simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]; dsimp only [a]; ring
    calc a (n + 1) = q ^ (2 * n - 1) * (q ^ (1 - 2 * n) * a (n + 1)) := by
          rw [← mul_assoc, ← zpow_add₀ hq0, show 2 * n - 1 + (1 - 2 * n) = 0 by ring,
            zpow_zero, one_mul]
      _ = q ^ (2 * n - 1) * a n := by rw [← ha_eq]
  have ha_closed : ∀ n : ℤ, a n = a 1 * q ^ ((n - 1) ^ 2) := fun n ↦ by
    have hshift : ∀ k : ℤ, a (k + 1) = a 1 * q ^ (k ^ 2) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [ha_rec ((m : ℤ) + 1), ih, mul_comm (q ^ _), mul_assoc, ← zpow_add₀ hq0]
        congr 2; ring
      | pred m ih =>
        have hstep := ha_rec (-(m : ℤ))
        have hinv : a (-(m : ℤ)) = q ^ (2 * (m : ℤ) + 1) * a (-(m : ℤ) + 1) := by
          rw [hstep, ← mul_assoc, ← zpow_add₀ hq0,
            show 2 * (m : ℤ) + 1 + (2 * -(m : ℤ) - 1) = 0 by ring, zpow_zero, one_mul]
        rw [show (-(m : ℤ) - 1) + 1 = -(m : ℤ) by ring, hinv, ih, mul_comm (q ^ _), mul_assoc,
          ← zpow_add₀ hq0]; congr 2; ring
    simpa only [sub_add_cancel] using hshift (n - 1)
  let Θ : ℂ → ℂ := fun w ↦
    w * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-w * q) (q ^ 2) *
      qPochhammerInf (-q / w) (q ^ 2)
  have hΘ_diff : DifferentiableOn ℂ Θ ({(0 : ℂ)}ᶜ) := by
    have hqpinf := differentiable_qPochhammerInf_left hq2
    exact (((differentiableOn_id.mul_const _).mul
      (hqpinf.comp (differentiable_id.neg.mul_const q)).differentiableOn).mul
      (hqpinf.comp_differentiableOn ((differentiableOn_const (-q)).div differentiableOn_id
        fun _ hu ↦ Set.mem_compl_singleton_iff.mp hu)))
  have hΘ_tsum : ∀ w : ℂ, w ≠ 0 → Θ w = ∑' k : ℤ, w ^ (k + 1) * q ^ (k ^ 2) := fun w hw ↦ by
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 (mul_ne_zero hw hq0)
    rw [← neg_mul, show -(q ^ 2) / (w * q) = -q / w by field_simp] at hjtp
    dsimp only [Θ]; rw [mul_assoc w, mul_assoc w, ← hjtp, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show (q ^ 2) ^ (k * (k - 1) / 2) = (q ^ (2 : ℤ)) ^ (k * (k - 1) / 2) by norm_cast,
      ← zpow_mul, two_mul_ediv_two_int, mul_zpow,
      show w * (q ^ (k * (k - 1)) * (w ^ k * q ^ k)) =
        (w * w ^ k) * (q ^ (k * (k - 1)) * q ^ k) by ring,
      ← zpow_one_add₀ hw, ← zpow_add₀ hq0]; congr 2 <;> ring
  have hident : ∀ w : ℂ, w ≠ 0 → phiAux q w = a 1 * Θ w := by
    intro w hw; set r : ℝ := ‖w‖; have hr : 0 < r := norm_pos_iff.mpr hw
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
    let g_raw : ℝ → ℂ := fun θ ↦
      phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) - a 1 * Θ ((r : ℂ) * exp (I * (θ : ℂ)))
    have hg_per : Function.Periodic g_raw (2 * Real.pi) := fun θ ↦ by
      dsimp only [g_raw]; rw [exp_I_add_two_pi]
    have hpath : Continuous (fun θ : ℝ ↦ (r : ℂ) * exp (I * (θ : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))
    have hne : ∀ θ : ℝ, (r : ℂ) * exp (I * (θ : ℂ)) ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := fun θ ↦
      Set.mem_compl_singleton_iff.mpr (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _))
    have hg_cont : Continuous g_raw :=
      (hdiff.continuousOn.comp_continuous hpath hne).sub
        (continuous_const.mul (hΘ_diff.continuousOn.comp_continuous hpath hne))
    have hlift_cont : Continuous (hg_per.lift : AddCircle (2 * Real.pi) → ℂ) :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (by simpa [Function.comp_def, hg_per.lift_coe] using hg_cont)
    let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hg_per.lift, hlift_cont⟩
    have hcoeff : ∀ n : ℤ, fourierCoeff (⇑F) n = 0 := by
      intro n; rw [fourierCoeff_eq_intervalIntegral (⇑F) n 0, zero_add]
      have hsmul : ∀ θ : ℝ,
          fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) • F (θ : AddCircle _) =
            exp (I * (θ : ℂ)) ^ (-n) * g_raw θ := fun θ ↦ by
        rw [smul_eq_mul, fourier_coe_apply,
          show 2 * Real.pi * I * ((-n : ℤ) : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
            ((-n : ℤ) : ℂ) * (I * (θ : ℂ)) by push_cast; field_simp,
          ← Complex.exp_int_mul]; rfl
      simp_rw [hsmul]
      rw [one_div, Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
      have hΦ_int : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          exp (I * (θ : ℂ)) ^ (-n) * phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) =
          (r : ℂ) ^ n * a n := by
        have heq : ∀ θ : ℝ,
            exp (I * (θ : ℂ)) ^ (-n) * phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) =
              (r : ℂ) ^ n * (phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) *
                ((r : ℂ) * exp (I * (θ : ℂ))) ^ (-n)) := fun θ ↦ by
          rw [mul_zpow, zpow_neg (r : ℂ)]
          have hrn : (r : ℂ) ^ n ≠ 0 := zpow_ne_zero n (ofReal_ne_zero.mpr hr.ne')
          field_simp
        simp_rw [heq]; rw [intervalIntegral.integral_const_mul, ha_r n hr]; ring
      have hΘ_int : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          exp (I * (θ : ℂ)) ^ (-n) * Θ ((r : ℂ) * exp (I * (θ : ℂ))) =
          (r : ℂ) ^ n * q ^ ((n - 1) ^ 2) := by
        have hterm_eq : ∀ θ : ℝ,
            exp (I * (θ : ℂ)) ^ (-n) * Θ ((r : ℂ) * exp (I * (θ : ℂ))) =
              ∑' k : ℤ, ((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
          rw [hΘ_tsum _ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)), ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
          calc exp (((-n : ℤ) : ℂ) * (I * (θ : ℂ))) *
                ((r : ℂ) ^ (k + 1) * exp (((k + 1 : ℤ) : ℂ) * (I * (θ : ℂ))) * q ^ (k ^ 2))
              = ((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                  (exp (((k + 1 : ℤ) : ℂ) * (I * (θ : ℂ))) *
                    exp (((-n : ℤ) : ℂ) * (I * (θ : ℂ)))) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
        simp_rw [hterm_eq]
        have hsum_norm : Summable fun k : ℤ ↦ ‖(r : ℂ) ^ (k + 1) * q ^ (k ^ 2)‖ := by
          have hs := (QCalculus.summable_norm_jacobi_triple_product hq2
            (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hq0)).mul_left r
          refine Summable.of_norm_bounded hs fun k ↦ ?_
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_zpow, norm_zpow,
            Complex.norm_real, Real.norm_of_nonneg hr.le]
          have h1 : ‖(-1 : ℂ) ^ k * (q ^ 2) ^ (k * (k - 1) / 2) * ((r : ℂ) * q) ^ k‖ =
              r ^ k * ‖q‖ ^ (k ^ 2) := by
            rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
              norm_zpow, norm_pow, norm_zpow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.le, mul_zpow, ← zpow_natCast ‖q‖ 2, ← zpow_mul,
              Nat.cast_ofNat, two_mul_ediv_two_int, mul_comm (r ^ k), ← mul_assoc,
              ← zpow_add₀ (norm_pos_iff.mpr hq0).ne', show k * (k - 1) + k = k ^ 2 by ring,
              mul_comm]
          rw [h1, ← mul_assoc, ← zpow_one_add₀ hr.ne', add_comm (1 : ℤ) k]
        have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑' k : ℤ, ((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
              exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ))) =
            ∑' k : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [intervalIntegral.integral_of_le h2pi_pos.le]
          simp_rw [intervalIntegral.integral_of_le h2pi_pos.le]
          refine MeasureTheory.integral_tsum (fun k ↦ ?_) ?_
          · exact (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul continuous_ofReal))).aestronglyMeasurable
          have hts : ∑' k : ℤ, ∫⁻ θ : ℝ in Set.Ioc 0 (2 * Real.pi),
              ‖((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ))‖ₑ =
              ENNReal.ofReal (2 * Real.pi) *
                ∑' k : ℤ, ENNReal.ofReal ‖(r : ℂ) ^ (k + 1) * q ^ (k ^ 2)‖ := by
            rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
            have hne' : ∀ θ : ℝ, ‖((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ))‖ₑ =
                ENNReal.ofReal ‖(r : ℂ) ^ (k + 1) * q ^ (k ^ 2)‖ := fun θ ↦ by
              rw [← ofReal_norm, norm_mul,
                show I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ) =
                  (((k + 1 - n : ℤ) * θ : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            simp_rw [hne']; rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
          rw [hts]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_norm.tsum_ofReal_ne_top
        rw [hswap]
        have hsingle : ∀ k : ℤ, k ≠ n - 1 →
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ((r : ℂ) ^ (k + 1) * q ^ (k ^ 2)) *
                exp (I * ((k + 1 - n : ℤ) : ℂ) * (θ : ℂ))) = 0 := fun k hk ↦ by
          rw [intervalIntegral.integral_const_mul,
            integral_exp_mul_complex (mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr (by omega))),
            ofReal_zero, mul_zero, Complex.exp_zero,
            show I * ((k + 1 - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
              ((k + 1 - n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, mul_zero]
        rw [tsum_eq_single (n - 1) hsingle]
        have h0 : (n - 1 : ℤ) + 1 - n = 0 := by ring
        have harg0 : ∀ θ : ℝ, ((r : ℂ) ^ (n - 1 + 1) * q ^ ((n - 1) ^ 2)) *
            exp (I * (((n - 1) + 1 - n : ℤ) : ℂ) * (θ : ℂ)) =
            (r : ℂ) ^ n * q ^ ((n - 1) ^ 2) := fun θ ↦ by
          rw [h0, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_add_cancel]
        simp_rw [harg0]
        rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ofReal_mul, ofReal_ofNat]
        field_simp
      have hexpc : Continuous (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n)) := by
        rw [show (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n)) =
          fun θ : ℝ ↦ exp (((-n : ℤ) : ℂ) * (I * (θ : ℂ))) from
          funext fun θ ↦ (Complex.exp_int_mul _ _).symm]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul continuous_ofReal))
      have hint1 : IntervalIntegrable
          (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n) * phiAux q ((r : ℂ) * exp (I * (θ : ℂ))))
          volume 0 (2 * Real.pi) :=
        (hexpc.mul (hdiff.continuousOn.comp_continuous hpath hne)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n) * (a 1 * Θ ((r : ℂ) * exp (I * (θ : ℂ)))))
          volume 0 (2 * Real.pi) :=
        (hexpc.mul (continuous_const.mul
          (hΘ_diff.continuousOn.comp_continuous hpath hne))).intervalIntegrable _ _
      rw [show (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n) * g_raw θ) =
            fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n) * phiAux q ((r : ℂ) * exp (I * (θ : ℂ))) -
              exp (I * (θ : ℂ)) ^ (-n) * (a 1 * Θ ((r : ℂ) * exp (I * (θ : ℂ)))) from
            funext fun θ ↦ mul_sub _ _ _,
        intervalIntegral.integral_sub hint1 hint2, mul_sub]
      have hpull : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          exp (I * (θ : ℂ)) ^ (-n) * (a 1 * Θ ((r : ℂ) * exp (I * (θ : ℂ)))) =
          a 1 * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            exp (I * (θ : ℂ)) ^ (-n) * Θ ((r : ℂ) * exp (I * (θ : ℂ)))) := by
        rw [show (fun θ : ℝ ↦ exp (I * (θ : ℂ)) ^ (-n) * (a 1 * Θ ((r : ℂ) * exp (I * (θ : ℂ))))) =
          fun θ : ℝ ↦ a 1 * (exp (I * (θ : ℂ)) ^ (-n) * Θ ((r : ℂ) * exp (I * (θ : ℂ)))) from
          funext fun θ ↦ by ring, intervalIntegral.integral_const_mul]; ring
      rw [hΦ_int, hpull, hΘ_int, ha_closed n]; ring
    have hev := congrFun (congrArg DFunLike.coe
      (ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F hcoeff))
      ((Complex.arg w : ℝ) : AddCircle (2 * Real.pi))
    have hpolar : (r : ℂ) * exp (I * (Complex.arg w : ℂ)) = w := by
      simpa only [r, mul_comm I] using Complex.norm_mul_exp_arg_mul_I w
    change g_raw (Complex.arg w) = 0 at hev; dsimp only [g_raw] at hev; rw [hpolar] at hev
    exact sub_eq_zero.mp hev
  have hΘ_ne : Θ (-q ^ 2) ≠ 0 := by
    dsimp only [Θ]
    have hs1 : qPochhammerInf q⁻¹ (q ^ 2) = (1 - q⁻¹) * qPochhammerInf q (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_shift hq2 q⁻¹]; congr 2; field_simp
    have hs2 : qPochhammerInf q (q ^ 2) = (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_shift hq2 q]; ring_nf
    have hfac : (-q ^ 2) * (1 - q⁻¹) = q * (1 - q) := by field_simp; ring
    have heq : (-q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
        qPochhammerInf (-(-q ^ 2) * q) (q ^ 2) * qPochhammerInf (-q / (-q ^ 2)) (q ^ 2) =
        q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 := by
      rw [show -(-q ^ 2) * q = q ^ 3 by ring, show -q / (-q ^ 2) = q⁻¹ by field_simp, hs1]
      calc (-q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
            ((1 - q⁻¹) * qPochhammerInf q (q ^ 2))
          = q * qPochhammerInf (q ^ 2) (q ^ 2) * ((1 - q) * qPochhammerInf (q ^ 3) (q ^ 2)) *
              qPochhammerInf q (q ^ 2) := by
            linear_combination qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
              qPochhammerInf q (q ^ 2) * hfac
        _ = q * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 := by rw [← hs2]; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hq0 (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))
      (pow_ne_zero 2 (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))
  have ha1_zero : a 1 = 0 := by
    have h0 := hident (-q ^ 2) (neg_ne_zero.mpr hq20)
    rw [phiAux_neg_sq hq hq0] at h0; exact (mul_eq_zero.mp h0.symm).resolve_right hΘ_ne
  rw [hident z hz, ha1_zero, zero_mul]

/-- Fundamental bivariate $q$-series identity
$A_\phi(z; q) + B_\phi(-z^{-1}; q) = D_\phi(z; q)$ for `‖q‖ < 1`, `z ≠ 0`, and
`‖q ^ 2 / z‖ < 1`. -/
theorem aPhiBivarSeries_add_bPhiBivarSeries_neg_inv_eq_dPhiBivarSeries {q z : ℂ}
    (hq : ‖q‖ < 1) (hz : z ≠ 0) (hzq : ‖q ^ 2 / z‖ < 1) :
    aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q = dPhiBivarSeries z q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [aPhiBivarSeries_def, bPhiBivarSeries_def, dPhiBivarSeries_def]
    simp [qPochhammerInf_zero_right]
  · have hq2 := nsq_lt_one hq
    have hzq' : ‖z⁻¹ * q ^ 2‖ < 1 := by rwa [show z⁻¹ * q ^ 2 = q ^ 2 / z by ring]
    have hden_ne : qPochhammerInf (-q ^ 2 / z) (q ^ 2) ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [neg_div, norm_neg])
    have hbridge : qPochhammerInf (-q ^ 2 / z) (q ^ 2) *
        (aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q - dPhiBivarSeries z q) = phiAux q z := by
      rw [bPhiBivarSeries_neg_inv hq hz hzq', dPhiBivarSeries_def]
      have hB : qPochhammerInf (-q ^ 2 / z) (q ^ 2) *
          (∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (n + 1)) =
          ∑' n : ℕ, z⁻¹ ^ n * q ^ ((n + 1) ^ 2) *
            qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2) := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        have hr : ‖-z⁻¹ * q ^ 2‖ < 1 := by rwa [neg_mul, norm_neg]
        have hne : qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (n + 1) ≠ 0 :=
          norm_pos_iff.mp ((norm_qP_ge (norm_nonneg _) hr hq2 le_rfl (n + 1)).1.trans_le
            (norm_qP_ge (norm_nonneg _) hr hq2 le_rfl (n + 1)).2)
        have hpoch := qPochhammerInf_eq_qPochhammer_mul hq2 (-z⁻¹ * q ^ 2) (n + 1)
        rw [show -z⁻¹ * q ^ 2 * (q ^ 2) ^ (n + 1) = -z⁻¹ * q ^ (2 * n + 4) by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring] at hpoch
        rw [show -q ^ 2 / z = -z⁻¹ * q ^ 2 by ring, hpoch, mul_div_assoc',
          show qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (n + 1) *
              qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2) * (z⁻¹ ^ n * q ^ ((n + 1) ^ 2)) =
            (z⁻¹ ^ n * q ^ ((n + 1) ^ 2) * qPochhammerInf (-z⁻¹ * q ^ (2 * n + 4)) (q ^ 2)) *
              qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (n + 1) by ring,
          mul_div_cancel_right₀ _ hne]
      have hD : qPochhammerInf (-q ^ 2 / z) (q ^ 2) *
          (z * qPochhammerInf (-z * q) (q ^ 2) *
            (-1 + qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (-q / z) (q ^ 2) / qPochhammerInf (-q ^ 2 / z) (q ^ 2))) =
          -z * qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q ^ 2 / z) (q ^ 2) +
            z * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q / z) (q ^ 2) := by
        rw [mul_add, mul_add, mul_neg_one, ← mul_assoc,
          show qPochhammerInf (-q ^ 2 / z) (q ^ 2) * (z * qPochhammerInf (-z * q) (q ^ 2)) *
              (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
                qPochhammerInf (-q / z) (q ^ 2) / qPochhammerInf (-q ^ 2 / z) (q ^ 2)) =
            z * qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (-z * q) (q ^ 2) * qPochhammerInf (-q / z) (q ^ 2) *
              (qPochhammerInf (-q ^ 2 / z) (q ^ 2) / qPochhammerInf (-q ^ 2 / z) (q ^ 2)) by ring,
          div_self hden_ne, mul_one]; ring
      dsimp only [phiAux]; linear_combination hB - hD
    have h0 := hbridge.trans (phiAux_eq_zero hq hq0 hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hden_ne)

/-- Univariate specialization
$A_\phi(1; q) = 1 - \phi(q) + 2 (-q; q^2)_\infty \sum_{n=1}^\infty q^{n^2}$ for `‖q‖ < 1`. -/
theorem aPhiBivarSeries_one_eq {q : ℂ} (hq : ‖q‖ < 1) :
    aPhiBivarSeries 1 q =
      1 - mockThetaPhi q +
        2 * TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  have hq2 := nsq_lt_one hq
  have hmain := aPhiBivarSeries_add_bPhiBivarSeries_neg_inv_eq_dPhiBivarSeries hq one_ne_zero
    (by simpa using hq2)
  rw [inv_one, bPhiBivarSeries_neg_one_eq_mockThetaPhi hq,
    dPhiBivarSeries_eq_theta hq one_ne_zero] at hmain
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  have hne : qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  rw [show qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2 / 1) (q ^ 2) =
      qPochhammerInf (-q) (q ^ 2) by rw [div_one, hev, mul_div_cancel_right₀ _ hne],
    show (∑' n : ℕ, ((1 : ℂ) ^ (n + 1) + ((1 : ℂ) ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)) =
      2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp only [one_pow, inv_one]; ring,
    one_mul, one_mul, show -(1 : ℂ) * q = -q by ring] at hmain
  linear_combination hmain

/-! ### Part 4: Derivative at `z = 1` -/

private lemma hasDerivAt_qPochhammerInf_mul_one {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ qPochhammerInf (z * a) q)
      (-(qPochhammerInf a q * ∑' m : ℕ, a * q ^ m / (1 - a * q ^ m))) 1 := by
  set r : ℝ := (1 + ‖a‖) / 2
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  set δ : ℝ := (1 - ‖a‖) / (2 * (‖a‖ + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) (by positivity)
  have hza_le : ∀ z ∈ ball (1 : ℂ) δ, ‖z * a‖ ≤ r := fun z hz ↦ by
    have h1 : ‖z - 1‖ < δ := mem_ball_iff_norm.mp hz
    have h2 : ‖z‖ ≤ 1 + δ := by have := norm_sub_norm_le z 1; rw [norm_one] at this; linarith
    have h3 : δ * ‖a‖ ≤ (1 - ‖a‖) / 2 := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg a]
    rw [norm_mul]; dsimp only [r]; nlinarith [norm_nonneg a]
  have hzam_le : ∀ z ∈ ball (1 : ℂ) δ, ∀ m : ℕ, ‖z * a * q ^ m‖ ≤ r * ‖q‖ ^ m := fun z hz m ↦ by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hza_le z hz) (by positivity)
  have hzam_r : ∀ z ∈ ball (1 : ℂ) δ, ∀ m : ℕ, ‖z * a * q ^ m‖ ≤ r := fun z hz m ↦
    (hzam_le z hz m).trans (mul_le_of_le_one_right (by dsimp only [r]; linarith [norm_nonneg a])
      (pow_le_one₀ (norm_nonneg q) hq.le))
  have hslit : ∀ z ∈ ball (1 : ℂ) δ, ∀ m : ℕ, (1 - z * a * q ^ m) ∈ Complex.slitPlane :=
    fun z hz m ↦ Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      have hre : (z * a * q ^ m).re ≤ r := (Complex.re_le_norm _).trans (hzam_r z hz m)
      simp only [sub_re, one_re]; linarith
  let g : ℕ → ℂ → ℂ := fun m z ↦ Complex.log (1 - z * a * q ^ m)
  let g' : ℕ → ℂ → ℂ := fun m z ↦ -(a * q ^ m) / (1 - z * a * q ^ m)
  have hlog_sum : ∀ z ∈ ball (1 : ℂ) δ, Summable fun m : ℕ ↦ g m z := fun z hz ↦ by
    let C : ℝ := r ^ 2 * (1 - r)⁻¹ / 2 + r
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
      fun m ↦ ?_
    have hm1 : ‖-(z * a * q ^ m)‖ < 1 := by rw [norm_neg]; exact (hzam_r z hz m).trans_lt hr_lt
    have hbd := Complex.norm_log_one_add_le hm1
    rw [← sub_eq_add_neg, norm_neg] at hbd
    have hle1 : ‖z * a * q ^ m‖ ≤ r * ‖q‖ ^ m := hzam_le z hz m
    have hle2 : ‖z * a * q ^ m‖ ^ 2 ≤ r ^ 2 * ‖q‖ ^ m := by
      calc ‖z * a * q ^ m‖ ^ 2 ≤ (r * ‖q‖ ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
        _ = r ^ 2 * (‖q‖ ^ m * ‖q‖ ^ m) := by ring
        _ ≤ r ^ 2 * (1 * ‖q‖ ^ m) := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = r ^ 2 * ‖q‖ ^ m := by ring
    have hinv_nn : 0 ≤ (1 - ‖z * a * q ^ m‖)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr ((hzam_r z hz m).trans hr_lt.le))
    have hinv : (1 - ‖z * a * q ^ m‖)⁻¹ ≤ (1 - r)⁻¹ :=
      inv_anti₀ hr_pos (sub_le_sub_left (hzam_r z hz m) 1)
    dsimp only [g]
    calc ‖Complex.log (1 - z * a * q ^ m)‖
        ≤ ‖z * a * q ^ m‖ ^ 2 * (1 - ‖z * a * q ^ m‖)⁻¹ / 2 + ‖z * a * q ^ m‖ := hbd
      _ ≤ (r ^ 2 * ‖q‖ ^ m) * (1 - r)⁻¹ / 2 + r * ‖q‖ ^ m := by gcongr
      _ = C * ‖q‖ ^ m := by dsimp only [C]; ring
  have hexp_eq : ∀ z ∈ ball (1 : ℂ) δ, qPochhammerInf (z * a) q = Complex.exp (∑' m, g m z) := by
    intro z hz
    have heqN : ∀ N : ℕ, qPochhammer (z * a) q N = Complex.exp (∑ m ∈ Finset.range N, g m z) :=
      fun N ↦ by
        rw [qPochhammer_def, Complex.exp_sum]
        exact Finset.prod_congr rfl fun m _ ↦
          (Complex.exp_log (one_sub_ne_zero ((hzam_r z hz m).trans_lt hr_lt))).symm
    have ht2 := (Complex.continuous_exp.tendsto _).comp (hlog_sum z hz).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique (tendsto_qPochhammer hq (z * a))
      (by simpa only [Function.comp_def, ← heqN] using ht2)
  have htsum_deriv : HasDerivAt (fun z : ℂ ↦ ∑' m : ℕ, g m z) (∑' m : ℕ, g' m 1) 1 := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖a‖ / (1 - r)))
      isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected (fun m z hz ↦ ?_) (fun m z hz ↦ ?_)
      (mem_ball_self hδ) (hlog_sum 1 (mem_ball_self hδ)) (mem_ball_self hδ)
    · have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * a * q ^ m) (-(a * q ^ m)) z := by
        have h0 : HasDerivAt (fun u : ℂ ↦ u * (a * q ^ m)) (a * q ^ m) z := by
          simpa only [one_mul] using (hasDerivAt_id' z).mul_const (a * q ^ m)
        simpa only [zero_sub, mul_assoc] using (hasDerivAt_const z (1 : ℂ)).fun_sub h0
      exact hlin.clog (hslit z hz m)
    · dsimp only [g']; rw [norm_div, norm_neg, norm_mul, norm_pow]
      have hden : 1 - r ≤ ‖1 - z * a * q ^ m‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z * a * q ^ m); rw [norm_one] at this
        linarith [hzam_r z hz m]
      exact (div_le_div_of_nonneg_left (by positivity) hr_pos hden).trans_eq (by ring)
  have hexp_deriv : HasDerivAt (fun z : ℂ ↦ Complex.exp (∑' m, g m z))
      (-(qPochhammerInf a q * ∑' m : ℕ, a * q ^ m / (1 - a * q ^ m))) 1 := by
    have hcomp := htsum_deriv.cexp
    have hval : Complex.exp (∑' m, g m 1) = qPochhammerInf a q := by
      have := (hexp_eq 1 (mem_ball_self hδ)).symm; rwa [one_mul] at this
    have hneg : (∑' m, g' m 1) = -(∑' m : ℕ, a * q ^ m / (1 - a * q ^ m)) := by
      dsimp only [g']; simp_rw [one_mul, neg_div]; exact tsum_neg
    rw [hval, hneg, mul_neg] at hcomp; exact hcomp
  exact hexp_deriv.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz; exact hexp_eq z hz

private lemma hasDerivAt_thetaSum_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ 1 + ∑' n : ℕ, (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2))
      0 1 := by
  have hrad : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨B, hB0, hB⟩ := pow_q2_bd hq 4 hrad (by norm_num)
  let f : ℕ → ℂ → ℂ := fun n z ↦ (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)
  let f' : ℕ → ℂ → ℂ := fun n z ↦
    (((n + 1 : ℕ) : ℂ) * z ^ n - ((n + 1 : ℕ) : ℂ) * z ^ n / (z ^ (n + 1)) ^ 2) * q ^ ((n + 1) ^ 2)
  have htsum : HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, f n z) (∑' n : ℕ, f' n 1) 1 := by
    refine hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (16 * B * ‖q‖))
      isOpen_ball (convex_ball (1 : ℂ) (1 / 2)).isPreconnected
      (fun n z hz ↦ ?_) (fun n z hz ↦ ?_) (mem_ball_self hrad) ?_ (mem_ball_self hrad)
    · have hz_ne : z ≠ 0 := by
        have h1 := mem_ball_iff_norm.mp hz; have h2 := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, norm_sub_rev] at h2; exact norm_pos_iff.mp (by linarith)
      have hp : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * z ^ n) z := by
        simpa using hasDerivAt_pow (n + 1) z
      simpa [f, f', sub_eq_add_neg, neg_div] using
        (hp.fun_add (hp.inv (pow_ne_zero (n + 1) hz_ne))).mul_const (q ^ ((n + 1) ^ 2))
    · have h1 := mem_ball_iff_norm.mp hz
      have hlo : (1 / 2 : ℝ) ≤ ‖z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, norm_sub_rev] at this; linarith
      have hhi : ‖z‖ ≤ 2 := by
        have := norm_sub_norm_le z (1 : ℂ); rw [norm_one] at this; linarith
      have hnat : (n + 1 : ℝ) ≤ 2 ^ n := by
        induction n with | zero => norm_num | succ k ih =>
          rw [pow_succ]; push_cast at ih ⊢
          linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
      have ht1 : ‖((n + 1 : ℕ) : ℂ) * z ^ n‖ ≤ 4 ^ n := by
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact (by push_cast; gcongr : ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n ≤ 2 ^ n * 2 ^ n).trans_eq
          (by rw [← mul_pow]; norm_num)
      have ht2 : ‖((n + 1 : ℕ) : ℂ) * z ^ n / (z ^ (n + 1)) ^ 2‖ ≤ 8 * 4 ^ n := by
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, norm_pow]
        have hzpos : 0 < ‖z‖ := by linarith
        have hsim : ‖z‖ ^ n / (‖z‖ ^ (n + 1)) ^ 2 = (‖z‖ ^ (n + 2))⁻¹ := by
          rw [show (‖z‖ ^ (n + 1)) ^ 2 = ‖z‖ ^ n * ‖z‖ ^ (n + 2) by
            rw [← pow_mul, ← pow_add]; congr 1; ring,
            div_mul_eq_div_div, div_self (pow_ne_zero n hzpos.ne'), one_div]
        rw [mul_div_assoc, hsim]
        have hinv : (‖z‖ ^ (n + 2))⁻¹ ≤ 2 ^ (n + 2) := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity)
            ((inv_le_comm₀ hzpos (by norm_num)).mpr (by linarith)) (n + 2)
        calc ((n + 1 : ℕ) : ℝ) * (‖z‖ ^ (n + 2))⁻¹ ≤ 2 ^ n * 2 ^ (n + 2) := by push_cast; gcongr
          _ = 4 * 4 ^ n := by rw [pow_add, ← mul_assoc, mul_comm (2 ^ n), ← mul_pow]; norm_num; ring
          _ ≤ 8 * 4 ^ n := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
      have hqsq : 4 ^ n * ‖q‖ ^ ((n + 1) ^ 2) ≤ B * ‖q‖ * (1 / 2 : ℝ) ^ n := by
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_one]
        have hBn : (4 : ℝ) ^ n * ‖q‖ ^ (n ^ 2) ≤ B * (1 / 2 : ℝ) ^ n := by
          simpa [max_eq_right (by norm_num : (1 : ℝ) ≤ 4)] using hB n
        calc (4 : ℝ) ^ n * (‖q‖ ^ (n ^ 2) * ‖q‖ ^ (2 * n) * ‖q‖)
            = ((4 : ℝ) ^ n * ‖q‖ ^ (n ^ 2)) * ‖q‖ ^ (2 * n) * ‖q‖ := by ring
          _ ≤ (B * (1 / 2 : ℝ) ^ n) * 1 * ‖q‖ := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = B * ‖q‖ * (1 / 2 : ℝ) ^ n := by ring
      dsimp only [f']; rw [norm_mul, norm_pow]
      calc ‖((n + 1 : ℕ) : ℂ) * z ^ n - ((n + 1 : ℕ) : ℂ) * z ^ n / (z ^ (n + 1)) ^ 2‖ *
              ‖q‖ ^ ((n + 1) ^ 2)
          ≤ (‖((n + 1 : ℕ) : ℂ) * z ^ n‖ +
              ‖((n + 1 : ℕ) : ℂ) * z ^ n / (z ^ (n + 1)) ^ 2‖) * ‖q‖ ^ ((n + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ ≤ (4 ^ n + 8 * 4 ^ n) * ‖q‖ ^ ((n + 1) ^ 2) := by gcongr
        _ ≤ (16 * 4 ^ n) * ‖q‖ ^ ((n + 1) ^ 2) := by
            gcongr; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
        _ = 16 * (4 ^ n * ‖q‖ ^ ((n + 1) ^ 2)) := by ring
        _ ≤ 16 * (B * ‖q‖ * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = 16 * B * ‖q‖ * (1 / 2 : ℝ) ^ n := by ring
    · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
        fun n ↦ ?_
      dsimp only [f]
      simp only [one_pow, inv_one, show (1 : ℂ) + 1 = 2 by norm_num, norm_mul,
        Complex.norm_ofNat, norm_pow]
      have hle : n ≤ (n + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle)
        (by norm_num)
  have hzero : (∑' n : ℕ, f' n 1) = 0 := by simp [f']
  rw [hzero] at htsum
  simpa only [zero_add] using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_add htsum

/-- Derivative of `dPhiBivarSeries z q` with respect to `z` at `z = 1` equals
`phiF1Series q - phiF2Series q` for `‖q‖ < 1`. -/
theorem hasDerivAt_dPhiBivarSeries_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ dPhiBivarSeries z q) (phiF1Series q - phiF2Series q) 1 := by
  have hq2 := nsq_lt_one hq
  have hP1 : HasDerivAt (fun z : ℂ ↦ qPochhammerInf (-z * q) (q ^ 2)) (phiF2Series q) 1 := by
    have h := hasDerivAt_qPochhammerInf_mul_one hq2 (a := -q) (by rwa [norm_neg])
    have heq : (fun z : ℂ ↦ qPochhammerInf (z * (-q)) (q ^ 2)) =
        fun z : ℂ ↦ qPochhammerInf (-z * q) (q ^ 2) := funext fun z ↦ by congr 1; ring
    have hval : -(qPochhammerInf (-q) (q ^ 2) *
        ∑' m : ℕ, (-q) * (q ^ 2) ^ m / (1 - (-q) * (q ^ 2) ^ m)) = phiF2Series q := by
      rw [phiF2Series_def, ← mul_neg, ← tsum_neg]; congr 1
      refine tsum_congr fun m ↦ ?_
      rw [neg_mul, neg_div, neg_neg, sub_neg_eq_add,
        show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul, ← pow_succ']]
    rwa [heq, hval] at h
  have hP2_ne : qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  have hP2 : HasDerivAt (fun z : ℂ ↦ qPochhammerInf (-q ^ 2 / z) (q ^ 2))
      (-(qPochhammerInf (-q ^ 2) (q ^ 2) *
        ∑' m : ℕ, q ^ (2 * m + 2) / (1 + q ^ (2 * m + 2)))) 1 := by
    have h := hasDerivAt_qPochhammerInf_mul_one hq2 (a := -q ^ 2) (by rwa [norm_neg])
    have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-1 : ℂ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)
    have h1 : HasDerivAt (fun u : ℂ ↦ qPochhammerInf (u * (-q ^ 2)) (q ^ 2))
        (-(qPochhammerInf (-q ^ 2) (q ^ 2) *
          ∑' m : ℕ, (-q ^ 2) * (q ^ 2) ^ m / (1 - (-q ^ 2) * (q ^ 2) ^ m))) (1 : ℂ)⁻¹ := by
      rwa [inv_one]
    have hcomp := h1.comp (1 : ℂ) hinv
    have heq : ((fun u : ℂ ↦ qPochhammerInf (u * (-q ^ 2)) (q ^ 2)) ∘ fun z : ℂ ↦ z⁻¹) =
        fun z : ℂ ↦ qPochhammerInf (-q ^ 2 / z) (q ^ 2) :=
      funext fun z ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    have hval : -(qPochhammerInf (-q ^ 2) (q ^ 2) *
        ∑' m : ℕ, (-q ^ 2) * (q ^ 2) ^ m / (1 - (-q ^ 2) * (q ^ 2) ^ m)) * -1 =
        -(qPochhammerInf (-q ^ 2) (q ^ 2) *
          ∑' m : ℕ, q ^ (2 * m + 2) / (1 + q ^ (2 * m + 2))) := by
      rw [mul_neg_one, neg_neg, ← mul_neg, ← tsum_neg]; congr 1
      refine tsum_congr fun m ↦ ?_
      rw [neg_mul, neg_div, sub_neg_eq_add,
        show q ^ 2 * (q ^ 2) ^ m = q ^ (2 * m + 2) by rw [← pow_mul, ← pow_add]; congr 1; ring]
    rwa [heq, hval] at hcomp
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  have hQ : HasDerivAt (fun z : ℂ ↦ qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2 / z) (q ^ 2))
      (phiF3Series q) 1 := by
    have hdiv := (hasDerivAt_const (1 : ℂ) (qPochhammerInf (-q) q)).fun_div hP2
      (by simpa only [div_one] using hP2_ne)
    convert hdiv using 1
    rw [div_one, hev, phiF3Series_def]; field_simp; ring
  have hS := hasDerivAt_thetaSum_one hq
  have hterm1 : HasDerivAt (fun z : ℂ ↦ 1 - z * qPochhammerInf (-z * q) (q ^ 2))
      (-(qPochhammerInf (-q) (q ^ 2) + phiF2Series q)) 1 := by
    have hmul := (hasDerivAt_id' (1 : ℂ)).fun_mul hP1
    convert (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub hmul using 1
    simp only [one_mul, neg_one_mul, zero_sub]
  have hterm2 : HasDerivAt (fun z : ℂ ↦
      z * (qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2 / z) (q ^ 2)) *
        (1 + ∑' n : ℕ, (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)))
      (qPochhammerInf (-q) (q ^ 2) + phiF1Series q) 1 := by
    have h1 := ((hasDerivAt_id' (1 : ℂ)).fun_mul hQ).fun_mul hS
    convert h1 using 1
    have hQ1 : qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2 / 1) (q ^ 2) =
        qPochhammerInf (-q) (q ^ 2) := by
      rw [div_one, hev, mul_div_cancel_right₀ _ hP2_ne]
    have hS1 : (1 + ∑' n : ℕ, ((1 : ℂ) ^ (n + 1) + ((1 : ℂ) ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)) =
        1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
      congr 1; rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp only [one_pow, inv_one]; ring
    rw [hQ1, hS1, phiF1Series_def]; ring
  have htot : HasDerivAt (fun z : ℂ ↦ 1 - z * qPochhammerInf (-z * q) (q ^ 2) +
      z * (qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2 / z) (q ^ 2)) *
        (1 + ∑' n : ℕ, (z ^ (n + 1) + (z ^ (n + 1))⁻¹) * q ^ ((n + 1) ^ 2)))
      (phiF1Series q - phiF2Series q) 1 := by
    convert hterm1.fun_add hterm2 using 1; ring
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr one_ne_zero)]
    with z hz
  exact dPhiBivarSeries_eq_theta hq (Set.mem_compl_singleton_iff.mp hz)

/-- Derivative of `aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q` with respect to `z` at `z = 1`
equals `phiF1Series q - phiF2Series q` for `‖q‖ < 1`. -/
theorem hasDerivAt_aPhi_add_bPhi_neg_inv_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q)
      (phiF1Series q - phiF2Series q) 1 := by
  refine (hasDerivAt_dPhiBivarSeries_one hq).congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖q ^ 2 / z‖) 1 :=
    (continuousAt_const.div continuousAt_id one_ne_zero).norm
  have hlt1 : ‖q ^ 2 / (1 : ℂ)‖ < 1 := by rw [div_one]; exact nsq_lt_one hq
  filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr one_ne_zero),
    hcont.eventually (gt_mem_nhds hlt1)] with z hz hzq
  exact aPhiBivarSeries_add_bPhiBivarSeries_neg_inv_eq_dPhiBivarSeries hq
    (Set.mem_compl_singleton_iff.mp hz) hzq

end Papers.arxiv_2202_03329
