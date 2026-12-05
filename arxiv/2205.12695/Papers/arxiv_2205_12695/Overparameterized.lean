module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Thomas
   B. Schön, "Surprises in adversarially-trained linear regression", arXiv:2205.12695 (v1),
   https://arxiv.org/abs/2205.12695. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12695.SingleObservation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overparameterized Interpolation Thresholds and Minimum-Norm Solutions

Formalization under standard Lean axioms of the general-$n$ interpolation threshold theory, the
simultaneous minimum-$\ell_1$ / minimum-$\ell_2$ adversarial training theorem, repaired general-$n$
sufficient conditions for $\ell_p$ and projected $\ell_2$ attacks, boundary regimes ($\delta = 0$
and supercritical zero collapse), and a joint overparameterized witness from Sections 1.2, 2.2, and
3 of Antônio H. Ribeiro, Dave Zachariah, and Thomas B. Schön, *Surprises in adversarially-trained
linear regression* (`arXiv:2205.12695v1`).

## Main declarations

* `Papers.«arxiv-2205.12695».exists_rightInverse_of_rank_eq`,
  `Papers.«arxiv-2205.12695».interpThreshold`,
  `Papers.«arxiv-2205.12695».interpThreshold_nonneg`,
  `Papers.«arxiv-2205.12695».interpThreshold_pos_of_mul_eq_one`,
  `Papers.«arxiv-2205.12695».single_exists_rightInverse_interpThreshold_eq`.
* `Papers.«arxiv-2205.12695».empiricalAdvRisk_lt_of_not_mulVec_eq`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator`,
  `Papers.«arxiv-2205.12695».minNormSols_adversarialTraining`,
  `Papers.«arxiv-2205.12695».exists_minNormSols_adversarialTraining`.
* `Papers.«arxiv-2205.12695».minimizer_lp_attacks_repaired`,
  `Papers.«arxiv-2205.12695».minimizer_l2_attacks_repaired`,
  `Papers.«arxiv-2205.12695».minimizer_l2_attacks_repaired_of_rank_eq`.
* `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_zero_radius_iff`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_zero_radius_iff_normalEq`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_iff_eq_zero_of_gt`,
  `Papers.«arxiv-2205.12695».exists_overparameterized_witness`.

## Source correspondence

From `main.tex` (`arXiv:2205.12695v1`):

* Section 1.2 (`thm:min-norm-sols`) and Section 3 (`sec:overparameterized-models`, Proof of
  Theorem 2): `isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator`,
  `minNormSols_adversarialTraining`, `exists_minNormSols_adversarialTraining`,
  `exists_overparameterized_witness`.
* Section 3 (`sec:minimizer-lp-attacks`, `sec:minimizer-l2-attacks`): repaired general-$n$
  interpolation guarantees `minimizer_lp_attacks_repaired`, `minimizer_l2_attacks_repaired`, and
  `minimizer_l2_attacks_repaired_of_rank_eq` using `interpThreshold` on right inverses, plus
  `single_exists_rightInverse_interpThreshold_eq` recovering $\|x_1\|_p$ when $n = 1$.
* Section 2.2 (`main.tex` lines 282–286): boundary regimes
  `isMinOn_empiricalAdvRisk_zero_radius_iff` ($\delta = 0$ interpolating case),
  `isMinOn_empiricalAdvRisk_zero_radius_iff_normalEq` ($\delta = 0$ general least-squares normal
  equations), and `isMinOn_empiricalAdvRisk_iff_eq_zero_of_gt` (finite-$\delta$ collapse to
  $\beta = 0$).

## Formalization notes

In `arXiv:2205.12695v1`, Propositions 4 (`sec:minimizer-lp-attacks`) and 5
(`sec:minimizer-l2-attacks`) state entrywise thresholds $\gamma_{\min}(X)$ and
$\gamma_{\min}(X Q^\top)$ for arbitrary $n$. While valid at $n = 1$ (`minimizer_lp_attacks_single`,
`minimizer_l2_attacks_single`), both fail for $n \ge 2$
(`Papers.«arxiv-2205.12695».Counterexamples`) and are repaired here for general $n \ge 1$ via
right-inverse column norms (`interpThreshold`, `minimizer_lp_attacks_repaired`,
`minimizer_l2_attacks_repaired`), preserving Theorem 2 (`minNormSols_adversarialTraining`)
unconditionally under $\mathrm{rank}(X) = n$.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2205_12695

/-! ### 1. Right Inverses and Column-Norm Interpolation Threshold -/

section RightInverseThreshold

/-- Every full-row-rank matrix $X \in \mathbb{R}^{n \times m}$ ($\mathrm{rank}(X) = n$) admits a
right inverse $B \in \mathbb{R}^{m \times n}$ satisfying $X B = I_n$. -/
theorem exists_rightInverse_of_rank_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ, X * B = 1 := by
  classical
  have hrange : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hX, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcol : ∀ k : Fin n, ∃ b : Fin m → ℝ, X *ᵥ b = Pi.single k 1 := fun k ↦ by
    have hmem : (Pi.single k 1 : Fin n → ℝ) ∈ LinearMap.range X.mulVecLin :=
      hrange ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, hb⟩
  choose b hb using hcol
  refine ⟨Matrix.of fun j k ↦ b k j, ?_⟩
  ext i k
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
    using congrFun (hb k) i

/-- Column-$\ell_q$ interpolation threshold
$\bar{\delta}_q(B) = (n \max_{k} \|B_{\cdot, k}\|_q)^{-1}$ associated to a right inverse
$B \in \mathbb{R}^{m \times n}$ ($0$ when $n = 0$). -/
def interpThreshold (q : ℝ≥0∞) {n m : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    ((n : ℝ) *
      (Finset.univ.sup' h fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖))⁻¹
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2205.12695».interpThreshold`. -/
lemma interpThreshold_def (q : ℝ≥0∞) {n m : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    interpThreshold q B =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        ((n : ℝ) *
          (Finset.univ.sup' h fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖))⁻¹
      else 0 := by
  rfl

/-- Nonnegativity of `Papers.«arxiv-2205.12695».interpThreshold` for $q \ge 1$. -/
theorem interpThreshold_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] {n m : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ interpThreshold q B := by
  by_cases hs : (Finset.univ : Finset (Fin n)).Nonempty
  · rw [interpThreshold_def, dite_eq_left hs]
    obtain ⟨k₀, hk₀⟩ := hs
    have hsup : 0 ≤ Finset.univ.sup' ⟨k₀, hk₀⟩
        (fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖) :=
      le_trans (norm_nonneg _)
        (Finset.le_sup' (fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖) hk₀)
    positivity
  · rw [interpThreshold_def, dite_eq_right hs]

/-- Strict positivity of `Papers.«arxiv-2205.12695».interpThreshold` for any right inverse
$B \in \mathbb{R}^{m \times n}$ satisfying $X B = I_n$ when $n \ge 1$ and $q \ge 1$. -/
theorem interpThreshold_pos_of_mul_eq_one (q : ℝ≥0∞) [Fact (1 ≤ q)] {n m : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ} (hXB : X * B = 1) :
    0 < interpThreshold q B := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let k₀ : Fin n := ⟨0, hn_pos⟩
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  have hcol_ne : WithLp.toLp q (fun j : Fin m ↦ B j k₀) ≠ 0 := by
    intro h0
    have hzero_fun : (fun j : Fin m ↦ B j k₀) = 0 := congrArg WithLp.ofLp h0
    have h1 : (X * B) k₀ k₀ = 1 := by rw [hXB, Matrix.one_apply_eq]
    have hmul0 : (X * B) k₀ k₀ = 0 := by
      change (X *ᵥ fun j ↦ B j k₀) k₀ = 0
      rw [hzero_fun, Matrix.mulVec_zero, Pi.zero_apply]
    linarith
  have hcol_pos : 0 < ‖WithLp.toLp q (fun j : Fin m ↦ B j k₀)‖ := norm_pos_iff.mpr hcol_ne
  have hsup_pos : 0 < Finset.univ.sup' hs
      (fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖) :=
    lt_of_lt_of_le hcol_pos
      (Finset.le_sup' (fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖)
        (Finset.mem_univ k₀))
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rw [interpThreshold_def, dite_eq_left hs]
  positivity

/-- In the single-observation regime ($n = 1$) with $X \ne 0$, there exists an optimal right
inverse $B \in \mathbb{R}^{m \times 1}$ satisfying $X B = I_1$ whose column-norm threshold
`interpThreshold q B` equals the exact single-row threshold $\|x_1\|_p \ge \gamma_{\min}(X)$. -/
theorem single_exists_rightInverse_interpThreshold_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} (hX : X ≠ 0) :
    ∃ B : Matrix (Fin m) (Fin 1) ℝ,
      X * B = 1 ∧ interpThreshold q B = ‖WithLp.toLp p (X 0)‖ ∧
        gammaMin X ≤ interpThreshold q B := by
  have hex : ∃ j : Fin m, X 0 j ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext i j
    rw [Fin.eq_zero i]
    exact h j
  obtain ⟨j₀, hj₀⟩ := hex
  have hx_ne : WithLp.toLp p (X 0) ≠ 0 := by
    intro h0
    exact hj₀ (congrFun (congrArg WithLp.ofLp h0) j₀)
  have hx_pos : 0 < ‖WithLp.toLp p (X 0)‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨u, hu_norm, hux⟩ :=
    ProbabilityTheory.exists_norm_eq_one_and_dotProduct_eq
      (ENNReal.isConjExponent_comm.mp hpq) hx_ne
  let B : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun j _ ↦ u.ofLp j / ‖WithLp.toLp p (X 0)‖
  have hXB : X * B = 1 := by
    ext i k
    rw [Fin.eq_zero i, Fin.eq_zero k, Matrix.one_apply_eq, Matrix.mul_apply]
    have hdot : (∑ j : Fin m, X 0 j * B j 0) =
        dotProduct (X 0) ((‖WithLp.toLp p (X 0)‖)⁻¹ • u.ofLp) := by
      simp [B, dotProduct, div_eq_inv_mul]
    rw [hdot, dotProduct_smul, dotProduct_comm (X 0) u.ofLp, hux, smul_eq_mul,
      inv_mul_cancel₀ hx_pos.ne']
  have hthresh : interpThreshold q B = ‖WithLp.toLp p (X 0)‖ := by
    have hs : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [interpThreshold_def, dite_eq_left hs]
    have hsup : (Finset.univ.sup' hs fun k : Fin 1 ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖) =
        (‖WithLp.toLp p (X 0)‖)⁻¹ := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
      simp only [huniv, Finset.sup'_singleton]
      have hlp : WithLp.toLp q (fun j : Fin m ↦ B j 0) =
          (‖WithLp.toLp p (X 0)‖)⁻¹ • u := by
        ext j
        simp [B, div_eq_inv_mul]
      rw [hlp, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    rw [hsup, Nat.cast_one, one_mul, inv_inv]
  have hgamma : gammaMin X ≤ interpThreshold q B := by
    rw [hthresh]
    exact le_trans (gammaMin_le_abs_of_ne_zero hj₀) (PiLp.norm_apply_le (WithLp.toLp p (X 0)) j₀)
  exact ⟨B, hXB, hthresh, hgamma⟩

end RightInverseThreshold

/-! ### 2. General-$n$ Interpolation Theorem and Repaired Thresholds -/

section GeneralThresholdAndMainTheorem

private lemma sq_mean_le_mean_sq {n : ℕ} [NeZero n] (a : Fin n → ℝ) :
    ((∑ i : Fin n, a i) / (n : ℝ)) ^ 2 ≤ (∑ i : Fin n, a i ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let μ : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hexpand : (∑ i : Fin n, (a i - μ) ^ 2) =
      (∑ i : Fin n, a i ^ 2) - (n : ℝ) * μ ^ 2 := by
    have h1 : (∑ i : Fin n, (a i - μ) ^ 2) =
        (∑ i : Fin n, a i ^ 2) - 2 * μ * (∑ i : Fin n, a i) + (n : ℝ) * μ ^ 2 := by
      calc
        (∑ i : Fin n, (a i - μ) ^ 2)
            = ∑ i : Fin n, (a i ^ 2 - 2 * μ * a i + μ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin n, a i ^ 2) - (∑ i : Fin n, 2 * μ * a i) + (∑ _i : Fin n, μ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, a i ^ 2) - 2 * μ * (∑ i : Fin n, a i) + (n : ℝ) * μ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hμ : ∑ i : Fin n, a i = (n : ℝ) * μ := by
      dsimp [μ]
      field_simp
    rw [h1, hμ]
    ring
  have hle : (n : ℝ) * μ ^ 2 ≤ ∑ i : Fin n, a i ^ 2 := by linarith
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- For any right inverse $B$ with $X B = I_n$ ($n \ge 1$) and disturbance radius
$0 < \delta < \bar{\delta}_q(B)$, every non-interpolating parameter vector $\beta$ ($X\beta \ne y$)
has strictly larger empirical $\ell_p$-adversarial risk than any minimum-$\ell_q$-norm interpolator
$\beta^\star$. -/
theorem empiricalAdvRisk_lt_of_not_mulVec_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hXB : X * B = 1) {y : Fin n → ℝ} {δ : ℝ}
    (hδpos : 0 < δ) (hδlt : δ < interpThreshold q B) {βStar β : Fin m → ℝ}
    (hStar : IsMinNormInterpolator q X y βStar) (hneq : X *ᵥ β ≠ y) :
    ProbabilityTheory.empiricalAdvRisk p X y δ βStar <
      ProbabilityTheory.empiricalAdvRisk p X y δ β := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hs fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖
  have hthresh_pos : 0 < interpThreshold q B := interpThreshold_pos_of_mul_eq_one q hXB
  have hthresh_eq : interpThreshold q B = ((n : ℝ) * M)⁻¹ := by
    rw [interpThreshold_def, dite_eq_left hs]
  rw [hthresh_eq] at hδlt hthresh_pos
  have hnM_pos : 0 < (n : ℝ) * M := inv_pos.mp hthresh_pos
  have hδnM : δ * ((n : ℝ) * M) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hδlt hnM_pos
    rwa [inv_mul_cancel₀ hnM_pos.ne'] at hmul
  let r : Fin n → ℝ := y - X *ᵥ β
  have hr_sum_pos : 0 < ∑ k : Fin n, |r k| := by
    by_contra hle
    have hzero : ∑ k : Fin n, |r k| = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg _)] at hzero
    apply hneq
    ext k
    have hrk : r k = 0 := abs_eq_zero.mp (hzero k (Finset.mem_univ k))
    dsimp [r] at hrk
    linarith
  let rBar : ℝ := (∑ k : Fin n, |r k|) / (n : ℝ)
  have hrBar_pos : 0 < rBar := div_pos hr_sum_pos hn_cast
  let βTilde : Fin m → ℝ := β + B *ᵥ r
  have hβTilde : X *ᵥ βTilde = y := by
    dsimp [βTilde, r]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec, add_sub_cancel]
  have hBr_norm : ‖WithLp.toLp q (B *ᵥ r)‖ ≤ ((n : ℝ) * M) * rBar := by
    have hdecomp : WithLp.toLp q (B *ᵥ r) =
        ∑ k : Fin n, r k • WithLp.toLp q (fun j : Fin m ↦ B j k) := by
      apply (WithLp.linearEquiv q ℝ (Fin m → ℝ)).injective
      ext j
      rw [map_sum, Finset.sum_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hdecomp]
    calc
      ‖∑ k : Fin n, r k • WithLp.toLp q (fun j : Fin m ↦ B j k)‖
          ≤ ∑ k : Fin n, ‖r k • WithLp.toLp q (fun j : Fin m ↦ B j k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, |r k| * ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin n, |r k| * M := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin n ↦ ‖WithLp.toLp q (fun j : Fin m ↦ B j k)‖) hk)
          (abs_nonneg _)
      _ = (∑ k : Fin n, |r k|) * M := (Finset.sum_mul _ _ _).symm
      _ = ((n : ℝ) * M) * rBar := by
        dsimp [rBar]
        field_simp
  have hStar_le : ‖WithLp.toLp q βStar‖ ≤ ‖WithLp.toLp q β‖ + ((n : ℝ) * M) * rBar := by
    have htri : ‖WithLp.toLp q βTilde‖ ≤ ‖WithLp.toLp q β‖ + ‖WithLp.toLp q (B *ᵥ r)‖ := by
      have hadd : WithLp.toLp q βTilde = WithLp.toLp q β + WithLp.toLp q (B *ᵥ r) := rfl
      rw [hadd]
      exact norm_add_le _ _
    exact le_trans (hStar.norm_le hβTilde) (le_trans htri (by linarith))
  have hlin_lt : δ * ‖WithLp.toLp q βStar‖ < rBar + δ * ‖WithLp.toLp q β‖ := by
    calc
      δ * ‖WithLp.toLp q βStar‖
          ≤ δ * (‖WithLp.toLp q β‖ + ((n : ℝ) * M) * rBar) := by gcongr
      _ = (δ * ((n : ℝ) * M)) * rBar + δ * ‖WithLp.toLp q β‖ := by ring
      _ < 1 * rBar + δ * ‖WithLp.toLp q β‖ := by gcongr
      _ = rBar + δ * ‖WithLp.toLp q β‖ := by ring
  have hmean_eq : rBar + δ * ‖WithLp.toLp q β‖ =
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖)) / (n : ℝ) := by
    dsimp [rBar, r]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsq_lt : δ ^ 2 * ‖WithLp.toLp q βStar‖ ^ 2 <
      (rBar + δ * ‖WithLp.toLp q β‖) ^ 2 := by
    have hpow := pow_lt_pow_left₀ hlin_lt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [mul_pow] at hpow
  have hjensen : (rBar + δ * ‖WithLp.toLp q β‖) ^ 2 ≤
      ProbabilityTheory.empiricalAdvRisk p X y δ β := by
    rw [hmean_eq, dualFormulationAdversarialRisk hpq X y hδpos.le β]
    exact sq_mean_le_mean_sq fun i ↦ |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖
  rw [empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hStar.mulVec_eq hδpos.le]
  exact lt_of_lt_of_le hsq_lt hjensen

/-- Exact general-$n$ characterization below the right-inverse threshold: if $X B = I_n$ ($n \ge 1$)
and $0 < \delta < \bar{\delta}_q(B)$, then $\beta$ globally minimizes
`ProbabilityTheory.empiricalAdvRisk p X y δ` if and only if $\beta$ is a minimum-$\ell_q$-norm
linear interpolator of $(X, y)$. -/
theorem isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ} (hXB : X * B = 1)
    (y : Fin n → ℝ) {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < interpThreshold q B)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β ↔
      IsMinNormInterpolator q X y β := by
  have hy_mem : y ∈ LinearMap.range X.mulVecLin := by
    refine ⟨B *ᵥ y, ?_⟩
    change X *ᵥ (B *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec]
  exact isMinOn_empiricalAdvRisk_iff_of_lt hpq hδpos
    (exists_isMinNormInterpolator_of_mem_range q hy_mem)
    (fun hStar hneq ↦ empiricalAdvRisk_lt_of_not_mulVec_eq hpq hXB hδpos hδlt hStar hneq) β

/-- Simultaneous minimum-norm interpolation theorem: if $X \in \mathbb{R}^{n \times m}$ ($n \ge 1$)
has full row rank $\mathrm{rank}(X) = n$, then there exists $\bar{\delta} > 0$ such that for every
$0 < \delta < \bar{\delta}$, the global minimizers of $R_\infty^{\mathrm{adv}}(\cdot; \delta)$ are
precisely the minimum-$\ell_1$-norm interpolators $\hat{\beta}^{\mathrm{min}\text{-}\ell_1}$ and
the global minimizers of $R_2^{\mathrm{adv}}(\cdot; \delta)$ are precisely the
minimum-$\ell_2$-norm interpolator $\hat{\beta}^{\mathrm{min}\text{-}\ell_2}$. -/
theorem minNormSols_adversarialTraining {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    (hX : X.rank = n) (y : Fin n → ℝ) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 < δ → δ < δBar →
      (∀ β₁ : Fin m → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ β₁ ↔
          IsMinL1Interpolator X y β₁) ∧
      (∀ β₂ : Fin m → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β₂ ↔
          IsMinL2Interpolator X y β₂) := by
  obtain ⟨B, hXB⟩ := exists_rightInverse_of_rank_eq hX
  let δBar : ℝ := min (interpThreshold 1 B) (interpThreshold 2 B)
  have hδBar_pos : 0 < δBar :=
    lt_min (interpThreshold_pos_of_mul_eq_one 1 hXB) (interpThreshold_pos_of_mul_eq_one 2 hXB)
  refine ⟨δBar, hδBar_pos, fun δ hδpos hδlt ↦ ⟨fun β₁ ↦ ?_, fun β₂ ↦ ?_⟩⟩
  · rw [isMinL1Interpolator_iff]
    exact isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator
      ENNReal.HolderConjugate.top_one hXB y hδpos (lt_of_lt_of_le hδlt (min_le_left _ _)) β₁
  · rw [isMinL2Interpolator_iff]
    exact isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator
      (inferInstance : (2 : ℝ≥0∞).HolderConjugate 2) hXB y hδpos
      (lt_of_lt_of_le hδlt (min_le_right _ _)) β₂

/-- Existential packaging of Theorem 2 (`thm:min-norm-sols`): if $X \in \mathbb{R}^{n \times m}$
($n \ge 1$) has full row rank $\mathrm{rank}(X) = n$, then there exist a minimum-$\ell_1$-norm
interpolator $\beta_1$, a unique minimum-$\ell_2$-norm interpolator $\beta_2$, and a positive
threshold $\bar{\delta} > 0$ such that for all $0 < \delta < \bar{\delta}$, $\beta_1$ globally
minimizes $R_\infty^{\mathrm{adv}}(\cdot; \delta)$ and $\beta_2$ globally minimizes
$R_2^{\mathrm{adv}}(\cdot; \delta)$. -/
theorem exists_minNormSols_adversarialTraining {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (hX : X.rank = n) (y : Fin n → ℝ) :
    ∃ (β₁ β₂ : Fin m → ℝ) (δBar : ℝ),
      IsMinL1Interpolator X y β₁ ∧
      IsMinL2Interpolator X y β₂ ∧
      (∀ β' : Fin m → ℝ, IsMinL2Interpolator X y β' → β' = β₂) ∧
      0 < δBar ∧
      ∀ δ : ℝ, 0 < δ → δ < δBar →
        IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ β₁ ∧
        IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β₂ := by
  obtain ⟨β₁, hβ₁⟩ := exists_isMinL1Interpolator_of_rank_eq hX y
  obtain ⟨β₂, hβ₂, hβ₂_uniq⟩ := existsUnique_isMinL2Interpolator_of_rank_eq hX y
  obtain ⟨δBar, hδBar, hfor⟩ := minNormSols_adversarialTraining X hX y
  refine ⟨β₁, β₂, δBar, hβ₁, hβ₂, hβ₂_uniq, hδBar, fun δ hδpos hδlt ↦ ?_⟩
  exact ⟨((hfor δ hδpos hδlt).1 β₁).mpr hβ₁, ((hfor δ hδpos hδlt).2 β₂).mpr hβ₂⟩

/-- General-$n$ interpolation guarantee for $\ell_p$-adversarial training: for any right inverse
$B \in \mathbb{R}^{m \times n}$ satisfying $X B = I_n$ and any $0 < \delta < \bar{\delta}_q(B)$,
every global minimizer $\beta$ of `ProbabilityTheory.empiricalAdvRisk p X y δ` satisfies
$X\beta = y$. -/
theorem minimizer_lp_attacks_repaired {n m : ℕ} [NeZero n] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {X : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hXB : X * B = 1) (y : Fin n → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδlt : δ < interpThreshold q B) {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β) :
    X *ᵥ β = y :=
  ((isMinOn_empiricalAdvRisk_iff_isMinNormInterpolator hpq hXB y hδpos hδlt β).mp hmin).mulVec_eq

/-- General-$n$ interpolation guarantee for $\ell_2$-adversarial training under orthonormal
row-space projection $Q \in \mathbb{R}^{n \times m}$: when $Q Q^\top = I_n$, $(X Q^\top) Q = X$,
and $\mathrm{rank}(X Q^\top) = n$, for any $0 < \delta < \bar{\delta}_2(Q^\top (X Q^\top)^{-1})$,
every global minimizer $\beta$ of `ProbabilityTheory.empiricalAdvRisk 2 X y δ` satisfies
$X\beta = y$. -/
theorem minimizer_l2_attacks_repaired {n m : ℕ} [NeZero n] {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X) (hRank : (X * Qᵀ).rank = n) (y : Fin n → ℝ)
    {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < interpThreshold 2 (Qᵀ * (X * Qᵀ)⁻¹))
    {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β) :
    X *ᵥ β = y := by
  obtain ⟨R, hR⟩ := exists_rightInverse_of_rank_eq hRank
  have hdet : IsUnit (X * Qᵀ).det :=
    IsUnit.of_mul_eq_one R.det (by rw [← Matrix.det_mul, hR, Matrix.det_one])
  have hinv : (X * Qᵀ) * (X * Qᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv (X * Qᵀ) hdet
  have hXB : X * (Qᵀ * (X * Qᵀ)⁻¹) = 1 := by
    calc
      X * (Qᵀ * (X * Qᵀ)⁻¹) = ((X * Qᵀ) * Q) * (Qᵀ * (X * Qᵀ)⁻¹) := by rw [hXQ]
      _ = (X * Qᵀ) * (Q * Qᵀ) * (X * Qᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (X * Qᵀ) * 1 * (X * Qᵀ)⁻¹ := by rw [hQ]
      _ = (X * Qᵀ) * (X * Qᵀ)⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := hinv
  exact minimizer_lp_attacks_repaired
    (inferInstance : (2 : ℝ≥0∞).HolderConjugate 2) hXB y hδpos hδlt hmin

/-- Full-row-rank variant of `Papers.«arxiv-2205.12695».minimizer_l2_attacks_repaired`: when
$\mathrm{rank}(X) = n$, $Q Q^\top = I_n$, and $(X Q^\top) Q = X$, full row rank of $X Q^\top$ is
deduced automatically from any right inverse of $X$, so every global minimizer $\beta$ of
$R_2^{\mathrm{adv}}(\cdot; \delta)$ for $0 < \delta < \bar{\delta}_2(Q^\top (X Q^\top)^{-1})$
satisfies $X\beta = y$. -/
theorem minimizer_l2_attacks_repaired_of_rank_eq {n m : ℕ} [NeZero n]
    {X Q : Matrix (Fin n) (Fin m) ℝ} (hX : X.rank = n) (hQ : Q * Qᵀ = 1)
    (hXQ : (X * Qᵀ) * Q = X) (y : Fin n → ℝ) {δ : ℝ} (hδpos : 0 < δ)
    (hδlt : δ < interpThreshold 2 (Qᵀ * (X * Qᵀ)⁻¹)) {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β) :
    X *ᵥ β = y := by
  obtain ⟨B, hXB⟩ := exists_rightInverse_of_rank_eq hX
  have hmul : (X * Qᵀ) * (Q * B) = 1 := by
    calc
      (X * Qᵀ) * (Q * B) = ((X * Qᵀ) * Q) * B := by simp only [Matrix.mul_assoc]
      _ = X * B := by rw [hXQ]
      _ = 1 := hXB
  have hRank : (X * Qᵀ).rank = n := by
    have hrange : LinearMap.range (X * Qᵀ).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro v _
      refine ⟨(Q * B) *ᵥ v, ?_⟩
      change (X * Qᵀ) *ᵥ ((Q * B) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [Matrix.rank, hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact minimizer_l2_attacks_repaired hQ hXQ hRank y hδpos hδlt hmin

end GeneralThresholdAndMainTheorem

/-! ### 3. Zero-Radius, Supercritical Collapse, and Joint Overparameterized Witness -/

section BoundaryRegimesAndWitness

/-- At zero disturbance radius ($\delta = 0$), when $y$ lies in the column space of $X$ ($n \ge 1$),
a parameter vector $\beta$ globally minimizes `ProbabilityTheory.empiricalAdvRisk p X y 0` if and
only if $X\beta = y$ (all linear interpolators tie, in contrast to $0 < \delta < \bar{\delta}$). -/
theorem isMinOn_empiricalAdvRisk_zero_radius_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ} (hy : y ∈ LinearMap.range X.mulVecLin)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y 0) Set.univ β ↔ X *ᵥ β = y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨β₀, hβ₀⟩ := hy
    change X *ᵥ β₀ = y at hβ₀
    have hle := hmin β₀ (Set.mem_univ β₀)
    rw [ProbabilityTheory.empiricalAdvRisk_zero_radius,
      ProbabilityTheory.empiricalAdvRisk_zero_radius, Fintype.card_fin, hβ₀] at hle
    have h0 : (∑ i : Fin n, (y i - y i) ^ 2) / (n : ℝ) = 0 := by simp
    rw [h0] at hle
    have hnonneg : 0 ≤ ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_zero : ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 = 0 := by
      have hdiv_nonneg : 0 ≤ (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) / (n : ℝ) :=
        div_nonneg hnonneg hn_pos.le
      exact (div_eq_zero_iff.mp (le_antisymm hle hdiv_nonneg)).resolve_right hn_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsum_zero
    ext i
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum_zero i (Finset.mem_univ i)))).symm
  · intro hxy β' _
    rw [ProbabilityTheory.empiricalAdvRisk_zero_radius, Fintype.card_fin, hxy]
    have h0 : (∑ i : Fin n, (y i - y i) ^ 2) / (n : ℝ) = 0 := by simp
    rw [h0]
    exact ProbabilityTheory.empiricalAdvRisk_nonneg p X y 0 β'

/-- General zero-radius ($\delta = 0$) least-squares normal-equation characterization without
assuming $y \in \mathrm{range}(X)$: for any $n \ge 1$ and $p \in [1, \infty]$, $\beta$ globally
minimizes `ProbabilityTheory.empiricalAdvRisk p X y 0` if and only if
$X^\top X \beta = X^\top y$. -/
theorem isMinOn_empiricalAdvRisk_zero_radius_iff_normalEq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y 0) Set.univ β ↔
      Xᵀ *ᵥ (X *ᵥ β) = Xᵀ *ᵥ y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hexpand : ∀ h : Fin m → ℝ,
      (∑ i : Fin n, (y i - (X *ᵥ (β + h)) i) ^ 2) =
        (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) -
          2 * dotProduct h (Xᵀ *ᵥ (y - X *ᵥ β)) +
          ∑ i : Fin n, ((X *ᵥ h) i) ^ 2 := by
    intro h
    have hres_split : y - X *ᵥ (β + h) = (y - X *ᵥ β) - X *ᵥ h := by
      rw [Matrix.mulVec_add, sub_sub]
    calc
      (∑ i : Fin n, (y i - (X *ᵥ (β + h)) i) ^ 2) =
          ∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2 -
            2 * (y i - (X *ᵥ β) i) * (X *ᵥ h) i + ((X *ᵥ h) i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : y i - (X *ᵥ (β + h)) i = (y i - (X *ᵥ β) i) - (X *ᵥ h) i :=
          congrFun hres_split i
        rw [hi]
        ring
      _ = (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) -
            (∑ i : Fin n, 2 * (y i - (X *ᵥ β) i) * (X *ᵥ h) i) +
            ∑ i : Fin n, ((X *ᵥ h) i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) -
            2 * dotProduct h (Xᵀ *ᵥ (y - X *ᵥ β)) +
            ∑ i : Fin n, ((X *ᵥ h) i) ^ 2 := by
        have hcross : (∑ i : Fin n, 2 * (y i - (X *ᵥ β) i) * (X *ᵥ h) i) =
            2 * dotProduct h (Xᵀ *ᵥ (y - X *ᵥ β)) := by
          have hdot : dotProduct (y - X *ᵥ β) (X *ᵥ h) =
              dotProduct h (Xᵀ *ᵥ (y - X *ᵥ β)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          rw [← hdot, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.sub_apply]
          ring
        rw [hcross]
  rw [isMinOn_iff]
  constructor
  · intro hmin
    let g : Fin m → ℝ := Xᵀ *ᵥ (y - X *ᵥ β)
    let D : ℝ := dotProduct g g
    let C : ℝ := ∑ i : Fin n, ((X *ᵥ g) i) ^ 2
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hquad : ∀ t : ℝ, 2 * t * D ≤ t ^ 2 * C := by
      intro t
      have hle := hmin (β + t • g) (Set.mem_univ (β + t • g))
      rw [ProbabilityTheory.empiricalAdvRisk_zero_radius,
        ProbabilityTheory.empiricalAdvRisk_zero_radius, Fintype.card_fin] at hle
      have hsum_le : (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) ≤
          ∑ i : Fin n, (y i - (X *ᵥ (β + t • g)) i) ^ 2 :=
        (div_le_div_iff_of_pos_right hn_pos).mp hle
      have hdot_t : dotProduct (t • g) g = t * D := by
        rw [smul_dotProduct, smul_eq_mul]
      have hsq_t : (∑ i : Fin n, ((X *ᵥ (t • g)) i) ^ 2) = t ^ 2 * C := by
        dsimp [C]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hexp_t := hexpand (t • g)
      change (∑ i : Fin n, (y i - (X *ᵥ (β + t • g)) i) ^ 2) =
        (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) - 2 * dotProduct (t • g) g +
          ∑ i : Fin n, ((X *ᵥ (t • g)) i) ^ 2 at hexp_t
      rw [hdot_t, hsq_t] at hexp_t
      linarith
    have hC1_pos : (0 : ℝ) < C + 1 := by positivity
    have hspec := hquad (D / (C + 1))
    have hmul : (2 * (D / (C + 1)) * D) * (C + 1) ^ 2 ≤
        ((D / (C + 1)) ^ 2 * C) * (C + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hspec (sq_nonneg (C + 1))
    have hlhs : (2 * (D / (C + 1)) * D) * (C + 1) ^ 2 = 2 * D ^ 2 * C + 2 * D ^ 2 := by
      field_simp
    have hrhs : ((D / (C + 1)) ^ 2 * C) * (C + 1) ^ 2 = D ^ 2 * C := by
      field_simp
    rw [hlhs, hrhs] at hmul
    have hD2_zero : D ^ 2 = 0 := by
      linarith [sq_nonneg D, mul_nonneg (sq_nonneg D) hC_nonneg]
    have hD_zero : D = 0 := sq_eq_zero_iff.mp hD2_zero
    have hsum_zero : ∑ j : Fin m, g j ^ 2 = 0 := by
      have hdot0 : dotProduct g g = 0 := hD_zero
      rw [dotProduct] at hdot0
      simpa only [sq] using hdot0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsum_zero
    have hg_zero : g = 0 := by
      ext j
      exact sq_eq_zero_iff.mp (hsum_zero j (Finset.mem_univ j))
    have hsub_zero : Xᵀ *ᵥ y - Xᵀ *ᵥ (X *ᵥ β) = 0 := by
      simpa [g, Matrix.mulVec_sub] using hg_zero
    exact (sub_eq_zero.mp hsub_zero).symm
  · intro hnorm β' _
    have hres_zero : Xᵀ *ᵥ (y - X *ᵥ β) = 0 := by
      rw [Matrix.mulVec_sub, hnorm, sub_self]
    have hβ' : β' = β + (β' - β) := by
      ext j
      simp
    have hexp := hexpand (β' - β)
    rw [hres_zero, dotProduct_zero, mul_zero, sub_zero] at hexp
    have hsq_nonneg : 0 ≤ ∑ i : Fin n, ((X *ᵥ (β' - β)) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_le : (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) ≤
        ∑ i : Fin n, (y i - (X *ᵥ β') i) ^ 2 := by
      rw [hβ', hexp]
      linarith
    rw [ProbabilityTheory.empiricalAdvRisk_zero_radius,
      ProbabilityTheory.empiricalAdvRisk_zero_radius, Fintype.card_fin]
    exact div_le_div_of_nonneg_right hsum_le hn_pos.le

/-- Finite-$\delta$ collapse to the zero predictor: when $n \ge 1$ and $\delta > \|x_i\|_p$ for
every sample row $i$, $\beta$ globally minimizes `ProbabilityTheory.empiricalAdvRisk p X y δ` if
and only if $\beta = 0$. -/
theorem isMinOn_empiricalAdvRisk_iff_eq_zero_of_gt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {δ : ℝ} (hδgt : ∀ i : Fin n, ‖WithLp.toLp p (X i)‖ < δ)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β ↔ β = 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hδpos : 0 < δ := lt_of_le_of_lt (norm_nonneg _) (hδgt ⟨0, hn_pos⟩)
  have hstrict : ∀ β' : Fin m → ℝ, β' ≠ 0 →
      ProbabilityTheory.empiricalAdvRisk p X y δ 0 <
        ProbabilityTheory.empiricalAdvRisk p X y δ β' := by
    intro β' hβ'
    have hβ'_pos : 0 < ‖WithLp.toLp q β'‖ :=
      norm_pos_iff.mpr fun h ↦ hβ' (congrArg WithLp.ofLp h)
    have hrow : ∀ i : Fin n,
        y i ^ 2 < (|y i - (X *ᵥ β') i| + δ * ‖WithLp.toLp q β'‖) ^ 2 := fun i ↦ by
      have hholder : |(X *ᵥ β') i| ≤ ‖WithLp.toLp p (X i)‖ * ‖WithLp.toLp q β'‖ :=
        ProbabilityTheory.abs_dotProduct_le_lp_mul_lq hpq (WithLp.toLp p (X i)) (WithLp.toLp q β')
      have htri : |y i| - |(X *ᵥ β') i| ≤ |y i - (X *ᵥ β') i| :=
        abs_sub_abs_le_abs_sub (y i) ((X *ᵥ β') i)
      have hgap : 0 < (δ - ‖WithLp.toLp p (X i)‖) * ‖WithLp.toLp q β'‖ :=
        mul_pos (sub_pos.mpr (hδgt i)) hβ'_pos
      have hlin : |y i| < |y i - (X *ᵥ β') i| + δ * ‖WithLp.toLp q β'‖ := by linarith
      have hsq := pow_lt_pow_left₀ hlin (abs_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [sq_abs] at hsq
    rw [ProbabilityTheory.empiricalAdvRisk_zero_param p X y hδpos.le,
      dualFormulationAdversarialRisk hpq X y hδpos.le β', Fintype.card_fin]
    exact div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun i _ ↦ (hrow i).le) ⟨⟨0, hn_pos⟩, Finset.mem_univ _, hrow _⟩) hn_cast
  rw [isMinOn_iff]
  constructor
  · intro hmin
    by_contra hne
    exact (hstrict β hne).not_ge (hmin 0 (Set.mem_univ 0))
  · rintro rfl β' _
    by_cases h0 : β' = 0
    · rw [h0]
    · exact (hstrict β' h0).le

/-- Joint intended-domain non-vacuity witness for
`Papers.«arxiv-2205.12695».minNormSols_adversarialTraining` in the overparameterized regime
$n = 2 < m = 3$, exhibiting a full-row-rank design matrix $X$ with all entries nonzero, a nonzero
response vector $y$, a sparse minimum-$\ell_1$ interpolator $\beta_1 \ne \beta_2$ distinct from the
minimum-$\ell_2$ interpolator $\beta_2$, and a positive threshold $\bar{\delta} > 0$ below which
each interpolator minimizes its empirical adversarial risk. -/
theorem exists_overparameterized_witness :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (β₁ β₂ : Fin 3 → ℝ) (δBar : ℝ),
      X.rank = 2 ∧ (∀ i j, X i j ≠ 0) ∧ y ≠ 0 ∧ β₁ ≠ β₂ ∧ 0 < δBar ∧
        IsMinL1Interpolator X y β₁ ∧
        IsMinL2Interpolator X y β₂ ∧
        ∀ δ : ℝ, 0 < δ → δ < δBar →
          IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ β₁ ∧
          IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β₂ := by
  let X : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let β₁ : Fin 3 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let β₂ : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
  let B : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun j i ↦
      if j = 0 then (if i = 0 then 2 else -1)
      else if j = 1 then (if i = 0 then -1 else 1)
      else 0
  have hXB : X * B = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [X, B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hrank : X.rank = 2 := by
    have hrange : LinearMap.range X.mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro v _
      refine ⟨B *ᵥ v, ?_⟩
      change X *ᵥ (B *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec]
    rw [Matrix.rank, hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hX_ne : ∀ i j, X i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [y] at h
  have hβ_ne : β₁ ≠ β₂ := by
    intro h0
    have h := congrFun h0 1
    simp [β₁, β₂] at h
  have hsol : ∀ β : Fin 3 → ℝ, X *ᵥ β = y → β 0 = 0 ∧ β 1 + β 2 = 1 := by
    intro β hβ
    have hr0 : β 0 + β 1 + β 2 = 1 := by
      simpa [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 0
    have hr1 : β 0 + 2 * β 1 + 2 * β 2 = 2 := by
      simpa [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 1
    exact ⟨by linarith, by linarith⟩
  have hmin1 : IsMinL1Interpolator X y β₁ := by
    rw [isMinL1Interpolator_iff, isMinNormInterpolator_iff]
    refine ⟨?_, fun β' hβ' ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [X, y, β₁, Matrix.mulVec, dotProduct]
    · obtain ⟨h0, h12⟩ := hsol β' hβ'
      rw [PiLp.norm_eq_of_L1 (β := fun _ : Fin 3 ↦ ℝ),
        PiLp.norm_eq_of_L1 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, β₁, h0]
      have htri : |(1 : ℝ)| ≤ |β' 1| + |β' 2| := by
        rw [← h12]
        exact abs_add_le (β' 1) (β' 2)
      norm_num at htri ⊢
      linarith
  have hmin2 : IsMinL2Interpolator X y β₂ := by
    rw [isMinL2Interpolator_iff, isMinNormInterpolator_iff]
    refine ⟨?_, fun β' hβ' ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [X, y, β₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · obtain ⟨h0, h12⟩ := hsol β' hβ'
      have hsq : ‖WithLp.toLp 2 β₂‖ ^ 2 ≤ ‖WithLp.toLp 2 β'‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ),
          PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, h0]
        dsimp [β₂]
        norm_num
        nlinarith [sq_nonneg (β' 1 - β' 2)]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
  obtain ⟨δBar, hδBar, hfor⟩ := minNormSols_adversarialTraining X hrank y
  refine ⟨X, y, β₁, β₂, δBar, hrank, hX_ne, hy_ne, hβ_ne, hδBar, hmin1, hmin2,
    fun δ hδpos hδlt ↦
      ⟨((hfor δ hδpos hδlt).1 β₁).mpr hmin1, ((hfor δ hδpos hδlt).2 β₂).mpr hmin2⟩⟩

end BoundaryRegimesAndWitness

end Papers.arxiv_2205_12695

end
