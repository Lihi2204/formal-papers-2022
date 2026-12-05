module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Lessard, "The Analysis of
   Optimization Algorithms, A Dissipativity Approach", arXiv:2205.14264 (v1),
   https://arxiv.org/abs/2205.14264, DOI: https://doi.org/10.1109/MCS.2022.3157115. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14264.SupplyRates
public import Papers.arxiv_2205_14264.Dissipativity

/-!
# Case Study: Gradient Descent and Projected Gradient Descent

Formalization of the projected gradient descent (PGD) feedback representation and the three
classical and dissipativity-based convergence analyses of gradient descent from Laurent Lessard,
*The Analysis of Optimization Algorithms, A Dissipativity Approach* (`arXiv:2205.14264v1`,
Sections 1, 2.1, 6, and 9.1).

## Main declarations

- `Papers.arxiv_2205_14264.pgdFeedbackSystem`,
  `Papers.arxiv_2205_14264.isLTIFeedbackTrajectory_pgdFeedbackSystem_iff`,
  `Papers.arxiv_2205_14264.pgd_step_contraction`, `Papers.arxiv_2205_14264.pgd_hasGeometricRate`
- `Papers.arxiv_2205_14264.gdFeedbackSystem`,
  `Papers.arxiv_2205_14264.nesterov_gd_step_identity`,
  `Papers.arxiv_2205_14264.nesterov_gd_step_contraction`,
  `Papers.arxiv_2205_14264.nesterov_gd_optimal_stepsize`
- `Papers.arxiv_2205_14264.sectorSupplyRate_selfAdjoint_nonpos`,
  `Papers.arxiv_2205_14264.polyak_symmetric_operator_bound`
- `Papers.arxiv_2205_14264.gdSdpMatrix`,
  `Papers.arxiv_2205_14264.gd_dissipation_iff_gdSdpMatrix`,
  `Papers.arxiv_2205_14264.gd_hasGeometricRate_of_sdp`,
  `Papers.arxiv_2205_14264.gdSdpMatrix_neg_posSemidef_iff_schur`,
  `Papers.arxiv_2205_14264.gdOptimalRate`, `Papers.arxiv_2205_14264.gdOptimalMultiplier`,
  `Papers.arxiv_2205_14264.gdSdpMatrix_feasible_optimal`,
  `Papers.arxiv_2205_14264.gd_lower_bound_quadratic`,
  `Papers.arxiv_2205_14264.gdOptimalRate_optimal`

## Source correspondence

Anchored to `main.tex` (`arXiv:2205.14264v1`):
- `\label{eq:pgd}` (Sec. 1), `\label{fig:blkdiag_projgrad}` (Sec. 2.1): `pgdIterates`,
  `pgdFeedbackSystem`, `isLTIFeedbackTrajectory_pgdFeedbackSystem_iff`, `pgd_step_contraction`,
  `pgd_hasGeometricRate`.
- `\label{eq:gdescent}`, `\label{eq:turtle}` (Sec. 6): `gdIterates`, `gdFeedbackSystem`,
  `nesterov_gd_step_identity`, `nesterov_gd_step_contraction`, `nesterov_gd_optimal_stepsize`,
  `nesterov_gd_hasGeometricRate`.
- Polyak's symmetric-Jacobian bound (Sec. 6): `sectorSupplyRate_selfAdjoint_nonpos`,
  `polyak_symmetric_operator_bound`.
- `\label{eq:graddyn}`, `\label{eq:gradsdp1b}`
  (Secs. 6 & 9.1): `gdSdpMatrix`, `gd_dissipation_iff_gdSdpMatrix`, `gd_hasGeometricRate_of_sdp`,
  `gdSdpMatrix_neg_posSemidef_iff_schur`, `gdOptimalRate`, `gdOptimalMultiplier`,
  `gdSdpMatrix_feasible_optimal`, `gd_lower_bound_quadratic`, `gdOptimalRate_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter PaperLib Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2205_14264

/-! ### Dissipativity LMI, Schur Complement, and Analytic SDP Certificate -/

section GradientDescentSDP

/-- Symmetric $2 \times 2$ LMI matrix certifying quadratic dissipation for gradient descent
with rate `ρ`, step size `η`, multiplier `lam`, and sector parameters `(m, L)`. -/
def gdSdpMatrix (ρ η lam m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 - ρ ^ 2 - lam * m * L | 0, 1 => -η + lam * ((L + m) / 2)
    | 1, 0 => -η + lam * ((L + m) / 2) | 1, 1 => η ^ 2 - lam

/-- Definitional expansion of `gdSdpMatrix`. -/
lemma gdSdpMatrix_def (ρ η lam m L : ℝ) :
    gdSdpMatrix ρ η lam m L = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 - ρ ^ 2 - lam * m * L | 0, 1 => -η + lam * ((L + m) / 2)
      | 1, 0 => -η + lam * ((L + m) / 2) | 1, 1 => η ^ 2 - lam := rfl

@[simp, grind =] lemma gdSdpMatrix_zero_zero (ρ η lam m L : ℝ) :
    gdSdpMatrix ρ η lam m L 0 0 = 1 - ρ ^ 2 - lam * m * L := rfl
@[simp, grind =] lemma gdSdpMatrix_zero_one (ρ η lam m L : ℝ) :
    gdSdpMatrix ρ η lam m L 0 1 = -η + lam * ((L + m) / 2) := rfl
@[simp, grind =] lemma gdSdpMatrix_one_zero (ρ η lam m L : ℝ) :
    gdSdpMatrix ρ η lam m L 1 0 = -η + lam * ((L + m) / 2) := rfl
@[simp, grind =] lemma gdSdpMatrix_one_one (ρ η lam m L : ℝ) :
    gdSdpMatrix ρ η lam m L 1 1 = η ^ 2 - lam := rfl

/-- `gdSdpMatrix ρ η lam m L` is symmetric for all real parameters. -/
theorem isSymm_gdSdpMatrix (ρ η lam m L : ℝ) : (gdSdpMatrix ρ η lam m L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Evaluation of `MonotoneOperator.kroneckerQuadForm (gdSdpMatrix ρ η lam m L)` on `![y, u]`. -/
theorem kroneckerQuadForm_gdSdpMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ η lam m L : ℝ) (y u : H) :
    MonotoneOperator.kroneckerQuadForm (gdSdpMatrix ρ η lam m L) ![y, u] =
      (‖y - η • u‖ ^ 2 - ρ ^ 2 * ‖y‖ ^ 2) - lam * sectorSupplyRate m L y u := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    gdSdpMatrix_zero_zero, gdSdpMatrix_zero_one, gdSdpMatrix_one_zero, gdSdpMatrix_one_one,
    real_inner_self_eq_norm_sq, real_inner_comm u y, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right, sectorSupplyRate_apply]
  ring

/-- Equivalence between the quadratic dissipation inequality
`‖y - η • u‖ ^ 2 - ρ ^ 2 * ‖y‖ ^ 2 ≤ lam * sectorSupplyRate m L y u` and
`(-gdSdpMatrix ρ η lam m L).PosSemidef` on any nontrivial real inner product space `H`. -/
theorem gd_dissipation_iff_gdSdpMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (ρ η lam m L : ℝ) :
    (∀ y u : H, ‖y - η • u‖ ^ 2 - ρ ^ 2 * ‖y‖ ^ 2 ≤ lam * sectorSupplyRate m L y u) ↔
      (-gdSdpMatrix ρ η lam m L).PosSemidef := by
  rw [← kroneckerQuadForm_nonpos_iff_neg_posSemidef (H := H) (M := gdSdpMatrix ρ η lam m L)
    (isSymm_gdSdpMatrix ρ η lam m L)]
  refine ⟨fun h v ↦ ?_, fun h y u ↦ ?_⟩
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, kroneckerQuadForm_gdSdpMatrix, sub_nonpos]; exact h (v 0) (v 1)
  · have hvu := h ![y, u]; rw [kroneckerQuadForm_gdSdpMatrix, sub_nonpos] at hvu; exact hvu

/-- One-step contraction certified by `(-gdSdpMatrix ρ η lam m L).PosSemidef` when
`0 ≤ ρ`, `0 ≤ lam`, and `sectorSupplyRate m L y u ≤ 0`. -/
theorem norm_sub_smul_le_of_gdSdpMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρ η lam m L : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam)
    (hsdp : (-gdSdpMatrix ρ η lam m L).PosSemidef) {y u : H}
    (hsec : sectorSupplyRate m L y u ≤ 0) :
    ‖y - η • u‖ ≤ ρ * ‖y‖ := by
  have hquad := kroneckerQuadForm_nonpos_of_neg_posSemidef hsdp ![y, u]
  rw [kroneckerQuadForm_gdSdpMatrix] at hquad
  have hlam_sec : lam * sectorSupplyRate m L y u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hsec
  have hsq : ‖y - η • u‖ ^ 2 ≤ (ρ * ‖y‖) ^ 2 := by rw [mul_pow]; linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hρ (norm_nonneg y))

/-- Geometric convergence certificate from `gdSdpMatrix` for `x (k + 1) = x k - η • u k`. -/
theorem gd_hasGeometricRate_of_sdp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρ η lam m L : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam)
    (hsdp : (-gdSdpMatrix ρ η lam m L).PosSemidef) {x u : ℕ → H} {xStar : H}
    (hstep : ∀ k : ℕ, x (k + 1) = x k - η • u k)
    (hsec : ∀ k : ℕ, sectorSupplyRate m L (x k - xStar) (u k) ≤ 0) :
    HasGeometricRate ρ x xStar := by
  refine hasGeometricRate_of_step_contraction hρ fun k ↦ ?_
  have hdiff : x (k + 1) - xStar = (x k - xStar) - η • u k := by rw [hstep k]; abel
  rw [hdiff]; exact norm_sub_smul_le_of_gdSdpMatrix hρ hlam hsdp (hsec k)

/-- Schur complement equivalence for `gdSdpMatrix`: when `η ^ 2 < lam`,
`(-gdSdpMatrix ρ η lam m L).PosSemidef` holds if and only if
`1 - lam * m * L + (η - lam * ((L + m) / 2)) ^ 2 / (lam - η ^ 2) ≤ ρ ^ 2`. -/
theorem gdSdpMatrix_neg_posSemidef_iff_schur {ρ η lam m L : ℝ} (hlam : η ^ 2 < lam) :
    (-gdSdpMatrix ρ η lam m L).PosSemidef ↔
      1 - lam * m * L + (η - lam * ((L + m) / 2)) ^ 2 / (lam - η ^ 2) ≤ ρ ^ 2 := by
  have hd : 0 < lam - η ^ 2 := sub_pos.mpr hlam
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun hschur ↦ ⟨(isSymm_gdSdpMatrix ρ η lam m L).neg, fun z ↦ ?_⟩⟩
  · set b : ℝ := η - lam * ((L + m) / 2)
    have h0 := hquad ![1, -(b / (lam - η ^ 2))]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.neg_apply, gdSdpMatrix_zero_zero,
      gdSdpMatrix_zero_one, gdSdpMatrix_one_zero, gdSdpMatrix_one_one, star_trivial] at h0
    have hid :
        1 * (-(1 - ρ ^ 2 - lam * m * L) * 1 + -(-η + lam * ((L + m) / 2)) * -(b / (lam - η ^ 2))) +
          -(b / (lam - η ^ 2)) *
            (-(-η + lam * ((L + m) / 2)) * 1 + -(η ^ 2 - lam) * -(b / (lam - η ^ 2))) =
        (ρ ^ 2 - 1 + lam * m * L) - b ^ 2 / (lam - η ^ 2) := by
      dsimp only [b]; field_simp [hd.ne']; ring
    rw [hid] at h0; linarith
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
      gdSdpMatrix_zero_zero, gdSdpMatrix_zero_one, gdSdpMatrix_one_zero, gdSdpMatrix_one_one,
      star_trivial]
    set a : ℝ := ρ ^ 2 - 1 + lam * m * L
    set b : ℝ := η - lam * ((L + m) / 2)
    have hcomp :
        z 0 * (-(1 - ρ ^ 2 - lam * m * L) * z 0 + -(-η + lam * ((L + m) / 2)) * z 1) +
          z 1 * (-(-η + lam * ((L + m) / 2)) * z 0 + -(η ^ 2 - lam) * z 1) =
        (a - b ^ 2 / (lam - η ^ 2)) * z 0 ^ 2 +
          (lam - η ^ 2) * (z 1 + b / (lam - η ^ 2) * z 0) ^ 2 := by
      dsimp only [a, b]; field_simp [hd.ne']; ring
    rw [hcomp]
    exact add_nonneg (mul_nonneg (by dsimp only [a, b]; linarith) (sq_nonneg _))
      (mul_nonneg hd.le (sq_nonneg _))

/-- Tight worst-case contraction factor `max |1 - η * m| |1 - η * L|` for gradient descent. -/
def gdOptimalRate (η m L : ℝ) : ℝ := max |1 - η * m| |1 - η * L|

/-- Definitional expansion of `gdOptimalRate`. -/
lemma gdOptimalRate_def (η m L : ℝ) : gdOptimalRate η m L = max |1 - η * m| |1 - η * L| := rfl

/-- `gdOptimalRate` is nonnegative. -/
theorem gdOptimalRate_nonneg (η m L : ℝ) : 0 ≤ gdOptimalRate η m L :=
  le_max_of_le_left (abs_nonneg _)

/-- Analytic SDP multiplier `η ^ 2 + |η| * |2 - η * (L + m)| / (L - m)` achieving
`gdOptimalRate η m L` for `m < L`. -/
def gdOptimalMultiplier (η m L : ℝ) : ℝ := η ^ 2 + |η| * |2 - η * (L + m)| / (L - m)

/-- Definitional expansion of `gdOptimalMultiplier`. -/
lemma gdOptimalMultiplier_def (η m L : ℝ) :
    gdOptimalMultiplier η m L = η ^ 2 + |η| * |2 - η * (L + m)| / (L - m) := rfl

/-- For `0 ≤ η`, `gdOptimalMultiplier η m L = η ^ 2 + η * |2 - η * (L + m)| / (L - m)`. -/
theorem gdOptimalMultiplier_of_nonneg {η : ℝ} (hη : 0 ≤ η) (m L : ℝ) :
    gdOptimalMultiplier η m L = η ^ 2 + η * |2 - η * (L + m)| / (L - m) := by
  rw [gdOptimalMultiplier_def, abs_of_nonneg hη]

/-- Analytic optimality of the gradient descent SDP: for `m < L` and any `η : ℝ`,
`lam_star = gdOptimalMultiplier η m L` satisfies `0 ≤ lam_star`, `η ^ 2 ≤ lam_star`, and
`(-gdSdpMatrix (gdOptimalRate η m L) η lam_star m L).PosSemidef`. -/
theorem gdSdpMatrix_feasible_optimal {m L : ℝ} (hmL : m < L) (η : ℝ) :
    0 ≤ gdOptimalMultiplier η m L ∧
      η ^ 2 ≤ gdOptimalMultiplier η m L ∧
      (-gdSdpMatrix (gdOptimalRate η m L) η (gdOptimalMultiplier η m L) m L).PosSemidef := by
  set Δ : ℝ := L - m; have hΔ : 0 < Δ := sub_pos.mpr hmL
  set c : ℝ := 2 - η * (L + m)
  set d : ℝ := |η| * |c| / Δ
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hΔ.le
  set lam : ℝ := η ^ 2 + d; set ρ : ℝ := gdOptimalRate η m L
  have hlam_ge : η ^ 2 ≤ lam := le_add_of_nonneg_right hd
  refine ⟨(sq_nonneg η).trans hlam_ge, hlam_ge, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isSymm_gdSdpMatrix ρ η lam m L).neg, fun z ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
    gdSdpMatrix_zero_zero, gdSdpMatrix_zero_one, gdSdpMatrix_one_zero, gdSdpMatrix_one_one,
    star_trivial]
  set a : ℝ := ρ ^ 2 - 1 + lam * m * L; set b : ℝ := η - lam * ((L + m) / 2)
  have hdΔ : d * Δ = |η| * |c| := div_mul_cancel₀ _ hΔ.ne'
  have hρ_m : (1 - η * m) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs (1 - η * m)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hρ_L : (1 - η * L) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs (1 - η * L)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hρ_ge : (c ^ 2 + 2 * |η| * Δ * |c| + η ^ 2 * Δ ^ 2) / 4 ≤ ρ ^ 2 := by
    rcases le_total 0 (η * c) with hηc | hηc
    · have habs : |η| * |c| = η * c := by rw [← abs_mul, abs_of_nonneg hηc]
      linarith [show (c ^ 2 + 2 * |η| * Δ * |c| + η ^ 2 * Δ ^ 2) / 4 = (1 - η * m) ^ 2 by
        rw [show 2 * |η| * Δ * |c| = 2 * Δ * (|η| * |c|) by ring, habs]; dsimp only [c, Δ]; ring]
    · have habs : |η| * |c| = -(η * c) := by rw [← abs_mul, abs_of_nonpos hηc]
      linarith [show (c ^ 2 + 2 * |η| * Δ * |c| + η ^ 2 * Δ ^ 2) / 4 = (1 - η * L) ^ 2 by
        rw [show 2 * |η| * Δ * |c| = 2 * Δ * (|η| * |c|) by ring, habs]; dsimp only [c, Δ]; ring]
  have ha_ge : (d * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4 ≤ a := by
    have hterm : 2 * |η| * Δ * |c| = 2 * d * Δ ^ 2 := by
      calc 2 * |η| * Δ * |c| = 2 * (|η| * |c|) * Δ := by ring
        _ = 2 * (d * Δ) * Δ := by rw [hdΔ]
        _ = 2 * d * Δ ^ 2 := by ring
    linarith [show a = ρ ^ 2 - (c ^ 2 + 2 * |η| * Δ * |c| + η ^ 2 * Δ ^ 2) / 4 +
      (d * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4 by dsimp only [a, lam, c, Δ]; linarith]
  have had_eq_b : ((d * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4) * d = b ^ 2 := by
    have hsq : (d * Δ) ^ 2 = η ^ 2 * c ^ 2 := by rw [hdΔ, mul_pow, sq_abs, sq_abs]
    rw [show b = (η * c - d * (L + m)) / 2 by dsimp only [b, lam, c]; ring]
    calc ((d * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4) * d
        = ((d * Δ) ^ 2 - 2 * η * (L + m) * c * d + d ^ 2 * (L + m) ^ 2) / 4 := by ring
      _ = (η ^ 2 * c ^ 2 - 2 * η * (L + m) * c * d + d ^ 2 * (L + m) ^ 2) / 4 := by rw [hsq]
      _ = ((η * c - d * (L + m)) / 2) ^ 2 := by ring
  change 0 ≤ z 0 * (-(1 - ρ ^ 2 - lam * m * L) * z 0 + -(-η + lam * ((L + m) / 2)) * z 1) +
    z 1 * (-(-η + lam * ((L + m) / 2)) * z 0 + -(η ^ 2 - lam) * z 1)
  rw [show z 0 * (-(1 - ρ ^ 2 - lam * m * L) * z 0 + -(-η + lam * ((L + m) / 2)) * z 1) +
      z 1 * (-(-η + lam * ((L + m) / 2)) * z 0 + -(η ^ 2 - lam) * z 1) =
    a * z 0 ^ 2 + 2 * b * z 0 * z 1 + d * z 1 ^ 2 by dsimp only [a, b, lam]; ring]
  rcases hd.eq_or_lt with hd0 | hdpos
  · rw [← hd0] at had_eq_b ⊢
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [mul_zero] at had_eq_b; exact had_eq_b.symm)
    have ha0 : 0 ≤ a := by
      rw [← hd0] at ha_ge
      have hηc0 : η * c = 0 := by
        rcases mul_eq_zero.mp (by rw [← hdΔ, ← hd0, zero_mul] : |η| * |c| = 0) with h1 | h2
        · simp [abs_eq_zero.mp h1]
        · simp [abs_eq_zero.mp h2]
      linarith [show (0 * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4 = 0 by
        calc (0 * ((L + m) ^ 2 + Δ ^ 2) - 2 * η * (L + m) * c) / 4
            = -((L + m) * (η * c)) / 2 := by ring
          _ = 0 := by rw [hηc0]; ring]
    rw [hb0]; nlinarith [sq_nonneg (z 0)]
  · rw [show a * z 0 ^ 2 + 2 * b * z 0 * z 1 + d * z 1 ^ 2 =
        (a - b ^ 2 / d) * z 0 ^ 2 + d * (z 1 + b / d * z 0) ^ 2 by field_simp [hdpos.ne']; ring]
    have habd : 0 ≤ a - b ^ 2 / d := by
      rw [sub_nonneg, div_le_iff₀ hdpos, ← had_eq_b]
      exact mul_le_mul_of_nonneg_right ha_ge hdpos.le
    exact add_nonneg (mul_nonneg habd (sq_nonneg _)) (mul_nonneg hdpos.le (sq_nonneg _))

/-- Tight sector contraction: for `m ≤ L`, `η : ℝ`, and `sectorSupplyRate m L y u ≤ 0`,
`‖y - η • u‖ ≤ gdOptimalRate η m L * ‖y‖`. -/
theorem gd_contraction_of_sectorSupplyRate_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m L : ℝ} (hmL : m ≤ L) (η : ℝ) {y u : H}
    (hsec : sectorSupplyRate m L y u ≤ 0) :
    ‖y - η • u‖ ≤ gdOptimalRate η m L * ‖y‖ := by
  rcases hmL.eq_or_lt with rfl | hlt
  · rw [sectorSupplyRate_eq_inner_lower] at hsec
    have hu : u = m • y :=
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m • y - u)]))).symm
    have hdiff : y - η • u = (1 - η * m) • y := by
      rw [hu, smul_smul, sub_smul, one_smul, mul_comm]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)
  · obtain ⟨hlam0, _, hsdp⟩ := gdSdpMatrix_feasible_optimal hlt η
    exact norm_sub_smul_le_of_gdSdpMatrix (gdOptimalRate_nonneg η m L) hlam0 hsdp hsec

end GradientDescentSDP

/-! ### Gradient Descent (`eq:gdescent`) and Nesterov's Analysis (`eq:turtle`) -/

section GradientDescentNesterov

/-- Gradient descent iterate sequence `x (k + 1) = x k - η • g (x k)` starting from `x₀`. -/
def gdIterates {H : Type*} [Sub H] [SMul ℝ H] (η : ℝ) (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => gdIterates η g x₀ k - η • g (gdIterates η g x₀ k)

@[simp] lemma gdIterates_zero {H : Type*} [Sub H] [SMul ℝ H] (η : ℝ) (g : H → H) (x₀ : H) :
    gdIterates η g x₀ 0 = x₀ := rfl

@[simp] lemma gdIterates_succ {H : Type*} [Sub H] [SMul ℝ H] (η : ℝ) (g : H → H) (x₀ : H)
    (k : ℕ) :
    gdIterates η g x₀ (k + 1) = gdIterates η g x₀ k - η • g (gdIterates η g x₀ k) := rfl

/-- LTI feedback system `(A, B, C, D) = ([1], [-η], [1], [0])` representing gradient descent. -/
def gdFeedbackSystem (η : ℝ) : LTIFeedbackSystem 1 1 where
  A := Matrix.of fun _ _ : Fin 1 ↦ 1
  B := Matrix.of fun _ _ : Fin 1 ↦ -η
  C := Matrix.of fun _ _ : Fin 1 ↦ 1
  D := Matrix.of fun _ _ : Fin 1 ↦ 0

/-- Single-channel gradient oracle tuple `Φ 0 y = {g y}` for `gdFeedbackSystem`. -/
def gdOracleTuple {H : Type*} (g : H → H) : Fin 1 → H → Set H := fun _ y ↦ {g y}

/-- Equivalence between `IsLTIFeedbackTrajectory (gdFeedbackSystem η) (gdOracleTuple g) ξ y u`
and the gradient descent iteration `ξ (k + 1) 0 = ξ k 0 - η • g (ξ k 0)`. -/
theorem isLTIFeedbackTrajectory_gdFeedbackSystem_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (η : ℝ) (g : H → H) (ξ : ℕ → Fin 1 → H) (y u : ℕ → Fin 1 → H) :
    IsLTIFeedbackTrajectory (gdFeedbackSystem η) (gdOracleTuple g) ξ y u ↔
      (∀ k : ℕ, ξ (k + 1) 0 = ξ k 0 - η • g (ξ k 0)) ∧
      (∀ k : ℕ, y k 0 = ξ k 0) ∧
      (∀ k : ℕ, u k 0 = g (y k 0)) := by
  rw [isLTIFeedbackTrajectory_def]
  constructor
  · rintro ⟨hξ, hy, hΦ⟩
    have hu : ∀ k : ℕ, u k 0 = g (y k 0) := fun k ↦ by simpa [gdOracleTuple] using hΦ k 0
    have hy0 : ∀ k : ℕ, y k 0 = ξ k 0 := fun k ↦ by
      simpa [gdFeedbackSystem, MonotoneOperator.kroneckerAct_apply] using congr_fun (hy k) 0
    refine ⟨fun k ↦ ?_, hy0, hu⟩
    have h := congr_fun (hξ k) 0
    simp only [gdFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, one_smul, neg_smul,
      Pi.add_apply, ← sub_eq_add_neg] at h
    rw [h, hu k, hy0 k]
  · rintro ⟨hstep, hy0, hu⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k i ↦ ?_⟩
    · ext i; fin_cases i
      simp only [Fin.zero_eta, gdFeedbackSystem, MonotoneOperator.kroneckerAct_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, one_smul,
        neg_smul, Pi.add_apply, ← sub_eq_add_neg]
      rw [hstep k, hu k, hy0 k]
    · ext i; fin_cases i
      simp only [Fin.zero_eta, gdFeedbackSystem, MonotoneOperator.kroneckerAct_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, one_smul,
        zero_smul, Pi.add_apply, add_zero]
      exact hy0 k
    · fin_cases i; simpa [gdOracleTuple] using hu k

/-- Nesterov's exact quadratic error identity:
`‖x - xStar - η • u‖ ^ 2` equals the weighted sum of `‖x - xStar‖ ^ 2`, `‖u‖ ^ 2`, and
`sectorSupplyRate m L (x - xStar) u`. -/
theorem nesterov_gd_step_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m L : ℝ} (hmL : L + m ≠ 0) (η : ℝ) (x xStar u : H) :
    ‖x - xStar - η • u‖ ^ 2 =
      (1 - 2 * η * m * L / (L + m)) * ‖x - xStar‖ ^ 2 +
        η * (η - 2 / (L + m)) * ‖u‖ ^ 2 +
        2 * η / (L + m) * sectorSupplyRate m L (x - xStar) u := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    sectorSupplyRate_apply]
  field_simp [hmL]; ring

/-- Nesterov's one-step contraction bound for `0 < m ≤ L` and `0 ≤ η ≤ 2 / (L + m)`. -/
theorem nesterov_gd_step_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m L η : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 2 / (L + m))
    {x xStar u : H} (hsec : sectorSupplyRate m L (x - xStar) u ≤ 0) :
    ‖x - xStar - η • u‖ ≤ Real.sqrt (1 - 2 * η * m * L / (L + m)) * ‖x - xStar‖ := by
  have hsum_pos : 0 < L + m := by linarith
  have hL_pos : 0 < L := hm.trans_le hmL
  have hid := nesterov_gd_step_identity hsum_pos.ne' η x xStar u
  have hterm2 : η * (η - 2 / (L + m)) * ‖u‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη0 (sub_nonpos.mpr hη))
      (sq_nonneg _)
  have hterm3 : 2 * η / (L + m) * sectorSupplyRate m L (x - xStar) u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hsum_pos.le) hsec
  have hrad : 0 ≤ 1 - 2 * η * m * L / (L + m) := by
    have hη_mul : η * (L + m) ≤ 2 := (le_div_iff₀ hsum_pos).mp hη
    have h1 : 2 * η * m * L * (L + m) ≤ 4 * m * L := by
      linarith [mul_le_mul_of_nonneg_right hη_mul (mul_nonneg hm.le hL_pos.le)]
    have h3 : 2 * η * m * L * (L + m) ≤ (L + m) ^ 2 := by nlinarith [sq_nonneg (L - m)]
    have h4 : 2 * η * m * L ≤ L + m := by nlinarith
    rw [sub_nonneg, div_le_iff₀ hsum_pos]; linarith
  have hsq : ‖x - xStar - η • u‖ ^ 2 ≤
      (Real.sqrt (1 - 2 * η * m * L / (L + m)) * ‖x - xStar‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]; linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Optimal step size in Nesterov's bound: for `0 < m ≤ L`, `η = 2 / (L + m)` achieves
`Real.sqrt (1 - 2 * (2 / (L + m)) * m * L / (L + m)) = (L - m) / (L + m)` and minimizes
`η ↦ Real.sqrt (1 - 2 * η * m * L / (L + m))` over `Set.Icc 0 (2 / (L + m))`. -/
theorem nesterov_gd_optimal_stepsize {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Real.sqrt (1 - 2 * (2 / (L + m)) * m * L / (L + m)) = (L - m) / (L + m) ∧
      ∀ η ∈ Icc (0 : ℝ) (2 / (L + m)),
        (L - m) / (L + m) ≤ Real.sqrt (1 - 2 * η * m * L / (L + m)) := by
  have hsum_pos : 0 < L + m := by linarith
  have hL_pos : 0 < L := hm.trans_le hmL
  have hopt_sq : 1 - 2 * (2 / (L + m)) * m * L / (L + m) = ((L - m) / (L + m)) ^ 2 := by
    field_simp [hsum_pos.ne']; ring
  have hopt : Real.sqrt (1 - 2 * (2 / (L + m)) * m * L / (L + m)) = (L - m) / (L + m) := by
    rw [hopt_sq, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hmL) hsum_pos.le)]
  refine ⟨hopt, fun η hη ↦ ?_⟩
  rw [← hopt]
  refine Real.sqrt_le_sqrt ?_
  have h1 : η * (2 * m * L) ≤ (2 / (L + m)) * (2 * m * L) :=
    mul_le_mul_of_nonneg_right hη.2 (mul_nonneg (mul_nonneg zero_le_two hm.le) hL_pos.le)
  linarith [div_le_div_of_nonneg_right (show 2 * η * m * L ≤ 2 * (2 / (L + m)) * m * L by linarith)
    hsum_pos.le]

/-- Geometric convergence of `gdIterates η g x₀` with Nesterov's rate when
`g ∈ InSmoothStrongConvexClass m L` and `g xStar = 0`. -/
theorem nesterov_gd_hasGeometricRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m L η : ℝ} (hm : 0 < m) (hmL : m < L) (hη0 : 0 ≤ η) (hη : η ≤ 2 / (L + m))
    {g : H → H} (hg : InSmoothStrongConvexClass m L g) {xStar : H} (hxStar : g xStar = 0)
    (x₀ : H) :
    HasGeometricRate (Real.sqrt (1 - 2 * η * m * L / (L + m))) (gdIterates η g x₀) xStar := by
  have hsl : InSlopeClass m L g := inSlopeClass_of_inSmoothStrongConvexClass hmL hg
  refine hasGeometricRate_of_step_contraction (Real.sqrt_nonneg _) fun k ↦ ?_
  have hsec : sectorSupplyRate m L (gdIterates η g x₀ k - xStar) (g (gdIterates η g x₀ k)) ≤ 0 := by
    simpa [hxStar] using sectorSupplyRate_sub_nonpos_of_inSlopeClass hsl (gdIterates η g x₀ k) xStar
  rw [gdIterates_succ, sub_right_comm]
  exact nesterov_gd_step_contraction hm hmL.le hη0 hη hsec

end GradientDescentNesterov

/-! ### Polyak's Symmetric-Jacobian / Hessian Operator Bound -/

section PolyakSymmetricOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_selfAdjoint_sub_smul_sq_le {P : H →L[ℝ] H}
    (hsymm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hnonneg : ∀ x : H, 0 ≤ ⟪P x, x⟫_ℝ) (hupper : ∀ x : H, ⟪P x, x⟫_ℝ ≤ C * ‖x‖ ^ 2)
    (x : H) :
    ‖P x‖ ^ 2 ≤ C * ⟪P x, x⟫_ℝ := by
  rcases hC.eq_or_lt with rfl | hCpos
  · have hquad : ∀ t : ℝ, 0 ≤ ⟪P x, x⟫_ℝ - 2 * t * ‖P x‖ ^ 2 := fun t ↦ by
      have h0 := hnonneg (x - t • P x)
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hsymm (P x) x, real_inner_self_eq_norm_sq] at h0
      have hPP := hupper (P x); rw [zero_mul] at hPP
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hPP]
    have hPx0 : ‖P x‖ ^ 2 = 0 := by
      by_contra hne
      have hP0 : ‖P x‖ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have h := hquad ((⟪P x, x⟫_ℝ + 1) / (2 * ‖P x‖ ^ 2))
      have hid : 2 * ((⟪P x, x⟫_ℝ + 1) / (2 * ‖P x‖ ^ 2)) * ‖P x‖ ^ 2 = ⟪P x, x⟫_ℝ + 1 := by
        field_simp [hP0]
      linarith
    rw [hPx0, zero_mul]
  · have h0 := hnonneg (x - (1 / C) • P x)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsymm (P x) x, real_inner_self_eq_norm_sq] at h0
    have hmul := mul_le_mul_of_nonneg_left (hupper (P x)) (sq_nonneg (1 / C))
    have hid : -(2 * (1 / C) * ‖P x‖ ^ 2) + (1 / C) ^ 2 * (C * ‖P x‖ ^ 2) =
        -(1 / C) * ‖P x‖ ^ 2 := by field_simp [hCpos.ne']; ring
    have hres :=
      mul_le_mul_of_nonneg_left (show 1 / C * ‖P x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ by linarith) hCpos.le
    rwa [← mul_assoc, mul_one_div_cancel hCpos.ne', one_mul] at hres

/-- A symmetric bounded linear operator `A : H →L[ℝ] H` whose Rayleigh quotient lies in `[m, L]`
satisfies `sectorSupplyRate m L v (A v) ≤ 0` for every `v : H`. -/
theorem sectorSupplyRate_selfAdjoint_nonpos {A : H →L[ℝ] H}
    (hsymm : ∀ x y : H, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {m L : ℝ} (hmL : m ≤ L)
    (hbounds : ∀ w : H, m * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ ∧ ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2) (v : H) :
    sectorSupplyRate m L v (A v) ≤ 0 := by
  let P : H →L[ℝ] H := A - m • ContinuousLinearMap.id ℝ H
  have hPsymm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := fun x y ↦ by
    simp only [P, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm x y,
      real_inner_comm y x]
  have hPnonneg : ∀ x : H, 0 ≤ ⟪P x, x⟫_ℝ := fun x ↦ by
    simp only [P, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(hbounds x).1]
  have hPupper : ∀ x : H, ⟪P x, x⟫_ℝ ≤ (L - m) * ‖x‖ ^ 2 := fun x ↦ by
    simp only [P, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(hbounds x).2]
  have hsq := norm_selfAdjoint_sub_smul_sq_le hPsymm (sub_nonneg.mpr hmL) hPnonneg hPupper v
  simp only [P, sub_apply, smul_apply, ContinuousLinearMap.id_apply, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hsq
  rw [← mul_assoc] at hsq
  calc sectorSupplyRate m L v (A v)
      = m * L * ‖v‖ ^ 2 - (L + m) * ⟪A v, v⟫_ℝ + ‖A v‖ ^ 2 := by
        rw [sectorSupplyRate_apply, real_inner_comm v (A v)]
    _ = (‖A v‖ ^ 2 - 2 * m * ⟪A v, v⟫_ℝ + m ^ 2 * ‖v‖ ^ 2) -
          (L - m) * (⟪A v, v⟫_ℝ - m * ‖v‖ ^ 2) := by ring
    _ ≤ 0 := sub_nonpos.mpr hsq

/-- Polyak's symmetric-Jacobian / Hessian operator bound: for any symmetric bounded linear
operator `A : H →L[ℝ] H` satisfying `m * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2` for all `w : H`,
and any step size `η : ℝ`, `‖v - η • A v‖ ≤ max |1 - η * m| |1 - η * L| * ‖v‖`. -/
theorem polyak_symmetric_operator_bound {A : H →L[ℝ] H}
    (hsymm : ∀ x y : H, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {m L : ℝ} (hmL : m ≤ L)
    (hbounds : ∀ w : H, m * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ ∧ ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    (η : ℝ) (v : H) :
    ‖v - η • A v‖ ≤ max |1 - η * m| |1 - η * L| * ‖v‖ :=
  gd_contraction_of_sectorSupplyRate_nonpos hmL η
    (sectorSupplyRate_selfAdjoint_nonpos hsymm hmL hbounds v)

end PolyakSymmetricOperator

/-! ### Quadratic Lower Bounds and Optimal Step Size -/

section GradientDescentOptimality

/-- Every linear gradient map `x ↦ c • x` with `0 < m ≤ c ≤ L` belongs to
`InSmoothStrongConvexClass m L`. -/
theorem inSmoothStrongConvexClass_smul_of_mem_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m c L : ℝ} (hm : 0 < m) (hmc : m ≤ c) (hcL : c ≤ L) :
    InSmoothStrongConvexClass m L (fun x : H ↦ c • x) := by
  have hc : 0 ≤ c := (hm.trans_le hmc).le
  refine ⟨fun x : H ↦ c / 2 * ‖x‖ ^ 2, ?_, ⟨hc.trans hcL, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hsc := TauCeti.strongConvexOn_half_mul_norm_sq (E := H) c
    refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hsc.2 hx hy ha hb hab
    have hquad : 0 ≤ (c - m) / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
    linarith [show c / 2 * a * b * ‖x - y‖ ^ 2 =
      m / 2 * a * b * ‖x - y‖ ^ 2 + (c - m) / 2 * a * b * ‖x - y‖ ^ 2 by ring]
  · have h0 := TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := c) (g := fun _ : H ↦ 0)
      ((hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp))
    have h1 : HasFDerivAt (fun z : H ↦ (0 : ℝ) - (0 - c / 2 * ‖z‖ ^ 2))
        ((0 : H →L[ℝ] ℝ) - innerSL ℝ ((0 : H) - c • x)) x :=
      (hasFDerivAt_const (0 : ℝ) x).sub h0
    rw [show (fun z : H ↦ (0 : ℝ) - (0 - c / 2 * ‖z‖ ^ 2)) = fun z : H ↦ c / 2 * ‖z‖ ^ 2 from
      funext fun z ↦ by ring] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

/-- Explicit closed form `gdIterates η (fun x ↦ c • x) x₀ k = (1 - η * c) ^ k • x₀`. -/
theorem gdIterates_smul {H : Type*} [AddCommGroup H] [Module ℝ H] (η c : ℝ) (x₀ : H) (k : ℕ) :
    gdIterates η (fun x : H ↦ c • x) x₀ k = (1 - η * c) ^ k • x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc gdIterates η (fun x : H ↦ c • x) x₀ (k + 1)
        = (1 : ℝ) • ((1 - η * c) ^ k • x₀) - (η * c) • ((1 - η * c) ^ k • x₀) := by
          rw [gdIterates_succ, ih, one_smul, smul_smul]
      _ = (1 - η * c) • ((1 - η * c) ^ k • x₀) := by rw [← sub_smul]
      _ = (1 - η * c) ^ (k + 1) • x₀ := by rw [smul_smul, pow_succ']

/-- Quadratic lower bound: for `0 < m ≤ L` and any `η : ℝ`, both `x ↦ m • x` and `x ↦ L • x`
belong to `InSmoothStrongConvexClass m L` with exact error decay `|1 - η * m| ^ k * ‖x₀‖` and
`|1 - η * L| ^ k * ‖x₀‖`, forcing any uniform rate `ρ ≥ 0` on nontrivial `H` to satisfy
`gdOptimalRate η m L ≤ ρ`. -/
theorem gd_lower_bound_quadratic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (η : ℝ) :
    InSmoothStrongConvexClass m L (fun x : H ↦ m • x) ∧
      InSmoothStrongConvexClass m L (fun x : H ↦ L • x) ∧
      (∀ x₀ : H, ∀ k : ℕ,
        ‖gdIterates η (fun x : H ↦ m • x) x₀ k - 0‖ = |1 - η * m| ^ k * ‖x₀‖) ∧
      (∀ x₀ : H, ∀ k : ℕ,
        ‖gdIterates η (fun x : H ↦ L • x) x₀ k - 0‖ = |1 - η * L| ^ k * ‖x₀‖) ∧
      (∀ [Nontrivial H], ∀ {ρ : ℝ}, 0 ≤ ρ →
        (∀ g : H → H, InSmoothStrongConvexClass m L g →
          ∀ x₀ xStar : H, g xStar = 0 → ∀ k : ℕ,
            ‖gdIterates η g x₀ k - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖) →
        gdOptimalRate η m L ≤ ρ) := by
  have hgm := inSmoothStrongConvexClass_smul_of_mem_Icc (H := H) hm le_rfl hmL
  have hgL := inSmoothStrongConvexClass_smul_of_mem_Icc (H := H) hm hmL le_rfl
  have hnorm_m : ∀ x₀ : H, ∀ k : ℕ,
      ‖gdIterates η (fun x : H ↦ m • x) x₀ k - 0‖ = |1 - η * m| ^ k * ‖x₀‖ := fun x₀ k ↦ by
    rw [gdIterates_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnorm_L : ∀ x₀ : H, ∀ k : ℕ,
      ‖gdIterates η (fun x : H ↦ L • x) x₀ k - 0‖ = |1 - η * L| ^ k * ‖x₀‖ := fun x₀ k ↦ by
    rw [gdIterates_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_pow]
  refine ⟨hgm, hgL, hnorm_m, hnorm_L, fun _ {ρ} _ hunif ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := hunif (fun x : H ↦ m • x) hgm v 0 (smul_zero m) 1
  have h2 := hunif (fun x : H ↦ L • x) hgL v 0 (smul_zero L) 1
  rw [hnorm_m, pow_one, sub_zero, pow_one] at h1
  rw [hnorm_L, pow_one, sub_zero, pow_one] at h2
  exact max_le (le_of_mul_le_mul_right h1 hv_pos) (le_of_mul_le_mul_right h2 hv_pos)

/-- Optimality of `η = 2 / (L + m)`: for `0 < m ≤ L`, `(L - m) / (L + m) ≤ gdOptimalRate η m L`
for all `η : ℝ`, with equality at `η = 2 / (L + m)`. -/
theorem gdOptimalRate_optimal {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    gdOptimalRate (2 / (L + m)) m L = (L - m) / (L + m) ∧
      ∀ η : ℝ, (L - m) / (L + m) ≤ gdOptimalRate η m L := by
  have hsum_pos : 0 < L + m := by linarith
  have hL_pos : 0 < L := hm.trans_le hmL
  have h1 : 1 - (2 / (L + m)) * m = (L - m) / (L + m) := by field_simp [hsum_pos.ne']; ring
  have h2 : 1 - (2 / (L + m)) * L = -((L - m) / (L + m)) := by field_simp [hsum_pos.ne']; ring
  refine ⟨?_, fun η ↦ ?_⟩
  · rw [gdOptimalRate_def, h1, h2, abs_neg, max_self,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmL) hsum_pos.le)]
  · have h1_le : 1 - η * m ≤ gdOptimalRate η m L := (le_abs_self _).trans (le_max_left _ _)
    have h2_le : -(1 - η * L) ≤ gdOptimalRate η m L := (neg_le_abs _).trans (le_max_right _ _)
    rw [div_le_iff₀ hsum_pos]
    nlinarith [show L - m = L * (1 - η * m) + m * (-(1 - η * L)) by ring]

end GradientDescentOptimality

/-! ### Projected Gradient Descent (`eq:pgd` and `fig1_pgd`) -/

section ProjectedGradientDescent

/-- Projected gradient descent iterate sequence `x (k + 1) = convexProj C (x k - η • g (x k))`. -/
def pgdIterates {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (η : ℝ) (C : Set H)
    (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => Optimization.convexProj C (pgdIterates η C g x₀ k - η • g (pgdIterates η C g x₀ k))

@[simp] lemma pgdIterates_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (η : ℝ)
    (C : Set H) (g : H → H) (x₀ : H) : pgdIterates η C g x₀ 0 = x₀ := rfl

@[simp] lemma pgdIterates_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (η : ℝ)
    (C : Set H) (g : H → H) (x₀ : H) (k : ℕ) :
    pgdIterates η C g x₀ (k + 1) =
      Optimization.convexProj C (pgdIterates η C g x₀ k - η • g (pgdIterates η C g x₀ k)) := rfl

/-- LTI feedback system `((0), (1, 0), (1, 1)ᵀ, [[0, -η], [0, 0]])` representing projected
gradient descent. -/
def pgdFeedbackSystem (η : ℝ) : LTIFeedbackSystem 1 2 where
  A := Matrix.of fun _ _ : Fin 1 ↦ 0
  B := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ match j with | 0 => 1 | 1 => 0
  C := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match i with | 0 => 1 | 1 => 1
  D := Matrix.of fun (i j : Fin 2) ↦ match i, j with | 0, 1 => -η | _, _ => 0

/-- Two-channel oracle tuple `(convexProj C, g)` for `pgdFeedbackSystem`. -/
def pgdOracleTuple {H : Type*} [NormedAddCommGroup H] (C : Set H) (g : H → H) :
    Fin 2 → H → Set H
  | 0 => fun y ↦ {Optimization.convexProj C y}
  | 1 => fun y ↦ {g y}

/-- Equivalence between `IsLTIFeedbackTrajectory (pgdFeedbackSystem η) (pgdOracleTuple C g) ξ y u`
and the projected gradient descent update `ξ (k + 1) 0 = convexProj C (ξ k 0 - η • g (ξ k 0))`. -/
theorem isLTIFeedbackTrajectory_pgdFeedbackSystem_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (η : ℝ) (C : Set H) (g : H → H)
    (ξ : ℕ → Fin 1 → H) (y u : ℕ → Fin 2 → H) :
    IsLTIFeedbackTrajectory (pgdFeedbackSystem η) (pgdOracleTuple C g) ξ y u ↔
      (∀ k : ℕ, ξ (k + 1) 0 = Optimization.convexProj C (ξ k 0 - η • g (ξ k 0))) ∧
      (∀ k : ℕ, y k 0 = ξ k 0 - η • g (ξ k 0)) ∧
      (∀ k : ℕ, y k 1 = ξ k 0) ∧
      (∀ k : ℕ, u k 0 = Optimization.convexProj C (y k 0)) ∧
      (∀ k : ℕ, u k 1 = g (y k 1)) := by
  rw [isLTIFeedbackTrajectory_def]
  constructor
  · rintro ⟨hξ, hy, hΦ⟩
    have hu0 : ∀ k : ℕ, u k 0 = Optimization.convexProj C (y k 0) := fun k ↦ by
      simpa [pgdOracleTuple] using hΦ k 0
    have hu1 : ∀ k : ℕ, u k 1 = g (y k 1) := fun k ↦ by
      simpa [pgdOracleTuple] using hΦ k 1
    have hy1 : ∀ k : ℕ, y k 1 = ξ k 0 := fun k ↦ by
      simpa [pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two] using
        congr_fun (hy k) 1
    have hy0 : ∀ k : ℕ, y k 0 = ξ k 0 - η • g (ξ k 0) := fun k ↦ by
      have h := congr_fun (hy k) 0
      simp only [pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Matrix.of_apply, one_smul,
        zero_smul, neg_smul, Pi.add_apply, ← sub_eq_add_neg] at h
      rw [h, hu1 k, hy1 k]; abel
    refine ⟨fun k ↦ ?_, hy0, hy1, hu0, hu1⟩
    have h := congr_fun (hξ k) 0
    simp only [pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Matrix.of_apply, one_smul,
      zero_smul, Pi.add_apply, zero_add, add_zero] at h
    rw [h, hu0 k, hy0 k]
  · rintro ⟨hstep, hy0, hy1, hu0, hu1⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k i ↦ ?_⟩
    · ext i; fin_cases i
      simp only [Fin.zero_eta, pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
        Matrix.of_apply, one_smul, zero_smul, Pi.add_apply, zero_add, add_zero]
      rw [hstep k, hu0 k, hy0 k]
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
          Matrix.of_apply, one_smul, zero_smul, neg_smul, Pi.add_apply, ← sub_eq_add_neg]
        rw [hy0 k, hu1 k, hy1 k]; abel
      · simp only [pgdFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Matrix.of_apply, one_smul,
          zero_smul, Pi.add_apply, add_zero]
        exact hy1 k
    · fin_cases i
      · simpa [pgdOracleTuple] using hu0 k
      · simpa [pgdOracleTuple] using hu1 k

/-- Fixed-point characterization at a constrained minimizer `xStar ∈ C`:
`Optimization.convexProj C (xStar - η • g xStar) = xStar` for every `η ≥ 0`. -/
theorem convexProj_sub_smul_grad_eq_self_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {f : H → ℝ} {g : H → H} {xStar : H}
    (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) {η : ℝ} (hη : 0 ≤ η) :
    Optimization.convexProj C (xStar - η • g xStar) = xStar := by
  symm
  rw [Optimization.eq_convexProj_iff_inner_le_zero hCne hCcl hC]
  refine ⟨hxStar, fun y hy ↦ ?_⟩
  have hvar : 0 ≤ ⟪g xStar, y - xStar⟫_ℝ := by
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (y - xStar))) ⟪g xStar, y - xStar⟫_ℝ 0 := by
      have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • (y - xStar)) := by
        simpa only [zero_smul, add_zero] using hd
      simpa [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hdiff_quot : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ (t - 0)⁻¹ • (f (xStar + t • (y - xStar)) - f (xStar + (0 : ℝ) • (y - xStar))) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : xStar + t • (y - xStar) ∈ C := by
        have hcomb := hC hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        convert hcomb using 1; module
      have hle : f xStar ≤ f (xStar + t • (y - xStar)) := hmin hmem
      simp only [zero_smul, add_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
    exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))) hdiff_quot
  have hsub : (xStar - η • g xStar) - xStar = -(η • g xStar) := by abel
  rw [hsub, inner_neg_left, real_inner_smul_left]; nlinarith

/-- One-step contraction of projected gradient descent at a constrained
minimizer `xStar ∈ C` for `0 < m ≤ L` and `0 ≤ η ≤ 2 / (L + m)`. -/
theorem pgd_step_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {m L η : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 2 / (L + m))
    {f : H → ℝ} {g : H → H} (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) (x : H) :
    ‖Optimization.convexProj C (x - η • g x) - xStar‖ ≤
        Real.sqrt (1 - 2 * η * m * L / (L + m)) * ‖x - xStar‖ ∧
      ‖Optimization.convexProj C (x - η • g x) - xStar‖ ≤ gdOptimalRate η m L * ‖x - xStar‖ := by
  have hfix := convexProj_sub_smul_grad_eq_self_of_isMinOn hCne hCcl hC
    (hsmooth.hasFDerivAt xStar) hxStar hmin hη0
  have hnonexp : ‖Optimization.convexProj C (x - η • g x) - xStar‖ ≤
      ‖(x - xStar) - η • (g x - g xStar)‖ := by
    conv_lhs => rw [← hfix]
    have hlip := (Optimization.lipschitzWith_one_convexProj hCne hCcl hC).dist_le_mul
      (x - η • g x) (xStar - η • g xStar)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
    convert hlip using 2; rw [smul_sub]; abel
  rcases hmL.eq_or_lt with rfl | hlt
  · have hmul : η * (m + m) ≤ 2 := (le_div_iff₀ (by linarith)).mp hη
    have hmη : 0 ≤ 1 - m * η := by nlinarith
    have hmη_le : 1 - m * η ≤ 1 := by nlinarith [mul_nonneg hm.le hη0]
    have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      hm hm hf hsmooth hη0 hη (by linarith) x xStar
    have hstep' : ‖(x - xStar) - η • (g x - g xStar)‖ ≤ (1 - m * η) * ‖x - xStar‖ := by
      convert hstep using 2; rw [smul_sub]; abel
    have hsqrt_eq : Real.sqrt (1 - 2 * η * m * m / (m + m)) = Real.sqrt (1 - m * η) := by
      have h2m : m + m ≠ 0 := by linarith
      congr 1; field_simp [h2m]; ring
    have hle_sqrt : (1 - m * η) * ‖x - xStar‖ ≤ Real.sqrt (1 - m * η) * ‖x - xStar‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc 1 - m * η = Real.sqrt ((1 - m * η) ^ 2) := (Real.sqrt_sq hmη).symm
        _ ≤ Real.sqrt (1 - m * η) := Real.sqrt_le_sqrt (by nlinarith)
    have hopt_eq : gdOptimalRate η m m = 1 - m * η := by
      rw [gdOptimalRate_def, max_self, mul_comm η m, abs_of_nonneg hmη]
    exact ⟨hnonexp.trans (hsqrt_eq ▸ (hstep'.trans hle_sqrt)), hnonexp.trans (hopt_eq ▸ hstep')⟩
  · have hsl : InSlopeClass m L g :=
      inSlopeClass_of_inSmoothStrongConvexClass hlt ⟨f, hf, hsmooth⟩
    have hsec : sectorSupplyRate m L (x - xStar) (g x - g xStar) ≤ 0 :=
      sectorSupplyRate_sub_nonpos_of_inSlopeClass hsl x xStar
    exact ⟨hnonexp.trans (nesterov_gd_step_contraction hm hmL hη0 hη hsec),
      hnonexp.trans (gd_contraction_of_sectorSupplyRate_nonpos hmL η hsec)⟩

/-- Geometric convergence of `pgdIterates η C g x₀` to a constrained minimizer `xStar ∈ C`. -/
theorem pgd_hasGeometricRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {m L η : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 2 / (L + m))
    {f : H → ℝ} {g : H → H} (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) (x₀ : H) :
    HasGeometricRate (Real.sqrt (1 - 2 * η * m * L / (L + m))) (pgdIterates η C g x₀) xStar ∧
      HasGeometricRate (gdOptimalRate η m L) (pgdIterates η C g x₀) xStar :=
  ⟨hasGeometricRate_of_step_contraction (Real.sqrt_nonneg _) fun k ↦
      (pgd_step_contraction hCne hCcl hC hm hmL hη0 hη hf hsmooth hxStar hmin
        (pgdIterates η C g x₀ k)).1,
    hasGeometricRate_of_step_contraction (gdOptimalRate_nonneg η m L) fun k ↦
      (pgd_step_contraction hCne hCcl hC hm hmL hη0 hη hf hsmooth hxStar hmin
        (pgdIterates η C g x₀ k)).2⟩

end ProjectedGradientDescent

end Papers.arxiv_2205_14264
