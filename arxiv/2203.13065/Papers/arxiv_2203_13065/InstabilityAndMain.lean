module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.StabilityRealRepeated
public import «Papers».arxiv_2203_13065.StabilityDistinctAndComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Instability Criteria and Main Characterization Theorem

Proofs of Lemma 4.1 (zero eigenvalue implies Hyers-Ulam instability), Lemma 4.2 (purely
imaginary eigenvalues imply Hyers-Ulam instability), and Theorem 4.3 (necessary and sufficient
condition for Hyers-Ulam stability on $\mathbb{R}$, universal lower bound $K \ge \|A^{-1}\|_\infty$,
and exact best Hyers-Ulam constants) of `arXiv:2203.13065`.

## Main declarations

- `Papers.«arxiv-2203.13065».not_isHyersUlamStable_zero_eigenvalue`: Lemma 4.1 (`\ref{unstable1}`).
- `Papers.«arxiv-2203.13065».not_isHyersUlamStable_purely_imaginary`: Lemma 4.2 (`\ref{unstable2}`).
- `Papers.«arxiv-2203.13065».HasNonzeroRealPartEigenvalues`: spectral condition that all
  eigenvalues of $A$ have nonzero real part.
- `Papers.«arxiv-2203.13065».isHyersUlamStable_iff_nonzero_real_part`: Theorem 4.3 (equivalence
  of Hyers-Ulam stability on $\mathbb{R}$ and nonzero real parts of eigenvalues).
- `Papers.«arxiv-2203.13065».bestHUSConstant_ge_norm_inv`: Theorem 4.3 ($K \ge \|A^{-1}\|_\infty$
  for any best HUS constant $K$).
- `Papers.«arxiv-2203.13065».isBestHUSConstant_distinct_same_sign_between`: Theorem 4.3 (best HUS
  constant $\|A^{-1}\|_\infty$ for $\lambda_1 \ge a \ge \lambda_2$ with $\lambda_1 \lambda_2 > 0$).
- `Papers.«arxiv-2203.13065».isBestHUSConstant_repeated_diagonal`: Theorem 4.3 (best HUS constant
  $\|A^{-1}\|_\infty$ for a repeated eigenvalue $\lambda \ne 0$ with $a = \lambda$).

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Lemma `\ref{unstable1}`,
  Lemma `\ref{unstable2}`, Theorem `\ref{thm-main}`.
-/

public section

namespace Papers.arxiv_2203_13065

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private def pairToVec2 : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  cont := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd

private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun u : ℝ ↦ ![f₀ u, f₁ u]) ![d₀, d₁] t := by
  simpa [pairToVec2, Function.comp_def] using
    (pairToVec2.hasFDerivAt.comp t (h0.hasFDerivAt.prodMk h1.hasFDerivAt)).hasDerivAt

/-- Lemma 4.1 (Zero Eigenvalue $\implies$ Unstable): if at least one eigenvalue of
$A = \begin{bmatrix} a & b \\ c & \lambda - a \end{bmatrix}$ is zero ($bc = a(\lambda - a)$),
then $\mathbf{x}'(t) = A\mathbf{x}(t)$ is not Hyers-Ulam stable on $\mathbb{R}$. -/
theorem not_isHyersUlamStable_zero_eigenvalue {a b c lam : ℝ}
    (hbc : b * c = a * (lam - a)) :
    ¬ IsHyersUlamStable !![a, b; c, lam - a] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, lam - a]
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hbc0 : b * c + (-a) ^ 2 = 0 := by linear_combination hbc
    have hexp : ∀ t : ℝ, NormedSpace.exp (t • A) =
        !![1 + a * t, b * t; c * t, 1 - a * t] := by
      intro t
      have h := exp_smul_repeated_real (η := -a) (b := b) (c := c) (lam := 0) hbc0 t
      have hA : !![(0 : ℝ) - -a, b; c, 0 + -a] = A := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hA] at h
      rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
    by_cases hba : b ≠ -a ∨ c ≠ a
    · rw [isHyersUlamStable_def]
      rintro ⟨K, hK⟩
      rw [isHUSWithConstant_def] at hK
      let φ : ℝ → (Fin 2 → ℝ) := fun t ↦
        ![(t / 2) * ((a + b) * t + 2), (t / 2) * ((c - a) * t + 2)]
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ![1 + (a + b) * t, 1 + (c - a) * t] t := by
        intro t
        refine hasDerivAt_vec2 ?_ ?_
        · convert ((hasDerivAt_id t).div_const 2).mul
              (((hasDerivAt_id t).const_mul (a + b)).add_const 2) using 1
          · ext u; simp
          · simp only [id_eq]; ring
        · convert ((hasDerivAt_id t).div_const 2).mul
              (((hasDerivAt_id t).const_mul (c - a)).add_const 2) using 1
          · ext u; simp
          · simp only [id_eq]; ring
      have hφ_pert : IsPerturbedSolution A 1 φ := by
        rw [isPerturbedSolution_def]
        refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, fun t ↦ ?_⟩
        rw [(hφ_deriv t).deriv]
        have hres : ![1 + (a + b) * t, 1 + (c - a) * t] - A.mulVec (φ t) = ![1, 1] := by
          ext i
          fin_cases i
          · simp [A, φ]; linear_combination -(t ^ 2 / 2) * hbc
          · simp [A, φ]; linear_combination -(t ^ 2 / 2) * hbc
        rw [hres, norm_vec2_eq]
        simp
      obtain ⟨x, hxsol, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
      rcases hba with hb | hc
      · have hab0 : a + b ≠ 0 := by intro h; apply hb; linarith
        have hab_pos : 0 < |a + b| := abs_pos.mpr hab0
        let C : ℝ := 1 - a * x 0 0 - b * x 0 1
        let M : ℝ := |x 0 0| + max K 0
        let L : ℝ := 2 * (|C| + M + 1) / |a + b|
        obtain ⟨R, hR⟩ := exists_nat_gt (max L 1)
        have hR1 : 1 < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
        have hRL : L < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
        have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
        have hquad : |C| * (R : ℝ) + M < ((R : ℝ) ^ 2 / 2) * |a + b| := by
          have hmul : 2 * (|C| + M + 1) < (R : ℝ) * |a + b| := (div_lt_iff₀ hab_pos).mp hRL
          have hmulR : (|C| + M + 1) * (R : ℝ) < ((R : ℝ) ^ 2 / 2) * |a + b| := by
            nlinarith [zero_lt_one.trans hR1]
          have hMR : M ≤ M * (R : ℝ) := by nlinarith
          nlinarith [zero_lt_one.trans hR1]
        have hcomp : φ (R : ℝ) 0 - x (R : ℝ) 0 =
            ((R : ℝ) ^ 2 / 2) * (a + b) + C * (R : ℝ) - x 0 0 := by
          rw [isSystemSolution_eq_exp_smul hxsol (R : ℝ), hexp]
          simp [φ, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        have hlin_bound : |C * (R : ℝ)| = |C| * (R : ℝ) := by
          rw [abs_mul, abs_of_pos (zero_lt_one.trans hR1)]
        have hquad_abs : |((R : ℝ) ^ 2 / 2) * (a + b)| = ((R : ℝ) ^ 2 / 2) * |a + b| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        have htri := abs_add_le (φ (R : ℝ) 0 - x (R : ℝ) 0) (-(C * (R : ℝ) - x 0 0))
        have hcancel : (φ (R : ℝ) 0 - x (R : ℝ) 0) + (-(C * (R : ℝ) - x 0 0)) =
            ((R : ℝ) ^ 2 / 2) * (a + b) := by rw [hcomp]; ring
        rw [hcancel, hquad_abs, abs_neg] at htri
        have hsub_le : |-(C * (R : ℝ)) + x 0 0| ≤ |C| * (R : ℝ) + |x 0 0| := by
          have := abs_add_le (-(C * (R : ℝ))) (x 0 0)
          rw [abs_neg, hlin_bound] at this
          linarith
        have hsub_eq : |C * (R : ℝ) - x 0 0| = |-(C * (R : ℝ)) + x 0 0| := by
          rw [← abs_neg (C * (R : ℝ) - x 0 0)]
          congr 1; ring
        rw [hsub_eq] at htri
        have hnorm_le : |φ (R : ℝ) 0 - x (R : ℝ) 0| ≤ K := by
          have hb0 := hxbound (R : ℝ)
          rw [norm_vec2_eq, mul_one] at hb0
          exact le_trans (le_max_left _ _) hb0
        have hcontra : ((R : ℝ) ^ 2 / 2) * |a + b| ≤ |C| * (R : ℝ) + M := by
          dsimp [M]
          linarith [htri, hnorm_le, hsub_le, le_max_left K 0]
        linarith [hquad, hcontra]
      · have hca0 : c - a ≠ 0 := by intro h; apply hc; linarith
        have hca_pos : 0 < |c - a| := abs_pos.mpr hca0
        let C : ℝ := 1 - c * x 0 0 + a * x 0 1
        let M : ℝ := |x 0 1| + max K 0
        let L : ℝ := 2 * (|C| + M + 1) / |c - a|
        obtain ⟨R, hR⟩ := exists_nat_gt (max L 1)
        have hR1 : 1 < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
        have hRL : L < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
        have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
        have hquad : |C| * (R : ℝ) + M < ((R : ℝ) ^ 2 / 2) * |c - a| := by
          have hmul : 2 * (|C| + M + 1) < (R : ℝ) * |c - a| := (div_lt_iff₀ hca_pos).mp hRL
          have hmulR : (|C| + M + 1) * (R : ℝ) < ((R : ℝ) ^ 2 / 2) * |c - a| := by
            nlinarith [zero_lt_one.trans hR1]
          have hMR : M ≤ M * (R : ℝ) := by nlinarith
          nlinarith [zero_lt_one.trans hR1]
        have hcomp : φ (R : ℝ) 1 - x (R : ℝ) 1 =
            ((R : ℝ) ^ 2 / 2) * (c - a) + C * (R : ℝ) - x 0 1 := by
          rw [isSystemSolution_eq_exp_smul hxsol (R : ℝ), hexp]
          simp [φ, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        have hlin_bound : |C * (R : ℝ)| = |C| * (R : ℝ) := by
          rw [abs_mul, abs_of_pos (zero_lt_one.trans hR1)]
        have hquad_abs : |((R : ℝ) ^ 2 / 2) * (c - a)| = ((R : ℝ) ^ 2 / 2) * |c - a| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        have htri := abs_add_le (φ (R : ℝ) 1 - x (R : ℝ) 1) (-(C * (R : ℝ) - x 0 1))
        have hcancel : (φ (R : ℝ) 1 - x (R : ℝ) 1) + (-(C * (R : ℝ) - x 0 1)) =
            ((R : ℝ) ^ 2 / 2) * (c - a) := by rw [hcomp]; ring
        rw [hcancel, hquad_abs, abs_neg] at htri
        have hsub_le : |-(C * (R : ℝ)) + x 0 1| ≤ |C| * (R : ℝ) + |x 0 1| := by
          have := abs_add_le (-(C * (R : ℝ))) (x 0 1)
          rw [abs_neg, hlin_bound] at this
          linarith
        have hsub_eq : |C * (R : ℝ) - x 0 1| = |-(C * (R : ℝ)) + x 0 1| := by
          rw [← abs_neg (C * (R : ℝ) - x 0 1)]
          congr 1; ring
        rw [hsub_eq] at htri
        have hnorm_le : |φ (R : ℝ) 1 - x (R : ℝ) 1| ≤ K := by
          have hb0 := hxbound (R : ℝ)
          rw [norm_vec2_eq, mul_one] at hb0
          exact le_trans (le_max_right _ _) hb0
        have hcontra : ((R : ℝ) ^ 2 / 2) * |c - a| ≤ |C| * (R : ℝ) + M := by
          dsimp [M]
          linarith [htri, hnorm_le, hsub_le, le_max_left K 0]
        linarith [hquad, hcontra]
    · push Not at hba
      rcases hba with ⟨hb_eq, hc_eq⟩
      rw [isHyersUlamStable_def]
      rintro ⟨K, hK⟩
      rw [isHUSWithConstant_def] at hK
      let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t * (a * t + 1), t * (a * t - 1)]
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ![2 * a * t + 1, 2 * a * t - 1] t := by
        intro t
        refine hasDerivAt_vec2 ?_ ?_
        · convert (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul a).add_const 1) using 1
          · ext u; simp
          · simp; ring
        · convert (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul a).sub_const 1) using 1
          · ext u; simp
          · simp; ring
      have hφ_pert : IsPerturbedSolution A 1 φ := by
        rw [isPerturbedSolution_def]
        refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, fun t ↦ ?_⟩
        rw [(hφ_deriv t).deriv]
        have hres : ![2 * a * t + 1, 2 * a * t - 1] - A.mulVec (φ t) = ![1, -1] := by
          ext i
          fin_cases i
          · simp [A, φ, hb_eq, hc_eq]; ring
          · simp [A, φ, hb_eq, hc_eq]; ring
        rw [hres, norm_vec2_eq]
        simp
      obtain ⟨x, hxsol, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨R, hR⟩ := exists_nat_gt (max K 0 + |x 0 0| + 1)
        have hcomp : φ (R : ℝ) 0 - x (R : ℝ) 0 = (R : ℝ) - x 0 0 := by
          rw [isSystemSolution_eq_exp_smul hxsol (R : ℝ), hexp]
          simp only [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hb_eq]
          ring
        have hnorm_le : |φ (R : ℝ) 0 - x (R : ℝ) 0| ≤ K := by
          have hb0 := hxbound (R : ℝ)
          rw [norm_vec2_eq, mul_one] at hb0
          exact le_trans (le_max_left _ _) hb0
        have htri := abs_add_le ((R : ℝ) - x 0 0) (x 0 0)
        rw [sub_add_cancel, abs_of_nonneg (Nat.cast_nonneg R)] at htri
        rw [hcomp] at hnorm_le
        linarith [le_max_left K 0]
      · have ha_pos : 0 < |a| := abs_pos.mpr ha0
        let C : ℝ := 1 - a * x 0 0 + a * x 0 1
        let M : ℝ := |x 0 0| + max K 0
        let L : ℝ := (|C| + M + 1) / |a|
        obtain ⟨R, hR⟩ := exists_nat_gt (max L 1)
        have hR1 : 1 < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
        have hRL : L < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
        have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
        have hquad : |C| * (R : ℝ) + M < (R : ℝ) ^ 2 * |a| := by
          have hmul : |C| + M + 1 < (R : ℝ) * |a| := (div_lt_iff₀ ha_pos).mp hRL
          have hmulR : (|C| + M + 1) * (R : ℝ) < (R : ℝ) ^ 2 * |a| := by
            nlinarith [zero_lt_one.trans hR1]
          have hMR : M ≤ M * (R : ℝ) := by nlinarith
          nlinarith [zero_lt_one.trans hR1]
        have hcomp : φ (R : ℝ) 0 - x (R : ℝ) 0 =
            (R : ℝ) ^ 2 * a + C * (R : ℝ) - x 0 0 := by
          rw [isSystemSolution_eq_exp_smul hxsol (R : ℝ), hexp]
          simp only [φ, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hb_eq]
          ring
        have hlin_bound : |C * (R : ℝ)| = |C| * (R : ℝ) := by
          rw [abs_mul, abs_of_pos (zero_lt_one.trans hR1)]
        have hquad_abs : |(R : ℝ) ^ 2 * a| = (R : ℝ) ^ 2 * |a| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have htri := abs_add_le (φ (R : ℝ) 0 - x (R : ℝ) 0) (-(C * (R : ℝ) - x 0 0))
        have hcancel : (φ (R : ℝ) 0 - x (R : ℝ) 0) + (-(C * (R : ℝ) - x 0 0)) =
            (R : ℝ) ^ 2 * a := by rw [hcomp]; ring
        rw [hcancel, hquad_abs, abs_neg] at htri
        have hsub_le : |-(C * (R : ℝ)) + x 0 0| ≤ |C| * (R : ℝ) + |x 0 0| := by
          have := abs_add_le (-(C * (R : ℝ))) (x 0 0)
          rw [abs_neg, hlin_bound] at this
          linarith
        have hsub_eq : |C * (R : ℝ) - x 0 0| = |-(C * (R : ℝ)) + x 0 0| := by
          rw [← abs_neg (C * (R : ℝ) - x 0 0)]
          congr 1; ring
        rw [hsub_eq] at htri
        have hnorm_le : |φ (R : ℝ) 0 - x (R : ℝ) 0| ≤ K := by
          have hb0 := hxbound (R : ℝ)
          rw [norm_vec2_eq, mul_one] at hb0
          exact le_trans (le_max_left _ _) hb0
        have hcontra : (R : ℝ) ^ 2 * |a| ≤ |C| * (R : ℝ) + M := by
          dsimp [M]
          linarith [htri, hnorm_le, hsub_le, le_max_left K 0]
        linarith [hquad, hcontra]
  · obtain ⟨w, α₀, α₁, hwA, hw0, hℓw, hℓ0, hℓ1⟩ :
        ∃ (w : Fin 2 → ℝ) (α₀ α₁ : ℝ),
          A.mulVec w = 0 ∧ w ≠ 0 ∧ α₀ * w 0 + α₁ * w 1 ≠ 0 ∧
          α₀ * a + α₁ * c = 0 ∧ α₀ * b + α₁ * (lam - a) = 0 := by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        refine ⟨![1, -c / lam], lam, 0, ?_, ?_, ?_, by ring, by ring⟩
        · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          field_simp [hlam0]; ring
        · intro h; have := congr_fun h 0; simp at this
        · simp [hlam0]
      · by_cases ha : a = 0
        · have hb : b ≠ 0 := fun h ↦ hab ⟨ha, h⟩
          subst ha
          have hc0 : c = 0 := by
            have hbc0 : b * c = 0 := by simpa using hbc
            exact (mul_eq_zero.mp hbc0).resolve_left hb
          refine ⟨![1, 0], lam, -b, ?_, ?_, ?_, by simp [hc0], by ring⟩
          · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0]
          · intro h; have := congr_fun h 0; simp at this
          · simp [hlam0]
        · refine ⟨![-b / a, 1], c, -a, ?_, ?_, ?_, by ring, ?_⟩
          · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            · field_simp [ha]; ring
            · field_simp [ha]; linear_combination -hbc
          · intro h; have := congr_fun h 1; simp at this
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have : c * (-b / a) + -a * 1 = -(b * c + a ^ 2) / a := by field_simp [ha]; ring
            rw [this, div_ne_zero_iff]
            refine ⟨?_, ha⟩
            intro hzero
            apply hlam0
            have hlama : lam * a = 0 := by linear_combination -hzero - hbc
            exact (mul_eq_zero.mp hlama).resolve_right ha
          · linear_combination hbc
    rw [isHyersUlamStable_def]
    rintro ⟨K, hK⟩
    rw [isHUSWithConstant_def] at hK
    let m : ℝ := ‖w‖
    have hm : 0 < m := norm_pos_iff.mpr hw0
    let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ (t / m) • w
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((1 / m) • w) t := by
      intro t
      have hd1 : HasDerivAt (fun u : ℝ ↦ u / m) (1 / m) t :=
        HasDerivAt.div_const (hasDerivAt_id t) m
      exact hd1.smul_const w
    have hφ_pert : IsPerturbedSolution A 1 φ := by
      rw [isPerturbedSolution_def]
      refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, fun t ↦ ?_⟩
      rw [(hφ_deriv t).deriv]
      have hAw : A.mulVec (φ t) = 0 := by
        simp [φ, Matrix.mulVec_smul, hwA]
      rw [hAw, sub_zero, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hm.le)]
      exact le_of_eq (one_div_mul_cancel hm.ne')
    obtain ⟨x, hxsol, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
    rw [isSystemSolution_def] at hxsol
    let ψ : ℝ → ℝ := fun s ↦ α₀ * x s 0 + α₁ * x s 1
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
      intro s
      have hx0 : HasDerivAt (fun u ↦ x u 0) (A.mulVec (x s) 0) s :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
          (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hxsol s)
      have hx1 : HasDerivAt (fun u ↦ x u 1) (A.mulVec (x s) 1) s :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
          (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s (hxsol s)
      convert (HasDerivAt.const_mul α₀ hx0).add (HasDerivAt.const_mul α₁ hx1) using 1
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlin : α₀ * (a * x s 0 + b * x s 1) + α₁ * (c * x s 0 + (lam - a) * x s 1) = 0 := by
        linear_combination x s 0 * hℓ0 + x s 1 * hℓ1
      linarith
    have hψ_const : ∀ t : ℝ, ψ t = ψ 0 := fun t ↦ by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hψ_deriv s) (intervalIntegrable_const (c := (0 : ℝ)) (a := 0) (b := t))
      rw [intervalIntegral.integral_zero] at h0
      linarith
    have hℓ_pos : 0 < |α₀ * w 0 + α₁ * w 1| := abs_pos.mpr hℓw
    let C₀ : ℝ := |α₀ * x 0 0 + α₁ * x 0 1|
    let C₁ : ℝ := |α₀| + |α₁|
    obtain ⟨R, hR⟩ := exists_nat_gt ((C₀ + C₁ * max K 0 + 1) * m / |α₀ * w 0 + α₁ * w 1|)
    have hmul : (C₀ + C₁ * max K 0 + 1) * m < (R : ℝ) * |α₀ * w 0 + α₁ * w 1| :=
      (div_lt_iff₀ hℓ_pos).mp hR
    have hbd : |α₀ * (φ (R : ℝ) 0 - x (R : ℝ) 0) + α₁ * (φ (R : ℝ) 1 - x (R : ℝ) 1)| ≤
        C₁ * max K 0 := by
      have h0 : |φ (R : ℝ) 0 - x (R : ℝ) 0| ≤ max K 0 :=
        le_trans (le_trans (le_max_left _ _) (by simpa [norm_vec2_eq] using hxbound (R : ℝ)))
          (le_max_left _ _)
      have h1 : |φ (R : ℝ) 1 - x (R : ℝ) 1| ≤ max K 0 :=
        le_trans (le_trans (le_max_right _ _) (by simpa [norm_vec2_eq] using hxbound (R : ℝ)))
          (le_max_left _ _)
      calc
        |α₀ * (φ (R : ℝ) 0 - x (R : ℝ) 0) + α₁ * (φ (R : ℝ) 1 - x (R : ℝ) 1)|
          ≤ |α₀ * (φ (R : ℝ) 0 - x (R : ℝ) 0)| + |α₁ * (φ (R : ℝ) 1 - x (R : ℝ) 1)| :=
            abs_add_le _ _
        _ = |α₀| * |φ (R : ℝ) 0 - x (R : ℝ) 0| + |α₁| * |φ (R : ℝ) 1 - x (R : ℝ) 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ |α₀| * max K 0 + |α₁| * max K 0 := by gcongr
        _ = C₁ * max K 0 := by dsimp [C₁]; ring
    have hval : α₀ * (φ (R : ℝ) 0 - x (R : ℝ) 0) + α₁ * (φ (R : ℝ) 1 - x (R : ℝ) 1) =
        ((R : ℝ) / m) * (α₀ * w 0 + α₁ * w 1) - ψ 0 := by
      rw [← hψ_const (R : ℝ)]
      dsimp [φ, ψ]
      ring
    rw [hval] at hbd
    have htri := abs_add_le
      (α₀ * (φ (R : ℝ) 0 - x (R : ℝ) 0) + α₁ * (φ (R : ℝ) 1 - x (R : ℝ) 1)) (ψ 0)
    rw [hval, sub_add_cancel, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg R),
      abs_of_pos hm] at htri
    have hdiv_le : ((R : ℝ) * |α₀ * w 0 + α₁ * w 1|) / m ≤ C₁ * max K 0 + C₀ := by
      have hC0 : |ψ 0| = C₀ := rfl
      rw [hC0] at htri
      have : (R : ℝ) / m * |α₀ * w 0 + α₁ * w 1| = ((R : ℝ) * |α₀ * w 0 + α₁ * w 1|) / m := by
        ring
      linarith
    have hmul2 : (R : ℝ) * |α₀ * w 0 + α₁ * w 1| ≤ (C₁ * max K 0 + C₀) * m :=
      (div_le_iff₀ hm).mp hdiv_le
    linarith

/-- Lemma 4.2 (Purely Imaginary $\implies$ Unstable): if $A$ has purely imaginary eigenvalues
$\pm i\beta$ ($\beta > 0$, $A = \begin{bmatrix} a & b \\ c & -a \end{bmatrix}$ with
$a^2 + bc + \beta^2 = 0$), then $\mathbf{x}'(t) = A\mathbf{x}(t)$ is not Hyers-Ulam stable
on $\mathbb{R}$. -/
theorem not_isHyersUlamStable_purely_imaginary {a b c β : ℝ}
    (hβ : 0 < β) (hbc : a ^ 2 + b * c + β ^ 2 = 0) :
    ¬ IsHyersUlamStable !![a, b; c, -a] := by
  rw [isHyersUlamStable_def]
  rintro ⟨K, hK⟩
  rw [isHUSWithConstant_def] at hK
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, -a]
  have hbc' : (0 - a) ^ 2 + b * c + β ^ 2 = 0 := by linear_combination hbc
  have hexp_all : ∀ t : ℝ, NormedSpace.exp (t • A) =
      !![Real.cos (β * t) + (a / β) * Real.sin (β * t), (b / β) * Real.sin (β * t);
         (c / β) * Real.sin (β * t), Real.cos (β * t) - (a / β) * Real.sin (β * t)] := by
    intro t
    have h := exp_smul_complex (a := a) (b := b) (c := c) (α := 0) (β := β) hβ.ne' hbc' t
    have hA : !![a, b; c, 2 * (0 : ℝ) - a] = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hA] at h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  let u : ℝ → (Fin 2 → ℝ) := fun t ↦ (NormedSpace.exp (t • A)).mulVec ![1, 0]
  let m : ℝ := 1 + (|a| + |c|) / β
  have hm : 0 < m := by positivity
  have hu_bound : ∀ t : ℝ, ‖u t‖ ≤ m := by
    intro t
    have hcos : |Real.cos (β * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (β * t)| ≤ 1 := Real.abs_sin_le_one _
    rw [norm_vec2_eq]
    dsimp [u]
    rw [hexp_all]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    refine max_le ?_ ?_
    · calc
        |Real.cos (β * t) + a / β * Real.sin (β * t)|
          ≤ |Real.cos (β * t)| + |a / β| * |Real.sin (β * t)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 + (|a| / β) * 1 := by rw [abs_div, abs_of_pos hβ]; gcongr
        _ ≤ m := by
            dsimp [m]
            have : 0 ≤ |c| / β := div_nonneg (abs_nonneg _) hβ.le
            linarith [add_div |a| |c| β]
    · calc
        |c / β * Real.sin (β * t)|
          = (|c| / β) * |Real.sin (β * t)| := by rw [abs_mul, abs_div, abs_of_pos hβ]
        _ ≤ (|c| / β) * 1 := mul_le_mul_of_nonneg_left hsin (div_nonneg (abs_nonneg _) hβ.le)
        _ ≤ m := by
            dsimp [m]
            have : 0 ≤ |a| / β := div_nonneg (abs_nonneg _) hβ.le
            linarith [add_div |a| |c| β]
  let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ (t / m) • u t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((1 / m) • u t + (t / m) • A.mulVec (u t)) t := by
    intro t
    have hu_d : HasDerivAt u (A.mulVec (u t)) t := hasDerivAt_exp_smul_mulVec A ![1, 0] t
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / m) (1 / m) t :=
      HasDerivAt.div_const (hasDerivAt_id t) m
    convert hd1.smul hu_d using 1
    exact add_comm _ _
  have hφ_pert : IsPerturbedSolution A 1 φ := by
    rw [isPerturbedSolution_def]
    refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, fun t ↦ ?_⟩
    rw [(hφ_deriv t).deriv]
    have hres : ((1 / m) • u t + (t / m) • A.mulVec (u t)) - A.mulVec (φ t) = (1 / m) • u t := by
      simp only [φ, Matrix.mulVec_smul]
      abel
    rw [hres, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hm.le)]
    calc
      (1 / m) * ‖u t‖ ≤ (1 / m) * m :=
        mul_le_mul_of_nonneg_left (hu_bound t) (one_div_nonneg.mpr hm.le)
      _ = 1 := one_div_mul_cancel hm.ne'
  obtain ⟨x, hxsol, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
  obtain ⟨n, hn⟩ := exists_nat_gt ((max K 0 + |x 0 0| + 1) * (m * β) / (2 * Real.pi))
  let t : ℝ := (n : ℝ) * (2 * Real.pi / β)
  have ht_pos : 0 ≤ t := by positivity
  have hβt : β * t = ((2 * n : ℕ) : ℝ) * Real.pi := by
    dsimp [t]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hβ.ne']
  have hexp_t : NormedSpace.exp (t • A) = 1 := by
    rw [hexp_all, hβt, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul n)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hxt : x t = x 0 := by
    rw [isSystemSolution_eq_exp_smul hxsol t, hexp_t, Matrix.one_mulVec]
  have hφt : φ t 0 = t / m := by
    dsimp [φ, u]
    rw [hexp_t, Matrix.one_mulVec]
    simp
  have hmul : (max K 0 + |x 0 0| + 1) * (m * β) < (n : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hn
  have ht_gt : max K 0 + |x 0 0| + 1 < t / m := by
    rw [lt_div_iff₀ hm]
    have hmul' : (max K 0 + |x 0 0| + 1) * m * β < t * β := by
      dsimp [t]
      have : (n : ℝ) * (2 * Real.pi / β) * β = (n : ℝ) * (2 * Real.pi) := by
        field_simp [hβ.ne']
      linarith
    exact lt_of_mul_lt_mul_right hmul' hβ.le
  have hnorm_le : |φ t 0 - x t 0| ≤ K := by
    have hb0 := hxbound t
    rw [norm_vec2_eq, mul_one] at hb0
    exact le_trans (le_max_left _ _) hb0
  rw [hxt, hφt] at hnorm_le
  have htri := abs_add_le (t / m - x 0 0) (x 0 0)
  rw [sub_add_cancel, abs_of_nonneg (div_nonneg ht_pos hm.le)] at htri
  linarith [le_max_left K 0]

/-- Spectral condition that all eigenvalues of $A \in M_2(\mathbb{R})$ have nonzero real part:
every real root $\lambda$ of $\lambda^2 - \mathrm{tr}(A)\lambda + \det(A) = 0$ is nonzero,
and when the discriminant $\mathrm{tr}(A)^2 - 4\det(A) < 0$ (complex conjugate
eigenvalues $\alpha \pm i\beta$), the real part $\alpha = \mathrm{tr}(A)/2$ is nonzero. -/
def HasNonzeroRealPartEigenvalues (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ l : ℝ, l ^ 2 - (A 0 0 + A 1 1) * l + A.det = 0 → l ≠ 0) ∧
    ((A 0 0 + A 1 1) ^ 2 - 4 * A.det < 0 → A 0 0 + A 1 1 ≠ 0)

/-- Spectral trichotomy for $2 \times 2$ real matrices whose eigenvalues have nonzero real part:
either $A$ has distinct nonzero real eigenvalues $l_1 > l_2$, a repeated nonzero real eigenvalue
$\lambda \ne 0$, or complex conjugate eigenvalues $\alpha \pm i\beta$ with $\alpha \ne 0$ and
$\beta > 0$. -/
theorem hasNonzeroRealPartEigenvalues_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasNonzeroRealPartEigenvalues A ↔
      (∃ l₁ l₂ : ℝ, l₂ < l₁ ∧ l₁ ≠ 0 ∧ l₂ ≠ 0 ∧
        A 1 1 = l₁ + l₂ - A 0 0 ∧ A 0 1 * A 1 0 = (l₁ - A 0 0) * (A 0 0 - l₂)) ∨
      (∃ lam η : ℝ, lam ≠ 0 ∧
        A 0 0 = lam - η ∧ A 1 1 = lam + η ∧ A 0 1 * A 1 0 + η ^ 2 = 0) ∨
      (∃ α β : ℝ, α ≠ 0 ∧ 0 < β ∧
        A 1 1 = 2 * α - A 0 0 ∧ (α - A 0 0) ^ 2 + A 0 1 * A 1 0 + β ^ 2 = 0) := by
  let T : ℝ := A 0 0 + A 1 1
  let Δ : ℝ := T ^ 2 - 4 * A.det
  have hΔ_id : Δ = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) := by
    dsimp [Δ, T]
    rw [Matrix.det_fin_two]
    ring
  constructor
  · rintro ⟨hreal, hcomp⟩
    rcases lt_trichotomy Δ 0 with hneg | hzero | hpos
    · right; right
      refine ⟨T / 2, Real.sqrt (-Δ) / 2, ?_, ?_, ?_, ?_⟩
      · intro h; apply hcomp hneg; linarith
      · exact div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) two_pos
      · dsimp [T]; ring
      · have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
        have h1 : (T / 2 - A 0 0) ^ 2 + A 0 1 * A 1 0 + (Real.sqrt (-Δ) / 2) ^ 2 =
            (Δ + Real.sqrt (-Δ) ^ 2) / 4 := by
          rw [hΔ_id]; dsimp [T]; ring
        rw [h1, hsq]
        ring
    · right; left
      refine ⟨T / 2, (A 1 1 - A 0 0) / 2, ?_, ?_, ?_, ?_⟩
      · intro hT0
        have hdet0 : A.det = 0 := by
          have : T = 0 := by linarith
          dsimp [Δ] at hzero
          rw [this] at hzero
          linarith
        exact hreal 0 (by simp [hdet0]) rfl
      · dsimp [T]; ring
      · dsimp [T]; ring
      · have h1 : A 0 1 * A 1 0 + ((A 1 1 - A 0 0) / 2) ^ 2 = Δ / 4 := by
          rw [hΔ_id]; ring
        rw [h1, hzero]
        ring
    · left
      let δ : ℝ := Real.sqrt Δ
      have hδ : 0 < δ := Real.sqrt_pos.mpr hpos
      have hδ2 : δ ^ 2 = Δ := Real.sq_sqrt hpos.le
      let l₁ : ℝ := (T + δ) / 2
      let l₂ : ℝ := (T - δ) / 2
      have hroot1 : l₁ ^ 2 - T * l₁ + A.det = 0 := by
        have h1 : l₁ ^ 2 - T * l₁ + A.det = (δ ^ 2 - Δ) / 4 := by
          dsimp [l₁, Δ]; ring
        rw [h1, hδ2, sub_self, zero_div]
      have hroot2 : l₂ ^ 2 - T * l₂ + A.det = 0 := by
        have h1 : l₂ ^ 2 - T * l₂ + A.det = (δ ^ 2 - Δ) / 4 := by
          dsimp [l₂, Δ]; ring
        rw [h1, hδ2, sub_self, zero_div]
      refine ⟨l₁, l₂, by dsimp [l₁, l₂]; linarith, hreal l₁ hroot1, hreal l₂ hroot2, ?_, ?_⟩
      · dsimp [l₁, l₂, T]; ring
      · have h1 : (l₁ - A 0 0) * (A 0 0 - l₂) = (δ ^ 2 - (A 0 0 - A 1 1) ^ 2) / 4 := by
          dsimp [l₁, l₂, T]; ring
        rw [h1, hδ2, hΔ_id]
        ring
  · rintro (⟨l₁, l₂, hgt, hl₁, hl₂, hd, hbc⟩ | ⟨lam, η, hlam, ha, hd, hbc⟩ |
      ⟨α, β, hα, hβ, hd, hbc⟩)
    · have hT : T = l₁ + l₂ := by dsimp [T]; linarith
      have hdet : A.det = l₁ * l₂ := by
        rw [Matrix.det_fin_two, hd, hbc]; ring
      refine ⟨fun l hl ↦ ?_, fun hΔ_neg ↦ ?_⟩
      · have hfac : (l - l₁) * (l - l₂) = 0 := by
          have : (l - l₁) * (l - l₂) = l ^ 2 - T * l + A.det := by rw [hT, hdet]; ring
          rw [this]; exact hl
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact (sub_eq_zero.mp h1) ▸ hl₁
        · exact (sub_eq_zero.mp h2) ▸ hl₂
      · exfalso
        have hΔ_pos : 0 < Δ := by
          have : Δ = (l₁ - l₂) ^ 2 := by dsimp [Δ]; rw [hT, hdet]; ring
          rw [this]
          exact sq_pos_of_ne_zero (sub_ne_zero.mpr hgt.ne')
        linarith
    · have hT : T = 2 * lam := by dsimp [T]; linarith
      have hdet : A.det = lam ^ 2 := by
        rw [Matrix.det_fin_two, ha, hd]; linear_combination -hbc
      refine ⟨fun l hl ↦ ?_, fun hΔ_neg ↦ ?_⟩
      · have hfac : (l - lam) ^ 2 = 0 := by
          have : (l - lam) ^ 2 = l ^ 2 - T * l + A.det := by rw [hT, hdet]; ring
          rw [this]; exact hl
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hfac)) ▸ hlam
      · exfalso
        have hΔ_0 : Δ = 0 := by dsimp [Δ]; rw [hT, hdet]; ring
        linarith
    · have hT : T = 2 * α := by dsimp [T]; linarith
      have hdet : A.det = α ^ 2 + β ^ 2 := by
        rw [Matrix.det_fin_two, hd]; linear_combination -hbc
      refine ⟨fun l hl ↦ ?_, fun _ hT0 ↦ hα (by linarith)⟩
      exfalso
      have hpos : 0 < l ^ 2 - T * l + A.det := by
        have : l ^ 2 - T * l + A.det = (l - α) ^ 2 + β ^ 2 := by rw [hT, hdet]; ring
        rw [this]
        positivity
      linarith

/-- Theorem 4.3 (Main Result, part 1): $\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable
on $\mathbb{R}$ if and only if all eigenvalues of $A$ have nonzero real part. -/
theorem isHyersUlamStable_iff_nonzero_real_part (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHyersUlamStable A ↔ HasNonzeroRealPartEigenvalues A := by
  constructor
  · intro hst
    by_contra hnot
    rw [hasNonzeroRealPartEigenvalues_iff] at hnot
    have hdet0_or_imag :
        (∃ lam : ℝ, A 1 1 = lam - A 0 0 ∧ A 0 1 * A 1 0 = A 0 0 * (lam - A 0 0)) ∨
        (∃ β : ℝ, 0 < β ∧ A 1 1 = -A 0 0 ∧ A 0 0 ^ 2 + A 0 1 * A 1 0 + β ^ 2 = 0) := by
      let T : ℝ := A 0 0 + A 1 1
      let Δ : ℝ := T ^ 2 - 4 * A.det
      have hΔ_id : Δ = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) := by
        dsimp [Δ, T]; rw [Matrix.det_fin_two]; ring
      by_cases hdet : A.det = 0
      · left
        refine ⟨T, by dsimp [T]; ring, ?_⟩
        rw [Matrix.det_fin_two] at hdet
        dsimp [T]
        linarith
      · have hT0 : T = 0 := by
          by_contra hTne
          apply hnot
          rcases lt_trichotomy Δ 0 with hneg | hzero | hpos
          · right; right
            refine ⟨T / 2, Real.sqrt (-Δ) / 2, div_ne_zero hTne two_ne_zero,
              div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) two_pos,
              by dsimp [T]; ring, ?_⟩
            have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
            have h1 : (T / 2 - A 0 0) ^ 2 + A 0 1 * A 1 0 + (Real.sqrt (-Δ) / 2) ^ 2 =
                (Δ + Real.sqrt (-Δ) ^ 2) / 4 := by rw [hΔ_id]; dsimp [T]; ring
            rw [h1, hsq]; ring
          · right; left
            refine ⟨T / 2, (A 1 1 - A 0 0) / 2, div_ne_zero hTne two_ne_zero,
              by dsimp [T]; ring, by dsimp [T]; ring, ?_⟩
            have h1 : A 0 1 * A 1 0 + ((A 1 1 - A 0 0) / 2) ^ 2 = Δ / 4 := by rw [hΔ_id]; ring
            rw [h1, hzero]; ring
          · left
            let δ : ℝ := Real.sqrt Δ
            have hδ2 : δ ^ 2 = Δ := Real.sq_sqrt hpos.le
            let l₁ : ℝ := (T + δ) / 2
            let l₂ : ℝ := (T - δ) / 2
            have hl12 : l₁ * l₂ = A.det := by
              have : l₁ * l₂ = (T ^ 2 - δ ^ 2) / 4 := by dsimp [l₁, l₂]; ring
              rw [this, hδ2]; dsimp [Δ]; ring
            refine ⟨l₁, l₂, by dsimp [l₁, l₂]; linarith [Real.sqrt_pos.mpr hpos],
              left_ne_zero_of_mul (hl12.symm ▸ hdet),
              right_ne_zero_of_mul (hl12.symm ▸ hdet),
              by dsimp [l₁, l₂, T]; ring, ?_⟩
            have h1 : (l₁ - A 0 0) * (A 0 0 - l₂) = (δ ^ 2 - (A 0 0 - A 1 1) ^ 2) / 4 := by
              dsimp [l₁, l₂, T]; ring
            rw [h1, hδ2, hΔ_id]; ring
        have hd : A 1 1 = -A 0 0 := by dsimp [T] at hT0; linarith
        have hdet_pos : 0 < A.det := by
          by_contra hle
          apply hnot
          left
          let δ : ℝ := Real.sqrt (-4 * A.det)
          have hδ2 : δ ^ 2 = -4 * A.det := Real.sq_sqrt (by linarith)
          have hδ_pos : 0 < δ :=
            Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne (not_lt.mp hle) hdet])
          refine ⟨δ / 2, -δ / 2, by linarith, div_ne_zero hδ_pos.ne' two_ne_zero,
            div_ne_zero (neg_ne_zero.mpr hδ_pos.ne') two_ne_zero, by linarith, ?_⟩
          have h1 : (δ / 2 - A 0 0) * (A 0 0 - -δ / 2) = δ ^ 2 / 4 - A 0 0 ^ 2 := by ring
          rw [h1, hδ2, Matrix.det_fin_two, hd]
          ring
        right
        refine ⟨Real.sqrt A.det, Real.sqrt_pos.mpr hdet_pos, hd, ?_⟩
        have hsq : Real.sqrt A.det ^ 2 = A.det := Real.sq_sqrt hdet_pos.le
        rw [hsq, Matrix.det_fin_two, hd]
        ring
    rcases hdet0_or_imag with ⟨lam, hd, hbc⟩ | ⟨β, hβ, hd, hbc⟩
    · have hA : A = !![A 0 0, A 0 1; A 1 0, lam - A 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
      rw [hA] at hst
      exact not_isHyersUlamStable_zero_eigenvalue hbc hst
    · have hA : A = !![A 0 0, A 0 1; A 1 0, -A 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
      rw [hA] at hst
      exact not_isHyersUlamStable_purely_imaginary hβ hbc hst
  · rw [hasNonzeroRealPartEigenvalues_iff, isHyersUlamStable_def]
    rintro (⟨l₁, l₂, hgt, hl₁, hl₂, hd, hbc⟩ | ⟨lam, η, hlam, ha, hd, hbc⟩ |
      ⟨α, β, hα, hβ, hd, hbc⟩)
    · have hA : A = !![A 0 0, A 0 1; A 1 0, l₁ + l₂ - A 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
      rw [hA]
      rcases lt_trichotomy l₁ 0 with h1neg | rfl | h1pos
      · exact ⟨_, isHUSWithConstant_distinct_neg h1neg hgt hbc⟩
      · exact False.elim (hl₁ rfl)
      · rcases lt_trichotomy l₂ 0 with h2neg | rfl | h2pos
        · exact ⟨_, isHUSWithConstant_distinct_opposite_sign h1pos h2neg hbc⟩
        · exact False.elim (hl₂ rfl)
        · exact ⟨_, isHUSWithConstant_distinct_pos hgt h2pos hbc⟩
    · have hA : A = !![lam - η, A 0 1; A 1 0, lam + η] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd]
      rw [hA]
      rcases lt_trichotomy lam 0 with hneg | rfl | hpos
      · exact ⟨_, isHUSWithConstant_repeated_neg hneg hbc⟩
      · exact False.elim (hlam rfl)
      · exact ⟨_, isHUSWithConstant_repeated_pos hpos hbc⟩
    · have hA : A = !![A 0 0, A 0 1; A 1 0, 2 * α - A 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
      rw [hA]
      exact ⟨_, isHUSWithConstant_complex hα hβ hbc⟩

/-- Theorem 4.3 (Main Result, part 2): any Hyers-Ulam stability constant $K$ for a stable
$2 \times 2$ constant-coefficient system satisfies $K \ge \|A^{-1}\|_\infty$, and in particular
any best (minimal) HUS constant satisfies $K \ge \|A^{-1}\|_\infty$. -/
theorem husConstant_ge_norm_inv {A : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hK : IsHUSWithConstant A K) : ‖A⁻¹‖ ≤ K := by
  have hspec :=
    (isHyersUlamStable_iff_nonzero_real_part A).mp ((isHyersUlamStable_def A).mpr ⟨K, hK⟩)
  rw [hasNonzeroRealPartEigenvalues_iff] at hspec
  refine husConstant_ge_norm_inv_of_forall_unit fun e he ↦ ?_
  rcases hspec with ⟨l₁, l₂, hgt, hl₁, hl₂, hd, hbc⟩ | ⟨lam, η, hlam, ha, hd, hbc⟩ |
      ⟨α, β, hα, hβ, hd, hbc⟩
  · have hA : A = !![A 0 0, A 0 1; A 1 0, l₁ + l₂ - A 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
    rw [hA] at hK ⊢
    exact husConstant_ge_norm_inv_mulVec_distinct_real hgt hl₁ hl₂ hbc hK he
  · have hA : A = !![lam - η, A 0 1; A 1 0, lam + η] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd]
    rw [hA] at hK ⊢
    exact husConstant_ge_norm_inv_mulVec_repeated_real hlam hbc hK he
  · have hA : A = !![A 0 0, A 0 1; A 1 0, 2 * α - A 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
    rw [hA] at hK ⊢
    exact husConstant_ge_norm_inv_mulVec_complex hα hβ.ne' hbc hK he

/-- Corollary of Theorem 4.3 for the best (minimal) Hyers-Ulam constant:
$K \ge \|A^{-1}\|_\infty$. -/
theorem bestHUSConstant_ge_norm_inv {A : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hK : IsBestHUSConstant A K) : ‖A⁻¹‖ ≤ K := by
  rw [isBestHUSConstant_def] at hK
  exact husConstant_ge_norm_inv hK.1

/-- Theorem 4.3 (Main Result, part 3a): if $A$ has distinct real eigenvalues $\lambda_1 > \lambda_2$
with $\lambda_1 \lambda_2 > 0$ and $\lambda_1 \ge a \ge \lambda_2$, then $\|A^{-1}\|_\infty$ is
the best (minimal) Hyers-Ulam stability constant. -/
theorem isBestHUSConstant_distinct_same_sign_between {a b c l₁ l₂ : ℝ}
    (hgt : l₂ < l₁) (hprod : 0 < l₁ * l₂) (ha1 : a ≤ l₁) (ha2 : l₂ ≤ a)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsBestHUSConstant !![a, b; c, l₁ + l₂ - a] ‖(!![a, b; c, l₁ + l₂ - a])⁻¹‖ := by
  rw [isBestHUSConstant_def]
  refine ⟨?_, fun K' hK' ↦ husConstant_ge_norm_inv hK'⟩
  rcases lt_trichotomy l₁ 0 with h1neg | rfl | h1pos
  · have h := isHUSWithConstant_distinct_neg (a := a) (b := b) (c := c) h1neg hgt hbc
    have hcond : l₂ ≤ a ∧ a ≤ l₁ := ⟨ha2, ha1⟩
    simp only [hcond, and_self, ↓reduceIte] at h
    exact h
  · simp at hprod
  · have h2pos : 0 < l₂ := pos_of_mul_pos_right hprod h1pos.le
    exact isHUSWithConstant_distinct_pos_between hgt h2pos ha1 ha2 hbc

/-- Theorem 4.3 (Main Result, part 3b): if $A$ has a repeated nonzero real eigenvalue
$\lambda \ne 0$ with $a = \lambda$ ($bc = 0$), then $\|A^{-1}\|_\infty$ is the best (minimal)
Hyers-Ulam stability constant. -/
theorem isBestHUSConstant_repeated_diagonal {b c lam : ℝ}
    (hlam : lam ≠ 0) (hbc : b * c = 0) :
    IsBestHUSConstant !![lam, b; c, lam] ‖(!![lam, b; c, lam])⁻¹‖ := by
  rw [isBestHUSConstant_def]
  have hbc0 : b * c + (0 : ℝ) ^ 2 = 0 := by linear_combination hbc
  have hmat : !![lam - 0, b; c, lam + 0] = (!![lam, b; c, lam] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, fun K' hK' ↦ husConstant_ge_norm_inv hK'⟩
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have h := isHUSWithConstant_repeated_neg (η := 0) (b := b) (c := c) hneg hbc0
    simp only [↓reduceIte, hmat] at h
    exact h
  · exact False.elim (hlam rfl)
  · have h := isHUSWithConstant_repeated_pos (η := 0) (b := b) (c := c) hpos hbc0
    simp only [↓reduceIte, hmat] at h
    exact h

end Papers.arxiv_2203_13065

end
