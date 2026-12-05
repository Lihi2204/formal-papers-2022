module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.MainInequality
public import Papers.arxiv_2210_16100.BoxCrossing

/-!
# Box-Crossing Pivotal Scaling and Discrete Margulis–Russo Lower Bound

Formalization of Theorem 3.2 (`\label{thm-cross-piv}`, Eq. 22) and Corollary 3.4
(`\label{cor-cross-deriv}`, Eq. 23) of Jacob van den Berg and Henk Don, *"An OSSS-type inequality
for uniformly drawn subsets of fixed size"*, `arXiv:2210.16100`:

1. **Expected $0$-pivotal count (`\label{thm-cross-piv}`, Eq. 22)**:
   `integral_zeroPivotalCount_horizCrossing_ge` and `theorem_3_2` establish
   $E_{R^2/2, V_R}[N_R^0] \ge C R^\alpha$ for all even $R \ge 2$ with explicit $\alpha > 0$ and
   $C > 0$, combining Theorem 1.1(a) (`theorem_1_1_a`) with the height-averaged Schramm–Steif
   revealment bound (`avg_revealment_schrammSteifTree_le`).
2. **Discrete derivative lower bound (`\label{cor-cross-deriv}`, Eq. 23)**:
   `discrete_deriv_horizCrossing_ge` and `corollary_3_4` deduce
   $(P_{R^2/2 + 1, V_R}(A_R) - P_{R^2/2, V_R}(A_R)) / (1 / R^2) \ge 2 C R^\alpha$ via
   Observation 3.5 (`kOutOfEProb_succ_sub_eq`).
3. **Intended-domain non-vacuity (`nonvacuity_horizCrossing_even_box`)**: explicit configurations
   in the middle slice $\Omega_{8, V_4}$ witnessing both $A_4$ and $A_4^c$.

## Main declarations

- `Papers.arxiv_2210_16100.boxCrossingPivotConst`,
  `Papers.arxiv_2210_16100.integral_zeroPivotalCount_horizCrossing_ge`,
  `Papers.arxiv_2210_16100.theorem_3_2`.
- `Papers.arxiv_2210_16100.discrete_deriv_horizCrossing_ge`,
  `Papers.arxiv_2210_16100.corollary_3_4`.
- `Papers.arxiv_2210_16100.nonvacuity_horizCrossing_even_box`.

## Source correspondence

- Section 3: Theorem 3.2 (`\label{thm-cross-piv}`, Eq. 22) in
  `integral_zeroPivotalCount_horizCrossing_ge` and `theorem_3_2`; Corollary 3.4
  (`\label{cor-cross-deriv}`, Eq. 23) in `discrete_deriv_horizCrossing_ge` and `corollary_3_4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Theorem 3.2 and Corollary 3.4 -/

section BoxCrossingMain

/-- Witness constant $C_1 > 0$ extracted from Theorem 1.1(a) (`theorem_1_1_a`). -/
noncomputable def mainInequalityConst : ℝ :=
  Classical.choose theorem_1_1_a.{0}

private lemma mainInequalityConst_pos : 0 < mainInequalityConst :=
  (Classical.choose_spec theorem_1_1_a.{0}).1

private lemma mainInequalityConst_spec {E : Type} [Fintype E] (hEven : Even (Fintype.card E))
    {A : Set (E → Bool)} (hA : IsUpperSet A) (T : DecisionTree E) :
    kOutOfEProb E (Fintype.card E / 2) A * (1 - kOutOfEProb E (Fintype.card E / 2) A) ≤
      mainInequalityConst *
        (∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
            revealment (Fintype.card E / 2) A T e +
          ∑ e : E, zeroPivotalInfluence (Fintype.card E / 2) A e *
            avgRevealment (Fintype.card E / 2) A T) :=
  (Classical.choose_spec theorem_1_1_a.{0}).2 E hEven A hA T

/-- Explicit positive prefactor $C > 0$ in Theorem 3.2 (`\label{thm-cross-piv}`, Eq. 22). -/
noncomputable def boxCrossingPivotConst : ℝ :=
  min (1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst))
    (1 / (16 * mainInequalityConst))

theorem boxCrossingPivotConst_pos : 0 < boxCrossingPivotConst := by
  have h1 : 0 < mainInequalityConst := mainInequalityConst_pos
  have h2 : 0 < schrammSteifAvgRevealmentConst := schrammSteifAvgRevealmentConst_pos
  exact lt_min (by positivity) (by positivity)

/-- **Theorem 3.2 (`\label{thm-cross-piv}`, Eq. 22, explicit constants)**: for all even $R \ge 2$,
the expected number of $0$-pivotal vertices for horizontal box crossing under $P_{R^2/2, V_R}$
satisfies $E_{R^2/2, V_R}[N_R^0] \ge C_{\mathrm{piv}} R^\alpha$. -/
theorem integral_zeroPivotalCount_horizCrossing_ge {R : ℕ} (hEven : Even R) (hR : 2 ≤ R) :
    boxCrossingPivotConst * (R : ℝ) ^ boxCrossingExp ≤
      ∫ ω, (zeroPivotalCount (horizCrossingEvent R) ω : ℝ)
        ∂(kOutOfEMeasure (boxSet R) (R ^ 2 / 2)) := by
  have hcard : Fintype.card (boxSet R) = R ^ 2 := fintypeCard_boxSet R
  have hk_le : R ^ 2 / 2 ≤ Fintype.card (boxSet R) := by rw [hcard]; exact Nat.div_le_self _ _
  have hEven_card : Even (Fintype.card (boxSet R)) := by
    rw [hcard]; exact hEven.pow_of_ne_zero (by omega)
  have hA : IsUpperSet (horizCrossingEvent R) := isUpperSet_horizCrossingEvent R
  have hprob : kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) = 1 / 2 :=
    kOutOfEProb_horizCrossingEvent hEven hR
  have hC0 : 0 < mainInequalityConst := mainInequalityConst_pos
  have hsum_eq : ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w =
      ∫ ω, (zeroPivotalCount (horizCrossingEvent R) ω : ℝ)
        ∂(kOutOfEMeasure (boxSet R) (R ^ 2 / 2)) :=
    (integral_zeroPivotalCount_eq_sum hk_le (horizCrossingEvent R)).symm
  have hsum_nn : 0 ≤ ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w :=
    Finset.sum_nonneg fun w _ ↦ zeroPivotalInfluence_nonneg _ _ w
  rcases hEven with ⟨m, hm⟩
  by_cases hm1 : m = 1
  · have hR2 : R = 2 := by omega
    subst hR2
    let T₀ := schrammSteifTree (R := 2) le_rfl ⟨0, by omega⟩
    have hmain := mainInequalityConst_spec hEven_card hA T₀
    rw [hcard, show (2 ^ 2 / 2 : ℕ) = 2 by norm_num] at hmain
    have hprob2 : kOutOfEProb (boxSet 2) 2 (horizCrossingEvent 2) = 1 / 2 := by
      simpa using hprob
    rw [hprob2] at hmain
    have hterm1 : ∑ w : boxSet 2,
        zeroPivotalInfluence 2 (horizCrossingEvent 2) w *
          revealment 2 (horizCrossingEvent 2) T₀ w ≤
        ∑ w : boxSet 2, zeroPivotalInfluence 2 (horizCrossingEvent 2) w :=
      Finset.sum_le_sum fun w _ ↦
        mul_le_of_le_one_right (zeroPivotalInfluence_nonneg _ _ w) (revealment_le_one _ _ _ w)
    have hterm2 : ∑ w : boxSet 2,
        zeroPivotalInfluence 2 (horizCrossingEvent 2) w *
          avgRevealment 2 (horizCrossingEvent 2) T₀ ≤
        ∑ w : boxSet 2, zeroPivotalInfluence 2 (horizCrossingEvent 2) w :=
      Finset.sum_le_sum fun w _ ↦
        mul_le_of_le_one_right (zeroPivotalInfluence_nonneg _ _ w) (avgRevealment_le_one _ _ _)
    have h2pow : ((2 : ℕ) : ℝ) ^ boxCrossingExp ≤ 2 := by
      calc ((2 : ℕ) : ℝ) ^ boxCrossingExp
          ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [boxCrossingExp_le_half])
        _ = 2 := Real.rpow_one 2
    have hC_le : boxCrossingPivotConst ≤ 1 / (16 * mainInequalityConst) := min_le_right _ _
    have hlb : 1 / (8 * mainInequalityConst) ≤
        ∑ w : boxSet 2, zeroPivotalInfluence 2 (horizCrossingEvent 2) w := by
      have h1 : (1 / 4 : ℝ) ≤ mainInequalityConst *
          (2 * ∑ w : boxSet 2, zeroPivotalInfluence 2 (horizCrossingEvent 2) w) := by
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [← hsum_eq, show (2 ^ 2 / 2 : ℕ) = 2 by norm_num]
    calc boxCrossingPivotConst * ((2 : ℕ) : ℝ) ^ boxCrossingExp
        ≤ (1 / (16 * mainInequalityConst)) * 2 :=
          mul_le_mul hC_le h2pow (Real.rpow_nonneg (by norm_num) _) (by positivity)
      _ = 1 / (8 * mainInequalityConst) := by ring
      _ ≤ ∑ w : boxSet 2, zeroPivotalInfluence 2 (horizCrossingEvent 2) w := hlb
  · have hR4 : 4 ≤ R := by omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    have hCavg : 0 < schrammSteifAvgRevealmentConst := schrammSteifAvgRevealmentConst_pos
    have havg_w : ∀ w : boxSet R,
        (1 / (R : ℝ)) *
          ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
            (schrammSteifTree hR y₀) w ≤
          schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp) :=
      fun w ↦ avg_revealment_schrammSteifTree_le ⟨m, hm⟩ hR4 w
    have havg_bar : (1 / (R : ℝ)) *
        ∑ y₀ : Fin R, avgRevealment (R ^ 2 / 2) (horizCrossingEvent R)
          (schrammSteifTree hR y₀) ≤
        schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp) := by
      have hswap : ∑ y₀ : Fin R,
            avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) =
          (1 / (R : ℝ) ^ 2) * ∑ u : boxSet R,
            ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
              (schrammSteifTree hR y₀) u := by
        simp_rw [avgRevealment_def, hcard, Nat.cast_pow]
        rw [← Finset.mul_sum, Finset.sum_comm]
      calc (1 / (R : ℝ)) *
            ∑ y₀ : Fin R, avgRevealment (R ^ 2 / 2) (horizCrossingEvent R)
              (schrammSteifTree hR y₀)
          = (1 / (R : ℝ) ^ 2) * ∑ u : boxSet R,
              ((1 / (R : ℝ)) * ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
                (schrammSteifTree hR y₀) u) := by
            rw [hswap]; simp_rw [← Finset.mul_sum]; ring
        _ ≤ (1 / (R : ℝ) ^ 2) * ∑ _u : boxSet R,
              (schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ havg_w u) (by positivity)
        _ = schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
            field_simp [hR_pos.ne']
    have hper_y : ∀ y₀ : Fin R,
        (1 / 4 : ℝ) ≤ mainInequalityConst *
          (∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) w +
            ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀)) := by
      intro y₀
      have hmain := mainInequalityConst_spec hEven_card hA (schrammSteifTree hR y₀)
      rw [hcard, hprob] at hmain
      linarith
    have hsum_y : (1 / 4 : ℝ) ≤ mainInequalityConst *
        ((1 / (R : ℝ)) * ∑ y₀ : Fin R,
          (∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) w +
            ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀))) := by
      have htot := Finset.sum_le_sum (s := Finset.univ) fun (y₀ : Fin R) _ ↦ hper_y y₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        at htot
      have hscaled := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity)
      have hcancel : (1 / (R : ℝ)) * ((R : ℝ) * (1 / 4 : ℝ)) = 1 / 4 := by
        field_simp [hR_pos.ne']
      linarith [hcancel]
    have hbound1 : (1 / (R : ℝ)) * ∑ y₀ : Fin R,
        ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
          revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) w ≤
        (schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp)) *
          ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (R : ℝ)), mul_assoc,
        mul_comm (schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp))]
      exact mul_le_mul_of_nonneg_left (havg_w w) (zeroPivotalInfluence_nonneg _ _ w)
    have hbound2 : (1 / (R : ℝ)) * ∑ y₀ : Fin R,
        ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
          avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) ≤
        (schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp)) *
          ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum,
        show 1 / (R : ℝ) *
            ((∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w) *
              ∑ y₀ : Fin R,
                avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀)) =
          (1 / (R : ℝ) * ∑ y₀ : Fin R,
            avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀)) *
          ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w by ring]
      exact mul_le_mul_of_nonneg_right havg_bar hsum_nn
    have hcomb_avg : (1 / 4 : ℝ) ≤
        (2 * mainInequalityConst * schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp)) *
          ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w := by
      have hsplit : (1 / (R : ℝ)) * ∑ y₀ : Fin R,
          (∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) w +
            ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀)) =
          ((1 / (R : ℝ)) * ∑ y₀ : Fin R,
            ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀) w) +
          ((1 / (R : ℝ)) * ∑ y₀ : Fin R,
            ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w *
              avgRevealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR y₀)) := by
        rw [Finset.sum_add_distrib, mul_add]
      nlinarith [hsum_y, hsplit, hbound1, hbound2]
    have hpow_mul : (R : ℝ) ^ boxCrossingExp * (R : ℝ) ^ (-boxCrossingExp) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    have hC_le : boxCrossingPivotConst ≤
        1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst) := min_le_left _ _
    have hstep1 : boxCrossingPivotConst * (R : ℝ) ^ boxCrossingExp ≤
        (1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) *
          (R : ℝ) ^ boxCrossingExp :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hR_pos.le _)
    have hstep2 : (1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) *
          (R : ℝ) ^ boxCrossingExp ≤
        ∑ w : boxSet R, zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) w := by
      have hpos_den : 0 < 2 * mainInequalityConst * schrammSteifAvgRevealmentConst *
          (R : ℝ) ^ (-boxCrossingExp) := by positivity
      have hdiv := (div_le_iff₀' hpos_den).mpr hcomb_avg
      have h_eq : (1 / 4 : ℝ) /
            (2 * mainInequalityConst * schrammSteifAvgRevealmentConst *
              (R : ℝ) ^ (-boxCrossingExp)) =
          (1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) *
            (R : ℝ) ^ boxCrossingExp := by
        calc (1 / 4 : ℝ) /
              (2 * mainInequalityConst * schrammSteifAvgRevealmentConst *
                (R : ℝ) ^ (-boxCrossingExp))
            = ((1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) * 1) /
                (R : ℝ) ^ (-boxCrossingExp) := by ring
          _ = ((1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) *
                ((R : ℝ) ^ boxCrossingExp * (R : ℝ) ^ (-boxCrossingExp))) /
                (R : ℝ) ^ (-boxCrossingExp) := by rw [hpow_mul]
          _ = (1 / (8 * mainInequalityConst * schrammSteifAvgRevealmentConst)) *
                (R : ℝ) ^ boxCrossingExp := by
              have hne : (R : ℝ) ^ (-boxCrossingExp) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
              field_simp [hne]
      linarith [hdiv, h_eq]
    rw [← hsum_eq]
    exact hstep1.trans hstep2

/-- **Theorem 3.2 (`\label{thm-cross-piv}`, Eq. 22)**: existential form matching the paper's
statement: there exist $\alpha > 0$ and $C > 0$ such that $E_{R^2/2, R^2}(N_R^0) \ge C R^\alpha$
for all even $R \ge 2$. -/
theorem theorem_3_2 :
    ∃ (α C : ℝ), 0 < α ∧ 0 < C ∧
      ∀ {R : ℕ}, Even R → 2 ≤ R →
        C * (R : ℝ) ^ α ≤
          ∫ ω, (zeroPivotalCount (horizCrossingEvent R) ω : ℝ)
            ∂(kOutOfEMeasure (boxSet R) (R ^ 2 / 2)) :=
  ⟨boxCrossingExp, boxCrossingPivotConst, boxCrossingExp_pos, boxCrossingPivotConst_pos,
    fun hEven hR ↦ integral_zeroPivotalCount_horizCrossing_ge hEven hR⟩

/-- **Corollary 3.4 (`\label{cor-cross-deriv}`, Eq. 23, explicit constants)**: for all even
$R \ge 2$, the discrete derivative of the horizontal box-crossing probability at $k = R^2 / 2$
satisfies $(P_{R^2/2 + 1, V_R}(A_R) - P_{R^2/2, V_R}(A_R)) / (1 / R^2) \ge 2 C_{\mathrm{piv}}
R^\alpha$. -/
theorem discrete_deriv_horizCrossing_ge {R : ℕ} (hEven : Even R) (hR : 2 ≤ R) :
    2 * boxCrossingPivotConst * (R : ℝ) ^ boxCrossingExp ≤
      (kOutOfEProb (boxSet R) (R ^ 2 / 2 + 1) (horizCrossingEvent R) -
        kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R)) / (1 / (R : ℝ) ^ 2) := by
  have hcard : Fintype.card (boxSet R) = R ^ 2 := fintypeCard_boxSet R
  have hk1 : R ^ 2 / 2 + 1 ≤ Fintype.card (boxSet R) := by
    rw [hcard]; rcases hEven with ⟨m, hm⟩; rw [hm]
    have hsq : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
    have hm1 : 1 ≤ m := by omega
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
    omega
  have hsub : ((Fintype.card (boxSet R) - R ^ 2 / 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 / 2 := by
    rcases hEven with ⟨m, hm⟩
    have hnat : Fintype.card (boxSet R) - R ^ 2 / 2 = 2 * m ^ 2 := by
      rw [hcard, hm]
      have hsq : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
      omega
    rw [hnat, hm]; push_cast; ring
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrusso := kOutOfEProb_succ_sub_eq hk1 (isUpperSet_horizCrossingEvent R)
  rw [hrusso, hsub]
  have hdiv_eq : ((1 / ((R : ℝ) ^ 2 / 2)) *
        ∫ ω, (zeroPivotalCount (horizCrossingEvent R) ω : ℝ)
          ∂(kOutOfEMeasure (boxSet R) (R ^ 2 / 2))) / (1 / (R : ℝ) ^ 2) =
      2 * ∫ ω, (zeroPivotalCount (horizCrossingEvent R) ω : ℝ)
        ∂(kOutOfEMeasure (boxSet R) (R ^ 2 / 2)) := by
    field_simp [hR_ne]
  rw [hdiv_eq]
  linarith [integral_zeroPivotalCount_horizCrossing_ge hEven hR]

/-- **Corollary 3.4 (`\label{cor-cross-deriv}`, Eq. 23)**: for all even $R \ge 2$, the discrete
derivative with respect to occupied vertex density is at least $2 C R^\alpha$ with the constants
$C, \alpha > 0$ from Theorem 3.2. -/
theorem corollary_3_4 :
    ∃ (α C : ℝ), 0 < α ∧ 0 < C ∧
      ∀ {R : ℕ}, Even R → 2 ≤ R →
        2 * C * (R : ℝ) ^ α ≤
          (kOutOfEProb (boxSet R) (R ^ 2 / 2 + 1) (horizCrossingEvent R) -
            kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R)) / (1 / (R : ℝ) ^ 2) :=
  ⟨boxCrossingExp, boxCrossingPivotConst, boxCrossingExp_pos, boxCrossingPivotConst_pos,
    fun hEven hR ↦ discrete_deriv_horizCrossing_ge hEven hR⟩

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain non-vacuity**: on the $4 \times 4$ triangular-lattice box (`R = 4`, even,
`k = 8`), the middle slice $\Omega_{8, V_4}$ contains both a horizontal-crossing configuration
and a non-crossing configuration, so $0 < P_{8, V_4}(A_4) < 1$ and the Theorem 1.1(a) / Theorem 3.2
hypotheses are jointly satisfied on a genuine non-trivial instance. -/
theorem nonvacuity_horizCrossing_even_box :
    ∃ (R : ℕ) (ω₁ ω₀ : boxSet R → Bool),
      Even R ∧ 2 ≤ R ∧
      ω₁ ∈ sliceSet (boxSet R) (R ^ 2 / 2) ∧ ω₁ ∈ horizCrossingEvent R ∧
      ω₀ ∈ sliceSet (boxSet R) (R ^ 2 / 2) ∧ ω₀ ∉ horizCrossingEvent R := by
  let ω₁ : boxSet 4 → Bool := fun v ↦ decide ((boxCoord 4 v).2.1 < 2)
  let ω₀ : boxSet 4 → Bool := fun v ↦ decide ((boxCoord 4 v).1.1 < 2)
  have hwt1 : hammingWeight ω₁ = 8 := by
    rw [hammingWeight_def]
    have hbij : (Finset.univ.filter fun v : boxSet 4 ↦ ω₁ v = true).card =
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦ p.2.1 < 2).card :=
      Finset.card_bij (fun v _ ↦ boxCoord 4 v)
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω₁, decide_eq_true_eq] at hv ⊢
          exact hv)
        (fun a _ b _ h ↦ (boxCoord 4).injective h)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨boxVertex 4 p,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            boxCoord_boxVertex 4 p⟩
          simp only [ω₁, boxCoord_boxVertex, decide_eq_true_eq]
          exact hp)
    rw [hbij]; decide
  have hwt0 : hammingWeight ω₀ = 8 := by
    rw [hammingWeight_def]
    have hbij : (Finset.univ.filter fun v : boxSet 4 ↦ ω₀ v = true).card =
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦ p.1.1 < 2).card :=
      Finset.card_bij (fun v _ ↦ boxCoord 4 v)
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω₀, decide_eq_true_eq] at hv ⊢
          exact hv)
        (fun a _ b _ h ↦ (boxCoord 4).injective h)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨boxVertex 4 p,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            boxCoord_boxVertex 4 p⟩
          simp only [ω₀, boxCoord_boxVertex, decide_eq_true_eq]
          exact hp)
    rw [hbij]; decide
  refine ⟨4, ω₁, ω₀, ⟨2, rfl⟩, by omega, ?_, ?_, ?_, ?_⟩
  · rw [mem_sliceSet_iff]; exact hwt1
  · rw [horizCrossingEvent_iff_walkEvent_extend (by omega)]
    refine ⟨(0, 0), mem_rhombusLeft_iff.mpr ⟨rfl, by omega⟩,
      (3, 0), mem_rhombusRight_iff.mpr ⟨rfl, by omega⟩,
      SimpleGraph.Walk.cons (v := (1, 0)) ?_
        (SimpleGraph.Walk.cons (v := (2, 0)) ?_
          (SimpleGraph.Walk.cons (v := (3, 0)) ?_ SimpleGraph.Walk.nil)), fun p hp ↦ ?_⟩
    · rw [SimpleGraph.triangularLatticeGraph_adj]; decide
    · rw [SimpleGraph.triangularLatticeGraph_adj]; decide
    · rw [SimpleGraph.triangularLatticeGraph_adj]; decide
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine ⟨mem_hexRhombus_iff.mpr (by omega), ?_⟩
        rw [extendBoxConfig_of_mem (by omega) ω₁ (mem_hexRhombus_iff.mpr (by omega))]
        have hsymm : (boxGraphIsoRhombus (R := 4) (by omega)).symm
            ⟨(0, 0), Finset.mem_coe.mpr (mem_hexRhombus_iff.mpr (by omega))⟩ =
            boxVertex 4 (3, 0) := by
          apply (boxGraphIsoRhombus (by omega)).symm_apply_eq.mpr
          apply Subtype.ext; rw [boxGraphIsoRhombus_boxVertex_val]
          exact Prod.ext (by simp) (by simp)
        simp [hsymm, ω₁, boxCoord_boxVertex]
      · refine ⟨mem_hexRhombus_iff.mpr (by omega), ?_⟩
        rw [extendBoxConfig_of_mem (by omega) ω₁ (mem_hexRhombus_iff.mpr (by omega))]
        have hsymm : (boxGraphIsoRhombus (R := 4) (by omega)).symm
            ⟨(1, 0), Finset.mem_coe.mpr (mem_hexRhombus_iff.mpr (by omega))⟩ =
            boxVertex 4 (2, 0) := by
          apply (boxGraphIsoRhombus (by omega)).symm_apply_eq.mpr
          apply Subtype.ext; rw [boxGraphIsoRhombus_boxVertex_val]
          exact Prod.ext (by simp) (by simp)
        simp [hsymm, ω₁, boxCoord_boxVertex]
      · refine ⟨mem_hexRhombus_iff.mpr (by omega), ?_⟩
        rw [extendBoxConfig_of_mem (by omega) ω₁ (mem_hexRhombus_iff.mpr (by omega))]
        have hsymm : (boxGraphIsoRhombus (R := 4) (by omega)).symm
            ⟨(2, 0), Finset.mem_coe.mpr (mem_hexRhombus_iff.mpr (by omega))⟩ =
            boxVertex 4 (1, 0) := by
          apply (boxGraphIsoRhombus (by omega)).symm_apply_eq.mpr
          apply Subtype.ext; rw [boxGraphIsoRhombus_boxVertex_val]
          exact Prod.ext (by simp) (by simp)
        simp [hsymm, ω₁, boxCoord_boxVertex]
      · refine ⟨mem_hexRhombus_iff.mpr (by omega), ?_⟩
        rw [extendBoxConfig_of_mem (by omega) ω₁ (mem_hexRhombus_iff.mpr (by omega))]
        have hsymm : (boxGraphIsoRhombus (R := 4) (by omega)).symm
            ⟨(3, 0), Finset.mem_coe.mpr (mem_hexRhombus_iff.mpr (by omega))⟩ =
            boxVertex 4 (0, 0) := by
          apply (boxGraphIsoRhombus (by omega)).symm_apply_eq.mpr
          apply Subtype.ext; rw [boxGraphIsoRhombus_boxVertex_val]
          exact Prod.ext (by simp) (by simp)
        simp [hsymm, ω₁, boxCoord_boxVertex]
  · rw [mem_sliceSet_iff]; exact hwt0
  · rw [horizCrossingEvent_iff_walkEvent_extend (by omega)]
    rintro ⟨u, hu, v, hv, w, hw⟩
    have hu0 : u.1 = 0 := (mem_rhombusLeft_iff.mp hu).1
    obtain ⟨huD, hu_col⟩ := hw u w.start_mem_support
    have hu_bounds := mem_hexRhombus_iff.mp huD
    rw [extendBoxConfig_of_mem (by omega) ω₀ huD] at hu_col
    have hsymm : (boxGraphIsoRhombus (R := 4) (by omega)).symm ⟨u, Finset.mem_coe.mpr huD⟩ =
        boxVertex 4 (⟨3, by omega⟩, ⟨u.2.toNat, by omega⟩) := by
      apply (boxGraphIsoRhombus (by omega)).symm_apply_eq.mpr
      apply Subtype.ext
      rw [boxGraphIsoRhombus_boxVertex_val]
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    rw [hsymm] at hu_col
    simp [ω₀, boxCoord_boxVertex] at hu_col

end BoxCrossingMain

end Papers.arxiv_2210_16100
