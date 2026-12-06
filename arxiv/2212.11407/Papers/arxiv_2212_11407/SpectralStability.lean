module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v1), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11407.GeneralOrder
public import Papers.arxiv_2212_11407.FirstOrderModifiedEq

/-!
# Conditioning, $P = 1$ Bridge, and Benchmark Consistency for the Semi-Lagrangian Method

This module formalizes in Lean with standard Lean axioms the Sections 3.2, 3.3.3, and 4 nodal
conditioning, general-to-first-order equivalence, and joint sine-benchmark results from Gustaaf B.
Jacobs, Hareshram Natarajan, Pavel Popov, and David A. Kopriva, *Analysis of an Explicit,
High-Order Semi-Lagrangian Nodal Method* (`arXiv:2212.11407v1`).

## Main declarations

- **Chebyshev $P = 2$ nodes & Section 4 upwind parameter**: `chebyshevGaussCenteredNode_two`,
  `chebyshevGaussCenteredNode_two_minSpacing_lt`, `slFirstChebyshevUpwindWeight_one_tenth_mem_Ioo`.
- **$P = 1$ general-order bridge**: `slGeneralElemStep_one_eq`,
  `slGeneralElemStep_one_avg_eq_slFirstLFStencil`,
  `slGeneralCenterStep_one_eq_slFirstLFSampledStep`,
  `slGeneralCenterStep_one_upwind_eq_slFirstUpwindSampledStep`.
- **Normal-matrix sparsity, positive-definiteness & conditioning (Sec. 3.3.3)**:
  `slNormalMatrix_eq_zero_of_odd_add`, `slNormalMatrix_scale`, `posDef_slNormalMatrix_scaled`,
  `slNormalMatrix_not_diagDominant_witness`, `tendsto_slNormalMatrix_diag_ratio_atTop`.
- **Advected Vandermonde shift conditioning (Sec. 3.3.3)**:
  `vecMul_inv_slAdvectedVandermonde_apply`, `inv_slAdvectedVandermonde_zero_apply`,
  `tendsto_abs_slAdvectedVandermonde_cocompact`,
  `tendsto_abs_inv_slAdvectedVandermonde_zero_cocompact`, `inv_slAdvectedVandermonde_one_l1_norm`.
- **Joint intended-domain non-vacuity**: `slBenchmark_sineWave_joint_consistency_and_stability`.

## Source correspondence

- `lf_generalspacing_Norder.tex` (`arXiv:2212.11407v1`, Sec. 3.3.3,
  lines 700–703): normal matrix structure and advected Vandermonde conditioning.
- `numericaltests.tex` (`arXiv:2212.11407v1`, Sec. 4, lines 8–18):
  $P = 1$ Chebyshev upwind weight $\omega = 68.28$ at $\mathrm{cfl} = 1 / 10$ and sine benchmark.

## Formalization Notes

- `lf_generalspacing_Norder.tex` line 701 claims that $A$ has $\Delta x$ powers in denominators,
  may lose positive definiteness for small $\Delta x$, and appears diagonally dominant. In fact
  $A_{r,m} = \Delta x^{r+m} A_{\mathrm{unit},r,m}$ (`slNormalMatrix_scale`), $A$ is positive
  definite for every $\Delta x \neq 0$ (`posDef_slNormalMatrix_scaled`) while its condition
  number diverges via $A_{0,0}/A_{P,P} \to +\infty$ as $\Delta x \to 0^+$
  (`tendsto_slNormalMatrix_diag_ratio_atTop`), and diagonal dominance already fails at $P = 2$,
  $\alpha = 1 / 4$, $\Delta x = 1$ (`slNormalMatrix_not_diagDominant_witness`).
-/

public section

open scoped Matrix Polynomial
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section ChebyshevAndNumericalParams

/-- At $P = 2$, the centered Chebyshev–Gauss nodes equal
`![-Real.sqrt 3 / 4 * dx, 0, Real.sqrt 3 / 4 * dx]`. -/
theorem chebyshevGaussCenteredNode_two (dx : ℝ) :
    chebyshevGaussCenteredNode 2 dx = ![-Real.sqrt 3 / 4 * dx, 0, Real.sqrt 3 / 4 * dx] := by
  ext m
  fin_cases m
  · simp only [chebyshevGaussCenteredNode_def, chebyshevGaussRefNode_def]
    simp only [Fin.zero_eta, Fin.isValue, CharP.cast_eq_zero, zero_add,
      Nat.cast_ofNat, Matrix.cons_val_zero]
    rw [show ((1 / 2 : ℝ) / ((2 : ℝ) + 1) * Real.pi) = Real.pi / 6 by ring, Real.cos_pi_div_six]
    ring
  · simp only [chebyshevGaussCenteredNode_def, chebyshevGaussRefNode_def]
    simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, Nat.cast_ofNat,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (((1 : ℝ) + 1 / 2) / ((2 : ℝ) + 1) * Real.pi) = Real.pi / 2 by ring,
      Real.cos_pi_div_two]
    ring
  · have hrev : (2 : Fin 3) = (0 : Fin 3).rev := by decide
    have hrhs : (![-Real.sqrt 3 / 4 * dx, 0, Real.sqrt 3 / 4 * dx] : Fin 3 → ℝ) 2 =
        Real.sqrt 3 / 4 * dx := by rfl
    change chebyshevGaussCenteredNode 2 dx 2 =
      ![-Real.sqrt 3 / 4 * dx, 0, Real.sqrt 3 / 4 * dx] 2
    rw [hrhs, hrev, chebyshevGaussCenteredNode_rev, chebyshevGaussCenteredNode_def,
      chebyshevGaussRefNode_def]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Nat.cast_ofNat]
    rw [show ((1 / 2 : ℝ) / ((2 : ℝ) + 1) * Real.pi) = Real.pi / 6 by ring, Real.cos_pi_div_six]
    ring

/-- At $P = 2$ Chebyshev–Gauss nodes (`0 < dx`), the element-boundary spacing
`(1 / 2 - Real.sqrt 3 / 4) * dx` is strictly positive and strictly smaller than the interior
node spacing `(Real.sqrt 3 / 4) * dx`. -/
theorem chebyshevGaussCenteredNode_two_minSpacing_lt {dx : ℝ} (hdx : 0 < dx) :
    0 < (1 / 2 - Real.sqrt 3 / 4) * dx ∧
      (1 / 2 - Real.sqrt 3 / 4) * dx < (Real.sqrt 3 / 4) * dx := by
  have hlo : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨mul_pos (by linarith) hdx, mul_lt_mul_of_pos_right (by linarith) hdx⟩

/-- Section 4 (`numericaltests.tex` line 15) $P = 1$ Chebyshev upwind weight
$\omega = \Delta x / (a\,\Delta t)$ at $\mathrm{cfl} = 1 / 10$ (`a ≠ 0`, `dx ≠ 0`):
$\omega = 40 + 20\sqrt{2} \in (68.28, 68.29)$. -/
theorem slFirstChebyshevUpwindWeight_one_tenth_mem_Ioo {a dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) :
    let dt := slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) a
    dx / (a * dt) = 40 + 20 * Real.sqrt 2 ∧
      dx / (a * dt) ∈ Set.Ioo (68.28 : ℝ) 68.29 := by
  intro dt
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsub : 1 / 2 - 1 / (2 * Real.sqrt 2) ≠ 0 := by
    intro h
    have : Real.sqrt 2 = 1 := by field_simp [hs0] at h; linarith
    have := congrArg (· ^ 2) this
    rw [hsq2] at this; norm_num at this
  have hval : dx / (a * dt) = 40 + 20 * Real.sqrt 2 := by
    dsimp [dt]; rw [slCflTimeStep_apply]
    have heq : dx / (a * (1 / 10 * (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) / a)) =
        40 * Real.sqrt 2 / (2 * Real.sqrt 2 - 2) := by
      field_simp [ha, hdx, hs0]; ring
    rw [heq, div_eq_iff (by intro h; apply hsub; field_simp [hs0]; linarith)]
    ring_nf; rw [hsq2]; norm_num
  have hlo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41421)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41422)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hval, by rw [hval]; exact ⟨by linarith, by linarith⟩⟩

end ChebyshevAndNumericalParams

section FirstOrderGeneralOrderBridge

private lemma symmetric_nodes_two_inj {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    Function.Injective ![-alpha * dx, alpha * dx] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; simp at hij; exact mul_ne_zero (mul_ne_zero two_ne_zero halpha) hdx (by linarith)
  · exfalso; simp at hij; exact mul_ne_zero (mul_ne_zero two_ne_zero halpha) hdx (by linarith)
  · rfl

private lemma slElemExtendedValues_one_eq (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (qPrev qCurr qNext : Fin 2 → ℝ) :
    slElemExtendedValues omega a dt dx ![-alpha * dx, alpha * dx] qPrev qCurr qNext =
      slExtendedValues
        (slFirstLFLeftPlus omega alpha a dt dx (qPrev 0) (qPrev 1) (qCurr 0) (qCurr 1))
        ![slFirstStarNeg alpha a dt dx (qCurr 1) (qCurr 0),
          slFirstStarPos alpha a dt dx (qCurr 1) (qCurr 0)]
        (slFirstLFRightPlus omega alpha a dt dx (qCurr 0) (qCurr 1) (qNext 0) (qNext 1)) := by
  have hxi := symmetric_nodes_two_inj halpha hdx
  have hne : -alpha * dx ≠ alpha * dx := hxi.ne Fin.zero_ne_one
  have hface : ∀ (Q : Fin 2 → ℝ) (y : ℝ),
      dotProduct (slAdvectedCoeffs ![-alpha * dx, alpha * dx] Q (a * dt)) (slBasisVec 1 y) =
        slFirstProjectedPoly (-alpha * dx) (alpha * dx) (Q 0) (Q 1) a dt y := fun Q y ↦ by
    rw [dotProduct_slBasisVec, ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi,
      show Q = ![Q 0, Q 1] by ext i; fin_cases i <;> rfl, slAdvectedInterp_two_eval hne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [slElemExtendedValues_def, hface, hface, hface, hface,
    slFirstProjectedPoly_eval_rightFace halpha hdx, slFirstProjectedPoly_eval_leftFace halpha hdx,
    slFirstProjectedPoly_eval_rightFace halpha hdx, slFirstProjectedPoly_eval_leftFace halpha hdx,
    slFirstLFLeftPlus_eq_weightedLFInterfaceValue halpha hdx,
    slFirstLFRightPlus_eq_weightedLFInterfaceValue halpha hdx,
    slVandermonde_mul_inv_slAdvectedVandermonde_mulVec hxi]
  congr 1; ext m
  rw [slProjectedNodalValues_apply,
    show qCurr = ![qCurr 0, qCurr 1] by ext i; fin_cases i <;> rfl,
    slAdvectedInterp_two_eval hne]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases m
  · exact slFirstProjectedPoly_eval_neg halpha hdx a dt (qCurr 1) (qCurr 0)
  · exact slFirstProjectedPoly_eval_pos halpha hdx a dt (qCurr 1) (qCurr 0)

/-- Node-wise bridge equating `slGeneralElemStep (P := 1)` on symmetric nodes
`![-alpha * dx, alpha * dx]` (`alpha ≠ 0`, `dx ≠ 0`) to the closed-form $P = 1$ least-squares
line `slFirstOptC1 + slFirstOptC2 * x`. -/
theorem slGeneralElemStep_one_eq (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0) (a dt : ℝ)
    {dx : ℝ} (hdx : dx ≠ 0) (qPrev qCurr qNext : Fin 2 → ℝ) (m : Fin 2) :
    let qL := slFirstLFLeftPlus omega alpha a dt dx (qPrev 0) (qPrev 1) (qCurr 0) (qCurr 1)
    let q0 := slFirstStarNeg alpha a dt dx (qCurr 1) (qCurr 0)
    let q1 := slFirstStarPos alpha a dt dx (qCurr 1) (qCurr 0)
    let qR := slFirstLFRightPlus omega alpha a dt dx (qCurr 0) (qCurr 1) (qNext 0) (qNext 1)
    slGeneralElemStep (P := 1) omega a dt dx ![-alpha * dx, alpha * dx] qPrev qCurr qNext m =
      slFirstOptC1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) qL q0 q1 qR +
        slFirstOptC2 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) qL q0 q1 qR *
          (![-alpha * dx, alpha * dx] m) := by
  have hne : -alpha * dx ≠ alpha * dx := (symmetric_nodes_two_inj halpha hdx).ne Fin.zero_ne_one
  rw [slGeneralElemStep_eq_eval_slLeastSquaresPoly,
    slElemExtendedValues_one_eq omega halpha a dt hdx, eval_slLeastSquaresPoly,
    slMonomialEval_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
  rw [slFirst_slLeastSquaresCoeffs_zero (-dx / 2) hne,
    slFirst_slLeastSquaresCoeffs_one (-dx / 2) hne]

/-- Exact equivalence between the two-node average of `slGeneralElemStep (P := 1)` and
`slFirstLFStencil` (`alpha ≠ 0`, `dx ≠ 0`). -/
theorem slGeneralElemStep_one_avg_eq_slFirstLFStencil (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (qPrev qCurr qNext : Fin 2 → ℝ) :
    (slGeneralElemStep (P := 1) omega a dt dx ![-alpha * dx, alpha * dx] qPrev qCurr qNext 0 +
      slGeneralElemStep (P := 1) omega a dt dx ![-alpha * dx, alpha * dx] qPrev qCurr qNext 1) /
        2 =
      slFirstLFStencil omega alpha a dt dx (qCurr 1) (qCurr 0) (qPrev 1) (qPrev 0) (qNext 0)
        (qNext 1) := by
  rw [slGeneralElemStep_one_eq omega halpha a dt hdx _ _ _ 0,
    slGeneralElemStep_one_eq omega halpha a dt hdx _ _ _ 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (slFirstOptC1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) _ _ _ _ +
      slFirstOptC2 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) _ _ _ _ * (-alpha * dx) +
      (slFirstOptC1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) _ _ _ _ +
        slFirstOptC2 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) _ _ _ _ * (alpha * dx))) / 2 =
      slFirstOptC1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) _ _ _ _ by ring,
    slFirstOptC1_symmetric hdx, slFirstE2_apply, ← slFirstCenterUpdate_apply]
  exact slFirstCenterUpdate_lf_eq_stencil halpha hdx omega a dt _ _ _ _ _ _

/-- Exact center-step bridge: `slGeneralCenterStep (P := 1)` on `![-alpha * dx, alpha * dx]`
equals `slFirstLFSampledStep` (`alpha ≠ 0`, `dx ≠ 0`). -/
theorem slGeneralCenterStep_one_eq_slFirstLFSampledStep (omega : ℝ) {alpha : ℝ}
    (halpha : alpha ≠ 0) (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (w : ℝ → ℝ) (xCenter : ℝ) :
    slGeneralCenterStep (P := 1) omega a dt dx ![-alpha * dx, alpha * dx] w xCenter =
      slFirstLFSampledStep omega alpha a dt dx w xCenter := by
  have hne : -alpha * dx ≠ alpha * dx := (symmetric_nodes_two_inj halpha hdx).ne Fin.zero_ne_one
  rw [slGeneralCenterStep_def, slElemExtendedValues_one_eq omega halpha a dt hdx,
    slFirst_slLeastSquaresCoeffs_zero (-dx / 2) hne, slFirstOptC1_symmetric hdx, slFirstE2_apply,
    ← slFirstCenterUpdate_apply, slFirstCenterUpdate_lf_eq_stencil halpha hdx,
    slFirstLFSampledStep_apply]
  congr 1 <;> simp only [Matrix.cons_val_one, Matrix.cons_val_zero] <;> congr 1 <;> ring

/-- Exact upwind $P = 1$ bridge: at $\omega = \Delta x / (a\,\Delta t)$ (`a ≠ 0`, `dt ≠ 0`,
`dx ≠ 0`, `alpha ≠ 0`), `slGeneralCenterStep (P := 1)` reduces to `slFirstUpwindSampledStep`. -/
theorem slGeneralCenterStep_one_upwind_eq_slFirstUpwindSampledStep {alpha a dt dx : ℝ}
    (halpha : alpha ≠ 0) (ha : a ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (w : ℝ → ℝ)
    (xCenter : ℝ) :
    slGeneralCenterStep (P := 1) (dx / (a * dt)) a dt dx ![-alpha * dx, alpha * dx] w xCenter =
      slFirstUpwindSampledStep alpha a dt dx w xCenter := by
  rw [slGeneralCenterStep_one_eq_slFirstLFSampledStep (dx / (a * dt)) halpha a dt hdx,
    slFirstLFSampledStep_upwindWeight ha hdt hdx]

end FirstOrderGeneralOrderBridge

section NormalMatrixConditioning

/-- **Normal-Matrix Symmetry Sparsity**: for any polynomial degree `P : ℕ` and any symmetric nodal
distribution (`xi m.rev = -xi m`), `slNormalMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)) r m = 0`
whenever `(r : ℕ) + (m : ℕ)` is odd. -/
theorem slNormalMatrix_eq_zero_of_odd_add {P : ℕ} (dx : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : ∀ m : Fin (P + 1), xi m.rev = -xi m) {r m : Fin (P + 1)}
    (hodd : Odd ((r : ℕ) + (m : ℕ))) :
    slNormalMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)) r m = 0 := by
  rw [slNormalMatrix_apply, sum_fin_slExtended]
  simp only [slExtendedNodes_left, slExtendedNodes_interior, slExtendedNodes_right]
  have hfaces : (-dx / 2) ^ ((r : ℕ) + (m : ℕ)) + (dx / 2) ^ ((r : ℕ) + (m : ℕ)) = 0 := by
    rw [show -dx / 2 = -(dx / 2) by ring, hodd.neg_pow]; ring
  have hsum_neg : (∑ j : Fin (P + 1), xi j ^ ((r : ℕ) + (m : ℕ))) =
      -(∑ j : Fin (P + 1), xi j ^ ((r : ℕ) + (m : ℕ))) := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, hxi, hodd.neg_pow, Finset.sum_neg_distrib]
  have hint : (∑ j : Fin (P + 1), xi j ^ ((r : ℕ) + (m : ℕ))) = 0 := by linarith
  rw [hint, add_zero, hfaces]

/-- Symmetry sparsity specialized to equidistant centered nodes `slEquidistantCenteredNode P dx`. -/
theorem slNormalMatrix_equidistant_eq_zero_of_odd_add (P : ℕ) (dx : ℝ) {r m : Fin (P + 1)}
    (hodd : Odd ((r : ℕ) + (m : ℕ))) :
    slNormalMatrix (slExtendedNodes (-dx / 2) (slEquidistantCenteredNode P dx) (dx / 2)) r m =
      0 :=
  slNormalMatrix_eq_zero_of_odd_add dx (slEquidistantCenteredNode_rev P dx) hodd

/-- Symmetry sparsity specialized to Chebyshev–Gauss nodes `chebyshevGaussCenteredNode P dx`. -/
theorem slNormalMatrix_chebyshev_eq_zero_of_odd_add (P : ℕ) (dx : ℝ) {r m : Fin (P + 1)}
    (hodd : Odd ((r : ℕ) + (m : ℕ))) :
    slNormalMatrix (slExtendedNodes (-dx / 2) (chebyshevGaussCenteredNode P dx) (dx / 2)) r m =
      0 :=
  slNormalMatrix_eq_zero_of_odd_add dx (chebyshevGaussCenteredNode_rev P dx) hodd

/-- **Exact Normal-Matrix $\Delta x$-Scaling**: scaling by element width $\Delta x$ puts
$\Delta x^{r+m}$ in the **numerator** (refuting the claim in Section 3.3.3 line 701 that
$\Delta x$ enters in the denominator). -/
theorem slNormalMatrix_scale {P : ℕ} (xiUnit : Fin (P + 1) → ℝ) (dx : ℝ) (r m : Fin (P + 1)) :
    slNormalMatrix (slExtendedNodes (-dx / 2) (fun j ↦ xiUnit j * dx) (dx / 2)) r m =
      dx ^ ((r : ℕ) + (m : ℕ)) * slNormalMatrix (slExtendedNodes (-1 / 2) xiUnit (1 / 2)) r m := by
  simp only [slNormalMatrix_apply, slExtendedNodes_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- **Unconditional Positive Definiteness of `slNormalMatrix`** for every `dx ≠ 0` and every
injective unit-scale node distribution `xiUnit` (refuting line 701's claim that small `dx` may
destroy positive definiteness). -/
theorem posDef_slNormalMatrix_scaled {P : ℕ} {xiUnit : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xiUnit) {dx : ℝ} (hdx : dx ≠ 0) :
    Matrix.PosDef (slNormalMatrix (slExtendedNodes (-dx / 2) (fun j ↦ xiUnit j * dx) (dx / 2))) :=
  posDef_slNormalMatrix (-dx / 2) (fun _ _ h ↦ hxi (mul_right_cancel₀ hdx h)) (dx / 2)

/-- Positive definiteness of `slNormalMatrix` on Chebyshev–Gauss nodes for every `dx ≠ 0`. -/
theorem posDef_slNormalMatrix_chebyshev (P : ℕ) {dx : ℝ} (hdx : dx ≠ 0) :
    Matrix.PosDef
      (slNormalMatrix (slExtendedNodes (-dx / 2) (chebyshevGaussCenteredNode P dx) (dx / 2))) :=
  posDef_slNormalMatrix (-dx / 2) (injective_chebyshevGaussCenteredNode P hdx) (dx / 2)

/-- **Counterexample to Diagonal Dominance**: at $P = 2$, $\alpha = 1 / 4$, $\Delta x = 1$, row `2`
of `slNormalMatrix` has diagonal entry `17 / 128 < 5 / 8 = |A_{2, 0}|`. -/
theorem slNormalMatrix_not_diagDominant_witness :
    let xb := slExtendedNodes (-1 / 2) (slEquidistantCenteredNode 2 1) (1 / 2)
    slNormalMatrix xb 2 2 = 17 / 128 ∧ |slNormalMatrix xb 2 0| = 5 / 8 ∧
      slNormalMatrix xb 2 2 < |slNormalMatrix xb 2 0| := by
  have hxi : slEquidistantCenteredNode 2 1 = ![-1 / 4, 0, 1 / 4] := by
    ext m; fin_cases m <;> simp [slEquidistantCenteredNode_def, slEquidistantLocalNode_def] <;>
      norm_num
  have h22 : slNormalMatrix (slExtendedNodes (-1 / 2) (slEquidistantCenteredNode 2 1) (1 / 2)) 2 2 =
      17 / 128 := by
    rw [slNormalMatrix_apply, sum_fin_slExtended, hxi, Fin.sum_univ_three]
    simp only [slExtendedNodes_left, slExtendedNodes_interior, slExtendedNodes_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have h20 : slNormalMatrix (slExtendedNodes (-1 / 2) (slEquidistantCenteredNode 2 1) (1 / 2)) 2 0 =
      5 / 8 := by
    rw [slNormalMatrix_apply, sum_fin_slExtended, hxi, Fin.sum_univ_three]
    simp only [slExtendedNodes_left, slExtendedNodes_interior, slExtendedNodes_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  exact ⟨h22, by rw [h20]; norm_num, by rw [h22, h20]; norm_num⟩

/-- **Rayleigh-Quotient Conditioning Divergence as $\Delta x \to 0^+$** (`1 ≤ P`, injective
`xiUnit`): $A_{0,0} = P + 3$, $A_{P,P}(\Delta x) = \Delta x^{2 P} A_{P,P}(1)$ with
$A_{P,P}(1) > 0$, and $A_{0,0}(\Delta x) / A_{P,P}(\Delta x) \to +\infty$ as $\Delta x \to 0^+$.
-/
theorem tendsto_slNormalMatrix_diag_ratio_atTop {P : ℕ} (hP : 1 ≤ P) {xiUnit : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xiUnit) :
    let idxP : Fin (P + 1) := ⟨P, Nat.lt_succ_self P⟩
    let Aunit := slNormalMatrix (slExtendedNodes (-1 / 2) xiUnit (1 / 2))
    let Adx := fun dx : ℝ ↦
      slNormalMatrix (slExtendedNodes (-dx / 2) (fun j ↦ xiUnit j * dx) (dx / 2))
    (∀ dx : ℝ, Adx dx 0 0 = (P : ℝ) + 3 ∧ Adx dx idxP idxP = dx ^ (2 * P) * Aunit idxP idxP) ∧
      0 < Aunit idxP idxP ∧
      Filter.Tendsto (fun dx : ℝ ↦ Adx dx 0 0 / Adx dx idxP idxP)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  intro idxP Aunit Adx
  have hentries : ∀ dx : ℝ,
      Adx dx 0 0 = (P : ℝ) + 3 ∧ Adx dx idxP idxP = dx ^ (2 * P) * Aunit idxP idxP := fun dx ↦ by
    refine ⟨slNormalMatrix_zero_zero _, ?_⟩
    simpa only [idxP, Fin.val_mk, two_mul] using slNormalMatrix_scale xiUnit dx idxP idxP
  have hpos : 0 < Aunit idxP idxP := by
    have hpd := posDef_slNormalMatrix (-1 / 2) hxi (1 / 2)
    have hdot := hpd.dotProduct_mulVec_pos (x := Pi.single idxP 1) (by
      intro h0; have := congrFun h0 idxP; simp at this)
    have hval : (Pi.single idxP (1 : ℝ) ⬝ᵥ Aunit *ᵥ Pi.single idxP 1) = Aunit idxP idxP := by
      simp [Aunit, dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [← hval]
  have hc : 0 < ((P : ℝ) + 3) / Aunit idxP idxP := div_pos (by positivity) hpos
  refine ⟨hentries, hpos, ?_⟩
  have hcongr : ∀ dx ∈ Set.Ioi (0 : ℝ),
      Adx dx 0 0 / Adx dx idxP idxP = (((P : ℝ) + 3) / Aunit idxP idxP) / dx ^ (2 * P) :=
    fun dx _ ↦ by
      rw [(hentries dx).1, (hentries dx).2]
      field_simp [hpos.ne']
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall hcongr), Filter.tendsto_atTop]
  intro B
  let C : ℝ := ((P : ℝ) + 3) / Aunit idxP idxP
  let M : ℝ := max (B + 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min 1 ((C / M) ^ ((1 : ℝ) / (2 * P)))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hc hM) _)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun dx ⟨hball, hdx⟩ ↦ ?_⟩
  rw [Set.mem_Ioi] at hdx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hdx] at hball
  have hdx_rpow : dx < (C / M) ^ ((1 : ℝ) / (2 * P)) :=
    lt_of_lt_of_le hball (min_le_right _ _)
  have h2P_pos : (0 : ℝ) < 2 * (P : ℝ) := by positivity
  have hpow_lt : dx ^ (2 * P) < C / M := by
    have hr := Real.rpow_lt_rpow hdx.le hdx_rpow h2P_pos
    rw [← Real.rpow_mul (div_pos hc hM).le, one_div_mul_cancel h2P_pos.ne', Real.rpow_one] at hr
    simpa only [show (dx : ℝ) ^ (2 * (P : ℝ)) = dx ^ (2 * P) by norm_cast] using hr
  have hdiv : M < C / dx ^ (2 * P) :=
    (lt_div_iff₀ (pow_pos hdx _)).mpr (by linarith [(lt_div_iff₀ hM).mp hpow_lt])
  exact le_trans (le_trans (by linarith : B ≤ B + 1) (le_max_left _ _)) hdiv.le

end NormalMatrixConditioning

section AdvectedVandermondeConditioning

/-- Exact row-Lagrange evaluation identity for ANY degree `P : ℕ` and injective `xi`:
`(slBasisVec P x ᵥ* (slAdvectedVandermonde xi shift)⁻¹) m =
(Lagrange.basis Finset.univ xi m).eval (x - shift)`. -/
theorem vecMul_inv_slAdvectedVandermonde_apply {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (x shift : ℝ) (m : Fin (P + 1)) :
    (slBasisVec P x ᵥ* (slAdvectedVandermonde xi shift)⁻¹) m =
      (Lagrange.basis Finset.univ xi m).eval (x - shift) := by
  let Q : Fin (P + 1) → ℝ := Pi.single m 1
  have hdot : dotProduct (slBasisVec P x ᵥ* (slAdvectedVandermonde xi shift)⁻¹) Q =
      (slBasisVec P x ᵥ* (slAdvectedVandermonde xi shift)⁻¹) m := by
    simp [Q, dotProduct_single]
  have hrhs : (slLagrangeInterp xi Q).eval (x - shift) =
      (Lagrange.basis Finset.univ xi m).eval (x - shift) := by
    rw [slLagrangeInterp_eq_sum_basis, Polynomial.eval_finsetSum, Finset.sum_eq_single m]
    · simp [Q]
    · intro j _ hjm; simp [Q, hjm]
    · exact fun hm ↦ absurd (Finset.mem_univ m) hm
  rw [← hdot, ← Matrix.dotProduct_mulVec, ← slAdvectedCoeffs_def, dotProduct_comm,
    dotProduct_slBasisVec, ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi,
    slAdvectedInterp_eval hxi, hrhs]

/-- Exact top-row inverse formula for the advected Vandermonde matrix:
`(slAdvectedVandermonde xi s)⁻¹ 0 m = (Lagrange.basis Finset.univ xi m).eval (-s)`. -/
theorem inv_slAdvectedVandermonde_zero_apply {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (s : ℝ) (m : Fin (P + 1)) :
    (slAdvectedVandermonde xi s)⁻¹ 0 m = (Lagrange.basis Finset.univ xi m).eval (-s) := by
  have hbasis0 : slBasisVec P 0 = Pi.single 0 (1 : ℝ) := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [slBasisVec_apply]
    · simp [slBasisVec_apply, Fin.val_ne_zero_iff.mpr hj, hj]
  have hrow : (slBasisVec P 0 ᵥ* (slAdvectedVandermonde xi s)⁻¹) m =
      (slAdvectedVandermonde xi s)⁻¹ 0 m := by
    rw [hbasis0, Matrix.single_vecMul]; simp
  rw [← hrow, vecMul_inv_slAdvectedVandermonde_apply hxi, zero_sub]

/-- **Forward Entry Divergence along Shift**: for `1 ≤ P`, every entry in column `P` of
`slAdvectedVandermonde xi s` diverges to `+∞` in absolute value as `|s| → ∞`. -/
theorem tendsto_abs_slAdvectedVandermonde_cocompact {P : ℕ} (hP : 1 ≤ P) (xi : Fin (P + 1) → ℝ)
    (m : Fin (P + 1)) :
    Filter.Tendsto (fun s : ℝ ↦ |slAdvectedVandermonde xi s m ⟨P, Nat.lt_succ_self P⟩|)
      (Filter.cocompact ℝ) Filter.atTop := by
  have hcongr : (fun s : ℝ ↦ |slAdvectedVandermonde xi s m ⟨P, Nat.lt_succ_self P⟩|) =
      fun s : ℝ ↦ |xi m + s| ^ P := by
    ext s; simp only [slAdvectedVandermonde_apply, abs_pow]
  rw [hcongr, Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1 + |xi m| + 1
  refine Filter.mem_cocompact.mpr ⟨Set.Icc (-M) M, isCompact_Icc, fun s hs ↦ ?_⟩
  have hs_abs : M < |s| := by
    by_contra hle; push Not at hle
    exact hs (abs_le.mp hle)
  have htri : max B 1 ≤ |xi m + s| := by
    have := abs_sub_abs_le_abs_sub s (-xi m)
    rw [sub_neg_eq_add, abs_neg, add_comm s (xi m)] at this
    dsimp [M] at hs_abs; linarith
  have h1 : 1 ≤ |xi m + s| := le_trans (le_max_right _ _) htri
  have hpow1 : |xi m + s| ^ 1 ≤ |xi m + s| ^ P := pow_le_pow_right₀ h1 hP
  exact le_trans (le_max_left _ _) (le_trans htri (by simpa using hpow1))

private lemma abs_eval_lagrange_basis {P : ℕ} (xi : Fin (P + 1) → ℝ) (m : Fin (P + 1)) (z : ℝ) :
    |(Lagrange.basis Finset.univ xi m).eval z| =
      ∏ j ∈ Finset.univ.erase m, |(z - xi j) / (xi m - xi j)| := by
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_inv_mul]

/-- **Inverse Entry Divergence along Shift**: while `det (slAdvectedVandermonde xi s)` is shift-
invariant (`det_slAdvectedVandermonde`), for `1 ≤ P` every top-row entry
`|(slAdvectedVandermonde xi s)⁻¹ 0 m|` diverges to `+∞` as `|s| → ∞`. -/
theorem tendsto_abs_inv_slAdvectedVandermonde_zero_cocompact {P : ℕ} (hP : 1 ≤ P)
    {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi) (m : Fin (P + 1)) :
    Filter.Tendsto (fun s : ℝ ↦ |(slAdvectedVandermonde xi s)⁻¹ 0 m|)
      (Filter.cocompact ℝ) Filter.atTop := by
  have hcongr : ∀ s : ℝ, |(slAdvectedVandermonde xi s)⁻¹ 0 m| =
      ∏ j ∈ Finset.univ.erase m, |(-s - xi j) / (xi m - xi j)| := fun s ↦ by
    rw [inv_slAdvectedVandermonde_zero_apply hxi, abs_eval_lagrange_basis]
  simp_rw [hcongr]
  let j₀ : Fin (P + 1) := if m.1 = 0 then ⟨1, by omega⟩ else 0
  have hj₀_ne : j₀ ≠ m := by
    intro h
    by_cases hm0 : m.1 = 0
    · have hval := congrArg Fin.val h; simp [j₀, hm0] at hval
    · have hval := congrArg Fin.val h; simp [j₀, hm0] at hval; exact hm0 hval.symm
  have hj₀ : j₀ ∈ (Finset.univ.erase m : Finset (Fin (P + 1))) :=
    Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ _⟩
  let M : Fin (P + 1) → ℝ := fun j ↦ |xi m - xi j|
  have hM_pos : ∀ j ∈ Finset.univ.erase m, 0 < M j := fun j hj ↦
    abs_pos.mpr (sub_ne_zero.mpr (hxi.ne (Finset.ne_of_mem_erase hj).symm))
  let Cmax : ℝ := Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun j ↦ |xi j|)
  let Dmax : ℝ := Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ M
  rw [Filter.tendsto_atTop]
  intro B
  let T : ℝ := max (max B 1 * Dmax) Dmax + Cmax + 1
  refine Filter.mem_cocompact.mpr ⟨Set.Icc (-T) T, isCompact_Icc, fun s hs ↦ ?_⟩
  have hs_abs : T < |s| := by
    by_contra hle; push Not at hle
    exact hs (abs_le.mp hle)
  have hfac : ∀ j ∈ Finset.univ.erase m, max B 1 ≤ |(-s - xi j) / (xi m - xi j)| := fun j hj ↦ by
    have hjM : M j ≤ Dmax := Finset.le_sup' M (Finset.mem_univ j)
    have hjC : |xi j| ≤ Cmax := Finset.le_sup' (fun k ↦ |xi k|) (Finset.mem_univ j)
    have hnum : max B 1 * M j ≤ |-s - xi j| := by
      have htri := abs_sub_abs_le_abs_sub (-s) (xi j)
      rw [abs_neg] at htri
      have hmul : max B 1 * M j ≤ max B 1 * Dmax :=
        mul_le_mul_of_nonneg_left hjM (le_trans zero_le_one (le_max_right _ _))
      dsimp [T] at hs_abs
      linarith [le_max_left (max B 1 * Dmax) Dmax]
    rw [abs_div]
    exact (le_div_iff₀ (hM_pos j hj)).mpr hnum
  have h1 : ∀ j ∈ Finset.univ.erase m, 1 ≤ |(-s - xi j) / (xi m - xi j)| := fun j hj ↦
    le_trans (le_max_right _ _) (hfac j hj)
  have hprod_one : ∀ S : Finset (Fin (P + 1)),
      (∀ j ∈ S, 1 ≤ |(-s - xi j) / (xi m - xi j)|) →
        1 ≤ ∏ j ∈ S, |(-s - xi j) / (xi m - xi j)| := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hS a (Finset.mem_insert_self a S))
        (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
  have hprod_ge : |(-s - xi j₀) / (xi m - xi j₀)| ≤
      ∏ j ∈ Finset.univ.erase m, |(-s - xi j) / (xi m - xi j)| := by
    rw [← Finset.mul_prod_erase _ _ hj₀]
    exact le_mul_of_one_le_right (by positivity)
      (hprod_one _ fun j hj ↦ h1 j (Finset.erase_subset _ _ hj))
  exact le_trans (le_max_left _ _) (le_trans (hfac j₀ hj₀) hprod_ge)

private lemma abs_add_abs_eq_max_sub (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (sub_nonneg.mpr (le_trans hb ha)),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr (le_trans ha hb)),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

/-- Exact closed-form top-row $\ell^1$ norm of `(slAdvectedVandermonde ![-alpha, alpha] s)⁻¹`:
`|inv 0 0| + |inv 0 1| = max 1 (|s| / |alpha|)` for every `alpha ≠ 0`, `s : ℝ`. -/
theorem inv_slAdvectedVandermonde_one_l1_norm {alpha : ℝ} (halpha : alpha ≠ 0) (s : ℝ) :
    |(slAdvectedVandermonde ![-alpha, alpha] s)⁻¹ 0 0| +
      |(slAdvectedVandermonde ![-alpha, alpha] s)⁻¹ 0 1| = max 1 (|s| / |alpha|) := by
  have hxi : Function.Injective ![-alpha, alpha] := by
    simpa using symmetric_nodes_two_inj halpha one_ne_zero
  rw [inv_slAdvectedVandermonde_zero_apply hxi, inv_slAdvectedVandermonde_zero_apply hxi]
  have hl0 : (Lagrange.basis Finset.univ ![-alpha, alpha] 0).eval (-s) =
      1 / 2 + s / (2 * alpha) := by
    rw [Lagrange.basis, Polynomial.eval_prod]
    have hset : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [hset, Finset.prod_singleton]
    simp [Lagrange.basisDivisor]; field_simp [halpha]; ring
  have hl1 : (Lagrange.basis Finset.univ ![-alpha, alpha] 1).eval (-s) =
      1 / 2 - s / (2 * alpha) := by
    rw [Lagrange.basis, Polynomial.eval_prod]
    have hset : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [hset, Finset.prod_singleton]
    simp [Lagrange.basisDivisor]; field_simp [halpha]; ring
  rw [hl0, hl1, abs_add_abs_eq_max_sub,
    show (1 / 2 + s / (2 * alpha)) + (1 / 2 - s / (2 * alpha)) = 1 by ring,
    show (1 / 2 + s / (2 * alpha)) - (1 / 2 - s / (2 * alpha)) = s / alpha by ring,
    abs_one, abs_div]

end AdvectedVandermondeConditioning

section JointIntendedDomainNonVacuity

/-- **Joint Non-Vacuity Witness on the Section 4 Sine-Wave Benchmark**: on the periodic traveling
wave `q(x, t) = Real.sin (2 * Real.pi * (x - t))` (`a = 1`, `dx = 1 / 10`, `cfl = 1 / 2`,
`dt = 1 / 80`, `omega = 1`, `alpha = 1 / 4`), the PDE conservation law, exact $P = 1$ equivalence,
Modified Equation bound, and all-mode Von Neumann stability hold simultaneously. -/
theorem slBenchmark_sineWave_joint_consistency_and_stability :
    let u₀ : ℝ → ℝ := fun z ↦ Real.sin (2 * Real.pi * z)
    let q : ℝ → ℝ → ℝ := fun x t ↦ u₀ (x - t)
    let dx : ℝ := 1 / 10
    let cfl : ℝ := 1 / 2
    let dt : ℝ := slCflTimeStep cfl (dx * (1 / 2 - 1 / 4)) 1
    IsConservationLawOn (constAdvectionFlux 1) Set.univ q ∧
      (∀ t xCenter : ℝ,
        slGeneralCenterStep (P := 1) 1 1 dt dx ![-1 / 4 * dx, 1 / 4 * dx] (fun x ↦ q x t)
            xCenter =
          slFirstLFSampledStep 1 (1 / 4) 1 dt dx (fun x ↦ q x t) xCenter) ∧
      (∀ t xCenter : ℝ,
        |slFirstLFTruncError 1 (1 / 4) 1 dt dx q t xCenter -
            (slFirstLFDiffCoeff 1 (1 / 4) 1 dt dx * iteratedDeriv 2 u₀ (xCenter - 1 * t) +
              slFirstLFDispCoeff 1 (1 / 4) 1 dt dx * iteratedDeriv 3 u₀ (xCenter - 1 * t))| ≤
          (2 * Real.pi) ^ 4 * (((8 * (1 / 4) + 1) * (1 + 1 / 4 : ℝ) ^ 4 / (8 * (1 / 4))) *
              (dx ^ 4 / dt) +
            ((4 + |(1 : ℝ)| * (1 + 1 / 4 : ℝ)) * (1 + 1 / 4 : ℝ) ^ 4 / (4 * (1 / 4))) *
              (|(1 : ℝ)| * dx ^ 3) +
            (|(1 : ℝ)| * (1 + 1 / 4 : ℝ) ^ 4 / (4 * (1 / 4))) * (1 ^ 2 * dt * dx ^ 2) +
            |(1 : ℝ)| ^ 4 * dt ^ 3) / 24) ∧
      (∀ phi : ℝ, ‖slFirstStdLFAmplification cfl phi‖ ≤ 1) := by
  intro u₀ q dx cfl dt
  have hpde := isConservationLawOn_benchmark_sineWave.1
  have hu₀ : ContDiff ℝ 4 u₀ :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hdt : 0 < dt := by dsimp [dt]; rw [slCflTimeStep_apply]; positivity
  have hdx : 0 < dx := by norm_num
  have hderiv4 : ∀ z : ℝ, |iteratedDeriv 4 u₀ z| ≤ (2 * Real.pi) ^ 4 := fun z ↦ by
    have hs1 : deriv u₀ = fun y ↦ (2 * Real.pi) * Real.cos (2 * Real.pi * y) := by
      ext y; have hd := (Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * Real.pi))
      exact hd.deriv.trans (by ring)
    have hs2 : iteratedDeriv 2 u₀ = fun y ↦ -(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * y) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hs1]
      ext y; have hd := ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)
      exact hd.deriv.trans (by ring)
    have hs3 : iteratedDeriv 3 u₀ = fun y ↦ -(2 * Real.pi) ^ 3 * Real.cos (2 * Real.pi * y) := by
      rw [iteratedDeriv_succ, hs2]
      ext y; have hd := ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * Real.pi))).const_mul (-(2 * Real.pi) ^ 2)
      exact hd.deriv.trans (by ring)
    have hs4 : iteratedDeriv 4 u₀ = fun y ↦ (2 * Real.pi) ^ 4 * Real.sin (2 * Real.pi * y) := by
      rw [iteratedDeriv_succ, hs3]
      ext y; have hd := ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * Real.pi))).const_mul (-(2 * Real.pi) ^ 3)
      exact hd.deriv.trans (by ring)
    rw [hs4, abs_mul, abs_of_pos (pow_pos (by positivity) 4)]
    exact mul_le_of_le_one_right (pow_nonneg (by positivity) 4) (Real.abs_sin_le_one _)
  have hxi : (![-1 / 4 * dx, 1 / 4 * dx] : Fin 2 → ℝ) = ![-(1 / 4 : ℝ) * dx, 1 / 4 * dx] := by
    ext i; fin_cases i <;> simp; ring
  refine ⟨hpde, fun t xCenter ↦ ?_, fun t xCenter ↦ ?_, ?_⟩
  · rw [hxi]
    exact slGeneralCenterStep_one_eq_slFirstLFSampledStep 1 (by norm_num : (1 / 4 : ℝ) ≠ 0)
      1 dt hdx.ne' (fun x ↦ q x t) xCenter
  · simpa [q, u₀, one_mul] using
      abs_slFirstLFTruncError_sub_modifiedEq_le hu₀ 1 (alpha := 1 / 4) (by norm_num)
        (by norm_num) 1 hdt hdx t xCenter (M := (2 * Real.pi) ^ 4) (fun ξ _ ↦ hderiv4 ξ)
  · exact (slFirstStdLF_vonNeumann_allModes_iff cfl).mpr (by dsimp [cfl]; norm_num)

end JointIntendedDomainNonVacuity

end Papers.arxiv_2212_11407
end
