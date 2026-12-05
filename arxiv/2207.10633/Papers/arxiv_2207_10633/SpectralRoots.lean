module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.KatoPerturbation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigorous Eigenvalue Localization, Modulus, and Phase Bounds for $T(\epsilon)$

Formalizes the rigorous non-asymptotic eigenvalue analysis for $T(\epsilon)$ across all
$0 < \epsilon^2 \le 1/2$ (covering all $N \ge 4$, where $\epsilon = \sqrt{2/N}$):

- `eigZero ε`: the real eigenvalue near $-1 + \epsilon^2/2$ extracted via the intermediate value
  theorem on $[-1 + \epsilon^2/2 - \epsilon^6/4,\; -1 + \epsilon^2/2]$.
- `eigSum ε`, `eigProd ε`, `eigDisc ε`: exact coefficients of the complementary quadratic factor
  $x^2 - s(\epsilon)x + q(\epsilon)$ and its discriminant $q(\epsilon) - s(\epsilon)^2/4 > 0$.
- `eigPlus ε`, `eigMinus ε`: complex conjugate eigenvalues with exact modulus
  $\|\lambda_{1,\pm}(\epsilon)\| = \sqrt{q(\epsilon)} = 1 - \frac{3}{4}\epsilon^2 + O(\epsilon^4)$
  and phase $\arg(\lambda_{1,+}(\epsilon)) = \epsilon + O(\epsilon^3)$ (repairing the
  $\exp(-\frac{5}{4}\epsilon^2)$ vs $\exp(-\frac{3}{4}\epsilon^2)$ modulus discrepancy in
  `main01.tex:359,386,393,439,455`).
- `TMatC_factor`: exact linear factorization $(T(\epsilon) - \lambda_{-1} I)(T(\epsilon) -
  \lambda_{1,+} I)(T(\epsilon) - \lambda_{1,-} I) = 0$.
-/

namespace Papers.arxiv_2207_10633

public section

open scoped Matrix

/-! ### 1. Real Eigenvalue `eigZero ε` via Intermediate Value Theorem -/

private lemma TCharPoly_xHi (ε : ℝ) :
    TCharPoly ε (-1 + ε ^ 2 / 2) = ε ^ 6 / 8 := by
  rw [TCharPoly_def]
  ring

private lemma TCharPoly_xLo {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    TCharPoly ε (-1 + ε ^ 2 / 2 - ε ^ 6 / 4) < 0 := by
  set u : ℝ := ε ^ 2
  have hu0 : 0 < u := hε0
  have hu1 : u ≤ 1 / 2 := hε1
  have hpoly : TCharPoly ε (-1 + u / 2 - u ^ 3 / 4) =
      -(u ^ 3 / 8) - ((3 * (1 - 2 * u) + 7 * u ^ 2 / 4) * (u ^ 3 / 4) +
        (4 - 7 * u / 2) * (u ^ 3 / 4) ^ 2 + (u ^ 3 / 4) ^ 3) := by
    rw [TCharPoly_def]
    ring
  rw [show ε ^ 6 = u ^ 3 by ring, hpoly]
  have h1 : 0 ≤ 3 * (1 - 2 * u) + 7 * u ^ 2 / 4 := by nlinarith
  have h2 : 0 ≤ 4 - 7 * u / 2 := by linarith
  have h3 : 0 < u ^ 3 := pow_pos hu0 3
  nlinarith [sq_nonneg (u ^ 3 / 4), pow_nonneg (div_nonneg h3.le (by norm_num : (0 : ℝ) ≤ 4)) 3]

private lemma exists_eigZero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ∃ x ∈ Set.Icc (-1 + ε ^ 2 / 2 - ε ^ 6 / 4) (-1 + ε ^ 2 / 2), TCharPoly ε x = 0 := by
  have hab : -1 + ε ^ 2 / 2 - ε ^ 6 / 4 ≤ -1 + ε ^ 2 / 2 := by
    have : 0 ≤ ε ^ 6 / 4 := by positivity
    linarith
  have hcont : ContinuousOn (TCharPoly ε)
      (Set.Icc (-1 + ε ^ 2 / 2 - ε ^ 6 / 4) (-1 + ε ^ 2 / 2)) := by
    have heq : TCharPoly ε =
        fun x ↦ x ^ 3 - (1 - 2 * ε ^ 2) * x ^ 2 - (1 - ε ^ 2) ^ 2 * x + (1 - ε ^ 2) ^ 2 :=
      funext (TCharPoly_def ε)
    rw [heq]
    exact ((((continuous_pow 3).sub (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul continuous_id)).add continuous_const).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (TCharPoly ε (-1 + ε ^ 2 / 2 - ε ^ 6 / 4))
      (TCharPoly ε (-1 + ε ^ 2 / 2)) := by
    refine ⟨(TCharPoly_xLo hε0 hε1).le, ?_⟩
    rw [TCharPoly_xHi]
    positivity
  exact intermediate_value_Icc hab hcont hmem

/-- Exact perturbed real eigenvalue $\lambda_{-1}(\epsilon)$ of $T(\epsilon)$ in
$[-1 + \epsilon^2/2 - \epsilon^6/4,\; -1 + \epsilon^2/2]$ for $0 < \epsilon^2 \le 1/2$
(defaulting to `-1` outside this domain). -/
noncomputable def eigZero (ε : ℝ) : ℝ :=
  if h : 0 < ε ^ 2 ∧ ε ^ 2 ≤ 1 / 2 then Classical.choose (exists_eigZero h.1 h.2) else -1

/-- Root property and tight $\epsilon^6/4$ localization of `eigZero ε`. -/
theorem eigZero_spec {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    TCharPoly ε (eigZero ε) = 0 ∧
      -1 + ε ^ 2 / 2 - ε ^ 6 / 4 ≤ eigZero ε ∧ eigZero ε ≤ -1 + ε ^ 2 / 2 := by
  have h : 0 < ε ^ 2 ∧ ε ^ 2 ≤ 1 / 2 := ⟨hε0, hε1⟩
  rw [eigZero, dite_eq_left h]
  have hs := Classical.choose_spec (exists_eigZero hε0 hε1)
  exact ⟨hs.2, hs.1.1, hs.1.2⟩

/-- Coarse interval $-1 < \lambda_{-1}(\epsilon) \le -3/4$ for $0 < \epsilon^2 \le 1/2$. -/
theorem eigZero_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    -1 < eigZero ε ∧ eigZero ε ≤ -3 / 4 := by
  obtain ⟨_, hlo, hhi⟩ := eigZero_spec hε0 hε1
  have hpow : ε ^ 6 ≤ (1 / 2 : ℝ) * ε ^ 2 * ε ^ 2 := by
    have : ε ^ 6 = (ε ^ 2) ^ 2 * ε ^ 2 := by ring
    nlinarith [sq_nonneg (ε ^ 2)]
  have hstrict : -1 < -1 + ε ^ 2 / 2 - ε ^ 6 / 4 := by
    have h2 : ε ^ 2 * (2 - (ε ^ 2) ^ 2) > 0 := by nlinarith [sq_nonneg (ε ^ 2)]
    have heq : (-1 + ε ^ 2 / 2 - ε ^ 6 / 4) - (-1) = ε ^ 2 * (2 - (ε ^ 2) ^ 2) / 4 := by ring
    linarith
  exact ⟨lt_of_lt_of_le hstrict hlo, by linarith⟩

/-! ### 2. Quadratic Factorization, Modulus, and Phase of $\lambda_{1,\pm}(\epsilon)$ -/

/-- Sum $s(\epsilon) = \lambda_{1,+}(\epsilon) + \lambda_{1,-}(\epsilon) =
1 - 2\epsilon^2 - \lambda_{-1}(\epsilon)$ of the two conjugate eigenvalues. -/
noncomputable def eigSum (ε : ℝ) : ℝ :=
  1 - 2 * ε ^ 2 - eigZero ε

theorem eigSum_def (ε : ℝ) : eigSum ε = 1 - 2 * ε ^ 2 - eigZero ε := by rfl

/-- Product $q(\epsilon) = \lambda_{1,+}(\epsilon)\lambda_{1,-}(\epsilon)$ in the quadratic
factor $x^2 - s(\epsilon)x + q(\epsilon)$. -/
noncomputable def eigProd (ε : ℝ) : ℝ :=
  eigZero ε ^ 2 - (1 - 2 * ε ^ 2) * eigZero ε - (1 - ε ^ 2) ^ 2

theorem eigProd_def (ε : ℝ) :
    eigProd ε = eigZero ε ^ 2 - (1 - 2 * ε ^ 2) * eigZero ε - (1 - ε ^ 2) ^ 2 := by
  rfl

/-- Normalized discriminant $d(\epsilon) = q(\epsilon) - s(\epsilon)^2/4 > 0$. -/
noncomputable def eigDisc (ε : ℝ) : ℝ :=
  eigProd ε - (eigSum ε) ^ 2 / 4

theorem eigDisc_def (ε : ℝ) : eigDisc ε = eigProd ε - (eigSum ε) ^ 2 / 4 := by rfl

/-- Complex eigenvalue $\lambda_{1,+}(\epsilon) = s(\epsilon)/2 + i \sqrt{d(\epsilon)}$. -/
noncomputable def eigPlus (ε : ℝ) : ℂ :=
  ⟨eigSum ε / 2, Real.sqrt (eigDisc ε)⟩

/-- Conjugate eigenvalue $\lambda_{1,-}(\epsilon) = s(\epsilon)/2 - i \sqrt{d(\epsilon)}$. -/
noncomputable def eigMinus (ε : ℝ) : ℂ :=
  ⟨eigSum ε / 2, -Real.sqrt (eigDisc ε)⟩

theorem eigPlus_re (ε : ℝ) : (eigPlus ε).re = eigSum ε / 2 := by rfl

theorem eigPlus_im (ε : ℝ) : (eigPlus ε).im = Real.sqrt (eigDisc ε) := by rfl

theorem eigMinus_eq_star (ε : ℝ) : eigMinus ε = star (eigPlus ε) := by
  exact Complex.ext rfl rfl

/-- Exact cubic-to-quadratic factorization of `TCharPoly ε`. -/
theorem TCharPoly_factor {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) (x : ℝ) :
    TCharPoly ε x = (x - eigZero ε) * (x ^ 2 - eigSum ε * x + eigProd ε) := by
  have hroot := (eigZero_spec hε0 hε1).1
  rw [TCharPoly_def] at hroot ⊢
  rw [eigSum_def, eigProd_def]
  linear_combination hroot

/-- Exact determinant relation $(-\lambda_{-1}(\epsilon)) q(\epsilon) = (1 - \epsilon^2)^2$. -/
theorem eigProd_mul_neg_eigZero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (-eigZero ε) * eigProd ε = (1 - ε ^ 2) ^ 2 := by
  have hroot := (eigZero_spec hε0 hε1).1
  rw [TCharPoly_def] at hroot
  rw [eigProd_def]
  linear_combination -hroot

/-- Tight bounds on $s(\epsilon) = 2 - \frac{5}{2}\epsilon^2 + O(\epsilon^6)$. -/
theorem eigSum_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    2 - (5 / 2) * ε ^ 2 ≤ eigSum ε ∧
      eigSum ε ≤ 2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4 ∧
      3 / 4 ≤ eigSum ε ∧ eigSum ε ≤ 2 := by
  obtain ⟨_, hlo, hhi⟩ := eigZero_spec hε0 hε1
  rw [eigSum_def]
  have h1 : 2 - (5 / 2) * ε ^ 2 ≤ 1 - 2 * ε ^ 2 - eigZero ε := by linarith
  have h2 : 1 - 2 * ε ^ 2 - eigZero ε ≤ 2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4 := by linarith
  have h3 : 3 / 4 ≤ 2 - (5 / 2) * ε ^ 2 := by linarith
  have h6 : ε ^ 6 ≤ ε ^ 2 := by
    have : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (ε ^ 2)]
  have h4 : 2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4 ≤ 2 := by linarith
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- Tight bounds on $q(\epsilon) = 1 - \frac{3}{2}\epsilon^2 + O(\epsilon^4)$. -/
theorem eigProd_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    1 - (3 / 2) * ε ^ 2 ≤ eigProd ε ∧ eigProd ε ≤ 1 - (3 / 2) * ε ^ 2 + ε ^ 4 := by
  obtain ⟨_, hlo, hhi⟩ := eigZero_spec hε0 hε1
  have hneg : 3 / 4 ≤ -eigZero ε := by linarith [(eigZero_bounds hε0 hε1).2]
  have hmul := eigProd_mul_neg_eigZero hε0 hε1
  have hq_nn : 0 ≤ eigProd ε := by nlinarith [sq_nonneg (1 - ε ^ 2)]
  have hlo_id : (1 - ε ^ 2) ^ 2 - (1 - ε ^ 2 / 2 + ε ^ 6 / 4) * (1 - (3 / 2) * ε ^ 2) =
      (ε ^ 4 / 4) * (1 - ε ^ 2 + (3 / 2) * ε ^ 4) := by ring
  have hlo_pos : 0 ≤ (ε ^ 4 / 4) * (1 - ε ^ 2 + (3 / 2) * ε ^ 4) := by
    have : 0 ≤ 1 - ε ^ 2 + (3 / 2) * ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2)]
    positivity
  have hr_hi : -eigZero ε ≤ 1 - ε ^ 2 / 2 + ε ^ 6 / 4 := by linarith
  have hlower_prod : (-eigZero ε) * (1 - (3 / 2) * ε ^ 2) ≤ (1 - ε ^ 2) ^ 2 := by
    have h13 : 0 ≤ 1 - (3 / 2) * ε ^ 2 := by linarith
    calc
      (-eigZero ε) * (1 - (3 / 2) * ε ^ 2)
        ≤ (1 - ε ^ 2 / 2 + ε ^ 6 / 4) * (1 - (3 / 2) * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hr_hi h13
      _ ≤ (1 - ε ^ 2) ^ 2 := by linarith
  have hlower : 1 - (3 / 2) * ε ^ 2 ≤ eigProd ε := by nlinarith
  have hhi_id : (1 - ε ^ 2 / 2) * (1 - (3 / 2) * ε ^ 2 + ε ^ 4) - (1 - ε ^ 2) ^ 2 =
      ε ^ 4 * (3 / 4 - ε ^ 2 / 2) := by ring
  have hhi_pos : 0 ≤ ε ^ 4 * (3 / 4 - ε ^ 2 / 2) := by
    have : 0 ≤ 3 / 4 - ε ^ 2 / 2 := by linarith
    positivity
  have hr_lo : 1 - ε ^ 2 / 2 ≤ -eigZero ε := by linarith
  have hupper_prod : (1 - ε ^ 2) ^ 2 ≤ (-eigZero ε) * (1 - (3 / 2) * ε ^ 2 + ε ^ 4) := by
    have h14 : 0 ≤ 1 - (3 / 2) * ε ^ 2 + ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2)]
    calc
      (1 - ε ^ 2) ^ 2
        ≤ (1 - ε ^ 2 / 2) * (1 - (3 / 2) * ε ^ 2 + ε ^ 4) := by linarith
      _ ≤ (-eigZero ε) * (1 - (3 / 2) * ε ^ 2 + ε ^ 4) :=
          mul_le_mul_of_nonneg_right hr_lo h14
  have hupper : eigProd ε ≤ 1 - (3 / 2) * ε ^ 2 + ε ^ 4 := by nlinarith
  exact ⟨hlower, hupper⟩

/-- Positivity and $O(\epsilon^4)$ bounds on the discriminant $d(\epsilon)$. -/
theorem eigDisc_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (1 / 8) * ε ^ 2 ≤ eigDisc ε ∧ ε ^ 2 - 2 * ε ^ 4 ≤ eigDisc ε ∧ eigDisc ε ≤ ε ^ 2 := by
  obtain ⟨hs_lo, hs_hi, _, _⟩ := eigSum_bounds hε0 hε1
  obtain ⟨hq_lo, hq_hi⟩ := eigProd_bounds hε0 hε1
  have h25 : 0 ≤ 2 - (5 / 2) * ε ^ 2 := by linarith
  have hsq_lo : (2 - (5 / 2) * ε ^ 2) ^ 2 ≤ eigSum ε ^ 2 := by
    nlinarith
  have hsq_hi : eigSum ε ^ 2 ≤ (2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4) ^ 2 := by
    nlinarith
  have h6_bound : ε ^ 6 = (ε ^ 2) ^ 3 := by ring
  have hs_poly : (2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4) ^ 2 ≤ 4 - 10 * ε ^ 2 + 7 * ε ^ 4 := by
    have hrem : (4 - 10 * ε ^ 2 + 7 * ε ^ 4) - (2 - (5 / 2) * ε ^ 2 + ε ^ 6 / 4) ^ 2 =
        (3 / 4) * ε ^ 4 - (1 - (5 / 4) * ε ^ 2) * ε ^ 6 - ε ^ 12 / 16 := by ring
    have hε4 : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    have hε12 : ε ^ 12 = (ε ^ 2) ^ 6 := by ring
    have hb1 : ε ^ 6 ≤ (1 / 2 : ℝ) * ε ^ 4 := by rw [h6_bound, hε4]; nlinarith [sq_nonneg (ε ^ 2)]
    have hb2 : ε ^ 12 ≤ (1 / 16 : ℝ) * ε ^ 4 := by
      have : (ε ^ 2) ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg (ε ^ 2)]
      nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [sq_nonneg (ε ^ 2)]
  rw [eigDisc_def]
  have hlow2 : ε ^ 2 - (7 / 4) * ε ^ 4 ≤ eigProd ε - eigSum ε ^ 2 / 4 := by linarith
  have hlow1 : (1 / 8) * ε ^ 2 ≤ eigProd ε - eigSum ε ^ 2 / 4 := by
    have : (1 / 8) * ε ^ 2 ≤ ε ^ 2 - (7 / 4) * ε ^ 4 := by nlinarith
    linarith
  have hlow3 : ε ^ 2 - 2 * ε ^ 4 ≤ eigProd ε - eigSum ε ^ 2 / 4 := by
    nlinarith [sq_nonneg (ε ^ 2)]
  have hup : eigProd ε - eigSum ε ^ 2 / 4 ≤ ε ^ 2 := by
    have : 4 - 10 * ε ^ 2 + (25 / 4) * ε ^ 4 ≤ eigSum ε ^ 2 := by linarith [hsq_lo]
    nlinarith [sq_nonneg (ε ^ 2)]
  exact ⟨hlow1, hlow3, hup⟩

/-- Bounds on $\mathrm{Im}(\lambda_{1,+}(\epsilon)) = \sqrt{d(\epsilon)}$ for $\epsilon > 0$,
$\epsilon^2 \le 1/2$. -/
theorem sqrt_eigDisc_bounds {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ε - 2 * ε ^ 3 ≤ Real.sqrt (eigDisc ε) ∧ Real.sqrt (eigDisc ε) ≤ ε := by
  obtain ⟨_, hd_lo, hd_hi⟩ := eigDisc_bounds (sq_pos_of_pos hεpos) hε1
  have hlo0 : 0 ≤ ε - 2 * ε ^ 3 := by nlinarith
  have hsq_lo : (ε - 2 * ε ^ 3) ^ 2 ≤ eigDisc ε := by
    have heq : (ε - 2 * ε ^ 3) ^ 2 = ε ^ 2 - 4 * ε ^ 4 + 4 * ε ^ 6 := by ring
    have h6 : ε ^ 6 ≤ (1 / 2 : ℝ) * ε ^ 4 := by
      have : ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    linarith
  exact ⟨Real.le_sqrt_of_sq_le hsq_lo,
    (Real.sqrt_le_iff.mpr ⟨hεpos.le, by simpa using hd_hi⟩)⟩

/-- Exact complex modulus $\lVert\lambda_{1,\pm}(\epsilon)\rVert = \sqrt{q(\epsilon)}$ for
$0 < \epsilon^2 \le 1/2$. -/
theorem norm_eigPlus_eq {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ‖eigPlus ε‖ = Real.sqrt (eigProd ε) ∧ ‖eigMinus ε‖ = Real.sqrt (eigProd ε) := by
  have hd_nn : 0 ≤ eigDisc ε := by linarith [(eigDisc_bounds hε0 hε1).1]
  have hnormsq : (eigPlus ε).re ^ 2 + (eigPlus ε).im ^ 2 = eigProd ε := by
    rw [eigPlus_re, eigPlus_im, Real.sq_sqrt hd_nn, eigDisc_def]
    ring
  have hnorm_p : ‖eigPlus ε‖ = Real.sqrt (eigProd ε) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hnormsq]
  have hnorm_m : ‖eigMinus ε‖ = Real.sqrt (eigProd ε) := by
    rw [eigMinus_eq_star, norm_star, hnorm_p]
  exact ⟨hnorm_p, hnorm_m⟩

/-- Tight modulus expansion
$1 - \frac{3}{4}\epsilon^2 - \epsilon^4 \le \lVert\lambda_{1,+}(\epsilon)\rVert \le
1 - \frac{3}{4}\epsilon^2 + \epsilon^4$ (showing decay rate $\frac{3}{4}\epsilon^2 =
\frac{3}{2N}$ rather than $\frac{5}{4}\epsilon^2$). -/
theorem norm_eigPlus_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    1 - (3 / 4) * ε ^ 2 - ε ^ 4 ≤ ‖eigPlus ε‖ ∧
      ‖eigPlus ε‖ ≤ 1 - (3 / 4) * ε ^ 2 + ε ^ 4 := by
  rw [(norm_eigPlus_eq hε0 hε1).1]
  obtain ⟨hq_lo, hq_hi⟩ := eigProd_bounds hε0 hε1
  have hε4 : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
  have hlo0 : 0 ≤ 1 - (3 / 4) * ε ^ 2 - ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2)]
  have hhi0 : 0 ≤ 1 - (3 / 4) * ε ^ 2 + ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2)]
  have hsq_lo : (1 - (3 / 4) * ε ^ 2 - ε ^ 4) ^ 2 ≤ eigProd ε := by
    have h6 : ε ^ 6 ≤ (1 / 2 : ℝ) * ε ^ 4 := by
      have : ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    have h8 : ε ^ 8 ≤ (1 / 4 : ℝ) * ε ^ 4 := by
      have : ε ^ 8 = ε ^ 4 * (ε ^ 2) ^ 2 := by ring
      have : (ε ^ 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [sq_nonneg (ε ^ 2)]
  have hsq_hi : eigProd ε ≤ (1 - (3 / 4) * ε ^ 2 + ε ^ 4) ^ 2 := by
    have h6 : ε ^ 6 ≤ (1 / 2 : ℝ) * ε ^ 4 := by
      have : ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [sq_nonneg (ε ^ 2)]
  exact ⟨Real.le_sqrt_of_sq_le hsq_lo, Real.sqrt_le_iff.mpr ⟨hhi0, hsq_hi⟩⟩

/-- Quadrant localization $0 < \arg(\lambda_{1,+}(\epsilon)) < \pi / 2$ for
$0 < \epsilon^2 \le 1/2$. -/
theorem arg_eigPlus_mem_Ioo {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    0 < Complex.arg (eigPlus ε) ∧ Complex.arg (eigPlus ε) < Real.pi / 2 := by
  have hre : 0 < (eigPlus ε).re := by
    rw [eigPlus_re]
    linarith [(eigSum_bounds hε0 hε1).2.2.1]
  have him : 0 < (eigPlus ε).im := by
    rw [eigPlus_im]
    exact Real.sqrt_pos.mpr (by linarith [(eigDisc_bounds hε0 hε1).1])
  have hne : eigPlus ε ≠ 0 := fun h ↦ by simp [h] at hre
  have hnonneg : 0 ≤ Complex.arg (eigPlus ε) := Complex.arg_nonneg_iff.mpr him.le
  have hsin_pos : 0 < Real.sin (Complex.arg (eigPlus ε)) := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hne)
  have hgt : 0 < Complex.arg (eigPlus ε) := by
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    rw [← h0, Real.sin_zero] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have hcos_pos : 0 < Real.cos (Complex.arg (eigPlus ε)) := by
    rw [Complex.cos_arg hne]
    exact div_pos hre (norm_pos_iff.mpr hne)
  have hlt : Complex.arg (eigPlus ε) < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle_pi : Complex.arg (eigPlus ε) ≤ Real.pi := Complex.arg_le_pi _
    rcases eq_or_lt_of_le hge with hpeq | hplt
    · rw [← hpeq, Real.cos_pi_div_two] at hcos_pos
      exact lt_irrefl 0 hcos_pos
    · have hcos_neg : Real.cos (Complex.arg (eigPlus ε)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hplt (by linarith [Real.pi_pos])
      linarith
  exact ⟨hgt, hlt⟩

/-- Tight phase expansion $\epsilon - 2\epsilon^3 \le \arg(\lambda_{1,+}(\epsilon)) \le
\epsilon + 4\epsilon^3$ for all $\epsilon > 0$, $\epsilon^2 \le 1/2$. -/
theorem arg_eigPlus_bounds {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ε - 2 * ε ^ 3 ≤ Complex.arg (eigPlus ε) ∧ Complex.arg (eigPlus ε) ≤ ε + 4 * ε ^ 3 := by
  have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
  obtain ⟨harg_pos, harg_lt⟩ := arg_eigPlus_mem_Ioo hε0 hε1
  obtain ⟨hsin_lo, him_hi⟩ := sqrt_eigDisc_bounds hεpos hε1
  have hnorm_le_one : ‖eigPlus ε‖ ≤ 1 := by
    have h2 := (norm_eigPlus_bounds hε0 hε1).2
    nlinarith [sq_nonneg (ε ^ 2)]
  have hnorm_pos : 0 < ‖eigPlus ε‖ := by
    have h1 := (norm_eigPlus_bounds hε0 hε1).1
    nlinarith [sq_nonneg (ε ^ 2)]
  have hsin_le_arg : Real.sin (Complex.arg (eigPlus ε)) ≤ Complex.arg (eigPlus ε) :=
    Real.sin_le harg_pos.le
  have harg_le_tan : Complex.arg (eigPlus ε) ≤ Real.tan (Complex.arg (eigPlus ε)) :=
    (Real.lt_tan harg_pos harg_lt).le
  have hlower_sin : ε - 2 * ε ^ 3 ≤ Real.sin (Complex.arg (eigPlus ε)) := by
    rw [Complex.sin_arg, eigPlus_im]
    exact le_div_iff₀ hnorm_pos |>.mpr
      (le_trans (mul_le_of_le_one_right (by nlinarith) hnorm_le_one) hsin_lo)
  have hsum_lo : 1 - (5 / 4) * ε ^ 2 ≤ eigSum ε / 2 := by
    linarith [(eigSum_bounds hε0 hε1).1]
  have hden_pos : 0 < 1 - (5 / 4) * ε ^ 2 := by linarith
  have hre_pos : 0 < (eigPlus ε).re := by
    rw [eigPlus_re]; linarith
  have hupper_tan : Real.tan (Complex.arg (eigPlus ε)) ≤ ε + 4 * ε ^ 3 := by
    rw [Complex.tan_arg, eigPlus_im, eigPlus_re]
    have h1 : Real.sqrt (eigDisc ε) / (eigSum ε / 2) ≤ ε / (1 - (5 / 4) * ε ^ 2) :=
      div_le_div₀ hεpos.le him_hi hden_pos hsum_lo
    have h2 : ε / (1 - (5 / 4) * ε ^ 2) ≤ ε + 4 * ε ^ 3 := by
      rw [div_le_iff₀ hden_pos]
      have hdiff : (ε + 4 * ε ^ 3) * (1 - (5 / 4) * ε ^ 2) - ε =
          ε ^ 3 * (11 / 4 - 5 * ε ^ 2) := by ring
      have hpos : 0 ≤ ε ^ 3 * (11 / 4 - 5 * ε ^ 2) := by
        have : 0 ≤ 11 / 4 - 5 * ε ^ 2 := by linarith
        positivity
      linarith
    exact h1.trans h2
  exact ⟨hlower_sin.trans hsin_le_arg, harg_le_tan.trans hupper_tan⟩

/-! ### 3. Matrix Factorization of $T(\epsilon)$ over $\mathbb{C}$ -/

/-- Quadratic factor $(T(\epsilon) - \lambda_{1,+} I)(T(\epsilon) - \lambda_{1,-} I) =
T(\epsilon)^2 - s(\epsilon) T(\epsilon) + q(\epsilon) I$. -/
theorem TMatC_quad_factor {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (TMatC ε - eigPlus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (TMatC ε - eigMinus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      TMatC ε ^ 2 - (eigSum ε : ℂ) • TMatC ε + (eigProd ε : ℂ) • 1 := by
  have hd_nn : 0 ≤ eigDisc ε := by linarith [(eigDisc_bounds hε0 hε1).1]
  have hadd : eigPlus ε + eigMinus ε = (eigSum ε : ℂ) :=
    Complex.ext (by simp [eigPlus, eigMinus]) (by simp [eigPlus, eigMinus])
  have hmul : eigPlus ε * eigMinus ε = (eigProd ε : ℂ) := by
    refine Complex.ext ?_ (by simp [eigPlus, eigMinus]; ring)
    have hsq : Real.sqrt (eigDisc ε) * Real.sqrt (eigDisc ε) = eigDisc ε :=
      Real.mul_self_sqrt hd_nn
    simp only [Complex.mul_re, eigPlus, eigMinus, Complex.ofReal_re]
    nlinarith [hsq, eigDisc_def ε]
  have hident : (TMatC ε - eigPlus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (TMatC ε - eigMinus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      TMatC ε ^ 2 - (eigPlus ε + eigMinus ε) • TMatC ε + (eigPlus ε * eigMinus ε) • 1 := by
    ext i j
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
         ↓reduceIte] <;>
      ring
  rw [hident, hadd, hmul]

/-- Exact linear factorization
$(T(\epsilon) - \lambda_{-1}(\epsilon) I)(T(\epsilon) - \lambda_{1,+}(\epsilon) I)
(T(\epsilon) - \lambda_{1,-}(\epsilon) I) = 0$ for all $0 < \epsilon^2 \le 1/2$. -/
theorem TMatC_factor {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (TMatC ε - (eigZero ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (TMatC ε - eigPlus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (TMatC ε - eigMinus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
  rw [mul_assoc, TMatC_quad_factor hε0 hε1]
  have hroot := (eigZero_spec hε0 hε1).1
  rw [TCharPoly_def] at hroot
  have hs : eigZero ε + eigSum ε = 1 - 2 * ε ^ 2 := by rw [eigSum_def]; ring
  have hq : eigZero ε * eigSum ε + eigProd ε = -(1 - ε ^ 2) ^ 2 := by
    rw [eigSum_def, eigProd_def]; ring
  have hc : -(eigZero ε * eigProd ε) = (1 - ε ^ 2) ^ 2 := by
    rw [eigProd_def]; linear_combination -hroot
  have hident : (TMatC ε - (eigZero ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (TMatC ε ^ 2 - (eigSum ε : ℂ) • TMatC ε + (eigProd ε : ℂ) • 1) =
      TMatC ε ^ 3 - ((eigZero ε + eigSum ε : ℝ) : ℂ) • TMatC ε ^ 2 +
        ((eigZero ε * eigSum ε + eigProd ε : ℝ) : ℂ) • TMatC ε +
        ((-(eigZero ε * eigProd ε) : ℝ) : ℂ) • 1 := by
    have hp3 : TMatC ε ^ 3 = TMatC ε * TMatC ε ^ 2 := pow_succ' (TMatC ε) 2
    rw [hp3]
    ext i j
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte] <;>
      ring
  rw [hident, hs, hq, hc]
  push_cast
  have hch := TMatC_cayley_hamilton (by linarith : ε ^ 2 ≤ 1)
  simpa [sub_eq_add_neg, add_assoc] using hch

end

end Papers.arxiv_2207_10633
