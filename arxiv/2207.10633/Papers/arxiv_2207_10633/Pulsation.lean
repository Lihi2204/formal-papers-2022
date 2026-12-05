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

public import Papers.arxiv_2207_10633.SpectralExpansion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Pulsation Profile, Uniform $O(N^{-1/2})$ Error Bound, and Peak Parity Analysis

Formalizes the transient $O(N)$-time pulsation regime and $O(\sqrt{N})$ peak behavior of the
quantum walk search on the complete graph with tails under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_10633.pulsationProfile`, `Papers.arxiv_2207_10633.pulsationProfile_def`,
  `Papers.arxiv_2207_10633.pulsationProfile_denom_pos`: repaired transient profile with
  $\tilde{c}_t = e^{-3t/(2N)}$ and strict denominator positivity for $N, t \ge 1$.
- `Papers.arxiv_2207_10633.approxEig`, `Papers.arxiv_2207_10633.approxEig_def`,
  `Papers.arxiv_2207_10633.norm_eigPlus_pow_sub_le`: polar eigenvalue approximation
  $\|\lambda_{1,+}(\epsilon)^t - (e^{-\frac{3}{4}\epsilon^2} e^{i\epsilon})^t\| \le 4\epsilon^3 t$.
- `Papers.arxiv_2207_10633.alphaVec_spectral`: exact real spectral formula for $\bs{\alpha}_t$.
- `Papers.arxiv_2207_10633.findingProb_pulsation_uniform`,
  `Papers.arxiv_2207_10633.findingProb_isEquivalent_pulsationProfile`: uniform $O(N^{-1/2})$
  bound on $1 \le t \le C N$ and asymptotic equivalence along $t_N \sim \theta\sqrt{N/2}$.
- `Papers.arxiv_2207_10633.peakTime`, `Papers.arxiv_2207_10633.peakTime_def`,
  `Papers.arxiv_2207_10633.peakTime_isEquivalent`,
  `Papers.arxiv_2207_10633.findingProb_peak_gt_half`: even peak time achieving $> 1/2$.
- `Papers.arxiv_2207_10633.oddPeakTime`, `Papers.arxiv_2207_10633.oddPeakTime_def`,
  `Papers.arxiv_2207_10633.oddPeakTime_isEquivalent`,
  `Papers.arxiv_2207_10633.findingProb_oddPeak_lt_half`: odd companion sequence staying $< 1/2$.

## Source correspondence

- `main01.tex:192-204`: `pulsationProfile`, `findingProb_pulsation_uniform`,
  `findingProb_isEquivalent_pulsationProfile`, `peakTime`, `findingProb_peak_gt_half`.
- `main01.tex:437-461`: `norm_eigPlus_pow_sub_le`, `alphaVec_spectral`,
  `findingProb_pulsation_uniform`, `findingProb_peak_gt_half`, `findingProb_oddPeak_lt_half`.

## Formalization Notes

1. **Damping rate $\tilde{c}_t = e^{-3t/(2N)}$ vs $e^{-5t/(2N)}$**
   (`main01.tex:198,200,439,455,460`): $\|\lambda_{1,+}(\epsilon)\| = 1 - \frac{3}{4}\epsilon^2 +
   O(\epsilon^4)$, giving $\tilde{c}_t = e^{-3t/(2N)}$.
2. **Cross term $-2\tilde{c}_t\cos(t\sqrt{2/N})$** (`main01.tex:197,200,453,456-460`): scaling
   $\alpha_t(0), -\alpha_t(1), \alpha_t(2)/\sqrt{2}$ by $\sqrt{N-1}$ yields denominator
   $1 - 2\tilde{c}_t\cos(\epsilon t) + \tilde{c}_t^2$ rather than $1 + c_t^2$.
3. **Even-step parity for strict peak overshoot $> 1/2$** (`main01.tex:199-201,459-460`): at
   $t\epsilon_N = \pi$, `pulsationProfile N t = 1/2`, so the sign of $\nu_t(u_*) - 1/2$ near
   $\pi\sqrt{N/2}$ depends on $1 - \lambda_{-1}(\epsilon_N)^t$: even `peakTime N` overshoots
   $1/2$, whereas odd `oddPeakTime N = peakTime N + 3` undershoots $1/2$.
-/

namespace Papers.arxiv_2207_10633

public section

open Filter Topology Asymptotics

private lemma abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

private lemma abs_two_mul_le {a A : ℝ} (ha : |a| ≤ A) : |2 * a| ≤ 2 * A := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

private lemma abs_re_mul_le {z w : ℂ} {A B : ℝ} (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ B) :
    |(z * w).re| ≤ A * B :=
  (Complex.abs_re_le_norm _).trans <| (norm_mul z w).le.trans <|
    mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg z).trans hz)

private lemma norm_one_sub_pow_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℕ) : ‖(1 : ℂ) - z ^ t‖ ≤ 2 := by
  have hp : ‖z ^ t‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  linarith [norm_sub_le (1 : ℂ) (z ^ t), norm_one (α := ℂ)]

private lemma abs_exp_neg_sub_one_le {s : ℝ} (hs : 0 ≤ s) : |Real.exp (-s) - 1| ≤ s :=
  abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-s)],
    by linarith [Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)]⟩

private lemma sqrt_two_facts : 0 < √2 ∧ 1 ≤ √2 ∧ √2 ≤ 2 ∧ √2 * √2 = 2 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num,
   by rw [Real.sqrt_le_iff]; norm_num, Real.mul_self_sqrt (by norm_num)⟩

/-! ### 1. Repaired Pulsation Profile and Positivity -/

/-- Repaired transient pulsation profile for the marked-vertex finding probability at graph size
`N` and step `t`, with damping $\tilde{c}_t = \exp(-3t/(2N))$ and $\epsilon_N = \sqrt{2/N}$. -/
noncomputable def pulsationProfile (N t : ℕ) : ℝ :=
  let c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
  (1 / 2) * (1 - c * Real.cos ((t : ℝ) * eps N)) ^ 2 /
    (1 - 2 * c * Real.cos ((t : ℝ) * eps N) + c ^ 2)

/-- Unfolding formula for `pulsationProfile`. -/
theorem pulsationProfile_def (N t : ℕ) :
    pulsationProfile N t =
      let c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
      (1 / 2) * (1 - c * Real.cos ((t : ℝ) * eps N)) ^ 2 /
        (1 - 2 * c * Real.cos ((t : ℝ) * eps N) + c ^ 2) := by rfl

/-- Strict positivity of the denominator of `pulsationProfile N t` for $N, t \ge 1$. -/
theorem pulsationProfile_denom_pos {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) :
    let c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
    0 < 1 - 2 * c * Real.cos ((t : ℝ) * eps N) + c ^ 2 := by
  dsimp only; set c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hc_lt1 : c < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have h2 : 0 ≤ 2 * c * (1 - Real.cos ((t : ℝ) * eps N)) :=
    mul_nonneg (by dsimp [c]; positivity) (by linarith [Real.cos_le_one ((t : ℝ) * eps N)])
  linarith [sq_pos_of_pos (by linarith : 0 < 1 - c), show 1 - 2 * c * Real.cos ((t : ℝ) * eps N) +
    c ^ 2 = (1 - c) ^ 2 + 2 * c * (1 - Real.cos ((t : ℝ) * eps N)) by ring]

/-! ### 2. Polar Eigenvalue Power Approximation -/

/-- Polar model $\exp(-\frac{3}{4}\epsilon^2)\exp(i\epsilon)$ for $\lambda_{1,+}(\epsilon)$. -/
noncomputable def approxEig (ε : ℝ) : ℂ :=
  (Real.exp (-(3 / 4) * ε ^ 2) : ℂ) * Complex.exp (Complex.I * (ε : ℂ))

/-- Unfolding formula for `approxEig`. -/
theorem approxEig_def (ε : ℝ) :
    approxEig ε = (Real.exp (-(3 / 4) * ε ^ 2) : ℂ) * Complex.exp (Complex.I * (ε : ℂ)) := by rfl

private lemma exp_neg_quad_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], le_of_mul_le_mul_right ?_ (Real.exp_pos u)⟩
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (1 : ℝ) ≤ 1 + u ^ 3 := by linarith [pow_nonneg hu0 3]
    _ = (1 - u + u ^ 2) * (1 + u) := by ring
    _ ≤ (1 - u + u ^ 2) * Real.exp u :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by nlinarith)

private lemma approxEig_re_im_norm (ε : ℝ) :
    (approxEig ε).re = Real.exp (-(3 / 4) * ε ^ 2) * Real.cos ε ∧
      (approxEig ε).im = Real.exp (-(3 / 4) * ε ^ 2) * Real.sin ε ∧
      ‖approxEig ε‖ = Real.exp (-(3 / 4) * ε ^ 2) :=
  ⟨by rw [approxEig_def, mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re],
   by rw [approxEig_def, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im],
   by rw [approxEig_def, mul_comm Complex.I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]⟩

private lemma norm_eigPlus_sub_approxEig_le {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ‖eigPlus ε - approxEig ε‖ ≤ 4 * ε ^ 3 := by
  set v := ε ^ 2; set u := (3 / 4) * v; have hv0 : 0 < v := sq_pos_of_pos hεpos
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hε_le : ε ≤ 3 / 4 := by nlinarith only [hεpos, hε1]
  obtain ⟨hare, haim, _⟩ := approxEig_re_im_norm ε
  have hu_eq : -(3 / 4) * ε ^ 2 = -u := by dsimp [u, v]; ring
  obtain ⟨hr_lo, hr_hi⟩ := exp_neg_quad_bounds hu0 (by dsimp [u, v]; linarith)
  have hexp_err : |Real.exp (-(3 / 4) * ε ^ 2) - (1 - u)| ≤ (9 / 16) * v ^ 2 := by
    rw [hu_eq, abs_le]; constructor <;> linarith [show u ^ 2 = (9 / 16) * v ^ 2 by dsimp [u]; ring]
  have hcos_b : |Real.cos ε - (1 - v / 2)| ≤ (5 / 96) * v ^ 2 := by
    have hb := Real.cos_bound (x := ε) (by rw [abs_of_pos hεpos]; linarith)
    rw [abs_of_pos hεpos] at hb; linarith [show ε ^ 4 = v ^ 2 by dsimp [v]; ring]
  have hare_err : |(1 - (5 / 4) * v) - (approxEig ε).re| ≤ (95 / 96) * v ^ 2 := by
    rw [abs_sub_comm, hare]
    set E1 := (Real.exp (-(3 / 4) * ε ^ 2) - (1 - u)) * Real.cos ε
    set E2 := (1 - u) * (Real.cos ε - (1 - v / 2))
    rw [show Real.exp (-(3 / 4) * ε ^ 2) * Real.cos ε - (1 - (5 / 4) * v) =
      E1 + E2 + (3 / 8) * v ^ 2 by dsimp [E1, E2, u]; ring]
    have hE1 : |E1| ≤ (9 / 16) * v ^ 2 :=
      (abs_mul_le hexp_err (Real.abs_cos_le_one ε)).trans (by ring_nf; rfl)
    have h1mu : |1 - u| ≤ 1 := abs_le.mpr ⟨by dsimp [u, v]; linarith, by linarith⟩
    have hE2 : |E2| ≤ (5 / 96) * v ^ 2 := (abs_mul_le h1mu hcos_b).trans (by ring_nf; rfl)
    linarith [abs_add_le (E1 + E2) ((3 / 8) * v ^ 2), abs_add_le E1 E2,
      abs_of_nonneg (by positivity : 0 ≤ (3 / 8) * v ^ 2)]
  obtain ⟨hs_lo, hs_hi, _, _⟩ := eigSum_bounds hv0 hε1
  have hv3_le : ε ^ 6 ≤ (1 / 2) * v ^ 2 := by
    have h6 : ε ^ 6 = v ^ 2 * v := (by dsimp [v]; ring); nlinarith only [h6, hv0, hε1]
  have hre_diff : |(eigPlus ε - approxEig ε).re| ≤ ε ^ 3 := by
    rw [Complex.sub_re, eigPlus_re]
    have heig_re : |eigSum ε / 2 - (1 - (5 / 4) * v)| ≤ (1 / 16) * v ^ 2 := by
      rw [abs_le]; dsimp [v] at *; constructor <;> linarith
    have hv4 : v ^ 2 = ε ^ 3 * ε := (by dsimp [v]; ring); have hp3 := pow_pos hεpos 3
    have hv2_e3 : v ^ 2 ≤ (3 / 4) * ε ^ 3 := by nlinarith only [hv4, hp3, hε_le]
    linarith [abs_sub_le (eigSum ε / 2) (1 - (5 / 4) * v) (approxEig ε).re]
  have hsin_lo := (Real.sin_gt_sub_cube hεpos).le
  have hsin_nn : 0 ≤ Real.sin ε := by
    have h3 : ε ^ 3 = ε * v := (by dsimp [v]; ring); nlinarith only [hsin_lo, h3, hεpos, hε1]
  have haim_err : |ε - (approxEig ε).im| ≤ ε ^ 3 := by
    rw [abs_sub_comm, haim, show Real.exp (-(3 / 4) * ε ^ 2) * Real.sin ε - ε =
      (Real.exp (-(3 / 4) * ε ^ 2) - 1) * Real.sin ε + (Real.sin ε - ε) by ring]
    have hexp1 : |Real.exp (-(3 / 4) * ε ^ 2) - 1| ≤ u := by
      rw [hu_eq]; exact abs_exp_neg_sub_one_le hu0
    have hsin_abs : |Real.sin ε| ≤ ε := by rw [abs_of_nonneg hsin_nn]; exact Real.sin_le hεpos.le
    have hF1 : |(Real.exp (-(3 / 4) * ε ^ 2) - 1) * Real.sin ε| ≤ (3 / 4) * ε ^ 3 :=
      (abs_mul_le hexp1 hsin_abs).trans (by dsimp [u, v]; ring_nf; rfl)
    have hsin_err : |Real.sin ε - ε| ≤ ε ^ 3 / 6 := abs_le.mpr
      ⟨by linarith [pow_pos hεpos 3], by linarith [Real.sin_le hεpos.le, pow_pos hεpos 3]⟩
    linarith [abs_add_le ((Real.exp (-(3 / 4) * ε ^ 2) - 1) * Real.sin ε) (Real.sin ε - ε),
      pow_pos hεpos 3]
  obtain ⟨hd_lo, hd_hi⟩ := sqrt_eigDisc_bounds hεpos hε1
  have him_diff : |(eigPlus ε - approxEig ε).im| ≤ 3 * ε ^ 3 := by
    rw [Complex.sub_im, eigPlus_im]
    have hd_err : |√(eigDisc ε) - ε| ≤ 2 * ε ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith [pow_pos hεpos 3]⟩
    linarith [abs_sub_le (√(eigDisc ε)) ε (approxEig ε).im]
  linarith [Complex.norm_le_abs_re_add_abs_im (eigPlus ε - approxEig ε)]

/-- Non-asymptotic polar approximation bound
$\|\lambda_{1,+}(\epsilon)^t - \mathrm{approxEig}(\epsilon)^t\| \le 4\epsilon^3 t$ for all
$0 < \epsilon$, $\epsilon^2 \le 1/2$, and $t \in \mathbb{N}$. -/
theorem norm_eigPlus_pow_sub_le {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) (t : ℕ) :
    ‖eigPlus ε ^ t - approxEig ε ^ t‖ ≤ 4 * ε ^ 3 * (t : ℝ) := by
  have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos; have hb := (norm_eigPlus_bounds hε0 hε1).2
  have h4 : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
  have hu_norm : ‖eigPlus ε‖ ≤ 1 := by nlinarith only [hb, h4, hε0, hε1]
  have hv_norm : ‖approxEig ε‖ ≤ 1 := by
    rw [(approxEig_re_im_norm ε).2.2, Real.exp_le_one_iff]; linarith
  have h1 := norm_eigPlus_sub_approxEig_le hεpos hε1
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow_u : ‖eigPlus ε ^ t‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu_norm
    have ht1 : ‖eigPlus ε ^ t * (eigPlus ε - approxEig ε)‖ ≤ 4 * ε ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul hpow_u h1 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have ht2 : ‖(eigPlus ε ^ t - approxEig ε ^ t) * approxEig ε‖ ≤ 4 * ε ^ 3 * (t : ℝ) := by
      rw [norm_mul]
      exact (mul_le_mul ih hv_norm (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
    rw [show eigPlus ε ^ (t + 1) - approxEig ε ^ (t + 1) =
      eigPlus ε ^ t * (eigPlus ε - approxEig ε) + (eigPlus ε ^ t - approxEig ε ^ t) * approxEig ε by
        simp only [pow_succ]; ring, Nat.cast_add, Nat.cast_one]
    linarith [norm_add_le (eigPlus ε ^ t * (eigPlus ε - approxEig ε))
      ((eigPlus ε ^ t - approxEig ε ^ t) * approxEig ε)]

/-! ### 3. Exact Real Spectral Representation of $\bs{\alpha}_t$ -/

/-- Exact real spectral formula for $\bs{\alpha}_t$ in terms of `vZeroVec N` and `vPlusVec N`
for all $N \ge 4$ and $t \in \mathbb{N}$. -/
theorem alphaVec_spectral {N : ℕ} (hN : 4 ≤ N) (t : ℕ) (i : Fin 3) :
    alphaVec N t i =
      (1 - (eigZero (eps N)) ^ t) * (vZeroVec N i).re +
        2 * (((1 - eigPlus (eps N) ^ t) * vPlusVec N i).re) := by
  have ht0 := alphaInf_sub_alphaVec_spectral hN 0 i
  have htt := alphaInf_sub_alphaVec_spectral hN t i
  rw [← vZeroVec_def, ← vPlusVec_def] at ht0 htt
  simp only [alphaVec_zero_time, pow_zero, one_mul, Pi.sub_apply, Pi.zero_apply,
    sub_zero] at ht0 htt
  linarith [show (vPlusVec N i).re - (eigPlus (eps N) ^ t * vPlusVec N i).re =
    ((1 - eigPlus (eps N) ^ t) * vPlusVec N i).re by rw [sub_mul, one_mul, Complex.sub_re]]

/-! ### 4. Uniform $O(N^{-1/2})$ Pulsation Bound and Asymptotic Equivalence -/

private lemma abs_one_sub_eigZero_pow_le {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) (t : ℕ) :
    |1 - eigZero ε ^ t| ≤ 2 := by
  have hzb := eigZero_bounds hε0 hε1
  have hp : |eigZero ε ^ t| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_le] at hp ⊢; constructor <;> linarith

private lemma normSqVec_alphaVec_pos {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) {t : ℕ} (ht : 1 ≤ t) :
    0 < normSqVec (alphaVec N t) := by
  rw [← sum_unnormProb_eq_normSqVec hN uStar t]; exact sum_unnormProb_pos hN uStar ht

private lemma one_sub_approxEig_pow_eps {N : ℕ} (hN : 0 < N) (t : ℕ) :
    let c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
    (1 - approxEig (eps N) ^ t).re = 1 - c * Real.cos ((t : ℝ) * eps N) ∧
      (1 - approxEig (eps N) ^ t).im = -(c * Real.sin ((t : ℝ) * eps N)) ∧
      ‖(1 : ℂ) - approxEig (eps N) ^ t‖ =
        √((1 - c * Real.cos ((t : ℝ) * eps N)) ^ 2 + (c * Real.sin ((t : ℝ) * eps N)) ^ 2) := by
  dsimp only; set c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
  have hpow : approxEig (eps N) ^ t =
      (c : ℂ) * Complex.exp ((((t : ℝ) * eps N : ℝ) : ℂ) * Complex.I) := by
    rw [approxEig_def, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; · congr 2; rw [eps_sq hN]; ring
    · congr 1; push_cast; ring
  have hre : (1 - approxEig (eps N) ^ t).re = 1 - c * Real.cos ((t : ℝ) * eps N) := by
    rw [hpow, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (1 - approxEig (eps N) ^ t).im = -(c * Real.sin ((t : ℝ) * eps N)) := by
    rw [hpow, Complex.sub_im, Complex.one_im, zero_sub, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  exact ⟨hre, him, by rw [Complex.norm_def, Complex.normSq_apply, hre, him]; congr 1; ring⟩

private lemma pulsation_denom_eq_sq_sum (c θ : ℝ) :
    1 - 2 * c * Real.cos θ + c ^ 2 = (1 - c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 := by
  linear_combination -c ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma sq_sub_sq_abs_le {a b R δ : ℝ} (hR : 0 ≤ R) (hb : b ^ 2 ≤ R ^ 2)
    (hab : |a - b| ≤ δ) : |a ^ 2 - b ^ 2| ≤ 2 * R * δ + δ ^ 2 := by
  have h1sq : |b| ^ 2 ≤ R ^ 2 := by rwa [sq_abs]
  have hb_abs : |b| ≤ R := by have hnn := abs_nonneg b; nlinarith only [h1sq, hnn, hR]
  rw [show a ^ 2 - b ^ 2 = 2 * (b * (a - b)) + (a - b) ^ 2 by ring]
  have h2 : |(a - b) ^ 2| ≤ δ ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  linarith [abs_add_le (2 * (b * (a - b))) ((a - b) ^ 2), abs_two_mul_le (abs_mul_le hb_abs hab)]

private lemma ratio_pulsation_err_le {A0 A1 A2 x y R δ : ℝ} (hR : 0 < R)
    (hR2 : R ^ 2 = x ^ 2 + y ^ 2) (hDA : 0 < A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2)
    (h0 : |A0 - x| ≤ δ) (h1 : |A1 - x| ≤ δ) (h2 : |A2 - y| ≤ δ) :
    |A0 ^ 2 / (A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2) - x ^ 2 / (2 * R ^ 2)| ≤
      5 * (δ / R) + (5 / 2) * (δ / R) ^ 2 := by
  have hs0 := sq_sub_sq_abs_le hR.le (by linarith [sq_nonneg y]) h0
  have hs1 := sq_sub_sq_abs_le hR.le (by linarith [sq_nonneg y]) h1
  have hs2 := sq_sub_sq_abs_le hR.le (by linarith [sq_nonneg x]) h2
  set DA := A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2; set pA := A0 ^ 2 / DA
  have hpA_abs : |pA| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hDA.le)]
    exact (div_le_one hDA).mpr (by dsimp [DA]; linarith [sq_nonneg A1, sq_nonneg A2])
  have hD_diff : |2 * R ^ 2 - DA| ≤ 8 * R * δ + 4 * δ ^ 2 := by
    rw [show 2 * R ^ 2 - DA = -((A0 ^ 2 - x ^ 2) + (A1 ^ 2 - x ^ 2) + 2 * (A2 ^ 2 - y ^ 2)) by
      dsimp [DA]; rw [hR2]; ring, abs_neg]
    linarith [abs_add_le ((A0 ^ 2 - x ^ 2) + (A1 ^ 2 - x ^ 2)) (2 * (A2 ^ 2 - y ^ 2)),
      abs_add_le (A0 ^ 2 - x ^ 2) (A1 ^ 2 - x ^ 2), abs_two_mul_le hs2]
  have hDx_pos : 0 < 2 * R ^ 2 := by positivity
  have hprod_id : (pA - x ^ 2 / (2 * R ^ 2)) * (2 * R ^ 2) =
      pA * (2 * R ^ 2 - DA) + (A0 ^ 2 - x ^ 2) := by
    have hsub : (pA - x ^ 2 / (2 * R ^ 2)) * (2 * R ^ 2) = pA * (2 * R ^ 2) - x ^ 2 := by
      rw [sub_mul, div_mul_cancel₀ _ hDx_pos.ne']
    linear_combination hsub + div_mul_cancel₀ (A0 ^ 2) hDA.ne'
  have hlhs : |pA - x ^ 2 / (2 * R ^ 2)| * (2 * R ^ 2) =
      |(pA - x ^ 2 / (2 * R ^ 2)) * (2 * R ^ 2)| := by rw [abs_mul, abs_of_pos hDx_pos]
  have hprod_abs : |pA - x ^ 2 / (2 * R ^ 2)| * (2 * R ^ 2) ≤ 10 * R * δ + 5 * δ ^ 2 := by
    rw [hlhs, hprod_id]; linarith [abs_add_le (pA * (2 * R ^ 2 - DA)) (A0 ^ 2 - x ^ 2),
      (abs_mul_le hpA_abs hD_diff).trans (by ring_nf; rfl)]
  have hrhs_eq : (5 * (δ / R) + (5 / 2) * (δ / R) ^ 2) * (2 * R ^ 2) =
      10 * R * δ + 5 * δ ^ 2 := by have hR_ne : R ≠ 0 := hR.ne'; field_simp; ring
  exact le_of_mul_le_mul_right (by linarith) hDx_pos

private lemma alphaVec_scaled_pulsation_err {N : ℕ} (hN : 4 ≤ N) (t : ℕ) :
    let ε := eps N; let sN := √((N : ℝ) - 1); let w := (1 : ℂ) - approxEig ε ^ t
    let δ := 12 * ε ^ 2 + 70 * ε * ‖w‖ + 288 * ε ^ 3 * (t : ℝ)
    |alphaVec N t 0 / sN - w.re| ≤ δ ∧ |-alphaVec N t 1 / sN - w.re| ≤ δ ∧
      |alphaVec N t 2 / (√2 * sN) - (-w.im)| ≤ δ := by
  dsimp only; set ε := eps N; set sN := √((N : ℝ) - 1)
  set w := (1 : ℂ) - approxEig ε ^ t; set δ := 12 * ε ^ 2 + 70 * ε * ‖w‖ + 288 * ε ^ 3 * (t : ℝ)
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le hN
  have hε_le1 : ε ≤ 1 := by nlinarith only [hεpos, hε1]
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (by linarith)
  have h_one_le_esN : 1 ≤ ε * sN := by
    have hsq : 1 ≤ (ε * sN) ^ 2 := by
      rw [mul_pow, show ε = eps N by rfl, eps_sq (by omega), Real.sq_sqrt (by linarith)]
      have hNpos : (0 : ℝ) < N := (by linarith); field_simp; linarith
    have hp := mul_pos hεpos hsN_pos; nlinarith only [hsq, hp]
  have hpow_err := norm_eigPlus_pow_sub_le hεpos hε1 t
  have h1_sub_norm : ‖(1 : ℂ) - eigPlus ε ^ t‖ ≤ ‖w‖ + 4 * ε ^ 3 * (t : ℝ) := by
    rw [show (1 : ℂ) - eigPlus ε ^ t = w - (eigPlus ε ^ t - approxEig ε ^ t) by dsimp [w]; ring]
    linarith [norm_sub_le w (eigPlus ε ^ t - approxEig ε ^ t)]
  have hz_pow := abs_one_sub_eigZero_pow_le hε0 hε1 t
  have hv0_b := (vZeroVec_bounds hN).2.1; have hvp_b := (vPlusVec_bounds hN).1
  have hlead_norm : ∀ i : Fin 3, ‖vPlusLead N i‖ ≤ sN := fun i ↦ by
    fin_cases i <;> dsimp only [sN] at hsN_pos ⊢
    · simp only [Fin.zero_eta, vPlusLead_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hsN_pos)]; linarith
    · simp only [Fin.mk_one, vPlusLead_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hsN_pos)]; linarith
    · simp only [Fin.reduceFinMk, vPlusLead_two, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
  have hcoord : ∀ i : Fin 3, |alphaVec N t i - 2 * (w * vPlusLead N i).re| / sN ≤ δ := fun i ↦ by
    set U1 := (1 - eigZero ε ^ t) * (vZeroVec N i).re
    set U2 := 2 * (((1 - eigPlus ε ^ t) * (vPlusVec N i - vPlusLead N i)).re)
    set U3 := 2 * (((approxEig ε ^ t - eigPlus ε ^ t) * vPlusLead N i).re)
    have hdecomp : alphaVec N t i - 2 * (w * vPlusLead N i).re = U1 + U2 + U3 := by
      rw [alphaVec_spectral hN t i]; dsimp only [U1, U2, U3, w]
      have hre := congrArg Complex.re (show
        (1 - eigPlus ε ^ t) * vPlusVec N i - (1 - approxEig ε ^ t) * vPlusLead N i =
          (1 - eigPlus ε ^ t) * (vPlusVec N i - vPlusLead N i) +
            (approxEig ε ^ t - eigPlus ε ^ t) * vPlusLead N i by ring)
      simp only [Complex.sub_re, Complex.add_re] at hre; linarith
    have ht1 : |U1| ≤ 12 * ε := by
      dsimp [U1]; linarith [abs_mul_le hz_pow ((Complex.abs_re_le_norm _).trans (hv0_b i))]
    have ht2 : |U2| ≤ 70 * ‖w‖ + 280 * ε ^ 3 * (t : ℝ) := by
      dsimp [U2]; linarith [abs_two_mul_le (abs_re_mul_le h1_sub_norm (hvp_b i))]
    have hrev : ‖approxEig ε ^ t - eigPlus ε ^ t‖ ≤ 4 * ε ^ 3 * (t : ℝ) := by rwa [norm_sub_rev]
    have ht3 : |U3| ≤ 8 * ε ^ 3 * (t : ℝ) * sN := by
      dsimp [U3]; linarith [abs_two_mul_le (abs_re_mul_le hrev (hlead_norm i))]
    rw [hdecomp, div_le_iff₀ hsN_pos]
    have hsum : |U1 + U2 + U3| ≤ (12 * ε + 70 * ‖w‖ + 280 * ε ^ 3 * (t : ℝ)) +
        8 * ε ^ 3 * (t : ℝ) * sN := by linarith [abs_add_le (U1 + U2) U3, abs_add_le U1 U2]
    have hscale := le_mul_of_one_le_right
      (by positivity : 0 ≤ 12 * ε + 70 * ‖w‖ + 280 * ε ^ 3 * (t : ℝ)) h_one_le_esN
    have he4_le : ε ^ 4 * (t : ℝ) ≤ ε ^ 3 * (t : ℝ) := by
      rw [show ε ^ 4 * (t : ℝ) = (ε ^ 3 * (t : ℝ)) * ε by ring]
      exact mul_le_of_le_one_right (by positivity) hε_le1
    linarith [mul_le_mul_of_nonneg_right (show (12 * ε + 70 * ‖w‖ + 280 * ε ^ 3 * (t : ℝ)) * ε +
      8 * ε ^ 3 * (t : ℝ) ≤ δ by dsimp only [δ]; linarith) hsN_pos.le]
  obtain ⟨hs2_pos, hs2_ge1, _, h2s2⟩ := sqrt_two_facts; refine ⟨?_, ?_, ?_⟩
  · have hl0 : 2 * (w * vPlusLead N 0).re = w.re * sN := by
      rw [vPlusLead_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; dsimp [sN]; ring
    rw [show alphaVec N t 0 / sN - w.re = (alphaVec N t 0 - 2 * (w * vPlusLead N 0).re) / sN by
      rw [hl0]; field_simp, abs_div, abs_of_pos hsN_pos]; exact hcoord 0
  · have hl1 : 2 * (w * vPlusLead N 1).re = -(w.re * sN) := by
      rw [vPlusLead_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; dsimp [sN]; ring
    rw [show -alphaVec N t 1 / sN - w.re = -((alphaVec N t 1 - 2 * (w * vPlusLead N 1).re) / sN) by
      rw [hl1]; field_simp; ring, abs_neg, abs_div, abs_of_pos hsN_pos]; exact hcoord 1
  · have hl2 : 2 * (w * vPlusLead N 2).re = (-w.im) * (√2 * sN) := by
      rw [vPlusLead_two, Complex.mul_re, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      have hsN2 : √2 * √(((N : ℝ) - 1) / 2) = sN := by
        dsimp [sN]; rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      linear_combination (-w.im) * √2 * hsN2 - (-w.im) * √(((N : ℝ) - 1) / 2) * h2s2
    have hne : √2 * sN ≠ 0 := (mul_pos hs2_pos hsN_pos).ne'
    rw [show alphaVec N t 2 / (√2 * sN) - (-w.im) =
      (alphaVec N t 2 - 2 * (w * vPlusLead N 2).re) / (√2 * sN) by rw [hl2]; field_simp,
      abs_div, abs_of_pos (mul_pos hs2_pos hsN_pos)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hsN_pos
      (le_mul_of_one_le_left hsN_pos.le hs2_ge1)).trans (hcoord 2)

/-- Uniform $O(N^{-1/2})$ approximation of the marked-vertex finding probability by
`pulsationProfile N t` across the entire $O(N)$ time window $1 \le t \le C N$ for all $N \ge 4$. -/
theorem findingProb_pulsation_uniform {C : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ {N : ℕ} (_hN : 4 ≤ N) (uStar : Fin N) {t : ℕ},
      1 ≤ t → (t : ℝ) ≤ C * (N : ℝ) →
      |findingProb N uStar t uStar - pulsationProfile N t| ≤ K / Real.sqrt (N : ℝ) := by
  have hC_pos : 0 < (3 / 2) * C := mul_pos (by norm_num) hC
  set c₀ := (3 / 4) * Real.exp (-((3 / 2) * C)); set M := 2470 + 300 / c₀
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨(5 * M + (5 / 2) * M ^ 2) * √2, by positivity, fun {N} hN uStar {t} ht1 htC ↦ ?_⟩
  set ε := eps N; set sN := √((N : ℝ) - 1); set c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
  set x := 1 - c * Real.cos ((t : ℝ) * ε); set y := c * Real.sin ((t : ℝ) * ε)
  set R := √(x ^ 2 + y ^ 2); set δ := 12 * ε ^ 2 + 70 * ε * R + 288 * ε ^ 3 * (t : ℝ)
  obtain ⟨hεpos, _, hε1⟩ := eps_bounds_of_four_le hN
  have hε_le1 : ε ≤ 1 := by nlinarith only [hεpos, hε1]
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (by linarith)
  have hR_sq_pos : 0 < x ^ 2 + y ^ 2 := by
    rw [← pulsation_denom_eq_sq_sum]; exact pulsationProfile_denom_pos (by omega) ht1
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR_sq_pos
  have hR2 : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hR_sq_pos.le
  set A0 := alphaVec N t 0 / sN; set A1 := -alphaVec N t 1 / sN
  set A2 := alphaVec N t 2 / (√2 * sN)
  have hnorm_pos := normSqVec_alphaVec_pos (by omega) uStar ht1
  have hDA_eq : A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2 = normSqVec (alphaVec N t) / sN ^ 2 := by
    dsimp only [A0, A1, A2]; rw [normSqVec_def]
    have hsN_ne := hsN_pos.ne'; have hs2_ne := sqrt_two_facts.1.ne'
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hprob_eq : findingProb N uStar t uStar = A0 ^ 2 / (A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2) := by
    rw [findingProb_marked_eq (by omega) uStar t, hDA_eq]; dsimp only [A0]
    have hsN_ne := hsN_pos.ne'; have hnorm_ne := hnorm_pos.ne'; field_simp
  have hprof_eq : pulsationProfile N t = x ^ 2 / (2 * R ^ 2) := by
    rw [pulsationProfile_def]; dsimp only; rw [pulsation_denom_eq_sq_sum, ← hR2]; ring
  obtain ⟨hare, haim, hanorm⟩ := one_sub_approxEig_pow_eps (N := N) (by omega) t
  obtain ⟨he0, he1, he2⟩ := alphaVec_scaled_pulsation_err hN t
  rw [hare, hanorm] at he0 he1; rw [haim, neg_neg, hanorm] at he2
  have hratio := ratio_pulsation_err_le hR_pos hR2 (by rw [hDA_eq]; positivity) he0 he1 he2
  have hη : δ / R ≤ M * ε := by
    have hc_exp_eq : -3 * (t : ℝ) / (2 * (N : ℝ)) = -((3 / 4) * (ε ^ 2 * (t : ℝ))) := by
      rw [show ε ^ 2 = 2 / (N : ℝ) from eps_sq (by omega)]; ring
    rw [show δ / R = 70 * ε + (12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ)) / R by
      dsimp [δ]; have hR_ne := hR_pos.ne'; field_simp; ring]
    by_cases hcase : ε * (t : ℝ) ≤ 1
    · set u := (t : ℝ) * ε; have hu_pos : 0 < u := by dsimp [u]; positivity
      have hu_le1 : u ≤ 1 := by dsimp [u]; linarith
      have he2t_le1 : ε ^ 2 * (t : ℝ) ≤ 1 := by
        rw [show ε ^ 2 * (t : ℝ) = ε * u by dsimp [u]; ring]
        exact (mul_le_mul_of_nonneg_left hu_le1 hεpos.le).trans (by linarith)
      have hc_ge : 1 / 4 ≤ c := by
        dsimp [c]; rw [hc_exp_eq]; linarith [Real.add_one_le_exp (-((3 / 4) * (ε ^ 2 * (t : ℝ))))]
      have hsin_ge : (1 / 2) * u ≤ Real.sin u := by
        have hu3 : u ^ 3 ≤ u := by
          rw [show u ^ 3 = u * u ^ 2 by ring]
          exact mul_le_of_le_one_right hu_pos.le (by nlinarith only [hu_pos, hu_le1])
        linarith [(Real.sin_gt_sub_cube hu_pos).le]
      have hR_ge : (1 / 8) * u ≤ R :=
        (by dsimp [y]; linarith [mul_le_mul hc_ge hsin_ge (by positivity) (Real.exp_pos _).le] :
          (1 / 8) * u ≤ y).trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x]))
      have h1 : ε ^ 2 ≤ ε * u := by
        rw [show ε * u = ε ^ 2 * (t : ℝ) by dsimp [u]; ring]
        exact le_mul_of_one_le_right (sq_nonneg ε) ht_ge1
      have h2 : ε ^ 3 * (t : ℝ) ≤ ε * u := by
        rw [show ε ^ 3 * (t : ℝ) = (ε * u) * ε by dsimp [u]; ring]
        exact mul_le_of_le_one_right (by positivity) hε_le1
      have hquot : (12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ)) / R ≤ 2400 * ε := by
        rw [div_le_iff₀ hR_pos]
        calc 12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ) ≤ 300 * ε * u := by linarith
          _ = (2400 * ε) * ((1 / 8) * u) := by ring
          _ ≤ (2400 * ε) * R := mul_le_mul_of_nonneg_left hR_ge (by positivity)
      dsimp [M]; linarith [show 0 ≤ (300 / c₀) * ε by positivity]
    · push Not at hcase; set s := (3 / 4) * (ε ^ 2 * (t : ℝ))
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have he2t_le : ε ^ 2 * (t : ℝ) ≤ 2 * C := by
        rw [show ε ^ 2 = 2 / (N : ℝ) from eps_sq (by omega), div_mul_eq_mul_div,
          div_le_iff₀ (by linarith)]; linarith
      have hc_eq : c = Real.exp (-s) := by dsimp [c, s]; rw [hc_exp_eq]
      have hc_le1 : c ≤ 1 := by rw [hc_eq, Real.exp_le_one_iff]; linarith
      have h1mc_ge : c₀ * (ε ^ 2 * (t : ℝ)) ≤ 1 - c := by
        have hexp_s : s ≤ (1 - c) * Real.exp s := by
          have : c * Real.exp s = 1 := by rw [hc_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linarith [Real.add_one_le_exp s]
        have hB : Real.exp s * Real.exp (-((3 / 2) * C)) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; dsimp [s]; linarith
        have hm := mul_le_mul_of_nonneg_right hexp_s (Real.exp_pos (-((3 / 2) * C))).le
        have hprod_le : (1 - c) * Real.exp s * Real.exp (-((3 / 2) * C)) ≤ 1 - c := by
          rw [mul_assoc]; exact mul_le_of_le_one_right (by linarith) hB
        linarith [show s * Real.exp (-((3 / 2) * C)) = c₀ * (ε ^ 2 * (t : ℝ)) by
          dsimp [s, c₀]; ring]
      have hR_ge : c₀ * (ε ^ 2 * (t : ℝ)) ≤ R := h1mc_ge.trans <| Real.le_sqrt_of_sq_le <| by
        rw [← pulsation_denom_eq_sq_sum]
        have hnn : 0 ≤ 2 * c * (1 - Real.cos ((t : ℝ) * ε)) :=
          mul_nonneg (by dsimp [c]; positivity) (by linarith [Real.cos_le_one ((t : ℝ) * ε)])
        linarith [show 1 - 2 * c * Real.cos ((t : ℝ) * ε) + c ^ 2 =
          (1 - c) ^ 2 + 2 * c * (1 - Real.cos ((t : ℝ) * ε)) by ring]
      have hnum_le : 12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ) ≤ 300 * ε * (ε ^ 2 * (t : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hcase.le (sq_nonneg ε),
          show ε ^ 2 * (ε * (t : ℝ)) = ε ^ 3 * (t : ℝ) by ring]
      have hquot : (12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ)) / R ≤ (300 / c₀) * ε := by
        rw [div_le_iff₀ hR_pos]; have hc₀_ne := hc₀_pos.ne'
        calc 12 * ε ^ 2 + 288 * ε ^ 3 * (t : ℝ) ≤ 300 * ε * (ε ^ 2 * (t : ℝ)) := hnum_le
          _ = ((300 / c₀) * ε) * (c₀ * (ε ^ 2 * (t : ℝ))) := by field_simp
          _ ≤ ((300 / c₀) * ε) * R := mul_le_mul_of_nonneg_left hR_ge (by positivity)
      dsimp [M]; linarith
  have hη_nn : 0 ≤ δ / R := div_nonneg (by dsimp [δ]; positivity) hR_pos.le
  have hη2 : (δ / R) ^ 2 ≤ M ^ 2 * ε := by
    have h1 := pow_le_pow_left₀ hη_nn hη 2; have h3 := mul_le_of_le_one_right hεpos.le hε_le1
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg M),
      show (M * ε) ^ 2 = M ^ 2 * (ε * ε) by ring]
  rw [hprob_eq, hprof_eq]
  calc |A0 ^ 2 / (A0 ^ 2 + A1 ^ 2 + 2 * A2 ^ 2) - x ^ 2 / (2 * R ^ 2)|
      ≤ 5 * (δ / R) + (5 / 2) * (δ / R) ^ 2 := hratio
    _ ≤ (5 * M + (5 / 2) * M ^ 2) * ε := by linarith
    _ = ((5 * M + (5 / 2) * M ^ 2) * √2) / √(N : ℝ) := by
        dsimp [ε]; rw [eps_def, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma tendsto_inv_sqrt_nat : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun N : ℕ ↦ √((N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv
  exact hsq.congr (fun N ↦ by rw [one_div, Real.sqrt_inv])

private lemma tendsto_zero_of_abs_le_inv_sqrt {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ N in atTop, |f N| ≤ C * (1 / √(N : ℝ))) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_sqrt_nat.const_mul C)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h

private lemma sqrt_half_mul_eps {N : ℕ} (hN : 1 ≤ N) : √((N : ℝ) / 2) * eps N = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [eps_def, ← Real.sqrt_mul (by positivity),
    show (N : ℝ) / 2 * (2 / (N : ℝ)) = 1 by field_simp, Real.sqrt_one]

/-- Asymptotic equivalence between the marked-vertex finding probability and `pulsationProfile`
along any time sequence $t_N \sim \theta \sqrt{N/2}$ with $\theta > 0$ and $\cos\theta \ne 1$. -/
theorem findingProb_isEquivalent_pulsationProfile {θ : ℝ} (hθ : 0 < θ) (hcos : Real.cos θ ≠ 1)
    {tSeq : ℕ → ℕ}
    (ht : (fun N : ℕ ↦ (tSeq N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ θ * Real.sqrt ((N : ℝ) / 2)))
    (uStar : (N : ℕ) → 0 < N → Fin N) :
    (fun N : ℕ ↦ if h : 0 < N then findingProb N (uStar N h) (tSeq N) (uStar N h) else 0)
      ~[Filter.atTop] (fun N : ℕ ↦ pulsationProfile N (tSeq N)) := by
  have hv_ne : ∀ᶠ N : ℕ in atTop, θ * √((N : ℝ) / 2) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun N hN ↦ by
      have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN)
      exact (mul_pos hθ (Real.sqrt_pos.mpr (by positivity))).ne'
  have hphase : Tendsto (fun N : ℕ ↦ (tSeq N : ℝ) * eps N) atTop (𝓝 θ) := by
    have hm := ((isEquivalent_iff_tendsto_one hv_ne).mp ht).mul_const θ; rw [one_mul] at hm
    refine hm.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_); simp only [Pi.div_apply]
    have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN)
    have hs_ne := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) / 2)).ne'
    have h1 := sqrt_half_mul_eps hN; have hθ_ne := hθ.ne'
    field_simp; linear_combination -(tSeq N : ℝ) * h1
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    have hm := tendsto_inv_sqrt_nat.const_mul √2; rw [mul_zero] at hm
    exact hm.congr (fun N ↦ by rw [eps_def, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring)
  have ht_div_N : Tendsto (fun N : ℕ ↦ (tSeq N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hm := (hphase.mul heps_tend).const_mul (1 / 2 : ℝ); simp only [mul_zero] at hm
    refine hm.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [show (1 / 2 : ℝ) * ((tSeq N : ℝ) * eps N * eps N) =
      (1 / 2 : ℝ) * (tSeq N : ℝ) * (eps N) ^ 2 by ring, eps_sq hN]; ring
  have hc_tend : Tendsto (fun N : ℕ ↦ Real.exp (-3 * (tSeq N : ℝ) / (2 * (N : ℝ))))
      atTop (𝓝 1) := by
    have hm := ht_div_N.const_mul (-(3 / 2 : ℝ)); rw [mul_zero] at hm
    simpa [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (hm.congr fun N ↦ by ring)
  have hcos_tend := (Real.continuous_cos.tendsto θ).comp hphase
  have h1mcos_pos : 0 < 1 - Real.cos θ :=
    lt_of_le_of_ne (by linarith [Real.cos_le_one θ]) (sub_ne_zero.mpr hcos.symm).symm
  set L := (1 - Real.cos θ) / 4; have hL_pos : 0 < L := by dsimp [L]; positivity
  have hprof_tend : Tendsto (fun N : ℕ ↦ pulsationProfile N (tSeq N)) atTop (𝓝 L) := by
    have hdiv := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub (hc_tend.mul hcos_tend)).pow 2)).div
      ((tendsto_const_nhds (x := (1 : ℝ)).sub ((tendsto_const_nhds (x := (2 : ℝ)).mul
        hc_tend).mul hcos_tend)).add (hc_tend.pow 2)) (by linarith)
    rw [show ((1 / 2 : ℝ) * (1 - 1 * Real.cos θ) ^ 2) /
      (1 - 2 * 1 * Real.cos θ + (1 : ℝ) ^ 2) = L by
      rw [show 1 - 2 * 1 * Real.cos θ + (1 : ℝ) ^ 2 = 2 * (1 - Real.cos θ) by ring]
      dsimp [L]; have hne := h1mcos_pos.ne'; field_simp; ring] at hdiv
    exact hdiv.congr (fun N ↦ (pulsationProfile_def N (tSeq N)).symm)
  obtain ⟨K, _, hK⟩ := findingProb_pulsation_uniform (C := 1) one_pos
  set f := fun N : ℕ ↦ if h : 0 < N then findingProb N (uStar N h) (tSeq N) (uStar N h) else 0
  set g := fun N : ℕ ↦ pulsationProfile N (tSeq N)
  have hdiff_tend : Tendsto (fun N : ℕ ↦ f N - g N) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_inv_sqrt (C := K) <| by
      filter_upwards [eventually_ge_atTop 4, hphase.eventually (Ioi_mem_nhds (half_lt_self hθ)),
        ht_div_N.eventually (Iio_mem_nhds one_pos)] with N hN4 hph hrat
      have hN0 : 0 < N := by omega
      have ht1 : 1 ≤ tSeq N := by
        by_contra h0; have hz : tSeq N = 0 := by omega
        change θ / 2 < (tSeq N : ℝ) * eps N at hph; rw [hz, Nat.cast_zero, zero_mul] at hph
        linarith [half_pos hθ]
      have htC : (tSeq N : ℝ) ≤ 1 * (N : ℝ) := by
        have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN0)
        change (tSeq N : ℝ) / (N : ℝ) < 1 at hrat; rw [div_lt_iff₀ hNpos] at hrat; linarith
      dsimp only [f, g]; rw [dite_eq_left hN0, mul_one_div]; exact hK hN4 (uStar N hN0) ht1 htC
  have hf_tend : Tendsto f atTop (𝓝 L) := by simpa using hdiff_tend.add hprof_tend
  have hg_ne : ∀ᶠ N : ℕ in atTop, g N ≠ 0 :=
    (hprof_tend.eventually (Ioi_mem_nhds (half_lt_self hL_pos))).mono fun _ h ↦
      (lt_trans (half_pos hL_pos) h).ne'
  rw [isEquivalent_iff_tendsto_one hg_ne]
  simpa [div_self hL_pos.ne'] using hf_tend.div hprof_tend hL_pos.ne'

/-! ### 5. Peak Time, Even-Step Strict Overshoot, and Odd-Step Undershoot -/

/-- Even-step first-peak time $2\lfloor \frac{\pi}{2}\sqrt{N/2}\rfloor$. -/
noncomputable def peakTime (N : ℕ) : ℕ := 2 * ⌊(Real.pi / 2) * Real.sqrt ((N : ℝ) / 2)⌋₊

/-- Unfolding formula for `peakTime`. -/
theorem peakTime_def (N : ℕ) :
    peakTime N = 2 * ⌊(Real.pi / 2) * Real.sqrt ((N : ℝ) / 2)⌋₊ := by rfl

/-- Odd-step companion time `peakTime N + 3` sharing the asymptotic scale $\pi\sqrt{N/2}$. -/
noncomputable def oddPeakTime (N : ℕ) : ℕ := peakTime N + 3

/-- Unfolding formula for `oddPeakTime`. -/
theorem oddPeakTime_def (N : ℕ) : oddPeakTime N = peakTime N + 3 := by rfl

private lemma peakTime_bounds (N : ℕ) :
    Real.pi * √((N : ℝ) / 2) - 2 < (peakTime N : ℝ) ∧
      (peakTime N : ℝ) ≤ Real.pi * √((N : ℝ) / 2) := by
  set x := (Real.pi / 2) * √((N : ℝ) / 2)
  have hpi : 0 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  rw [peakTime_def, Nat.cast_mul, Nat.cast_ofNat]
  have h2x : 2 * x = Real.pi * √((N : ℝ) / 2) := by dsimp [x]; ring
  exact ⟨by linarith [Nat.lt_floor_add_one x],
    by linarith [Nat.floor_le (by dsimp [x]; positivity : 0 ≤ x)]⟩

private lemma isEquivalent_of_abs_sub_le {tSeq : ℕ → ℕ} {B : ℝ}
    (hB : ∀ N : ℕ, |(tSeq N : ℝ) - Real.pi * √((N : ℝ) / 2)| ≤ B) :
    (fun N : ℕ ↦ (tSeq N : ℝ)) ~[Filter.atTop] (fun N : ℕ ↦ Real.pi * √((N : ℝ) / 2)) := by
  have hpi : 0 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  set v := fun N : ℕ ↦ Real.pi * √((N : ℝ) / 2)
  have hv_pos : ∀ {N : ℕ}, 1 ≤ N → 0 < v N := fun {N} hN ↦ by
    have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN); dsimp [v]; positivity
  rw [isEquivalent_iff_tendsto_one ((eventually_ge_atTop 1).mono fun _ hN ↦ (hv_pos hN).ne')]
  have hsub_tend : Tendsto (fun N : ℕ ↦ (tSeq N : ℝ) / v N - 1) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_inv_sqrt (C := B * √2 / Real.pi) <| by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hvN := hv_pos hN; have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [show (tSeq N : ℝ) / v N - 1 = ((tSeq N : ℝ) - v N) / v N by
        have hne := hvN.ne'; field_simp, abs_div, abs_of_pos hvN]
      calc |(tSeq N : ℝ) - v N| / v N ≤ B / v N := div_le_div_of_nonneg_right (hB N) hvN.le
        _ = (B * √2 / Real.pi) * (1 / √(N : ℝ)) := by
            dsimp [v]; rw [Real.sqrt_div hNpos.le]; have hs2 := sqrt_two_facts.1.ne'
            have hsN := (Real.sqrt_pos.mpr hNpos).ne'; have hp := hpi.ne'; field_simp
  have hadd := hsub_tend.add (tendsto_const_nhds (x := (1 : ℝ))); rw [zero_add] at hadd
  exact hadd.congr (fun N ↦ by simp [Pi.div_apply])

/-- Asymptotic equivalence `peakTime N ~ π √(N / 2)` as `N → ∞`. -/
theorem peakTime_isEquivalent :
    (fun N : ℕ ↦ (peakTime N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ Real.pi * Real.sqrt ((N : ℝ) / 2)) :=
  isEquivalent_of_abs_sub_le (B := 2) fun N ↦ by
    obtain ⟨h1, h2⟩ := peakTime_bounds N; rw [abs_le]; constructor <;> linarith

/-- Asymptotic equivalence `oddPeakTime N ~ π √(N / 2)` as `N → ∞`. -/
theorem oddPeakTime_isEquivalent :
    (fun N : ℕ ↦ (oddPeakTime N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ Real.pi * Real.sqrt ((N : ℝ) / 2)) :=
  isEquivalent_of_abs_sub_le (B := 5) fun N ↦ by
    obtain ⟨h1, h2⟩ := peakTime_bounds N
    rw [oddPeakTime_def, Nat.cast_add, Nat.cast_ofNat, abs_le]; constructor <;> linarith

private lemma sin_sub_id_abs_le {w : ℝ} (hw : |w| ≤ 1) : |Real.sin w - w| ≤ w ^ 2 := by
  have hpos : ∀ {u : ℝ}, 0 < u → u ≤ 1 → |Real.sin u - u| ≤ u ^ 2 := fun {u} hu0 hu1 ↦ by
    have h3 : u ^ 3 = u ^ 2 * u := (by ring); have hnn := sq_nonneg u
    have hu3 : u ^ 3 / 6 ≤ u ^ 2 := by nlinarith only [h3, hnn, hu1]
    rw [abs_le]; constructor <;> linarith [(Real.sin_gt_sub_cube hu0).le, Real.sin_le hu0.le]
  rcases lt_trichotomy w 0 with hlt | rfl | hgt
  · have h := hpos (neg_pos.mpr hlt) (by linarith [(abs_le.mp hw).1])
    rwa [Real.sin_neg, show -Real.sin w - -w = -(Real.sin w - w) by ring, abs_neg, neg_sq] at h
  · simp
  · exact hpos hgt (abs_le.mp hw).2

private lemma one_sub_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    1 - (1 - a) ^ k ≤ (k : ℝ) * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_of_le_one_left ha0 (pow_le_one₀ (by linarith) (by linarith) : (1 - a) ^ k ≤ 1),
      show 1 - (1 - a) ^ k * (1 - a) = (1 - (1 - a) ^ k) + (1 - a) ^ k * a by ring]

private lemma neg_eigZero_pow_gap {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) (t : ℕ) :
    0 ≤ 1 - (-eigZero ε) ^ t ∧ 1 - (-eigZero ε) ^ t ≤ (t : ℝ) * (ε ^ 2 / 2) := by
  obtain ⟨_, _, hz_hi⟩ := eigZero_spec hε0 hε1
  have hnz_hi : -eigZero ε ≤ 1 := by linarith [(eigZero_bounds hε0 hε1).1]
  have hbern := one_sub_pow_le (a := 1 - (-eigZero ε)) (by linarith) (by linarith) t
  rw [sub_sub_cancel] at hbern
  exact ⟨by linarith [pow_le_one₀ (n := t) (by linarith) hnz_hi],
    hbern.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t))⟩

private lemma one_sub_eigPlus_pow_near_pi {N : ℕ} (hN : 32 ≤ N) {t : ℕ} {ξ : ℝ}
    (hθ : (t : ℝ) * eps N = Real.pi + ξ * eps N) (hξ : |ξ| ≤ 4) :
    |((1 : ℂ) - approxEig (eps N) ^ t).re - 2| ≤ 6 * eps N ∧
      ‖(1 : ℂ) - approxEig (eps N) ^ t‖ ≤ 2 ∧
      |((1 : ℂ) - eigPlus (eps N) ^ t).re - 2| ≤ 11 * eps N ∧
      |((1 : ℂ) - eigPlus (eps N) ^ t).im - ξ * eps N| ≤ 68 * (eps N) ^ 2 ∧
      |((1 : ℂ) - eigPlus (eps N) ^ t).im| ≤ 21 * eps N ∧
      ‖(1 : ℂ) - eigPlus (eps N) ^ t‖ ≤ 2 := by
  set ε := eps N; set c := Real.exp (-3 * (t : ℝ) / (2 * (N : ℝ)))
  set z := (1 : ℂ) - eigPlus ε ^ t; set w := (1 : ℂ) - approxEig ε ^ t
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hε2_le16 : ε ^ 2 ≤ 1 / 16 := by
    rw [show ε ^ 2 = 2 / (N : ℝ) from eps_sq (by omega), div_le_iff₀ (by linarith)]; linarith
  have hε_le4 : ε ≤ 1 / 4 := by nlinarith only [hεpos, hε2_le16]
  have hξε_abs : |ξ * ε| ≤ 4 * ε := by
    rw [abs_mul, abs_of_pos hεpos]; exact mul_le_mul_of_nonneg_right hξ hεpos.le
  have hξ_ε : |ξ * ε| ≤ 1 := hξε_abs.trans (by linarith)
  have htε_lo : 0 ≤ (t : ℝ) * ε := by linarith [Real.pi_gt_three, (abs_le.mp hξ_ε).1]
  have htε_hi : (t : ℝ) * ε ≤ 5 := by linarith [Real.pi_lt_four, (abs_le.mp hξ_ε).2]
  have hpow_err : ‖z - w‖ ≤ 20 * ε ^ 2 := by
    rw [show z - w = -(eigPlus ε ^ t - approxEig ε ^ t) by dsimp [z, w]; ring, norm_neg]
    calc ‖eigPlus ε ^ t - approxEig ε ^ t‖
        ≤ 4 * ε ^ 3 * (t : ℝ) := norm_eigPlus_pow_sub_le hεpos hε1 t
      _ = 4 * ε ^ 2 * ((t : ℝ) * ε) := by ring
      _ ≤ 4 * ε ^ 2 * 5 := mul_le_mul_of_nonneg_left htε_hi (by positivity)
      _ = 20 * ε ^ 2 := by ring
  have hc_diff : |c - 1| ≤ 4 * ε := by
    set u := (3 / 4) * ε * ((t : ℝ) * ε)
    have harg : -3 * (t : ℝ) / (2 * (N : ℝ)) = -u := by
      dsimp [u]; rw [show -((3 / 4) * ε * ((t : ℝ) * ε)) = -((3 / 4) * (ε ^ 2 * (t : ℝ))) by ring,
        show ε ^ 2 = 2 / (N : ℝ) from eps_sq (by omega)]; ring
    dsimp [c]; rw [harg]
    exact (abs_exp_neg_sub_one_le (by dsimp [u]; positivity)).trans
      (by dsimp [u]; linarith [mul_le_mul_of_nonneg_left htε_hi (by positivity : 0 ≤ (3 / 4) * ε)])
  obtain ⟨hare, haim, _⟩ := one_sub_approxEig_pow_eps (N := N) (by omega) t
  change w.re = 1 - c * Real.cos ((t : ℝ) * ε) at hare
  change w.im = -(c * Real.sin ((t : ℝ) * ε)) at haim
  have hcos_θ : Real.cos ((t : ℝ) * ε) = -Real.cos (ξ * ε) := by
    rw [hθ, Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
  have hsin_θ : Real.sin ((t : ℝ) * ε) = -Real.sin (ξ * ε) := by
    rw [hθ, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
  have hsq_ξε : (ξ * ε) ^ 2 ≤ 16 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hξε_abs 2
    rw [sq_abs] at h1; linarith [show (4 * ε) ^ 2 = 16 * ε ^ 2 by ring]
  have he2_le : ε ^ 2 ≤ (1 / 4) * ε := by
    rw [show ε ^ 2 = ε * ε by ring]; exact mul_le_mul_of_nonneg_right hε_le4 hεpos.le
  have hwre : |w.re - 2| ≤ 6 * ε := by
    have hcos_1 : |Real.cos (ξ * ε) - 1| ≤ 2 * ε := abs_le.mpr
      ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := ξ * ε)],
       by linarith [Real.cos_le_one (ξ * ε)]⟩
    rw [hare, hcos_θ, show 1 - c * -Real.cos (ξ * ε) - 2 =
      (c - 1) * Real.cos (ξ * ε) + (Real.cos (ξ * ε) - 1) by ring]
    linarith [abs_add_le ((c - 1) * Real.cos (ξ * ε)) (Real.cos (ξ * ε) - 1),
      (abs_mul_le hc_diff (Real.abs_cos_le_one (ξ * ε))).trans (by ring_nf; rfl)]
  have hw_norm : ‖w‖ ≤ 2 := norm_one_sub_pow_le_two
    (by rw [(approxEig_re_im_norm ε).2.2, Real.exp_le_one_iff]; linarith) t
  have hre_err : |z.re - 2| ≤ 11 * ε := by
    have hpe : |(z - w).re| ≤ 5 * ε :=
      ((Complex.abs_re_le_norm (z - w)).trans hpow_err).trans (by linarith)
    rw [show z.re - 2 = (w.re - 2) + (z - w).re by simp only [Complex.sub_re]; ring]
    linarith [abs_add_le (w.re - 2) (z - w).re]
  have him_err : |z.im - ξ * ε| ≤ 68 * ε ^ 2 := by
    have hsin_err := (sin_sub_id_abs_le hξ_ε).trans hsq_ξε
    have hsin_abs : |Real.sin (ξ * ε)| ≤ 8 * ε := by
      linarith [abs_sub_abs_le_abs_sub (Real.sin (ξ * ε)) (ξ * ε)]
    have hwim : |w.im - ξ * ε| ≤ 48 * ε ^ 2 := by
      rw [haim, hsin_θ, show -(c * -Real.sin (ξ * ε)) - ξ * ε =
        (c - 1) * Real.sin (ξ * ε) + (Real.sin (ξ * ε) - ξ * ε) by ring]
      linarith [abs_add_le ((c - 1) * Real.sin (ξ * ε)) (Real.sin (ξ * ε) - ξ * ε),
        (abs_mul_le hc_diff hsin_abs).trans (by ring_nf; rfl)]
    have hpe := (Complex.abs_im_le_norm (z - w)).trans hpow_err
    rw [show z.im - ξ * ε = (w.im - ξ * ε) + (z - w).im by simp only [Complex.sub_im]; ring]
    linarith [abs_add_le (w.im - ξ * ε) (z - w).im]
  have hb := (norm_eigPlus_bounds hε0 hε1).2; have h4 : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
  exact ⟨hwre, hw_norm, hre_err, him_err, by linarith [abs_sub_abs_le_abs_sub z.im (ξ * ε)],
    norm_one_sub_pow_le_two (by nlinarith only [hb, h4, hε0, hε1]) t⟩

private lemma alphaVec_near_pi_approx {N : ℕ} (hN : 32 ≤ N) {t : ℕ} {ξ : ℝ}
    (hθ : (t : ℝ) * eps N = Real.pi + ξ * eps N) (hξ : |ξ| ≤ 4) :
    |(alphaVec N t 0 - alphaVec N t 1) / √((N : ℝ) - 1) - 4| ≤ 1020 * eps N ∧
      |(alphaVec N t 0 + alphaVec N t 1) -
        (-(1 - eigZero (eps N) ^ t) * (eps N / √2) + √2 * (1 - ξ) * eps N)| ≤ 1100 * (eps N) ^ 2 ∧
      |alphaVec N t 2| ≤ 2 * |ξ| + 1800 * eps N := by
  set ε := eps N; set sN := √((N : ℝ) - 1); set u := (1 : ℂ) - eigPlus ε ^ t
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hε2_le16 : ε ^ 2 ≤ 1 / 16 := by
    rw [show ε ^ 2 = 2 / (N : ℝ) from eps_sq (by omega), div_le_iff₀ (by linarith)]; linarith
  have hε_le4 : ε ≤ 1 / 4 := by nlinarith only [hεpos, hε2_le16]
  obtain ⟨hwre, hw_norm, hre_err, him_err, him_abs, h1m_norm⟩ :=
    one_sub_eigPlus_pow_near_pi hN hθ hξ
  change |u.re - 2| ≤ 11 * ε at hre_err; change |u.im - ξ * ε| ≤ 68 * ε ^ 2 at him_err
  change |u.im| ≤ 21 * ε at him_abs; change ‖u‖ ≤ 2 at h1m_norm
  have hre_abs : |u.re| ≤ 2 := (Complex.abs_re_le_norm u).trans h1m_norm
  have hz_pow : |1 - eigZero ε ^ t| ≤ 2 := abs_one_sub_eigZero_pow_le hε0 hε1 t
  obtain ⟨_, hv0_norm, hv0_sum⟩ := vZeroVec_bounds (by omega : 4 ≤ N)
  obtain ⟨hvp_lead, hvp_re_sum, hvp_im_sum⟩ := vPlusVec_bounds (by omega : 4 ≤ N)
  have hsN_nn : 0 ≤ sN := Real.sqrt_nonneg _
  have hε_sN_le2 : ε * sN ≤ 2 := by
    have hsq : (ε * sN) ^ 2 ≤ 4 := by
      rw [mul_pow, show ε = eps N by rfl, eps_sq (by omega), Real.sq_sqrt (by linarith),
        div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hp := mul_nonneg hεpos.le hsN_nn; nlinarith only [hsq, hp]
  obtain ⟨hs2_pos, hs2_ge1, _, _⟩ := sqrt_two_facts; refine ⟨?_, ?_, ?_⟩
  · obtain ⟨he0, he1, _⟩ := alphaVec_scaled_pulsation_err (N := N) (by omega) t
    set w := (1 : ℂ) - approxEig ε ^ t
    have hξ_ε : |ξ * ε| ≤ 1 := (abs_mul_le hξ (abs_of_pos hεpos).le).trans (by linarith)
    have htε_hi : (t : ℝ) * ε ≤ 5 := by linarith [Real.pi_lt_four, (abs_le.mp hξ_ε).2]
    have hδ_hi : 12 * ε ^ 2 + 70 * ε * ‖w‖ + 288 * ε ^ 3 * (t : ℝ) ≤ 504 * ε := by
      have h1 : ε ^ 2 ≤ (1 / 4) * ε := by
        rw [show ε ^ 2 = ε * ε by ring]; exact mul_le_mul_of_nonneg_right hε_le4 hεpos.le
      have h2 : ε ^ 3 * (t : ℝ) ≤ (5 / 4) * ε := by
        calc ε ^ 3 * (t : ℝ) = ε ^ 2 * ((t : ℝ) * ε) := by ring
          _ ≤ ((1 / 4) * ε) * 5 := mul_le_mul h1 htε_hi (by linarith [Real.pi_gt_three,
              (abs_le.mp hξ_ε).1]) (by positivity)
          _ = (5 / 4) * ε := by ring
      linarith [mul_le_mul_of_nonneg_left (show ‖w‖ ≤ 2 from hw_norm) (by positivity : 0 ≤ 70 * ε)]
    rw [show (alphaVec N t 0 - alphaVec N t 1) / sN - 4 =
      (alphaVec N t 0 / sN - w.re) + (-alphaVec N t 1 / sN - w.re) + 2 * (w.re - 2) by ring]
    linarith [abs_add_le ((alphaVec N t 0 / sN - w.re) + (-alphaVec N t 1 / sN - w.re))
      (2 * (w.re - 2)), abs_add_le (alphaVec N t 0 / sN - w.re) (-alphaVec N t 1 / sN - w.re),
      abs_two_mul_le hwre]
  · set d0 := (vZeroVec N 0).re + (vZeroVec N 1).re - (-(ε / √2))
    set dr := (vPlusVec N 0 + vPlusVec N 1).re - ε / (2 * √2)
    set di := (vPlusVec N 0 + vPlusVec N 1).im - 1 / √2; set X1 := (1 - eigZero ε ^ t) * d0
    set X2 := 2 * (u.re * dr + (u.re - 2) * (ε / (2 * √2)))
    set X3 := 2 * (u.im * di + (u.im - ξ * ε) * (1 / √2))
    have hdecomp : (alphaVec N t 0 + alphaVec N t 1) -
        (-(1 - eigZero ε ^ t) * (ε / √2) + √2 * (1 - ξ) * ε) = X1 + X2 - X3 := by
      rw [alphaVec_spectral (by omega) t 0, alphaVec_spectral (by omega) t 1]
      dsimp only [X1, X2, X3, d0, dr, di, u, ε]
      have hre : ((1 - eigPlus (eps N) ^ t) * vPlusVec N 0).re +
          ((1 - eigPlus (eps N) ^ t) * vPlusVec N 1).re =
          ((1 : ℂ) - eigPlus (eps N) ^ t).re * (vPlusVec N 0 + vPlusVec N 1).re -
            ((1 : ℂ) - eigPlus (eps N) ^ t).im * (vPlusVec N 0 + vPlusVec N 1).im := by
        rw [← Complex.add_re, ← mul_add, Complex.mul_re]
      have hs2_ne := hs2_pos.ne'
      have hsq_id : 4 * (eps N / (2 * √2)) - 2 * (ξ * eps N) * (1 / √2) = √2 * (1 - ξ) * eps N := by
        field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      linear_combination 2 * hre + hsq_id
    have he3_le : ε ^ 3 ≤ (1 / 4) * ε ^ 2 := by
      rw [show ε ^ 3 = ε ^ 2 * ε by ring]
      exact (mul_le_mul_of_nonneg_left hε_le4 (sq_nonneg ε)).trans (by ring_nf; rfl)
    change |d0| ≤ 12 * ε ^ 3 at hv0_sum; change |dr| ≤ 6 * ε ^ 3 at hvp_re_sum
    change |di| ≤ 80 * ε ^ 2 at hvp_im_sum
    have hp1 : |X1| ≤ 6 * ε ^ 2 := (abs_mul_le hz_pow
      (hv0_sum.trans (by linarith : 12 * ε ^ 3 ≤ 3 * ε ^ 2))).trans (by ring_nf; rfl)
    have hp2 : |X2| ≤ 30 * ε ^ 2 := by
      have ha := (abs_mul_le hre_abs (hvp_re_sum.trans (by linarith : 6 * ε ^ 3 ≤ 2 * ε ^ 2))).trans
        (by ring_nf; rfl)
      have hed : |ε / (2 * √2)| ≤ ε := by
        rw [abs_of_pos (by positivity)]; exact div_le_self hεpos.le (by linarith)
      have hb := (abs_mul_le (A := 11 * ε) (B := ε) hre_err hed).trans (by ring_nf; rfl)
      dsimp [X2]; linarith [abs_two_mul_le (abs_add_le (u.re * dr) ((u.re - 2) * (ε / (2 * √2))))]
    have hp3 : |X3| ≤ 976 * ε ^ 2 := by
      have ha : |u.im * di| ≤ 420 * ε ^ 2 := (abs_mul_le him_abs hvp_im_sum).trans
        (by linarith [show (21 * ε) * (80 * ε ^ 2) = 1680 * ε ^ 3 by ring])
      have hid : |1 / √2| ≤ 1 := by
        rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ hs2_ge1 hs2_pos.le
      have hb := (abs_mul_le (A := 68 * ε ^ 2) (B := 1) him_err hid).trans (by ring_nf; rfl)
      dsimp [X3]; linarith [abs_two_mul_le (abs_add_le (u.im * di) ((u.im - ξ * ε) * (1 / √2)))]
    rw [hdecomp]; linarith [abs_sub (X1 + X2) X3, abs_add_le X1 X2, sq_nonneg ε]
  · set sN2 := √(((N : ℝ) - 1) / 2); have hsN2_nn : 0 ≤ sN2 := Real.sqrt_nonneg _
    have hsN2_le_sN : sN2 ≤ sN := Real.sqrt_le_sqrt (by linarith)
    have hε_sN2_le1 : ε * sN2 ≤ 1 := by
      have hsq : (ε * sN2) ^ 2 ≤ 1 := by
        rw [mul_pow, show ε = eps N by rfl, eps_sq (by omega), Real.sq_sqrt (by linarith),
          div_mul_div_comm, div_le_one (by linarith)]; linarith
      have hp := mul_nonneg hεpos.le hsN2_nn; nlinarith only [hsq, hp]
    have hv2_re : |(vPlusVec N 2).re| ≤ 3 * ε := by
      have ht0 := alphaInf_sub_alphaVec_spectral (by omega : 4 ≤ N) 0 2
      rw [← vZeroVec_def, ← vPlusVec_def] at ht0
      simp only [alphaVec_zero_time, pow_zero, one_mul, Pi.sub_apply, Pi.zero_apply,
        sub_zero, alphaInf_two] at ht0
      have hv02 : |(vZeroVec N 2).re| ≤ 6 * ε := (Complex.abs_re_le_norm _).trans (hv0_norm 2)
      rw [show (vPlusVec N 2).re = -((vZeroVec N 2).re / 2) by linarith,
        abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hv2_im : |(vPlusVec N 2).im - sN2| ≤ 35 := by
      simpa [vPlusLead_two, sN2] using
        (Complex.abs_im_le_norm (vPlusVec N 2 - vPlusLead N 2)).trans (hvp_lead 2)
    set Y1 := (1 - eigZero ε ^ t) * (vZeroVec N 2).re; set Y2 := 2 * (u.re * (vPlusVec N 2).re)
    set Y3 := 2 * (u.im * ((vPlusVec N 2).im - sN2) + (u.im - ξ * ε) * sN2)
    set Y4 := 2 * (ξ * (ε * sN2))
    have hdecomp : alphaVec N t 2 = Y1 + Y2 - Y3 - Y4 := by
      rw [alphaVec_spectral (by omega) t 2, Complex.mul_re]; dsimp [Y1, Y2, Y3, Y4, u, ε]; ring
    have hp1 : |Y1| ≤ 12 * ε := (abs_mul_le (A := 2) (B := 6 * ε) hz_pow
      ((Complex.abs_re_le_norm _).trans (hv0_norm 2))).trans (by ring_nf; rfl)
    have hp2 : |Y2| ≤ 12 * ε := by dsimp [Y2]; linarith [abs_two_mul_le (abs_mul_le hre_abs hv2_re)]
    have hp3 : |Y3| ≤ 1742 * ε := by
      have ha := (abs_mul_le (A := 21 * ε) (B := 35) him_abs hv2_im).trans (by ring_nf; rfl)
      have hb : |(u.im - ξ * ε) * sN2| ≤ 136 * ε := by
        have hm := abs_mul_le (A := 68 * ε ^ 2) (B := sN) him_err
          (by rw [abs_of_nonneg hsN2_nn]; exact hsN2_le_sN)
        linarith [mul_le_mul_of_nonneg_left hε_sN_le2 (by positivity : 0 ≤ 68 * ε),
          show (68 * ε ^ 2) * sN = (68 * ε) * (ε * sN) by ring]
      dsimp [Y3]; linarith [abs_two_mul_le
        (abs_add_le (u.im * ((vPlusVec N 2).im - sN2)) ((u.im - ξ * ε) * sN2))]
    have hp4 : |Y4| ≤ 2 * |ξ| := by
      dsimp [Y4]; refine abs_two_mul_le (A := |ξ|) ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hεpos.le hsN2_nn)]
      exact mul_le_of_le_one_right (abs_nonneg _) hε_sN2_le1
    rw [hdecomp]; linarith [abs_sub (Y1 + Y2 - Y3) Y4, abs_sub (Y1 + Y2) Y3, abs_add_le Y1 Y2]

private lemma peakTime_phase_gap {N : ℕ} (hN : 20000000000 ≤ N) :
    eps N ≤ 1 / 100000 ∧ 0 < √((N : ℝ) - 1) ∧
      Real.pi - 2 * eps N < (peakTime N : ℝ) * eps N ∧ (peakTime N : ℝ) * eps N ≤ Real.pi ∧
      0 ≤ (Real.pi - (peakTime N : ℝ) * eps N) / eps N ∧
      (Real.pi - (peakTime N : ℝ) * eps N) / eps N < 2 := by
  have hεpos : 0 < eps N := eps_pos (by omega)
  have hNB : (20000000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hε2 : (eps N) ^ 2 ≤ (1 / 100000) ^ 2 := by
    rw [eps_sq (by omega), div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hpt_lo, hpt_hi⟩ := peakTime_bounds N
  have hprod_1 := sqrt_half_mul_eps (N := N) (by omega)
  have htε_lo : Real.pi - 2 * eps N < (peakTime N : ℝ) * eps N := by
    linarith [mul_lt_mul_of_pos_right hpt_lo hεpos,
      show (Real.pi * √((N : ℝ) / 2) - 2) * eps N = Real.pi - 2 * eps N by
        linear_combination Real.pi * hprod_1]
  have htε_hi : (peakTime N : ℝ) * eps N ≤ Real.pi := by
    linarith [mul_le_mul_of_nonneg_right hpt_hi hεpos.le,
      show Real.pi * √((N : ℝ) / 2) * eps N = Real.pi by rw [mul_assoc, hprod_1, mul_one]]
  exact ⟨by nlinarith only [hεpos, hε2], Real.sqrt_pos.mpr (by linarith), htε_lo, htε_hi,
    div_nonneg (by linarith) hεpos.le, (div_lt_iff₀ hεpos).mpr (by linarith)⟩

/-- At the even peak time `peakTime N`, the marked-vertex finding probability strictly exceeds
`1 / 2` for all sufficiently large graph sizes `N`. -/
theorem findingProb_peak_gt_half :
    ∀ᶠ N in Filter.atTop, ∀ uStar : Fin N,
      1 / 2 < findingProb N uStar (peakTime N) uStar := by
  filter_upwards [eventually_ge_atTop 20000000000] with N hN uStar
  set ε := eps N; set sN := √((N : ℝ) - 1); set t := peakTime N
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  obtain ⟨hε_small, hsN_pos, htε_lo, htε_hi, hs0, hs2⟩ := peakTime_phase_gap hN
  set s := (Real.pi - (t : ℝ) * ε) / ε
  have hθ : (t : ℝ) * ε = Real.pi + (-s) * ε := by
    dsimp [s]; have hne : ε ≠ 0 := hεpos.ne'; field_simp; ring
  have hξ_le : |-s| ≤ 4 := by rw [abs_neg, abs_of_nonneg hs0]; linarith
  obtain ⟨hb_diff, hb_sum, hb_2⟩ := alphaVec_near_pi_approx (by omega) hθ hξ_le
  have ht_pos : 1 ≤ t := by
    by_contra h0; have hz : t = 0 := by omega
    change Real.pi - 2 * ε < (t : ℝ) * ε at htε_lo; rw [hz, Nat.cast_zero, zero_mul] at htε_lo
    linarith [Real.pi_gt_three]
  obtain ⟨hs2_pos, hs2_ge1, hs2_le2, hs2_sq⟩ := sqrt_two_facts
  have hz_even : |-(1 - eigZero ε ^ t) * (ε / √2)| ≤ 2 * ε ^ 2 := by
    have ht_eq : eigZero ε ^ t = (-eigZero ε) ^ t := by
      dsimp [t]; rw [peakTime_def, pow_mul, pow_mul, neg_sq]
    obtain ⟨h1m_nn, h1m_ub⟩ := neg_eigZero_pow_gap hε0 hε1 t; rw [← ht_eq] at h1m_nn h1m_ub
    have h1m_hi : |1 - eigZero ε ^ t| ≤ 2 * ε := by
      rw [abs_of_nonneg h1m_nn]; change (t : ℝ) * ε ≤ Real.pi at htε_hi
      linarith [mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : (t : ℝ) * ε ≤ 4)
        (by positivity : 0 ≤ ε / 2), show (t : ℝ) * (ε ^ 2 / 2) = ((t : ℝ) * ε) * (ε / 2) by ring]
    have hed : |ε / √2| ≤ ε := by
      rw [abs_of_pos (div_pos hεpos hs2_pos)]; exact div_le_self hεpos.le hs2_ge1
    rw [neg_mul, abs_neg]
    exact (abs_mul_le (A := 2 * ε) (B := ε) h1m_hi hed).trans (by ring_nf; rfl)
  have hesN_lo : √2 - ε ≤ ε * sN := by
    have hsq : ε * sN = √(2 - ε ^ 2) := by
      calc ε * sN = √(ε ^ 2) * √((N : ℝ) - 1) := by rw [Real.sqrt_sq hεpos.le]
        _ = √(ε ^ 2 * ((N : ℝ) - 1)) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = √(2 - ε ^ 2) := by
            congr 1; rw [show ε = eps N by rfl, eps_sq (by omega)]
            have hNpos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N)); field_simp
    rw [hsq]; refine Real.le_sqrt_of_sq_le ?_
    have hm : ε * ε ≤ ε * √2 := mul_le_mul_of_nonneg_left (by linarith) hεpos.le
    linarith [show (√2 - ε) ^ 2 = √2 * √2 - 2 * (ε * √2) + ε * ε by ring,
      show ε ^ 2 = ε * ε by ring]
  set D01 := alphaVec N t 0 - alphaVec N t 1; set S01 := alphaVec N t 0 + alphaVec N t 1
  change |D01 / sN - 4| ≤ 1020 * ε at hb_diff; change ε ≤ 1 / 100000 at hε_small
  change 0 < sN at hsN_pos
  have hεD_lo : 4 * √2 - 1 / 20 ≤ ε * D01 := by
    have hD_rat : 4 - 1 / 50 ≤ D01 / sN := by linarith [(abs_le.mp hb_diff).1]
    have hm := mul_le_mul hD_rat hesN_lo (by linarith) (by linarith)
    rw [show (D01 / sN) * (ε * sN) = ε * D01 by have hne : sN ≠ 0 := hsN_pos.ne'; field_simp] at hm
    linarith [show (4 - 1 / 50) * (√2 - ε) = 4 * √2 - (1 / 50) * √2 - (199 / 50) * ε by ring]
  have hS_div_lo : √2 * (1 + s) - 1 / 5 ≤ S01 / ε := by
    have hb' := (abs_le.mp hb_sum).1; rw [show 1 - -s = 1 + s by ring] at hb'
    rw [le_div_iff₀ hεpos]
    have h1102 : 1102 * ε ^ 2 ≤ (1 / 5) * ε := by
      rw [show 1102 * ε ^ 2 = (1102 * ε) * ε by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hεpos.le
    linarith [(abs_le.mp hz_even).1]
  have hprod_lo : 8 * (1 + s) - 2 ≤ D01 * S01 := by
    have hmul := mul_le_mul hεD_lo hS_div_lo (by linarith [mul_nonneg hs2_pos.le hs0]) (by linarith)
    rw [show (ε * D01) * (S01 / ε) = D01 * S01 by have hne : ε ≠ 0 := hεpos.ne'; field_simp] at hmul
    have hexp : (4 * √2 - 1 / 20) * (√2 * (1 + s) - 1 / 5) =
        8 * (1 + s) - (4 / 5) * √2 - (1 / 20) * (√2 * (1 + s)) + 1 / 100 := by
      linear_combination (4 * (1 + s)) * hs2_sq
    have hcs : √2 * (1 + s) ≤ 6 :=
      (mul_le_mul hs2_le2 (by linarith : 1 + s ≤ 3) (by linarith) zero_le_two).trans (by norm_num)
    linarith
  have ha2_sq_hi : (alphaVec N t 2) ^ 2 ≤ 4 * s ^ 2 + 2 := by
    rw [abs_neg, abs_of_nonneg hs0] at hb_2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |alphaVec N t 2| ≤ 2 * s + 1 / 5) 2
    rw [sq_abs] at hsq
    linarith [show (2 * s + 1 / 5) ^ 2 = 4 * s ^ 2 + (4 / 5) * s + 1 / 25 by ring]
  have hs_m1 : (s - 1) ^ 2 ≤ 1 := by nlinarith only [hs0, hs2]
  have hd_eq : (alphaVec N t 0) ^ 2 - (alphaVec N t 1) ^ 2 = D01 * S01 := by dsimp [D01, S01]; ring
  rw [findingProb_marked_eq (by omega) uStar t,
    lt_div_iff₀ (normSqVec_alphaVec_pos (by omega) uStar ht_pos), normSqVec_def]
  linarith [show 8 * (1 + s) - 2 - (4 * s ^ 2 + 2) = 8 - 4 * (s - 1) ^ 2 by ring]

/-- At the odd companion sequence `oddPeakTime N = peakTime N + 3`, the marked-vertex finding
probability lies strictly below `1 / 2` for all sufficiently large graph sizes `N`. -/
theorem findingProb_oddPeak_lt_half :
    ∀ᶠ N in Filter.atTop, ∀ uStar : Fin N,
      findingProb N uStar (oddPeakTime N) uStar < 1 / 2 := by
  filter_upwards [eventually_ge_atTop 20000000000] with N hN uStar
  set ε := eps N; set sN := √((N : ℝ) - 1)
  set k := ⌊(Real.pi / 2) * √((N : ℝ) / 2)⌋₊; set t := oddPeakTime N
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  obtain ⟨hε_small, hsN_pos, _, _, hs0, hs2⟩ := peakTime_phase_gap hN
  set s := (Real.pi - (peakTime N : ℝ) * ε) / ε; set ξ := 3 - s
  have hξ_gt1 : 1 < ξ := by dsimp [ξ]; linarith
  have hξ_abs : |ξ| ≤ 4 := by dsimp [ξ]; rw [abs_le]; constructor <;> linarith
  have hθ : (t : ℝ) * ε = Real.pi + ξ * ε := by
    dsimp [t, ξ, s]; rw [oddPeakTime_def, Nat.cast_add, Nat.cast_ofNat]
    have hne : ε ≠ 0 := hεpos.ne'; field_simp; ring
  obtain ⟨hb_diff, hb_sum, _⟩ := alphaVec_near_pi_approx (by omega) hθ hξ_abs
  have ht_pos : 1 ≤ t := by dsimp [t]; rw [oddPeakTime_def]; omega
  obtain ⟨hs2_pos, hs2_ge1, _, _⟩ := sqrt_two_facts
  have hz_odd : |-(1 - eigZero ε ^ t) * (ε / √2) - (-√2 * ε)| ≤ 4 * ε ^ 2 := by
    have ht_odd_pow : eigZero ε ^ t = -((-eigZero ε) ^ t) := by
      have ht_form : t = 2 * (k + 1) + 1 := by
        dsimp [t, k]; rw [oddPeakTime_def, peakTime_def]; omega
      have h2m : eigZero ε ^ (2 * (k + 1)) = (-eigZero ε) ^ (2 * (k + 1)) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [ht_form, pow_add, pow_one, h2m, pow_add, pow_one]; ring
    obtain ⟨h1m_ge0, h1m_ub⟩ := neg_eigZero_pow_gap hε0 hε1 t
    have htε_le7 : (t : ℝ) * ε ≤ 7 := by
      rw [hθ]; linarith [Real.pi_lt_four, (mul_le_mul (by dsimp [ξ]; linarith : ξ ≤ 3)
        (by linarith : ε ≤ 1) hεpos.le (by norm_num)).trans (by norm_num : (3 : ℝ) * 1 ≤ 3)]
    have h1m_le4ε : |(1 - eigZero ε ^ t) - 2| ≤ 4 * ε := by
      rw [ht_odd_pow, show 1 - -((-eigZero ε) ^ t) - 2 = -(1 - (-eigZero ε) ^ t) by ring,
        abs_neg, abs_of_nonneg h1m_ge0]
      linarith [mul_le_mul_of_nonneg_right htε_le7 (by positivity : 0 ≤ ε / 2),
        show (t : ℝ) * (ε ^ 2 / 2) = ((t : ℝ) * ε) * (ε / 2) by ring]
    have hid : -(1 - eigZero ε ^ t) * (ε / √2) - (-√2 * ε) =
        -((1 - eigZero ε ^ t) - 2) * (ε / √2) := by
      have hs2_ne := hs2_pos.ne'; field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hed : |ε / √2| ≤ ε := by
      rw [abs_of_pos (div_pos hεpos hs2_pos)]; exact div_le_self hεpos.le hs2_ge1
    rw [hid, neg_mul, abs_neg]
    exact (abs_mul_le (A := 4 * ε) (B := ε) h1m_le4ε hed).trans (by ring_nf; rfl)
  set D01 := alphaVec N t 0 - alphaVec N t 1; set S01 := alphaVec N t 0 + alphaVec N t 1
  change |D01 / sN - 4| ≤ 1020 * ε at hb_diff; change ε ≤ 1 / 100000 at hε_small
  change 0 < sN at hsN_pos
  have hD01_pos : 0 < D01 :=
    (div_pos_iff_of_pos_right hsN_pos).mp (by linarith [(abs_le.mp hb_diff).1])
  have hS01_neg : S01 < 0 := by
    have h1104 : 1104 * ε ^ 2 < √2 * ε := by
      rw [show 1104 * ε ^ 2 = (1104 * ε) * ε by ring]
      exact mul_lt_mul_of_pos_right (by linarith) hεpos
    linarith [(abs_le.mp hb_sum).2, (abs_le.mp hz_odd).2,
      mul_lt_mul_of_pos_left hξ_gt1 (mul_pos hs2_pos hεpos),
      show -√2 * ε + √2 * (1 - ξ) * ε = -√2 * ξ * ε by ring, show √2 * ε * ξ = √2 * ξ * ε by ring]
  rw [findingProb_marked_eq (by omega) uStar t,
    div_lt_iff₀ (normSqVec_alphaVec_pos (by omega) uStar ht_pos), normSqVec_def]
  linarith [mul_neg_of_pos_of_neg hD01_pos hS01_neg,
    show (alphaVec N t 0) ^ 2 - (alphaVec N t 1) ^ 2 = D01 * S01 by dsimp [D01, S01]; ring,
    sq_nonneg (alphaVec N t 2)]

end

end Papers.arxiv_2207_10633
