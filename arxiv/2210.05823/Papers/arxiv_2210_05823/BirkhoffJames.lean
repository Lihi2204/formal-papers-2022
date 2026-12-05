module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.AnalyticLp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Birkhoff--James Orthogonality, Norming Functionals, and Sphere Continuity on $\ell^p_A$

Section 2 (`\label{BJp}`, $p$-inner functions) and Section 4 Lemma 4.1 of Raymond Cheng and
Christopher Felder, *On Interpolation by Functions in
$\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.birkhoffTerm`: coordinate summand $|a|^{p - 2} \overline{a} b$.
* `Papers.arxiv_2210_05823.isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero`,
  `Papers.arxiv_2210_05823.LpAnalytic.isBirkhoffOrthogonal_iff_tsum_eq_zero`,
  `Papers.arxiv_2210_05823.LpAnalytic.isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero`:
  James's criterion on $\ell^p(\mathbb{N}, \mathbb{C})$ and $\ell^p_A$, and signed-power pairing
  characterization.
* `Papers.arxiv_2210_05823.LpAnalytic.isBirkhoffOrthogonal_add_right`,
  `Papers.arxiv_2210_05823.LpAnalytic.forall_isBirkhoffOrthogonal_submodule_iff`:
  right-linearity and nearest-point subspace characterization.
* `Papers.arxiv_2210_05823.normingDualVec`,
  `Papers.arxiv_2210_05823.LpAnalytic.normingDual`,
  `Papers.arxiv_2210_05823.LpAnalytic.eq_normingDual_of_norm_le_one_of_pairing_eq_norm`:
  canonical norming dual elements and uniqueness on $\ell^p$ and $\ell^p_A$.
* `Papers.arxiv_2210_05823.LpAnalytic.isPInner_iff_forall_pairing_shiftPow_eq_zero`,
  `Papers.arxiv_2210_05823.LpAnalytic.isPInner_monomial`: pairing characterization and monomial
  examples of $p$-inner functions.
* `Papers.arxiv_2210_05823.tendsto_normingDualVec_of_tendsto_unit`,
  `Papers.arxiv_2210_05823.LpAnalytic.tendsto_normingDual_of_tendsto_unit`:
  norm continuity of norming functionals on the unit sphere (Lemma 4.1).

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 2:
  `birkhoffTerm`, `LpAnalytic.isBirkhoffOrthogonal_iff_tsum_eq_zero`,
  `LpAnalytic.isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero`,
  `LpAnalytic.isBirkhoffOrthogonal_add_right`,
  `LpAnalytic.forall_isBirkhoffOrthogonal_submodule_iff`, `LpAnalytic.normingDual`,
  `LpAnalytic.eq_normingDual_of_norm_le_one_of_pairing_eq_norm`,
  `LpAnalytic.isPInner_iff_forall_pairing_shiftPow_eq_zero`, `LpAnalytic.isPInner_monomial`.
* `Cheng_Felder_Interpolation.tex`, Section 4 (`\label{onemoretool}`, Lemma 4.1):
  `tendsto_normingDualVec_of_tendsto_unit`, `LpAnalytic.tendsto_normingDual_of_tendsto_unit`,
  `LpAnalytic.tendsto_dualEquiv_normingDual_of_tendsto_unit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Coordinate Birkhoff--James Summands and Sequence-Level James Criterion -/

/-- Coordinate summand $|a|^{p - 2} \overline{a} b$ for James's Birkhoff--James orthogonality
criterion, interpreting $|0|^{p - 2} \cdot 0$ as `0`. -/
noncomputable def birkhoffTerm (p : ℝ) (a b : ℂ) : ℂ :=
  if a = 0 then 0 else ((‖a‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ a * b

theorem birkhoffTerm_def (p : ℝ) (a b : ℂ) : birkhoffTerm p a b =
    if a = 0 then 0 else ((‖a‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ a * b := by rfl

@[simp, grind =] theorem birkhoffTerm_zero_left (p : ℝ) (b : ℂ) : birkhoffTerm p 0 b = 0 := by
  simp [birkhoffTerm]

@[simp, grind =] theorem birkhoffTerm_zero_right (p : ℝ) (a : ℂ) : birkhoffTerm p a 0 = 0 := by
  simp [birkhoffTerm]

/-- Identification `birkhoffTerm p a b = signedPow a (p - 1) * b` for $p > 1$. -/
theorem birkhoffTerm_eq_signedPow_mul {p : ℝ} (_hp : 1 < p) (a b : ℂ) :
    birkhoffTerm p a b = signedPow a (p - 1) * b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rw [birkhoffTerm_def, ite_eq_right_iff.mpr (absurd · ha),
    signedPow_eq_norm_rpow_sub_one_mul_conj ha (p - 1),
    show p - 1 - 1 = p - 2 by ring]

private lemma birkhoffTerm_add_right (p : ℝ) (a b₁ b₂ : ℂ) :
    birkhoffTerm p a (b₁ + b₂) = birkhoffTerm p a b₁ + birkhoffTerm p a b₂ := by
  by_cases ha : a = 0 <;> simp [birkhoffTerm, ha, mul_add]

private lemma birkhoffTerm_sub_right (p : ℝ) (a b₁ b₂ : ℂ) :
    birkhoffTerm p a (b₁ - b₂) = birkhoffTerm p a b₁ - birkhoffTerm p a b₂ := by
  by_cases ha : a = 0 <;> simp [birkhoffTerm, ha, mul_sub]

private lemma birkhoffTerm_mul_right (p : ℝ) (a c b : ℂ) :
    birkhoffTerm p a (c * b) = c * birkhoffTerm p a b := by
  by_cases ha : a = 0; · simp [ha]
  simp only [birkhoffTerm, ha, ↓reduceIte]; ring

/-- For $1 < p$, the norm of `birkhoffTerm p a b` is `‖a‖ ^ (p - 1) * ‖b‖`. -/
theorem norm_birkhoffTerm {p : ℝ} (hp : 1 < p) (a b : ℂ) :
    ‖birkhoffTerm p a b‖ = ‖a‖ ^ (p - 1) * ‖b‖ := by
  rw [birkhoffTerm_eq_signedPow_mul hp, norm_mul, norm_signedPow (sub_pos.mpr hp)]

/-- For $1 < p$, evaluating `birkhoffTerm p a a` yields `((‖a‖ ^ p : ℝ) : ℂ)`. -/
theorem birkhoffTerm_self {p : ℝ} (hp : 1 < p) (a : ℂ) :
    birkhoffTerm p a a = ((‖a‖ ^ p : ℝ) : ℂ) := by
  rw [birkhoffTerm_eq_signedPow_mul hp, signedPow_mul_self (sub_pos.mpr hp), sub_add_cancel]

private noncomputable abbrev seqLp (p : ℝ) := lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)

private lemma summable_norm_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (x : seqLp p) :
    Summable (fun k ↦ ‖x k‖ ^ p) := by
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have h := (lp.memℓp x).summable (ht.symm ▸ zero_lt_one.trans hp); rwa [ht] at h

private lemma norm_rpow_eq_tsum_of_one_lt {p : ℝ} (hp : 1 < p) (x : seqLp p) :
    ‖x‖ ^ p = ∑' k : ℕ, ‖x k‖ ^ p := by
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have h := lp.norm_rpow_eq_tsum (ht.symm ▸ zero_lt_one.trans hp) x; rwa [ht] at h

private lemma summable_and_tsum_norm_birkhoffTerm_le {p : ℝ} (hp : 1 < p) (x y : seqLp p) :
    Summable (fun k : ℕ ↦ ‖birkhoffTerm p (x k) (y k)‖) ∧
      (∑' k : ℕ, ‖birkhoffTerm p (x k) (y k)‖) ≤ ‖x‖ ^ (p - 1) * ‖y‖ := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  have hx_sum : Summable (fun k : ℕ ↦ (‖x k‖ ^ (p - 1)) ^ p.conjExponent) :=
    (summable_norm_rpow_of_one_lt hp x).congr fun k ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq.symm
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ norm_nonneg _)
    hx_sum (summable_norm_rpow_of_one_lt hp y)
  rw [show (fun k : ℕ ↦ ‖birkhoffTerm p (x k) (y k)‖) = fun k : ℕ ↦ ‖x k‖ ^ (p - 1) * ‖y k‖ from
    funext fun k ↦ norm_birkhoffTerm hp (x k) (y k)]
  refine ⟨hsum, hle.trans_eq ?_⟩
  have htx : (∑' k : ℕ, (‖x k‖ ^ (p - 1)) ^ p.conjExponent) = ‖x‖ ^ p :=
    (tsum_congr fun k ↦ by rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]).trans
      (norm_rpow_eq_tsum_of_one_lt hp x).symm
  rw [htx, (norm_rpow_eq_tsum_of_one_lt hp y).symm, ← Real.rpow_mul (lp.norm_nonneg' x),
    mul_one_div, hpq.div_conj_eq_sub_one, ← Real.rpow_mul (lp.norm_nonneg' y),
    mul_one_div_cancel hpq.ne_zero, Real.rpow_one]

/-- For $1 < p < \infty$ and $x, y \in \ell^p(\mathbb{N}, \mathbb{C})$, the coordinatewise
Birkhoff--James series $\sum_{k=0}^\infty |x_k|^{p - 2} \overline{x_k} y_k$ is summable. -/
theorem summable_birkhoffTerm {p : ℝ} (hp : 1 < p) (x y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    Summable (fun k : ℕ ↦ birkhoffTerm p (x k) (y k)) :=
  (summable_and_tsum_norm_birkhoffTerm_le hp x y).1.of_norm

private lemma tsum_birkhoffTerm_self {p : ℝ} (hp : 1 < p) (x : seqLp p) :
    (∑' k : ℕ, birkhoffTerm p (x k) (x k)) = ((‖x‖ ^ p : ℝ) : ℂ) :=
  (tsum_congr fun k ↦ birkhoffTerm_self hp (x k)).trans <|
    (Complex.ofReal_tsum (fun k : ℕ ↦ ‖x k‖ ^ p)).symm.trans
      (congrArg Complex.ofReal (norm_rpow_eq_tsum_of_one_lt hp x).symm)

private lemma norm_sq_add_ofReal_mul (a b : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * b‖ ^ 2 = (a.re + t * b.re) ^ 2 + (a.im + t * b.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring

private lemma hasDerivAt_norm_sq_add_ofReal_mul (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ 2)
      (2 * (starRingEnd ℂ (a + (t : ℂ) * b) * b).re) t := by
  simp_rw [norm_sq_add_ofReal_mul]
  have hsq (u v : ℝ) : HasDerivAt (fun s : ℝ ↦ (u + s * v) ^ 2) (2 * (u + t * v) * v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add u
    simp_rw [sq]; exact (h1.mul h1).congr_deriv (by ring)
  refine ((hsq a.re b.re).add (hsq a.im b.im)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring

private lemma hasDerivAt_norm_rpow_add_ofReal_mul {p : ℝ} (hp : 1 < p) (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ p)
      (p * (birkhoffTerm p (a + (t : ℂ) * b) b).re) t := by
  set z : ℂ := a + (t : ℂ) * b
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, birkhoffTerm_zero_left, Complex.zero_re, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hval (h : ℝ) : ‖a + ((t + h : ℝ) : ℂ) * b‖ ^ p = |h| ^ p * ‖b‖ ^ p := by
      rw [(by simp only [z, Complex.ofReal_add]; ring :
          a + ((t + h : ℝ) : ℂ) * b = z + (h : ℂ) * b),
        hz, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg h) (norm_nonneg b)]
    have hval0 : ‖a + (t : ℂ) * b‖ ^ p = 0 := by
      change ‖z‖ ^ p = 0; rw [hz, _root_.norm_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
    have hcont : Continuous (fun h : ℝ ↦ |h| ^ (p - 1) * ‖b‖ ^ p) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le)).mul continuous_const
    have h0 : |(0 : ℝ)| ^ (p - 1) * ‖b‖ ^ p = 0 := by simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
    refine squeeze_zero_norm' ?_ ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [smul_eq_mul, hval, hval0, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) p),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg b) p), ← mul_assoc, ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr hh)]; ring_nf; rfl
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu := HasDerivAt.comp t
      (Real.hasDerivAt_rpow_const (x := ‖z‖ ^ 2) (p := p / 2) (Or.inl (sq_pos_of_pos hz_pos).ne'))
      (hasDerivAt_norm_sq_add_ofReal_mul a b t)
    rw [show ((fun x : ℝ ↦ x ^ (p / 2)) ∘ fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ 2) =
        fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ p from funext fun s ↦ by
      dsimp; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf] at hu
    refine hu.congr_deriv ?_
    rw [show (‖z‖ ^ 2) ^ (p / 2 - 1) = ‖z‖ ^ (p - 2) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz_pos.le]; ring_nf]
    simp only [birkhoffTerm, hz, ↓reduceIte, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring

private lemma tsum_re_birkhoffTerm_eq_zero_of_isBirkhoffOrthogonal {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {x w : seqLp p}
    (horth : NormedSpace.IsBirkhoffOrthogonal ℂ x w) :
    (∑' k : ℕ, (birkhoffTerm p (x k) (w k)).re) = 0 := by
  let z : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := lp.toNorm x + lp.toNorm w
  let zC : seqLp p := ⟨fun k ↦ (z k : ℂ), (lp.memℓp z).mono fun k ↦
    (Complex.norm_real (z k)).trans_le
      (Real.norm_of_nonneg (add_nonneg (norm_nonneg (x k)) (norm_nonneg (w k)))).le⟩
  let g : ℕ → ℝ → ℝ := fun k s ↦ ‖x k + (s : ℂ) * w k‖ ^ p
  let g' : ℕ → ℝ → ℝ := fun k s ↦ p * (birkhoffTerm p (x k + (s : ℂ) * w k) (w k)).re
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF_deriv : HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected
      ((summable_and_tsum_norm_birkhoffTerm_le hp zC w).1.mul_left p) isOpen_Ioo isPreconnected_Ioo
      (fun k s _ ↦ hasDerivAt_norm_rpow_add_ofReal_mul hp (x k) (w k) s)
      (fun k s hs ↦ by
        have hnorm_le : ‖x k + (s : ℂ) * w k‖ ≤ ‖zC k‖ := by
          have hzC : ‖zC k‖ = ‖x k‖ + ‖w k‖ := (Complex.norm_real (z k)).trans
            (Real.norm_of_nonneg (add_nonneg (norm_nonneg (x k)) (norm_nonneg (w k))))
          rw [hzC]; have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
          exact (norm_add_le _ _).trans <| by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            linarith [mul_le_of_le_one_left (norm_nonneg (w k)) hs1]
        calc ‖g' k s‖ = p * |(birkhoffTerm p (x k + (s : ℂ) * w k) (w k)).re| := by
              simp only [g', Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans hp)]
          _ ≤ p * ‖birkhoffTerm p (x k + (s : ℂ) * w k) (w k)‖ := by
              gcongr; exact Complex.abs_re_le_norm _
          _ ≤ p * (‖zC k‖ ^ (p - 1) * ‖w k‖) := by
              rw [norm_birkhoffTerm hp]
              have := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (sub_nonneg.mpr hp.le); gcongr
          _ = p * ‖birkhoffTerm p (zC k) (w k)‖ := by rw [← norm_birkhoffTerm hp])
      h0_mem (by simpa [g] using summable_norm_rpow_of_one_lt hp x) h0_mem
  have hmin : IsLocalMin (fun s : ℝ ↦ ∑' k : ℕ, g k s) 0 := Filter.Eventually.of_forall fun s ↦ by
    have heq (t : ℝ) : (∑' k : ℕ, g k t) = ‖x + (t : ℂ) • w‖ ^ p :=
      (norm_rpow_eq_tsum_of_one_lt hp (x + (t : ℂ) • w)).symm
    dsimp only; rw [heq 0, heq s]; simpa using Real.rpow_le_rpow (lp.norm_nonneg' x)
      (NormedSpace.isBirkhoffOrthogonal_def.mp horth (s : ℂ)) (zero_lt_one.trans hp).le
  have hzero : (∑' k : ℕ, g' k 0) = 0 := hmin.hasDerivAt_eq_zero hF_deriv
  rw [show (fun k : ℕ ↦ g' k 0) = fun k : ℕ ↦ p * (birkhoffTerm p (x k) (w k)).re from
    funext fun k ↦ by simp [g'], tsum_mul_left] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (zero_lt_one.trans hp).ne'

/-- **James's Birkhoff--James orthogonality criterion on $\ell^p(\mathbb{N}, \mathbb{C})$**:
for $1 < p < \infty$, $x$ is Birkhoff--James orthogonal to $y$ over $\mathbb{C}$ if and only if
$\sum_{k=0}^\infty |x_k|^{p - 2} \overline{x_k} y_k = 0$. -/
theorem isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {x y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} :
    NormedSpace.IsBirkhoffOrthogonal ℂ x y ↔ (∑' k : ℕ, birkhoffTerm p (x k) (y k)) = 0 := by
  constructor
  · intro horth
    have hsum := summable_birkhoffTerm hp x y
    refine Complex.ext ((Complex.re_tsum hsum).trans
      (tsum_re_birkhoffTerm_eq_zero_of_isBirkhoffOrthogonal hp horth)) ?_
    rw [Complex.im_tsum hsum, ← show (fun k : ℕ ↦
        (birkhoffTerm p (x k) (((-Complex.I) • y) k)).re) =
        fun k : ℕ ↦ (birkhoffTerm p (x k) (y k)).im from funext fun k ↦ by
      change (birkhoffTerm p (x k) ((-Complex.I) * y k)).re = _; rw [birkhoffTerm_mul_right]; simp]
    exact tsum_re_birkhoffTerm_eq_zero_of_isBirkhoffOrthogonal hp (horth.smul_right (-Complex.I))
  · intro htsum
    rcases eq_or_ne x 0 with rfl | hx; · exact NormedSpace.isBirkhoffOrthogonal_zero_left y
    refine NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
    have hx_pos := lt_of_le_of_ne (lp.norm_nonneg' x) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hx))
    have hlin : (∑' k : ℕ, birkhoffTerm p (x k) ((x + c • y) k)) = ((‖x‖ ^ p : ℝ) : ℂ) := by
      rw [show (fun k : ℕ ↦ birkhoffTerm p (x k) ((x + c • y) k)) =
          fun k : ℕ ↦ birkhoffTerm p (x k) (x k) + c * birkhoffTerm p (x k) (y k) from
        funext fun k ↦ by
          change birkhoffTerm p (x k) (x k + c * y k) = _
          rw [birkhoffTerm_add_right, birkhoffTerm_mul_right],
        (summable_birkhoffTerm hp x x).tsum_add ((summable_birkhoffTerm hp x y).mul_left c),
        tsum_mul_left, htsum, mul_zero, add_zero, tsum_birkhoffTerm_self hp x]
    have hle : ‖x‖ ^ p ≤ ‖x‖ ^ (p - 1) * ‖x + c • y‖ :=
      (by rw [hlin, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] :
        ‖x‖ ^ p = ‖∑' k : ℕ, birkhoffTerm p (x k) ((x + c • y) k)‖).trans_le <|
        (norm_tsum_le_tsum_norm
          (summable_and_tsum_norm_birkhoffTerm_le hp x (x + c • y)).1).trans
          (summable_and_tsum_norm_birkhoffTerm_le hp x (x + c • y)).2
    have hxp : ‖x‖ ^ p = ‖x‖ ^ (p - 1) * ‖x‖ := by
      rw [← Real.rpow_add_one hx_pos.ne' (p - 1)]; ring_nf
    exact le_of_mul_le_mul_left (hxp ▸ hle) (Real.rpow_pos_of_pos hx_pos _)

/-- For $1 < p < \infty$, Birkhoff--James orthogonality on $\ell^p(\mathbb{N}, \mathbb{C})$ is
additive in its second argument. -/
theorem isBirkhoffOrthogonal_lp_add_right {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {x y z : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} (hxy : NormedSpace.IsBirkhoffOrthogonal ℂ x y)
    (hxz : NormedSpace.IsBirkhoffOrthogonal ℂ x z) :
    NormedSpace.IsBirkhoffOrthogonal ℂ x (y + z) := by
  rw [isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero hp] at hxy hxz ⊢
  rw [show (fun k : ℕ ↦ birkhoffTerm p (x k) ((y + z) k)) =
      fun k : ℕ ↦ birkhoffTerm p (x k) (y k) + birkhoffTerm p (x k) (z k) from
    funext fun k ↦ birkhoffTerm_add_right p (x k) (y k) (z k),
    (summable_birkhoffTerm hp x y).tsum_add (summable_birkhoffTerm hp x z), hxy, hxz, add_zero]

/-! ### Norming Functionals and Unit-Sphere Continuity on $\ell^p(\mathbb{N}, \mathbb{C})$ -/

private lemma summable_and_norm_tsum_mul_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (f : seqLp p) (g : seqLp q) :
    Summable (fun k : ℕ ↦ f k * g k) ∧ ‖∑' k : ℕ, f k * g k‖ ≤ ‖f‖ * ‖g‖ := by
  have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
    rwa [ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg]
  have hsum : Summable (fun k : ℕ ↦ ‖f k * g k‖) :=
    (lp.summable_mul hpq' f g).congr fun k ↦ (norm_mul (f k) (g k)).symm
  exact ⟨hsum.of_norm, (norm_tsum_le_tsum_norm hsum).trans <|
    (tsum_congr fun k ↦ norm_mul (f k) (g k)).trans_le (lp.tsum_mul_le_mul_norm' hpq' f g)⟩

/-- **Uniqueness of norming functionals on $\ell^p(\mathbb{N}, \mathbb{C})$**: if $1 < p < \infty$
and $q$ are Hölder-conjugate exponents, $x \in \ell^p(\mathbb{N}, \mathbb{C})$ is nonzero, and
$g \in \ell^q(\mathbb{N}, \mathbb{C})$ satisfies $\|g\|_q \le 1$ and
$\sum_{k=0}^\infty x_k g_k = \|x\|_p$, then $g_k = \|x\|_p^{-(p - 1)} x_k^{\langle p - 1 \rangle}$
for every $k \in \mathbb{N}$. -/
theorem eq_of_norm_le_one_of_tsum_mul_eq_norm {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} (hx : x ≠ 0)
    {g : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)} (hg_norm : ‖g‖ ≤ 1)
    (hg_pair : (∑' k : ℕ, x k * g k) = (‖x‖ : ℂ)) (k : ℕ) :
    g k = (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1) := by
  have hx_pos := lt_of_le_of_ne (lp.norm_nonneg' x) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hx))
  have hxC_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  let y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := lp.single (ENNReal.ofReal p) k 1
  have hy_pair : (∑' j : ℕ, y j * g j) = g k := by
    rw [tsum_eq_single k]; · simp [y]
    intro j hj; simp [y, Pi.single_eq_of_ne hj]
  let c₀ : ℂ := g k / (‖x‖ : ℂ)
  let w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := y - c₀ • x
  have horth : NormedSpace.IsBirkhoffOrthogonal ℂ x w :=
    NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ by
      have hsy := (summable_and_norm_tsum_mul_le hpq y g).1
      have hsx := (summable_and_norm_tsum_mul_le hpq x g).1
      have hval : (∑' j : ℕ, (x + c • w) j * g j) = (‖x‖ : ℂ) := by
        rw [show (fun j : ℕ ↦ (x + c • w) j * g j) =
            fun j ↦ x j * g j + c * (y j * g j - c₀ * (x j * g j)) from funext fun j ↦ by
          simp only [w, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring,
          hsx.tsum_add ((hsy.sub (hsx.mul_left c₀)).mul_left c), tsum_mul_left,
          hsy.tsum_sub (hsx.mul_left c₀), tsum_mul_left, hg_pair, hy_pair]
        simp [c₀, div_mul_cancel₀ _ hxC_ne]
      exact (by rw [hval, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] :
        ‖x‖ = ‖∑' j : ℕ, (x + c • w) j * g j‖).trans_le <|
        (summable_and_norm_tsum_mul_le hpq (x + c • w) g).2.trans
          (mul_le_of_le_one_right (lp.norm_nonneg' _) hg_norm)
  have hw_tsum := (isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero hpq.lt).mp horth
  have hy_birk : (∑' j : ℕ, birkhoffTerm p (x j) (y j)) = birkhoffTerm p (x k) 1 := by
    rw [tsum_eq_single k]; · simp [y]
    intro j hj; simp [y, Pi.single_eq_of_ne hj]
  have hw_decomp : (∑' j : ℕ, birkhoffTerm p (x j) (w j)) =
      birkhoffTerm p (x k) 1 - c₀ * ((‖x‖ ^ p : ℝ) : ℂ) := by
    rw [show (fun j : ℕ ↦ birkhoffTerm p (x j) (w j)) =
        fun j ↦ birkhoffTerm p (x j) (y j) - c₀ * birkhoffTerm p (x j) (x j) from funext fun j ↦ by
      change birkhoffTerm p (x j) (y j - c₀ * x j) = _
      rw [birkhoffTerm_sub_right, birkhoffTerm_mul_right],
      (summable_birkhoffTerm hpq.lt x y).tsum_sub ((summable_birkhoffTerm hpq.lt x x).mul_left c₀),
      tsum_mul_left, hy_birk, tsum_birkhoffTerm_self hpq.lt x]
  have heq := (sub_eq_zero.mp (hw_decomp.symm.trans hw_tsum)).symm
  have hgk_mul : g k * ((‖x‖ ^ (p - 1) : ℝ) : ℂ) = birkhoffTerm p (x k) 1 := by
    rw [← show (‖x‖ ^ p : ℝ) / ‖x‖ = ‖x‖ ^ (p - 1) by
      rw [div_eq_iff hx_pos.ne', ← Real.rpow_add_one hx_pos.ne' (p - 1)]; ring_nf,
      Complex.ofReal_div]
    exact (by dsimp [c₀]; ring : g k * (((‖x‖ ^ p : ℝ) : ℂ) / (‖x‖ : ℂ)) =
      c₀ * ((‖x‖ ^ p : ℝ) : ℂ)).trans heq
  have hxp1_ne : ((‖x‖ ^ (p - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx_pos _).ne'
  rw [show g k = (g k * ((‖x‖ ^ (p - 1) : ℝ) : ℂ)) * (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) by
    rw [Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hxp1_ne, mul_one], hgk_mul, mul_comm,
    birkhoffTerm_eq_signedPow_mul hpq.lt, mul_one]

private lemma normingDualCoord_rpow_eq {p q : ℝ} (hpq : p.HolderConjugate q)
    {x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} (hx : 0 < ‖x‖) (k : ℕ) :
    ‖(((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1)‖ ^ q =
      (‖x‖ ^ p)⁻¹ * ‖x k‖ ^ p := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hx.le _)),
    norm_signedPow (sub_pos.mpr hpq.lt),
    Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg (norm_nonneg _) _),
    Real.inv_rpow (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]

/-- Coordinatewise $\ell^q$-membership for the canonical norming dual vector of
$x \in \ell^p(\mathbb{N}, \mathbb{C})$. -/
theorem memℓp_normingDualCoord {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    Memℓp (fun k : ℕ ↦ (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1))
      (ENNReal.ofReal q) := by
  rcases eq_or_ne x 0 with rfl | hx
  · convert zero_memℓp (E := fun _ : ℕ ↦ ℂ) (p := ENNReal.ofReal q) with k; simp
  · apply memℓp_gen; rw [ENNReal.toReal_ofReal hpq.symm.nonneg]
    have hx_pos := lt_of_le_of_ne (lp.norm_nonneg' x) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hx))
    exact ((summable_norm_rpow_of_one_lt hpq.lt x).mul_left (‖x‖ ^ p)⁻¹).congr fun k ↦
      (normingDualCoord_rpow_eq hpq hx_pos k).symm

/-- The canonical $\ell^q(\mathbb{N}, \mathbb{C})$ norming dual sequence associated to
$x \in \ell^p(\mathbb{N}, \mathbb{C})$ for Hölder-conjugate exponents $p, q \in (1, \infty)$. -/
noncomputable def normingDualVec {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
  ⟨fun k ↦ (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1),
    memℓp_normingDualCoord hpq x⟩

theorem normingDualVec_def {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    normingDualVec hpq x = ⟨fun k ↦ (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1),
      memℓp_normingDualCoord hpq x⟩ := by rfl

@[simp, grind =] theorem normingDualVec_apply {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (k : ℕ) :
    normingDualVec hpq x k = (((‖x‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (x k) (p - 1) := by rfl

@[simp, grind =] theorem normingDualVec_zero {p q : ℝ} (hpq : p.HolderConjugate q) :
    normingDualVec hpq (0 : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) = 0 := by
  ext k; simp [normingDualVec]

/-- For nonzero $x \in \ell^p(\mathbb{N}, \mathbb{C})$, `normingDualVec hpq x` has unit norm. -/
theorem norm_normingDualVec {p q : ℝ} (hpq : p.HolderConjugate q)
    {x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} (hx : x ≠ 0) : ‖normingDualVec hpq x‖ = 1 := by
  have hx_pos := lt_of_le_of_ne (lp.norm_nonneg' x) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hx))
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hpq.symm.nonneg]; exact hpq.symm.pos
  rw [lp.norm_eq_tsum_rpow hq_pos, ENNReal.toReal_ofReal hpq.symm.nonneg,
    show (fun k : ℕ ↦ ‖normingDualVec hpq x k‖ ^ q) = fun k ↦ (‖x‖ ^ p)⁻¹ * ‖x k‖ ^ p from
      funext fun k ↦ normingDualCoord_rpow_eq hpq hx_pos k, tsum_mul_left,
    (norm_rpow_eq_tsum_of_one_lt hpq.lt x).symm,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hx_pos p).ne', Real.one_rpow]

/-- **Norm continuity of norming functionals on the unit sphere of $\ell^p(\mathbb{N},
\mathbb{C})$**: if unit vectors $v_n \in \ell^p(\mathbb{N}, \mathbb{C})$ converge in norm to $v_0$,
then $\|v_0\|_p = 1$ and `normingDualVec hpq (v n)` converges in norm to `normingDualVec hpq v₀`. -/
theorem tendsto_normingDualVec_of_tendsto_unit {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    {v : ℕ → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} {v₀ : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)}
    (hv_unit : ∀ n, ‖v n‖ = 1) (hv_lim : Tendsto v atTop (𝓝 v₀)) :
    ‖v₀‖ = 1 ∧ Tendsto (fun n ↦ normingDualVec hpq (v n)) atTop (𝓝 (normingDualVec hpq v₀)) := by
  have hv₀_unit : ‖v₀‖ = 1 := tendsto_nhds_unique hv_lim.norm (by simp [hv_unit])
  refine ⟨hv₀_unit, ?_⟩
  let u : ℕ → seqLp q := fun n ↦ normingDualVec hpq (v n)
  let u₀ : seqLp q := normingDualVec hpq v₀
  have hun_unit (n : ℕ) : ‖u n‖ = 1 :=
    norm_normingDualVec hpq fun h0 ↦ by have := hv_unit n; simp [h0] at this
  have hu₀_unit : ‖u₀‖ = 1 := norm_normingDualVec hpq fun h0 ↦ by simp [h0] at hv₀_unit
  have hu_coord (k : ℕ) : Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)) := by
    have hu_eq (w : seqLp p) (hw : ‖w‖ = 1) : normingDualVec hpq w k = signedPow (w k) (p - 1) := by
      rw [normingDualVec_apply, hw, Real.one_rpow, inv_one, Complex.ofReal_one, one_mul]
    simp_rw [show ∀ n, u n k = signedPow (v n k) (p - 1) from fun n ↦ hu_eq (v n) (hv_unit n),
      show u₀ k = signedPow (v₀ k) (p - 1) from hu_eq v₀ hv₀_unit]
    exact ((continuous_signedPow (sub_pos.mpr hpq.lt)).tendsto (v₀ k)).comp <|
      ((lp.lipschitzWith_one_eval (ENNReal.ofReal p) k).continuous.tendsto v₀).comp hv_lim
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := by rw [hq_toReal]; exact hpq.symm.pos
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  have hδq : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
  have hsum_u₀ : HasSum (fun k : ℕ ↦ ‖u₀ k‖ ^ q) 1 := by
    have h := lp.hasSum_norm hq_pos u₀; rwa [hq_toReal, hu₀_unit, Real.one_rpow] at h
  rw [HasSum, Metric.tendsto_nhds] at hsum_u₀
  obtain ⟨s, hs⟩ := (hsum_u₀ (δ ^ q) hδq).exists
  have hs_tail₀ : 1 - ∑ k ∈ s, ‖u₀ k‖ ^ q < δ ^ q := by
    rw [Real.dist_eq] at hs; linarith [abs_lt.mp hs]
  have hfin_norm : Tendsto (fun n ↦ ∑ k ∈ s, ‖u n k‖ ^ q) atTop (𝓝 (∑ k ∈ s, ‖u₀ k‖ ^ q)) :=
    tendsto_finsetSum s fun k _ ↦ (hu_coord k).norm.rpow_const (Or.inr hpq.symm.nonneg)
  have hfin_diff : Tendsto (fun n ↦ ∑ k ∈ s, ‖(u n - u₀) k‖ ^ q) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ s, (0 : ℝ) by simp]; exact tendsto_finsetSum s fun k _ ↦ by
      simpa [Real.zero_rpow hpq.symm.ne_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hu_coord k)).rpow_const (Or.inr hpq.symm.nonneg)
  let P : seqLp q → seqLp q := fun w ↦ ∑ k ∈ s, lp.single (ENNReal.ofReal q) k (w k)
  have htail_lt (w : seqLp q) (hw : ‖w‖ = 1) (ht : 1 - ∑ k ∈ s, ‖w k‖ ^ q < δ ^ q) :
      ‖w - P w‖ < δ := by
    rw [← Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hδ.le hpq.symm.pos]
    have hc := lp.norm_compl_sum_single hq_pos w s
    rw [hq_toReal, hw, Real.one_rpow] at hc; exact hc.trans_lt ht
  have htail₀ := htail_lt u₀ hu₀_unit hs_tail₀
  filter_upwards [(tendsto_const_nhds.sub hfin_norm).eventually (gt_mem_nhds hs_tail₀),
    hfin_diff.eventually (gt_mem_nhds hδq)] with n hn_tail hn_diff
  have htailn := htail_lt (u n) (hun_unit n) hn_tail
  have hhead_lt : ‖P (u n - u₀)‖ < δ := by
    rw [← Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hδ.le hpq.symm.pos]
    have hc := lp.norm_sum_single hq_pos (u n - u₀) s
    rw [hq_toReal] at hc; exact hc.trans_lt hn_diff
  have hsplit : u n - u₀ = P (u n - u₀) + (u n - P (u n)) - (u₀ - P u₀) := by
    rw [show P (u n - u₀) = P (u n) - P u₀ by
      simp only [P, lp.coeFn_sub, Pi.sub_apply, lp.single_sub, Finset.sum_sub_distrib]]; abel
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (lp.norm_nonneg' _)]
  have htri1 := norm_sub_le (P (u n - u₀) + (u n - P (u n))) (u₀ - P u₀)
  have htri2 := norm_add_le (P (u n - u₀)) (u n - P (u n))
  rw [← hsplit] at htri1; dsimp [δ] at *; linarith

/-! ### $\ell^p_A$ (`LpAnalytic`) James Criterion, Norming Functionals, and $p$-Inner Functions -/

namespace LpAnalytic

section OrthogonalityAndNorming

variable {p q : ℝ} [Fact (1 ≤ p)]

/-- **James's Birkhoff--James orthogonality theorem on $\ell^p_A$**:
for $1 < p < \infty$ and $f, g \in \ell^p_A$, $f \perp_p g$ if and only if
$\sum_{k=0}^\infty |f_k|^{p - 2} \overline{f_k} g_k = 0$. -/
theorem isBirkhoffOrthogonal_iff_tsum_eq_zero (hp : 1 < p) {f g : LpAnalytic p} :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      (∑' k : ℕ, birkhoffTerm p (f.coeff k) (g.coeff k)) = 0 := by
  rw [← (coeffEquiv p).isBirkhoffOrthogonal_iff,
    isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero hp]
  simp only [coeffEquiv_apply, toLp_apply]

/-- **Signed-power pairing criterion for $\perp_p$ on $\ell^p_A$**:
for Hölder-conjugate $1 < p, q < \infty$ and $f, g \in \ell^p_A$,
$f \perp_p g \iff \langle g, f^{\langle p - 1 \rangle} \rangle = 0$. -/
theorem isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {f g : LpAnalytic p} :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔ pairing g (f.dualSignedPow hpq) = 0 := by
  rw [isBirkhoffOrthogonal_iff_tsum_eq_zero hpq.lt, pairing_def]
  refine eq_iff_eq_cancel_right.mpr (tsum_congr fun k ↦ ?_)
  rw [dualSignedPow_coeff, birkhoffTerm_eq_signedPow_mul hpq.lt, mul_comm]

/-- Right-additivity of Birkhoff--James orthogonality on $\ell^p_A$ for $1 < p < \infty$. -/
theorem isBirkhoffOrthogonal_add_right (hp : 1 < p) {f g₁ g₂ : LpAnalytic p}
    (h₁ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₁)
    (h₂ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₂) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f (g₁ + g₂) := by
  rw [← (coeffEquiv p).isBirkhoffOrthogonal_iff] at h₁ h₂ ⊢
  rw [map_add]; exact isBirkhoffOrthogonal_lp_add_right hp h₁ h₂

/-- Subspace nearest-point characterization of Birkhoff--James orthogonality in $\ell^p_A$:
$f \perp_p g$ for all $g \in \mathscr{M}$ if and only if $\|f\|_p \le \|f + g\|_p$ for all
$g \in \mathscr{M}$. -/
theorem forall_isBirkhoffOrthogonal_submodule_iff (M : Submodule ℂ (LpAnalytic p))
    (f : LpAnalytic p) :
    (∀ g ∈ M, NormedSpace.IsBirkhoffOrthogonal ℂ f g) ↔ ∀ g ∈ M, ‖f‖ ≤ ‖f + g‖ :=
  ⟨fun h g hg ↦ by simpa using NormedSpace.isBirkhoffOrthogonal_def.mp (h g hg) 1,
    fun h g hg ↦ NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ h (c • g) (M.smul_mem c hg)⟩

/-- Canonical norming functional element $f^{\langle p - 1 \rangle} / \|f\|_p^{p - 1} \in \ell^q_A$
for $f \in \ell^p_A$ ($0$ at $f = 0$). -/
noncomputable def normingDual [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    LpAnalytic q :=
  ((‖f‖ ^ (p - 1))⁻¹ : ℝ) • f.dualSignedPow hpq

theorem normingDual_def [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    normingDual hpq f = ((‖f‖ ^ (p - 1))⁻¹ : ℝ) • f.dualSignedPow hpq := by rfl

@[simp, grind =] theorem normingDual_coeff [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (f : LpAnalytic p) (k : ℕ) :
    (normingDual hpq f).coeff k =
      (((‖f‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) * signedPow (f.coeff k) (p - 1) := by
  rw [normingDual_def]
  change ((((‖f‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) • f.dualSignedPow hpq).coeff k = _
  rw [coeff_smul, dualSignedPow_coeff]

@[simp] theorem toLp_normingDual [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    (normingDual hpq f).toLp = normingDualVec hpq f.toLp := by
  ext k; simp [norm_def]

@[simp] theorem normingDual_zero [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) :
    normingDual hpq (0 : LpAnalytic p) = 0 := by simp [normingDual_def]

/-- For nonzero $f \in \ell^p_A$, `normingDual hpq f` has unit norm in $\ell^q_A$. -/
theorem norm_normingDual [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {f : LpAnalytic p}
    (hf : f ≠ 0) : ‖normingDual hpq f‖ = 1 := by
  rw [norm_def, toLp_normingDual]
  exact norm_normingDualVec hpq fun h ↦ hf (toLp_injective (h.trans toLp_zero.symm))

/-- Self-pairing $\langle f, f^{\langle p - 1 \rangle} / \|f\|_p^{p - 1} \rangle = \|f\|_p$. -/
theorem pairing_self_normingDual [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    pairing f (normingDual hpq f) = (‖f‖ : ℂ) := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [normingDual_def]; change pairing f ((((‖f‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) • f.dualSignedPow hpq) = _
  rw [pairing_smul_right, pairing_self_dualSignedPow, ← ofReal_mul,
    ← Real.rpow_neg_one (‖f‖ ^ (p - 1)), ← Real.rpow_mul hf_pos.le,
    ← Real.rpow_add hf_pos]
  congr 1; rw [show (p - 1) * -1 + p = 1 by ring, Real.rpow_one]

/-- **Uniqueness of the norming functional in $\ell^q_A$**: if $f \in \ell^p_A \setminus \{0\}$
and $g \in \ell^q_A$ satisfies $\|g\|_q \le 1$ and $\langle f, g \rangle = \|f\|_p$, then
$g = f^{\langle p - 1 \rangle} / \|f\|_p^{p - 1}$. -/
theorem eq_normingDual_of_norm_le_one_of_pairing_eq_norm [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {f : LpAnalytic p} (hf : f ≠ 0) {g : LpAnalytic q}
    (hg_norm : ‖g‖ ≤ 1) (hg_pair : pairing f g = (‖f‖ : ℂ)) :
    g = normingDual hpq f := by
  refine ext_coeff fun k ↦ ?_
  have hf_lp : f.toLp ≠ 0 := fun h ↦ hf (toLp_injective (h.trans toLp_zero.symm))
  have hpair_lp : (∑' j : ℕ, f.toLp j * g.toLp j) = (‖f.toLp‖ : ℂ) := by
    simpa [pairing_def, norm_def] using hg_pair
  have hk := eq_of_norm_le_one_of_tsum_mul_eq_norm hpq hf_lp (by rwa [← norm_def]) hpair_lp k
  simpa [norm_def] using hk

/-- Signed-power pairing criterion for $p$-inner functions in $\ell^p_A$. -/
theorem isPInner_iff_forall_pairing_shiftPow_eq_zero [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    {f : LpAnalytic p} :
    IsPInner f ↔ f ≠ 0 ∧ ∀ k : ℕ, 0 < k → pairing (shiftPow k f) (f.dualSignedPow hpq) = 0 := by
  simp_rw [isPInner_iff, isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero hpq]

/-- Every nonzero monomial $c z^n$ ($c \ne 0$) is $p$-inner in $\ell^p_A$ for $1 < p < \infty$. -/
theorem isPInner_monomial (hp : 1 < p) (n : ℕ) {c : ℂ} (hc : c ≠ 0) :
    IsPInner (monomial p n c) := by
  rw [isPInner_iff]
  refine ⟨fun h ↦ hc (by simpa using congrArg (fun f : LpAnalytic p ↦ f.coeff n) h), fun k hk ↦ ?_⟩
  rw [isBirkhoffOrthogonal_iff_tsum_eq_zero hp]
  suffices h0 : ∀ m : ℕ, birkhoffTerm p ((monomial p n c).coeff m)
      ((shiftPow k (monomial p n c)).coeff m) = 0 by simp_rw [h0, tsum_zero]
  intro m; by_cases hmn : m = n
  · subst hmn; by_cases hkm : k ≤ m
    · simp [hkm, show m - k ≠ m by omega]
    · simp [hkm]
  · simp [hmn]

/-- **Lemma 4.1** on $\ell^p_A$: if unit vectors $v_n \in \ell^p_A$
converge in norm to $v \in \ell^p_A$, then $\|v\|_p = 1$ and their norming functionals
`normingDual hpq (v n)` converge in norm to `normingDual hpq v` in $\ell^q_A$. -/
theorem tendsto_normingDual_of_tendsto_unit [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    {v : ℕ → LpAnalytic p} {v₀ : LpAnalytic p} (hv_unit : ∀ n : ℕ, ‖v n‖ = 1)
    (hv_lim : Tendsto v atTop (𝓝 v₀)) :
    ‖v₀‖ = 1 ∧ Tendsto (fun n : ℕ ↦ normingDual hpq (v n)) atTop (𝓝 (normingDual hpq v₀)) := by
  have hlp_lim : Tendsto (fun n : ℕ ↦ coeffEquiv p (v n)) atTop (𝓝 (coeffEquiv p v₀)) :=
    ((coeffEquiv p).continuous.tendsto v₀).comp hv_lim
  obtain ⟨hv₀_norm, hdual_lim⟩ := tendsto_normingDualVec_of_tendsto_unit hpq
    (fun n ↦ by rw [LinearIsometryEquiv.norm_map, hv_unit n]) hlp_lim
  rw [LinearIsometryEquiv.norm_map] at hv₀_norm
  refine ⟨hv₀_norm, ?_⟩
  have hsymm := ((coeffEquiv q).symm.continuous.tendsto _).comp hdual_lim
  refine hsymm.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · dsimp only [Function.comp_def]
    rw [coeffEquiv_apply, ← toLp_normingDual, ← coeffEquiv_apply,
      LinearIsometryEquiv.symm_apply_apply]
  · rw [coeffEquiv_apply, ← toLp_normingDual, ← coeffEquiv_apply,
      LinearIsometryEquiv.symm_apply_apply]

/-- StrongDual formulation of Lemma 4.1: the norming functionals in
`StrongDual ℂ (LpAnalytic p)` converge in operator norm when unit vectors converge in norm. -/
theorem tendsto_dualEquiv_normingDual_of_tendsto_unit [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    {v : ℕ → LpAnalytic p} {v₀ : LpAnalytic p} (hv_unit : ∀ n : ℕ, ‖v n‖ = 1)
    (hv_lim : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n : ℕ ↦ dualEquiv hpq (normingDual hpq (v n))) atTop
      (𝓝 (dualEquiv hpq (normingDual hpq v₀))) :=
  ((dualEquiv hpq).continuous.tendsto _).comp
    (tendsto_normingDual_of_tendsto_unit hpq hv_unit hv_lim).2

end OrthogonalityAndNorming

end LpAnalytic

end Papers.arxiv_2210_05823

end
