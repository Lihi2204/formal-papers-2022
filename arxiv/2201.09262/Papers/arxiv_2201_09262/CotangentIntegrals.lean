module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09262.ClausenBeta

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Clausen Derivatives and Cotangent Integrals (`arXiv:2201.09262`, Section 2)

Formalization of the second half of Section 2 (`\label{Preliminaries}`,
`main.tex` lines 233–263) of Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`), proved under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2201_09262`.

## Main declarations

- **Clausen derivatives and cotangent-Clausen integrals**:
  `hasDerivAt_neg_clausen_one_two_mul`, `hasDerivAt_clausen_two_two_mul`,
  `hasDerivAt_clausen_succ_two_mul`, `intervalIntegrable_pow_mul_cot`,
  `integral_pow_mul_cot_pi_mul_unfactored`, `integral_pow_mul_cot_pi_mul`,
  `integral_pow_mul_cot_pi_div_two`
- **Boundary non-integrability**: `not_intervalIntegrable_cot_zero_pi_div_two`
- **Orr's complex polynomial cotangent integral**: `intervalIntegrable_eval_mul_cot_pi_div_two`,
  `eval_iterated_derivative_eq_iteratedDeriv`, `integral_eval_mul_cot_pi_div_two`,
  `integral_eval_mul_cot_pi_div_two_eq_iteratedDeriv`

## Source correspondence

`main.tex` (Section 2 `\label{Preliminaries}`, lines 233–263):
- `\label{Lemma_cot_integral}` (lines 235–242): `intervalIntegrable_pow_mul_cot`,
  `integral_pow_mul_cot_pi_mul_unfactored`, `integral_pow_mul_cot_pi_mul`.
- Unlabeled specialization at $z = 1 / 2$ (lines 246–251): `integral_pow_mul_cot_pi_div_two`.
- `\label{Lemma_Orr}` / `\label{Lemma}` (lines 256–263):
  `intervalIntegrable_eval_mul_cot_pi_div_two`, `eval_iterated_derivative_eq_iteratedDeriv`,
  `integral_eval_mul_cot_pi_div_two`, `integral_eval_mul_cot_pi_div_two_eq_iteratedDeriv`.

-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set
open scoped Topology

/-! ### 1. Derivatives of Clausen Functions and Cotangent-Clausen Integrals -/

section CotangentIntegral

private lemma norm_one_sub_exp_I_mul (t : ℝ) :
    ‖1 - Complex.exp (Complex.I * t)‖ = |2 * Real.sin (t / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * t)‖ ^ 2 = |2 * Real.sin (t / 2)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub, sq_abs]
    have hcos := Real.cos_two_mul (t / 2)
    have hsin := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos hsin
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * t)), abs_nonneg (2 * Real.sin (t / 2))]

private lemma sin_ne_zero_of_mem_Ioo_pi {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi)
    (hx0 : x ≠ 0) : Real.sin x ≠ 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1] : -x < Real.pi)
    rw [Real.sin_neg] at h; linarith
  · exact (hx0 rfl).elim
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos hx.2).ne'

/-- Derivative of $-\mathrm{Cl}_1(2t) = \log |2 \sin t|$ on $(-\pi, \pi) \setminus \{0\}$:
$\frac{d}{dt}[-\mathrm{Cl}_1(2t)]\big|_{t=x} = \cot x$. -/
theorem hasDerivAt_neg_clausen_one_two_mul {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi)
    (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -clausen 1 (2 * t)) (Real.cot x) x := by
  have hsin : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_pi hx hx0
  have hfun : (fun t : ℝ ↦ -clausen 1 (2 * t)) = fun t : ℝ ↦ Real.log (2 * Real.sin t) := by
    funext t; rw [clausen_one, neg_neg, show 2 * t / 2 = t by ring, Real.log_abs]
  rw [hfun, Real.cot_eq_cos_div_sin]
  refine (((Real.hasDerivAt_sin x).const_mul 2).log (mul_ne_zero two_ne_zero hsin)).congr_deriv ?_
  field_simp [hsin]

private lemma hasDerivAt_clausen_two_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (clausen 2) (clausen 1 θ) θ := by
  have hd := MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 hθ
  simp only [List.replicate_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at hd
  have hfun : clausen 2 =
      fun t : ℝ ↦ (MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * t))).im :=
    funext fun t ↦ by
      rw [clausen_add_two, Real.multipleClausen_of_even (by simp : Even ([2] : List ℕ).sum)]
  rw [hfun, clausen_one]
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd).congr_deriv ?_
  simp [Complex.mul_im, Complex.log_re, norm_one_sub_exp_I_mul]

/-- Derivative of $\mathrm{Cl}_2(2t)$ on $(-\pi, \pi) \setminus \{0\}$:
$\frac{d}{dt}[\mathrm{Cl}_2(2t)]\big|_{t=x} = 2\,\mathrm{Cl}_1(2x)$. -/
theorem hasDerivAt_clausen_two_two_mul {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi)
    (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ clausen 2 (2 * t)) (2 * clausen 1 (2 * x)) x := by
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hd_pos := hasDerivAt_clausen_two_pos (θ := -2 * x)
      ⟨by linarith, by linarith [hx.1]⟩
    have hfun : (fun t : ℝ ↦ clausen 2 (2 * t)) = fun t : ℝ ↦ -clausen 2 (-2 * t) := by
      funext t
      have h := clausen_neg 2 (2 * t)
      rw [show -(2 * t) = -2 * t by ring] at h
      linarith [show (-1 : ℝ) ^ 2 = 1 by norm_num]
    have hcl1 : clausen 1 (-2 * x) = clausen 1 (2 * x) := by
      have h := clausen_neg 1 (2 * x)
      rw [pow_one, show -(2 * x) = -2 * x by ring] at h
      linarith
    have hd_neg : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    rw [hfun]
    refine (hd_pos.comp x hd_neg).neg.congr_deriv ?_
    rw [hcl1]; ring
  · exact (hx0 rfl).elim
  · refine ((hasDerivAt_clausen_two_pos ⟨by linarith, by linarith [hx.2]⟩).comp x
      hd2).congr_deriv ?_
    ring

/-- Angular derivative of $\mathrm{Cl}_{k+1}(2t)$ for $k \ge 2$ and all $x \in \mathbb{R}$:
$\frac{d}{dt}[\mathrm{Cl}_{k+1}(2t)]\big|_{t=x} = 2 (-1)^{k-1} \mathrm{Cl}_k(2x)$. -/
theorem hasDerivAt_clausen_succ_two_mul {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ clausen (k + 1) (2 * t))
      (2 * (-1 : ℝ) ^ (k - 1) * clausen k (2 * x)) x := by
  have hd_poly := MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul hk 0 (2 * x)
  simp only [List.replicate_zero] at hd_poly
  have hd_outer :
      HasDerivAt (clausen (k + 1)) ((-1 : ℝ) ^ (k - 1) * clausen k (2 * x)) (2 * x) := by
    rw [funext (clausen_of_two_le (by omega) : ∀ θ, clausen (k + 1) θ = _), clausen_of_two_le hk]
    rcases Nat.even_or_odd k with he | ho
    · have hod1 : Odd [k + 1].sum := by rw [List.sum_singleton]; exact he.add_one
      have hod_sub : Odd (k - 1) := by obtain ⟨m, rfl⟩ := he; exact ⟨m - 1, by omega⟩
      rw [funext (Real.multipleClausen_of_odd hod1),
        Real.multipleClausen_of_even (by simpa using he), hod_sub.neg_one_pow]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (2 * x) hd_poly).congr_deriv
        (by simp [Complex.mul_re])
    · have hev1 : Even [k + 1].sum := by rw [List.sum_singleton]; exact ho.add_odd odd_one
      have hev_sub : Even (k - 1) := by obtain ⟨m, rfl⟩ := ho; exact ⟨m, by omega⟩
      rw [funext (Real.multipleClausen_of_even hev1),
        Real.multipleClausen_of_odd (by simpa using ho), hev_sub.neg_one_pow]
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (2 * x) hd_poly).congr_deriv
        (by simp [Complex.mul_im])
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  exact (hd_outer.comp x hd2).congr_deriv (by ring)

private lemma tendsto_div_sin_zero :
    Tendsto (fun x : ℝ ↦ x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
  have hsin := hasDerivAt_iff_tendsto_slope_zero.mp
    (by simpa only [Real.cos_zero] using Real.hasDerivAt_sin 0)
  simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul] at hsin
  simpa only [inv_div, inv_one] using
    (hsin.congr fun x ↦ (div_eq_inv_mul _ _).symm).inv₀ one_ne_zero

private noncomputable def mulCotExt (x : ℝ) : ℝ :=
  if x = 0 then 1 else x * Real.cot x

private lemma continuousOn_mulCotExt : ContinuousOn mulCotExt (Set.Ioo (-Real.pi) Real.pi) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hx0 : x = 0
  · subst hx0
    rw [continuousAt_iff_punctured_nhds, show mulCotExt 0 = 1 by simp [mulCotExt]]
    have hcos : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Real.cos_zero] using
        (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_div_sin_zero.mul hcos).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ by
        simp only [mulCotExt, ite_eq_right ht, Real.cot_eq_cos_div_sin]; ring)
  · have hsin : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_pi hx hx0
    have heq : mulCotExt =ᶠ[𝓝 x] fun t : ℝ ↦ t * (Real.cos t / Real.sin t) := by
      filter_upwards [eventually_ne_nhds hx0] with t ht
      simp [mulCotExt, ht, Real.cot_eq_cos_div_sin]
    exact ContinuousAt.congr
      (continuousAt_id.mul (Real.continuous_cos.continuousAt.div
        Real.continuous_sin.continuousAt hsin)) heq.symm

/-- For every integer $p \ge 1$ and $z \in (-1, 1)$, $x \mapsto x^p \cot x$ is interval integrable
on $[0, \pi z]$. -/
theorem intervalIntegrable_pow_mul_cot {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : |z| < 1) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.cot x) MeasureTheory.volume 0 (Real.pi * z) := by
  have hz_lt := abs_lt.mp hz
  have hsub : Set.uIcc 0 (Real.pi * z) ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦ by
    rcases le_total 0 (Real.pi * z) with h0 | h0
    · rw [Set.uIcc_of_le h0] at hx
      exact ⟨by linarith [Real.pi_pos, hx.1], hx.2.trans_lt (by nlinarith [Real.pi_pos, hz_lt.2])⟩
    · rw [Set.uIcc_of_ge h0] at hx
      exact ⟨(by nlinarith [Real.pi_pos, hz_lt.1] : -Real.pi < Real.pi * z).trans_le hx.1,
        by linarith [Real.pi_pos, hx.2]⟩
  have hint := ((continuousOn_pow (p - 1)).mul
    (continuousOn_mulCotExt.mono hsub)).intervalIntegrable (μ := volume)
  refine hint.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx0 : x ≠ 0)
  dsimp only [Pi.mul_apply, mulCotExt]
  rw [ite_eq_right hx0, ← mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega]

private lemma continuousOn_mul_clausen_one_two_mul :
    ContinuousOn (fun x : ℝ ↦ x * clausen 1 (2 * x)) (Set.Ioo (-Real.pi) Real.pi) := by
  let q : ℝ → ℝ := fun x ↦ if x = 0 then -(1 / 2) else -(x / (2 * Real.sin x))
  have hq_cont : ContinuousOn q (Set.Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx0 : x = 0
    · subst hx0
      rw [continuousAt_iff_punctured_nhds, show q 0 = -(1 / 2) by simp [q]]
      have h1 := (tendsto_div_sin_zero.const_mul (1 / 2 : ℝ)).neg
      rw [mul_one] at h1
      exact h1.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ by
        dsimp only [q]; rw [ite_eq_right ht]; ring)
    · have hsin : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_pi hx hx0
      have heq : q =ᶠ[𝓝 x] fun t : ℝ ↦ -(t / (2 * Real.sin t)) := by
        filter_upwards [eventually_ne_nhds hx0] with t ht; simp [q, ht]
      exact ContinuousAt.congr ((continuousAt_id.div (Real.continuous_sin.continuousAt.const_mul 2)
        (mul_ne_zero two_ne_zero hsin)).neg) heq.symm
  have hmullog : Continuous (fun x : ℝ ↦ (2 * Real.sin x) * Real.log (2 * Real.sin x)) :=
    Real.continuous_mul_log.comp (by fun_prop)
  refine (hq_cont.mul hmullog.continuousOn).congr fun x hx ↦ ?_
  dsimp only [Pi.mul_apply, q]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hsin : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_pi hx hx0
    rw [ite_eq_right hx0, clausen_one, show 2 * x / 2 = x by ring, Real.log_abs]
    field_simp [hsin]

private lemma continuous_clausen_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Continuous (clausen n) := by
  rw [funext (clausen_of_two_le hn)]
  have hpoly : Continuous fun θ : ℝ ↦
      MultipleZeta.multiplePolylog [n] (Complex.exp (Complex.I * θ)) :=
    (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one hn 0).comp_continuous
      (by fun_prop) fun θ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
  rcases Nat.even_or_odd n with he | ho
  · exact (Complex.continuous_im.comp hpoly).congr
      fun θ ↦ (Real.multipleClausen_of_even (by simpa using he) θ).symm
  · exact (Complex.continuous_re.comp hpoly).congr
      fun θ ↦ (Real.multipleClausen_of_odd (by simpa using ho) θ).symm

private noncomputable def cotClausenAntideriv (p : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
      (x ^ (p - k) / (2 : ℝ) ^ k) * clausen (k + 1) (2 * x)

private lemma cotClausenAntideriv_eq (p : ℕ) (x : ℝ) :
    cotClausenAntideriv p x =
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
          (x ^ (p - k) / (2 : ℝ) ^ k) * clausen (k + 1) (2 * x) := rfl

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_cotClausenAntideriv {p : ℕ} (hp : 1 ≤ p) :
    ContinuousOn (cotClausenAntideriv p) (Set.Ioo (-Real.pi) Real.pi) := by
  rw [show cotClausenAntideriv p = fun t : ℝ ↦
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
          (t ^ (p - k) / (2 : ℝ) ^ k) * clausen (k + 1) (2 * t) from
    funext (cotClausenAntideriv_eq p)]
  refine continuousOn_finset_sum_real _ fun k _ ↦ ?_
  rcases k.eq_zero_or_pos with rfl | hk_pos
  · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, one_mul,
      show (0 + 3) / 2 = 1 by decide, pow_one, tsub_zero, pow_zero, div_one]
    have heq : (fun t : ℝ ↦ (-1 : ℝ) * t ^ p * clausen 1 (2 * t)) =
        fun t : ℝ ↦ (-1 : ℝ) * t ^ (p - 1) * (t * clausen 1 (2 * t)) := by
      funext t; conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    rw [heq]
    exact (continuousOn_const.mul (continuousOn_pow (p - 1))).mul
      continuousOn_mul_clausen_one_two_mul
  · have hcl : Continuous fun t : ℝ ↦ clausen (k + 1) (2 * t) :=
      (continuous_clausen_of_two_le (by omega)).comp (by fun_prop)
    exact ((by fun_prop : Continuous fun t : ℝ ↦
      (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
        (t ^ (p - k) / (2 : ℝ) ^ k)).mul hcl).continuousOn

private lemma cotClausen_sign_step (j : ℕ) :
    (-1 : ℝ) ^ ((j + 4) / 2) * (-1 : ℝ) ^ j = -(-1 : ℝ) ^ ((j + 3) / 2) := by
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show (r + r + 4) / 2 = r + 2 by omega, show (r + r + 3) / 2 = r + 1 by omega,
      (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow, mul_one,
      show r + 2 = (r + 1) + 1 by omega, pow_succ (-1 : ℝ) (r + 1)]; ring
  · rw [show (2 * r + 1 + 4) / 2 = r + 2 by omega, show (2 * r + 1 + 3) / 2 = r + 2 by omega,
      (odd_two_mul_add_one r).neg_one_pow]; ring

private lemma hasDerivAt_cotClausenAntideriv {p : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    HasDerivAt (cotClausenAntideriv p) (x ^ p * Real.cot x) x := by
  let c : ℕ → ℝ := fun k ↦
    (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) / (2 : ℝ) ^ k
  have hc_step : ∀ j < p, c (j + 1) * (2 * (-1 : ℝ) ^ j) = -c j * ((p - j : ℕ) : ℝ) :=
    fun j _ ↦ by
      dsimp only [c]
      have hchR : (p.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (p.choose j : ℝ) * ((p - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq p j
      have hfac : (p.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) =
          (p.choose j : ℝ) * (j.factorial : ℝ) * ((p - j : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        linear_combination (j.factorial : ℝ) * hchR
      have h2 : (2 : ℝ) / (2 : ℝ) ^ (j + 1) = 1 / (2 : ℝ) ^ j := by
        rw [pow_succ]; have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2ne]
      calc
        (p.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * (-1 : ℝ) ^ ((j + 1 + 3) / 2) /
            (2 : ℝ) ^ (j + 1) * (2 * (-1 : ℝ) ^ j)
          = (p.choose j : ℝ) * (j.factorial : ℝ) * ((p - j : ℕ) : ℝ) *
              ((-1 : ℝ) ^ ((j + 4) / 2) * (-1 : ℝ) ^ j) * ((2 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
            rw [hfac, show j + 1 + 3 = j + 4 by omega]; ring
        _ = -((p.choose j : ℝ) * (j.factorial : ℝ) * (-1 : ℝ) ^ ((j + 3) / 2) / (2 : ℝ) ^ j) *
              ((p - j : ℕ) : ℝ) := by
            rw [cotClausen_sign_step j, h2]; ring
  have hterm_eq : cotClausenAntideriv p = fun t : ℝ ↦
      ∑ k ∈ Finset.range (p + 1), c k * t ^ (p - k) * clausen (k + 1) (2 * t) := by
    funext t; rw [cotClausenAntideriv_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; ring
  rw [hterm_eq]
  let A : ℕ → ℝ := fun k ↦ c k * ((p - k : ℕ) : ℝ) * x ^ (p - k - 1) * clausen (k + 1) (2 * x)
  let B : ℕ → ℝ := fun k ↦ if k = 0 then x ^ p * Real.cot x
    else c k * x ^ (p - k) * (2 * (-1 : ℝ) ^ (k - 1) * clausen k (2 * x))
  have hd_each : ∀ k ∈ Finset.range (p + 1),
      HasDerivAt (fun t : ℝ ↦ c k * t ^ (p - k) * clausen (k + 1) (2 * t)) (A k + B k) x := by
    intro k _; rcases k.eq_zero_or_pos with rfl | hk_pos
    · have hc0 : c 0 = -1 := by dsimp only [c]; norm_num
      rw [show (fun t : ℝ ↦ c 0 * t ^ (p - 0) * clausen (0 + 1) (2 * t)) =
        fun t : ℝ ↦ t ^ p * (-clausen 1 (2 * t)) by funext t; rw [hc0, tsub_zero, zero_add]; ring]
      refine ((hasDerivAt_pow p x).mul (hasDerivAt_neg_clausen_one_two_mul hx hx0)).congr_deriv ?_
      dsimp only [A, B]; simp only [hc0, tsub_zero, zero_add, ↓reduceIte]; ring
    · have hd_cl : HasDerivAt (fun t : ℝ ↦ clausen (k + 1) (2 * t))
          (2 * (-1 : ℝ) ^ (k - 1) * clausen k (2 * x)) x := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with rfl | hk2
        · simpa using hasDerivAt_clausen_two_two_mul hx hx0
        · exact hasDerivAt_clausen_succ_two_mul hk2 x
      refine (((hasDerivAt_pow (p - k) x).const_mul (c k)).mul hd_cl).congr_deriv ?_
      dsimp only [A, B]; rw [ite_eq_right hk_pos.ne']; ring
  refine (HasDerivAt.fun_sum hd_each).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (f := A),
    show A p = 0 by dsimp only [A]; simp, add_zero, Finset.sum_range_succ' (f := B)]
  have hcancel : (∑ j ∈ Finset.range p, B (j + 1)) = -∑ j ∈ Finset.range p, A j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [A, B]
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel,
      show p - j - 1 = p - (j + 1) by omega]
    linear_combination x ^ (p - (j + 1)) * clausen (j + 1) (2 * x) *
      hc_step j (Finset.mem_range.mp hj)
  rw [hcancel, show B 0 = x ^ p * Real.cot x by dsimp only [B]; simp]; ring

private lemma cotClausenAntideriv_zero {p : ℕ} (hp : 1 ≤ p) :
    cotClausenAntideriv p 0 =
      -(if p / 2 * 2 = p then
          (p.factorial : ℝ) * (-1 : ℝ) ^ (p / 2) / (2 : ℝ) ^ p * (riemannZeta (p + 1 : ℕ)).re
        else 0) := by
  rw [cotClausenAntideriv_eq, Finset.sum_range_succ]
  have hinit : (∑ k ∈ Finset.range p,
      (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
        ((0 : ℝ) ^ (p - k) / (2 : ℝ) ^ k) * clausen (k + 1) (2 * 0)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [zero_pow (show p - k ≠ 0 by have := Finset.mem_range.mp hk; omega)]
  rw [hinit, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_zero,
    clausen_zero_right]
  have h2 : 2 ≤ p + 1 := by omega
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left ⟨h2, ⟨m, by ring⟩⟩, show (m + m) / 2 = m by omega,
      ite_eq_left (by omega : m * 2 = m + m), show (m + m + 3) / 2 = m + 1 by omega,
      pow_succ (-1 : ℝ) m]; ring
  · have hno : ¬ Odd (2 * m + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨m + 1, by ring⟩
    rw [ite_eq_right (fun h ↦ hno h.2), ite_eq_right (by omega : ¬ (2 * m + 1) / 2 * 2 = _)]; ring

/-- Unfactored cotangent-Clausen integral identity: for every integer $p \ge 1$ and $z \in (-1, 1)$,
$$\int_0^{\pi z} x^p \cot x\,dx =
  \sum_{k=0}^p \binom{p}{k} k! (-1)^{\lfloor (k+3)/2 \rfloor} \frac{(\pi z)^{p-k}}{2^k}
    \mathrm{Cl}_{k+1}(2\pi z)
  + \delta_{\lfloor p/2 \rfloor, p/2} \frac{p! (-1)^{p/2}}{2^p} \mathrm{Re}\,\zeta(p + 1).$$ -/
theorem integral_pow_mul_cot_pi_mul_unfactored {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : |z| < 1) :
    ∫ x in (0 : ℝ)..(Real.pi * z), x ^ p * Real.cot x =
      (∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) *
          ((Real.pi * z) ^ (p - k) / (2 : ℝ) ^ k) * clausen (k + 1) (2 * Real.pi * z)) +
      (if p / 2 * 2 = p then
        (p.factorial : ℝ) * (-1 : ℝ) ^ (p / 2) / (2 : ℝ) ^ p * (riemannZeta (p + 1 : ℕ)).re
       else 0) := by
  have hz_lt := abs_lt.mp hz
  suffices hftc : ∫ x in (0 : ℝ)..(Real.pi * z), x ^ p * Real.cot x =
      cotClausenAntideriv p (Real.pi * z) - cotClausenAntideriv p 0 by
    rw [hftc, cotClausenAntideriv_zero hp, sub_neg_eq_add]
    congr 1; rw [cotClausenAntideriv_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc 2 Real.pi z]
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hle : Real.pi * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hz_neg.le
    have hsub : Set.Icc (Real.pi * z) 0 ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦
      ⟨(by nlinarith [Real.pi_pos, hz_lt.1] : -Real.pi < Real.pi * z).trans_le hx.1,
        hx.2.trans_lt Real.pi_pos⟩
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((continuousOn_cotClausenAntideriv hp).mono hsub)
        (fun x hx ↦ hasDerivAt_cotClausenAntideriv (hsub ⟨hx.1.le, hx.2.le⟩) hx.2.ne)
        (intervalIntegrable_pow_mul_cot hp hz).symm]; ring
  · simp
  · have hle : 0 ≤ Real.pi * z := mul_nonneg Real.pi_pos.le hz_pos.le
    have hsub : Set.Icc 0 (Real.pi * z) ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦
      ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le hx.1,
        hx.2.trans_lt (by nlinarith [Real.pi_pos, hz_lt.2])⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      ((continuousOn_cotClausenAntideriv hp).mono hsub)
      (fun x hx ↦ hasDerivAt_cotClausenAntideriv (hsub ⟨hx.1.le, hx.2.le⟩) hx.1.ne')
      (intervalIntegrable_pow_mul_cot hp hz)

/-- Factored cotangent-Clausen integral identity: for every integer $p \ge 1$ and $z \in (-1, 1)$
with $z \ne 0$,
$$\int_0^{\pi z} x^p \cot x\,dx =
  (\pi z)^p \sum_{k=0}^p \binom{p}{k} \frac{k! (-1)^{\lfloor (k+3)/2 \rfloor}}{(2\pi z)^k}
    \mathrm{Cl}_{k+1}(2\pi z)
  + \delta_{\lfloor p/2 \rfloor, p/2} \frac{p! (-1)^{p/2}}{2^p} \mathrm{Re}\,\zeta(p + 1).$$ -/
theorem integral_pow_mul_cot_pi_mul {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    ∫ x in (0 : ℝ)..(Real.pi * z), x ^ p * Real.cot x =
      (Real.pi * z) ^ p *
        (∑ k ∈ Finset.range (p + 1),
          (p.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ ((k + 3) / 2) /
            (2 * Real.pi * z) ^ k * clausen (k + 1) (2 * Real.pi * z)) +
      (if p / 2 * 2 = p then
        (p.factorial : ℝ) * (-1 : ℝ) ^ (p / 2) / (2 : ℝ) ^ p * (riemannZeta (p + 1 : ℕ)).re
       else 0) := by
  rw [integral_pow_mul_cot_pi_mul_unfactored hp hz, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpzk_ne : (Real.pi * z) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero Real.pi_ne_zero hz0)
  rw [show (2 * Real.pi * z) ^ k = (2 : ℝ) ^ k * (Real.pi * z) ^ k by
      rw [mul_assoc 2 Real.pi z, mul_pow],
    show (Real.pi * z) ^ p = (Real.pi * z) ^ (p - k) * (Real.pi * z) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkp]]
  field_simp [h2ne, hpzk_ne]

/-- The cotangent function $\cot x$ is not interval integrable on $[0, \pi / 2]$. -/
theorem not_intervalIntegrable_cot_zero_pi_div_two :
    ¬ IntervalIntegrable Real.cot MeasureTheory.volume 0 (Real.pi / 2) := by
  intro h
  have hsub : Set.uIcc 0 (Real.pi / 3) ⊆ Set.uIcc 0 (Real.pi / 2) := by
    rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have h3 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp (h.mono_set hsub)
  have hinv_half : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x⁻¹) (Set.Ioo 0 (Real.pi / 3)) := by
    refine h3.mono' (measurable_const.mul measurable_inv).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have hx_pos : 0 < x := hx.1
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, Real.pi_pos])
    have hcos_ge : 1 / 2 ≤ Real.cos x := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨hx_pos.le, by linarith [hx.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hx.2.le
    have h1 : ‖(1 / 2 : ℝ) * x⁻¹‖ = (1 / 2) / x := by
      rw [Real.norm_of_nonneg (by positivity)]; ring
    rw [h1, Real.cot_eq_cos_div_sin]
    exact (div_le_div_of_nonneg_left (by positivity) hsin_pos (Real.sin_le hx_pos.le)).trans
      (div_le_div_of_nonneg_right hcos_ge hsin_pos.le)
  have hinv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 (Real.pi / 3) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    exact (hinv_half.const_mul 2).congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hpi3_ne : (Real.pi / 3 : ℝ) ≠ 0 := by positivity
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h0 | hmem
  · exact hpi3_ne h0.symm
  · exact hmem Set.left_mem_uIcc

/-- Cotangent integral on $[0, \pi / 2]$ for $p \ge 1$:
$$\int_0^{\pi / 2} x^p \cot x\,dx =
  \left(\frac{\pi}{2}\right)^p \left(\log 2 + \sum_{k=1}^{\lfloor p / 2 \rfloor}
    \frac{p! (-1)^k (4^k - 1)}{(p - 2k)! (2\pi)^{2k}} \mathrm{Re}\,\zeta(2k + 1)\right)
  + \delta_{\lfloor p / 2 \rfloor, p / 2} \frac{p! (-1)^{p / 2} \mathrm{Re}\,\zeta(p + 1)}{2^p}.$$
-/
theorem integral_pow_mul_cot_pi_div_two {p : ℕ} (hp : 1 ≤ p) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ p * Real.cot x =
      (Real.pi / 2) ^ p *
        (Real.log 2 +
          ∑ k ∈ Finset.Icc 1 (p / 2),
            (p.factorial : ℝ) * (-1 : ℝ) ^ k * ((4 : ℝ) ^ k - 1) /
              (((p - 2 * k).factorial : ℝ) * (2 * Real.pi) ^ (2 * k)) *
                (riemannZeta (2 * k + 1 : ℕ)).re) +
      (if p / 2 * 2 = p then
        (p.factorial : ℝ) * (-1 : ℝ) ^ (p / 2) * (riemannZeta (p + 1 : ℕ)).re / (2 : ℝ) ^ p
       else 0) := by
  have h1 := integral_pow_mul_cot_pi_mul hp (z := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring] at h1
  rw [h1]
  congr 1
  · congr 1
    rw [Finset.sum_range_succ' (n := p)]
    have h0 : ((p.choose 0 : ℝ) * ((0 : ℕ).factorial : ℝ) * (-1 : ℝ) ^ ((0 + 3) / 2) /
        Real.pi ^ 0 * clausen (0 + 1) Real.pi) = Real.log 2 := by
      simp [clausen_one, Real.sin_pi_div_two]
    rw [h0, add_comm]
    congr 1
    let g : ℕ → ℝ := fun j ↦
      (p.choose j : ℝ) * (j.factorial : ℝ) * (-1 : ℝ) ^ ((j + 3) / 2) / Real.pi ^ j *
        clausen (j + 1) Real.pi
    change (∑ i ∈ Finset.range p, g (i + 1)) = _
    have hfilter : (∑ i ∈ Finset.range p, g (i + 1)) =
        ∑ i ∈ (Finset.range p).filter (fun i ↦ Even (i + 1)), g (i + 1) := by
      refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
      by_contra hnot
      rcases Nat.even_or_odd (i + 1) with he | ⟨m, hm⟩
      · exact hnot he
      · apply hne; dsimp only [g]
        rw [show i + 1 + 1 = 2 * (m + 1) by omega, clausen_two_mul_pi, mul_zero]
    rw [hfilter]
    refine Finset.sum_nbij (fun i ↦ (i + 1) / 2)
      (fun i hi ↦ by
        obtain ⟨hir, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hi
        have := Finset.mem_range.mp hir; rw [Finset.mem_Icc]; omega)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        obtain ⟨_, ⟨k₁, _⟩⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨_, ⟨k₂, _⟩⟩ := Finset.mem_filter.mp hi₂
        dsimp only at heq; omega)
      (fun k hk ↦ by
        obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
        exact ⟨2 * k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩,
          by dsimp only; omega⟩)
      (fun i hi ↦ ?_)
    obtain ⟨hir, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hi
    have hip : i < p := Finset.mem_range.mp hir
    have hk_eq : i + 1 = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have h2kp : 2 * k ≤ p := by omega
    rw [show (i + 1) / 2 = k by omega]; dsimp only [g]
    rw [hk_eq, clausen_two_mul_add_one_pi hk1]
    have hfac_ne : ((p - 2 * k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch : (p.choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) =
        (p.factorial : ℝ) / ((p - 2 * k).factorial : ℝ) :=
      (eq_div_iff hfac_ne).mpr (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2kp)
    have hsign : (-1 : ℝ) ^ ((2 * k + 3) / 2) = -(-1 : ℝ) ^ k := by
      rw [show (2 * k + 3) / 2 = k + 1 by omega, pow_succ (-1 : ℝ) k]; ring
    have h4pow : (4 : ℝ) ^ k * Real.pi ^ (2 * k) = (2 * Real.pi) ^ (2 * k) := by
      rw [mul_pow, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
    have hpi_ne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [hch, hsign, ← h4pow]
    field_simp [hfac_ne, hpi_ne, h4_ne]
  · split_ifs
    · ring
    · rfl

end CotangentIntegral

/-! ### 2. Orr's Polynomial Cotangent Integral -/

section OrrCotangentIntegral

private lemma intervalIntegrable_monomial_mul_cot_pi_div_two_complex {p : ℕ} (hp : 1 ≤ p) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ))
      MeasureTheory.volume 0 1 := by
  have hint := intervalIntegrable_pow_mul_cot hp (z := (1 / 2 : ℝ)) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring] at hint
  have hcomp := (hint.comp_mul_left (c := Real.pi / 2) eNorm_ne_top eNorm_ne_top).const_mul
    ((2 / Real.pi) ^ p)
  rw [zero_div, div_self (by positivity : (Real.pi / 2 : ℝ) ≠ 0)] at hcomp
  have hreal : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.cot (Real.pi * x / 2))
      MeasureTheory.volume 0 1 := hcomp.congr fun x _ ↦ by
    have hxp : (2 / Real.pi) ^ p * (Real.pi / 2 * x) ^ p = x ^ p := by
      rw [mul_pow, ← mul_assoc, ← mul_pow,
        show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], one_pow, one_mul]
    rw [← mul_assoc, hxp, show Real.pi / 2 * x = Real.pi * x / 2 by ring]
  have hC : IntervalIntegrable (fun x : ℝ ↦ ((x ^ p * Real.cot (Real.pi * x / 2) : ℝ) : ℂ))
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hreal).ofReal)
  exact hC.congr fun x _ ↦ by simp only [Complex.ofReal_mul, Complex.ofReal_pow]

private lemma poly_eq_sum_Icc_of_eval_zero {P : Polynomial ℂ} (hP : P.eval 0 = 0) :
    P = ∑ p ∈ Finset.Icc 1 P.natDegree, Polynomial.C (P.coeff p) * Polynomial.X ^ p := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_range_succ']
  have hc0 : P.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  rw [hc0, map_zero, zero_mul, add_zero]
  refine Finset.sum_nbij (· + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩)
    (fun i₁ _ i₂ _ h ↦ by dsimp only at h; omega)
    (fun p hp ↦ ⟨p - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
      by have := Finset.mem_Icc.mp hp; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- For every polynomial $P \in \mathbb{C}[x]$ with $P(0) = 0$, the function
$x \mapsto P(x) \cot(\pi x / 2)$ is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_eval_mul_cot_pi_div_two {P : Polynomial ℂ} (hP : P.eval 0 = 0) :
    IntervalIntegrable (fun x : ℝ ↦ P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ))
      MeasureTheory.volume 0 1 := by
  have hexp : (fun x : ℝ ↦ P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ)) =
      fun x : ℝ ↦ ∑ p ∈ Finset.Icc 1 P.natDegree,
        P.coeff p * ((x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ)) := by
    funext x
    conv_lhs => rw [poly_eq_sum_Icc_of_eval_zero hP]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_assoc]
  rw [hexp]
  exact (IntervalIntegrable.sum (Finset.Icc 1 P.natDegree) fun p hp ↦
    (intervalIntegrable_monomial_mul_cot_pi_div_two_complex
      (Finset.mem_Icc.mp hp).1).const_mul (P.coeff p)).congr fun x _ ↦
    Finset.sum_apply x _ _

/-- Algebraic-analytic derivative bridge for complex polynomials: for all $P \in \mathbb{C}[x]$,
$m \in \mathbb{N}$, and $z \in \mathbb{C}$, evaluating the $m$-th formal polynomial derivative
agrees with the $m$-th analytic derivative `iteratedDeriv m (fun w ↦ P.eval w) z`. -/
theorem eval_iterated_derivative_eq_iteratedDeriv (P : Polynomial ℂ) (m : ℕ) (z : ℂ) :
    (Polynomial.derivative^[m] P).eval z = iteratedDeriv m (fun w : ℂ ↦ P.eval w) z := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative P), iteratedDeriv_succ']
    have hderiv : (deriv fun w : ℂ ↦ P.eval w) =
        (fun w : ℂ ↦ (Polynomial.derivative P).eval w) := by
      ext w; exact (P.hasDerivAt w).deriv
    rw [hderiv]

private lemma integral_monomial_mul_cot_pi_div_two_complex {p D : ℕ} (hp : 1 ≤ p) (hpD : p ≤ D) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ) =
      2 * ((Polynomial.X ^ p : Polynomial ℂ).eval 1) * (Real.log 2 : ℂ) / (Real.pi : ℂ) +
      2 * (∑ k ∈ Finset.Icc 1 (D / 2),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] (Polynomial.X ^ p : Polynomial ℂ)).eval 1 *
          (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
            (Real.pi : ℂ) ^ (2 * k + 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (D / 2),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] (Polynomial.X ^ p : Polynomial ℂ)).eval 0 *
          riemannZeta (2 * k + 1 : ℕ) / (Real.pi : ℂ) ^ (2 * k + 1)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hreal_int : ∫ x in (0 : ℝ)..1, x ^ p * Real.cot (Real.pi * x / 2) =
      (2 / Real.pi) ^ (p + 1) * ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ p * Real.cot u := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u ^ p * Real.cot u) (by positivity : (Real.pi / 2 : ℝ) ≠ 0) (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul, inv_div] at hcomp
    have hcongr : ∫ x in (0 : ℝ)..1, x ^ p * Real.cot (Real.pi * x / 2) =
        (2 / Real.pi) ^ p *
          ∫ x in (0 : ℝ)..1, (Real.pi / 2 * x) ^ p * Real.cot (Real.pi / 2 * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hxp : (2 / Real.pi) ^ p * (Real.pi / 2 * x) ^ p = x ^ p := by
        rw [mul_pow, ← mul_assoc, ← mul_pow,
          show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [hpi], one_pow, one_mul]
      rw [← mul_assoc, hxp, show Real.pi / 2 * x = Real.pi * x / 2 by ring]
    rw [hcongr, hcomp, pow_succ, mul_assoc]
  have hlhs_cast : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ p * Real.cot (Real.pi * x / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  have hcancel : (2 / Real.pi) ^ (p + 1) * (Real.pi / 2) ^ p = 2 / Real.pi := by
    rw [pow_succ', mul_assoc, ← mul_pow,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [hpi], one_pow, mul_one]
  have hzeta_real : ∀ m : ℕ, 2 ≤ m →
      (((riemannZeta (m : ℕ)).re : ℝ) : ℂ) = riemannZeta (m : ℕ) := fun m hm ↦ by
    rw [← MultipleZeta.mzv_singleton_eq_riemannZeta_re hm,
      MultipleZeta.mzv_singleton_eq_riemannZeta hm]
  rw [hlhs_cast, hreal_int, integral_pow_mul_cot_pi_div_two hp, mul_add, ← mul_assoc,
    hcancel, mul_add, Complex.ofReal_add, Complex.ofReal_add]
  congr 1
  · congr 1
    · simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      push_cast; ring
    · rw [Complex.ofReal_mul, Complex.ofReal_sum]
      have hsub_sum : Finset.Icc 1 (p / 2) ⊆ Finset.Icc 1 (D / 2) :=
        Finset.Icc_subset_Icc_right (Nat.div_le_div_right hpD)
      have hvanish : ∀ k ∈ Finset.Icc 1 (D / 2), k ∉ Finset.Icc 1 (p / 2) →
          (-1 : ℂ) ^ k *
            (Polynomial.derivative^[2 * k] (Polynomial.X ^ p : Polynomial ℂ)).eval 1 *
              (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
                (Real.pi : ℂ) ^ (2 * k + 1) = 0 := fun k hk hnk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hgt : p < 2 * k := by by_contra hle; exact hnk (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
        rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
        simp
      rw [← Finset.sum_subset hsub_sum hvanish,
        show ((2 / Real.pi : ℝ) : ℂ) = 2 / (Real.pi : ℂ) by push_cast; rfl,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      have h2kp : 2 * k ≤ p := by omega
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
      have hfacC : ((p - 2 * k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdesc : (Nat.descFactorial p (2 * k) : ℂ) =
          (p.factorial : ℂ) / ((p - 2 * k).factorial : ℂ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, eq_div_iff hfacC]
        exact_mod_cast (by
          linear_combination Nat.choose_mul_factorial_mul_factorial h2kp :
            (2 * k).factorial * p.choose (2 * k) * (p - 2 * k).factorial = p.factorial)
      have hz := hzeta_real (2 * k + 1) (by omega)
      rw [hdesc, Complex.ofReal_mul, hz]
      push_cast
      have h2C : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [show (4 : ℂ) ^ k = (2 : ℂ) ^ (2 * k) by rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul],
        mul_pow (2 : ℂ) (Real.pi : ℂ) (2 * k), pow_succ (Real.pi : ℂ) (2 * k)]
      field_simp [hpiC, hfacC, h2C]
  · by_cases hev : p / 2 * 2 = p
    · rw [ite_eq_left hev]
      let k₀ : ℕ := p / 2
      have hp_eq : p = 2 * k₀ := by dsimp only [k₀]; omega
      have hk0_mem : k₀ ∈ Finset.Icc 1 (D / 2) := by
        rw [Finset.mem_Icc]; dsimp only [k₀]; omega
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ (h hk0_mem).elim)]
      · rw [hp_eq, Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
          Polynomial.eval_C, Nat.descFactorial_self, show 2 * k₀ / 2 = k₀ by omega]
        have hz := hzeta_real (2 * k₀ + 1) (by have := (Finset.mem_Icc.mp hk0_mem).1; omega)
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, hz]
        push_cast
        have h2C : (2 : ℂ) ^ (2 * k₀) ≠ 0 := pow_ne_zero _ two_ne_zero
        rw [div_pow (2 : ℂ) (Real.pi : ℂ) (2 * k₀ + 1), pow_succ (2 : ℂ) (2 * k₀)]
        field_simp [hpiC, h2C]
      · rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
        rcases lt_trichotomy (2 * k) p with hlt | _ | hgt
        · simp [zero_pow (show p - 2 * k ≠ 0 by omega)]
        · exfalso; apply hne; dsimp only [k₀]; omega
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
    · rw [ite_eq_right hev, mul_zero, Complex.ofReal_zero]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
      rcases lt_trichotomy (2 * k) p with hlt | _ | hgt
      · simp [zero_pow (show p - 2 * k ≠ 0 by omega)]
      · exfalso; apply hev; omega
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

/-- Orr's polynomial cotangent integral formula: for every $P \in \mathbb{C}[x]$ with $P(0) = 0$,
$$\int_0^1 P(x) \cot\left(\frac{\pi x}{2}\right) dx =
  2 P(1) \frac{\log 2}{\pi}
  + 2 \sum_{k=1}^{\lfloor (\mathrm{natDegree}\,P)/2 \rfloor}
      (-1)^k P^{(2k)}(1) \left(1 - \frac{1}{2^{2k}}\right) \frac{\zeta(2k + 1)}{\pi^{2k + 1}}
  + 2 \sum_{k=1}^{\lfloor (\mathrm{natDegree}\,P)/2 \rfloor}
      (-1)^k P^{(2k)}(0) \frac{\zeta(2k + 1)}{\pi^{2k + 1}},$$
where $P^{(2k)} = \mathrm{derivative}^{[2k]} P$. -/
theorem integral_eval_mul_cot_pi_div_two {P : Polynomial ℂ} (hP : P.eval 0 = 0) :
    ∫ x in (0 : ℝ)..1, P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ) =
      2 * P.eval 1 * (Real.log 2 : ℂ) / (Real.pi : ℂ) +
      2 * (∑ k ∈ Finset.Icc 1 (P.natDegree / 2),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 1 *
          (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
            (Real.pi : ℂ) ^ (2 * k + 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (P.natDegree / 2),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 0 *
          riemannZeta (2 * k + 1 : ℕ) / (Real.pi : ℂ) ^ (2 * k + 1)) := by
  let D := P.natDegree
  have hP_sum : P = ∑ p ∈ Finset.Icc 1 D, Polynomial.C (P.coeff p) * Polynomial.X ^ p :=
    poly_eq_sum_Icc_of_eval_zero hP
  have hLHS : ∫ x in (0 : ℝ)..1, P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ) =
      ∑ p ∈ Finset.Icc 1 D, P.coeff p *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ) := by
    have hfun : (fun x : ℝ ↦ P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ)) =
        fun x : ℝ ↦ ∑ p ∈ Finset.Icc 1 D,
          P.coeff p * ((x : ℂ) ^ p * (Real.cot (Real.pi * x / 2) : ℂ)) := by
      funext x; conv_lhs => rw [hP_sum]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_assoc]
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
    · exact fun p hp ↦ (intervalIntegrable_monomial_mul_cot_pi_div_two_complex
        (Finset.mem_Icc.mp hp).1).const_mul (P.coeff p)
  rw [hLHS, Finset.sum_congr rfl fun p hp ↦ by
      rw [integral_monomial_mul_cot_pi_div_two_complex (Finset.mem_Icc.mp hp).1
          (Finset.mem_Icc.mp hp).2,
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum],
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · conv_rhs => rw [hP_sum]
      rw [Polynomial.eval_finsetSum, mul_sum, sum_mul, sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [hP_sum]
      rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      rw [mul_sum, sum_mul, sum_mul, sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => rw [hP_sum]
    rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_sum, sum_mul, sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Analytic-derivative form of Orr's polynomial cotangent integral formula, stated with
`iteratedDeriv (2 * k) (fun z : ℂ ↦ P.eval z)` in place of `Polynomial.derivative^[2 * k] P`. -/
theorem integral_eval_mul_cot_pi_div_two_eq_iteratedDeriv {P : Polynomial ℂ} (hP : P.eval 0 = 0) :
    ∫ x in (0 : ℝ)..1, P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ) =
      2 * P.eval 1 * (Real.log 2 : ℂ) / (Real.pi : ℂ) +
      2 * (∑ k ∈ Finset.Icc 1 (P.natDegree / 2),
        (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (fun z : ℂ ↦ P.eval z) 1 *
          (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
            (Real.pi : ℂ) ^ (2 * k + 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (P.natDegree / 2),
        (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (fun z : ℂ ↦ P.eval z) 0 *
          riemannZeta (2 * k + 1 : ℕ) / (Real.pi : ℂ) ^ (2 * k + 1)) := by
  simp_rw [← eval_iterated_derivative_eq_iteratedDeriv]
  exact integral_eval_mul_cot_pi_div_two hP

end OrrCotangentIntegral

end Papers.arxiv_2201_09262
