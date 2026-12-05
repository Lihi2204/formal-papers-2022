module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.AlSalamChiharaGenerating
public import Papers.arxiv_2212_13601.ArikCoonAlphaSpace
public import Papers.arxiv_2212_13601.OrthogonalBasisCompleteness

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coherent-State Wave Functions and Generalized Bargmann Transform (Section 4)

Formalization of Proposition 3 and Theorem 1 (Eqs. (312)--(374)) of El Moize, Mouayn, and Ahbli
(`arXiv:2212.13601v1`):

1. **Coherent-state wave functions (Proposition 3, Eqs. (314)--(334))**:
   `waveFunction q α z x` and `waveFunction_eq_phi21` expressing $\vartheta_z^{q,\alpha}(x)$ in
   closed ${}_2\phi_1$ form when $x = \frac{2}{\sqrt{1-q}}\cos\theta$.
2. **Bargmann integral kernel (Eq. (370))**:
   `bargmannKernel q α z ξ`, generating-function expansion `hasSum_bargmannKernel`, and
   continuity `continuous_bargmannKernel` in $\xi \in \mathbb{R}$ for every $z \in \mathbb{C}_q$.
3. **Generalized $q$-deformed Bargmann transform (Theorem 1, Eqs. (357)--(374))**:
   the linear isometric isomorphism
   `bargmannTransform h : Lp ℂ 2 (orthogMeasure q α) ≃ₗᵢ[ℂ] ArikCoonAlphaSpace q α h`
   satisfying both the coherent-state inner product definition
   `bargmannTransform_eq_inner_coherentState` (Eq. (359)) and the integral representation
   `bargmannTransform_eq_integral` (Eq. (366)).

## Main declarations

* `Papers.arxiv_2212_13601.waveFunction`,
  `Papers.arxiv_2212_13601.waveFunction_eq_phi21`.
* `Papers.arxiv_2212_13601.bargmannKernel`,
  `Papers.arxiv_2212_13601.hasSum_bargmannKernel`,
  `Papers.arxiv_2212_13601.continuous_bargmannKernel`.
* `Papers.arxiv_2212_13601.bargmannTransform`,
  `Papers.arxiv_2212_13601.bargmannTransform_eq_inner_coherentState`,
  `Papers.arxiv_2212_13601.bargmannTransform_eq_integral`.
-/

public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Coherent-state wave functions (Proposition 3, Eqs. (314)--(334)) -/

section WaveFunction

/-- The $q$-deformed coherent-state wave function in the polynomial realization (Eq. (314)):
$\vartheta_z^{q,\alpha}(x) = (\mathcal{N}_{q,\alpha}(|z|^2))^{-1/2}
\sum_{n=0}^\infty \frac{\bar{z}^n}{\sqrt{x_n^{q,\alpha}!}}\,\varphi_n^{(q)}(x)$. -/
@[expose] noncomputable def waveFunction (q α : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)⁻¹ *
    ∑' n : ℕ, (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
      (polyBasis q α n x : ℂ)

theorem waveFunction_def (q α : ℝ) (z : ℂ) (x : ℝ) :
    waveFunction q α z x =
      ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)⁻¹ *
        ∑' n : ℕ, (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
          (polyBasis q α n x : ℂ) :=
  rfl

/-- **Proposition 3 (Wave function closed form, Eq. (331))**:
for $0 < q < 1$, $-1 < \alpha < q$, $z \in \mathbb{C}_q$, and $\theta \in \mathbb{R}$ with
$x = \frac{2}{\sqrt{1-q}}\cos\theta$,
$$\vartheta_z^{q,\alpha}(x) =
\frac{(\mathcal{N}_{q,\alpha}(|z|^2))^{-1/2}}{(\bar{z}\sqrt{1-q}\,e^{i\theta}; q)_\infty}
{}_2\phi_1\left(\begin{matrix}\sqrt{\alpha}\,e^{i\theta}, -\sqrt{\alpha}\,e^{i\theta} \\
-\alpha \end{matrix} \;\middle|\; q; \bar{z}\sqrt{1-q}\,e^{-i\theta}\right).$$ -/
theorem waveFunction_eq_phi21 {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q)
    (θ : ℝ) :
    waveFunction q α z (2 * Real.cos θ / Real.sqrt (1 - q)) =
      ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)⁻¹ *
        ((TauCeti.qPochhammerInf
          (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) q)⁻¹ *
          QCalculus.phi21 ((α : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (-((α : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) (-(α : ℂ)) q
            (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ) *
              Complex.exp (-((θ : ℂ) * Complex.I)))) := by
  have hnorm_conj : ‖starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, ← norm_mul]
    exact norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one hz
  rw [waveFunction, (hasSum_polyBasis_generating h hnorm_conj θ).tsum_eq]

end WaveFunction

/-! ### Bargmann integral kernel and continuity (Eq. (370)) -/

section BargmannKernel

/-- Integral kernel $\mathcal{T}(z, \xi)$ of the generalized $q$-deformed Bargmann transform
(Eq. (370)), written in the trigonometric variable $\theta = \arccos(\xi\sqrt{1-q}/2)$ on
$\xi \in \mathcal{I}_q$:
$$\mathcal{T}(z, \xi) = \frac{1}{(z\sqrt{1-q}\,e^{-i\theta}; q)_\infty}
{}_2\phi_1\left(\begin{matrix}\sqrt{\alpha}\,e^{-i\theta}, -\sqrt{\alpha}\,e^{-i\theta} \\
-\alpha \end{matrix} \;\middle|\; q; z\sqrt{1-q}\,e^{i\theta}\right).$$ -/
@[expose] noncomputable def bargmannKernel (q α : ℝ) (z : ℂ) (ξ : ℝ) : ℂ :=
  let θ : ℝ := Real.arccos (ξ * Real.sqrt (1 - q) / 2)
  (TauCeti.qPochhammerInf
    (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) q)⁻¹ *
    QCalculus.phi21 ((α : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      (-((α : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I))) (-(α : ℂ)) q
      (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem bargmannKernel_def (q α : ℝ) (z : ℂ) (ξ : ℝ) :
    bargmannKernel q α z ξ =
      let θ : ℝ := Real.arccos (ξ * Real.sqrt (1 - q) / 2)
      (TauCeti.qPochhammerInf
        (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) q)⁻¹ *
        QCalculus.phi21 ((α : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
          (-((α : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I))) (-(α : ℂ)) q
          (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  rfl

/-- Generating-function expansion of the Bargmann kernel $\mathcal{T}(z, \xi)$ for
$z \in \mathbb{C}_q$ and $\xi \in [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$:
$\sum_{n=0}^\infty \frac{z^n}{\sqrt{x_n^{q,\alpha}!}} \varphi_n^{(q)}(\xi) =
\mathcal{T}(z, \xi)$. -/
theorem hasSum_bargmannKernel {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q)
    {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    HasSum
      (fun n : ℕ ↦ (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
        (polyBasis q α n ξ : ℂ))
      (bargmannKernel q α z ξ) := by
  have hz' : ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ < 1 :=
    norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one hz
  let θ : ℝ := -Real.arccos (ξ * Real.sqrt (1 - q) / 2)
  have hcos : 2 * Real.cos θ / Real.sqrt (1 - q) = ξ := by
    dsimp only [θ]
    rw [Real.cos_neg, Real.cos_arccos (neg_le_of_abs_le hξ) (le_of_abs_le hξ)]
    have hs_ne : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
    field_simp [hs_ne]
  have hgen := hasSum_polyBasis_generating h hz' θ
  rw [hcos] at hgen
  simpa only [bargmannKernel, θ, Complex.ofReal_neg, neg_mul, neg_neg] using hgen

private lemma qPochhammerInf_pos_real {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : -1 < a) (ha1 : a < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hnormq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnorma : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨ha0, ha1⟩
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnorma
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnormq a) fun m ↦
      (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma continuous_qPochhammer_left {q : ℂ} (k : ℕ) :
    Continuous fun a : ℂ ↦ TauCeti.qPochhammer a q k := by
  induction k with
  | zero =>
    simp only [TauCeti.qPochhammer_zero]
    exact continuous_const
  | succ k ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))

private lemma qPochhammer_lower_bound {q α : ℝ} (h : IsValidParam q α) (k : ℕ) :
    min 1 (TauCeti.qPochhammerInf (-α) q) * TauCeti.qPochhammerInf q q ≤
      TauCeti.qPochhammer (-α) q k * TauCeti.qPochhammer q q k := by
  have hqp_q : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q k := by
    have hant : Antitone fun n : ℕ ↦ TauCeti.qPochhammer q q n :=
      antitone_nat_of_succ_le fun n ↦ by
        rw [TauCeti.qPochhammer_succ]
        have hpos := (TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le n).le
        have hle : 1 - q * q ^ n ≤ 1 := by
          have : 0 ≤ q * q ^ n := mul_nonneg h.q_pos.le (pow_nonneg h.q_pos.le n)
          linarith
        nlinarith
    exact hant.le_of_tendsto (TauCeti.tendsto_qPochhammer h.norm_q_lt_one q) k
  have hqp_a : min 1 (TauCeti.qPochhammerInf (-α) q) ≤ TauCeti.qPochhammer (-α) q k := by
    by_cases ha : 0 ≤ α
    · refine (min_le_left _ _).trans ?_
      have hge1 : ∀ n : ℕ, 1 ≤ TauCeti.qPochhammer (-α) q n := by
        intro n
        induction n with
        | zero => simp [TauCeti.qPochhammer_zero]
        | succ m ih =>
          rw [TauCeti.qPochhammer_succ]
          have hge : 1 ≤ 1 - -α * q ^ m := by
            have : 0 ≤ α * q ^ m := mul_nonneg ha (pow_nonneg h.q_pos.le m)
            linarith
          nlinarith
      exact hge1 k
    · have ha' : α < 0 := lt_of_not_ge ha
      refine (min_le_right _ _).trans ?_
      have hant : Antitone fun n : ℕ ↦ TauCeti.qPochhammer (-α) q n :=
        antitone_nat_of_succ_le fun n ↦ by
          rw [TauCeti.qPochhammer_succ]
          have hpos :=
            (TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le n).le
          have hle : 1 - -α * q ^ n ≤ 1 := by
            have : 0 ≤ (-α) * q ^ n := mul_nonneg (by linarith) (pow_nonneg h.q_pos.le n)
            linarith
          nlinarith
      exact hant.le_of_tendsto (TauCeti.tendsto_qPochhammer h.norm_q_lt_one (-α)) k
  have hinf_q_pos : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_real h.q_pos h.q_lt_one (by linarith [h.q_pos]) h.q_lt_one
  have hmin_nonneg : 0 ≤ min 1 (TauCeti.qPochhammerInf (-α) q) :=
    le_min zero_le_one (qPochhammerInf_pos_real h.q_pos h.q_lt_one
      (by linarith [h.alpha_lt_one]) h.neg_alpha_lt_one).le
  exact mul_le_mul hqp_a hqp_q hinf_q_pos.le (le_trans hmin_nonneg hqp_a)

/-- Continuity of the Bargmann kernel $\xi \mapsto \mathcal{T}(z, \xi)$ on $\mathbb{R}$ for
every $z \in \mathbb{C}_q$. -/
theorem continuous_bargmannKernel {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q) :
    Continuous (bargmannKernel q α z) := by
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  have hz' : ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ < 1 :=
    norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one hz
  let θFun : ℝ → ℝ := fun ξ ↦ Real.arccos (ξ * Real.sqrt (1 - q) / 2)
  have hθ_cont : Continuous θFun :=
    Real.continuous_arccos.comp ((continuous_id.mul continuous_const).div_const 2)
  let eNeg : ℝ → ℂ := fun θ ↦ Complex.exp (-((θ : ℂ) * Complex.I))
  let ePos : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have heNeg_cont : Continuous eNeg :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
  have hePos_cont : Continuous ePos :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have heNeg_norm : ∀ θ : ℝ, ‖eNeg θ‖ = 1 := fun θ ↦ by
    have : eNeg θ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [eNeg]; push_cast; ring_nf
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hePos_norm : ∀ θ : ℝ, ‖ePos θ‖ = 1 := fun θ ↦ Complex.norm_exp_ofReal_mul_I θ
  have hfac1_cont : Continuous fun θ : ℝ ↦
      (TauCeti.qPochhammerInf (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * eNeg θ) q)⁻¹ := by
    refine Continuous.inv₀
      ((TauCeti.continuous_qPochhammerInf_left hnormq).comp (continuous_const.mul heNeg_cont)) ?_
    intro θ
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq ?_
    rw [norm_mul, heNeg_norm, mul_one]
    exact hz'
  let a₀ : ℂ := (α : ℂ) ^ (1 / 2 : ℂ)
  let cDen : ℝ := min 1 (TauCeti.qPochhammerInf (-α) q) * TauCeti.qPochhammerInf q q
  have hcDen_pos : 0 < cDen := by
    have h1 : 0 < TauCeti.qPochhammerInf (-α) q :=
      qPochhammerInf_pos_real h.q_pos h.q_lt_one
        (by linarith [h.alpha_lt_one]) h.neg_alpha_lt_one
    have h2 : 0 < TauCeti.qPochhammerInf q q :=
      qPochhammerInf_pos_real h.q_pos h.q_lt_one (by linarith [h.q_pos]) h.q_lt_one
    exact mul_pos (lt_min zero_lt_one h1) h2
  let M : ℝ := (Real.exp (‖a₀‖ / (1 - ‖(q : ℂ)‖))) ^ 2 / cDen
  let term : ℕ → ℝ → ℂ := fun k θ ↦
    (TauCeti.qPochhammer (a₀ * eNeg θ) (q : ℂ) k *
      TauCeti.qPochhammer (-a₀ * eNeg θ) (q : ℂ) k /
      (TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) k * TauCeti.qPochhammer (q : ℂ) (q : ℂ) k)) *
      (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * ePos θ) ^ k
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := fun k ↦ by
    have hp1 : Continuous fun θ : ℝ ↦ TauCeti.qPochhammer (a₀ * eNeg θ) (q : ℂ) k :=
      (continuous_qPochhammer_left k).comp (continuous_const.mul heNeg_cont)
    have hp2 : Continuous fun θ : ℝ ↦ TauCeti.qPochhammer (-a₀ * eNeg θ) (q : ℂ) k :=
      (continuous_qPochhammer_left k).comp (continuous_const.mul heNeg_cont)
    have hpow : Continuous fun θ : ℝ ↦ (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * ePos θ) ^ k :=
      (continuous_const.mul hePos_cont).pow k
    exact ((hp1.mul hp2).div_const _).mul hpow
  have hterm_bound : ∀ (k : ℕ) (θ : ℝ),
      ‖term k θ‖ ≤ M * ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ ^ k := by
    intro k θ
    have hb1 : ‖TauCeti.qPochhammer (a₀ * eNeg θ) (q : ℂ) k‖ ≤
        Real.exp (‖a₀‖ / (1 - ‖(q : ℂ)‖)) := by
      have hn : ‖a₀ * eNeg θ‖ = ‖a₀‖ := by rw [norm_mul, heNeg_norm, mul_one]
      simpa only [hn] using QCalculus.norm_qPochhammer_le_exp (a₀ * eNeg θ) hnormq k
    have hb2 : ‖TauCeti.qPochhammer (-a₀ * eNeg θ) (q : ℂ) k‖ ≤
        Real.exp (‖a₀‖ / (1 - ‖(q : ℂ)‖)) := by
      have hn : ‖-a₀ * eNeg θ‖ = ‖a₀‖ := by rw [norm_mul, norm_neg, heNeg_norm, mul_one]
      simpa only [hn] using QCalculus.norm_qPochhammer_le_exp (-a₀ * eNeg θ) hnormq k
    have hden_eq : ‖TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) k *
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ =
        TauCeti.qPochhammer (-α) q k * TauCeti.qPochhammer q q k := by
      have hcast : TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) k =
          ((TauCeti.qPochhammer (-α) q k * TauCeti.qPochhammer q q k : ℝ) : ℂ) := by
        have h1 : ((TauCeti.qPochhammer (-α) q k : ℝ) : ℂ) =
            TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) k := by
          simpa using TauCeti.map_qPochhammer Complex.ofRealHom (-α) q k
        have h2 : ((TauCeti.qPochhammer q q k : ℝ) : ℂ) =
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) k := by
          simpa using TauCeti.map_qPochhammer Complex.ofRealHom q q k
        rw [Complex.ofReal_mul, h1, h2]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
        (TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le k).le
        (TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le k).le)]
    have hpow_norm : ‖(z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * ePos θ) ^ k‖ =
        ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ ^ k := by
      rw [norm_pow, norm_mul, hePos_norm, mul_one]
    dsimp only [term, M]
    rw [norm_mul, norm_div, norm_mul, hden_eq, hpow_norm]
    have hnum_le : ‖TauCeti.qPochhammer (a₀ * eNeg θ) (q : ℂ) k‖ *
        ‖TauCeti.qPochhammer (-a₀ * eNeg θ) (q : ℂ) k‖ ≤
        (Real.exp (‖a₀‖ / (1 - ‖(q : ℂ)‖))) ^ 2 := by
      rw [sq]; exact mul_le_mul hb1 hb2 (norm_nonneg _) (Real.exp_nonneg _)
    have hdiv_le : ‖TauCeti.qPochhammer (a₀ * eNeg θ) (q : ℂ) k‖ *
        ‖TauCeti.qPochhammer (-a₀ * eNeg θ) (q : ℂ) k‖ /
        (TauCeti.qPochhammer (-α) q k * TauCeti.qPochhammer q q k) ≤
        (Real.exp (‖a₀‖ / (1 - ‖(q : ℂ)‖))) ^ 2 / cDen :=
      div_le_div₀ (by positivity) hnum_le hcDen_pos (qPochhammer_lower_bound h k)
    exact mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (norm_nonneg _) k)
  have hsum_u : Summable fun k : ℕ ↦ M * ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg _) hz').mul_left M
  have hfac2_cont : Continuous fun θ : ℝ ↦
      QCalculus.phi21 (a₀ * eNeg θ) (-a₀ * eNeg θ) (-(α : ℂ)) q
        (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * ePos θ) := by
    have heq : (fun θ : ℝ ↦
        QCalculus.phi21 (a₀ * eNeg θ) (-a₀ * eNeg θ) (-(α : ℂ)) q
          (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * ePos θ)) =
        fun θ : ℝ ↦ ∑' k : ℕ, term k θ := by
      ext θ
      rw [QCalculus.phi21_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      dsimp only [term]
      ring
    rw [heq]
    exact continuous_tsum hterm_cont hsum_u hterm_bound
  exact (hfac1_cont.mul hfac2_cont).comp hθ_cont

end BargmannKernel

/-! ### Theorem 1: Generalized $q$-deformed Bargmann transform (Eqs. (357)--(374)) -/

section BargmannTransform

/-- **Theorem 1 (Generalized $q$-deformed Bargmann transform, Eqs. (357)--(366))**:
the unitary (linear isometric) isomorphism
$\mathcal{B}_\alpha^{(q)} : L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx) \xrightarrow{\sim}
\mathcal{A}_{q,\alpha}^2(\mathbb{C})$ mapping the polynomial Hilbert basis
$\{\varphi_n^{(q)}\}_{n \ge 0}$ to the orthonormal monomial basis
$\{z^n / \sqrt{x_n^{q,\alpha}!}\}_{n \ge 0}$. -/
noncomputable def bargmannTransform {q α : ℝ} (h : IsValidParam q α) :
    Lp ℂ 2 (orthogMeasure q α) ≃ₗᵢ[ℂ] ArikCoonAlphaSpace q α h :=
  (polyOrthogBasis h).repr.trans (arikCoonAlphaBasis h).repr.symm

@[simp]
theorem bargmannTransform_basis {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    bargmannTransform h (polyOrthogBasis h n) = arikCoonAlphaBasis h n := by
  rw [bargmannTransform, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    LinearIsometryEquiv.symm_apply_eq, HilbertBasis.repr_self]

theorem bargmannTransform_basis_apply {q α : ℝ} (h : IsValidParam q α) (n : ℕ)
    {z : ℂ} (hz : z ∈ diskQ q) :
    (bargmannTransform h (polyOrthogBasis h n) : ℂ → ℂ) z =
      z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ) := by
  rw [bargmannTransform_basis, arikCoonAlphaBasis_apply h n hz]

/-- Coherent-state inner-product definition of $\mathcal{B}_\alpha^{(q)}$ (Eq. (359)):
$\mathcal{B}_\alpha^{(q)}[\varphi](z) =
(\mathcal{N}_{q,\alpha}(|z|^2))^{1/2} \langle \vartheta_z^{q,\alpha}, \varphi \rangle_{L^2}$
for every $\varphi \in L^2(\mathcal{I}_q, \omega_{q,\alpha})$ and $z \in \mathbb{C}_q$. -/
theorem bargmannTransform_eq_inner_coherentState {q α : ℝ} (h : IsValidParam q α)
    (φ : Lp ℂ 2 (orthogMeasure q α)) {z : ℂ} (hz : z ∈ diskQ q) :
    (bargmannTransform h φ : ℂ → ℂ) z =
      ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ) *
        ⟪coherentState q α (polyOrthogBasis h) z, φ⟫_ℂ := by
  rw [ArikCoonAlphaSpace.apply_eq_eval _ hz]
  have hs := hasSum_inner_mul_coherent_factor h (polyOrthogBasis h) hz φ
  rw [← hs.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hcoeff : (arikCoonAlphaBasis h).repr (bargmannTransform h φ) k =
      ⟪polyOrthogBasis h k, φ⟫_ℂ := by
    simp [bargmannTransform, HilbertBasis.repr_apply_apply]
  rw [hcoeff, mul_comm]

private lemma summable_norm_div_sqrt_qAlphaFactorial {q α : ℝ} (h : IsValidParam q α)
    {z : ℂ} (hz : z ∈ diskQ q) :
    Summable fun n : ℕ ↦ ‖z‖ ^ n / Real.sqrt (qAlphaFactorial q α n) := by
  have hr_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
  have hz_lt : ‖z‖ * Real.sqrt (1 - q) < 1 := by
    have hmul := norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one hz
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hmul
  let ρ : ℝ := (‖z‖ * Real.sqrt (1 - q) + 1) / 2
  have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ_rad : |(1 - q) * (ρ / Real.sqrt (1 - q)) ^ 2| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h.one_sub_q_pos.le (sq_nonneg _)), div_pow,
      Real.sq_sqrt h.one_sub_q_pos.le, mul_div_cancel₀ _ h.one_sub_q_pos.ne']
    nlinarith [sq_nonneg ρ]
  obtain ⟨B, hB⟩ := (summable_normFactor_term h hρ_rad).tendsto_atTop_zero.bddAbove_range
  by_cases hz0 : ‖z‖ = 0
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    cases n with
    | zero => simp [qAlphaFactorial_zero]
    | succ m => simp [hz0]
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    have hratio_lt : ‖z‖ * Real.sqrt (1 - q) / ρ < 1 :=
      (div_lt_one hρ_pos).mpr (by dsimp only [ρ]; linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left (Real.sqrt B))
    have hBn : (ρ / Real.sqrt (1 - q)) ^ (2 * n) / qAlphaFactorial q α n ≤ B := by
      have h1 := hB ⟨n, rfl⟩
      dsimp only at h1
      rwa [← pow_mul] at h1
    have hsqrt_Bn : (ρ / Real.sqrt (1 - q)) ^ n / Real.sqrt (qAlphaFactorial q α n) ≤
        Real.sqrt B := by
      have hsq : ((ρ / Real.sqrt (1 - q)) ^ n / Real.sqrt (qAlphaFactorial q α n)) ^ 2 ≤ B := by
        rw [div_pow, ← pow_mul, mul_comm n 2, Real.sq_sqrt (qAlphaFactorial_pos h n).le]
        exact hBn
      exact Real.le_sqrt_of_sq_le hsq
    have hsplit : ‖z‖ ^ n / Real.sqrt (qAlphaFactorial q α n) =
        ((ρ / Real.sqrt (1 - q)) ^ n / Real.sqrt (qAlphaFactorial q α n)) *
          (‖z‖ * Real.sqrt (1 - q) / ρ) ^ n := by
      have h1 : (ρ / Real.sqrt (1 - q)) ^ n * (‖z‖ * Real.sqrt (1 - q) / ρ) ^ n = ‖z‖ ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp [hr_pos.ne', hρ_pos.ne']
      rw [div_mul_eq_mul_div, h1]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hsqrt_Bn (pow_nonneg (by positivity) n)

/-- **Integral representation of the generalized Bargmann transform (Theorem 1, Eq. (366))**:
for every $\varphi \in L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$ and $z \in \mathbb{C}_q$,
$$\mathcal{B}_\alpha^{(q)}[\varphi](z) =
\int_{\mathcal{I}_q} \mathcal{T}(z, \xi)\,\varphi(\xi)\,\omega_{q,\alpha}(\xi)\,d\xi.$$ -/
theorem bargmannTransform_eq_integral {q α : ℝ} (h : IsValidParam q α)
    (φ : Lp ℂ 2 (orthogMeasure q α)) {z : ℂ} (hz : z ∈ diskQ q) :
    (bargmannTransform h φ : ℂ → ℂ) z =
      ∫ ξ : ℝ, bargmannKernel q α z ξ * (φ : ℝ → ℂ) ξ ∂(orthogMeasure q α) := by
  rw [ArikCoonAlphaSpace.apply_eq_eval _ hz]
  let F : ℕ → ℝ → ℂ := fun n ξ ↦
    ((z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) * (polyBasis q α n ξ : ℂ)) *
      (φ : ℝ → ℂ) ξ
  have hF_int : ∀ n : ℕ, Integrable (F n) (orthogMeasure q α) := by
    intro n
    have hmul : Integrable (fun ξ : ℝ ↦
        (polyOrthogBasis h n : ℝ → ℂ) ξ * (φ : ℝ → ℂ) ξ) (orthogMeasure q α) :=
      MemLp.integrable_mul (Lp.memLp (polyOrthogBasis h n)) (Lp.memLp φ)
    have hae : (fun ξ : ℝ ↦ (polyBasis q α n ξ : ℂ) * (φ : ℝ → ℂ) ξ) =ᵐ[orthogMeasure q α]
        fun ξ : ℝ ↦ (polyOrthogBasis h n : ℝ → ℂ) ξ * (φ : ℝ → ℂ) ξ := by
      filter_upwards [coeFn_polyOrthogBasis h n] with ξ hξ
      rw [hξ]
    have hmul' : Integrable (fun ξ : ℝ ↦
        (polyBasis q α n ξ : ℂ) * (φ : ℝ → ℂ) ξ) (orthogMeasure q α) :=
      hmul.congr hae.symm
    refine (hmul'.const_mul (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]; ring
  let C : ℝ := (1 / 2 : ℝ) * (1 + ∫ ξ : ℝ, ‖(φ : ℝ → ℂ) ξ‖ ^ 2 ∂(orthogMeasure q α))
  have hF_norm_le : ∀ n : ℕ,
      ∫ ξ : ℝ, ‖F n ξ‖ ∂(orthogMeasure q α) ≤
        C * (‖z‖ ^ n / Real.sqrt (qAlphaFactorial q α n)) := by
    intro n
    have hae : (fun ξ : ℝ ↦ ‖F n ξ‖) =ᵐ[orthogMeasure q α]
        fun ξ : ℝ ↦ (‖z‖ ^ n / Real.sqrt (qAlphaFactorial q α n)) *
          (‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ * ‖(φ : ℝ → ℂ) ξ‖) := by
      filter_upwards [coeFn_polyOrthogBasis h n] with ξ hξ
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hξ, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul]
    have hb_sq : ∫ ξ : ℝ, ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ ^ 2 ∂(orthogMeasure q α) = 1 := by
      have hin := L2.inner_def (𝕜 := ℂ) (polyOrthogBasis h n) (polyOrthogBasis h n)
      have h1 : ⟪polyOrthogBasis h n, polyOrthogBasis h n⟫_ℂ = 1 := by
        simp [(polyOrthogBasis h).orthonormal.norm_eq_one n]
      rw [h1] at hin
      have hre := congrArg Complex.re hin
      rw [Complex.one_re, ← RCLike.re_to_complex,
        ← integral_re (L2.integrable_inner (polyOrthogBasis h n) (polyOrthogBasis h n))] at hre
      have hsq_eq : (fun ξ : ℝ ↦ ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ ^ 2) =
          fun ξ : ℝ ↦ RCLike.re ⟪(polyOrthogBasis h n : ℝ → ℂ) ξ,
            (polyOrthogBasis h n : ℝ → ℂ) ξ⟫_ℂ := by
        ext ξ
        rw [RCLike.re_to_complex, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, mul_neg, sub_neg_eq_add, ← Complex.normSq_apply,
          Complex.normSq_eq_norm_sq]
      rw [hsq_eq]
      exact hre.symm
    have hprod_int : Integrable (fun ξ : ℝ ↦
        ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ * ‖(φ : ℝ → ℂ) ξ‖) (orthogMeasure q α) := by
      refine (MemLp.integrable_mul (Lp.memLp (polyOrthogBasis h n)) (Lp.memLp φ)).norm.congr
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp
    have h1 : Integrable (fun ξ : ℝ ↦ ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ ^ 2)
        (orthogMeasure q α) :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable _)).mp (Lp.memLp (polyOrthogBasis h n))
    have h2 : Integrable (fun ξ : ℝ ↦ ‖(φ : ℝ → ℂ) ξ‖ ^ 2) (orthogMeasure q α) :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable _)).mp (Lp.memLp φ)
    have hcs : ∫ ξ : ℝ, ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ * ‖(φ : ℝ → ℂ) ξ‖
        ∂(orthogMeasure q α) ≤ C := by
      have hle := integral_mono_ae hprod_int ((h1.add h2).const_mul (1 / 2 : ℝ))
        (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ - ‖(φ : ℝ → ℂ) ξ‖)])
      have hadd_eq : (∫ a : ℝ, ((fun ξ : ℝ ↦ ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ ^ 2) +
          fun ξ : ℝ ↦ ‖(φ : ℝ → ℂ) ξ‖ ^ 2) a ∂(orthogMeasure q α)) =
          (∫ ξ : ℝ, ‖(polyOrthogBasis h n : ℝ → ℂ) ξ‖ ^ 2 ∂(orthogMeasure q α)) +
            ∫ ξ : ℝ, ‖(φ : ℝ → ℂ) ξ‖ ^ 2 ∂(orthogMeasure q α) :=
        integral_add h1 h2
      rw [integral_const_mul, hadd_eq, hb_sq] at hle
      exact hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hcs (by positivity)
  have hF_sum : Summable fun n : ℕ ↦ ∫ ξ : ℝ, ‖F n ξ‖ ∂(orthogMeasure q α) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le ((summable_norm_div_sqrt_qAlphaFactorial h hz).mul_left C)
  have hterm_eq : ∀ n : ℕ,
      ((arikCoonAlphaBasis h).repr (bargmannTransform h φ) n) *
        (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) =
        ∫ ξ : ℝ, F n ξ ∂(orthogMeasure q α) := by
    intro n
    have hcoeff : (arikCoonAlphaBasis h).repr (bargmannTransform h φ) n =
        ⟪polyOrthogBasis h n, φ⟫_ℂ := by
      simp [bargmannTransform, HilbertBasis.repr_apply_apply]
    rw [hcoeff, L2.inner_def (𝕜 := ℂ)]
    have hae :
        (fun ξ : ℝ ↦ ⟪(polyOrthogBasis h n : ℝ → ℂ) ξ, (φ : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[orthogMeasure q α]
          fun ξ : ℝ ↦ (polyBasis q α n ξ : ℂ) * (φ : ℝ → ℂ) ξ := by
      filter_upwards [coeFn_polyOrthogBasis h n] with ξ hξ
      rw [hξ, RCLike.inner_apply', Complex.conj_ofReal]
    rw [integral_congr_ae hae, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]; ring
  simp_rw [hterm_eq]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine integral_congr_ae ?_
  rw (occs := [1]) [orthogMeasure_def]
  refine (MeasureTheory.withDensity_absolutelyContinuous
    (volume.restrict (orthogInterval q))
    (fun x ↦ ENNReal.ofReal (orthogWeight q α x))).ae_le ?_
  change ∀ᵐ ξ ∂(volume.restrict (orthogInterval q)), _
  rw [orthogInterval_def, ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
  have habs : |ξ * Real.sqrt (1 - q) / 2| ≤ 1 := by
    rw [Set.mem_Ioo, neg_div, ← abs_lt] at hξ
    have hsq : |ξ| ^ 2 ≤ (2 / Real.sqrt (1 - q)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_pos (div_pos two_pos (Real.sqrt_pos.mpr h.one_sub_q_pos))]
        exact hξ.le)
    rw [sq_abs, div_pow, Real.sq_sqrt h.one_sub_q_pos.le] at hsq
    have h4 : ξ ^ 2 * (1 - q) ≤ 4 :=
      (le_div_iff₀ h.one_sub_q_pos).mp (by norm_num at hsq; exact hsq)
    have hmul : |ξ * Real.sqrt (1 - q) / 2| ^ 2 ≤ 1 := by
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt h.one_sub_q_pos.le]
      linarith
    nlinarith [abs_nonneg (ξ * Real.sqrt (1 - q) / 2)]
  have hs := (hasSum_bargmannKernel h hz habs).mul_right ((φ : ℝ → ℂ) ξ)
  exact hs.tsum_eq

end BargmannTransform

end Papers.arxiv_2212_13601
