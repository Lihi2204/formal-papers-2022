module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2202_07425.TailMoments

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Iterated Caputo Fractional Neural Network Approximations

Formalizes the iterated fractional derivative section (Notation 34, Definition 35, Theorem 36,
Theorem 37, and Corollary 38, eqs. –) of George A. Anastassiou,
*"Algebraic function based Banach space valued ordinary and fractional neural network
approximations"* (`arXiv:2202.07425v1`):

- left and right iterated Caputo fractional derivatives `iteratedCaputoLeft` and
  `iteratedCaputoRight` of order $0 < \alpha < 1$ iterated $k$ times (,
  eqs. –);
- the joint iterated-derivative modulus `iteratedCaputoModulus` (, eq. );
- absolutely continuous Caputo fundamental theorem of calculus and semigroup induction yielding the
  iterated Caputo Taylor remainder bound (, eq. ), together with a
  Cantor-function sharpness check showing that continuity of iterates and $f' \in L^\infty$ alone
  do not suffice without absolute continuity;
- iterated Caputo fractional neural network pointwise approximation rate and convergence
  (, eq. ), plus the $\delta = ((\overline{n} + 1)\alpha + 1)^{-1}$
  corollary (, eq. );
- explicit non-vacuity witnesses for both $\overline{n} = 0$ and $\overline{n} = 1$ on $[0, 1]$.

## Main declarations

- `Papers.arxiv_2202_07425.iteratedCaputoLeft`
- `Papers.arxiv_2202_07425.iteratedCaputoRight`
- `Papers.arxiv_2202_07425.iteratedCaputoModulus`
- `Papers.arxiv_2202_07425.norm_sub_le_iteratedCaputo_modulus`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_iteratedCaputo`
- `Papers.arxiv_2202_07425.tendsto_intervalNeuralNet_iteratedCaputo`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_iteratedCaputo_cor`
- `Papers.arxiv_2202_07425.tendsto_intervalNeuralNet_iteratedCaputo_cor`
- `Papers.arxiv_2202_07425.cantorFunction_iteratedCaputo_counterexample`
- `Papers.arxiv_2202_07425.iteratedCaputo_witness_sq`
- `Papers.arxiv_2202_07425.iteratedCaputo_witness_nbar_one`

## Source correspondence

- Notation 34 (, eqs. –):
  `iteratedCaputoLeft`, `iteratedCaputoRight`
- Definition 35 (, eq. ): `iteratedCaputoModulus`
- Theorem 36 (, eq. ): `norm_sub_le_iteratedCaputo_modulus`
- Theorem 37 (, eq. ):
  `norm_intervalNeuralNet_sub_le_iteratedCaputo`, `tendsto_intervalNeuralNet_iteratedCaputo`
- Corollary 38 (, eq. ):
  `norm_intervalNeuralNet_sub_le_iteratedCaputo_cor`, `tendsto_intervalNeuralNet_iteratedCaputo_cor`

## Formalization Notes

- Theorem 36 (, eq. ), Theorem 37 (, eq. ),
  and Corollary 38 (, eq. ): the source assumes $f' \in L_\infty([a, b])$
  together with continuity of $D_{\ast x}^{k\alpha} f$ on $[x, b]$ and $D_{x-}^{k\alpha} f$ on
  $[a, x]$ ($0 \le k \le \overline{n} + 1$) and vanishing at $x$ ($2 \le i \le \overline{n} + 1$),
  without explicitly assuming absolute continuity of the intermediate iterates
  $D_{\ast x}^{j\alpha} f$ on $[x, b]$ and $D_{x-}^{j\alpha} f$ on $[a, x]$ for
  $1 \le j \le \overline{n}$ (nor explicitly distinguishing Sobolev $W^{1, \infty}$ from
  almost-everywhere pointwise differentiability at $j = 0$, where `TauCeti.cantorFunction` gives
  `cantorFunction_iteratedCaputo_counterexample`). Even for $f \in C^1([-1, 1])$ (hence
  $W^{1, \infty}([-1, 1])$), the $C^1$ fractional-integral Cantor construction in
  `IteratedCounterexample.lean` satisfies all stated hypotheses of Theorem 36, Theorem 37, and
  Corollary 38 at $\overline{n} = 1$, $\alpha = 1/2$, $x = 0$ with identically zero
  `iteratedCaputoModulus`, yet violates eqs. , , and .
  Adding `hacL` and `hacR` (`AbsolutelyContinuousOnInterval` for $0 \le j \le \overline{n}$)
  restores the exact inequalities and convergence results.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2202_07425

/-! ### Notation 34 and Definition 35 -/

section Definitions

/-- Left iterated Caputo fractional derivative of order $0 < \alpha < 1$ iterated $k$ times,
anchored at $x_0$: $D_{\ast x_0}^{0 \alpha} f = f$ and
$D_{\ast x_0}^{(k + 1)\alpha} f = D_{\ast x_0}^\alpha (D_{\ast x_0}^{k \alpha} f)$. -/
noncomputable def iteratedCaputoLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α x₀ : ℝ) (f : ℝ → E) : ℝ → E :=
  Nat.rec f (fun _ g ↦ caputoLeft α x₀ g) k

/-- Definitional equation for `iteratedCaputoLeft` at $k = 0$. -/
@[simp] lemma iteratedCaputoLeft_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoLeft 0 α x₀ f = f := by
  unfold iteratedCaputoLeft
  rfl

/-- Definitional equation for `iteratedCaputoLeft` at $k + 1$. -/
@[simp] lemma iteratedCaputoLeft_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoLeft (k + 1) α x₀ f = caputoLeft α x₀ (iteratedCaputoLeft k α x₀ f) := by
  unfold iteratedCaputoLeft
  rfl

/-- Right iterated Caputo fractional derivative of order $0 < \alpha < 1$ iterated $k$ times,
anchored at $x_0$: $D_{x_0-}^{0 \alpha} f = f$ and
$D_{x_0-}^{(k + 1)\alpha} f = D_{x_0-}^\alpha (D_{x_0-}^{k \alpha} f)$. -/
noncomputable def iteratedCaputoRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α x₀ : ℝ) (f : ℝ → E) : ℝ → E :=
  Nat.rec f (fun _ g ↦ caputoRight α x₀ g) k

/-- Definitional equation for `iteratedCaputoRight` at $k = 0$. -/
@[simp] lemma iteratedCaputoRight_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoRight 0 α x₀ f = f := by
  unfold iteratedCaputoRight
  rfl

/-- Definitional equation for `iteratedCaputoRight` at $k + 1$. -/
@[simp] lemma iteratedCaputoRight_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoRight (k + 1) α x₀ f = caputoRight α x₀ (iteratedCaputoRight k α x₀ f) := by
  unfold iteratedCaputoRight
  rfl

/-- Basepoint vanishing of `iteratedCaputoLeft` for $j \ge 1$ and $0 < \alpha < 1$. -/
theorem iteratedCaputoLeft_self_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoLeft j α x₀ f x₀ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hnot : α ≠ (Nat.ceil α : ℝ) := by
    have hc : Nat.ceil α = 1 :=
      (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
    rw [hc, Nat.cast_one]
    exact hα1.ne
  rw [iteratedCaputoLeft_succ]
  exact caputoLeft_self hnot _

/-- Basepoint vanishing of `iteratedCaputoRight` for $j \ge 1$ and $0 < \alpha < 1$. -/
theorem iteratedCaputoRight_self_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : ℝ) (f : ℝ → E) :
    iteratedCaputoRight j α x₀ f x₀ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hnot : α ≠ (Nat.ceil α : ℝ) := by
    have hc : Nat.ceil α = 1 :=
      (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
    rw [hc, Nat.cast_one]
    exact hα1.ne
  rw [iteratedCaputoRight_succ]
  exact caputoRight_self hnot _

/-- Reflection identity between `iteratedCaputoRight` and `iteratedCaputoLeft`:
$(D_{x_0-}^{k\alpha} f)(y) = (D_{\ast x_0}^{k\alpha} (s \mapsto f(2x_0 - s)))(2x_0 - y)$. -/
theorem iteratedCaputoRight_eq_left_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α x₀ : ℝ) (f : ℝ → E) (y : ℝ) :
    iteratedCaputoRight k α x₀ f y =
      iteratedCaputoLeft k α x₀ (fun s ↦ f (2 * x₀ - s)) (2 * x₀ - y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iteratedCaputoRight_succ, iteratedCaputoLeft_succ, caputoRight_def]
    congr 1
    ext s
    have h := ih (2 * x₀ - s)
    simpa only [show 2 * x₀ - (2 * x₀ - s) = s by ring] using h

/-- Joint modulus of continuity of the $(\overline{n} + 1)$-fold iterated Caputo derivative on
$[a, b]$ centered at $x$:
$\omega_1(D_x^{(\overline{n}+1)\alpha} f, \delta) =
\max\{\omega_1(D_{\ast x}^{(\overline{n}+1)\alpha} f, \delta)_{[x, b]},\,
\omega_1(D_{x-}^{(\overline{n}+1)\alpha} f, \delta)_{[a, x]}\}$. -/
noncomputable def iteratedCaputoModulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (nbar : ℕ) (α a b x : ℝ) (f : ℝ → E) (δ : ℝ) : ℝ :=
  max (modulusOn (iteratedCaputoLeft (nbar + 1) α x f) x b δ)
    (modulusOn (iteratedCaputoRight (nbar + 1) α x f) a x δ)

/-- Definitional equation for `iteratedCaputoModulus`. -/
lemma iteratedCaputoModulus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (nbar : ℕ) (α a b x : ℝ) (f : ℝ → E) (δ : ℝ) :
    iteratedCaputoModulus nbar α a b x f δ =
      max (modulusOn (iteratedCaputoLeft (nbar + 1) α x f) x b δ)
        (modulusOn (iteratedCaputoRight (nbar + 1) α x f) a x δ) := by
  unfold iteratedCaputoModulus
  rfl

lemma iteratedCaputoModulus_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (nbar : ℕ) (α a b x : ℝ) (f : ℝ → E) (δ : ℝ) :
    0 ≤ iteratedCaputoModulus nbar α a b x f δ := by
  rw [iteratedCaputoModulus_def]
  exact le_max_of_le_left (modulusOn_nonneg _ _ _ _)

lemma iteratedCaputoModulus_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nbar : ℕ} {α a b x δ₁ δ₂ : ℝ} {f : ℝ → E}
    (hL : ContinuousOn (iteratedCaputoLeft (nbar + 1) α x f) (Icc x b))
    (hR : ContinuousOn (iteratedCaputoRight (nbar + 1) α x f) (Icc a x))
    (hδ : δ₁ ≤ δ₂) :
    iteratedCaputoModulus nbar α a b x f δ₁ ≤ iteratedCaputoModulus nbar α a b x f δ₂ := by
  rw [iteratedCaputoModulus_def, iteratedCaputoModulus_def]
  exact max_le_max (modulusOn_mono hL hδ) (modulusOn_mono hR hδ)

end Definitions

/-! ### AC Caputo FTC, Fubini-Tonelli Semigroup, and Theorem 36 -/

section IteratedTaylor

private lemma ceil_eq_one_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Nat.ceil α = 1 :=
  (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩

private lemma caputoLeft_eq_rl_deriv {α x₀ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₀t : x₀ ≤ t) (g : ℝ → ℝ) :
    caputoLeft α x₀ g t = riemannLiouvilleIntegral (1 - α) x₀ (deriv g) t := by
  have hceil : Nat.ceil α = 1 := ceil_eq_one_of_Ioo hα0 hα1
  have hne : α ≠ (Nat.ceil α : ℝ) := by rw [hceil, Nat.cast_one]; exact hα1.ne
  rw [caputoLeft_of_not_nat hx₀t hne, MeasureTheory.caputoDerivOrder_def, hceil, Nat.cast_one,
    iteratedDeriv_one]

private lemma riemannLiouvilleIntegral_caputoLeft_ac {α x₀ b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g x₀ b) (ht : t ∈ Icc x₀ b) :
    riemannLiouvilleIntegral α x₀ (caputoLeft α x₀ g) t = g t - g x₀ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hx₀t
  · simp
  · have hcongr : riemannLiouvilleIntegral α x₀ (caputoLeft α x₀ g) t =
        riemannLiouvilleIntegral α x₀ (riemannLiouvilleIntegral (1 - α) x₀ (deriv g)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ caputoLeft_eq_rl_deriv hα0 hα1 hs.1.le g
    rw [hcongr]
    have hg_ac_t : AbsolutelyContinuousOnInterval g x₀ t :=
      hg_ac.mono (by
        rw [uIcc_of_le hx₀t.le, uIcc_of_le (ht.1.trans ht.2)]
        exact Icc_subset_Icc_right ht.2)
    have hint_deriv : IntervalIntegrable (deriv g) volume x₀ t := hg_ac_t.intervalIntegrable_deriv
    have hint_on : IntegrableOn (deriv g) (Ioo x₀ t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀t.le).mp hint_deriv
    have hftc : (∫ s in Ioo x₀ t, deriv g s) = g t - g x₀ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₀t.le]
      exact hg_ac_t.integral_deriv_eq_sub
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    let μ : Measure ℝ := volume.restrict (Ioo x₀ t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
      (((t - p.1) ^ (α - 1) / Real.Gamma α) *
        ((p.1 - p.2) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) * deriv g p.2
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ ((1 - α) - 1) / Real.Gamma (1 - α) :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv g p.2) (μ.prod μ) :=
        hint_on.aestronglyMeasurable.comp_snd (μ := μ)
      exact (hm1.mul hm2).aestronglyMeasurable.mul hm3
    have hK_slice_s : ∀ s ∈ Ioo x₀ t, ∀ u ∈ Ioo x₀ t, K (u, s) = (Ioo s t).indicator
        (fun u ↦ (((t - u) ^ (α - 1) / Real.Gamma α) *
          ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) * deriv g s) u := by
      intro s hs u hu
      by_cases hsu : s < u
      · have hmem : u ∈ Ioo s t := ⟨hsu, hu.2⟩
        simp [K, S, hsu, indicator_of_mem hmem]
      · simp [K, S, hsu]
    have hK_slice_u : ∀ u ∈ Ioo x₀ t, ∀ s ∈ Ioo x₀ t, K (u, s) = (Ioo x₀ u).indicator
        (fun s ↦ ((t - u) ^ (α - 1) / Real.Gamma α) *
          (((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv g s)) s := by
      intro u hu s hs
      by_cases hsu : s < u
      · have hmem : s ∈ Ioo x₀ u := ⟨hs.1, hsu⟩
        simp [K, S, hsu, indicator_of_mem hmem, mul_assoc]
      · simp [K, S, hsu]
    have hprod_eval : ∀ s ∈ Ioo x₀ t,
        (∫ u in Ioo s t, ((t - u) ^ (α - 1) / Real.Gamma α) *
          ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) = 1 := by
      intro s hs
      have hpull : ∫ u in Ioo s t,
          ((t - u) ^ (α - 1) / Real.Gamma α) *
            ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) =
          (Real.Gamma (1 - α))⁻¹ *
            riemannLiouvilleIntegral α s (fun u ↦ (u - s) ^ ((1 - α) - 1)) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hs.2,
        show (1 - α) - 1 + 1 = 1 - α by ring,
        show α + ((1 - α) - 1) + 1 = 1 by ring,
        show α + ((1 - α) - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
        inv_mul_cancel₀ hG1α.ne']
    have hprod_int_ker : ∀ s ∈ Ioo x₀ t,
        IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) *
          ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) (Ioo s t) := by
      intro s _
      have hrl := riemannLiouvilleIntegrable_sub_rpow (α := α) (β := (1 - α) - 1) hα0
        (by linarith) s t
      rw [riemannLiouvilleIntegrable_iff] at hrl
      have hmul : IntegrableOn
          (fun x ↦ (Real.Gamma (1 - α))⁻¹ * (((t - x) ^ (α - 1) / Real.Gamma α) •
            (x - s) ^ (1 - α - 1))) (Ioo s t) :=
        hrl.const_mul (Real.Gamma (1 - α))⁻¹
      refine hmul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [smul_eq_mul]
      ring
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s t ⊆ Ioo x₀ t := Ioo_subset_Ioo_left hs.1.le
        have hint_s : Integrable ((Ioo s t).indicator fun u ↦
            (((t - u) ^ (α - 1) / Real.Gamma α) *
              ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) * deriv g s) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact (hprod_int_ker s hs).mul_const (deriv g s)
        exact hint_s.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact (hK_slice_s s hs u hu).symm)
      · have heq_norm : ∀ s ∈ Ioo x₀ t, ∫ u, ‖K (u, s)‖ ∂μ = |deriv g s| := fun s hs ↦ by
          have hsub : Ioo s t ⊆ Ioo x₀ t := Ioo_subset_Ioo_left hs.1.le
          have heq_s : ∫ u, ‖K (u, s)‖ ∂μ = ∫ u, (Ioo s t).indicator (fun u ↦
              (((t - u) ^ (α - 1) / Real.Gamma α) *
                ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) * |deriv g s|) u ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            rw [hK_slice_s s hs u hu, norm_indicator_eq_indicator_norm]
            by_cases hmem : u ∈ Ioo s t
            · have htu : 0 < t - u := sub_pos.mpr hmem.2
              have hus : 0 < u - s := sub_pos.mpr hmem.1
              simp [indicator_of_mem hmem, norm_mul,
                abs_of_pos (Real.rpow_pos_of_pos htu _),
                abs_of_pos (Real.rpow_pos_of_pos hus _), abs_of_pos hGα, abs_of_pos hG1α]
            · simp [indicator_of_notMem hmem]
          rw [heq_s, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
            integral_mul_const, hprod_eval s hs, one_mul]
        refine hint_on.abs.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (heq_norm s hs).symm
    have hK_prod_eq_left :
        ∫ u, (∫ s, K (u, s) ∂μ) ∂μ =
          riemannLiouvilleIntegral α x₀ (riemannLiouvilleIntegral (1 - α) x₀ (deriv g)) t := by
      rw [riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub : Ioo x₀ u ⊆ Ioo x₀ t := Ioo_subset_Ioo_right hu.2.le
      have hslice : ∫ s, K (u, s) ∂μ = ∫ s, (Ioo x₀ u).indicator
          (fun s ↦ ((t - u) ^ (α - 1) / Real.Gamma α) *
            (((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv g s)) s ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hK_slice_u u hu s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_const_mul, riemannLiouvilleIntegral_def]
      simp [smul_eq_mul]
    have hK_prod_eq_right :
        ∫ s, (∫ u, K (u, s) ∂μ) ∂μ = g t - g x₀ := by
      have hinner : ∫ s, (∫ u, K (u, s) ∂μ) ∂μ = ∫ s in Ioo x₀ t, deriv g s := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s t ⊆ Ioo x₀ t := Ioo_subset_Ioo_left hs.1.le
        have hslice : ∫ u, K (u, s) ∂μ = ∫ u, (Ioo s t).indicator
            (fun u ↦ (((t - u) ^ (α - 1) / Real.Gamma α) *
              ((u - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) * deriv g s) u ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact hK_slice_s s hs u hu
        rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_mul_const, hprod_eval s hs, one_mul]
      rw [hinner, hftc]
    rw [← hK_prod_eq_left, ← integral_prod K hK_int, integral_prod_symm K hK_int,
      hK_prod_eq_right]

private lemma iteratedCaputoLeft_eq_riemannLiouvilleIntegral_succ {α x₀ b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} :
    ∀ k : ℕ,
      (∀ j ≤ k + 1, ContinuousOn (iteratedCaputoLeft j α x₀ f) (Icc x₀ b)) →
      (∀ j ≤ k, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x₀ f) x₀ b) →
      (∀ j ∈ Finset.Icc 1 k, iteratedCaputoLeft j α x₀ f x₀ = 0) →
      ∀ t ∈ Icc x₀ b,
        f t - f x₀ =
          riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) x₀
            (iteratedCaputoLeft (k + 1) α x₀ f) t
  | 0, _, hac, _, t, ht => by
    simp only [Nat.zero_add, Nat.cast_one, one_mul, iteratedCaputoLeft_succ,
      iteratedCaputoLeft_zero]
    exact (riemannLiouvilleIntegral_caputoLeft_ac hα0 hα1 (hac 0 le_rfl) ht).symm
  | k + 1, hcont, hac, hzero, t, ht => by
    have hk_cont : ∀ j ≤ k + 1, ContinuousOn (iteratedCaputoLeft j α x₀ f) (Icc x₀ b) :=
      fun j hj ↦ hcont j (hj.trans (Nat.le_succ (k + 1)))
    have hk_ac : ∀ j ≤ k, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x₀ f) x₀ b :=
      fun j hj ↦ hac j (hj.trans (Nat.le_succ k))
    have hk_zero : ∀ j ∈ Finset.Icc 1 k, iteratedCaputoLeft j α x₀ f x₀ = 0 :=
      fun j hj ↦ hzero j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
    have ih := iteratedCaputoLeft_eq_riemannLiouvilleIntegral_succ hα0 hα1 k hk_cont hk_ac hk_zero
      t ht
    have hftc_k : ∀ s ∈ Icc x₀ b,
        iteratedCaputoLeft (k + 1) α x₀ f s =
          riemannLiouvilleIntegral α x₀ (iteratedCaputoLeft (k + 2) α x₀ f) s := fun s hs ↦ by
      have h0 : iteratedCaputoLeft (k + 1) α x₀ f x₀ = 0 :=
        hzero (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hftc := riemannLiouvilleIntegral_caputoLeft_ac hα0 hα1 (hac (k + 1) le_rfl) hs
      rw [h0, sub_zero] at hftc
      exact hftc.symm
    have hcongr_k :
        riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) x₀
            (iteratedCaputoLeft (k + 1) α x₀ f) t =
          riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) x₀
            (riemannLiouvilleIntegral α x₀ (iteratedCaputoLeft (k + 2) α x₀ f)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hftc_k s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hsg :
        riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) x₀
            (riemannLiouvilleIntegral α x₀ (iteratedCaputoLeft (k + 2) α x₀ f)) t =
          riemannLiouvilleIntegral ((((k + 1 : ℕ) : ℝ) * α) + α) x₀
            (iteratedCaputoLeft (k + 2) α x₀ f) t :=
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (mul_pos (by positivity) hα0) hα0
        (hcont (k + 2) le_rfl) ht
    have hord : (((k + 1 : ℕ) : ℝ) * α) + α = (((k + 1 + 1 : ℕ) : ℝ) * α) := by
      push_cast; ring
    rw [ih, hcongr_k, hsg, hord]

private lemma iteratedCaputoLeft_eq_integral_modulus {nbar : ℕ} {α x b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hcont : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hac : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hzero : ∀ j ∈ Finset.Icc 1 nbar, iteratedCaputoLeft j α x f x = 0)
    (ht : t ∈ Icc x b) :
    f t - f x =
      riemannLiouvilleIntegral (((nbar + 1 : ℕ) : ℝ) * α) x
        (iteratedCaputoLeft (nbar + 1) α x f) t :=
  iteratedCaputoLeft_eq_riemannLiouvilleIntegral_succ hα0 hα1 nbar hcont hac hzero t ht

private lemma absolutelyContinuousOnInterval_comp_const_sub {g : ℝ → ℝ} {a x : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a x) :
    AbsolutelyContinuousOnInterval (fun s ↦ g (2 * x - s)) x (2 * x - a) := by
  have hrefl_int : IntervalIntegrable (fun u ↦ -deriv g (2 * x - u)) volume x (2 * x - a) := by
    have h1 := hg.intervalIntegrable_deriv.comp_sub_left (2 * x)
    rw [show 2 * x - x = x by ring] at h1
    exact h1.symm.neg
  have hac_int :
      AbsolutelyContinuousOnInterval (fun s ↦ g x + ∫ u in x..s, -deriv g (2 * x - u))
        x (2 * x - a) :=
    (contDiffOn_const (c := g x)).absolutelyContinuousOnInterval.add
      (hrefl_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hac_int.congr fun s hs ↦ ?_
  have hs_mem : 2 * x - s ∈ uIcc a x := by
    simp only [uIcc, mem_Icc, min_le_iff, le_max_iff] at hs ⊢
    refine ⟨?_, ?_⟩
    · rcases hs.2 with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases hs.1 with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hsub_uIcc : uIcc (2 * x - s) x ⊆ uIcc a x := uIcc_subset_uIcc hs_mem right_mem_uIcc
  have hftc := (hg.mono hsub_uIcc).integral_deriv_eq_sub
  have hsub_int : -(∫ v in (2 * x - s)..x, deriv g v) = ∫ u in x..s, -deriv g (2 * x - u) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun v ↦ deriv g v) (2 * x)
      (a := x) (b := s)
    rw [show 2 * x - x = x by ring] at hcomp
    rw [← hcomp, intervalIntegral.integral_neg]
  dsimp only
  linarith

private lemma iteratedCaputoRight_eq_riemannLiouvilleIntegralRight_succ {nbar : ℕ}
    {α a x t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hcont : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hac : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (hzero : ∀ j ∈ Finset.Icc 1 nbar, iteratedCaputoRight j α x f x = 0)
    (ht : t ∈ Icc a x) :
    f t - f x =
      riemannLiouvilleIntegralRight (((nbar + 1 : ℕ) : ℝ) * α) x
        (iteratedCaputoRight (nbar + 1) α x f) t := by
  let g : ℝ → ℝ := fun s ↦ f (2 * x - s)
  have hiter_eq : ∀ j : ℕ, ∀ s : ℝ,
      iteratedCaputoLeft j α x g s = iteratedCaputoRight j α x f (2 * x - s) := fun j s ↦ by
    rw [iteratedCaputoRight_eq_left_comp_sub, show 2 * x - (2 * x - s) = s by ring]
  have hg_cont : ∀ j ≤ nbar + 1,
      ContinuousOn (iteratedCaputoLeft j α x g) (Icc x (2 * x - a)) := fun j hj ↦ by
    have h1 : ContinuousOn (fun s ↦ iteratedCaputoRight j α x f (2 * x - s)) (Icc x (2 * x - a)) :=
      (hcont j hj).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact h1.congr fun s _ ↦ hiter_eq j s
  have hg_ac : ∀ j ≤ nbar,
      AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x g) x (2 * x - a) := fun j hj ↦ by
    have h1 := absolutelyContinuousOnInterval_comp_const_sub (hac j hj)
    exact h1.congr fun s _ ↦ (hiter_eq j s).symm
  have hg_zero : ∀ j ∈ Finset.Icc 1 nbar, iteratedCaputoLeft j α x g x = 0 := fun j hj ↦ by
    rw [hiter_eq, show 2 * x - x = x by ring]
    exact hzero j hj
  have hleft := iteratedCaputoLeft_eq_integral_modulus hα0 hα1 hg_cont hg_ac hg_zero
    (t := 2 * x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgeval : g (2 * x - t) - g x = f t - f x := by
    simp [g, show 2 * x - (2 * x - t) = t by ring, show 2 * x - x = x by ring]
  have hrl_eq :
      riemannLiouvilleIntegral (((nbar + 1 : ℕ) : ℝ) * α) x
          (iteratedCaputoLeft (nbar + 1) α x g) (2 * x - t) =
        riemannLiouvilleIntegralRight (((nbar + 1 : ℕ) : ℝ) * α) x
          (iteratedCaputoRight (nbar + 1) α x f) t := by
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub _ x x _ t,
      show x + x - t = 2 * x - t by ring]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [show x + x - s = 2 * x - s by ring, hiter_eq]
  rw [← hgeval, hleft, hrl_eq]

private lemma norm_riemannLiouvilleIntegral_sub_zero_le_modulus {p : ℝ} (hp : 0 < p)
    {x b t δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc x b))
    (hg_zero : g x = 0) (ht : t ∈ Icc x b) :
    |riemannLiouvilleIntegral p x g t| ≤
      (modulusOn g x b δ / Real.Gamma (p + 1)) *
        ((t - x) ^ p + (t - x) ^ (p + 1) / (δ * (p + 1))) := by
  have hG_p : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hG_p1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_rec : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp.ne'
  have hω_nn : 0 ≤ modulusOn g x b δ := modulusOn_nonneg g x b δ
  rcases eq_or_lt_of_le ht.1 with rfl | hxt
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hint0 : IntegrableOn (fun s ↦ (t - s) ^ (p - 1)) (Ioo x t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hxt.le).mp <| by
        simpa [sub_self, sub_sub_cancel] using
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
            (a := 0) (b := t - x)).comp_sub_left t).symm
    have hint1 : IntegrableOn (fun s ↦ (t - s) ^ (p - 1) * (s - x)) (Ioo x t) := by
      have hrl := riemannLiouvilleIntegrable_sub_rpow (α := p) (β := 1) hp (by norm_num) x t
      rw [riemannLiouvilleIntegrable_iff] at hrl
      have hmul : IntegrableOn
          (fun s ↦ Real.Gamma p * (((t - s) ^ (p - 1) / Real.Gamma p) • (s - x) ^ (1 : ℝ)))
          (Ioo x t) :=
        hrl.const_mul (Real.Gamma p)
      refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [smul_eq_mul, Real.rpow_one]
      field_simp [hG_p.ne']
    have hint_g : IntegrableOn (fun s ↦ ((t - s) ^ (p - 1) / Real.Gamma p) • g s) (Ioo x t) := by
      have hsub : Icc x t ⊆ Icc x b := Icc_subset_Icc_right ht.2
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub)
      have hmeas : AEStronglyMeasurable
          (fun s ↦ ((t - s) ^ (p - 1) / Real.Gamma p) • g s) (volume.restrict (Ioo x t)) := by
        have hm1 : AEStronglyMeasurable (fun s ↦ (t - s) ^ (p - 1) / Real.Gamma p)
            (volume.restrict (Ioo x t)) :=
          (((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo x t)).sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const _).aestronglyMeasurable
            measurableSet_Ioo)
        have hm2 : AEStronglyMeasurable g (volume.restrict (Ioo x t)) :=
          ((hg_cont.mono hsub).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
        exact hm1.smul hm2
      refine (hint0.const_mul (M / Real.Gamma p)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG_p)]
      have hgs := hM s ⟨hs.1.le, hs.2.le⟩
      rw [Real.norm_eq_abs] at hgs
      calc (t - s) ^ (p - 1) / Real.Gamma p * |g s|
          ≤ (t - s) ^ (p - 1) / Real.Gamma p * M :=
            mul_le_mul_of_nonneg_left hgs (div_nonneg (Real.rpow_nonneg hts.le _) hG_p.le)
        _ = M / Real.Gamma p * (t - s) ^ (p - 1) := by ring
    let maj : ℝ → ℝ := fun s ↦
      (modulusOn g x b δ / Real.Gamma p) * ((t - s) ^ (p - 1) +
        (1 / δ) * ((t - s) ^ (p - 1) * (s - x)))
    have hmaj_int : IntegrableOn maj (Ioo x t) :=
      (hint0.add (hint1.const_mul (1 / δ))).const_mul (modulusOn g x b δ / Real.Gamma p)
    have hpt_le : ∀ s ∈ Ioo x t,
        ‖((t - s) ^ (p - 1) / Real.Gamma p) • g s‖ ≤ maj s := fun s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG_p)]
      have hmod := norm_sub_le_one_add_div_mul_modulusOn hg_cont ⟨hs.1.le, hs.2.le.trans ht.2⟩
        ⟨le_rfl, ht.1.trans ht.2⟩ hδ
      rw [hg_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hmod
      dsimp [maj]
      calc (t - s) ^ (p - 1) / Real.Gamma p * |g s|
          ≤ (t - s) ^ (p - 1) / Real.Gamma p *
              ((1 + (s - x) / δ) * modulusOn g x b δ) :=
            mul_le_mul_of_nonneg_left hmod (div_nonneg (Real.rpow_nonneg hts.le _) hG_p.le)
        _ = modulusOn g x b δ / Real.Gamma p *
              ((t - s) ^ (p - 1) + 1 / δ * ((t - s) ^ (p - 1) * (s - x))) := by ring
    have hmono : ‖riemannLiouvilleIntegral p x g t‖ ≤ ∫ s in Ioo x t, maj s := by
      rw [riemannLiouvilleIntegral_def]
      refine norm_integral_le_of_norm_le hmaj_int ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall hpt_le
    have heval0 : (∫ s in Ioo x t, (t - s) ^ (p - 1)) = (t - x) ^ p / p := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (α := p) (β := 0) hp (by norm_num) hxt
      rw [riemannLiouvilleIntegral_def, zero_add, Real.Gamma_one, one_div] at hrl
      have hpull : (∫ s in Ioo x t, ((t - s) ^ (p - 1) / Real.Gamma p) • (s - x) ^ (0 : ℝ)) =
          (Real.Gamma p)⁻¹ * ∫ s in Ioo x t, (t - s) ^ (p - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        simp only [smul_eq_mul, Real.rpow_zero, mul_one, div_eq_mul_inv]
        ring
      rw [hpull] at hrl
      have hmul := congrArg (fun z ↦ Real.Gamma p * z) hrl
      rw [← mul_assoc, mul_inv_cancel₀ hG_p.ne', one_mul, add_zero, hG_rec] at hmul
      rw [hmul]
      field_simp [hp.ne', hG_p.ne']
    have heval1 : (∫ s in Ioo x t, (t - s) ^ (p - 1) * (s - x)) =
        (t - x) ^ (p + 1) / (p * (p + 1)) := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (α := p) (β := 1) hp (by norm_num) hxt
      have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [riemannLiouvilleIntegral_def, hG2, one_div] at hrl
      have hpull : (∫ s in Ioo x t, ((t - s) ^ (p - 1) / Real.Gamma p) • (s - x) ^ (1 : ℝ)) =
          (Real.Gamma p)⁻¹ * ∫ s in Ioo x t, (t - s) ^ (p - 1) * (s - x) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        simp only [smul_eq_mul, Real.rpow_one, div_eq_mul_inv]
        ring
      rw [hpull] at hrl
      have hmul := congrArg (fun z ↦ Real.Gamma p * z) hrl
      rw [← mul_assoc, mul_inv_cancel₀ hG_p.ne', one_mul,
        show p + 1 + 1 = (p + 1) + 1 by ring, Real.Gamma_add_one (by linarith : p + 1 ≠ 0),
        hG_rec] at hmul
      rw [hmul]
      field_simp [hp.ne', (by linarith : p + 1 ≠ 0), hG_p.ne']
    have hmaj_eval : (∫ s in Ioo x t, maj s) =
        (modulusOn g x b δ / Real.Gamma (p + 1)) *
          ((t - x) ^ p + (t - x) ^ (p + 1) / (δ * (p + 1))) := by
      dsimp [maj]
      rw [integral_const_mul, integral_add hint0 (hint1.const_mul (1 / δ)), integral_const_mul,
        heval0, heval1, hG_rec]
      field_simp [hp.ne', (by linarith : p + 1 ≠ 0), hG_p.ne', hδ.ne']
    rw [Real.norm_eq_abs] at hmono
    exact hmono.trans_eq hmaj_eval

/-- **Iterated Caputo fractional Taylor remainder bound**: for $0 < \alpha < 1$,
$\overline{n} \in \mathbb{N}$, $f : \mathbb{R} \to \mathbb{R}$ whose left and right iterated
Caputo derivatives $D_{\ast x}^{j\alpha} f$ on $[x, b]$ and $D_{x-}^{j\alpha} f$ on $[a, x]$ are
continuous for $j \le \overline{n} + 1$ and absolutely continuous for $j \le \overline{n}$,
$$|f(t) - f(x)| \le \frac{\omega_1(D_x^{(\overline{n}+1)\alpha} f, \delta)}
{\Gamma((\overline{n} + 1)\alpha + 1)} \left[ |t - x|^{(\overline{n}+1)\alpha} +
\frac{|t - x|^{(\overline{n}+1)\alpha + 1}}{\delta ((\overline{n} + 1)\alpha + 1)} \right]$$
for all $t \in [a, b]$ and $\delta > 0$. -/
theorem norm_sub_le_iteratedCaputo_modulus {nbar : ℕ} {α a b x t δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hcontL : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hacL : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hcontR : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hacR : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (ht : t ∈ Icc a b) :
    |f t - f x| ≤
      (iteratedCaputoModulus nbar α a b x f δ /
          Real.Gamma (((nbar + 1 : ℕ) : ℝ) * α + 1)) *
        (|t - x| ^ (((nbar + 1 : ℕ) : ℝ) * α) +
          |t - x| ^ (((nbar + 1 : ℕ) : ℝ) * α + 1) /
            (δ * (((nbar + 1 : ℕ) : ℝ) * α + 1))) := by
  set p : ℝ := ((nbar + 1 : ℕ) : ℝ) * α
  have hp : 0 < p := mul_pos (by positivity) hα0
  have hα_not_nat : α ≠ (Nat.ceil α : ℝ) := by
    rw [ceil_eq_one_of_Ioo hα0 hα1, Nat.cast_one]
    exact hα1.ne
  have hzeroL : ∀ j ∈ Finset.Icc 1 nbar, iteratedCaputoLeft j α x f x = 0 := fun j hj ↦
    iteratedCaputoLeft_self_of_pos (Finset.mem_Icc.mp hj).1 hα0 hα1 x f
  have hzeroR : ∀ j ∈ Finset.Icc 1 nbar, iteratedCaputoRight j α x f x = 0 := fun j hj ↦
    iteratedCaputoRight_self_of_pos (Finset.mem_Icc.mp hj).1 hα0 hα1 x f
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmod_nn : 0 ≤ iteratedCaputoModulus nbar α a b x f δ :=
    iteratedCaputoModulus_nonneg nbar α a b x f δ
  have hbr_nn : 0 ≤ |t - x| ^ p + |t - x| ^ (p + 1) / (δ * (p + 1)) := by positivity
  rcases le_total x t with hxt | htx
  · have hrep := iteratedCaputoLeft_eq_integral_modulus hα0 hα1 hcontL hacL hzeroL ⟨hxt, ht.2⟩
    have hg_zero : iteratedCaputoLeft (nbar + 1) α x f x = 0 := by
      rw [iteratedCaputoLeft_succ]
      exact caputoLeft_self hα_not_nat _
    have hbd := norm_riemannLiouvilleIntegral_sub_zero_le_modulus hp hδ
      (hcontL (nbar + 1) le_rfl) hg_zero ⟨hxt, ht.2⟩
    have htx_abs : t - x = |t - x| := (abs_of_nonneg (sub_nonneg.mpr hxt)).symm
    rw [← hrep, htx_abs] at hbd
    have hmod_le : modulusOn (iteratedCaputoLeft (nbar + 1) α x f) x b δ ≤
        iteratedCaputoModulus nbar α a b x f δ := by
      rw [iteratedCaputoModulus_def]
      exact le_max_left _ _
    exact hbd.trans (by gcongr)
  · have hrep := iteratedCaputoRight_eq_riemannLiouvilleIntegralRight_succ hα0 hα1
      hcontR hacR hzeroR ⟨ht.1, htx⟩
    let g : ℝ → ℝ := fun s ↦ iteratedCaputoRight (nbar + 1) α x f (t + x - s)
    have hrl_refl :
        riemannLiouvilleIntegralRight p x (iteratedCaputoRight (nbar + 1) α x f) t =
          riemannLiouvilleIntegral p t g x := by
      rw [riemannLiouvilleIntegralRight_eq_left_comp_sub p t x _ t, show t + x - t = x by ring]
    have hg_cont : ContinuousOn g (Icc t x) :=
      (hcontR (nbar + 1) le_rfl).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩
    have hg_zero : g t = 0 := by
      dsimp [g]
      rw [show t + x - t = x by ring, iteratedCaputoRight_succ]
      exact caputoRight_self hα_not_nat _
    have hbd :=
      norm_riemannLiouvilleIntegral_sub_zero_le_modulus hp hδ hg_cont hg_zero ⟨htx, le_rfl⟩
    rw [← hrl_refl, ← hrep] at hbd
    have hmod_g : modulusOn g t x δ ≤ iteratedCaputoModulus nbar α a b x f δ := by
      have h1 : modulusOn g t x δ ≤ modulusOn (iteratedCaputoRight (nbar + 1) α x f) a x δ :=
        modulusOn_le (modulusOn_nonneg _ _ _ _) fun u hu v hv huv ↦ by
          dsimp [g]
          refine norm_sub_le_modulusOn (hcontR (nbar + 1) le_rfl)
            ⟨by linarith [ht.1, hu.2], by linarith [hu.1]⟩
            ⟨by linarith [ht.1, hv.2], by linarith [hv.1]⟩ ?_
          rw [show (t + x - u) - (t + x - v) = v - u by ring, abs_sub_comm]
          exact huv
      exact h1.trans (by rw [iteratedCaputoModulus_def]; exact le_max_right _ _)
    have hxt_abs : x - t = |t - x| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htx)]
    rw [hxt_abs] at hbd
    exact hbd.trans (by gcongr)

/-- **Iterated Caputo fractional neural network pointwise approximation rate**: for $m \ge 1$,
$0 < \alpha < 1$, $n^{1 - \alpha} > 2$, $\lceil na \rceil \le \lfloor nb \rfloor$, $x \in [a, b]$,
and $f$ having continuous left and right iterated Caputo derivatives up to order $\overline{n} + 1$
and absolutely continuous iterates up to order $\overline{n}$,
$$|A_n(f, x) - f(x)| \le \frac{2 (1 + 4^m)^{1/(2m)}
\omega_1(D_x^{(\overline{n}+1)\alpha} f, \delta)}
{\Gamma((\overline{n} + 1)\alpha + 1)} \left\{ \left[ \frac{1}{n^{(\overline{n}+1)\alpha^2}} +
\frac{(b - a)^{(\overline{n}+1)\alpha}}{4m (n^{1-\alpha} - 2)^{2m}} \right] +
\frac{1}{\delta ((\overline{n}+1)\alpha + 1)} \left[
\frac{1}{n^{\alpha[(\overline{n}+1)\alpha + 1]}} +
\frac{(b - a)^{(\overline{n}+1)\alpha + 1}}{4m (n^{1-\alpha} - 2)^{2m}} \right] \right\}$$
for all $\delta > 0$. -/
theorem norm_intervalNeuralNet_sub_le_iteratedCaputo {m n nbar : ℕ} (hm : 1 ≤ m)
    {a b α δ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → ℝ}
    (hcontL : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hacL : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hcontR : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hacR : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (hx : x ∈ Icc a b) :
    |intervalNeuralNet m n a b f x - f x| ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          iteratedCaputoModulus nbar α a b x f δ /
          Real.Gamma (((nbar + 1 : ℕ) : ℝ) * α + 1)) *
        ((1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) +
            (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α) /
              (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) +
          (1 / (δ * (((nbar + 1 : ℕ) : ℝ) * α + 1))) *
            (1 / (n : ℝ) ^ (α * (((nbar + 1 : ℕ) : ℝ) * α + 1)) +
              (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α + 1) /
                (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set p : ℝ := ((nbar + 1 : ℕ) : ℝ) * α
  have hp : 0 < p := mul_pos (by positivity) hα0
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmod_nn : 0 ≤ iteratedCaputoModulus nbar α a b x f δ :=
    iteratedCaputoModulus_nonneg nbar α a b x f δ
  let C : ℝ := iteratedCaputoModulus nbar α a b x f δ / Real.Gamma (p + 1)
  have hC_nn : 0 ≤ C := div_nonneg hmod_nn hG_pos.le
  let g : ℝ → ℝ := fun t ↦ C * (|t - x| ^ p + |t - x| ^ (p + 1) / (δ * (p + 1)))
  have hpt : ∀ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      |f ((k : ℝ) / n) - f x| ≤ g ((k : ℝ) / n) := fun k hk ↦
    norm_sub_le_iteratedCaputo_modulus hα0 hα1 hδ hcontL hacL hcontR hacR
      ((div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk)
  have hsub_le :
      ‖∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ ≤
        ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) * g ((k : ℝ) / n) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
    exact mul_le_mul_of_nonneg_left (hpt k hk) (algebraicActivation_nonneg hm _)
  have hsum_g :
      (∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) * g ((k : ℝ) / n)) =
        C * ((∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
                algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
              (1 / (δ * (p + 1))) *
                ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
                  algebraicActivation m ((n : ℝ) * x - k) *
                    |(k : ℝ) / (n : ℝ) - x| ^ (p + 1)) := by
    dsimp [g]
    rw [Finset.mul_sum (s := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))),
      ← Finset.sum_add_distrib,
      Finset.mul_sum (s := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hd : 0 < 1 / (n : ℝ) ^ α := one_div_pos.mpr (Real.rpow_pos_of_pos hn_rpos α)
  have hnd_eq : (n : ℝ) * (1 / (n : ℝ) ^ α) = (n : ℝ) ^ (1 - α) := by
    rw [mul_one_div, Real.rpow_sub hn_rpos, Real.rpow_one]
  have hnd : 2 < (n : ℝ) * (1 / (n : ℝ) ^ α) := hnd_eq ▸ hn
  have hmom1 := sum_tail_rpow_le hm hn_pos hd hnd hp hx
  have hmom2 := sum_tail_rpow_le hm hn_pos hd hnd (by linarith : 0 < p + 1) hx
  have hd_p : (1 / (n : ℝ) ^ α) ^ p = 1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) := by
    rw [one_div, Real.inv_rpow (Real.rpow_nonneg hn_rpos.le α), ← Real.rpow_mul hn_rpos.le,
      one_div]
    congr 2
    dsimp [p]
    ring
  have hd_p1 : (1 / (n : ℝ) ^ α) ^ (p + 1) =
      1 / (n : ℝ) ^ (α * (((nbar + 1 : ℕ) : ℝ) * α + 1)) := by
    rw [one_div, Real.inv_rpow (Real.rpow_nonneg hn_rpos.le α), ← Real.rpow_mul hn_rpos.le,
      one_div]
  rw [hd_p, hnd_eq] at hmom1
  rw [hd_p1, hnd_eq] at hmom2
  have hnorm := norm_intervalNeuralNet_sub_le hm n hceil f hx
  rw [Real.norm_eq_abs] at hnorm
  have h2m_nn : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
  calc |intervalNeuralNet m n a b f x - f x|
      ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          ‖∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
              algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ := hnorm
    _ ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          (C * ((∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
                  algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
                (1 / (δ * (p + 1))) *
                  ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
                    algebraicActivation m ((n : ℝ) * x - k) *
                      |(k : ℝ) / (n : ℝ) - x| ^ (p + 1))) := by
          rw [← hsum_g]
          exact mul_le_mul_of_nonneg_left hsub_le h2m_nn
    _ ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          (C * ((1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) +
                  (b - a) ^ p / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) +
                (1 / (δ * (p + 1))) *
                  (1 / (n : ℝ) ^ (α * (((nbar + 1 : ℕ) : ℝ) * α + 1)) +
                    (b - a) ^ (p + 1) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))))) := by
          gcongr
    _ = (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
            iteratedCaputoModulus nbar α a b x f δ /
            Real.Gamma (((nbar + 1 : ℕ) : ℝ) * α + 1)) *
          ((1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) +
              (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α) /
                (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) +
            (1 / (δ * (((nbar + 1 : ℕ) : ℝ) * α + 1))) *
              (1 / (n : ℝ) ^ (α * (((nbar + 1 : ℕ) : ℝ) * α + 1)) +
                (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α + 1) /
                  (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
          dsimp [C, p]
          ring

/-- Pointwise convergence $\lim_{n \to \infty} A_n(f, x) = f(x)$ under iterated Caputo
regularity hypotheses on $[a, b]$. -/
theorem tendsto_intervalNeuralNet_iteratedCaputo {m nbar : ℕ} (hm : 1 ≤ m)
    {a b α x : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ}
    (hcontL : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hacL : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hcontR : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hacR : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ intervalNeuralNet m n a b f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  set p : ℝ := ((nbar + 1 : ℕ) : ℝ) * α
  have hp : 0 < p := mul_pos (by positivity) hα0
  let pre : ℝ := 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
    iteratedCaputoModulus nbar α a b x f 1 / Real.Gamma (p + 1)
  let B : ℕ → ℝ := fun n ↦ pre *
    ((1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) +
        (b - a) ^ p / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) +
      (1 / (1 * (p + 1))) *
        (1 / (n : ℝ) ^ (α * (p + 1)) +
          (b - a) ^ (p + 1) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))))
  have hlim_rpow : ∀ {q : ℝ}, 0 < q →
      Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ q) atTop (𝓝 0) := fun {q} hq ↦ by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  have hlim_tail : ∀ C : ℝ,
      Tendsto (fun n : ℕ ↦ C / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
        atTop (𝓝 0) := fun C ↦ by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α) - 2) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hrpow
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 * m ≠ 0)).comp hsub
    have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop h4m hpow)).const_mul C
  have hlim_B : Tendsto B atTop (𝓝 0) := by
    have h1 :=
      hlim_rpow (mul_pos (by positivity : (0 : ℝ) < ((nbar + 1 : ℕ) : ℝ)) (sq_pos_of_pos hα0))
    have h2 := hlim_tail ((b - a) ^ p)
    have h3 := hlim_rpow (mul_pos hα0 (by linarith : 0 < p + 1))
    have h4 := hlim_tail ((b - a) ^ (p + 1))
    simpa [B] using ((h1.add h2).add ((h3.add h4).const_mul (1 / (1 * (p + 1))))).const_mul pre
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ceil_le_floor hab
  have hev_le : ∀ᶠ n : ℕ in atTop, |intervalNeuralNet m n a b f x - f x| ≤ B n := by
    filter_upwards [hev_rpow, eventually_ge_atTop N₀] with n hn_rpow hn_N₀
    exact norm_intervalNeuralNet_sub_le_iteratedCaputo hm hα0 hα1 zero_lt_one hn_rpow
      (hN₀ n hn_N₀) hcontL hacL hcontR hacR hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_B (Eventually.of_forall fun _ ↦ abs_nonneg _) hev_le

/-- Iterated Caputo pointwise approximation rate specialized to
$\delta = \frac{1}{(\overline{n} + 1)\alpha + 1}$:
$$|A_n(f, x) - f(x)| \le \frac{2 (1 + 4^m)^{1/(2m)}
\omega_1(D_x^{(\overline{n}+1)\alpha} f, ((\overline{n}+1)\alpha + 1)^{-1})}
{\Gamma((\overline{n} + 1)\alpha + 1)} \left\{ \left[ \frac{1}{n^{(\overline{n}+1)\alpha^2}} +
\frac{(b - a)^{(\overline{n}+1)\alpha}}{4m (n^{1-\alpha} - 2)^{2m}} \right] + \left[
\frac{1}{n^{\alpha[(\overline{n}+1)\alpha + 1]}} +
\frac{(b - a)^{(\overline{n}+1)\alpha + 1}}{4m (n^{1-\alpha} - 2)^{2m}} \right] \right\}.$$ -/
theorem norm_intervalNeuralNet_sub_le_iteratedCaputo_cor {m n nbar : ℕ} (hm : 1 ≤ m)
    {a b α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → ℝ}
    (hcontL : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hacL : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hcontR : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hacR : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (hx : x ∈ Icc a b) :
    |intervalNeuralNet m n a b f x - f x| ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          iteratedCaputoModulus nbar α a b x f
            (1 / (((nbar + 1 : ℕ) : ℝ) * α + 1)) /
          Real.Gamma (((nbar + 1 : ℕ) : ℝ) * α + 1)) *
        ((1 / (n : ℝ) ^ (((nbar + 1 : ℕ) : ℝ) * α ^ 2) +
            (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α) /
              (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) +
          (1 / (n : ℝ) ^ (α * (((nbar + 1 : ℕ) : ℝ) * α + 1)) +
            (b - a) ^ (((nbar + 1 : ℕ) : ℝ) * α + 1) /
              (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
  have hp1 : (0 : ℝ) < ((nbar + 1 : ℕ) : ℝ) * α + 1 := by positivity
  have hδ : 0 < 1 / (((nbar + 1 : ℕ) : ℝ) * α + 1) := one_div_pos.mpr hp1
  have h := norm_intervalNeuralNet_sub_le_iteratedCaputo hm hα0 hα1 hδ hn hceil
    hcontL hacL hcontR hacR hx
  have hcancel :
      1 / ((1 / (((nbar + 1 : ℕ) : ℝ) * α + 1)) * (((nbar + 1 : ℕ) : ℝ) * α + 1)) = 1 := by
    rw [one_div_mul_cancel hp1.ne', div_one]
  rwa [hcancel, one_mul] at h

/-- Pointwise convergence conclusion for the specialized
$\delta = ((\overline{n}+1)\alpha + 1)^{-1}$ iterated Caputo approximation bound. -/
theorem tendsto_intervalNeuralNet_iteratedCaputo_cor {m nbar : ℕ} (hm : 1 ≤ m)
    {a b α x : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ}
    (hcontL : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoLeft j α x f) (Icc x b))
    (hacL : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j α x f) x b)
    (hcontR : ∀ j ≤ nbar + 1, ContinuousOn (iteratedCaputoRight j α x f) (Icc a x))
    (hacR : ∀ j ≤ nbar, AbsolutelyContinuousOnInterval (iteratedCaputoRight j α x f) a x)
    (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ intervalNeuralNet m n a b f x) atTop (𝓝 (f x)) :=
  tendsto_intervalNeuralNet_iteratedCaputo hm hab hα0 hα1 hcontL hacL hcontR hacR hx

/-! ### Singular Cantor Sharpness Check and Concrete Non-Vacuity Witnesses -/

/-- Sharpness check for the iterated Caputo Taylor remainder bound: on $[0, 1]$ with $x = 0$,
any $\overline{n} \in \mathbb{N}$, $\alpha = 1/2$, and $\delta = 1$, the singular Cantor function
$f$ has $f' = 0$ almost everywhere, so all iterated Caputo derivatives vanish identically
($D_{\ast 0}^{k \cdot (1/2)} f \equiv 0$, $D_{0-}^{k \cdot (1/2)} f \equiv 0$ for all $k \ge 1$)
and are continuous on $[0, 1]$ and $[0, 0]$ respectively, yet $|f(1) - f(0)| = 1 > 0$. Thus the
absolute continuity hypothesis in `norm_sub_le_iteratedCaputo_modulus` cannot be dropped in
favor of $f' \in L^\infty$ alone. -/
theorem cantorFunction_iteratedCaputo_counterexample (nbar : ℕ) :
    ∃ f : ℝ → ℝ,
      (∀ᵐ t : ℝ, deriv f t = 0) ∧
      (∀ k : ℕ, ContinuousOn (iteratedCaputoLeft k (1 / 2) 0 f) (Icc 0 1)) ∧
      (∀ k : ℕ, ContinuousOn (iteratedCaputoRight k (1 / 2) 0 f) (Icc 0 0)) ∧
      iteratedCaputoModulus nbar (1 / 2) 0 1 0 f 1 = 0 ∧
      |f 1 - f 0| = 1 := by
  have hae_zero : ∀ᵐ t : ℝ, deriv TauCeti.cantorFunction t = 0 := by
    filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with t ht
    exact ht.deriv
  have hcap1 : ∀ y : ℝ, caputoLeft (1 / 2) 0 TauCeti.cantorFunction y = 0 := fun y ↦ by
    rcases lt_or_ge y 0 with hy | hy
    · exact caputoLeft_of_lt hy _
    · rw [caputoLeft_eq_rl_deriv (by norm_num) (by norm_num) hy, riemannLiouvilleIntegral_def]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae_zero] with s hs _
      simp [hs]
  have hL1 : iteratedCaputoLeft 1 (1 / 2) 0 TauCeti.cantorFunction = 0 := funext hcap1
  have hiter_zero : ∀ j : ℕ, iteratedCaputoLeft (j + 1) (1 / 2) 0 TauCeti.cantorFunction = 0 := by
    intro j
    induction j with
    | zero => exact hL1
    | succ j ih =>
      ext y
      rw [iteratedCaputoLeft_succ, ih]
      have hnot : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
        rw [ceil_eq_one_of_Ioo (by norm_num) (by norm_num), Nat.cast_one]; norm_num
      rcases lt_or_ge y 0 with hy | hy
      · exact caputoLeft_of_lt hy _
      · rw [caputoLeft_of_not_nat hy hnot, MeasureTheory.caputoDerivOrder_zero]
        rfl
  refine ⟨TauCeti.cantorFunction, hae_zero, ?_, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero => simpa using TauCeti.continuous_cantorFunction.continuousOn
    | succ k =>
      rw [hiter_zero k]
      exact continuousOn_const
  · intro k
    rw [show (Icc (0 : ℝ) 0) = {0} from Icc_self 0]
    exact continuousOn_singleton _ _
  · rw [iteratedCaputoModulus_def, hiter_zero nbar]
    have hmodL : modulusOn (0 : ℝ → ℝ) 0 1 1 = 0 :=
      le_antisymm (modulusOn_le le_rfl fun _ _ _ _ _ ↦ by simp) (modulusOn_nonneg _ _ _ _)
    have hmodR : modulusOn (iteratedCaputoRight (nbar + 1) (1 / 2) 0 TauCeti.cantorFunction) 0 0 1 =
        0 := by
      refine le_antisymm (modulusOn_le le_rfl fun u hu v hv _ ↦ ?_) (modulusOn_nonneg _ _ _ _)
      obtain rfl : u = 0 := le_antisymm hu.2 hu.1
      obtain rfl : v = 0 := le_antisymm hv.2 hv.1
      simp
    rw [hmodL, hmodR, max_self]
  · rw [TauCeti.cantorFunction_one, TauCeti.cantorFunction_zero]
    norm_num

/-- Non-vacuity witness for $\overline{n} = 0$: for $[a, b] = [0, 1]$, $x = 1/2$, $\alpha = 1/2$,
$m = 1$, $n = 9$ ($9^{1 - 1/2} = 3 > 2$), and $f(t) = (t - 1/2)^2$, all iterated Caputo
regularity hypotheses are jointly satisfied and the neural network approximation error satisfies
the specialized upper bound. -/
theorem iteratedCaputo_witness_sq :
    let a : ℝ := 0
    let b : ℝ := 1
    let x : ℝ := 1 / 2
    let f : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 2
    (∀ j ≤ 1, ContinuousOn (iteratedCaputoLeft j (1 / 2) x f) (Icc x b)) ∧
    (∀ j ≤ 0, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j (1 / 2) x f) x b) ∧
    (∀ j ≤ 1, ContinuousOn (iteratedCaputoRight j (1 / 2) x f) (Icc a x)) ∧
    (∀ j ≤ 0, AbsolutelyContinuousOnInterval (iteratedCaputoRight j (1 / 2) x f) a x) ∧
    |intervalNeuralNet 1 9 a b f x - f x| ≤
      (2 * (1 + (4 : ℝ) ^ 1) ^ (1 / (2 * (1 : ℝ))) *
          iteratedCaputoModulus 0 (1 / 2) a b x f
            (1 / (((0 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) /
          Real.Gamma (((0 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) *
        ((1 / (9 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * (1 / 2) ^ 2) +
            (b - a) ^ (((0 + 1 : ℕ) : ℝ) * (1 / 2)) /
              (4 * (1 : ℝ) * ((9 : ℝ) ^ (1 - (1 / 2 : ℝ)) - 2) ^ (2 * 1))) +
          (1 / (9 : ℝ) ^ ((1 / 2) * (((0 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) +
            (b - a) ^ (((0 + 1 : ℕ) : ℝ) * (1 / 2) + 1) /
              (4 * (1 : ℝ) * ((9 : ℝ) ^ (1 - (1 / 2 : ℝ)) - 2) ^ (2 * 1)))) := by
  intro a b x f
  have hα_not_nat : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
    rw [ceil_eq_one_of_Ioo (by norm_num) (by norm_num), Nat.cast_one]; norm_num
  have hf_cd : ContDiffOn ℝ (Nat.ceil (1 / 2 : ℝ)) f (Icc a b) := by
    rw [ceil_eq_one_of_Ioo (by norm_num) (by norm_num)]
    exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
  have hcontL : ∀ j ≤ 1, ContinuousOn (iteratedCaputoLeft j (1 / 2) x f) (Icc x b) := by
    intro j hj
    interval_cases j
    · simpa [f] using hf_cd.continuousOn.mono (Icc_subset_Icc_left (by norm_num))
    · simpa using continuousOn_caputoLeft_left_of_not_nat hα_not_nat
        (hf_cd.mono (Icc_subset_Icc_left (by norm_num))) (by norm_num)
  have hacL : ∀ j ≤ 0, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j (1 / 2) x f) x b := by
    intro j hj
    interval_cases j
    have hcd1 : ContDiffOn ℝ 1 f (uIcc x b) := by
      rw [uIcc_of_le (by norm_num)]
      exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
    simpa using hcd1.absolutelyContinuousOnInterval
  have hcontR : ∀ j ≤ 1, ContinuousOn (iteratedCaputoRight j (1 / 2) x f) (Icc a x) := by
    intro j hj
    interval_cases j
    · simpa [f] using hf_cd.continuousOn.mono (Icc_subset_Icc_right (by norm_num))
    · simpa using continuousOn_caputoRight_right_of_not_nat hα_not_nat
        (hf_cd.mono (Icc_subset_Icc_right (by norm_num))) (by norm_num)
  have hacR : ∀ j ≤ 0, AbsolutelyContinuousOnInterval (iteratedCaputoRight j (1 / 2) x f) a x := by
    intro j hj
    interval_cases j
    have hcd1 : ContDiffOn ℝ 1 f (uIcc a x) := by
      rw [uIcc_of_le (by norm_num)]
      exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
    simpa using hcd1.absolutelyContinuousOnInterval
  have hn : (2 : ℝ) < ((9 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [Nat.cast_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hceil : Int.ceil (((9 : ℕ) : ℝ) * a) ≤ Int.floor (((9 : ℕ) : ℝ) * b) := by
    dsimp [a, b]
    norm_num
  have hx_mem : x ∈ Icc a b := ⟨by norm_num, by norm_num⟩
  refine ⟨hcontL, hacL, hcontR, hacR, ?_⟩
  simpa using norm_intervalNeuralNet_sub_le_iteratedCaputo_cor (m := 1) (n := 9) (nbar := 0)
    le_rfl (by norm_num) (by norm_num) hn hceil
    hcontL hacL hcontR hacR hx_mem

/-- Non-vacuity witness for genuine multi-step iteration
($\overline{n} = 1$, i.e. $\overline{n} + 1 = 2$): for $[a, b] = [0, 1]$, $x = 1/2$, $\alpha = 1/2$,
$m = 1$, $n = 9$, and $f(t) = (t - 1/2)^2$, $(D_{\ast (1/2)}^{1/2} f)(t) =
\frac{8}{3\sqrt{\pi}}(t - 1/2)^{3/2}$ on $[1/2, 1]$ is continuously differentiable (hence
absolutely continuous) and $(D_{\ast (1/2)}^{2 \cdot (1/2)} f)(t) = 2(t - 1/2)$ is continuous on
$[1/2, 1]$ (and symmetrically for $D_{(1/2)-}^{j \cdot (1/2)} f$ on $[0, 1/2]$), so all hypotheses
of the iterated Caputo theorems hold jointly for $\overline{n} = 1$. -/
theorem iteratedCaputo_witness_nbar_one :
    let a : ℝ := 0
    let b : ℝ := 1
    let x : ℝ := 1 / 2
    let f : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 2
    (∀ j ≤ 2, ContinuousOn (iteratedCaputoLeft j (1 / 2) x f) (Icc x b)) ∧
    (∀ j ≤ 1, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j (1 / 2) x f) x b) ∧
    (∀ j ≤ 2, ContinuousOn (iteratedCaputoRight j (1 / 2) x f) (Icc a x)) ∧
    (∀ j ≤ 1, AbsolutelyContinuousOnInterval (iteratedCaputoRight j (1 / 2) x f) a x) ∧
    |intervalNeuralNet 1 9 a b f x - f x| ≤
      (2 * (1 + (4 : ℝ) ^ 1) ^ (1 / (2 * (1 : ℝ))) *
          iteratedCaputoModulus 1 (1 / 2) a b x f
            (1 / (((1 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) /
          Real.Gamma (((1 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) *
        ((1 / (9 : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (1 / 2) ^ 2) +
            (b - a) ^ (((1 + 1 : ℕ) : ℝ) * (1 / 2)) /
              (4 * (1 : ℝ) * ((9 : ℝ) ^ (1 - (1 / 2 : ℝ)) - 2) ^ (2 * 1))) +
          (1 / (9 : ℝ) ^ ((1 / 2) * (((1 + 1 : ℕ) : ℝ) * (1 / 2) + 1)) +
            (b - a) ^ (((1 + 1 : ℕ) : ℝ) * (1 / 2) + 1) /
              (4 * (1 : ℝ) * ((9 : ℝ) ^ (1 - (1 / 2 : ℝ)) - 2) ^ (2 * 1)))) := by
  intro a b x f
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let h₁ : ℝ → ℝ := fun t ↦ (8 / (3 * Real.sqrt Real.pi)) * (t - 1 / 2) ^ (3 / 2 : ℝ)
  let d₁ : ℝ → ℝ := fun t ↦ (4 / Real.sqrt Real.pi) * (t - 1 / 2) ^ (1 / 2 : ℝ)
  have hderiv_f : ∀ s : ℝ, deriv f s = 2 * (s - 1 / 2) := fun s ↦ by
    have hd : HasDerivAt f (2 * (s - 1 / 2) ^ (2 - 1) * 1) s :=
      ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 2
    rw [hd.deriv]
    ring
  have hiter1_on : ∀ t ∈ Icc x b, iteratedCaputoLeft 1 (1 / 2) x f t = h₁ t := by
    intro t ht
    rw [iteratedCaputoLeft_succ, iteratedCaputoLeft_zero,
      caputoLeft_eq_rl_deriv (by norm_num) (by norm_num) ht.1,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rcases eq_or_lt_of_le ht.1 with rfl | hxt
    · dsimp [h₁, x]
      rw [sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
      simp
    · have hcongr : riemannLiouvilleIntegral (1 / 2) x (deriv f) t =
          2 * riemannLiouvilleIntegral (1 / 2) x (fun s ↦ (s - x) ^ (1 : ℝ)) t := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [hderiv_f, Real.rpow_one, smul_eq_mul]
        dsimp [x]
        ring
      rw [hcongr, riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := 1)
        (by norm_num) (by norm_num) hxt]
      have hG_two : Real.Gamma ((1 : ℝ) + 1) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      have hG1 : Real.Gamma ((1 / 2 : ℝ) + 1 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
        rw [show (1 / 2 : ℝ) + 1 + 1 = (3 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      have hh₁ : h₁ t = (8 / (3 * Real.sqrt Real.pi)) * (t - x) ^ (3 / 2 : ℝ) := rfl
      rw [hh₁, hG_two, hG1, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      field_simp [hsqrt_pi.ne']
      norm_num
  have hd_at_of_gt : ∀ t : ℝ, x < t → HasDerivAt h₁ (d₁ t) t := fun t hxt ↦ by
    have hsub_ne : t - 1 / 2 ≠ 0 := by dsimp [x] at hxt; linarith
    have hrpow : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ (3 / 2 : ℝ))
        (1 * (3 / 2 : ℝ) * (t - 1 / 2) ^ ((3 / 2 : ℝ) - 1)) t :=
      ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).rpow_const (Or.inl hsub_ne)
    have hmul : HasDerivAt
        (fun s : ℝ ↦ (8 / (3 * Real.sqrt Real.pi)) * (s - 1 / 2) ^ (3 / 2 : ℝ))
        ((8 / (3 * Real.sqrt Real.pi)) *
          (1 * (3 / 2 : ℝ) * (t - 1 / 2) ^ ((3 / 2 : ℝ) - 1))) t :=
      hrpow.const_mul (8 / (3 * Real.sqrt Real.pi))
    exact hmul.congr_deriv (by
      dsimp [d₁]
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      ring)
  have hhasDeriv_h₁ : ∀ t ∈ Icc x b, HasDerivWithinAt h₁ (d₁ t) (Icc x b) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hxt
    · have h0 : d₁ x = 0 := by
        dsimp [d₁, x]
        simp
      rw [h0, hasDerivWithinAt_iff_tendsto_slope]
      have hslope_eq : EqOn (fun s ↦ (8 / (3 * Real.sqrt Real.pi)) * (s - x) ^ (1 / 2 : ℝ))
          (slope h₁ x) (Icc x b \ {x}) := by
        intro s hs
        have hxs : 0 < s - x := sub_pos.mpr (lt_of_le_of_ne hs.1.1 (Ne.symm hs.2))
        rw [slope_def_field]
        have hh₁ : ∀ u : ℝ, h₁ u = (8 / (3 * Real.sqrt Real.pi)) * (u - x) ^ (3 / 2 : ℝ) :=
          fun _ ↦ rfl
        rw [hh₁ s, hh₁ x, sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
          mul_zero, sub_zero, show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num,
          Real.rpow_add hxs, Real.rpow_one]
        field_simp [hxs.ne']
      have htend : Tendsto (fun s : ℝ ↦ (8 / (3 * Real.sqrt Real.pi)) * (s - x) ^ (1 / 2 : ℝ))
          (𝓝[Icc x b \ {x}] x) (𝓝 0) := by
        have hcont : ContinuousAt
            (fun s : ℝ ↦ (8 / (3 * Real.sqrt Real.pi)) * (s - x) ^ (1 / 2 : ℝ)) x :=
          continuousAt_const.mul
            (((continuous_id.sub continuous_const).rpow_const
              (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).continuousAt)
        simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          hcont.continuousWithinAt.tendsto
      exact htend.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hslope_eq)
    · exact (hd_at_of_gt t hxt).hasDerivWithinAt
  have hcont_h₁ : ContinuousOn h₁ (Icc x b) := fun t ht ↦ (hhasDeriv_h₁ t ht).continuousWithinAt
  have hcont_d₁ : ContinuousOn d₁ (Icc x b) :=
    continuousOn_const.mul
      (((continuous_id.sub continuous_const).rpow_const
        (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).continuousOn)
  have hac_h₁ : AbsolutelyContinuousOnInterval h₁ x b := by
    have hcont_d₁_u : ContinuousOn d₁ (uIcc x b) := by
      rwa [uIcc_of_le (by norm_num : x ≤ b)]
    have hint_d₁ : IntervalIntegrable d₁ volume x b := hcont_d₁_u.intervalIntegrable
    have hac_int : AbsolutelyContinuousOnInterval (fun t ↦ h₁ x + ∫ u in x..t, d₁ u) x b :=
      (contDiffOn_const (c := h₁ x)).absolutelyContinuousOnInterval.add
        (hint_d₁.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac_int.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : x ≤ b)] at ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hcont_h₁.mono (Icc_subset_Icc_right ht.2))
      (fun u hu ↦ hd_at_of_gt u hu.1)
      (hint_d₁.mono_set (uIcc_subset_uIcc_left
        (by rwa [uIcc_of_le (by norm_num : x ≤ b)])))
    dsimp only
    linarith
  have hiter2_on : ∀ t ∈ Icc x b, iteratedCaputoLeft 2 (1 / 2) x f t = 2 * (t - x) := by
    intro t ht
    rw [iteratedCaputoLeft_succ, caputoLeft_eq_rl_deriv (by norm_num) (by norm_num) ht.1,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rcases eq_or_lt_of_le ht.1 with rfl | hxt
    · simp
    · have hcongr :
          riemannLiouvilleIntegral (1 / 2) x (deriv (iteratedCaputoLeft 1 (1 / 2) x f)) t =
          (4 / Real.sqrt Real.pi) *
            riemannLiouvilleIntegral (1 / 2) x (fun s ↦ (s - x) ^ (1 / 2 : ℝ)) t := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_mem : s ∈ Ioo x b := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hnhds : Icc x b ∈ 𝓝 s := Icc_mem_nhds hs_mem.1 hs_mem.2
        have hderiv_eq : deriv (iteratedCaputoLeft 1 (1 / 2) x f) s = deriv h₁ s :=
          Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem hnhds hiter1_on)
        have hd_h₁ : deriv h₁ s = d₁ s := (hd_at_of_gt s hs_mem.1).deriv
        rw [hderiv_eq, hd_h₁, smul_eq_mul]
        dsimp [d₁]
        ring
      rw [hcongr, riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := 1 / 2)
        (by norm_num) (by norm_num) hxt]
      have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hG2 : Real.Gamma ((1 / 2 : ℝ) + 1 / 2 + 1) = 1 := by
        rw [show (1 / 2 : ℝ) + 1 / 2 + 1 = (1 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hG32, hG2, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, div_one]
      field_simp [hsqrt_pi.ne']
      norm_num
  have hcontL : ∀ j ≤ 2, ContinuousOn (iteratedCaputoLeft j (1 / 2) x f) (Icc x b) := by
    intro j hj
    interval_cases j
    · rw [iteratedCaputoLeft_zero]
      exact ((continuous_id.sub continuous_const).pow 2).continuousOn
    · exact hcont_h₁.congr hiter1_on
    · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).congr hiter2_on
  have hacL : ∀ j ≤ 1, AbsolutelyContinuousOnInterval (iteratedCaputoLeft j (1 / 2) x f) x b := by
    intro j hj
    interval_cases j
    · have hcd1 : ContDiffOn ℝ 1 f (uIcc x b) := by
        rw [uIcc_of_le (by norm_num)]
        exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
      simp [hcd1.absolutelyContinuousOnInterval]
    · exact hac_h₁.congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : x ≤ b)] at ht
        exact (hiter1_on t ht).symm
  have hsymm : (fun s : ℝ ↦ f (2 * x - s)) = f := by
    ext s
    dsimp [f, x]
    ring
  have hright_eq : ∀ j : ℕ, ∀ y : ℝ,
      iteratedCaputoRight j (1 / 2) x f y = iteratedCaputoLeft j (1 / 2) x f (2 * x - y) :=
    fun j y ↦ by rw [iteratedCaputoRight_eq_left_comp_sub, hsymm]
  have hcontR : ∀ j ≤ 2, ContinuousOn (iteratedCaputoRight j (1 / 2) x f) (Icc a x) := by
    intro j hj
    have h1 : ContinuousOn (fun y ↦ iteratedCaputoLeft j (1 / 2) x f (2 * x - y)) (Icc a x) :=
      (hcontL j hj).comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ ⟨by dsimp [a, b, x] at hy ⊢; linarith [hy.2],
          by dsimp [a, b, x] at hy ⊢; linarith [hy.1]⟩
    exact h1.congr fun y _ ↦ hright_eq j y
  have hacR : ∀ j ≤ 1, AbsolutelyContinuousOnInterval (iteratedCaputoRight j (1 / 2) x f) a x := by
    intro j hj
    have hrefl := absolutelyContinuousOnInterval_comp_const_sub (hacL j hj).symm
    have hbx : 2 * x - b = a := by dsimp [a, b, x]; norm_num
    rw [hbx] at hrefl
    exact hrefl.symm.congr fun y _ ↦ (hright_eq j y).symm
  have hn : (2 : ℝ) < ((9 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [Nat.cast_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hceil : Int.ceil (((9 : ℕ) : ℝ) * a) ≤ Int.floor (((9 : ℕ) : ℝ) * b) := by
    dsimp [a, b]
    norm_num
  have hx_mem : x ∈ Icc a b := ⟨by norm_num, by norm_num⟩
  refine ⟨hcontL, hacL, hcontR, hacR, ?_⟩
  simpa using norm_intervalNeuralNet_sub_le_iteratedCaputo_cor (m := 1) (n := 9) (nbar := 1)
    le_rfl (by norm_num) (by norm_num) hn hceil
    hcontL hacL hcontR hacR hx_mem

end IteratedTaylor

end Papers.arxiv_2202_07425
