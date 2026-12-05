module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Resolvent
public import Papers.arxiv_2202_13357.IVPComparison

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Section 2.3 (Part I): Multinomial Mittag-Leffler Kernels and Volterra Resolvent

Formalizes the multinomial Mittag-Leffler properties (`\ref{rem:Esymm}`, `\ref{lem:beta<1}` and
its sharpness counterexample at $\mu_m = 0$), constant-coefficient resolvent kernel
`constCoeffKernel`, solution operators `constCoeffZeroInitSoln` (`\eqref{w1}`) and
`constCoeffIVPSoln` (`\ref{rem:IVPconstsoln}`), Volterra integral identity
`constCoeffZeroInitSoln_volterra`, and the kernel antiderivative `constCoeffKernelIntegral`
solving $(D_t^{\bar\alpha} + \lambda) J = 1$ with $J(0) = 0$.

## Main declarations

- `Papers.«arxiv-2202.13357».rem_Esymm`, `Papers.«arxiv-2202.13357».lem_beta_lt_one`,
  `Papers.«arxiv-2202.13357».not_summable_multiML_of_mu_zero`
- `Papers.«arxiv-2202.13357».constCoeffKernel`, `Papers.«arxiv-2202.13357».constCoeffKernel_nonneg`
- `Papers.«arxiv-2202.13357».constCoeffZeroInitSoln`, `Papers.«arxiv-2202.13357».constCoeffIVPSoln`,
  `Papers.«arxiv-2202.13357».constCoeffZeroInitSoln_volterra`
- `Papers.«arxiv-2202.13357».constCoeffKernelIntegral`,
  `Papers.«arxiv-2202.13357».constCoeffKernelIntegral_timeContLipOn_and_ode`

## Source correspondence & formalization notes

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L339–380`): Remark 2.8,
  Lemma 2.9, Eq. (2.7), and Remark 2.10.
* Formalization note: In Lemma 2.9 (`MultitermL1_apostR3.tex:353`), $0 \le \mu_m$ allows
  $\mu_m = 0$, where the defining multinomial Mittag-Leffler series diverges
  (`not_summable_multiML_of_mu_zero`); `lem_beta_lt_one` restores $0 < \mu_j$.
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section ConstantCoeffKernel

/-- **Symmetry of the multinomial Mittag-Leffler function**: permuting $(\beta_1, \dots, \beta_m)$
and $(s_1, \dots, s_m)$ simultaneously (in particular reversing their order) leaves
`Real.multinomialMittagLeffler` unchanged. -/
theorem rem_Esymm {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (s : Fin m → ℝ) :
    (∀ e : Equiv.Perm (Fin m), Real.multinomialMittagLeffler (β ∘ e) β₀ (s ∘ e) =
      Real.multinomialMittagLeffler β β₀ s) ∧
      Real.multinomialMittagLeffler (β ∘ Fin.rev) β₀ (s ∘ Fin.rev) =
        Real.multinomialMittagLeffler β β₀ s :=
  ⟨fun e ↦ Real.multinomialMittagLeffler_perm e β β₀ s, Real.multinomialMittagLeffler_rev β β₀ s⟩

/-- **Nonnegativity of the multinomial Mittag-Leffler function for $\beta \le 1$**: when
$m \ge 1$, $0 < \mu_j \le \beta \le 1$, and $a_j \ge 0$, one has
$E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m}) \ge 0$ for all $t > 0$. -/
theorem lem_beta_lt_one {m : ℕ} (hm : 0 < m) {μ : Fin m → ℝ} {β t : ℝ} {a : Fin m → ℝ}
    (hμ_pos : ∀ j, 0 < μ j) (hμβ : ∀ j, μ j ≤ β) (hβ : β ≤ 1) (ha : ∀ j, 0 ≤ a j) (ht : 0 < t) :
    0 ≤ Real.multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j) ∧
      0 ≤ Real.multinomialMittagLefflerKernel μ β t a :=
  ⟨Real.multinomialMittagLeffler_neg_rpow_nonneg hm hμ_pos hμβ hβ ha ht,
    Real.multinomialMittagLefflerKernel_nonneg hm hμ_pos hμβ hβ ha ht⟩

/-- **Sharpness counterexample at $\mu_m = 0$**: for $m = 2$, $\mu = (1/2, 0)$ satisfying
$0 \le \mu_2 < \mu_1 \le \beta = 1$, $a = (1, 2) > 0$, and $t = 1 > 0$, the defining graded series
of $E_{(\mu_1, \mu_2), \beta}(-a_1 t^{\mu_1}, -a_2 t^{\mu_2})$ fails to converge, showing that
strict positivity $\mu_m > 0$ is essential. -/
theorem not_summable_multiML_of_mu_zero :
    let μ : Fin 2 → ℝ := ![1 / 2, 0]; let β : ℝ := 1; let a : Fin 2 → ℝ := ![1, 2]; let t : ℝ := 1
    0 ≤ μ 1 ∧ StrictAnti μ ∧ (∀ j, μ j ≤ β) ∧ β ≤ 1 ∧ (∀ j, 0 < a j) ∧ 0 < t ∧
      ¬ Summable (fun k : ℕ ↦ ∑ κ ∈ Finset.Nat.antidiagonalTuple 2 k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j : Fin 2, (-a j * t ^ μ j) ^ κ j)) /
          Real.Gamma (β + ∑ j : Fin 2, μ j * (κ j : ℝ))) := by
  intro μ β a t
  refine ⟨by norm_num [μ], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [μ],
    fun j ↦ by fin_cases j <;> norm_num [μ, β], le_rfl,
    fun j ↦ by fin_cases j <;> norm_num [a], zero_lt_one, fun hsum ↦ ?_⟩
  let L : ℕ → ℝ := fun k ↦ ∑ κ ∈ Finset.Nat.antidiagonalTuple 2 k,
    ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j : Fin 2, (-a j * t ^ μ j) ^ κ j)) /
      Real.Gamma (β + ∑ j : Fin 2, μ j * (κ j : ℝ))
  have ha0 : -a 0 * t ^ μ 0 = -1 := by norm_num [a, t, μ]
  have ha1 : -a 1 * t ^ μ 1 = -2 := by norm_num [a, t, μ]
  have hge_one : ∀ k : ℕ, 1 ≤ |L k| := fun k ↦ by
    have hsign : (-1 : ℝ) ^ k * L k = ∑ κ ∈ Finset.Nat.antidiagonalTuple 2 k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (2 : ℝ) ^ κ 1) /
          Real.Gamma (1 + (1 / 2 : ℝ) * (κ 0 : ℝ)) := by
      dsimp only [L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have hk_eq : κ 0 + κ 1 = k := by
        simpa [Fin.sum_univ_two] using Finset.Nat.mem_antidiagonalTuple.mp hκ
      rw [Fin.prod_univ_two, Fin.sum_univ_two, ha0, ha1]
      have hpow : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ κ 0 * (-2 : ℝ) ^ κ 1) = (2 : ℝ) ^ κ 1 := by
        rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, ← mul_assoc ((-1 : ℝ) ^ κ 0),
          ← pow_add, hk_eq, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨k, two_mul k⟩,
          one_mul]
      dsimp only [β, μ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero]; rw [mul_div_assoc', mul_left_comm, hpow]
    let κ₀ : Fin 2 → ℕ := ![0, k]
    have hκ₀_mem : κ₀ ∈ Finset.Nat.antidiagonalTuple 2 k := by
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two]; simp [κ₀]
    have hmult : Nat.multinomial Finset.univ κ₀ = 1 := by
      simp [Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two, κ₀,
        Nat.div_self (Nat.factorial_pos k)]
    have hsingle : 1 ≤ ((Nat.multinomial Finset.univ κ₀ : ℝ) * (2 : ℝ) ^ κ₀ 1) /
        Real.Gamma (1 + (1 / 2 : ℝ) * (κ₀ 0 : ℝ)) := by
      simpa [κ₀, hmult] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))
    have hle_sum : 1 ≤ (-1 : ℝ) ^ k * L k := hsign ▸ hsingle.trans (Finset.single_le_sum
      (f := fun κ : Fin 2 → ℕ ↦ ((Nat.multinomial Finset.univ κ : ℝ) * (2 : ℝ) ^ κ 1) /
        Real.Gamma (1 + (1 / 2 : ℝ) * (κ 0 : ℝ)))
      (fun κ _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (κ 0)])).le) hκ₀_mem)
    calc (1 : ℝ) ≤ |(-1 : ℝ) ^ k * L k| := hle_sum.trans (le_abs_self _)
      _ = |L k| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by simpa [L] using hsum.tendsto_atTop_zero.norm :
    Tendsto (fun k ↦ |L k|) atTop (𝓝 0))) (1 / 2) (by norm_num)
  have h1 := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_abs] at h1; linarith [hge_one N]

/-- Constant-coefficient multiterm resolvent kernel (normalized with $q_1 = 1$):
$\mathcal{F}_{(\alpha_1 - \alpha_2, \dots, \alpha_1 - \alpha_\ell, \alpha_1), \alpha_1}
(s; q_2, \dots, q_\ell, \lambda)$. -/
@[expose] noncomputable def constCoeffKernel {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam s : ℝ) : ℝ :=
  Real.multinomialMittagLefflerKernel
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (α 0) s
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam)

/-- Definitional unfolding of `constCoeffKernel`. -/
lemma constCoeffKernel_def {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ) :
    constCoeffKernel α q lam = fun s ↦ Real.multinomialMittagLefflerKernel
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (α 0) s
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) := rfl

@[simp, grind =] theorem constCoeffKernel_apply {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam s : ℝ) :
    constCoeffKernel α q lam s = Real.multinomialMittagLefflerKernel
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (α 0) s
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) := rfl

/-- Equality of the two parameter-ordering conventions in `\eqref{w1}` via `Fin.rev`. -/
theorem constCoeffKernel_eq_rev {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam s : ℝ) :
    constCoeffKernel α q lam s =
      Real.multinomialMittagLefflerKernel
        ((Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) ∘ Fin.rev) (α 0) s
        ((Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) ∘ Fin.rev) :=
  (Real.multinomialMittagLefflerKernel_rev _ _ _ _).symm

/-- Complete monotonicity and nonnegativity of `constCoeffKernel` on $(0, \infty)$ for
$0 < \alpha_\ell < \dots < \alpha_1 \le 1$, $q_i \ge 0$, and $\lambda \ge 0$. -/
theorem constCoeffKernel_nonneg {n : ℕ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (hq : ∀ i, 0 ≤ q i) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) :
    0 ≤ constCoeffKernel α q lam s :=
  (Real.multitermKernel_isCompletelyMonotoneOnIoi hα_anti hα_pos hα_le
    (fun i ↦ hq i.succ) hlam).nonneg hs

/-- Zero-initial-value constant-coefficient solution operator $(D_t^{\bar\alpha} + \lambda)^{-1} v$:
$w(t) = \int_0^t \mathcal{F}_{\mu, \alpha_1}(s; c)\, v(t - s)\,ds$. -/
@[expose] noncomputable def constCoeffZeroInitSoln {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ)
    (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) t, constCoeffKernel α q lam s * v (t - s)

/-- Definitional unfolding of `constCoeffZeroInitSoln`. -/
lemma constCoeffZeroInitSoln_def {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ) (v : ℝ → ℝ) :
    constCoeffZeroInitSoln α q lam v = fun t ↦
      ∫ s in Ioo (0 : ℝ) t, constCoeffKernel α q lam s * v (t - s) := rfl

@[simp, grind =] theorem constCoeffZeroInitSoln_apply {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    constCoeffZeroInitSoln α q lam v t =
      ∫ s in Ioo (0 : ℝ) t, constCoeffKernel α q lam s * v (t - s) := rfl

/-- Equivalent reflected convolution form $\int_0^t K(t - s) v(s)\,ds$. -/
theorem constCoeffZeroInitSoln_eq_conv {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ)
    (v : ℝ → ℝ) (t : ℝ) :
    constCoeffZeroInitSoln α q lam v t =
      ∫ s in Ioo (0 : ℝ) t, constCoeffKernel α q lam (t - s) * v s :=
  (Real.integral_multinomialMittagLefflerKernel_mul_sub_eq _ _ _ _ _).symm

@[grind =] theorem constCoeffZeroInitSoln_zero {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam : ℝ) (v : ℝ → ℝ) :
    constCoeffZeroInitSoln α q lam v 0 = 0 := by
  simp [constCoeffZeroInitSoln_apply]

/-- General constant-coefficient IVP solution $w_0 + (D_t^{\bar\alpha} + \lambda)^{-1}[v -
\lambda w_0]$. -/
@[expose] noncomputable def constCoeffIVPSoln {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam w₀ : ℝ)
    (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  w₀ + constCoeffZeroInitSoln α q lam (fun s ↦ v s - lam * w₀) t

/-- Definitional unfolding of `constCoeffIVPSoln`. -/
lemma constCoeffIVPSoln_def {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam w₀ : ℝ) (v : ℝ → ℝ) :
    constCoeffIVPSoln α q lam w₀ v = fun t ↦
      w₀ + constCoeffZeroInitSoln α q lam (fun s ↦ v s - lam * w₀) t := rfl

@[simp, grind =] theorem constCoeffIVPSoln_apply {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam w₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    constCoeffIVPSoln α q lam w₀ v t =
      w₀ + constCoeffZeroInitSoln α q lam (fun s ↦ v s - lam * w₀) t := rfl

@[grind =] theorem constCoeffIVPSoln_zero {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam w₀ : ℝ) (v : ℝ → ℝ) :
    constCoeffIVPSoln α q lam w₀ v 0 = w₀ := by
  simp [constCoeffIVPSoln_apply]

/-- Positivity of the shifted fractional exponent tuple $(\alpha_0 - \alpha_{i+1}, \dots,
\alpha_0)$ associated with `constCoeffKernel`. -/
theorem constCoeff_mu_pos {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (j : Fin (n + 1)) :
    0 < Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j :=
  j.lastCases (by simpa using hα_pos 0) fun i ↦ by
    rw [Fin.snoc_castSucc]; exact sub_pos.mpr (hα_anti (Fin.succ_pos i))

/-- **Volterra integral equation for `constCoeffZeroInitSoln`** (`[LG99, Theorem 4.1]`): for
$v \in C[0, T]$, $w = (D_t^{\bar\alpha} + \lambda)^{-1} v$ belongs to $C[0, T]$, vanishes at $0$,
and satisfies $w + \sum_{i=2}^\ell q_i I_{0^+}^{\alpha_1 - \alpha_i} w + \lambda I_{0^+}^{\alpha_1}
w = I_{0^+}^{\alpha_1} v$ on $[0, T]$. -/
theorem constCoeffZeroInitSoln_volterra {n : ℕ} {T : ℝ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (lam : ℝ)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (constCoeffZeroInitSoln α q lam v) (Icc 0 T) ∧
      constCoeffZeroInitSoln α q lam v 0 = 0 ∧
      ∀ t ∈ Icc 0 T,
        constCoeffZeroInitSoln α q lam v t +
          (∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0
            (constCoeffZeroInitSoln α q lam v) t) +
          lam * riemannLiouvilleIntegral (α 0) 0 (constCoeffZeroInitSoln α q lam v) t =
        riemannLiouvilleIntegral (α 0) 0 v t := by
  have hμ := constCoeff_mu_pos hα_anti hα_pos
  have hconv : constCoeffZeroInitSoln α q lam v = fun t ↦ ∫ s in Ioo (0 : ℝ) t,
      Real.multinomialMittagLefflerKernel
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (α 0) (t - s)
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) * v s := by
    ext t; exact constCoeffZeroInitSoln_eq_conv α q lam v t
  refine ⟨hconv ▸ Real.continuousOn_volterra_multinomialMittagLefflerKernel hμ (hα_pos 0) _ hv,
    constCoeffZeroInitSoln_zero α q lam v, fun t ht ↦ ?_⟩
  have hid := Real.volterra_multinomialMittagLefflerKernel_identity hμ (hα_pos 0)
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) hv t ht
  rw [Fin.sum_univ_castSucc] at hid; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hid
  rw [hconv]; linarith [hid]

/-- Antiderivative $J(t) = \int_0^t K(s)\,ds$ of `constCoeffKernel` expressed in closed form
via `Real.multinomialMittagLeffler` of order $1 + \alpha_1$. -/
noncomputable def constCoeffKernelIntegral {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam t : ℝ) : ℝ :=
  (max t 0) ^ α 0 * Real.multinomialMittagLeffler
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (1 + α 0)
    (fun j ↦ -Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam j *
      (max t 0) ^ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j)

/-- Definitional unfolding of `constCoeffKernelIntegral`. -/
lemma constCoeffKernelIntegral_def {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ) :
    constCoeffKernelIntegral α q lam = fun t ↦ (max t 0) ^ α 0 *
      Real.multinomialMittagLeffler
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (1 + α 0)
        (fun j ↦ -Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam j *
          (max t 0) ^ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j) := by
  unfold constCoeffKernelIntegral; rfl

@[simp, grind =] theorem constCoeffKernelIntegral_apply {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam t : ℝ) :
    constCoeffKernelIntegral α q lam t = (max t 0) ^ α 0 * Real.multinomialMittagLeffler
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)) (1 + α 0)
      (fun j ↦ -Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam j *
        (max t 0) ^ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j) := by
  unfold constCoeffKernelIntegral; rfl

@[grind =] theorem constCoeffKernelIntegral_zero {n : ℕ} (α q : Fin (n + 1) → ℝ)
    (lam : ℝ) (hα0 : 0 < α 0) :
    constCoeffKernelIntegral α q lam 0 = 0 := by
  simp [constCoeffKernelIntegral_apply, Real.zero_rpow hα0.ne']

/-- Integral representation $J(t) = \int_0^t K(s)\,ds$ for $t \ge 0$. -/
theorem constCoeffKernelIntegral_eq_integral {n : ℕ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    constCoeffKernelIntegral α q lam t = ∫ s in Ioo (0 : ℝ) t, constCoeffKernel α q lam s := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (hα_pos 0).ne']
  · have hrl := Real.riemannLiouvilleIntegral_multinomialMittagLefflerKernel
      (constCoeff_mu_pos hα_anti hα_pos) one_pos (hα_pos 0)
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam) ht_pos
    rw [riemannLiouvilleIntegral_one, Real.multinomialMittagLefflerKernel_def,
      show α 0 + 1 - 1 = α 0 by ring, show α 0 + 1 = 1 + α 0 by ring] at hrl
    simpa [constCoeffKernelIntegral_apply, max_eq_left ht, constCoeffKernel_apply] using hrl.symm

/-- Small-time integrable growth bound $‖K(s)‖ \le M s^{\alpha_1 - 1}$ and `IntegrableOn` for
`constCoeffKernel` on $(0, T)$. -/
theorem integrableOn_constCoeffKernel {n : ℕ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∃ M ≥ 0, ∀ s ∈ Ioo 0 T, ‖constCoeffKernel α q lam s‖ ≤ M * s ^ (α 0 - 1)) ∧
      IntegrableOn (constCoeffKernel α q lam) (Ioo 0 T) := by
  have hμ := constCoeff_mu_pos hα_anti hα_pos
  let μ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam
  have hcont : ContinuousOn
      (fun s ↦ s ^ (0 : ℝ) * Real.multinomialMittagLeffler μ (α 0) (fun j ↦ -c j * s ^ μ j))
      (Icc 0 T) :=
    (Real.continuousOn_rpow_mul_multinomialMittagLeffler hμ le_rfl (α 0) c).mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hbnd : ∀ s ∈ Ioo 0 T, ‖constCoeffKernel α q lam s‖ ≤ M * s ^ (α 0 - 1) := fun s hs ↦ by
    rw [constCoeffKernel_apply, Real.multinomialMittagLefflerKernel_def, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM s (Ioo_subset_Icc_self hs))
      (Real.rpow_nonneg hs.1.le _)
  refine ⟨⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩), hbnd⟩, ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  · have hpow : IntegrableOn (fun s : ℝ ↦ M * s ^ (α 0 - 1)) (Ioo 0 T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα_pos 0]))).const_mul M
    have hmeas : AEStronglyMeasurable (constCoeffKernel α q lam) (volume.restrict (Ioo 0 T)) :=
      ((Real.continuousOn_multinomialMittagLefflerKernel hμ (α 0) c).mono
        Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
    exact hpow.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hbnd))

private lemma hasDerivAt_constCoeffKernelIntegral {n : ℕ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (constCoeffKernelIntegral α q lam) (constCoeffKernel α q lam t) t := by
  have hμ := constCoeff_mu_pos hα_anti hα_pos
  let K := constCoeffKernel α q lam; let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht; have hat : a < t := half_lt_self ht
  have hK_int :=
    (integrableOn_constCoeffKernel (q := q) hα_anti hα_pos lam (T := 2 * t) (by positivity)).2
  have hK_int_0a : IntervalIntegrable K volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
  have hK_cont := Real.continuousOn_multinomialMittagLefflerKernel hμ (α 0)
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam)
  have hK_int_at : IntervalIntegrable K volume a t :=
    (hK_cont.mono fun (_ : ℝ) (hx : _ ∈ Icc a t) ↦
      ha.trans_le hx.1).intervalIntegrable_of_Icc hat.le
  refine ((intervalIntegral.integral_hasDerivAt_right hK_int_at
    (hK_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hK_cont.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add
      (∫ u in (0 : ℝ)..a, K u)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hat (by linarith : t < 2 * t)] with r hr
  have hr_pos : 0 < r := ha.trans hr.1
  have hr_int : IntervalIntegrable K volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo ha.le hr.2.le))
  rw [constCoeffKernelIntegral_eq_integral hα_anti hα_pos lam hr_pos.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hK_int_0a hr_int]

/-- Regularity `TimeContLipOn T (α 0)` and exact differential equation
$(D_t^{\bar\alpha} + \lambda) J(t) = 1$ for $J = \mathrm{constCoeffKernelIntegral}\,\alpha\,q\,
\lambda$ on $(0, \infty)$. -/
theorem constCoeffKernelIntegral_timeContLipOn_and_ode {n : ℕ} {T : ℝ}
    {α q : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i)
    (hα_le : α 0 ≤ 1) (hq0 : q 0 = 1) (lam : ℝ) :
    TimeContLipOn T (α 0) (constCoeffKernelIntegral α q lam) ∧
      ∀ t > 0, multitermCaputoDeriv α (fun i _ ↦ q i)
        (constCoeffKernelIntegral α q lam) t + lam * constCoeffKernelIntegral α q lam t = 1 := by
  have hμ := constCoeff_mu_pos hα_anti hα_pos
  let μ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ q i.succ) lam
  let J := constCoeffKernelIntegral α q lam; let K := constCoeffKernel α q lam
  have hJ_cont_Ici : ContinuousOn J (Ici 0) :=
    (Real.continuousOn_rpow_mul_multinomialMittagLeffler hμ (hα_pos 0).le (1 + α 0) c).congr
      fun s hs ↦ by
        simp only [J, constCoeffKernelIntegral_apply, max_eq_left (mem_Ici.mp hs), c]
  have hK_cont : ContinuousOn K (Ioi 0) :=
    Real.continuousOn_multinomialMittagLefflerKernel hμ (α 0) c
  have hJ_cd : ∀ B : ℝ, ContDiffOn ℝ 1 J (Ioc 0 B) := by
    intro B t₀ ht₀
    let a : ℝ := t₀ / 2; let b : ℝ := B + 1
    have ha : 0 < a := half_pos ht₀.1
    have hab : a ≤ b := by dsimp only [a, b]; linarith [ht₀.1, ht₀.2]
    let clamp : ℝ → ℝ := fun r ↦ max a (min b r)
    have hKext_cont : Continuous (fun r ↦ K (clamp r)) :=
      (hK_cont.mono fun (_ : ℝ) (hx : _ ∈ Icc a b) ↦ ha.trans_le hx.1).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun r ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    let F : ℝ → ℝ := fun r ↦ (∫ u in (0 : ℝ)..a, K u) + ∫ u in a..r, K (clamp u)
    have hF_deriv : ∀ r, HasDerivAt F (K (clamp r)) r := fun r ↦
      (intervalIntegral.integral_hasDerivAt_right (hKext_cont.intervalIntegrable a r)
        hKext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hKext_cont.continuousAt).const_add _
    have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
      ⟨fun r ↦ (hF_deriv r).differentiableAt, hKext_cont.congr fun r ↦ (hF_deriv r).deriv.symm⟩
    have hK_int := (integrableOn_constCoeffKernel (q := q) hα_anti hα_pos lam (T := b)
      (by dsimp only [b]; linarith [ht₀.1, ht₀.2])).2
    have hK_int_0a : IntervalIntegrable K volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
        (hK_int.mono_set (Ioo_subset_Ioo_right hab))
    have hev : F =ᶠ[𝓝 t₀] J := by
      filter_upwards [Ioo_mem_nhds (half_lt_self ht₀.1)
        (by dsimp only [b]; linarith [ht₀.2] : t₀ < b)] with r hr
      have hr_pos : 0 < r := ha.trans hr.1
      have hr_int : IntervalIntegrable K volume a r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
          (hK_int.mono_set (Ioo_subset_Ioo ha.le hr.2.le))
      have hcongr : ∫ u in a..r, K (clamp u) = ∫ u in a..r, K u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hr.1.le] at hu
          dsimp only [clamp]
          rw [min_eq_right (hu.2.trans hr.2.le), max_eq_right hu.1]
      dsimp only [F]
      rw [hcongr, intervalIntegral.integral_add_adjacent_intervals hK_int_0a hr_int,
        intervalIntegral.integral_of_le hr_pos.le, integral_Ioc_eq_integral_Ioo,
        ← constCoeffKernelIntegral_eq_integral hα_anti hα_pos lam hr_pos.le]
    exact (hF_cd.contDiffAt.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  refine ⟨timeContLipOn_of_continuousOn_of_contDiffOn (hJ_cont_Ici.mono Icc_subset_Ici_self)
    (hJ_cd T), fun t ht ↦ ?_⟩
  have hcap : ∀ {γ : ℝ}, 0 < γ → γ < 1 → marchaudCaputoZeroDeriv γ J t =
      Real.multinomialMittagLefflerKernel μ (α 0 + (1 - γ)) t c := by
    intro γ hγ0 hγ1
    have hJ_cd_sub : ContDiffOn ℝ 1 J (Icc (t / 2) t) :=
      (hJ_cd t).mono fun s hs ↦ ⟨(half_pos ht).trans_le hs.1, hs.2⟩
    obtain ⟨C, hC⟩ :=
      hJ_cd_sub.exists_lipschitzOnWith one_ne_zero (convex_Icc (t / 2) t) isCompact_Icc
    obtain ⟨M, hM_nn, hM⟩ := (integrableOn_constCoeffKernel (q := q) hα_anti hα_pos lam ht.le).1
    have hrl : RiemannLiouvilleIntegrable (1 - γ) 0 (deriv J) t := by
      rw [riemannLiouvilleIntegrable_iff]
      have hbeta : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-γ) * s ^ (α 0 - 1)) (Ioo 0 t) := by
        have h0 := (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := t) (q := 0) (by linarith : -1 < -γ) (by linarith [hα_pos 0] : -1 < α 0 - 1)).symm
        exact IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h0)
          (fun s hs ↦ by rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub])
          measurableSet_Ioo
      have hmeas : AEStronglyMeasurable (fun s ↦ ((t - s) ^ ((1 : ℝ) - γ - 1) /
          Real.Gamma (1 - γ)) • deriv J s) (volume.restrict (Ioo 0 t)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        have hw : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-γ) / Real.Gamma (1 - γ)) (Ioo 0 t) :=
          (ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _
        exact (hw.mul (hK_cont.mono Ioo_subset_Ioi_self)).congr fun s hs ↦ by
          rw [(hasDerivAt_constCoeffKernelIntegral hα_anti hα_pos lam hs.1).deriv, smul_eq_mul,
            show (1 : ℝ) - γ - 1 = -γ by ring]; rfl
      refine (hbeta.const_mul (M / Real.Gamma (1 - γ))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hGγ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
      rw [(hasDerivAt_constCoeffKernelIntegral hα_anti hα_pos lam hs.1).deriv, smul_eq_mul,
        show (1 : ℝ) - γ - 1 = -γ by ring, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGγ]
      have hMs : |K s| ≤ M * s ^ (α 0 - 1) := by
        simpa only [K, Real.norm_eq_abs] using hM s hs
      calc (t - s) ^ (-γ) / Real.Gamma (1 - γ) * |K s|
          ≤ (t - s) ^ (-γ) / Real.Gamma (1 - γ) * (M * s ^ (α 0 - 1)) :=
            mul_le_mul_of_nonneg_left hMs
              (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hGγ.le)
        _ = M / Real.Gamma (1 - γ) * ((t - s) ^ (-γ) * s ^ (α 0 - 1)) := by ring
    rw [marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hγ0 hγ1 (by simpa using hγ1) ht
      (hJ_cont_Ici.mono Icc_subset_Ici_self) hC.holderOnWith
      (fun s hs ↦ (hasDerivAt_constCoeffKernelIntegral hα_anti hα_pos lam hs.1).differentiableAt)
        hrl,
      caputoDeriv_def, riemannLiouvilleIntegral_congr (g := K) fun s hs ↦
        (hasDerivAt_constCoeffKernelIntegral hα_anti hα_pos lam hs.1).deriv]
    exact Real.riemannLiouvilleIntegral_multinomialMittagLefflerKernel hμ (sub_pos.mpr hγ1)
      (hα_pos 0) c ht
  have h0_eq : timeFracDeriv (α 0) J t = Real.multinomialMittagLefflerKernel μ 1 t c := by
    by_cases h1 : α 0 = 1
    · dsimp only [μ, c]
      rw [h1, timeFracDeriv_one, (hasDerivAt_constCoeffKernelIntegral hα_anti hα_pos lam
        ht).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t),
        constCoeffKernel_apply, h1]
    · rw [timeFracDeriv_of_ne_one h1, hcap (hα_pos 0) (lt_of_le_of_ne hα_le h1),
        show α 0 + (1 - α 0) = 1 by ring]
  rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ, hq0, h0_eq]
  simp only [smul_eq_mul, one_mul]
  have hi_eq : ∀ i : Fin n, q i.succ * timeFracDeriv (α i.succ) J t =
      q i.succ * t ^ (α 0 - α i.succ) *
        Real.multinomialMittagLeffler μ (1 + (α 0 - α i.succ)) (fun j ↦ -c j * t ^ μ j) :=
    fun i ↦ by
      have hlt : α i.succ < 1 := (hα_anti (Fin.succ_pos i)).trans_le hα_le
      rw [timeFracDeriv_of_ne_one hlt.ne, hcap (hα_pos i.succ) hlt,
        Real.multinomialMittagLefflerKernel_def,
        show α 0 + (1 - α i.succ) - 1 = α 0 - α i.succ by ring,
        show α 0 + (1 - α i.succ) = 1 + (α 0 - α i.succ) by ring]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hi_eq i]
  have hshift := Real.inv_Gamma_add_sum_mul_multinomialMittagLeffler hμ 1 (fun j ↦ -c j * t ^ μ j)
  rw [Real.Gamma_one, inv_one, Fin.sum_univ_castSucc] at hshift
  rw [Real.multinomialMittagLefflerKernel_def, sub_self, Real.rpow_zero, one_mul]
  rw [constCoeffKernelIntegral_apply, max_eq_left ht.le]
  simp only [μ, c, Fin.snoc_castSucc, Fin.snoc_last, neg_mul,
    Finset.sum_neg_distrib] at hshift ⊢
  linarith

end ConstantCoeffKernel

end Papers.arxiv_2202_13357
