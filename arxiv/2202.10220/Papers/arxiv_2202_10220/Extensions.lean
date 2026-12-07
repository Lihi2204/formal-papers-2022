module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, "Maximum principle for
   time-fractional parabolic equations with a reaction coefficient of arbitrary sign",
   arXiv:2202.10220, https://arxiv.org/abs/2202.10220. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10220.StrongSolutions
public import Papers.arxiv_2202_10220.WeakTruncation
public import Papers.arxiv_2202_10220.WeakSolutions

/-!
# Further Extensions: Robin/Mixed Boundary Conditions, Multiterm, and Variable-Order Equations

This module formalizes Section 4 of Natalia Kopteva, *Maximum principle for time-fractional
parabolic equations with a reaction coefficient of arbitrary sign* (`arXiv:2202.10220v2`):

1. **Section 4.1: Neumann and Robin Boundary Conditions (`main.tex:709-738`)**:
   the weak maximum principle `robin_weak_maximum_principle` extending Theorem 3.1 to
   Neumann and Robin boundary conditions using the modified Lemma 3.2 bound
   `weakEllipticPairing_posPartAbove_add_robin_boundary_ge` from `WeakTruncation.lean`
   (see `BoundaryAndVariableOrder.lean` for mixed Dirichlet--Robin and periodic boundary
   conditions).
2. **Section 4.2: Multiterm Time-Fractional Parabolic Problem (Equation (4.1),
   `main.tex:743-763`)**:
   - the multiterm Caputo operator `multitermCaputoDeriv` ($\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i}$)
     for $0 < \alpha_i < 1$,
   - the unified operator `singleOrFracTimeDeriv` and `multitermGeneralTimeDeriv` allowing a
     leading classical derivative $\alpha_1 = 1$,
   - the exponential-rescaling parameter inequality `multiterm_lambda_lt_sum_q_mul_rpow`
     ($\mu > \max_i (C_q^{-1} \lambda)^{1/\alpha_i} \implies
     \lambda < \sum_i q_i(t) \mu^{\alpha_i}$),
   - the multiterm versions of Lemma 2.1
     (`not_isMaxOn_expRescale_of_multitermCaputoDeriv_sub_mul_nonpos` and
     `not_isMaxOn_expRescale_of_multitermGeneralTimeDeriv_sub_mul_nonpos`),
   - the multiterm versions of Theorem 2.3 (`multiterm_strong_maximum_principle` and
     `multiterm_strong_maximum_principle_with_first_order`) and Theorem 3.1
     (`multiterm_weak_maximum_principle`),
   - the discrepancy witnesses `multiterm_alpha_lt_zero_vacuous` and
     `multiterm_alpha_lt_one_nonvacuous` for the condition $\alpha_1 < 0$ vs.
     $\alpha_1 < 1$ on `main.tex:760`.
3. **Section 4.3: Variable-Order Time-Fractional Parabolic Equations (`main.tex:766-794`)**:
   - the Zheng--Wang variable-order drift-Caputo operator `variableOrderDriftCaputo`
     ($\partial_t v + q(t) D_t^{\alpha(t)} v$) and its Lemma 2.1 extension
     `not_isMaxOn_expRescale_of_variableOrderDriftCaputo_sub_mul_nonpos` under
     $0 \le \lambda < \mu + q(t_0) \mu^{\alpha(t_0)}$,
   - the variable-order multiterm Caputo operator `variableOrderMultitermCaputo`
     ($\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} v$), its Lemma 2.1 extension
     `not_isMaxOn_expRescale_of_variableOrderMultitermCaputo_sub_mul_nonpos`, and the strong
     maximum principle `variableOrder_multiterm_strong_maximum_principle` (with weak-solution and
     $\alpha_1(t) = 1$ extensions in `BoundaryAndVariableOrder.lean`).

## Main declarations

* `Papers.arxiv_2202_10220.robin_weak_maximum_principle`: Section 4.1 weak maximum principle for
  Neumann and Robin boundary conditions.
* `Papers.arxiv_2202_10220.multitermCaputoDeriv`: $\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} v(t)$.
* `Papers.arxiv_2202_10220.singleOrFracTimeDeriv`: $\partial_t v(t)$ if $\alpha = 1$, else
  $D_t^\alpha v(t)$.
* `Papers.arxiv_2202_10220.multitermGeneralTimeDeriv`: multiterm time derivative allowing
  $\alpha_i \in (0, 1]$.
* `Papers.arxiv_2202_10220.multiterm_lambda_lt_sum_q_mul_rpow`: parameter selection inequality
  (`main.tex:755-757`).
* `Papers.arxiv_2202_10220.not_isMaxOn_expRescale_of_multitermCaputoDeriv_sub_mul_nonpos`:
  multiterm Lemma 2.1 for $0 < \alpha_i < 1$.
* `Papers.arxiv_2202_10220.not_isMaxOn_expRescale_of_multitermGeneralTimeDeriv_sub_mul_nonpos`:
  multiterm Lemma 2.1 allowing $\alpha_1 = 1$.
* `Papers.arxiv_2202_10220.multiterm_strong_maximum_principle`: multiterm Theorem 2.3 for
  $0 < \alpha_i < 1$.
* `Papers.arxiv_2202_10220.multiterm_strong_maximum_principle_with_first_order`: multiterm
  Theorem 2.3 allowing $\alpha_1 = 1$.
* `Papers.arxiv_2202_10220.multiterm_weak_maximum_principle`: multiterm Theorem 3.1 for
  $0 < \alpha_i < 1$.
* `Papers.arxiv_2202_10220.multiterm_alpha_lt_zero_vacuous`: vacuity witness for `main.tex:760`.
* `Papers.arxiv_2202_10220.multiterm_alpha_lt_one_nonvacuous`: non-vacuity witness for
  $0 < \alpha_i < 1$.
* `Papers.arxiv_2202_10220.variableOrderDriftCaputo`:
  $\partial_t v(t) + q(t) D_t^{\alpha(t)} v(t)$.
* `Papers.arxiv_2202_10220.not_isMaxOn_expRescale_of_variableOrderDriftCaputo_sub_mul_nonpos`:
  Lemma 2.1 for `variableOrderDriftCaputo` (`main.tex:784-787`).
* `Papers.arxiv_2202_10220.variableOrderMultitermCaputo`:
  $\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} v(t)$.
* `Papers.arxiv_2202_10220.not_isMaxOn_expRescale_of_variableOrderMultitermCaputo_sub_mul_nonpos`:
  Lemma 2.1 for `variableOrderMultitermCaputo`.
* `Papers.arxiv_2202_10220.variableOrder_multiterm_strong_maximum_principle`: strong maximum
  principle for variable-order multiterm equations (`main.tex:791-793`).

## Source correspondence

* Section 4.1 (`main.tex:709-741`)
* Section 4.2 (Equation (4.1), `main.tex:743-763`)
* Section 4.3 (`main.tex:766-794`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal ENNReal

/-! ### 1. Multiterm Time-Fractional Operators and Parameter Selection (Section 4.2) -/

/-- The multiterm Caputo fractional time derivative operator
$D_t^{\bar\alpha} v(t) := \sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} v(t)$ from Equation (4.1)
(`main.tex:747, 759`) for pure fractional
orders $\alpha_i \in (0, 1)$. -/
def multitermCaputoDeriv {ℓ : ℕ} (α : Fin ℓ → ℝ) (q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin ℓ, q i t * caputoTimeDeriv (α i) v t

theorem multitermCaputoDeriv_def {ℓ : ℕ} (α : Fin ℓ → ℝ) (q : Fin ℓ → ℝ → ℝ)
    (v : ℝ → ℝ) (t : ℝ) :
    multitermCaputoDeriv α q v t = ∑ i : Fin ℓ, q i t * caputoTimeDeriv (α i) v t := by
  rfl

@[simp]
theorem multitermCaputoDeriv_const {ℓ : ℕ} (α : Fin ℓ → ℝ) (q : Fin ℓ → ℝ → ℝ) (c t : ℝ) :
    multitermCaputoDeriv α q (fun _ ↦ c) t = 0 := by
  simp [multitermCaputoDeriv_def]

/-- Unified single-term time derivative of order $\alpha \in (0, 1]$ (`main.tex:752, 758-759`),
equal to the classical first derivative $\partial_t v(t)$ when $\alpha = 1$ and to the Caputo
fractional derivative $D_t^\alpha v(t)$ when $\alpha \neq 1$. -/
def singleOrFracTimeDeriv (α : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then deriv v t else caputoTimeDeriv α v t

theorem singleOrFracTimeDeriv_def (α : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    singleOrFracTimeDeriv α v t = if α = 1 then deriv v t else caputoTimeDeriv α v t := by
  rfl

@[simp]
theorem singleOrFracTimeDeriv_one (v : ℝ → ℝ) (t : ℝ) :
    singleOrFracTimeDeriv 1 v t = deriv v t := by
  simp [singleOrFracTimeDeriv_def]

theorem singleOrFracTimeDeriv_of_ne_one {α : ℝ} (hα : α ≠ 1) (v : ℝ → ℝ) (t : ℝ) :
    singleOrFracTimeDeriv α v t = caputoTimeDeriv α v t := by
  simp [singleOrFracTimeDeriv_def, hα]

/-- The general multiterm time derivative operator
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} v(t)$ allowing the leading order $\alpha_1 = 1$
(`main.tex:747-762`). -/
def multitermGeneralTimeDeriv {ℓ : ℕ} (α : Fin ℓ → ℝ) (q : Fin ℓ → ℝ → ℝ)
    (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin ℓ, q i t * singleOrFracTimeDeriv (α i) v t

theorem multitermGeneralTimeDeriv_def {ℓ : ℕ} (α : Fin ℓ → ℝ) (q : Fin ℓ → ℝ → ℝ)
    (v : ℝ → ℝ) (t : ℝ) :
    multitermGeneralTimeDeriv α q v t =
      ∑ i : Fin ℓ, q i t * singleOrFracTimeDeriv (α i) v t := by
  rfl

theorem multitermGeneralTimeDeriv_eq_multitermCaputoDeriv {ℓ : ℕ}
    {α : Fin ℓ → ℝ} (hα1 : ∀ i : Fin ℓ, α i < 1) (q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    multitermGeneralTimeDeriv α q v t = multitermCaputoDeriv α q v t := by
  rw [multitermGeneralTimeDeriv_def, multitermCaputoDeriv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleOrFracTimeDeriv_of_ne_one (hα1 i).ne]

/-- Parameter selection inequality for multiterm time-fractional problems
(`main.tex:755-757`): if $0 < \alpha_i$ for all $i$, $q_i(t) \ge 0$,
$\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, $\lambda \ge 0$, and
$\mu > (C_q^{-1} \lambda)^{1/\alpha_i}$ for all $i$, then
$\lambda < \sum_{i=1}^\ell q_i(t) \mu^{\alpha_i}$. -/
theorem multiterm_lambda_lt_sum_q_mul_rpow {ℓ : ℕ}
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {C_q lam μ t : ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t)
    (hCq_pos : 0 < C_q)
    (hq_sum : C_q ≤ ∑ i : Fin ℓ, q i t)
    (hlam : 0 ≤ lam)
    (hμ : ∀ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) < μ) :
    lam < ∑ i : Fin ℓ, q i t * μ ^ (α i) := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  have hterm_lt : ∀ i : Fin ℓ, C_q⁻¹ * lam < μ ^ (α i) := fun i ↦ by
    have hpow : ((C_q⁻¹ * lam) ^ (1 / α i)) ^ (α i) < μ ^ (α i) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nonneg _) (hμ i) (hα0 i)
    rwa [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel (hα0 i).ne', Real.rpow_one] at hpow
  have hex_pos : ∃ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 < q i t := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ i : Fin ℓ, q i t = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i (Finset.mem_univ i)) (hq_nonneg i)
    linarith
  obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
  have hsum_lt :
      ∑ i : Fin ℓ, q i t * (C_q⁻¹ * lam) < ∑ i : Fin ℓ, q i t * μ ^ (α i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, hj_mem, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hterm_lt i).le (hq_nonneg i)
    · exact mul_lt_mul_of_pos_left (hterm_lt j) hj_pos
  rw [← Finset.sum_mul] at hsum_lt
  have hlam_le : lam ≤ (∑ i : Fin ℓ, q i t) * (C_q⁻¹ * lam) := by
    calc lam = C_q * (C_q⁻¹ * lam) := by
          rw [← mul_assoc, mul_inv_cancel₀ hCq_pos.ne', one_mul]
      _ ≤ (∑ i : Fin ℓ, q i t) * (C_q⁻¹ * lam) :=
          mul_le_mul_of_nonneg_right hq_sum hbase_nonneg
  exact hlam_le.trans_lt hsum_lt

/-! ### 2. Multiterm Lemma 2.1 and Strong Maximum Principles (Section 4.2) -/

/-- Multiterm version of Lemma 2.1 (`main.tex:758-759`) for
$0 < \alpha_i < 1$: if $q_i(t_0) \ge 0$, $\sum_i q_i(t_0) > 0$, $\mu \ge 0$,
$\lambda \le \sum_i q_i(t_0) \mu^{\alpha_i}$, $v(0) \le 0$, $v$ is Caputo-admissible for each
$\alpha_i$, and $\sum_i q_i(t_0) D_t^{\alpha_i} v(t_0) - \lambda v(t_0) \le 0$ at $t_0 \in (0, T]$,
then $\hat v(t) = e^{-\mu t} v(t)$ satisfies $\hat v(t_0) \le 0$ whenever $t_0$ maximizes $\hat v$
on $[0, t_0]$. -/
theorem expRescale_nonpos_of_isMaxOn_of_multitermCaputoDeriv_sub_mul_nonpos {ℓ : ℕ}
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i < 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t₀) (hq_pos : 0 < ∑ i : Fin ℓ, q i t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam ≤ ∑ i : Fin ℓ, q i t₀ * μ ^ (α i))
    (hv : ∀ i : Fin ℓ, IsCaputoAdmissible (α i) T v) (hv0 : v 0 ≤ 0)
    (hsub : multitermCaputoDeriv α q v t₀ - lam * v t₀ ≤ 0)
    (hmax : ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) :
    expRescale μ v t₀ ≤ 0 := by
  have hterm_ge : ∀ i : Fin ℓ,
      q i t₀ * ((luchkoOmega (α i) μ t₀ / Real.Gamma (1 - α i) + μ ^ (α i)) *
        expRescale μ v t₀) ≤
      q i t₀ * (Real.exp (-μ * t₀) * caputoTimeDeriv (α i) v t₀) := fun i ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hq_nonneg i)
    have hG : 0 < Real.Gamma (1 - α i) := Real.Gamma_pos_of_pos (by linarith [hα1 i])
    have heq := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega
      (hα0 i) (hα1 i) hμ (hv i) ht₀
    rw [luchkoLambdaInfty_def] at heq
    have hint_nonneg :
        0 ≤ ∫ s in Ioo 0 t₀,
          luchkoOmegaKernel (α i) μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (luchkoOmegaKernel_pos (hα0 i) hs.2).le
          (sub_nonneg.mpr (hmax s (Ioo_subset_Icc_self hs)))
    have hv0_nonpos : Real.exp (-μ * t₀) * (t₀ ^ (-α i) * v 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht₀.1.le _) hv0)
    have h1 :
        (luchkoOmega (α i) μ t₀ + Real.Gamma (1 - α i) * μ ^ (α i)) * expRescale μ v t₀ ≤
          Real.Gamma (1 - α i) * (Real.exp (-μ * t₀) * caputoTimeDeriv (α i) v t₀) := by
      linarith
    have h2 :
        luchkoOmega (α i) μ t₀ / Real.Gamma (1 - α i) + μ ^ (α i) =
          (luchkoOmega (α i) μ t₀ + Real.Gamma (1 - α i) * μ ^ (α i)) /
            Real.Gamma (1 - α i) := by
      field_simp [hG.ne']
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hG]
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i
  have hRHS :
      ∑ i : Fin ℓ, q i t₀ * (Real.exp (-μ * t₀) * caputoTimeDeriv (α i) v t₀) =
        Real.exp (-μ * t₀) * multitermCaputoDeriv α q v t₀ := by
    rw [multitermCaputoDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hLHS :
      ∑ i : Fin ℓ,
        q i t₀ * ((luchkoOmega (α i) μ t₀ / Real.Gamma (1 - α i) + μ ^ (α i)) *
          expRescale μ v t₀) =
      (∑ i : Fin ℓ, q i t₀ * (luchkoOmega (α i) μ t₀ / Real.Gamma (1 - α i)) +
        ∑ i : Fin ℓ, q i t₀ * μ ^ (α i)) * expRescale μ v t₀ := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS, hRHS] at hsum_le
  have hsub_exp :
      Real.exp (-μ * t₀) * multitermCaputoDeriv α q v t₀ ≤ lam * expRescale μ v t₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-μ * t₀)).le
    rw [expRescale_apply]
    linarith
  have hex_pos : ∃ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 < q i t₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ i : Fin ℓ, q i t₀ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i (Finset.mem_univ i)) (hq_nonneg i)
    linarith
  obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
  have hω_pos :
      0 < ∑ i : Fin ℓ, q i t₀ * (luchkoOmega (α i) μ t₀ / Real.Gamma (1 - α i)) := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, hj_mem, ?_⟩
    · exact mul_nonneg (hq_nonneg i)
        (div_nonneg (luchkoOmega_pos (hα0 i) hμ ht₀.1).le
          (Real.Gamma_pos_of_pos (by linarith [hα1 i])).le)
    · exact mul_pos hj_pos
        (div_pos (luchkoOmega_pos (hα0 j) hμ ht₀.1)
          (Real.Gamma_pos_of_pos (by linarith [hα1 j])))
  nlinarith

/-- **Multiterm Lemma 2.1** (contrapositive form, `main.tex:758-759`)
for pure fractional orders $0 < \alpha_i < 1$: $\hat v(t) = e^{-\mu t} v(t)$ cannot attain a
positive maximum on $[0, t_0]$ at $t = t_0$. -/
theorem not_isMaxOn_expRescale_of_multitermCaputoDeriv_sub_mul_nonpos {ℓ : ℕ}
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i < 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t₀) (hq_pos : 0 < ∑ i : Fin ℓ, q i t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam ≤ ∑ i : Fin ℓ, q i t₀ * μ ^ (α i))
    (hv : ∀ i : Fin ℓ, IsCaputoAdmissible (α i) T v) (hv0 : v 0 ≤ 0)
    (hsub : multitermCaputoDeriv α q v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) := by
  rintro ⟨hpos, hmax⟩
  exact hpos.not_ge
    (expRescale_nonpos_of_isMaxOn_of_multitermCaputoDeriv_sub_mul_nonpos
      hα0 hα1 ht₀ hq_nonneg hq_pos hμ hlamμ hv hv0 hsub hmax)

/-- At a right-endpoint maximum $t_0 > 0$ of a differentiable function $f$ on $[0, t_0]$, we have
$f'(t_0) \ge 0$. -/
private lemma deriv_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hf : DifferentiableAt ℝ f t₀)
    (hmax : ∀ s ∈ Icc 0 t₀, f s ≤ f t₀) :
    0 ≤ deriv f t₀ := by
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (t₀ + h) - f t₀)) (𝓝[<] 0) (𝓝 (deriv f t₀)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun x (hx : x < 0) ↦ hx.ne)
  have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 ≤ h⁻¹ * (f (t₀ + h) - f t₀) := by
    have hmem : Ioo (-t₀) 0 ∈ 𝓝[<] (0 : ℝ) :=
      mem_nhdsWithin.mpr
        ⟨Ioi (-t₀), isOpen_Ioi, mem_Ioi.mpr (neg_lt_zero.mpr ht₀), fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    filter_upwards [hmem] with h hh
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le)
      (sub_nonpos.mpr (hmax _ ⟨by linarith [hh.1], by linarith [hh.2]⟩))
  exact ge_of_tendsto hslope hev

/-- If $\hat v(t) = e^{-\mu t} v(t)$ attains its maximum on $[0, t_0]$ at $t_0 > 0$ and $v$ is
differentiable at $t_0$, then $\mu \hat v(t_0) \le e^{-\mu t_0} v'(t_0)$. -/
private lemma mul_expRescale_le_exp_neg_mul_deriv_of_isMaxOn {μ t₀ : ℝ} {v : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hv : DifferentiableAt ℝ v t₀)
    (hmax : ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) :
    μ * expRescale μ v t₀ ≤ Real.exp (-μ * t₀) * deriv v t₀ := by
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (-μ * t)) (-μ * Real.exp (-μ * t₀)) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -μ * t) (-μ) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (-μ)
    simpa [mul_comm] using h1.exp
  have hresc_deriv :
      HasDerivAt (expRescale μ v)
        (-μ * Real.exp (-μ * t₀) * v t₀ + Real.exp (-μ * t₀) * deriv v t₀) t₀ := by
    have hfn : expRescale μ v = fun t ↦ Real.exp (-μ * t) * v t :=
      funext (expRescale_apply μ v)
    rw [hfn]
    exact hexp_deriv.mul hv.hasDerivAt
  have hnonneg := deriv_nonneg_of_isMaxOn_Icc ht₀ hresc_deriv.differentiableAt hmax
  rw [hresc_deriv.deriv] at hnonneg
  rw [expRescale_apply]
  linarith

/-- **Multiterm Lemma 2.1 with Leading First-Order Term**
(`main.tex:757-759`): when $0 < \alpha_i \le 1$ (allowing
$\alpha_i = 1$), $q_i(t_0) \ge 0$, $\mu \ge 0$, $\lambda < \sum_i q_i(t_0) \mu^{\alpha_i}$,
$v(0) \le 0$, $v$ is Caputo-admissible for each fractional order $\alpha_i < 1$ and differentiable
at $t_0 \in (0, T]$, and `multitermGeneralTimeDeriv α q v t₀ - lam * v t₀ ≤ 0`, the rescaled
function $\hat v(t) = e^{-\mu t} v(t)$ cannot attain a positive maximum on $[0, t_0]$ at
$t = t_0$. -/
theorem not_isMaxOn_expRescale_of_multitermGeneralTimeDeriv_sub_mul_nonpos {ℓ : ℕ}
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i ≤ 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam < ∑ i : Fin ℓ, q i t₀ * μ ^ (α i))
    (hv_adm : ∀ i : Fin ℓ, α i < 1 → IsCaputoAdmissible (α i) T v)
    (hv_diff : DifferentiableAt ℝ v t₀) (hv0 : v 0 ≤ 0)
    (hsub : multitermGeneralTimeDeriv α q v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) := by
  rintro ⟨hpos, hmax⟩
  have hterm_ge : ∀ i : Fin ℓ,
      q i t₀ * (μ ^ (α i) * expRescale μ v t₀) ≤
        q i t₀ * (Real.exp (-μ * t₀) * singleOrFracTimeDeriv (α i) v t₀) := fun i ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hq_nonneg i)
    rcases eq_or_lt_of_le (hα1 i) with h_eq | h_lt
    · rw [h_eq, singleOrFracTimeDeriv_one, Real.rpow_one]
      exact mul_expRescale_le_exp_neg_mul_deriv_of_isMaxOn ht₀.1 hv_diff hmax
    · rw [singleOrFracTimeDeriv_of_ne_one h_lt.ne]
      have hG : 0 < Real.Gamma (1 - α i) := Real.Gamma_pos_of_pos (by linarith)
      have heq := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega
        (hα0 i) h_lt hμ (hv_adm i h_lt) ht₀
      rw [luchkoLambdaInfty_def] at heq
      have hint_nonneg :
          0 ≤ ∫ s in Ioo 0 t₀,
            luchkoOmegaKernel (α i) μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (luchkoOmegaKernel_pos (hα0 i) hs.2).le
            (sub_nonneg.mpr (hmax s (Ioo_subset_Icc_self hs)))
      have hv0_nonpos : Real.exp (-μ * t₀) * (t₀ ^ (-α i) * v 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht₀.1.le _) hv0)
      have hω_pos : 0 < luchkoOmega (α i) μ t₀ * expRescale μ v t₀ :=
        mul_pos (luchkoOmega_pos (hα0 i) hμ ht₀.1) hpos
      have h1 :
          Real.Gamma (1 - α i) * (μ ^ (α i) * expRescale μ v t₀) ≤
            Real.Gamma (1 - α i) * (Real.exp (-μ * t₀) * caputoTimeDeriv (α i) v t₀) := by
        linarith
      exact le_of_mul_le_mul_left h1 hG
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i
  have hLHS :
      ∑ i : Fin ℓ, q i t₀ * (μ ^ (α i) * expRescale μ v t₀) =
        (∑ i : Fin ℓ, q i t₀ * μ ^ (α i)) * expRescale μ v t₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hRHS :
      ∑ i : Fin ℓ, q i t₀ * (Real.exp (-μ * t₀) * singleOrFracTimeDeriv (α i) v t₀) =
        Real.exp (-μ * t₀) * multitermGeneralTimeDeriv α q v t₀ := by
    rw [multitermGeneralTimeDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS, hRHS] at hsum_le
  have hsub_exp :
      Real.exp (-μ * t₀) * multitermGeneralTimeDeriv α q v t₀ ≤ lam * expRescale μ v t₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-μ * t₀)).le
    rw [expRescale_apply]
    linarith
  have hstrict :
      lam * expRescale μ v t₀ < (∑ i : Fin ℓ, q i t₀ * μ ^ (α i)) * expRescale μ v t₀ :=
    mul_lt_mul_of_pos_right hlamμ hpos
  linarith

/-- Core strong-solution maximum principle engine on $\bar\Omega \times [0, T]$ for any time
operator $D_t$ satisfying a single-point rescaled maximum principle with parameter $\mu$. -/
theorem strong_maximum_principle_core {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {T lam μ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    {Dt : (ℝ → ℝ) → ℝ → ℝ}
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      Dt (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x + c x t * u x t ≤ 0)
    (h_no_max : ∀ xStar ∈ Omega, ∀ tStar ∈ Ioc 0 T,
      Dt (u xStar) tStar - lam * u xStar tStar ≤ 0 →
      ¬ (0 < expRescale μ (u xStar) tStar ∧
        ∀ s ∈ Icc 0 tStar, expRescale μ (u xStar) s ≤ expRescale μ (u xStar) tStar)) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  intro x hx t ht
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T
  let uHat : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ expRescale μ (u p.1) p.2
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have huHat_cont : ContinuousOn uHat K := by
    have hfn : uHat = fun p ↦ Real.exp (-μ * p.2) * Function.uncurry u p :=
      funext fun p ↦ expRescale_apply μ (u p.1) p.2
    rw [hfn]
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_snd)).continuousOn).mul hu_cont
  obtain ⟨⟨xStar, tStar⟩, ⟨hxStar, htStar⟩, hmax⟩ :=
    hK_compact.exists_isMaxOn ⟨(x, t), ⟨hx, ht⟩⟩ huHat_cont
  have hStar_nonpos : uHat (xStar, tStar) ≤ 0 := by
    by_cases hx_in : xStar ∈ Omega
    · rcases eq_or_lt_of_le htStar.1 with rfl | ht_pos
      · simpa [uHat] using hu_init xStar hx_in
      · have ht_Ioc : tStar ∈ Ioc 0 T := ⟨ht_pos, htStar.2⟩
        by_contra hpos_not
        push Not at hpos_not
        have hu_pos : 0 < u xStar tStar := expRescale_pos_iff.mp hpos_not
        have hlocMax : IsLocalMax (fun y ↦ u y tStar) xStar := by
          refine Filter.eventually_of_mem (Omega.isOpen.mem_nhds hx_in) fun y hy ↦ ?_
          have hle : uHat (y, tStar) ≤ uHat (xStar, tStar) :=
            hmax (a := (y, tStar)) ⟨subset_closure hy, htStar⟩
          dsimp [uHat] at hle
          rw [expRescale_apply, expRescale_apply] at hle
          exact le_of_mul_le_mul_left hle (Real.exp_pos (-μ * tStar))
        have hL_nonneg : 0 ≤ strongEllipticOp a b tStar (fun y ↦ u y tStar) xStar :=
          strongEllipticOp_nonneg_of_isLocalMax a b tStar
            (hu_c2 tStar ht_Ioc xStar hx_in) (ha_diff tStar ht_Ioc xStar hx_in)
            (ha_pos tStar ht_Ioc xStar hx_in) hlocMax
        have hc_le : -lam * u xStar tStar ≤ c xStar tStar * u xStar tStar :=
          mul_le_mul_of_nonneg_right (hc xStar hx_in tStar ht_Ioc) hu_pos.le
        have hcap_sub : Dt (u xStar) tStar - lam * u xStar tStar ≤ 0 := by
          linarith [hsub xStar hx_in tStar ht_Ioc]
        have htime_max : ∀ s ∈ Icc 0 tStar,
            expRescale μ (u xStar) s ≤ expRescale μ (u xStar) tStar := fun s hs ↦
          hmax (a := (xStar, s)) ⟨hxStar, ⟨hs.1, hs.2.trans htStar.2⟩⟩
        exact h_no_max xStar hx_in tStar ht_Ioc hcap_sub ⟨hpos_not, htime_max⟩
    · have hx_front : xStar ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [frontier, Omega.isOpen.interior_eq]
        exact ⟨hxStar, hx_in⟩
      exact expRescale_nonpos_iff.mpr (hu_bdry xStar hx_front tStar htStar)
  exact expRescale_nonpos_iff.mp ((hmax (a := (x, t)) ⟨hx, ht⟩).trans hStar_nonpos)

/-- **Multiterm Theorem 2.3** (maximum principle for strong solutions of multiterm fractional
parabolic equations, `main.tex:746-760`): for $0 < \alpha_i < 1$,
$q_i(t) \ge 0$ with $\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, and $c(x, t) \ge -\lambda$, any strong
subsolution of $\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} u + \mathcal{L}(t) u + c(x, t) u \le 0$
with nonpositive initial and Dirichlet boundary data satisfies $u \le 0$ on
$\bar\Omega \times [0, T]$. -/
theorem multiterm_strong_maximum_principle {d ℓ : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {C_q T lam : ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i < 1)
    (_hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, ∀ i : Fin ℓ, IsCaputoAdmissible (α i) T (u x))
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
        c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := (∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i)) + 1
  have hμ_sum_nonneg : 0 ≤ ∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg hbase_nonneg _
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ_gt : ∀ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) < μ := fun i ↦ by
    have hle : (C_q⁻¹ * lam) ^ (1 / α i) ≤ ∑ j : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α j) :=
      Finset.single_le_sum (f := fun j : Fin ℓ ↦ (C_q⁻¹ * lam) ^ (1 / α j))
        (fun j _ ↦ Real.rpow_nonneg hbase_nonneg _) (Finset.mem_univ i)
    dsimp [μ]
    linarith
  exact strong_maximum_principle_core (μ := μ) hΩ_bdd hc ha_diff ha_pos
    hu_cont hu_init hu_bdry hu_c2 hsub fun xStar hx_in tStar ht_Ioc hcap_sub ↦
    not_isMaxOn_expRescale_of_multitermCaputoDeriv_sub_mul_nonpos
      hα0 hα1 ht_Ioc (hq_nonneg tStar ht_Ioc)
      (hCq_pos.trans_le (hq_sum tStar ht_Ioc)) hμ_nonneg
      (multiterm_lambda_lt_sum_q_mul_rpow hα0 (hq_nonneg tStar ht_Ioc) hCq_pos
        (hq_sum tStar ht_Ioc) hlam hμ_gt).le
      (hu_time xStar hx_in) (hu_init xStar hx_in) hcap_sub

/-- **Multiterm Theorem 2.3 with Leading First-Order Time Derivative**
(`main.tex:761-763`): when $0 < \alpha_i \le 1$ (including
$\alpha_1 = 1$) and $u(x, \cdot)$ is differentiable on $(0, T]$ for each $x \in \Omega$, any
strong subsolution of
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} u + \mathcal{L}(t) u + c(x, t) u \le 0$ with nonpositive
initial and Dirichlet boundary data satisfies $u \le 0$ on $\bar\Omega \times [0, T]$. -/
theorem multiterm_strong_maximum_principle_with_first_order {d ℓ : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {C_q T lam : ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i ≤ 1)
    (_hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, ∀ i : Fin ℓ, α i < 1 → IsCaputoAdmissible (α i) T (u x))
    (hu_diff_t : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ (u x) t)
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      multitermGeneralTimeDeriv α q (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
        c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := (∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i)) + 1
  have hμ_sum_nonneg : 0 ≤ ∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg hbase_nonneg _
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ_gt : ∀ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) < μ := fun i ↦ by
    have hle : (C_q⁻¹ * lam) ^ (1 / α i) ≤ ∑ j : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α j) :=
      Finset.single_le_sum (f := fun j : Fin ℓ ↦ (C_q⁻¹ * lam) ^ (1 / α j))
        (fun j _ ↦ Real.rpow_nonneg hbase_nonneg _) (Finset.mem_univ i)
    dsimp [μ]
    linarith
  exact strong_maximum_principle_core (μ := μ) hΩ_bdd hc ha_diff ha_pos
    hu_cont hu_init hu_bdry hu_c2 hsub fun xStar hx_in tStar ht_Ioc hcap_sub ↦
    not_isMaxOn_expRescale_of_multitermGeneralTimeDeriv_sub_mul_nonpos
      hα0 hα1 ht_Ioc (hq_nonneg tStar ht_Ioc) hμ_nonneg
      (multiterm_lambda_lt_sum_q_mul_rpow hα0 (hq_nonneg tStar ht_Ioc) hCq_pos
        (hq_sum tStar ht_Ioc) hlam hμ_gt)
      (hu_time xStar hx_in) (hu_diff_t xStar hx_in tStar ht_Ioc)
      (hu_init xStar hx_in) hcap_sub

/-- **Discrepancy Witness (`main.tex:760`)**: under the paper's standing
Section 4.2 order condition $0 < \alpha_i \le 1$ (`main.tex:752`), the literal typographical
condition $\alpha_1 < 0$ on line 760 is unsatisfiable (`¬ (α i₀ < 0)`). -/
theorem multiterm_alpha_lt_zero_vacuous {ℓ : ℕ}
    {α : Fin ℓ → ℝ} (hα : ∀ i : Fin ℓ, 0 < α i ∧ α i ≤ 1) (i₀ : Fin ℓ) :
    ¬ (α i₀ < 0) :=
  not_lt.mpr (hα i₀).1.le

/-- **Non-Vacuity Witness for Repaired Condition $0 < \alpha_i < 1$
(`main.tex:760`)**: the repaired pure-fractional multiterm condition
$0 < \alpha_i < 1$ is non-vacuously inhabited by a strictly decreasing fractional order tuple
$(\alpha_1, \alpha_2) = (2/3, 1/3)$, unit weights $q_i(t) = 1$, and a Caputo-admissible function on
$[0, 1]$ satisfying the multiterm Lemma 2.1 hypotheses. -/
theorem multiterm_alpha_lt_one_nonvacuous :
    ∃ (α : Fin 2 → ℝ) (q : Fin 2 → ℝ → ℝ) (v : ℝ → ℝ),
      StrictAnti α ∧
      (∀ i : Fin 2, 0 < α i ∧ α i < 1) ∧
      (∀ t : ℝ, ∀ i : Fin 2, 0 ≤ q i t) ∧
      (∀ t : ℝ, 1 ≤ ∑ i : Fin 2, q i t) ∧
      (∀ i : Fin 2, IsCaputoAdmissible (α i) 1 v) ∧
      v 0 ≤ 0 ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, multitermCaputoDeriv α q v t ≤ 0 := by
  refine ⟨![2 / 3, 1 / 3], fun _ _ ↦ 1, fun _ ↦ -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · norm_num
    · exact (not_lt_of_ge (by decide) hij).elim
    · exact (lt_irrefl _ hij).elim
  · intro i; fin_cases i <;> constructor <;> norm_num
  · intro _ _; norm_num
  · intro _; norm_num
  · intro _; exact isCaputoAdmissible_const _ 1 (-1)
  · norm_num
  · intro t _; simp [multitermCaputoDeriv_const]

/-! ### 3. Weak-Solution Extensions: Robin/Neumann (Section 4.1) and Multiterm (Section 4.2) -/

private lemma exists_ae_abs_le_of_memLp_top' {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂ν, |f x| ≤ B := by
  refine ⟨(eLpNormEssSup f ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNormEssSup f ν < ⊤ := by
    rw [← MeasureTheory.eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  have hof : ENNReal.ofReal |f x| ≤ eLpNormEssSup f ν := by
    simpa [Real.eNorm_eq_ofReal_abs] using hx
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hof

private lemma isBoundedUnder_le_ae_of_memLp_top' {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    IsBoundedUnder (· ≤ ·) (ae ν) f := by
  obtain ⟨B, _, hB⟩ := exists_ae_abs_le_of_memLp_top' hf
  exact ⟨B, eventually_map.mpr (hB.mono fun x hx ↦ (le_abs_self (f x)).trans hx)⟩

private lemma isCoboundedUnder_le_ae_of_memLp_top' {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [(ae ν).NeBot] {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    IsCoboundedUnder (· ≤ ·) (ae ν) f := by
  obtain ⟨B, _, hB⟩ := exists_ae_abs_le_of_memLp_top' hf
  exact Filter.isCoboundedUnder_le_of_eventually_le (ae ν) (x := -B)
    (hB.mono fun _ hx ↦ neg_le_of_abs_le hx)

private lemma ae_abs_value_exp_smul_sub_le' {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {μ L B t₀ s : ℝ} (hμ : 0 ≤ μ) (hs0 : 0 ≤ s) (hst : s ≤ t₀)
    {u : ℝ → W1p mu Omega 2}
    (hB : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t₀) x| ≤ B)
    (hL : ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (u t₀) x - W1p.value (u s) x| ≤ L * |t₀ - s|) :
    ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (Real.exp (-μ * t₀) • u t₀) x - W1p.value (Real.exp (-μ * s) • u s) x| ≤
        (L + μ * B) * (t₀ - s) := by
  have hts : 0 ≤ t₀ - s := sub_nonneg.mpr hst
  have hexp_s : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_diff : |Real.exp (-μ * t₀) - Real.exp (-μ * s)| ≤ μ * (t₀ - s) := by
    have hfactor :
        Real.exp (-μ * t₀) - Real.exp (-μ * s) =
          -(Real.exp (-μ * s) * (1 - Real.exp (-μ * (t₀ - s)))) := by
      have h1 : Real.exp (-μ * s) * Real.exp (-μ * (t₀ - s)) = Real.exp (-μ * t₀) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have h1 : Real.exp (-μ * (t₀ - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : -μ * (t₀ - s) + 1 ≤ Real.exp (-μ * (t₀ - s)) :=
      Real.add_one_le_exp (-μ * (t₀ - s))
    rw [hfactor, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (mul_le_mul hexp_s (by linarith) (sub_nonneg.mpr h1) zero_le_one).trans_eq (one_mul _)
  filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t₀)) (u t₀),
    W1p.value_smul_ae (Real.exp (-μ * s)) (u s), hB, hL] with x hsmul₀ hsmuls hBx hLx
  rw [hsmul₀, hsmuls, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [abs_of_nonneg hts] at hLx
  have hdecomp :
      Real.exp (-μ * t₀) * W1p.value (u t₀) x - Real.exp (-μ * s) * W1p.value (u s) x =
        Real.exp (-μ * s) * (W1p.value (u t₀) x - W1p.value (u s) x) +
          (Real.exp (-μ * t₀) - Real.exp (-μ * s)) * W1p.value (u t₀) x := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-μ * s) * |W1p.value (u t₀) x - W1p.value (u s) x| +
        |Real.exp (-μ * t₀) - Real.exp (-μ * s)| * |W1p.value (u t₀) x|
      ≤ 1 * (L * (t₀ - s)) + (μ * (t₀ - s)) * B :=
        add_le_add (mul_le_mul hexp_s hLx (abs_nonneg _) zero_le_one)
          (mul_le_mul hexp_diff hBx (abs_nonneg _) (mul_nonneg hμ hts))
    _ = (L + μ * B) * (t₀ - s) := by ring

private lemma continuousOn_essSup_value_exp_smul' {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hμ_ne : (ae (mu.restrict Omega)).NeBot)
    {T : ℝ} (μ : ℝ) {u : ℝ → W1p mu Omega 2}
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε) :
    ContinuousOn
      (fun t ↦ essSup (W1p.value (Real.exp (-μ * t) • u t)) (mu.restrict Omega))
      (Icc 0 T) := by
  let ν := mu.restrict Omega
  have hess_smul : ∀ t ∈ Icc 0 T,
      essSup (W1p.value (Real.exp (-μ * t) • u t)) ν =
        Real.exp (-μ * t) * essSup (W1p.value (u t)) ν := by
    intro t ht
    set c := Real.exp (-μ * t)
    have hc : 0 < c := Real.exp_pos (-μ * t)
    have hmem_t : MemLp (W1p.value (u t)) ⊤ ν := hu_memLp t ht
    have hmem_ct : MemLp (W1p.value (c • u t)) ⊤ ν :=
      (hmem_t.const_smul c).ae_eq (W1p.value_smul_ae c (u t)).symm
    have hle1 : essSup (W1p.value (c • u t)) ν ≤ c * essSup (W1p.value (u t)) ν := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top' hmem_ct)
      filter_upwards [W1p.value_smul_ae c (u t),
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_t)] with x hsmul hle
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hle hc.le
    have hle2 : essSup (W1p.value (u t)) ν ≤ c⁻¹ * essSup (W1p.value (c • u t)) ν := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top' hmem_t)
      filter_upwards [W1p.value_smul_ae c (u t),
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_ct)] with x hsmul hle
      rw [hsmul, Pi.smul_apply, smul_eq_mul] at hle
      have h1 := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
    have hle2' : c * essSup (W1p.value (u t)) ν ≤ essSup (W1p.value (c • u t)) ν := by
      have hmul := mul_le_mul_of_nonneg_left hle2 hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact le_antisymm hle1 hle2'
  have hcont_u : ContinuousOn (fun t ↦ essSup (W1p.value (u t)) ν) (Icc 0 T) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hu_cont t₀ ht₀ (ε / 2) (half_pos hε)))
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hae := hball hdist ht
    have hmem_t := hu_memLp t ht
    have hmem_t₀ := hu_memLp t₀ ht₀
    have h1 : essSup (W1p.value (u t)) ν ≤ essSup (W1p.value (u t₀)) ν + ε / 2 := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top' hmem_t)
      filter_upwards [hae,
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_t₀)] with x hx hle₀
      linarith [(le_abs_self _).trans hx]
    have h2 : essSup (W1p.value (u t₀)) ν ≤ essSup (W1p.value (u t)) ν + ε / 2 := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top' hmem_t₀)
      filter_upwards [hae,
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_t)] with x hx hle_t
      rw [abs_sub_comm] at hx
      linarith [(le_abs_self _).trans hx]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn).mul hcont_u).congr hess_smul

/-- Core weak-solution maximum principle engine unifying the Section 4.1 boundary extensions,
Section 4.2 multiterm extension, and Section 4.3 variable-order multiterm extension of
Theorem 3.1 (`main.tex:618-701, 709-793`). -/
theorem variableOrder_weak_maximum_principle_core {d ℓ : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {α : Fin ℓ → ℝ → ℝ} {q : Fin ℓ → ℝ → ℝ} {C_L T lam μ : ℝ}
    (hα0 : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 < α i t)
    (hα1 : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α i t < 1)
    (hT : 0 < T) (hμ : 0 ≤ μ)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_pos : ∀ t ∈ Ioc 0 T, 0 < ∑ i : Fin ℓ, q i t)
    (hlamμ : ∀ t ∈ Ioc 0 T, lam ≤ ∑ i : Fin ℓ, q i t * μ ^ (α i t))
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (h_step : ∀ t₀ ∈ Ioc 0 T, ∀ (M : ℝ), 0 < M → ∀ (ε : ℝ), 0 < ε → ε < M / 2 →
      ∀ (hM' : 0 ≤ M - ε),
      let uHat₀ := Real.exp (-μ * t₀) • u t₀
      let χ := normalizedPosPartAbove hM' uHat₀
      (∀ᵐ x ∂mu.restrict Omega, W1p.value uHat₀ x ≤ M) →
      (∀ i : Fin ℓ, IsCaputoAdmissible (α i t₀) T (spatialPairing u χ)) ∧
      (∑ i : Fin ℓ, q i t₀ * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀) -
        lam * spatialPairing u χ t₀ ≤ Real.exp (μ * t₀) * ε * C_L) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  intro t ht
  suffices hae_nonpos : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0 by
    exact ⟨hae_nonpos, essSup_nonpos_of_ae_nonpos (mu.restrict Omega) hae_nonpos⟩
  let ν := mu.restrict Omega
  by_cases hν_zero : ν = 0
  · simp [ν, hν_zero]
  · have hν_ne : (ae ν).NeBot := ae_neBot.mpr hν_zero
    let uHat : ℝ → W1p mu Omega 2 := fun s ↦ Real.exp (-μ * s) • u s
    let S : ℝ → ℝ := fun s ↦ essSup (W1p.value (uHat s)) ν
    have hS_cont : ContinuousOn S (Icc 0 T) :=
      continuousOn_essSup_value_exp_smul' hν_ne μ hu_memLp hu_cont
    have hS0 : S 0 ≤ 0 := by
      dsimp [S, uHat]
      refine essSup_nonpos_of_ae_nonpos ν ?_
      filter_upwards [W1p.value_smul_ae (Real.exp (-μ * 0)) (u 0), hu_init] with x hsmul h0
      rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_zero, Real.exp_zero, one_mul]
      exact h0
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hS_cont
    let M : ℝ := S t₀
    have hM_nonpos : M ≤ 0 := by
      rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
      · exact hS0
      · have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_mem.2⟩
        by_contra hM_pos
        push Not at hM_pos
        have huHat_le : ∀ s ∈ Icc 0 T, ∀ᵐ x ∂ν, W1p.value (uHat s) x ≤ M := by
          intro s hs
          have hmem_s : MemLp (W1p.value (uHat s)) ⊤ ν :=
            ((hu_memLp s hs).const_smul (Real.exp (-μ * s))).ae_eq
              (W1p.value_smul_ae (Real.exp (-μ * s)) (u s)).symm
          have hSs : S s ≤ M := ht₀_max hs
          filter_upwards [ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_s)] with x hx
          exact hx.trans hSs
        obtain ⟨B, hB0, hB⟩ := exists_ae_abs_le_of_memLp_top' (hu_memLp t₀ ht₀_mem)
        obtain ⟨L, hL0, hLip⟩ :=
          hu_lip (half_pos ht₀_pos) (half_lt_self ht₀_pos) ht₀_mem.2
        let C₀ : ℝ := L + μ * B
        have hC₀ : 0 ≤ C₀ := add_nonneg hL0 (mul_nonneg hμ hB0)
        let δ₀ : ℝ := min (M / 2) (t₀ / 2)
        have hδ₀ : 0 < δ₀ := lt_min (half_pos hM_pos) (half_pos ht₀_pos)
        have hest : ∀ ε ∈ Ioo 0 δ₀,
            ∑ i : Fin ℓ,
              q i t₀ *
                ((luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                  C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                  Real.Gamma (1 - α i t₀)) ≤
              ε * C_L := by
          intro ε hε
          have hε0 : 0 < ε := hε.1
          have hεM2 : ε < M / 2 := hε.2.trans_le (min_le_left _ _)
          have hεt2 : ε < t₀ / 2 := hε.2.trans_le (min_le_right _ _)
          have hεt : ε < t₀ := hεt2.trans (half_lt_self ht₀_pos)
          have hM' : 0 ≤ M - ε := by linarith
          have hM'_lt : M - ε < S t₀ := sub_lt_self M hε0
          have hsupp : ν {x | M - ε < W1p.value (uHat t₀) x} ≠ 0 :=
            measure_lt_value_ne_zero_of_lt_essSup hM' hM'_lt
          let χ : W1p mu Omega 2 := normalizedPosPartAbove hM' (uHat t₀)
          have hχ_nonneg : ∀ᵐ x ∂ν, 0 ≤ W1p.value χ x :=
            value_normalizedPosPartAbove_nonneg_ae hM' (uHat t₀)
          have hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1 :=
            integral_value_normalizedPosPartAbove hM' hsupp
          obtain ⟨hv_adm, hmulti_le⟩ :=
            h_step t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' (huHat_le t₀ ht₀_mem)
          have hv0 : spatialPairing u χ 0 ≤ 0 :=
            spatialPairing_nonpos_of_ae_nonpos u χ 0 hu_init hχ_nonneg
          have hvt₀ : M - ε ≤ expRescale μ (spatialPairing u χ) t₀ := by
            rw [← spatialPairing_exp_smul_apply, spatialPairing_def]
            exact le_integral_mul_value_normalizedPosPartAbove hM' hsupp
          have hfar : ∀ s ∈ Ioo 0 (t₀ - ε),
              -ε ≤ expRescale μ (spatialPairing u χ) t₀ -
                expRescale μ (spatialPairing u χ) s := by
            intro s hs
            exact neg_sub_le_expRescale_spatialPairing_sub hχ_nonneg hχ_int hvt₀
              (huHat_le s ⟨hs.1.le, (hs.2.trans (sub_lt_self t₀ hε0)).le.trans ht₀_mem.2⟩)
          have hnear : ∀ s ∈ Ioo (t₀ - ε) t₀,
              -C₀ * (t₀ - s) ≤
                expRescale μ (spatialPairing u χ) t₀ - expRescale μ (spatialPairing u χ) s := by
            intro s hs
            have hs_Icc : s ∈ Icc (t₀ / 2) t₀ := ⟨by linarith [hs.1], hs.2.le⟩
            have ht₀_Icc : t₀ ∈ Icc (t₀ / 2) t₀ := ⟨(half_lt_self ht₀_pos).le, le_rfl⟩
            have hlip_s :=
              ae_abs_value_exp_smul_sub_le' hμ (by linarith [hs.1]) hs.2.le hB
                (hLip t₀ ht₀_Icc s hs_Icc)
            have habs := abs_expRescale_spatialPairing_sub_le hχ_nonneg hχ_int hlip_s
            linarith [neg_le_of_abs_le habs]
          have hterm_le : ∀ i : Fin ℓ,
              q i t₀ *
                ((luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                  C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                  Real.Gamma (1 - α i t₀)) +
              (q i t₀ * μ ^ (α i t₀)) * expRescale μ (spatialPairing u χ) t₀ ≤
              q i t₀ *
                (Real.exp (-μ * t₀) * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀) :=
            fun i ↦ by
              have hα0i := hα0 t₀ ht₀_Ioc i
              have hα1i := hα1 t₀ ht₀_Ioc i
              have hG : 0 < Real.Gamma (1 - α i t₀) := Real.Gamma_pos_of_pos (by linarith)
              let R := caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                μ ^ (α i t₀) * spatialPairing u χ t₀
              let C_eff := Real.exp (-μ * t₀) * ε⁻¹ * R
              have hsub_eff :
                  caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                    μ ^ (α i t₀) * spatialPairing u χ t₀ ≤
                  Real.exp (μ * t₀) * ε * C_eff := by
                have hexp : Real.exp (μ * t₀) * Real.exp (-μ * t₀) = 1 := by
                  rw [← Real.exp_add, show μ * t₀ + -μ * t₀ = 0 by ring, Real.exp_zero]
                have hEq : Real.exp (μ * t₀) * ε * C_eff = R := by
                  dsimp [C_eff]
                  calc Real.exp (μ * t₀) * ε * (Real.exp (-μ * t₀) * ε⁻¹ * R)
                      = (Real.exp (μ * t₀) * Real.exp (-μ * t₀)) * (ε * ε⁻¹) * R := by ring
                    _ = R := by rw [hexp, mul_inv_cancel₀ hε0.ne', one_mul, one_mul]
                rw [hEq]
              have hest_i := perturbed_luchkoOmega_estimate
                hα0i hα1i hμ le_rfl hC₀ (hv_adm i) hv0 ht₀_Ioc hε0 hεt hM'
                hsub_eff hvt₀ hfar hnear
              have hRHS_i :
                  Real.Gamma (1 - α i t₀) * ε * C_eff =
                    Real.Gamma (1 - α i t₀) *
                      (Real.exp (-μ * t₀) * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                        μ ^ (α i t₀) * expRescale μ (spatialPairing u χ) t₀) := by
                dsimp [C_eff, R]
                rw [expRescale_apply]
                have hε_c : ε * (Real.exp (-μ * t₀) * ε⁻¹) = Real.exp (-μ * t₀) := by
                  calc ε * (Real.exp (-μ * t₀) * ε⁻¹) = (ε * ε⁻¹) * Real.exp (-μ * t₀) := by ring
                    _ = Real.exp (-μ * t₀) := by rw [mul_inv_cancel₀ hε0.ne', one_mul]
                calc Real.Gamma (1 - α i t₀) * ε *
                      (Real.exp (-μ * t₀) * ε⁻¹ *
                        (caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                          μ ^ (α i t₀) * spatialPairing u χ t₀))
                    = Real.Gamma (1 - α i t₀) * (ε * (Real.exp (-μ * t₀) * ε⁻¹)) *
                        (caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                          μ ^ (α i t₀) * spatialPairing u χ t₀) := by ring
                  _ = Real.Gamma (1 - α i t₀) * Real.exp (-μ * t₀) *
                        (caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                          μ ^ (α i t₀) * spatialPairing u χ t₀) := by rw [hε_c]
                  _ = Real.Gamma (1 - α i t₀) *
                        (Real.exp (-μ * t₀) * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ -
                          μ ^ (α i t₀) *
                            (Real.exp (-μ * t₀) * spatialPairing u χ t₀)) := by ring
              rw [hRHS_i] at hest_i
              have hdiv_i :
                  (luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                    C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                      Real.Gamma (1 - α i t₀) +
                  μ ^ (α i t₀) * expRescale μ (spatialPairing u χ) t₀ ≤
                  Real.exp (-μ * t₀) * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ := by
                have h1 :
                    (luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                      C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                        Real.Gamma (1 - α i t₀) +
                    μ ^ (α i t₀) * expRescale μ (spatialPairing u χ) t₀ =
                    (luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                      C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀) +
                      Real.Gamma (1 - α i t₀) *
                        (μ ^ (α i t₀) * expRescale μ (spatialPairing u χ) t₀)) /
                      Real.Gamma (1 - α i t₀) := by
                  field_simp [hG.ne']
                rw [h1, div_le_iff₀ hG]
                linarith
              have hmul_q := mul_le_mul_of_nonneg_left hdiv_i (hq_nonneg t₀ ht₀_Ioc i)
              linarith
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_le
          have hRHS :
              ∑ i : Fin ℓ,
                q i t₀ * (Real.exp (-μ * t₀) * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀) =
              Real.exp (-μ * t₀) *
                ∑ i : Fin ℓ, q i t₀ * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hRHS] at hsum_le
          have hsub_exp :
              Real.exp (-μ * t₀) *
                  (∑ i : Fin ℓ, q i t₀ * caputoTimeDeriv (α i t₀) (spatialPairing u χ) t₀) -
                lam * expRescale μ (spatialPairing u χ) t₀ ≤ ε * C_L := by
            have h1 := mul_le_mul_of_nonneg_left hmulti_le (Real.exp_pos (-μ * t₀)).le
            have hexp_cancel :
                Real.exp (-μ * t₀) * (Real.exp (μ * t₀) * ε * C_L) = ε * C_L := by
              calc Real.exp (-μ * t₀) * (Real.exp (μ * t₀) * ε * C_L)
                  = (Real.exp (-μ * t₀) * Real.exp (μ * t₀)) * ε * C_L := by ring
                _ = ε * C_L := by
                  rw [← Real.exp_add, show -μ * t₀ + μ * t₀ = 0 by ring,
                    Real.exp_zero, one_mul]
            rw [expRescale_apply]
            linarith
          have hlam_mul := mul_le_mul_of_nonneg_right (hlamμ t₀ ht₀_Ioc) (hM'.trans hvt₀)
          linarith
        have hLHS_lim :
            Tendsto
              (fun ε : ℝ ↦
                ∑ i : Fin ℓ,
                  q i t₀ *
                    ((luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                      C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                      Real.Gamma (1 - α i t₀)))
              (𝓝[>] 0)
              (𝓝 (∑ i : Fin ℓ,
                q i t₀ * ((luchkoOmega (α i t₀) μ t₀ * M) / Real.Gamma (1 - α i t₀)))) := by
          refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
          have h1α : 0 < 1 - α i t₀ := by linarith [hα1 t₀ ht₀_Ioc i]
          have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α i t₀)) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 - α i t₀)) 0 :=
              continuousAt_id.rpow_const (Or.inr h1α.le)
            simpa [Real.zero_rpow h1α.ne'] using hc.continuousWithinAt.tendsto
          have hid_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
            continuous_id.continuousWithinAt
          have h1 : Tendsto (fun ε : ℝ ↦ luchkoOmega (α i t₀) μ t₀ * (M - ε)) (𝓝[>] 0)
              (𝓝 (luchkoOmega (α i t₀) μ t₀ * (M - 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub hid_lim)
          have h2 :
              Tendsto (fun ε : ℝ ↦ C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀))
                (𝓝[>] 0) (𝓝 (C₀ * (α i t₀ / (1 - α i t₀)) * 0)) :=
            tendsto_const_nhds.mul hrpow_lim
          have hnum :
              Tendsto
                (fun ε : ℝ ↦
                  luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                    C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀))
                (𝓝[>] 0) (𝓝 (luchkoOmega (α i t₀) μ t₀ * M)) := by
            simpa using (h1.sub hrpow_lim).sub h2
          exact tendsto_const_nhds.mul (hnum.div_const (Real.Gamma (1 - α i t₀)))
        have hRHS_lim : Tendsto (fun ε : ℝ ↦ ε * C_L) (𝓝[>] 0) (𝓝 0) := by
          have hid_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
            continuous_id.continuousWithinAt
          simpa using hid_lim.mul (tendsto_const_nhds (x := C_L))
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            ∑ i : Fin ℓ,
              q i t₀ *
                ((luchkoOmega (α i t₀) μ t₀ * (M - ε) - ε ^ (1 - α i t₀) -
                  C₀ * (α i t₀ / (1 - α i t₀)) * ε ^ (1 - α i t₀)) /
                  Real.Gamma (1 - α i t₀)) ≤
              ε * C_L := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
          exact hest ε hε
        have h_le_zero := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hev
        have h_factor :
            ∑ i : Fin ℓ, q i t₀ * ((luchkoOmega (α i t₀) μ t₀ * M) / Real.Gamma (1 - α i t₀)) =
              (∑ i : Fin ℓ,
                q i t₀ * (luchkoOmega (α i t₀) μ t₀ / Real.Gamma (1 - α i t₀))) * M := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h_factor] at h_le_zero
        have hex_pos : ∃ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 < q i t₀ := by
          by_contra hnot
          push Not at hnot
          have hzero : ∑ i : Fin ℓ, q i t₀ = 0 :=
            Finset.sum_eq_zero fun i _ ↦
              le_antisymm (hnot i (Finset.mem_univ i)) (hq_nonneg t₀ ht₀_Ioc i)
          linarith [hq_pos t₀ ht₀_Ioc]
        obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
        have hω_pos :
            0 < ∑ i : Fin ℓ, q i t₀ * (luchkoOmega (α i t₀) μ t₀ / Real.Gamma (1 - α i t₀)) := by
          refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, hj_mem, ?_⟩
          · exact mul_nonneg (hq_nonneg t₀ ht₀_Ioc i)
              (div_nonneg (luchkoOmega_pos (hα0 t₀ ht₀_Ioc i) hμ ht₀_pos).le
                (Real.Gamma_pos_of_pos (by linarith [hα1 t₀ ht₀_Ioc i])).le)
          · exact mul_pos hj_pos
              (div_pos (luchkoOmega_pos (hα0 t₀ ht₀_Ioc j) hμ ht₀_pos)
                (Real.Gamma_pos_of_pos (by linarith [hα1 t₀ ht₀_Ioc j])))
        nlinarith
    have hSt : S t ≤ 0 := (ht₀_max ht).trans hM_nonpos
    have hmem_hat : MemLp (W1p.value (uHat t)) ⊤ ν :=
      ((hu_memLp t ht).const_smul (Real.exp (-μ * t))).ae_eq
        (W1p.value_smul_ae (Real.exp (-μ * t)) (u t)).symm
    filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t)) (u t),
      ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top' hmem_hat)] with x hsmul hle
    have hhat_nonpos : W1p.value (uHat t) x ≤ 0 := hle.trans hSt
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hhat_nonpos
    exact nonpos_of_mul_nonpos_right hhat_nonpos (Real.exp_pos (-μ * t))

/-- Normalized test-function form of the Section 4.1 modified Lemma 3.2 bound
(`weakEllipticPairing_posPartAbove_add_robin_boundary_ge`). -/
theorem weakEllipticPairing_normalizedPosPartAbove_add_robin_boundary_ge {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    (mu_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    {w : W1p mu Omega 2}
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M)
    {Bw g : EuclideanSpace ℝ (Fin d) → ℝ}
    {tr : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (htr_smul : ∀ (r : ℝ) (v : W1p mu Omega 2),
      ∀ᵐ x ∂mu_bdry, tr (r • v) x = r * tr v x)
    (htr_posPartAbove : ∀ᵐ x ∂mu_bdry,
      tr (W1p.posPartAbove (by norm_num) hM' w) x = max (tr w x - M') 0)
    (hBw_int : Integrable (fun x ↦ Bw x * tr (W1p.posPartAbove (by norm_num) hM' w) x) mu_bdry)
    (hgw_int : Integrable
      (fun x ↦ g x * tr w x * tr (W1p.posPartAbove (by norm_num) hM' w) x) mu_bdry)
    (hg : ∀ᵐ x ∂mu_bdry, 0 ≤ g x) :
    -C_L * (M - M') ≤
      (weakEllipticPairing a b t w (normalizedPosPartAbove hM' w) -
        ∫ x, Bw x * tr (normalizedPosPartAbove hM' w) x ∂mu_bdry) +
      ∫ x, (Bw x + g x * tr w x) * tr (normalizedPosPartAbove hM' w) x ∂mu_bdry := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  set I := ∫ x in Omega, W1p.value χ₀ x ∂mu
  have hI : 0 ≤ I := integral_value_posPartAbove_nonneg hM' w
  have htr_χ : ∀ᵐ x ∂mu_bdry, tr (normalizedPosPartAbove hM' w) x = I⁻¹ * tr χ₀ x := by
    rw [normalizedPosPartAbove_def]; exact htr_smul I⁻¹ χ₀
  have hbdry1 :
      ∫ x, Bw x * tr (normalizedPosPartAbove hM' w) x ∂mu_bdry =
        I⁻¹ * ∫ x, Bw x * tr χ₀ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae (htr_χ.mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  have hbdry2 :
      ∫ x, (Bw x + g x * tr w x) * tr (normalizedPosPartAbove hM' w) x ∂mu_bdry =
        I⁻¹ * ∫ x, (Bw x + g x * tr w x) * tr χ₀ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae (htr_χ.mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  have hpair :
      weakEllipticPairing a b t w (normalizedPosPartAbove hM' w) =
        I⁻¹ * weakEllipticPairing a b t w χ₀ := by
    rw [normalizedPosPartAbove_def, weakEllipticPairing_smul_right]
  rw [hpair, hbdry1, hbdry2]
  rcases hI.eq_or_lt with hI0 | hIpos
  · rw [← hI0, inv_zero]
    linarith [mul_nonneg hL.c_nonneg (sub_nonneg.mpr hM'M)]
  · have hbound := weakEllipticPairing_posPartAbove_add_robin_boundary_ge
      mu_bdry hM' hM'M hL hw_le hBw_int hgw_int hg htr_posPartAbove
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hIpos.le)
    calc -C_L * (M - M') = I⁻¹ * (-C_L * (M - M') * I) := by field_simp [hIpos.ne']
      _ ≤ I⁻¹ * ((weakEllipticPairing a b t w χ₀ - ∫ x, Bw x * tr χ₀ x ∂mu_bdry) +
            ∫ x, (Bw x + g x * tr w x) * tr χ₀ x ∂mu_bdry) := hmul
      _ = (I⁻¹ * weakEllipticPairing a b t w χ₀ - I⁻¹ * ∫ x, Bw x * tr χ₀ x ∂mu_bdry) +
            I⁻¹ * ∫ x, (Bw x + g x * tr w x) * tr χ₀ x ∂mu_bdry := by ring

/-- **Section 4.1 Weak Maximum Principle for Neumann and Robin Boundary Conditions**
(`main.tex:709-738`): extending Theorem 3.1 when the Dirichlet
condition $u \le 0$ on $\partial\Omega$ is replaced by the Robin/Neumann condition
$\mathcal{B} u + g u \le 0$ on $\partial\Omega$ with weight $g \ge 0$, understood in the weak sense
$\langle (D_t^\alpha + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t), \chi \rangle
+ \int_{\partial\Omega} (\mathcal{B} u + g u)\chi \le 0$ for all nonnegative $\chi \in H^1(\Omega)$,
using the modified Lemma 3.2 bound `weakEllipticPairing_posPartAbove_add_robin_boundary_ge` from
`WeakTruncation.lean` (see `mixed_weak_maximum_principle` and `periodic_weak_maximum_principle`
in `BoundaryAndVariableOrder.lean` for mixed Dirichlet--Robin and periodic boundary conditions). -/
theorem robin_weak_maximum_principle {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    (mu_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    {α T lam C_L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    (hg : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu_bdry, 0 ≤ g x t)
    {u : ℝ → W1p mu Omega 2}
    {Bu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {tr : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (htr_smul : ∀ (r : ℝ) (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_bdry, tr (r • w) x = r * tr w x)
    (htr_posPartAbove : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_bdry,
        tr (W1p.posPartAbove (by norm_num) hM' w) x = max (tr w x - M') 0)
    (hBu_int : ∀ t ∈ Ioc 0 T, ∀ χ : W1p mu Omega 2,
      Integrable (fun x ↦ Bu t x * tr χ x) mu_bdry)
    (hgu_int : ∀ t ∈ Ioc 0 T, ∀ χ : W1p mu Omega 2,
      Integrable (fun x ↦ g x t * tr (u t) x * tr χ x) mu_bdry)
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ : W1p mu Omega 2, IsCaputoAdmissible α T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ : W1p mu Omega 2,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ : W1p mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        caputoTimeDeriv α (spatialPairing u χ) t +
          (weakEllipticPairing a b t (u t) χ - ∫ x, Bu t x * tr χ x ∂mu_bdry) +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) +
          (∫ x, (Bu t x + g x t * tr (u t) x) * tr χ x ∂mu_bdry) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  let μ : ℝ := lam ^ (1 / α)
  have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
  have hμα : μ ^ α = lam := by
    dsimp [μ]; rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
  refine variableOrder_weak_maximum_principle_core (ℓ := 1) (α := fun _ _ ↦ α) (q := fun _ _ ↦ 1)
    (C_L := C_L) (lam := lam) (μ := μ)
    (fun _ _ _ ↦ hα0) (fun _ _ _ ↦ hα1) hT hμ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [hμα]) hu_init hu_memLp hu_cont hu_lip ?_
  intro t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' w χ hw_le
  set r := Real.exp (-μ * t₀)
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  refine ⟨fun _ ↦ hu_adm χ, ?_⟩
  have hBw_int : Integrable (fun x ↦ (r * Bu t₀ x) * tr χ₀ x) mu_bdry := by
    simpa [mul_assoc] using (hBu_int t₀ ht₀_Ioc χ₀).const_mul r
  have hgw_int : Integrable (fun x ↦ g x t₀ * tr w x * tr χ₀ x) mu_bdry :=
    ((hgu_int t₀ ht₀_Ioc χ₀).const_mul r).congr
      ((htr_smul r (u t₀)).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  have hL_ge := weakEllipticPairing_normalizedPosPartAbove_add_robin_boundary_ge
    mu_bdry hM' (sub_le_self M hε0.le) (hL t₀ ht₀_Ioc) hw_le
    htr_smul (htr_posPartAbove hM' w) hBw_int hgw_int (hg t₀ ht₀_Ioc)
  rw [show M - (M - ε) = ε by ring] at hL_ge
  have hpair_r : weakEllipticPairing a b t₀ w χ = r * weakEllipticPairing a b t₀ (u t₀) χ :=
    weakEllipticPairing_smul_left a b t₀ r (u t₀) χ
  have hbdry1_r :
      ∫ x, (r * Bu t₀ x) * tr χ x ∂mu_bdry = r * ∫ x, Bu t₀ x * tr χ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hbdry2_r :
      ∫ x, (r * Bu t₀ x + g x t₀ * tr w x) * tr χ x ∂mu_bdry =
        r * ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((htr_smul r (u t₀)).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  change -C_L * ε ≤
    (weakEllipticPairing a b t₀ w χ - ∫ x, (r * Bu t₀ x) * tr χ x ∂mu_bdry) +
      ∫ x, (r * Bu t₀ x + g x t₀ * tr w x) * tr χ x ∂mu_bdry at hL_ge
  rw [hpair_r, hbdry1_r, hbdry2_r] at hL_ge
  have hL_u :
      -Real.exp (μ * t₀) * ε * C_L ≤
        (weakEllipticPairing a b t₀ (u t₀) χ - ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
          ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry := by
    have hmul := mul_le_mul_of_nonneg_left hL_ge (Real.exp_pos (μ * t₀)).le
    have hexp_id : Real.exp (μ * t₀) * r = 1 := by
      dsimp [r]; rw [← Real.exp_add, show μ * t₀ + -μ * t₀ = 0 by ring, Real.exp_zero]
    have hRHS :
        Real.exp (μ * t₀) *
          ((r * weakEllipticPairing a b t₀ (u t₀) χ - r * ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
            r * ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry) =
        (Real.exp (μ * t₀) * r) *
          ((weakEllipticPairing a b t₀ (u t₀) χ - ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
            ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry) := by ring
    rw [hRHS, hexp_id, one_mul] at hmul
    linarith
  have hreact :=
    integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge hM'
      (hc_int t₀ ht₀_Ioc χ) (hc_ge t₀ ht₀_Ioc)
  have hsub_t₀ := hsub t₀ ht₀_Ioc χ (value_normalizedPosPartAbove_nonneg_ae hM' w)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul]
  linarith

/-- **Multiterm Theorem 3.1** (maximum principle for weak solutions of multiterm fractional
parabolic equations, `main.tex:746-760`): for $0 < \alpha_i < 1$,
$q_i(t) \ge 0$ with $\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, and $c(x, t) \ge -\lambda$ a.e. on
$\Omega$, any weak subsolution $u$ satisfying $u(\cdot, 0) \le 0$ a.e. in $\Omega$,
$u(\cdot, t) \le 0$ on $\partial\Omega$ (`IsWeakBoundaryNonpos (u t)`), and
$\langle (\sum_i q_i(t) D_t^{\alpha_i} + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t), \chi \rangle
\le 0$ for all a.e.-nonnegative $\chi \in H^1_0(\Omega)$ satisfies $u(\cdot, t) \le 0$ a.e. in
$\Omega$ and $\mathrm{ess\,sup}_\Omega u(\cdot, t) \le 0$ for all $t \in [0, T]$. -/
theorem multiterm_weak_maximum_principle {d ℓ : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {α : Fin ℓ → ℝ} {q : Fin ℓ → ℝ → ℝ} {C_q T lam C_L : ℝ}
    (hα0 : ∀ i : Fin ℓ, 0 < α i) (hα1 : ∀ i : Fin ℓ, α i < 1)
    (hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_bdry : ∀ t ∈ Icc 0 T, IsWeakBoundaryNonpos (u t))
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ w1p0Submodule mu Omega 2, ∀ i : Fin ℓ,
      IsCaputoAdmissible (α i) T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        multitermCaputoDeriv α q (spatialPairing u χ) t + weakEllipticPairing a b t (u t) χ +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := (∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i)) + 1
  have hμ_sum_nonneg : 0 ≤ ∑ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg hbase_nonneg _
  have hμ : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ_gt : ∀ i : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α i) < μ := fun i ↦ by
    have hle : (C_q⁻¹ * lam) ^ (1 / α i) ≤ ∑ j : Fin ℓ, (C_q⁻¹ * lam) ^ (1 / α j) :=
      Finset.single_le_sum (f := fun j : Fin ℓ ↦ (C_q⁻¹ * lam) ^ (1 / α j))
        (fun j _ ↦ Real.rpow_nonneg hbase_nonneg _) (Finset.mem_univ i)
    dsimp [μ]
    linarith
  refine variableOrder_weak_maximum_principle_core (α := fun i _ ↦ α i)
    (C_L := C_L) (lam := lam) (μ := μ)
    (fun _ _ ↦ hα0) (fun _ _ ↦ hα1) hT hμ hq_nonneg
    (fun t ht ↦ hCq_pos.trans_le (hq_sum t ht))
    (fun t ht ↦ (multiterm_lambda_lt_sum_q_mul_rpow
      hα0 (hq_nonneg t ht) hCq_pos (hq_sum t ht) hlam hμ_gt).le)
    hu_init hu_memLp hu_cont hu_lip ?_
  intro t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' uHat₀ χ hw_le
  have hbdry_hat : IsWeakBoundaryNonpos uHat₀ :=
    (hu_bdry t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩).smul_of_nonneg (Real.exp_pos (-μ * t₀)).le
  have hχ_mem : χ ∈ w1p0Submodule mu Omega 2 :=
    hbdry_hat.normalizedPosPartAbove_mem_w1p0Submodule hM'
  have hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x :=
    value_normalizedPosPartAbove_nonneg_ae hM' uHat₀
  refine ⟨hu_adm χ hχ_mem, ?_⟩
  have hell := weakEllipticPairing_ge_neg_exp_mul_sub_of_normalizedPosPartAbove
    hM' (sub_le_self M hε0.le) (hL t₀ ht₀_Ioc) hw_le
  rw [show M - (M - ε) = ε by ring] at hell
  have hreact := integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge
    hM' (hc_int t₀ ht₀_Ioc χ hχ_mem) (hc_ge t₀ ht₀_Ioc)
  have hsub_t₀ := hsub t₀ ht₀_Ioc χ hχ_mem hχ_nonneg
  rw [multitermCaputoDeriv_def] at hsub_t₀
  linarith

/-! ### 4. Variable-Order Time-Fractional Parabolic Equations (Section 4.3) -/

/-- The variable-order drift-Caputo time derivative operator
$D_t^{\bar\alpha(t)} v(t) := \partial_t v(t) + q(t) D_t^{\alpha(t)} v(t)$ from Section 4.3
(`main.tex:775-777`). -/
def variableOrderDriftCaputo (α q : ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv v t + q t * caputoTimeDeriv (α t) v t

theorem variableOrderDriftCaputo_def (α q : ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    variableOrderDriftCaputo α q v t = deriv v t + q t * caputoTimeDeriv (α t) v t := by
  rfl

/-- **Lemma 2.1 for Variable-Order Drift-Caputo Operator**
(`main.tex:784-787`): if $0 < \alpha(t_0) < 1$, $q(t_0) \ge 0$,
$\mu \ge 0$, $0 \le \lambda < \mu + q(t_0) \mu^{\alpha(t_0)}$, $v$ is Caputo-admissible of order
$\alpha(t_0)$ on $[0, T]$ and differentiable at $t_0 \in (0, T]$ with $v(0) \le 0$, and
`variableOrderDriftCaputo α q v t₀ - lam * v t₀ ≤ 0`, then $\hat v(t) = e^{-\mu t} v(t)$ cannot
attain a positive maximum on $[0, t_0]$ at $t = t_0$. -/
theorem not_isMaxOn_expRescale_of_variableOrderDriftCaputo_sub_mul_nonpos
    {α q : ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc 0 T)
    (hα0 : 0 < α t₀) (hα1 : α t₀ < 1) (hq : 0 ≤ q t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam < μ + q t₀ * μ ^ (α t₀))
    (hv_adm : IsCaputoAdmissible (α t₀) T v)
    (hv_diff : DifferentiableAt ℝ v t₀) (hv0 : v 0 ≤ 0)
    (hsub : variableOrderDriftCaputo α q v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) := by
  rintro ⟨hpos, hmax⟩
  have hderiv := mul_expRescale_le_exp_neg_mul_deriv_of_isMaxOn ht₀.1 hv_diff hmax
  have hG : 0 < Real.Gamma (1 - α t₀) := Real.Gamma_pos_of_pos (by linarith)
  have heq := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega hα0 hα1 hμ hv_adm ht₀
  rw [luchkoLambdaInfty_def] at heq
  have hint_nonneg :
      0 ≤ ∫ s in Ioo 0 t₀,
        luchkoOmegaKernel (α t₀) μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (luchkoOmegaKernel_pos hα0 hs.2).le
        (sub_nonneg.mpr (hmax s (Ioo_subset_Icc_self hs)))
  have hv0_nonpos : Real.exp (-μ * t₀) * (t₀ ^ (-α t₀) * v 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht₀.1.le _) hv0)
  have hω_pos : 0 < luchkoOmega (α t₀) μ t₀ * expRescale μ v t₀ :=
    mul_pos (luchkoOmega_pos hα0 hμ ht₀.1) hpos
  have hcap :
      μ ^ (α t₀) * expRescale μ v t₀ ≤
        Real.exp (-μ * t₀) * caputoTimeDeriv (α t₀) v t₀ := by
    have h1 :
        Real.Gamma (1 - α t₀) * (μ ^ (α t₀) * expRescale μ v t₀) ≤
          Real.Gamma (1 - α t₀) * (Real.exp (-μ * t₀) * caputoTimeDeriv (α t₀) v t₀) := by
      linarith
    exact le_of_mul_le_mul_left h1 hG
  have hq_cap := mul_le_mul_of_nonneg_left hcap hq
  have hsub_exp :
      Real.exp (-μ * t₀) * variableOrderDriftCaputo α q v t₀ ≤ lam * expRescale μ v t₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-μ * t₀)).le
    rw [expRescale_apply]
    linarith
  rw [variableOrderDriftCaputo_def] at hsub_exp
  have hstrict :
      lam * expRescale μ v t₀ < (μ + q t₀ * μ ^ (α t₀)) * expRescale μ v t₀ :=
    mul_lt_mul_of_pos_right hlamμ hpos
  linarith

/-- The variable-order multiterm Caputo fractional time derivative operator
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} v(t)$ from Section 4.3
(`main.tex:791-793`). -/
def variableOrderMultitermCaputo {ℓ : ℕ} (α q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin ℓ, q i t * caputoTimeDeriv (α i t) v t

theorem variableOrderMultitermCaputo_def {ℓ : ℕ} (α q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    variableOrderMultitermCaputo α q v t =
      ∑ i : Fin ℓ, q i t * caputoTimeDeriv (α i t) v t := by
  rfl

theorem variableOrderMultitermCaputo_eq_multitermCaputoDeriv {ℓ : ℕ}
    (α q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    variableOrderMultitermCaputo α q v t =
      multitermCaputoDeriv (fun i ↦ α i t) q v t := by
  rfl

/-- **Lemma 2.1 for Variable-Order Multiterm Caputo Operator**
(`main.tex:791-793`): at time $t_0 \in (0, T]$, if
$0 < \alpha_i(t_0) < 1$, $q_i(t_0) \ge 0$, $\sum_i q_i(t_0) > 0$, $\mu \ge 0$,
$\lambda \le \sum_i q_i(t_0) \mu^{\alpha_i(t_0)}$, $v(0) \le 0$, $v$ is Caputo-admissible of order
$\alpha_i(t_0)$ for each $i$, and
`variableOrderMultitermCaputo α q v t₀ - lam * v t₀ ≤ 0`, then $\hat v(t) = e^{-\mu t} v(t)$
cannot attain a positive maximum on $[0, t_0]$ at $t = t_0$. -/
theorem not_isMaxOn_expRescale_of_variableOrderMultitermCaputo_sub_mul_nonpos {ℓ : ℕ}
    {α q : Fin ℓ → ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hα0 : ∀ i : Fin ℓ, 0 < α i t₀) (hα1 : ∀ i : Fin ℓ, α i t₀ < 1)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t₀) (hq_pos : 0 < ∑ i : Fin ℓ, q i t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam ≤ ∑ i : Fin ℓ, q i t₀ * μ ^ (α i t₀))
    (hv : ∀ i : Fin ℓ, IsCaputoAdmissible (α i t₀) T v) (hv0 : v 0 ≤ 0)
    (hsub : variableOrderMultitermCaputo α q v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) :=
  not_isMaxOn_expRescale_of_multitermCaputoDeriv_sub_mul_nonpos
    hα0 hα1 ht₀ hq_nonneg hq_pos hμ hlamμ hv hv0 hsub

/-- **Strong Maximum Principle for Variable-Order Multiterm Parabolic Equations**
(`main.tex:791-793`): if $0 < \alpha_{\min} \le \alpha_i(t) < 1$,
$q_i(t) \ge 0$, $\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, and $c(x, t) \ge -\lambda$ on
$\Omega \times (0, T]$, then any strong subsolution of
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} u + \mathcal{L}(t) u + c(x, t) u \le 0$ with nonpositive
initial and Dirichlet boundary data satisfies $u \le 0$ on $\bar\Omega \times [0, T]$. -/
theorem variableOrder_multiterm_strong_maximum_principle {d ℓ : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α q : Fin ℓ → ℝ → ℝ} {α_min C_q T lam : ℝ}
    (hα_min : 0 < α_min)
    (hα_low : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α_min ≤ α i t)
    (hα1 : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α i t < 1)
    (_hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, IsCaputoAdmissible (α i t) T (u x))
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      variableOrderMultitermCaputo α q (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
        c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := max 1 ((C_q⁻¹ * lam) ^ (1 / α_min))
  have hμ_ge_one : 1 ≤ μ := le_max_left _ _
  have hμ_nonneg : 0 ≤ μ := zero_le_one.trans hμ_ge_one
  exact strong_maximum_principle_core (μ := μ) hΩ_bdd hc ha_diff ha_pos
    hu_cont hu_init hu_bdry hu_c2 hsub fun xStar hx_in tStar ht_Ioc hcap_sub ↦ by
    have hlam_le : lam ≤ ∑ i : Fin ℓ, q i tStar * μ ^ (α i tStar) := by
      have hterm : ∀ i : Fin ℓ, C_q⁻¹ * lam ≤ μ ^ (α i tStar) := fun i ↦ by
        have h1 : C_q⁻¹ * lam ≤ μ ^ α_min := by
          have hle : (C_q⁻¹ * lam) ^ (1 / α_min) ≤ μ := le_max_right _ _
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg _) hle hα_min.le
          rwa [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hα_min.ne',
            Real.rpow_one] at hpow
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hμ_ge_one (hα_low tStar ht_Ioc i))
      calc lam = C_q * (C_q⁻¹ * lam) := by
            rw [← mul_assoc, mul_inv_cancel₀ hCq_pos.ne', one_mul]
        _ ≤ (∑ i : Fin ℓ, q i tStar) * (C_q⁻¹ * lam) :=
            mul_le_mul_of_nonneg_right (hq_sum tStar ht_Ioc) hbase_nonneg
        _ = ∑ i : Fin ℓ, q i tStar * (C_q⁻¹ * lam) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin ℓ, q i tStar * μ ^ (α i tStar) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hterm i) (hq_nonneg tStar ht_Ioc i)
    exact not_isMaxOn_expRescale_of_variableOrderMultitermCaputo_sub_mul_nonpos
      ht_Ioc (fun i ↦ hα_min.trans_le (hα_low tStar ht_Ioc i)) (hα1 tStar ht_Ioc)
      (hq_nonneg tStar ht_Ioc) (hCq_pos.trans_le (hq_sum tStar ht_Ioc))
      hμ_nonneg hlam_le (hu_time xStar hx_in tStar ht_Ioc) (hu_init xStar hx_in) hcap_sub

end Papers.arxiv_2202_10220
