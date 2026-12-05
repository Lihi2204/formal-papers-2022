module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.Preliminaries
public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linear Hawkes Kernels, Iterated Convolutions, Resolvent, and Nested Integral Identity

Formalizes the causal convolution kernel infrastructure of Sections 4.1 and 5.2 of Hillairet and
Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`) under standard
Lean axioms, building on `PaperLib.Analysis.IntegralEquation.HalfLineVolterra`:

- Subcritical half-line excitation kernels (`IsHawkesKernel`, `l1Norm`).
- Iterated causal convolutions `iterConv` with exact $L^1$ norm identity
  $\|\Phi_n\|_1 = \|\Phi\|_1^n$, the Volterra resolvent `resolventKernel`
  $\Psi = \sum_{n=1}^\infty \Phi_n$, $L^1([0, \infty))$ convergence of partial sums, and
  $\|\Psi\|_1 = \|\Phi\|_1 / (1 - \|\Phi\|_1)$.
- Recursive nested causal slices `nestedSlice` and the $n$-fold nested convolution integral
  identity (`nestedSlice_eq_setIntegral_iterConv`, `lemma_magic`).

## Main declarations

- `Papers.«arxiv-2209.01972».IsHawkesKernel`, `Papers.«arxiv-2209.01972».l1Norm`,
  `Papers.«arxiv-2209.01972».isHawkesKernel_indicator_half`.
- `Papers.«arxiv-2209.01972».iterConv`, `Papers.«arxiv-2209.01972».setIntegral_Ici_iterConv`,
  `Papers.«arxiv-2209.01972».resolventKernel`,
  `Papers.«arxiv-2209.01972».ae_hasSum_iterConv_resolventKernel`,
  `Papers.«arxiv-2209.01972».tendsto_sum_iterConv_L1`,
  `Papers.«arxiv-2209.01972».setIntegral_Ici_resolventKernel`.
- `Papers.«arxiv-2209.01972».nestedSlice`,
  `Papers.«arxiv-2209.01972».nestedSlice_eq_setIntegral_iterConv`,
  `Papers.«arxiv-2209.01972».lemma_magic`,
  `Papers.«arxiv-2209.01972».lemma_magic_intervalIntegral`.

## Source correspondence

- `main.tex`:
  - `\label{assumption:Phi}`: `IsHawkesKernel`, `l1Norm`.
  - `\label{prop:Phin}`, `\label{eq:Phin}`: `iterConv`, `setIntegral_Ici_iterConv`,
    `resolventKernel`, `tendsto_sum_iterConv_L1`, `setIntegral_Ici_resolventKernel`.
  - `\label{lemma:magic}`, `\label{eq:magic}`: `nestedSlice`,
    `nestedSlice_eq_setIntegral_iterConv`, `lemma_magic`, `lemma_magic_intervalIntegral`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Hawkes Excitation Kernels -/

/-- Subcritical linear Hawkes excitation kernel on $[0, \infty)$. -/
structure IsHawkesKernel (Φ : ℝ → ℝ) : Prop where
  /-- Measurability of the excitation kernel. -/
  measurable : Measurable Φ
  /-- Nonnegativity on $[0, \infty)$. -/
  nonneg : ∀ t ≥ 0, 0 ≤ Φ t
  /-- Integrability on $[0, \infty)$. -/
  integrableOn : IntegrableOn Φ (Ici 0)
  /-- Subcriticality condition $\int_0^\infty \Phi(t)\,dt < 1$. -/
  integral_lt_one : ∫ t in Ici 0, Φ t < 1

@[simp, grind =] theorem isHawkesKernel_iff {Φ : ℝ → ℝ} : IsHawkesKernel Φ ↔
    Measurable Φ ∧ (∀ t ≥ 0, 0 ≤ Φ t) ∧ IntegrableOn Φ (Ici 0) ∧ ∫ t in Ici 0, Φ t < 1 :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.integrableOn, h.integral_lt_one⟩,
   fun ⟨hm, hn, hi, hlt⟩ ↦ ⟨hm, hn, hi, hlt⟩⟩

/-- Half-line $L^1$ integral $\|\Phi\|_1 := \int_{[0, \infty)} \Phi(t)\,dt$. -/
def l1Norm (Φ : ℝ → ℝ) : ℝ := ∫ t in Ici 0, Φ t
lemma l1Norm_def : l1Norm = fun Φ ↦ ∫ t in Ici 0, Φ t := (rfl)
@[simp, grind =] theorem l1Norm_apply (Φ : ℝ → ℝ) : l1Norm Φ = ∫ t in Ici 0, Φ t := (rfl)
theorem IsHawkesKernel.integral_nonneg {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    0 ≤ ∫ t in Ici 0, Φ t := setIntegral_nonneg measurableSet_Ici hΦ.nonneg
theorem IsHawkesKernel.l1Norm_nonneg {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) : 0 ≤ l1Norm Φ :=
  hΦ.integral_nonneg
theorem IsHawkesKernel.l1Norm_lt_one {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) : l1Norm Φ < 1 :=
  hΦ.integral_lt_one
theorem IsHawkesKernel.one_sub_integral_pos {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    0 < 1 - ∫ t in Ici 0, Φ t := sub_pos.mpr hΦ.integral_lt_one

/-- Concrete subcritical excitation kernel $\frac{1}{2} \mathbf{1}_{[0, 1]}$. -/
theorem isHawkesKernel_indicator_half :
    IsHawkesKernel ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))) := by
  refine ⟨measurable_const.indicator measurableSet_Icc, fun t _ ↦ indicator_nonneg
    (fun _ _ ↦ by norm_num) t, ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Icc, show Ici (0 : ℝ) ∩ Icc 0 1 = Icc 0 1 from
    inter_eq_right.mpr fun _ h ↦ h.1, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]; norm_num

/-! ### 2. Iterated Convolutions and Volterra Resolvent -/

/-- Iterated causal convolution $\Phi_n$ for $n \ge 1$ ($\Phi_0 = 0$, $\Phi_1 = \Phi$,
$\Phi_{n+1} = \Phi * \Phi_n$). -/
def iterConv (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, t => Φ t
  | n + 2, t => halfLineConv Φ (iterConv Φ (n + 1)) t

@[simp, grind =] theorem iterConv_zero (Φ : ℝ → ℝ) (t : ℝ) : iterConv Φ 0 t = 0 := (rfl)
theorem iterConv_one (Φ : ℝ → ℝ) : iterConv Φ 1 = Φ := (rfl)
@[simp, grind =] theorem iterConv_one_apply (Φ : ℝ → ℝ) (t : ℝ) : iterConv Φ 1 t = Φ t := (rfl)

theorem iterConv_succ_eq_halfLineConv (Φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iterConv Φ (n + 1) t = halfLineConv (iterConv Φ n) Φ t := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩; rw [iterConv, halfLineConv_comm]

/-- Integral recursion $\Phi_{n+1}(t) = \int_{(0, t]} \Phi(t - s)\,\Phi_n(s)\,ds$ ($n \ge 1$). -/
theorem iterConv_succ (Φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iterConv Φ (n + 1) t = ∫ s in Ioc 0 t, Φ (t - s) * iterConv Φ n s := by
  rw [iterConv_succ_eq_halfLineConv Φ hn t, halfLineConv_eq_setIntegral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ mul_comm _ _

theorem iterConv_succ_intervalIntegral (Φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    iterConv Φ (n + 1) t = ∫ s in (0 : ℝ)..t, Φ (t - s) * iterConv Φ n s := by
  rw [iterConv_succ Φ hn t, intervalIntegral.integral_of_le ht]

@[fun_prop] theorem measurable_iterConv {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ n : ℕ, Measurable (iterConv Φ n)
  | 0 => measurable_const
  | 1 => hΦ
  | n + 2 => measurable_halfLineConv hΦ (measurable_iterConv hΦ (n + 1))

theorem iterConv_nonneg {Φ : ℝ → ℝ} (hΦ : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∀ (n : ℕ) (t : ℝ), t ≥ 0 → 0 ≤ iterConv Φ n t
  | 0, _, _ => le_rfl
  | 1, t, ht => hΦ t ht
  | n + 2, t, _ => halfLineConv_nonneg hΦ (iterConv_nonneg hΦ (n + 1)) t

theorem integrableOn_iterConv {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) : ∀ n : ℕ, IntegrableOn (iterConv Φ n) (Ici 0)
  | 0 => integrableOn_zero
  | 1 => hΦi
  | n + 2 => integrableOn_halfLineConv_Ici hΦm (measurable_iterConv hΦm (n + 1)) hΦ₀
      (iterConv_nonneg hΦ₀ (n + 1)) hΦi (integrableOn_iterConv hΦm hΦ₀ hΦi (n + 1))

theorem IsHawkesKernel.integrableOn_iterConv {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (n : ℕ) :
    IntegrableOn (iterConv Φ n) (Ici 0) :=
  Papers.arxiv_2209_01972.integrableOn_iterConv hΦ.measurable hΦ.nonneg hΦ.integrableOn n

/-- Exact $L^1([0, \infty))$ integral $\|\Phi_n\|_1 = \|\Phi\|_1^n$ for $n \ge 1$. -/
theorem setIntegral_Ici_iterConv {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) :
    ∀ {n : ℕ}, 1 ≤ n → ∫ t in Ici 0, iterConv Φ n t = (∫ t in Ici 0, Φ t) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      rw [show iterConv Φ (n + 2) = halfLineConv Φ (iterConv Φ (n + 1)) from rfl,
        setIntegral_Ici_halfLineConv hΦm (measurable_iterConv hΦm (n + 1)) hΦ₀
          (iterConv_nonneg hΦ₀ (n + 1)) hΦi (integrableOn_iterConv hΦm hΦ₀ hΦi (n + 1)),
        setIntegral_Ici_iterConv hΦm hΦ₀ hΦi (n := n + 1) (by omega)]; ring

theorem IsHawkesKernel.setIntegral_Ici_iterConv {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) {n : ℕ}
    (hn : 1 ≤ n) : ∫ t in Ici 0, iterConv Φ n t = (∫ t in Ici 0, Φ t) ^ n :=
  Papers.arxiv_2209_01972.setIntegral_Ici_iterConv hΦ.measurable hΦ.nonneg hΦ.integrableOn hn

theorem ae_ofReal_iterConv_eq_halfLineConvPowENN {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t) (hΦi : IntegrableOn Φ (Ici 0)) :
    ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ici 0)),
      ENNReal.ofReal (iterConv Φ (n + 1) t) =
        halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) n t
  | 0 => by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; simp [ht]
  | n + 1 => by
      have ih := ae_ofReal_iterConv_eq_halfLineConvPowENN hΦm hΦ₀ hΦi n
      filter_upwards [ae_integrableOn_Icc_mul_sub (measurable_iterConv hΦm (n + 1)) hΦm
        (iterConv_nonneg hΦ₀ (n + 1)) hΦ₀ (integrableOn_iterConv hΦm hΦ₀ hΦi (n + 1)) hΦi]
        with x hx
      rw [iterConv_succ_eq_halfLineConv Φ (n := n + 1) (by omega), halfLineConv_apply,
        ofReal_integral_eq_lintegral_ofReal hx (ae_restrict_of_forall_mem measurableSet_Icc
          fun y hy ↦ mul_nonneg (iterConv_nonneg hΦ₀ (n + 1) y hy.1)
            (hΦ₀ (x - y) (sub_nonneg.mpr hy.2))), halfLineConvPowENN_succ, halfLineConvENN_apply]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc 0 x ⊆ Ici 0)
        ih, ae_restrict_mem measurableSet_Icc] with y hy_eq hy
      rw [ENNReal.ofReal_mul (iterConv_nonneg hΦ₀ (n + 1) y hy.1), hy_eq]

theorem iterConv_eq_halfLineConvPowENN_toReal {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t) (hΦi : IntegrableOn Φ (Ici 0)) (n : ℕ) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      iterConv Φ (n + 1) t = (halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) n t).toReal := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_ofReal_iterConv_eq_halfLineConvPowENN hΦm hΦ₀ hΦi n] with t ht h_eq
  rw [← ENNReal.toReal_ofReal (iterConv_nonneg hΦ₀ (n + 1) t ht), h_eq]

/-- Hawkes resolvent kernel $\Psi := \sum_{n=1}^\infty \Phi_n$ via `halfLineResolvent`. -/
def resolventKernel (Φ : ℝ → ℝ) (t : ℝ) : ℝ := halfLineResolvent Φ t
lemma resolventKernel_def : resolventKernel = halfLineResolvent := (rfl)
@[simp, grind =] theorem resolventKernel_apply (Φ : ℝ → ℝ) (t : ℝ) :
    resolventKernel Φ t = halfLineResolvent Φ t := (rfl)
theorem resolventKernel_nonneg (Φ : ℝ → ℝ) (t : ℝ) : 0 ≤ resolventKernel Φ t :=
  halfLineResolvent_nonneg Φ t
@[fun_prop] theorem measurable_resolventKernel {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (resolventKernel Φ) := measurable_halfLineResolvent hΦ
theorem integrableOn_resolventKernel {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    IntegrableOn (resolventKernel Φ) (Ici 0) :=
  integrableOn_halfLineResolvent_Ici hΦ.measurable hΦ.nonneg hΦ.integrableOn hΦ.integral_lt_one

/-- Exact $L^1([0, \infty))$ integral $\|\Psi\|_1 = \|\Phi\|_1 / (1 - \|\Phi\|_1)$. -/
theorem setIntegral_Ici_resolventKernel {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∫ t in Ici 0, resolventKernel Φ t = (∫ t in Ici 0, Φ t) / (1 - ∫ t in Ici 0, Φ t) :=
  setIntegral_Ici_halfLineResolvent hΦ.measurable hΦ.nonneg hΦ.integrableOn hΦ.integral_lt_one

private lemma lintegral_ofReal_Ici_ne_top {g : ℝ → ℝ} (hg₀ : ∀ t ≥ 0, 0 ≤ g t)
    (hgi : IntegrableOn g (Ici 0)) : ∫⁻ t in Ici 0, ENNReal.ofReal (g t) ≠ ⊤ := by
  rw [setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ (Real.eNorm_eq_ofReal (hg₀ t ht)).symm]
  exact hgi.2.ne

private lemma ae_tsum_powENN_ne_top {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) : ∀ᵐ t ∂(volume.restrict
    (Ici 0)), (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) n t) ≠ ⊤ := by
  have hΦₑ : Measurable fun y ↦ ENNReal.ofReal (Φ y) :=
    ENNReal.measurable_ofReal.comp hΦ.measurable
  refine (ae_lt_top (Measurable.tsum fun n ↦ measurable_halfLineConvPowENN hΦₑ n) ?_).mono
    fun _ h ↦ h.ne
  rw [lintegral_tsum fun n ↦ (measurable_halfLineConvPowENN hΦₑ n).aemeasurable]
  simp_rw [lintegral_Ici_halfLineConvPowENN hΦₑ]
  rw [← ofReal_integral_eq_lintegral_ofReal hΦ.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ici hΦ.nonneg), ENNReal.tsum_geometric_add_one]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [ENNReal.inv_ne_top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hΦ.integral_nonneg]
  exact (ENNReal.ofReal_pos.mpr hΦ.one_sub_integral_pos).ne'

/-- Pointwise a.e. series $\sum_{n=1}^\infty \Phi_n(t) = \Psi(t)$ on $[0, \infty)$. -/
theorem ae_hasSum_iterConv_resolventKernel {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      HasSum (fun n : ℕ ↦ iterConv Φ (n + 1) t) (resolventKernel Φ t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_tsum_powENN_ne_top hΦ, ae_all_iff.mpr
    (ae_ofReal_iterConv_eq_halfLineConvPowENN hΦ.measurable hΦ.nonneg hΦ.integrableOn)]
    with t ht hfin h_eq
  have hpt : (fun n : ℕ ↦ iterConv Φ (n + 1) t) = fun n : ℕ ↦
      (halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) n t).toReal := funext fun n ↦ by
    rw [← h_eq n, ENNReal.toReal_ofReal (iterConv_nonneg hΦ.nonneg (n + 1) t ht)]
  rw [hpt, resolventKernel_apply, halfLineResolvent_apply,
    ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top hfin (le_tsum _ n)]
  exact (ENNReal.summable_toReal hfin).hasSum

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, g n = ∑ k ∈ Finset.range N, g (k + 1)
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ,
      sum_Icc_one_eq_sum_range g N]

/-- Convergence in $L^1([0, \infty))$ of partial sums $\sum_{n=1}^N \Phi_n$ to $\Psi$. -/
theorem tendsto_sum_iterConv_L1 {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) : Tendsto (fun N : ℕ ↦
    ∫ t in Ici 0, |(∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) - resolventKernel Φ t|)
    atTop (nhds 0) := by
  let r : ℝ := ∫ t in Ici 0, Φ t
  have hint_fn (N : ℕ) : ∫ t in Ici 0, |(∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) -
      resolventKernel Φ t| = r / (1 - r) - ∑ n ∈ Finset.Icc 1 N, r ^ n := by
    have h_ae : ∀ᵐ t ∂(volume.restrict (Ici 0)), |(∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) -
        resolventKernel Φ t| = resolventKernel Φ t - ∑ n ∈ Finset.Icc 1 N, iterConv Φ n t := by
      filter_upwards [ae_restrict_mem measurableSet_Ici,
        ae_hasSum_iterConv_resolventKernel hΦ] with t ht hhas
      rw [abs_of_nonpos (sub_nonpos.mpr (by
        rw [sum_Icc_one_eq_sum_range (fun n ↦ iterConv Φ n t)]
        exact sum_le_hasSum _ (fun k _ ↦ iterConv_nonneg hΦ.nonneg (k + 1) t ht) hhas)), neg_sub]
    rw [integral_congr_ae h_ae, integral_sub (integrableOn_resolventKernel hΦ)
        (integrable_finsetSum _ fun n _ ↦ hΦ.integrableOn_iterConv n),
      setIntegral_Ici_resolventKernel hΦ,
      integral_finsetSum _ fun n _ ↦ hΦ.integrableOn_iterConv n]
    exact congrArg (r / (1 - r) - ·) (Finset.sum_congr rfl fun n hn ↦
      hΦ.setIntegral_Ici_iterConv (Finset.mem_Icc.mp hn).1)
  have h_eq (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, r ^ n = r * ∑ k ∈ Finset.range N, r ^ k := by
    rw [sum_Icc_one_eq_sum_range (fun n ↦ r ^ n), Finset.mul_sum]; simp [pow_succ']
  simp_rw [hint_fn, h_eq]
  have hr0 : 0 ≤ r := hΦ.integral_nonneg
  have hr1 : r < 1 := hΦ.integral_lt_one
  have hlim : r / (1 - r) - r * (1 - r)⁻¹ = 0 := by ring
  rw [← hlim]
  exact (tendsto_const_nhds (x := r / (1 - r))).sub
    ((tendsto_const_nhds (x := r)).mul (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat)

/-- Convergence of `eLpNorm` of the partial-sum error to `0` in $L^1([0, \infty))$. -/
theorem tendsto_eLpNorm_sum_iterConv {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) : Tendsto (fun N : ℕ ↦
    eLpNorm (fun t ↦ (∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) - resolventKernel Φ t) 1
      (volume.restrict (Ici 0))) atTop (nhds 0) := by
  have hint (N : ℕ) : IntegrableOn (fun t ↦ (∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) -
      resolventKernel Φ t) (Ici 0) := (integrable_finsetSum _ fun n _ ↦
    hΦ.integrableOn_iterConv n).sub (integrableOn_resolventKernel hΦ)
  have h_eq (N : ℕ) : eLpNorm (fun t ↦ (∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) -
      resolventKernel Φ t) 1 (volume.restrict (Ici 0)) = ENNReal.ofReal (∫ t in Ici 0,
        |(∑ n ∈ Finset.Icc 1 N, iterConv Φ n t) - resolventKernel Φ t|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hint N).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hint N)]; simp only [Real.norm_eq_abs]
  simp_rw [h_eq]; simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_sum_iterConv_L1 hΦ)

/-! ### 3. Nested Iterated Integral Identity (Lemma `\label{lemma:magic}`) -/

/-- Recursive nested integral slice for $k \ge 1$. -/
def nestedSlice (Φ f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, v => f v
  | n + 2, s, v => ∫ w in Ioc s v, Φ (v - w) * nestedSlice Φ f (n + 1) s w

@[simp, grind =] theorem nestedSlice_zero (Φ f : ℝ → ℝ) (s v : ℝ) :
    nestedSlice Φ f 0 s v = 0 := (rfl)
@[simp, grind =] theorem nestedSlice_one (Φ f : ℝ → ℝ) (s v : ℝ) :
    nestedSlice Φ f 1 s v = f v := (rfl)
theorem nestedSlice_succ (Φ f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (s v : ℝ) :
    nestedSlice Φ f (k + 1) s v = ∫ w in Ioc s v, Φ (v - w) * nestedSlice Φ f k s w := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl

@[fun_prop] theorem measurable_nestedSlice {Φ f : ℝ → ℝ} (hΦ : Measurable Φ) (hf : Measurable f) :
    ∀ (n : ℕ) (s : ℝ), Measurable (nestedSlice Φ f n s)
  | 0, _ => measurable_const
  | 1, _ => hf
  | n + 2, s => by
      let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | s < p.2 ∧ p.2 ≤ p.1}.indicator fun p ↦
        Φ (p.1 - p.2) * nestedSlice Φ f (n + 1) s p.2
      have hK : Measurable K := ((hΦ.comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_nestedSlice hΦ hf (n + 1) s).comp measurable_snd)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
      rw [show nestedSlice Φ f (n + 2) s = fun v ↦ ∫ w, K (v, w) from funext fun v ↦ by
        rw [nestedSlice, ← integral_indicator measurableSet_Ioc]; refine integral_congr_ae
          (Filter.Eventually.of_forall fun w ↦ ?_); by_cases hw : s < w ∧ w ≤ v <;> simp [K, hw]]
      exact hK.stronglyMeasurable.integral_prod_right'.measurable

theorem nestedSlice_nonneg {Φ f : ℝ → ℝ} (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t) (hf₀ : ∀ t ≥ 0, 0 ≤ f t)
    {s : ℝ} (hs : 0 ≤ s) : ∀ (n : ℕ) (v : ℝ), v ≥ s → 0 ≤ nestedSlice Φ f n s v
  | 0, _, _ => le_rfl
  | 1, v, hv => hf₀ v (hs.trans hv)
  | n + 2, v, _ => setIntegral_nonneg measurableSet_Ioc fun w hw ↦ mul_nonneg
      (hΦ₀ (v - w) (sub_nonneg.mpr hw.2)) (nestedSlice_nonneg hΦ₀ hf₀ hs (n + 1) w hw.1.le)

private def nestedSliceENN (Φ F : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0, _, _ => 0
  | 1, _, v => F v
  | n + 2, s, v => ∫⁻ w in Ioc s v, Φ (v - w) * nestedSliceENN Φ F (n + 1) s w

private lemma measurable_nestedSliceENN {Φ F : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (hF : Measurable F) :
    ∀ (n : ℕ) (s : ℝ), Measurable (nestedSliceENN Φ F n s)
  | 0, _ => measurable_const
  | 1, _ => hF
  | n + 2, s => by
      let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | s < p.2 ∧ p.2 ≤ p.1}.indicator fun p ↦
        Φ (p.1 - p.2) * nestedSliceENN Φ F (n + 1) s p.2
      have hK : Measurable K := ((hΦ.comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_nestedSliceENN hΦ hF (n + 1) s).comp measurable_snd)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
      rw [show nestedSliceENN Φ F (n + 2) s = fun v ↦ ∫⁻ w, K (v, w) from funext fun v ↦ by
        rw [nestedSliceENN, ← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr
          fun w ↦ ?_; by_cases hw : s < w ∧ w ≤ v <;> simp [K, hw]]
      exact hK.lintegral_prod_right'

private lemma lintegral_Ici_nestedSliceENN_lt_top {Φ F : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    (hF : Measurable F) (hΦi : ∫⁻ t in Ici 0, Φ t ≠ ⊤) (hFi : ∫⁻ t in Ici 0, F t ≠ ⊤)
    {s : ℝ} (hs : 0 ≤ s) : ∀ n : ℕ, 1 ≤ n → ∫⁻ v in Ici s, nestedSliceENN Φ F n s v ≠ ⊤
  | 0, hn => absurd hn (by omega)
  | 1, _ => ne_top_of_le_ne_top hFi (lintegral_mono_set (Ici_subset_Ici.mpr hs))
  | n + 2, _ => by
      let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | s < p.2 ∧ p.2 ≤ p.1}.indicator fun p ↦
        Φ (p.1 - p.2) * nestedSliceENN Φ F (n + 1) s p.2
      have hK : Measurable K := ((hΦ.comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_nestedSliceENN hΦ hF (n + 1) s).comp measurable_snd)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (lintegral_Ici_nestedSliceENN_lt_top hΦ hF
        hΦi hFi hs (n + 1) (by omega)) hΦi) ((lintegral_mono_set (subset_univ (Ici s))).trans ?_)
      rw [Measure.restrict_univ,
        ← lintegral_mul_const _ (measurable_nestedSliceENN hΦ hF (n + 1) s),
        ← lintegral_indicator measurableSet_Ici, show ∫⁻ v, nestedSliceENN Φ F (n + 2) s v =
          ∫⁻ v, ∫⁻ w, K (v, w) from lintegral_congr fun v ↦ by
            rw [nestedSliceENN, ← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr
              fun w ↦ ?_; by_cases hw : s < w ∧ w ≤ v <;> simp [K, hw],
        lintegral_lintegral_swap (f := fun v w ↦ K (v, w)) hK.aemeasurable]
      refine lintegral_mono fun w ↦ ?_; by_cases hw : s < w
      · rw [indicator_of_mem (show w ∈ Ici s from hw.le),
          ← lintegral_add_left_eq_self (fun v ↦ K (v, w)) w, show ∫⁻ y, K (w + y, w) =
            ∫⁻ y, (Ici 0).indicator Φ y * nestedSliceENN Φ F (n + 1) s w from
            lintegral_congr fun y ↦ by by_cases hy : 0 ≤ y <;> simp [K, hw, hy],
          lintegral_mul_const _ (hΦ.indicator measurableSet_Ici),
          lintegral_indicator measurableSet_Ici, mul_comm]
      · simp [K, hw]

private lemma nestedSliceENN_eq {Φ F : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (hF : Measurable F)
    (s v : ℝ) : ∀ m : ℕ, nestedSliceENN Φ F (m + 2) s v =
      ∫⁻ r in Ioc s v, halfLineConvPowENN Φ m (v - r) * F r
  | 0 => by
      rw [nestedSliceENN]; refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      simp [nestedSliceENN, halfLineConvPowENN_zero, sub_nonneg.mpr hr.2, mul_comm]
  | m + 1 => by
      let P := halfLineConvPowENN Φ m; have hP := measurable_halfLineConvPowENN hΦ m
      let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | (s < p.2 ∧ p.2 ≤ p.1) ∧ p.1 ≤ v}
      let K : ℝ × ℝ → ℝ≥0∞ := T.indicator fun p ↦ Φ (v - p.1) * P (p.1 - p.2) * F p.2
      have hK : Measurable K := (((hΦ.comp (measurable_const.sub measurable_fst)).mul
        (hP.comp (measurable_fst.sub measurable_snd))).mul (hF.comp measurable_snd)).indicator
        (((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)).inter
          (measurableSet_le measurable_fst measurable_const))
      have h_lhs : ∫⁻ w in Ioc s v, Φ (v - w) * nestedSliceENN Φ F (m + 2) s w =
          ∫⁻ w, ∫⁻ r, K (w, r) := by
        rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun w ↦ ?_
        by_cases hw : s < w ∧ w ≤ v
        · rw [indicator_of_mem hw, nestedSliceENN_eq hΦ hF s w m,
            ← lintegral_const_mul (Φ (v - w)) (f := fun r ↦ P (w - r) * F r)
              ((hP.comp (measurable_const.sub measurable_id)).mul hF),
            ← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun r ↦ ?_
          by_cases hr : s < r ∧ r ≤ w <;> simp [K, T, mem_Ioc, hw.2, hr, mul_assoc]
        · rw [indicator_of_notMem hw]; exact ((lintegral_congr fun r ↦ indicator_of_notMem
            (show (w, r) ∉ T from fun h ↦ hw ⟨h.1.1.trans_le h.1.2, h.2⟩) _).trans
            lintegral_zero).symm
      rw [nestedSliceENN, h_lhs,
        lintegral_lintegral_swap (f := fun w r ↦ K (w, r)) hK.aemeasurable,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r ↦ ?_; by_cases hr : r ∈ Ioc s v
      · rw [indicator_of_mem hr, ← lintegral_add_left_eq_self (fun w ↦ K (w, r)) r,
          halfLineConvPowENN_succ, halfLineConvENN_apply, ← lintegral_mul_const _
            (f := fun y ↦ P y * Φ (v - r - y)) (hP.mul (hΦ.comp (measurable_const.sub
            measurable_id))), ← lintegral_indicator measurableSet_Icc]
        have hTr (y : ℝ) : (r + y, r) ∈ T ↔ y ∈ Icc 0 (v - r) :=
          ⟨fun h ↦ ⟨by linarith [h.1.2], by linarith [h.2]⟩,
           fun h ↦ ⟨⟨hr.1, le_add_of_nonneg_right h.1⟩, by linarith [h.2]⟩⟩
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Icc 0 (v - r) <;>
          simp [K, P, hTr y, hy, sub_add_eq_sub_sub, mul_comm (Φ (v - r - y))]
      · rw [indicator_of_notMem hr]; exact (lintegral_congr fun w ↦ indicator_of_notMem
          (show (w, r) ∉ T from fun h ↦ hr ⟨h.1.1, h.1.2.trans h.2⟩) _).trans lintegral_zero

private lemma nestedSlice_nonneg_aux {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hf₀ : ∀ t ≥ 0, 0 ≤ f t)
    (hfi : IntegrableOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    ∀ n : ℕ, 1 ≤ n → IntegrableOn (nestedSlice Φ f n s) (Ici s) ∧
      ∀ᵐ v ∂(volume.restrict (Ici s)), ENNReal.ofReal (nestedSlice Φ f n s v) =
        nestedSliceENN (fun x ↦ ENNReal.ofReal (Φ x)) (fun x ↦ ENNReal.ofReal (f x)) n s v
  | 0, hn => absurd hn (by omega)
  | 1, _ => ⟨hfi.mono_set (Ici_subset_Ici.mpr hs), Filter.Eventually.of_forall fun _ ↦ rfl⟩
  | n + 2, _ => by
      have ih := nestedSlice_nonneg_aux hΦm hΦ₀ hΦi hfm hf₀ hfi hs (n + 1) (by omega)
      have hΦₑ : Measurable fun x ↦ ENNReal.ofReal (Φ x) := ENNReal.measurable_ofReal.comp hΦm
      have hF : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hfm
      have h_top := lintegral_Ici_nestedSliceENN_lt_top hΦₑ hF
        (lintegral_ofReal_Ici_ne_top hΦ₀ hΦi) (lintegral_ofReal_Ici_ne_top hf₀ hfi) hs
        (n + 2) (by omega)
      have h_ae : ∀ᵐ v ∂(volume.restrict (Ici s)), ENNReal.ofReal (nestedSlice Φ f (n + 2) s v) =
          nestedSliceENN (fun x ↦ ENNReal.ofReal (Φ x))
            (fun x ↦ ENNReal.ofReal (f x)) (n + 2) s v := by
        filter_upwards [ae_lt_top (measurable_nestedSliceENN hΦₑ hF (n + 2) s) h_top] with v hv
        have hnn : ∀ w ∈ Ioc s v, 0 ≤ Φ (v - w) * nestedSlice Φ f (n + 1) s w := fun w hw ↦
          mul_nonneg (hΦ₀ (v - w) (sub_nonneg.mpr hw.2))
            (nestedSlice_nonneg hΦ₀ hf₀ hs (n + 1) w hw.1.le)
        have h_sl : ∫⁻ w in Ioc s v, ENNReal.ofReal (Φ (v - w) * nestedSlice Φ f (n + 1) s w) =
            nestedSliceENN (fun x ↦ ENNReal.ofReal (Φ x))
              (fun x ↦ ENNReal.ofReal (f x)) (n + 2) s v := by
          rw [nestedSliceENN]; refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc s v ⊆ Ici s from
            fun _ h ↦ h.1.le) ih.2, ae_restrict_mem measurableSet_Ioc] with w hw_eq hw
          rw [ENNReal.ofReal_mul (hΦ₀ (v - w) (sub_nonneg.mpr hw.2)), hw_eq]
        have hint : IntegrableOn (fun w ↦ Φ (v - w) * nestedSlice Φ f (n + 1) s w) (Ioc s v) :=
          ⟨((hΦm.comp (measurable_const.sub measurable_id)).mul
              (measurable_nestedSlice hΦm hfm (n + 1) s)).aestronglyMeasurable, by
            rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦
              Real.eNorm_eq_ofReal (hnn w hw), h_sl]; exact hv⟩
        rw [nestedSlice, ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc hnn), h_sl]
      refine ⟨⟨(measurable_nestedSlice hΦm hfm (n + 2) s).aestronglyMeasurable, ?_⟩, h_ae⟩
      rw [HasFiniteIntegral, lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ici, h_ae] with v hv heq
        rw [Real.eNorm_eq_ofReal (nestedSlice_nonneg hΦ₀ hf₀ hs (n + 2) v hv), heq])]
      exact h_top.lt_top

private lemma integrableOn_Ioc_sub_of_Icc {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    {s v : ℝ} (hs : 0 ≤ s) (hIcc : IntegrableOn (fun y ↦ a y * b (v - y)) (Icc 0 v)) :
    IntegrableOn (fun r ↦ a (v - r) * b r) (Ioc s v) := by
  refine ⟨((ha.comp (measurable_const.sub measurable_id)).mul hb).aestronglyMeasurable,
    lt_of_le_of_lt ?_ hIcc.2⟩
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self _ v]
  refine lintegral_mono fun y ↦ ?_; by_cases hy : v - y ∈ Ioc s v
  · simp [hy, show y ∈ Icc 0 v from ⟨by linarith [hy.2], by linarith [hs, hy.1]⟩]
  · simp [hy]

/-- Nonnegative Tonelli version of the nested integral identity. -/
theorem nestedSlice_nonneg_eq {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hf₀ : ∀ t ≥ 0, 0 ≤ f t)
    (hfi : IntegrableOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ v ∂(volume.restrict (Ici s)),
      nestedSlice Φ f n s v = ∫ r in Ioc s v, iterConv Φ (n - 1) (v - r) * f r := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hΦₑ : Measurable fun x ↦ ENNReal.ofReal (Φ x) := ENNReal.measurable_ofReal.comp hΦm
  have hF : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hfm
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    (nestedSlice_nonneg_aux hΦm hΦ₀ hΦi hfm hf₀ hfi hs (m + 2) (by omega)).2,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) (ae_integrableOn_Icc_mul_sub
      (measurable_iterConv hΦm (m + 1)) hfm (iterConv_nonneg hΦ₀ (m + 1)) hf₀
      (integrableOn_iterConv hΦm hΦ₀ hΦi (m + 1)) hfi)] with v hv h_eq hIcc
  have hnn : ∀ r ∈ Ioc s v, 0 ≤ iterConv Φ (m + 1) (v - r) * f r := fun r hr ↦ mul_nonneg
    (iterConv_nonneg hΦ₀ (m + 1) (v - r) (sub_nonneg.mpr hr.2)) (hf₀ r (hs.trans hr.1.le))
  have h_lint : ∫⁻ r in Ioc s v, ENNReal.ofReal (iterConv Φ (m + 1) (v - r) * f r) =
      nestedSliceENN (fun x ↦ ENNReal.ofReal (Φ x))
        (fun x ↦ ENNReal.ofReal (f x)) (m + 2) s v := by
    rw [nestedSliceENN_eq hΦₑ hF s v m, setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        ENNReal.ofReal_mul (iterConv_nonneg hΦ₀ (m + 1) (v - r) (sub_nonneg.mpr hr.2)),
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_sub_left_eq_self _ v]
    conv_rhs => rw [← lintegral_sub_left_eq_self _ v]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp
      (ae_ofReal_iterConv_eq_halfLineConvPowENN hΦm hΦ₀ hΦi m)] with y hy
    by_cases hy_mem : v - y ∈ Ioc s v
    · simp only [indicator_of_mem hy_mem, sub_sub_cancel]
      exact congrArg (· * ENNReal.ofReal (f (v - y))) (hy (mem_Ici.mpr (by linarith [hy_mem.2])))
    · simp [indicator_of_notMem hy_mem]
  apply (ENNReal.ofReal_eq_ofReal_iff (nestedSlice_nonneg hΦ₀ hf₀ hs (m + 2) v hv)
    (setIntegral_nonneg measurableSet_Ioc hnn)).mp
  rw [h_eq, ← h_lint, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioc_sub_of_Icc (measurable_iterConv hΦm (m + 1)) hfm hs hIcc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]

private lemma ae_integrableOn_Ioc_nestedSlice_pos {Φ g : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t) (hΦi : IntegrableOn Φ (Ici 0)) (hgm : Measurable g)
    (hg₀ : ∀ t ≥ 0, 0 ≤ g t) (hgi : IntegrableOn g (Ici 0)) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (hn : 1 ≤ n) : ∀ᵐ v ∂(volume.restrict (Ici s)),
      IntegrableOn (fun w ↦ Φ (v - w) * nestedSlice Φ g n s w) (Ioc s v) := by
  let G := (Ici s).indicator (nestedSlice Φ g n s)
  have hGm : Measurable G := (measurable_nestedSlice hΦm hgm n s).indicator measurableSet_Ici
  have hGi : IntegrableOn G (Ici 0) := ((integrable_indicator_iff measurableSet_Ici).mpr
    (nestedSlice_nonneg_aux hΦm hΦ₀ hΦi hgm hg₀ hgi hs n hn).1).integrableOn
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs)
    (ae_integrableOn_Icc_mul_sub hΦm hGm hΦ₀ (fun t _ ↦ indicator_nonneg
      (fun w hw ↦ nestedSlice_nonneg hΦ₀ hg₀ hs n w hw) t) hΦi hGi)] with v hv
  exact (integrableOn_Ioc_sub_of_Icc hΦm hGm hs hv).congr_fun
    (fun w hw ↦ by simp only [G, indicator_of_mem (show w ∈ Ici s from hw.1.le)])
    measurableSet_Ioc

private lemma nestedSlice_sub_aux {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hfi : IntegrableOn f (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) : ∀ n : ℕ, 1 ≤ n → IntegrableOn (nestedSlice Φ f n s) (Ici s) ∧
      ∀ᵐ v ∂(volume.restrict (Ici s)), nestedSlice Φ f n s v =
        nestedSlice Φ (fun x ↦ max (f x) 0) n s v - nestedSlice Φ (fun x ↦ max (-f x) 0) n s v
  | 0, hn => absurd hn (by omega)
  | 1, _ => ⟨hfi.mono_set (Ici_subset_Ici.mpr hs), Filter.Eventually.of_forall fun v ↦ by
      simp [nestedSlice_one, max_def]; split_ifs <;> linarith⟩
  | n + 2, _ => by
      have ih := nestedSlice_sub_aux hΦm hΦ₀ hΦi hfm hfi hs (n + 1) (by omega)
      let fP : ℝ → ℝ := fun x ↦ max (f x) 0; let fN : ℝ → ℝ := fun x ↦ max (-f x) 0
      have hfPm : Measurable fP := hfm.max measurable_const
      have hfNm : Measurable fN := hfm.neg.max measurable_const
      have h_ae : ∀ᵐ v ∂(volume.restrict (Ici s)), nestedSlice Φ f (n + 2) s v =
          nestedSlice Φ fP (n + 2) s v - nestedSlice Φ fN (n + 2) s v := by
        filter_upwards [ae_integrableOn_Ioc_nestedSlice_pos hΦm hΦ₀ hΦi hfPm
            (fun _ _ ↦ le_max_right _ _) hfi.pos_part hs (n + 1) (by omega),
          ae_integrableOn_Ioc_nestedSlice_pos hΦm hΦ₀ hΦi hfNm
            (fun _ _ ↦ le_max_right _ _) hfi.neg.pos_part hs (n + 1) (by omega)] with v hvP hvN
        rw [nestedSlice, integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (show Ioc s v ⊆ Ici s from fun _ h ↦ h.1.le) ih.2] with w hw
          rw [hw, mul_sub]), integral_sub hvP hvN]; rfl
      exact ⟨((nestedSlice_nonneg_aux hΦm hΦ₀ hΦi hfPm (fun _ _ ↦ le_max_right _ _) hfi.pos_part
          hs (n + 2) (by omega)).1.sub (nestedSlice_nonneg_aux hΦm hΦ₀ hΦi hfNm
          (fun _ _ ↦ le_max_right _ _) hfi.neg.pos_part hs (n + 2) (by omega)).1).congr
        (h_ae.mono fun _ hv ↦ hv.symm), h_ae⟩

/-- Integrability of `nestedSlice Φ f n s` on $[s, \infty)$ for $s \ge 0$ and $n \ge 1$. -/
theorem integrableOn_nestedSlice {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hfi : IntegrableOn f (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) : IntegrableOn (nestedSlice Φ f n s) (Ici s) :=
  (nestedSlice_sub_aux hΦm hΦ₀ hΦi hfm hfi hs n hn).1

/-- Almost-everywhere identification of the $n$-fold nested slice with the single causal
convolution integral against $\Phi_{n-1}$ for $n \ge 2$ and general $f \in L^1([0, \infty))$. -/
theorem nestedSlice_eq_setIntegral_iterConv {Φ f : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t) (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f)
    (hfi : IntegrableOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ v ∂(volume.restrict (Ici s)),
      nestedSlice Φ f n s v = ∫ r in Ioc s v, iterConv Φ (n - 1) (v - r) * f r := by
  have hm := measurable_iterConv hΦm (n - 1); have hnn := iterConv_nonneg hΦ₀ (n - 1)
  have hi := integrableOn_iterConv hΦm hΦ₀ hΦi (n - 1)
  let fP : ℝ → ℝ := fun x ↦ max (f x) 0; let fN : ℝ → ℝ := fun x ↦ max (-f x) 0
  have hfPm : Measurable fP := hfm.max measurable_const
  have hfNm : Measurable fN := hfm.neg.max measurable_const
  filter_upwards [(nestedSlice_sub_aux hΦm hΦ₀ hΦi hfm hfi hs n (by omega)).2,
    nestedSlice_nonneg_eq hΦm hΦ₀ hΦi hfPm (fun _ _ ↦ le_max_right _ _) hfi.pos_part hs hn,
    nestedSlice_nonneg_eq hΦm hΦ₀ hΦi hfNm (fun _ _ ↦ le_max_right _ _) hfi.neg.pos_part hs hn,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) (ae_integrableOn_Icc_mul_sub hm
      hfPm hnn (fun _ _ ↦ le_max_right _ _) hi hfi.pos_part),
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) (ae_integrableOn_Icc_mul_sub hm
      hfNm hnn (fun _ _ ↦ le_max_right _ _) hi hfi.neg.pos_part)] with v hs_eq hp_eq hn_eq hip hin
  have h_split : (fun r ↦ iterConv Φ (n - 1) (v - r) * f r) = fun r ↦
      iterConv Φ (n - 1) (v - r) * fP r - iterConv Φ (n - 1) (v - r) * fN r := by
    ext r; rw [← mul_sub]; congr 1; simp [fP, fN, max_def]; split_ifs <;> linarith
  rw [hs_eq, hp_eq, hn_eq, h_split, integral_sub (integrableOn_Ioc_sub_of_Icc hm hfPm hs hip)
    (integrableOn_Ioc_sub_of_Icc hm hfNm hs hin)]

/-- **Nested iterated causal integral identity**: for $n \ge 3$ and $s \ge 0$, integrating the
causal convolution $\int_s^u \Phi_{n-1}(u - r) f(r)\,dr$ over $u \in (s, t]$ equals the $n$-fold
iterated causal integral $\int_s^t \mathrm{nestedSlice}\,\Phi\,f\,n\,s\,u\,du$. -/
theorem lemma_magic {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hfi : IntegrableOn f (Ici 0))
    {n : ℕ} (hn : 3 ≤ n) {s t : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioc s t, ∫ r in Ioc s u, iterConv Φ (n - 1) (u - r) * f r =
      ∫ u in Ioc s t, nestedSlice Φ f n s u :=
  (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (show Ioc s t ⊆ Ici s from
    fun _ h ↦ h.1.le)
    (nestedSlice_eq_setIntegral_iterConv hΦm hΦ₀ hΦi hfm hfi hs (by omega)))).symm

/-- Interval-integral form of `lemma_magic` for $0 \le s \le t$ and $n \ge 3$. -/
theorem lemma_magic_intervalIntegral {Φ f : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ₀ : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦi : IntegrableOn Φ (Ici 0)) (hfm : Measurable f) (hfi : IntegrableOn f (Ici 0))
    {n : ℕ} (hn : 3 ≤ n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ u in s..t, ∫ r in s..u, iterConv Φ (n - 1) (u - r) * f r =
      ∫ u in s..t, nestedSlice Φ f n s u := by
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ intervalIntegral.integral_of_le hu.1.le]
  exact lemma_magic hΦm hΦ₀ hΦi hfm hfi hn hs

end Papers.arxiv_2209_01972
