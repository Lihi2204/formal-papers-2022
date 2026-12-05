module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.Preliminaries

import PaperLib.Algebra.ContinuedFractions.LuczakDimension
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Papers.arxiv_2208_09091.CriticalExponents.Limits
import Papers.arxiv_2208_09091.SupportingCantor.UpperBound

/-!
# Empty-Set Regimes and Super-Exponential Hausdorff Dimension Analysis

Empty-set compatibility criteria, boundary counterexamples, and complete super-exponential
Hausdorff dimension formulas ($B = \infty$ and $B_1 = B_2 = \infty$) for `arXiv:2208.09091v1`
(Sections 1, 4.3, 5 Cases 3–6, 6.1 $E_1$, and 6.2 $P_1, P_2$):

1. **Empty-set regimes and $(B_1, B_2) = (1, 1)$ boundary counterexample**: compatibility criterion
   `consecVsSingleSet_eq_empty_of_eventually_mul_le`, exponential empty regime
   `expConsecVsSingleSet_eq_empty` ($B_1^{1 / 2} \ge B_2$), `boundaryExpSetOne_eq_empty`
   ($E_1 = \emptyset$), `consecVsSingleSet_eq_empty_of_expLogRate` (Case 3, finite $B_1 > B_2^2$
   and $B_1 = \infty$), `consecVsSingleSet_eq_empty_of_superExpLogRate` (Case 5, finite
   $b_1 > b_2 \ge 1$ and $b_1 = \infty$), `boundarySuperExpSetTwo_eq_empty` ($P_2 = \emptyset$),
   and polynomial counterexample `erratum_consecVsSingleSet_empty_at_one_one` at $(1, 1)$.
2. **Super-exponential upper bounds and $\mathcal{E}_1, \mathcal{E}_2$ dimensions ($B = \infty$)**:
   $\dim_H \mathcal{E}_2(\Phi) \le 1 / (1 + b)$ via `tendsto_prodCritExp_atTop` ($b = 1$) and
   `dimH_superExpSingleSet` ($b > 1$ and $b = \infty$), proving the $B = \infty$ branches of
   Wang–Wu (`\label{WaWu}`) and Huang–Wu–Xu (`\label{HWXthm}`).
3. **Unified band lower-bound engine and $\mathcal{F}(\Phi), \mathcal{F}(\Phi_1, \Phi_2), P_1$**:
   `cfBandSet` + suffix-minimum $\beta$-regularization proving Bakhtawar–Bos–Hussain
   (`\label{BBHthm}`, $B = \infty$ without monotonicity), Section 5 Cases 4 and 6 (with empty and
   nonempty doubly super-exponential witnesses), and Proposition 1.6 (`\label{Prop2}`, $P_1, P_2$).

## Main declarations

- Empty-set regimes & counterexample: `consecVsSingleSet_mono_eventually`,
  `consecVsSingleSet_eq_empty_of_eventually_mul_le`, `expConsecVsSingleSet_eq_empty`,
  `expConsecVsSingleSet_eq_empty_of_le_rpow_half`, `boundaryExpSetOne_eq_expConsecVsSingleSet`,
  `boundaryExpSetOne_eq_empty`, `tendsto_expLogRate_boundaryExpSetOne`,
  `consecVsSingleSet_eq_empty_of_expLogRate`, `consecVsSingleSet_eq_empty_of_lt_rpow_half`,
  `consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top`,
  `consecVsSingleSet_eq_empty_of_superExpLogRate`,
  `consecVsSingleSet_eq_empty_of_superExpLogRate_lt`,
  `consecVsSingleSet_eq_empty_of_liminf_superExpLogRate_eq_top`,
  `boundarySuperExpSetTwo_eq_empty`, `erratum_consecVsSingleSet_empty_at_one_one`.
- Super-exponential upper bounds & $\mathcal{E}_1, \mathcal{E}_2$:
  `dimH_consecProductSet_le_half_of_liminf_expLogRate_eq_top`,
  `dimH_consecProductSet_le_of_le_liminf_superExpLogRate`,
  `dimH_singleQuotientSet_le_of_le_liminf_superExpLogRate`,
  `dimH_sameRateConsecVsSingleSet_le_of_le_liminf_superExpLogRate`,
  `dimH_consecVsSingleSet_le_of_le_liminf_superExpLogRate`,
  `dimH_singleQuotientSet_of_liminf_expLogRate_eq_top`,
  `dimH_singleQuotientSet_eq_zero_of_liminf_superExpLogRate_eq_top`,
  `dimH_consecProductSet_of_liminf_expLogRate_eq_top`,
  `dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top`.
- Super-exponential $\mathcal{F}(\Phi)$, $\mathcal{F}(\Phi_1, \Phi_2)$, and $P_1, P_2$:
  `dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq_top`,
  `dimH_sameRateConsecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top`,
  `dimH_consecVsSingleSet_of_lt_liminf_superExpLogRate`,
  `dimH_consecVsSingleSet_of_superExpLogRate_lt`,
  `dimH_consecVsSingleSet_of_liminf_superExpLogRate_eq_top_right`,
  `dimH_consecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top`,
  `consecVsSingleSet_doubleExp_empty`, `consecVsSingleSet_doubleExp_nonempty_and_dimH_zero`,
  `dimH_boundarySuperExpSetOne`, `liminf_expLogRate_exp_pow_eq_top`,
  `tendsto_superExpLogRate_exp_pow`, `liminf_expLogRate_boundarySuperExpTwo_eq_top`,
  `tendsto_superExpLogRate_boundarySuperExpTwo`.

## Source correspondence

- `arXiv:2208.09091v1`, `\label{WaWu}` (ii), `\label{HWXthm}` (ii), `\label{BBHthm}` ($B = \infty$):
  `dimH_singleQuotientSet_of_liminf_expLogRate_eq_top` ..
  `dimH_sameRateConsecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top`.
- `\label{specific}` (branch 3, Section 4.3, lines 1535–1542): `expConsecVsSingleSet_eq_empty`,
  `expConsecVsSingleSet_eq_empty_of_le_rpow_half`.
- `\label{general}` and `\label{FPhi1Phi2}` (Section 5, Cases 3–6, lines 1656–1783):
  `consecVsSingleSet_eq_empty_of_expLogRate` ..
  `consecVsSingleSet_doubleExp_nonempty_and_dimH_zero`.
- `\label{Prop1}` (part 1, Section 6.1) and `\label{Prop2}` (Section 6.2, lines 1799–1867):
  `boundaryExpSetOne_eq_empty`, `dimH_boundarySuperExpSetOne`, `boundarySuperExpSetTwo_eq_empty`.

## Formalization Notes

1. In `arXiv:2208.09091v1`, Section 1.1 (`\label{general}`, line 574) and Section 5 (Case 1,
   line 1561), the first regime states $\dim_H \mathcal{F}(\Phi_1, \Phi_2) = s_0$ whenever
   $B_1^{s_0} \le B_2$ and $B_1$ is finite, without excluding $(B_1, B_2) = (1, 1)$. For
   $\Phi_1(n) = n^4$ and $\Phi_2(n) = n$, $\Phi_i(n) \ge 1$ for $n \ge 1$ and $\Phi_i(n) \to \infty$
   with $B_1 = B_2 = 1$ and $1^{s_0} = 1 \le 1$, whereas $s_0(1) = 1$ and
   $\mathcal{F}(\Phi_1, \Phi_2) = \emptyset$ has dimension $0$
   (`erratum_consecVsSingleSet_empty_at_one_one`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Empty-Set Regimes and the `(B₁, B₂) = (1, 1)` Boundary Counterexample -/

section EmptyRegimes

/-- Eventual monotonicity of `consecVsSingleSet`: decreasing `Φ₁` and increasing `Φ₂` enlarges
`consecVsSingleSet Φ₁ Φ₂`. -/
theorem consecVsSingleSet_mono_eventually {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℕ → ℝ}
    (h₁ : ∀ᶠ n in atTop, Ψ₁ n ≤ Φ₁ n) (h₂ : ∀ᶠ n in atTop, Φ₂ n ≤ Ψ₂ n) :
    consecVsSingleSet Φ₁ Φ₂ ⊆ consecVsSingleSet Ψ₁ Ψ₂ := by
  intro x hx; rw [mem_consecVsSingleSet_iff] at hx ⊢
  exact ⟨hx.1, (hx.2.1.and_eventually h₁).mono fun _ ⟨hp, hle⟩ ↦ hle.trans hp,
    (hx.2.2.and h₂).mono fun _ ⟨hlt, hle⟩ ↦ hlt.trans_le hle⟩

/-- General incompatibility criterion for `consecVsSingleSet`: if `Φ₂ n * Φ₂ (n - 1) ≤ Φ₁ n` for
all sufficiently large `n`, then `consecVsSingleSet Φ₁ Φ₂ = ∅`. -/
theorem consecVsSingleSet_eq_empty_of_eventually_mul_le {Φ₁ Φ₂ : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Φ₂ n * Φ₂ (n - 1) ≤ Φ₁ n) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_consecVsSingleSet_iff] at hx
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hx.2.2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h
  have hev_lt : ∀ᶠ n in atTop, (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) < Φ₁ n := by
    rw [eventually_atTop]; refine ⟨max (N₁ + 1) N₂, fun n hn ↦ ?_⟩
    have hprev : (cfDigit x n : ℝ) < Φ₂ (n - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN₁ (n - 1) (by omega)
    have hmul : (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) < Φ₂ n * Φ₂ (n - 1) := by
      rw [mul_comm (Φ₂ n)]
      exact mul_lt_mul'' hprev (hN₁ n (by omega)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact hmul.trans_le (hN₂ n (by omega))
  obtain ⟨n, hge, hlt⟩ := (hx.2.1.and_eventually hev_lt).exists; linarith

/-- Exponential empty-set regime (`B₂ ^ 2 ≤ B₁`): if `1 ≤ B₂` and `B₂ ^ 2 ≤ B₁`, then
`expConsecVsSingleSet B₁ B₂ = ∅`. -/
theorem expConsecVsSingleSet_eq_empty {B₁ B₂ : ℝ} (hB₂ : 1 ≤ B₂) (hB : B₂ ^ 2 ≤ B₁) :
    expConsecVsSingleSet B₁ B₂ = ∅ := by
  rw [expConsecVsSingleSet_def]
  refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  calc B₂ ^ n * B₂ ^ (n - 1)
      ≤ B₂ ^ n * B₂ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB₂ (Nat.sub_le n 1))
          (pow_nonneg (zero_le_one.trans hB₂) n)
    _ = (B₂ ^ 2) ^ n := by rw [← mul_pow, sq]
    _ ≤ B₁ ^ n := pow_le_pow_left₀ (sq_nonneg B₂) hB n

/-- Exponential empty-set regime (`B₂ ≤ B₁ ^ (1 / 2)` form): if `0 ≤ B₁`, `1 ≤ B₂`, and
`B₂ ≤ B₁ ^ (1 / 2 : ℝ)`, then `expConsecVsSingleSet B₁ B₂ = ∅`. -/
theorem expConsecVsSingleSet_eq_empty_of_le_rpow_half {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (hB : B₂ ≤ B₁ ^ (1 / 2 : ℝ)) : expConsecVsSingleSet B₁ B₂ = ∅ := by
  refine expConsecVsSingleSet_eq_empty hB₂ ?_
  calc B₂ ^ 2 ≤ (B₁ ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hB₂) hB 2
    _ = B₁ := by rw [← Real.rpow_natCast (B₁ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hB₁]; norm_num

/-- Exact identification `boundaryExpSetOne B₂ = expConsecVsSingleSet (B₂ ^ 2) B₂`. -/
theorem boundaryExpSetOne_eq_expConsecVsSingleSet (B₂ : ℝ) :
    boundaryExpSetOne B₂ = expConsecVsSingleSet (B₂ ^ 2) B₂ := by
  rw [boundaryExpSetOne_def, expConsecVsSingleSet_def]; congr 1; ext n; rw [pow_mul]

/-- Emptyness of `boundaryExpSetOne B₂` ($E_1 = \emptyset$) for `1 ≤ B₂`. -/
theorem boundaryExpSetOne_eq_empty {B₂ : ℝ} (hB₂ : 1 ≤ B₂) : boundaryExpSetOne B₂ = ∅ := by
  rw [boundaryExpSetOne_eq_expConsecVsSingleSet]; exact expConsecVsSingleSet_eq_empty hB₂ le_rfl

/-- Exponential logarithmic growth rates for `boundaryExpSetOne B₂` (`0 < B₂`):
`expLogRate (fun n ↦ B₂ ^ (2 * n)) → Real.log (B₂ ^ 2)` and
`expLogRate (fun n ↦ B₂ ^ n) → Real.log B₂`. -/
theorem tendsto_expLogRate_boundaryExpSetOne {B₂ : ℝ} (hB₂ : 0 < B₂) :
    Tendsto (expLogRate fun n ↦ B₂ ^ (2 * n)) atTop (𝓝 (Real.log (B₂ ^ 2))) ∧
      Tendsto (expLogRate fun n ↦ B₂ ^ n) atTop (𝓝 (Real.log B₂)) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [expLogRate_def, pow_mul, Real.log_pow (B₂ ^ 2) n, mul_div_cancel_left₀ _ hn0]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log (B₂ ^ n) = (n : ℝ) * Real.log B₂ := by
      rw [← Real.rpow_natCast, Real.log_rpow hB₂]
    rw [expLogRate_def, hlog, mul_div_cancel_left₀ _ hn0]

private lemma exists_pos_add_lt_of_coe_lt_ereal {x : ℝ} {u : EReal} (h : (x : EReal) < u) :
    ∃ δ : ℝ, 0 < δ ∧ ((x + 2 * δ : ℝ) : EReal) < u := by
  by_cases htop : u = ⊤
  · exact ⟨1, one_pos, htop ▸ EReal.coe_lt_top _⟩
  · lift u to ℝ using ⟨htop, fun hb ↦ not_lt_bot (hb ▸ h)⟩
    have hlt : x < u := EReal.coe_lt_coe_iff.mp h
    exact ⟨(u - x) / 4, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

/-- Asymptotic exponential empty-set regime (`EReal`-`liminf` form, covering both finite
$B_1 > B_2^2$ and $B_1 = \infty$): if `Φ₁` is eventually positive, `0 < B₂`,
`expLogRate Φ₂ → Real.log B₂`, and `2 * Real.log B₂ < liminf (expLogRate Φ₁)`, then
`consecVsSingleSet Φ₁ Φ₂ = ∅`. -/
theorem consecVsSingleSet_eq_empty_of_expLogRate {Φ₁ Φ₂ : ℕ → ℝ} {B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hB₂ : 0 < B₂)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)))
    (hlt : ((2 * Real.log B₂ : ℝ) : EReal) <
      Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ := by
  obtain ⟨δ, hδ, hlt_δ⟩ := exists_pos_add_lt_of_coe_lt_ereal hlt
  let c₂ : ℝ := B₂ * Real.exp (δ / 2)
  let c₁ : ℝ := B₂ ^ 2 * Real.exp (2 * δ)
  have hc₂_pos : 0 < c₂ := mul_pos hB₂ (Real.exp_pos _)
  have hc₁_pos : 0 < c₁ := mul_pos (sq_pos_of_pos hB₂) (Real.exp_pos _)
  have hlog_c₂ : Real.log B₂ < Real.log c₂ := by
    rw [show c₂ = B₂ * Real.exp (δ / 2) from rfl,
      Real.log_mul hB₂.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
  have hlog_c₁ : Real.log c₁ = 2 * Real.log B₂ + 2 * δ := by
    rw [show c₁ = B₂ ^ 2 * Real.exp (2 * δ) from rfl,
      Real.log_mul (sq_pos_of_pos hB₂).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast; ring
  have hev₁ : ∀ᶠ n : ℕ in atTop, c₁ ^ n ≤ Φ₁ n :=
    (eventually_rpow_le_of_lt_liminf_expLogRate hΦ₁ hc₁_pos (hlog_c₁.symm ▸ hlt_δ)).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  have hev₂ : ∀ᶠ n : ℕ in atTop, Φ₂ n ≤ c₂ ^ n :=
    (eventually_le_rpow_of_tendsto_expLogRate htend₂ hc₂_pos hlog_c₂).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  refine eq_empty_of_subset (consecVsSingleSet_mono_eventually hev₁ hev₂) ?_
  refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_exp_iff.mpr hδ)).eventually_ge_atTop c₂⁻¹,
    eventually_ge_atTop 1] with n hdom hn1
  have hsplit : c₂ ^ n * c₂ ^ (n - 1) = c₂⁻¹ * (c₂ ^ 2) ^ n := by
    have hpred : c₂ ^ n = c₂ * c₂ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [sq, mul_pow c₂ c₂ n, hpred]; field_simp [hc₂_pos.ne']
  have hc₁_eq : (c₂ ^ 2 * Real.exp δ) ^ n = c₁ ^ n := by
    congr 1; dsimp [c₁, c₂]
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  calc c₂ ^ n * c₂ ^ (n - 1) = c₂⁻¹ * (c₂ ^ 2) ^ n := hsplit
    _ ≤ (Real.exp δ) ^ n * (c₂ ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right hdom (pow_nonneg (sq_nonneg c₂) n)
    _ = c₁ ^ n := by rw [mul_comm, ← mul_pow, hc₁_eq]

/-- Asymptotic exponential empty-set regime (finite-`B₁` form, `B₂ < B₁ ^ (1 / 2)`). -/
theorem consecVsSingleSet_eq_empty_of_lt_rpow_half {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hlim₁ : (Real.log B₁ : EReal) ≤ Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) (hlt : B₂ < B₁ ^ (1 / 2 : ℝ)) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ := by
  have h1 := Real.log_lt_log hB₂ hlt; rw [Real.log_rpow hB₁] at h1
  exact consecVsSingleSet_eq_empty_of_expLogRate hΦ₁ hB₂ htend₂
    ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hlim₁)

/-- Asymptotic exponential empty-set regime ($B_1 = \infty$, finite-$B_2$ form). -/
theorem consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top {Φ₁ Φ₂ : ℕ → ℝ} {B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hB₂ : 0 < B₂)
    (htop₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ :=
  consecVsSingleSet_eq_empty_of_expLogRate hΦ₁ hB₂ htend₂
    (htop₁ ▸ EReal.coe_lt_top (2 * Real.log B₂))

/-- Super-exponential empty-set regime (`EReal`-`liminf` form, covering both finite
$b_1 > b_2 \ge 1$ and $b_1 = \infty$): if `∀ᶠ n in atTop, 1 < Φ₁ n`, `1 ≤ b₂`,
`superExpLogRate Φ₂ → Real.log b₂`, and `Real.log b₂ < liminf (superExpLogRate Φ₁)`, then
`consecVsSingleSet Φ₁ Φ₂ = ∅`. -/
theorem consecVsSingleSet_eq_empty_of_superExpLogRate {Φ₁ Φ₂ : ℕ → ℝ} {b₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 1 < Φ₁ n) (hb₂ : 1 ≤ b₂)
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂)))
    (hlt : (Real.log b₂ : EReal) <
      Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ := by
  obtain ⟨δ, hδ, hlt_δ⟩ := exists_pos_add_lt_of_coe_lt_ereal hlt
  have hb₂_pos : 0 < b₂ := zero_lt_one.trans_le hb₂
  let c₂ : ℝ := b₂ * Real.exp δ
  let c₁ : ℝ := b₂ * Real.exp (2 * δ)
  have hc₂_gt1 : 1 < c₂ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ < b₂ * Real.exp δ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hb₂
          (Real.one_lt_exp_iff.mpr hδ) zero_le_one hb₂_pos
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂_gt1
  have hc₁_pos : 0 < c₁ := mul_pos hb₂_pos (Real.exp_pos _)
  have hlog_c₂ : Real.log b₂ < Real.log c₂ := by
    rw [show c₂ = b₂ * Real.exp δ from rfl,
      Real.log_mul hb₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
  have hlog_c₁ : Real.log c₁ = Real.log b₂ + 2 * δ := by
    rw [show c₁ = b₂ * Real.exp (2 * δ) from rfl,
      Real.log_mul hb₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hev₁ : ∀ᶠ n : ℕ in atTop, Real.exp (c₁ ^ n) ≤ Φ₁ n :=
    (eventually_exp_rpow_le_of_lt_liminf_superExpLogRate hΦ₁ hc₁_pos (hlog_c₁.symm ▸ hlt_δ)).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  have hev₂ : ∀ᶠ n : ℕ in atTop, Φ₂ n ≤ Real.exp (c₂ ^ n) :=
    (eventually_le_exp_rpow_of_tendsto_superExpLogRate htend₂ hc₂_pos hlog_c₂).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  refine eq_empty_of_subset (consecVsSingleSet_mono_eventually hev₁ hev₂) ?_
  refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_exp_iff.mpr hδ)).eventually_ge_atTop (2 : ℝ)] with n hdom
  have hprev_le : c₂ ^ (n - 1) ≤ c₂ ^ n := pow_le_pow_right₀ hc₂_gt1.le (Nat.sub_le n 1)
  have hratio : c₂ * Real.exp δ = c₁ := by
    dsimp [c₁, c₂]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2c : 2 * c₂ ^ n ≤ c₁ ^ n := by
    calc 2 * c₂ ^ n ≤ (Real.exp δ) ^ n * c₂ ^ n :=
          mul_le_mul_of_nonneg_right hdom (pow_nonneg hc₂_pos.le n)
      _ = c₁ ^ n := by rw [mul_comm, ← mul_pow, hratio]
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- Super-exponential empty-set regime (finite-`b₁` form, `1 ≤ b₂ < b₁`). -/
theorem consecVsSingleSet_eq_empty_of_superExpLogRate_lt {Φ₁ Φ₂ : ℕ → ℝ} {b₁ b₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 1 < Φ₁ n) (hb₂ : 1 ≤ b₂) (hb : b₂ < b₁)
    (hlim₁ : (Real.log b₁ : EReal) ≤
      Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop)
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ :=
  consecVsSingleSet_eq_empty_of_superExpLogRate hΦ₁ hb₂ htend₂
    ((EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans_le hb₂) hb)).trans_le hlim₁)

/-- Super-exponential empty-set regime ($b_1 = \infty$, finite-$b_2$ form). -/
theorem consecVsSingleSet_eq_empty_of_liminf_superExpLogRate_eq_top {Φ₁ Φ₂ : ℕ → ℝ} {b₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 1 < Φ₁ n) (hb₂ : 1 ≤ b₂)
    (htop₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤)
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ :=
  consecVsSingleSet_eq_empty_of_superExpLogRate hΦ₁ hb₂ htend₂
    (htop₁ ▸ EReal.coe_lt_top (Real.log b₂))

/-- Emptiness of the super-exponential boundary set `boundarySuperExpSetTwo b₁` ($P_2 = \emptyset$)
for `1 ≤ b₁`. -/
theorem boundarySuperExpSetTwo_eq_empty {b₁ : ℝ} (hb₁ : 1 ≤ b₁) :
    boundarySuperExpSetTwo b₁ = ∅ := by
  rw [boundarySuperExpSetTwo_def]
  refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  have hb_pos : 0 < b₁ ^ n := pow_pos (zero_lt_one.trans_le hb₁) n
  have h1 : b₁ ^ (n - 1) ≤ b₁ ^ n := pow_le_pow_right₀ hb₁ (Nat.sub_le n 1)
  have h2 : b₁ ^ (n - 1 - 1) ≤ b₁ ^ n := pow_le_pow_right₀ hb₁ (by omega)
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma gaussPressure_prodPotential_one_one_nonpos :
    gaussPressure (prodPotential 1 1) ≤ 0 := by
  have htend : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum {k : ℕ | 1 ≤ k} 1 n 1) n)
      atTop (𝓝 (gaussPressure (prodPotential 1 1))) := by
    have h := tendsto_singleStageSum_gaussSubsystemPressure
      (A := {k : ℕ | 1 ≤ k}) Subset.rfl ⟨1, by simp⟩ zero_lt_one zero_le_one
    have hp : singlePotential 1 1 = prodPotential 1 1 := by
      ext x; rw [singlePotential_def, prodPotential_def, Real.log_one]; ring
    rwa [← gaussPressure_def, hp] at h
  have hhi : Tendsto (fun n : ℕ ↦ ((Real.log 2 / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto htend hhi ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hlo := one_le_singleStageSum_one_one n
  have hup := singleStageSum_one_one_le_two n
  have hpos : singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 ≠ 0 := (zero_lt_one.trans_le hlo).ne'
  have htop : singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 ≠ ⊤ :=
    (hup.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  rw [gaussPressureRatio_def]; simp only [htop, hpos, ↓reduceIte, EReal.coe_le_coe_iff]
  have htr : (singleStageSum {k : ℕ | 1 ≤ k} 1 n 1).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num) hup
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (ENNReal.toReal_pos hpos htop) htr) (Nat.cast_nonneg n)

private lemma prodCritExp_one_eq_one : prodCritExp 1 = 1 := by
  rw [prodCritExp_def]
  refine le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, gaussPressure_prodPotential_one_one_nonpos⟩)
    (le_csInf ⟨1, zero_le_one, gaussPressure_prodPotential_one_one_nonpos⟩ fun s ⟨hs0, hsP⟩ ↦ ?_)
  refine le_of_tendsto tendsto_prodCritExp_nhdsGT_one ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  rw [prodCritExp_def]; refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs0, ?_⟩
  rw [prodPotential_eq_gaussGeomPotential, gaussPressure_gaussGeomPotential_eq_add hs0]
  rw [prodPotential_eq_gaussGeomPotential, Real.log_one, mul_zero] at hsP
  have hnonpos : ((-s ^ 2 * Real.log B : ℝ) : EReal) ≤ 0 :=
    EReal.coe_nonpos.mpr (by nlinarith [Real.log_pos hB, sq_nonneg s])
  exact (add_le_add hsP hnonpos).trans_eq (add_zero 0)

private lemma tendsto_log_nat_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero

/-- **Counterexample at `(B₁, B₂) = (1, 1)` to the unguarded finite-`B₁` boundary**: for
`Φ₁ n = (n : ℝ) ^ 4` and `Φ₂ n = (n : ℝ)`, both satisfy `1 ≤ Φᵢ n` (`n ≥ 1`) and `Φᵢ → ∞` with
`expLogRate Φᵢ → Real.log 1`, `(1 : ℝ) ^ prodCritExp 1 ≤ 1`, and `prodCritExp 1 = 1`, yet
`consecVsSingleSet Φ₁ Φ₂ = ∅` and `dimH (consecVsSingleSet Φ₁ Φ₂) = 0`. -/
theorem erratum_consecVsSingleSet_empty_at_one_one :
    let Φ₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 4
    let Φ₂ : ℕ → ℝ := fun n ↦ (n : ℝ)
    (∀ n, 1 ≤ n → 1 ≤ Φ₁ n ∧ 1 ≤ Φ₂ n) ∧
      Tendsto Φ₁ atTop atTop ∧ Tendsto Φ₂ atTop atTop ∧
      Tendsto (expLogRate Φ₁) atTop (𝓝 (Real.log 1)) ∧
      Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log 1)) ∧
      (1 : ℝ) ^ prodCritExp 1 ≤ 1 ∧ prodCritExp 1 = 1 ∧
      consecVsSingleSet Φ₁ Φ₂ = ∅ ∧ dimH (consecVsSingleSet Φ₁ Φ₂) = 0 := by
  dsimp only
  have hge1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) ^ 4 ∧ 1 ≤ (n : ℝ) := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨one_le_pow₀ hn1, hn1⟩
  have hrate₂ : Tendsto (expLogRate fun n ↦ (n : ℝ)) atTop (𝓝 (Real.log 1)) := by
    rw [Real.log_one]; exact tendsto_log_nat_div_atTop
  have hrate₁ : Tendsto (expLogRate fun n ↦ (n : ℝ) ^ 4) atTop (𝓝 (Real.log 1)) := by
    rw [Real.log_one]
    have hmul : Tendsto (fun n : ℕ ↦ (4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_nat_div_atTop.const_mul 4
    exact hmul.congr fun n ↦ by rw [expLogRate_def, Real.log_pow]; push_cast; ring
  have hemp : consecVsSingleSet (fun n ↦ (n : ℝ) ^ 4) (fun n ↦ (n : ℝ)) = ∅ := by
    refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    exact (show (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith).trans
      (pow_le_pow_right₀ hn1 (by omega))
  exact ⟨hge1, (tendsto_pow_atTop (by omega : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop,
    tendsto_natCast_atTop_atTop, hrate₁, hrate₂, by rw [Real.one_rpow], prodCritExp_one_eq_one,
    hemp, by rw [hemp, dimH_empty]⟩

end EmptyRegimes

/-! ### Section 2: Super-Exponential Upper Bounds and Single/Product Dimensions ($B = \infty$) -/

section SuperExpUpperBounds

private lemma eventually_linear_le_log_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ Real.log (Φ n) := by
  filter_upwards [eventually_rpow_le_of_liminf_expLogRate_eq_top hΦ (Real.exp_pos C) hB] with n hn
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (Real.exp_pos C) _) hn
  rwa [Real.log_rpow (Real.exp_pos C), Real.log_exp, mul_comm] at hlog

private lemma eventually_one_lt_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) :
    ∀ᶠ n : ℕ in atTop, 1 < Φ n := by
  filter_upwards [eventually_rpow_le_of_liminf_expLogRate_eq_top hΦ two_pos hB,
    eventually_ge_atTop 1] with n hn hn1
  rw [Real.rpow_natCast] at hn
  linarith [show (2 : ℝ) ≤ 2 ^ n by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1]

private lemma consecProductSet_subset_superExpSingleSet {Φ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hev : ∀ᶠ n : ℕ in atTop, Real.exp (c ^ n) ≤ Φ n) :
    consecProductSet Φ ⊆ superExpSingleSet c (Real.exp (1 / (2 * c))) := by
  intro x hx; rw [mem_consecProductSet_iff] at hx; rw [mem_superExpSingleSet_iff]
  refine ⟨hx.1, ?_⟩
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let a : ℝ := Real.exp (1 / (2 * c))
  have ha_pow : ∀ m : ℕ, a ^ (c ^ m) = Real.exp (c ^ m / (2 * c)) := fun m ↦ by
    dsimp [a]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  rw [frequently_atTop]; intro N
  obtain ⟨n, hnN, hprod, hΦn⟩ := (frequently_atTop.mp (hx.2.and_eventually hev)) (max N 1)
  have hexp_le : Real.exp (c ^ n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := hΦn.trans hprod
  have hsplit : Real.exp (c ^ n / 2) ≤ (cfDigit x n : ℝ) ∨
      Real.exp (c ^ n / 2) ≤ (cfDigit x (n + 1) : ℝ) := by
    by_contra hnot; push Not at hnot
    have hmul := mul_lt_mul'' hnot.1 hnot.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← Real.exp_add, add_halves] at hmul; linarith
  rcases hsplit with hleft | hright
  · refine ⟨n, le_trans (le_max_left N 1) hnN, ?_⟩
    rw [ha_pow n]
    exact (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left (pow_nonneg hc_pos.le n) two_pos (by linarith))).trans hleft
  · refine ⟨n + 1, by omega, ?_⟩
    rw [ha_pow (n + 1), pow_succ, show c ^ n * c / (2 * c) = c ^ n / 2 by field_simp [hc_pos.ne']]
    exact hright

private lemma dimH_consecProductSet_le_of_eventually_exp_pow {Φ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hev : ∀ᶠ n : ℕ in atTop, Real.exp (c ^ n) ≤ Φ n) :
    dimH (consecProductSet Φ) ≤ ENNReal.ofReal (1 / (1 + c)) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have ha_gt1 : 1 < Real.exp (1 / (2 * c)) := Real.one_lt_exp_iff.mpr (by positivity)
  calc dimH (consecProductSet Φ)
      ≤ dimH (superExpSingleSet c (Real.exp (1 / (2 * c)))) :=
        dimH_mono (consecProductSet_subset_superExpSingleSet hc hev)
    _ = ENNReal.ofReal (1 / (1 + c)) := by rw [dimH_superExpSingleSet hc ha_gt1, add_comm c 1]

/-- Universal `1 / 2` Hausdorff dimension upper bound for `consecProductSet Φ` when
`liminf (expLogRate Φ) = ⊤`. -/
theorem dimH_consecProductSet_le_half_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) :
    dimH (consecProductSet Φ) ≤ ENNReal.ofReal (1 / 2) := by
  refine ge_of_tendsto
    ((ENNReal.continuous_ofReal.tendsto (1 / 2)).comp tendsto_prodCritExp_atTop) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C hC
  have hev : ∀ᶠ n : ℕ in atTop, C ^ n ≤ Φ n :=
    (eventually_rpow_le_of_liminf_expLogRate_eq_top hΦ (zero_lt_one.trans hC) hB).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  exact (dimH_mono (consecProductSet_anti_eventually hev)).trans (dimH_consecProductSet_pow_le hC)

/-- Super-exponential Hausdorff dimension upper bound for `consecProductSet Φ` (`1 ≤ b`). -/
theorem dimH_consecProductSet_le_of_le_liminf_superExpLogRate {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : (Real.log b : EReal) ≤
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop) :
    dimH (consecProductSet Φ) ≤ ENNReal.ofReal (1 / (1 + b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb1
  · simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      dimH_consecProductSet_le_half_of_liminf_expLogRate_eq_top hΦ hB
  · have hΦ1 := eventually_one_lt_of_liminf_expLogRate_eq_top hΦ hB
    have hcont : ContinuousAt (fun c : ℝ ↦ ENNReal.ofReal (1 / (1 + c))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))) ?_
    filter_upwards [Ioo_mem_nhdsLT hb1] with c ⟨hc1, hcb⟩
    have hc_pos : 0 < c := zero_lt_one.trans hc1
    have hlog : (Real.log c : EReal) <
        Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hc_pos hcb)).trans_le hlim
    have hev : ∀ᶠ n : ℕ in atTop, Real.exp (c ^ n) ≤ Φ n :=
      (eventually_exp_rpow_le_of_lt_liminf_superExpLogRate hΦ1 hc_pos hlog).mono
        fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
    exact dimH_consecProductSet_le_of_eventually_exp_pow hc1 hev

/-- Super-exponential Hausdorff dimension upper bound for `singleQuotientSet Φ` (`1 ≤ b`). -/
theorem dimH_singleQuotientSet_le_of_le_liminf_superExpLogRate {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : (Real.log b : EReal) ≤
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop) :
    dimH (singleQuotientSet Φ) ≤ ENNReal.ofReal (1 / (1 + b)) :=
  (dimH_mono (singleQuotientSet_subset_consecProductSet hΦ)).trans
    (dimH_consecProductSet_le_of_le_liminf_superExpLogRate hΦ hB hb hlim)

/-- Super-exponential Hausdorff dimension upper bound for `sameRateConsecVsSingleSet Φ`
(`1 ≤ b`). -/
theorem dimH_sameRateConsecVsSingleSet_le_of_le_liminf_superExpLogRate {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : (Real.log b : EReal) ≤
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop) :
    dimH (sameRateConsecVsSingleSet Φ) ≤ ENNReal.ofReal (1 / (1 + b)) := by
  rw [sameRateConsecVsSingleSet_def]
  exact (dimH_mono (consecVsSingleSet_subset_consecProductSet Φ Φ)).trans
    (dimH_consecProductSet_le_of_le_liminf_superExpLogRate hΦ hB hb hlim)

/-- Super-exponential Hausdorff dimension upper bound for `consecVsSingleSet Φ₁ Φ₂` (`1 ≤ b₁`). -/
theorem dimH_consecVsSingleSet_le_of_le_liminf_superExpLogRate {Φ₁ Φ₂ : ℕ → ℝ} {b₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤) (hb₁ : 1 ≤ b₁)
    (hlim₁ : (Real.log b₁ : EReal) ≤
      Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) ≤ ENNReal.ofReal (1 / (1 + b₁)) :=
  (dimH_mono (consecVsSingleSet_subset_consecProductSet Φ₁ Φ₂)).trans
    (dimH_consecProductSet_le_of_le_liminf_superExpLogRate hΦ₁ hB₁ hb₁ hlim₁)

/-- Zero Hausdorff dimension of `consecProductSet Φ` when `liminf (expLogRate Φ) = ⊤` and
`liminf (superExpLogRate Φ) = ⊤` ($B = \infty$, $b = \infty$). -/
theorem dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤)
    (hb : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤) :
    dimH (consecProductSet Φ) = 0 := by
  have hΦ1 := eventually_one_lt_of_liminf_expLogRate_eq_top hΦ hB
  have hreal : Tendsto (fun c : ℝ ↦ 1 / (1 + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (1 / (1 + c))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (c ^ n) ≤ Φ n :=
    (eventually_exp_rpow_le_of_liminf_superExpLogRate_eq_top hΦ1 (zero_lt_one.trans hc) hb).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  exact dimH_consecProductSet_le_of_eventually_exp_pow hc hev

/-- Zero Hausdorff dimension of `singleQuotientSet Φ` when `liminf (expLogRate Φ) = ⊤` and
`liminf (superExpLogRate Φ) = ⊤` ($B = \infty$, $b = \infty$). -/
theorem dimH_singleQuotientSet_eq_zero_of_liminf_superExpLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤)
    (hb : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤) :
    dimH (singleQuotientSet Φ) = 0 :=
  nonpos_iff_eq_zero.mp <| (dimH_mono (singleQuotientSet_subset_consecProductSet hΦ)).trans_eq
    (dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ hB hb)

private lemma le_dimH_singleQuotientSet_of_liminf_superExpLogRate_le {Φ : ℕ → ℝ} {b : ℝ}
    (hb : 1 ≤ b)
    (hlim : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop ≤ (Real.log b : EReal)) :
    ENNReal.ofReal (1 / (1 + b)) ≤ dimH (singleQuotientSet Φ) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ ENNReal.ofReal (1 / (1 + c))) b :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))) ?_
  filter_upwards [self_mem_nhdsWithin] with c hbc
  have hc1 : 1 < c := hb.trans_lt hbc
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hlt : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop < (Real.log c : EReal) :=
    hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans_le hb) hbc))
  have hfreq : ∃ᶠ n : ℕ in atTop, Φ n ≤ Real.exp (c ^ n) :=
    (frequently_le_exp_rpow_of_liminf_superExpLogRate_lt hc_pos hlt).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  have hsub : allSuperExpSingleSet c (Real.exp 1) ⊆ singleQuotientSet Φ := fun x hx ↦ by
    rw [mem_allSuperExpSingleSet_iff] at hx; rw [mem_singleQuotientSet_iff]
    refine ⟨hx.1, (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hΦn, hn1⟩ ↦ ?_⟩
    have hdig := hx.2 n hn1; rw [Real.exp_one_rpow] at hdig; exact hΦn.trans hdig
  calc ENNReal.ofReal (1 / (1 + c))
      = dimH (allSuperExpSingleSet c (Real.exp 1)) := by
        rw [add_comm 1 c, dimH_allSuperExpSingleSet hc1 (Real.one_lt_exp_iff.mpr one_pos)]
    _ ≤ dimH (singleQuotientSet Φ) := dimH_mono hsub

/-- **Wang–Wu super-exponential Hausdorff dimension formula**: if `Φ` is eventually positive,
`liminf (expLogRate Φ) = ⊤`, `1 ≤ b`, and `liminf (superExpLogRate Φ) = Real.log b`, then
`dimH (singleQuotientSet Φ) = ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_singleQuotientSet_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal)) :
    dimH (singleQuotientSet Φ) = ENNReal.ofReal (1 / (1 + b)) :=
  le_antisymm (dimH_singleQuotientSet_le_of_le_liminf_superExpLogRate hΦ hB hb hlim.symm.le)
    (le_dimH_singleQuotientSet_of_liminf_superExpLogRate_le hb hlim.le)

/-- **Huang–Wu–Xu super-exponential Hausdorff dimension formula**: if `Φ` is eventually positive,
`liminf (expLogRate Φ) = ⊤`, `1 ≤ b`, and `liminf (superExpLogRate Φ) = Real.log b`, then
`dimH (consecProductSet Φ) = ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_consecProductSet_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal)) :
    dimH (consecProductSet Φ) = ENNReal.ofReal (1 / (1 + b)) :=
  le_antisymm (dimH_consecProductSet_le_of_le_liminf_superExpLogRate hΦ hB hb hlim.symm.le)
    ((le_dimH_singleQuotientSet_of_liminf_superExpLogRate_le hb hlim.le).trans
      (dimH_mono (singleQuotientSet_subset_consecProductSet hΦ)))

end SuperExpUpperBounds

/-! ### Section 3: Super-Exponential Band Engine, $\mathcal{F}(\Phi)$, Cases 4 & 6, and $P_1$ -/

section SuperExpConsecVsSingle

private noncomputable def superExpBandSeq (H : ℕ → ℝ) : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | m + 2 => max 3 ⌊(1 / 3 : ℝ) * Real.exp (H (m + 1))⌋₊

private lemma three_le_superExpBandSeq (H : ℕ → ℝ) (k : ℕ) : 3 ≤ superExpBandSeq H k := by
  match k with | 0 => exact le_rfl | 1 => exact le_rfl | _ + 2 => exact le_max_left 3 _

private lemma superExpBandSeq_succ_of_one_le (H : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    superExpBandSeq H (n + 1) = max 3 ⌊(1 / 3 : ℝ) * Real.exp (H n)⌋₊ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma thirty_six_le_exp_of_ten_le {y : ℝ} (hy : 10 ≤ y) : 36 ≤ Real.exp y := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have h10 : (36 : ℝ) ≤ Real.exp 10 := by
    rw [show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add]; nlinarith
  exact h10.trans (Real.exp_le_exp.mpr hy)

private lemma superExpBandSeq_bounds_of_ten_le {H : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hH : 10 ≤ H n) :
    (superExpBandSeq H (n + 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.exp (H n) ∧
      (1 / 3 : ℝ) * Real.exp (H n) - 1 ≤ (superExpBandSeq H (n + 1) : ℝ) ∧
      H n - Real.log 4 ≤ Real.log (superExpBandSeq H (n + 1) : ℝ) ∧
      Real.log (superExpBandSeq H (n + 1) : ℝ) ≤ H n := by
  have hexp36 : 36 ≤ Real.exp (H n) := thirty_six_le_exp_of_ten_le hH
  have heq : superExpBandSeq H (n + 1) = ⌊(1 / 3 : ℝ) * Real.exp (H n)⌋₊ := by
    rw [superExpBandSeq_succ_of_one_le H hn,
      max_eq_right (Nat.le_floor (by push_cast; linarith))]
  have hhi : (superExpBandSeq H (n + 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.exp (H n) := by
    rw [heq]; exact Nat.floor_le (by positivity)
  have hlo : (1 / 3 : ℝ) * Real.exp (H n) - 1 ≤ (superExpBandSeq H (n + 1) : ℝ) := by
    rw [heq]; exact (Nat.sub_one_lt_floor _).le
  have hquarter : (1 / 4 : ℝ) * Real.exp (H n) ≤ (superExpBandSeq H (n + 1) : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < superExpBandSeq H (n + 1) := by linarith
  have hlog_lo : H n - Real.log 4 ≤ Real.log (superExpBandSeq H (n + 1) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hquarter
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h1
    linarith
  have hlog_hi : Real.log (superExpBandSeq H (n + 1) : ℝ) ≤ H n :=
    (Real.log_le_log hs_pos (by linarith)).trans_eq (Real.log_exp (H n))
  exact ⟨hhi, hlo, hlog_lo, hlog_hi⟩

private lemma mem_cfBandSet_superExpBandSeq_digit_bounds {H : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h10 : ∀ m, n₀ ≤ m → 10 ≤ H m) {x : ℝ} (hx : x ∈ cfBandSet (superExpBandSeq H) 2)
    {n : ℕ} (hn : n₀ + 1 ≤ n) :
    (cfDigit x (n + 1) : ℝ) < Real.exp (H n) ∧
      Real.exp (H n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := by
  rw [mem_cfBandSet_iff] at hx
  have hb_curr := superExpBandSeq_bounds_of_ten_le (by omega : 1 ≤ n) (h10 n (by omega))
  have hb_prev := superExpBandSeq_bounds_of_ten_le (by omega : 1 ≤ n - 1) (h10 (n - 1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hb_prev
  have hdig_curr := hx.2 (n + 1) (by omega)
  have hdig_prev := hx.2 n (by omega)
  have hexp_curr : 36 ≤ Real.exp (H n) := thirty_six_le_exp_of_ten_le (h10 n (by omega))
  have hexp_prev : 36 ≤ Real.exp (H (n - 1)) :=
    thirty_six_le_exp_of_ten_le (h10 (n - 1) (by omega))
  refine ⟨by linarith [hdig_curr.2, hb_curr.1], ?_⟩
  have hmul : (11 : ℝ) * ((1 / 3 : ℝ) * Real.exp (H n) - 1) ≤
      (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) :=
    mul_le_mul ((by linarith [hb_prev.2.1] : (11 : ℝ) ≤ _).trans hdig_prev.1)
      (hb_curr.2.1.trans hdig_curr.1) (by linarith) (by positivity)
  linarith

private lemma le_dimH_cfBandSet_superExpBandSeq {H : ℕ → ℝ} {β : ℝ} (hβ : 1 < β) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (h10 : ∀ n, n₀ ≤ n → 10 ≤ H n) (hstep : ∀ n, n₀ ≤ n → H (n + 1) ≤ β * H n)
    (hH_top : Tendsto H atTop atTop) (hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) / H n) atTop (𝓝 0)) :
    ENNReal.ofReal (1 / (1 + β)) ≤ dimH (cfBandSet (superExpBandSeq H) 2) := by
  let s := superExpBandSeq H
  have hs3 : ∀ n, 1 ≤ n → 3 ≤ s n := fun n _ ↦ three_le_superExpBandSeq H n
  have hs1 : ∀ n, 1 ≤ n → 1 ≤ s n := fun n hn ↦ le_trans (by omega) (hs3 n hn)
  have hs_top : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hexp_top : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) * Real.exp (H m)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hH_top).const_mul_atTop (by norm_num)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hexp_top (M : ℝ))
    refine ⟨max (K + 1) 2, fun k hk ↦ ?_⟩
    dsimp [s]
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), superExpBandSeq_succ_of_one_le H (by omega)]
    exact le_trans (Nat.le_floor (hK (k - 1) (by omega))) (le_max_right 3 _)
  rw [dimH_cfBandSet_eq_ofReal_liminf hs3 hs_top le_rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hinv_lt1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have hfwd : ∀ j d : ℕ, n₀ ≤ j → H (j + d) ≤ β ^ d * H j := by
    intro j d hj; induction d with
    | zero => simp
    | succ d ih =>
      calc H (j + (d + 1)) = H ((j + d) + 1) := by rw [add_assoc]
        _ ≤ β * (β ^ d * H j) := (hstep (j + d) (by omega)).trans
            (mul_le_mul_of_nonneg_left ih hβ_pos.le)
        _ = β ^ (d + 1) * H j := by rw [pow_succ']; ring
  have hback : ∀ j d : ℕ, n₀ ≤ j → H (j + d) * (β⁻¹) ^ d ≤ H j := fun j d hj ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hfwd j d hj) (pow_nonneg hinv_pos.le d)
    rwa [mul_comm (β ^ d), mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ_pos.ne', one_pow, mul_one]
      at hmul
  let u : ℕ → ℝ := fun n ↦
    β⁻¹ * (∑ i ∈ Finset.range (n - n₀), (β⁻¹) ^ i) - ((n : ℝ) / H n) * Real.log 4
  have hu_tend : Tendsto u atTop (𝓝 (1 / (β - 1))) := by
    have hgeom := (hasSum_geometric_of_lt_one hinv_pos.le hinv_lt1).tendsto_sum_nat
    have hshift : Tendsto (fun n : ℕ ↦ n - n₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M + n₀, fun _ hn ↦ by omega⟩
    have hterm2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / H n) * Real.log 4) atTop (𝓝 0) := by
      simpa using hlin.mul_const (Real.log 4)
    have hdiff := ((hgeom.comp hshift).const_mul β⁻¹).sub hterm2
    have hlim_eq : β⁻¹ * (1 - β⁻¹)⁻¹ - 0 = 1 / (β - 1) := by
      have h1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
      field_simp [hβ_pos.ne', h1]; ring
    rwa [hlim_eq] at hdiff
  have hrat_tend : Tendsto (fun n : ℕ ↦ u n / (2 * u n + 1)) atTop (𝓝 (1 / (1 + β))) := by
    have hden_ne : 2 * (1 / (β - 1)) + 1 ≠ 0 := by have := sub_pos.mpr hβ; positivity
    have hdiv := hu_tend.div ((hu_tend.const_mul 2).add tendsto_const_nhds) hden_ne
    have hval : (1 / (β - 1)) / (2 * (1 / (β - 1)) + 1) = 1 / (1 + β) := by
      have h1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
      field_simp [h1, (by linarith : 1 + β ≠ 0)]; ring
    rwa [hval] at hdiv
  have hle_ev : ∀ᶠ n : ℕ in atTop, u n / (2 * u n + 1) ≤ cfBandRatio s n := by
    filter_upwards [hu_tend.eventually (lt_mem_nhds (div_pos one_pos (sub_pos.mpr hβ))),
      eventually_ge_atTop (n₀ + 1)] with n hun hn
    have hHn_ge10 : 10 ≤ H n := h10 n (by omega)
    have hHn_pos : 0 < H n := lt_of_lt_of_le (by norm_num) hHn_ge10
    have hlog_prod : Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 n, Real.log (s k : ℝ) :=
      Real.log_prod fun k hk ↦ by
        exact_mod_cast (lt_of_lt_of_le (by omega) (hs3 k (Finset.mem_Icc.mp hk).1)).ne'
    let img := Finset.image (fun i : ℕ ↦ n - i) (Finset.range (n - n₀))
    have himg_sub : img ⊆ Finset.Icc 1 n := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, Nat.sub_le n i⟩
    have hinj : Set.InjOn (fun i : ℕ ↦ n - i) (Finset.range (n - n₀)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂; dsimp only at heq; omega
    have hsum_lo : ∑ i ∈ Finset.range (n - n₀), (H n * (β⁻¹) ^ (i + 1) - Real.log 4) ≤
        Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) := by
      rw [hlog_prod]
      calc ∑ i ∈ Finset.range (n - n₀), (H n * (β⁻¹) ^ (i + 1) - Real.log 4)
          ≤ ∑ i ∈ Finset.range (n - n₀), Real.log (s (n - i) : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            let j := n - 1 - i
            have hj_ge : n₀ ≤ j := by dsimp [j]; omega
            have hb_j := (superExpBandSeq_bounds_of_ten_le (by omega) (h10 j hj_ge)).2.2.1
            have hbk := hback j (i + 1) hj_ge
            rw [show j + (i + 1) = n by dsimp [j]; omega] at hbk
            rw [← show j + 1 = n - i by dsimp [j]; omega]; linarith
        _ = ∑ k ∈ img, Real.log (s k : ℝ) :=
            (Finset.sum_image (f := fun k ↦ Real.log (s k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (s k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k hk _ ↦
              Real.log_nonneg (by exact_mod_cast hs1 k (Finset.mem_Icc.mp hk).1)
    have hX_ge : u n ≤ Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / H n := by
      have hdiv := div_le_div_of_nonneg_right hsum_lo hHn_pos.le
      have hlhs : (∑ i ∈ Finset.range (n - n₀), (H n * (β⁻¹) ^ (i + 1) - Real.log 4)) / H n =
          β⁻¹ * (∑ i ∈ Finset.range (n - n₀), (β⁻¹) ^ i) -
            (((n - n₀ : ℕ) : ℝ) / H n) * Real.log 4 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hfac : ∑ i ∈ Finset.range (n - n₀), H n * (β⁻¹) ^ (i + 1) =
            H n * (β⁻¹ * ∑ i ∈ Finset.range (n - n₀), (β⁻¹) ^ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
        rw [hfac, sub_div, mul_div_cancel_left₀ _ hHn_pos.ne', mul_div_right_comm]
      rw [hlhs] at hdiv
      have hsub_le : (((n - n₀ : ℕ) : ℝ) / H n) * Real.log 4 ≤ ((n : ℝ) / H n) * Real.log 4 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n n₀) hHn_pos.le)
          (Real.log_nonneg (by norm_num))
      dsimp only [u]; linarith
    let X := Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / H n
    let Y := Real.log (s (n + 1) : ℝ) / H n
    have hX_pos : 0 < X := hun.trans_le hX_ge
    have hY_nn : 0 ≤ Y :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hs1 (n + 1) (by omega))) hHn_pos.le
    have hY_le : Y ≤ 1 := (div_le_iff₀ hHn_pos).mpr
      (by linarith [(superExpBandSeq_bounds_of_ten_le (by omega) hHn_ge10).2.2.2])
    have hrat_eq : cfBandRatio s n = X / (2 * X + Y) := by
      dsimp only [X, Y]; rw [cfBandRatio_def]; field_simp [hHn_pos.ne']
    rw [hrat_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact hrat_tend.liminf_eq ▸ Filter.liminf_le_liminf hle_ev hrat_tend.isBoundedUnder_ge
    (bddAbove_cfBandRatio hs1).isCoboundedUnder_ge

private lemma tendsto_nat_div_pow_zero {b' : ℝ} (hb' : 1 < b') :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / b' ^ n) atTop (𝓝 0) := by
  have hb'_pos : 0 < b' := zero_lt_one.trans hb'
  have h_iso := (isLittleO_exp_mul_rpow_of_lt (1 : ℝ) (Real.log_pos hb')).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine h_iso.tendsto_div_nhds_zero.congr fun n ↦ ?_
  simp only [Function.comp_def, zero_mul, Real.exp_zero, one_mul, Real.rpow_one,
    ← Real.rpow_natCast b' n, Real.rpow_def_of_pos hb'_pos, mul_comm (Real.log b')]

private lemma exists_pow_band_subset {b' : ℝ} (hb' : 1 < b') :
    ∃ s : ℕ → ℕ, ENNReal.ofReal (1 / (1 + b')) ≤ dimH (cfBandSet s 2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ cfBandSet s 2,
        (cfDigit x (n + 1) : ℝ) < Real.exp (b' ^ n) ∧
          Real.exp (b' ^ n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := by
  let H : ℕ → ℝ := fun n ↦ b' ^ n
  have hpow_top : Tendsto H atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hpow_top 10)
  let n₀ := max N₀ 1
  have hn₀ : 1 ≤ n₀ := le_max_right N₀ 1
  have h10 : ∀ n, n₀ ≤ n → 10 ≤ H n := fun n hn ↦ hN₀ n (le_trans (le_max_left N₀ 1) hn)
  have hstep : ∀ n, n₀ ≤ n → H (n + 1) ≤ b' * H n := fun n _ ↦ by dsimp [H]; rw [pow_succ']
  refine ⟨superExpBandSeq H, le_dimH_cfBandSet_superExpBandSeq hb' hn₀ h10 hstep hpow_top
    (tendsto_nat_div_pow_zero hb'), ?_⟩
  filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn x hx
  exact mem_cfBandSet_superExpBandSeq_digit_bounds hn₀ h10 hx hn

private noncomputable def suffixMinLog (Φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ Real.log (Φ (n + k)))

private lemma suffixMinLog_attained {Φ : ℕ → ℝ}
    (hg_top : Tendsto (fun m : ℕ ↦ Real.log (Φ m)) atTop atTop) (n : ℕ) :
    (∃ m, n ≤ m ∧ suffixMinLog Φ n = Real.log (Φ m)) ∧
      ∀ m, n ≤ m → suffixMinLog Φ n ≤ Real.log (Φ m) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hg_top (Real.log (Φ n)))
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image (Finset.range (M + 1))
    (fun k ↦ Real.log (Φ (n + k))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
  have hk₀_le0 : Real.log (Φ (n + k₀)) ≤ Real.log (Φ n) := by
    simpa using hk₀_min 0 (Finset.mem_range.mpr (Nat.succ_pos M))
  have hleast : IsLeast (Set.range fun k : ℕ ↦ Real.log (Φ (n + k)))
      (Real.log (Φ (n + k₀))) := ⟨⟨k₀, rfl⟩, by
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k (M + 1) with hlt | hge
    · exact hk₀_min k (Finset.mem_range.mpr hlt)
    · exact hk₀_le0.trans (hM (n + k) (by omega))⟩
  have heq : suffixMinLog Φ n = Real.log (Φ (n + k₀)) := hleast.csInf_eq
  refine ⟨⟨n + k₀, Nat.le_add_right n k₀, heq⟩, fun m hm ↦ ?_⟩
  rw [heq]; exact hleast.2 ⟨m - n, by dsimp only; rw [Nat.add_sub_of_le hm]⟩

private noncomputable def regSuffixAux (L : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) : ℕ → ℝ
  | 0 => L n₀
  | k + 1 => min (L (n₀ + k + 1)) (β * regSuffixAux L β n₀ k)

private noncomputable def regSuffixSeq (L : ℕ → ℝ) (β : ℝ) (n₀ n : ℕ) : ℝ :=
  if n < n₀ then 10 else regSuffixAux L β n₀ (n - n₀)

private lemma regSuffixSeq_props {L : ℕ → ℝ} (hL_mono : Monotone L) {β : ℝ} (hβ : 1 < β)
    {n₀ : ℕ} (h10 : 10 ≤ L n₀) :
    regSuffixSeq L β n₀ n₀ = L n₀ ∧
      (∀ n, n₀ ≤ n → regSuffixSeq L β n₀ (n + 1) =
        min (L (n + 1)) (β * regSuffixSeq L β n₀ n)) ∧
      (∀ n, n₀ ≤ n → 10 ≤ regSuffixSeq L β n₀ n ∧ regSuffixSeq L β n₀ n ≤ L n) ∧
      (∀ m n, n₀ ≤ m → m ≤ n → regSuffixSeq L β n₀ m ≤ regSuffixSeq L β n₀ n) := by
  have hn₀_eq : regSuffixSeq L β n₀ n₀ = L n₀ := by simp [regSuffixSeq, regSuffixAux]
  have hrec : ∀ n, n₀ ≤ n → regSuffixSeq L β n₀ (n + 1) =
      min (L (n + 1)) (β * regSuffixSeq L β n₀ n) := fun n hn ↦ by
    have hnot1 : ¬ n + 1 < n₀ := by omega
    have hnot2 : ¬ n < n₀ := by omega
    simp only [regSuffixSeq, hnot1, hnot2, ↓reduceIte, show n + 1 - n₀ = (n - n₀) + 1 by omega,
      regSuffixAux, show n₀ + (n - n₀) + 1 = n + 1 by omega]
  have hbds : ∀ k : ℕ, 10 ≤ regSuffixSeq L β n₀ (n₀ + k) ∧
      regSuffixSeq L β n₀ (n₀ + k) ≤ L (n₀ + k) := fun k ↦ by
    induction k with
    | zero => simpa [hn₀_eq] using h10
    | succ k ih =>
      rw [show n₀ + (k + 1) = (n₀ + k) + 1 by omega, hrec (n₀ + k) (Nat.le_add_right n₀ k)]
      exact ⟨le_min (h10.trans (hL_mono (by omega))) (by nlinarith [ih.1]), min_le_left _ _⟩
  have hbds' : ∀ n, n₀ ≤ n → 10 ≤ regSuffixSeq L β n₀ n ∧ regSuffixSeq L β n₀ n ≤ L n :=
    fun n hn ↦ by simpa [Nat.add_sub_of_le hn] using hbds (n - n₀)
  have hstep_mono : ∀ n, n₀ ≤ n → regSuffixSeq L β n₀ n ≤ regSuffixSeq L β n₀ (n + 1) :=
    fun n hn ↦ by
      rw [hrec n hn]; have hb := hbds' n hn
      exact le_min (hb.2.trans (hL_mono (Nat.le_succ n))) (by nlinarith [hb.1])
  have hmono : ∀ m d : ℕ, n₀ ≤ m → regSuffixSeq L β n₀ m ≤ regSuffixSeq L β n₀ (m + d) := by
    intro m d hm; induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega]
      exact ih.trans (hstep_mono _ (by omega))
  exact ⟨hn₀_eq, hrec, hbds', fun m n hm hmn ↦ by
    simpa [Nat.add_sub_of_le hmn] using hmono m (n - m) hm⟩

private lemma tendsto_regSuffixSeq_and_nat_div_zero {L : ℕ → ℝ} {β : ℝ} (hβ : 1 < β) {n₀ : ℕ}
    (hH_rec : ∀ n, n₀ ≤ n → regSuffixSeq L β n₀ (n + 1) =
      min (L (n + 1)) (β * regSuffixSeq L β n₀ n))
    (hH10 : ∀ n, n₀ ≤ n → 10 ≤ regSuffixSeq L β n₀ n)
    (hL_lin : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ L n) :
    Tendsto (regSuffixSeq L β n₀) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / regSuffixSeq L β n₀ n) atTop (𝓝 0) := by
  have hdiv_ge : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ regSuffixSeq L β n₀ n :=
    fun C hC ↦ by
      obtain ⟨N_L, hN_L⟩ := eventually_atTop.mp (hL_lin C hC)
      let N₁ : ℕ := max (max n₀ N_L) (⌈1 / (β - 1)⌉₊ + 1)
      have hN₁_n₀ : n₀ ≤ N₁ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hHN₁_pos : 0 < regSuffixSeq L β n₀ N₁ := lt_of_lt_of_le (by norm_num) (hH10 N₁ hN₁_n₀)
      have hind : ∀ k : ℕ, min (C * ((N₁ + k : ℕ) : ℝ)) (β ^ k * regSuffixSeq L β n₀ N₁) ≤
          regSuffixSeq L β n₀ (N₁ + k) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          let m := N₁ + k
          rw [show N₁ + (k + 1) = m + 1 from Nat.add_assoc N₁ k 1, hH_rec m (by dsimp [m]; omega)]
          refine le_min ((min_le_left _ _).trans (hN_L (m + 1) (by
            have : N_L ≤ N₁ := le_trans (le_max_right _ _) (le_max_left _ _)
            dsimp [m]; omega))) ?_
          have hm_ge : (⌈1 / (β - 1)⌉₊ : ℝ) ≤ m := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _)
              (Nat.le_add_right N₁ k))
          have h1 : 1 ≤ (m : ℝ) * (β - 1) :=
            (div_le_iff₀ (sub_pos.mpr hβ)).mp ((Nat.le_ceil _).trans hm_ge)
          calc min (C * ((m + 1 : ℕ) : ℝ)) (β ^ (k + 1) * regSuffixSeq L β n₀ N₁)
              ≤ min (β * (C * (m : ℝ))) (β * (β ^ k * regSuffixSeq L β n₀ N₁)) := by
                refine min_le_min ?_ (by rw [pow_succ', mul_assoc])
                push_cast; nlinarith
            _ = β * min (C * (m : ℝ)) (β ^ k * regSuffixSeq L β n₀ N₁) :=
                (mul_min_of_nonneg _ _ (zero_lt_one.trans hβ).le).symm
            _ ≤ β * regSuffixSeq L β n₀ m :=
                mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hβ).le
      have hdom : ∀ᶠ k : ℕ in atTop,
          C * ((N₁ + k : ℕ) : ℝ) ≤ β ^ k * regSuffixSeq L β n₀ N₁ := by
        filter_upwards [(tendsto_nat_div_pow_zero hβ).eventually
          (gt_mem_nhds (show 0 < regSuffixSeq L β n₀ N₁ / (2 * C) by positivity)),
          eventually_ge_atTop (max N₁ 1)] with k hlt hk
        have hkN : ((N₁ + k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          have : (N₁ : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left N₁ 1) hk
          push_cast; linarith
        have hbk_pos : 0 < β ^ k := pow_pos (zero_lt_one.trans hβ) k
        have hmul := (div_lt_iff₀ hbk_pos).mp hlt
        have h2 := mul_lt_mul_of_pos_left hmul (show 0 < 2 * C by positivity)
        have hrhs : 2 * C * (regSuffixSeq L β n₀ N₁ / (2 * C) * β ^ k) =
            β ^ k * regSuffixSeq L β n₀ N₁ := by field_simp [hC.ne']
        rw [hrhs] at h2; nlinarith
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hdom
      filter_upwards [eventually_ge_atTop (N₁ + K₀)] with n hn
      have hinst := hind (n - N₁)
      have hmin_eq : min (C * ((N₁ + (n - N₁) : ℕ) : ℝ))
          (β ^ (n - N₁) * regSuffixSeq L β n₀ N₁) = C * ((N₁ + (n - N₁) : ℕ) : ℝ) :=
        min_eq_left (hK₀ (n - N₁) (by omega))
      rw [hmin_eq, Nat.add_sub_of_le (by omega : N₁ ≤ n)] at hinst; exact hinst
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hdiv_ge 1 one_pos, eventually_ge_atTop ⌈max M 0⌉₊] with n hn hnM
    have hm_ge : M ≤ (n : ℝ) :=
      (le_max_left M 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hnM))
    linarith
  · rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hdiv_ge (2 / δ) (by positivity), eventually_ge_atTop (max n₀ 1)] with n hCn hn
    have hHn_pos : 0 < regSuffixSeq L β n₀ n :=
      lt_of_lt_of_le (by norm_num) (hH10 n (le_trans (le_max_left _ _) hn))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right n₀ 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn_pos.le hHn_pos.le),
      div_lt_iff₀ hHn_pos]
    have h1 : (n : ℝ) < δ * ((2 / δ) * (n : ℝ)) := by
      have : δ * ((2 / δ) * (n : ℝ)) = 2 * (n : ℝ) := by field_simp [hδ.ne']
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hCn hδ.le)

/-- **Bakhtawar–Bos–Hussain super-exponential Hausdorff dimension formula**: if `Φ` is eventually
positive, `liminf (expLogRate Φ) = ⊤`, `1 ≤ b`, and `liminf (superExpLogRate Φ) = Real.log b`,
then `dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ} {b : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) (hb : 1 ≤ b)
    (hlim : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal)) :
    dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (1 / (1 + b)) := by
  refine le_antisymm
    (dimH_sameRateConsecVsSingleSet_le_of_le_liminf_superExpLogRate hΦ hB hb hlim.symm.le) ?_
  have hcont : ContinuousAt (fun β : ℝ ↦ ENNReal.ofReal (1 / (1 + β))) b :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))) ?_
  filter_upwards [self_mem_nhdsWithin] with β hbβ
  rw [Set.mem_Ioi] at hbβ
  have hβ1 : 1 < β := hb.trans_lt hbβ
  let g : ℕ → ℝ := fun m ↦ Real.log (Φ m)
  have hg_lin := eventually_linear_le_log_of_liminf_expLogRate_eq_top hΦ hB
  have hg_top : Tendsto g atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hg_lin 1, eventually_ge_atTop ⌈max M 0⌉₊] with m hm hmM
    have hm_ge : (⌈max M 0⌉₊ : ℝ) ≤ m := by exact_mod_cast hmM
    linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
  let L : ℕ → ℝ := suffixMinLog Φ
  have hL_att := suffixMinLog_attained hg_top
  have hL_mono : Monotone L := fun n₁ n₂ hn ↦ by
    obtain ⟨m, hm, hm_eq⟩ := (hL_att n₂).1
    exact ((hL_att n₁).2 m (hn.trans hm)).trans_eq hm_eq.symm
  have hL_lin : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ L n := fun C hC ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_lin C)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨m, hmn, hm_eq⟩ := (hL_att n).1
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hC.le).trans
      ((hN m (hn.trans hmn)).trans_eq hm_eq.symm)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hΦ
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hL_lin 10 (by norm_num))
  let n₀ := max (max M₀ M₁) 1
  have hn₀_pos : 1 ≤ n₀ := le_max_right _ 1
  have hLn₀_ge10 : 10 ≤ L n₀ := by
    have hn₀_r : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀_pos
    nlinarith [hM₁ n₀ (le_trans (le_max_right M₀ M₁) (le_max_left _ 1))]
  obtain ⟨_, hH_rec, hH_bds, hH_mono⟩ := regSuffixSeq_props hL_mono hβ1 hLn₀_ge10
  have hH_step : ∀ n, n₀ ≤ n → regSuffixSeq L β n₀ (n + 1) ≤ β * regSuffixSeq L β n₀ n :=
    fun n hn ↦ by rw [hH_rec n hn]; exact min_le_right _ _
  obtain ⟨hH_top, hH_lin⟩ := tendsto_regSuffixSeq_and_nat_div_zero hβ1 hH_rec
    (fun n hn ↦ (hH_bds n hn).1) hL_lin
  have hfreq_HL : ∃ᶠ n : ℕ in atTop, regSuffixSeq L β n₀ n = L n := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.mp hnot
    let N := max N_ev n₀
    have hN_n₀ : n₀ ≤ N := le_max_right N_ev n₀
    have hexp_eq : ∀ d : ℕ, regSuffixSeq L β n₀ (N + d) = β ^ d * regSuffixSeq L β n₀ N := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        have hlt : regSuffixSeq L β n₀ (N + d + 1) < L (N + d + 1) :=
          lt_of_le_of_ne (hH_bds (N + d + 1) (by omega)).2 (hN_ev (N + d + 1) (by omega))
        have hrec_d := hH_rec (N + d) (by omega)
        have hmin_r : min (L (N + d + 1)) (β * regSuffixSeq L β n₀ (N + d)) =
            β * regSuffixSeq L β n₀ (N + d) := by
          rcases min_cases (L (N + d + 1)) (β * regSuffixSeq L β n₀ (N + d)) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [← hrec_d] at heq; exact absurd heq hlt.ne
          · exact heq
        rw [show N + (d + 1) = (N + d) + 1 by omega, hrec_d, hmin_r, ih, pow_succ']; ring
    let β₁ : ℝ := (b + β) / 2
    have hβ₁_gt : b < β₁ := by dsimp [β₁]; linarith
    have hβ₁_lt : β₁ < β := by dsimp [β₁]; linarith
    have hβ₁_pos : 0 < β₁ := (zero_lt_one.trans_le hb).trans hβ₁_gt
    have hlim_lt : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop <
        (Real.log β₁ : EReal) :=
      hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans_le hb) hβ₁_gt))
    have hfreq_Φ : ∃ᶠ n : ℕ in atTop, L n ≤ β₁ ^ n :=
      ((frequently_le_exp_rpow_of_liminf_superExpLogRate_lt hβ₁_pos hlim_lt).and_eventually
        hΦ).mono fun n ⟨hΦn, hpos⟩ ↦ by
          rw [Real.rpow_natCast] at hΦn
          exact ((hL_att n).2 n le_rfl).trans
            ((Real.log_le_log hpos hΦn).trans_eq (Real.log_exp _))
    have hHN_pos : 0 < regSuffixSeq L β n₀ N := lt_of_lt_of_le (by norm_num) (hH_bds N hN_n₀).1
    have hβ_pos : 0 < β := zero_lt_one.trans hβ1
    have hev_dom : ∀ᶠ n : ℕ in atTop, β₁ ^ n < L n := by
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
          ((one_lt_div hβ₁_pos).mpr hβ₁_lt)).eventually_gt_atTop (β ^ N / regSuffixSeq L β n₀ N),
        eventually_ge_atTop N] with n hdom hnN
      have hmul := mul_lt_mul_of_pos_right hdom (mul_pos (pow_pos hβ₁_pos n) hHN_pos)
      have h1 : β ^ N / regSuffixSeq L β n₀ N * (β₁ ^ n * regSuffixSeq L β n₀ N) =
          β ^ N * β₁ ^ n := by field_simp [hHN_pos.ne']
      have h2 : (β / β₁) ^ n * (β₁ ^ n * regSuffixSeq L β n₀ N) =
          β ^ n * regSuffixSeq L β n₀ N := by
        rw [div_pow]; field_simp [(pow_ne_zero n hβ₁_pos.ne')]
      rw [h1, h2, show β ^ n * regSuffixSeq L β n₀ N =
        β ^ N * (β ^ (n - N) * regSuffixSeq L β n₀ N) by
          conv_lhs => rw [← Nat.add_sub_of_le hnN, pow_add, mul_assoc]] at hmul
      have hlt1 := lt_of_mul_lt_mul_left hmul (pow_pos hβ_pos N).le
      have hHex : regSuffixSeq L β n₀ n = β ^ (n - N) * regSuffixSeq L β n₀ N := by
        simpa [Nat.add_sub_of_le hnN] using hexp_eq (n - N)
      exact hlt1.trans_le (hHex ▸ (hH_bds n (hN_n₀.trans hnN)).2)
    obtain ⟨n, hle, hlt⟩ := (hfreq_Φ.and_eventually hev_dom).exists; linarith
  have hfreq_Hg : ∃ᶠ m : ℕ in atTop, regSuffixSeq L β n₀ m = g m := by
    rw [frequently_atTop] at hfreq_HL ⊢; intro M
    obtain ⟨n, hn, hHn⟩ := hfreq_HL (max M n₀)
    have hn_n₀ : n₀ ≤ n := le_trans (le_max_right M n₀) hn
    obtain ⟨m, hnm, hgm⟩ := (hL_att n).1
    exact ⟨m, (le_max_left M n₀).trans (hn.trans hnm), le_antisymm
      ((hH_bds m (hn_n₀.trans hnm)).2.trans ((hL_att m).2 m le_rfl))
      ((hgm.symm.trans hHn.symm).trans_le (hH_mono n m hn_n₀ hnm))⟩
  have h10_all : ∀ m, n₀ ≤ m → 10 ≤ regSuffixSeq L β n₀ m := fun m hm ↦ (hH_bds m hm).1
  have hsub : cfBandSet (superExpBandSeq (regSuffixSeq L β n₀)) 2 ⊆
      sameRateConsecVsSingleSet Φ := fun x hx ↦ by
    rw [mem_sameRateConsecVsSingleSet_iff]
    refine ⟨(mem_cfBandSet_iff.mp hx).1, ?_, ?_⟩
    · refine (hfreq_Hg.and_eventually (eventually_ge_atTop (n₀ + 1))).mono fun n ⟨hHn, hn⟩ ↦ ?_
      have hn_M₀ : M₀ ≤ n :=
        le_trans (le_max_left M₀ M₁) (le_trans (le_max_left _ 1) (by omega : n₀ ≤ n))
      have hd := (mem_cfBandSet_superExpBandSeq_digit_bounds hn₀_pos h10_all hx hn).2
      rwa [hHn, Real.exp_log (hM₀ n hn_M₀)] at hd
    · filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
      have hn_M₀ : M₀ ≤ n :=
        le_trans (le_max_left M₀ M₁) (le_trans (le_max_left _ 1) (by omega : n₀ ≤ n))
      have hd := (mem_cfBandSet_superExpBandSeq_digit_bounds hn₀_pos h10_all hx hn).1
      have hHg : regSuffixSeq L β n₀ n ≤ g n :=
        (hH_bds n (by omega)).2.trans ((hL_att n).2 n le_rfl)
      exact hd.trans_le ((Real.exp_le_exp.mpr hHg).trans_eq (Real.exp_log (hM₀ n hn_M₀)))
  exact (le_dimH_cfBandSet_superExpBandSeq hβ1 hn₀_pos h10_all hH_step hH_top hH_lin).trans
    (dimH_mono hsub)

/-- Zero Hausdorff dimension of `sameRateConsecVsSingleSet Φ` when `liminf (expLogRate Φ) = ⊤` and
`liminf (superExpLogRate Φ) = ⊤` ($B = \infty$, $b = \infty$). -/
theorem dimH_sameRateConsecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤)
    (hb : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤) :
    dimH (sameRateConsecVsSingleSet Φ) = 0 := by
  rw [sameRateConsecVsSingleSet_def]
  exact nonpos_iff_eq_zero.mp <|
    (dimH_mono (consecVsSingleSet_subset_consecProductSet Φ Φ)).trans_eq
      (dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ hB hb)

/-- **Super-exponential Hausdorff dimension of `consecVsSingleSet Φ₁ Φ₂`** (`EReal`-`liminf` form,
covering both finite $b_2 > b_1 \ge 1$ and $b_2 = \infty$). -/
theorem dimH_consecVsSingleSet_of_lt_liminf_superExpLogRate {Φ₁ Φ₂ : ℕ → ℝ} {b₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hB₂ : Filter.liminf (fun n ↦ (expLogRate Φ₂ n : EReal)) atTop = ⊤) (hb₁ : 1 ≤ b₁)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (hlt₂ : (Real.log b₁ : EReal) <
      Filter.liminf (fun n ↦ (superExpLogRate Φ₂ n : EReal)) atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)) := by
  refine le_antisymm
    (dimH_consecVsSingleSet_le_of_le_liminf_superExpLogRate hΦ₁ hB₁ hb₁ hlim₁.symm.le) ?_
  have hΦ₂_gt1 := eventually_one_lt_of_liminf_expLogRate_eq_top hΦ₂ hB₂
  obtain ⟨δ, hδ, hlt_δ⟩ := exists_pos_add_lt_of_coe_lt_ereal hlt₂
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans_le hb₁
  let b_up : ℝ := b₁ * Real.exp (2 * δ)
  have hb_up_gt : b₁ < b_up := by
    calc b₁ = b₁ * 1 := (mul_one b₁).symm
      _ < b₁ * Real.exp (2 * δ) :=
        mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (by linarith)) hb₁_pos
  have hb_up_pos : 0 < b_up := hb₁_pos.trans hb_up_gt
  have hlog_up : Real.log b_up = Real.log b₁ + 2 * δ := by
    dsimp [b_up]; rw [Real.log_mul hb₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hev₂ : ∀ᶠ n : ℕ in atTop, Real.exp (b_up ^ n) ≤ Φ₂ n :=
    (eventually_exp_rpow_le_of_lt_liminf_superExpLogRate hΦ₂_gt1 hb_up_pos
      (hlog_up.symm ▸ hlt_δ)).mono fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  have hcont : ContinuousAt (fun b' : ℝ ↦ ENNReal.ofReal (1 / (1 + b'))) b₁ :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b₁))) ?_
  filter_upwards [Ioo_mem_nhdsGT hb_up_gt] with b' ⟨hb'₁, hb'_up⟩
  have hb'_gt1 : 1 < b' := hb₁.trans_lt hb'₁
  have hb'_pos : 0 < b' := zero_lt_one.trans hb'_gt1
  have hlim_lt : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop <
      (Real.log b' : EReal) :=
    hlim₁.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hb₁_pos hb'₁))
  have hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ Real.exp (b' ^ n) :=
    (frequently_le_exp_rpow_of_liminf_superExpLogRate_lt hb'_pos hlim_lt).mono
      fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
  obtain ⟨s, hdim_s, hev_s⟩ := exists_pow_band_subset hb'_gt1
  have hsub : cfBandSet s 2 ⊆ consecVsSingleSet Φ₁ Φ₂ := fun x hx ↦ by
    rw [mem_consecVsSingleSet_iff]
    refine ⟨(mem_cfBandSet_iff.mp hx).1,
      (hfreq₁.and_eventually hev_s).mono fun n ⟨h1, hs_n⟩ ↦ h1.trans (hs_n x hx).2, ?_⟩
    filter_upwards [hev_s, hev₂] with n hs_n h2
    exact (hs_n x hx).1.trans_le
      ((Real.exp_le_exp.mpr (pow_le_pow_left₀ hb'_pos.le hb'_up.le n)).trans h2)
  exact hdim_s.trans (dimH_mono hsub)

/-- **Super-exponential Hausdorff dimension of `consecVsSingleSet Φ₁ Φ₂`** (finite-$b_2$ `Tendsto`
form, $1 \le b_1 < b_2$). -/
theorem dimH_consecVsSingleSet_of_superExpLogRate_lt {Φ₁ Φ₂ : ℕ → ℝ} {b₁ b₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hB₂ : Filter.liminf (fun n ↦ (expLogRate Φ₂ n : EReal)) atTop = ⊤)
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ < b₂)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)) := by
  have hlim₂ := (EReal.tendsto_coe.mpr htend₂).liminf_eq
  exact dimH_consecVsSingleSet_of_lt_liminf_superExpLogRate hΦ₁ hΦ₂ hB₁ hB₂ hb₁ hlim₁
    (hlim₂ ▸ EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans_le hb₁) hb₁₂))

/-- **Super-exponential Hausdorff dimension of `consecVsSingleSet Φ₁ Φ₂`** ($b_2 = \infty$ form). -/
theorem dimH_consecVsSingleSet_of_liminf_superExpLogRate_eq_top_right {Φ₁ Φ₂ : ℕ → ℝ} {b₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hB₂ : Filter.liminf (fun n ↦ (expLogRate Φ₂ n : EReal)) atTop = ⊤) (hb₁ : 1 ≤ b₁)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (htop₂ : Filter.liminf (fun n ↦ (superExpLogRate Φ₂ n : EReal)) atTop = ⊤) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)) :=
  dimH_consecVsSingleSet_of_lt_liminf_superExpLogRate hΦ₁ hΦ₂ hB₁ hB₂ hb₁ hlim₁
    (htop₂ ▸ EReal.coe_lt_top (Real.log b₁))

/-- Zero Hausdorff dimension of `consecVsSingleSet Φ₁ Φ₂` when `Φ₁` is eventually positive,
`liminf (expLogRate Φ₁) = ⊤`, and `liminf (superExpLogRate Φ₁) = ⊤` ($B_1 = \infty$,
$b_1 = \infty$). -/
theorem dimH_consecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top {Φ₁ : ℕ → ℝ} (Φ₂ : ℕ → ℝ)
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hb₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = 0 :=
  nonpos_iff_eq_zero.mp <| (dimH_mono (consecVsSingleSet_subset_consecProductSet Φ₁ Φ₂)).trans_eq
    (dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ₁ hB₁ hb₁)

private lemma tendsto_exp_sq_div_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2) / (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [eventually_ge_atTop (max ⌈max M 1⌉₊ 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ 1) hn
  have hnM : max M 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ 1) hn)
  have hexp : (n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((n : ℝ) ^ 2)]
  have hdiv : (n : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) / (n : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; simpa [sq] using hexp
  exact (le_max_left M 1).trans (hnM.trans hdiv)

/-- Concrete doubly super-exponential **empty** witness for the $B_1 = B_2 = \infty$,
$b_1 = b_2 = \infty$ regime. -/
theorem consecVsSingleSet_doubleExp_empty :
    let Φ₁ : ℕ → ℝ := fun n ↦ Real.exp (3 * Real.exp ((n : ℝ) ^ 2))
    let Φ₂ : ℕ → ℝ := fun n ↦ Real.exp (Real.exp ((n : ℝ) ^ 2))
    (∀ n, 1 ≤ Φ₁ n ∧ 1 ≤ Φ₂ n) ∧
      Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ ∧
      Tendsto (expLogRate Φ₂) atTop atTop ∧
      Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤ ∧
      Tendsto (superExpLogRate Φ₂) atTop atTop ∧
      consecVsSingleSet Φ₁ Φ₂ = ∅ := by
  dsimp only
  let Φ₁ : ℕ → ℝ := fun n ↦ Real.exp (3 * Real.exp ((n : ℝ) ^ 2))
  let Φ₂ : ℕ → ℝ := fun n ↦ Real.exp (Real.exp ((n : ℝ) ^ 2))
  have hge1 : ∀ n, 1 ≤ Φ₁ n ∧ 1 ≤ Φ₂ n := fun _ ↦
    ⟨Real.one_le_exp (by positivity), Real.one_le_exp (by positivity)⟩
  have hexp₂ : Tendsto (expLogRate Φ₂) atTop atTop :=
    tendsto_exp_sq_div_nat_atTop.congr fun n ↦ by rw [expLogRate_def, Real.log_exp]
  have hexp₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ := by
    refine (EReal.tendsto_coe_nhds_top_iff.mpr ?_).liminf_eq
    exact (tendsto_exp_sq_div_nat_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).congr
      fun n ↦ by rw [expLogRate_def, Real.log_exp, mul_div_assoc]
  have hsup₂ : Tendsto (superExpLogRate Φ₂) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [superExpLogRate_def, Real.log_exp, Real.log_exp, sq, mul_div_cancel_right₀ _ hn0]
  have hsup₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤ := by
    refine (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_atTop_mono' atTop ?_ hsup₂)).liminf_eq
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [superExpLogRate_def, superExpLogRate_def]
    dsimp only [Φ₁, Φ₂]
    rw [Real.log_exp (3 * Real.exp ((n : ℝ) ^ 2)), Real.log_exp (Real.exp ((n : ℝ) ^ 2))]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos ((n : ℝ) ^ 2)]))
      (Nat.cast_nonneg n)
  have hemp : consecVsSingleSet Φ₁ Φ₂ = ∅ := by
    refine consecVsSingleSet_eq_empty_of_eventually_mul_le ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [Φ₁, Φ₂]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hexp_le : Real.exp (((n - 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp ((n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) 2)
    linarith [Real.exp_pos ((n : ℝ) ^ 2)]
  exact ⟨hge1, hexp₁, hexp₂, hsup₁, hsup₂, hemp⟩

/-- Concrete doubly super-exponential **nonempty** witness with Hausdorff dimension `0` for the
$B_1 = B_2 = \infty$, $b_1 = b_2 = \infty$ regime. -/
theorem consecVsSingleSet_doubleExp_nonempty_and_dimH_zero :
    let Φ : ℕ → ℝ := fun n ↦ Real.exp (Real.exp ((n : ℝ) ^ 2))
    (∀ n, 1 ≤ Φ n) ∧
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ ∧
      Tendsto (expLogRate Φ) atTop atTop ∧
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤ ∧
      Tendsto (superExpLogRate Φ) atTop atTop ∧
      (consecVsSingleSet Φ Φ).Nonempty ∧
      dimH (consecVsSingleSet Φ Φ) = 0 := by
  dsimp only
  let Φ : ℕ → ℝ := fun n ↦ Real.exp (Real.exp ((n : ℝ) ^ 2))
  obtain ⟨hge, _, hexp, _, hsup, _⟩ := consecVsSingleSet_doubleExp_empty
  have hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.mpr hexp).liminf_eq
  have hb : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.mpr hsup).liminf_eq
  let a : ℕ → ℕ := fun k ↦ max 1 ⌊(1 / 2 : ℝ) * Φ (k - 1)⌋₊
  have ha1 : ∀ k, 1 ≤ k → 1 ≤ a k := fun _ _ ↦ le_max_left 1 _
  let x₀ : ℝ := infEvalInt 0 a
  have hx₀_mem : x₀ ∈ consecVsSingleSet Φ Φ := by
    rw [mem_consecVsSingleSet_iff]
    have hx01 : x₀ ∈ Set.Ico (0 : ℝ) 1 := Ioo_subset_Ico_self
      (openCylinder_subset_Ioo_zero_one (fun j hj _ ↦ ha1 j hj)
        (infEvalInt_zero_mem_openCylinder ha1 0))
    have hΦ_ge36 : ∀ m : ℕ, 3 ≤ m → 36 ≤ Φ m := fun m hm ↦ by
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hsq : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact thirty_six_le_exp_of_ten_le (by linarith [Real.add_one_le_exp ((m : ℝ) ^ 2)])
    have ha_bounds : ∀ m : ℕ, 3 ≤ m →
        (1 / 2 : ℝ) * Φ m - 1 ≤ (a (m + 1) : ℝ) ∧ (a (m + 1) : ℝ) ≤ (1 / 2 : ℝ) * Φ m :=
      fun m hm ↦ by
        have h36 := hΦ_ge36 m hm
        have heq : a (m + 1) = ⌊(1 / 2 : ℝ) * Φ m⌋₊ := by
          dsimp [a]; exact max_eq_right (Nat.le_floor (by push_cast; linarith))
        rw [heq]; exact ⟨(Nat.sub_one_lt_floor _).le, Nat.floor_le (by positivity)⟩
    refine ⟨hx01, (eventually_ge_atTop 4).frequently.mono fun n hn ↦ ?_, ?_⟩
    · rw [cfDigit_infEvalInt_zero ha1 (by omega), cfDigit_infEvalInt_zero ha1 (by omega)]
      have hprev := (ha_bounds (n - 1) (by omega)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
      have hcurr := (ha_bounds n (by omega)).1
      have hΦprev := hΦ_ge36 (n - 1) (by omega)
      have hΦcurr := hΦ_ge36 n (by omega)
      have hmul : (17 : ℝ) * ((1 / 2 : ℝ) * Φ n - 1) ≤ (a n : ℝ) * (a (n + 1) : ℝ) :=
        mul_le_mul (by linarith) hcurr (by linarith) (by positivity)
      linarith
    · filter_upwards [eventually_ge_atTop 3] with n hn
      rw [cfDigit_infEvalInt_zero ha1 (by omega)]
      linarith [(ha_bounds n hn).2, Real.exp_pos (Real.exp ((n : ℝ) ^ 2))]
  exact ⟨fun n ↦ (hge n).2, hB, hexp, hb, hsup, ⟨x₀, hx₀_mem⟩,
    dimH_consecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top Φ
      (Eventually.of_forall fun _ ↦ Real.exp_pos _) hB hb⟩

/-- Exponential logarithmic growth rate of `fun n ↦ Real.exp (b₁ ^ n)` (`1 < b₁`). -/
theorem liminf_expLogRate_exp_pow_eq_top {b₁ : ℝ} (hb₁ : 1 < b₁) :
    Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop atTop ∧
      Filter.liminf (fun n ↦ (expLogRate (fun k ↦ Real.exp (b₁ ^ k)) n : EReal)) atTop = ⊤ := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hdiv_zero := tendsto_nat_div_pow_zero hb₁
  have htend : Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
    filter_upwards [hdiv_zero.eventually (gt_mem_nhds (inv_pos.mpr hB_pos)),
      eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hbn_pos : 0 < b₁ ^ n := pow_pos hb₁_pos n
    rw [expLogRate_def, Real.log_exp, le_div_iff₀ hn_pos]
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hbn_pos).mp hlt) hB_pos
    have hrhs : B * (B⁻¹ * b₁ ^ n) = b₁ ^ n := by field_simp [hB_pos.ne']
    rw [hrhs] at h1
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1) hn_pos.le).trans h1.le
  exact ⟨htend, (EReal.tendsto_coe_nhds_top_iff.mpr htend).liminf_eq⟩

/-- Super-exponential double-logarithmic growth rate of `fun n ↦ Real.exp (b₁ ^ n)` (`0 < b₁`). -/
theorem tendsto_superExpLogRate_exp_pow {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (superExpLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop (𝓝 (Real.log b₁)) ∧
      Filter.liminf (fun n ↦ (superExpLogRate (fun k ↦ Real.exp (b₁ ^ k)) n : EReal)) atTop =
        (Real.log b₁ : EReal) := by
  have htend : Tendsto (superExpLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop (𝓝 (Real.log b₁)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log (b₁ ^ n) = (n : ℝ) * Real.log b₁ := by
      rw [← Real.rpow_natCast, Real.log_rpow hb₁]
    rw [superExpLogRate_def, Real.log_exp, hlog, mul_div_cancel_left₀ _ hn0]
  exact ⟨htend, (EReal.tendsto_coe.mpr htend).liminf_eq⟩

/-- **Hausdorff dimension of the super-exponential boundary set `boundarySuperExpSetOne b₁`**
($\dim_H P_1 = \frac{1}{1 + b_1}$ for `1 < b₁`). -/
theorem dimH_boundarySuperExpSetOne {b₁ : ℝ} (hb₁ : 1 < b₁) :
    dimH (boundarySuperExpSetOne b₁) = ENNReal.ofReal (1 / (1 + b₁)) := by
  rw [show boundarySuperExpSetOne b₁ = sameRateConsecVsSingleSet (fun n ↦ Real.exp (b₁ ^ n)) by
    rw [boundarySuperExpSetOne_def, sameRateConsecVsSingleSet_def]]
  exact dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq_top
    (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    (liminf_expLogRate_exp_pow_eq_top hb₁).2 hb₁.le
    (tendsto_superExpLogRate_exp_pow (zero_lt_one.trans hb₁)).2

/-- Exponential logarithmic growth rates for `boundarySuperExpSetTwo b₁` (`1 < b₁`). -/
theorem liminf_expLogRate_boundarySuperExpTwo_eq_top {b₁ : ℝ} (hb₁ : 1 < b₁) :
    Filter.liminf (fun n ↦ (expLogRate (fun k ↦ Real.exp (5 * b₁ ^ k)) n : EReal)) atTop = ⊤ ∧
      Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ (n - 1))) atTop atTop := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hbase := (liminf_expLogRate_exp_pow_eq_top hb₁).1
  have htend₁ : Tendsto (expLogRate fun n ↦ Real.exp (5 * b₁ ^ n)) atTop atTop :=
    (hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 5)).congr fun n ↦ by
      rw [expLogRate_def, expLogRate_def, Real.log_exp, Real.log_exp, mul_div_assoc]
  have htend₂ : Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ (n - 1))) atTop atTop := by
    refine (hbase.const_mul_atTop (inv_pos.mpr hb₁_pos)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow : b₁ ^ n = b₁ * b₁ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [expLogRate_def, expLogRate_def, Real.log_exp, Real.log_exp, hpow]; field_simp [hb₁_pos.ne']
  exact ⟨(EReal.tendsto_coe_nhds_top_iff.mpr htend₁).liminf_eq, htend₂⟩

/-- Super-exponential double-logarithmic growth rates for `boundarySuperExpSetTwo b₁`
(`0 < b₁`). -/
theorem tendsto_superExpLogRate_boundarySuperExpTwo {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (superExpLogRate fun n ↦ Real.exp (5 * b₁ ^ n)) atTop (𝓝 (Real.log b₁)) ∧
      Tendsto (superExpLogRate fun n ↦ Real.exp (b₁ ^ (n - 1))) atTop (𝓝 (Real.log b₁)) := by
  refine ⟨?_, ?_⟩
  · have hadd : Tendsto (fun n : ℕ ↦ Real.log 5 / (n : ℝ) + Real.log b₁) atTop
        (𝓝 (0 + Real.log b₁)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log (b₁ ^ n) = (n : ℝ) * Real.log b₁ := by
      rw [← Real.rpow_natCast, Real.log_rpow hb₁]
    rw [superExpLogRate_def, Real.log_exp, Real.log_mul (by norm_num) (pow_pos hb₁ n).ne', hlog,
      add_div, mul_div_cancel_left₀ _ hn0]
  · have hsub : Tendsto (fun n : ℕ ↦ Real.log b₁ - Real.log b₁ / (n : ℝ)) atTop
        (𝓝 (Real.log b₁ - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log (b₁ ^ (n - 1)) = ((n - 1 : ℕ) : ℝ) * Real.log b₁ := by
      rw [← Real.rpow_natCast, Real.log_rpow hb₁]
    rw [superExpLogRate_def, Real.log_exp, hlog, Nat.cast_sub hn]; field_simp [hn0]; push_cast; ring

end SuperExpConsecVsSingle

end Papers.arxiv_2208_09091
