module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.ContinuousOn
import Papers.arxiv_2205_14390.Defs
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Sampling, Piecewise-Linear Interpolation, and Gaussian Tails (`arXiv:2205.14390v1`)

This module formalizes the uniform sampling operator, piecewise-linear interpolation operator,
Rolle-based sampling approximation bounds, and independent centered Gaussian sample tail
identities for *Topological phase estimation method for reparameterized periodic functions* by
Thomas Bonis, Frédéric Chazal, Bertrand Michel, and Wojciech Reise (`arXiv:2205.14390v1`), proved
under standard Lean axioms:

- Sample count $M = \lfloor \omega \rfloor$ (`sampleCount`), uniform sampling operator $L(h)$
  (`sampleOp`), piecewise-linear interpolation operator $F(a)$ (`piecewiseLinearInterp`), and
  their composition $T = F \circ L$ (`sampleInterpOp`), together with exact subinterval affine
  formulas, knot evaluation, global continuity, cellwise monotonicity, and $L^\infty$ stability.
- Exact two-step Rolle bound for linear interpolation on an interval (`abs_linear_interp_sub_le`),
  uniform sampling error bound on $[0, M / \omega]$ (`abs_sampleInterpOp_sub_le`), supremum norms
  of iterated derivatives of $1$-periodic signals (`supNormDeriv`) and reparametrizations on
  $[0, 1]$ (`supNormDerivIcc`), the composite constant $C_{f, \gamma}$ (`samplingConst`), and the
  composite sampling approximation bounds (`abs_sampleInterpOp_comp_sub_le`,
  `sampling_stability_bound`, `abs_sampleInterpOp_comp_sub_le_samplingConst`).
- Product measure for independent identically distributed centered Gaussian sample noise
  (`iidGaussianSampleMeasure`) and exact coordinatewise supremum tail probability identities in
  terms of the standard normal cumulative distribution function (`gaussianReal_abs_le_eq`,
  `iidGaussianSampleMeasure_abs_le_eq`).
-/

public section

namespace Papers.arxiv_2205_14390

open MeasureTheory ProbabilityTheory

/-! ### Uniform sampling operator and piecewise-linear interpolation -/

/-- Uniform sample count $M = \lfloor \omega \rfloor \in \mathbb{N}$ at sampling rate
$\omega \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def sampleCount (ω : ℝ) : ℕ :=
  ⌊ω⌋₊

/-- Definitional formula for `sampleCount`. -/
lemma sampleCount_def (ω : ℝ) : sampleCount ω = ⌊ω⌋₊ := by
  rfl

/-- For $\omega \ge 0$, the cast of `sampleCount ω` does not exceed $\omega$. -/
lemma sampleCount_cast_le {ω : ℝ} (hω : 0 ≤ ω) : (sampleCount ω : ℝ) ≤ ω :=
  Nat.floor_le hω

/-- For $\omega > 0$, the right endpoint $M / \omega$ of the sampled domain satisfies
$M / \omega \le 1$. -/
lemma sampleCount_div_le_one {ω : ℝ} (hω : 0 < ω) : (sampleCount ω : ℝ) / ω ≤ 1 :=
  (div_le_one hω).mpr (Nat.floor_le hω.le)

/-- Nonnegativity of `(sampleCount ω : ℝ) / ω` for $\omega > 0$. -/
lemma sampleCount_div_nonneg {ω : ℝ} (hω : 0 < ω) : 0 ≤ (sampleCount ω : ℝ) / ω :=
  div_nonneg (Nat.cast_nonneg _) hω.le

/-- When $\omega \ge 1$, the sample count satisfies $1 \le M$. -/
lemma one_le_sampleCount {ω : ℝ} (hω : 1 ≤ ω) : 1 ≤ sampleCount ω :=
  Nat.le_floor (by simpa using hω)

/-- Uniform sampling operator $L(h) = (h(m / \omega))_{m = 0}^M$ evaluating $h : \mathbb{R} \to
\mathbb{R}$ at the grid points $m / \omega$ for $m \in \{0, \dots, \lfloor \omega \rfloor\}$. -/
@[nolint defsWithUnderscore]
noncomputable def sampleOp (ω : ℝ) (h : ℝ → ℝ) (m : Fin (sampleCount ω + 1)) : ℝ :=
  h ((m.1 : ℝ) / ω)

/-- Pointwise evaluation of `sampleOp`. -/
@[simp, grind =]
lemma sampleOp_apply (ω : ℝ) (h : ℝ → ℝ) (m : Fin (sampleCount ω + 1)) :
    sampleOp ω h m = h ((m.1 : ℝ) / ω) := by
  rfl

/-- Unapplied definitional formula for `sampleOp`. -/
lemma sampleOp_def (ω : ℝ) (h : ℝ → ℝ) :
    sampleOp ω h = fun m ↦ h ((m.1 : ℝ) / ω) := by
  rfl

/-- Piecewise-linear interpolation $F(a) : \mathbb{R} \to \mathbb{R}$ of a sample vector
$a : \mathrm{Fin}(M + 1) \to \mathbb{R}$ at grid spacing $1 / \omega$, clamped constantly outside
$[0, M / \omega]$ (and constant $a_0$ when $\omega \le 0$ or $M = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseLinearInterp (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (t : ℝ) : ℝ :=
  if hω : ω ≤ 0 then a 0
  else if ht₀ : t ≤ 0 then a 0
  else if htM : (M : ℝ) / ω ≤ t then a (Fin.last M)
  else
    let m : Fin M := ⟨⌊ω * t⌋₊,
      (Nat.floor_lt (mul_nonneg (not_le.mp hω).le (not_le.mp ht₀).le)).mpr
        ((lt_div_iff₀' (not_le.mp hω)).mp (not_le.mp htM))⟩
    a m.succ * (ω * t - (m.1 : ℝ)) + a m.castSucc * (((m.1 : ℝ) + 1) - ω * t)

/-- Unapplied definitional formula for `piecewiseLinearInterp`. -/
lemma piecewiseLinearInterp_def (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) :
    piecewiseLinearInterp ω a = fun t ↦
      if hω : ω ≤ 0 then a 0
      else if ht₀ : t ≤ 0 then a 0
      else if htM : (M : ℝ) / ω ≤ t then a (Fin.last M)
      else
        let m : Fin M := ⟨⌊ω * t⌋₊,
          (Nat.floor_lt (mul_nonneg (not_le.mp hω).le (not_le.mp ht₀).le)).mpr
            ((lt_div_iff₀' (not_le.mp hω)).mp (not_le.mp htM))⟩
        a m.succ * (ω * t - (m.1 : ℝ)) + a m.castSucc * (((m.1 : ℝ) + 1) - ω * t) := by
  rfl

/-- When $\omega \le 0$, `piecewiseLinearInterp ω a` is the constant function $a_0$. -/
lemma piecewiseLinearInterp_of_nonpos {ω : ℝ} (hω : ω ≤ 0) {M : ℕ}
    (a : Fin (M + 1) → ℝ) (t : ℝ) :
    piecewiseLinearInterp ω a t = a 0 := by
  rw [piecewiseLinearInterp, dite_eq_left_iff.mpr fun h ↦ absurd hω h]

/-- When $t \le 0$, `piecewiseLinearInterp ω a t = a 0`. -/
lemma piecewiseLinearInterp_of_le_zero (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    piecewiseLinearInterp ω a t = a 0 := by
  unfold piecewiseLinearInterp
  split_ifs <;> rfl

/-- When $\omega > 0$ and $M / \omega \le t$, `piecewiseLinearInterp ω a t = a (Fin.last M)`. -/
lemma piecewiseLinearInterp_of_div_le {ω : ℝ} (hω : 0 < ω) {M : ℕ} (a : Fin (M + 1) → ℝ)
    {t : ℝ} (ht : (M : ℝ) / ω ≤ t) :
    piecewiseLinearInterp ω a t = a (Fin.last M) := by
  have hω_not : ¬ ω ≤ 0 := not_le.mpr hω
  by_cases ht₀ : t ≤ 0
  · have hM_le : (M : ℝ) / ω ≤ 0 := ht.trans ht₀
    have hM_nonneg : 0 ≤ (M : ℝ) / ω := div_nonneg (Nat.cast_nonneg M) hω.le
    have hM_zero : M = 0 := by
      have hdiv : (M : ℝ) / ω = 0 := le_antisymm hM_le hM_nonneg
      have hcast : (M : ℝ) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hω.ne'
      exact Nat.cast_eq_zero.mp hcast
    subst hM_zero
    rw [piecewiseLinearInterp_of_le_zero ω a ht₀]
    rfl
  · unfold piecewiseLinearInterp
    split_ifs
    rfl

/-- When $M = 0$, `piecewiseLinearInterp ω a` is identically equal to $a_0$. -/
@[simp]
lemma piecewiseLinearInterp_zero_cells (ω : ℝ) (a : Fin 1 → ℝ) (t : ℝ) :
    piecewiseLinearInterp ω a t = a 0 := by
  by_cases hω : ω ≤ 0
  · exact piecewiseLinearInterp_of_nonpos hω a t
  · push Not at hω
    by_cases ht : t ≤ 0
    · exact piecewiseLinearInterp_of_le_zero ω a ht
    · push Not at ht
      have hdiv : ((0 : ℕ) : ℝ) / ω ≤ t := by simpa using ht.le
      simpa using piecewiseLinearInterp_of_div_le hω a hdiv

/-- Exact affine formula for `piecewiseLinearInterp` on each closed cell
$[m / \omega, (m + 1) / \omega]$. -/
theorem piecewiseLinearInterp_eq_on_Icc {ω : ℝ} (hω : 0 < ω) {M : ℕ} (a : Fin (M + 1) → ℝ)
    (m : Fin M) {t : ℝ} (ht : t ∈ Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) :
    piecewiseLinearInterp ω a t =
      a m.succ * (ω * t - (m.1 : ℝ)) + a m.castSucc * (((m.1 : ℝ) + 1) - ω * t) := by
  have hm_le : (m.1 : ℝ) ≤ ω * t := (div_le_iff₀' hω).mp ht.1
  have hle_m1 : ω * t ≤ (m.1 : ℝ) + 1 := (le_div_iff₀' hω).mp ht.2
  have hω_not : ¬ ω ≤ 0 := not_le.mpr hω
  by_cases ht₀ : t ≤ 0
  · have hωt_nonpos : ω * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hω.le ht₀
    have hm_nonneg : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
    have hm_zero_cast : (m.1 : ℝ) = 0 := le_antisymm (hm_le.trans hωt_nonpos) hm_nonneg
    have hm_zero : m.1 = 0 := Nat.cast_eq_zero.mp hm_zero_cast
    have hωt_zero : ω * t = 0 := le_antisymm hωt_nonpos (hm_zero_cast ▸ hm_le)
    have hcast_eq : m.castSucc = 0 := Fin.ext hm_zero
    rw [piecewiseLinearInterp_of_le_zero ω a ht₀, hωt_zero, hm_zero_cast, hcast_eq]
    ring
  · by_cases htM : (M : ℝ) / ω ≤ t
    · have hM_le_wt : (M : ℝ) ≤ ω * t := (div_le_iff₀' hω).mp htM
      have hm1_le_M : m.1 + 1 ≤ M := m.2
      have hm1_cast : ((m.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hm1_le_M
      have hwt_eq : ω * t = (m.1 : ℝ) + 1 := le_antisymm hle_m1 (hm1_cast.trans hM_le_wt)
      have hM_eq_cast : (M : ℝ) = (m.1 : ℝ) + 1 := le_antisymm (hM_le_wt.trans hle_m1) hm1_cast
      have hM_eq : m.1 + 1 = M := by exact_mod_cast hM_eq_cast.symm
      have hsucc_eq : m.succ = Fin.last M := Fin.ext hM_eq
      rw [piecewiseLinearInterp_of_div_le hω a htM, hwt_eq, hsucc_eq]
      ring
    · have hval : piecewiseLinearInterp ω a t =
          let idx : Fin M := ⟨⌊ω * t⌋₊,
            (Nat.floor_lt (mul_nonneg (not_le.mp hω_not).le (not_le.mp ht₀).le)).mpr
              ((lt_div_iff₀' (not_le.mp hω_not)).mp (not_le.mp htM))⟩
          a idx.succ * (ω * t - (idx.1 : ℝ)) +
            a idx.castSucc * (((idx.1 : ℝ) + 1) - ω * t) := by
        unfold piecewiseLinearInterp
        split_ifs
        rfl
      rw [hval]
      dsimp only
      have ht_pos : 0 < t := not_le.mp ht₀
      have hwt_pos : 0 ≤ ω * t := (mul_pos hω ht_pos).le
      rcases lt_or_eq_of_le hle_m1 with hlt | heq
      · have hlt_cast : ω * t < ((m.1 + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add] using hlt
        have hfl_ge : m.1 ≤ ⌊ω * t⌋₊ := Nat.le_floor hm_le
        have hfl_lt : ⌊ω * t⌋₊ < m.1 + 1 := (Nat.floor_lt hwt_pos).mpr hlt_cast
        have hfl_eq : ⌊ω * t⌋₊ = m.1 := by omega
        have hfin_eq :
            (⟨⌊ω * t⌋₊,
              (Nat.floor_lt (mul_nonneg (not_le.mp hω_not).le (not_le.mp ht₀).le)).mpr
                ((lt_div_iff₀' (not_le.mp hω_not)).mp (not_le.mp htM))⟩ : Fin M) = m :=
          Fin.ext hfl_eq
        rw [hfin_eq, hfl_eq]
      · have heq_nat : ω * t = ((m.1 + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add] using heq
        have hfl_eq : ⌊ω * t⌋₊ = m.1 + 1 := by rw [heq_nat, Nat.floor_natCast]
        set idx : Fin M := ⟨⌊ω * t⌋₊,
          (Nat.floor_lt (mul_nonneg (not_le.mp hω_not).le (not_le.mp ht₀).le)).mpr
            ((lt_div_iff₀' (not_le.mp hω_not)).mp (not_le.mp htM))⟩
        have hidx_val : (idx.1 : ℝ) = (m.1 : ℝ) + 1 := by
          change (⌊ω * t⌋₊ : ℝ) = (m.1 : ℝ) + 1
          rw [hfl_eq, Nat.cast_add, Nat.cast_one]
        have hidx_cast : idx.castSucc = m.succ := Fin.ext hfl_eq
        rw [hidx_val, heq, hidx_cast]
        ring

/-- Exact affine formula for `piecewiseLinearInterp` on each half-open cell
$[m / \omega, (m + 1) / \omega)$. -/
theorem piecewiseLinearInterp_eq_on_Ico {ω : ℝ} (hω : 0 < ω) {M : ℕ} (a : Fin (M + 1) → ℝ)
    (m : Fin M) {t : ℝ} (ht : t ∈ Set.Ico ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) :
    piecewiseLinearInterp ω a t =
      a m.succ * (ω * t - (m.1 : ℝ)) + a m.castSucc * (((m.1 : ℝ) + 1) - ω * t) :=
  piecewiseLinearInterp_eq_on_Icc hω a m (Set.Ico_subset_Icc_self ht)

/-- Exact knot evaluation $F(a)(m / \omega) = a_m$ for all $m \in \{0, \dots, M\}$ and
$\omega > 0$. -/
@[simp]
theorem piecewiseLinearInterp_node {ω : ℝ} (hω : 0 < ω) {M : ℕ} (a : Fin (M + 1) → ℝ)
    (m : Fin (M + 1)) :
    piecewiseLinearInterp ω a ((m.1 : ℝ) / ω) = a m := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hm : m = 0 := Fin.ext (by omega)
    subst hm
    simp
  · by_cases hm : m.1 < M
    · let m' : Fin M := ⟨m.1, hm⟩
      have hmem : ((m.1 : ℝ) / ω) ∈ Set.Icc ((m'.1 : ℝ) / ω) (((m'.1 : ℝ) + 1) / ω) := by
        refine ⟨le_rfl, div_le_div_of_nonneg_right ?_ hω.le⟩
        change (m.1 : ℝ) ≤ (m.1 : ℝ) + 1
        linarith
      have heq := piecewiseLinearInterp_eq_on_Icc hω a m' hmem
      have hmul : ω * ((m.1 : ℝ) / ω) = (m'.1 : ℝ) := mul_div_cancel₀ (m.1 : ℝ) hω.ne'
      have hcast : m'.castSucc = m := Fin.ext rfl
      rw [heq, hmul, hcast]
      ring
    · have hm_eq : m.1 = M := by omega
      let m' : Fin M := ⟨M - 1, by omega⟩
      have hm'_succ : (m'.1 : ℝ) + 1 = (M : ℝ) := by
        change ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ)
        rw [Nat.cast_sub hM, Nat.cast_one]
        ring
      have hmem : ((m.1 : ℝ) / ω) ∈ Set.Icc ((m'.1 : ℝ) / ω) (((m'.1 : ℝ) + 1) / ω) := by
        rw [hm_eq, hm'_succ]
        refine ⟨div_le_div_of_nonneg_right ?_ hω.le, le_rfl⟩
        linarith [hm'_succ]
      have heq := piecewiseLinearInterp_eq_on_Icc hω a m' hmem
      have hmul : ω * ((m.1 : ℝ) / ω) = (m'.1 : ℝ) + 1 := by
        rw [hm_eq, mul_div_cancel₀ (M : ℝ) hω.ne', hm'_succ]
      have hsucc : m'.succ = m := by
        ext
        change (M - 1) + 1 = m.1
        omega
      rw [heq, hmul, hsucc]
      ring

private lemma continuousOn_piecewiseLinearInterp_Iic_aux {ω : ℝ} (hω : 0 < ω) {M : ℕ}
    (a : Fin (M + 1) → ℝ) :
    ∀ k : ℕ, k ≤ M → ContinuousOn (piecewiseLinearInterp ω a) (Set.Iic ((k : ℝ) / ω))
  | 0, _ => by
    rw [Nat.cast_zero, zero_div]
    exact continuousOn_const.congr fun t ht ↦ piecewiseLinearInterp_of_le_zero ω a ht
  | k + 1, hk => by
    have ih := continuousOn_piecewiseLinearInterp_Iic_aux hω a k (Nat.le_of_succ_le hk)
    let m : Fin M := ⟨k, hk⟩
    have haff : Continuous (fun t : ℝ ↦
        a m.succ * (ω * t - (m.1 : ℝ)) + a m.castSucc * (((m.1 : ℝ) + 1) - ω * t)) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).add
        (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))
    have hcell : ContinuousOn (piecewiseLinearInterp ω a)
        (Set.Icc ((k : ℝ) / ω) (((k : ℝ) + 1) / ω)) :=
      haff.continuousOn.congr fun t ht ↦ piecewiseLinearInterp_eq_on_Icc hω a m ht
    have hunion := ih.union_of_isClosed hcell isClosed_Iic isClosed_Icc
    have hset : Set.Iic (((k + 1 : ℕ) : ℝ) / ω) =
        Set.Iic ((k : ℝ) / ω) ∪ Set.Icc ((k : ℝ) / ω) (((k : ℝ) + 1) / ω) := by
      ext t
      simp only [Nat.cast_add, Nat.cast_one, Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      constructor
      · intro ht
        rcases le_total t ((k : ℝ) / ω) with hle | hge
        · exact Or.inl hle
        · exact Or.inr ⟨hge, ht⟩
      · rintro (hle | ⟨_, ht⟩)
        · exact hle.trans (div_le_div_of_nonneg_right (by linarith) hω.le)
        · exact ht
    rwa [hset]

/-- Global continuity of `piecewiseLinearInterp ω a` on $\mathbb{R}$. -/
theorem continuous_piecewiseLinearInterp (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) :
    Continuous (piecewiseLinearInterp ω a) := by
  by_cases hω : ω ≤ 0
  · have heq : piecewiseLinearInterp ω a = fun _ ↦ a 0 := by
      ext t
      exact piecewiseLinearInterp_of_nonpos hω a t
    rw [heq]
    exact continuous_const
  · push Not at hω
    have hleft := continuousOn_piecewiseLinearInterp_Iic_aux hω a M le_rfl
    have hright : ContinuousOn (piecewiseLinearInterp ω a) (Set.Ici ((M : ℝ) / ω)) :=
      continuousOn_const.congr fun t ht ↦ piecewiseLinearInterp_of_div_le hω a ht
    have hunion := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
    have huniv : Set.Iic ((M : ℝ) / ω) ∪ Set.Ici ((M : ℝ) / ω) = Set.univ :=
      Set.Iic_union_Ici
    rw [huniv] at hunion
    exact continuousOn_univ.mp hunion

/-- Continuity of `piecewiseLinearInterp ω a` on any subset $s \subseteq \mathbb{R}$. -/
theorem continuousOn_piecewiseLinearInterp (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : Set ℝ) :
    ContinuousOn (piecewiseLinearInterp ω a) s :=
  (continuous_piecewiseLinearInterp ω a).continuousOn

/-- Cellwise monotonicity of `piecewiseLinearInterp ω a` on each subinterval
$[m / \omega, (m + 1) / \omega]$. -/
theorem piecewiseMonotone_piecewiseLinearInterp (ω : ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ)
    (m : Fin M) :
    MonotoneOn (piecewiseLinearInterp ω a) (Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) ∨
      AntitoneOn (piecewiseLinearInterp ω a) (Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) := by
  by_cases hω : ω ≤ 0
  · left
    intro x _ y _ _
    rw [piecewiseLinearInterp_of_nonpos hω, piecewiseLinearInterp_of_nonpos hω]
  · push Not at hω
    rcases le_total (a m.castSucc) (a m.succ) with hle | hge
    · left
      intro x hx y hy hxy
      rw [piecewiseLinearInterp_eq_on_Icc hω a m hx, piecewiseLinearInterp_eq_on_Icc hω a m hy]
      have hmul : (a m.succ - a m.castSucc) * (ω * x) ≤ (a m.succ - a m.castSucc) * (ω * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hω.le) (sub_nonneg.mpr hle)
      linarith
    · right
      intro x hx y hy hxy
      rw [piecewiseLinearInterp_eq_on_Icc hω a m hx, piecewiseLinearInterp_eq_on_Icc hω a m hy]
      have hmul : (a m.castSucc - a m.succ) * (ω * x) ≤ (a m.castSucc - a m.succ) * (ω * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hω.le) (sub_nonneg.mpr hge)
      linarith

/-- Pointwise $L^\infty$ contractivity of `piecewiseLinearInterp`: if $|a_m - b_m| \le \delta$
for all $m$, then $|F(a)(t) - F(b)(t)| \le \delta$ for all $t \in \mathbb{R}$. -/
theorem abs_piecewiseLinearInterp_sub_le (ω : ℝ) {M : ℕ} {a b : Fin (M + 1) → ℝ} {δ : ℝ}
    (hab : ∀ m : Fin (M + 1), |a m - b m| ≤ δ) (t : ℝ) :
    |piecewiseLinearInterp ω a t - piecewiseLinearInterp ω b t| ≤ δ := by
  unfold piecewiseLinearInterp
  split_ifs with hω ht₀ htM
  · exact hab 0
  · exact hab 0
  · exact hab (Fin.last M)
  · dsimp only
    have hω_pos : 0 < ω := not_le.mp hω
    have ht_pos : 0 < t := not_le.mp ht₀
    have hwt_nonneg : 0 ≤ ω * t := (mul_pos hω_pos ht_pos).le
    set idx : Fin M := ⟨⌊ω * t⌋₊,
      (Nat.floor_lt (mul_nonneg hω_pos.le ht_pos.le)).mpr
        ((lt_div_iff₀' hω_pos).mp (not_le.mp htM))⟩
    have hw₁ : 0 ≤ ω * t - (idx.1 : ℝ) := sub_nonneg.mpr (Nat.floor_le hwt_nonneg)
    have hw₂ : 0 ≤ ((idx.1 : ℝ) + 1) - ω * t :=
      sub_nonneg.mpr (Nat.lt_floor_add_one (ω * t)).le
    have hrew :
        (a idx.succ * (ω * t - (idx.1 : ℝ)) + a idx.castSucc * (((idx.1 : ℝ) + 1) - ω * t)) -
          (b idx.succ * (ω * t - (idx.1 : ℝ)) + b idx.castSucc * (((idx.1 : ℝ) + 1) - ω * t)) =
          (a idx.succ - b idx.succ) * (ω * t - (idx.1 : ℝ)) +
            (a idx.castSucc - b idx.castSucc) * (((idx.1 : ℝ) + 1) - ω * t) := by
      ring
    rw [hrew]
    calc
      |(a idx.succ - b idx.succ) * (ω * t - (idx.1 : ℝ)) +
          (a idx.castSucc - b idx.castSucc) * (((idx.1 : ℝ) + 1) - ω * t)|
        ≤ |(a idx.succ - b idx.succ) * (ω * t - (idx.1 : ℝ))| +
            |(a idx.castSucc - b idx.castSucc) * (((idx.1 : ℝ) + 1) - ω * t)| :=
          abs_add_le _ _
      _ = |a idx.succ - b idx.succ| * (ω * t - (idx.1 : ℝ)) +
            |a idx.castSucc - b idx.castSucc| * (((idx.1 : ℝ) + 1) - ω * t) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
      _ ≤ δ * (ω * t - (idx.1 : ℝ)) + δ * (((idx.1 : ℝ) + 1) - ω * t) :=
          add_le_add (mul_le_mul_of_nonneg_right (hab idx.succ) hw₁)
            (mul_le_mul_of_nonneg_right (hab idx.castSucc) hw₂)
      _ = δ := by ring

/-- Composite sample-and-interpolate operator $T = F \circ L$ mapping a signal
$h : \mathbb{R} \to \mathbb{R}$ to its piecewise-linear interpolant at grid spacing
$1 / \omega$. -/
@[nolint defsWithUnderscore]
noncomputable def sampleInterpOp (ω : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  piecewiseLinearInterp ω (sampleOp ω h) t

/-- Pointwise evaluation of `sampleInterpOp`. -/
@[simp, grind =]
lemma sampleInterpOp_apply (ω : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    sampleInterpOp ω h t = piecewiseLinearInterp ω (sampleOp ω h) t := by
  rfl

/-- Unapplied definitional formula for `sampleInterpOp`. -/
lemma sampleInterpOp_def (ω : ℝ) (h : ℝ → ℝ) :
    sampleInterpOp ω h = fun t ↦ piecewiseLinearInterp ω (sampleOp ω h) t := by
  rfl

/-- Continuity of `sampleInterpOp ω h` on $\mathbb{R}$. -/
theorem continuous_sampleInterpOp (ω : ℝ) (h : ℝ → ℝ) :
    Continuous (sampleInterpOp ω h) :=
  continuous_piecewiseLinearInterp ω (sampleOp ω h)

/-- Continuity of `sampleInterpOp ω h` on any subset $s \subseteq \mathbb{R}$. -/
theorem continuousOn_sampleInterpOp (ω : ℝ) (h : ℝ → ℝ) (s : Set ℝ) :
    ContinuousOn (sampleInterpOp ω h) s :=
  continuousOn_piecewiseLinearInterp ω (sampleOp ω h) s

/-- Exact knot interpolation $T(h)(m / \omega) = h(m / \omega)$ for $m \in \{0, \dots, M\}$ and
$\omega > 0$. -/
theorem sampleInterpOp_node {ω : ℝ} (hω : 0 < ω) (h : ℝ → ℝ) (m : Fin (sampleCount ω + 1)) :
    sampleInterpOp ω h ((m.1 : ℝ) / ω) = h ((m.1 : ℝ) / ω) := by
  simp [sampleInterpOp_apply, piecewiseLinearInterp_node hω]

/-! ### Rolle linear-interpolation bound and composite sampling stability -/

/-- Exact two-step Rolle bound for linear interpolation on $[u, v]$: if $h$ is $C^2$ and
$|h''(s)| \le B_2$ for all $s \in [u, v]$, then for every $t \in [u, v]$ with
$\theta = (t - u) / (v - u)$,
$|(1 - \theta) h(u) + \theta h(v) - h(t)| \le \frac{(v - u)^2}{8} B_2$. -/
theorem abs_linear_interp_sub_le {u v B₂ : ℝ} (huv : u < v) {h : ℝ → ℝ}
    (hh : ContDiff ℝ (2 : ℕ∞) h) (hB₂ : ∀ s ∈ Set.Icc u v, |deriv (deriv h) s| ≤ B₂)
    {t : ℝ} (ht : t ∈ Set.Icc u v) :
    |(1 - (t - u) / (v - u)) * h u + ((t - u) / (v - u)) * h v - h t| ≤
      (v - u) ^ 2 / 8 * B₂ := by
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hvu_ne : v - u ≠ 0 := hvu_pos.ne'
  have hB₂_nonneg : 0 ≤ B₂ :=
    (abs_nonneg _).trans (hB₂ u ⟨le_rfl, huv.le⟩)
  rcases eq_or_lt_of_le ht.1 with rfl | htu
  · simp only [sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero, abs_zero]
    exact mul_nonneg (by positivity) hB₂_nonneg
  · rcases eq_or_lt_of_le ht.2 with rfl | htv
    · rw [div_self hvu_ne]
      have hzero : (1 - 1) * h u + 1 * h t - h t = 0 := by ring
      rw [hzero, abs_zero]
      exact mul_nonneg (by positivity) hB₂_nonneg
    · set θ : ℝ := (t - u) / (v - u)
      set E : ℝ := (1 - θ) * h u + θ * h v - h t
      have htu_pos : 0 < t - u := sub_pos.mpr htu
      have hvt_pos : 0 < v - t := sub_pos.mpr htv
      have hprod_pos : 0 < (t - u) * (v - t) := mul_pos htu_pos hvt_pos
      set c : ℝ := 2 * E / ((t - u) * (v - t))
      let g : ℝ → ℝ := fun s ↦
        (1 - (s - u) / (v - u)) * h u + ((s - u) / (v - u)) * h v - h s -
          c / 2 * ((s - u) * (v - s))
      have hh_diff : Differentiable ℝ h := hh.differentiable (by decide)
      have hh'_diff : Differentiable ℝ (deriv h) := by
        have h1 : ContDiff ℝ (1 : ℕ∞) (deriv h) := by
          simpa using (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hh |>.2.2
        exact h1.differentiable (by decide)
      have hg_hasDeriv : ∀ s : ℝ, HasDerivAt g
          ((h v - h u) / (v - u) - deriv h s - c / 2 * (u + v - 2 * s)) s := by
        intro s
        have hlin1 : HasDerivAt (fun x ↦ (1 - (x - u) / (v - u)) * h u)
            (-(1 / (v - u)) * h u) s := by
          have hd : HasDerivAt (fun x ↦ 1 - (x - u) / (v - u)) (0 - 1 / (v - u)) s :=
            (hasDerivAt_const s 1).sub (((hasDerivAt_id s).sub_const u).div_const (v - u))
          simpa using hd.mul_const (h u)
        have hlin2 : HasDerivAt (fun x ↦ ((x - u) / (v - u)) * h v)
            ((1 / (v - u)) * h v) s := by
          have hd : HasDerivAt (fun x ↦ (x - u) / (v - u)) (1 / (v - u)) s :=
            ((hasDerivAt_id s).sub_const u).div_const (v - u)
          exact hd.mul_const (h v)
        have hquad : HasDerivAt (fun x ↦ c / 2 * ((x - u) * (v - x)))
            (c / 2 * (u + v - 2 * s)) s := by
          have hd1 : HasDerivAt (fun x ↦ x - u) 1 s := (hasDerivAt_id' s).sub_const u
          have hd2 : HasDerivAt (fun x ↦ v - x) (-1) s := (hasDerivAt_id' s).const_sub v
          have hmul := (hd1.mul hd2).const_mul (c / 2)
          convert hmul using 1
          ring
        have hall := ((hlin1.add hlin2).sub (hh_diff s).hasDerivAt).sub hquad
        convert hall using 1
        ring
      have hg_cont : Continuous g :=
        Differentiable.continuous fun s ↦ (hg_hasDeriv s).differentiableAt
      have hg_deriv_eq : deriv g =
          fun s ↦ (h v - h u) / (v - u) - deriv h s - c / 2 * (u + v - 2 * s) := by
        ext s
        exact (hg_hasDeriv s).deriv
      have hg'_hasDeriv : ∀ s : ℝ, HasDerivAt (deriv g) (-deriv (deriv h) s + c) s := by
        intro s
        rw [hg_deriv_eq]
        have hd_const : HasDerivAt (fun _ : ℝ ↦ (h v - h u) / (v - u)) 0 s :=
          hasDerivAt_const s _
        have hd_lin : HasDerivAt (fun x ↦ c / 2 * (u + v - 2 * x)) (-c) s := by
          have hd_in : HasDerivAt (fun x ↦ u + v - 2 * x) (0 - 2 * 1) s :=
            (hasDerivAt_const s (u + v)).sub ((hasDerivAt_id s).const_mul 2)
          convert hd_in.const_mul (c / 2) using 1
          ring
        convert (hd_const.sub (hh'_diff s).hasDerivAt).sub hd_lin using 1
        ring
      have hg'_cont : Continuous (deriv g) := by
        rw [hg_deriv_eq]
        exact (continuous_const.sub hh'_diff.continuous).sub
          (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))
      have hgu : g u = 0 := by
        simp [g]
      have hgv : g v = 0 := by
        simp [g, div_self hvu_ne]
      have hgt : g t = 0 := by
        dsimp only [g]
        have hcancel : c / 2 * ((t - u) * (v - t)) = E := by
          dsimp only [c]
          field_simp [hprod_pos.ne']
        change E - c / 2 * ((t - u) * (v - t)) = 0
        linarith
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_zero⟩ :=
        exists_deriv_eq_zero htu hg_cont.continuousOn (hgu.trans hgt.symm)
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_zero⟩ :=
        exists_deriv_eq_zero htv hg_cont.continuousOn (hgt.trans hgv.symm)
      have hξ₁₂ : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_deriv_eq_zero hξ₁₂ hg'_cont.continuousOn (hξ₁_zero.trans hξ₂_zero.symm)
      have hξ_Icc : ξ ∈ Set.Icc u v :=
        ⟨(hξ₁_mem.1.trans hξ_mem.1).le, (hξ_mem.2.trans hξ₂_mem.2).le⟩
      have hddg : deriv (deriv g) ξ = -deriv (deriv h) ξ + c := (hg'_hasDeriv ξ).deriv
      have hc_eq : c = deriv (deriv h) ξ := by linarith [hξ_zero, hddg]
      have hE_eq : E = ((t - u) * (v - t) / 2) * c := by
        dsimp only [c]
        field_simp [hprod_pos.ne']
      have hquad_le : (t - u) * (v - t) ≤ (v - u) ^ 2 / 4 := by
        have hsq : 0 ≤ (t - (u + v) / 2) ^ 2 := sq_nonneg _
        nlinarith
      rw [hE_eq, hc_eq, abs_mul, abs_of_pos (half_pos hprod_pos)]
      calc
        (t - u) * (v - t) / 2 * |deriv (deriv h) ξ|
          ≤ ((v - u) ^ 2 / 4) / 2 * B₂ := by
            refine mul_le_mul ?_ (hB₂ ξ hξ_Icc) (abs_nonneg _) (by positivity)
            linarith
        _ = (v - u) ^ 2 / 8 * B₂ := by ring

/-- Uniform error bound $|T(h)(t) - h(t)| \le B_2 / (8 \omega^2)$ on $[0, M / \omega]$ for any
$C^2$ function $h$ satisfying $|h''(s)| \le B_2$ on $[0, 1]$. -/
theorem abs_sampleInterpOp_sub_le {ω B₂ : ℝ} (hω : 0 < ω) {h : ℝ → ℝ}
    (hh : ContDiff ℝ (2 : ℕ∞) h) (hB₂ : ∀ s ∈ Set.Icc 0 1, |deriv (deriv h) s| ≤ B₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω)) :
    |sampleInterpOp ω h t - h t| ≤ B₂ / (8 * ω ^ 2) := by
  have hB₂_nonneg : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 ⟨le_rfl, zero_le_one⟩)
  set M := sampleCount ω
  rcases Nat.eq_zero_or_pos M with hM₀ | hM
  · have ht_zero : t = 0 := by
      have hdiv : (M : ℝ) / ω = 0 := by simp [hM₀]
      exact le_antisymm (hdiv ▸ ht.2) ht.1
    subst ht_zero
    have h0 : sampleInterpOp ω h 0 = h 0 := by
      have hnode := sampleInterpOp_node hω h 0
      simpa using hnode
    rw [h0, sub_self, abs_zero]
    exact div_nonneg hB₂_nonneg (by positivity)
  · have hex_cell : ∃ m : Fin M, t ∈ Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω) := by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hwt_nonneg : 0 ≤ ω * t := mul_nonneg hω.le ht.1
        have hwt_lt : ω * t < (M : ℝ) := (lt_div_iff₀' hω).mp hlt
        let m : Fin M := ⟨⌊ω * t⌋₊, (Nat.floor_lt hwt_nonneg).mpr hwt_lt⟩
        refine ⟨m, (div_le_iff₀' hω).mpr (Nat.floor_le hwt_nonneg),
          (le_div_iff₀' hω).mpr (Nat.lt_floor_add_one (ω * t)).le⟩
      · let m : Fin M := ⟨M - 1, by omega⟩
        have hm_succ : (m.1 : ℝ) + 1 = (M : ℝ) := by
          change ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ)
          rw [Nat.cast_sub hM, Nat.cast_one]
          ring
        refine ⟨m, ?_, ?_⟩
        · refine div_le_div_of_nonneg_right ?_ hω.le
          linarith [hm_succ]
        · rw [hm_succ]
    rcases hex_cell with ⟨m, hm_mem⟩
    set u : ℝ := (m.1 : ℝ) / ω
    set v : ℝ := ((m.1 : ℝ) + 1) / ω
    have hvu : v - u = 1 / ω := by
      dsimp only [u, v]
      ring
    have huv : u < v := by
      have : 0 < v - u := by
        rw [hvu]
        positivity
      linarith
    have hsub_Icc : Set.Icc u v ⊆ Set.Icc 0 1 := by
      intro s hs
      have hu_nonneg : 0 ≤ u := div_nonneg (Nat.cast_nonneg m.1) hω.le
      have hv_le_M : v ≤ (M : ℝ) / ω := by
        refine div_le_div_of_nonneg_right ?_ hω.le
        have hm_le : m.1 + 1 ≤ M := m.2
        exact_mod_cast hm_le
      exact ⟨hu_nonneg.trans hs.1, hs.2.trans (hv_le_M.trans (sampleCount_div_le_one hω))⟩
    have hinterp : sampleInterpOp ω h t =
        (1 - (t - u) / (v - u)) * h u + ((t - u) / (v - u)) * h v := by
      rw [sampleInterpOp_apply, piecewiseLinearInterp_eq_on_Icc hω (sampleOp ω h) m hm_mem,
        sampleOp_apply, sampleOp_apply]
      have hsucc_cast : (m.succ.1 : ℝ) / ω = v := by
        dsimp only [v]
        simp [Nat.cast_add]
      have hcast_cast : (m.castSucc.1 : ℝ) / ω = u := rfl
      have hθ : (t - u) / (v - u) = ω * t - (m.1 : ℝ) := by
        rw [hvu]
        dsimp only [u]
        field_simp [hω.ne']
      rw [hsucc_cast, hcast_cast, hθ]
      ring
    rw [hinterp]
    calc
      |(1 - (t - u) / (v - u)) * h u + ((t - u) / (v - u)) * h v - h t|
        ≤ (v - u) ^ 2 / 8 * B₂ :=
          abs_linear_interp_sub_le huv hh (fun s hs ↦ hB₂ s (hsub_Icc hs)) hm_mem
      _ = B₂ / (8 * ω ^ 2) := by
          rw [hvu]
          field_simp [hω.ne']

/-- Supremum norm $\sup_{x \in [0, 1]} |f^{(k)}(x)|$ of the $k$-th iterated derivative of
$f : \mathbb{R} \to \mathbb{R}$ over $[0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def supNormDeriv (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |iteratedDeriv k f x|) '' Set.Icc 0 1)

/-- Definitional formula for `supNormDeriv`. -/
lemma supNormDeriv_def (k : ℕ) (f : ℝ → ℝ) :
    supNormDeriv k f = sSup ((fun x ↦ |iteratedDeriv k f x|) '' Set.Icc 0 1) := by
  rfl

/-- Nonnegativity of `supNormDeriv k f`. -/
lemma supNormDeriv_nonneg (k : ℕ) (f : ℝ → ℝ) : 0 ≤ supNormDeriv k f :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Supremum norm $\sup_{t \in [0, 1]} |\gamma^{(k)}(t)|$ of the $k$-th iterated derivative of
$\gamma : \mathbb{R} \to \mathbb{R}$ over $[0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def supNormDerivIcc (k : ℕ) (γ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |iteratedDeriv k γ t|) '' Set.Icc 0 1)

/-- Definitional formula for `supNormDerivIcc`. -/
lemma supNormDerivIcc_def (k : ℕ) (γ : ℝ → ℝ) :
    supNormDerivIcc k γ = sSup ((fun t ↦ |iteratedDeriv k γ t|) '' Set.Icc 0 1) := by
  rfl

/-- Nonnegativity of `supNormDerivIcc k γ`. -/
lemma supNormDerivIcc_nonneg (k : ℕ) (γ : ℝ → ℝ) : 0 ≤ supNormDerivIcc k γ :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Periodicity is preserved under iterated differentiation: if $f$ has period $c$, then
`iteratedDeriv k f` also has period $c$. -/
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) c :=
  hf.iteratedDeriv k

/-- Pointwise upper bound $|\gamma^{(k)}(t)| \le \mathrm{supNormDerivIcc}\,k\,\gamma$ on $[0, 1]$
whenever $\gamma$ is $C^n$ with $k \le n$. -/
theorem abs_iteratedDeriv_le_supNormDerivIcc {k : ℕ} {n : ℕ∞} {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ n γ) (hkn : (k : ℕ∞) ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |iteratedDeriv k γ t| ≤ supNormDerivIcc k γ := by
  have hkn' : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hkn
  have hcont : Continuous (fun s ↦ |iteratedDeriv k γ s|) :=
    (hγ.continuous_iteratedDeriv k hkn').abs
  exact le_csSup (isCompact_Icc.image hcont).bddAbove ⟨t, ht, rfl⟩

/-- Global pointwise upper bound $|f^{(k)}(y)| \le \mathrm{supNormDeriv}\,k\,f$ for all
$y \in \mathbb{R}$ whenever $f$ is $1$-periodic and $C^n$ with $k \le n$. -/
theorem abs_iteratedDeriv_le_supNormDeriv_of_periodic {k : ℕ} {n : ℕ∞} {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : ContDiff ℝ n f) (hkn : (k : ℕ∞) ≤ n) (y : ℝ) :
    |iteratedDeriv k f y| ≤ supNormDeriv k f := by
  have hkn' : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hkn
  have hcont : Continuous (fun x ↦ |iteratedDeriv k f x|) :=
    (hf.continuous_iteratedDeriv k hkn').abs
  have hper_k : Function.Periodic (iteratedDeriv k f) 1 := periodic_iteratedDeriv hper k
  have hy_eq : y = Int.fract y + (⌊y⌋ : ℝ) * 1 := by
    rw [mul_one, Int.fract_add_floor]
  have hval : iteratedDeriv k f y = iteratedDeriv k f (Int.fract y) := by
    conv_lhs => rw [hy_eq]
    exact hper_k.int_mul ⌊y⌋ (Int.fract y)
  rw [hval]
  exact le_csSup (isCompact_Icc.image hcont).bddAbove
    ⟨Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, rfl⟩

/-- Composite third-order regularity constant $C_{f, \gamma}$ governing the uniform approximation
error of $T(f \circ \gamma)$ in the noisy sampled-signal guarantee. -/
@[nolint defsWithUnderscore]
noncomputable def samplingConst (f γ : ℝ → ℝ) : ℝ :=
  supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
    supNormDeriv 1 f * supNormDerivIcc 2 γ +
    (1 / 2) * (supNormDeriv 3 f * supNormDerivIcc 1 γ ^ 3 +
      3 * supNormDeriv 2 f * supNormDerivIcc 1 γ * supNormDerivIcc 2 γ +
      supNormDeriv 1 f * supNormDerivIcc 3 γ)

/-- Definitional formula for `samplingConst`. -/
lemma samplingConst_def (f γ : ℝ → ℝ) :
    samplingConst f γ =
      supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
        supNormDeriv 1 f * supNormDerivIcc 2 γ +
        (1 / 2) * (supNormDeriv 3 f * supNormDerivIcc 1 γ ^ 3 +
          3 * supNormDeriv 2 f * supNormDerivIcc 1 γ * supNormDerivIcc 2 γ +
          supNormDeriv 1 f * supNormDerivIcc 3 γ) := by
  rfl

/-- Nonnegativity of `samplingConst f γ`. -/
lemma samplingConst_nonneg (f γ : ℝ → ℝ) : 0 ≤ samplingConst f γ := by
  rw [samplingConst_def]
  have hf1 := supNormDeriv_nonneg 1 f
  have hf2 := supNormDeriv_nonneg 2 f
  have hf3 := supNormDeriv_nonneg 3 f
  have hγ1 := supNormDerivIcc_nonneg 1 γ
  have hγ2 := supNormDerivIcc_nonneg 2 γ
  have hγ3 := supNormDerivIcc_nonneg 3 γ
  positivity

private lemma abs_deriv_deriv_comp_le {f γ : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : ContDiff ℝ (2 : ℕ∞) f) (hγ : ContDiff ℝ (2 : ℕ∞) γ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    |deriv (deriv (f ∘ γ)) s| ≤
      supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have h1 : ContDiff ℝ (1 : ℕ∞) (deriv f) := by
      simpa using (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hf |>.2.2
    exact h1.differentiable (by decide)
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable (by decide)
  have hγ'_diff : Differentiable ℝ (deriv γ) := by
    have h1 : ContDiff ℝ (1 : ℕ∞) (deriv γ) := by
      simpa using (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hγ |>.2.2
    exact h1.differentiable (by decide)
  have hd1 : deriv (f ∘ γ) = fun x ↦ deriv f (γ x) * deriv γ x := by
    ext x
    exact deriv_comp x (hf_diff (γ x)) (hγ_diff x)
  have hd2 : deriv (deriv (f ∘ γ)) s =
      iteratedDeriv 2 f (γ s) * iteratedDeriv 1 γ s ^ 2 +
        iteratedDeriv 1 f (γ s) * iteratedDeriv 2 γ s := by
    rw [hd1]
    have hcomp : HasDerivAt (fun x ↦ deriv f (γ x)) (deriv (deriv f) (γ s) * deriv γ s) s :=
      (hf'_diff (γ s)).hasDerivAt.comp s (hγ_diff s).hasDerivAt
    have hprod : HasDerivAt (fun x ↦ deriv f (γ x) * deriv γ x)
        ((deriv (deriv f) (γ s) * deriv γ s) * deriv γ s +
          deriv f (γ s) * deriv (deriv γ) s) s :=
      hcomp.mul (hγ'_diff s).hasDerivAt
    rw [hprod.deriv]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  rw [hd2]
  have hbf2 : |iteratedDeriv 2 f (γ s)| ≤ supNormDeriv 2 f :=
    abs_iteratedDeriv_le_supNormDeriv_of_periodic hper hf le_rfl (γ s)
  have hbf1 : |iteratedDeriv 1 f (γ s)| ≤ supNormDeriv 1 f :=
    abs_iteratedDeriv_le_supNormDeriv_of_periodic hper hf (by decide) (γ s)
  have hbγ1 : |iteratedDeriv 1 γ s| ≤ supNormDerivIcc 1 γ :=
    abs_iteratedDeriv_le_supNormDerivIcc hγ (by decide) hs
  have hbγ2 : |iteratedDeriv 2 γ s| ≤ supNormDerivIcc 2 γ :=
    abs_iteratedDeriv_le_supNormDerivIcc hγ le_rfl hs
  have hbγ1_sq : iteratedDeriv 1 γ s ^ 2 ≤ supNormDerivIcc 1 γ ^ 2 := by
    rw [← sq_abs (iteratedDeriv 1 γ s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbγ1 2
  calc
    |iteratedDeriv 2 f (γ s) * iteratedDeriv 1 γ s ^ 2 +
        iteratedDeriv 1 f (γ s) * iteratedDeriv 2 γ s|
      ≤ |iteratedDeriv 2 f (γ s) * iteratedDeriv 1 γ s ^ 2| +
          |iteratedDeriv 1 f (γ s) * iteratedDeriv 2 γ s| := abs_add_le _ _
    _ = |iteratedDeriv 2 f (γ s)| * iteratedDeriv 1 γ s ^ 2 +
          |iteratedDeriv 1 f (γ s)| * |iteratedDeriv 2 γ s| := by
        rw [abs_mul, abs_mul, abs_pow, sq_abs]
    _ ≤ supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hbf2 hbγ1_sq (sq_nonneg _) (supNormDeriv_nonneg 2 f)
        · exact mul_le_mul hbf1 hbγ2 (abs_nonneg _) (supNormDeriv_nonneg 1 f)

/-- Sharp Rolle approximation bound for a sampled reparametrized $1$-periodic signal:
$|T(f \circ \gamma)(t) - (f \circ \gamma)(t)| \le
\frac{1}{8\omega^2} (\|f''\|_\infty \|\gamma'\|_\infty^2 + \|f'\|_\infty \|\gamma''\|_\infty)$
on $[0, M / \omega]$. -/
theorem abs_sampleInterpOp_comp_sub_le {f γ : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ) {ω : ℝ} (hω : 0 < ω)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω)) :
    |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t| ≤
      (1 / (8 * ω ^ 2)) *
        (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ) := by
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by decide)
  have hγ2 : ContDiff ℝ (2 : ℕ∞) γ := hγ.of_le (by decide)
  have hcomp2 : ContDiff ℝ (2 : ℕ∞) (f ∘ γ) := hf2.comp hγ2
  have hbound := abs_sampleInterpOp_sub_le hω hcomp2
    (fun s hs ↦ abs_deriv_deriv_comp_le hper hf2 hγ2 hs) ht
  calc
    |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t|
      ≤ (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ) / (8 * ω ^ 2) := hbound
    _ = (1 / (8 * ω ^ 2)) *
          (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
            supNormDeriv 1 f * supNormDerivIcc 2 γ) := by ring

/-- **Sampling approximation bound**: for $1$-periodic $C^3$ signal $f$, $C^3$ reparametrization
$\gamma$, $\omega > 0$, and $t \in [0, M / \omega]$,
$|T(f \circ \gamma)(t) - (f \circ \gamma)(t)| \le
\frac{2}{\omega^2} (\|f''\|_\infty \|\gamma'\|_\infty^2 + \|f'\|_\infty \|\gamma''\|_\infty)$
with zero higher-order remainder. -/
theorem sampling_stability_bound {f γ : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ) {ω : ℝ} (hω : 0 < ω)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω)) :
    |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t| ≤
      (2 / ω ^ 2) *
        (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ) := by
  have hsharp := abs_sampleInterpOp_comp_sub_le hper hf hγ hω ht
  have hA_nonneg :
      0 ≤ supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
        supNormDeriv 1 f * supNormDerivIcc 2 γ := by
    have hf1 := supNormDeriv_nonneg 1 f
    have hf2 := supNormDeriv_nonneg 2 f
    have hγ1 := supNormDerivIcc_nonneg 1 γ
    have hγ2 := supNormDerivIcc_nonneg 2 γ
    positivity
  have hcoef : 1 / (8 * ω ^ 2) ≤ 2 / ω ^ 2 := by
    rw [show 1 / (8 * ω ^ 2) = (1 / 8) / ω ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ω)
  exact hsharp.trans (mul_le_mul_of_nonneg_right hcoef hA_nonneg)

/-- Composite sampling approximation bound in terms of $C_{f, \gamma}$: for $1$-periodic $C^3$
signal $f$, $C^3$ reparametrization $\gamma$, $\omega > 0$, and $t \in [0, M / \omega]$,
$|T(f \circ \gamma)(t) - (f \circ \gamma)(t)| \le C_{f, \gamma} / \omega^2$. -/
theorem abs_sampleInterpOp_comp_sub_le_samplingConst {f γ : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ)
    {ω : ℝ} (hω : 0 < ω) {t : ℝ} (ht : t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω)) :
    |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t| ≤ samplingConst f γ / ω ^ 2 := by
  have hsharp := abs_sampleInterpOp_comp_sub_le hper hf hγ hω ht
  have hf1 := supNormDeriv_nonneg 1 f
  have hf2 := supNormDeriv_nonneg 2 f
  have hf3 := supNormDeriv_nonneg 3 f
  have hγ1 := supNormDerivIcc_nonneg 1 γ
  have hγ2 := supNormDerivIcc_nonneg 2 γ
  have hγ3 := supNormDerivIcc_nonneg 3 γ
  have hextra : 0 ≤ (1 / 2) * (supNormDeriv 3 f * supNormDerivIcc 1 γ ^ 3 +
      3 * supNormDeriv 2 f * supNormDerivIcc 1 γ * supNormDerivIcc 2 γ +
      supNormDeriv 1 f * supNormDerivIcc 3 γ) := by
    positivity
  have hA_nonneg :
      0 ≤ supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
        supNormDeriv 1 f * supNormDerivIcc 2 γ := by
    positivity
  have hle_const :
      (1 / 8) * (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ) ≤ samplingConst f γ := by
    rw [samplingConst_def]
    linarith
  calc
    |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t|
      ≤ (1 / (8 * ω ^ 2)) *
          (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
            supNormDeriv 1 f * supNormDerivIcc 2 γ) := hsharp
    _ = ((1 / 8) * (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ)) / ω ^ 2 := by ring
    _ ≤ samplingConst f γ / ω ^ 2 :=
        div_le_div_of_nonneg_right hle_const (sq_nonneg ω)

/-- Perturbation bound for a noisy uniform sample $s_m = (f \circ \gamma)(m / \omega) + w_m$ on
$[0, M / \omega]$: if $|w_m| \le \alpha$ for every $m$, then
$|F(s)(t) - (f \circ \gamma)(t)| \le \alpha + C_{f, \gamma} / \omega^2$. -/
theorem abs_piecewiseLinearInterp_noisySample_sub_le {f γ : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ)
    {ω α : ℝ} (hω : 0 < ω) {w : Fin (sampleCount ω + 1) → ℝ}
    (hw : ∀ m : Fin (sampleCount ω + 1), |w m| ≤ α)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω)) :
    |piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t - (f ∘ γ) t| ≤
      α + samplingConst f γ / ω ^ 2 := by
  have hdiff : ∀ m : Fin (sampleCount ω + 1),
      |(sampleOp ω (f ∘ γ) m + w m) - sampleOp ω (f ∘ γ) m| ≤ α := by
    intro m
    simpa using hw m
  have hpert := abs_piecewiseLinearInterp_sub_le ω hdiff t
  have happrox := abs_sampleInterpOp_comp_sub_le_samplingConst hper hf hγ hω ht
  have htri :
      |piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t - (f ∘ γ) t| ≤
        |piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t -
            sampleInterpOp ω (f ∘ γ) t| +
          |sampleInterpOp ω (f ∘ γ) t - (f ∘ γ) t| := by
    simpa [sampleInterpOp_apply] using
      abs_sub_le (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t)
        (piecewiseLinearInterp ω (sampleOp ω (f ∘ γ)) t) ((f ∘ γ) t)
  exact htri.trans (add_le_add hpert happrox)

/-! ### Independent centered Gaussian sample measure and tail identities -/

/-- Product probability measure on $\mathbb{R}^{M + 1}$ representing $M + 1$ independent
identically distributed centered Gaussian random variables with standard deviation $\sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def iidGaussianSampleMeasure (M : ℕ) (σ : ℝ) : Measure (Fin (M + 1) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional formula for `iidGaussianSampleMeasure`. -/
lemma iidGaussianSampleMeasure_def (M : ℕ) (σ : ℝ) :
    iidGaussianSampleMeasure M σ =
      Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rfl

/-- `iidGaussianSampleMeasure M σ` is a probability measure for all $M \in \mathbb{N}$ and
$\sigma \in \mathbb{R}$. -/
scoped instance isProbabilityMeasure_iidGaussianSampleMeasure (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (iidGaussianSampleMeasure M σ) := by
  have huniv : (Set.univ : Set (Fin (M + 1) → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
    ext
    simp
  have hprob : ∀ v : NNReal,
      IsProbabilityMeasure (Measure.pi fun _ : Fin (M + 1) ↦ gaussianReal 0 v) :=
    fun v ↦ ⟨by rw [huniv, Measure.pi_pi]; simp⟩
  rw [iidGaussianSampleMeasure_def]
  exact hprob ⟨σ ^ 2, sq_nonneg σ⟩

/-- Single-coordinate centered Gaussian symmetric interval probability in terms of the lower tail
of the standard normal cumulative distribution function:
$\mathbb{P}(|W| \le \alpha) = 1 - 2 \Phi(-\alpha / \sigma)$ for $\sigma > 0$ and
$\alpha \ge 0$. -/
theorem gaussianReal_abs_le_eq {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {x : ℝ | |x| ≤ α} =
      1 - 2 * cdf (gaussianReal 0 1) (-(α / σ)) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro hv₀
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal hv₀
    exact pow_ne_zero 2 hσ.ne' hsq
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hset : {x : ℝ | |x| ≤ α} = Set.Icc (-α) α := by
    ext x
    simp [abs_le]
  have hmeas := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
    (l := -α) (r := α) (s := Set.Icc (-α) α) (by linarith) Set.Ioo_subset_Icc_self
    Set.Subset.rfl
  rw [hset, hmeas, hsqrt, sub_zero, sub_zero, neg_div]
  have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (α / σ)
  linarith

/-- Equivalent upper-tail formulation $\mathbb{P}(|W| \le \alpha) = 2 \Phi(\alpha / \sigma) - 1$
for a centered Gaussian variable of standard deviation $\sigma > 0$ and threshold
$\alpha \ge 0$. -/
theorem gaussianReal_abs_le_eq_two_mul_cdf_sub_one {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {x : ℝ | |x| ≤ α} =
      2 * cdf (gaussianReal 0 1) (α / σ) - 1 := by
  rw [gaussianReal_abs_le_eq hσ hα, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Exact $L^\infty$-ball probability identity for $M + 1$ independent centered Gaussian samples
with standard deviation $\sigma > 0$:
$\mathbb{P}(\forall m,\, |W_m| \le \alpha) = (1 - 2 \Phi(-\alpha / \sigma))^{M + 1}$. -/
theorem iidGaussianSampleMeasure_abs_le_eq (M : ℕ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) :
    (iidGaussianSampleMeasure M σ).real {w : Fin (M + 1) → ℝ | ∀ m : Fin (M + 1), |w m| ≤ α} =
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (M + 1) := by
  have hpi_set :
      {w : Fin (M + 1) → ℝ | ∀ m : Fin (M + 1), |w m| ≤ α} =
        Set.univ.pi fun _ : Fin (M + 1) ↦ {x : ℝ | |x| ≤ α} := by
    ext w
    simp
  have hpi_eval : ∀ v : NNReal,
      (Measure.pi fun _ : Fin (M + 1) ↦ gaussianReal 0 v).real
        (Set.univ.pi fun _ : Fin (M + 1) ↦ {x : ℝ | |x| ≤ α}) =
        ((gaussianReal 0 v).real {x : ℝ | |x| ≤ α}) ^ (M + 1) := by
    intro v
    rw [Measure.real_def, Measure.pi_pi]
    simp [ENNReal.toReal_pow, Measure.real_def]
  rw [hpi_set, iidGaussianSampleMeasure_def, hpi_eval ⟨σ ^ 2, sq_nonneg σ⟩,
    gaussianReal_abs_le_eq hσ hα]

/-- Equivalent upper-tail product formula
$\mathbb{P}(\forall m,\, |W_m| \le \alpha) = (2 \Phi(\alpha / \sigma) - 1)^{M + 1}$ for
$\sigma > 0$ and $\alpha \ge 0$. -/
theorem iidGaussianSampleMeasure_abs_le_eq_two_mul_cdf_sub_one (M : ℕ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 ≤ α) :
    (iidGaussianSampleMeasure M σ).real {w : Fin (M + 1) → ℝ | ∀ m : Fin (M + 1), |w m| ≤ α} =
      (2 * cdf (gaussianReal 0 1) (α / σ) - 1) ^ (M + 1) := by
  rw [iidGaussianSampleMeasure_abs_le_eq M hσ hα,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

end Papers.arxiv_2205_14390
