module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12783.SchnirelmannBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.ConjExponents
import Mathlib.NumberTheory.Chebyshev

/-!
# Romanoff-Type Representation Sets, Moments, and Exponent-Difference Diagonal

Formalizes under standard Lean axioms the core objects and combinatorial-analytic reductions from
Sections 1 and 3 of Yuchen Ding, *On a problem of Romanoff type* (`arXiv:2201.12783v1`,
`main.tex`):

- The Chen–Yang $k$-power-of-$2$-squares prime-sum set `chenYangSet`, the Romanoff-type set
  `romanoffSet` ($V = \{p + 2^{m_1^2} + 2^{m_2^2} : p \text{ prime},\; m_1, m_2 \in \mathbb{N}\}$),
  its positive-exponent subset `romanoffPosSet`, and the general base-$g$ variant `romanoffGenSet`
  ($V_g = \{p + g^{m_1^2} + g^{m_2^2}\}$), together with their counting functions on
  $[1, \lfloor x \rfloor_+]$.
- Explicit consecutive elements $6, 7 \in V_+ \subseteq V$ ($2 + 2^1 + 2^1 = 6$,
  $3 + 2^1 + 2^1 = 7$) and $2 + 2 g, 3 + 2 g \in V_g$, enabling the shifted eventual Schnirelmann
  basis theorem for Corollary 1.2 under both $0 \in \mathbb{N}$ and $m_j \ge 1$ conventions.
- The $k = 1$ upper bound $\#(\{p + 2^{m^2}\} \cap [1, \lfloor x \rfloor_+]) \ll x / \sqrt{\log x}$
  (Section 1, line 110) and resulting zero lower/asymptotic density for `chenYangSet 0` and
  `chenYangSet 1`.
- The representation functions `repCount` ($r(n)$) and `repCountGen` ($r_g(n)$), the Cauchy–Schwarz
  inequality $\bigl(\sum_{n \le x} r_g(n)\bigr)^2 \le V_g(x) \sum_{n \le x} r_g(n)^2$, the
  first-moment linear lower bound $\sum_{n \le x} r_g(n) \gg_g x$, the second-moment
  quadruple-count expansion, and
  the exact $g$-adic valuation characterization
  $g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2} = 0 \iff \{m_1, m_2\} = \{k_1, k_2\}$.

## Main declarations

- Representation sets & counts: `chenYangSet`, `romanoffSet`, `romanoffPosSet`, `romanoffGenSet`,
  `romanoffSetCount`, `romanoffGenSetCount`, `repFinsetGen`, `repCountGen`, `repCount`,
  `repPosFinsetGen`, `repPosCountGen`.
- $k = 1$ sublinear count: `chenYangSet_one_ncard_le`, `lowerAsymptoticDensity_chenYangSet_one`,
  `lowerAsymptoticDensity_chenYangSet_zero`.
- Cauchy–Schwarz & first moment: `sq_sum_repCountGen_le`, `sq_sum_repCount_le`,
  `sq_sum_repPosCountGen_two_le`, `sum_repCountGen_ge_primeCounting`,
  `sum_repCount_ge_primeCounting`, `exists_linear_lower_sum_repCountGen`,
  `exists_linear_lower_sum_repCount`.
- Second moment & diagonal: `expQuadDiffGen`, `expQuadDiff`, `expQuadDiffGen_eq_zero_iff`,
  `expQuadDiff_eq_zero_iff`, `sum_sq_repCountGen_le_quadruples`, `sum_sq_repCount_le_quadruples`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v1`):
- Section 1 (lines 102–117, , Remark 1.1): `chenYangSet`, `romanoffSet`,
  `romanoffPosSet`, `romanoffGenSet`, `romanoffSetCount`, `romanoffGenSetCount`,
  `chenYangSet_one_ncard_le`, `lowerAsymptoticDensity_chenYangSet_one`.
- Section 3 (, , , , , ,
  lines 192–220): `repCount`, `repCountGen`, `sq_sum_repCount_le`, `sq_sum_repCountGen_le`,
  `sum_repCount_ge_primeCounting`, `exists_linear_lower_sum_repCount`,
  `sum_sq_repCount_le_quadruples`, `expQuadDiff`, `expQuadDiff_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open Finset Filter

/-! ### Representation Sets and Counting Functions -/

/-- The Chen–Yang representation set of natural numbers of the form
$p + \sum_{i=1}^k 2^{m_i^2}$ with $p$ prime and $m_i \in \mathbb{N}$. -/
def chenYangSet (k : ℕ) : Set ℕ :=
  {n : ℕ | ∃ p : ℕ, p.Prime ∧ ∃ m : Fin k → ℕ, n = p + ∑ i : Fin k, 2 ^ (m i ^ 2)}

/-- Membership characterization for `chenYangSet`. -/
@[simp]
theorem mem_chenYangSet_iff {k n : ℕ} :
    n ∈ chenYangSet k ↔ ∃ p : ℕ, p.Prime ∧ ∃ m : Fin k → ℕ, n = p + ∑ i : Fin k, 2 ^ (m i ^ 2) :=
  Iff.rfl

/-- Unapplied definitional unfolding of `chenYangSet`. -/
theorem chenYangSet_def (k : ℕ) :
    chenYangSet k =
      {n : ℕ | ∃ p : ℕ, p.Prime ∧ ∃ m : Fin k → ℕ, n = p + ∑ i : Fin k, 2 ^ (m i ^ 2)} := by
  rfl

/-- General base-$g$ Romanoff-type set
$V_g = \{n \in \mathbb{N} : n = p + g^{m_1^2} + g^{m_2^2},\; p \text{ prime},\;
m_1, m_2 \in \mathbb{N}\}$. -/
def romanoffGenSet (g : ℕ) : Set ℕ :=
  {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2)}

/-- Membership characterization for `romanoffGenSet`. -/
@[simp]
theorem mem_romanoffGenSet_iff {g n : ℕ} :
    n ∈ romanoffGenSet g ↔ ∃ p m₁ m₂ : ℕ, p.Prime ∧ n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) :=
  Iff.rfl

/-- Unapplied definitional unfolding of `romanoffGenSet`. -/
theorem romanoffGenSet_def (g : ℕ) :
    romanoffGenSet g =
      {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2)} := by
  rfl

/-- The Romanoff-type set
$V = \{n \in \mathbb{N} : n = p + 2^{m_1^2} + 2^{m_2^2},\; p \text{ prime},\;
m_1, m_2 \in \mathbb{N}\}$. -/
def romanoffSet : Set ℕ :=
  romanoffGenSet 2

/-- Membership characterization for `romanoffSet`. -/
@[simp]
theorem mem_romanoffSet_iff {n : ℕ} :
    n ∈ romanoffSet ↔ ∃ p m₁ m₂ : ℕ, p.Prime ∧ n = p + 2 ^ (m₁ ^ 2) + 2 ^ (m₂ ^ 2) :=
  Iff.rfl

/-- Unapplied definitional unfolding of `romanoffSet`. -/
theorem romanoffSet_def :
    romanoffSet = {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ n = p + 2 ^ (m₁ ^ 2) + 2 ^ (m₂ ^ 2)} := by
  rfl

/-- Positive-exponent subset
$V_+ = \{n \in \mathbb{N} : n = p + 2^{m_1^2} + 2^{m_2^2},\; p \text{ prime},\; m_1, m_2 \ge 1\}$,
accommodating the convention $\mathbb{N} = \{1, 2, \dots\}$. -/
def romanoffPosSet : Set ℕ :=
  {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ n = p + 2 ^ (m₁ ^ 2) + 2 ^ (m₂ ^ 2)}

/-- Membership characterization for `romanoffPosSet`. -/
@[simp]
theorem mem_romanoffPosSet_iff {n : ℕ} :
    n ∈ romanoffPosSet ↔
      ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ n = p + 2 ^ (m₁ ^ 2) + 2 ^ (m₂ ^ 2) :=
  Iff.rfl

/-- Unapplied definitional unfolding of `romanoffPosSet`. -/
theorem romanoffPosSet_def :
    romanoffPosSet =
      {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
        n = p + 2 ^ (m₁ ^ 2) + 2 ^ (m₂ ^ 2)} := by
  rfl

/-- `romanoffPosSet` is contained in `romanoffSet`. -/
theorem romanoffPosSet_subset_romanoffSet : romanoffPosSet ⊆ romanoffSet :=
  fun _ ⟨p, m₁, m₂, hp, _, _, hn⟩ ↦ ⟨p, m₁, m₂, hp, hn⟩

/-- `chenYangSet 2` coincides with `romanoffSet`. -/
theorem chenYangSet_two_eq_romanoffSet : chenYangSet 2 = romanoffSet := by
  ext n
  simp only [mem_chenYangSet_iff, mem_romanoffSet_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨p, hp, m, rfl⟩
    exact ⟨p, m 0, m 1, hp, by ring⟩
  · rintro ⟨p, m₁, m₂, hp, rfl⟩
    exact ⟨p, hp, ![m₁, m₂], by simp [add_assoc]⟩

/-- Counting function $V_g(x) = |V_g \cap [1, \lfloor x \rfloor_+]|$ of `romanoffGenSet g`. -/
noncomputable def romanoffGenSetCount (g : ℕ) (x : ℝ) : ℕ :=
  (romanoffGenSet g ∩ Set.Icc 1 ⌊x⌋₊).ncard

/-- Unapplied definitional unfolding of `romanoffGenSetCount`. -/
theorem romanoffGenSetCount_def (g : ℕ) (x : ℝ) :
    romanoffGenSetCount g x = (romanoffGenSet g ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
  rfl

/-- Counting function $V(x) = |V \cap [1, \lfloor x \rfloor_+]|$ of `romanoffSet`. -/
noncomputable def romanoffSetCount (x : ℝ) : ℕ :=
  (romanoffSet ∩ Set.Icc 1 ⌊x⌋₊).ncard

/-- Unapplied definitional unfolding of `romanoffSetCount`. -/
theorem romanoffSetCount_def (x : ℝ) :
    romanoffSetCount x = (romanoffSet ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
  rfl

/-- Agreement `romanoffSetCount x = romanoffGenSetCount 2 x`. -/
@[simp]
theorem romanoffSetCount_eq_romanoffGenSetCount_two (x : ℝ) :
    romanoffSetCount x = romanoffGenSetCount 2 x := by
  rfl

/-- $2 + 2 g \in V_g$ via $p = 2$, $m_1 = m_2 = 1$. -/
theorem two_add_two_mul_mem_romanoffGenSet (g : ℕ) : 2 + 2 * g ∈ romanoffGenSet g :=
  ⟨2, 1, 1, Nat.prime_two, by ring⟩

/-- $3 + 2 g \in V_g$ via $p = 3$, $m_1 = m_2 = 1$. -/
theorem three_add_two_mul_mem_romanoffGenSet (g : ℕ) : 3 + 2 * g ∈ romanoffGenSet g :=
  ⟨3, 1, 1, Nat.prime_three, by ring⟩

/-- $6 \in V_+$ via $p = 2$, $m_1 = m_2 = 1$. -/
theorem six_mem_romanoffPosSet : 6 ∈ romanoffPosSet :=
  ⟨2, 1, 1, Nat.prime_two, le_rfl, le_rfl, by norm_num⟩

/-- $7 \in V_+$ via $p = 3$, $m_1 = m_2 = 1$. -/
theorem seven_mem_romanoffPosSet : 7 ∈ romanoffPosSet :=
  ⟨3, 1, 1, Nat.prime_three, le_rfl, le_rfl, by norm_num⟩

/-- $6 \in V$ via $p = 2$, $m_1 = m_2 = 1$. -/
theorem six_mem_romanoffSet : 6 ∈ romanoffSet :=
  romanoffPosSet_subset_romanoffSet six_mem_romanoffPosSet

/-- $7 \in V$ via $p = 3$, $m_1 = m_2 = 1$. -/
theorem seven_mem_romanoffSet : 7 ∈ romanoffSet :=
  romanoffPosSet_subset_romanoffSet seven_mem_romanoffPosSet

/-! ### Sublinear Upper Bound and Zero Lower Density for $k = 0$ and $k = 1$ -/

/-- Prime-set counting bound: `chenYangSet 0` is the set of primes, which has lower asymptotic
density $0$. -/
theorem lowerAsymptoticDensity_chenYangSet_zero :
    ProbabilityTheory.lowerAsymptoticDensity (chenYangSet 0) = 0 := by
  apply lowerAsymptoticDensity_eq_zero_of_le_div_sqrt_log
  refine ⟨4, by positivity, ?_⟩
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
    eventually_ge_atTop (3 : ℝ)] with x hpi hx3
  have hsub : chenYangSet 0 ∩ Set.Icc 1 ⌊x⌋₊ ⊆ ↑(Nat.primesLE ⌊x⌋₊) := by
    rintro n ⟨⟨p, hp, m, rfl⟩, _, hnx⟩
    exact Finset.mem_coe.mpr (Nat.mem_primesLE.mpr ⟨hnx, hp⟩)
  have hncard : (chenYangSet 0 ∩ Set.Icc 1 ⌊x⌋₊).ncard ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
    nlinarith [Real.sq_sqrt hlog_pos.le, Real.sqrt_nonneg (Real.log x),
      Real.one_le_sqrt.mpr hlog1]
  have hlog4 : Real.log 4 + 1 ≤ 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  calc ((chenYangSet 0 ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hncard
    _ ≤ (Real.log 4 + 1) * x / Real.log x := hpi
    _ ≤ 4 * x / Real.log x := by gcongr
    _ = 4 * (x / Real.log x) := by ring
    _ ≤ 4 * (x / Real.sqrt (Real.log x)) := by gcongr

/-- Quantitative $k = 1$ upper bound:
$\#\{n \le x : n = p + 2^{m^2}\} \ll x / \sqrt{\log x}$ eventually as $x \to \infty$. -/
theorem chenYangSet_one_ncard_le :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ((chenYangSet 1 ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) ≤ C * (x / Real.sqrt (Real.log x)) := by
  refine ⟨12, by positivity, ?_⟩
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
    eventually_ge_atTop (3 : ℝ)] with x hpi hx3
  let M : ℕ := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
  let S : Finset ℕ := (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 0 M).image
    (fun pm : ℕ × ℕ ↦ pm.1 + 2 ^ (pm.2 ^ 2))
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hsub : chenYangSet 1 ∩ Set.Icc 1 ⌊x⌋₊ ⊆ (S : Set ℕ) := by
    rintro n ⟨⟨p, hp, m, rfl⟩, _, hnx⟩
    simp only [Fin.sum_univ_one] at hnx ⊢
    have hp_le : p ≤ ⌊x⌋₊ := le_trans (Nat.le_add_right _ _) hnx
    have hm_le : m 0 ≤ M := by
      have hpow_le : (2 : ℝ) ^ (m 0 ^ 2) ≤ x := by
        calc (2 : ℝ) ^ (m 0 ^ 2) = ((2 ^ (m 0 ^ 2) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left _ _) hnx
          _ ≤ x := Nat.floor_le hx_pos.le
      have hsq_le : ((m 0 : ℝ)) ^ 2 ≤ Real.log x / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have hlog_le := Real.log_le_log (by positivity) hpow_le
        rwa [Real.log_pow, Nat.cast_pow] at hlog_le
      exact Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq_le)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(p, m 0), Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm_le⟩⟩, rfl⟩)
  have hcard : (chenYangSet 1 ∩ Set.Icc 1 ⌊x⌋₊).ncard ≤ Nat.primeCounting ⌊x⌋₊ * (M + 1) := by
    calc (chenYangSet 1 ∩ Set.Icc 1 ⌊x⌋₊).ncard
        ≤ S.card := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 0 M).card := Finset.card_image_le
      _ = Nat.primeCounting ⌊x⌋₊ * (M + 1) := by
          rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.sub_zero]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (Real.log x) := by
    have hM_le : (M : ℝ) ≤ Real.sqrt (Real.log x / Real.log 2) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlog2_pos two_pos]; linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log x / Real.log 2 ≤ 4 * Real.log x := by
      rw [div_eq_mul_inv]; nlinarith
    have hsqrt_div : Real.sqrt (Real.log x / Real.log 2) ≤ 2 * Real.sqrt (Real.log x) := by
      calc Real.sqrt (Real.log x / Real.log 2)
          ≤ Real.sqrt (4 * Real.log x) := Real.sqrt_le_sqrt hdiv_le
        _ = 2 * Real.sqrt (Real.log x) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
    have hone_le : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx1
    push_cast; linarith
  have hlog4 : Real.log 4 + 1 ≤ 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hpi4 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 4 * x / Real.log x :=
    hpi.trans (by gcongr)
  calc ((chenYangSet 1 ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (4 * x / Real.log x) * (3 * Real.sqrt (Real.log x)) :=
        mul_le_mul hpi4 hM1_le (by positivity) (by positivity)
    _ = 12 * (x / Real.sqrt (Real.log x)) := by
        set s := Real.sqrt (Real.log x)
        have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlogx_pos.le
        have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hlogx_pos).ne'
        rw [← hs_sq]; field_simp [hs_ne]; ring

/-- For $k = 1$, `chenYangSet 1` has lower asymptotic density $0$. -/
theorem lowerAsymptoticDensity_chenYangSet_one :
    ProbabilityTheory.lowerAsymptoticDensity (chenYangSet 1) = 0 :=
  lowerAsymptoticDensity_eq_zero_of_le_div_sqrt_log chenYangSet_one_ncard_le

/-! ### Representation Functions, Cauchy–Schwarz, and First Moment -/

private def tripleFlatEmb : ((ℕ × ℕ) × ℕ) ↪ (ℕ × ℕ × ℕ) :=
  ⟨fun t ↦ (t.1.1, t.1.2, t.2), fun a b h ↦ by
    rcases a with ⟨⟨a1, a2⟩, a3⟩
    rcases b with ⟨⟨b1, b2⟩, b3⟩
    dsimp only at h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    subst h1 h2 h3; rfl⟩

/-- Finite set of representations $(p, m_1, m_2)$ of $n$ as $p + g^{m_1^2} + g^{m_2^2}$ for
$g \ge 2$ (`p` prime, $m_1, m_2 \in \mathbb{N}$). -/
def repFinsetGen (g n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Nat.primesLE n ×ˢ Finset.Icc 0 n) ×ˢ Finset.Icc 0 n).filter
    fun t : (ℕ × ℕ) × ℕ ↦ n = t.1.1 + g ^ (t.1.2 ^ 2) + g ^ (t.2 ^ 2)).map tripleFlatEmb

/-- Membership characterization for `repFinsetGen` when $g \ge 2$. -/
@[simp]
theorem mem_repFinsetGen_iff {g n : ℕ} (hg : 2 ≤ g) {t : ℕ × ℕ × ℕ} :
    t ∈ repFinsetGen g n ↔ t.1.Prime ∧ n = t.1 + g ^ (t.2.1 ^ 2) + g ^ (t.2.2 ^ 2) := by
  rcases t with ⟨p, m₁, m₂⟩
  rw [repFinsetGen, Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨p', m₁'⟩, m₂'⟩, hmem, hinj⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨hpm, _⟩
    rcases Finset.mem_product.mp hpm with ⟨hpS, _⟩
    dsimp [tripleFlatEmb] at hinj
    rcases Prod.mk.inj hinj with ⟨rfl, h23⟩
    rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
    exact ⟨(Nat.mem_primesLE.mp hpS).2, hsum⟩
  · dsimp only
    rintro ⟨hp, rfl⟩
    have hm_le : ∀ m : ℕ, m ≤ p + g ^ (m ^ 2) := fun m ↦ by
      have h1 : m < g ^ m := by
        calc m < 2 ^ m := Nat.lt_two_pow_self
          _ ≤ g ^ m := Nat.pow_le_pow_left hg m
      have h2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
      have h3 : g ^ m ≤ g ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) h2
      omega
    have hp_le : p ≤ p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) := by omega
    have hm1_le : m₁ ≤ p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) := by have := hm_le m₁; omega
    have hm2_le : m₂ ≤ p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) := by have := hm_le m₂; omega
    exact ⟨((p, m₁), m₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm1_le⟩⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm2_le⟩⟩, rfl⟩, rfl⟩

/-- Representation count $r_g(n) = \#\{(p, m_1, m_2) : n = p + g^{m_1^2} + g^{m_2^2}\}$ in base
$g$. -/
def repCountGen (g n : ℕ) : ℕ :=
  (repFinsetGen g n).card

/-- Unapplied definitional unfolding of `repCountGen`. -/
theorem repCountGen_def (g n : ℕ) : repCountGen g n = (repFinsetGen g n).card := by
  rfl

/-- Representation count $r(n) = \#\{(p, m_1, m_2) : n = p + 2^{m_1^2} + 2^{m_2^2}\}$ in base
$2$. -/
def repCount (n : ℕ) : ℕ :=
  repCountGen 2 n

/-- Unapplied definitional unfolding of `repCount`. -/
theorem repCount_def (n : ℕ) : repCount n = repCountGen 2 n := by
  rfl

/-- Positive-exponent representation finset $(p, m_1, m_2)$ with $m_1, m_2 \ge 1$. -/
def repPosFinsetGen (g n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (repFinsetGen g n).filter fun t ↦ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2

/-- Positive-exponent representation count $r_{g,+}(n)$ with $m_1, m_2 \ge 1$. -/
def repPosCountGen (g n : ℕ) : ℕ :=
  (repPosFinsetGen g n).card

/-- Pointwise bound $r_{g,+}(n) \le r_g(n)$. -/
theorem repPosCountGen_le_repCountGen (g n : ℕ) : repPosCountGen g n ≤ repCountGen g n :=
  Finset.card_filter_le _ _

/-- For $g \ge 2$, $r_g(n) \ne 0$ if and only if $n \in V_g$. -/
theorem repCountGen_ne_zero_iff {g n : ℕ} (hg : 2 ≤ g) :
    repCountGen g n ≠ 0 ↔ n ∈ romanoffGenSet g := by
  rw [repCountGen_def, Finset.card_ne_zero]
  constructor
  · rintro ⟨⟨p, m₁, m₂⟩, hmem⟩
    rcases (mem_repFinsetGen_iff hg).mp hmem with ⟨hp, hsum⟩
    exact ⟨p, m₁, m₂, hp, hsum⟩
  · rintro ⟨p, m₁, m₂, hp, hsum⟩
    exact ⟨(p, m₁, m₂), (mem_repFinsetGen_iff hg).mpr ⟨hp, hsum⟩⟩

/-- Support of `repPosCountGen` on `[1, ⌊x⌋₊]` embeds into `romanoffPosSet ∩ [1, ⌊x⌋₊]` for
$g = 2$. -/
theorem card_filter_repPosCountGen_two_le (x : ℝ) :
    ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ repPosCountGen 2 n ≠ 0).card ≤
      (romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
  have hsub : ↑((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ repPosCountGen 2 n ≠ 0) ⊆
      romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊ := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨p, m₁, m₂⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn.2)
    simp only [repPosFinsetGen, Finset.mem_filter, mem_repFinsetGen_iff (le_refl 2)] at hmem
    exact ⟨⟨p, m₁, m₂, hmem.1.1, hmem.2.1, hmem.2.2, hmem.1.2⟩, hn.1⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)

/-- Cauchy–Schwarz inequality on the representation function:
$\bigl(\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n)\bigr)^2 \le
V_g(x) \sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n)^2$. -/
theorem sq_sum_repCountGen_le {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ)) ^ 2 ≤
      (romanoffGenSetCount g x : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2 := by
  let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ repCountGen g n ≠ 0
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) =
      ∑ n ∈ S, 1 * (repCountGen g n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h0
    · rw [one_mul]
    · push Not at h0; simp [h0]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ (repCountGen g n : ℝ))
  have hcard_eq : S.card = romanoffGenSetCount g x := by
    rw [romanoffGenSetCount_def, ← Set.ncard_coe_finset]
    congr 1; ext n
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc, repCountGen_ne_zero_iff hg, and_comm]
  have hsq_le : ∑ n ∈ S, (repCountGen g n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [hsum_eq]
  refine hcs.trans ?_
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq]
  exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)

/-- Base-$2$ Cauchy–Schwarz inequality:
$\bigl(\sum_{1 \le n \le \lfloor x \rfloor_+} r(n)\bigr)^2 \le
V(x) \sum_{1 \le n \le \lfloor x \rfloor_+} r(n)^2$. -/
theorem sq_sum_repCount_le (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ)) ^ 2 ≤
      (romanoffSetCount x : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ) ^ 2 := by
  simpa only [repCount_def, romanoffSetCount_eq_romanoffGenSetCount_two] using
    sq_sum_repCountGen_le (le_refl 2) x

/-- Cauchy–Schwarz inequality for positive-exponent representations $m_1, m_2 \ge 1$. -/
theorem sq_sum_repPosCountGen_two_le (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repPosCountGen 2 n : ℝ)) ^ 2 ≤
      ((romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ) ^ 2 := by
  let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ repPosCountGen 2 n ≠ 0
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repPosCountGen 2 n : ℝ) =
      ∑ n ∈ S, 1 * (repPosCountGen 2 n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h0
    · rw [one_mul]
    · push Not at h0; simp [h0]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ (repPosCountGen 2 n : ℝ))
  have hsq_le : ∑ n ∈ S, (repPosCountGen 2 n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [repCount_def]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (repPosCountGen_le_repCountGen 2 n)) 2
  rw [hsum_eq]
  refine hcs.trans ?_
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact mul_le_mul (Nat.cast_le.mpr (card_filter_repPosCountGen_two_le x)) hsq_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Lower bound on the first moment of $r_{g,+}(n)$: for $g \ge 2$ and $x \ge 3$,
$\sum_{1 \le n \le \lfloor x \rfloor_+} r_{g,+}(n) \ge \pi(\lfloor x / 3 \rfloor_+) \cdot
\lfloor \sqrt{\log(x / 3) / \log g} \rfloor_+^2$,
obtained from triples $(p, m_1, m_2)$ with $p \le x / 3$ and $1 \le m_1, m_2 \le
\lfloor \sqrt{\log(x / 3) / \log g} \rfloor_+$. -/
theorem sum_repPosCountGen_ge_primeCounting {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 3 ≤ x) :
    Nat.primeCounting ⌊x / 3⌋₊ * ⌊Real.sqrt (Real.log (x / 3) / Real.log g)⌋₊ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repPosCountGen g n := by
  let M : ℕ := ⌊Real.sqrt (Real.log (x / 3) / Real.log g)⌋₊
  let T : Finset (ℕ × ℕ × ℕ) :=
    ((Nat.primesLE ⌊x / 3⌋₊ ×ˢ Finset.Icc 1 M) ×ˢ Finset.Icc 1 M).map tripleFlatEmb
  have hx3_pos : 0 < x / 3 := by linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hpow_le : ∀ m ∈ Finset.Icc 1 M, ((g ^ (m ^ 2) : ℕ) : ℝ) ≤ x / 3 := fun m hm ↦ by
    have hm_le : (m : ℝ) ≤ Real.sqrt (Real.log (x / 3) / Real.log g) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hsq_le : (m : ℝ) ^ 2 ≤ Real.log (x / 3) / Real.log g := by
      have hnn : 0 ≤ Real.log (x / 3) / Real.log g :=
        div_nonneg (Real.log_nonneg (by linarith)) hlogg_pos.le
      calc (m : ℝ) ^ 2 ≤ (Real.sqrt (Real.log (x / 3) / Real.log g)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
        _ = Real.log (x / 3) / Real.log g := Real.sq_sqrt hnn
    have hmul_le : Real.log g * ((m ^ 2 : ℕ) : ℝ) ≤ Real.log (x / 3) := by
      rw [mul_comm, Nat.cast_pow]; exact (le_div_iff₀ hlogg_pos).mp hsq_le
    have hexp := Real.exp_le_exp.mpr hmul_le
    rw [Real.exp_log hx3_pos, ← Real.rpow_def_of_pos hg_pos, Real.rpow_natCast,
      ← Nat.cast_pow] at hexp
    exact hexp
  let φ : ℕ × ℕ × ℕ → ℕ := fun t ↦ t.1 + g ^ (t.2.1 ^ 2) + g ^ (t.2.2 ^ 2)
  have hmaps : ∀ t ∈ T, φ t ∈ Finset.Icc 1 ⌊x⌋₊ := fun t ht ↦ by
    rcases Finset.mem_map.mp ht with ⟨⟨⟨p, m₁⟩, m₂⟩, hprod, rfl⟩
    rcases Finset.mem_product.mp hprod with ⟨hpm1, hm₂⟩
    rcases Finset.mem_product.mp hpm1 with ⟨hpS, hm₁⟩
    rcases Nat.mem_primesLE.mp hpS with ⟨hp_le, hp⟩
    have hp_real : (p : ℝ) ≤ x / 3 := (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx3_pos.le)
    have hm1_real := hpow_le m₁ hm₁
    have hm2_real := hpow_le m₂ hm₂
    have hp_pos : 1 ≤ p := hp.pos
    have hsum_real : ((p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) : ℕ) : ℝ) ≤ x := by
      push_cast at hm1_real hm2_real ⊢; linarith
    change p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) ∈ Finset.Icc 1 ⌊x⌋₊
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hsum_real⟩
  have hfib : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (T.filter fun t ↦ φ t = n) ⊆ repPosFinsetGen g n := by
    intro n _ t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
    rcases Finset.mem_map.mp htT with ⟨⟨⟨p, m₁⟩, m₂⟩, hprod, rfl⟩
    rcases Finset.mem_product.mp hprod with ⟨hpm1, hm₂⟩
    rcases Finset.mem_product.mp hpm1 with ⟨hpS, hm₁⟩
    exact Finset.mem_filter.mpr ⟨(mem_repFinsetGen_iff hg).mpr
      ⟨(Nat.mem_primesLE.mp hpS).2, rfl⟩, (Finset.mem_Icc.mp hm₁).1, (Finset.mem_Icc.mp hm₂).1⟩
  have hcard_T : T.card = Nat.primeCounting ⌊x / 3⌋₊ * M ^ 2 := by
    simp only [T, card_map, card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc,
      Nat.add_sub_cancel, sq, mul_assoc]
  rw [← hcard_T, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_le_sum fun n hn ↦ Finset.card_le_card (hfib n hn)

/-- First-moment bound for `repCountGen`: for $g \ge 2$ and $x \ge 3$,
$\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n) \ge \pi(\lfloor x / 3 \rfloor_+) \cdot
\lfloor \sqrt{\log(x / 3) / \log g} \rfloor_+^2$. -/
theorem sum_repCountGen_ge_primeCounting {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 3 ≤ x) :
    Nat.primeCounting ⌊x / 3⌋₊ * ⌊Real.sqrt (Real.log (x / 3) / Real.log g)⌋₊ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repCountGen g n :=
  (sum_repPosCountGen_ge_primeCounting hg hx).trans
    (Finset.sum_le_sum fun n _ ↦ repPosCountGen_le_repCountGen g n)

/-- Base-$2$ first-moment bound. -/
theorem sum_repCount_ge_primeCounting {x : ℝ} (hx : 3 ≤ x) :
    Nat.primeCounting ⌊x / 3⌋₊ * ⌊Real.sqrt (Real.log (x / 3) / Real.log 2)⌋₊ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repCount n := by
  simpa only [repCount_def, Nat.cast_ofNat] using sum_repCountGen_ge_primeCounting (le_refl 2) hx

/-- Quantitative linear lower bound on the positive-exponent first moment:
for every $g \ge 2$, $\sum_{1 \le n \le \lfloor x \rfloor_+} r_{g,+}(n) \gg_g x$. -/
theorem exists_linear_lower_sum_repPosCountGen {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repPosCountGen g n : ℝ)) := by
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (96 * Real.log g), by positivity, ?_⟩
  let X₀ : ℝ := max 90 (3 * Real.exp (4 * Real.log g))
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hx90 : 90 ≤ x := (le_max_left _ _).trans hx
  have hx_exp : 3 * Real.exp (4 * Real.log g) ≤ x := (le_max_right _ _).trans hx
  set y : ℝ := x / 3
  have hy30 : 30 ≤ y := by dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hpi_ge := Chebyshev.pi_ge' (x := y) (by linarith)
  have hlog_add2 : Real.log (y + 2) ≤ (y - 1) * (Real.log 2 / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (y + 2) / 8) (by positivity)
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by positivity) (by norm_num), hlog8] at h1
    have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hy_half : y / 2 ≤ y - 1 := by linarith
  have hpi_lin : y * Real.log 2 / (4 * Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
    have hnum : y * Real.log 2 / 4 ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by nlinarith
    calc y * Real.log 2 / (4 * Real.log y)
        = (y * Real.log 2 / 4) / Real.log y := by ring
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y :=
          div_le_div_of_nonneg_right hnum hlogy_pos.le
      _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := hpi_ge
  have hratio_ge : 4 ≤ Real.log y / Real.log g := by
    rw [le_div_iff₀ hlogg_pos]
    have hy_exp : Real.exp (4 * Real.log g) ≤ y := by dsimp [y]; linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy_exp
  set s : ℝ := Real.sqrt (Real.log y / Real.log g)
  have hs_ge2 : 2 ≤ s := by
    have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    exact Real.sqrt_le_sqrt hratio_ge
  have hfloor_ge : s / 2 ≤ (⌊s⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one s
    linarith
  have hfloor_sq : Real.log y / (4 * Real.log g) ≤ ((⌊s⌋₊ : ℝ)) ^ 2 := by
    have hs_sq : s ^ 2 = Real.log y / Real.log g := Real.sq_sqrt (by positivity)
    calc Real.log y / (4 * Real.log g) = (s / 2) ^ 2 := by rw [div_pow, hs_sq]; ring
      _ ≤ ((⌊s⌋₊ : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hfloor_ge 2
  have hcomb := sum_repPosCountGen_ge_primeCounting hg (x := x) (by linarith)
  have hx_eq : x = 3 * y := by dsimp [y]; ring
  calc Real.log 2 / (96 * Real.log g) * x
      = (y * Real.log 2 / (4 * Real.log y)) * (Real.log y / (4 * Real.log g)) / 2 := by
          rw [hx_eq]; field_simp [hlogy_pos.ne', hlogg_pos.ne']; ring
    _ ≤ (y * Real.log 2 / (4 * Real.log y)) * (Real.log y / (4 * Real.log g)) :=
        half_le_self (by positivity)
    _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * ((⌊s⌋₊ : ℝ)) ^ 2 :=
        mul_le_mul hpi_lin hfloor_sq (by positivity) (Nat.cast_nonneg _)
    _ = ((Nat.primeCounting ⌊x / 3⌋₊ *
          ⌊Real.sqrt (Real.log (x / 3) / Real.log g)⌋₊ ^ 2 : ℕ) : ℝ) := by
        dsimp [y, s]; push_cast; rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repPosCountGen g n : ℝ) := by exact_mod_cast hcomb

/-- Quantitative linear lower bound on the first moment of `repCountGen`:
for every $g \ge 2$, $\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n) \gg_g x$. -/
theorem exists_linear_lower_sum_repCountGen {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ)) := by
  obtain ⟨c, hc, hev⟩ := exists_linear_lower_sum_repPosCountGen hg
  refine ⟨c, hc, hev.mono fun x hx ↦ hx.trans (Finset.sum_le_sum fun n _ ↦ ?_)⟩
  exact_mod_cast repPosCountGen_le_repCountGen g n

/-- Base-$2$ linear lower bound on the first moment:
$\sum_{1 \le n \le \lfloor x \rfloor_+} r(n) \gg x$. -/
theorem exists_linear_lower_sum_repCount :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ)) := by
  obtain ⟨c, hc, hev⟩ := exists_linear_lower_sum_repCountGen (le_refl 2)
  exact ⟨c, hc, hev.mono fun x hx ↦ by simpa only [repCount_def] using hx⟩

/-! ### Exponent-Difference Diagonal and Second-Moment Quadruple Expansion -/

/-- Exponent-square power difference
$h_g(m_1, m_2, k_1, k_2) = g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2} \in \mathbb{Z}$. -/
def expQuadDiffGen (g m₁ m₂ k₁ k₂ : ℕ) : ℤ :=
  (g : ℤ) ^ (m₁ ^ 2) + (g : ℤ) ^ (m₂ ^ 2) - (g : ℤ) ^ (k₁ ^ 2) - (g : ℤ) ^ (k₂ ^ 2)

/-- Unapplied definitional unfolding of `expQuadDiffGen`. -/
theorem expQuadDiffGen_def (g m₁ m₂ k₁ k₂ : ℕ) :
    expQuadDiffGen g m₁ m₂ k₁ k₂ =
      (g : ℤ) ^ (m₁ ^ 2) + (g : ℤ) ^ (m₂ ^ 2) - (g : ℤ) ^ (k₁ ^ 2) - (g : ℤ) ^ (k₂ ^ 2) := by
  rfl

/-- Base-$2$ exponent-square power difference
$h(m_1, m_2, k_1, k_2) = 2^{m_1^2} + 2^{m_2^2} - 2^{k_1^2} - 2^{k_2^2}$. -/
def expQuadDiff (m₁ m₂ k₁ k₂ : ℕ) : ℤ :=
  expQuadDiffGen 2 m₁ m₂ k₁ k₂

/-- Unapplied definitional unfolding of `expQuadDiff`. -/
theorem expQuadDiff_def (m₁ m₂ k₁ k₂ : ℕ) :
    expQuadDiff m₁ m₂ k₁ k₂ =
      (2 : ℤ) ^ (m₁ ^ 2) + (2 : ℤ) ^ (m₂ ^ 2) - (2 : ℤ) ^ (k₁ ^ 2) - (2 : ℤ) ^ (k₂ ^ 2) := by
  rfl

private lemma pow_add_pow_eq_iff {g a b c d : ℕ} (hg : 2 ≤ g) :
    g ^ a + g ^ b = g ^ c + g ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    have haux : ∀ {u v w z : ℕ}, u ≤ v → w ≤ z → u ≤ w →
        g ^ u + g ^ v = g ^ w + g ^ z → u = w ∧ v = z := by
      intro u v w z huv hwz huw hsum
      have hu_eq : u = w := by
        by_contra hne
        have hlt : u < w := lt_of_le_of_ne huw hne
        have hdvd_rhs : g ^ (u + 1) ∣ g ^ w + g ^ z :=
          dvd_add (Nat.pow_dvd_pow g hlt) (Nat.pow_dvd_pow g (hlt.trans_le hwz))
        rw [← hsum] at hdvd_rhs
        by_cases huv_eq : u = v
        · subst huv_eq
          have h2 : g ^ u * g ∣ g ^ u * 2 := by
            rw [← pow_succ, mul_two]
            exact hdvd_rhs
          have hgp : g ∣ 2 := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp h2
          rcases eq_or_lt_of_le hg with rfl | hgt2
          · have hlt_z : u + 1 ≤ z := hlt.trans_le hwz
            have hge_rhs : 2 * 2 ^ (u + 1) ≤ 2 ^ w + 2 ^ z := by
              have h1 : 2 ^ (u + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hlt
              have h2' : 2 ^ (u + 1) ≤ 2 ^ z := Nat.pow_le_pow_right two_pos hlt_z
              omega
            have hlhs_eq : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [pow_succ, mul_two]
            have hpos_pow : 0 < 2 ^ (u + 1) := Nat.pow_pos two_pos
            omega
          · have := Nat.le_of_dvd two_pos hgp; omega
        · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
          have hdvd_v : g ^ (u + 1) ∣ g ^ v := Nat.pow_dvd_pow g huv_lt
          have hdvd_u : g ^ (u + 1) ∣ g ^ u :=
            (Nat.dvd_add_left hdvd_v).mp hdvd_rhs
          have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd_u
          have hlt_pow : g ^ u < g ^ (u + 1) := Nat.pow_lt_pow_right (by omega : 1 < g) (by omega)
          omega
      subst hu_eq
      have hvz_pow : g ^ v = g ^ z := Nat.add_left_cancel hsum
      exact ⟨rfl, Nat.pow_right_injective hg hvz_pow⟩
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rcases le_total a c with hac | hca
      · exact Or.inl (haux hab hcd hac heq)
      · obtain ⟨hc, hd⟩ := haux hcd hab hca heq.symm
        exact Or.inl ⟨hc.symm, hd.symm⟩
    · rcases le_total a d with had | hda
      · obtain ⟨ha, hb⟩ := haux hab hdc had (by omega)
        exact Or.inr ⟨ha, hb⟩
      · obtain ⟨hd, hc⟩ := haux hdc hab hda (by omega)
        exact Or.inr ⟨hd.symm, hc.symm⟩
    · rcases le_total b c with hbc | hcb
      · obtain ⟨hb, ha⟩ := haux hba hcd hbc (by omega)
        exact Or.inr ⟨ha, hb⟩
      · obtain ⟨hc, hd⟩ := haux hcd hba hcb (by omega)
        exact Or.inr ⟨hd.symm, hc.symm⟩
    · rcases le_total b d with hbd | hdb
      · obtain ⟨hb, ha⟩ := haux hba hdc hbd (by omega)
        exact Or.inl ⟨ha, hb⟩
      · obtain ⟨hd, hc⟩ := haux hdc hba hdb (by omega)
        exact Or.inl ⟨hc.symm, hd.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- Diagonal characterization: for $g \ge 2$,
$g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2} = 0$ if and only if
$(m_1 = k_1 \land m_2 = k_2) \lor (m_1 = k_2 \land m_2 = k_1)$. -/
theorem expQuadDiffGen_eq_zero_iff {g m₁ m₂ k₁ k₂ : ℕ} (hg : 2 ≤ g) :
    expQuadDiffGen g m₁ m₂ k₁ k₂ = 0 ↔ (m₁ = k₁ ∧ m₂ = k₂) ∨ (m₁ = k₂ ∧ m₂ = k₁) := by
  have hsq_inj : ∀ {u v : ℕ}, u ^ 2 = v ^ 2 ↔ u = v := fun {u v} ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ h ▸ rfl⟩
  have h1 : expQuadDiffGen g m₁ m₂ k₁ k₂ = 0 ↔
      g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) = g ^ (k₁ ^ 2) + g ^ (k₂ ^ 2) := by
    rw [expQuadDiffGen_def]
    constructor
    · intro h
      have hz : ((g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) : ℕ) : ℤ) =
          ((g ^ (k₁ ^ 2) + g ^ (k₂ ^ 2) : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast hz
    · intro h
      have hz := congr_arg (Nat.cast : ℕ → ℤ) h
      push_cast at hz; linarith
  rw [h1, pow_add_pow_eq_iff hg, hsq_inj, hsq_inj, hsq_inj, hsq_inj]

/-- Base-$2$ set-equality diagonal characterization:
$h(m_1, m_2, k_1, k_2) = 0 \iff \{m_1, m_2\} = \{k_1, k_2\}$. -/
theorem expQuadDiff_eq_zero_iff {m₁ m₂ k₁ k₂ : ℕ} :
    expQuadDiff m₁ m₂ k₁ k₂ = 0 ↔
      ({m₁, m₂} : Finset ℕ) = ({k₁, k₂} : Finset ℕ) := by
  rw [expQuadDiff, expQuadDiffGen_eq_zero_iff (le_refl 2)]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm m₁ m₂
  · intro hset
    have hm1 : m₁ ∈ ({k₁, k₂} : Finset ℕ) := hset ▸ Finset.mem_insert_self m₁ {m₂}
    have hm2 : m₂ ∈ ({k₁, k₂} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)
    have hk1 : k₁ ∈ ({m₁, m₂} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_self k₁ {k₂}
    have hk2 : k₂ ∈ ({m₁, m₂} : Finset ℕ) :=
      hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hk1 hk2
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> omega

/-- Second-moment quadruple expansion: for $g \ge 2$ and $x \ge 1$,
$\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n)^2$ is bounded above by the sum over all quadruples
$(m_1, m_2, k_1, k_2) \in [0, \lfloor \sqrt{\log x / \log g} \rfloor_+]^4$ of the number of prime
pairs $(p, q) \in [1, \lfloor x \rfloor_+]^2$ satisfying
$q - p = g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2}$. -/
theorem sum_sq_repCountGen_le_quadruples {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 ≤ x) :
    let M := ⌊Real.sqrt (Real.log x / Real.log g)⌋₊
    let B := (Finset.Icc 0 M ×ˢ Finset.Icc 0 M) ×ˢ (Finset.Icc 0 M ×ˢ Finset.Icc 0 M)
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repCountGen g n ^ 2 ≤
      ∑ mk ∈ B, (((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
        fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 =
          expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card) := by
  intro M B
  have hx_pos : 0 < x := by linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  let LHS := (Finset.Icc 1 ⌊x⌋₊).biUnion fun n ↦
    (repFinsetGen g n ×ˢ repFinsetGen g n)
  let RHS := B.biUnion fun mk ↦
    ((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
      fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 = expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).map
      ⟨fun pq ↦ ((pq.1, mk.1.1, mk.1.2), (pq.2, mk.2.1, mk.2.2)), fun _ _ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1⟩
  have hdisj_lhs : (Finset.Icc 1 ⌊x⌋₊ : Set ℕ).PairwiseDisjoint
      (fun n ↦ repFinsetGen g n ×ˢ repFinsetGen g n) := by
    intro n₁ _ n₂ _ hne
    change Disjoint (repFinsetGen g n₁ ×ˢ repFinsetGen g n₁)
      (repFinsetGen g n₂ ×ˢ repFinsetGen g n₂)
    rw [Finset.disjoint_left]
    rintro ⟨t₁, _⟩ h1 h2
    have hn1 := ((mem_repFinsetGen_iff hg).mp (Finset.mem_product.mp h1).1).2
    have hn2 := ((mem_repFinsetGen_iff hg).mp (Finset.mem_product.mp h2).1).2
    exact hne (hn1.trans hn2.symm)
  have hlhs_card : LHS.card = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repCountGen g n ^ 2 := by
    rw [Finset.card_biUnion hdisj_lhs]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.card_product, sq, repCountGen_def]
  have hrhs_card : RHS.card ≤ ∑ mk ∈ B, (((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
      fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 =
        expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun mk _ ↦ ?_)
    rw [Finset.card_map]
  have hexp_le : ∀ {p m₁ m₂ n : ℕ}, n ≤ ⌊x⌋₊ → n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) →
      p ≤ ⌊x⌋₊ ∧ m₁ ≤ M ∧ m₂ ≤ M := by
    intro p m₁ m₂ n hnx hsum
    have hbound : ∀ m : ℕ, g ^ (m ^ 2) ≤ ⌊x⌋₊ → m ≤ M := fun m hgm ↦ by
      have hpow_real : (g : ℝ) ^ (m ^ 2) ≤ x := by
        calc (g : ℝ) ^ (m ^ 2) = ((g ^ (m ^ 2) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hgm
          _ ≤ x := Nat.floor_le hx_pos.le
      have hsq_le : ((m : ℝ)) ^ 2 ≤ Real.log x / Real.log g := by
        rw [le_div_iff₀ hlogg_pos]
        have hlog := Real.log_le_log (pow_pos hg_pos (m ^ 2)) hpow_real
        rwa [Real.log_pow, Nat.cast_pow] at hlog
      exact Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _)
        (div_nonneg (Real.log_nonneg hx) hlogg_pos.le)).mpr hsq_le)
    exact ⟨by omega, hbound m₁ (by omega), hbound m₂ (by omega)⟩
  have hsub : LHS ⊆ RHS := by
    rintro ⟨⟨p, m₁, m₂⟩, ⟨q, k₁, k₂⟩⟩ hmem
    simp only [LHS, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product,
      mem_repFinsetGen_iff hg] at hmem
    rcases hmem with ⟨n, ⟨_, hnx⟩, ⟨hp, hn1⟩, ⟨hq, hn2⟩⟩
    obtain ⟨hp_le, hm1, hm2⟩ := hexp_le hnx hn1
    obtain ⟨hq_le, hk1, hk2⟩ := hexp_le hnx hn2
    refine Finset.mem_biUnion.mpr ⟨((m₁, m₂), (k₁, k₂)), ?_, ?_⟩
    · simp only [B, Finset.mem_product, Finset.mem_Icc, zero_le, true_and]
      exact ⟨⟨hm1, hm2⟩, ⟨hk1, hk2⟩⟩
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Nat.mem_primesLE]
      refine ⟨(p, q), ⟨⟨⟨hp_le, hp⟩, ⟨hq_le, hq⟩⟩, ?_⟩, rfl⟩
      rw [expQuadDiffGen_def]
      have hz := congr_arg (Nat.cast : ℕ → ℤ) (hn1.symm.trans hn2)
      push_cast at hz; linarith
  exact hlhs_card ▸ (Finset.card_le_card hsub).trans hrhs_card

/-- Base-$2$ second-moment quadruple bound. -/
theorem sum_sq_repCount_le_quadruples {x : ℝ} (hx : 1 ≤ x) :
    let M := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
    let B := (Finset.Icc 0 M ×ˢ Finset.Icc 0 M) ×ˢ (Finset.Icc 0 M ×ˢ Finset.Icc 0 M)
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, repCount n ^ 2 ≤
      ∑ mk ∈ B, (((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
        fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 =
          expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).card) := by
  dsimp only
  have h := sum_sq_repCountGen_le_quadruples (g := 2) (le_refl 2) hx
  dsimp only at h
  rw [Nat.cast_ofNat] at h
  simp_rw [repCount_def, expQuadDiff]
  exact h

end Papers.arxiv_2201_12783
