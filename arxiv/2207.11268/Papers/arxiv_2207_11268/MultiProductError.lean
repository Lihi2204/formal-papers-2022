module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_11268.ExtrapolationWeights
public import Papers.arxiv_2207_11268.ProductFormula

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multi-Product Formula Operator and Expectation-Value Error Cancellation

This module formalizes Definition 2.2 (`\label{eqn:multiproduct}`, `main.tex:261-275`),
Section 2.1 (repaired `\label{eqn:multi_expectation}`, `main.tex:288-298`),
Appendix A (`\label{Appendix:mpf_errors}`, `main.tex:583-603`),
and Appendix C (`\label{Appendix:extrap_properties}`, `main.tex:646-685`) of `arXiv:2207.11268`.

## Main definitions

- `Papers.arxiv_2207_11268.multiProductFormula`: general multi-product linear combination
  $M_{l,F}(t) = \sum_{j=1}^l a_j F(t / k_j)^{k_j}$.
- `Papers.arxiv_2207_11268.multiProductFormulaFirstOrder` and
  `Papers.arxiv_2207_11268.multiProductFormulaSuzuki`: first-order $M_{l,1}(t)$ and
  symmetric $2\chi$-order $M_{l,2\chi}(t)$ multi-product formulas.
- `Papers.arxiv_2207_11268.expectationValue`: Hilbert-space expectation value
  $\langle \psi | U^\dagger O U | \psi \rangle$.
- `Papers.arxiv_2207_11268.classicalMPFExpectation`: classical linear combination of
  per-circuit expectation values $\sum_{j=1}^l a_j \langle \psi | (S(t/k_j)^{k_j})^\dagger O
  S(t/k_j)^{k_j} | \psi \rangle$ without quantum cross-terms.

## Main results

- `Papers.arxiv_2207_11268.mpf_series_cancellation_bound` and
  `Papers.arxiv_2207_11268.mpf_series_cancellation_isBigO`: unified Banach-space error
  cancellation theorems giving explicit remainder bounds scaled by $\|\vec{a}\|_1$ and
  $(\max_j (\alpha k_j)^{-1})^{\eta(l-1)}$, and the corresponding `O((\alpha k_1)^{-\eta(l-1)})`
  asymptotic law.
- `Papers.arxiv_2207_11268.mpf_firstOrder_operator_error_bound` and
  `Papers.arxiv_2207_11268.mpf_firstOrder_operator_error_isBigO`: Appendix A operator error
  cancellation $\|M_{l,1}(t) - e^{-i H t}\| = O((\alpha k_1)^{-l})$.
- `Papers.arxiv_2207_11268.mpf_suzuki_operator_error_bound` and
  `Papers.arxiv_2207_11268.mpf_suzuki_operator_error_isBigO`: symmetric $2\chi$-order
  operator error cancellation $\|M_{l,2\chi}(t) - e^{-i H t}\| = O((\alpha k_1)^{-2(\chi+l-1)})$.
- `Papers.arxiv_2207_11268.expectationValue_split`: Appendix C four-term expansion separating
  the exact expectation, linear error terms, and quadratic $E_j^\dagger O E_j$ term.
- `Papers.arxiv_2207_11268.classicalMPFExpectation_firstOrder_error_isBigO` and
  `Papers.arxiv_2207_11268.classicalMPFExpectation_suzuki_error_isBigO`: Appendix C and
  repaired `\label{eqn:multi_expectation}` cross-term-free expectation-value extrapolation theorems
  proving cancellation through orders $O((\alpha k_1)^{-l})$ and $O((\alpha k_1)^{-2(\chi+l-1)})$
  respectively, including cancellation of the quadratic $E_j^\dagger O E_j$ contribution via
  additive closure of the MPF error-exponent semigroups.
-/

public section

namespace Papers.arxiv_2207_11268

open Asymptotics Filter Finset
open scoped Topology InnerProductSpace

section OperatorMPF

variable {A : Type*}

/-- General multi-product formula `M_{l, F}(t) = ∑_{j=1}^l a_j F(t / k_j)^{k_j}`
(Definition 2.2, `main.tex:265`). -/
@[expose]
noncomputable def multiProductFormula [Ring A] [Algebra ℂ A] {l : ℕ}
    (a : Fin l → ℝ) (k : Fin l → ℕ) (F : ℂ → A) (t : ℂ) : A :=
  ∑ j : Fin l, (a j : ℂ) • F (t / (k j : ℂ)) ^ k j

/-- First-order `S₁`-based multi-product formula `M_{l, 1}(t)` (`main.tex:599`). -/
@[expose]
noncomputable def multiProductFormulaFirstOrder [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    [IsTopologicalRing A] {l : ℕ} (a : Fin l → ℝ) (k : Fin l → ℕ) (H : List A) (t : ℂ) : A :=
  multiProductFormula a k (lieTrotter H) t

/-- Symmetric `2χ`-order Suzuki-based multi-product formula `M_{l, 2χ}(t)` (`main.tex:265`). -/
@[expose]
noncomputable def multiProductFormulaSuzuki [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    [IsTopologicalRing A] {l : ℕ} (a : Fin l → ℝ) (k : Fin l → ℕ) (H : List A) (χ : ℕ)
    (t : ℂ) : A :=
  multiProductFormula a k (suzukiFormula H χ) t

private lemma mpfExponent_pos {symm : Bool} {χ : ℕ} (hχ : 1 ≤ χ) (n : ℕ) :
    0 < mpfExponent symm χ n := by
  cases symm <;> simp only [mpfExponent_true, mpfExponent_false] <;> omega

private lemma mpfExponent_mem_lt {symm : Bool} {χ l m : ℕ}
    (hm_lt : m < mpfExponent symm χ (l - 1))
    (hex : ∃ s : ℕ, m = mpfExponent symm χ s) :
    ∃ n : Fin (l - 1), m = mpfExponent symm χ n.1 := by
  rcases hex with ⟨s, rfl⟩
  have hsl : s < l - 1 := by
    cases symm <;> simp only [mpfExponent_true, mpfExponent_false] at hm_lt <;> omega
  exact ⟨⟨s, hsl⟩, rfl⟩

/-- Unified Banach-space MPF series-cancellation bound: if `F(m)` admits an absolutely convergent
`1/m`-power series `∑_{n=0}^∞ m^{-n} c_n` whose non-zero coefficients for `n ≥ 1` occur only at
exponents in `{mpfExponent symm χ s | s ∈ ℕ}`, then any valid MPF weight vector `a` cancels every
term below `N = mpfExponent symm χ (l - 1)` under every scaling `k ↦ α • k`, leaving a remainder
explicitly bounded by `M * ‖a‖₁ * (max_j (α k_j)⁻¹)^N`. -/
theorem mpf_series_cancellation_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {symm : Bool} {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l) {k : Fin l → ℕ} (hk : ∀ j, 1 ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights symm χ k a)
    {c : ℕ → E} {r : ℝ}
    (hvanish : ∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent symm χ s) → c m = 0)
    (hsumm : ∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • c m‖)
    {F : ℕ → E}
    (hhas : ∀ m : ℕ, 1 ≤ m → (m : ℝ)⁻¹ < r → HasSum (fun n ↦ ((m : ℂ) ^ n)⁻¹ • c n) (F m)) :
    ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ M ≥ 0, ∀ α : ℕ, 1 ≤ α → (∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ ρ) →
        ‖∑ j : Fin l, (a j : ℂ) • F (α * k j) - c 0‖ ≤
          M * conditionNumber a *
            (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ^ mpfExponent symm χ (l - 1) := by
  intro ρ hρ_pos hρ_lt
  set N : ℕ := mpfExponent symm χ (l - 1)
  have hN_pos : 0 < N := mpfExponent_pos hχ (l - 1)
  have hρ_summ : Summable fun n : ℕ ↦ ρ ^ n * ‖c n‖ := by
    have h := hsumm (ρ : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]; exact hρ_lt)
    refine h.congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]
  have hshift : Summable fun m : ℕ ↦ ρ ^ m * ‖c (m + N)‖ := by
    have h1 : Summable fun m : ℕ ↦ ρ ^ (m + N) * ‖c (m + N)‖ :=
      (summable_nat_add_iff N).mpr hρ_summ
    have h2 := h1.mul_left ((ρ ^ N)⁻¹)
    refine h2.congr fun m ↦ ?_
    have hρN : ρ ^ N ≠ 0 := ne_of_gt (pow_pos hρ_pos N)
    rw [pow_add]
    field_simp [hρN]
  set M : ℝ := ∑' m : ℕ, ρ ^ m * ‖c (m + N)‖
  have hM_nonneg : 0 ≤ M :=
    tsum_nonneg fun m ↦ mul_nonneg (pow_nonneg (le_of_lt hρ_pos) m) (norm_nonneg _)
  refine ⟨M, hM_nonneg, fun α hα hα_le ↦ ?_⟩
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set uMax : ℝ := Finset.univ.sup' hne fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹
  have ha_scale : IsMPFWeights symm χ (fun j ↦ α * k j) a := isMPFWeights_scale ha hα
  have htail_bound : ∀ j : Fin l,
      ‖F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n‖ ≤
        M * uMax ^ N := by
    intro j
    have hkj : 1 ≤ α * k j := Nat.mul_le_mul hα (hk j)
    have hkj_pos : (0 : ℝ) < ((α * k j : ℕ) : ℝ) := by exact_mod_cast hkj
    have huj_le : ((α * k j : ℕ) : ℝ)⁻¹ ≤ ρ := hα_le j
    have huj_lt : ((α * k j : ℕ) : ℝ)⁻¹ < r := lt_of_le_of_lt huj_le hρ_lt
    have huj_le_max : ((α * k j : ℕ) : ℝ)⁻¹ ≤ uMax :=
      Finset.le_sup' (f := fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) (Finset.mem_univ j)
    have hFhas := hhas (α * k j) hkj huj_lt
    have htail_has : HasSum (fun m : ℕ ↦ (((α * k j : ℕ) : ℂ) ^ (m + N))⁻¹ • c (m + N))
        (F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n) := by
      have hiff := (hasSum_nat_add_iff'
        (f := fun n ↦ (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n) N).mpr hFhas
      simpa using hiff
    have hnorm_summ : Summable fun m : ℕ ↦
        ‖(((α * k j : ℕ) : ℂ) ^ (m + N))⁻¹ • c (m + N)‖ := by
      have h0 := hsumm (((α * k j : ℕ) : ℂ)⁻¹) (by
        rw [norm_inv, Complex.norm_natCast]; exact huj_lt)
      have h1 := (summable_nat_add_iff N).mpr h0
      refine h1.congr fun m ↦ ?_
      rw [inv_pow]
    have hnorm_le : ‖F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n‖ ≤
        ∑' m : ℕ, ‖(((α * k j : ℕ) : ℂ) ^ (m + N))⁻¹ • c (m + N)‖ := by
      rw [← htail_has.tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_summ
    refine le_trans hnorm_le ?_
    have hterm_le : ∀ m : ℕ,
        ‖(((α * k j : ℕ) : ℂ) ^ (m + N))⁻¹ • c (m + N)‖ ≤
          uMax ^ N * (ρ ^ m * ‖c (m + N)‖) := by
      intro m
      rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, ← inv_pow, pow_add]
      have hpow_m : (((α * k j : ℕ) : ℝ)⁻¹) ^ m ≤ ρ ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hkj_pos)) huj_le m
      have hpow_N : (((α * k j : ℕ) : ℝ)⁻¹) ^ N ≤ uMax ^ N :=
        pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hkj_pos)) huj_le_max N
      have hprod : (((α * k j : ℕ) : ℝ)⁻¹) ^ m * (((α * k j : ℕ) : ℝ)⁻¹) ^ N ≤
          ρ ^ m * uMax ^ N :=
        mul_le_mul hpow_m hpow_N (pow_nonneg (inv_nonneg.mpr (le_of_lt hkj_pos)) N)
          (pow_nonneg (le_of_lt hρ_pos) m)
      calc
        (((α * k j : ℕ) : ℝ)⁻¹) ^ m * (((α * k j : ℕ) : ℝ)⁻¹) ^ N * ‖c (m + N)‖
            ≤ (ρ ^ m * uMax ^ N) * ‖c (m + N)‖ :=
              mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = uMax ^ N * (ρ ^ m * ‖c (m + N)‖) := by ring
    calc
      ∑' m : ℕ, ‖(((α * k j : ℕ) : ℂ) ^ (m + N))⁻¹ • c (m + N)‖
          ≤ ∑' m : ℕ, uMax ^ N * (ρ ^ m * ‖c (m + N)‖) :=
            hnorm_summ.tsum_le_tsum hterm_le (hshift.mul_left (uMax ^ N))
      _ = uMax ^ N * M := tsum_mul_left
      _ = M * uMax ^ N := mul_comm _ _
  have hcancel :
      ∑ j : Fin l, (a j : ℂ) • (∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n) =
        c 0 := by
    have hswap :
        ∑ j : Fin l, (a j : ℂ) • (∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n) =
          ∑ n ∈ Finset.range N,
            (∑ j : Fin l, (a j : ℂ) * (((α * k j : ℕ) : ℂ) ^ n)⁻¹) • c n := by
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [hswap]
    have hsplit0 : Finset.range N = insert 0 ((Finset.range N).erase 0) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · intro hn; exact if h0 : n = 0 then Or.inl h0 else Or.inr ⟨h0, hn⟩
      · rintro (rfl | ⟨_, hn⟩)
        · exact hN_pos
        · exact hn
    rw [hsplit0, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have hzero_rest : ∑ n ∈ (Finset.range N).erase 0,
        (∑ j : Fin l, (a j : ℂ) * (((α * k j : ℕ) : ℂ) ^ n)⁻¹) • c n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_erase.mp hn).2
      by_cases hex : ∃ s : ℕ, n = mpfExponent symm χ s
      · rcases mpfExponent_mem_lt hnN hex with ⟨idx, rfl⟩
        have hreal := ha_scale.2 idx
        have hcast : ∑ j : Fin l, (a j : ℂ) *
            (((α * k j : ℕ) : ℂ) ^ mpfExponent symm χ idx.1)⁻¹ = 0 := by
          have h0 :
              ((∑ j : Fin l, a j / ((α * k j : ℕ) : ℝ) ^ mpfExponent symm χ idx.1 : ℝ) : ℂ) =
              0 := by rw [hreal, Complex.ofReal_zero]
          push_cast at h0
          simpa only [div_eq_mul_inv, Nat.cast_mul] using h0
        rw [hcast, zero_smul]
      · push Not at hex
        rw [hvanish n hn0 hex, smul_zero]
    rw [hzero_rest, add_zero]
    have hsum1 : ∑ j : Fin l, (a j : ℂ) * (((α * k j : ℕ) : ℂ) ^ 0)⁻¹ = 1 := by
      simp only [pow_zero, inv_one, mul_one]
      have h0 : ((∑ j : Fin l, a j : ℝ) : ℂ) = 1 := by rw [ha_scale.1, Complex.ofReal_one]
      simpa using h0
    rw [hsum1, one_smul]
  have hdiff :
      ∑ j : Fin l, (a j : ℂ) • F (α * k j) - c 0 =
        ∑ j : Fin l, (a j : ℂ) •
          (F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n) := by
    rw [← hcancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  rw [hdiff]
  calc
    ‖∑ j : Fin l, (a j : ℂ) •
        (F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n)‖
        ≤ ∑ j : Fin l, ‖(a j : ℂ) •
            (F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n)‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin l, |a j| *
          ‖F (α * k j) - ∑ n ∈ Finset.range N, (((α * k j : ℕ) : ℂ) ^ n)⁻¹ • c n‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin l, |a j| * (M * uMax ^ N) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htail_bound j) (abs_nonneg _)
    _ = conditionNumber a * (M * uMax ^ N) := by rw [← Finset.sum_mul]; rfl
    _ = M * conditionNumber a * uMax ^ N := by ring

/-- Asymptotic `IsBigO` specialization of `mpf_series_cancellation_bound` under scaling
`k ↦ α • k` (`α → ∞`) when `k₁ ≤ k j` for all `j`:
`‖∑_j a_j F(α k_j) - c_0‖ = O((α k₁)^{-η(l - 1)})`. -/
theorem mpf_series_cancellation_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {symm : Bool} {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l) {k : Fin l → ℕ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk_min : ∀ j : Fin l, k₁ ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights symm χ k a)
    {c : ℕ → E} {r : ℝ} (hr : 0 < r)
    (hvanish : ∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent symm χ s) → c m = 0)
    (hsumm : ∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • c m‖)
    {F : ℕ → E}
    (hhas : ∀ m : ℕ, 1 ≤ m → (m : ℝ)⁻¹ < r → HasSum (fun n ↦ ((m : ℂ) ^ n)⁻¹ • c n) (F m)) :
    (fun α : ℕ ↦ ∑ j : Fin l, (a j : ℂ) • F (α * k j) - c 0) =O[atTop]
      fun α : ℕ ↦ (((α * k₁ : ℕ) : ℝ) ^ mpfExponent symm χ (l - 1))⁻¹ := by
  have hk : ∀ j : Fin l, 1 ≤ k j := fun j ↦ le_trans hk₁ (hk_min j)
  rcases mpf_series_cancellation_bound hχ hl hk ha hvanish hsumm hhas (r / 2)
      (half_pos hr) (half_lt_self hr) with ⟨M, hM, hbound⟩
  rw [isBigO_iff]
  refine ⟨M * conditionNumber a, ?_⟩
  obtain ⟨α₀, hα₀⟩ := exists_nat_gt (2 / r)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 α₀, fun α hα ↦ ?_⟩
  have hα1 : 1 ≤ α := le_trans (le_max_left _ _) hα
  have hα_gt : 2 / r < (α : ℝ) :=
    lt_of_lt_of_le hα₀ (by exact_mod_cast le_trans (le_max_right _ _) hα)
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hαk_le : ∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ r / 2 := by
    intro j
    have hkj_ge : (α : ℝ) ≤ ((α * k j : ℕ) : ℝ) := by
      have : α ≤ α * k j := Nat.le_mul_of_pos_right α (hk j)
      exact_mod_cast this
    have hinv_le : ((α * k j : ℕ) : ℝ)⁻¹ ≤ (α : ℝ)⁻¹ :=
      inv_anti₀ hα_pos hkj_ge
    have hinv_r : (α : ℝ)⁻¹ ≤ r / 2 := by
      rw [inv_le_comm₀ hα_pos (half_pos hr)]
      have hdiv : (r / 2)⁻¹ = 2 / r := by field_simp [ne_of_gt hr]
      rw [hdiv]
      exact le_of_lt hα_gt
    exact le_trans hinv_le hinv_r
  have hstep := hbound α hα1 hαk_le
  have hsup_le : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ≤ ((α * k₁ : ℕ) : ℝ)⁻¹ := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hle : ((α * k₁ : ℕ) : ℝ) ≤ ((α * k j : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left α (hk_min j)
    exact inv_anti₀ (by exact_mod_cast Nat.mul_pos hα1 hk₁) hle
  have hsup_nonneg : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹ := by
    have h0 := Finset.le_sup' (f := fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin l))
    exact le_trans (inv_nonneg.mpr (Nat.cast_nonneg _)) h0
  have hpow_le := pow_le_pow_left₀ hsup_nonneg hsup_le (mpfExponent symm χ (l - 1))
  have hnorm_rhs : ‖(((α * k₁ : ℕ) : ℝ) ^ mpfExponent symm χ (l - 1))⁻¹‖ =
      (((α * k₁ : ℕ) : ℝ)⁻¹) ^ mpfExponent symm χ (l - 1) := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)), inv_pow]
  rw [hnorm_rhs]
  exact le_trans hstep
    (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hM (conditionNumber_nonneg a)))

section BanachAlgebraOperators

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma lieTrotter_pow_hasSum_series_mpf (H : List A) (t : ℂ) :
    ∃ (E : ℕ → A) (r : ℝ), 0 < r ∧
      E 0 = NormedSpace.exp ((-Complex.I * t) • H.sum) ∧
      (∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent false 1 s) → E m = 0) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • E m) (lieTrotter H (t / k) ^ k)) := by
  rcases lieTrotter_pow_hasSum_series H t with ⟨E, r, hr, hE0, hsumm, hhas⟩
  refine ⟨E, r, hr, hE0, ?_, hsumm, hhas⟩
  intro m hm0 hno
  exfalso
  exact hno (m - 1) (by rw [mpfExponent_false]; omega)

private lemma suzukiFormula_pow_hasSum_series_mpf (H : List A) {χ : ℕ} (hχ : 1 ≤ χ) (t : ℂ) :
    ∃ (E : ℕ → A) (r : ℝ), 0 < r ∧
      E 0 = NormedSpace.exp ((-Complex.I * t) • H.sum) ∧
      (∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent true χ s) → E m = 0) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • E m) (suzukiFormula H χ (t / k) ^ k)) := by
  rcases suzukiFormula_pow_hasSum_series H hχ t with ⟨E, r, hr, hE0, hvan_lt, hodd, hsumm, hhas⟩
  refine ⟨E, r, hr, hE0, ?_, hsumm, hhas⟩
  intro m hm0 hno
  by_cases hlt : m < 2 * χ
  · exact hvan_lt m hlt hm0
  · by_cases heven : Even m
    · exfalso
      rcases heven with ⟨q, hq⟩
      exact hno (q - χ) (by rw [mpfExponent_true]; omega)
    · exact hodd m (Nat.not_even_iff_odd.mp heven)

/-- Appendix A (`\label{eqn:asymptotic_multi}`, `main.tex:599-603`) explicit operator error bound
for first-order `S₁`-based MPFs: for any valid weights `a` (`l ≥ 1`), the error under scaling
`k ↦ α • k` satisfies `‖M_{l,1}(t) - exp(-i H t)‖ ≤ M * ‖a‖₁ * (max_j (α k_j)⁻¹)^l`. -/
theorem mpf_firstOrder_operator_error_bound (H : List A) (t : ℂ) {l : ℕ} (hl : 1 ≤ l)
    {k : Fin l → ℕ} (hk : ∀ j, 1 ≤ k j) {a : Fin l → ℝ} (ha : IsMPFWeights false 1 k a) :
    ∃ r > 0, ∃ M ≥ 0, ∀ α : ℕ, 1 ≤ α → (∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ r) →
      ‖multiProductFormulaFirstOrder a (fun j ↦ α * k j) H t -
          NormedSpace.exp ((-Complex.I * t) • H.sum)‖ ≤
        M * conditionNumber a *
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ^ l := by
  rcases lieTrotter_pow_hasSum_series_mpf H t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases mpf_series_cancellation_bound (symm := false) (χ := 1) le_rfl hl hk ha hvan hsumm hhas
      (r / 2) (half_pos hr) (half_lt_self hr) with ⟨M, hM, hbound⟩
  refine ⟨r / 2, half_pos hr, M, hM, fun α hα hle ↦ ?_⟩
  have hexp : mpfExponent false 1 (l - 1) = l := by rw [mpfExponent_false]; omega
  simpa only [multiProductFormulaFirstOrder, multiProductFormula, hE0, hexp] using hbound α hα hle

/-- Appendix A (`\label{eqn:asymptotic_multi}`, `main.tex:602`) asymptotic operator error law
for first-order `S₁`-based MPFs: `M_{l,1}(t) - exp(-i H t) = O((α k₁)^{-l})` as `α → ∞`. -/
theorem mpf_firstOrder_operator_error_isBigO (H : List A) (t : ℂ) {l : ℕ} (hl : 1 ≤ l)
    {k : Fin l → ℕ} {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk_min : ∀ j : Fin l, k₁ ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights false 1 k a) :
    (fun α : ℕ ↦ multiProductFormulaFirstOrder a (fun j ↦ α * k j) H t -
        NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[atTop]
      fun α : ℕ ↦ (((α * k₁ : ℕ) : ℝ) ^ l)⁻¹ := by
  rcases lieTrotter_pow_hasSum_series_mpf H t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  have hO := mpf_series_cancellation_isBigO (symm := false) (χ := 1) le_rfl hl hk₁ hk_min ha hr
    hvan hsumm hhas
  have hexp : mpfExponent false 1 (l - 1) = l := by rw [mpfExponent_false]; omega
  simpa only [multiProductFormulaFirstOrder, multiProductFormula, hE0, hexp] using hO

/-- Symmetric `2χ`-order Suzuki MPF explicit operator error bound (repaired
`\label{eqn:multi_expectation}` exponent `2(χ + l - 1)`):
`‖M_{l,2χ}(t) - exp(-i H t)‖ ≤ M * ‖a‖₁ * (max_j (α k_j)⁻¹)^{2(χ + l - 1)}`. -/
theorem mpf_suzuki_operator_error_bound (H : List A) {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l)
    (t : ℂ) {k : Fin l → ℕ} (hk : ∀ j, 1 ≤ k j) {a : Fin l → ℝ} (ha : IsMPFWeights true χ k a) :
    ∃ r > 0, ∃ M ≥ 0, ∀ α : ℕ, 1 ≤ α → (∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ r) →
      ‖multiProductFormulaSuzuki a (fun j ↦ α * k j) H χ t -
          NormedSpace.exp ((-Complex.I * t) • H.sum)‖ ≤
        M * conditionNumber a *
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ^ (2 * (χ + l - 1)) := by
  rcases suzukiFormula_pow_hasSum_series_mpf H hχ t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases mpf_series_cancellation_bound (symm := true) hχ hl hk ha hvan hsumm hhas
      (r / 2) (half_pos hr) (half_lt_self hr) with ⟨M, hM, hbound⟩
  refine ⟨r / 2, half_pos hr, M, hM, fun α hα hle ↦ ?_⟩
  have hexp : mpfExponent true χ (l - 1) = 2 * (χ + l - 1) := by rw [mpfExponent_true]; omega
  simpa only [multiProductFormulaSuzuki, multiProductFormula, hE0, hexp] using hbound α hα hle

/-- Symmetric `2χ`-order Suzuki MPF asymptotic operator error law (repaired
`\label{eqn:multi_expectation}` exponent `2(χ + l - 1)`):
`M_{l,2χ}(t) - exp(-i H t) = O((α k₁)^{-2(χ + l - 1)})` as `α → ∞`. -/
theorem mpf_suzuki_operator_error_isBigO (H : List A) {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l)
    (t : ℂ) {k : Fin l → ℕ} {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk_min : ∀ j : Fin l, k₁ ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights true χ k a) :
    (fun α : ℕ ↦ multiProductFormulaSuzuki a (fun j ↦ α * k j) H χ t -
        NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[atTop]
      fun α : ℕ ↦ (((α * k₁ : ℕ) : ℝ) ^ (2 * (χ + l - 1)))⁻¹ := by
  rcases suzukiFormula_pow_hasSum_series_mpf H hχ t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  have hO := mpf_series_cancellation_isBigO (symm := true) hχ hl hk₁ hk_min ha hr hvan hsumm hhas
  have hexp : mpfExponent true χ (l - 1) = 2 * (χ + l - 1) := by rw [mpfExponent_true]; omega
  simpa only [multiProductFormulaSuzuki, multiProductFormula, hE0, hexp] using hO

end BanachAlgebraOperators

end OperatorMPF

section ExpectationExtrapolation

open scoped Matrix.Norms.L2Operator
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Expectation value `⟨ψ | Uᴴ O U | ψ⟩` of an observable `O` after applying operator `U` to
state `ψ` (`main.tex:665`). -/
@[expose]
noncomputable def expectationValue (ψ : EuclideanSpace ℂ n) (O U : Matrix n n ℂ) : ℂ :=
  ⟪ψ, (Uᴴ * O * U).toEuclideanLin ψ⟫_ℂ

/-- Classical MPF linear combination of per-circuit expectation values
`∑_{j=1}^l a_j ⟨ψ | (S(t/k_j)^{k_j})ᴴ O S(t/k_j)^{k_j} | ψ⟩` without quantum cross-terms
(Section 2.1, Appendix C `\label{eqn:app_result}`). -/
@[expose]
noncomputable def classicalMPFExpectation {l : ℕ} (a : Fin l → ℝ) (k : Fin l → ℕ)
    (S : ℂ → Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ) : ℂ :=
  ∑ j : Fin l, (a j : ℂ) * expectationValue ψ O (S (t / (k j : ℂ)) ^ k j)

/-- One-point (`l = 1`) evaluation of `classicalMPFExpectation`. -/
theorem classicalMPFExpectation_one (a : Fin 1 → ℝ) (k : Fin 1 → ℕ)
    (S : ℂ → Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ) :
    classicalMPFExpectation a k S ψ O t =
      (a 0 : ℂ) * expectationValue ψ O (S (t / (k 0 : ℂ)) ^ k 0) := by
  simp [classicalMPFExpectation]

/-- Bridge to evolved-state inner product `⟨U ψ, O (U ψ)⟩` via
`TauCeti.Analysis.Matrix.EuclideanLin`. -/
theorem expectationValue_eq_inner_evolved (ψ : EuclideanSpace ℂ n) (O U : Matrix n n ℂ) :
    expectationValue ψ O U = ⟪U.toEuclideanLin ψ, O.toEuclideanLin (U.toEuclideanLin ψ)⟫_ℂ :=
  (Matrix.inner_toEuclideanLin_toEuclideanLin U O ψ).symm

/-- For any Hermitian observable `O`, the expectation value `⟨ψ | Uᴴ O U | ψ⟩` is real. -/
theorem expectationValue_im_eq_zero {O : Matrix n n ℂ} (hO : O.IsHermitian)
    (ψ : EuclideanSpace ℂ n) (U : Matrix n n ℂ) :
    (expectationValue ψ O U).im = 0 := by
  have hH : (Uᴴ * O * U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]
  have hconj : starRingEnd ℂ (expectationValue ψ O U) = expectationValue ψ O U := by
    unfold expectationValue
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Appendix C four-term expansion (`main.tex:672-674`):
`⟨ψ | (U + E)ᴴ O (U + E) | ψ⟩` equals
`⟨ψ | Uᴴ O U | ψ⟩ + ⟨ψ | Uᴴ O E | ψ⟩ + ⟨ψ | Eᴴ O U | ψ⟩ + ⟨ψ | Eᴴ O E | ψ⟩`. -/
theorem expectationValue_split (ψ : EuclideanSpace ℂ n) (O U E : Matrix n n ℂ) :
    expectationValue ψ O (U + E) =
      expectationValue ψ O U +
        ⟪ψ, (Uᴴ * O * E).toEuclideanLin ψ⟫_ℂ +
        ⟪ψ, (Eᴴ * O * U).toEuclideanLin ψ⟫_ℂ +
        expectationValue ψ O E := by
  unfold expectationValue
  have hmat : (U + E)ᴴ * O * (U + E) = Uᴴ * O * U + Uᴴ * O * E + Eᴴ * O * U + Eᴴ * O * E := by
    rw [Matrix.conjTranspose_add]
    noncomm_ring
  rw [hmat, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, inner_add_right, inner_add_right, inner_add_right]

/-- Additive semigroup closure of MPF error exponents `{mpfExponent symm χ s | s ∈ ℕ}` for
every `χ ≥ 1` (both symmetric and non-symmetric): this guarantees that quadratic cross-terms
`E_jᴴ O E_j` in Appendix C (`main.tex:683`) lie strictly inside the same cancellation exponent
lattice as the linear error terms. -/
theorem mpfExponent_semigroup (symm : Bool) (χ s₁ s₂ : ℕ) :
    ∃ s₃ : ℕ, mpfExponent symm χ s₁ + mpfExponent symm χ s₂ = mpfExponent symm χ s₃ := by
  cases symm
  · refine ⟨χ + s₁ + s₂, ?_⟩
    rw [mpfExponent_false, mpfExponent_false, mpfExponent_false]
    omega
  · refine ⟨χ + s₁ + s₂, ?_⟩
    rw [mpfExponent_true, mpfExponent_true, mpfExponent_true]
    omega

private lemma norm_conjTranspose_eq (X : Matrix n n ℂ) : ‖Xᴴ‖ = ‖X‖ := by
  rw [← Matrix.star_eq_conjTranspose, norm_star]

/-- Induced `1/k`-power series of `expectationValue ψ O (S k)` obtained by Cauchy product of the
series of `S k` and `(S k)ᴴ`, preserving zero-coefficient structure outside the MPF exponent
semigroup. -/
theorem expectationValue_pow_hasSum_series {symm : Bool} {χ : ℕ}
    {E : ℕ → Matrix n n ℂ} {r : ℝ}
    (hvanish : ∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent symm χ s) → E m = 0)
    (hsumm : ∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖)
    {S : ℕ → Matrix n n ℂ}
    (hhas : ∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r → HasSum (fun m ↦ ((k : ℂ) ^ m)⁻¹ • E m) (S k))
    (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) :
    ∃ c : ℕ → ℂ,
      c 0 = expectationValue ψ O (E 0) ∧
      (∀ m, m ≠ 0 → (∀ s, m ≠ mpfExponent symm χ s) → c m = 0) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • c m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m ↦ ((k : ℂ) ^ m)⁻¹ • c m) (expectationValue ψ O (S k))) := by
  let F : ℕ → Matrix n n ℂ := fun m ↦ ∑ p ∈ Finset.antidiagonal m, (E p.1)ᴴ * O * E p.2
  let Llin : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ ⟪ψ, M.toEuclideanLin ψ⟫_ℂ
      map_add' := fun M₁ M₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c M ↦ by simp [inner_smul_right] }
  let L : Matrix n n ℂ →L[ℂ] ℂ := Llin.mkContinuous (‖ψ‖ ^ 2) fun M ↦ by
    calc
      ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖
          ≤ ‖ψ‖ * ‖M.toEuclideanLin ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M ψ‖ := by
            rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
      _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖ψ‖ ^ 2 * ‖M‖ := by rw [← Matrix.cstar_norm_def]; ring
  have hL_apply : ∀ M : Matrix n n ℂ, L M = ⟪ψ, M.toEuclideanLin ψ⟫_ℂ := fun _ ↦ rfl
  let c : ℕ → ℂ := fun m ↦ L (F m)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · dsimp only [c, F]
    rw [hL_apply]
    simp [expectationValue]
  · intro m hm0 hno
    have hFm : F m = 0 := by
      dsimp only [F]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 = 0
      · have h2 : p.2 = m := by omega
        rw [h2, hvanish m hm0 hno, mul_zero]
      · by_cases h2 : p.2 = 0
        · have h1m : p.1 = m := by omega
          rw [h1m, hvanish m hm0 hno, Matrix.conjTranspose_zero, zero_mul, zero_mul]
        · by_cases hex1 : ∃ s₁, p.1 = mpfExponent symm χ s₁
          · by_cases hex2 : ∃ s₂, p.2 = mpfExponent symm χ s₂
            · rcases hex1 with ⟨s₁, hs₁⟩
              rcases hex2 with ⟨s₂, hs₂⟩
              rcases mpfExponent_semigroup symm χ s₁ s₂ with ⟨s₃, hs₃⟩
              exfalso
              exact hno s₃ (by omega)
            · push Not at hex2
              rw [hvanish p.2 h2 hex2, mul_zero]
          · push Not at hex1
            rw [hvanish p.1 h1 hex1, Matrix.conjTranspose_zero, zero_mul, zero_mul]
    dsimp only [c]
    rw [hFm, map_zero]
  · intro u hu
    have hf_summ : Summable fun m : ℕ ↦ ‖u ^ m • ((E m)ᴴ * O)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ ((hsumm u hu).mul_left ‖O‖)
      intro m
      calc
        ‖u ^ m • ((E m)ᴴ * O)‖ = ‖u‖ ^ m * ‖(E m)ᴴ * O‖ := by rw [norm_smul, norm_pow]
        _ ≤ ‖u‖ ^ m * (‖(E m)ᴴ‖ * ‖O‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg (norm_nonneg u) m)
        _ = ‖O‖ * ‖u ^ m • E m‖ := by
              rw [norm_conjTranspose_eq, norm_smul, norm_pow]; ring
    have hg_summ : Summable fun m : ℕ ↦ ‖u ^ m • E m‖ := hsumm u hu
    have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm hf_summ hg_summ
    have hF_summ : Summable fun m : ℕ ↦ ‖u ^ m • F m‖ := by
      refine hprod.congr fun m ↦ ?_
      congr 1
      dsimp only [F]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [← hp_sum, pow_add, smul_mul_smul_comm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hF_summ.mul_left ‖L‖)
    intro m
    dsimp only [c]
    rw [← map_smul]
    exact L.le_opNorm (u ^ m • F m)
  · intro k hk hkr
    set u : ℂ := ((k : ℂ)⁻¹)
    have hu_lt : ‖u‖ < r := by simpa [u, norm_inv, Complex.norm_natCast] using hkr
    have hg_norm : Summable fun m : ℕ ↦ ‖u ^ m • E m‖ := hsumm u hu_lt
    have hg_has : HasSum (fun m : ℕ ↦ u ^ m • E m) (S k) := by
      refine (hhas k hk hkr).congr_fun fun m ↦ ?_
      simp only [u, inv_pow]
    have hstar_has : HasSum (fun m : ℕ ↦ u ^ m • ((E m)ᴴ * O)) ((S k)ᴴ * O) := by
      have hconj_has : HasSum (fun m : ℕ ↦ (u ^ m • E m)ᴴ) (S k)ᴴ := by
        have hcont : Continuous (fun X : Matrix n n ℂ ↦ Xᴴ) := by
          simpa only [← Matrix.star_eq_conjTranspose] using
            (continuous_star : Continuous (star : Matrix n n ℂ → Matrix n n ℂ))
        exact hg_has.map (AddMonoidHom.mk' (fun X : Matrix n n ℂ ↦ Xᴴ) Matrix.conjTranspose_add)
          hcont
      have hmul_has : HasSum (fun m : ℕ ↦ (u ^ m • E m)ᴴ * O) ((S k)ᴴ * O) :=
        hconj_has.map (AddMonoidHom.mulRight O) (continuous_mul_const O)
      refine hmul_has.congr_fun fun m ↦ ?_
      have hu_star : star (u ^ m) = u ^ m := by
        simp only [u, star_pow, star_inv₀, RCLike.star_def, Complex.conj_natCast]
      rw [Matrix.conjTranspose_smul, hu_star, smul_mul_assoc]
    have hf_norm : Summable fun m : ℕ ↦ ‖u ^ m • ((E m)ᴴ * O)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hg_norm.mul_left ‖O‖)
      intro m
      calc
        ‖u ^ m • ((E m)ᴴ * O)‖ = ‖u‖ ^ m * ‖(E m)ᴴ * O‖ := by rw [norm_smul, norm_pow]
        _ ≤ ‖u‖ ^ m * (‖(E m)ᴴ‖ * ‖O‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg (norm_nonneg u) m)
        _ = ‖O‖ * ‖u ^ m • E m‖ := by
              rw [norm_conjTranspose_eq, norm_smul, norm_pow]; ring
    have hcauchy_eq :
        (S k)ᴴ * O * S k =
          ∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m,
            (u ^ p.1 • ((E p.1)ᴴ * O)) * (u ^ p.2 • E p.2) := by
      rw [← hstar_has.tsum_eq, ← hg_has.tsum_eq]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
    have hcauchy_summ : Summable fun m : ℕ ↦
        ∑ p ∈ Finset.antidiagonal m, (u ^ p.1 • ((E p.1)ᴴ * O)) * (u ^ p.2 • E p.2) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).of_norm
    have hmat_has : HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • F m) ((S k)ᴴ * O * S k) := by
      have h0 : HasSum (fun m : ℕ ↦ ∑ p ∈ Finset.antidiagonal m,
          (u ^ p.1 • ((E p.1)ᴴ * O)) * (u ^ p.2 • E p.2)) ((S k)ᴴ * O * S k) := by
        rw [hcauchy_eq]
        exact hcauchy_summ.hasSum
      refine h0.congr_fun fun m ↦ ?_
      dsimp only [F]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [smul_mul_smul_comm, ← pow_add, hp_sum]
      simp only [u, inv_pow]
    have hL_has := hmat_has.map L.toLinearMap.toAddMonoidHom L.continuous
    refine hL_has.congr_fun fun m ↦ ?_
    dsimp only [c]
    exact (L.map_smul (((k : ℂ) ^ m)⁻¹) (F m)).symm

/-- Appendix C (`\label{eqn:app_result}`, `main.tex:664-684`) explicit error bound for
cross-term-free classical expectation-value extrapolation using first-order `S₁`:
`‖∑_j a_j ⟨ψ | (S₁(t/(α k_j))^{α k_j})ᴴ O S₁(t/(α k_j))^{α k_j} | ψ⟩ - ⟨ψ | Uᴴ O U | ψ⟩‖`
is bounded by `M * ‖a‖₁ * (max_j (α k_j)⁻¹)^l`. -/
theorem classicalMPFExpectation_firstOrder_error_bound (H : List (Matrix n n ℂ))
    (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ) {l : ℕ} (hl : 1 ≤ l)
    {k : Fin l → ℕ} (hk : ∀ j, 1 ≤ k j) {a : Fin l → ℝ} (ha : IsMPFWeights false 1 k a) :
    ∃ r > 0, ∃ M ≥ 0, ∀ α : ℕ, 1 ≤ α → (∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ r) →
      ‖classicalMPFExpectation a (fun j ↦ α * k j) (lieTrotter H) ψ O t -
          expectationValue ψ O (NormedSpace.exp ((-Complex.I * t) • H.sum))‖ ≤
        M * conditionNumber a *
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ^ l := by
  rcases lieTrotter_pow_hasSum_series_mpf H t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases expectationValue_pow_hasSum_series (symm := false) (χ := 1) hvan hsumm hhas ψ O
    with ⟨c, hc0, hc_van, hc_summ, hc_has⟩
  rcases mpf_series_cancellation_bound (symm := false) (χ := 1) le_rfl hl hk ha hc_van hc_summ
      hc_has (r / 2) (half_pos hr) (half_lt_self hr) with ⟨M, hM, hbound⟩
  refine ⟨r / 2, half_pos hr, M, hM, fun α hα hle ↦ ?_⟩
  have hexp : mpfExponent false 1 (l - 1) = l := by rw [mpfExponent_false]; omega
  simpa only [classicalMPFExpectation, smul_eq_mul, hc0, hE0, hexp] using hbound α hα hle

/-- Appendix C (`\label{eqn:app_result}`, `main.tex:664-684`) asymptotic error law for
cross-term-free classical expectation-value extrapolation using `S₁`:
`∑_j a_j ⟨ψ | (S₁^{α k_j})ᴴ O S₁^{α k_j} | ψ⟩ = ⟨ψ | Uᴴ O U | ψ⟩ + O((α k₁)^{-l})`. -/
theorem classicalMPFExpectation_firstOrder_error_isBigO (H : List (Matrix n n ℂ))
    (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ) {l : ℕ} (hl : 1 ≤ l)
    {k : Fin l → ℕ} {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk_min : ∀ j : Fin l, k₁ ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights false 1 k a) :
    (fun α : ℕ ↦ classicalMPFExpectation a (fun j ↦ α * k j) (lieTrotter H) ψ O t -
        expectationValue ψ O (NormedSpace.exp ((-Complex.I * t) • H.sum))) =O[atTop]
      fun α : ℕ ↦ (((α * k₁ : ℕ) : ℝ) ^ l)⁻¹ := by
  rcases lieTrotter_pow_hasSum_series_mpf H t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases expectationValue_pow_hasSum_series (symm := false) (χ := 1) hvan hsumm hhas ψ O
    with ⟨c, hc0, hc_van, hc_summ, hc_has⟩
  have hO := mpf_series_cancellation_isBigO (symm := false) (χ := 1) le_rfl hl hk₁ hk_min ha hr
    hc_van hc_summ hc_has
  have hexp : mpfExponent false 1 (l - 1) = l := by rw [mpfExponent_false]; omega
  simpa only [classicalMPFExpectation, smul_eq_mul, hc0, hE0, hexp] using hO

/-- Section 2.1 (repaired `\label{eqn:multi_expectation}`, `main.tex:296`) and Appendix C
explicit error bound for cross-term-free classical expectation-value
extrapolation using symmetric `2χ`-order Suzuki formulas (`χ ≥ 1`):
`‖∑_j a_j E_j(α k_j) - E‖ ≤ M * ‖a‖₁ * (max_j (α k_j)⁻¹)^{2(χ + l - 1)}`. -/
theorem classicalMPFExpectation_suzuki_error_bound (H : List (Matrix n n ℂ))
    {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l) (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ)
    {k : Fin l → ℕ} (hk : ∀ j, 1 ≤ k j) {a : Fin l → ℝ} (ha : IsMPFWeights true χ k a) :
    ∃ r > 0, ∃ M ≥ 0, ∀ α : ℕ, 1 ≤ α → (∀ j : Fin l, ((α * k j : ℕ) : ℝ)⁻¹ ≤ r) →
      ‖classicalMPFExpectation a (fun j ↦ α * k j) (suzukiFormula H χ) ψ O t -
          expectationValue ψ O (NormedSpace.exp ((-Complex.I * t) • H.sum))‖ ≤
        M * conditionNumber a *
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun j : Fin l ↦ ((α * k j : ℕ) : ℝ)⁻¹) ^ (2 * (χ + l - 1)) := by
  rcases suzukiFormula_pow_hasSum_series_mpf H hχ t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases expectationValue_pow_hasSum_series (symm := true) (χ := χ) hvan hsumm hhas ψ O
    with ⟨c, hc0, hc_van, hc_summ, hc_has⟩
  rcases mpf_series_cancellation_bound (symm := true) hχ hl hk ha hc_van hc_summ hc_has
      (r / 2) (half_pos hr) (half_lt_self hr) with ⟨M, hM, hbound⟩
  refine ⟨r / 2, half_pos hr, M, hM, fun α hα hle ↦ ?_⟩
  have hexp : mpfExponent true χ (l - 1) = 2 * (χ + l - 1) := by rw [mpfExponent_true]; omega
  simpa only [classicalMPFExpectation, smul_eq_mul, hc0, hE0, hexp] using hbound α hα hle

/-- Section 2.1 (repaired `\label{eqn:multi_expectation}`, `main.tex:296`) and Appendix C
asymptotic error law for cross-term-free classical expectation-value
extrapolation using symmetric `2χ`-order Suzuki formulas (`χ ≥ 1`):
`∑_j a_j E_j(α k_j) = E + O((α k₁)^{-2(χ + l - 1)})` as `α → ∞`. -/
theorem classicalMPFExpectation_suzuki_error_isBigO (H : List (Matrix n n ℂ))
    {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l) (ψ : EuclideanSpace ℂ n) (O : Matrix n n ℂ) (t : ℂ)
    {k : Fin l → ℕ} {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk_min : ∀ j : Fin l, k₁ ≤ k j)
    {a : Fin l → ℝ} (ha : IsMPFWeights true χ k a) :
    (fun α : ℕ ↦ classicalMPFExpectation a (fun j ↦ α * k j) (suzukiFormula H χ) ψ O t -
        expectationValue ψ O (NormedSpace.exp ((-Complex.I * t) • H.sum))) =O[atTop]
      fun α : ℕ ↦ (((α * k₁ : ℕ) : ℝ) ^ (2 * (χ + l - 1)))⁻¹ := by
  rcases suzukiFormula_pow_hasSum_series_mpf H hχ t with ⟨E, r, hr, hE0, hvan, hsumm, hhas⟩
  rcases expectationValue_pow_hasSum_series (symm := true) (χ := χ) hvan hsumm hhas ψ O
    with ⟨c, hc0, hc_van, hc_summ, hc_has⟩
  have hO := mpf_series_cancellation_isBigO (symm := true) hχ hl hk₁ hk_min ha hr
    hc_van hc_summ hc_has
  have hexp : mpfExponent true χ (l - 1) = 2 * (χ + l - 1) := by rw [mpfExponent_true]; omega
  simpa only [classicalMPFExpectation, smul_eq_mul, hc0, hE0, hexp] using hO

end ExpectationExtrapolation

end Papers.arxiv_2207_11268
