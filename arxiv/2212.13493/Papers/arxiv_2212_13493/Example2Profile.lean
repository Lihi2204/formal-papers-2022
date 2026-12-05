module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Examples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: Repaired Logarithmic Profile and Derivative Asymptotics

Formalization of the repaired logarithmic $\varphi$-Laplacian profile for Example 2
(`main.tex:743-759, 824-833`), correcting the small-$t$ exponent from $-\nu$ to $\nu$ in
`(e2.2.2)`, together with the large-$t$ derivative asymptotics `(e2.2.4)` for both `example2Phi`
and `example2PhiRepaired`.

## Main declarations

* `Papers.«arxiv-2212.13493».example2PhiRepaired`,
  `Papers.«arxiv-2212.13493».isPhiProfile_example2PhiRepaired`: repaired logarithmic profile with
  $\varphi(t) \sim t^{p-1}\log^\nu t$ ($t \to \infty$) and
  $\varphi(t) \sim t^{p-1}\log^\nu(1/t)$ ($t \to +0$).
* `Papers.«arxiv-2212.13493».example2PhiRepaired_asymp_top`,
  `Papers.«arxiv-2212.13493».example2PhiRepaired_asymp_zero`: two-sided asymptotic bounds at
  $\infty$ and $+0$.
* `Papers.«arxiv-2212.13493».hasDerivAt_example2Phi_of_one_lt`,
  `Papers.«arxiv-2212.13493».example2Phi_deriv_asymp_top`,
  `Papers.«arxiv-2212.13493».hasDerivAt_example2PhiRepaired_of_one_lt`,
  `Papers.«arxiv-2212.13493».example2PhiRepaired_deriv_asymp_top`:
  differentiability on $(1, \infty)$ and derivative asymptotic `(e2.2.4)`
  $\varphi'(t) \sim t^{p-2} \log^\nu t$ as $t \to \infty$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 2, Example 2 (`main.tex:739-760, 824-833`, `\label{e2.2.2}`, `\label{e2.2.4}`):
  `example2PhiRepaired`, `isPhiProfile_example2PhiRepaired`, `example2Phi_deriv_asymp_top`,
  `example2PhiRepaired_deriv_asymp_top`.

## Formalization notes

In `(e2.2.2)` (`main.tex:752-758`), the paper writes $\varphi(t) \sim t^{p-1}\log^{-\nu}(1/t)$
as $t \to +0$, which violates `(1.7)` when $\nu < 0$. Replacing the small-$t$ exponent $-\nu$ by
$\nu$ gives `example2PhiRepaired`. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2212_13493

/-! ### 1. Logarithm-power growth helper and repaired Example 2 profile -/

section RepairedExample2Profile

private lemma log_pow_le_rpow (u : ℝ) (k m : ℕ) (hu : 1 ≤ u) (hm : 1 ≤ m) :
    (Real.log u) ^ k ≤ (m : ℝ) ^ k * u ^ ((k : ℝ) / (m : ℝ)) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log u ≤ (m : ℝ) * u ^ ((1 : ℝ) / (m : ℝ)) := by
    have hlog_pow : Real.log u = (m : ℝ) * Real.log (u ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Real.log_rpow hu_pos]
      field_simp [hm_pos.ne']
    rw [hlog_pow]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith))
      hm_pos.le
  calc (Real.log u) ^ k ≤ ((m : ℝ) * u ^ ((1 : ℝ) / (m : ℝ))) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hu) h1 k
    _ = (m : ℝ) ^ k * u ^ ((k : ℝ) / (m : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / (m : ℝ))),
          ← Real.rpow_mul hu_pos.le]
        congr 2
        field_simp [hm_pos.ne']

theorem log_rpow_le_const_mul_rpow {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ C > 0, ∀ u ≥ 1, (Real.log u) ^ α ≤ C * u ^ ε := by
  set k : ℕ := ⌈α⌉₊
  set m : ℕ := ⌈(k : ℝ) / ε⌉₊ + 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkm_le : (k : ℝ) / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hceil : (k : ℝ) / ε ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil ((k : ℝ) / ε)
      push_cast [m]
      linarith
    exact (div_le_iff₀ hε).mp hceil |>.trans_eq (mul_comm _ _)
  refine ⟨max ((m : ℝ) ^ k) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu ↦ ?_⟩
  rcases le_or_gt 1 (Real.log u) with hlog1 | hlog1
  · have h1 : (Real.log u) ^ α ≤ (m : ℝ) ^ k * u ^ ε := by
      calc (Real.log u) ^ α ≤ (Real.log u) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil α)
        _ = (Real.log u) ^ k := Real.rpow_natCast _ k
        _ ≤ (m : ℝ) ^ k * u ^ ((k : ℝ) / (m : ℝ)) := log_pow_le_rpow u k m hu hm_ge1
        _ ≤ (m : ℝ) ^ k * u ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu hkm_le) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
    have h1 : (Real.log u) ^ α ≤ 1 := by
      calc (Real.log u) ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hlog_nn hlog1.le hα
        _ = 1 := Real.one_rpow α
    have hu_ge1 : 1 ≤ u ^ ε := Real.one_le_rpow hu hε.le
    calc (Real.log u) ^ α ≤ 1 := h1
      _ ≤ 1 * u ^ ε := by linarith
      _ ≤ max ((m : ℝ) ^ k) 1 * u ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

/-- Repaired logarithmic $\varphi$-Laplacian profile for Example 2, replacing the small-$t$
exponent $-\nu$ in `(e2.2.2)` (`main.tex:752-758`) with $\nu$: with
$E = \exp(1 + |\nu| / (p - 1))$,
$$\varphi_{\mathrm{rep}}(t) = \begin{cases}
t^{p-1} (\log(E + t))^\nu, & t \ge 1, \\
t^{p-1} (\log(E + 1/t))^\nu, & 0 < t < 1, \\
0, & t \le 0.
\end{cases}$$ -/
noncomputable def example2PhiRepaired (p ν t : ℝ) : ℝ :=
  let E := Real.exp (1 + |ν| / (p - 1))
  if 1 ≤ t then t ^ (p - 1) * (Real.log (E + t)) ^ ν
  else if 0 < t then t ^ (p - 1) * (Real.log (E + t⁻¹)) ^ ν
  else 0

theorem example2PhiRepaired_zero (p ν : ℝ) : example2PhiRepaired p ν 0 = 0 := by
  simp [example2PhiRepaired]

theorem example2PhiRepaired_pos {p : ℝ} (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < example2PhiRepaired p ν t := by
  dsimp only [example2PhiRepaired]
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_pos : 0 < E := Real.exp_pos _
  split_ifs with h1
  · exact mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  · exact mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos (Real.log_pos
        (by have := (one_lt_inv₀ ht).mpr (not_le.mp h1); linarith)) _)

theorem example2PhiRepaired_asymp_top (p ν : ℝ) :
    ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ example2PhiRepaired p ν t ∧
        example2PhiRepaired p ν t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν := by
  set E := Real.exp (1 + |ν| / (p - 1))
  set T₀ := max E 2
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two (le_max_right E 2)
  have hlog_ratio :
      ∀ t ≥ T₀, Real.log t ≤ Real.log (E + t) ∧ Real.log (E + t) ≤ 2 * Real.log t := by
    intro t ht
    have ht_gt1 : 1 < t := hT₀_gt1.trans_le ht
    refine ⟨Real.log_le_log (zero_lt_one.trans ht_gt1)
      (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]), ?_⟩
    have hEt : E + t ≤ t ^ 2 := by
      have hE_le : E ≤ t := (le_max_left E 2).trans ht
      have h2_le : 2 ≤ t := (le_max_right E 2).trans ht
      nlinarith
    calc Real.log (E + t) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) hEt
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 ν with hν | hν
  · refine ⟨1, (2 : ℝ) ^ ν, T₀, zero_lt_one, Real.rpow_pos_of_pos zero_lt_two _, hT₀_gt1,
      fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (hT₀_gt1.trans_le ht).le
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    dsimp only [example2PhiRepaired]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_pos.le h1 hν)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t ^ ν =
          t ^ (p - 1) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hlog_pos.le.trans h1) h2 hν)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
  · refine ⟨(2 : ℝ) ^ ν, 1, T₀, Real.rpow_pos_of_pos zero_lt_two _, zero_lt_one, hT₀_gt1,
      fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (hT₀_gt1.trans_le ht).le
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    dsimp only [example2PhiRepaired]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    refine ⟨?_, ?_⟩
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t ^ ν =
          t ^ (p - 1) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hlog_pos.trans_le h1) h2 hν.le)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog_pos h1 hν.le)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _)

theorem example2PhiRepaired_asymp_zero (p ν : ℝ) :
    ∃ a₁ a₂ δ₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        a₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν ≤ example2PhiRepaired p ν t ∧
          example2PhiRepaired p ν t ≤ a₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν := by
  set E := Real.exp (1 + |ν| / (p - 1))
  set T₀ := max E 2
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two (le_max_right E 2)
  set δ₀ := T₀⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (zero_lt_one.trans hT₀_gt1)
  have hδ₀_lt1 : δ₀ < 1 := inv_lt_one_of_one_lt₀ hT₀_gt1
  have hlog_ratio : ∀ t : ℝ, 0 < t → t ≤ δ₀ →
      Real.log t⁻¹ ≤ Real.log (E + t⁻¹) ∧ Real.log (E + t⁻¹) ≤ 2 * Real.log t⁻¹ := by
    intro t ht htδ
    have htinv_ge : T₀ ≤ t⁻¹ := (le_inv_comm₀ ht (zero_lt_one.trans hT₀_gt1)).mp htδ
    have htinv_gt1 : 1 < t⁻¹ := hT₀_gt1.trans_le htinv_ge
    refine ⟨Real.log_le_log (zero_lt_one.trans htinv_gt1)
      (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]), ?_⟩
    have hEt : E + t⁻¹ ≤ t⁻¹ ^ 2 := by
      have hE_le : E ≤ t⁻¹ := (le_max_left E 2).trans htinv_ge
      have h2_le : 2 ≤ t⁻¹ := (le_max_right E 2).trans htinv_ge
      nlinarith
    calc Real.log (E + t⁻¹) ≤ Real.log (t⁻¹ ^ 2) := Real.log_le_log (by positivity) hEt
      _ = 2 * Real.log t⁻¹ := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 ν with hν | hν
  · refine ⟨1, (2 : ℝ) ^ ν, δ₀, zero_lt_one, Real.rpow_pos_of_pos zero_lt_two _,
      hδ₀_pos, hδ₀_lt1, fun t ht htδ ↦ ?_⟩
    have ht_lt1 : t < 1 := htδ.trans_lt hδ₀_lt1
    have hlog_pos : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht).mpr ht_lt1)
    dsimp only [example2PhiRepaired]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lt1),
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht htδ
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_pos.le h1 hν)
        (Real.rpow_nonneg ht.le _)
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t⁻¹ ^ ν =
          t ^ (p - 1) * (2 * Real.log t⁻¹) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hlog_pos.le.trans h1) h2 hν)
        (Real.rpow_nonneg ht.le _)
  · refine ⟨(2 : ℝ) ^ ν, 1, δ₀, Real.rpow_pos_of_pos zero_lt_two _, zero_lt_one,
      hδ₀_pos, hδ₀_lt1, fun t ht htδ ↦ ?_⟩
    have ht_lt1 : t < 1 := htδ.trans_lt hδ₀_lt1
    have hlog_pos : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht).mpr ht_lt1)
    dsimp only [example2PhiRepaired]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lt1),
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    obtain ⟨h1, h2⟩ := hlog_ratio t ht htδ
    refine ⟨?_, ?_⟩
    · have hmul : (2 : ℝ) ^ ν * t ^ (p - 1) * Real.log t⁻¹ ^ ν =
          t ^ (p - 1) * (2 * Real.log t⁻¹) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hlog_pos.trans_le h1) h2 hν.le)
        (Real.rpow_nonneg ht.le _)
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog_pos h1 hν.le)
        (Real.rpow_nonneg ht.le _)

private lemma hasDerivAt_fTop {p : ℝ} (hp : 1 < p) (ν t : ℝ) (ht : 0 < t) :
    let E := Real.exp (1 + |ν| / (p - 1))
    HasDerivAt (fun s : ℝ ↦ s ^ (p - 1) * (Real.log (E + s)) ^ ν)
      (t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
        ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))) t := by
  intro E
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hEt : 0 < E + t := by linarith
  have hlog_pos : 0 < Real.log (E + t) := Real.log_pos (by linarith)
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun s ↦ Real.log (E + s)) ((E + t)⁻¹ * 1) t := by
    simpa using ((hasDerivAt_id t).const_add E).log hEt.ne'
  have h3 : HasDerivAt (fun s ↦ (Real.log (E + s)) ^ ν)
      (ν * (Real.log (E + t)) ^ (ν - 1) * ((E + t)⁻¹ * 1)) t := by
    convert h2.rpow_const (Or.inl hlog_pos.ne') using 1; ring
  convert h1.mul h3 using 1
  have hpow_split : t ^ (p - 1) = t ^ (p - 2) * t := by
    calc t ^ (p - 1) = t ^ ((p - 2) + 1) := by congr 1; ring
      _ = t ^ (p - 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
      _ = t ^ (p - 2) * t := by rw [Real.rpow_one]
  have hlog_split : Real.log (E + t) ^ ν =
      Real.log (E + t) ^ (ν - 1) * Real.log (E + t) := by
    calc Real.log (E + t) ^ ν = Real.log (E + t) ^ ((ν - 1) + 1) := by congr 1; ring
      _ = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) ^ (1 : ℝ) :=
          Real.rpow_add hlog_pos _ _
      _ = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) := by rw [Real.rpow_one]
  have hpow_eq : t ^ (p - 1 - 1) = t ^ (p - 2) := by congr 1; ring
  rw [hpow_split, hlog_split, hpow_eq]; ring

/-- Strictly increasing bijection property for `example2PhiRepaired p ν` (`p > 1`, `ν ∈ ℝ`). -/
theorem isPhiProfile_example2PhiRepaired {n : ℕ} {p : ℝ} (hp : 1 < p) (ν : ℝ) :
    IsPhiProfile n (example2PhiRepaired p ν) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  let fTop : ℝ → ℝ := fun t ↦ t ^ (p - 1) * (Real.log (E + t)) ^ ν
  let fTop' : ℝ → ℝ := fun t ↦ t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
    ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))
  have hfTop_deriv : ∀ t > 0, HasDerivAt fTop (fTop' t) t := fun t ht ↦
    hasDerivAt_fTop hp ν t ht
  have hfTop_pos_deriv : ∀ t > 0, 0 < fTop' t := by
    intro t ht
    have hEt : 0 < E + t := by linarith
    have hlog_ge : 1 + |ν| / (p - 1) ≤ Real.log (E + t) := by
      rw [← Real.log_exp (1 + |ν| / (p - 1))]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hlog_pos : 0 < Real.log (E + t) := lt_of_lt_of_le (by positivity) hlog_ge
    have hfrac_le : |ν * (t / (E + t))| ≤ |ν| := by
      rw [abs_mul, abs_of_pos (div_pos ht hEt)]
      exact mul_le_of_le_one_right (abs_nonneg ν) ((div_le_one hEt).mpr (by linarith))
    have hbr_pos : 0 < (p - 1) * Real.log (E + t) + ν * (t / (E + t)) := by
      have h1 : p - 1 + |ν| ≤ (p - 1) * Real.log (E + t) := by
        calc p - 1 + |ν| = (p - 1) * (1 + |ν| / (p - 1)) := by field_simp [hp1.ne']
          _ ≤ (p - 1) * Real.log (E + t) := mul_le_mul_of_nonneg_left hlog_ge hp1.le
      linarith [neg_abs_le (ν * (t / (E + t)))]
    dsimp only [fTop']
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hlog_pos _)) hbr_pos
  have hfTop_strictMono : StrictMonoOn fTop (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hfTop_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hfTop_deriv t ht).deriv]; exact hfTop_pos_deriv t ht)
  let fBot : ℝ → ℝ := fun t ↦ t ^ (p - 1) * (Real.log (E + t⁻¹)) ^ ν
  let fBot' : ℝ → ℝ := fun t ↦ t ^ (p - 2) * (Real.log (E + t⁻¹)) ^ (ν - 1) *
    ((p - 1) * Real.log (E + t⁻¹) - ν * (t⁻¹ / (E + t⁻¹)))
  have hfBot_deriv : ∀ t > 0, HasDerivAt fBot (fBot' t) t := by
    intro t ht
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hEt : 0 < E + t⁻¹ := by linarith
    have hlog_pos : 0 < Real.log (E + t⁻¹) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s ↦ Real.log (E + s⁻¹)) ((E + t⁻¹)⁻¹ * (-(t ^ 2)⁻¹)) t := by
      convert ((hasDerivAt_inv ht.ne').const_add E).log hEt.ne' using 1; ring
    have h3 : HasDerivAt (fun s ↦ (Real.log (E + s⁻¹)) ^ ν)
        (ν * (Real.log (E + t⁻¹)) ^ (ν - 1) * ((E + t⁻¹)⁻¹ * (-(t ^ 2)⁻¹))) t := by
      convert h2.rpow_const (Or.inl hlog_pos.ne') using 1; ring
    convert h1.mul h3 using 1
    dsimp only [fBot']
    have hpow_split : t ^ (p - 1) = t ^ (p - 2) * t := by
      calc t ^ (p - 1) = t ^ ((p - 2) + 1) := by congr 1; ring
        _ = t ^ (p - 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
        _ = t ^ (p - 2) * t := by rw [Real.rpow_one]
    have hlog_split : Real.log (E + t⁻¹) ^ ν =
        Real.log (E + t⁻¹) ^ (ν - 1) * Real.log (E + t⁻¹) := by
      calc Real.log (E + t⁻¹) ^ ν = Real.log (E + t⁻¹) ^ ((ν - 1) + 1) := by congr 1; ring
        _ = Real.log (E + t⁻¹) ^ (ν - 1) * Real.log (E + t⁻¹) ^ (1 : ℝ) :=
            Real.rpow_add hlog_pos _ _
        _ = Real.log (E + t⁻¹) ^ (ν - 1) * Real.log (E + t⁻¹) := by rw [Real.rpow_one]
    have hpow_eq : t ^ (p - 1 - 1) = t ^ (p - 2) := by congr 1; ring
    rw [hpow_split, hlog_split, hpow_eq]
    field_simp [ht.ne', hEt.ne']
    ring
  have hfBot_pos_deriv : ∀ t > 0, 0 < fBot' t := by
    intro t ht
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hEt : 0 < E + t⁻¹ := by linarith
    have hlog_ge : 1 + |ν| / (p - 1) ≤ Real.log (E + t⁻¹) := by
      rw [← Real.log_exp (1 + |ν| / (p - 1))]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hlog_pos : 0 < Real.log (E + t⁻¹) := lt_of_lt_of_le (by positivity) hlog_ge
    have hfrac_le : |ν * (t⁻¹ / (E + t⁻¹))| ≤ |ν| := by
      rw [abs_mul, abs_of_pos (div_pos htinv hEt)]
      exact mul_le_of_le_one_right (abs_nonneg ν) ((div_le_one hEt).mpr (by linarith))
    have hbr_pos : 0 < (p - 1) * Real.log (E + t⁻¹) - ν * (t⁻¹ / (E + t⁻¹)) := by
      have h1 : p - 1 + |ν| ≤ (p - 1) * Real.log (E + t⁻¹) := by
        calc p - 1 + |ν| = (p - 1) * (1 + |ν| / (p - 1)) := by field_simp [hp1.ne']
          _ ≤ (p - 1) * Real.log (E + t⁻¹) := mul_le_mul_of_nonneg_left hlog_ge hp1.le
      linarith [le_abs_self (ν * (t⁻¹ / (E + t⁻¹)))]
    dsimp only [fBot']
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hlog_pos _)) hbr_pos
  have hfBot_strictMono : StrictMonoOn fBot (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hfBot_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hfBot_deriv t ht).deriv]; exact hfBot_pos_deriv t ht)
  have hfBot_one : fBot 1 = fTop 1 := by simp [fBot, fTop]
  have hmono_Ici : StrictMonoOn (example2PhiRepaired p ν) (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [example2PhiRepaired_zero]
      exact example2PhiRepaired_pos ν hxy
    · have hy_pos : 0 < y := hx_pos.trans hxy
      rcases le_or_gt 1 x with hx1 | hx1
      · have hy1 : 1 ≤ y := hx1.trans hxy.le
        dsimp only [example2PhiRepaired]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
        exact hfTop_strictMono hx_pos hy_pos hxy
      · rcases le_or_gt 1 y with hy1 | hy1
        · dsimp only [example2PhiRepaired]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
            ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h,
            ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
          calc fBot x < fBot 1 := hfBot_strictMono hx_pos zero_lt_one hx1
            _ = fTop 1 := hfBot_one
            _ ≤ fTop y := hfTop_strictMono.monotoneOn zero_lt_one hy_pos hy1
        · dsimp only [example2PhiRepaired]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
            ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy1),
            ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h]
          exact hfBot_strictMono hx_pos hy_pos hxy
  obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
    log_rpow_le_const_mul_rpow (α := |ν|) (abs_nonneg ν) (half_pos hp1)
  have hcont_Ici : ContinuousOn (example2PhiRepaired p ν) (Ici 0) := by
    have htend0 : Tendsto (example2PhiRepaired p ν) (𝓝[>] 0) (𝓝 0) := by
      set K₀ := C_log * (E + 1) ^ ((p - 1) / 2)
      have hbound : Tendsto (fun t : ℝ ↦ K₀ * t ^ ((p - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t ^ ((p - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hcont := (Real.continuous_rpow_const (half_pos hp1).le).tendsto (0 : ℝ)
          rw [Real.zero_rpow (half_pos hp1).ne'] at hcont
          exact hcont.mono_left nhdsWithin_le_nhds
        simpa using h1.const_mul K₀
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
          fun t ht ↦ (example2PhiRepaired_pos ν ht.1).le)
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
      dsimp only [example2PhiRepaired]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
        ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
      have hEt_gt1 : 1 ≤ E + t⁻¹ := by have := inv_pos.mpr ht.1; linarith
      have hlog_ge1 : 1 ≤ Real.log (E + t⁻¹) := by
        have h1 : 1 ≤ 1 + |ν| / (p - 1) := by
          have : 0 ≤ |ν| / (p - 1) := div_nonneg (abs_nonneg ν) hp1.le
          linarith
        exact h1.trans ((Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) (by have := inv_pos.mpr ht.1; linarith)))
      have hlog_rpow : Real.log (E + t⁻¹) ^ ν ≤ C_log * (E + t⁻¹) ^ ((p - 1) / 2) := by
        calc Real.log (E + t⁻¹) ^ ν
            ≤ Real.log (E + t⁻¹) ^ |ν| := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_abs_self ν)
          _ ≤ C_log * (E + t⁻¹) ^ ((p - 1) / 2) := hC_log (E + t⁻¹) hEt_gt1
      have hEt_le : E + t⁻¹ ≤ (E + 1) * t⁻¹ := by
        have htinv_gt1 : 1 ≤ t⁻¹ := ((one_lt_inv₀ ht.1).mpr ht.2).le
        nlinarith [Real.exp_pos (1 + |ν| / (p - 1))]
      have hEt_rpow : (E + t⁻¹) ^ ((p - 1) / 2) ≤
          (E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)) := by
        calc (E + t⁻¹) ^ ((p - 1) / 2)
            ≤ ((E + 1) * t⁻¹) ^ ((p - 1) / 2) :=
              Real.rpow_le_rpow (by positivity) hEt_le (half_pos hp1).le
          _ = (E + 1) ^ ((p - 1) / 2) * (t⁻¹) ^ ((p - 1) / 2) :=
              Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.1.le)
          _ = (E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)) := by
              rw [Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le]
      calc t ^ (p - 1) * Real.log (E + t⁻¹) ^ ν
          ≤ t ^ (p - 1) * (C_log * ((E + 1) ^ ((p - 1) / 2) * t ^ (-((p - 1) / 2)))) :=
            mul_le_mul_of_nonneg_left
              (hlog_rpow.trans (mul_le_mul_of_nonneg_left hEt_rpow hC_log_pos.le))
              (Real.rpow_nonneg ht.1.le _)
        _ = K₀ * (t ^ (p - 1) * t ^ (-((p - 1) / 2))) := by dsimp only [K₀]; ring
        _ = K₀ * t ^ ((p - 1) / 2) := by
            rw [← Real.rpow_add ht.1]; congr 2; ring
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · change Tendsto (example2PhiRepaired p ν) (𝓝[Ici 0] 0) (𝓝 (example2PhiRepaired p ν 0))
      have hnhds : 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 := by rw [← insert_Ioi, nhdsWithin_insert]
      rw [hnhds, tendsto_sup]
      refine ⟨tendsto_pure_nhds (example2PhiRepaired p ν) 0, ?_⟩
      rw [example2PhiRepaired_zero]
      exact htend0
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · have heq : example2PhiRepaired p ν =ᶠ[𝓝 x] fBot := by
          filter_upwards [Ioo_mem_nhds hx_pos hx1] with t ht
          dsimp only [example2PhiRepaired]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
            ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
        exact ((hfBot_deriv x hx_pos).continuousAt.congr_of_eventuallyEq heq).continuousWithinAt
      · refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_continuous_left'_right']
        have hval1 : example2PhiRepaired p ν 1 = fTop 1 := by
          dsimp only [example2PhiRepaired]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        refine ⟨?_, ?_⟩
        · dsimp only [ContinuousWithinAt]
          have heq_lt : example2PhiRepaired p ν =ᶠ[𝓝[<] (1 : ℝ)] fBot := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
            dsimp only [example2PhiRepaired]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2),
              ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
          have ht_lt : Tendsto fBot (𝓝[<] 1) (𝓝 (fBot 1)) :=
            (hfBot_deriv 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [hval1, ← hfBot_one]
          exact ht_lt.congr' heq_lt.symm
        · dsimp only [ContinuousWithinAt]
          have heq_gt : example2PhiRepaired p ν =ᶠ[𝓝[>] (1 : ℝ)] fTop := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            dsimp only [example2PhiRepaired]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h]
          have ht_gt : Tendsto fTop (𝓝[>] 1) (𝓝 (fTop 1)) :=
            (hfTop_deriv 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [hval1]
          exact ht_gt.congr' heq_gt.symm
      · have heq : example2PhiRepaired p ν =ᶠ[𝓝 x] fTop := by
          filter_upwards [Ioi_mem_nhds hx1] with t ht
          dsimp only [example2PhiRepaired]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
        exact ((hfTop_deriv x hx_pos).continuousAt.congr_of_eventuallyEq heq).continuousWithinAt
  have htend_top : Tendsto (example2PhiRepaired p ν) atTop atTop := by
    set K_top := C_log⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2))
    have hge : ∀ᶠ t in atTop, K_top * t ^ ((p - 1) / 2) ≤ example2PhiRepaired p ν t := by
      filter_upwards [eventually_ge_atTop (max E 1)] with t ht
      have ht1 : 1 ≤ t := (le_max_right E 1).trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hEt_gt1 : 1 ≤ E + t := by linarith [Real.exp_pos (1 + |ν| / (p - 1))]
      have hlog_ge1 : 1 ≤ Real.log (E + t) := by
        have h1 : 1 ≤ 1 + |ν| / (p - 1) := by
          have : 0 ≤ |ν| / (p - 1) := div_nonneg (abs_nonneg ν) hp1.le
          linarith
        exact h1.trans ((Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (1 + |ν| / (p - 1))])))
      have hlog_low : C_log⁻¹ * (E + t) ^ (-((p - 1) / 2)) ≤ Real.log (E + t) ^ ν := by
        have h1 : Real.log (E + t) ^ (-ν) ≤ C_log * (E + t) ^ ((p - 1) / 2) :=
          (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (neg_le_abs ν)).trans
            (hC_log (E + t) hEt_gt1)
        have h2 := inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_ge1) _) h1
        rw [← Real.rpow_neg (zero_lt_one.trans_le hlog_ge1).le, neg_neg,
          mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hEt_gt1).le] at h2
        exact h2
      have hEt_le_2t : E + t ≤ 2 * t := by linarith [le_max_left E 1]
      dsimp only [example2PhiRepaired, K_top]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
      calc C_log⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2)) * t ^ ((p - 1) / 2)
          = C_log⁻¹ * (2 : ℝ) ^ (-((p - 1) / 2)) * (t ^ (-((p - 1) / 2)) * t ^ (p - 1)) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
        _ = C_log⁻¹ * ((2 : ℝ) ^ (-((p - 1) / 2)) * t ^ (-((p - 1) / 2))) * t ^ (p - 1) := by
            ring
        _ = C_log⁻¹ * (2 * t) ^ (-((p - 1) / 2)) * t ^ (p - 1) := by
            rw [Real.mul_rpow zero_le_two ht_pos.le]
        _ ≤ C_log⁻¹ * (E + t) ^ (-((p - 1) / 2)) * t ^ (p - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hEt_le_2t
                (neg_nonpos.mpr (half_pos hp1).le)) (inv_nonneg.mpr hC_log_pos.le))
              (Real.rpow_nonneg ht_pos.le _)
        _ ≤ Real.log (E + t) ^ ν * t ^ (p - 1) :=
            mul_le_mul_of_nonneg_right hlog_low (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (p - 1) * Real.log (E + t) ^ ν := mul_comm _ _
    have hlow_tend : Tendsto (fun t : ℝ ↦ K_top * t ^ ((p - 1) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hp1)).const_mul_atTop (by dsimp [K_top]; positivity)
    exact tendsto_atTop_mono' atTop hge hlow_tend
  refine isPhiProfile_of_strictMonoOn hmono_Ici
    ⟨fun x hx ↦ mem_Ici.mpr ?_, hmono_Ici.injOn, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
    · rw [example2PhiRepaired_zero]
    · exact (example2PhiRepaired_pos ν hpos).le
  · obtain ⟨R, hR_ge, hR_gt1⟩ :=
      ((tendsto_atTop.mp htend_top y).and (eventually_gt_atTop (1 : ℝ))).exists
    have hy_mem : y ∈ Icc (example2PhiRepaired p ν 0) (example2PhiRepaired p ν R) := by
      rw [example2PhiRepaired_zero]; exact ⟨mem_Ici.mp hy, hR_ge⟩
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc (zero_le_one.trans hR_gt1.le)
        (hcont_Ici.mono Icc_subset_Ici_self) hy_mem
    exact ⟨t, mem_Ici.mpr ht_mem.1, ht_eq⟩

end RepairedExample2Profile

/-! ### 2. Derivative asymptotic `(e2.2.4)` on $(1, \infty)$ -/

section Example2Deriv

private lemma fTop_deriv_asymp_top {p : ℝ} (hp : 1 < p) (ν : ℝ) :
    let E := Real.exp (1 + |ν| / (p - 1))
    let fTop' : ℝ → ℝ := fun t ↦ t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
      ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))
    ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 2) * (Real.log t) ^ ν ≤ fTop' t ∧
        fTop' t ≤ a₂ * t ^ (p - 2) * (Real.log t) ^ ν := by
  intro E fTop'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set T₀ := max E (max 2 (Real.exp (2 * |ν| / (p - 1))))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans (le_max_right _ _))
  have hfTop_eq : ∀ t ≥ T₀,
      ((p - 1) / 2) * t ^ (p - 2) * (Real.log (E + t)) ^ ν ≤ fTop' t ∧
        fTop' t ≤ (3 * (p - 1) / 2) * t ^ (p - 2) * (Real.log (E + t)) ^ ν := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans (hT₀_gt1.trans_le ht)
    have hEt : 0 < E + t := by linarith [Real.exp_pos (1 + |ν| / (p - 1))]
    have hlog_ge : 2 * |ν| / (p - 1) ≤ Real.log (E + t) := by
      have ht_exp : Real.exp (2 * |ν| / (p - 1)) ≤ t :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans ht
      rw [← Real.log_exp (2 * |ν| / (p - 1))]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (1 + |ν| / (p - 1))])
    have hlog_pos : 0 < Real.log (E + t) := by
      have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
      exact Real.log_pos (by linarith)
    have hfrac_le : |ν * (t / (E + t))| ≤ |ν| := by
      rw [abs_mul, abs_of_pos (div_pos ht_pos hEt)]
      exact mul_le_of_le_one_right (abs_nonneg ν)
        ((div_le_one hEt).mpr (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]))
    have hν_le : |ν| ≤ ((p - 1) / 2) * Real.log (E + t) := by
      have h := mul_le_mul_of_nonneg_left hlog_ge (half_pos hp1).le
      calc |ν| = (p - 1) / 2 * (2 * |ν| / (p - 1)) := by field_simp [hp1.ne']
        _ ≤ (p - 1) / 2 * Real.log (E + t) := h
    have hbr_lo : (p - 1) / 2 * Real.log (E + t) ≤
        (p - 1) * Real.log (E + t) + ν * (t / (E + t)) := by
      linarith [neg_abs_le (ν * (t / (E + t)))]
    have hbr_hi : (p - 1) * Real.log (E + t) + ν * (t / (E + t)) ≤
        3 * (p - 1) / 2 * Real.log (E + t) := by
      linarith [le_abs_self (ν * (t / (E + t)))]
    have hlog_split : Real.log (E + t) ^ (ν - 1) * Real.log (E + t) = Real.log (E + t) ^ ν := by
      calc Real.log (E + t) ^ (ν - 1) * Real.log (E + t)
          = Real.log (E + t) ^ (ν - 1) * Real.log (E + t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Real.log (E + t) ^ ((ν - 1) + 1) := (Real.rpow_add hlog_pos _ _).symm
        _ = Real.log (E + t) ^ ν := by congr 1; ring
    have hfac_nn : 0 ≤ t ^ (p - 2) * Real.log (E + t) ^ (ν - 1) :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
    refine ⟨?_, ?_⟩
    · calc (p - 1) / 2 * t ^ (p - 2) * Real.log (E + t) ^ ν
          = t ^ (p - 2) * Real.log (E + t) ^ (ν - 1) * ((p - 1) / 2 * Real.log (E + t)) := by
            rw [← hlog_split]; ring
        _ ≤ fTop' t := mul_le_mul_of_nonneg_left hbr_lo hfac_nn
    · calc fTop' t ≤ t ^ (p - 2) * Real.log (E + t) ^ (ν - 1) *
            (3 * (p - 1) / 2 * Real.log (E + t)) := mul_le_mul_of_nonneg_left hbr_hi hfac_nn
        _ = 3 * (p - 1) / 2 * t ^ (p - 2) * Real.log (E + t) ^ ν := by rw [← hlog_split]; ring
  have hlog_ratio :
      ∀ t ≥ T₀, Real.log t ≤ Real.log (E + t) ∧ Real.log (E + t) ≤ 2 * Real.log t := by
    intro t ht
    have ht_gt1 : 1 < t := hT₀_gt1.trans_le ht
    refine ⟨Real.log_le_log (zero_lt_one.trans ht_gt1)
      (by linarith [Real.exp_pos (1 + |ν| / (p - 1))]), ?_⟩
    have hEt : E + t ≤ t ^ 2 := by
      have hE_le : E ≤ t := (le_max_left _ _).trans ht
      have h2_le : 2 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
      nlinarith
    calc Real.log (E + t) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) hEt
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 ν with hν | hν
  · refine ⟨(p - 1) / 2, 3 * (p - 1) / 2 * (2 : ℝ) ^ ν, T₀,
      half_pos hp1, by positivity, hT₀_gt1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans (hT₀_gt1.trans_le ht)
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    obtain ⟨hf_lo, hf_hi⟩ := hfTop_eq t ht
    refine ⟨?_, ?_⟩
    · calc (p - 1) / 2 * t ^ (p - 2) * Real.log t ^ ν
          ≤ (p - 1) / 2 * t ^ (p - 2) * Real.log (E + t) ^ ν :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_pos.le h1 hν)
              (mul_nonneg (half_pos hp1).le (Real.rpow_nonneg ht_pos.le _))
        _ ≤ fTop' t := hf_lo
    · have hmul : 3 * (p - 1) / 2 * (2 : ℝ) ^ ν * t ^ (p - 2) * Real.log t ^ ν =
          3 * (p - 1) / 2 * t ^ (p - 2) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact hf_hi.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hlog_pos.le.trans h1) h2 hν)
        (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)))
  · refine ⟨(p - 1) / 2 * (2 : ℝ) ^ ν, 3 * (p - 1) / 2, T₀,
      by positivity, by positivity, hT₀_gt1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans (hT₀_gt1.trans_le ht)
    have hlog_pos : 0 < Real.log t := Real.log_pos (hT₀_gt1.trans_le ht)
    obtain ⟨h1, h2⟩ := hlog_ratio t ht
    obtain ⟨hf_lo, hf_hi⟩ := hfTop_eq t ht
    refine ⟨?_, ?_⟩
    · have hmul : (p - 1) / 2 * (2 : ℝ) ^ ν * t ^ (p - 2) * Real.log t ^ ν =
          (p - 1) / 2 * t ^ (p - 2) * (2 * Real.log t) ^ ν := by
        rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
      rw [hmul]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hlog_pos.trans_le h1) h2 hν.le)
        (mul_nonneg (half_pos hp1).le (Real.rpow_nonneg ht_pos.le _))).trans hf_lo
    · exact hf_hi.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hlog_pos h1 hν.le)
        (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)))

theorem hasDerivAt_example2Phi_of_one_lt {p : ℝ} (hp : 1 < p) (ν : ℝ) {t : ℝ} (ht : 1 < t) :
    let E := Real.exp (1 + |ν| / (p - 1))
    HasDerivAt (example2Phi p ν)
      (t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
        ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))) t := by
  intro E
  refine (hasDerivAt_fTop hp ν t (zero_lt_one.trans ht)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact example2Phi_of_one_le (le_of_lt hs)

theorem hasDerivAt_example2PhiRepaired_of_one_lt {p : ℝ} (hp : 1 < p) (ν : ℝ) {t : ℝ}
    (ht : 1 < t) :
    let E := Real.exp (1 + |ν| / (p - 1))
    HasDerivAt (example2PhiRepaired p ν)
      (t ^ (p - 2) * (Real.log (E + t)) ^ (ν - 1) *
        ((p - 1) * Real.log (E + t) + ν * (t / (E + t)))) t := by
  intro E
  refine (hasDerivAt_fTop hp ν t (zero_lt_one.trans ht)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  dsimp only [example2PhiRepaired]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h

/-- Derivative asymptotic `(e2.2.4)` (`main.tex:825-833`) for `example2Phi`. -/
theorem example2Phi_deriv_asymp_top {p : ℝ} (hp : 1 < p) (ν : ℝ) :
    ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, HasDerivAt (example2Phi p ν) (deriv (example2Phi p ν) t) t ∧
        a₁ * t ^ (p - 2) * (Real.log t) ^ ν ≤ deriv (example2Phi p ν) t ∧
        deriv (example2Phi p ν) t ≤ a₂ * t ^ (p - 2) * (Real.log t) ^ ν := by
  obtain ⟨a₁, a₂, T₀, ha₁, ha₂, hT₀, hbound⟩ := fTop_deriv_asymp_top hp ν
  refine ⟨a₁, a₂, T₀, ha₁, ha₂, hT₀, fun t ht ↦ ?_⟩
  have hd := hasDerivAt_example2Phi_of_one_lt hp ν (hT₀.trans_le ht)
  dsimp only at hd
  have heq : deriv (example2Phi p ν) t = _ := hd.deriv
  refine ⟨heq ▸ hd, ?_, ?_⟩
  · simpa only [heq] using (hbound t ht).1
  · simpa only [heq] using (hbound t ht).2

/-- Derivative asymptotic `(e2.2.4)` (`main.tex:825-833`) for `example2PhiRepaired`. -/
theorem example2PhiRepaired_deriv_asymp_top {p : ℝ} (hp : 1 < p) (ν : ℝ) :
    ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, HasDerivAt (example2PhiRepaired p ν) (deriv (example2PhiRepaired p ν) t) t ∧
        a₁ * t ^ (p - 2) * (Real.log t) ^ ν ≤ deriv (example2PhiRepaired p ν) t ∧
        deriv (example2PhiRepaired p ν) t ≤ a₂ * t ^ (p - 2) * (Real.log t) ^ ν := by
  obtain ⟨a₁, a₂, T₀, ha₁, ha₂, hT₀, hbound⟩ := fTop_deriv_asymp_top hp ν
  refine ⟨a₁, a₂, T₀, ha₁, ha₂, hT₀, fun t ht ↦ ?_⟩
  have hd := hasDerivAt_example2PhiRepaired_of_one_lt hp ν (hT₀.trans_le ht)
  dsimp only at hd
  have heq : deriv (example2PhiRepaired p ν) t = _ := hd.deriv
  refine ⟨heq ▸ hd, ?_, ?_⟩
  · simpa only [heq] using (hbound t ht).1
  · simpa only [heq] using (hbound t ht).2

end Example2Deriv

end Papers.arxiv_2212_13493

