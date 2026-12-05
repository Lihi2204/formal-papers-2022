module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00708.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2205_00708.VarianceFormula

/-!
# Variance Bridge and Hoeffding-Square Approximation of `\Sigma_s`

This module establishes the contraction variance formula under `IsTensorA1`, `IsTensorA2`, and
`IsTensorA3`, the falling-factorial approximation bound, the Hoeffding-square representation of
`tensorSigma`, the resulting lower bound on `tensorSigma`, and the auxiliary upper bounds on
`tensorB` and `tensorSeminorm (tensorHoeffdingOp (tensorSumPrefix ...))`.

## Main declarations

- `Papers.«arxiv-2205.00708».variance_tensorInner_eq`: exact variance expansion of
  `tensorInner θ X` under `IsTensorA1`, `IsTensorA2`, `IsTensorA3`, and `2 * d ≤ n`.
- `Papers.«arxiv-2205.00708».abs_descFactorial_div_pow_sub_one_le`: bound
  `|(n - k)! / ((n - k - ℓ)! * n^ℓ) - 1| ≤ (k + ℓ)^2 / n` for `0 < n` and `k + ℓ ≤ n`.
- `Papers.«arxiv-2205.00708».abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le`:
  quantitative approximation of `n^s * tensorSigma` by `∑ p, E[H[A_{[s]}[X]](p)^2]`.
- `Papers.«arxiv-2205.00708».neg_le_tensorSigma`: lower bound `-(8 * d^2 * 2^d / n) ≤ Σ_s`.
- `Papers.«arxiv-2205.00708».tensorB_le_abs_tensorDelta_zero_add`: bound
  `tensorB P X ≤ |δ_0| + 4 * d^2 / n`.
- `Papers.«arxiv-2205.00708».tensorSeminorm_hoeffding_sumPrefix_sq_le` and
  `Papers.«arxiv-2205.00708».tensorSeminorm_hoeffding_sumPrefix_sq_le_factorial`:
  `2^(2s)` and `12 * s!` seminorm bounds for `H[S_{[s]}[θ]]`.
- `Papers.«arxiv-2205.00708».exists_tensorSigmaApprox_witness`: nontrivial concrete witness on
  `Bool` verifying the `tensorSigma` approximation and lower bound.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{p1.2}` (`\label{e1.8}`), `\label{f1.3}`, `\label{l10.5}`
  (`\label{e10.14}`–`\label{e10.22}`), `\label{f10.6}`, `\label{e11.35}`, and `\label{e11.37}`.

## Formalization notes

- In `\label{e10.20}` (`Tensors-v3.tex`, line 2235), the
  intermediate bound `(4d^2/n) + ∑_{t=1}^{d-h} (1/n^t)(1/t!)((d-h)!/(d-h-t)!)^2 ≤ 7d^2/n`
  fails when `2 * d ≤ n ≪ d^2` (e.g. `d = 20, n = 40, h = 0`) because the falling-factorial
  prefactor `(n - h)! / ((n - 2d + h + t)! * n^{2(d-h)-t})` was dropped prematurely before summing
  over `t`. Retaining the exact nonnegative weights `c_t` (whose sum over `t = 0..d-h` is at most
  `1`) directly yields `|E[A_{[h]}[X](p)^2] - δ_h| ≤ 2(1 - c_0) ≤ 4d^2/n ≤ 7d^2/n` for all
  `n ≥ 2d`, leaving `\label{e10.21}`, `\label{l10.5}`, `\label{f1.3}`, and `\label{e11.35}` valid
  in full generality.
- In `\label{f10.6}` (`Tensors-v3.tex`, line 2227), `n - k - ℓ)!`
  has a missing left parenthesis, and the proof applies the bound in `\label{e10.20}` at
  `k = h`, `ℓ = 2(d - h)` where `k + ℓ = 2d - h ≤ 2d ≤ n` rather than `ℓ ≤ d`. We formalize
  `abs_descFactorial_div_pow_sub_one_le` under the natural sharp condition `0 < n` and `k + ℓ ≤ n`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Variance Formula Bridge -/

section VarianceBridge

/-- Variance formula for a linear contraction `tensorInner θ X`: for a probability measure `P` on
`Ω`, `2 * d ≤ n`, `X` satisfying `IsTensorA1 P X` and `IsTensorA2 P X`, and `θ` satisfying
`IsTensorA3 θ`, `variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P` equals the alternating
correlation-difference seminorm expansion. -/
theorem variance_tensorInner_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (h : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) :
    variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P =
      ∑ s ∈ Finset.range (d + 1),
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            tensorSigma h s hsd P X * tensorSeminorm s hsd θ ^ 2
        else 0 := by
  have hfn : (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) =
      fun ω ↦ ∑ i : Fin d → Fin n, θ i * X i ω := by ext ω; exact tensorInner_apply _ _
  rw [hfn, variance_tensorInner_eq_of_corr (fun i ↦ hA1.memLp_two i) (fun i ↦ (hA1 i).2.1)
    (fun s hs ↦ tensorDelta h s hs P X)
    (fun i j hi hj ↦ integral_mul_eq_tensorDelta h _ hA1 hA2 hi hj rfl)
    (isTensorA3_iff.mp hA3).1 (isTensorA3_iff.mp hA3).2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsd : s ≤ d
  · simp only [hsd, ↓reduceDIte]
    have h1 : tensorSigma h s hsd P X = ∑ t : Fin (s + 1), if htd : t.1 ≤ d then
        (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) * tensorDelta h t.1 htd P X else 0 := by
      rw [tensorSigma_def]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [(Nat.lt_succ_iff.mp t.2).trans hsd, ↓reduceDIte]
    have hsig :
        (∑ t ∈ Finset.range (s + 1), if hts : t ≤ s then
            (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * tensorDelta h t (hts.trans hsd) P X
          else 0) = tensorSigma h s hsd P X := by
      rw [h1, Fin.sum_univ_eq_sum_range (fun t ↦ if htd : t ≤ d then
        (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * tensorDelta h t htd P X else 0)]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have hts : t ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
        simp only [hts, hts.trans hsd, ↓reduceDIte]
    have hsem :
        (∑ p : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
            ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2) =
          tensorSeminorm s hsd θ ^ 2 := by rw [tensorSeminorm_sq]; simp only [extendsPrefix_iff]
    rw [hsig, hsem]
  · simp [hsd]

end VarianceBridge

/-! ## Falling-Factorial Bounds and Counting Helpers -/

section FallingFactorial

private lemma descFactorial_div_pow_eq_prod {n k ℓ : ℕ} (hn : 0 < n) (hkl : k + ℓ ≤ n) :
    ((n - k).factorial : ℝ) / (((n - k - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ) =
      ∏ u ∈ Finset.range ℓ, (1 - (k + u : ℝ) / (n : ℝ)) := by
  induction ℓ with
  | zero => simp [Nat.factorial_ne_zero]
  | succ ℓ ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((n - k - (ℓ + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne : (n : ℝ) - ((k : ℝ) + (ℓ : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ k + ℓ))
    have hsucc : n - k - ℓ = (n - k - (ℓ + 1)) + 1 := by omega
    have hcast : ((n - k - ℓ : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + (ℓ : ℝ)) := by
      rw [show n - k - ℓ = n - (k + ℓ) by omega, Nat.cast_sub (by omega), Nat.cast_add]
    rw [hsucc, Nat.factorial_succ, Nat.cast_mul, ← hsucc, hcast, pow_succ]
    field_simp [hn0, hfac0, hne]

private lemma prod_one_sub_bounds {m : ℕ} {f : ℕ → ℝ} (hf : ∀ u < m, 0 ≤ f u ∧ f u ≤ 1) :
    1 - ∑ u ∈ Finset.range m, f u ≤ ∏ u ∈ Finset.range m, (1 - f u) ∧
      ∏ u ∈ Finset.range m, (1 - f u) ≤ 1 ∧ 0 ≤ ∏ u ∈ Finset.range m, (1 - f u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu ↦ hf u (Nat.lt_succ_of_lt hu))
    obtain ⟨hm0, hm1⟩ := hf m (Nat.lt_succ_self m)
    have hs0 : 0 ≤ ∑ u ∈ Finset.range m, f u :=
      Finset.sum_nonneg fun u hu ↦ (hf u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    refine ⟨by nlinarith, ?_, mul_nonneg h3 (by linarith)⟩
    calc (∏ u ∈ Finset.range m, (1 - f u)) * (1 - f m)
        ≤ 1 * (1 - f m) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ 1 := by linarith

private lemma two_mul_sum_add_range_le (k ℓ : ℕ) :
    2 * (∑ u ∈ Finset.range ℓ, (k + u)) ≤ ℓ * (2 * k + ℓ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Finset.sum_range_succ, mul_add]; nlinarith

private lemma descFactorial_div_pow_bounds {n k ℓ : ℕ} (hn : 0 < n) (hkl : k + ℓ ≤ n) :
    1 - ((ℓ : ℝ) * (2 * (k : ℝ) + (ℓ : ℝ))) / (2 * (n : ℝ)) ≤
        ((n - k).factorial : ℝ) / (((n - k - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ) ∧
      ((n - k).factorial : ℝ) / (((n - k - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ) ≤ 1 := by
  rw [descFactorial_div_pow_eq_prod hn hkl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hlow, hhigh, _⟩ := prod_one_sub_bounds (m := ℓ) (f := fun u ↦ (k + u : ℝ) / (n : ℝ))
    fun u hu ↦ ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k + u ≤ n))⟩
  refine ⟨le_trans ?_ hlow, hhigh⟩
  have hsum : (∑ u ∈ Finset.range ℓ, (k + u : ℝ) / (n : ℝ)) ≤
      ((ℓ : ℝ) * (2 * (k : ℝ) + (ℓ : ℝ))) / (2 * (n : ℝ)) := by
    rw [← Finset.sum_div, div_le_div_iff₀ hn_pos (by positivity)]
    have hreal : 2 * (∑ u ∈ Finset.range ℓ, ((k : ℝ) + (u : ℝ))) ≤
        (ℓ : ℝ) * (2 * (k : ℝ) + (ℓ : ℝ)) := by exact_mod_cast two_mul_sum_add_range_le k ℓ
    nlinarith
  linarith

/-- Normalized falling-factorial approximation: for `0 < n` and `k + ℓ ≤ n`,
`((n - k)! / ((n - k - ℓ)! * n ^ ℓ))` lies within `(k + ℓ)^2 / n` of `1`. In particular, this
holds whenever `1 ≤ d`, `2 * d ≤ n`, and `k, ℓ ≤ d`. -/
theorem abs_descFactorial_div_pow_sub_one_le {n k ℓ : ℕ} (hn : 0 < n) (hkl : k + ℓ ≤ n) :
    |((n - k).factorial : ℝ) / (((n - k - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ) - 1| ≤
      ((k + ℓ : ℝ) ^ 2) / (n : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := descFactorial_div_pow_bounds hn hkl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hnum : (ℓ : ℝ) * (2 * (k : ℝ) + (ℓ : ℝ)) ≤ 2 * (k + ℓ : ℝ) ^ 2 := by nlinarith
  have hfrac : ((ℓ : ℝ) * (2 * (k : ℝ) + (ℓ : ℝ))) / (2 * (n : ℝ)) ≤
      ((k + ℓ : ℝ) ^ 2) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma nat_descFactorial_cast_eq_div {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    ((m.descFactorial ℓ : ℕ) : ℝ) = (m.factorial : ℝ) / ((m - ℓ).factorial : ℝ) := by
  induction ℓ with
  | zero => simp [Nat.factorial_ne_zero]
  | succ ℓ ih =>
    have hfac0 : ((m - (ℓ + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne : (m : ℝ) - (ℓ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ ℓ))
    have hsucc : m - ℓ = (m - (ℓ + 1)) + 1 := by omega
    have hcast : ((m - ℓ : ℕ) : ℝ) = (m : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), hsucc, Nat.factorial_succ,
      Nat.cast_mul, ← hsucc, hcast]
    field_simp [hfac0, hne]

private lemma card_filter_inj_extendsPrefix (h ℓ n : ℕ) (hln : h + ℓ ≤ n)
    {p : Fin h → Fin n} (hp : Function.Injective p) :
    (Finset.univ.filter (fun q : Fin (h + ℓ) → Fin n ↦
      Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right h ℓ) p q)).card =
      (n - h).descFactorial ℓ := by
  induction ℓ with
  | zero =>
    have hEq : Finset.univ.filter (fun q : Fin (h + 0) → Fin n ↦
        Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right h 0) p q) = {p} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        extendsPrefix_iff]
      exact ⟨fun hq ↦ funext fun r ↦ hq.2 r, fun hq ↦ by subst hq; exact ⟨hp, fun _ ↦ rfl⟩⟩
    rw [hEq, Finset.card_singleton, Nat.descFactorial_zero]
  | succ ℓ ih =>
    let S₁ := Finset.univ.filter (fun q : Fin (h + (ℓ + 1)) → Fin n ↦
      Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right h (ℓ + 1)) p q)
    let S₀ := Finset.univ.filter (fun q : Fin (h + ℓ) → Fin n ↦
      Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right h ℓ) p q)
    let res : (Fin (h + (ℓ + 1)) → Fin n) → (Fin (h + ℓ) → Fin n) :=
      fun q k ↦ q (Fin.castLE (Nat.le_succ _) k)
    have hmaps : ∀ q ∈ S₁, res q ∈ S₀ := fun q hq ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, extendsPrefix_iff] at hq
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, extendsPrefix_iff]
      exact ⟨fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (hq.1 hab)), fun r ↦ hq.2 r⟩
    change S₁.card = (n - h).descFactorial (ℓ + 1)
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ q' ∈ S₀, (∑ _q ∈ S₁.filter (fun q ↦ res q = q'), 1) = n - (h + ℓ) := by
      intro q' hq'
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, extendsPrefix_iff] at hq'
      rw [← Finset.card_eq_sum_ones]
      have hcard : (S₁.filter (fun q ↦ res q = q')).card =
          (Finset.univ \ Finset.univ.image q').card := by
        refine Finset.card_bij (fun q _ ↦ q ⟨h + ℓ, Nat.lt_succ_self _⟩)
          (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_) (fun x hx ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter] at hq
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.mem_image]; rintro ⟨k, _, hk⟩
          have hkq : q (Fin.castLE (Nat.le_succ _) k) = q ⟨h + ℓ, Nat.lt_succ_self _⟩ :=
            (congrFun hq.2 k).trans hk
          have hv := congrArg Fin.val (hq.1.2.1 hkq); simp only [Fin.val_castLE] at hv
          exact absurd hv (Nat.ne_of_lt k.2)
        · rw [Finset.mem_filter] at hq₁ hq₂
          funext k; by_cases hk : k.1 < h + ℓ
          · exact (congrFun hq₁.2 ⟨k.1, hk⟩).trans (congrFun hq₂.2 ⟨k.1, hk⟩).symm
          · rw [show k = ⟨h + ℓ, Nat.lt_succ_self _⟩ by
              rw [Fin.ext_iff]; dsimp only; have := k.2; omega, hEq]
        · rw [Finset.mem_sdiff, Finset.mem_image] at hx
          let q : Fin (h + (ℓ + 1)) → Fin n := fun k ↦ if hk : k.1 < h + ℓ then q' ⟨k.1, hk⟩ else x
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩,
            by simp [q]⟩
          · intro a b hab; simp only [q] at hab; split_ifs at hab with ha hb hb
            · exact Fin.ext (by simpa using congrArg Fin.val (hq'.1 hab))
            · exact absurd ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩ hx.2
            · exact absurd ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩ hx.2
            · have ha2 := a.2; have hb2 := b.2; exact Fin.ext (by omega)
          · exact extendsPrefix_iff.mpr fun r ↦ by
              have hr : r.1 < h + ℓ := by omega
              change (if hk : r.1 < h + ℓ then q' ⟨r.1, hk⟩ else x) = p r
              simp only [hr, ↓reduceDIte]; exact hq'.2 r
          · funext k; change (if hk : k.1 < h + ℓ then q' ⟨k.1, hk⟩ else x) = q' k; simp [k.2]
      rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ hq'.1, Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih (by omega),
      Nat.descFactorial_succ, show n - h - ℓ = n - (h + ℓ) by omega]; ring

private lemma card_injTupleSet (h n : ℕ) (hn : h ≤ n) :
    (injTupleSet n h).card = n.descFactorial h := by
  have hcard : (injTupleSet n h).card = (Finset.univ.filter (fun q : Fin (0 + h) → Fin n ↦
      Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right 0 h) Fin.elim0 q)).card := by
    refine Finset.card_bij (fun q _ ↦ q ∘ Fin.cast (Nat.zero_add h))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_injTupleSet.mp hq).comp (Fin.cast_injective (Nat.zero_add h)),
        extendsPrefix_iff.mpr fun r ↦ Fin.elim0 r⟩)
      (fun q₁ _ q₂ _ hEq ↦ funext fun k ↦ by
        simpa using congrFun hEq (Fin.cast (Nat.zero_add h).symm k))
      (fun q hq ↦ ⟨q ∘ Fin.cast (Nat.zero_add h).symm, mem_injTupleSet.mpr
        ((Finset.mem_filter.mp hq).2.1.comp (Fin.cast_injective (Nat.zero_add h).symm)),
        funext fun k ↦ by simp⟩)
  rw [hcard, card_filter_inj_extendsPrefix 0 h n (by omega) (fun a _ _ ↦ Fin.elim0 a),
    Nat.sub_zero]

end FallingFactorial

/-! ## Deterministic Hoeffding-Sum Identity `(\mathrm{e}10.15)`–`(\mathrm{e}10.17)` -/

section DeterministicHoeffdingSum

private lemma neg_one_pow_sub_two_mul {m k : ℕ} (hk : k ≤ 2 * m) :
    (-1 : ℝ) ^ (2 * m - k) = (-1 : ℝ) ^ k := by
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * m - k) * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, show 2 * m - k + k = 2 * m by omega, h1]
  have h3 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (2 * m - k)
      = (-1 : ℝ) ^ (2 * m - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h3, mul_one]
    _ = ((-1 : ℝ) ^ (2 * m - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
    _ = (-1 : ℝ) ^ k := by rw [h2, one_mul]

private lemma neg_one_pow_sub_eq_mul {m k : ℕ} (hk : k ≤ m) :
    (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := by
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  calc (-1 : ℝ) ^ (m - k)
      = (-1 : ℝ) ^ (2 * k) * (-1 : ℝ) ^ (m - k) := by rw [h1, one_mul]
    _ = (-1 : ℝ) ^ (m + k) := by rw [← pow_add, show 2 * k + (m - k) = m + k by omega]
    _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := pow_add (-1 : ℝ) m k

private lemma card_filter_extendsSubset {s n : ℕ} (F : Finset (Fin s)) (g : F → Fin n) :
    (Finset.univ.filter (ExtendsSubset g)).card = n ^ (s - F.card) := by
  have hcard : (Finset.univ.filter (ExtendsSubset g)).card =
      (Finset.univ : Finset (↥Fᶜ → Fin n)).card := by
    refine Finset.card_bij (fun i _ r ↦ i r.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ funext fun r ↦ ?_)
      (fun u _ ↦ ⟨fun r ↦ if hr : r ∈ F then g ⟨r, hr⟩ else u ⟨r, Finset.mem_compl.mpr hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendsSubset_iff.mpr fun ⟨r, hr⟩ ↦ by simp [hr]⟩,
        funext fun ⟨r, hr⟩ ↦ by simp [Finset.mem_compl.mp hr]⟩)
    by_cases hr : r ∈ F
    · exact (extendsSubset_iff.mp (Finset.mem_filter.mp hi₁).2 ⟨r, hr⟩).trans
        (extendsSubset_iff.mp (Finset.mem_filter.mp hi₂).2 ⟨r, hr⟩).symm
    · exact congrFun hEq ⟨r, Finset.mem_compl.mpr hr⟩
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, Fintype.card_fin]

private lemma sum_tensorAvgOp_mul_tensorAvgOp {s n : ℕ} (hn : 0 < n)
    (a : (Fin s → Fin n) → ℝ) (F G : Finset (Fin s)) :
    (∑ p : Fin s → Fin n,
        tensorAvgOp F a (restrictSubset F p) * tensorAvgOp G a (restrictSubset G p)) =
      (n : ℝ) ^ (s - (F ∩ G).card) *
        ∑ q : ↥(F ∩ G) → Fin n, tensorAvgOp (F ∩ G) a q ^ 2 := by
  let C := F ∩ G; let U := F ∪ G
  have hF_le : F.card ≤ s := by simpa using Finset.card_le_univ F
  have hG_le : G.card ≤ s := by simpa using Finset.card_le_univ G
  have hC_le : C.card ≤ s := by simpa using Finset.card_le_univ C
  have hU_le : U.card ≤ s := by simpa using Finset.card_le_univ U
  let T := (Finset.univ : Finset ((Fin s → Fin n) × (Fin s → Fin n))).filter
    (fun qq ↦ ∀ r ∈ C, qq.1 r = qq.2 r)
  let S : ℝ := ∑ qq ∈ T, a qq.1 * a qq.2
  have hS3 :
      (∑ p : Fin s → Fin n,
          (∑ j₁ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F p)), a j₁) *
          (∑ j₂ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset G p)), a j₂)) =
        (n : ℝ) ^ (s - U.card) * S := by
    let A := (Finset.univ : Finset (Fin s → Fin n)).sigma fun p ↦
      Finset.univ.filter (ExtendsSubset (restrictSubset F p)) ×ˢ
        Finset.univ.filter (ExtendsSubset (restrictSubset G p))
    let B := T.sigma fun qq ↦ Finset.univ.filter (ExtendsSubset
      (fun r : U ↦ if r.1 ∈ F then qq.1 r.1 else qq.2 r.1))
    have hA :
        (∑ p : Fin s → Fin n,
            (∑ j₁ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F p)), a j₁) *
            (∑ j₂ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset G p)), a j₂)) =
          ∑ x ∈ A, a x.2.1 * a x.2.2 := by
      simp only [A, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hB : (n : ℝ) ^ (s - U.card) * S = ∑ y ∈ B, a y.1.1 * a y.1.2 := by
      simp only [B, Finset.sum_sigma, S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun qq _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_extendsSubset U, Nat.cast_pow]
    rw [hA, hB]
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2), x.1⟩) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ hEq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hx
      have h1 := extendsSubset_iff.mp hx.2.1.2; have h2 := extendsSubset_iff.mp hx.2.2.2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦
          (h1 ⟨r, (Finset.mem_inter.mp hr).1⟩).trans (h2 ⟨r, (Finset.mem_inter.mp hr).2⟩).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendsSubset_iff.mpr fun ⟨r, hr⟩ ↦ ?_⟩⟩
      by_cases hrF : r ∈ F
      · simpa [hrF, restrictSubset_apply] using (h1 ⟨r, hrF⟩).symm
      · simpa [hrF, restrictSubset_apply] using
          (h2 ⟨r, (Finset.mem_union.mp hr).resolve_left hrF⟩).symm
    · exact Sigma.ext (by simpa using congrArg Sigma.snd hEq) (heq_of_eq (Prod.ext
        (congrArg (fun z : Σ _ : _, _ ↦ z.1.1) hEq) (congrArg (fun z : Σ _ : _, _ ↦ z.1.2) hEq)))
    · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hy
      have hC := hy.1.2; have hpU := extendsSubset_iff.mp hy.2.2
      refine ⟨⟨y.2, (y.1.1, y.1.2)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          extendsSubset_iff.mpr fun ⟨r, hrF⟩ ↦
            by simpa [hrF] using (hpU ⟨r, Finset.mem_union_left G hrF⟩).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendsSubset_iff.mpr fun ⟨r, hrG⟩ ↦ ?_⟩⟩⟩, rfl⟩
      have hEq := (hpU ⟨r, Finset.mem_union_right F hrG⟩).symm
      by_cases hrF : r ∈ F
      · simpa [hrF, hC r (Finset.mem_inter.mpr ⟨hrF, hrG⟩)] using hEq
      · simpa [hrF] using hEq
  have hRHS_sum : (∑ q : ↥C → Fin n, (∑ j ∈ Finset.univ.filter (ExtendsSubset q), a j) ^ 2) =
      S := by
    let D := (Finset.univ : Finset (↥C → Fin n)).sigma fun q ↦
      Finset.univ.filter (ExtendsSubset q) ×ˢ Finset.univ.filter (ExtendsSubset q)
    have hD : (∑ q : ↥C → Fin n, (∑ j ∈ Finset.univ.filter (ExtendsSubset q), a j) ^ 2) =
        ∑ z ∈ D, a z.2.1 * a z.2.2 := by
      simp only [D, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hD]
    refine Finset.sum_bij (fun z _ ↦ z.2) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
      (fun qq hqq ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦
        (extendsSubset_iff.mp hz.2.1.2 ⟨r, hr⟩).trans (extendsSubset_iff.mp hz.2.2.2 ⟨r, hr⟩).symm⟩
    · rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hz₁ hz₂
      exact Sigma.ext (funext fun r ↦ (extendsSubset_iff.mp hz₁.2.1.2 r).symm.trans (by
        rw [congrArg (fun p : (Fin s → Fin n) × (Fin s → Fin n) ↦ p.1 r.1) hEq]
        exact extendsSubset_iff.mp hz₂.2.1.2 r)) (heq_of_eq hEq)
    · rw [Finset.mem_filter] at hqq
      refine ⟨⟨restrictSubset C qq.1, qq⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          extendsSubset_iff.mpr fun _ ↦ rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          extendsSubset_iff.mpr fun ⟨r, hr⟩ ↦ (hqq.2 r hr).symm⟩⟩⟩, rfl⟩
  have hLHS :
      (∑ p : Fin s → Fin n,
          tensorAvgOp F a (restrictSubset F p) * tensorAvgOp G a (restrictSubset G p)) =
        ((n : ℝ) ^ (s - U.card) / (n : ℝ) ^ (2 * s - F.card - G.card)) * S := by
    have hexp : ∀ p : Fin s → Fin n,
        tensorAvgOp F a (restrictSubset F p) * tensorAvgOp G a (restrictSubset G p) =
          (1 / (n : ℝ) ^ (2 * s - F.card - G.card)) *
            ((∑ j₁ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F p)), a j₁) *
            (∑ j₂ ∈ Finset.univ.filter (ExtendsSubset (restrictSubset G p)), a j₂)) := fun p ↦ by
      simp only [tensorAvgOp_apply, tensorSumOp_apply]
      rw [mul_mul_mul_comm, one_div_mul_one_div, ← pow_add,
        show (s - F.card) + (s - G.card) = 2 * s - F.card - G.card by omega]
    rw [Finset.sum_congr rfl fun p _ ↦ hexp p, ← Finset.mul_sum, hS3]; ring
  have hRHS :
      (n : ℝ) ^ (s - C.card) * ∑ q : ↥C → Fin n, tensorAvgOp C a q ^ 2 =
        ((n : ℝ) ^ (s - C.card) / (n : ℝ) ^ (2 * (s - C.card))) * S := by
    have hexp : ∀ q : ↥C → Fin n, tensorAvgOp C a q ^ 2 =
        (1 / (n : ℝ) ^ (2 * (s - C.card))) *
          (∑ j ∈ Finset.univ.filter (ExtendsSubset q), a j) ^ 2 :=
      fun q ↦ by simp only [tensorAvgOp_apply, tensorSumOp_apply, mul_pow, one_div, inv_pow,
        ← pow_mul, mul_comm (s - C.card) 2]
    rw [Finset.sum_congr rfl fun q _ ↦ hexp q, ← Finset.mul_sum, hRHS_sum]; ring
  rw [hLHS, hRHS]; congr 1
  have hUC : U.card + C.card = F.card + G.card := Finset.card_union_add_card_inter F G
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff (pow_ne_zero _ hn0) (pow_ne_zero _ hn0), ← pow_add, ← pow_add,
    show (s - U.card) + 2 * (s - C.card) = (s - C.card) + (2 * s - F.card - G.card) by omega]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ L ∈ S.powerset, (-1 : ℝ) ^ L.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a _))
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image]
    · have hterm : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (insert a T).card =
          -∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_powerset.mp hT hm)), pow_succ]
        ring
      rw [hterm, add_neg_cancel]; simp [Finset.insert_ne_empty]
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 : a ∉ T₁ := fun hm ↦ ha (Finset.mem_powerset.mp hT₁ hm)
      have h2 : a ∉ T₂ := fun hm ↦ ha (Finset.mem_powerset.mp hT₂ hm)
      rw [← Finset.erase_insert h1, hEq, Finset.erase_insert h2]

private lemma sum_disjoint_pairs_neg_one_pow {s : ℕ} (H : Finset (Fin s)) :
    (∑ FG ∈ (Finset.univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
        (fun FG ↦ FG.1 ∩ FG.2 = H), (-1 : ℝ) ^ (FG.1.card + FG.2.card)) =
      (-1 : ℝ) ^ (s - H.card) := by
  let R := Finset.univ \ H
  have hbij :
      (∑ FG ∈ (Finset.univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
          (fun FG ↦ FG.1 ∩ FG.2 = H), (-1 : ℝ) ^ (FG.1.card + FG.2.card)) =
        ∑ KL ∈ R.powerset.sigma (fun K ↦ (R \ K).powerset),
          (-1 : ℝ) ^ KL.1.card * (-1 : ℝ) ^ KL.2.card := by
    refine Finset.sum_bij (fun FG _ ↦ ⟨FG.1 \ H, FG.2 \ H⟩)
      (fun FG hFG ↦ ?_) (fun FG₁ hFG₁ FG₂ hFG₂ hEq ↦ ?_) (fun KL hKL ↦ ?_) (fun FG hFG ↦ ?_)
    · rw [Finset.mem_filter] at hFG
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        fun x hx ↦ ?_⟩
      obtain ⟨hxG, hxH⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxH⟩, fun hx1 ↦
        hxH (hFG.2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx1).1, hxG⟩)⟩
    · rw [Finset.mem_filter] at hFG₁ hFG₂
      have h1 : FG₁.1 \ H = FG₂.1 \ H := congrArg Sigma.fst hEq
      have h2 : FG₁.2 \ H = FG₂.2 \ H := by
        simpa using congrArg (fun z : Σ K : Finset (Fin s), Finset (Fin s) ↦ z.2) hEq
      have hsub1₁ : H ⊆ FG₁.1 := hFG₁.2 ▸ Finset.inter_subset_left
      have hsub1₂ : H ⊆ FG₂.1 := hFG₂.2 ▸ Finset.inter_subset_left
      have hsub2₁ : H ⊆ FG₁.2 := hFG₁.2 ▸ Finset.inter_subset_right
      have hsub2₂ : H ⊆ FG₂.2 := hFG₂.2 ▸ Finset.inter_subset_right
      exact Prod.ext
        (by rw [← Finset.union_sdiff_of_subset hsub1₁, h1, Finset.union_sdiff_of_subset hsub1₂])
        (by rw [← Finset.union_sdiff_of_subset hsub2₁, h2, Finset.union_sdiff_of_subset hsub2₂])
    · rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hKL
      have hHK : Disjoint H KL.1 := Finset.disjoint_left.mpr fun x hxH hxK ↦
        (Finset.mem_sdiff.mp (hKL.1 hxK)).2 hxH
      have hHL : Disjoint H KL.2 := Finset.disjoint_left.mpr fun x hxH hxL ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hKL.2 hxL)).1).2 hxH
      have hKL_eq : KL.1 ∩ KL.2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_left.mpr fun x hxK hxL ↦ (Finset.mem_sdiff.mp (hKL.2 hxL)).2 hxK)
      refine ⟨(H ∪ KL.1, H ∪ KL.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← Finset.union_inter_distrib_left, hKL_eq, Finset.union_empty]⟩,
        Sigma.ext (Finset.union_sdiff_cancel_left hHK)
          (heq_of_eq (Finset.union_sdiff_cancel_left hHL))⟩
    · rw [Finset.mem_filter] at hFG
      have hc1 : FG.1.card = H.card + (FG.1 \ H).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (hFG.2 ▸ Finset.inter_subset_left)]
      have hc2 : FG.2.card = H.card + (FG.2 \ H).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (hFG.2 ▸ Finset.inter_subset_right)]
      rw [hc1, hc2, show H.card + (FG.1 \ H).card + (H.card + (FG.2 \ H).card) =
        2 * H.card + ((FG.1 \ H).card + (FG.2 \ H).card) by omega, pow_add, pow_add, pow_mul]
      norm_num
  rw [hbij, Finset.sum_sigma]
  have hinner :
      (∑ K ∈ R.powerset, ∑ L ∈ (R \ K).powerset, (-1 : ℝ) ^ K.card * (-1 : ℝ) ^ L.card) =
        ∑ K ∈ R.powerset, (-1 : ℝ) ^ K.card * (if R \ K = ∅ then 1 else 0) :=
    Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.mul_sum, sum_powerset_neg_one_pow]
  rw [hinner, Finset.sum_eq_single R]
  · simp [R, Finset.card_sdiff_of_subset (Finset.subset_univ H)]
  · intro K hK hne
    have hne' : R \ K ≠ ∅ := fun h0 ↦ hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hK)
      (Finset.sdiff_eq_empty_iff_subset.mp h0))
    simp [hne']
  · intro hm; exact absurd (Finset.mem_powerset.mpr Subset.rfl) hm

private lemma sum_tensorAvgOp_tensorAvgPrefix_sq {s d n : ℕ} (hs : s ≤ d)
    {x : (Fin d → Fin n) → ℝ} (hx : IsSymmetricTensor x) (H : Finset (Fin s)) :
    (∑ q : ↥H → Fin n, tensorAvgOp H (tensorAvgPrefix hs x) q ^ 2) =
      ∑ p : Fin H.card → Fin n,
        tensorAvgPrefix (by
          have : H.card ≤ s := by simpa using Finset.card_le_univ H
          omega : H.card ≤ d) x p ^ 2 := by
  have hHs : H.card ≤ s := by simpa using Finset.card_le_univ H
  have hh : H.card ≤ d := hHs.trans hs
  have havg_eq (q : ↥H → Fin n) :
      tensorAvgOp H (tensorAvgPrefix hs x) q = (1 / (n : ℝ) ^ (d - H.card)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          ∀ r : ↥H, i (Fin.castLE hs r.1) = q r), x i := by
    rw [tensorAvgOp_apply, tensorSumOp_apply]
    simp_rw [tensorAvgPrefix_apply, tensorSumPrefix_apply]
    rw [← Finset.mul_sum]
    have hbiU :
        (∑ j ∈ Finset.univ.filter (ExtendsSubset q),
            ∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), x i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
            ∀ r : ↥H, i (Fin.castLE hs r.1) = q r), x i := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          extendsSubset_iff, extendsPrefix_iff]
        exact ⟨fun ⟨j, hjq, hij⟩ r ↦ by rw [hij r.1, hjq r],
          fun hi ↦ ⟨fun k ↦ i (Fin.castLE hs k), hi, fun _ ↦ rfl⟩⟩
      · intro j₁ _ j₂ _ hne; exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          hne (funext fun k ↦ (extendsPrefix_iff.mp (Finset.mem_filter.mp hi1).2 k).symm.trans
            (extendsPrefix_iff.mp (Finset.mem_filter.mp hi2).2 k))
    rw [hbiU, ← mul_assoc, one_div_mul_one_div, ← pow_add,
      show (s - H.card) + (d - s) = d - H.card by omega]
  let e : Fin H.card ≃ ↥H := (H.orderIsoOfFin rfl).toEquiv
  let g : Fin H.card → Fin d := Fin.castLE hh
  let f : Fin H.card → Fin d := fun k ↦ Fin.castLE hs (e k).1
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair g f
    (fun _ _ hab ↦ Fin.ext (by simpa [g] using congrArg Fin.val hab))
    (fun _ _ hab ↦ e.injective (Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))))
  refine Finset.sum_bij (fun q _ ↦ q ∘ e) (fun _ _ ↦ Finset.mem_univ _)
    (fun q₁ _ q₂ _ hEq ↦ funext fun r ↦ by simpa using congrFun hEq (e.symm r))
    (fun p _ ↦ ⟨p ∘ e.symm, Finset.mem_univ _, funext fun k ↦ by simp⟩) (fun q _ ↦ ?_)
  rw [havg_eq q, tensorAvgPrefix_apply, tensorSumPrefix_apply, mul_pow, mul_pow]; congr 1; congr 1
  refine Finset.sum_bij (fun i _ ↦ i ∘ τ) (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ hEq ↦ funext fun k ↦ by simpa using congrFun hEq (τ.symm k))
    (fun i' hi' ↦ ?_) (fun i _ ↦ (hx i τ).symm)
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, extendsPrefix_iff.mpr fun k ↦ ?_⟩
    change i (τ (g k)) = q (e k); rw [hτ k]; exact hi.2 (e k)
  · refine ⟨i' ∘ τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩,
      funext fun k ↦ by simp⟩
    have hhi' := extendsPrefix_iff.mp (Finset.mem_filter.mp hi').2 (e.symm r)
    have hτe : τ.symm (Fin.castLE hs r.1) = g (e.symm r) :=
      τ.injective (by simpa [f] using (hτ (e.symm r)).symm)
    change i' (τ.symm (Fin.castLE hs r.1)) = q r; rw [hτe]; simpa using hhi'

private lemma sum_tensorHoeffdingOp_tensorAvgPrefix_sq {s d n : ℕ} (hn : 0 < n) (hs : s ≤ d)
    {x : (Fin d → Fin n) → ℝ} (hx : IsSymmetricTensor x) :
    (∑ p : Fin s → Fin n, tensorHoeffdingOp (tensorAvgPrefix hs x) p ^ 2) =
      (n : ℝ) ^ s * (-1 : ℝ) ^ s *
        ∑ h : Fin (s + 1), (Nat.choose s h.1 : ℝ) * ((-1 : ℝ) ^ h.1 / (n : ℝ) ^ h.1) *
          ∑ p : Fin h.1 → Fin n, tensorAvgPrefix (by omega : h.1 ≤ d) x p ^ 2 := by
  have h1 :
      (∑ p : Fin s → Fin n, tensorHoeffdingOp (tensorAvgPrefix hs x) p ^ 2) =
        ∑ FG : Finset (Fin s) × Finset (Fin s), (-1 : ℝ) ^ (FG.1.card + FG.2.card) *
          ((n : ℝ) ^ (s - (FG.1 ∩ FG.2).card) *
            ∑ q : ↥(FG.1 ∩ FG.2) → Fin n,
              tensorAvgOp (FG.1 ∩ FG.2) (tensorAvgPrefix hs x) q ^ 2) := by
    have hexp : ∀ p : Fin s → Fin n, tensorHoeffdingOp (tensorAvgPrefix hs x) p ^ 2 =
        ∑ F : Finset (Fin s), ∑ G : Finset (Fin s), (-1 : ℝ) ^ (F.card + G.card) *
          (tensorAvgOp F (tensorAvgPrefix hs x) (restrictSubset F p) *
            tensorAvgOp G (tensorAvgPrefix hs x) (restrictSubset G p)) := fun p ↦ by
      rw [tensorHoeffdingOp_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ ↦ ?_
        have hF : F.card ≤ s := by simpa using Finset.card_le_univ F
        have hG : G.card ≤ s := by simpa using Finset.card_le_univ G
        have hsign : (-1 : ℝ) ^ (s - F.card) * (-1 : ℝ) ^ (s - G.card) =
            (-1 : ℝ) ^ (F.card + G.card) := by
          rw [← pow_add, show (s - F.card) + (s - G.card) = 2 * s - (F.card + G.card) by omega]
          exact neg_one_pow_sub_two_mul (by omega)
        set a := tensorAvgOp F (tensorAvgPrefix hs x) (restrictSubset F p)
        set b := tensorAvgOp G (tensorAvgPrefix hs x) (restrictSubset G p)
        rw [show ((-1 : ℝ) ^ (s - F.card) * a) * ((-1 : ℝ) ^ (s - G.card) * b) =
          ((-1 : ℝ) ^ (s - F.card) * (-1 : ℝ) ^ (s - G.card)) * (a * b) by ring, hsign]
    rw [Finset.sum_congr rfl fun p _ ↦ hexp p, Finset.sum_comm]
    have hswap :
        (∑ F : Finset (Fin s), ∑ p : Fin s → Fin n, ∑ G : Finset (Fin s),
            (-1 : ℝ) ^ (F.card + G.card) *
              (tensorAvgOp F (tensorAvgPrefix hs x) (restrictSubset F p) *
                tensorAvgOp G (tensorAvgPrefix hs x) (restrictSubset G p))) =
          ∑ F : Finset (Fin s), ∑ G : Finset (Fin s), (-1 : ℝ) ^ (F.card + G.card) *
            ∑ p : Fin s → Fin n, tensorAvgOp F (tensorAvgPrefix hs x) (restrictSubset F p) *
              tensorAvgOp G (tensorAvgPrefix hs x) (restrictSubset G p) :=
      Finset.sum_congr rfl fun F _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun G _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun FG _ ↦ by rw [sum_tensorAvgOp_mul_tensorAvgOp hn]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to
    (g := fun FG : Finset (Fin s) × Finset (Fin s) ↦ FG.1 ∩ FG.2)
    (t := (Finset.univ : Finset (Finset (Fin s)))) (fun _ _ ↦ Finset.mem_univ _)]
  have hh : ∀ H : Finset (Fin s), H.card ≤ d := fun H ↦
    (by simpa using Finset.card_le_univ H : H.card ≤ s).trans hs
  have hgrp :
      (∑ H : Finset (Fin s), ∑ FG ∈ Finset.univ.filter (fun FG : Finset (Fin s) × Finset (Fin s) ↦
          FG.1 ∩ FG.2 = H), (-1 : ℝ) ^ (FG.1.card + FG.2.card) *
            ((n : ℝ) ^ (s - (FG.1 ∩ FG.2).card) * ∑ q : ↥(FG.1 ∩ FG.2) → Fin n,
              tensorAvgOp (FG.1 ∩ FG.2) (tensorAvgPrefix hs x) q ^ 2)) =
        (n : ℝ) ^ s * (-1 : ℝ) ^ s *
          ∑ H : Finset (Fin s), ((-1 : ℝ) ^ H.card / (n : ℝ) ^ H.card) *
            ∑ p : Fin H.card → Fin n, tensorAvgPrefix (hh H) x p ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hconst :
        (∑ FG ∈ Finset.univ.filter (fun FG : Finset (Fin s) × Finset (Fin s) ↦
            FG.1 ∩ FG.2 = H), (-1 : ℝ) ^ (FG.1.card + FG.2.card) *
              ((n : ℝ) ^ (s - (FG.1 ∩ FG.2).card) * ∑ q : ↥(FG.1 ∩ FG.2) → Fin n,
                tensorAvgOp (FG.1 ∩ FG.2) (tensorAvgPrefix hs x) q ^ 2)) =
          (∑ FG ∈ Finset.univ.filter (fun FG : Finset (Fin s) × Finset (Fin s) ↦
              FG.1 ∩ FG.2 = H), (-1 : ℝ) ^ (FG.1.card + FG.2.card)) *
            ((n : ℝ) ^ (s - H.card) *
              ∑ q : ↥H → Fin n, tensorAvgOp H (tensorAvgPrefix hs x) q ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun FG hFG ↦ by rw [(Finset.mem_filter.mp hFG).2]
    rw [hconst, sum_disjoint_pairs_neg_one_pow H, sum_tensorAvgOp_tensorAvgPrefix_sq hs hx H]
    have hH_le : H.card ≤ s := by simpa using Finset.card_le_univ H
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (n : ℝ) ^ (s - H.card) = (n : ℝ) ^ s / (n : ℝ) ^ H.card := by
      rw [eq_div_iff (pow_ne_zero _ hn0), ← pow_add, show s - H.card + H.card = s by omega]
    rw [neg_one_pow_sub_eq_mul hH_le, hpow]; ring
  have hrng :
      (∑ H : Finset (Fin s), ((-1 : ℝ) ^ H.card / (n : ℝ) ^ H.card) *
          ∑ p : Fin H.card → Fin n, tensorAvgPrefix (hh H) x p ^ 2) =
        ∑ h ∈ Finset.range (s + 1), if hhd : h ≤ d then (Nat.choose s h : ℝ) *
          ((-1 : ℝ) ^ h / (n : ℝ) ^ h) *
            ∑ p : Fin h → Fin n, tensorAvgPrefix hhd x p ^ 2 else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : Finset (Fin s) ↦ H.card)
      (t := Finset.range (s + 1))
      (fun H _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ H)))]
    refine Finset.sum_congr rfl fun h hhr ↦ ?_
    have hhd : h ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hhr)).trans hs
    have hfilt : (Finset.univ : Finset (Finset (Fin s))).filter (fun H ↦ H.card = h) =
        (Finset.univ : Finset (Fin s)).powersetCard h := by ext H; simp [Finset.mem_powersetCard]
    have hcon : ∀ H ∈ (Finset.univ : Finset (Fin s)).powersetCard h,
        ((-1 : ℝ) ^ H.card / (n : ℝ) ^ H.card) *
          ∑ p : Fin H.card → Fin n, tensorAvgPrefix (hh H) x p ^ 2 =
        ((-1 : ℝ) ^ h / (n : ℝ) ^ h) * ∑ p : Fin h → Fin n, tensorAvgPrefix hhd x p ^ 2 :=
      fun H hH ↦ by have hc : H.card = h := (Finset.mem_powersetCard.mp hH).2; subst hc; rfl
    rw [hfilt, Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp only [hhd, ↓reduceDIte]; ring
  have hfin :
      (∑ h : Fin (s + 1), (Nat.choose s h.1 : ℝ) * ((-1 : ℝ) ^ h.1 / (n : ℝ) ^ h.1) *
          ∑ p : Fin h.1 → Fin n, tensorAvgPrefix (by omega : h.1 ≤ d) x p ^ 2) =
        ∑ h : Fin (s + 1), if hhd : h.1 ≤ d then (Nat.choose s h.1 : ℝ) *
          ((-1 : ℝ) ^ h.1 / (n : ℝ) ^ h.1) * ∑ p : Fin h.1 → Fin n, tensorAvgPrefix hhd x p ^ 2
        else 0 := Finset.sum_congr rfl fun h _ ↦ by
    simp only [(Nat.lt_succ_iff.mp h.2).trans hs, ↓reduceDIte]
  rw [hgrp]; congr 1
  rw [hrng, hfin, Fin.sum_univ_eq_sum_range (fun h ↦ if hhd : h ≤ d then
    (Nat.choose s h : ℝ) * ((-1 : ℝ) ^ h / (n : ℝ) ^ h) *
      ∑ p : Fin h → Fin n, tensorAvgPrefix hhd x p ^ 2 else 0)]

end DeterministicHoeffdingSum

/-! ## Approximation of `\Sigma_s`, Lower Bound, and Section 11 Helpers -/

section SigmaApprox

private lemma card_extInj_le {h d n : ℕ} (hh : h ≤ d) (p : Fin h → Fin n) :
    ((injTupleSet n d).filter (ExtendsPrefix hh p)).card ≤ n ^ (d - h) := by
  let tail : (Fin d → Fin n) → (Fin (d - h) → Fin n) := fun q k ↦ q ⟨h + k.1, by omega⟩
  have hinj : Set.InjOn tail ↑((injTupleSet n d).filter (ExtendsPrefix hh p)) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hp₁ := extendsPrefix_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
    have hp₂ := extendsPrefix_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
    funext r; by_cases hr : r.1 < h
    · exact (hp₁ ⟨r.1, hr⟩).trans (hp₂ ⟨r.1, hr⟩).symm
    · have hkt := congrFun hEq ⟨r.1 - h, by omega⟩; dsimp only [tail] at hkt
      rwa [show (⟨h + (r.1 - h), by omega⟩ : Fin d) = r from Fin.ext (by dsimp; omega)] at hkt
  calc ((injTupleSet n d).filter (ExtendsPrefix hh p)).card
      ≤ (Finset.univ : Finset (Fin (d - h) → Fin n)).card :=
        Finset.card_le_card_of_injOn tail (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = n ^ (d - h) := by simp

private lemma card_pair_extInj_inter_card_eq {h d n : ℕ} (hh : h ≤ d) (h2d : 2 * d ≤ n)
    {p : Fin h → Fin n} (hp : Function.Injective p) :
    (((injTupleSet n d).filter (ExtendsPrefix hh p) ×ˢ
        (injTupleSet n d).filter (ExtendsPrefix hh p)).filter
      (fun qq ↦ (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card = h)).card =
      (n - h).descFactorial (2 * (d - h)) := by
  let ExtInj := (injTupleSet n d).filter (ExtendsPrefix hh p)
  let m := 2 * (d - h)
  let B := Finset.univ.filter (fun q : Fin (h + m) → Fin n ↦
    Function.Injective q ∧ ExtendsPrefix (Nat.le_add_right h m) p q)
  let join : (Fin d → Fin n) × (Fin d → Fin n) → (Fin (h + m) → Fin n) := fun qq k ↦
    if hk : k.1 < d then qq.1 ⟨k.1, hk⟩ else qq.2 ⟨h + (k.1 - d), by omega⟩
  let split : (Fin (h + m) → Fin n) → (Fin d → Fin n) × (Fin d → Fin n) := fun q ↦
    (fun r ↦ q ⟨r.1, by omega⟩,
     fun r ↦ if hr : r.1 < h then p ⟨r.1, hr⟩ else q ⟨d + (r.1 - h), by omega⟩)
  have himg_p_sub (q : Fin d → Fin n) (hq : ExtendsPrefix hh p q) :
      Finset.univ.image p ⊆ Finset.univ.image q := fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨Fin.castLE hh r, Finset.mem_univ _, extendsPrefix_iff.mp hq r⟩
  have himg_p_card : (Finset.univ.image p).card = h := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hbij : ((ExtInj ×ˢ ExtInj).filter (fun qq ↦
      (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card = h)).card = B.card := by
    refine Finset.card_bij (fun qq _ ↦ join qq) (fun qq hqq ↦ ?_)
      (fun qq₁ hqq₁ qq₂ hqq₂ hEq ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_product] at hqq
      obtain ⟨⟨hq1, hq2⟩, hcard⟩ := hqq
      rw [Finset.mem_filter, mem_injTupleSet, extendsPrefix_iff] at hq1 hq2
      have hinter_eq : Finset.univ.image qq.1 ∩ Finset.univ.image qq.2 = Finset.univ.image p :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_inter
          (himg_p_sub qq.1 (extendsPrefix_iff.mpr hq1.2))
          (himg_p_sub qq.2 (extendsPrefix_iff.mpr hq2.2))) (by rw [himg_p_card, hcard])).symm
      have hcross : ∀ (r₁ : Fin d) (r₂ : Fin d), h ≤ r₂.1 → qq.1 r₁ ≠ qq.2 r₂ := by
        intro r₁ r₂ hr2 hEq'
        have hmem : qq.2 r₂ ∈ Finset.univ.image p := by
          rw [← hinter_eq, Finset.mem_inter]
          exact ⟨hEq' ▸ Finset.mem_image_of_mem qq.1 (Finset.mem_univ _),
            Finset.mem_image_of_mem qq.2 (Finset.mem_univ _)⟩
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
        have hv := congrArg Fin.val (hq2.1 ((hq2.2 s).trans hs))
        simp only [Fin.val_castLE] at hv; omega
      rw [Finset.mem_filter, extendsPrefix_iff]
      refine ⟨Finset.mem_univ _, fun k₁ k₂ hk ↦ ?_, fun r ↦ by
        simp only [join, Fin.val_castLE, show r.1 < d by omega, ↓reduceDIte]; exact hq1.2 r⟩
      by_cases hk1 : k₁.1 < d <;> by_cases hk2 : k₂.1 < d
      · simp only [join, hk1, hk2, ↓reduceDIte] at hk
        exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) (hq1.1 hk))
      · simp only [join, hk1, hk2, ↓reduceDIte] at hk
        exact absurd hk (hcross _ _ (by dsimp; omega))
      · simp only [join, hk1, hk2, ↓reduceDIte] at hk
        exact absurd hk.symm (hcross _ _ (by dsimp; omega))
      · simp only [join, hk1, hk2, ↓reduceDIte] at hk
        have hv := congrArg Fin.val (hq2.1 hk); simp only at hv; exact Fin.ext (by omega)
    · rw [Finset.mem_filter, Finset.mem_product] at hqq₁ hqq₂
      have h1_ext := extendsPrefix_iff.mp (Finset.mem_filter.mp hqq₁.1.2).2
      have h2_ext := extendsPrefix_iff.mp (Finset.mem_filter.mp hqq₂.1.2).2
      refine Prod.ext (funext fun r ↦ by simpa [join, r.2] using congrFun hEq ⟨r.1, by omega⟩)
        (funext fun r ↦ ?_)
      by_cases hr : r.1 < h
      · exact (h1_ext ⟨r.1, hr⟩).trans (h2_ext ⟨r.1, hr⟩).symm
      · have heq := congrFun hEq ⟨d + (r.1 - h), by omega⟩
        simp only [join, show ¬ d + (r.1 - h) < d by omega, ↓reduceDIte] at heq
        have hidx : (⟨h + (d + (r.1 - h) - d), by omega⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
        rwa [hidx] at heq
    · rw [Finset.mem_filter] at hq
      have hq_inj := hq.2.1; have hq_ext := extendsPrefix_iff.mp hq.2.2
      refine ⟨split q, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.mem_filter, mem_injTupleSet, extendsPrefix_iff]
        exact ⟨fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (hq_inj hab)),
          fun r ↦ hq_ext r⟩
      · rw [Finset.mem_filter, mem_injTupleSet, extendsPrefix_iff]
        refine ⟨fun a b hab ↦ ?_, fun r ↦ by simp [split, r.2]⟩
        dsimp only [split] at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by simpa using congrArg Fin.val (hp hab))
        · have hv := congrArg Fin.val (hq_inj ((hq_ext ⟨a.1, ha⟩).trans hab))
          simp only [Fin.val_castLE] at hv; omega
        · have hv := congrArg Fin.val (hq_inj (hab.trans (hq_ext ⟨b.1, hb⟩).symm))
          simp only [Fin.val_castLE] at hv; omega
        · have hv := congrArg Fin.val (hq_inj hab); simp only at hv; exact Fin.ext (by omega)
      · have hinter : Finset.univ.image (split q).1 ∩ Finset.univ.image (split q).2 =
            Finset.univ.image p := by
          apply Finset.Subset.antisymm
          · intro x hx
            obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
            obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
            dsimp only [split] at hr₂; split_ifs at hr₂ with hr2
            · exact Finset.mem_image.mpr ⟨⟨r₂.1, hr2⟩, Finset.mem_univ _, hr₂⟩
            · have hv := congrArg Fin.val (hq_inj hr₂); simp only at hv; omega
          · exact Finset.subset_inter
              (himg_p_sub (split q).1 (extendsPrefix_iff.mpr fun r ↦ hq_ext r))
              (himg_p_sub (split q).2 (extendsPrefix_iff.mpr fun r ↦ by simp [split, r.2]))
        rw [hinter, himg_p_card]
      · funext k; by_cases hk : k.1 < d
        · simp [join, split, hk]
        · simp only [join, split, hk, show ¬ h + (k.1 - d) < h by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
  rw [hbij]; exact card_filter_inj_extendsPrefix h m n (by omega) hp

private lemma memLp_two_tensorAvgPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n h : ℕ} (hh : h ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (p : Fin h → Fin n) :
    MemLp (fun ω ↦ tensorAvgPrefix hh (fun i ↦ X i ω) p) 2 P := by
  have hfn : (fun ω ↦ tensorAvgPrefix hh (fun i ↦ X i ω) p) =
      (1 / (n : ℝ) ^ (d - h)) • ∑ i ∈ Finset.univ.filter (ExtendsPrefix hh p), X i := by
    ext ω; simp [tensorAvgPrefix_apply, tensorSumPrefix_apply]
  rw [hfn]; exact (memLp_finsetSum' _ fun i _ ↦ hA1.memLp_two i).const_smul _

private lemma integrable_sq_tensorAvgPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n h : ℕ} (hh : h ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (p : Fin h → Fin n) :
    Integrable (fun ω ↦ tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2) P :=
  (memLp_two_tensorAvgPrefix hh hA1 p).integrable_sq

private lemma integrable_sq_tensorHoeffdingOp_tensorAvgPrefix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n s : ℕ} (hs : s ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (p : Fin s → Fin n) :
    Integrable (fun ω ↦ tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2) P := by
  have hfn : (fun ω ↦ tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p) =
      ∑ F : Finset (Fin s), ((-1 : ℝ) ^ (s - F.card) * (1 / (n : ℝ) ^ (s - F.card))) •
        ∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F p)),
          fun ω ↦ tensorAvgPrefix hs (fun i ↦ X i ω) j := by
    ext ω; simp [tensorHoeffdingOp_apply, tensorAvgOp_apply, tensorSumOp_apply, mul_assoc]
  have hLp : MemLp (fun ω ↦ tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p) 2 P := by
    rw [hfn]; exact memLp_finsetSum' Finset.univ fun F _ ↦
      (memLp_finsetSum' _ fun j _ ↦ memLp_two_tensorAvgPrefix hs hA1 j).const_smul _
  exact hLp.integrable_sq

private lemma integral_sq_tensorAvgPrefix_eq_overlap_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n h : ℕ} (h2d : 2 * d ≤ n)
    (hh : h ≤ d) {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {p : Fin h → Fin n} (hp : Function.Injective p) :
    let ExtInj := (injTupleSet n d).filter (ExtendsPrefix hh p)
    let c : ℕ → ℝ := fun t ↦ (1 / (n : ℝ) ^ (2 * (d - h))) *
      (((ExtInj ×ˢ ExtInj).filter (fun qq ↦
        (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h = t)).card : ℝ)
    (∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) =
      ∑ t ∈ Finset.range (d - h + 1),
        if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0 := by
  intro ExtInj c
  have hsq (ω : Ω) : tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 =
      (1 / (n : ℝ) ^ (2 * (d - h))) * ∑ qq ∈ ExtInj ×ˢ ExtInj, X qq.1 ω * X qq.2 ω := by
    rw [tensorAvgPrefix_apply, tensorSumPrefix_apply]
    have hvan : (∑ i ∈ Finset.univ.filter (ExtendsPrefix hh p), X i ω) = ∑ i ∈ ExtInj, X i ω := by
      symm; refine Finset.sum_subset (fun i hi ↦ by
        simp only [ExtInj, Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
        fun i hi hni ↦ hA2.2.2 ω i fun hinj ↦
          hni (Finset.mem_filter.mpr ⟨mem_injTupleSet.mpr hinj, (Finset.mem_filter.mp hi).2⟩)
    rw [hvan, mul_pow, one_div, inv_pow, ← pow_mul, mul_comm (d - h) 2, one_div, sq,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hint :
      (∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) =
        (1 / (n : ℝ) ^ (2 * (d - h))) * ∑ qq ∈ ExtInj ×ˢ ExtInj,
          tensorDelta h2d ((Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card)
            ((Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.card_image_le.trans (by simp))) P X := by
    simp_rw [hsq]
    rw [integral_const_mul, integral_finsetSum _ (fun qq _ ↦ hA1.integrable_mul qq.1 qq.2)]
    congr 1; refine Finset.sum_congr rfl fun qq hqq ↦ ?_
    have hq1 := (Finset.mem_product.mp hqq).1; have hq2 := (Finset.mem_product.mp hqq).2
    rw [Finset.mem_filter, mem_injTupleSet] at hq1 hq2
    exact integral_mul_eq_tensorDelta h2d _ hA1 hA2 hq1.1 hq2.1 rfl
  have hmaps : ∀ qq ∈ ExtInj ×ˢ ExtInj,
      (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h ∈ Finset.range (d - h + 1) := by
    intro qq _; have hle : (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))
    exact Finset.mem_range.mpr (by omega)
  have hinter_ge : ∀ qq ∈ ExtInj ×ˢ ExtInj,
      h ≤ (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card := fun qq hqq ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hqq
    have hp_sub : Finset.univ.image p ⊆ Finset.univ.image qq.1 ∩ Finset.univ.image qq.2 := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨Fin.castLE hh r, Finset.mem_univ _, extendsPrefix_iff.mp hqq.1.2 r⟩,
         Finset.mem_image.mpr ⟨Fin.castLE hh r, Finset.mem_univ _, extendsPrefix_iff.mp hqq.2.2 r⟩⟩
    calc h = (Finset.univ.image p).card := by
          rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card := Finset.card_le_card hp_sub
  rw [hint, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htd : t ≤ d - h := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  simp only [htd, ↓reduceDIte]
  have hconst : ∀ qq ∈ (ExtInj ×ˢ ExtInj).filter (fun qq ↦
      (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h = t),
      tensorDelta h2d ((Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card)
        ((Finset.card_le_card Finset.inter_subset_left).trans
          (Finset.card_image_le.trans (by simp))) P X =
        tensorDelta h2d (h + t) (by omega) P X := fun qq hqq ↦ by
    have hge := hinter_ge qq (Finset.mem_filter.mp hqq).1
    have hsub := (Finset.mem_filter.mp hqq).2
    have heq : (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card = h + t := by omega
    congr 1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; simp only [c]; ring

private lemma abs_integral_sq_tensorAvgPrefix_sub_tensorDelta_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n h : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    (hh : h ≤ d) {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {p : Fin h → Fin n} (hp : Function.Injective p) :
    |(∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X| ≤
      4 * (d : ℝ) ^ 2 / (n : ℝ) := by
  let ExtInj := (injTupleSet n d).filter (ExtendsPrefix hh p)
  let c : ℕ → ℝ := fun t ↦ (1 / (n : ℝ) ^ (2 * (d - h))) *
    (((ExtInj ×ˢ ExtInj).filter (fun qq ↦
      (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h = t)).card : ℝ)
  have hint_sum := integral_sq_tensorAvgPrefix_eq_overlap_sum h2d hh hA1 hA2 hp
  change (∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) =
    ∑ t ∈ Finset.range (d - h + 1), if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) _ P X
    else 0 at hint_sum
  have hinter_ge : ∀ qq ∈ ExtInj ×ˢ ExtInj,
      h ≤ (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card := fun qq hqq ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hqq
    have hp_sub : Finset.univ.image p ⊆ Finset.univ.image qq.1 ∩ Finset.univ.image qq.2 := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨Fin.castLE hh r, Finset.mem_univ _, extendsPrefix_iff.mp hqq.1.2 r⟩,
         Finset.mem_image.mpr ⟨Fin.castLE hh r, Finset.mem_univ _, extendsPrefix_iff.mp hqq.2.2 r⟩⟩
    calc h = (Finset.univ.image p).card := by
          rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card := Finset.card_le_card hp_sub
  have hmaps : ∀ qq ∈ ExtInj ×ˢ ExtInj,
      (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h ∈ Finset.range (d - h + 1) := by
    intro qq _; have hle : (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))
    exact Finset.mem_range.mpr (by omega)
  have hsum_c : (∑ t ∈ Finset.range (d - h + 1), c t) ≤ 1 := by
    have hcard_sum :
        (∑ t ∈ Finset.range (d - h + 1), ((ExtInj ×ˢ ExtInj).filter (fun qq ↦
          (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h = t)).card) =
          (ExtInj ×ˢ ExtInj).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext qq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hq, _⟩ ↦ hq, fun hq ↦ ⟨_, hmaps qq hq, hq, rfl⟩⟩
      · intro a _ b _ hab; exact Finset.disjoint_left.mpr fun qq ha hb ↦
          hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have htot : (∑ t ∈ Finset.range (d - h + 1), c t) =
        (1 / (n : ℝ) ^ (2 * (d - h))) * ((ExtInj.card : ℝ) ^ 2) := by
      simp only [c, ← Finset.mul_sum]; congr 1; norm_cast; rw [hcard_sum, Finset.card_product, sq]
    rw [htot, one_div_mul_eq_div, div_le_one (pow_pos (Nat.cast_pos.mpr (by omega)) _),
      mul_comm 2 (d - h), pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_extInj_le hh p) 2
  have hc0_eq : c 0 = ((n - h).factorial : ℝ) /
      (((n - h - 2 * (d - h)).factorial : ℝ) * (n : ℝ) ^ (2 * (d - h))) := by
    have hfilt0 : (ExtInj ×ˢ ExtInj).filter (fun qq ↦
        (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card - h = 0) =
        (ExtInj ×ˢ ExtInj).filter (fun qq ↦
          (Finset.univ.image qq.1 ∩ Finset.univ.image qq.2).card = h) := by
      ext qq; simp only [Finset.mem_filter]
      exact and_congr_right fun hqq ↦ by have hge := hinter_ge qq hqq; omega
    simp only [c]; rw [hfilt0, card_pair_extInj_inter_card_eq hh h2d hp,
      nat_descFactorial_cast_eq_div (by omega : 2 * (d - h) ≤ n - h)]; ring
  obtain ⟨hc0_low, hc0_high⟩ := descFactorial_div_pow_bounds (by omega : 0 < n)
    (by omega : h + 2 * (d - h) ≤ n)
  rw [← hc0_eq] at hc0_low hc0_high
  have h1c0_le : 1 - c 0 ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcast : ((2 * (d - h) : ℕ) : ℝ) = 2 * ((d : ℝ) - (h : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hh]; norm_num
    have hhd : (h : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hh
    have hnum : ((2 * (d - h) : ℕ) : ℝ) * (2 * (h : ℝ) + ((2 * (d - h) : ℕ) : ℝ)) ≤
        4 * (d : ℝ) ^ 2 := by rw [hcast]; nlinarith [Nat.cast_nonneg h (α := ℝ)]
    have hfrac : ((2 * (d - h) : ℕ) : ℝ) * (2 * (h : ℝ) + ((2 * (d - h) : ℕ) : ℝ)) /
        (2 * (n : ℝ)) ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    linarith
  have hsplit_range : Finset.range (d - h + 1) = insert 0 (Finset.Icc 1 (d - h)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hint_sum, hsplit_range, Finset.sum_insert (by simp)]
  simp only [Nat.zero_le, ↓reduceDIte, add_zero]
  rw [show c 0 * tensorDelta h2d h hh P X +
      (∑ t ∈ Finset.Icc 1 (d - h),
        if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0) -
      tensorDelta h2d h hh P X =
      (c 0 - 1) * tensorDelta h2d h hh P X + ∑ t ∈ Finset.Icc 1 (d - h),
        if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0 by ring]
  have hc_nn : ∀ t, 0 ≤ c t := fun t ↦ by simp only [c]; positivity
  have htail_bnd : |∑ t ∈ Finset.Icc 1 (d - h),
      if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0| ≤
      ∑ t ∈ Finset.Icc 1 (d - h), c t :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ by
      simp only [(Finset.mem_Icc.mp ht).2, ↓reduceDIte, abs_mul, abs_of_nonneg (hc_nn t)]
      exact mul_le_of_le_one_right (hc_nn t) (abs_tensorDelta_le_one h2d _ _ hA1))
  have htail_sum : ∑ t ∈ Finset.Icc 1 (d - h), c t ≤ 1 - c 0 := by
    rw [hsplit_range, Finset.sum_insert (by simp)] at hsum_c; linarith
  have hhead_bnd : |(c 0 - 1) * tensorDelta h2d h hh P X| ≤ 1 - c 0 := by
    rw [abs_mul, show |c 0 - 1| = 1 - c 0 by rw [abs_of_nonpos (by linarith)]; ring]
    exact mul_le_of_le_one_right (by linarith) (abs_tensorDelta_le_one h2d h hh hA1)
  calc |(c 0 - 1) * tensorDelta h2d h hh P X + ∑ t ∈ Finset.Icc 1 (d - h),
          if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0|
      ≤ |(c 0 - 1) * tensorDelta h2d h hh P X| + |∑ t ∈ Finset.Icc 1 (d - h),
          if ht : t ≤ d - h then c t * tensorDelta h2d (h + t) (by omega) P X else 0| :=
        abs_add_le _ _
    _ ≤ (1 - c 0) + (1 - c 0) := add_le_add hhead_bnd (htail_bnd.trans htail_sum)
    _ ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) + 2 * (d : ℝ) ^ 2 / (n : ℝ) := add_le_add h1c0_le h1c0_le
    _ = 4 * (d : ℝ) ^ 2 / (n : ℝ) := by ring

private lemma abs_inv_pow_sum_integral_sq_tensorAvgPrefix_sub_tensorDelta_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d n h : ℕ}
    (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (hh : h ≤ d) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    |(1 / (n : ℝ) ^ h) *
        (∑ p : Fin h → Fin n, ∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) -
        tensorDelta h2d h hh P X| ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hdrop :
      (∑ p : Fin h → Fin n, ∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) =
        ∑ p ∈ injTupleSet n h, ∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnp ↦ ?_
    have hp_not : ¬Function.Injective p := fun hinj ↦ hnp (mem_injTupleSet.mpr hinj)
    have hzero : (fun ω ↦ tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2) = fun _ ↦ 0 := by
      ext ω; rw [tensorAvgPrefix_apply, tensorSumPrefix_apply]
      have hsum0 : ∑ i ∈ Finset.univ.filter (ExtendsPrefix hh p), X i ω = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hA2.2.2 ω i fun hinj ↦ hp_not fun a b hab ↦ by
          have hi_ext := extendsPrefix_iff.mp (Finset.mem_filter.mp hi).2
          have hv := congrArg Fin.val (hinj ((hi_ext a).trans (hab.trans (hi_ext b).symm)))
          exact Fin.ext (by simpa using hv)
      rw [hsum0, mul_zero, zero_pow two_ne_zero]
    rw [hzero]; simp
  rw [hdrop, show (1 / (n : ℝ) ^ h) * (∑ p ∈ injTupleSet n h,
      ∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X =
      (1 / (n : ℝ) ^ h) * (∑ p ∈ injTupleSet n h,
        ((∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X)) +
      (((injTupleSet n h).card : ℝ) / (n : ℝ) ^ h - 1) * tensorDelta h2d h hh P X by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcard_le : ((injTupleSet n h).card : ℝ) ≤ (n : ℝ) ^ h := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (injTupleSet n h))
  have hterm1 :
      |(1 / (n : ℝ) ^ h) * (∑ p ∈ injTupleSet n h,
        ((∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X))| ≤
        4 * (d : ℝ) ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (n : ℝ) ^ h) * |∑ p ∈ injTupleSet n h,
            ((∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X)|
        ≤ (1 / (n : ℝ) ^ h) * ∑ p ∈ injTupleSet n h,
            |(∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ) ^ h) * ∑ _p ∈ injTupleSet n h, (4 * (d : ℝ) ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
            abs_integral_sq_tensorAvgPrefix_sub_tensorDelta_le hd h2d hh hA1 hA2
              (mem_injTupleSet.mp hp)) (by positivity)
      _ = (((injTupleSet n h).card : ℝ) / (n : ℝ) ^ h) * (4 * (d : ℝ) ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (4 * (d : ℝ) ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hn_pos h)).mpr hcard_le) (by positivity)
      _ = 4 * (d : ℝ) ^ 2 / (n : ℝ) := one_mul _
  have hcard_eq : ((injTupleSet n h).card : ℝ) = (n.factorial : ℝ) / ((n - h).factorial : ℝ) := by
    rw [card_injTupleSet h n (by omega), nat_descFactorial_cast_eq_div (by omega)]
  have hterm2 : |(((injTupleSet n h).card : ℝ) / (n : ℝ) ^ h - 1) * tensorDelta h2d h hh P X| ≤
      (d : ℝ) ^ 2 / (n : ℝ) := by
    rw [abs_mul, hcard_eq, div_div]
    have hfact := abs_descFactorial_div_pow_sub_one_le (n := n) (k := 0) (ℓ := h)
      (by omega) (by omega)
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at hfact
    calc |((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h) - 1)| *
            |tensorDelta h2d h hh P X|
        ≤ |((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h) - 1)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_tensorDelta_le_one h2d h hh hA1) (abs_nonneg _)
      _ ≤ (h : ℝ) ^ 2 / (n : ℝ) := by simpa using hfact
      _ ≤ (d : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [Nat.cast_nonneg h (α := ℝ)]) (Nat.cast_le.mpr hh)) hn_pos.le
  calc |((1 / (n : ℝ) ^ h) * (∑ p ∈ injTupleSet n h,
          ((∫ ω, tensorAvgPrefix hh (fun i ↦ X i ω) p ^ 2 ∂P) - tensorDelta h2d h hh P X)) +
        (((injTupleSet n h).card : ℝ) / (n : ℝ) ^ h - 1) * tensorDelta h2d h hh P X)|
      ≤ 4 * (d : ℝ) ^ 2 / (n : ℝ) + (d : ℝ) ^ 2 / (n : ℝ) :=
        (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = 5 * ((d : ℝ) ^ 2 / (n : ℝ)) := by ring
    _ ≤ 8 * ((d : ℝ) ^ 2 / (n : ℝ)) := by gcongr; norm_num
    _ = 8 * (d : ℝ) ^ 2 / (n : ℝ) := by ring

/-- Quantitative Hoeffding-square representation of `tensorSigma`: under `1 ≤ d`, `2 * d ≤ n`,
`IsTensorA1 P X`, and `IsTensorA2 P X`, for every `s ≤ d` the sum of expected squared Hoeffding
projections `∑ p, E[H[A_{[s]}[X]](p)^2]` approximates `n ^ s * tensorSigma h s hs P X` within
`n ^ s * (8 * d^2 * 2^d / n)`. -/
theorem abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n s : ℕ} (hd : 1 ≤ d) (h : 2 * d ≤ n)
    (hs : s ≤ d) {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    |(∑ p : Fin s → Fin n,
        ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2 ∂P) -
        (n : ℝ) ^ s * tensorSigma h s hs P X| ≤
      (n : ℝ) ^ s * (8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) := by
  have hswap :
      (∑ p : Fin s → Fin n, ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2 ∂P) =
        ∫ ω, ∑ p : Fin s → Fin n,
          tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2 ∂P :=
    (integral_finsetSum _ fun p _ ↦ integrable_sq_tensorHoeffdingOp_tensorAvgPrefix hs hA1 p).symm
  have hpw :
      (fun ω ↦ ∑ p : Fin s → Fin n,
          tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2) =
        fun ω ↦ (n : ℝ) ^ s * (-1 : ℝ) ^ s *
          ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * ((-1 : ℝ) ^ t.1 / (n : ℝ) ^ t.1) *
            ∑ p : Fin t.1 → Fin n, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 := by
    ext ω; exact sum_tensorHoeffdingOp_tensorAvgPrefix_sq (by omega) hs (hA2.1 ω)
  have hLHS :
      (∑ p : Fin s → Fin n, ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2 ∂P) =
        (n : ℝ) ^ s * (-1 : ℝ) ^ s * ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 *
          ((1 / (n : ℝ) ^ t.1) * ∑ p : Fin t.1 → Fin n,
            ∫ ω, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 ∂P) := by
    rw [hswap, hpw, integral_const_mul, integral_finsetSum _ fun t _ ↦ Integrable.const_mul
      (integrable_finsetSum _ fun p _ ↦ integrable_sq_tensorAvgPrefix _ hA1 p) _]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ integrable_sq_tensorAvgPrefix _ hA1 p]
    ring
  have hRHS :
      (n : ℝ) ^ s * tensorSigma h s hs P X = (n : ℝ) ^ s * (-1 : ℝ) ^ s *
        ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 *
          tensorDelta h t.1 (by omega) P X := by
    rw [tensorSigma_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [neg_one_pow_sub_eq_mul (Nat.lt_succ_iff.mp t.2)]; ring
  rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib,
    show (∑ t : Fin (s + 1), ((Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 * ((1 / (n : ℝ) ^ t.1) *
        ∑ p : Fin t.1 → Fin n, ∫ ω, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 ∂P) -
      (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 * tensorDelta h t.1 (by omega) P X)) =
      ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 *
        ((1 / (n : ℝ) ^ t.1) * (∑ p : Fin t.1 → Fin n,
          ∫ ω, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 ∂P) -
          tensorDelta h t.1 (by omega) P X) from Finset.sum_congr rfl fun _ _ ↦ by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity),
    show |(-1 : ℝ) ^ s| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 * ((1 / (n : ℝ) ^ t.1) *
          (∑ p : Fin t.1 → Fin n,
            ∫ ω, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 ∂P) -
          tensorDelta h t.1 (by omega) P X)|
      ≤ ∑ t : Fin (s + 1), |(Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ t.1 * ((1 / (n : ℝ) ^ t.1) *
          (∑ p : Fin t.1 → Fin n,
            ∫ ω, tensorAvgPrefix (by omega : t.1 ≤ d) (fun i ↦ X i ω) p ^ 2 ∂P) -
          tensorDelta h t.1 (by omega) P X)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (8 * (d : ℝ) ^ 2 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          show |(-1 : ℝ) ^ t.1| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], mul_one]
        exact mul_le_mul_of_nonneg_left
          (abs_inv_pow_sum_integral_sq_tensorAvgPrefix_sub_tensorDelta_le hd h
            (by omega : t.1 ≤ d) hA1 hA2) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ s * (8 * (d : ℝ) ^ 2 / (n : ℝ)) := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun t ↦ (Nat.choose s t : ℝ)),
          show (∑ t ∈ Finset.range (s + 1), (Nat.choose s t : ℝ)) = (2 : ℝ) ^ s from by
            exact_mod_cast Nat.sum_range_choose s]
    _ ≤ (2 : ℝ) ^ d * (8 * (d : ℝ) ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
    _ = 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) := by ring

/-- Lower bound for `tensorSigma`: under `1 ≤ d`, `2 * d ≤ n`, `IsTensorA1 P X`, and
`IsTensorA2 P X`, `-(8 * d^2 * 2^d / n) ≤ tensorSigma h s hs P X` for every `s ≤ d`. -/
theorem neg_le_tensorSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n s : ℕ} (hd : 1 ≤ d) (h : 2 * d ≤ n) (hs : s ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    -(8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) ≤ tensorSigma h s hs P X := by
  have happrox := abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le hd h hs hA1 hA2
  have hnonneg : 0 ≤ ∑ p : Fin s → Fin n,
      ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) p ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsub := (le_abs_self _).trans happrox
  have hmul : (n : ℝ) ^ s * (-(8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ))) ≤
      (n : ℝ) ^ s * tensorSigma h s hs P X := by rw [mul_neg]; linarith
  exact le_of_mul_le_mul_left hmul (pow_pos (by exact_mod_cast (by omega : 0 < n)) s)

/-- Upper bound for `tensorB`: under `1 ≤ d`, `2 * d ≤ n`, `IsTensorA1 P X`, and
`IsTensorA2 P X`, `tensorB P X ≤ |tensorDelta h 0 (Nat.zero_le d) P X| + 4 * d^2 / n`. -/
theorem tensorB_le_abs_tensorDelta_zero_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hd : 1 ≤ d) (h : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    tensorB P X ≤ |tensorDelta h 0 (Nat.zero_le d) P X| + 4 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hB : tensorB P X =
      ∫ ω, tensorAvgPrefix (Nat.zero_le d) (fun i ↦ X i ω) (Fin.elim0 : Fin 0 → Fin n) ^ 2 ∂P := by
    rw [tensorB_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; symm; rw [tensorAvgPrefix_apply, tensorSumPrefix_apply, Nat.sub_zero]
    have hfilt : Finset.univ.filter (ExtendsPrefix (Nat.zero_le d) (Fin.elim0 : Fin 0 → Fin n)) =
        Finset.univ := by ext i; simp [extendsPrefix_iff]
    rw [hfilt]
  have hbnd := abs_integral_sq_tensorAvgPrefix_sub_tensorDelta_le hd h (Nat.zero_le d) hA1 hA2
    (p := (Fin.elim0 : Fin 0 → Fin n)) (fun a _ _ ↦ Fin.elim0 a)
  rw [← hB] at hbnd
  linarith [(le_abs_self _).trans hbnd, le_abs_self (tensorDelta h 0 (Nat.zero_le d) P X)]

/-- Seminorm bound for the Hoeffding projection of a prefix sum tensor: for `0 < n`, `s ≤ d`,
and any real tensor `θ`, `tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hs θ)) ^ 2 ≤
2 ^ (2 * s) * tensorSeminorm s hs θ ^ 2`. -/
theorem tensorSeminorm_hoeffding_sumPrefix_sq_le {d n s : ℕ} (hn : 0 < n) (hs : s ≤ d)
    (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hs θ)) ^ 2 ≤
      (2 : ℝ) ^ (2 * s) * tensorSeminorm s hs θ ^ 2 := by
  rw [tensorSeminorm_self, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    tensorSeminorm_sq, show (∑ j : Fin s → Fin n,
      (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2) =
      ∑ j : Fin s → Fin n, tensorSumPrefix hs θ j ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by rw [tensorSumPrefix_apply]]
  have hcs1 : ∀ i : Fin s → Fin n, tensorHoeffdingOp (tensorSumPrefix hs θ) i ^ 2 ≤
      (2 : ℝ) ^ s * ∑ F : Finset (Fin s),
        tensorAvgOp F (tensorSumPrefix hs θ) (restrictSubset F i) ^ 2 := fun i ↦ by
    rw [tensorHoeffdingOp_apply]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin s))))
      (f := fun F ↦ (-1 : ℝ) ^ (s - F.card) *
        tensorAvgOp F (tensorSumPrefix hs θ) (restrictSubset F i))
    have hcard : ((Finset.univ : Finset (Finset (Fin s))).card : ℝ) = (2 : ℝ) ^ s := by simp
    rw [hcard] at hsq
    exact hsq.trans_eq (by
      congr 1; exact Finset.sum_congr rfl fun F _ ↦ by
        rw [mul_pow, ← pow_mul, mul_comm (s - F.card) 2, pow_mul, neg_one_sq, one_pow, one_mul])
  have hcs2 : ∀ (i : Fin s → Fin n) (F : Finset (Fin s)),
      tensorAvgOp F (tensorSumPrefix hs θ) (restrictSubset F i) ^ 2 ≤
        (1 / (n : ℝ) ^ (s - F.card)) *
          ∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)),
            tensorSumPrefix hs θ j ^ 2 := fun i F ↦ by
    rw [tensorAvgOp_apply, tensorSumOp_apply, mul_pow]
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := Finset.univ.filter (ExtendsSubset (restrictSubset F i))) (f := tensorSumPrefix hs θ)
    rw [card_filter_extendsSubset F (restrictSubset F i), Nat.cast_pow] at hsq
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by field_simp [hn0])
  calc (∑ i : Fin s → Fin n, tensorHoeffdingOp (tensorSumPrefix hs θ) i ^ 2)
      ≤ ∑ i : Fin s → Fin n, (2 : ℝ) ^ s * ∑ F : Finset (Fin s),
          tensorAvgOp F (tensorSumPrefix hs θ) (restrictSubset F i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcs1 i
    _ = (2 : ℝ) ^ s * ∑ F : Finset (Fin s), ∑ i : Fin s → Fin n,
          tensorAvgOp F (tensorSumPrefix hs θ) (restrictSubset F i) ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    _ ≤ (2 : ℝ) ^ s * ∑ F : Finset (Fin s), ∑ i : Fin s → Fin n,
          (1 / (n : ℝ) ^ (s - F.card)) *
            ∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)),
              tensorSumPrefix hs θ j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ ↦
          Finset.sum_le_sum fun i _ ↦ hcs2 i F) (by positivity)
    _ = (2 : ℝ) ^ s * ∑ F : Finset (Fin s), ∑ j : Fin s → Fin n, tensorSumPrefix hs θ j ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun F _ ↦ ?_; rw [← Finset.mul_sum]
        have hswap_ij :
            (∑ i : Fin s → Fin n, ∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)),
                tensorSumPrefix hs θ j ^ 2) =
              ∑ j : Fin s → Fin n, ((n : ℝ) ^ (s - F.card)) * tensorSumPrefix hs θ j ^ 2 := by
          have hexp :
              (∑ i : Fin s → Fin n, ∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)),
                  tensorSumPrefix hs θ j ^ 2) = ∑ i : Fin s → Fin n, ∑ j : Fin s → Fin n,
                if ExtendsSubset (restrictSubset F j) i then tensorSumPrefix hs θ j ^ 2 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_filter]; exact Finset.sum_congr
                (by ext j; simp [extendsSubset_iff, eq_comm]) fun _ _ ↦ rfl
          rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_extendsSubset F (restrictSubset F j), Nat.cast_pow]
        rw [hswap_ij, ← Finset.mul_sum, ← mul_assoc]
        simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    _ = (2 : ℝ) ^ (2 * s) * ∑ j : Fin s → Fin n, tensorSumPrefix hs θ j ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add,
          show s + s = 2 * s by omega]

private lemma two_pow_two_mul_le_twelve_mul_factorial {s : ℕ} (hs : 2 ≤ s) :
    2 ^ (2 * s) ≤ 12 * s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases hk2 : k = 2
    · subst hk2; norm_num
    · have hk3 : 3 ≤ k := by omega
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.factorial_succ]
      calc 2 ^ (2 * k) * 2 ^ 2 ≤ (12 * k.factorial) * 4 := Nat.mul_le_mul_right 4 ih
        _ ≤ (12 * k.factorial) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 12 * ((k + 1) * k.factorial) := by ring

/-- Factorial seminorm bound for the Hoeffding projection of a prefix sum tensor: for `0 < n`,
`2 ≤ s ≤ d`, and any real tensor `θ`,
`tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hs θ)) ^ 2 ≤
12 * s! * tensorSeminorm s hs θ ^ 2`. -/
theorem tensorSeminorm_hoeffding_sumPrefix_sq_le_factorial {d n s : ℕ} (hn : 0 < n)
    (h2s : 2 ≤ s) (hs : s ≤ d) (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hs θ)) ^ 2 ≤
      12 * (s.factorial : ℝ) * tensorSeminorm s hs θ ^ 2 := by
  have h1 := tensorSeminorm_hoeffding_sumPrefix_sq_le hn hs θ
  have h2 : (2 : ℝ) ^ (2 * s) ≤ 12 * (s.factorial : ℝ) := by
    exact_mod_cast two_pow_two_mul_le_twelve_mul_factorial h2s
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

end SigmaApprox

/-! ## Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial witness (`d = 1`, `n = 2`, uniform two-point space `Bool`) satisfying
`IsTensorA1`, `IsTensorA2`, `abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le`, and
`neg_le_tensorSigma`, with `tensorSigma = 2` at `s = 1`. -/
theorem exists_tensorSigmaApprox_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin 1 → Fin 2) → Ω → ℝ),
      Nontrivial Ω ∧ IsTensorA1 P X ∧ IsTensorA2 P X ∧
      tensorSigma (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) P X = 2 ∧
      |(∑ p : Fin 1 → Fin 2,
          ∫ ω, tensorHoeffdingOp (tensorAvgPrefix (le_refl 1) (fun i ↦ X i ω)) p ^ 2 ∂P) -
          (2 : ℝ) ^ 1 * tensorSigma (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) P X| ≤
        (2 : ℝ) ^ 1 * (8 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 1 / (2 : ℝ)) ∧
      -(8 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 1 / (2 : ℝ)) ≤
        tensorSigma (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) P X := by
  classical
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    rw [← two_mul]; simp [ENNReal.mul_inv_cancel]⟩
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 1 → Fin 2) → Bool → ℝ := fun i b ↦ if i 0 = 0 then sign b else -sign b
  have hint (f : Bool → ℝ) : ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    have hi1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    have hi2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp
  have hA1 : IsTensorA1 P X := by
    rw [isTensorA1_iff]; intro i
    refine ⟨Measurable.of_discrete.aemeasurable, ?_, ?_, ?_⟩
    · rw [hint]; by_cases h0 : i 0 = 0 <;> simp [X, sign, h0]
    · rw [hint]; by_cases h0 : i 0 = 0 <;> simp [X, sign, h0] <;> norm_num
    · have hnorm : ∀ b : Bool, ‖X i b‖ₑ ^ (3 : ℝ) = (1 : ENNReal) := fun b ↦ by
        cases b <;> by_cases h0 : i 0 = 0 <;> simp [X, sign, h0]
      simp_rw [hnorm]; simp
  have hA2 : IsTensorA2 P X := by
    rw [isTensorA2_iff]
    refine ⟨fun b i τ ↦ by simp [X, Function.comp_apply, Fin.eq_zero (τ 0)], ?_,
      fun b i hinj ↦ absurd (fun a c _ ↦ Subsingleton.elim a c) hinj⟩
    rw [isExchangeableFinTensor_iff]; intro π
    by_cases h0 : π 0 = 0
    · have h1 : π 1 = 1 := by
        have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
        rw [h0] at hne; omega
      have hπ : π = 1 := Equiv.ext fun x ↦ by fin_cases x <;> simp [h0, h1]
      subst hπ; rfl
    · have h0' : π 0 = 1 := by omega
      have h1 : π 1 = 0 := by
        have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
        rw [h0'] at hne; omega
      have hnot : P.map Bool.not = P := by
        ext s _
        simp only [P, Measure.map_apply (Measurable.of_discrete (f := Bool.not))
          (MeasurableSet.of_discrete), FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, Measure.dirac_apply]
        by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [Set.indicator, ht, hf]
      have hcomp : (fun b (i : Fin 1 → Fin 2) ↦ X (π ∘ i) b) =
          (fun b (i : Fin 1 → Fin 2) ↦ X i b) ∘ Bool.not := by
        funext b i; by_cases hi : i 0 = 0
        · have hπ0 : π 0 = 1 := h0'; cases b <;> simp [X, sign, hi, hπ0]
        · have hi1 : i 0 = 1 := by omega
          have hπ1 : π 1 = 0 := h1; cases b <;> simp [X, sign, hi1, hπ1]
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hnot]
  have h0 : tensorDelta (by omega : 2 * 1 ≤ 2) 0 (Nat.zero_le 1) P X = -1 := by
    rw [tensorDelta_def, hint]
    have hc : canonIdx₀ (by omega : 2 * 1 ≤ 2) 0 = 0 := Fin.ext (canonIdx₀_apply _ 0)
    have ho : canonOverlapIdx (by omega : 2 * 1 ≤ 2) 0 (Nat.zero_le 1) 0 = 1 :=
      Fin.ext (canonOverlapIdx_apply_ge _ 0 _ (Nat.zero_le 0))
    simp [X, sign, hc, ho]; norm_num
  have h1 : tensorDelta (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) P X = 1 := by
    rw [tensorDelta_def, hint]
    have hc : canonIdx₀ (by omega : 2 * 1 ≤ 2) 0 = 0 := Fin.ext (canonIdx₀_apply _ 0)
    have ho : canonOverlapIdx (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) 0 = 0 :=
      Fin.ext (canonOverlapIdx_apply_lt _ 1 _ (Nat.zero_lt_one))
    simp [X, sign, hc, ho]; norm_num
  have hsig : tensorSigma (by omega : 2 * 1 ≤ 2) 1 (le_refl 1) P X = 2 := by
    rw [tensorSigma_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Fin.val_one, Nat.sub_self, Nat.choose_self, pow_zero]
    rw [h0, h1]; norm_num
  refine ⟨Bool, inferInstance, P, hP, X, inferInstance, hA1, hA2, hsig, ?_, ?_⟩
  · simpa using abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le
      (le_refl 1) (by omega) (le_refl 1) hA1 hA2
  · simpa using neg_le_tensorSigma (le_refl 1) (by omega) (le_refl 1) hA1 hA2

end Witness

end Papers.arxiv_2205_00708
