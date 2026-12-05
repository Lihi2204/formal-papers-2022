module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.ResolveEvent
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration and Ideal-Protocol Lemmas for Protocol Compression

This module formalizes the three preparatory results used in the proof of Lemma `lem_compression`
(`compression.tex:106-315`):

* `lem_small_prob` (`compression.tex:106-190`): under `(v | W)` having the rectangle property with
  respect to `μ`, the conditional probability that any odd round `i` has
  `ρ(M_i | X, M_{<i}) / ρ(M_i | Y, M_{<i}) > T * χ²_{μ,A}(v | W)` or any even round `i` has
  `ρ(M_i | Y, M_{<i}) / ρ(M_i | X, M_{<i}) > T * χ²_{μ,B}(v | W)` is at most
  `6 * r * T ^ (-1/5) * ρ(W)⁻¹`.
* `lem_small_prob_2` (`compression.tex:194-231`): the conditional probability that
  `θ_μ(ρ)[X, Y, M] * ρ(X, Y, M, W) / ρ(X, Y, M)` lies outside `[T⁻¹, T * θ_μ(v | W)]` is at most
  `2 * T⁻¹ * ρ(W)⁻¹`.
* `cl_ideal_tau` (`compression.tex:310-315`) and `approx_ideal_tau_ge`: the exact advantage
  identity for the ideal rejection-sampling protocol and its statistical-distance comparison bound.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Common probabilistic helpers -/

section CompressionHelpers

private theorem probEq_pos_of_mem_support {α β : Type*} [Fintype α] {p : PMF α} {a : α}
    (ha : a ∈ p.support) (φ : α → β) : 0 < probEq p φ (φ a) := by
  rw [probEq_eq_evProb, evProb_pos_iff]
  exact ⟨a, rfl, ha⟩

private theorem condProbEq_pos_of_mem_support {α β γ : Type*} [Fintype α] {p : PMF α} {a : α}
    (ha : a ∈ p.support) (φ : α → β) (ψ : α → γ) : 0 < condProbEq p φ ψ (φ a) (ψ a) := by
  rw [condProbEq_eq_div]
  exact div_pos (probEq_pos_of_mem_support ha (fun z => (φ z, ψ z)))
    (probEq_pos_of_mem_support ha ψ)

private theorem evProbCond_mono {Ω : Type*} [Fintype Ω] (p : PMF Ω) {E₁ E₂ : Set Ω}
    (h : E₁ ⊆ E₂) (W : Set Ω) : evProbCond p E₁ W ≤ evProbCond p E₂ W := by
  rw [evProbCond_eq_div, evProbCond_eq_div]
  exact div_le_div_of_nonneg_right (evProb_mono p (Set.inter_subset_inter_left W h))
    (evProb_nonneg p W)

/-- Universal expectation bound for `1 / F_j` (`compression.tex:141-155`): for any finite `PMF p`,
projections `A, B, C`, and sub-stochastic kernel `q b c ≥ 0` with `∑ b, q b c ≤ 1`,
`E_p[q(B, C) / Pr_p[B | A, C]] ≤ 1`. -/
private theorem expect_div_condProbEq_le_one {Ω α β γ : Type*} [Fintype Ω] [Finite α]
    [Fintype β] [Finite γ] (p : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (q : β → γ → ℝ) (hq_nn : ∀ b c, 0 ≤ q b c) (hq_sum : ∀ c, ∑ b : β, q b c ≤ 1) :
    expect p (fun ω => q (B ω) (C ω) /
      condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) ≤ 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [expect_eq_sum]
  have hpart : ∑ ω : Ω, (p ω).toReal *
      (q (B ω) (C ω) / condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) =
      ∑ a : α, ∑ c : γ, ∑ b : β,
        probEq p (fun z => (B z, (A z, C z))) (b, (a, c)) *
          (q b c / condProbEq p B (fun z => (A z, C z)) b (a, c)) := by
    have hinner : ∀ a : α, ∀ c : γ, ∀ b : β,
        probEq p (fun z => (B z, (A z, C z))) (b, (a, c)) *
          (q b c / condProbEq p B (fun z => (A z, C z)) b (a, c)) =
        ∑ ω : Ω, if B ω = b ∧ A ω = a ∧ C ω = c then
          (p ω).toReal * (q (B ω) (C ω) /
            condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) else 0 := by
      intro a c b
      rw [probEq_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Prod.mk.injEq]
      by_cases h : B ω = b ∧ A ω = a ∧ C ω = c
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp [h]
    simp_rw [hinner]
    have hswap1 : ∀ a : α,
        (∑ c : γ, ∑ b : β, ∑ ω : Ω, if B ω = b ∧ A ω = a ∧ C ω = c then
          (p ω).toReal * (q (B ω) (C ω) /
            condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) else 0) =
        ∑ ω : Ω, ∑ c : γ, ∑ b : β, if B ω = b ∧ A ω = a ∧ C ω = c then
          (p ω).toReal * (q (B ω) (C ω) /
            condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) else 0 := fun a => by
      calc
        _ = ∑ c : γ, ∑ ω : Ω, ∑ b : β, if B ω = b ∧ A ω = a ∧ C ω = c then
            (p ω).toReal * (q (B ω) (C ω) /
              condProbEq p B (fun z => (A z, C z)) (B ω) (A ω, C ω)) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (A ω)]
    · rw [Finset.sum_eq_single (C ω)]
      · rw [Finset.sum_eq_single (B ω)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hc]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · simp
  rw [hpart]
  calc
    ∑ a : α, ∑ c : γ, ∑ b : β,
        probEq p (fun z => (B z, (A z, C z))) (b, (a, c)) *
          (q b c / condProbEq p B (fun z => (A z, C z)) b (a, c))
      ≤ ∑ a : α, ∑ c : γ, ∑ b : β, probEq p (fun z => (A z, C z)) (a, c) * q b c := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun b _ => ?_
        by_cases hnum : probEq p (fun z => (B z, (A z, C z))) (b, (a, c)) = 0
        · rw [hnum, zero_mul]
          exact mul_nonneg (probEq_nonneg ..) (hq_nn b c)
        · have hnum_pos : 0 < probEq p (fun z => (B z, (A z, C z))) (b, (a, c)) :=
            lt_of_le_of_ne (probEq_nonneg ..) (Ne.symm hnum)
          have hden_pos : 0 < probEq p (fun z => (A z, C z)) (a, c) := by
            obtain ⟨ω, hω, hs⟩ := (evProb_pos_iff p _).mp (by rwa [← probEq_eq_evProb])
            simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hω
            rcases hω with ⟨-, rfl, rfl⟩
            exact probEq_pos_of_mem_support hs (fun z => (A z, C z))
          rw [condProbEq_eq_div]
          apply le_of_eq
          field_simp [hnum_pos.ne', hden_pos.ne']
    _ = ∑ a : α, ∑ c : γ, probEq p (fun z => (A z, C z)) (a, c) * ∑ b : β, q b c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a : α, ∑ c : γ, probEq p (fun z => (A z, C z)) (a, c) * 1 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hq_sum c) (probEq_nonneg ..)
    _ = 1 := by
        simp_rw [mul_one]
        rw [← Fintype.sum_prod_type (fun q : α × γ => probEq p (fun z => (A z, C z)) q),
          sum_probEq]

/-- Count of positive rounds (`isOddRound i ∨ isEvenRound i`) in `Fin (r + 1)` equals `r`. -/
private theorem card_pos_rounds (r : ℕ) :
    (∑ i : Fin (r + 1), if isOddRound i then (1 : ℝ) else 0) +
      (∑ i : Fin (r + 1), if isEvenRound i then (1 : ℝ) else 0) = (r : ℝ) := by
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ]
  have h0 : isOddRound (0 : Fin (r + 1)) = false ∧ isEvenRound (0 : Fin (r + 1)) = false := by
    simp [isOddRound_eq_decide, isEvenRound_eq_decide]
  rw [h0.1, h0.2]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  have h1 : ∀ j : Fin r,
      ((if isOddRound j.succ then (1 : ℝ) else 0) +
        if isEvenRound j.succ then (1 : ℝ) else 0) = 1 := by
    intro j
    by_cases hodd : isOddRound j.succ
    · have heven : isEvenRound j.succ = false := by
        simp only [isOddRound_eq_decide, decide_eq_true_eq] at hodd
        simp only [isEvenRound_eq_decide, decide_eq_false_iff_not]; omega
      simp [hodd, heven]
    · have heven : isEvenRound j.succ = true := by
        simp only [isOddRound_eq_decide, decide_eq_true_eq, Fin.val_succ] at hodd
        simp only [isEvenRound_eq_decide, decide_eq_true_eq, Fin.val_succ]; omega
      simp [hodd, heven]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Finite union bound for `evProbCond`. -/
private theorem evProbCond_biUnion_le {Ω ι : Type*} [Fintype Ω] (p : PMF Ω) (W : Set Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    evProbCond p (⋃ i ∈ s, E i) W ≤ ∑ i ∈ s, evProbCond p (E i) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evProbCond_eq_div, evProb_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hun : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext ω; simp
    rw [hun]
    exact (evProbCond_union_le p (E a) _ W).trans (add_le_add le_rfl ih)

/-- If `(v | W)` has the rectangle property with respect to `μ`, then every `ω ∈ W ∩ v.law.support`
has positive input mass under `μ`. -/
theorem mu_pos_of_mem_rect_support {Ω X Y : Type*} [Fintype Ω]
    {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {ω : Ω} (hωW : ω ∈ W) (hωs : ω ∈ v.law.support) :
    0 < (μ (v.xOf ω, v.yOf ω)).toReal := by
  rcases hrect with ⟨g₁, g₂, -, -, hfac⟩
  have hGsupp : ∃ z ∈ W, z ∈ v.law.support := (evProb_pos_iff v.law W).mp hW
  have hω_filt : ω ∈ (v.law.filter W hGsupp).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have htr : ((v.law.filter W hGsupp) ω).toReal = 0 := by simp [h0]
    rw [Cslib.Probability.PMF.filter_apply_toReal, ite_eq_left hωW] at htr
    have hpos : 0 < (v.law ω).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hωs) (v.law.apply_ne_top ω)
    have hWpos : 0 < (v.law.toOuterMeasure W).toReal := by rwa [← evProb_eq_toOuterMeasure]
    exact (div_pos hpos hWpos).ne' htr
  have hgen_supp : (v.xOf ω, v.yOf ω, v.mOf ω) ∈
      (v.filterView W hGsupp).toGenProtocol.support := by
    change (v.xOf ω, v.yOf ω, v.mOf ω) ∈
      ((v.law.filter W hGsupp).map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
    rw [PMF.mem_support_map_iff]
    exact ⟨ω, hω_filt, rfl⟩
  have hgen_pos :
      0 < ((v.filterView W hGsupp).toGenProtocol (v.xOf ω, v.yOf ω, v.mOf ω)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hgen_supp) (PMF.apply_ne_top _ _)
  rw [hfac (v.xOf ω) (v.yOf ω) (v.mOf ω)] at hgen_pos
  by_contra hle
  have h0 : (μ (v.xOf ω, v.yOf ω)).toReal = 0 :=
    le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
  simp [h0] at hgen_pos

/-- Generic 4-factor Markov tail bound (`compression.tex:156-166`): if on `W ∩ supp(v.law)` we have
`chiAt = ratio * (inv1⁻¹ * inv2⁻¹ * inv3⁻¹ * inv4⁻¹)` with each `inv_j > 0` and `E_ρ[inv_j] ≤ 1`,
then `Pr_{v|W}[δ⁻⁴ * chiAt < ratio] ≤ 4 * δ / ρ(W)`. -/
private theorem four_factor_tail_le {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (hW : 0 < evProb v.law W)
    {δ : ℝ} (hδ : 0 < δ)
    (ratio chiAt inv₁ inv₂ inv₃ inv₄ : X × Y × Transcript r Msg → ℝ)
    (hratio_nn : ∀ q, 0 ≤ ratio q)
    (hnn₁ : ∀ q, 0 ≤ inv₁ q) (hnn₂ : ∀ q, 0 ≤ inv₂ q)
    (hnn₃ : ∀ q, 0 ≤ inv₃ q) (hnn₄ : ∀ q, 0 ≤ inv₄ q)
    (hE₁ : expect v.toGenProtocol inv₁ ≤ 1) (hE₂ : expect v.toGenProtocol inv₂ ≤ 1)
    (hE₃ : expect v.toGenProtocol inv₃ ≤ 1) (hE₄ : expect v.toGenProtocol inv₄ ≤ 1)
    (hfac : ∀ ω ∈ W, ω ∈ v.law.support →
      let q := (v.xOf ω, v.yOf ω, v.mOf ω)
      0 < inv₁ q ∧ 0 < inv₂ q ∧ 0 < inv₃ q ∧ 0 < inv₄ q ∧
        chiAt q = ratio q * ((inv₁ q)⁻¹ * (inv₂ q)⁻¹ * (inv₃ q)⁻¹ * (inv₄ q)⁻¹)) :
    evProbCond v.law
      {ω | δ ^ (-4 : ℤ) * chiAt (v.xOf ω, v.yOf ω, v.mOf ω) <
        ratio (v.xOf ω, v.yOf ω, v.mOf ω)} W ≤
      4 * δ / evProb v.law W := by
  classical
  let ρ := v.toGenProtocol
  let triple (ω : Ω) : X × Y × Transcript r Msg := (v.xOf ω, v.yOf ω, v.mOf ω)
  let B := {q | δ⁻¹ ≤ inv₁ q} ∪ {q | δ⁻¹ ≤ inv₂ q} ∪ {q | δ⁻¹ ≤ inv₃ q} ∪ {q | δ⁻¹ ≤ inv₄ q}
  have hmarkov : ∀ (g : X × Y × Transcript r Msg → ℝ), (∀ q, 0 ≤ g q) → expect ρ g ≤ 1 →
      evProb ρ {q | δ⁻¹ ≤ g q} ≤ δ := fun g hgnn hgE => by
    calc
      evProb ρ {q | δ⁻¹ ≤ g q} ≤ expect ρ g / δ⁻¹ :=
        evProb_ge_le_expect_div ρ hgnn (inv_pos.mpr hδ)
      _ ≤ 1 / δ⁻¹ := div_le_div_of_nonneg_right hgE (inv_nonneg.mpr hδ.le)
      _ = δ := by field_simp [hδ.ne']
  have hM₁ := hmarkov inv₁ hnn₁ hE₁
  have hM₂ := hmarkov inv₂ hnn₂ hE₂
  have hM₃ := hmarkov inv₃ hnn₃ hE₃
  have hM₄ := hmarkov inv₄ hnn₄ hE₄
  have hsub : {ω | δ ^ (-4 : ℤ) * chiAt (triple ω) < ratio (triple ω)} ∩ (W ∩ v.law.support) ⊆
      (triple ⁻¹' B) ∩ W := by
    rintro ω ⟨hgt, hωW, hωs⟩
    refine ⟨?_, hωW⟩
    by_contra hnot
    simp only [Set.mem_preimage, B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨hp1, hp2, hp3, hp4, hdecomp⟩ := hfac ω hωW hωs
    have hg1 : δ < (inv₁ (triple ω))⁻¹ := (lt_inv_comm₀ hp1 hδ).mp h1
    have hg2 : δ < (inv₂ (triple ω))⁻¹ := (lt_inv_comm₀ hp2 hδ).mp h2
    have hg3 : δ < (inv₃ (triple ω))⁻¹ := (lt_inv_comm₀ hp3 hδ).mp h3
    have hg4 : δ < (inv₄ (triple ω))⁻¹ := (lt_inv_comm₀ hp4 hδ).mp h4
    have hprod_ge : δ ^ 4 ≤ (inv₁ (triple ω))⁻¹ * (inv₂ (triple ω))⁻¹ *
        (inv₃ (triple ω))⁻¹ * (inv₄ (triple ω))⁻¹ := by
      have h12 := mul_le_mul hg1.le hg2.le hδ.le (inv_pos.mpr hp1).le
      have h123 := mul_le_mul h12 hg3.le hδ.le (mul_pos (inv_pos.mpr hp1) (inv_pos.mpr hp2)).le
      have h1234 := mul_le_mul h123 hg4.le hδ.le
        (mul_pos (mul_pos (inv_pos.mpr hp1) (inv_pos.mpr hp2)) (inv_pos.mpr hp3)).le
      linarith [show δ ^ 4 = δ * δ * δ * δ by ring]
    have hchi_ge : ratio (triple ω) * δ ^ 4 ≤ chiAt (triple ω) := by
      rw [hdecomp]; exact mul_le_mul_of_nonneg_left hprod_ge (hratio_nn (triple ω))
    have hcancel : δ ^ (-4 : ℤ) * δ ^ 4 = 1 := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero 4 hδ.ne')]
    have hle : ratio (triple ω) ≤ δ ^ (-4 : ℤ) * chiAt (triple ω) := by
      calc
        ratio (triple ω) = ratio (triple ω) * (δ ^ (-4 : ℤ) * δ ^ 4) := by rw [hcancel, mul_one]
        _ = δ ^ (-4 : ℤ) * (ratio (triple ω) * δ ^ 4) := by ring
        _ ≤ δ ^ (-4 : ℤ) * chiAt (triple ω) :=
            mul_le_mul_of_nonneg_left hchi_ge (zpow_nonneg hδ.le _)
    exact not_lt.mpr hle hgt
  have hev_le : evProbCond v.law {ω | δ ^ (-4 : ℤ) * chiAt (triple ω) < ratio (triple ω)} W ≤
      evProbCond v.law (triple ⁻¹' B) W := by
    rw [evProbCond_eq_div, evProbCond_eq_div]
    refine div_le_div_of_nonneg_right ?_ hW.le
    rw [evProb_eq_sum, evProb_eq_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hs : ω ∈ v.law.support
    · by_cases hm : ω ∈ {ω | δ ^ (-4 : ℤ) * chiAt (triple ω) < ratio (triple ω)} ∩ W
      · have hB := hsub ⟨hm.1, hm.2, hs⟩
        simp only [hm, hB, ↓reduceIte, le_rfl]
      · simp only [hm, ↓reduceIte]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    · simp [(PMF.apply_eq_zero_iff v.law ω).mpr hs]
  have hpre_le : evProbCond v.law (triple ⁻¹' B) W ≤ evProb ρ B / evProb v.law W := by
    rw [evProbCond_eq_div]
    refine div_le_div_of_nonneg_right ?_ hW.le
    calc
      evProb v.law ((triple ⁻¹' B) ∩ W) ≤ evProb v.law (triple ⁻¹' B) :=
        evProb_mono v.law Set.inter_subset_left
      _ = evProb ρ B := by
        rw [evProb_eq_toOuterMeasure, evProb_eq_toOuterMeasure]
        exact congrArg ENNReal.toReal (PMF.toOuterMeasure_map_apply triple v.law B).symm
  calc
    _ ≤ evProbCond v.law (triple ⁻¹' B) W := hev_le
    _ ≤ evProb ρ B / evProb v.law W := hpre_le
    _ ≤ (evProb ρ {q | δ⁻¹ ≤ inv₁ q} + evProb ρ {q | δ⁻¹ ≤ inv₂ q} +
          evProb ρ {q | δ⁻¹ ≤ inv₃ q} + evProb ρ {q | δ⁻¹ ≤ inv₄ q}) / evProb v.law W := by
        refine div_le_div_of_nonneg_right ?_ hW.le
        have u1 := evProb_union_le ρ ({q | δ⁻¹ ≤ inv₁ q} ∪ {q | δ⁻¹ ≤ inv₂ q} ∪
          {q | δ⁻¹ ≤ inv₃ q}) {q | δ⁻¹ ≤ inv₄ q}
        have u2 := evProb_union_le ρ ({q | δ⁻¹ ≤ inv₁ q} ∪ {q | δ⁻¹ ≤ inv₂ q})
          {q | δ⁻¹ ≤ inv₃ q}
        have u3 := evProb_union_le ρ {q | δ⁻¹ ≤ inv₁ q} {q | δ⁻¹ ≤ inv₂ q}
        linarith
    _ ≤ (δ + δ + δ + δ) / evProb v.law W := div_le_div_of_nonneg_right (by linarith) hW.le
    _ = 4 * δ / evProb v.law W := by ring

end CompressionHelpers

/-! ### Lemma `lem_small_prob` (`compression.tex:106-190`) -/

section SmallProb

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
variable {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]

/-- Key 4-factor decomposition of `chiSqCostAAt` for round `i` (`compression.tex:129-135`). -/
private theorem chiSqCostAAt_eq_ratio_mul_four (ρ : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (i : Fin (r + 1)) {x : X} {y : Y} {m : Transcript r Msg}
    (hp : (x, y, m) ∈ ρ.support) (hμ : 0 < (μ (x, y)).toReal) :
    let ratio :=
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
    let invF₁ :=
      condProbEq ρ (fun q => msgLt q.2.2 i) (fun q => q.2.1) (msgLt m i) y /
      condProbEq ρ (fun q => msgLt q.2.2 i) (fun q => (q.1, q.2.1)) (msgLt m i) (x, y)
    let invF₂ :=
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, (q.1, msgLt q.2.2 i)))
        (m i) (y, (x, msgLt m i))
    let invF₃ :=
      condProbEq ρ (fun q => q.2.2) (fun q => (q.2.1, msgLe q.2.2 i)) m (y, msgLe m i) /
      condProbEq ρ (fun q => q.2.2) (fun q => (q.1, (q.2.1, msgLe q.2.2 i))) m (x, (y, msgLe m i))
    let invF₄ :=
      condProbEq μ Prod.fst Prod.snd x y / condProbEq ρ (fun q => q.1) (fun q => q.2.1) x y
    0 < invF₁ ∧ 0 < invF₂ ∧ 0 < invF₃ ∧ 0 < invF₄ ∧
      chiSqCostAAt ρ μ x y m = ratio * (invF₁⁻¹ * invF₂⁻¹ * invF₃⁻¹ * invF₄⁻¹) := by
  intro ratio invF₁ invF₂ invF₃ invF₄
  have hμ_supp : (x, y) ∈ μ.support := by
    rw [PMF.mem_support_iff]; intro h0; simp [h0] at hμ
  have h1 : 0 < invF₁ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => msgLt q.2.2 i) (fun q => q.2.1))
    (condProbEq_pos_of_mem_support hp (fun q => msgLt q.2.2 i) (fun q => (q.1, q.2.1)))
  have h2 : 0 < invF₂ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)))
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.2.1, (q.1, msgLt q.2.2 i))))
  have h3 : 0 < invF₃ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2) (fun q => (q.2.1, msgLe q.2.2 i)))
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2) (fun q => (q.1, (q.2.1, msgLe q.2.2 i))))
  have h4 : 0 < invF₄ := div_pos
    (condProbEq_pos_of_mem_support hμ_supp Prod.fst Prod.snd)
    (condProbEq_pos_of_mem_support hp (fun q => q.1) (fun q => q.2.1))
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h_eq_xym : probEq ρ (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) = (ρ (x, y, m)).toReal := by
    rw [← probEq_id ρ (x, y, m)]; exact probEq_congr ρ fun ⟨a, b, c⟩ => by simp
  have h_eq_m_xymle :
      probEq ρ (fun q => (q.2.2, (q.1, (q.2.1, msgLe q.2.2 i)))) (m, (x, (y, msgLe m i))) =
      (ρ (x, y, m)).toReal := by
    rw [← probEq_id ρ (x, y, m)]
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, id_eq]
    exact ⟨fun ⟨rfl, rfl, rfl, _⟩ => ⟨rfl, rfl, rfl⟩, fun ⟨rfl, rfl, rfl⟩ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have h_eq_m_ymle :
      probEq ρ (fun q => (q.2.2, (q.2.1, msgLe q.2.2 i))) (m, (y, msgLe m i)) =
      probEq ρ (fun q => (q.2.1, q.2.2)) (y, m) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq]
    exact ⟨fun ⟨rfl, rfl, _⟩ => ⟨rfl, rfl⟩, fun ⟨rfl, rfl⟩ => ⟨rfl, rfl, rfl⟩⟩
  have h_eq_mi_yxmlt :
      probEq ρ (fun q => (q.2.2 i, (q.2.1, (q.1, msgLt q.2.2 i)))) (m i, (y, (x, msgLt m i))) =
      probEq ρ (fun q => (q.1, (q.2.1, msgLe q.2.2 i))) (x, (y, msgLe m i)) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨hmi, rfl, rfl, hlt⟩
      refine ⟨rfl, rfl, fun ⟨j, hj⟩ => ?_⟩
      rcases lt_or_eq_of_le hj with hltj | rfl
      · exact hlt ⟨j, hltj⟩
      · exact hmi
    · rintro ⟨rfl, rfl, hle⟩
      exact ⟨hle ⟨i, le_rfl⟩, rfl, rfl, fun ⟨j, hj⟩ => hle ⟨j, le_of_lt hj⟩⟩
  have h_eq_yxmlt :
      probEq ρ (fun q => (q.2.1, (q.1, msgLt q.2.2 i))) (y, (x, msgLt m i)) =
      probEq ρ (fun q => (msgLt q.2.2 i, (q.1, q.2.1))) (msgLt m i, (x, y)) :=
    probEq_congr ρ fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq]; tauto
  have h_eq_mi_ymlt :
      probEq ρ (fun q => (q.2.2 i, (q.2.1, msgLt q.2.2 i))) (m i, (y, msgLt m i)) =
      probEq ρ (fun q => (q.2.1, msgLe q.2.2 i)) (y, msgLe m i) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨hmi, rfl, hlt⟩
      refine ⟨rfl, fun ⟨j, hj⟩ => ?_⟩
      rcases lt_or_eq_of_le hj with hltj | rfl
      · exact hlt ⟨j, hltj⟩
      · exact hmi
    · rintro ⟨rfl, hle⟩
      exact ⟨hle ⟨i, le_rfl⟩, rfl, fun ⟨j, hj⟩ => hle ⟨j, le_of_lt hj⟩⟩
  have h_eq_ymlt :
      probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, msgLt m i) =
      probEq ρ (fun q => (msgLt q.2.2 i, q.2.1)) (msgLt m i, y) :=
    probEq_congr ρ fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq]; tauto
  have hp1 := probEq_pos_of_mem_support hp (fun q => (q.2.1, q.2.2))
  have hp2 := condProbEq_pos_of_mem_support hμ_supp Prod.fst Prod.snd
  have hp3 := probEq_pos_of_mem_support hp (fun q => (q.1, msgLt q.2.2 i))
  have hp4 := probEq_pos_of_mem_support hp (fun q => (q.2.2 i, (q.1, msgLt q.2.2 i)))
  have hp5 := probEq_pos_of_mem_support hp (fun q => (q.2.1, msgLe q.2.2 i))
  have hp6 := probEq_pos_of_mem_support hp (fun q => (msgLt q.2.2 i, q.2.1))
  have hp7 := probEq_pos_of_mem_support hp (fun q => (q.1, q.2.1))
  have hp8 := probEq_pos_of_mem_support hp (fun q => q.2.1)
  have hp9 := probEq_pos_of_mem_support hp (fun q => (msgLt q.2.2 i, (q.1, q.2.1)))
  have hp10 := probEq_pos_of_mem_support hp (fun q => (q.1, (q.2.1, msgLe q.2.2 i)))
  dsimp only [ratio, invF₁, invF₂, invF₃, invF₄]
  simp only [inv_div]
  rw [chiSqCostAAt_eq, condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ)]
  rw [h_eq_xym, h_eq_m_xymle, h_eq_m_ymle, h_eq_mi_yxmlt, h_eq_yxmlt, h_eq_mi_ymlt, h_eq_ymlt]
  field_simp [hp1.ne', hp2.ne', hp3.ne', hp4.ne', hp5.ne', hp6.ne', hp7.ne', hp8.ne', hp9.ne',
    hp10.ne']

/-- Symmetric 4-factor decomposition of `chiSqCostBAt` for round `i`. -/
private theorem chiSqCostBAt_eq_ratio_mul_four (ρ : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (i : Fin (r + 1)) {x : X} {y : Y} {m : Transcript r Msg}
    (hp : (x, y, m) ∈ ρ.support) (hμ : 0 < (μ (x, y)).toReal) :
    let ratio :=
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
    let invG₁ :=
      condProbEq ρ (fun q => msgLt q.2.2 i) (fun q => q.1) (msgLt m i) x /
      condProbEq ρ (fun q => msgLt q.2.2 i) (fun q => (q.2.1, q.1)) (msgLt m i) (y, x)
    let invG₂ :=
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, (q.2.1, msgLt q.2.2 i)))
        (m i) (x, (y, msgLt m i))
    let invG₃ :=
      condProbEq ρ (fun q => q.2.2) (fun q => (q.1, msgLe q.2.2 i)) m (x, msgLe m i) /
      condProbEq ρ (fun q => q.2.2) (fun q => (q.2.1, (q.1, msgLe q.2.2 i))) m (y, (x, msgLe m i))
    let invG₄ :=
      condProbEq μ Prod.snd Prod.fst y x / condProbEq ρ (fun q => q.2.1) (fun q => q.1) y x
    0 < invG₁ ∧ 0 < invG₂ ∧ 0 < invG₃ ∧ 0 < invG₄ ∧
      chiSqCostBAt ρ μ x y m = ratio * (invG₁⁻¹ * invG₂⁻¹ * invG₃⁻¹ * invG₄⁻¹) := by
  intro ratio invG₁ invG₂ invG₃ invG₄
  have hμ_supp : (x, y) ∈ μ.support := by
    rw [PMF.mem_support_iff]; intro h0; simp [h0] at hμ
  have h1 : 0 < invG₁ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => msgLt q.2.2 i) (fun q => q.1))
    (condProbEq_pos_of_mem_support hp (fun q => msgLt q.2.2 i) (fun q => (q.2.1, q.1)))
  have h2 : 0 < invG₂ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)))
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.1, (q.2.1, msgLt q.2.2 i))))
  have h3 : 0 < invG₃ := div_pos
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2) (fun q => (q.1, msgLe q.2.2 i)))
    (condProbEq_pos_of_mem_support hp (fun q => q.2.2) (fun q => (q.2.1, (q.1, msgLe q.2.2 i))))
  have h4 : 0 < invG₄ := div_pos
    (condProbEq_pos_of_mem_support hμ_supp Prod.snd Prod.fst)
    (condProbEq_pos_of_mem_support hp (fun q => q.2.1) (fun q => q.1))
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h_eq_yxm : probEq ρ (fun q => (q.2.1, (q.1, q.2.2))) (y, (x, m)) = (ρ (x, y, m)).toReal := by
    rw [← probEq_id ρ (x, y, m)]
    exact probEq_congr ρ fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq, id_eq]; tauto
  have h_eq_m_yxmle :
      probEq ρ (fun q => (q.2.2, (q.2.1, (q.1, msgLe q.2.2 i)))) (m, (y, (x, msgLe m i))) =
      (ρ (x, y, m)).toReal := by
    rw [← probEq_id ρ (x, y, m)]
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, id_eq]
    exact ⟨fun ⟨rfl, rfl, rfl, _⟩ => ⟨rfl, rfl, rfl⟩, fun ⟨rfl, rfl, rfl⟩ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have h_eq_m_xmle :
      probEq ρ (fun q => (q.2.2, (q.1, msgLe q.2.2 i))) (m, (x, msgLe m i)) =
      probEq ρ (fun q => (q.1, q.2.2)) (x, m) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq]
    exact ⟨fun ⟨rfl, rfl, _⟩ => ⟨rfl, rfl⟩, fun ⟨rfl, rfl⟩ => ⟨rfl, rfl, rfl⟩⟩
  have h_eq_mi_xymlt :
      probEq ρ (fun q => (q.2.2 i, (q.1, (q.2.1, msgLt q.2.2 i)))) (m i, (x, (y, msgLt m i))) =
      probEq ρ (fun q => (q.2.1, (q.1, msgLe q.2.2 i))) (y, (x, msgLe m i)) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨hmi, rfl, rfl, hlt⟩
      refine ⟨rfl, rfl, fun ⟨j, hj⟩ => ?_⟩
      rcases lt_or_eq_of_le hj with hltj | rfl
      · exact hlt ⟨j, hltj⟩
      · exact hmi
    · rintro ⟨rfl, rfl, hle⟩
      exact ⟨hle ⟨i, le_rfl⟩, rfl, rfl, fun ⟨j, hj⟩ => hle ⟨j, le_of_lt hj⟩⟩
  have h_eq_xymlt :
      probEq ρ (fun q => (q.1, (q.2.1, msgLt q.2.2 i))) (x, (y, msgLt m i)) =
      probEq ρ (fun q => (msgLt q.2.2 i, (q.2.1, q.1))) (msgLt m i, (y, x)) :=
    probEq_congr ρ fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq]; tauto
  have h_eq_mi_xmlt :
      probEq ρ (fun q => (q.2.2 i, (q.1, msgLt q.2.2 i))) (m i, (x, msgLt m i)) =
      probEq ρ (fun q => (q.1, msgLe q.2.2 i)) (x, msgLe m i) := by
    refine probEq_congr ρ fun ⟨a, b, c⟩ => ?_
    simp only [Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨hmi, rfl, hlt⟩
      refine ⟨rfl, fun ⟨j, hj⟩ => ?_⟩
      rcases lt_or_eq_of_le hj with hltj | rfl
      · exact hlt ⟨j, hltj⟩
      · exact hmi
    · rintro ⟨rfl, hle⟩
      exact ⟨hle ⟨i, le_rfl⟩, rfl, fun ⟨j, hj⟩ => hle ⟨j, le_of_lt hj⟩⟩
  have h_eq_xmlt :
      probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, msgLt m i) =
      probEq ρ (fun q => (msgLt q.2.2 i, q.1)) (msgLt m i, x) :=
    probEq_congr ρ fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq]; tauto
  have hp1 := probEq_pos_of_mem_support hp (fun q => (q.1, q.2.2))
  have hp2 := condProbEq_pos_of_mem_support hμ_supp Prod.snd Prod.fst
  have hp3 := probEq_pos_of_mem_support hp (fun q => (q.2.1, msgLt q.2.2 i))
  have hp4 := probEq_pos_of_mem_support hp (fun q => (q.2.2 i, (q.2.1, msgLt q.2.2 i)))
  have hp5 := probEq_pos_of_mem_support hp (fun q => (q.1, msgLe q.2.2 i))
  have hp6 := probEq_pos_of_mem_support hp (fun q => (msgLt q.2.2 i, q.1))
  have hp7 := probEq_pos_of_mem_support hp (fun q => (q.2.1, q.1))
  have hp8 := probEq_pos_of_mem_support hp (fun q => q.1)
  have hp9 := probEq_pos_of_mem_support hp (fun q => (msgLt q.2.2 i, (q.2.1, q.1)))
  have hp10 := probEq_pos_of_mem_support hp (fun q => (q.2.1, (q.1, msgLe q.2.2 i)))
  dsimp only [ratio, invG₁, invG₂, invG₃, invG₄]
  simp only [inv_div]
  rw [chiSqCostBAt_eq, condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ), condProbEq_eq_div (p := ρ),
    condProbEq_eq_div (p := ρ)]
  rw [h_eq_yxm, h_eq_m_yxmle, h_eq_m_xmle, h_eq_mi_xymlt, h_eq_xymlt, h_eq_mi_xmlt, h_eq_xmlt]
  field_simp [hp1.ne', hp2.ne', hp3.ne', hp4.ne', hp5.ne', hp6.ne', hp7.ne', hp8.ne', hp9.ne',
    hp10.ne']

/-- Single-round odd tail bound (`compression.tex:163-166`). -/
private theorem odd_round_tail_le (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    (i : Fin (r + 1)) {δ : ℝ} (hδ : 0 < δ) :
    let ρ := v.toGenProtocol
    evProbCond v.law
      {ω | δ ^ (-4 : ℤ) * chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
          (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
          (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)} W ≤
      4 * δ / evProb v.law W := by
  intro ρ
  refine four_factor_tail_le v W hW hδ
    (fun q => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.1, msgLt z.2.2 i))
        (q.2.2 i) (q.1, msgLt q.2.2 i) /
      condProbEq ρ (fun z => z.2.2 i) (fun z => (z.2.1, msgLt z.2.2 i))
        (q.2.2 i) (q.2.1, msgLt q.2.2 i))
    (fun q => chiSqCostAAt ρ μ q.1 q.2.1 q.2.2)
    (fun q => condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => z.2.1) (msgLt q.2.2 i) q.2.1 /
      condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => (z.1, z.2.1)) (msgLt q.2.2 i) (q.1, q.2.1))
    (fun q => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.1, msgLt z.2.2 i))
        (q.2.2 i) (q.1, msgLt q.2.2 i) /
      condProbEq ρ (fun z => z.2.2 i) (fun z => (z.2.1, (z.1, msgLt z.2.2 i)))
        (q.2.2 i) (q.2.1, (q.1, msgLt q.2.2 i)))
    (fun q => condProbEq ρ (fun z => z.2.2) (fun z => (z.2.1, msgLe z.2.2 i))
        q.2.2 (q.2.1, msgLe q.2.2 i) /
      condProbEq ρ (fun z => z.2.2) (fun z => (z.1, (z.2.1, msgLe z.2.2 i)))
        q.2.2 (q.1, (q.2.1, msgLe q.2.2 i)))
    (fun q => condProbEq μ Prod.fst Prod.snd q.1 q.2.1 /
      condProbEq ρ (fun z => z.1) (fun z => z.2.1) q.1 q.2.1)
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.1) (fun z => msgLt z.2.2 i) (fun z => z.2.1)
      (fun mlt y => condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => z.2.1) mlt y)
      (fun _ _ => condProbEq_nonneg ..) (fun y => sum_condProbEq_le_one ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.2.1) (fun z => z.2.2 i)
      (fun z => (z.1, msgLt z.2.2 i))
      (fun mi xh => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.1, msgLt z.2.2 i)) mi xh)
      (fun _ _ => condProbEq_nonneg ..) (fun xh => sum_condProbEq_le_one ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.1) (fun z => z.2.2)
      (fun z => (z.2.1, msgLe z.2.2 i))
      (fun m yh => condProbEq ρ (fun z => z.2.2) (fun z => (z.2.1, msgLe z.2.2 i)) m yh)
      (fun _ _ => condProbEq_nonneg ..) (fun yh => sum_condProbEq_le_one ..))
    (by
      have h := expect_div_condProbEq_le_one ρ (fun _ => ()) (fun z => z.1) (fun z => z.2.1)
        (fun x y => condProbEq μ Prod.fst Prod.snd x y)
        (fun _ _ => condProbEq_nonneg ..) (fun y => sum_condProbEq_le_one ..)
      rw [expect_eq_sum] at h ⊢
      refine (Finset.sum_congr rfl fun q _ => ?_).trans_le h
      congr 2; rw [condProbEq_eq_div, condProbEq_eq_div]; congr 1
      · exact probEq_congr ρ fun z => by simp
      · exact probEq_congr ρ fun z => by simp)
    (fun ω hωW hωs => by
      have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ ρ.support := by
        change (v.xOf ω, v.yOf ω, v.mOf ω) ∈
          (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
        rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
      exact chiSqCostAAt_eq_ratio_mul_four ρ μ i hρs
        (mu_pos_of_mem_rect_support v μ W hW hrect hωW hωs))

/-- Single-round even tail bound (`compression.tex:181-184`). -/
private theorem even_round_tail_le (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    (i : Fin (r + 1)) {δ : ℝ} (hδ : 0 < δ) :
    let ρ := v.toGenProtocol
    evProbCond v.law
      {ω | δ ^ (-4 : ℤ) * chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
          (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
          (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i)} W ≤
      4 * δ / evProb v.law W := by
  intro ρ
  refine four_factor_tail_le v W hW hδ
    (fun q => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.2.1, msgLt z.2.2 i))
        (q.2.2 i) (q.2.1, msgLt q.2.2 i) /
      condProbEq ρ (fun z => z.2.2 i) (fun z => (z.1, msgLt z.2.2 i))
        (q.2.2 i) (q.1, msgLt q.2.2 i))
    (fun q => chiSqCostBAt ρ μ q.1 q.2.1 q.2.2)
    (fun q => condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => z.1) (msgLt q.2.2 i) q.1 /
      condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => (z.2.1, z.1)) (msgLt q.2.2 i) (q.2.1, q.1))
    (fun q => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.2.1, msgLt z.2.2 i))
        (q.2.2 i) (q.2.1, msgLt q.2.2 i) /
      condProbEq ρ (fun z => z.2.2 i) (fun z => (z.1, (z.2.1, msgLt z.2.2 i)))
        (q.2.2 i) (q.1, (q.2.1, msgLt q.2.2 i)))
    (fun q => condProbEq ρ (fun z => z.2.2) (fun z => (z.1, msgLe z.2.2 i))
        q.2.2 (q.1, msgLe q.2.2 i) /
      condProbEq ρ (fun z => z.2.2) (fun z => (z.2.1, (z.1, msgLe z.2.2 i)))
        q.2.2 (q.2.1, (q.1, msgLe q.2.2 i)))
    (fun q => condProbEq μ Prod.snd Prod.fst q.2.1 q.1 /
      condProbEq ρ (fun z => z.2.1) (fun z => z.1) q.2.1 q.1)
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (fun _ => div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.2.1) (fun z => msgLt z.2.2 i) (fun z => z.1)
      (fun mlt x => condProbEq ρ (fun z => msgLt z.2.2 i) (fun z => z.1) mlt x)
      (fun _ _ => condProbEq_nonneg ..) (fun x => sum_condProbEq_le_one ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.1) (fun z => z.2.2 i)
      (fun z => (z.2.1, msgLt z.2.2 i))
      (fun mi yh => condProbEq ρ (fun z => z.2.2 i) (fun z => (z.2.1, msgLt z.2.2 i)) mi yh)
      (fun _ _ => condProbEq_nonneg ..) (fun yh => sum_condProbEq_le_one ..))
    (expect_div_condProbEq_le_one ρ (fun z => z.2.1) (fun z => z.2.2)
      (fun z => (z.1, msgLe z.2.2 i))
      (fun m xh => condProbEq ρ (fun z => z.2.2) (fun z => (z.1, msgLe z.2.2 i)) m xh)
      (fun _ _ => condProbEq_nonneg ..) (fun xh => sum_condProbEq_le_one ..))
    (by
      have h := expect_div_condProbEq_le_one ρ (fun _ => ()) (fun z => z.2.1) (fun z => z.1)
        (fun y x => condProbEq μ Prod.snd Prod.fst y x)
        (fun _ _ => condProbEq_nonneg ..) (fun x => sum_condProbEq_le_one ..)
      rw [expect_eq_sum] at h ⊢
      refine (Finset.sum_congr rfl fun q _ => ?_).trans_le h
      congr 2; rw [condProbEq_eq_div, condProbEq_eq_div]; congr 1
      · exact probEq_congr ρ fun z => by simp
      · exact probEq_congr ρ fun z => by simp)
    (fun ω hωW hωs => by
      have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ ρ.support := by
        change (v.xOf ω, v.yOf ω, v.mOf ω) ∈
          (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
        rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
      exact chiSqCostBAt_eq_ratio_mul_four ρ μ i hρs
        (mu_pos_of_mem_rect_support v μ W hW hrect hωW hωs))

/-- Lemma `lem_small_prob` (`compression.tex:106-190`): under `(v | W)` having the rectangle
property with respect to `μ`, for any `T > 1`, the conditional probability that some odd round
ratio exceeds `T * χ²_{μ,A}(v | W)` or some even round ratio exceeds `T * χ²_{μ,B}(v | W)` is at
most `6 * r * T ^ (-1/5) * ρ(W)⁻¹`. -/
theorem lem_small_prob (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {T : ℝ} (hT : 1 < T) :
    let ρ := v.toGenProtocol
    evProbCond v.law
      {ω | (∃ i : Fin (r + 1), isOddRound i = true ∧
              T * chiSqCostAView v μ W <
                condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                  (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
                condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                  (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)) ∨
           (∃ i : Fin (r + 1), isEvenRound i = true ∧
              T * chiSqCostBView v μ W <
                condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                  (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
                condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                  (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i))} W ≤
      6 * (r : ℝ) * T ^ (-(1 / 5 : ℝ)) * (evProb v.law W)⁻¹ := by
  classical
  intro ρ
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hempty : {ω : Ω |
        (∃ i : Fin 1, isOddRound i = true ∧
          T * chiSqCostAView v μ W <
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)) ∨
        (∃ i : Fin 1, isEvenRound i = true ∧
          T * chiSqCostBView v μ W <
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_exists]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · fin_cases i; simp [isOddRound_eq_decide] at hi
      · fin_cases i; simp [isEvenRound_eq_decide] at hi
    rw [hempty, evProbCond_eq_div, Set.empty_inter, evProb_empty, zero_div]
    simp
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  let δ : ℝ := T ^ (-(1 / 5 : ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hTpos _
  have hδ5 : δ ^ (-4 : ℤ) * δ⁻¹ = T := by
    have hpow : δ ^ (-4 : ℤ) * δ⁻¹ = δ ^ (-5 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hδ.ne']; rfl
    rw [hpow, ← Real.rpow_intCast, ← Real.rpow_mul hTpos.le]
    norm_num
  have hchiA_pos : 0 < chiSqCostAView v μ W := by
    obtain ⟨ω₀, hω₀W, hω₀s⟩ := (evProb_pos_iff v.law W).mp hW
    have hρs : (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈ ρ.support := by
      change (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈
        (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
      rw [PMF.mem_support_map_iff]; exact ⟨ω₀, hω₀s, rfl⟩
    have hμ0 := mu_pos_of_mem_rect_support v μ W hW hrect hω₀W hω₀s
    have hμs : (v.xOf ω₀, v.yOf ω₀) ∈ μ.support := by
      rw [PMF.mem_support_iff]; intro h0; simp [h0] at hμ0
    have hterm_pos : 0 < chiSqCostAAt ρ μ (v.xOf ω₀) (v.yOf ω₀) (v.mOf ω₀) := by
      rw [chiSqCostAAt_eq]
      exact div_pos (condProbEq_pos_of_mem_support hρs (fun q => q.1) (fun q => (q.2.1, q.2.2)))
        (condProbEq_pos_of_mem_support hμs Prod.fst Prod.snd)
    rw [chiSqCostAView_eq, expectCond_eq_sum]
    refine div_pos ?_ hW
    refine lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hω₀s)
        (v.law.apply_ne_top ω₀)) hterm_pos) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ω => if ω ∈ W then
        (v.law ω).toReal * chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) else 0)
      (fun ω _ => by split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (chiSqCostAAt_nonneg ..),
        le_rfl])
      (Finset.mem_univ ω₀)
    simpa [hω₀W] using hle
  have hchiB_pos : 0 < chiSqCostBView v μ W := by
    obtain ⟨ω₀, hω₀W, hω₀s⟩ := (evProb_pos_iff v.law W).mp hW
    have hρs : (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈ ρ.support := by
      change (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈
        (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
      rw [PMF.mem_support_map_iff]; exact ⟨ω₀, hω₀s, rfl⟩
    have hμ0 := mu_pos_of_mem_rect_support v μ W hW hrect hω₀W hω₀s
    have hμs : (v.xOf ω₀, v.yOf ω₀) ∈ μ.support := by
      rw [PMF.mem_support_iff]; intro h0; simp [h0] at hμ0
    have hterm_pos : 0 < chiSqCostBAt ρ μ (v.xOf ω₀) (v.yOf ω₀) (v.mOf ω₀) := by
      rw [chiSqCostBAt_eq]
      exact div_pos (condProbEq_pos_of_mem_support hρs (fun q => q.2.1) (fun q => (q.1, q.2.2)))
        (condProbEq_pos_of_mem_support hμs Prod.snd Prod.fst)
    rw [chiSqCostBView_eq, expectCond_eq_sum]
    refine div_pos ?_ hW
    refine lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hω₀s)
        (v.law.apply_ne_top ω₀)) hterm_pos) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ω => if ω ∈ W then
        (v.law ω).toReal * chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) else 0)
      (fun ω _ => by split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (chiSqCostBAt_nonneg ..),
        le_rfl])
      (Finset.mem_univ ω₀)
    simpa [hω₀W] using hle
  have hmarkA : evProbCond v.law
      {ω | δ⁻¹ * chiSqCostAView v μ W ≤ chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω)} W ≤ δ := by
    have h := evProbCond_ge_le_expectCond_div v.law W hW
      (g := fun ω => chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω))
      (fun _ _ => chiSqCostAAt_nonneg ..) (mul_pos (inv_pos.mpr hδ) hchiA_pos)
    rw [← chiSqCostAView_eq] at h
    calc
      _ ≤ chiSqCostAView v μ W / (δ⁻¹ * chiSqCostAView v μ W) := h
      _ = δ := by field_simp [hδ.ne', hchiA_pos.ne']
  have hmarkB : evProbCond v.law
      {ω | δ⁻¹ * chiSqCostBView v μ W ≤ chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω)} W ≤ δ := by
    have h := evProbCond_ge_le_expectCond_div v.law W hW
      (g := fun ω => chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω))
      (fun _ _ => chiSqCostBAt_nonneg ..) (mul_pos (inv_pos.mpr hδ) hchiB_pos)
    rw [← chiSqCostBView_eq] at h
    calc
      _ ≤ chiSqCostBView v μ W / (δ⁻¹ * chiSqCostBView v μ W) := h
      _ = δ := by field_simp [hδ.ne', hchiB_pos.ne']
  let EOdd (i : Fin (r + 1)) : Set Ω :=
    {ω | δ ^ (-4 : ℤ) * chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
        (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
        (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)}
  let EEven (i : Fin (r + 1)) : Set Ω :=
    {ω | δ ^ (-4 : ℤ) * chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
        (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
        (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i)}
  let MA : Set Ω :=
    {ω | δ⁻¹ * chiSqCostAView v μ W ≤ chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω)}
  let MB : Set Ω :=
    {ω | δ⁻¹ * chiSqCostBView v μ W ≤ chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω)}
  let oddSet : Finset (Fin (r + 1)) := Finset.univ.filter fun i => isOddRound i = true
  let evenSet : Finset (Fin (r + 1)) := Finset.univ.filter fun i => isEvenRound i = true
  have hcover : {ω | (∃ i : Fin (r + 1), isOddRound i = true ∧
          T * chiSqCostAView v μ W <
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)) ∨
        (∃ i : Fin (r + 1), isEvenRound i = true ∧
          T * chiSqCostBView v μ W <
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i))} ⊆
      ((⋃ i ∈ oddSet, EOdd i) ∪ MA) ∪ ((⋃ i ∈ evenSet, EEven i) ∪ MB) := by
    intro ω hω
    rcases hω with ⟨i, hi, hgt⟩ | ⟨i, hi, hgt⟩
    · left
      by_cases hM : ω ∈ MA
      · exact Or.inr hM
      · left
        refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) ?_
        have hlt : chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
            δ⁻¹ * chiSqCostAView v μ W := not_le.mp hM
        have hbound : δ ^ (-4 : ℤ) * chiSqCostAAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) ≤
            T * chiSqCostAView v μ W := by
          calc
            _ ≤ δ ^ (-4 : ℤ) * (δ⁻¹ * chiSqCostAView v μ W) :=
                mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg hδ.le _)
            _ = (δ ^ (-4 : ℤ) * δ⁻¹) * chiSqCostAView v μ W := by ring
            _ = T * chiSqCostAView v μ W := by rw [hδ5]
        exact lt_of_le_of_lt hbound hgt
    · right
      by_cases hM : ω ∈ MB
      · exact Or.inr hM
      · left
        refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) ?_
        have hlt : chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) <
            δ⁻¹ * chiSqCostBView v μ W := not_le.mp hM
        have hbound : δ ^ (-4 : ℤ) * chiSqCostBAt ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) ≤
            T * chiSqCostBView v μ W := by
          calc
            _ ≤ δ ^ (-4 : ℤ) * (δ⁻¹ * chiSqCostBView v μ W) :=
                mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg hδ.le _)
            _ = (δ ^ (-4 : ℤ) * δ⁻¹) * chiSqCostBView v μ W := by ring
            _ = T * chiSqCostBView v μ W := by rw [hδ5]
        exact lt_of_le_of_lt hbound hgt
  have hcard_sum : (oddSet.card : ℝ) + (evenSet.card : ℝ) = (r : ℝ) := by
    have hodd_c : (oddSet.card : ℝ) = ∑ i : Fin (r + 1), if isOddRound i then (1 : ℝ) else 0 := by
      simp [oddSet, Finset.sum_boole]
    have heven_c : (evenSet.card : ℝ) =
        ∑ i : Fin (r + 1), if isEvenRound i then (1 : ℝ) else 0 := by
      simp [evenSet, Finset.sum_boole]
    rw [hodd_c, heven_c, card_pos_rounds]
  have hodd_ub : evProbCond v.law (⋃ i ∈ oddSet, EOdd i) W ≤
      (oddSet.card : ℝ) * (4 * δ / evProb v.law W) := by
    calc
      evProbCond v.law (⋃ i ∈ oddSet, EOdd i) W
        ≤ ∑ i ∈ oddSet, evProbCond v.law (EOdd i) W := evProbCond_biUnion_le v.law W oddSet EOdd
      _ ≤ ∑ _i ∈ oddSet, (4 * δ / evProb v.law W) :=
          Finset.sum_le_sum fun i _ => odd_round_tail_le v μ W hW hrect i hδ
      _ = (oddSet.card : ℝ) * (4 * δ / evProb v.law W) := by simp
  have heven_ub : evProbCond v.law (⋃ i ∈ evenSet, EEven i) W ≤
      (evenSet.card : ℝ) * (4 * δ / evProb v.law W) := by
    calc
      evProbCond v.law (⋃ i ∈ evenSet, EEven i) W
        ≤ ∑ i ∈ evenSet, evProbCond v.law (EEven i) W := evProbCond_biUnion_le v.law W evenSet EEven
      _ ≤ ∑ _i ∈ evenSet, (4 * δ / evProb v.law W) :=
          Finset.sum_le_sum fun i _ => even_round_tail_le v μ W hW hrect i hδ
      _ = (evenSet.card : ℝ) * (4 * δ / evProb v.law W) := by simp
  have hWle1 : evProb v.law W ≤ 1 := evProb_le_one v.law W
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
  have h2δ : 2 * δ ≤ 2 * (r : ℝ) * δ * (evProb v.law W)⁻¹ := by
    have h1 : 1 ≤ (r : ℝ) * (evProb v.law W)⁻¹ := by
      rw [le_mul_inv_iff₀ hW, one_mul]; exact hWle1.trans hr1
    nlinarith
  calc
    evProbCond v.law _ W
      ≤ evProbCond v.law (((⋃ i ∈ oddSet, EOdd i) ∪ MA) ∪ ((⋃ i ∈ evenSet, EEven i) ∪ MB)) W :=
        evProbCond_mono v.law hcover W
    _ ≤ evProbCond v.law ((⋃ i ∈ oddSet, EOdd i) ∪ MA) W +
          evProbCond v.law ((⋃ i ∈ evenSet, EEven i) ∪ MB) W :=
        evProbCond_union_le v.law _ _ W
    _ ≤ (evProbCond v.law (⋃ i ∈ oddSet, EOdd i) W + evProbCond v.law MA W) +
          (evProbCond v.law (⋃ i ∈ evenSet, EEven i) W + evProbCond v.law MB W) :=
        add_le_add (evProbCond_union_le v.law _ _ W) (evProbCond_union_le v.law _ _ W)
    _ ≤ ((oddSet.card : ℝ) * (4 * δ / evProb v.law W) + δ) +
          ((evenSet.card : ℝ) * (4 * δ / evProb v.law W) + δ) := by
        linarith [hodd_ub, heven_ub, hmarkA, hmarkB]
    _ = ((oddSet.card : ℝ) + (evenSet.card : ℝ)) * (4 * δ / evProb v.law W) + 2 * δ := by ring
    _ = 4 * (r : ℝ) * δ * (evProb v.law W)⁻¹ + 2 * δ := by rw [hcard_sum, div_eq_mul_inv]; ring
    _ ≤ 6 * (r : ℝ) * δ * (evProb v.law W)⁻¹ := by linarith

end SmallProb

/-! ### Lemma `lem_small_prob_2` (`compression.tex:194-231`) -/

section SmallProb2

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
variable {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]

/-- Scaled $\theta$-weight $\theta_\mu(\rho)[x, y, m] \cdot \frac{\rho(x, y, m, W)}{\rho(x, y, m)}$
(`compression.tex:198`). -/
@[expose] noncomputable def scaledThetaWeight (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (W : Set Ω) (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
  thetaCostAt v.toGenProtocol μ x y m *
    (probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) /
      (v.toGenProtocol (x, y, m)).toReal)

/-- On the support of `v.toGenProtocol`, `scaledThetaWeight` cancels `(ρ (x, y, m)).toReal` and
equals `ρ(x, y, m, W) / standardizeWeight ρ μ x y m`. -/
theorem scaledThetaWeight_eq_div (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    {x : X} {y : Y} {m : Transcript r Msg} (hp : (x, y, m) ∈ v.toGenProtocol.support) :
    scaledThetaWeight v μ W x y m =
      probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) /
        standardizeWeight v.toGenProtocol μ x y m := by
  have hpos : 0 < (v.toGenProtocol (x, y, m)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hp) (PMF.apply_ne_top _ _)
  unfold scaledThetaWeight
  rw [thetaCostAt_eq]
  by_cases hsw : standardizeWeight v.toGenProtocol μ x y m = 0
  · simp [hsw]
  · field_simp [hpos.ne', hsw]

/-- `scaledThetaWeight` is always nonnegative. -/
theorem scaledThetaWeight_nonneg (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (x : X) (y : Y) (m : Transcript r Msg) :
    0 ≤ scaledThetaWeight v μ W x y m :=
  mul_nonneg (thetaCostAt_nonneg ..) (div_nonneg (probEqOn_nonneg ..) ENNReal.toReal_nonneg)

/-- `scaledThetaWeight` is bounded above by `thetaCostAt`. -/
theorem scaledThetaWeight_le_thetaCostAt (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (W : Set Ω) (x : X) (y : Y) (m : Transcript r Msg) :
    scaledThetaWeight v μ W x y m ≤ thetaCostAt v.toGenProtocol μ x y m := by
  unfold scaledThetaWeight
  refine mul_le_of_le_one_right (thetaCostAt_nonneg ..) ?_
  by_cases h0 : (v.toGenProtocol (x, y, m)).toReal = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : 0 < (v.toGenProtocol (x, y, m)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    have hEq : (v.toGenProtocol (x, y, m)).toReal =
        probEq v.law (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by
      rw [← probEq_id v.toGenProtocol (x, y, m)]
      change probEq (v.law.map fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) id (x, y, m) = _
      rw [probEq_map]; rfl
    rw [hEq, probEqOn_eq_evProb, probEq_eq_evProb]
    exact evProb_mono v.law fun _ h => h.2

/-- On `ω ∈ W ∩ v.law.support` under `HasRectProp`, `standardizeWeight` is strictly positive. -/
theorem standardizeWeight_pos_of_mem_rect_support (v : ProtocolView Ω X Y r Msg)
    (μ : PMF (X × Y)) (W : Set Ω) (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {ω : Ω} (hωW : ω ∈ W) (hωs : ω ∈ v.law.support) :
    0 < standardizeWeight v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
  have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ v.toGenProtocol.support := by
    change (v.xOf ω, v.yOf ω, v.mOf ω) ∈
      (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
    rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
  have hμ := mu_pos_of_mem_rect_support v μ W hW hrect hωW hωs
  rw [standardizeWeight_eq]
  refine mul_pos (mul_pos (probEq_pos_of_mem_support hρs (fun q => q.2.2 0)) hμ) ?_
  refine Finset.prod_pos fun i _ => ?_
  split_ifs
  · exact condProbEq_pos_of_mem_support hρs (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
  · exact condProbEq_pos_of_mem_support hρs (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
  · exact zero_lt_one

/-- Lemma `lem_small_prob_2` (`compression.tex:194-231`): under `(v | W)` having the rectangle
property with respect to `μ`, for any `T > 1`, the conditional probability that `scaledThetaWeight`
exceeds `T * thetaCostView v μ W` or falls below `T⁻¹` is at most `2 * T⁻¹ * ρ(W)⁻¹`. -/
theorem lem_small_prob_2 (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {T : ℝ} (hT : 1 < T) :
    evProbCond v.law
      {ω | T * thetaCostView v μ W <
             scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) ∨
           scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} W ≤
      2 * T⁻¹ * (evProb v.law W)⁻¹ := by
  classical
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have hθ_pos : 0 < thetaCostView v μ W := by
    obtain ⟨ω₀, hω₀W, hω₀s⟩ := (evProb_pos_iff v.law W).mp hW
    have hρs : (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈ v.toGenProtocol.support := by
      change (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) ∈
        (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
      rw [PMF.mem_support_map_iff]; exact ⟨ω₀, hω₀s, rfl⟩
    have hsw := standardizeWeight_pos_of_mem_rect_support v μ W hW hrect hω₀W hω₀s
    have hρpos : 0 < (v.toGenProtocol (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hρs) (PMF.apply_ne_top _ _)
    have hterm_pos : 0 < thetaCostAt v.toGenProtocol μ (v.xOf ω₀) (v.yOf ω₀) (v.mOf ω₀) := by
      rw [thetaCostAt_eq]; exact div_pos hρpos hsw
    rw [thetaCostView_eq, expectCond_eq_sum]
    refine div_pos ?_ hW
    refine lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hω₀s)
        (v.law.apply_ne_top ω₀)) hterm_pos) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ω => if ω ∈ W then
        (v.law ω).toReal * thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω) else 0)
      (fun ω _ => by split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (thetaCostAt_nonneg ..),
        le_rfl])
      (Finset.mem_univ ω₀)
    simpa [hω₀W] using hle
  have hupper : evProbCond v.law
      {ω | T * thetaCostView v μ W <
        scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω)} W ≤
      T⁻¹ * (evProb v.law W)⁻¹ := by
    have hsub : {ω | T * thetaCostView v μ W <
          scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω)} ⊆
        {ω | T * thetaCostView v μ W ≤
          thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω)} := fun ω hω =>
      le_trans (le_of_lt hω) (scaledThetaWeight_le_thetaCostAt v μ W ..)
    have hmark := evProbCond_ge_le_expectCond_div v.law W hW
      (g := fun ω => thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω))
      (fun _ _ => thetaCostAt_nonneg ..) (mul_pos hTpos hθ_pos)
    rw [← thetaCostView_eq] at hmark
    have hWle1 : evProb v.law W ≤ 1 := evProb_le_one v.law W
    calc
      _ ≤ evProbCond v.law {ω | T * thetaCostView v μ W ≤
            thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω)} W :=
          evProbCond_mono v.law hsub W
      _ ≤ thetaCostView v μ W / (T * thetaCostView v μ W) := hmark
      _ = T⁻¹ := by field_simp [hTpos.ne', hθ_pos.ne']
      _ ≤ T⁻¹ * (evProb v.law W)⁻¹ := by
          rw [le_mul_inv_iff₀ hW]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hTpos.le) hWle1
  let invW (ω : Ω) : ℝ := (scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω))⁻¹
  have hEinv : expectCond v.law W invW ≤ (evProb v.law W)⁻¹ := by
    rw [expectCond_eq_sum, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hW.le
    let triple (ω : Ω) : X × Y × Transcript r Msg := (v.xOf ω, v.yOf ω, v.mOf ω)
    have hgroup : (∑ ω : Ω, if ω ∈ W then (v.law ω).toReal * invW ω else 0) =
        ∑ p : X × Y × Transcript r Msg,
          probEqOn v.law W triple p * (scaledThetaWeight v μ W p.1 p.2.1 p.2.2)⁻¹ := by
      have hterm : ∀ p : X × Y × Transcript r Msg,
          probEqOn v.law W triple p * (scaledThetaWeight v μ W p.1 p.2.1 p.2.2)⁻¹ =
          ∑ ω : Ω, if ω ∈ W ∧ triple ω = p then (v.law ω).toReal * invW ω else 0 := by
        intro p
        rw [probEqOn_eq_evProb, evProb_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω ∈ W ∧ triple ω = p
        · rcases h with ⟨hωW, rfl⟩; simp [hωW, invW, triple]
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (triple ω)]
      · by_cases hωW : ω ∈ W <;> simp [hωW]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    rw [hgroup]
    calc
      ∑ p : X × Y × Transcript r Msg,
          probEqOn v.law W triple p * (scaledThetaWeight v μ W p.1 p.2.1 p.2.2)⁻¹
        ≤ ∑ p : X × Y × Transcript r Msg, standardizeWeight v.toGenProtocol μ p.1 p.2.1 p.2.2 := by
          refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
          by_cases h0 : probEqOn v.law W triple (x, y, m) = 0
          · rw [h0, zero_mul]; exact standardizeWeight_nonneg ..
          · have hpos : 0 < probEqOn v.law W triple (x, y, m) :=
              lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
            obtain ⟨ω, ⟨hωW, hωeq⟩, hωs⟩ :=
              (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
            have hρs : (x, y, m) ∈ v.toGenProtocol.support := by
              change (x, y, m) ∈ (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
              rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, hωeq⟩
            rw [scaledThetaWeight_eq_div v μ W hρs, inv_div, mul_div_cancel₀ _ hpos.ne']
      _ ≤ 1 := sum_standardizeWeight_le_one v.toGenProtocol μ
  have hlower : evProbCond v.law
      {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} W ≤
      T⁻¹ * (evProb v.law W)⁻¹ := by
    have hsub : {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} ∩
        (W ∩ v.law.support) ⊆ {ω | T ≤ invW ω} ∩ W := by
      rintro ω ⟨hlt, hωW, hωs⟩
      refine ⟨?_, hωW⟩
      have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ v.toGenProtocol.support := by
        change (v.xOf ω, v.yOf ω, v.mOf ω) ∈
          (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
        rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
      have hsw := standardizeWeight_pos_of_mem_rect_support v μ W hW hrect hωW hωs
      have hpW : 0 < probEqOn v.law W (fun z => (v.xOf z, v.yOf z, v.mOf z))
          (v.xOf ω, v.yOf ω, v.mOf ω) := by
        rw [probEqOn_eq_evProb, evProb_pos_iff]; exact ⟨ω, ⟨hωW, rfl⟩, hωs⟩
      have hsc_pos : 0 < scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
        rw [scaledThetaWeight_eq_div v μ W hρs]; exact div_pos hpW hsw
      exact ((lt_inv_comm₀ hsc_pos hTpos).mp hlt).le
    have hle_ev : evProbCond v.law
        {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} W ≤
        evProbCond v.law {ω | T ≤ invW ω} W := by
      rw [evProbCond_eq_div, evProbCond_eq_div]
      refine div_le_div_of_nonneg_right ?_ hW.le
      rw [evProb_eq_sum, evProb_eq_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hs : ω ∈ v.law.support
      · by_cases hm : ω ∈ {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} ∩ W
        · have hB := hsub ⟨hm.1, hm.2, hs⟩
          simp only [hm, hB, ↓reduceIte, le_rfl]
        · simp only [hm, ↓reduceIte]
          split_ifs
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
      · simp [(PMF.apply_eq_zero_iff v.law ω).mpr hs]
    have hmark := evProbCond_ge_le_expectCond_div v.law W hW
      (g := invW) (fun _ _ => inv_nonneg.mpr (scaledThetaWeight_nonneg ..)) hTpos
    calc
      _ ≤ evProbCond v.law {ω | T ≤ invW ω} W := hle_ev
      _ ≤ expectCond v.law W invW / T := hmark
      _ ≤ (evProb v.law W)⁻¹ / T := div_le_div_of_nonneg_right hEinv hTpos.le
      _ = T⁻¹ * (evProb v.law W)⁻¹ := by ring
  have hun : {ω | T * thetaCostView v μ W <
        scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) ∨
        scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} =
      {ω | T * thetaCostView v μ W < scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω)} ∪
      {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} := by
    ext ω; simp
  rw [hun]
  calc
    _ ≤ evProbCond v.law
          {ω | T * thetaCostView v μ W <
            scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω)} W +
        evProbCond v.law
          {ω | scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < T⁻¹} W :=
        evProbCond_union_le v.law _ _ W
    _ ≤ T⁻¹ * (evProb v.law W)⁻¹ + T⁻¹ * (evProb v.law W)⁻¹ := add_le_add hupper hlower
    _ = 2 * T⁻¹ * (evProb v.law W)⁻¹ := by ring

end SmallProb2

/-! ### Majority Bit and Claim `cl_ideal_tau` (`compression.tex:280-315`) -/

section IdealTau

variable {Ω X Y : Type*} [Fintype Ω] {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- The more likely value of `f(X, Y)` conditioned on `(X = x, M = m, W)`
(`compression.tex:251-252`, `compression.tex:365-366`). -/
noncomputable def majorityBitOn (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (f : X → Y → Bool)
    (x : X) (m : Transcript r Msg) : Bool :=
  let _ := Classical.dec (1 / 2 ≤ condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
    (fun ω => (v.xOf ω, v.mOf ω)) true (x, m))
  decide (1 / 2 ≤ condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
    (fun ω => (v.xOf ω, v.mOf ω)) true (x, m))

/-- Whenever `(x, m)` has positive mass on `W`, `majorityBitOn` achieves conditional correctness
probability `1/2 + advOn / 2`. -/
theorem condProbEqOn_majorityBitOn (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (f : X → Y → Bool)
    {x : X} {m : Transcript r Msg}
    (hpos : 0 < probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m)) :
    condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω)) (fun ω => (v.xOf ω, v.mOf ω))
      (majorityBitOn v W f x m) (x, m) =
      1 / 2 + advOn v.law (fun ω => f (v.xOf ω) (v.yOf ω)) (fun ω => (v.xOf ω, v.mOf ω))
        W (x, m) / 2 := by
  classical
  have hsum : condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
        (fun ω => (v.xOf ω, v.mOf ω)) false (x, m) +
      condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
        (fun ω => (v.xOf ω, v.mOf ω)) true (x, m) = 1 := by
    have h := sum_condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
      (fun ω => (v.xOf ω, v.mOf ω)) hpos
    simpa [Fintype.sum_bool, add_comm] using h
  rw [advOn_eq_false v.law (fun ω => f (v.xOf ω) (v.yOf ω)) (fun ω => (v.xOf ω, v.mOf ω)) W hpos]
  unfold majorityBitOn
  by_cases ht : 1 / 2 ≤ condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
      (fun ω => (v.xOf ω, v.mOf ω)) true (x, m)
  · simp only [ht, decide_true]
    have hneg : 2 * condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
        (fun ω => (v.xOf ω, v.mOf ω)) false (x, m) - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]; linarith
  · simp only [ht, decide_false]
    have hnn : 0 ≤ 2 * condProbEqOn v.law W (fun ω => f (v.xOf ω) (v.yOf ω))
        (fun ω => (v.xOf ω, v.mOf ω)) false (x, m) - 1 := by linarith
    rw [abs_of_nonneg hnn]; linarith

/-- Claim `cl_ideal_tau` (`compression.tex:310-315`): if a protocol generates and accepts each
`(x, y, m)` with probability `γ * ρ(x, y, m, W)` outputting `majorityBitOn v W f x m`, and outputs
a uniform random bit otherwise, its success probability equals
`1/2 + (γ/2) * weightedAdvOn v.law (f ∘ ...) (x, m) W`. -/
theorem cl_ideal_tau [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (f : X → Y → Bool) (γ : ℝ) :
    1 / 2 + ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
        ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) =
      1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
        (fun z => (v.xOf z, v.mOf z)) W := by
  classical
  congr 1
  have hswap : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
        ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) =
      γ * ∑ x : X, ∑ m : Transcript r Msg,
        (∑ y : Y, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) *
          ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hswap]
  have hinner : ∀ x : X, ∀ m : Transcript r Msg,
      (∑ y : Y, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) *
        ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) =
      (1 / 2) * probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) *
        advOn v.law (fun z => f (v.xOf z) (v.yOf z)) (fun z => (v.xOf z, v.mOf z)) W (x, m) := by
    intro x m
    have hsum_y : ∑ y : Y, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) =
        probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) := by
      simp_rw [probEqOn_eq_evProb, evProb_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (v.yOf ω)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    have hsum_eq : (∑ y : Y, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) *
          if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) =
        probEqOn v.law W (fun ω => (f (v.xOf ω) (v.yOf ω), (v.xOf ω, v.mOf ω)))
          (majorityBitOn v W f x m, (x, m)) := by
      simp_rw [probEqOn_eq_evProb, evProb_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (v.yOf ω)]
      · by_cases h1 : ω ∈ W ∧ v.xOf ω = x ∧ v.mOf ω = m
        · rcases h1 with ⟨hωW, hx, hm⟩
          subst hx; subst hm
          by_cases hf : majorityBitOn v W f (v.xOf ω) (v.mOf ω) = f (v.xOf ω) (v.yOf ω)
          · rw [ite_eq_left ⟨hωW, rfl⟩, ite_eq_left hf, mul_one,
              ite_eq_left ⟨hωW, Prod.ext hf.symm rfl⟩]
          · rw [ite_eq_left ⟨hωW, rfl⟩, ite_eq_right hf, mul_zero,
              ite_eq_right fun h => hf (congrArg Prod.fst h.2).symm]
        · rw [ite_eq_right fun h =>
              h1 ⟨h.1, (Prod.mk.inj h.2).1, (Prod.mk.inj (Prod.mk.inj h.2).2).2⟩,
            zero_mul,
            ite_eq_right fun h =>
              h1 ⟨h.1, (Prod.mk.inj (Prod.mk.inj h.2).2).1, (Prod.mk.inj (Prod.mk.inj h.2).2).2⟩]
      · intro y _ hy
        rw [ite_eq_right fun h => hy (Prod.mk.inj (Prod.mk.inj h.2).2).1.symm, zero_mul]
      · simp
    have hsplit : (∑ y : Y, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) *
          ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) =
        probEqOn v.law W (fun ω => (f (v.xOf ω) (v.yOf ω), (v.xOf ω, v.mOf ω)))
          (majorityBitOn v W f x m, (x, m)) -
        (1 / 2) * probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_eq, ← Finset.sum_mul, hsum_y]; ring
    rw [hsplit]
    by_cases h0 : probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) = 0
    · have hnum0 : probEqOn v.law W (fun ω => (f (v.xOf ω) (v.yOf ω), (v.xOf ω, v.mOf ω)))
          (majorityBitOn v W f x m, (x, m)) = 0 := by
        refine le_antisymm ?_ (probEqOn_nonneg ..)
        rw [← h0, probEqOn_eq_evProb, probEqOn_eq_evProb]
        exact evProb_mono v.law fun ω ⟨hωW, heq⟩ => ⟨hωW, (Prod.mk.inj heq).2⟩
      simp [h0, hnum0]
    · have hpos : 0 < probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
      have hmaj := condProbEqOn_majorityBitOn v W f hpos
      rw [condProbEqOn_eq_div] at hmaj
      have hmul : probEqOn v.law W (fun ω => (f (v.xOf ω) (v.yOf ω), (v.xOf ω, v.mOf ω)))
          (majorityBitOn v W f x m, (x, m)) =
          probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) *
            (1 / 2 + advOn v.law (fun z => f (v.xOf z) (v.yOf z))
              (fun z => (v.xOf z, v.mOf z)) W (x, m) / 2) := by
        rw [← hmaj, mul_div_cancel₀ _ hpos.ne']
      rw [hmul]; ring
  simp_rw [hinner]
  have hw : weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
      (fun z => (v.xOf z, v.mOf z)) W =
      ∑ x : X, ∑ m : Transcript r Msg,
        probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) *
          advOn v.law (fun z => f (v.xOf z) (v.yOf z)) (fun z => (v.xOf z, v.mOf z)) W (x, m) := by
    rw [weightedAdvOn_eq_sum_abs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases h0 : probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) = 0
    · have hnum0 : probEqOn v.law W (fun ω => (f (v.xOf ω) (v.yOf ω), (v.xOf ω, v.mOf ω)))
          (true, (x, m)) = 0 := by
        refine le_antisymm ?_ (probEqOn_nonneg ..)
        rw [← h0, probEqOn_eq_evProb, probEqOn_eq_evProb]
        exact evProb_mono v.law fun ω ⟨hωW, heq⟩ => ⟨hωW, (Prod.mk.inj heq).2⟩
      simp [h0, hnum0]
    · have hpos : 0 < probEqOn v.law W (fun ω => (v.xOf ω, v.mOf ω)) (x, m) :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
      rw [advOn_eq_false v.law (fun z => f (v.xOf z) (v.yOf z))
        (fun z => (v.xOf z, v.mOf z)) W hpos]
      have hsum : condProbEqOn v.law W (fun z => f (v.xOf z) (v.yOf z))
            (fun z => (v.xOf z, v.mOf z)) false (x, m) +
          condProbEqOn v.law W (fun z => f (v.xOf z) (v.yOf z))
            (fun z => (v.xOf z, v.mOf z)) true (x, m) = 1 := by
        have h := sum_condProbEqOn v.law W (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) hpos
        simpa [Fintype.sum_bool, add_comm] using h
      rw [show 2 * condProbEqOn v.law W (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) false (x, m) - 1 =
          -(2 * condProbEqOn v.law W (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) true (x, m) - 1) by linarith, abs_neg]
      conv_rhs => rw [← abs_of_nonneg hpos.le, ← abs_mul]
      congr 1
      rw [mul_sub, mul_one, mul_left_comm, probEqOn_mul_condProbEqOn]
  rw [hw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Statistical-distance comparison with the ideal protocol (`compression.tex:540-580`). -/
theorem approx_ideal_tau_ge [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (f : X → Y → Bool)
    (γ : ℝ) (qAcc : X → Y → Transcript r Msg → ℝ) :
    1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
        (fun z => (v.xOf z, v.mOf z)) W -
      (1 / 2) * ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)| ≤
    1 / 2 + ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) := by
  rw [← cl_ideal_tau v W f γ]
  suffices hdiff :
      (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
          ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
      (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) ≤
      (1 / 2) * ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)| by
    linarith
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have habs_s : |((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)| = 1 / 2 := by
    split_ifs <;> norm_num
  calc
    (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
        ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) -
      qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)
      = -(qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
          ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) := by ring
    _ ≤ |-(qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) *
          ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)| := le_abs_self _
    _ = |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)| *
          (1 / 2) := by rw [abs_mul, abs_neg, habs_s]
    _ = (1 / 2) * |qAcc x y m -
          γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)| := mul_comm _ _

end IdealTau

end Papers.arxiv_2208_11152
