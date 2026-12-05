module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Radu Ioan Boț and Dang-Khoa Nguyen, "Fast Krasnosel'skii-Mann algorithm with a convergence rate of
the fixed point iteration of o(1/k)", arXiv:2206.09462 (revised Aug 2023),
https://arxiv.org/abs/2206.09462. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Auxiliary Convergence Lemmas for the Fast Krasnosel'skiĭ–Mann Algorithm

This module formalizes the auxiliary Hilbert-space and scalar convergence results used in the
convergence and rate analysis of the Fast Krasnosel'skiĭ–Mann algorithm:

- General discrete Opial weak convergence lemma in complete real inner product spaces.
- Discrete Attouch–Peypouquet–Redont / Boţ–Csetnek–Nguyen limit lemma for first-order linear
  combinations of successive iterates in general real normed spaces (without requiring boundedness
  of the sequence), in both `k / a` and `(k + 1) / a` indexings.
- Quasi-Fejér nonnegative summability and convergence lemma for scalar sequences bounded below
  from an arbitrary starting index `k₀`.
- Elementary nonpositivity criterion for negative-semidefinite quadratic forms on real inner
  product spaces.
- Vanishing-limit criterion for asymptotically convergent nonnegative sequences that are summable
  against `1 / k`.

## Main declarations

- `Papers.arxiv_2206_09462.opial_weak_convergence`: general discrete Opial lemma for sequences
  whose distance to every point of a nonempty set `S` converges and whose weak sequential cluster
  points lie in `S`.
- `Papers.arxiv_2206_09462.tendsto_of_tendsto_add_natCast_div_smul_sub`: discrete limit lemma
  yielding `q k → l` from `q (k + 1) + (k / a) • (q (k + 1) - q k) → l` for `1 ≤ a`.
- `Papers.arxiv_2206_09462.tendsto_of_tendsto_add_succ_div_smul_sub`: shifted discrete limit
  lemma yielding `q k → l` from `q (k + 1) + ((k + 1) / a) • (q (k + 1) - q k) → l` for `1 ≤ a`.
- `Papers.arxiv_2206_09462.quasiFejer_of_bddBelow`: summability of `b` and convergence of `a`
  under `a (k + 1) ≤ a k - b k + d k` for `k ≥ k₀` with `a` bounded below, `b, d ≥ 0` on tails,
  and `Summable d`.
- `Papers.arxiv_2206_09462.quad_form_nonpos`: `a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0`
  whenever `a < 0` and `b ^ 2 - a * c ≤ 0`.
- `Papers.arxiv_2206_09462.tendsto_zero_of_tendsto_of_summable_div_nat`: if `0 ≤ h k` for
  `k ≥ 1`, `h k → L`, and `Summable (fun k ↦ h k / k)`, then `L = 0`.

## Source correspondence

- `fastkm20230824.tex`:
  - `\label{appendix:aux}`: auxiliary results section.
  - `\label{lem:Opial:dis}`: `Papers.arxiv_2206_09462.opial_weak_convergence`.
  - `\label{lem:lim-u-k}`: `Papers.arxiv_2206_09462.tendsto_of_tendsto_add_natCast_div_smul_sub`
    and `Papers.arxiv_2206_09462.tendsto_of_tendsto_add_succ_div_smul_sub`.
  - `\label{lem:quasi-Fej}`: `Papers.arxiv_2206_09462.quasiFejer_of_bddBelow`.
  - `\label{lem:quad}`: `Papers.arxiv_2206_09462.quad_form_nonpos`.
  - `\label{thm:rate}` (line 526 step `h_k → 0`):
    `Papers.arxiv_2206_09462.tendsto_zero_of_tendsto_of_summable_div_nat`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09462

open Filter Finset Real Set Topology
open scoped InnerProductSpace

section Opial

private lemma eq_of_tendsto_subseq_toWeakSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} {x : ℕ → H}
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {z₁ z₂ : H}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun k ↦ ‖x k - z₁‖ ^ 2 - ‖x k - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) :
      ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- General discrete Opial lemma: in a complete real inner product space `H`, if `S ⊆ H` is
nonempty, `‖x k - xStar‖` converges for every `xStar ∈ S`, and every weak sequential cluster point
of `x` lies in `S`, then `x` converges weakly to a unique point `xStar ∈ S`. -/
theorem opial_weak_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {x : ℕ → H}
    (hS : S.Nonempty)
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l))
    (hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim x₀ hx₀
  obtain ⟨C, hC⟩ := hl₀.bddAbove_range
  have hbdd : Bornology.IsBounded (range x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖x₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : ‖x k - x₀‖ ≤ C := hC (mem_range_self k)
    calc ‖x k‖ = ‖(x k - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x k - x₀‖ + ‖x₀‖ := norm_add_le (x k - x₀) x₀
      _ ≤ C + ‖x₀‖ := by linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ S := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_subseq_toWeakSpace hlim hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end Opial

section LimitLemma

private noncomputable def integratingWeight (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => integratingWeight a k * ((k : ℝ) + a) / ((k : ℝ) + 1)

private lemma one_le_integratingWeight {a : ℝ} (ha : 1 ≤ a) :
    ∀ k : ℕ, 1 ≤ integratingWeight a k
  | 0 => by simp only [integratingWeight, le_refl]
  | k + 1 => by
    have ih := one_le_integratingWeight ha k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfrac : 1 ≤ ((k : ℝ) + a) / ((k : ℝ) + 1) := (one_le_div hk1).mpr (by linarith)
    rw [integratingWeight, mul_div_assoc]
    nlinarith

private lemma sum_integratingWeight {a : ℝ} (ha : a ≠ 0) (N : ℕ) :
    ∑ k ∈ range N, integratingWeight a k = integratingWeight a N * (N : ℝ) / a := by
  induction N with
  | zero => simp only [range_zero, sum_empty, CharP.cast_eq_zero, mul_zero, zero_div]
  | succ N ih =>
    rw [sum_range_succ, ih, integratingWeight]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

private lemma integratingWeight_smul_add_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : a ≠ 0) (q : ℕ → E) (k : ℕ) :
    integratingWeight a k • (q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k)) =
      (integratingWeight a (k + 1) * ((k + 1 : ℕ) : ℝ) / a) • q (k + 1) -
        (integratingWeight a k * (k : ℝ) / a) • q k := by
  rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul]
  have hcoeff : integratingWeight a k + integratingWeight a k * ((k : ℝ) / a) =
      integratingWeight a (k + 1) * ((k + 1 : ℕ) : ℝ) / a := by
    rw [integratingWeight]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hcoeff, mul_div_assoc']

/-- Discrete limit lemma: in any real normed space `E`, if `1 ≤ a` and
`q (k + 1) + (k / a) • (q (k + 1) - q k) → l`, then `q k → l`. -/
theorem tendsto_of_tendsto_add_natCast_div_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (ha : 1 ≤ a)
    {q : ℕ → E} {l : E}
    (hq : Tendsto (fun k : ℕ ↦ q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k))
      atTop (𝓝 l)) :
    Tendsto q atTop (𝓝 l) := by
  have ha_ne : a ≠ 0 := by linarith
  let p : ℕ → ℝ := integratingWeight a
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ range N, p k
  let y : ℕ → E := fun k ↦ q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k)
  have hp_one : ∀ k, 1 ≤ p k := one_le_integratingWeight ha
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ zero_le_one.trans (hp_one k)
  have hS_eq (N : ℕ) : S N = p N * (N : ℝ) / a := sum_integratingWeight ha_ne N
  have hS_ge (N : ℕ) : (N : ℝ) ≤ S N := by
    calc (N : ℝ) = ∑ _ ∈ range N, (1 : ℝ) := by
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑ k ∈ range N, p k := sum_le_sum fun k _ ↦ hp_one k
  have htel (N : ℕ) : S N • (q N - l) = ∑ k ∈ range N, p k • (y k - l) := by
    have hsum_y : ∑ k ∈ range N, p k • y k = S N • q N := by
      have hsub := sum_range_sub (fun k ↦ (p k * (k : ℝ) / a) • q k) N
      have hcongr : ∑ k ∈ range N, p k • y k =
          ∑ k ∈ range N, ((p (k + 1) * ((k + 1 : ℕ) : ℝ) / a) • q (k + 1) -
            (p k * (k : ℝ) / a) • q k) :=
        sum_congr rfl fun k _ ↦ integratingWeight_smul_add_div ha_ne q k
      rw [hcongr, hsub, hS_eq]
      simp only [CharP.cast_eq_zero, mul_zero, zero_div, zero_smul, sub_zero]
    rw [smul_sub, ← hsum_y]
    dsimp [S]
    rw [sum_smul, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ (smul_sub (p k) (y k) l).symm
  rw [Metric.tendsto_atTop] at hq ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hq (ε / 2) (half_pos hε)
  set M : ℝ := ∑ k ∈ range K, p k * ‖y k - l‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max K (max 1 N₀), fun N hN ↦ ?_⟩
  have hNK : K ≤ N := (le_max_left K _).trans hN
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans ((le_max_right K _).trans hN)
  have hN0 : N₀ ≤ N := (le_max_right 1 N₀).trans ((le_max_right K _).trans hN)
  have hSN_pos : 0 < S N := lt_of_lt_of_le (by exact_mod_cast hN1) (hS_ge N)
  have hqN_eq : q N - l = (S N)⁻¹ • ∑ k ∈ range N, p k • (y k - l) := by
    rw [← htel N, inv_smul_smul₀ hSN_pos.ne']
  have hnorm_sum : ∑ k ∈ range N, p k * ‖y k - l‖ ≤ M + S N * (ε / 2) := by
    rw [← sum_range_add_sum_Ico _ hNK]
    have htail : ∑ k ∈ Ico K N, p k * ‖y k - l‖ ≤ S N * (ε / 2) := by
      calc ∑ k ∈ Ico K N, p k * ‖y k - l‖
          ≤ ∑ k ∈ Ico K N, p k * (ε / 2) := by
            refine sum_le_sum fun k hk ↦ ?_
            have hkK : K ≤ k := (mem_Ico.mp hk).1
            exact mul_le_mul_of_nonneg_left
              (le_of_lt (by simpa only [dist_eq_norm] using hK k hkK)) (hp_nonneg k)
        _ = (∑ k ∈ Ico K N, p k) * (ε / 2) := (sum_mul _ _ _).symm
        _ ≤ S N * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
            exact sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2) fun k _ _ ↦ hp_nonneg k
    exact add_le_add_right htail M
  have hM_div : M / S N < ε / 2 := by
    rw [div_lt_div_iff₀ hSN_pos zero_lt_two]
    have hgt : 2 * M / ε < S N :=
      hN₀.trans_le ((Nat.cast_le.mpr hN0).trans (hS_ge N))
    calc M * 2 = 2 * M := mul_comm M 2
      _ = (2 * M / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
      _ < S N * ε := mul_lt_mul_of_pos_right hgt hε
      _ = ε * S N := mul_comm (S N) ε
  rw [dist_eq_norm, hqN_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSN_pos.le)]
  have hnorm_le : ‖∑ k ∈ range N, p k • (y k - l)‖ ≤ ∑ k ∈ range N, p k * ‖y k - l‖ := by
    calc ‖∑ k ∈ range N, p k • (y k - l)‖
        ≤ ∑ k ∈ range N, ‖p k • (y k - l)‖ := norm_sum_le _ _
      _ = ∑ k ∈ range N, p k * ‖y k - l‖ := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hp_nonneg k)]
  calc (S N)⁻¹ * ‖∑ k ∈ range N, p k • (y k - l)‖
      ≤ (S N)⁻¹ * (M + S N * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans hnorm_sum) (inv_nonneg.mpr hSN_pos.le)
    _ = M / S N + ε / 2 := by
        rw [mul_add, mul_comm (S N)⁻¹ M, ← div_eq_mul_inv, inv_mul_cancel_left₀ hSN_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_left hM_div (ε / 2)
    _ = ε := add_halves ε

/-- Shifted discrete limit lemma: in any real normed space `E`, if `1 ≤ a` and
`q (k + 1) + ((k + 1) / a) • (q (k + 1) - q k) → l`, then `q k → l`. -/
theorem tendsto_of_tendsto_add_succ_div_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (ha : 1 ≤ a)
    {q : ℕ → E} {l : E}
    (hq : Tendsto
      (fun k : ℕ ↦ q (k + 1) + (((k + 1 : ℕ) : ℝ) / a) • (q (k + 1) - q k))
      atTop (𝓝 l)) :
    Tendsto q atTop (𝓝 l) := by
  let q' : ℕ → E := fun k ↦ q (k - 1)
  have hq' : Tendsto (fun k : ℕ ↦ q' (k + 1) + ((k : ℝ) / a) • (q' (k + 1) - q' k))
      atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hq.congr fun k ↦ ?_
    simp only [q', Nat.add_sub_cancel]
  simpa only [q', Nat.add_sub_cancel] using
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_of_tendsto_add_natCast_div_smul_sub ha hq')

end LimitLemma

section QuasiFejer

/-- Quasi-Fejér scalar sequence lemma: if `a, b, d : ℕ → ℝ` satisfy
`a (k + 1) ≤ a k - b k + d k` for `k ≥ k₀`, `a` is bounded below on `{k | k ≥ k₀}`,
`b k ≥ 0` and `d k ≥ 0` for `k ≥ k₀`, and `Summable d`, then `Summable b` and `a` converges
to a finite real limit. -/
theorem quasiFejer_of_bddBelow {a b d : ℕ → ℝ} {k₀ : ℕ}
    (ha : ∃ m, ∀ k ≥ k₀, m ≤ a k) (hb : ∀ k ≥ k₀, 0 ≤ b k)
    (hd : ∀ k ≥ k₀, 0 ≤ d k) (hd_sum : Summable d)
    (hrec : ∀ k ≥ k₀, a (k + 1) ≤ a k - b k + d k) :
    Summable b ∧ ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  obtain ⟨m, hm⟩ := ha
  let u : ℕ → ℝ := fun n ↦ a (n + k₀) - m
  let b' : ℕ → ℝ := fun n ↦ b (n + k₀)
  let d' : ℕ → ℝ := fun n ↦ d (n + k₀)
  have hu : ∀ n, 0 ≤ u n := fun n ↦ sub_nonneg.mpr (hm (n + k₀) (Nat.le_add_left k₀ n))
  have hb' : ∀ n, 0 ≤ b' n := fun n ↦ hb (n + k₀) (Nat.le_add_left k₀ n)
  have hd' : ∀ n, 0 ≤ d' n := fun n ↦ hd (n + k₀) (Nat.le_add_left k₀ n)
  have hrec' : ∀ n, u (n + 1) ≤ u n - b' n + d' n := fun n ↦ by
    have hn := hrec (n + k₀) (Nat.le_add_left k₀ n)
    dsimp [u, b', d']
    rw [Nat.add_right_comm n 1 k₀]
    linarith
  have hd'_sum : Summable d' := (summable_nat_add_iff k₀).mpr hd_sum
  have hb'_sum : Summable b' := by
    refine summable_of_sum_range_le hb' (c := u 0 + ∑' n, d' n) fun N ↦ ?_
    have htel : ∑ n ∈ range N, (u n - u (n + 1)) = u 0 - u N := sum_range_sub' u N
    have hstep : ∀ n ∈ range N, b' n ≤ (u n - u (n + 1)) + d' n := fun n _ ↦ by
      linarith [hrec' n]
    calc ∑ n ∈ range N, b' n
        ≤ ∑ n ∈ range N, ((u n - u (n + 1)) + d' n) := sum_le_sum hstep
      _ = u 0 - u N + ∑ n ∈ range N, d' n := by rw [sum_add_distrib, htel]
      _ ≤ u 0 + ∑' n, d' n := by
          linarith [hu N, hd'_sum.sum_le_tsum (range N) fun n _ ↦ hd' n]
  have hb_sum : Summable b := (summable_nat_add_iff k₀).mp hb'_sum
  let w : ℕ → ℝ := fun n ↦ u n - ∑ k ∈ range n, d' k
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    dsimp [w]
    rw [sum_range_succ]
    linarith [hrec' n, hb' n]
  have hw_bdd : BddBelow (range w) := by
    refine ⟨-(∑' k, d' k), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [w]
    linarith [hu n, hd'_sum.sum_le_tsum (range n) fun k _ ↦ hd' k]
  have hw_lim : Tendsto w atTop (𝓝 (⨅ n, w n)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hd'_lim : Tendsto (fun n ↦ ∑ k ∈ range n, d' k) atTop (𝓝 (∑' k, d' k)) :=
    hd'_sum.hasSum.tendsto_sum_nat
  have hu_lim : Tendsto u atTop (𝓝 ((⨅ n, w n) + ∑' k, d' k)) := by
    have heq : u = fun n ↦ w n + ∑ k ∈ range n, d' k :=
      funext fun n ↦ by simp only [w, sub_add_cancel]
    rw [heq]
    exact hw_lim.add hd'_lim
  have ha_shift_lim :
      Tendsto (fun n ↦ a (n + k₀)) atTop (𝓝 ((⨅ n, w n) + ∑' k, d' k + m)) := by
    have heq : (fun n ↦ a (n + k₀)) = fun n ↦ u n + m :=
      funext fun n ↦ by simp only [u, sub_add_cancel]
    rw [heq]
    exact hu_lim.add tendsto_const_nhds
  exact ⟨hb_sum, (⨅ n, w n) + ∑' k, d' k + m, (tendsto_add_atTop_iff_nat k₀).mp ha_shift_lim⟩

end QuasiFejer

section QuadraticAndRate

/-- Nonpositivity of a negative-semidefinite quadratic form on a real inner product space:
if `a < 0` and `b ^ 2 - a * c ≤ 0`, then
`a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0` for all `x, y : H`. -/
theorem quad_form_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b c : ℝ} (ha : a < 0)
    (hdisc : b ^ 2 - a * c ≤ 0) (x y : H) :
    a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0 := by
  have hid : a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) =
      ‖a • x + b • y‖ ^ 2 - (b ^ 2 - a * c) * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hsq : 0 ≤ ‖a • x + b • y‖ ^ 2 := sq_nonneg _
  have hrem : (b ^ 2 - a * c) * ‖y‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hdisc (sq_nonneg _)
  have hprod : 0 ≤ a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) := by linarith
  exact nonpos_of_mul_nonneg_right hprod ha

/-- If `h : ℕ → ℝ` satisfies `0 ≤ h k` for `k ≥ 1`, converges to `L`, and
`fun k ↦ h k / k` is summable, then `L = 0`. -/
theorem tendsto_zero_of_tendsto_of_summable_div_nat {h : ℕ → ℝ}
    (hnn : ∀ k ≥ 1, 0 ≤ h k) {L : ℝ} (hlim : Tendsto h atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ h k / (k : ℝ))) : L = 0 := by
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hnn⟩)
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  have hev : ∀ᶠ k in atTop, L / 2 ≤ h k :=
    ((tendsto_order.mp hlim).1 (L / 2) (half_lt_self hL_pos)).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hsum_shift : Summable (fun k : ℕ ↦ h (k + N) / ((k + N : ℕ) : ℝ)) :=
    (summable_nat_add_iff N).mpr hsum
  have hcomp : Summable (fun k : ℕ ↦ (L / 2) * (1 / ((k + N : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_shift
    have hkN : N ≤ k + N := Nat.le_add_left N k
    have hk1 : 1 ≤ k + N := (hN (k + N) hkN).2
    have hpos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
    calc (L / 2) * (1 / ((k + N : ℕ) : ℝ))
        = (L / 2) / ((k + N : ℕ) : ℝ) := by ring
      _ ≤ h (k + N) / ((k + N : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hN (k + N) hkN).1 hpos.le
  have hharm_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + N : ℕ) : ℝ)) := by
    simpa only [inv_mul_cancel_left₀ (half_pos hL_pos).ne'] using hcomp.mul_left (L / 2)⁻¹
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
    (summable_nat_add_iff N).mp hharm_shift
  exact Real.not_summable_one_div_natCast hharm

end QuadraticAndRate

end Papers.arxiv_2206_09462
