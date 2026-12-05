/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Slobodan Filipovski,
   Dragan Stevanović, "Spectral properties of balanced trees and dendrimers", arXiv:2210.08337
   (v1), https://arxiv.org/abs/2210.08337, DOI: https://doi.org/10.1016/j.laa.2022.10.020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2210_08337.Energy

/-!
# Asymptotic Behavior and Uniform Energy Bounds for Dendrimers

Formalizes the remainder of Section 5 and Section 1 of Damnjanović–Filipovski–Stevanović
(`arXiv:2210.08337 (v1)`): the quotient forms of the dendrimer energy bounds, the single-variable
asymptotic limits and equivalences as `k → ∞` (fixed `l ≥ 1`) and as `l → ∞` (fixed `k ≥ 3`), the
sharp `l ≥ 2, k ≥ 3` energy bounds, the uniform ratio bounds and bivariate `Θ` asymptotics, and
joint intended-domain non-vacuity witnesses. All declarations live inside
`namespace Papers.arxiv_2210_08337`.

## Main declarations

- **Quotient approximations and single-variable asymptotics (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_lt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_lt`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_gt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_gt`,
  `Papers.arxiv_2210_08337.tendsto_energy_dendrimer_div_atTop_k`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_dendrimer_atTop_k`,
  `Papers.arxiv_2210_08337.tendsto_energy_of_isDendrimer_div_atTop_k`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_of_isDendrimer_atTop_k`,
  `Papers.arxiv_2210_08337.tendsto_energy_dendrimer_div_atTop_l`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_dendrimer_atTop_l`,
  `Papers.arxiv_2210_08337.tendsto_energy_of_isDendrimer_div_atTop_l`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_of_isDendrimer_atTop_l`,
  `Papers.arxiv_2210_08337.asymptotic_behavior`.
- **Sharp `l ≥ 2, k ≥ 3` energy bounds (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_lt_best`,
  `Papers.arxiv_2210_08337.energy_dendrimer_lt_best`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_gt_best`,
  `Papers.arxiv_2210_08337.energy_dendrimer_gt_best`.
- **Uniform bounds and bivariate `Θ` asymptotics (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.two_lt_energy_of_isDendrimer_div`,
  `Papers.arxiv_2210_08337.two_lt_energy_dendrimer_div`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_lt_const`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_lt_const`,
  `Papers.arxiv_2210_08337.isTheta_energy_dendrimer`.
- **Joint intended-domain witnesses (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.dendrimer_two_three_best_bounds`,
  `Papers.arxiv_2210_08337.dendrimer_three_three_best_bounds`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{quotient_approx_1}`: `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_lt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_lt`.
- `\label{quotient_approx_2}`: `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_gt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_gt`.
- `\label{main_th_1}`, `\label{k_to_inf}`:
  `Papers.arxiv_2210_08337.tendsto_energy_dendrimer_div_atTop_k`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_dendrimer_atTop_k`,
  `Papers.arxiv_2210_08337.tendsto_energy_of_isDendrimer_div_atTop_k`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_of_isDendrimer_atTop_k`,
  `Papers.arxiv_2210_08337.asymptotic_behavior`.
- `\label{main_th_1}`, `\label{l_to_inf}`:
  `Papers.arxiv_2210_08337.tendsto_energy_dendrimer_div_atTop_l`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_dendrimer_atTop_l`,
  `Papers.arxiv_2210_08337.tendsto_energy_of_isDendrimer_div_atTop_l`,
  `Papers.arxiv_2210_08337.isEquivalent_energy_of_isDendrimer_atTop_l`,
  `Papers.arxiv_2210_08337.asymptotic_behavior`.
- `\label{main_th_2}`,
  `\label{final_theorem_2}`:
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_lt_best`,
  `Papers.arxiv_2210_08337.energy_dendrimer_lt_best`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_gt_best`,
  `Papers.arxiv_2210_08337.energy_dendrimer_gt_best`.
- Section 5 `Corollary` (lines 997–1022):
  `Papers.arxiv_2210_08337.two_lt_energy_of_isDendrimer_div`,
  `Papers.arxiv_2210_08337.two_lt_energy_dendrimer_div`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_div_lt_const`,
  `Papers.arxiv_2210_08337.energy_dendrimer_div_lt_const`,
  `Papers.arxiv_2210_08337.isTheta_energy_dendrimer`.

## Formalization Notes

- In `main.tex` (lines 1004–1008), the `l = 1` case of the proof
  of the Section 5 `Corollary` prints `d(2, k)` in place of `d(1, k)`, whereas the formula
  `2√k` and the denominator `(k - 1)^{1/2}` match `l = 1`.
-/

public section

namespace Papers.arxiv_2210_08337

open Filter SimpleGraph
open scoped Asymptotics Topology

/-! ### 1. Quotient Approximations and Single-Variable Asymptotics -/

section SingleVariableAsymptotics

private lemma rpow_sub_natCast_div {x : ℝ} (hx : 0 < x) (l j : ℕ) :
    x ^ (((l : ℝ) - 1 / 2) - (j : ℝ)) / x ^ ((l : ℝ) - 1 / 2) = (x ^ j)⁻¹ := by
  have hD : 0 < x ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_sub hx, div_div, mul_comm, ← div_div, div_self hD.ne', one_div,
    Real.rpow_natCast]

private lemma rpow_half_div {x : ℝ} (hx : 0 < x) {l : ℕ} (hl : 1 ≤ l) :
    x ^ ((1 : ℝ) / 2) / x ^ ((l : ℝ) - 1 / 2) = (x ^ (l - 1))⁻¹ := by
  have hexp : (1 : ℝ) / 2 = ((l : ℝ) - 1 / 2) - ((l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl, Nat.cast_one]
    ring
  have hnum : x ^ ((1 : ℝ) / 2) = x ^ (((l : ℝ) - 1 / 2) - ((l - 1 : ℕ) : ℝ)) :=
    congrArg (x ^ ·) hexp
  rw [hnum]
  exact rpow_sub_natCast_div hx l (l - 1)

private lemma dendrimer_sum_div {x : ℝ} (hx : 0 < x) {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    ((∑ j ∈ Finset.range l,
        dendrimerEnergyCoeff j * x ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) +
      c * x ^ ((1 : ℝ) / 2)) / x ^ ((l : ℝ) - 1 / 2) =
      (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (x ^ j)⁻¹) + c * (x ^ (l - 1))⁻¹ := by
  rw [add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, rpow_sub_natCast_div hx l j]
  · rw [mul_div_assoc, rpow_half_div hx hl]

private lemma k_sub_one_pos {k : ℕ} (hk : 3 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma two_le_k_sub_one {k : ℕ} (hk : 3 ≤ k) : (2 : ℝ) ≤ (k : ℝ) - 1 := by
  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Upper quotient approximation for any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and
internal degree `3 ≤ k`. -/
theorem energy_of_isDendrimer_div_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) <
      (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) +
        2 * (((k : ℝ) - 1) ^ (l - 1))⁻¹ := by
  have hx : (0 : ℝ) < (k : ℝ) - 1 := k_sub_one_pos hk
  have hD : 0 < ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hx _
  calc G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2)
      < ((∑ j ∈ Finset.range l,
            dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) +
          2 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2)) / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) :=
        div_lt_div_of_pos_right (energy_of_isDendrimer_lt hG hl hk hden) hD
    _ = (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) +
          2 * (((k : ℝ) - 1) ^ (l - 1))⁻¹ :=
        dendrimer_sum_div hx hl 2

/-- Upper quotient approximation for the canonical dendrimer `dendrimer l k _` when
`1 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_div_lt {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    (dendrimer l k (by omega)).energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) <
      (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) +
        2 * (((k : ℝ) - 1) ^ (l - 1))⁻¹ :=
  energy_of_isDendrimer_div_lt (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Lower quotient approximation for any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and
internal degree `3 ≤ k`. -/
theorem energy_of_isDendrimer_div_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) -
        2.4 * (((k : ℝ) - 1) ^ (l - 1))⁻¹ <
      G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  have hx : (0 : ℝ) < (k : ℝ) - 1 := k_sub_one_pos hk
  have hD : 0 < ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hx _
  calc (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) -
        2.4 * (((k : ℝ) - 1) ^ (l - 1))⁻¹
      = ((∑ j ∈ Finset.range l,
            dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) +
          (-2.4) * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2)) / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
        rw [dendrimer_sum_div hx hl (-2.4)]
        ring
    _ < G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
        refine div_lt_div_of_pos_right ?_ hD
        linarith [energy_of_isDendrimer_gt hG hl hk hden]

/-- Lower quotient approximation for the canonical dendrimer `dendrimer l k _` when
`1 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_div_gt {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) -
        2.4 * (((k : ℝ) - 1) ^ (l - 1))⁻¹ <
      (dendrimer l k (by omega)).energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) :=
  energy_of_isDendrimer_div_gt (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

private lemma tendsto_inv_sub_one_pow_atTop {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) - 1) ^ j)⁻¹) atTop (𝓝 0) := by
  have hsub : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  have hpow : Tendsto (fun k : ℕ ↦ (((k : ℝ) - 1)⁻¹) ^ j) atTop (𝓝 ((0 : ℝ) ^ j)) :=
    hinv.pow j
  rw [zero_pow (by omega : j ≠ 0)] at hpow
  simpa only [inv_pow] using hpow

/-- For any fixed height `l ≥ 1`, the scaled graph energy
`(dendrimer l k _).energy / (k - 1)^(l - 1/2)` converges to `2` as `k → ∞`. -/
theorem tendsto_energy_dendrimer_div_atTop_k (l : ℕ) (hl : 1 ≤ l) :
    Tendsto
      (fun k : ℕ ↦
        (if hk : 2 ≤ k then (dendrimer l k hk).energy else 0) /
          ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2))
      atTop (𝓝 2) := by
  obtain rfl | hl2 : l = 1 ∨ 2 ≤ l := by omega
  · have hlim : Tendsto (fun k : ℕ ↦ 2 * √((k : ℝ) / ((k : ℝ) - 1))) atTop (𝓝 2) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) - 1)) atTop (𝓝 1) := by
        simpa only [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).const_mul 2
      simpa [Real.sqrt_one] using hsqrt
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hexp : ((1 : ℕ) : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
    simp only [hk, ↓reduceDIte]
    rw [energy_dendrimer_height_one hk, hexp, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (Nat.cast_nonneg k)]
    ring
  · have hsum_lim :
        Tendsto
          (fun k : ℕ ↦
            ∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹)
          atTop (𝓝 2) := by
      have hterm :
          ∀ j ∈ Finset.range l,
            Tendsto (fun k : ℕ ↦ dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹)
              atTop (𝓝 (if j = 0 then 2 else 0)) := by
        intro j _
        rcases eq_or_ne j 0 with rfl | hj0
        · simp only [pow_zero, inv_one, mul_one, ↓reduceIte]
          rw [dendrimerEnergyCoeff_zero]
          exact tendsto_const_nhds
        · simp only [hj0, ↓reduceIte]
          simpa only [mul_zero] using
            (tendsto_inv_sub_one_pow_atTop (Nat.pos_of_ne_zero hj0)).const_mul
              (dendrimerEnergyCoeff j)
      have hsum := tendsto_finsetSum (Finset.range l) hterm
      have hval : (∑ j ∈ Finset.range l, if j = 0 then (2 : ℝ) else 0) = 2 := by
        rw [Finset.sum_ite_eq']
        simp [show 0 ∈ Finset.range l from Finset.mem_range.mpr (by omega)]
      rwa [hval] at hsum
    have hrem : Tendsto (fun k : ℕ ↦ (((k : ℝ) - 1) ^ (l - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_sub_one_pow_atTop (by omega : 1 ≤ l - 1)
    have hlow :
        Tendsto
          (fun k : ℕ ↦
            (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) -
              2.4 * (((k : ℝ) - 1) ^ (l - 1))⁻¹)
          atTop (𝓝 2) := by
      simpa using hsum_lim.sub (hrem.const_mul 2.4)
    have hhi :
        Tendsto
          (fun k : ℕ ↦
            (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) +
              2 * (((k : ℝ) - 1) ^ (l - 1))⁻¹)
          atTop (𝓝 2) := by
      simpa using hsum_lim.add (hrem.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with k hk
      simp only [show 2 ≤ k by omega, ↓reduceDIte]
      exact (energy_dendrimer_div_gt hl hk).le
    · filter_upwards [eventually_ge_atTop 3] with k hk
      simp only [show 2 ≤ k by omega, ↓reduceDIte]
      exact (energy_dendrimer_div_lt hl hk).le

/-- For any fixed height `l ≥ 1`, `(dendrimer l k _).energy ~ 2 * (k - 1)^(l - 1/2)` as `k → ∞`.
-/
theorem isEquivalent_energy_dendrimer_atTop_k (l : ℕ) (hl : 1 ≤ l) :
    (fun k : ℕ ↦ if hk : 2 ≤ k then (dendrimer l k hk).energy else 0) ~[atTop]
      fun k : ℕ ↦ 2 * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := (tendsto_energy_dendrimer_div_atTop_k l hl).div_const 2
  rw [div_self two_ne_zero] at hdiv
  refine hdiv.congr fun k ↦ ?_
  dsimp only [Pi.div_apply]
  ring

/-- For any fixed height `l ≥ 1` and any real sequence `E : ℕ → ℝ` matching `G.energy` for `2 ≤ k`
on arbitrary finite dendrimers `(G, hG, o)` of height `l` and internal degree `k`,
`E k / (k - 1)^(l - 1/2) → 2` as `k → ∞`. -/
theorem tendsto_energy_of_isDendrimer_div_atTop_k {l : ℕ} (hl : 1 ≤ l)
    {V : ∀ k : ℕ, 2 ≤ k → Type*} [∀ k hk, Fintype (V k hk)] [∀ k hk, DecidableEq (V k hk)]
    {G : ∀ k (hk : 2 ≤ k), SimpleGraph (V k hk)} [∀ k hk, DecidableRel (G k hk).Adj]
    (hG : ∀ k (hk : 2 ≤ k), (G k hk).IsTree) (o : ∀ k (hk : 2 ≤ k), V k hk)
    (hden : ∀ k (hk : 2 ≤ k), IsDendrimer (hG k hk) (o k hk) l k)
    (E : ℕ → ℝ) (hE : ∀ k (hk : 2 ≤ k), E k = (G k hk).energy) :
    Tendsto (fun k : ℕ ↦ E k / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2)) atTop (𝓝 2) := by
  refine (tendsto_energy_dendrimer_div_atTop_k l hl).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨e⟩ := nonempty_iso_dendrimer_of_isDendrimer hk (hden k hk)
  simp only [hk, ↓reduceDIte, hE k hk, e.energy_eq]

/-- For any fixed height `l ≥ 1` and any real sequence `E : ℕ → ℝ` matching `G.energy` for `2 ≤ k`
on arbitrary finite dendrimers `(G, hG, o)` of height `l` and internal degree `k`,
`E k ~ 2 * (k - 1)^(l - 1/2)` as `k → ∞`. -/
theorem isEquivalent_energy_of_isDendrimer_atTop_k {l : ℕ} (hl : 1 ≤ l)
    {V : ∀ k : ℕ, 2 ≤ k → Type*} [∀ k hk, Fintype (V k hk)] [∀ k hk, DecidableEq (V k hk)]
    {G : ∀ k (hk : 2 ≤ k), SimpleGraph (V k hk)} [∀ k hk, DecidableRel (G k hk).Adj]
    (hG : ∀ k (hk : 2 ≤ k), (G k hk).IsTree) (o : ∀ k (hk : 2 ≤ k), V k hk)
    (hden : ∀ k (hk : 2 ≤ k), IsDendrimer (hG k hk) (o k hk) l k)
    (E : ℕ → ℝ) (hE : ∀ k (hk : 2 ≤ k), E k = (G k hk).energy) :
    E ~[atTop] fun k : ℕ ↦ 2 * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := (tendsto_energy_of_isDendrimer_div_atTop_k hl hG o hden E hE).div_const 2
  rw [div_self two_ne_zero] at hdiv
  refine hdiv.congr fun k ↦ ?_
  dsimp only [Pi.div_apply]
  ring

/-- For any fixed internal degree `k ≥ 3`, the scaled graph energy
`(dendrimer l k _).energy / (k - 1)^(l - 1/2)` converges to `dendrimerAsympConst k` as
`l → ∞`. -/
theorem tendsto_energy_dendrimer_div_atTop_l {k : ℕ} (hk : 3 ≤ k) :
    Tendsto
      (fun l : ℕ ↦ (dendrimer l k (by omega)).energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2))
      atTop (𝓝 (dendrimerAsympConst k)) := by
  have hx : (0 : ℝ) < (k : ℝ) - 1 := k_sub_one_pos hk
  have hx2 : (2 : ℝ) ≤ (k : ℝ) - 1 := two_le_k_sub_one hk
  have hsum :
      Tendsto
        (fun l : ℕ ↦
          ∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹)
        atTop (𝓝 (dendrimerAsympConst k)) := by
    rw [dendrimerAsympConst_def]
    exact (summable_dendrimerAsympConst hk).hasSum.tendsto_sum_nat
  have hpow0 : Tendsto (fun l : ℕ ↦ (((k : ℝ) - 1) ^ l)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((k : ℝ) - 1)⁻¹) (by positivity)
      ((inv_lt_one_iff₀).mpr (Or.inr (by linarith)))
    simpa only [inv_pow] using h
  have hrem : Tendsto (fun l : ℕ ↦ (((k : ℝ) - 1) ^ (l - 1))⁻¹) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simpa [Nat.add_sub_cancel] using hpow0
  have hlow :
      Tendsto
        (fun l : ℕ ↦
          (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) -
            2.4 * (((k : ℝ) - 1) ^ (l - 1))⁻¹)
        atTop (𝓝 (dendrimerAsympConst k)) := by
    simpa using hsum.sub (hrem.const_mul 2.4)
  have hhi :
      Tendsto
        (fun l : ℕ ↦
          (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) +
            2 * (((k : ℝ) - 1) ^ (l - 1))⁻¹)
        atTop (𝓝 (dendrimerAsympConst k)) := by
    simpa using hsum.add (hrem.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (energy_dendrimer_div_gt hl hk).le
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (energy_dendrimer_div_lt hl hk).le

/-- For any fixed internal degree `k ≥ 3`,
`(dendrimer l k _).energy ~ dendrimerAsympConst k * (k - 1)^(l - 1/2)` as `l → ∞`. -/
theorem isEquivalent_energy_dendrimer_atTop_l {k : ℕ} (hk : 3 ≤ k) :
    (fun l : ℕ ↦ (dendrimer l k (by omega)).energy) ~[atTop]
      fun l : ℕ ↦ dendrimerAsympConst k * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hpos := dendrimerAsympConst_pos hk
  have hdiv := (tendsto_energy_dendrimer_div_atTop_l hk).div_const (dendrimerAsympConst k)
  rw [div_self hpos.ne'] at hdiv
  refine hdiv.congr fun l ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_mul_eq_div_div_swap]

/-- For any fixed internal degree `k ≥ 3` and any real sequence `E : ℕ → ℝ` matching `G.energy`
on arbitrary finite dendrimers `(G, hG, o)` of height `l` and internal degree `k`,
`E l / (k - 1)^(l - 1/2) → dendrimerAsympConst k` as `l → ∞`. -/
theorem tendsto_energy_of_isDendrimer_div_atTop_l {k : ℕ} (hk : 3 ≤ k)
    {V : ℕ → Type*} [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)]
    {G : ∀ l, SimpleGraph (V l)} [∀ l, DecidableRel (G l).Adj]
    (hG : ∀ l, (G l).IsTree) (o : ∀ l, V l)
    (hden : ∀ l, IsDendrimer (hG l) (o l) l k)
    (E : ℕ → ℝ) (hE : ∀ l, E l = (G l).energy) :
    Tendsto (fun l : ℕ ↦ E l / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2)) atTop
      (𝓝 (dendrimerAsympConst k)) := by
  refine (tendsto_energy_dendrimer_div_atTop_l hk).congr fun l ↦ ?_
  obtain ⟨e⟩ := nonempty_iso_dendrimer_of_isDendrimer (by omega) (hden l)
  rw [hE l, e.energy_eq]

/-- For any fixed internal degree `k ≥ 3` and any real sequence `E : ℕ → ℝ` matching `G.energy`
on arbitrary finite dendrimers `(G, hG, o)` of height `l` and internal degree `k`,
`E l ~ dendrimerAsympConst k * (k - 1)^(l - 1/2)` as `l → ∞`. -/
theorem isEquivalent_energy_of_isDendrimer_atTop_l {k : ℕ} (hk : 3 ≤ k)
    {V : ℕ → Type*} [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)]
    {G : ∀ l, SimpleGraph (V l)} [∀ l, DecidableRel (G l).Adj]
    (hG : ∀ l, (G l).IsTree) (o : ∀ l, V l)
    (hden : ∀ l, IsDendrimer (hG l) (o l) l k)
    (E : ℕ → ℝ) (hE : ∀ l, E l = (G l).energy) :
    E ~[atTop] fun l : ℕ ↦ dendrimerAsympConst k * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hpos := dendrimerAsympConst_pos hk
  have hdiv := (tendsto_energy_of_isDendrimer_div_atTop_l hk hG o hden E hE).div_const
    (dendrimerAsympConst k)
  rw [div_self hpos.ne'] at hdiv
  refine hdiv.congr fun l ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_mul_eq_div_div_swap]

/-- Combined single-variable asymptotic behavior for canonical dendrimers: for fixed `l ≥ 1`,
`(dendrimer l k _).energy ~ 2 * (k - 1)^(l - 1/2)` as `k → ∞`; for fixed `k ≥ 3`,
`dendrimerAsympConst k` is the strictly positive sum of a summable series and
`(dendrimer l k _).energy ~ dendrimerAsympConst k * (k - 1)^(l - 1/2)` as `l → ∞`. -/
theorem asymptotic_behavior :
    (∀ l : ℕ, 1 ≤ l →
      (fun k : ℕ ↦ if hk : 2 ≤ k then (dendrimer l k hk).energy else 0) ~[atTop]
        fun k : ℕ ↦ 2 * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2)) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k),
      Summable (fun j : ℕ ↦ dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹) ∧
        0 < dendrimerAsympConst k ∧
        (fun l : ℕ ↦ (dendrimer l k (by omega)).energy) ~[atTop]
          fun l : ℕ ↦ dendrimerAsympConst k * ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2)) :=
  ⟨fun l hl ↦ isEquivalent_energy_dendrimer_atTop_k l hl,
    fun _ hk ↦ ⟨summable_dendrimerAsympConst hk, dendrimerAsympConst_pos hk,
      isEquivalent_energy_dendrimer_atTop_l hk⟩⟩

end SingleVariableAsymptotics

/-! ### 2. Sharp Energy Bounds for `l ≥ 2` and `k ≥ 3` -/

section SharpBounds

private lemma two_mul_sqrt_five_gt_four_point_four : (4.4 : ℝ) < 2 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

private lemma sum_range_three_dendrimerEnergyCoeff (r : ℝ) :
    (∑ j ∈ Finset.range 3, dendrimerEnergyCoeff j * (r ^ j)⁻¹) =
      2 + 2 * √2 * r⁻¹ + (2 * √5 - 2) * (r ^ 2)⁻¹ := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    dendrimerEnergyCoeff_zero, dendrimerEnergyCoeff_one,
    dendrimerEnergyCoeff_two]
  norm_num

private lemma lt_best_div_of_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 4 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) <
      2 + (0.5 + √2 + √3 + √5) / ((k : ℝ) - 1) := by
  set r : ℝ := (k : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ r := two_le_k_sub_one hk
  have hr_pos : 0 < r := by linarith
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hdiv := energy_of_isDendrimer_div_lt hG (by omega : 1 ≤ l) hk hden
  change G.energy / r ^ ((l : ℝ) - 1 / 2) <
    (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (r ^ j)⁻¹) +
      2 * (r ^ (l - 1))⁻¹ at hdiv
  have hsplit :
      (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (r ^ j)⁻¹) =
        (∑ j ∈ Finset.range 3, dendrimerEnergyCoeff j * (r ^ j)⁻¹) +
          ∑ j ∈ Finset.Ico 3 l, dendrimerEnergyCoeff j * (r ^ j)⁻¹ := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ l)]
  have htail_le :
      (∑ j ∈ Finset.Ico 3 l, dendrimerEnergyCoeff j * (r ^ j)⁻¹) ≤
        dendrimerEnergyCoeff 3 * ∑ j ∈ Finset.Ico 3 l, (r⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [inv_pow]
    exact mul_le_mul_of_nonneg_right (dendrimerEnergyCoeff_le_three hj3) (by positivity)
  have hgeom :
      (∑ j ∈ Finset.Ico 3 l, (r⁻¹) ^ j) ≤ (r ^ 2 * (r - 1))⁻¹ := by
    have hrinv_ne : r⁻¹ ≠ 1 := (inv_lt_one_iff₀.mpr (Or.inr (by linarith))).ne
    rw [geom_sum_Ico' hrinv_ne (by omega : 3 ≤ l)]
    have hnum : (r⁻¹) ^ 3 - (r⁻¹) ^ l ≤ (r⁻¹) ^ 3 := by
      have : 0 ≤ (r⁻¹) ^ l := by positivity
      linarith
    have hden_pos : 0 < 1 - r⁻¹ := by
      have : r⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr (by linarith))
      linarith
    calc ((r⁻¹) ^ 3 - (r⁻¹) ^ l) / (1 - r⁻¹)
        ≤ (r⁻¹) ^ 3 / (1 - r⁻¹) := div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (r ^ 2 * (r - 1))⁻¹ := by
          have hr1_ne : r - 1 ≠ 0 := by linarith
          field_simp
  have htail_bound :
      (∑ j ∈ Finset.Ico 3 l, dendrimerEnergyCoeff j * (r ^ j)⁻¹) ≤
        (1 - √2 + √3) * r⁻¹ := by
    have h3_nonneg : 0 ≤ dendrimerEnergyCoeff 3 := (dendrimerEnergyCoeff_pos 3).le
    have hprod : 2 * r ≤ r ^ 2 * (r - 1) := by
      nlinarith [sq_nonneg (r - 2)]
    have hinv_le : (r ^ 2 * (r - 1))⁻¹ ≤ (1 / 2) * r⁻¹ := by
      calc (r ^ 2 * (r - 1))⁻¹ ≤ (2 * r)⁻¹ :=
            inv_anti₀ (by positivity) hprod
        _ = (1 / 2) * r⁻¹ := by rw [mul_inv, inv_eq_one_div]
    have hstep := htail_le.trans (mul_le_mul_of_nonneg_left (hgeom.trans hinv_le) h3_nonneg)
    rw [dendrimerEnergyCoeff_three] at hstep
    linarith [hstep]
  have hsq_bound : (2 * √5 - 2) * (r ^ 2)⁻¹ ≤ (√5 - 1) * r⁻¹ := by
    have hpos5 : 0 ≤ 2 * √5 - 2 := by linarith [two_mul_sqrt_five_gt_four_point_four]
    have hinv2 : (r ^ 2)⁻¹ ≤ (1 / 2) * r⁻¹ := by
      calc (r ^ 2)⁻¹ ≤ (2 * r)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        _ = (1 / 2) * r⁻¹ := by rw [mul_inv, inv_eq_one_div]
    calc (2 * √5 - 2) * (r ^ 2)⁻¹ ≤ (2 * √5 - 2) * ((1 / 2) * r⁻¹) :=
          mul_le_mul_of_nonneg_left hinv2 hpos5
      _ = (√5 - 1) * r⁻¹ := by ring
  have hrem_bound : 2 * (r ^ (l - 1))⁻¹ ≤ 0.5 * r⁻¹ := by
    have hpow_le : r ^ 3 ≤ r ^ (l - 1) :=
      pow_le_pow_right₀ (by linarith : 1 ≤ r) (by omega : 3 ≤ l - 1)
    have h4r : 4 * r ≤ r ^ 3 := by
      have : 4 ≤ r ^ 2 := by nlinarith
      nlinarith
    have hinv3 : (r ^ (l - 1))⁻¹ ≤ (1 / 4) * r⁻¹ := by
      calc (r ^ (l - 1))⁻¹ ≤ (r ^ 3)⁻¹ := inv_anti₀ (by positivity) hpow_le
        _ ≤ (4 * r)⁻¹ := inv_anti₀ (by positivity) h4r
        _ = (1 / 4) * r⁻¹ := by rw [mul_inv, inv_eq_one_div]
    linarith
  rw [hsplit, sum_range_three_dendrimerEnergyCoeff] at hdiv
  change G.energy / r ^ ((l : ℝ) - 1 / 2) < 2 + (0.5 + √2 + √3 + √5) / r
  rw [div_eq_mul_inv (0.5 + √2 + √3 + √5)]
  linarith

/-- Sharp upper bound for any finite dendrimer `(G, hG, o)` with `2 ≤ l` and `3 ≤ k`:
`G.energy < (k - 1)^(l - 1/2) * (2 + (0.5 + √2 + √3 + √5) / (k - 1))`. -/
theorem energy_of_isDendrimer_lt_best {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 2 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy <
      ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) * (2 + (0.5 + √2 + √3 + √5) / ((k : ℝ) - 1)) := by
  set r : ℝ := (k : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ r := two_le_k_sub_one hk
  have hr_pos : 0 < r := by linarith
  have hD : 0 < r ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hr_pos _
  rcases show l = 2 ∨ l = 3 ∨ 4 ≤ l by omega with rfl | rfl | hl4
  · rw [energy_of_isDendrimer_height_two hG (by omega) hden]
    have hexp : ((2 : ℕ) : ℝ) - 1 / 2 = (3 : ℝ) / 2 := by norm_num
    have hD_eq : r ^ ((3 : ℝ) / 2) = r * √r := by
      calc r ^ ((3 : ℝ) / 2) = r ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = r ^ (1 : ℝ) * r ^ (1 / 2 : ℝ) := Real.rpow_add hr_pos _ _
        _ = r * √r := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hexp, hD_eq]
    have h12 : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h13 : (1 : ℝ) < √3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h25 : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    set C : ℝ := 0.5 + √2 + √3 + √5
    have hC : 4.5 < C := by simp only [C]; linarith
    have hC2 : 20.25 < C ^ 2 := by nlinarith
    have hsq_lt : (2 * √(2 * (k : ℝ) - 1)) ^ 2 < (C * √r) ^ 2 := by
      have hk_eq : 2 * (k : ℝ) - 1 = 2 * r + 1 := by simp only [r]; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hr_pos.le, hk_eq]
      nlinarith
    have hsqrt_lt : 2 * √(2 * (k : ℝ) - 1) < C * √r := by
      have hnonneg1 : 0 ≤ 2 * √(2 * (k : ℝ) - 1) := by positivity
      have hnonneg2 : 0 ≤ C * √r := by positivity
      nlinarith
    have hrhs : r * √r * (2 + C / r) = 2 * (r * √r) + C * √r := by
      calc r * √r * (2 + C / r) = 2 * (r * √r) + C * √r * (r / r) := by ring
        _ = 2 * (r * √r) + C * √r := by rw [div_self hr_pos.ne', mul_one]
    change 2 * (r * √r) + 2 * √(2 * (k : ℝ) - 1) < r * √r * (2 + C / r)
    linarith [hrhs]
  · refine (div_lt_iff₀' hD).mp ?_
    have hdiv := energy_of_isDendrimer_div_lt hG (by omega : 1 ≤ 3) hk hden
    change G.energy / r ^ (((3 : ℕ) : ℝ) - 1 / 2) <
      (∑ j ∈ Finset.range 3, dendrimerEnergyCoeff j * (r ^ j)⁻¹) +
        2 * (r ^ (3 - 1))⁻¹ at hdiv
    rw [sum_range_three_dendrimerEnergyCoeff] at hdiv
    have hsimp : 2 + 2 * √2 * r⁻¹ + (2 * √5 - 2) * (r ^ 2)⁻¹ + 2 * (r ^ (3 - 1))⁻¹ =
        2 + 2 * √2 * r⁻¹ + 2 * √5 * (r ^ 2)⁻¹ := by
      norm_num
      ring
    have hinv2 : 2 * √5 * (r ^ 2)⁻¹ ≤ √5 * r⁻¹ := by
      have hle : (r ^ 2)⁻¹ ≤ (1 / 2) * r⁻¹ := by
        calc (r ^ 2)⁻¹ ≤ (2 * r)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
          _ = (1 / 2) * r⁻¹ := by rw [mul_inv, inv_eq_one_div]
      calc 2 * √5 * (r ^ 2)⁻¹ ≤ 2 * √5 * ((1 / 2) * r⁻¹) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = √5 * r⁻¹ := by ring
    have h23 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hcoeff : (2 * √2 + √5) * r⁻¹ < (0.5 + √2 + √3 + √5) * r⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hr_pos)
    change G.energy / r ^ (((3 : ℕ) : ℝ) - 1 / 2) < 2 + (0.5 + √2 + √3 + √5) / r
    rw [div_eq_mul_inv (0.5 + √2 + √3 + √5)]
    linarith
  · exact (div_lt_iff₀' hD).mp (lt_best_div_of_ge_four hG hl4 hk hden)

/-- Sharp upper bound for the canonical dendrimer `dendrimer l k _` with `2 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_lt_best {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    (dendrimer l k (by omega)).energy <
      ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) * (2 + (0.5 + √2 + √3 + √5) / ((k : ℝ) - 1)) :=
  energy_of_isDendrimer_lt_best (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Sharp lower bound for any finite dendrimer `(G, hG, o)` with `2 ≤ l` and `3 ≤ k`:
`(k - 1)^(l - 1/2) * (2 + 2 * √2 / (k - 1)) < G.energy`. -/
theorem energy_of_isDendrimer_gt_best {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 2 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) * (2 + 2 * √2 / ((k : ℝ) - 1)) < G.energy := by
  set r : ℝ := (k : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ r := two_le_k_sub_one hk
  have hr_pos : 0 < r := by linarith
  have hD : 0 < r ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hr_pos _
  rcases show l = 2 ∨ 3 ≤ l by omega with rfl | hl3
  · rw [energy_of_isDendrimer_height_two hG (by omega) hden]
    have hexp : ((2 : ℕ) : ℝ) - 1 / 2 = (3 : ℝ) / 2 := by norm_num
    have hD_eq : r ^ ((3 : ℝ) / 2) = r * √r := by
      calc r ^ ((3 : ℝ) / 2) = r ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = r ^ (1 : ℝ) * r ^ (1 / 2 : ℝ) := Real.rpow_add hr_pos _ _
        _ = r * √r := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hexp, hD_eq]
    have hlhs : r * √r * (2 + 2 * √2 / r) = 2 * (r * √r) + 2 * √(2 * r) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc r * √r * (2 + 2 * √2 / r) = 2 * (r * √r) + 2 * (√2 * √r) * (r / r) := by ring
        _ = 2 * (r * √r) + 2 * (√2 * √r) := by rw [div_self hr_pos.ne', mul_one]
    have hlt_sqrt : √(2 * r) < √(2 * (k : ℝ) - 1) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      simp only [r]
      linarith
    change r * √r * (2 + 2 * √2 / r) < 2 * (r * √r) + 2 * √(2 * (k : ℝ) - 1)
    linarith [hlhs, hlt_sqrt]
  · refine (lt_div_iff₀' hD).mp ?_
    have hdiv := energy_of_isDendrimer_div_gt hG (by omega : 1 ≤ l) hk hden
    change (∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (r ^ j)⁻¹) -
        2.4 * (r ^ (l - 1))⁻¹ < G.energy / r ^ ((l : ℝ) - 1 / 2) at hdiv
    have hsum_ge :
        (∑ j ∈ Finset.range 3, dendrimerEnergyCoeff j * (r ^ j)⁻¹) ≤
          ∑ j ∈ Finset.range l, dendrimerEnergyCoeff j * (r ^ j)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl3) fun j _ _ ↦
        mul_nonneg (dendrimerEnergyCoeff_pos j).le (by positivity)
    have hpow_le : r ^ 2 ≤ r ^ (l - 1) :=
      pow_le_pow_right₀ (by linarith : 1 ≤ r) (by omega : 2 ≤ l - 1)
    have hinv_le : (r ^ (l - 1))⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow_le
    rw [sum_range_three_dendrimerEnergyCoeff] at hsum_ge
    have h44 : 0 < (2 * √5 - 4.4) * (r ^ 2)⁻¹ :=
      mul_pos (sub_pos.mpr two_mul_sqrt_five_gt_four_point_four) (by positivity)
    change 2 + 2 * √2 / r < G.energy / r ^ ((l : ℝ) - 1 / 2)
    rw [div_eq_mul_inv (2 * √2)]
    linarith

/-- Sharp lower bound for the canonical dendrimer `dendrimer l k _` with `2 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_gt_best {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) * (2 + 2 * √2 / ((k : ℝ) - 1)) <
      (dendrimer l k (by omega)).energy :=
  energy_of_isDendrimer_gt_best (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

end SharpBounds

/-! ### 3. Uniform Bounds and Bivariate `Θ` Asymptotics -/

section UniformBoundsAndTheta

/-- Uniform strict lower ratio bound `2 < G.energy / (k - 1)^(l - 1/2)` for any finite dendrimer
`(G, hG, o)` with `1 ≤ l` and `3 ≤ k`. -/
theorem two_lt_energy_of_isDendrimer_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    2 < G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := by
  have hx : (0 : ℝ) < (k : ℝ) - 1 := k_sub_one_pos hk
  have hD : 0 < ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hx _
  obtain rfl | hl2 : l = 1 ∨ 2 ≤ l := by omega
  · rw [energy_of_isDendrimer_height_one hG (by omega) hden]
    have hexp : ((1 : ℕ) : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    refine (lt_div_iff₀ (Real.sqrt_pos.mpr hx)).mpr ?_
    have hsq : √((k : ℝ) - 1) < √(k : ℝ) := Real.sqrt_lt_sqrt hx.le (by linarith)
    linarith
  · have hgt := (lt_div_iff₀' hD).mpr (energy_of_isDendrimer_gt_best hG hl2 hk hden)
    have hpos : 0 < 2 * √2 / ((k : ℝ) - 1) := by positivity
    linarith

/-- Uniform strict lower ratio bound `2 < (dendrimer l k _).energy / (k - 1)^(l - 1/2)` for all
`1 ≤ l` and `3 ≤ k`. -/
theorem two_lt_energy_dendrimer_div {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    2 < (dendrimer l k (by omega)).energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) :=
  two_lt_energy_of_isDendrimer_div (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Uniform strict upper ratio bound `G.energy / (k - 1)^(l - 1/2) < (4.5 + √2 + √3 + √5) / 2`
for any finite dendrimer `(G, hG, o)` with `1 ≤ l` and `3 ≤ k`. -/
theorem energy_of_isDendrimer_div_lt_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) < (4.5 + √2 + √3 + √5) / 2 := by
  have hx : (0 : ℝ) < (k : ℝ) - 1 := k_sub_one_pos hk
  have hD : 0 < ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hx _
  obtain rfl | hl2 : l = 1 ∨ 2 ≤ l := by omega
  · rw [energy_of_isDendrimer_height_one hG (by omega) hden]
    have hexp : ((1 : ℕ) : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h6 : 2 * √(k : ℝ) ≤ √6 * √((k : ℝ) - 1) := by
      have hsq : (2 * √(k : ℝ)) ^ 2 ≤ (√6 * √((k : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hx.le]
        linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have h6_div : 2 * √(k : ℝ) / √((k : ℝ) - 1) ≤ √6 :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mpr h6
    have hsqrt6 : √6 < 2.5 := by
      have hsq : √6 ^ 2 < (2.5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 6]
    have h12 : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hconst : (2.5 : ℝ) < (4.5 + √2 + √3 + √5) / 2 := by
      linarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 5]
    linarith
  · have hlt := (div_lt_iff₀' hD).mpr (energy_of_isDendrimer_lt_best hG hl2 hk hden)
    have hx2 : (2 : ℝ) ≤ (k : ℝ) - 1 := two_le_k_sub_one hk
    have hpos : 0 ≤ 0.5 + √2 + √3 + √5 := by positivity
    have hdiv : (0.5 + √2 + √3 + √5) / ((k : ℝ) - 1) ≤ (0.5 + √2 + √3 + √5) / 2 :=
      div_le_div_of_nonneg_left hpos (by norm_num) hx2
    linarith

/-- Uniform strict upper ratio bound
`(dendrimer l k _).energy / (k - 1)^(l - 1/2) < (4.5 + √2 + √3 + √5) / 2` for all `1 ≤ l` and
`3 ≤ k`. -/
theorem energy_dendrimer_div_lt_const {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    (dendrimer l k (by omega)).energy / ((k : ℝ) - 1) ^ ((l : ℝ) - 1 / 2) <
      (4.5 + √2 + √3 + √5) / 2 :=
  energy_of_isDendrimer_div_lt_const (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Bivariate asymptotic `Θ` bound for canonical dendrimer graph energy along
`Filter.atTop ×ˢ Filter.atTop`:
`E(d(l, k)) = Θ((k - 1)^(l - 1/2))` as `(l, k) → ∞`. -/
theorem isTheta_energy_dendrimer :
    (fun p : ℕ × ℕ ↦
        if hp : 1 ≤ p.1 ∧ 3 ≤ p.2 then (dendrimer p.1 p.2 (by omega)).energy else 0)
      =Θ[atTop ×ˢ atTop]
      fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - 1) ^ ((p.1 : ℝ) - 1 / 2) := by
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 ∧ 3 ≤ p.2 :=
    (eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 3)
  refine ⟨Asymptotics.IsBigO.of_bound ((4.5 + √2 + √3 + √5) / 2) ?_,
      Asymptotics.IsBigO.of_bound (1 / 2) ?_⟩
  · filter_upwards [hev] with p hp
    have hD : 0 < ((p.2 : ℝ) - 1) ^ ((p.1 : ℝ) - 1 / 2) :=
      Real.rpow_pos_of_pos (k_sub_one_pos hp.2) _
    have hE : 0 ≤ (dendrimer p.1 p.2 (by omega)).energy := energy_nonneg _
    have hlt := (div_lt_iff₀ hD).mp (energy_dendrimer_div_lt_const hp.1 hp.2)
    simp only [hp.1, hp.2, and_self, ↓reduceDIte, Real.norm_of_nonneg hE,
      Real.norm_of_nonneg hD.le]
    exact hlt.le
  · filter_upwards [hev] with p hp
    have hD : 0 < ((p.2 : ℝ) - 1) ^ ((p.1 : ℝ) - 1 / 2) :=
      Real.rpow_pos_of_pos (k_sub_one_pos hp.2) _
    have hE : 0 ≤ (dendrimer p.1 p.2 (by omega)).energy := energy_nonneg _
    have hgt := (lt_div_iff₀ hD).mp (two_lt_energy_dendrimer_div hp.1 hp.2)
    simp only [hp.1, hp.2, and_self, ↓reduceDIte, Real.norm_of_nonneg hD.le,
      Real.norm_of_nonneg hE]
    linarith

end UniformBoundsAndTheta

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section AsymptoticWitnesses

/-- Joint intended-domain witness at `(l, k) = (2, 3)`: `dendrimer 2 3 _` satisfies
`IsDendrimer`, both strict inequalities of the sharp `l ≥ 2, k ≥ 3` energy bounds, and both
strict inequalities of the uniform quotient bounds. -/
theorem dendrimer_two_three_best_bounds :
    IsDendrimer (dendrimer_isTree 2 3 (by omega)) (dendrimerRoot 2 3 (by omega)) 2 3 ∧
      (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 + √2) < (dendrimer 2 3 (by omega)).energy ∧
      (dendrimer 2 3 (by omega)).energy <
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 + (0.5 + √2 + √3 + √5) / 2) ∧
      2 < (dendrimer 2 3 (by omega)).energy / (2 : ℝ) ^ ((3 : ℝ) / 2) ∧
      (dendrimer 2 3 (by omega)).energy / (2 : ℝ) ^ ((3 : ℝ) / 2) <
        (4.5 + √2 + √3 + √5) / 2 := by
  have hgt := energy_dendrimer_gt_best (l := 2) (k := 3) (by omega) (by omega)
  have hlt := energy_dendrimer_lt_best (l := 2) (k := 3) (by omega) (by omega)
  have h2lt := two_lt_energy_dendrimer_div (l := 2) (k := 3) (by omega) (by omega)
  have hltc := energy_dendrimer_div_lt_const (l := 2) (k := 3) (by omega) (by omega)
  norm_num at hgt hlt h2lt hltc
  refine ⟨isDendrimer_dendrimer 2 3 (by omega), ?_, ?_, h2lt, ?_⟩
  · simpa [show (2 : ℝ) + 2 * √2 / 2 = 2 + √2 by ring] using hgt
  · simpa [show (1 / 2 : ℝ) = 0.5 by norm_num] using hlt
  · simpa [show (9 / 2 : ℝ) = 4.5 by norm_num] using hltc

/-- Joint intended-domain witness at `(l, k) = (3, 3)`: `dendrimer 3 3 _` satisfies
`IsDendrimer`, both strict inequalities of the sharp `l ≥ 2, k ≥ 3` energy bounds, summability of
the defining series of `dendrimerAsympConst 3`, and `0 < dendrimerAsympConst 3`. -/
theorem dendrimer_three_three_best_bounds :
    IsDendrimer (dendrimer_isTree 3 3 (by omega)) (dendrimerRoot 3 3 (by omega)) 3 3 ∧
      (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 + √2) < (dendrimer 3 3 (by omega)).energy ∧
      (dendrimer 3 3 (by omega)).energy <
        (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 + (0.5 + √2 + √3 + √5) / 2) ∧
      Summable (fun j : ℕ ↦ dendrimerEnergyCoeff j * (((3 : ℝ) - 1) ^ j)⁻¹) ∧
      0 < dendrimerAsympConst 3 := by
  have hgt := energy_dendrimer_gt_best (l := 3) (k := 3) (by omega) (by omega)
  have hlt := energy_dendrimer_lt_best (l := 3) (k := 3) (by omega) (by omega)
  norm_num at hgt hlt
  refine ⟨isDendrimer_dendrimer 3 3 (by omega), ?_, ?_,
    summable_dendrimerAsympConst (k := 3) (by omega),
    dendrimerAsympConst_pos (k := 3) (by omega)⟩
  · simpa [show (2 : ℝ) + 2 * √2 / 2 = 2 + √2 by ring] using hgt
  · simpa [show (1 / 2 : ℝ) = 0.5 by norm_num] using hlt

end AsymptoticWitnesses

end Papers.arxiv_2210_08337
