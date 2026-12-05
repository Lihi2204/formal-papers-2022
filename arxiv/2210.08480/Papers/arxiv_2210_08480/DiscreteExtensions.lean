module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.InfiniteVolume
public import Papers.arxiv_2210_08480.CapabilityFactors

import Mathlib.Topology.Algebra.Monoid

/-!
# Discrete Controllable Region Extensions (Sections 6.1 and 6.2)

This module formalizes Sections 6.1 and 6.2 (`\label{th:t22020105}`–`\label{th:t22020106}`,
`\label{eq:e220281}`–`\label{eq:e220291}`) of `arXiv:2210.08480v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Narrow controllable region volume (Theorem 5,
  `\label{eq:e220281}`–`\label{eq:e220287}`)**: `narrowAnalyticalVolumeSum`,
  `narrowAnalyticalVolumeSum_eq`, `abs_narrowAnalyticalVolumeSum_eq`,
  `volumeReal_singleInputNarrowRegion_eq`, `volumeReal_singleInputNarrowRegion_eq_signed`,
  `errata_thm5_sign_counterexample`, `narrowCircumscribedSideLength`,
  `errata_eq86_narrowSideLength_sign_counterexample`, `abs_upsilonZPow_stable_mul_phiFactor_eq`,
  `tendsto_upsilonZPow_div_stable_atTop`, and
  `tendsto_narrowAnalyticalVolumeSum_div_upsilonZPow_atTop`.
- **All-negative eigenvalues (Theorem 6,
  `\label{eq:e220288}`–`\label{eq:e220291}`)**: `negPaperPhiFactor`, `negPaperVolumeSum`,
  `negPaperVolumeSum_eq_of_neg_gt_neg_one`, `negPaperVolumeSum_eq_of_odd`,
  `volumeReal_singleInputReachableRegion_of_neg`,
  `volumeReal_singleInputControllabilityZonotope_of_neg`, and
  `errata_thm6_even_dim_counterexample`.

## Main declarations

- `Papers.arxiv_2210_08480.narrowAnalyticalVolumeSum`,
  `Papers.arxiv_2210_08480.narrowAnalyticalVolumeSum_eq`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputNarrowRegion_eq`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputNarrowRegion_eq_signed`,
  `Papers.arxiv_2210_08480.errata_thm5_sign_counterexample`,
  `Papers.arxiv_2210_08480.errata_eq86_narrowSideLength_sign_counterexample`: Theorem 5 and narrow
  capability factors (`\label{th:t22020105}`, `\label{eq:e220281}`–`\label{eq:e220287}`).
- `Papers.arxiv_2210_08480.abs_upsilonZPow_stable_mul_phiFactor_eq`,
  `Papers.arxiv_2210_08480.tendsto_upsilonZPow_div_stable_atTop`,
  `Papers.arxiv_2210_08480.tendsto_narrowAnalyticalVolumeSum_div_upsilonZPow_atTop`:
  asymptotic dominance of `P^-` in the narrow region.
- `Papers.arxiv_2210_08480.negPaperPhiFactor`, `Papers.arxiv_2210_08480.negPaperVolumeSum`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_of_neg`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputControllabilityZonotope_of_neg`,
  `Papers.arxiv_2210_08480.errata_thm6_even_dim_counterexample`: Theorem 6 for negative
  eigenvalues (`\label{th:t22020106}`, `\label{eq:e220288}`–`\label{eq:e220291}`).

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{th:t22020105}`, `\label{eq:e220281}`–`\label{eq:e220287}`:
  `narrowAnalyticalVolumeSum`, `narrowAnalyticalVolumeSum_eq`, `abs_narrowAnalyticalVolumeSum_eq`,
  `volumeReal_singleInputNarrowRegion_eq`, `volumeReal_singleInputNarrowRegion_eq_signed`,
  `errata_thm5_sign_counterexample`, `narrowCircumscribedSideLength`,
  `errata_eq86_narrowSideLength_sign_counterexample`, `abs_upsilonZPow_stable_mul_phiFactor_eq`,
  `tendsto_upsilonZPow_div_stable_atTop`, `tendsto_narrowAnalyticalVolumeSum_div_upsilonZPow_atTop`.
- `\label{th:t22020106}`, `\label{eq:e220288}`–`\label{eq:e220291}`:
  `negPaperPhiFactor`, `negPaperVolumeSum`, `negPaperVolumeSum_eq_of_neg_gt_neg_one`,
  `negPaperVolumeSum_eq_of_odd`, `volumeReal_singleInputReachableRegion_of_neg`,
  `volumeReal_singleInputControllabilityZonotope_of_neg`,
  `errata_thm6_even_dim_counterexample`.

## Formalization Notes

- **Theorem 5**: omits `(-1)^{n(n+1)/2}` and `|·|`
  around the narrow volume sum; for `n = 1, N = 1, A = [[2]], b = [1]`, `volume.real = 1` whereas
  the unguarded formula gives `-1 ≠ 1` (`errata_thm5_sign_counterexample`).
- **Narrow side length**: omits `|·|` on denominator `1 - λ_i` (with an
  unmatched `|` in the numerator), yielding `-1/2 < 0` for `λ_0 = 2, N = 1`
  (`errata_eq86_narrowSideLength_sign_counterexample`).
- **Theorem 6 (`\label{th:t22020106}`, `\label{eq:e220288}`–`\label{eq:e220291}`)**: takes `|·|`
  inside `\label{eq:e220291}` without ordering eigenvalues by magnitude, omits `(-1)^{(n+1)|J|}`
  for even `n`, and writes `2^n` for the `[0, 1]`-zonotope `E_n(P_N)` (`controllabilityZonotope`,
  matching the Definition 2 discrepancy); for `n = 2, N = 2, A = diag(-3, -2), b = [1, 1]`,
  `volume.real (singleInputReachableRegion A b 2) = 4` whereas `negPaperVolumeSum` gives `-4 ≠ 4`
  (`errata_thm6_even_dim_counterexample`); `volumeReal_singleInputControllabilityZonotope_of_neg`
  gives the exact `[0, 1]`-zonotope volume without `2^n`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

/-! ### 1. Theorem 5 — Narrow controllable region (Section 6.1) -/

/-- The narrow controllable region closed-form volume sum
`∑_{J ⊆ Fin n} c_J^{(n)} Υ_J^{-N} Φ_J Φ_{Jᶜ}`. -/
noncomputable def narrowAnalyticalVolumeSum {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ J : Finset (Fin n),
    signCoeff n J * upsilonZPow lam J (-N : ℤ) * phiFactor lam J * phiFactor lam Jᶜ

/-- Definitional unfolding of `narrowAnalyticalVolumeSum`. -/
theorem narrowAnalyticalVolumeSum_def {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    narrowAnalyticalVolumeSum N lam = ∑ J : Finset (Fin n),
      signCoeff n J * upsilonZPow lam J (-N : ℤ) * phiFactor lam J * phiFactor lam Jᶜ := by rfl

private lemma prod_lt_comm {n : ℕ} (J : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∏ i₂ ∈ J, ∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂), f i₁ i₂) =
      ∏ i₁ ∈ J, ∏ i₂ ∈ J.filter (fun i₂ ↦ i₁ < i₂), f i₁ i₂ := by
  simp_rw [Finset.prod_filter]
  exact Finset.prod_comm

private lemma sum_filter_lt_eq_choose_two {n : ℕ} (J : Finset (Fin n)) :
    (∑ i₂ ∈ J, (J.filter (fun i₁ ↦ i₁ < i₂)).card) = J.card * (J.card - 1) / 2 := by
  have hbi : J.biUnion (fun i₂ ↦ (J.filter (fun i₁ ↦ i₁ < i₂)).image fun i₁ ↦ (i₁, i₂)) =
      J.offDiag.filter (fun p ↦ p.1 < p.2) := by
    ext ⟨a, b⟩; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq, Finset.mem_offDiag]
    exact ⟨fun ⟨i₂, hi₂, i₁, ⟨hi₁, hlt⟩, ha, hb⟩ ↦ ⟨⟨ha ▸ hi₁, hb ▸ hi₂,
        ne_of_lt (ha ▸ hb ▸ hlt)⟩, ha ▸ hb ▸ hlt⟩,
      fun ⟨⟨ha, hb, _⟩, hab⟩ ↦ ⟨b, hb, a, ⟨ha, hab⟩, rfl, rfl⟩⟩
  have hcard_bi : (J.biUnion
      (fun i₂ ↦ (J.filter (fun i₁ ↦ i₁ < i₂)).image fun i₁ ↦ (i₁, i₂))).card =
      ∑ i₂ ∈ J, (J.filter (fun i₁ ↦ i₁ < i₂)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i₂ _ ↦
        Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1
    · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, hb⟩ := hp2; exact hxy (congrArg Prod.snd hb).symm
  have hoff : J.offDiag.card = 2 * (J.offDiag.filter (fun p ↦ p.1 < p.2)).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun p : Fin n × Fin n ↦ p.1 < p.2) (s := J.offDiag)]
    have hsym : (J.offDiag.filter (fun p ↦ ¬ p.1 < p.2)).card =
        (J.offDiag.filter (fun p ↦ p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_offDiag, not_lt] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, lt_of_le_of_ne hp.2 hp.1.2.2.symm⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
          exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2.1, hp.1.2.2.symm, le_of_lt hp.2], rfl⟩)
    omega
  have hcard_off : J.offDiag.card = J.card * (J.card - 1) := by
    rw [Finset.offDiag_card]
    cases hc : J.card with
    | zero => simp
    | succ m => simp [Nat.add_mul, Nat.mul_add]
  rw [hcard_off] at hoff; rw [← hcard_bi, hbi]; omega

private lemma phiFactor_inv_rev {n : ℕ} {lam : Fin n → ℝ} (hne0 : ∀ i, lam i ≠ 0)
    (hne1 : ∀ i, lam i ≠ 1) (J : Finset (Fin n)) :
    phiFactor (fun i ↦ (lam (Fin.rev i))⁻¹) (J.map Fin.revPerm.toEmbedding) =
      (-1 : ℝ) ^ (J.card * (J.card + 1) / 2) * (∏ i ∈ J, lam i) * phiFactor lam J := by
  let μ : Fin n → ℝ := fun i ↦ (lam (Fin.rev i))⁻¹
  let K : Finset (Fin n) := J.map Fin.revPerm.toEmbedding
  have hsingle : (∏ k ∈ K, 1 / (1 - μ k)) =
      (-1 : ℝ) ^ J.card * (∏ i ∈ J, lam i) * (∏ i ∈ J, 1 / (1 - lam i)) := by
    have hterm : (∏ k ∈ K, 1 / (1 - μ k)) =
        ∏ i ∈ J, ((-1 : ℝ) * lam i) * (1 / (1 - lam i)) := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, μ, Fin.rev_rev]
      have h0 := hne0 i; have h1 := sub_ne_zero.mpr (hne1 i).symm
      have h1' : 1 - (lam i)⁻¹ ≠ 0 := by
        intro h; apply h1; have := congrArg (· * lam i) h; field_simp [h0] at this; linarith
      rw [← mul_div_assoc, div_eq_div_iff h1' h1]
      field_simp [h0]; ring
    rw [hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have hpair : (∏ k₁ ∈ K, ∏ k₂ ∈ K.filter (fun k₂ ↦ k₁ < k₂),
      (μ k₂ - μ k₁) / (1 - μ k₁ * μ k₂)) =
      (-1 : ℝ) ^ (J.card * (J.card - 1) / 2) *
        (∏ i₁ ∈ J, ∏ i₂ ∈ J.filter (fun i₂ ↦ i₁ < i₂),
          (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) := by
    rw [Finset.prod_map]
    have hinner : ∀ i₂ ∈ J,
        (∏ k₂ ∈ K.filter (fun k₂ ↦ Fin.rev i₂ < k₂),
          (μ k₂ - μ (Fin.rev i₂)) / (1 - μ (Fin.rev i₂) * μ k₂)) =
        (-1 : ℝ) ^ (J.filter (fun i₁ ↦ i₁ < i₂)).card *
          (∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂),
            (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) := fun i₂ _ ↦ by
      have hfilt : K.filter (fun k₂ ↦ Fin.rev i₂ < k₂) =
          (J.filter (fun i₁ ↦ i₁ < i₂)).map Fin.revPerm.toEmbedding := by
        ext x; simp only [K, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
          Fin.revPerm_apply]
        exact ⟨fun ⟨⟨i₁, hi₁, hix⟩, hlt⟩ ↦ ⟨i₁, ⟨hi₁, Fin.rev_lt_rev.mp (hix ▸ hlt)⟩, hix⟩,
          fun ⟨i₁, ⟨hi₁, hlt⟩, hix⟩ ↦ ⟨⟨i₁, hi₁, hix⟩, hix ▸ Fin.rev_lt_rev.mpr hlt⟩⟩
      have hterm : (∏ k₂ ∈ K.filter (fun k₂ ↦ Fin.rev i₂ < k₂),
          (μ k₂ - μ (Fin.rev i₂)) / (1 - μ (Fin.rev i₂) * μ k₂)) =
          ∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂),
            (-1 : ℝ) * ((lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) := by
        rw [hfilt, Finset.prod_map]
        refine Finset.prod_congr rfl fun i₁ _ ↦ ?_
        simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, μ, Fin.rev_rev]
        have h0₁ := hne0 i₁; have h0₂ := hne0 i₂
        by_cases hd : 1 - lam i₁ * lam i₂ = 0
        · have hd' : 1 - (lam i₂)⁻¹ * (lam i₁)⁻¹ = 0 := by
            field_simp [h0₁, h0₂]; linear_combination -hd
          simp [hd, hd']
        · have hd' : 1 - (lam i₂)⁻¹ * (lam i₁)⁻¹ ≠ 0 := by
            intro h; apply hd; have := congrArg (· * (lam i₁ * lam i₂)) h
            field_simp [h0₁, h0₂] at this; linarith
          rw [neg_one_mul, ← neg_div, div_eq_div_iff hd' hd]
          field_simp [h0₁, h0₂]; ring
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const]
    have houter : (∏ x ∈ J, ∏ k₂ ∈ K.filter (fun k₂ ↦ (Fin.revPerm.toEmbedding x) < k₂),
        (μ k₂ - μ (Fin.revPerm.toEmbedding x)) / (1 - μ (Fin.revPerm.toEmbedding x) * μ k₂)) =
        ∏ i₂ ∈ J, (-1 : ℝ) ^ (J.filter (fun i₁ ↦ i₁ < i₂)).card *
          (∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂), (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) :=
      Finset.prod_congr rfl fun i₂ hi₂ ↦ hinner i₂ hi₂
    rw [houter, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_filter_lt_eq_choose_two,
      prod_lt_comm]
  rw [phiFactor_def, phiFactor_def, hpair, hsingle]
  have hexp : J.card * (J.card - 1) / 2 + J.card = J.card * (J.card + 1) / 2 := by
    have hmul : J.card * (J.card + 1) = J.card * (J.card - 1) + J.card * 2 := by
      cases hc : J.card with | zero => simp | succ m => simp; ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  calc ((-1 : ℝ) ^ (J.card * (J.card - 1) / 2) *
        ∏ i₁ ∈ J, ∏ i₂ ∈ J.filter (fun i₂ ↦ i₁ < i₂), (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) *
        ((-1 : ℝ) ^ J.card * (∏ i ∈ J, lam i) * ∏ i ∈ J, 1 / (1 - lam i))
      = (-1 : ℝ) ^ (J.card * (J.card - 1) / 2 + J.card) * (∏ i ∈ J, lam i) *
          ((∏ i₁ ∈ J, ∏ i₂ ∈ J.filter (fun i₂ ↦ i₁ < i₂),
            (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) * ∏ i ∈ J, 1 / (1 - lam i)) := by
          rw [pow_add]; ring
    _ = (-1 : ℝ) ^ (J.card * (J.card + 1) / 2) * (∏ i ∈ J, lam i) *
          ((∏ i₁ ∈ J, ∏ i₂ ∈ J.filter (fun i₂ ↦ i₁ < i₂),
            (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂)) * ∏ i ∈ J, 1 / (1 - lam i)) := by
          rw [hexp]

private lemma signCoeff_map_rev (n : ℕ) (J : Finset (Fin n)) :
    signCoeff n (J.map Fin.revPerm.toEmbedding) =
      (-1 : ℝ) ^ ((n + 1) * J.card) * signCoeff n J := by
  rw [signCoeff_def, signCoeff_def, ← pow_add, Finset.card_map]
  have hsum : ∑ k ∈ J.map Fin.revPerm.toEmbedding, ((k : ℕ) + 1) =
      (n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1) := by
    rw [Finset.sum_map]
    have hterm : ∀ i ∈ J, ((Fin.revPerm.toEmbedding i : ℕ) + 1) = (n + 1) - ((i : ℕ) + 1) := by
      intro i _
      simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, Fin.val_rev]
      have := i.2
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_tsub_distrib _ (fun i _ ↦ by have := i.2; omega)]
    simp [mul_comm]
  rw [hsum]
  have hle := sum_index_le_mul_card J
  have heq : (n + 1) * J.card - ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) +
      2 * ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) =
      (n + 1) * J.card + ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) := by omega
  rw [← heq, pow_add, (even_two_mul _).neg_one_pow, mul_one]

/-- **Exact inversion-reversal identity for `narrowAnalyticalVolumeSum`**:
when `λ_i ≠ 0` and `λ_i ≠ 1` for all `i`,
`narrowAnalyticalVolumeSum N lam = (-1)^{n(n+1)/2} (∏_i λ_i⁻¹)
  analyticalVolumeSum N (fun i ↦ (lam (Fin.rev i))⁻¹)`. -/
theorem narrowAnalyticalVolumeSum_eq {n : ℕ} (N : ℕ) {lam : Fin n → ℝ}
    (hne0 : ∀ i, lam i ≠ 0) (hne1 : ∀ i, lam i ≠ 1) :
    narrowAnalyticalVolumeSum N lam =
      (-1 : ℝ) ^ (n * (n + 1) / 2) * (∏ i : Fin n, (lam i)⁻¹) *
        analyticalVolumeSum N (fun i ↦ (lam (Fin.rev i))⁻¹) := by
  rw [narrowAnalyticalVolumeSum_def, analyticalVolumeSum_def, Finset.mul_sum]
  refine Finset.sum_bij (fun (J : Finset (Fin n)) _ ↦ J.map Fin.revPerm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.revPerm.toEmbedding h)
    (fun K _ ↦ ⟨K.map Fin.revPerm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩)
    (fun J _ ↦ ?_)
  have hcompl : (J.map Fin.revPerm.toEmbedding)ᶜ = Jᶜ.map Fin.revPerm.toEmbedding := by
    ext x; simp
  have hups : upsilonPow (fun i ↦ (lam (Fin.rev i))⁻¹) (J.map Fin.revPerm.toEmbedding) N =
      upsilonZPow lam J (-N : ℤ) := by
    rw [upsilonPow_def, upsilonZPow_def, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [inv_pow, _root_.zpow_neg, zpow_natCast]
  rw [hcompl, hups, signCoeff_map_rev, phiFactor_inv_rev hne0 hne1 J,
    phiFactor_inv_rev hne0 hne1 Jᶜ]
  have hprod_inv : (∏ i : Fin n, (lam i)⁻¹) * ((∏ i ∈ J, lam i) * (∏ i ∈ Jᶜ, lam i)) = 1 := by
    rw [Finset.prod_mul_prod_compl J lam, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hne0 i)
  have hsign_tot : (-1 : ℝ) ^ (n * (n + 1) / 2) *
      ((-1 : ℝ) ^ ((n + 1) * J.card) *
        ((-1 : ℝ) ^ (J.card * (J.card + 1) / 2) *
          (-1 : ℝ) ^ (Jᶜ.card * (Jᶜ.card + 1) / 2))) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add]; refine Even.neg_one_pow ?_
    have hsc : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have htri : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hstep, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega
    have h2 : 2 * (n * (n + 1) / 2 + ((n + 1) * J.card +
        (J.card * (J.card + 1) / 2 + Jᶜ.card * (Jᶜ.card + 1) / 2))) =
        n * (n + 1) + 2 * (n + 1) * J.card + J.card * (J.card + 1) + Jᶜ.card * (Jᶜ.card + 1) := by
      linarith [htri n, htri J.card, htri Jᶜ.card]
    have hval : n * (n + 1) + 2 * (n + 1) * J.card +
        J.card * (J.card + 1) + Jᶜ.card * (Jᶜ.card + 1) =
        2 * (n * (n + 1) + J.card * (J.card + 1)) := by
      have : Jᶜ.card = n - J.card := by omega
      rw [this]
      set a := J.card
      set b := n - J.card
      have hab : n = a + b := by omega
      rw [hab]; ring
    rw [show n * (n + 1) / 2 + ((n + 1) * J.card +
        (J.card * (J.card + 1) / 2 + Jᶜ.card * (Jᶜ.card + 1) / 2)) =
        2 * (n * (n + 1) / 2 + J.card * (J.card + 1) / 2) from
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (by linarith [h2, hval, htri n, htri J.card])]
    exact even_two_mul _
  calc signCoeff n J * upsilonZPow lam J (-N : ℤ) * phiFactor lam J * phiFactor lam Jᶜ
      = ((-1 : ℝ) ^ (n * (n + 1) / 2) * ((-1 : ℝ) ^ ((n + 1) * J.card) *
          ((-1 : ℝ) ^ (J.card * (J.card + 1) / 2) *
            (-1 : ℝ) ^ (Jᶜ.card * (Jᶜ.card + 1) / 2)))) *
        ((∏ i : Fin n, (lam i)⁻¹) * ((∏ i ∈ J, lam i) * (∏ i ∈ Jᶜ, lam i))) *
        (signCoeff n J * upsilonZPow lam J (-N : ℤ) * phiFactor lam J * phiFactor lam Jᶜ) := by
          rw [hsign_tot, hprod_inv, one_mul, one_mul]
    _ = (-1 : ℝ) ^ (n * (n + 1) / 2) * (∏ i : Fin n, (lam i)⁻¹) *
        (((-1 : ℝ) ^ ((n + 1) * J.card) * signCoeff n J) * upsilonZPow lam J (-N : ℤ) *
          ((-1 : ℝ) ^ (J.card * (J.card + 1) / 2) * (∏ i ∈ J, lam i) * phiFactor lam J) *
          ((-1 : ℝ) ^ (Jᶜ.card * (Jᶜ.card + 1) / 2) *
            (∏ i ∈ Jᶜ, lam i) * phiFactor lam Jᶜ)) := by
          ring

/-- Absolute-value form of `narrowAnalyticalVolumeSum_eq`. -/
theorem abs_narrowAnalyticalVolumeSum_eq {n : ℕ} (N : ℕ) {lam : Fin n → ℝ}
    (hne0 : ∀ i, lam i ≠ 0) (hne1 : ∀ i, lam i ≠ 1) :
    |narrowAnalyticalVolumeSum N lam| =
      (∏ i : Fin n, |lam i|⁻¹) * |analyticalVolumeSum N (fun i ↦ (lam (Fin.rev i))⁻¹)| := by
  rw [narrowAnalyticalVolumeSum_eq N hne0 hne1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Finset.abs_prod]
  simp_rw [abs_inv]

private lemma conj_inv_diagonal_of_conj_diagonal {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hne0 : ∀ i, lam i ≠ 0) :
    IsUnit A.det ∧ |A.det|⁻¹ = ∏ i : Fin n, |lam i|⁻¹ ∧
      W * A⁻¹ * W⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
  have hA : A = W⁻¹ * Matrix.diagonal lam * W := by
    calc A = (W⁻¹ * W) * A * (W⁻¹ * W) := by
          rw [Matrix.nonsing_inv_mul W hW, Matrix.one_mul, Matrix.mul_one]
      _ = W⁻¹ * (W * A * W⁻¹) * W := by simp only [Matrix.mul_assoc]
      _ = W⁻¹ * Matrix.diagonal lam * W := by rw [hdiag]
  have hdetA : A.det = ∏ i : Fin n, lam i := by
    rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hinv_det : (W⁻¹).det * W.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul W hW, Matrix.det_one]
    calc (W⁻¹).det * (∏ i, lam i) * W.det = ((W⁻¹).det * W.det) * ∏ i, lam i := by ring
      _ = ∏ i, lam i := by rw [hinv_det, one_mul]
  have hA_unit : IsUnit A.det := by
    rw [hdetA, isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne0 i
  have hAinv : A⁻¹ = W⁻¹ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * W := by
    refine Matrix.inv_eq_right_inv ?_; rw [hA]
    calc (W⁻¹ * Matrix.diagonal lam * W) * (W⁻¹ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * W)
        = W⁻¹ * Matrix.diagonal lam * (W * W⁻¹) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * W := by
            simp only [Matrix.mul_assoc]
      _ = W⁻¹ * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * W := by
            rw [Matrix.mul_nonsing_inv W hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W⁻¹ * 1 * W := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne0 i)]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul W hW]
  refine ⟨hA_unit, by rw [hdetA, Finset.abs_prod, Finset.prod_inv_distrib], ?_⟩
  rw [hAinv]
  calc W * (W⁻¹ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * W) * W⁻¹
      = (W * W⁻¹) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (W * W⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
          rw [Matrix.mul_nonsing_inv W hW, Matrix.one_mul, Matrix.mul_one]

/-- **Theorem 5 (repaired Lebesgue volume formula for narrow controllable region)**:
`volume.real (singleInputNarrowRegion A b N) =
  2 ^ n * |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| * |narrowAnalyticalVolumeSum N lam|`. -/
theorem volumeReal_singleInputNarrowRegion_eq {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ) (N : ℕ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam)
    (hne1 : ∀ i, lam i ≠ 1) (hprod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    volume.real (singleInputNarrowRegion A b N) =
      2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| * |narrowAnalyticalVolumeSum N lam| := by
  have hne0 : ∀ i, lam i ≠ 0 := fun i ↦ ne_of_gt (hlam_pos i)
  obtain ⟨hA_unit, hdet_inv, hdiag_inv⟩ := conj_inv_diagonal_of_conj_diagonal hW hdiag hne0
  let μ : Fin n → ℝ := fun i ↦ (lam (Fin.rev i))⁻¹
  have hμ1 : ∀ i, μ i ≠ 1 := fun i h ↦
    hne1 (Fin.rev i) (by simpa [μ] using congrArg Inv.inv h)
  have hμ2 : ∀ i j, i < j → μ i * μ j ≠ 1 := fun i j hij h ↦ by
    have hinv : (lam (Fin.rev j) * lam (Fin.rev i))⁻¹ = 1 := by
      rw [mul_inv, mul_comm]; simpa [μ] using h
    exact hprod_ne1 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
      (by simpa using congrArg Inv.inv hinv)
  have habs_rev : |volumeFactorSum N (fun i ↦ (lam i)⁻¹)| = |analyticalVolumeSum N μ| := by
    have hperm : volumeFactorSum N (fun i ↦ (lam i)⁻¹) =
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℝ) * volumeFactorSum N μ := by
      rw [volumeFactorSum_def, volumeFactorSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      have hmat : quasiVandermondeMatrix (fun i ↦ (lam i)⁻¹) (fun j ↦ (ι j : ℕ)) =
          (quasiVandermondeMatrix μ (fun j ↦ (ι j : ℕ))).submatrix Fin.revPerm id := by
        ext i j; simp [quasiVandermondeMatrix_apply, μ]
      rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_permute]
    have hsign : |(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
        simp [h]
    rw [hperm, abs_mul, hsign, one_mul, volumeFactorSum_eq_analyticalVolumeSum_all N μ hμ1 hμ2]
  rw [singleInputNarrowRegion_def, volumeReal_narrowControllableRegion_eq A _ N hA_unit,
    ← singleInputReachableRegion_def,
    volumeReal_singleInputReachableRegion_of_conj_diagonal_pos b N hW hdiag_inv
      (fun i ↦ inv_pos.mpr (hlam_pos i)) (inv_injective.comp hlam_inj),
    hdet_inv, habs_rev, abs_narrowAnalyticalVolumeSum_eq N hne0 hne1]
  ring

/-- **Signed Theorem 5 formula for `0 < λ_1 < ⋯ < λ_n` and `N ≥ n`**:
`volume.real (singleInputNarrowRegion A b N) =
  2 ^ n * |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| *
    ((-1)^{n(n+1)/2} * narrowAnalyticalVolumeSum N lam)`. -/
theorem volumeReal_singleInputNarrowRegion_eq_signed {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ) {N : ℕ} (hnN : n ≤ N)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam)
    (hne1 : ∀ i, lam i ≠ 1) (hprod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    volume.real (singleInputNarrowRegion A b N) =
      2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| *
        ((-1 : ℝ) ^ (n * (n + 1) / 2) * narrowAnalyticalVolumeSum N lam) := by
  have hne0 : ∀ i, lam i ≠ 0 := fun i ↦ ne_of_gt (hlam_pos i)
  let μ : Fin n → ℝ := fun i ↦ (lam (Fin.rev i))⁻¹
  have hμ1 : ∀ i, μ i ≠ 1 := fun i h ↦ hne1 (Fin.rev i) (by simpa [μ] using congrArg Inv.inv h)
  have hμ2 : ∀ i j, i < j → μ i * μ j ≠ 1 := fun i j hij h ↦ by
    have hinv : (lam (Fin.rev j) * lam (Fin.rev i))⁻¹ = 1 := by
      rw [mul_inv, mul_comm]; simpa [μ] using h
    exact hprod_ne1 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
      (by simpa using congrArg Inv.inv hinv)
  have hana_pos : 0 < analyticalVolumeSum N μ := by
    rw [← volumeFactorSum_eq_analyticalVolumeSum_all N μ hμ1 hμ2]
    exact volumeFactorSum_pos_of_strictMono hnN (fun i ↦ inv_pos.mpr (hlam_pos (Fin.rev i)))
      (fun i j hij ↦ inv_strictAnti₀ (hlam_pos _) (hlam_mono (Fin.rev_lt_rev.mpr hij)))
  have hsigned : (-1 : ℝ) ^ (n * (n + 1) / 2) * narrowAnalyticalVolumeSum N lam =
      |narrowAnalyticalVolumeSum N lam| := by
    rw [narrowAnalyticalVolumeSum_eq N hne0 hne1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Finset.abs_prod]
    simp_rw [abs_inv, abs_of_pos (hlam_pos _)]
    rw [abs_of_pos hana_pos, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul,
      (even_two_mul _).neg_one_pow, one_mul]
  rw [volumeReal_singleInputNarrowRegion_eq b N hW hdiag hlam_pos hlam_mono.injective hne1
    hprod_ne1, hsigned]

/-- **Counterexample to Theorem 5 without sign/modulus guard**:
for `n = 1, N = 1, A = [[2]], b = [1]`, `volume.real (singleInputNarrowRegion A b 1) = 1`,
whereas `2^1 * 1 * 1 * narrowAnalyticalVolumeSum 1 ![2] = -1 ≠ 1`. -/
theorem errata_thm5_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let b : Fin 1 → ℝ := ![1]
    volume.real (singleInputNarrowRegion A b 1) = 1 ∧
      (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
        |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
        narrowAnalyticalVolumeSum 1 ![2] = -1 ∧
      volume.real (singleInputNarrowRegion A b 1) ≠
        (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
          |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
          narrowAnalyticalVolumeSum 1 ![2] := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  set b : Fin 1 → ℝ := ![1]
  have hW : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by simp
  have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℝ) * A * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.diagonal ![2] := by ext r c; fin_cases r; fin_cases c; simp [A]
  have hvol := volumeReal_singleInputNarrowRegion_eq_signed (n := 1) (N := 1) b le_rfl hW hdiag
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j h ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ h))
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j h ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ h))
  have hlam_rev : (fun i : Fin 1 ↦ ((![2] : Fin 1 → ℝ) (Fin.rev i))⁻¹) = ![(2 : ℝ)⁻¹] := by
    ext i; fin_cases i; rfl
  have hsum : narrowAnalyticalVolumeSum 1 ![2] = -1 / 2 := by
    rw [narrowAnalyticalVolumeSum_eq 1 (fun i ↦ by fin_cases i; norm_num)
      (fun i ↦ by fin_cases i; norm_num),
      ← volumeFactorSum_eq_analyticalVolumeSum_all 1 _ (fun i ↦ by fin_cases i; norm_num)
        (fun i j h ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ h)),
      hlam_rev, volumeFactorSum_fin_one 1 (2 : ℝ)⁻¹ (by norm_num)]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; norm_num
  have hvol_eq : volume.real (singleInputNarrowRegion A b 1) = 1 := by
    rw [hvol, hsum]; simp [b]; norm_num
  have hrhs_eq : (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det| *
      |∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
      narrowAnalyticalVolumeSum 1 ![2] = -1 := by
    rw [hsum]; simp [b]; norm_num
  refine ⟨hvol_eq, hrhs_eq, ?_⟩
  rw [hvol_eq, hrhs_eq]; norm_num

/-- The narrow-region circumscribed rhombohedral side length
`F_{2,i} = |q_i b| * |1 - λ_i^{-N}| / |1 - λ_i|`. -/
noncomputable def narrowCircumscribedSideLength {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (lam : Fin n → ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  |dotProduct (W.row i) b| * |1 - (lam i) ^ (-N : ℤ)| / |1 - lam i|

/-- Definitional unfolding of `narrowCircumscribedSideLength`. -/
theorem narrowCircumscribedSideLength_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (lam : Fin n → ℝ) (N : ℕ) (i : Fin n) :
    narrowCircumscribedSideLength W b lam N i =
      |dotProduct (W.row i) b| * |1 - (lam i) ^ (-N : ℤ)| / |1 - lam i| := by rfl

/-- **Counterexample to the unguarded denominator and unmatched `|` in `\label{eq:e220286}`**:
for `n = 1, W = 1, b = [1], lam = [2], N = 1`, `narrowCircumscribedSideLength W b lam 1 0 = 1/2`,
whereas omitting `|·|` on the denominator `1 - λ_0` makes both the numerator-guarded and
unguarded expressions negative (`-1 / 2 < 0`). -/
theorem errata_eq86_narrowSideLength_sign_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let lam : Fin 1 → ℝ := ![2]
    narrowCircumscribedSideLength W b lam 1 0 = 1 / 2 ∧
      |dotProduct (W.row 0) b| * |1 - (lam 0) ^ (-1 : ℤ)| / (1 - lam 0) = -1 / 2 ∧
      |dotProduct (W.row 0) b| * (1 - (lam 0) ^ (-1 : ℤ)) / (1 - lam 0) = -1 / 2 ∧
      narrowCircumscribedSideLength W b lam 1 0 ≠
        |dotProduct (W.row 0) b| * |1 - (lam 0) ^ (-1 : ℤ)| / (1 - lam 0) ∧
      narrowCircumscribedSideLength W b lam 1 0 ≠
        |dotProduct (W.row 0) b| * (1 - (lam 0) ^ (-1 : ℤ)) / (1 - lam 0) := by
  dsimp only
  have h1 : narrowCircumscribedSideLength 1 ![1] ![2] 1 0 = 1 / 2 := by
    rw [narrowCircumscribedSideLength_def]; simp [dotProduct]; norm_num
  have h2 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      |1 - ((![2] : Fin 1 → ℝ) 0) ^ (-1 : ℤ)| / (1 - (![2] : Fin 1 → ℝ) 0) = -1 / 2 := by
    simp [dotProduct]; norm_num
  have h3 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      (1 - ((![2] : Fin 1 → ℝ) 0) ^ (-1 : ℤ)) / (1 - (![2] : Fin 1 → ℝ) 0) = -1 / 2 := by
    simp [dotProduct]; norm_num
  exact ⟨h1, h2, h3, by rw [h1, h2]; norm_num, by rw [h1, h3]; norm_num⟩

/-- Factorization of the dominant stable-mode term in the narrow region
(`\label{eq:e220284}`–`\label{eq:e220285}`): when `∀ i, lam i ≠ 1`,
`|Υ_{P^-}^{-N} Φ_{P^-} Φ_{(P^-)ᶜ}|` factors into `finiteShapeFactor lam` times the modal
magnitude products over `P^-` and `(P^-)ᶜ`. -/
theorem abs_upsilonZPow_stable_mul_phiFactor_eq {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (hne1 : ∀ i, lam i ≠ 1) :
    |upsilonZPow lam (stableEigenvalueSet lam) (-N : ℤ) *
      phiFactor lam (stableEigenvalueSet lam) *
      phiFactor lam (stableEigenvalueSet lam)ᶜ| =
      finiteShapeFactor lam *
        (∏ i ∈ stableEigenvalueSet lam, |lam i| ^ (-N : ℤ) / |1 - lam i|) *
        (∏ i ∈ (stableEigenvalueSet lam)ᶜ, 1 / |1 - lam i|) := by
  set P := stableEigenvalueSet lam
  have hPc : Pᶜ = unstableEigenvalueSet lam := by
    dsimp only [P]
    rw [← compl_unstableEigenvalueSet_of_ne_one hne1, compl_compl]
  have hphi_abs : ∀ S : Finset (Fin n), |phiFactor lam S| =
      |∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| *
        (∏ i ∈ S, 1 / |1 - lam i|) := fun S ↦ by
    rw [phiFactor_def, abs_mul]; congr 1
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_div, abs_one]
  have hsp : |∏ i ∈ Pᶜ, ∏ k ∈ Pᶜ.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| =
      finiteShapeFactorPos lam := by
    rw [hPc, finiteShapeFactorPos_def]
  have hups_abs : |upsilonZPow lam P (-N : ℤ)| = ∏ i ∈ P, |lam i| ^ (-N : ℤ) := by
    rw [upsilonZPow_def, Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ abs_zpow _ _
  have hpm : (∏ i ∈ P, |lam i| ^ (-N : ℤ)) * (∏ i ∈ P, 1 / |1 - lam i|) =
      ∏ i ∈ P, |lam i| ^ (-N : ℤ) / |1 - lam i| := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ mul_one_div _ _
  rw [abs_mul, abs_mul, hups_abs, hphi_abs P, hphi_abs Pᶜ, ← finiteShapeFactorNeg_def, hsp,
    finiteShapeFactor_def]
  linear_combination (finiteShapeFactorPos lam * finiteShapeFactorNeg lam *
    (∏ i ∈ Pᶜ, 1 / |1 - lam i|)) * hpm

/-- **Asymptotic dominance of `P^-` in the narrow region**:
when `0 < λ_i` and `λ_i ≠ 1` for all `i`, for every `J ≠ stableEigenvalueSet lam`,
`upsilonZPow lam J (-N) / upsilonZPow lam P^- (-N) → 0` as `N → ∞`. -/
theorem tendsto_upsilonZPow_div_stable_atTop {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hne1 : ∀ i, lam i ≠ 1)
    {J : Finset (Fin n)} (hJ : J ≠ stableEigenvalueSet lam) :
    Tendsto (fun N : ℕ ↦ upsilonZPow lam J (-(N : ℤ)) /
        upsilonZPow lam (stableEigenvalueSet lam) (-(N : ℤ)))
      atTop (nhds 0) := by
  let μ : Fin n → ℝ := fun i ↦ (lam i)⁻¹
  have hP_eq : stableEigenvalueSet lam = unstableEigenvalueSet μ := by
    ext i; simp only [mem_stableEigenvalueSet_iff, mem_unstableEigenvalueSet_iff, μ]
    exact (one_lt_inv₀ (hpos i)).symm
  have hrew : (fun N : ℕ ↦ upsilonZPow lam J (-(N : ℤ)) /
      upsilonZPow lam (stableEigenvalueSet lam) (-(N : ℤ))) =
      fun N : ℕ ↦ upsilonPow μ J N / upsilonPow μ (unstableEigenvalueSet μ) N := by
    ext N; rw [← hP_eq, upsilonZPow_def, upsilonZPow_def, upsilonPow_def, upsilonPow_def]
    simp [μ, inv_pow, _root_.zpow_neg, zpow_natCast]
  rw [hrew]
  exact tendsto_upsilonPow_div_unstable_atTop (fun i ↦ inv_pos.mpr (hpos i))
    (fun i h ↦ hne1 i (by simpa using congrArg Inv.inv h)) (hP_eq ▸ hJ)

/-- **Asymptotic limit of `narrowAnalyticalVolumeSum` normalized by `Υ_{P^-}^{-N}`**: when `0 <
λ_i` and `λ_i ≠ 1` for all `i`,
`narrowAnalyticalVolumeSum N lam / upsilonZPow lam P^- (-N)` converges as `N → ∞` to the
`P^-`-term `signCoeff n P^- * phiFactor lam P^- * phiFactor lam (P^-)ᶜ`. -/
theorem tendsto_narrowAnalyticalVolumeSum_div_upsilonZPow_atTop {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hne1 : ∀ i, lam i ≠ 1) :
    Tendsto (fun N : ℕ ↦ narrowAnalyticalVolumeSum N lam /
        upsilonZPow lam (stableEigenvalueSet lam) (-(N : ℤ)))
      atTop (nhds (signCoeff n (stableEigenvalueSet lam) *
        phiFactor lam (stableEigenvalueSet lam) *
        phiFactor lam (stableEigenvalueSet lam)ᶜ)) := by
  let P := stableEigenvalueSet lam
  let L : Finset (Fin n) → ℝ := fun J ↦
    if J = P then signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ else 0
  have hP_pos : ∀ N : ℕ, 0 < upsilonZPow lam P (-(N : ℤ)) := fun N ↦ by
    rw [upsilonZPow_def]; exact Finset.prod_pos fun i _ ↦ zpow_pos (hpos i) _
  have hsingle : ∀ J : Finset (Fin n),
      Tendsto (fun N : ℕ ↦ signCoeff n J * upsilonZPow lam J (-(N : ℤ)) *
        phiFactor lam J * phiFactor lam Jᶜ / upsilonZPow lam P (-(N : ℤ)))
      atTop (nhds (L J)) := fun J ↦ by
    by_cases hJ : J = P
    · rw [hJ]; simp only [L, ↓reduceIte]
      rw [show (fun N : ℕ ↦ signCoeff n P * upsilonZPow lam P (-(N : ℤ)) * phiFactor lam P *
          phiFactor lam Pᶜ / upsilonZPow lam P (-(N : ℤ))) =
          fun _ ↦ signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ by
        ext N; field_simp [ne_of_gt (hP_pos N)]]
      exact tendsto_const_nhds
    · simp only [L, hJ, ↓reduceIte]
      rw [show (fun N : ℕ ↦ signCoeff n J * upsilonZPow lam J (-(N : ℤ)) * phiFactor lam J *
          phiFactor lam Jᶜ / upsilonZPow lam P (-(N : ℤ))) = fun N : ℕ ↦
          (signCoeff n J * phiFactor lam J * phiFactor lam Jᶜ) *
            (upsilonZPow lam J (-(N : ℤ)) / upsilonZPow lam P (-(N : ℤ))) by ext N; ring]
      simpa using (tendsto_upsilonZPow_div_stable_atTop hpos hne1 hJ).const_mul
        (signCoeff n J * phiFactor lam J * phiFactor lam Jᶜ)
  have hsum_s : ∀ s : Finset (Finset (Fin n)),
      Tendsto (fun N : ℕ ↦ ∑ J ∈ s, signCoeff n J * upsilonZPow lam J (-(N : ℤ)) *
        phiFactor lam J * phiFactor lam Jᶜ / upsilonZPow lam P (-(N : ℤ)))
      atTop (nhds (∑ J ∈ s, L J)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hsingle a).add ih
  have hsum := hsum_s Finset.univ
  rw [show (∑ J : Finset (Fin n), L J) = signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ by
    simp only [L]; rw [Finset.sum_ite_eq' Finset.univ P]; simp] at hsum
  rwa [show (fun N : ℕ ↦ narrowAnalyticalVolumeSum N lam / upsilonZPow lam P (-(N : ℤ))) =
    fun N : ℕ ↦ ∑ J : Finset (Fin n), signCoeff n J * upsilonZPow lam J (-(N : ℤ)) *
      phiFactor lam J * phiFactor lam Jᶜ / upsilonZPow lam P (-(N : ℤ)) by
      ext N; rw [narrowAnalyticalVolumeSum_def, Finset.sum_div]]

/-! ### 2. Theorem 6 — All eigenvalues negative (Section 6.2) -/

/-- The subset factor `Φ_J^{\mathrm{neg}} = |∏_{i < k in J} (λ_k - λ_i)/(1 - λ_i λ_k)|
  (∏_{i ∈ J} 1 / (1 + λ_i))` written in Theorem 6. -/
noncomputable def negPaperPhiFactor {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  |∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| *
    (∏ i ∈ J, 1 / (1 + lam i))

/-- Definitional unfolding of `negPaperPhiFactor`. -/
theorem negPaperPhiFactor_def {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) :
    negPaperPhiFactor lam J =
      |∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| *
        (∏ i ∈ J, 1 / (1 + lam i)) := by rfl

/-- The Theorem 6 volume sum `∑_{J ⊆ Fin n} c_J^{(n)} Υ_{|J|}^N Φ_J^{\mathrm{neg}}
  Φ_{Jᶜ}^{\mathrm{neg}}` (`\label{eq:e220289}`–`\label{eq:e220291}`). -/
noncomputable def negPaperVolumeSum {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ J : Finset (Fin n),
    signCoeff n J * upsilonPow (fun i ↦ |lam i|) J N *
      negPaperPhiFactor lam J * negPaperPhiFactor lam Jᶜ

/-- Definitional unfolding of `negPaperVolumeSum`. -/
theorem negPaperVolumeSum_def {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    negPaperVolumeSum N lam = ∑ J : Finset (Fin n),
      signCoeff n J * upsilonPow (fun i ↦ |lam i|) J N *
        negPaperPhiFactor lam J * negPaperPhiFactor lam Jᶜ := by rfl

private lemma negPaperPhiFactor_eq_phiFactor_abs_rev {n : ℕ} {lam : Fin n → ℝ}
    (hneg : ∀ i, lam i < 0) (hgt : ∀ i, -1 < lam i) (hmono : StrictMono lam)
    (J : Finset (Fin n)) :
    negPaperPhiFactor lam J =
      phiFactor (fun i ↦ |lam (Fin.rev i)|) (J.map Fin.revPerm.toEmbedding) := by
  let μ : Fin n → ℝ := fun i ↦ |lam (Fin.rev i)|
  let K : Finset (Fin n) := J.map Fin.revPerm.toEmbedding
  have hsingle : (∏ i ∈ J, 1 / (1 + lam i)) = ∏ k ∈ K, 1 / (1 - μ k) := by
    rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, μ, Fin.rev_rev, abs_of_neg (hneg i)]
    ring
  have hpair_pos : 0 ≤ ∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k),
      (lam k - lam i) / (1 - lam i * lam k) := by
    refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun k hk ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp hk).2
    have hprod_lt : lam i * lam k < 1 := by
      have h1 : 0 < -lam i := neg_pos.mpr (hneg i)
      have h2 : 0 < -lam k := neg_pos.mpr (hneg k)
      calc lam i * lam k = (-lam i) * (-lam k) := by ring
        _ < 1 * 1 := mul_lt_mul'' (by linarith [hgt i]) (by linarith [hgt k])
            (le_of_lt h1) (le_of_lt h2)
        _ = 1 := one_mul 1
    exact div_nonneg (le_of_lt (sub_pos.mpr (hmono hik))) (sub_nonneg.mpr (le_of_lt hprod_lt))
  have hpair_eq : (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k),
      (lam k - lam i) / (1 - lam i * lam k)) =
      ∏ k₁ ∈ K, ∏ k₂ ∈ K.filter (fun k₂ ↦ k₁ < k₂),
        (μ k₂ - μ k₁) / (1 - μ k₁ * μ k₂) := by
    rw [Finset.prod_map]
    have hinner : ∀ i₂ ∈ J,
        (∏ k₂ ∈ K.filter (fun k₂ ↦ Fin.rev i₂ < k₂),
          (μ k₂ - μ (Fin.rev i₂)) / (1 - μ (Fin.rev i₂) * μ k₂)) =
        ∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂),
          (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂) := fun i₂ _ ↦ by
      have hfilt : K.filter (fun k₂ ↦ Fin.rev i₂ < k₂) =
          (J.filter (fun i₁ ↦ i₁ < i₂)).map Fin.revPerm.toEmbedding := by
        ext x; simp only [K, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
          Fin.revPerm_apply]
        exact ⟨fun ⟨⟨i₁, hi₁, hix⟩, hlt⟩ ↦ ⟨i₁, ⟨hi₁, Fin.rev_lt_rev.mp (hix ▸ hlt)⟩, hix⟩,
          fun ⟨i₁, ⟨hi₁, hlt⟩, hix⟩ ↦ ⟨⟨i₁, hi₁, hix⟩, hix ▸ Fin.rev_lt_rev.mpr hlt⟩⟩
      rw [hfilt, Finset.prod_map]; refine Finset.prod_congr rfl fun i₁ _ ↦ ?_
      simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, μ, Fin.rev_rev,
        abs_of_neg (hneg i₁), abs_of_neg (hneg i₂)]; ring
    have houter : (∏ x ∈ J, ∏ k₂ ∈ K.filter (fun k₂ ↦ (Fin.revPerm.toEmbedding x) < k₂),
        (μ k₂ - μ (Fin.revPerm.toEmbedding x)) / (1 - μ (Fin.revPerm.toEmbedding x) * μ k₂)) =
        ∏ i₂ ∈ J, ∏ i₁ ∈ J.filter (fun i₁ ↦ i₁ < i₂),
          (lam i₂ - lam i₁) / (1 - lam i₁ * lam i₂) :=
      Finset.prod_congr rfl fun i₂ hi₂ ↦ hinner i₂ hi₂
    rw [houter, prod_lt_comm]
  rw [negPaperPhiFactor_def, phiFactor_def, abs_of_nonneg hpair_pos, hpair_eq, hsingle]

/-- **Relation between `negPaperVolumeSum` and `analyticalVolumeSum` for `-1 < λ_1 < ⋯ < λ_n < 0`**:
each `J`-summand carries the extra parity factor `(-1)^{(n+1)|J|}` relative to
`analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|)`. -/
theorem negPaperVolumeSum_eq_of_neg_gt_neg_one {n : ℕ} (N : ℕ) {lam : Fin n → ℝ}
    (hneg : ∀ i, lam i < 0) (hgt : ∀ i, -1 < lam i) (hmono : StrictMono lam) :
    negPaperVolumeSum N lam =
      ∑ J : Finset (Fin n),
        (-1 : ℝ) ^ ((n + 1) * J.card) *
          signCoeff n (J.map Fin.revPerm.toEmbedding) *
          upsilonPow (fun i ↦ |lam (Fin.rev i)|) (J.map Fin.revPerm.toEmbedding) N *
          phiFactor (fun i ↦ |lam (Fin.rev i)|) (J.map Fin.revPerm.toEmbedding) *
          phiFactor (fun i ↦ |lam (Fin.rev i)|) (J.map Fin.revPerm.toEmbedding)ᶜ := by
  rw [negPaperVolumeSum_def]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hcompl : (J.map Fin.revPerm.toEmbedding)ᶜ = Jᶜ.map Fin.revPerm.toEmbedding := by
    ext x; simp
  have hups : upsilonPow (fun i ↦ |lam i|) J N =
      upsilonPow (fun i ↦ |lam (Fin.rev i)|) (J.map Fin.revPerm.toEmbedding) N := by
    rw [upsilonPow_def, upsilonPow_def, Finset.prod_map]; simp
  have hsign : signCoeff n J =
      (-1 : ℝ) ^ ((n + 1) * J.card) * signCoeff n (J.map Fin.revPerm.toEmbedding) := by
    rw [signCoeff_map_rev, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow,
      one_mul]
  rw [hcompl, hups, hsign, negPaperPhiFactor_eq_phiFactor_abs_rev hneg hgt hmono J,
    negPaperPhiFactor_eq_phiFactor_abs_rev hneg hgt hmono Jᶜ]

/-- For odd dimension `n` and `-1 < λ_1 < ⋯ < λ_n < 0`, `negPaperVolumeSum N lam` coincides with
`analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|)`. -/
theorem negPaperVolumeSum_eq_of_odd {n : ℕ} (N : ℕ) {lam : Fin n → ℝ} (hodd : Odd n)
    (hneg : ∀ i, lam i < 0) (hgt : ∀ i, -1 < lam i) (hmono : StrictMono lam) :
    negPaperVolumeSum N lam = analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|) := by
  rw [negPaperVolumeSum_eq_of_neg_gt_neg_one N hneg hgt hmono, analyticalVolumeSum_def]
  refine (Finset.sum_bij (fun (J : Finset (Fin n)) _ ↦ J.map Fin.revPerm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.revPerm.toEmbedding h)
    (fun K _ ↦ ⟨K.map Fin.revPerm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩)
    (fun J _ ↦ ?_)).symm
  have heven : Even ((n + 1) * J.card) := (hodd.add_odd odd_one).mul_right J.card
  have hmap : (J.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = J := by ext x; simp
  simp only [Finset.card_map, hmap]
  rw [heven.neg_one_pow, one_mul]

/-- **Theorem 6 (repaired Lebesgue volume formula for all-negative eigenvalues)**:
`volume.real (singleInputReachableRegion A b N) =
  2 ^ n * |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| * analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|)`. -/
theorem volumeReal_singleInputReachableRegion_of_neg {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ) (N : ℕ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hneg : ∀ i, lam i < 0) (hmono : StrictMono lam)
    (hne_neg1 : ∀ i, lam i ≠ -1) (hprod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    volume.real (singleInputReachableRegion A b N) =
      2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| *
        analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|) := by
  let μ : Fin n → ℝ := fun i ↦ |lam (Fin.rev i)|
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ abs_pos.mpr (ne_of_lt (hneg (Fin.rev i)))
  have hμ_mono : StrictMono μ := fun i j hij ↦ by
    simp only [μ, abs_of_neg (hneg _)]; exact neg_lt_neg (hmono (Fin.rev_lt_rev.mpr hij))
  have hμ1 : ∀ i, μ i ≠ 1 := fun i h ↦ by
    simp only [μ, abs_of_neg (hneg (Fin.rev i))] at h; exact hne_neg1 (Fin.rev i) (by linarith)
  have hμ2 : ∀ i j, i < j → μ i * μ j ≠ 1 := fun i j hij h ↦ by
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    simp only [μ, abs_of_neg (hneg _)] at h
    exact hprod_ne1 (Fin.rev j) (Fin.rev i) hrev (by linear_combination h)
  have habs_rev : |volumeFactorSum N (fun i ↦ |lam i|)| = analyticalVolumeSum N μ := by
    have hperm : volumeFactorSum N (fun i ↦ |lam i|) =
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℝ) * volumeFactorSum N μ := by
      rw [volumeFactorSum_def, volumeFactorSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      have hmat : quasiVandermondeMatrix (fun i ↦ |lam i|) (fun j ↦ (ι j : ℕ)) =
          (quasiVandermondeMatrix μ (fun j ↦ (ι j : ℕ))).submatrix Fin.revPerm id := by
        ext i j; simp [quasiVandermondeMatrix_apply, μ]
      rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_permute]
    have hsign : |(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
        simp [h]
    rw [hperm, abs_mul, hsign, one_mul,
      abs_of_nonneg (volumeFactorSum_nonneg_of_strictMono N hμ_pos hμ_mono),
      volumeFactorSum_eq_analyticalVolumeSum_all N μ hμ1 hμ2]
  rw [volumeReal_singleInputReachableRegion_of_conj W A b N hW, hdiag,
    volumeReal_singleInputReachableRegion_diagonal_of_neg (W *ᵥ b) N hneg hmono.injective,
    habs_rev]
  ring

/-- **Volume of the `[0, 1]`-parameterized controllability zonotope `E_n(P_N)` for all-negative
eigenvalues**: unlike the `[-1, 1]`-bounded `singleInputReachableRegion`
which carries the `2^n` factor, the `[0, 1]`-parameterized `controllabilityZonotope` satisfies
`volume.real (controllabilityZonotope A (singleInputMatrix b) N) =
  |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| * analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|)`
(reflecting the Definition 2 scaling relation `\label{eq:e220205}`). -/
theorem volumeReal_singleInputControllabilityZonotope_of_neg {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ) (N : ℕ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hneg : ∀ i, lam i < 0) (hmono : StrictMono lam)
    (hne_neg1 : ∀ i, lam i ≠ -1) (hprod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1) :
    volume.real (controllabilityZonotope A (singleInputMatrix b) N) =
      |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| *
        analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|) := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  refine mul_left_cancel₀ h2n ?_
  rw [← volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope A (singleInputMatrix b) N,
    ← singleInputReachableRegion_def,
    volumeReal_singleInputReachableRegion_of_neg b N hW hdiag hneg hmono hne_neg1 hprod_ne1]
  ring

/-- **Counterexample to Theorem 6 (`\label{eq:e220288}`–`\label{eq:e220291}`) in even dimension**:
for `n = 2, N = 2, A = Matrix.diagonal ![-3, -2], b = ![1, 1]`,
`volume.real (singleInputReachableRegion A b 2) = 4`, whereas `negPaperVolumeSum` gives
`-4 ≠ 4`. -/
theorem errata_thm6_even_dim_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, -2]
    let b : Fin 2 → ℝ := ![1, 1]
    volume.real (singleInputReachableRegion A b 2) = 4 ∧
      (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det| *
        |∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
        negPaperVolumeSum 2 ![-3, -2] = -4 ∧
      volume.real (singleInputReachableRegion A b 2) ≠
        (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det| *
          |∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
          negPaperVolumeSum 2 ![-3, -2] := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, -2]
  set b : Fin 2 → ℝ := ![1, 1]
  have hvol : volume.real (singleInputReachableRegion A b 2) = 4 := by
    rw [volumeReal_singleInputReachableRegion_diagonal_of_neg b 2
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all),
      volumeFactorSum_self]
    simp only [b, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j)) = {1} := by decide
    have h1 : (Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j)) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty]; norm_num
  have hp0 : negPaperPhiFactor ![-3, -2] ∅ = 1 := by simp [negPaperPhiFactor_def]
  have hp1 : negPaperPhiFactor ![-3, -2] {0} = -1 / 2 := by
    rw [negPaperPhiFactor_def]; simp only [Finset.prod_singleton]
    have hf : ({0} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = ∅ := by decide
    rw [hf, Finset.prod_empty]; norm_num
  have hp2 : negPaperPhiFactor ![-3, -2] {1} = -1 := by
    rw [negPaperPhiFactor_def]; simp only [Finset.prod_singleton]
    have hf : ({1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by decide
    rw [hf, Finset.prod_empty]; norm_num
  have hp12 : negPaperPhiFactor ![-3, -2] {0, 1} = 1 / 10 := by
    rw [negPaperPhiFactor_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hf0 : (({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (0 : Fin 2) < k)) = {1} := by
      decide
    have hf1 : (({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (1 : Fin 2) < k)) = ∅ := by
      decide
    rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty]; norm_num
  have hsum : negPaperVolumeSum 2 ![-3, -2] = -1 := by
    rw [negPaperVolumeSum_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have hc_empty : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have hc01 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hc_empty, hc0, hc1, hc01,
      hp0, hp1, hp2, hp12]
    simp only [signCoeff_def, upsilonPow_def, Finset.prod_empty, Finset.prod_singleton,
      Finset.sum_empty, Finset.sum_singleton, Finset.card_empty, Finset.card_singleton,
      Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Fin.val_zero, Fin.val_one]
    norm_num
  have hrhs : (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det| *
      |∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
      negPaperVolumeSum 2 ![-3, -2] = -4 := by
    rw [hsum]; simp [b]; norm_num
  refine ⟨hvol, hrhs, ?_⟩
  rw [hvol, hrhs]; norm_num

end Papers.arxiv_2210_08480
