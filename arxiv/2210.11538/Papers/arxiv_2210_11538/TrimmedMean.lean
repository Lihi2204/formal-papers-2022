module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.Defs
public import Papers.arxiv_2210_11538.Calculus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Deterministic `trimmedMean` Error Bounds and Inexact GD Stability

Deterministic coordinate-wise and Euclidean deviation bounds for `trimmedMean1D` and
`trimmedMeanFinset`, together with deterministic contraction bounds for `localTrainGD` and
`trimmedMeanGD` under uniform gradient approximation error (`arXiv:2210.11538v1`, Section 4 and
Appendix D.6–D.7):

1. **1D and Euclidean trimmed-mean robustness**: `trimmedMean1D_abs_sub_le` and
   `trimmedMeanFinset_norm_sub_le` (`Yin–Chen–Kannan–Bartlett`, 2018) bounding the deviation of
   `trimmedMeanFinset β S xs` from `μ₀` whenever a good subset `R_good ⊆ S` leaves at most
   `β * |S|` outliers.
2. **Gradient-deviation stability for `trimmedMeanGD` and `localTrainGD`**: specializing
   `norm_iterate_projGDStep_sub_le_rpow` to projected gradient descent with `trimmedMeanFinset`
   over `empGrad` and with `localTrainGD` over `empGrad`.

## Main declarations

* `Papers.arxiv_2210_11538.trimmedMean1D_abs_sub_le`,
  `Papers.arxiv_2210_11538.trimmedMeanFinset_norm_sub_le`,
  `Papers.arxiv_2210_11538.norm_localTrainGD_sub_le`,
  `Papers.arxiv_2210_11538.norm_trimmedMeanGD_sub_le`.

## Source correspondence

* `proof.tex`: Appendix C.1,
  Appendix D.6, and Appendix D.7.

## Formalization Notes

None in the deterministic bounds proved here; statistical concentration and heterogeneity error
terms appear in `Concentration.lean`, `InitProb.lean`, `Errata.lean`, and `ErrataConvergence.lean`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2210_11538

section TrimmedMeanDeterministic

private lemma trimmedMean1D_card_lt {J : ℕ} (hJ : 0 < J) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1 / 2) :
    2 * Nat.floor (β * (J : ℝ)) < J := by
  have hq : (Nat.floor (β * (J : ℝ)) : ℝ) ≤ β * (J : ℝ) :=
    Nat.floor_le (mul_nonneg hβ0 (Nat.cast_nonneg J))
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hlt : (2 * Nat.floor (β * (J : ℝ)) : ℝ) < (J : ℝ) := by
    calc
      (2 * Nat.floor (β * (J : ℝ)) : ℝ) = 2 * (Nat.floor (β * (J : ℝ)) : ℝ) := by norm_cast
      _ ≤ 2 * (β * (J : ℝ)) := by linarith
      _ < 2 * ((1 / 2 : ℝ) * (J : ℝ)) := by nlinarith
      _ = (J : ℝ) := by ring
  exact_mod_cast hlt

/-- Yin–Chen–Kannan–Bartlett (`2018`) deterministic 1D trimmed-mean bound: if `v : Fin J → ℝ`
(`0 < J`), `0 ≤ β < 1/2`, and a subset `S_good` of good indices has at most `β * J` bad indices
(`((Finset.univ \ S_good).card : ℝ) ≤ β * J`) with `S_good`-mean deviation at most `r` from `μ₀`
and pointwise deviation at most `s`, then
`|trimmedMean1D β v - μ₀| ≤ (r + 3 * β * s) / (1 - 2 * β)`. -/
theorem trimmedMean1D_abs_sub_le {J : ℕ} (hJ : 0 < J) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (v : Fin J → ℝ) (μ₀ : ℝ) (S_good : Finset (Fin J))
    (hbad : ((Finset.univ \ S_good).card : ℝ) ≤ β * (J : ℝ))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hmean : |(1 / (S_good.card : ℝ)) * ∑ j ∈ S_good, (v j - μ₀)| ≤ r)
    (hpt : ∀ j ∈ S_good, |v j - μ₀| ≤ s) :
    |trimmedMean1D β v - μ₀| ≤ (r + 3 * β * s) / (1 - 2 * β) := by
  classical
  let q : ℕ := Nat.floor (β * (J : ℝ))
  have hq_le_nat : (Finset.univ \ S_good).card ≤ q := Nat.le_floor hbad
  have h2q : 2 * q < J := trimmedMean1D_card_lt hJ hβ0 hβ1
  have hq_real : (q : ℝ) ≤ β * (J : ℝ) := Nat.floor_le (mul_nonneg hβ0 (Nat.cast_nonneg J))
  let σ := Tuple.sort v
  let idxFn : Fin (J - 2 * q) → Fin J := fun t ↦ σ ⟨q + t.1, by omega⟩
  have hidx_inj : Function.Injective idxFn := by
    intro t₁ t₂ h
    have h1 := congrArg Fin.val (σ.injective h)
    dsimp at h1
    exact Fin.ext (by omega)
  let I_mid : Finset (Fin J) := Finset.univ.image idxFn
  have hI_card : I_mid.card = J - 2 * q := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have hI_pos : 0 < I_mid.card := by omega
  have hI_real_pos : (0 : ℝ) < (I_mid.card : ℝ) := Nat.cast_pos.mpr hI_pos
  have hI_lower : (1 - 2 * β) * (J : ℝ) ≤ (I_mid.card : ℝ) := by
    rw [hI_card, Nat.cast_sub (by omega)]
    push_cast
    nlinarith
  have hsum_eq : ∑ t : Fin (J - 2 * q), v (idxFn t) = ∑ j ∈ I_mid, v j := by
    symm
    exact Finset.sum_image (f := v) fun x _ y _ h ↦ hidx_inj h
  have htm_sub : trimmedMean1D β v - μ₀ = (1 / (I_mid.card : ℝ)) * ∑ j ∈ I_mid, (v j - μ₀) := by
    rw [trimmedMean1D_def]
    dsimp only
    change (1 / ((J - 2 * q : ℕ) : ℝ)) * ∑ t : Fin (J - 2 * q), v (idxFn t) - μ₀ = _
    rw [hsum_eq, ← hI_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    have hmu : (1 / (I_mid.card : ℝ)) * ((I_mid.card : ℝ) * μ₀) = μ₀ := by
      field_simp [hI_real_pos.ne']
    rw [hmu]
  have hpt_mid : ∀ j ∈ I_mid, |v j - μ₀| ≤ s := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
    let L_fn : Fin (q + 1) → Fin J := fun u ↦ σ ⟨u.1, by omega⟩
    have hL_inj : Function.Injective L_fn := by
      intro u₁ u₂ h
      exact Fin.ext (by have := congrArg Fin.val (σ.injective h); dsimp at this; omega)
    let L_set : Finset (Fin J) := Finset.univ.image L_fn
    have hL_card : L_set.card = q + 1 := by
      rw [Finset.card_image_of_injective _ hL_inj, Finset.card_fin]
    have hL_good : (L_set ∩ S_good).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : L_set ⊆ Finset.univ \ S_good := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩
        have hxmem : x ∈ (∅ : Finset (Fin J)) := hne ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩
        simp at hxmem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨g_lo, hg_lo_mem⟩ := hL_good
    have hg_lo_L : g_lo ∈ L_set := (Finset.mem_inter.mp hg_lo_mem).1
    have hg_lo_S : g_lo ∈ S_good := (Finset.mem_inter.mp hg_lo_mem).2
    rcases Finset.mem_image.mp hg_lo_L with ⟨u_lo, _, rfl⟩
    have hlo_le : v (L_fn u_lo) ≤ v (idxFn t) :=
      Tuple.monotone_sort v (show (⟨u_lo.1, by omega⟩ : Fin J) ≤ ⟨q + t.1, by omega⟩ by
        simp [Fin.le_def]; omega)
    let U_fn : Fin (q + 1) → Fin J := fun u ↦ σ ⟨J - 1 - u.1, by omega⟩
    have hU_inj : Function.Injective U_fn := by
      intro u₁ u₂ h
      have hval := congrArg Fin.val (σ.injective h)
      exact Fin.ext (by dsimp at hval; omega)
    let U_set : Finset (Fin J) := Finset.univ.image U_fn
    have hU_card : U_set.card = q + 1 := by
      rw [Finset.card_image_of_injective _ hU_inj, Finset.card_fin]
    have hU_good : (U_set ∩ S_good).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : U_set ⊆ Finset.univ \ S_good := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩
        have hxmem : x ∈ (∅ : Finset (Fin J)) := hne ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩
        simp at hxmem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨g_hi, hg_hi_mem⟩ := hU_good
    have hg_hi_U : g_hi ∈ U_set := (Finset.mem_inter.mp hg_hi_mem).1
    have hg_hi_S : g_hi ∈ S_good := (Finset.mem_inter.mp hg_hi_mem).2
    rcases Finset.mem_image.mp hg_hi_U with ⟨u_hi, _, rfl⟩
    have hle_hi : v (idxFn t) ≤ v (U_fn u_hi) :=
      Tuple.monotone_sort v (show (⟨q + t.1, by omega⟩ : Fin J) ≤ ⟨J - 1 - u_hi.1, by omega⟩ by
        simp [Fin.le_def]; omega)
    have hlo_b := abs_le.mp (hpt _ hg_lo_S)
    have hhi_b := abs_le.mp (hpt _ hg_hi_S)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_decomp : ∑ j ∈ I_mid, (v j - μ₀) =
      ∑ j ∈ S_good, (v j - μ₀) - ∑ j ∈ S_good \ I_mid, (v j - μ₀) +
        ∑ j ∈ I_mid \ S_good, (v j - μ₀) := by
    have h1 := Finset.sum_sdiff (s₁ := S_good ∩ I_mid) (s₂ := I_mid) Finset.inter_subset_right
      (f := fun j ↦ v j - μ₀)
    have h2 := Finset.sum_sdiff (s₁ := S_good ∩ I_mid) (s₂ := S_good) Finset.inter_subset_left
      (f := fun j ↦ v j - μ₀)
    have hs1 : I_mid \ (S_good ∩ I_mid) = I_mid \ S_good := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hs2 : S_good \ (S_good ∩ I_mid) = S_good \ I_mid := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hs1] at h1
    rw [hs2] at h2
    linarith
  have hS_good_le_J : (S_good.card : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S_good).trans_eq (Finset.card_fin J)
  have hterm1 : |∑ j ∈ S_good, (v j - μ₀)| ≤ (J : ℝ) * r := by
    by_cases hSg : S_good.card = 0
    · rw [Finset.card_eq_zero.mp hSg]
      simp only [Finset.sum_empty, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg J) hr
    · have hSg_pos : (0 : ℝ) < (S_good.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSg)
      have hmul : |∑ j ∈ S_good, (v j - μ₀)| ≤ (S_good.card : ℝ) * r := by
        have h1 : |∑ j ∈ S_good, (v j - μ₀)| =
            (S_good.card : ℝ) * |(1 / (S_good.card : ℝ)) * ∑ j ∈ S_good, (v j - μ₀)| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hSg_pos), ← mul_assoc,
            mul_one_div_cancel hSg_pos.ne', one_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hmean hSg_pos.le
      exact hmul.trans (mul_le_mul_of_nonneg_right hS_good_le_J hr)
  have hcard_sdiff1 : (S_good \ I_mid).card ≤ 2 * q := by
    have hsub : S_good \ I_mid ⊆ Finset.univ \ I_mid :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl _)
    have hle := Finset.card_le_card hsub
    have hsdiff : (Finset.univ \ I_mid).card + I_mid.card = (Finset.univ : Finset (Fin J)).card :=
      Finset.card_sdiff_add_card_inter Finset.univ I_mid |> fun h ↦ by
        simpa [Finset.univ_inter] using h
    have hJcard : (Finset.univ : Finset (Fin J)).card = J := Finset.card_fin J
    omega
  have hcard_sdiff2 : (I_mid \ S_good).card ≤ q := by
    have hsub : I_mid \ S_good ⊆ Finset.univ \ S_good :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl _)
    exact (Finset.card_le_card hsub).trans hq_le_nat
  have hterm2 : |∑ j ∈ S_good \ I_mid, (v j - μ₀)| ≤ (2 * q : ℝ) * s := by
    calc
      |∑ j ∈ S_good \ I_mid, (v j - μ₀)|
        ≤ ∑ j ∈ S_good \ I_mid, |v j - μ₀| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S_good \ I_mid, s := by
          refine Finset.sum_le_sum fun j hj ↦ hpt j (Finset.mem_sdiff.mp hj).1
      _ = ((S_good \ I_mid).card : ℝ) * s := by simp
      _ ≤ (2 * q : ℝ) * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs
          exact_mod_cast hcard_sdiff1
  have hterm3 : |∑ j ∈ I_mid \ S_good, (v j - μ₀)| ≤ (q : ℝ) * s := by
    calc
      |∑ j ∈ I_mid \ S_good, (v j - μ₀)|
        ≤ ∑ j ∈ I_mid \ S_good, |v j - μ₀| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ I_mid \ S_good, s := by
          refine Finset.sum_le_sum fun j hj ↦ hpt_mid j (Finset.mem_sdiff.mp hj).1
      _ = ((I_mid \ S_good).card : ℝ) * s := by simp
      _ ≤ (q : ℝ) * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs
          exact_mod_cast hcard_sdiff2
  have hsum_abs : |∑ j ∈ I_mid, (v j - μ₀)| ≤ (J : ℝ) * (r + 3 * β * s) := by
    calc
      |∑ j ∈ I_mid, (v j - μ₀)|
        ≤ |∑ j ∈ S_good, (v j - μ₀) - ∑ j ∈ S_good \ I_mid, (v j - μ₀)| +
            |∑ j ∈ I_mid \ S_good, (v j - μ₀)| := by
          rw [hsum_decomp]; exact abs_add_le _ _
      _ ≤ |∑ j ∈ S_good, (v j - μ₀)| + |∑ j ∈ S_good \ I_mid, (v j - μ₀)| +
            |∑ j ∈ I_mid \ S_good, (v j - μ₀)| := by
          linarith [abs_sub (∑ j ∈ S_good, (v j - μ₀)) (∑ j ∈ S_good \ I_mid, (v j - μ₀))]
      _ ≤ (J : ℝ) * r + (2 * q : ℝ) * s + (q : ℝ) * s := by linarith
      _ = (J : ℝ) * r + 3 * (q : ℝ) * s := by ring
      _ ≤ (J : ℝ) * r + 3 * (β * (J : ℝ)) * s := by
          gcongr
      _ = (J : ℝ) * (r + 3 * β * s) := by ring
  have hnum_nonneg : 0 ≤ (J : ℝ) * (r + 3 * β * s) := by positivity
  have hden_pos : 0 < 1 - 2 * β := by linarith
  rw [htm_sub, abs_mul, abs_of_pos (one_div_pos.mpr hI_real_pos)]
  calc
    (1 / (I_mid.card : ℝ)) * |∑ j ∈ I_mid, (v j - μ₀)|
      ≤ (1 / (I_mid.card : ℝ)) * ((J : ℝ) * (r + 3 * β * s)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ ≤ (1 / ((1 - 2 * β) * (J : ℝ))) * ((J : ℝ) * (r + 3 * β * s)) := by
        refine mul_le_mul_of_nonneg_right ?_ hnum_nonneg
        exact one_div_le_one_div_of_le (mul_pos hden_pos (Nat.cast_pos.mpr hJ)) hI_lower
    _ = (r + 3 * β * s) / (1 - 2 * β) := by
        have hJ_ne : (J : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ).ne'
        field_simp [hden_pos.ne', hJ_ne]

/-- Euclidean coordinate-wise `trimmedMeanFinset` error bound over a finite index set `S`: if
`S.Nonempty`, `0 ≤ β < 1/2`, `R_good ⊆ S` leaves at most `β * S.card` outliers, and every
coordinate `k : Fin d` of `(xs i - μ₀)` has `R_good`-mean deviation at most `r` and pointwise
deviation at most `s`, then
`‖trimmedMeanFinset β S xs - μ₀‖ ≤ √d * ((r + 3 * β * s) / (1 - 2 * β))`. -/
theorem trimmedMeanFinset_norm_sub_le {d : ℕ} {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (xs : α → EuclideanSpace ℝ (Fin d)) (μ₀ : EuclideanSpace ℝ (Fin d))
    (R_good : Finset α) (hRsub : R_good ⊆ S)
    (hbad : ((S \ R_good).card : ℝ) ≤ β * (S.card : ℝ))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hmean : ∀ k : Fin d,
      |(1 / (R_good.card : ℝ)) * ∑ i ∈ R_good, coord (xs i - μ₀) k| ≤ r)
    (hpt : ∀ i ∈ R_good, ∀ k : Fin d, |coord (xs i - μ₀) k| ≤ s) :
    ‖trimmedMeanFinset β S xs - μ₀‖ ≤ Real.sqrt d * ((r + 3 * β * s) / (1 - 2 * β)) := by
  classical
  have hden_pos : 0 < 1 - 2 * β := by linarith
  have hbound_nonneg : 0 ≤ (r + 3 * β * s) / (1 - 2 * β) := by positivity
  refine norm_le_sqrt_mul_bound _ hbound_nonneg fun k ↦ ?_
  rw [coord_sub, trimmedMeanFinset_def, coord_trimmedMean]
  let e := S.equivFin
  let S_good_fin : Finset (Fin S.card) :=
    Finset.univ.filter fun j : Fin S.card ↦ (e.symm j).1 ∈ R_good
  have hS_good_card : S_good_fin.card = R_good.card := by
    let f : R_good → S_good_fin := fun x ↦ ⟨e ⟨x.1, hRsub x.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · have h1 := congrArg (fun j : S_good_fin ↦ (e.symm j.1).1) h
        simpa [f, e] using Subtype.ext h1
      · refine ⟨⟨(e.symm y.1).1, (Finset.mem_filter.mp y.2).2⟩, ?_⟩
        ext
        simp [f, e]
    simpa only [Fintype.card_coe] using (Fintype.card_of_bijective hf_bij).symm
  have hbad_fin : (Finset.univ \ S_good_fin).card = (S \ R_good).card := by
    let g : ↥(Finset.univ \ S_good_fin) → ↥(S \ R_good) := fun y ↦
      ⟨(e.symm y.1).1, Finset.mem_sdiff.mpr ⟨(e.symm y.1).2, fun hmem ↦
        (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun y₁ y₂ h ↦ ?_, fun x ↦ ?_⟩
      · have h1 := congrArg Subtype.val h
        have h2 : e.symm y₁.1 = e.symm y₂.1 := Subtype.ext h1
        exact Subtype.ext (e.symm.injective h2)
      · have hxS : x.1 ∈ S := (Finset.mem_sdiff.mp x.2).1
        have hxR : x.1 ∉ R_good := (Finset.mem_sdiff.mp x.2).2
        refine ⟨⟨e ⟨x.1, hxS⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hf ↦ ?_⟩⟩, ?_⟩
        · have hmem := (Finset.mem_filter.mp hf).2
          simp only [e, Equiv.symm_apply_apply] at hmem
          exact hxR hmem
        · ext
          simp [g, e]
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hg_bij
  have hsum_fin : ∑ j ∈ S_good_fin, (coord (xs (e.symm j).1) k - coord μ₀ k) =
      ∑ i ∈ R_good, coord (xs i - μ₀) k := by
    exact Finset.sum_bij (s := S_good_fin) (t := R_good)
      (i := fun j _ ↦ (e.symm j).1)
      (hi := fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (i_inj := fun j₁ _ j₂ _ h ↦ e.symm.injective (Subtype.ext h))
      (i_surj := fun i hi ↦ ⟨e ⟨i, hRsub hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e, hi]⟩, by simp [e]⟩)
      (h := fun j _ ↦ by rw [← coord_sub])
  have hbad_real : ((Finset.univ \ S_good_fin).card : ℝ) ≤ β * (S.card : ℝ) := by
    rw [hbad_fin]
    exact hbad
  have hmean_fin : |(1 / (S_good_fin.card : ℝ)) *
      ∑ j ∈ S_good_fin, (coord (xs (e.symm j).1) k - coord μ₀ k)| ≤ r := by
    rw [hS_good_card, hsum_fin]
    exact hmean k
  have hpt_fin : ∀ j ∈ S_good_fin, |coord (xs (e.symm j).1) k - coord μ₀ k| ≤ s := by
    intro j hj
    rw [← coord_sub]
    exact hpt _ (Finset.mem_filter.mp hj).2 k
  exact trimmedMean1D_abs_sub_le hS.card_pos hβ0 hβ1
    (fun j ↦ coord (xs (e.symm j).1) k) (coord μ₀ k) S_good_fin hbad_real hr hs hmean_fin hpt_fin

/-- Deterministic iterate error bound for `localTrainGD` under uniform gradient error `Λ` on `𝒲`. -/
theorem norm_localTrainGD_sub_le {d m : ℕ} [NeZero d] {𝒵 : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L η Λ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradPop : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradPop)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {wStar w₀ : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    (hw₀ : w₀ ∈ 𝒲)
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {n : Fin m → ℕ} {samp : (i : Fin m) → Fin (n i) → 𝒵} (i : Fin m)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ w ∈ 𝒲, ‖empGrad gradF n samp i w - gradPop w‖ ≤ Λ) (T : ℕ) :
    ‖localTrainGD 𝒲 gradF n samp η T w₀ i - wStar‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * Λ := by
  rw [localTrainGD_def]
  exact norm_iterate_projGDStep_sub_le_rpow h𝒲 hμ hL hconv hsmooth hη0 hηL hwStar hmin hw₀
    hΛ0 hΛ T

/-- Deterministic iterate error bound for `trimmedMeanGD` under uniform gradient error `Λ` on
`𝒲`. -/
theorem norm_trimmedMeanGD_sub_le {d m : ℕ} [NeZero d] {𝒵 : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L β η Λ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradPop : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradPop)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {wStar w₀ : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    (hw₀ : w₀ ∈ 𝒲)
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {n : Fin m → ℕ} {samp : (i : Fin m) → Fin (n i) → 𝒵} (S : Finset (Fin m))
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ w ∈ 𝒲,
      ‖trimmedMeanFinset β S (fun i ↦ empGrad gradF n samp i w) - gradPop w‖ ≤ Λ)
    (T : ℕ) :
    ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ S - wStar‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * Λ := by
  rw [trimmedMeanGD_def]
  exact norm_iterate_projGDStep_sub_le_rpow h𝒲 hμ hL hconv hsmooth hη0 hηL hwStar hmin hw₀
    hΛ0 hΛ T

end TrimmedMeanDeterministic

end Papers.arxiv_2210_11538

end
