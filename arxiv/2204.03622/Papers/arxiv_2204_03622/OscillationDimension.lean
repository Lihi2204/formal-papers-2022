module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.GraphDimension
public import Papers.arxiv_2204_03622.LacunarySeries

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Papers.arxiv_2204_03622.PeanoCurve

/-!
# Oscillation Lower Bounds, Exact Box Dimensions, and Multiscale Complex Graph Splits

This module establishes the oscillation lower-bound criteria for lower box-counting dimensions of
real function graphs, deduces exact two-sided box dimensions `2 - σ` for Hölder functions with
uniform lower oscillation, evaluates the exact box dimensions `3 / 2` of the base-`65536` lacunary
`1/2`-Hölder series from `LacunarySeries.lean`, and formalizes concrete counterexamples
clarifying subtle hypotheses in Section 3 of Verma, Priyadarshi, and Verma (`arXiv:2204.03622v1`).

## Main declarations

- `Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation`,
  `Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_lower_oscillation`,
  `Metric.hasBoxDim_graphOn_Icc_of_holder_and_lower_oscillation`: lower box dimension `2 - σ` lower
  bounds and exact `HasBoxDim` evaluation for continuous / `σ`-Hölder real functions on `[a, b]`.
- `Real.hasBoxDim_graphOn_lacunaryHalfHolder`, `Real.hasBoxDim_graphOn_altLacunaryOne`,
  `Real.hasBoxDim_graphOn_altLacunaryTwo`: exact box dimension `3 / 2` on `[0, 1]` for the
  canonical and alternating lacunary `1/2`-Hölder component functions.
- `Complex.altLacunaryComplex`, `Complex.altLacunaryComplex_def`, `Complex.altLacunaryComplex_re`,
  `Complex.altLacunaryComplex_im`, `Complex.continuous_altLacunaryComplex`,
  `Complex.holderWith_altLacunaryComplex`, `Complex.lowerBoxDim_graphOn_altLacunaryComplex`,
  `Complex.upperBoxDim_graphOn_altLacunaryComplex_ge`,
  `Complex.not_hasBoxDim_graphOn_altLacunaryComplex`: multiscale complex-valued `1/2`-Hölder
  function whose graph over `[0, 1]` satisfies `lowerBoxDim = 3 / 2 < 27 / 16 ≤ upperBoxDim`.
- `Real.sparseCoeff`, `Real.sparseCoeff_def`, `Real.sparseCoeff_bounds`, `Real.sparseLacunary`,
  `Real.sparseLacunary_def`, `Real.continuous_sparseLacunary`, `Real.sparseLacunary_zero`,
  `Real.sparseLacunary_one`, `Real.holderWith_sparseLacunary`,
  `Real.exists_strict_oscillation_sparseLacunary`, `Real.lowerBoxDim_graphOn_sparseLacunary`:
  sparse-active `1/2`-Hölder lacunary function witnessing `lowerBoxDim = 1` under strict
  `|t₁ - t₂| ^ (1 / 2)` lower oscillation.
- `Complex.exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`,
  `Complex.exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`: counterexamples
  on `[2, 3]` when Lipschitz continuity of the imaginary part holds only on `[0, 1]` (first for
  `upperBoxDim`, and second for all four dimensions `dimH`, `lowerBoxDim`, `upperBoxDim`, and
  `packingDim` via `Real.peanoFst`).

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, lines 296–316 and 453–519):
- Section 3, Lemma 3.4 (lines 296–316):
  `Complex.exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`,
  `Complex.exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`.
- Section 3, Theorem 3.11 (lines 453–519):
  `Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation`,
  `Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_lower_oscillation`,
  `Metric.hasBoxDim_graphOn_Icc_of_holder_and_lower_oscillation`,
  `Real.hasBoxDim_graphOn_lacunaryHalfHolder`, `Real.hasBoxDim_graphOn_altLacunaryOne`,
  `Real.hasBoxDim_graphOn_altLacunaryTwo`, `Complex.not_hasBoxDim_graphOn_altLacunaryComplex`,
  `Real.lowerBoxDim_graphOn_sparseLacunary`.

## Formalization Notes

- In Lemma 3.4 (`arXiv:2204.03622v1`, `main.tex` line 297), `h` is assumed Lipschitz on `[0, 1]`
  rather than `[a, b]`; `Complex.exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`
  shows on `[2, 3]` that this permits `upperBoxDim = 3 / 2 ≠ 1` on the combined graphs, and
  `Complex.exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one` strengthens this
  via `Real.peanoFst` so that all four dimensions (`dimH`, `lowerBoxDim`, `upperBoxDim`,
  `packingDim`) of the combined graphs equal `3 / 2 ≠ 1`.
- In Theorem 3.11 (`main.tex` line 463), the oscillation hypothesis writes
  `l_{f_i} |t₁ - t₂| ^ σ` instead of `l_{f_i} δ ^ σ` (used on lines 501–516);
  `Real.exists_strict_oscillation_sparseLacunary` and `Real.lowerBoxDim_graphOn_sparseLacunary`
  show that `|t₁ - t₂| ^ (1 / 2)` allows `lowerBoxDim = 1`.
- In Theorem 3.11 (`main.tex` line 464), writing `dim_B(G(f^α)) ≥ 2 - σ`
  implicitly asserts existence of the two-sided box dimension of the complex graph;
  `Complex.not_hasBoxDim_graphOn_altLacunaryComplex` shows that two `1/2`-Hölder components with
  uniform `δ ^ (1 / 2)` lower oscillation can yield `lowerBoxDim = 3 / 2 < 27 / 16 ≤ upperBoxDim`.
-/

public section

open Bornology Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

/-! ### 1. Subinterval Uniform Lower Oscillation and Exact Box Dimension of Real Graphs -/

namespace Metric

open _root_.Metric

section SubintervalOscillation

private lemma abs_sub_eq_max_sub_min (x y : ℝ) : |x - y| = max x y - min x y := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (by linarith), max_eq_right hxy, min_eq_left hxy]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hyx, min_eq_right hyx]

private lemma isBounded_graphOn_Icc_of_continuous {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y}
    (hf : Continuous f) (a b : ℝ) : Bornology.IsBounded (Set.graphOn f (Icc a b)) := by
  have himg : Set.graphOn f (Icc a b) = (fun x : ℝ ↦ (x, f x)) '' Icc a b := by
    ext ⟨x, y⟩; simp [Set.graphOn]
  rw [himg]; exact (isCompact_Icc.image (continuous_id.prodMk hf)).isBounded

private lemma card_le_coveringNumber_of_sep {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {A : Set X} {ε : ℝ≥0} {P : ι → X} (hsub : ∀ i, P i ∈ A)
    (hdist : ∀ i j, i ≠ j → 2 * (ε : ℝ) < dist (P i) (P j)) :
    ((Fintype.card ι : ℕ) : ℕ∞) ≤ coveringNumber ε A := by
  classical
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    by_contra hne; have hlt := hdist i j hne; rw [hij, dist_self] at hlt; linarith [ε.coe_nonneg]
  let F : Finset X := Finset.univ.image P
  have hF_sub : (F : Set X) ⊆ A := by
    rintro _ hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hsub i
  have hF_sep : IsSeparated (2 * ε) (F : Set X) := by
    rintro _ hx _ hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      (hdist i j fun h ↦ hne (congrArg P h))
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] at hlt
    rw [edist_dist]; exact hlt
  have hF_card : (F : Set X).encard = (Fintype.card ι : ℕ) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hP_inj, Finset.card_univ]
  exact hF_card.symm.trans_le ((hF_sep.encard_le_packingNumber hF_sub).trans
    ((packingNumber_two_mul_le_externalCoveringNumber ε A).trans
      (externalCoveringNumber_le_coveringNumber ε A)))

private lemma exists_grid_points_of_subinterval_oscillation {a' b' σ L δ : ℝ} {g : ℝ → ℝ}
    (hL : 0 < L) (hδ_pos : 0 < δ) (hg : ContinuousOn g (Icc a' b'))
    (hosc : ∀ u : ℝ, Icc u (u + 2 * δ) ⊆ Icc a' b' →
      ∃ t₁ ∈ Icc u (u + 2 * δ), ∃ t₂ ∈ Icc u (u + 2 * δ), L * δ ^ σ ≤ |g t₁ - g t₂|) :
    let m : ℕ := ⌊(b' - a') / (4 * δ)⌋₊; let k : ℕ := ⌊L * δ ^ σ / (2 * δ)⌋₊ + 1
    ∃ s : Fin m → Fin k → ℝ,
      (∀ r j, s r j ∈ Icc (a' + 4 * (r.1 : ℝ) * δ) (a' + (4 * (r.1 : ℝ) + 2) * δ) ∧
        s r j ∈ Icc a' b') ∧
      (∀ r i j, i ≠ j → 2 * δ ≤ |g (s r i) - g (s r j)|) := by
  intro m k
  have h4δ_pos : 0 < 4 * δ := by linarith
  have h2δ_pos : 0 < 2 * δ := by linarith
  have hsub_r : ∀ r : Fin m,
      Icc (a' + 4 * (r.1 : ℝ) * δ) (a' + (4 * (r.1 : ℝ) + 2) * δ) ⊆ Icc a' b' := by
    intro r x hx
    have hr1_le : ((r.1 : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
    have hba_pos : 0 ≤ b' - a' := by
      by_contra hneg
      have hm0 : m = 0 := Nat.floor_eq_zero.mpr
        ((div_nonpos_of_nonpos_of_nonneg (by linarith) h4δ_pos.le).trans_lt zero_lt_one)
      have := r.2; omega
    have hm_mul := (le_div_iff₀ h4δ_pos).mp (Nat.floor_le (div_nonneg hba_pos h4δ_pos.le))
    have hr_nonneg : 0 ≤ (r.1 : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
    exact ⟨by linarith [hx.1], by nlinarith [hx.2]⟩
  have hex_row : ∀ r : Fin m, ∃ y₀ : ℝ, ∀ j : Fin k,
      ∃ x ∈ Icc (a' + 4 * (r.1 : ℝ) * δ) (a' + (4 * (r.1 : ℝ) + 2) * δ),
        g x = y₀ + 2 * (j.1 : ℝ) * δ := fun r ↦ by
    have hI_eq : a' + 4 * (r.1 : ℝ) * δ + 2 * δ = a' + (4 * (r.1 : ℝ) + 2) * δ := by ring
    obtain ⟨t₁, ht₁, t₂, ht₂, hgt⟩ := hosc (a' + 4 * (r.1 : ℝ) * δ) (by rw [hI_eq]; exact hsub_r r)
    rw [hI_eq] at ht₁ ht₂; refine ⟨min (g t₁) (g t₂), fun j ↦ ?_⟩
    have hu_sub := uIcc_subset_Icc ht₁ ht₂
    have hj_mul : 2 * (j.1 : ℝ) * δ ≤ L * δ ^ σ := by
      have hfl := (le_div_iff₀ h2δ_pos).mp
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)).trans (Nat.floor_le (by positivity)))
      linarith
    have hy_mem : min (g t₁) (g t₂) + 2 * (j.1 : ℝ) * δ ∈ uIcc (g t₁) (g t₂) := by
      rw [← Icc_min_max]; have hgap := abs_sub_eq_max_sub_min (g t₁) (g t₂)
      exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
    obtain ⟨x, hx_uIcc, hgx⟩ := intermediate_value_uIcc (hg.mono (hu_sub.trans (hsub_r r))) hy_mem
    exact ⟨x, hu_sub hx_uIcc, hgx⟩
  choose y₀ hex_pt using hex_row; choose s hs_Icc hs_eq using hex_pt
  refine ⟨s, fun r j ↦ ⟨hs_Icc r j, hsub_r r (hs_Icc r j)⟩, fun r i j hij ↦ ?_⟩
  rw [hs_eq r i, hs_eq r j, show (y₀ r + 2 * (i.1 : ℝ) * δ) - (y₀ r + 2 * (j.1 : ℝ) * δ) =
    (2 * δ) * ((i.1 : ℝ) - (j.1 : ℝ)) by ring, abs_mul, abs_of_pos h2δ_pos]
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hone_le : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith

/-- If a continuous function `g : ℝ → ℝ` on `[a', b']` (`a' < b'`) oscillates by at least
`L * δ ^ σ` (`0 < σ ≤ 1`, `0 < L`) on every subinterval `[u, u + 2 * δ] ⊆ [a', b']` for
`0 < δ < δ₀`, then the lower box-counting dimension of its graph over `[a', b']` is at least
`2 - σ`. -/
theorem two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation
    {a' b' σ L δ₀ : ℝ} {g : ℝ → ℝ} (hab : a' < b') (hσ : σ ∈ Ioc (0 : ℝ) 1) (hL : 0 < L)
    (hδ₀ : 0 < δ₀) (hg : ContinuousOn g (Icc a' b'))
    (hosc : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ u : ℝ, Icc u (u + 2 * δ) ⊆ Icc a' b' →
      ∃ t₁ ∈ Icc u (u + 2 * δ), ∃ t₂ ∈ Icc u (u + 2 * δ), L * δ ^ σ ≤ |g t₁ - g t₂|) :
    ENNReal.ofReal (2 - σ) ≤ lowerBoxDim (Set.graphOn g (Icc a' b')) := by
  rcases eq_or_lt_of_le hσ.2 with rfl | hσ_lt
  · norm_num; exact one_le_lowerBoxDim_graphOn_Icc hab g
  · rw [lowerBoxDim_def]; refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    by_contra! hs_lt
    have hs_real_lt : (s : ℝ) < 2 - σ := by
      by_contra! hge
      exact hs_lt.not_ge
        (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
    let η : ℝ := (2 - σ) - (s : ℝ); have hη_pos : 0 < η := sub_pos.mpr hs_real_lt
    have hba_pos : 0 < b' - a' := sub_pos.mpr hab
    let c_low : ℝ := ((b' - a') / 16) * (L * (2 : ℝ) ^ (σ - 2))
    have hc_low_pos : 0 < c_low := by positivity
    let R : ℝ := max 1 (((C : ℝ) + 1) / c_low)
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    let δ_rad : ℝ := min (min (δ₀ / 4) ((b' - a') / 16)) ((2 * R ^ (1 / η))⁻¹)
    have hδ_rad_pos : 0 < δ_rad := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    rw [hasLowerBoxScaling_iff] at hC
    obtain ⟨ε, hε_pos, hε_le, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ_rad_pos)
    have hε_real_pos : (0 : ℝ) < ε := hε_pos
    have hε_le_rad : (ε : ℝ) ≤ δ_rad := by
      have h := NNReal.coe_le_coe.mpr hε_le; rwa [Real.coe_toNNReal _ hδ_rad_pos.le] at h
    let δ : ℝ := 2 * (ε : ℝ); have hδ_pos : 0 < δ := by positivity
    have hδ_lt_δ₀ : δ < δ₀ := by
      have := hε_le_rad.trans ((min_le_left _ _).trans (min_le_left _ _)); dsimp [δ]; linarith
    have h8δ_le : 8 * δ ≤ b' - a' := by
      have := hε_le_rad.trans ((min_le_left _ _).trans (min_le_right _ _)); dsimp [δ]; linarith
    obtain ⟨pts, hpts_mem, hpts_vert⟩ :=
      exists_grid_points_of_subinterval_oscillation hL hδ_pos hg (hosc δ hδ_pos hδ_lt_δ₀)
    let m : ℕ := ⌊(b' - a') / (4 * δ)⌋₊; let k : ℕ := ⌊L * δ ^ σ / (2 * δ)⌋₊ + 1
    have hcov_ge : ((m * k : ℕ) : ℕ∞) ≤ coveringNumber ε (Set.graphOn g (Icc a' b')) := by
      rw [← show Fintype.card (Fin m × Fin k) = m * k by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]]
      refine card_le_coveringNumber_of_sep (P := fun p : Fin m × Fin k ↦
          (pts p.1 p.2, g (pts p.1 p.2))) (fun p ↦ ⟨pts p.1 p.2, (hpts_mem p.1 p.2).2, rfl⟩)
          fun p q hpq ↦ ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp only
      have h2ε_lt_2δ : 2 * (ε : ℝ) < 2 * δ := by dsimp [δ]; linarith
      rcases eq_or_ne p.1 q.1 with hr_eq | hr_ne
      · have hj_ne : p.2 ≠ q.2 := fun hj ↦ hpq (Prod.ext hr_eq hj)
        have hv : 2 * δ ≤ |g (pts p.1 p.2) - g (pts q.1 q.2)| := by
          rw [← hr_eq]; exact hpts_vert p.1 p.2 q.2 hj_ne
        exact h2ε_lt_2δ.trans_le (hv.trans (le_max_right _ _))
      · have hr_val_ne : p.1.1 ≠ q.1.1 := fun h ↦ hr_ne (Fin.ext h)
        have hp_I := (hpts_mem p.1 p.2).1; have hq_I := (hpts_mem q.1 q.2).1
        have hh : 2 * δ ≤ |pts p.1 p.2 - pts q.1 q.2| := by
          rcases lt_or_gt_of_ne hr_val_ne with hlt | hgt
          · have hle : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_sub_comm, abs_of_nonneg (by nlinarith [hp_I.2, hq_I.1])]
            nlinarith [hp_I.2, hq_I.1]
          · have hle : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonneg (by nlinarith [hp_I.1, hq_I.2])]; nlinarith [hp_I.1, hq_I.2]
        exact h2ε_lt_2δ.trans_le (hh.trans (le_max_left _ _))
    have hmk_enn : (((m * k : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
      (ENat.toENNReal_mono hcov_ge).trans hcov
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at hmk_enn
    push_cast at hmk_enn
    have hm_ge : ((b' - a') / 16) * (ε : ℝ)⁻¹ ≤ (m : ℝ) := by
      have hquot_ge_two : 2 ≤ (b' - a') / (4 * δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hfl_gt : (b' - a') / (4 * δ) - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one ((b' - a') / (4 * δ))]
      have hhalf : (b' - a') / (8 * δ) ≤ (b' - a') / (4 * δ) - 1 := by
        have : (b' - a') / (8 * δ) = ((b' - a') / (4 * δ)) / 2 := by ring
        linarith
      have h8δ_eq : (b' - a') / (8 * δ) = ((b' - a') / 16) * (ε : ℝ)⁻¹ := by
        dsimp [δ]; field_simp [hε_real_pos.ne']; ring
      linarith
    have hk_ge : (L * (2 : ℝ) ^ (σ - 2)) * ((ε : ℝ)⁻¹) ^ (1 - σ) ≤ (k : ℝ) := by
      have hk_gt : L * δ ^ σ / (2 * δ) < (k : ℝ) := by
        dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : δ ^ σ / (2 * δ) = (2 : ℝ)⁻¹ * δ ^ (σ - 1) := by
        rw [Real.rpow_sub_one hδ_pos.ne']; ring
      have h2 : δ ^ (σ - 1) = (2 : ℝ) ^ (σ - 1) * ((ε : ℝ)⁻¹) ^ (1 - σ) := by
        dsimp [δ]; rw [Real.mul_rpow zero_le_two hε_real_pos.le, Real.inv_rpow hε_real_pos.le,
          ← Real.rpow_neg hε_real_pos.le, neg_sub]
      have h2pow : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (σ - 1) = (2 : ℝ) ^ (σ - 2) := by
        rw [show σ - 2 = -1 + (σ - 1) by ring, Real.rpow_add two_pos, Real.rpow_neg_one]
      rw [mul_div_assoc, h1, h2, ← mul_assoc (2 : ℝ)⁻¹, h2pow, ← mul_assoc] at hk_gt; linarith
    have hinv_pos : 0 < (ε : ℝ)⁻¹ := inv_pos.mpr hε_real_pos
    have hprod_ge : c_low * ((ε : ℝ)⁻¹) ^ (2 - σ) ≤ (m : ℝ) * (k : ℝ) := by
      have hmul := mul_le_mul hm_ge hk_ge (by positivity) (Nat.cast_nonneg m)
      have hpow : (ε : ℝ)⁻¹ * ((ε : ℝ)⁻¹) ^ (1 - σ) = ((ε : ℝ)⁻¹) ^ (2 - σ) := by
        rw [show (2 : ℝ) - σ = 1 + (1 - σ) by ring, Real.rpow_add hinv_pos, Real.rpow_one]
      exact (by rw [← hpow]; dsimp [c_low]; ring :
        c_low * ((ε : ℝ)⁻¹) ^ (2 - σ) = _).trans_le hmul
    have hε_inv_ge : 2 * R ^ (1 / η) ≤ (ε : ℝ)⁻¹ := by
      have h1 : (ε : ℝ) ≤ (2 * R ^ (1 / η))⁻¹ := hε_le_rad.trans (min_le_right _ _)
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (by positivity)) hε_real_pos).mpr h1
    have hη_pow_ge : R ≤ ((ε : ℝ)⁻¹) ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) hε_inv_ge hη_pos.le
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h1
      nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hη_pos.le]
    have hC1_le : (C : ℝ) + 1 ≤ c_low * ((ε : ℝ)⁻¹) ^ η := by
      have := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hη_pow_ge) hc_low_pos.le
      rwa [mul_div_cancel₀ _ hc_low_pos.ne'] at this
    have hs_pos : 0 < ((ε : ℝ)⁻¹) ^ (s : ℝ) := Real.rpow_pos_of_pos hinv_pos _
    rw [show ((ε : ℝ)⁻¹) ^ (2 - σ) = ((ε : ℝ)⁻¹) ^ η * ((ε : ℝ)⁻¹) ^ (s : ℝ) by
      rw [← Real.rpow_add hinv_pos]; congr 1; dsimp [η]; ring, ← mul_assoc] at hprod_ge
    nlinarith

/-- Falconer's uniform lower oscillation bound for real function graphs: if `g : ℝ → ℝ` is
continuous on `[a, b]` (`a < b`) and for every `t₁ ∈ [a, b]` and `0 < δ < δ₀` there exists
`t₂ ∈ [a, b]` with `|t₁ - t₂| ≤ δ` and `c₀ * δ ^ σ ≤ |g t₁ - g t₂|` (`0 < σ ≤ 1`, `0 < c₀`),
then `ENNReal.ofReal (2 - σ) ≤ lowerBoxDim (Set.graphOn g (Icc a b))`. -/
theorem two_sub_le_lowerBoxDim_graphOn_Icc_of_lower_oscillation
    {a b σ c₀ δ₀ : ℝ} {g : ℝ → ℝ} (hab : a < b) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc a b)) (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀)
    (hosc : ∀ t₁ ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc a b, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ σ ≤ |g t₁ - g t₂|) :
    ENNReal.ofReal (2 - σ) ≤ lowerBoxDim (Set.graphOn g (Icc a b)) := by
  refine two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation hab hσ hc₀ hδ₀ hg
    fun δ hδ_pos hδ_lt u hu_sub ↦ ?_
  have ht₁_sub : u + δ ∈ Icc u (u + 2 * δ) := ⟨by linarith, by linarith⟩
  obtain ⟨t₂, _, ht_dist, hg_osc⟩ := hosc (u + δ) (hu_sub ht₁_sub) δ hδ_pos hδ_lt
  rcases abs_le.mp ht_dist with ⟨hlo, hhi⟩
  exact ⟨u + δ, ht₁_sub, t₂, ⟨by linarith, by linarith⟩, hg_osc⟩

/-- Exact box-counting dimension `2 - σ` for any `(C, σ)`-Hölder function `g : ℝ → ℝ` on `[a, b]`
(`a < b`, `0 < σ ≤ 1`) satisfying Falconer's pointwise uniform `δ ^ σ` lower oscillation bound. -/
theorem hasBoxDim_graphOn_Icc_of_holder_and_lower_oscillation
    {a b σ c₀ δ₀ : ℝ} {C : ℝ≥0} {g : ℝ → ℝ}
    (hab : a < b) (hσ : σ ∈ Ioc (0 : ℝ) 1) (hg : HolderOnWith C ⟨σ, hσ.1.le⟩ g (Icc a b))
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀)
    (hosc : ∀ t₁ ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc a b, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ σ ≤ |g t₁ - g t₂|) :
    HasBoxDim (Set.graphOn g (Icc a b)) (ENNReal.ofReal (2 - σ)) := by
  have hlo := two_sub_le_lowerBoxDim_graphOn_Icc_of_lower_oscillation hab hσ
    (hg.continuousOn (by exact_mod_cast hσ.1)) hc₀ hδ₀ hosc
  have hhi := HolderOnWith.upperBoxDim_graphOn_Icc_le hab.le hσ.1 hσ.2 hg
  have hmid := lowerBoxDim_le_upperBoxDim (Set.graphOn g (Icc a b))
  exact hasBoxDim_iff.mpr ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

private lemma lowerBoxDim_le_of_multiscale_lipschitz_approx
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {A : Set X} {B : Set Y} {d : ℝ}
    (hd : 0 ≤ d) (hB_bdd : Bornology.IsBounded B) (hA_dim : upperBoxDim A ≤ ENNReal.ofReal d)
    (N₀ N₁ mult : ℕ → ℕ) (hmult_ge : ∀ r, r ≤ mult r) (hN₁_ge : ∀ r, r ≤ N₁ r)
    (hN₁_eq : ∀ r, N₁ r = mult r * (N₀ r + 6))
    (happrox : ∀ r : ℕ, ∃ (K : ℝ≥0) (Φ : X → Y),
      1 ≤ K ∧ K ≤ (Real.lacBase : ℝ≥0) ^ (N₀ r + 2) ∧ LipschitzWith K Φ ∧
      ∀ b ∈ B, ∃ a ∈ A, dist b (Φ a) ≤ ((Real.lacBase : ℝ)⁻¹) ^ (N₁ r)) :
    lowerBoxDim B ≤ ENNReal.ofReal d := by
  refine le_of_forall_gt fun b_top hb_top ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb_top with ⟨s, hds, hsb⟩
  have hds_real : d < (s : ℝ) := by
    by_contra! hle
    exact hds.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  let s_mid : ℝ≥0 := ⟨(d + (s : ℝ)) / 2, by linarith⟩
  have hs_mid_coe : (s_mid : ℝ) = (d + (s : ℝ)) / 2 := rfl
  have hd_lt_mid : ENNReal.ofReal d < (s_mid : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hs_mid_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨s₀, hs₀_lt_mid, C₀, hC₀⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt (hA_dim.trans_lt hd_lt_mid)
  have hs₀_lt_s : (s₀ : ℝ) < (s : ℝ) := by
    have h1 : (s₀ : ℝ) < (s_mid : ℝ) := by exact_mod_cast hs₀_lt_mid
    rw [hs_mid_coe] at h1; linarith
  let γ : ℝ := (s : ℝ) - (s₀ : ℝ); have hγ_pos : 0 < γ := sub_pos.mpr hs₀_lt_s
  rw [hasBoxScaling_iff] at hC₀
  refine (lowerBoxDim_le_of_hasLowerBoxScaling (C := C₀ * (4 : ℝ≥0) ^ (s : ℝ)) ?_).trans_lt hsb
  rw [hasLowerBoxScaling_iff]; refine ⟨hB_bdd, fun δ_thresh hδ_thresh ↦ ?_⟩
  have hB_pos : (0 : ℝ≥0) < Real.lacBase := by rw [Real.lacBase_def]; norm_num
  have hB_gt_one : (1 : ℝ≥0) < Real.lacBase := by rw [Real.lacBase_def]; norm_num
  have hB_inv_lt_one : ((Real.lacBase : ℝ)⁻¹) < 1 := by rw [Real.lacBase_def]; norm_num
  have hB_inv_nonneg : (0 : ℝ) ≤ (Real.lacBase : ℝ)⁻¹ := by rw [Real.lacBase_def]; positivity
  have htend : Tendsto (fun r : ℕ ↦ (4 : ℝ) * ((Real.lacBase : ℝ)⁻¹) ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hB_inv_nonneg hB_inv_lt_one).const_mul 4
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (NNReal.coe_pos.mpr hδ_thresh)))
  let r : ℕ := max r₁ ⌈(s₀ : ℝ) / γ⌉₊
  obtain ⟨K, Φ, hK_ge_one, hK_le, hΦ_lip, hΦ_approx⟩ := happrox r
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  let δ_r : ℝ≥0 := ((Real.lacBase : ℝ≥0)⁻¹) ^ (N₁ r)
  have hδ_r_pos : 0 < δ_r := pow_pos (inv_pos.mpr hB_pos) _
  have hδ_r_le_one : δ_r ≤ 1 := pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hB_gt_one.le)
  let η_r : ℝ≥0 := δ_r / K; let ε_r : ℝ≥0 := 4 * δ_r
  have hε_r_le : ε_r ≤ δ_thresh := by
    rw [← NNReal.coe_le_coe, show (ε_r : ℝ) = (4 : ℝ) * ((Real.lacBase : ℝ)⁻¹) ^ (N₁ r) by
      dsimp [ε_r, δ_r]; push_cast; rfl]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hB_inv_nonneg hB_inv_lt_one.le (hN₁_ge r)) (by norm_num)).trans
      (hr₁ r (le_max_left _ _)).le
  have hcov_cmp : coveringNumber ε_r B ≤ coveringNumber η_r A := by
    have hcov_ext : externalCoveringNumber (2 * δ_r) B ≤ coveringNumber η_r A := by
      refine le_iInf₂ fun D hDA ↦ le_iInf fun hD_cov ↦ ?_
      have hΦ_cov : IsCover (2 * δ_r) B (Φ '' D) := by
        rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
        intro b hbB; obtain ⟨a, haA, hba_dist⟩ := hΦ_approx b hbB
        rcases mem_iUnion₂.mp (hD_cov haA) with ⟨x, hxD, hax_dist⟩
        refine mem_iUnion₂.mpr ⟨Φ x, mem_image_of_mem Φ hxD, ?_⟩
        rw [mem_closedBall] at hax_dist ⊢
        have hΦ_ax := (hΦ_lip.dist_le_mul a x).trans
          (mul_le_mul_of_nonneg_left hax_dist K.coe_nonneg)
        rw [show (K : ℝ) * (η_r : ℝ) = (δ_r : ℝ) by
          dsimp [η_r]; exact mul_div_cancel₀ _ (NNReal.coe_pos.mpr hK_pos).ne'] at hΦ_ax
        rw [show ((Real.lacBase : ℝ)⁻¹) ^ (N₁ r) = (δ_r : ℝ) by
          dsimp [δ_r]; push_cast; rfl] at hba_dist
        rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [dist_triangle b (Φ a) (Φ x)]
      exact hΦ_cov.externalCoveringNumber_le_encard.trans (encard_image_le Φ D)
    rw [show ε_r = (2 : ℝ≥0) * (2 * δ_r) by dsimp [ε_r]; ring]
    exact (coveringNumber_two_mul_le_externalCoveringNumber (2 * δ_r) B).trans hcov_ext
  refine ⟨ε_r, mul_pos (by norm_num) hδ_r_pos, hε_r_le, ?_⟩
  have hA_cov := hC₀.2 (div_pos hδ_r_pos hK_pos) ((div_le_self zero_le hK_ge_one).trans hδ_r_le_one)
  have hscale_le : C₀ * η_r⁻¹ ^ (s₀ : ℝ) ≤ (C₀ * (4 : ℝ≥0) ^ (s : ℝ)) * ε_r⁻¹ ^ (s : ℝ) := by
    rw [mul_assoc, show (4 : ℝ≥0) ^ (s : ℝ) * ε_r⁻¹ ^ (s : ℝ) = δ_r⁻¹ ^ (s : ℝ) by
      dsimp [ε_r]; rw [mul_inv, NNReal.mul_rpow, ← mul_assoc, ← NNReal.mul_rpow,
        mul_inv_cancel₀ (by norm_num), NNReal.one_rpow, one_mul]]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [show η_r⁻¹ = K * δ_r⁻¹ by dsimp [η_r]; rw [inv_div, div_eq_mul_inv, mul_comm],
      NNReal.mul_rpow]
    have hexp_le : ((N₀ r + 2 : ℕ) : ℝ) * (s₀ : ℝ) ≤ (N₁ r : ℝ) * γ := by
      have hs₀_le_rγ : (s₀ : ℝ) ≤ (r : ℝ) * γ := (div_le_iff₀ hγ_pos).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
      have hs₀_le_mult : (s₀ : ℝ) ≤ (mult r : ℝ) * γ :=
        hs₀_le_rγ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmult_ge r)) hγ_pos.le)
      have hN₀_le : ((N₀ r + 2 : ℕ) : ℝ) ≤ ((N₀ r + 6 : ℕ) : ℝ) := by push_cast; linarith
      exact (mul_le_mul hN₀_le hs₀_le_mult s₀.coe_nonneg (by positivity)).trans_eq
        (by rw [hN₁_eq r]; push_cast; ring)
    have hK_rpow : K ^ (s₀ : ℝ) ≤ δ_r⁻¹ ^ γ := by
      rw [show δ_r⁻¹ = (Real.lacBase : ℝ≥0) ^ (N₁ r) by dsimp [δ_r]; rw [← inv_pow, inv_inv]]
      exact (NNReal.rpow_le_rpow hK_le s₀.coe_nonneg).trans
        (by rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
            exact NNReal.rpow_le_rpow_of_exponent_le hB_gt_one.le hexp_le)
    exact (mul_le_mul_of_nonneg_right hK_rpow zero_le).trans_eq <| by
      rw [← NNReal.rpow_add (inv_pos.mpr hδ_r_pos).ne']; congr 1; dsimp [γ]; ring
  exact (ENat.toENNReal_mono hcov_cmp).trans (hA_cov.trans (ENNReal.coe_le_coe.mpr hscale_le))

end SubintervalOscillation

end Metric

/-! ### 2. Exact Box Dimensions and Multiscale Complex Box-Dimension Split -/

namespace Real

open _root_.Real

private lemma hasBoxDim_three_halves_of_half_holder {C : ℝ≥0} {g : ℝ → ℝ}
    (hg : HolderWith C (1 / 2 : ℝ≥0) g)
    (hosc : ∃ c₀ > 0, ∃ δ₀ > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |g t₁ - g t₂|) :
    Metric.HasBoxDim (Set.graphOn g (Icc 0 1)) (ENNReal.ofReal (3 / 2)) := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, hosc'⟩ := hosc
  have hhold : HolderOnWith C ⟨(1 / 2 : ℝ), by norm_num⟩ g (Icc 0 1) := by
    rw [show (⟨(1 / 2 : ℝ), by norm_num⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) by ext; norm_num]
    exact hg.holderOnWith (Icc 0 1)
  simpa only [(by norm_num : (2 : ℝ) - 1 / 2 = 3 / 2)] using
    Metric.hasBoxDim_graphOn_Icc_of_holder_and_lower_oscillation zero_lt_one
      ⟨by norm_num, by norm_num⟩ hhold hc₀ hδ₀ hosc'

/-- The graph of `Real.lacunaryHalfHolder` over `[0, 1]` has exact box dimension `3 / 2`. -/
theorem hasBoxDim_graphOn_lacunaryHalfHolder :
    Metric.HasBoxDim (Set.graphOn lacunaryHalfHolder (Icc 0 1)) (ENNReal.ofReal (3 / 2)) :=
  hasBoxDim_three_halves_of_half_holder holderWith_lacunaryHalfHolder
    exists_lower_oscillation_lacunaryHalfHolder
/-- The graph of `Real.altLacunaryOne` over `[0, 1]` has exact box-counting dimension `3 / 2`. -/
theorem hasBoxDim_graphOn_altLacunaryOne :
    Metric.HasBoxDim (Set.graphOn altLacunaryOne (Icc 0 1)) (ENNReal.ofReal (3 / 2)) := by
  rw [altLacunaryOne_def]; exact hasBoxDim_graphOn_lacunaryHalfHolder
/-- The graph of `Real.altLacunaryTwo` over `[0, 1]` has exact box-counting dimension `3 / 2`. -/
theorem hasBoxDim_graphOn_altLacunaryTwo :
    Metric.HasBoxDim (Set.graphOn altLacunaryTwo (Icc 0 1)) (ENNReal.ofReal (3 / 2)) :=
  hasBoxDim_three_halves_of_half_holder holderWith_altLacunaryTwo
    exists_lower_oscillation_altLacunaryTwo
end Real

namespace Complex

open _root_.Complex
/-- Complex-valued `1/2`-Hölder lacunary function `altLacunaryOne + i altLacunaryTwo`. -/
@[expose] noncomputable def altLacunaryComplex (t : ℝ) : ℂ :=
  (Real.altLacunaryOne t : ℂ) + (Real.altLacunaryTwo t : ℂ) * Complex.I
/-- Definitional unfolding of `Complex.altLacunaryComplex`. -/
theorem altLacunaryComplex_def (t : ℝ) :
    altLacunaryComplex t =
      (Real.altLacunaryOne t : ℂ) + (Real.altLacunaryTwo t : ℂ) * Complex.I := rfl
@[simp, grind =] theorem altLacunaryComplex_re (t : ℝ) :
    (altLacunaryComplex t).re = Real.altLacunaryOne t := by simp [altLacunaryComplex_def]
@[simp, grind =] theorem altLacunaryComplex_im (t : ℝ) :
    (altLacunaryComplex t).im = Real.altLacunaryTwo t := by simp [altLacunaryComplex_def]
@[simp, grind =] theorem altLacunaryComplex_zero : altLacunaryComplex 0 = 0 := by
  simp [altLacunaryComplex_def]
@[simp, grind =] theorem altLacunaryComplex_one : altLacunaryComplex 1 = 0 := by
  simp [altLacunaryComplex_def]
/-- `Complex.altLacunaryComplex` is continuous on `ℝ`. -/
theorem continuous_altLacunaryComplex : Continuous altLacunaryComplex :=
  (continuous_ofReal.comp Real.continuous_altLacunaryOne).add
    ((continuous_ofReal.comp Real.continuous_altLacunaryTwo).mul continuous_const)
/-- `Complex.altLacunaryComplex` is globally `(4 * Real.lacBase + 2, 1 / 2)`-Hölder on `ℝ`. -/
theorem holderWith_altLacunaryComplex :
    HolderWith (4 * (Real.lacBase : ℝ≥0) + 2) (1 / 2 : ℝ≥0) altLacunaryComplex := by
  rw [← holderOnWith_univ]
  have h := HolderOnWith.complex_add_mul_I
    (Real.holderWith_altLacunaryOne.holderOnWith univ)
    (Real.holderWith_altLacunaryTwo.holderOnWith univ)
  rwa [show (2 * (Real.lacBase : ℝ≥0) + 1) + (2 * (Real.lacBase : ℝ≥0) + 1) =
    4 * (Real.lacBase : ℝ≥0) + 2 by ring] at h
/-- Coherent even-block approximation forces `lowerBoxDim = 3 / 2` on `[0, 1]`. -/
theorem lowerBoxDim_graphOn_altLacunaryComplex :
    Metric.lowerBoxDim (Set.graphOn altLacunaryComplex (Icc 0 1)) = ENNReal.ofReal (3 / 2) := by
  have hge := Real.hasBoxDim_graphOn_altLacunaryOne.lowerBoxDim_eq.symm.trans_le
    ((le_max_left _ _).trans (max_lowerBoxDim_graphOn_le Real.altLacunaryOne Real.altLacunaryTwo))
  refine le_antisymm ?_ hge
  rw [show altLacunaryComplex =
      fun x ↦ (Real.altLacunaryOne x : ℂ) + (Real.altLacunaryTwo x : ℂ) * Complex.I from rfl,
    lowerBoxDim_graphOn_eq_prod]
  refine Metric.lowerBoxDim_le_of_multiscale_lipschitz_approx
    (A := Set.graphOn Real.altLacunaryOne (Icc 0 1))
    (B := Set.graphOn (fun x ↦ (Real.altLacunaryOne x, Real.altLacunaryTwo x)) (Icc 0 1))
    (d := 3 / 2) (by norm_num)
    (Metric.isBounded_graphOn_Icc_of_continuous
      (Real.continuous_altLacunaryOne.prodMk Real.continuous_altLacunaryTwo) 0 1)
    Real.hasBoxDim_graphOn_altLacunaryOne.upperBoxDim_eq.le
    (fun r ↦ Real.altBound (2 * (r + 1))) (fun r ↦ Real.altBound (2 * (r + 1) + 1))
    (fun r ↦ 2 * (r + 1) + 3) (fun _ ↦ by omega)
    (fun r ↦ by
      rw [Real.altBound_succ]
      exact (Nat.le_mul_of_pos_right r (by omega)).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun r ↦ Real.altBound_succ (2 * (r + 1))) fun r ↦ ?_
  obtain ⟨g_low, r_high, _, _, _, hlip_g, hr_high, hsplit⟩ := Real.exists_coherent_block_approx r
  let N₀ := Real.altBound (2 * (r + 1)); let K : ℝ≥0 := 1 + 4 * (Real.lacBase : ℝ≥0) ^ (N₀ + 1)
  let Φ : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun p ↦ (p.1, (p.2, p.2 - g_low p.1))
  refine ⟨K, Φ, le_self_add, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ≥0) ≤ (Real.lacBase : ℝ≥0) ^ (N₀ + 1) :=
      one_le_pow₀ (by rw [Real.lacBase_def]; norm_num)
    have h5 : (5 : ℝ≥0) ≤ Real.lacBase := by rw [Real.lacBase_def]; norm_num
    exact (add_le_add_left h1 _).trans
      (by rw [show (Real.lacBase : ℝ≥0) ^ (N₀ + 1) + 4 * (Real.lacBase : ℝ≥0) ^ (N₀ + 1) =
            5 * (Real.lacBase : ℝ≥0) ^ (N₀ + 1) by ring]
          exact (mul_le_mul_of_nonneg_right h5 zero_le).trans_eq
            (pow_succ' (Real.lacBase : ℝ≥0) (N₀ + 1)).symm)
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    dsimp only [Φ, K]; rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]; dsimp only
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]; push_cast
    set m := max |p.1 - q.1| |p.2 - q.2|
    have hm1 : |p.1 - q.1| ≤ m := le_max_left _ _; have hm2 : |p.2 - q.2| ≤ m := le_max_right _ _
    have hm_pos : 0 ≤ m := (abs_nonneg _).trans hm1
    have hB_pos : (0 : ℝ) ≤ (Real.lacBase : ℝ) ^ (N₀ + 1) := by rw [Real.lacBase_def]; positivity
    have hg_pq : |g_low p.1 - g_low q.1| ≤ 4 * (Real.lacBase : ℝ) ^ (N₀ + 1) * |p.1 - q.1| :=
      hlip_g p.1 q.1
    have hsub : |(p.2 - g_low p.1) - (q.2 - g_low q.1)| ≤
        |p.2 - q.2| + |g_low p.1 - g_low q.1| := by
      simpa only [show (p.2 - g_low p.1) - (q.2 - g_low q.1) =
        (p.2 - q.2) - (g_low p.1 - g_low q.1) by ring] using
        abs_sub (p.2 - q.2) (g_low p.1 - g_low q.1)
    exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
  · rintro _ ⟨t, ht, rfl⟩; refine ⟨(t, Real.altLacunaryOne t), ⟨t, ht, rfl⟩, ?_⟩
    dsimp only [Φ]
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
      show Real.altLacunaryTwo t - (Real.altLacunaryOne t - g_low t) = -(r_high t) by
        linarith [hsplit t], abs_neg]
    have hr0 : 0 ≤ |r_high t| := abs_nonneg _
    rw [max_eq_right hr0, max_eq_right hr0]; simpa only [Real.norm_eq_abs] using hr_high t

/-- Independent odd-block separation forces the upper box-counting dimension of the graph of
`Complex.altLacunaryComplex` over `[0, 1]` to be at least `27 / 16`. -/
theorem upperBoxDim_graphOn_altLacunaryComplex_ge :
    ENNReal.ofReal (27 / 16) ≤ Metric.upperBoxDim (Set.graphOn altLacunaryComplex (Icc 0 1)) := by
  rw [show altLacunaryComplex =
      fun x ↦ (Real.altLacunaryOne x : ℂ) + (Real.altLacunaryTwo x : ℂ) * Complex.I from rfl,
    upperBoxDim_graphOn_eq_prod, Metric.upperBoxDim_def]
  let G₂ : Set (ℝ × (ℝ × ℝ)) :=
    Set.graphOn (fun x ↦ (Real.altLacunaryOne x, Real.altLacunaryTwo x)) (Icc 0 1)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_; by_contra! hs_lt
  have hs_real_lt : (s : ℝ) < 27 / 16 := by
    by_contra! hge
    exact hs_lt.not_ge
      (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
  let η : ℝ := 54 - 32 * (s : ℝ); have hη_pos : 0 < η := by dsimp [η]; linarith
  let M_top : ℝ := (C : ℝ) * (2 : ℝ) ^ (16 * (s : ℝ)) + 1
  have htend : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (η * (2 * (r : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ one_lt_two).comp
      (Filter.Tendsto.const_mul_atTop hη_pos
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))
  obtain ⟨r, hr_gt⟩ := eventually_atTop.mp (htend.eventually_gt_atTop M_top)
  obtain ⟨S, hS_Icc, _, hS_card, hS_sep⟩ := Real.exists_independent_block_sep r
  let K := Real.altSepScale r
  have hK_ge : 2 * r ≤ K := by
    dsimp [K]; rw [Real.altSepScale_def]
    have hid := Real.altBound_strictMono.id_le (2 * r + 1); dsimp only [id] at hid; omega
  have hB_pos : (0 : ℝ≥0) < Real.lacBase := by rw [Real.lacBase_def]; norm_num
  have hB_gt_one : (1 : ℝ≥0) < Real.lacBase := by rw [Real.lacBase_def]; norm_num
  let ε_r : ℝ≥0 := ((Real.lacBase : ℝ≥0)⁻¹) ^ (2 * K + 1)
  have hε_pos : 0 < ε_r := pow_pos (inv_pos.mpr hB_pos) _
  have hε_le_one : ε_r ≤ 1 := pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hB_gt_one.le)
  have hcov_ge : ((2 ^ (54 * K) : ℕ) : ℕ∞) ≤ Metric.coveringNumber ε_r G₂ := by
    rw [← (Fintype.card_coe S).trans hS_card]
    refine Metric.card_le_coveringNumber_of_sep
      (P := fun x : S ↦ (x.1, (Real.altLacunaryOne x.1, Real.altLacunaryTwo x.1)))
      (fun x ↦ ⟨x.1, hS_Icc x.1 x.2, rfl⟩) fun x y hxy ↦ ?_
    have hsep_t := hS_sep x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))
    have h2ε_lt : 2 * (ε_r : ℝ) < (1 / 16384 : ℝ) * ((Real.lacBase : ℝ)⁻¹) ^ (2 * K) := by
      rw [show 2 * (ε_r : ℝ) = (2 * (Real.lacBase : ℝ)⁻¹) * ((Real.lacBase : ℝ)⁻¹) ^ (2 * K) by
        dsimp [ε_r]; push_cast; rw [pow_succ]; ring]
      have hB_inv_pos : (0 : ℝ) < (Real.lacBase : ℝ)⁻¹ := by rw [Real.lacBase_def]; positivity
      exact mul_lt_mul_of_pos_right (by rw [Real.lacBase_def]; norm_num) (pow_pos hB_inv_pos _)
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact h2ε_lt.trans_le hsep_t
  rw [Metric.hasBoxScaling_iff] at hC
  have hcomb : (((2 ^ (54 * K) : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑(C * ε_r⁻¹ ^ (s : ℝ)) :=
    (ENat.toENNReal_mono hcov_ge).trans (hC.2 hε_pos hε_le_one)
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  push_cast at hcomb
  have hε_inv_real : (ε_r : ℝ)⁻¹ = (2 : ℝ) ^ (32 * K + 16) := by
    have hB2 : (Real.lacBase : ℝ) = (2 : ℝ) ^ 16 := by rw [Real.lacBase_def]; norm_num
    dsimp [ε_r]; push_cast; rw [← inv_pow, inv_inv, hB2, ← pow_mul]; congr 1; omega
  rw [show ((2 : ℝ) ^ (54 * K)) =
      (2 : ℝ) ^ (η * (K : ℝ)) * (2 : ℝ) ^ ((32 * (s : ℝ)) * (K : ℝ)) by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ) (54 * K)]
    congr 1; dsimp [η]; push_cast; ring,
    show (C : ℝ) * (ε_r : ℝ)⁻¹ ^ (s : ℝ) =
      ((C : ℝ) * (2 : ℝ) ^ (16 * (s : ℝ))) * (2 : ℝ) ^ ((32 * (s : ℝ)) * (K : ℝ)) by
    rw [hε_inv_real, ← Real.rpow_natCast (2 : ℝ) (32 * K + 16), ← Real.rpow_mul zero_le_two,
      show ((32 * K + 16 : ℕ) : ℝ) * (s : ℝ) = 16 * (s : ℝ) + (32 * (s : ℝ)) * (K : ℝ) by
        push_cast; ring, Real.rpow_add two_pos, ← mul_assoc]] at hcomb
  have hle_M := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos two_pos _)
  have hmono : (2 : ℝ) ^ (η * (2 * (r : ℝ))) ≤ (2 : ℝ) ^ (η * (K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_lt_two.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_ge) hη_pos.le)
  have hr_self : M_top < (2 : ℝ) ^ (η * (2 * (r : ℝ))) := hr_gt r le_rfl
  dsimp [M_top] at hr_self; linarith
/-- For every `d`, `Set.graphOn altLacunaryComplex (Icc 0 1)` fails `Metric.HasBoxDim · d`. -/
theorem not_hasBoxDim_graphOn_altLacunaryComplex (d : ℝ≥0∞) :
    ¬ Metric.HasBoxDim (Set.graphOn altLacunaryComplex (Icc 0 1)) d := by
  rw [Metric.hasBoxDim_iff]; rintro ⟨hlo, hhi⟩
  linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
    (upperBoxDim_graphOn_altLacunaryComplex_ge.trans_eq
      (hhi.trans (hlo.symm.trans lowerBoxDim_graphOn_altLacunaryComplex)))]
end Complex

/-! ### 3. Sparse-Active Lacunary Function Refuting `|t₁ - t₂| ^ σ` Lower Oscillation -/
namespace Real

open _root_.Real

/-- Sparse indicator sequence supported at positive block boundaries `k = altBound m` (`m ≥ 1`). -/
@[expose] def sparseCoeff (k : ℕ) : ℝ := if ∃ m : ℕ, 1 ≤ m ∧ k = altBound m then 1 else 0
/-- Definitional unfolding of `Real.sparseCoeff`. -/
theorem sparseCoeff_def (k : ℕ) :
    sparseCoeff k = if ∃ m : ℕ, 1 ≤ m ∧ k = altBound m then 1 else 0 := rfl
/-- Every value of `Real.sparseCoeff` lies in `[0, 1]`. -/
theorem sparseCoeff_bounds (k : ℕ) : 0 ≤ sparseCoeff k ∧ sparseCoeff k ≤ 1 := by
  rw [sparseCoeff_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
@[simp, grind =] theorem sparseCoeff_zero : sparseCoeff 0 = 0 := by
  rw [sparseCoeff_def]; split_ifs with h
  · rcases h with ⟨m, hm1, hm0⟩
    have hid := altBound_strictMono.id_le m; dsimp only [id] at hid; omega
  · rfl
/-- At every positive multiscale block boundary `altBound m` (`1 ≤ m`), `sparseCoeff` equals `1`. -/
theorem sparseCoeff_altBound {m : ℕ} (hm : 1 ≤ m) : sparseCoeff (altBound m) = 1 := by
  rw [sparseCoeff_def]; split_ifs with h
  · rfl
  · exact (h ⟨m, hm, rfl⟩).elim
/-- Sparse-active base-`65536` `1/2`-Hölder series `lacunaryGen sparseCoeff (2 * · + 2)`. -/
@[expose] noncomputable def sparseLacunary : ℝ → ℝ := lacunaryGen sparseCoeff (fun k ↦ 2 * k + 2)
/-- Definitional unfolding of `Real.sparseLacunary`. -/
theorem sparseLacunary_def : sparseLacunary = lacunaryGen sparseCoeff (fun k ↦ 2 * k + 2) := rfl
/-- `Real.sparseLacunary` is continuous on `ℝ`. -/
theorem continuous_sparseLacunary : Continuous sparseLacunary :=
  continuous_lacunaryGen sparseCoeff_bounds _
@[simp, grind =] theorem sparseLacunary_zero : sparseLacunary 0 = 0 := lacunaryGen_zero _ _
@[simp, grind =] theorem sparseLacunary_one : sparseLacunary 1 = 0 := lacunaryGen_one _ _
/-- `Real.sparseLacunary` is globally `(2 * lacBase + 1, 1 / 2)`-Hölder continuous on `ℝ`. -/
theorem holderWith_sparseLacunary :
    HolderWith (2 * (lacBase : ℝ≥0) + 1) (1 / 2 : ℝ≥0) sparseLacunary :=
  holderWith_lacunaryGen sparseCoeff_bounds (fun _ ↦ Or.inr rfl)

section SparseAnalysis
private noncomputable def sparseTerm (k : ℕ) (t : ℝ) : ℝ :=
  sparseCoeff k * ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ (2 * k + 2) * t)
private lemma summable_sparseTerm (t : ℝ) : Summable (fun k ↦ sparseTerm k t) :=
  summable_lacunaryGen_term sparseCoeff_bounds (fun k ↦ 2 * k + 2) t
private lemma sparseTerm_nonneg (k : ℕ) (t : ℝ) : 0 ≤ sparseTerm k t :=
  mul_nonneg (mul_nonneg (sparseCoeff_bounds k).1
    (pow_nonneg (by rw [lacBase_def]; positivity) _)) (triWave_nonneg _)
private lemma sparseTerm_le_half_pow (k : ℕ) (t : ℝ) :
    sparseTerm k t ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 1) := by
  have hp : 0 ≤ ((lacBase : ℝ)⁻¹) ^ (k + 1) := by rw [lacBase_def]; positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (sparseCoeff_bounds k).2 hp)
    (triWave_le_half _) (triWave_nonneg _) (by positivity)).trans_eq (by ring)
private lemma abs_sparseTerm_sub_le_half_pow (k : ℕ) (t₁ t₂ : ℝ) :
    |sparseTerm k t₁ - sparseTerm k t₂| ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 1) :=
  abs_le.mpr ⟨by linarith [sparseTerm_nonneg k t₁, sparseTerm_le_half_pow k t₂],
    by linarith [sparseTerm_nonneg k t₂, sparseTerm_le_half_pow k t₁]⟩
private lemma abs_sparseTerm_sub_le_lip (k : ℕ) (t₁ t₂ : ℝ) :
    |sparseTerm k t₁ - sparseTerm k t₂| ≤ (lacBase : ℝ) ^ (k + 1) * |t₁ - t₂| := by
  have hp : 0 ≤ ((lacBase : ℝ)⁻¹) ^ (k + 1) := by rw [lacBase_def]; positivity
  have hBp : 0 ≤ (lacBase : ℝ) ^ (2 * k + 2) := by rw [lacBase_def]; positivity
  have hB_ne : (lacBase : ℝ) ≠ 0 := by rw [lacBase_def]; norm_num
  have htri := (abs_triWave_sub_le ((lacBase : ℝ) ^ (2 * k + 2) * t₁)
      ((lacBase : ℝ) ^ (2 * k + 2) * t₂)).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg hBp])
  rw [show sparseTerm k t₁ - sparseTerm k t₂ = sparseCoeff k * ((lacBase : ℝ)⁻¹) ^ (k + 1) *
    (triWave ((lacBase : ℝ) ^ (2 * k + 2) * t₁) -
      triWave ((lacBase : ℝ) ^ (2 * k + 2) * t₂)) by dsimp [sparseTerm]; ring,
    abs_mul, abs_of_nonneg (mul_nonneg (sparseCoeff_bounds k).1 hp)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (sparseCoeff_bounds k).2 hp) htri
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [one_mul, (by omega : 2 * k + 2 = (k + 1) + (k + 1)), pow_add (lacBase : ℝ) (k + 1) (k + 1),
    ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hB_ne, one_pow, one_mul]
private lemma sum_range_lacBase_pow_le (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (lacBase : ℝ) ^ (i + 1) ≤ 2 * (lacBase : ℝ) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    rw [lacBase_def]; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ (lacBase : ℝ) (m + 1)]
    have hB : (2 : ℝ) ≤ lacBase := by rw [lacBase_def]; norm_num
    nlinarith [show 0 ≤ (lacBase : ℝ) ^ (m + 1) by rw [lacBase_def]; positivity]
private lemma abs_tsum_sparse_tail_le (M : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, |f j| ≤ ((lacBase : ℝ)⁻¹) ^ (M + j + 1)) :
    |∑' j : ℕ, f j| ≤ (lacBase - 1 : ℝ)⁻¹ * ((lacBase : ℝ)⁻¹) ^ M := by
  have hB_inv_nonneg : (0 : ℝ) ≤ (lacBase : ℝ)⁻¹ := by rw [lacBase_def]; positivity
  have hB_inv_lt_one : (lacBase : ℝ)⁻¹ < 1 := by rw [lacBase_def]; norm_num
  have hgeom := (summable_geometric_of_lt_one hB_inv_nonneg hB_inv_lt_one).mul_left
    (((lacBase : ℝ)⁻¹) ^ (M + 1))
  have hb := tsum_of_norm_bounded (f := f) hgeom.hasSum fun j ↦ by
    rw [Real.norm_eq_abs, ← pow_add, (by omega : M + 1 + j = M + j + 1)]; exact hf j
  rw [Real.norm_eq_abs, tsum_mul_left,
    tsum_geometric_of_lt_one hB_inv_nonneg hB_inv_lt_one] at hb
  exact hb.trans_eq (by rw [pow_succ, mul_assoc,
    show (lacBase : ℝ)⁻¹ * (1 - (lacBase : ℝ)⁻¹)⁻¹ = (lacBase - 1 : ℝ)⁻¹ by
      rw [lacBase_def]; norm_num, mul_comm])

/-- Pointwise strict-separation `|t₁ - t₂| ^ (1 / 2)` lower oscillation for `Real.sparseLacunary`
on `[0, 1]`: for every `t₁ ∈ [0, 1]` and `δ > 0`, there exists `t₂ ∈ [0, 1]` with `t₂ ≠ t₁`,
`|t₁ - t₂| ≤ δ`, and `(1 / 5) * |t₁ - t₂| ^ (1 / 2) ≤ |sparseLacunary t₁ - sparseLacunary t₂|`. -/
theorem exists_strict_oscillation_sparseLacunary :
    ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
      ∃ t₂ ∈ Icc (0 : ℝ) 1, t₂ ≠ t₁ ∧ |t₁ - t₂| ≤ δ ∧
        (1 / 5 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) ≤ |sparseLacunary t₁ - sparseLacunary t₂| := by
  intro t₁ ht₁ δ hδ
  have hB_inv_nonneg : (0 : ℝ) ≤ (lacBase : ℝ)⁻¹ := by rw [lacBase_def]; positivity
  have hB_inv_lt_one : (lacBase : ℝ)⁻¹ < 1 := by rw [lacBase_def]; norm_num
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hB_inv_nonneg hB_inv_lt_one).eventually
      (Iio_mem_nhds hδ))
  let m : ℕ := m₀ + 1; let N : ℕ := altBound m
  have hm_le_N : m ≤ N := by
    have hid := altBound_strictMono.id_le m; dsimp only [id] at hid; exact hid
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
  have hpow_le_δ : ((lacBase : ℝ)⁻¹) ^ (2 * N + 2) ≤ δ :=
    (pow_le_pow_of_le_one hB_inv_nonneg hB_inv_lt_one.le (by omega)).trans (hm₀ m₀ le_rfl).le
  let a : ℝ := (lacBase : ℝ) ^ (2 * N + 2)
  have ha_ge_two : 2 ≤ a :=
    (show (2 : ℝ) ≤ (lacBase : ℝ) ^ 1 by rw [lacBase_def]; norm_num).trans
      (pow_le_pow_right₀ (by rw [lacBase_def]; norm_num) (by omega))
  have ha_pos : 0 < a := by linarith
  have ha_inv_le_half : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith)
  have hex_t₂ : ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ a⁻¹ ∧
      1 / 4 ≤ |triWave (a * t₁) - triWave (a * t₂)| := by
    rcases le_or_gt t₁ (1 / 2) with ht_left | ht_right
    · obtain ⟨v, hv, hosc⟩ := exists_mem_Icc_add_one_quarter_le_abs_triWave_sub (a * t₁)
      have hlow : t₁ ≤ v / a := (le_div_iff₀ ha_pos).mpr (by linarith [hv.1])
      have hhigh : v / a ≤ t₁ + a⁻¹ :=
        (div_le_iff₀ ha_pos).mpr (by linarith [hv.2, inv_mul_cancel₀ ha_pos.ne'])
      refine ⟨v / a, ⟨ht₁.1.trans hlow, by linarith⟩, ?_,
        by simpa only [mul_div_cancel₀ v ha_pos.ne'] using hosc⟩
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · obtain ⟨v, hv, hosc⟩ := exists_mem_Icc_sub_one_quarter_le_abs_triWave_sub (a * t₁)
      have hlow : t₁ - a⁻¹ ≤ v / a :=
        (le_div_iff₀ ha_pos).mpr (by linarith [hv.1, inv_mul_cancel₀ ha_pos.ne'])
      have hhigh : v / a ≤ t₁ := (div_le_iff₀ ha_pos).mpr (by linarith [hv.2])
      refine ⟨v / a, ⟨by linarith, hhigh.trans ht₁.2⟩, ?_,
        by simpa only [mul_div_cancel₀ v ha_pos.ne'] using hosc⟩
      rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨t₂, ht₂, hdist_a, htri_osc⟩ := hex_t₂
  have ht_ne : t₂ ≠ t₁ := fun heq ↦ by rw [heq, sub_self, abs_zero] at htri_osc; linarith
  have hdist_pow : |t₁ - t₂| ≤ ((lacBase : ℝ)⁻¹) ^ (2 * N + 2) := by
    simpa only [a, inv_pow] using hdist_a
  refine ⟨t₂, ht₂, ht_ne, hdist_pow.trans hpow_le_δ, ?_⟩
  have hs1 := summable_sparseTerm t₁; have hs2 := summable_sparseTerm t₂
  let Δ : ℕ → ℝ := fun k ↦ sparseTerm k t₁ - sparseTerm k t₂
  have hdecomp : sparseLacunary t₁ - sparseLacunary t₂ =
      (∑ i ∈ Finset.range N, Δ i) + Δ N + ∑' j : ℕ, Δ (j + (N + 1)) := by
    rw [sparseLacunary_def, lacunaryGen_def, lacunaryGen_def]
    change (∑' k, sparseTerm k t₁) - (∑' k, sparseTerm k t₂) = _
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ]
  have hΔN : (1 / 4 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (N + 1) ≤ |Δ N| := by
    rw [show Δ N = ((lacBase : ℝ)⁻¹) ^ (N + 1) * (triWave (a * t₁) - triWave (a * t₂)) by
      dsimp [Δ, sparseTerm, a]; rw [sparseCoeff_altBound (by omega), one_mul, ← mul_sub],
      abs_mul, abs_of_nonneg (pow_nonneg hB_inv_nonneg _), mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left htri_osc (pow_nonneg hB_inv_nonneg _)
  have hhead : |∑ i ∈ Finset.range N, Δ i| ≤ 2 * (lacBase : ℝ)⁻¹ * ((lacBase : ℝ)⁻¹) ^ (N + 1) := by
    have hsum_lip : ∑ i ∈ Finset.range N, |Δ i| ≤ 2 * (lacBase : ℝ) ^ N * |t₁ - t₂| := by
      rw [hn']; refine (Finset.sum_le_sum fun i _ ↦ abs_sparseTerm_sub_le_lip i t₁ t₂).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_range_lacBase_pow_le n') (abs_nonneg _)
    have hB_ne : (lacBase : ℝ) ≠ 0 := by rw [lacBase_def]; norm_num
    exact ((Finset.abs_sum_le_sum_abs Δ (Finset.range N)).trans hsum_lip).trans
      ((mul_le_mul_of_nonneg_left hdist_pow (by rw [lacBase_def]; positivity)).trans_eq
        (by rw [(by omega : 2 * N + 2 = N + (N + 2)), pow_add ((lacBase : ℝ)⁻¹) N (N + 2),
              mul_assoc 2 ((lacBase : ℝ) ^ N), ← mul_assoc ((lacBase : ℝ) ^ N), ← mul_pow,
              mul_inv_cancel₀ hB_ne, one_pow, one_mul, pow_succ ((lacBase : ℝ)⁻¹) (N + 1)]; ring))
  have htail : |∑' j : ℕ, Δ (j + (N + 1))| ≤ (lacBase : ℝ)⁻¹ * ((lacBase : ℝ)⁻¹) ^ (N + 1) := by
    have hb2 : |∑' j : ℕ, ((2 : ℝ) * Δ (j + (N + 1)))| ≤
        (lacBase - 1 : ℝ)⁻¹ * ((lacBase : ℝ)⁻¹) ^ (N + 1) :=
      abs_tsum_sparse_tail_le (N + 1) _ fun j ↦ by
        rw [abs_mul, abs_of_pos two_pos]
        have h := abs_sparseTerm_sub_le_half_pow (j + (N + 1)) t₁ t₂
        rw [(by omega : j + (N + 1) + 1 = N + 1 + j + 1)] at h; linarith
    rw [tsum_mul_left, abs_mul, abs_of_pos two_pos] at hb2
    exact (by linarith : |∑' j : ℕ, Δ (j + (N + 1))| ≤
      ((1 / 2 : ℝ) * (lacBase - 1 : ℝ)⁻¹) * ((lacBase : ℝ)⁻¹) ^ (N + 1)).trans
      (mul_le_mul_of_nonneg_right (by rw [lacBase_def]; norm_num) (pow_nonneg hB_inv_nonneg _))
  have hrev1 := abs_sub
    ((sparseLacunary t₁ - sparseLacunary t₂) - ∑ i ∈ Finset.range N, Δ i)
    (∑' j : ℕ, Δ (j + (N + 1)))
  rw [← show Δ N = (sparseLacunary t₁ - sparseLacunary t₂) -
    (∑ i ∈ Finset.range N, Δ i) - ∑' j : ℕ, Δ (j + (N + 1)) by linarith [hdecomp]] at hrev1
  have hrev2 := abs_sub (sparseLacunary t₁ - sparseLacunary t₂) (∑ i ∈ Finset.range N, Δ i)
  have hfive : (1 / 5 : ℝ) ≤ 1 / 4 - 3 * (lacBase : ℝ)⁻¹ := by rw [lacBase_def]; norm_num
  have hlower_pow : (1 / 5 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (N + 1) ≤
      |sparseLacunary t₁ - sparseLacunary t₂| := by nlinarith [pow_nonneg hB_inv_nonneg (N + 1)]
  have hsqrt_le : |t₁ - t₂| ^ (1 / 2 : ℝ) ≤ ((lacBase : ℝ)⁻¹) ^ (N + 1) := by
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hdist_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast ((lacBase : ℝ)⁻¹) (2 * N + 2), ← Real.rpow_mul hB_inv_nonneg,
      (by push_cast; ring : ((2 * N + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((N + 1 : ℕ) : ℝ)),
      Real.rpow_natCast] at h1
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans hlower_pow

/-- Despite `Real.sparseLacunary` satisfying `1/2`-Hölder continuity and pointwise strict
`|t₁ - t₂| ^ (1 / 2)` lower oscillation on `[0, 1]`, the lower box-counting dimension of its graph
over `[0, 1]` equals `1`. -/
theorem lowerBoxDim_graphOn_sparseLacunary :
    Metric.lowerBoxDim (Set.graphOn sparseLacunary (Icc 0 1)) = 1 := by
  refine le_antisymm ?_ (Metric.one_le_lowerBoxDim_graphOn_Icc zero_lt_one sparseLacunary)
  have hA_dim : Metric.upperBoxDim (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, Metric.upperBoxDim_Icc_zero_one]
  simpa only [ENNReal.ofReal_one] using
    Metric.lowerBoxDim_le_of_multiscale_lipschitz_approx
      (A := Icc (0 : ℝ) 1) (B := Set.graphOn sparseLacunary (Icc 0 1)) (d := 1) zero_le_one
      (Metric.isBounded_graphOn_Icc_of_continuous continuous_sparseLacunary 0 1) hA_dim
      (fun r ↦ altBound (r + 1)) (fun r ↦ altBound (r + 2)) (fun r ↦ r + 4) (fun _ ↦ by omega)
      (fun r ↦ by
        rw [show r + 2 = (r + 1) + 1 by omega, altBound_succ]
        exact (Nat.le_mul_of_pos_right r (by omega)).trans (Nat.mul_le_mul_right _ (by omega)))
      (fun r ↦ altBound_succ (r + 1)) fun r ↦ by
        let N₀ := altBound (r + 1); let N₁ := altBound (r + 2)
        let g_low : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N₀ + 1), sparseTerm k t
        let r_high : ℝ → ℝ := fun t ↦ ∑' j : ℕ, sparseTerm (j + N₁) t
        let K : ℝ≥0 := 2 * (lacBase : ℝ≥0) ^ (N₀ + 1)
        have h1_le_pow : (1 : ℝ≥0) ≤ (lacBase : ℝ≥0) ^ (N₀ + 1) :=
          one_le_pow₀ (by rw [lacBase_def]; norm_num)
        have h1_le_K : (1 : ℝ≥0) ≤ K :=
          (show (1 : ℝ≥0) ≤ 2 * 1 by norm_num).trans (mul_le_mul_of_nonneg_left h1_le_pow zero_le)
        refine ⟨K, fun t ↦ (t, g_low t), h1_le_K,
          (mul_le_mul_of_nonneg_right (by rw [lacBase_def]; norm_num) zero_le).trans_eq
            (pow_succ' (lacBase : ℝ≥0) (N₀ + 1)).symm, ?_, ?_⟩
        · refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hg_lip : |g_low t₁ - g_low t₂| ≤ (K : ℝ) * |t₁ - t₂| := by
            rw [show g_low t₁ - g_low t₂ =
              ∑ k ∈ Finset.range (N₀ + 1), (sparseTerm k t₁ - sparseTerm k t₂) by
              dsimp [g_low]; rw [← Finset.sum_sub_distrib]]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ abs_sparseTerm_sub_le_lip k t₁ t₂)).trans ?_
            rw [← Finset.sum_mul, show (K : ℝ) = 2 * (lacBase : ℝ) ^ (N₀ + 1) by
              dsimp [K]; push_cast; rfl]
            exact mul_le_mul_of_nonneg_right (sum_range_lacBase_pow_le N₀) (abs_nonneg _)
          have h1K_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1_le_K
          exact max_le (by nlinarith [abs_nonneg (t₁ - t₂)]) hg_lip
        · rintro _ ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
          have hsplit : sparseLacunary t = g_low t + r_high t := by
            rw [sparseLacunary_def, lacunaryGen_def]
            change (∑' k, sparseTerm k t) = _
            rw [← (summable_sparseTerm t).sum_add_tsum_nat_add N₁]; congr 1
            have hsub : Finset.range (N₀ + 1) ⊆ Finset.range N₁ := fun x hx ↦
              Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hx; have := altBound_add_six_le_succ (r + 1)
                dsimp [N₀, N₁] at *; omega)
            refine (Finset.sum_subset hsub fun k hk_N₁ hk_not ↦ ?_).symm
            have hk_gt : N₀ < k := by simp only [Finset.mem_range, not_lt] at hk_not; omega
            have hbi := blockIndex_eq_iff.mpr ⟨hk_gt.le, Finset.mem_range.mp hk_N₁⟩
            have hc0 : sparseCoeff k = 0 := by
              rw [sparseCoeff_def]; split_ifs with hex
              · rcases hex with ⟨m, _, rfl⟩; rw [blockIndex_altBound] at hbi
                dsimp [N₀] at hk_gt; rw [hbi] at hk_gt; exact (lt_irrefl _ hk_gt).elim
              · rfl
            dsimp [sparseTerm]; rw [hc0, zero_mul, zero_mul]
          rw [Prod.dist_eq, dist_self, Real.dist_eq,
            show sparseLacunary t - g_low t = r_high t by linarith, max_eq_right (abs_nonneg _)]
          have hb := abs_tsum_sparse_tail_le N₁ (fun j ↦ sparseTerm (j + N₁) t) fun j ↦ by
            rw [abs_of_nonneg (sparseTerm_nonneg _ _)]
            have h := sparseTerm_le_half_pow (j + N₁) t
            have hp : 0 ≤ ((lacBase : ℝ)⁻¹) ^ (N₁ + j + 1) := by rw [lacBase_def]; positivity
            rw [(by omega : j + N₁ + 1 = N₁ + j + 1)] at h; linarith
          exact hb.trans (mul_le_of_le_one_left (by rw [lacBase_def]; positivity)
            (by rw [lacBase_def]; norm_num))

end SparseAnalysis

end Real

/-! ### 4. Counterexample on `[2, 3]` Under `[0, 1]` Lipschitz Continuity -/

namespace Complex

open _root_.Complex

/-- Explicit counterexample on `[2, 3]` showing that Lipschitz continuity of `h` on `[0, 1]` alone
does not equalize the graph upper box-counting dimensions of `g + i h`, `g + h`, and `(g, h)` with
that of `g` on `[a, b]`. -/
theorem exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one :
    ∃ g h : ℝ → ℝ,
      ContinuousOn g (Icc 2 3) ∧ ContinuousOn h (Icc 2 3) ∧ LipschitzOnWith 0 h (Icc 0 1) ∧
      Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) = 1 ∧
      Metric.upperBoxDim
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) =
          ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) ≠
        Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) ∧
      Metric.upperBoxDim (Set.graphOn (g + h) (Icc 2 3)) ≠
        Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) ≠
        Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) := by
  let g : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun x ↦ if x ≤ 2 then 0 else Real.lacunaryHalfHolder (x - 2)
  have hh_eq_on : ∀ x ∈ Icc (2 : ℝ) 3, h x = Real.lacunaryHalfHolder (x - 2) := by
    intro x hx; dsimp [h]; split_ifs with hle
    · rw [le_antisymm hle hx.1, sub_self, Real.lacunaryHalfHolder_zero]
    · rfl
  have hh_cont : ContinuousOn h (Icc 2 3) :=
    ((Real.continuous_lacunaryHalfHolder.comp
      (continuous_id.sub continuous_const)).continuousOn).congr hh_eq_on
  have hh_lip01 : LipschitzOnWith 0 h (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      dsimp only [h]
      rw [ite_eq_left_iff.mpr fun h1 ↦ (h1 (by linarith [hx.2])).elim,
        ite_eq_left_iff.mpr fun h1 ↦ (h1 (by linarith [hy.2])).elim]; simp
  have hg_dim : Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) = 1 := by
    have hbi : BiLipschitzWith 1 1 (fun x : ℝ ↦ (x, (0 : ℝ))) :=
      biLipschitzWith_iff_dist.mpr fun x y ↦ by simp [Prod.dist_eq]
    rw [← show (fun x : ℝ ↦ (x, (0 : ℝ))) '' Icc (2 : ℝ) 3 = Set.graphOn g (Icc 2 3) by
      ext ⟨x, y⟩; simp [g, Set.graphOn, eq_comm],
      BiLipschitzOnWith.upperBoxDim_image hbi.biLipschitzOnWith]
    exact Metric.upperBoxDim_Icc_eq_one (by norm_num)
  have hsum_dim : Metric.upperBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    have hbi : BiLipschitzWith 1 1 (fun p : ℝ × ℝ ↦ (p.1 + 2, p.2)) :=
      biLipschitzWith_iff_dist.mpr fun p q ↦ by simp [Prod.dist_eq]
    have himg : (fun p : ℝ × ℝ ↦ (p.1 + 2, p.2)) ''
        Set.graphOn Real.lacunaryHalfHolder (Icc 0 1) = Set.graphOn (g + h) (Icc 2 3) := by
      ext ⟨x, y⟩; simp only [mem_image, Set.mem_graphOn, mem_Icc, Prod.exists, Prod.mk.injEq,
        Pi.add_apply, g, zero_add]
      refine ⟨?_, fun ⟨hx, rfl⟩ ↦
        ⟨x - 2, Real.lacunaryHalfHolder (x - 2), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩,
          sub_add_cancel x 2, (hh_eq_on x hx).symm⟩⟩
      rintro ⟨t, _, ⟨⟨ht0, ht1⟩, rfl⟩, rfl, rfl⟩
      have ht2 : t + 2 ∈ Icc (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
      rw [hh_eq_on (t + 2) ht2, add_sub_cancel_right]; exact ⟨ht2, rfl⟩
    rw [← himg, BiLipschitzOnWith.upperBoxDim_image hbi.biLipschitzOnWith]
    exact Real.hasBoxDim_graphOn_lacunaryHalfHolder.upperBoxDim_eq
  have hprod_dim :
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    have hbi : BiLipschitzWith 1 1 (fun p : ℝ × ℝ ↦ (p.1, ((0 : ℝ), p.2))) :=
      biLipschitzWith_iff_dist.mpr fun p q ↦ by simp [Prod.dist_eq]
    rw [← show (fun p : ℝ × ℝ ↦ (p.1, ((0 : ℝ), p.2))) '' Set.graphOn (g + h) (Icc 2 3) =
        Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3) by ext ⟨x, y, z⟩; simp [g, Set.graphOn, eq_comm],
      BiLipschitzOnWith.upperBoxDim_image hbi.biLipschitzOnWith, hsum_dim]
  have hcomplex_dim := (upperBoxDim_graphOn_eq_prod g h).trans hprod_dim
  have hne : ENNReal.ofReal (3 / 2) ≠ (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]; intro heq
    linarith [(ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp heq]
  exact ⟨g, h, continuousOn_const, hh_cont, hh_lip01, hg_dim, hcomplex_dim, hsum_dim, hprod_dim,
    by rw [hcomplex_dim, hg_dim]; exact hne, by rw [hsum_dim, hg_dim]; exact hne,
    by rw [hprod_dim, hg_dim]; exact hne⟩

/-- Companion counterexample on `[2, 3]` (using `Real.peanoFst`) showing that Lipschitz continuity
of `h` on `[0, 1]` alone fails to equalize any of the four fractal dimensions (`dimH`,
`lowerBoxDim`, `upperBoxDim`, `packingDim`) of `g + i h`, `g + h`, and `(g, h)` with those of
`g` on `[a, b]`: every dimension of the combined graphs equals `3 / 2`, whereas every dimension of
`G(g)` equals `1`. -/
theorem exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one :
    ∃ g h : ℝ → ℝ,
      ContinuousOn g (Icc 2 3) ∧ ContinuousOn h (Icc 2 3) ∧ LipschitzOnWith 0 h (Icc 0 1) ∧
      dimH (Set.graphOn g (Icc 2 3)) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn g (Icc 2 3)) = 1 ∧
      Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) = 1 ∧
      Metric.packingDim (Set.graphOn g (Icc 2 3)) = 1 ∧
      dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) ∧
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) ∧
      Metric.packingDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) ∧
      dimH (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.lowerBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.packingDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      dimH (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) ∧
      ENNReal.ofReal (3 / 2) ≠ (1 : ℝ≥0∞) := by
  let g : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun x ↦ if x ≤ 2 then 0 else Real.peanoFst (x - 2)
  have hh_eq_on : ∀ x ∈ Icc (2 : ℝ) 3, h x = Real.peanoFst (x - 2) := by
    intro x hx; dsimp [h]; split_ifs with hle
    · rw [le_antisymm hle hx.1, sub_self, Real.peanoFst_zero]
    · rfl
  have hh_cont : ContinuousOn h (Icc 2 3) :=
    ((Real.continuous_peanoFst.comp
      (continuous_id.sub continuous_const)).continuousOn).congr hh_eq_on
  have hh_lip01 : LipschitzOnWith 0 h (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      dsimp only [h]
      rw [ite_eq_left_iff.mpr fun h1 ↦ (h1 (by linarith [hx.2])).elim,
        ite_eq_left_iff.mpr fun h1 ↦ (h1 (by linarith [hy.2])).elim]; simp
  have hbi_g : BiLipschitzWith 1 1 (fun x : ℝ ↦ (x, (0 : ℝ))) :=
    biLipschitzWith_iff_dist.mpr fun x y ↦ by simp [Prod.dist_eq]
  have himg_g : (fun x : ℝ ↦ (x, (0 : ℝ))) '' Icc (2 : ℝ) 3 = Set.graphOn g (Icc 2 3) := by
    ext ⟨x, y⟩; simp [g, Set.graphOn, eq_comm]
  have hg_dimH : dimH (Set.graphOn g (Icc 2 3)) = 1 := by
    rw [← himg_g, BiLipschitzOnWith.dimH_image hbi_g.biLipschitzOnWith]
    exact Metric.dimH_Icc_eq_one (by norm_num)
  have hg_lower : Metric.lowerBoxDim (Set.graphOn g (Icc 2 3)) = 1 := by
    rw [← himg_g, BiLipschitzOnWith.lowerBoxDim_image hbi_g.biLipschitzOnWith]
    exact Metric.lowerBoxDim_Icc_eq_one (by norm_num)
  have hg_upper : Metric.upperBoxDim (Set.graphOn g (Icc 2 3)) = 1 := by
    rw [← himg_g, BiLipschitzOnWith.upperBoxDim_image hbi_g.biLipschitzOnWith]
    exact Metric.upperBoxDim_Icc_eq_one (by norm_num)
  have hg_pack : Metric.packingDim (Set.graphOn g (Icc 2 3)) = 1 := by
    rw [← himg_g, BiLipschitzWith.packingDim_image hbi_g]
    exact Metric.packingDim_Icc_eq_one (by norm_num)
  have hbi_add : BiLipschitzWith 1 1 (fun p : ℝ × ℝ ↦ (p.1 + 2, p.2)) :=
    biLipschitzWith_iff_dist.mpr fun p q ↦ by simp [Prod.dist_eq]
  have himg_add : (fun p : ℝ × ℝ ↦ (p.1 + 2, p.2)) ''
      Set.graphOn Real.peanoFst (Icc 0 1) = Set.graphOn (g + h) (Icc 2 3) := by
    ext ⟨x, y⟩; simp only [mem_image, Set.mem_graphOn, mem_Icc, Prod.exists, Prod.mk.injEq,
      Pi.add_apply, g, zero_add]
    refine ⟨?_, fun ⟨hx, rfl⟩ ↦
      ⟨x - 2, Real.peanoFst (x - 2), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩,
        sub_add_cancel x 2, (hh_eq_on x hx).symm⟩⟩
    rintro ⟨t, _, ⟨⟨ht0, ht1⟩, rfl⟩, rfl, rfl⟩
    have ht2 : t + 2 ∈ Icc (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
    rw [hh_eq_on (t + 2) ht2, add_sub_cancel_right]; exact ⟨ht2, rfl⟩
  have hsum_dimH : dimH (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    rw [← himg_add, BiLipschitzOnWith.dimH_image hbi_add.biLipschitzOnWith]
    exact Real.dimH_graphOn_peanoFst
  have hsum_lower :
      Metric.lowerBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    rw [← himg_add, BiLipschitzOnWith.lowerBoxDim_image hbi_add.biLipschitzOnWith]
    exact Real.hasBoxDim_graphOn_peanoFst.lowerBoxDim_eq
  have hsum_upper :
      Metric.upperBoxDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    rw [← himg_add, BiLipschitzOnWith.upperBoxDim_image hbi_add.biLipschitzOnWith]
    exact Real.hasBoxDim_graphOn_peanoFst.upperBoxDim_eq
  have hsum_pack :
      Metric.packingDim (Set.graphOn (g + h) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    rw [← himg_add, BiLipschitzWith.packingDim_image hbi_add]
    exact Real.packingDim_graphOn_peanoFst
  have hbi_prod : BiLipschitzWith 1 1 (fun p : ℝ × ℝ ↦ (p.1, ((0 : ℝ), p.2))) :=
    biLipschitzWith_iff_dist.mpr fun p q ↦ by simp [Prod.dist_eq]
  have himg_prod :
      (fun p : ℝ × ℝ ↦ (p.1, ((0 : ℝ), p.2))) '' Set.graphOn (g + h) (Icc 2 3) =
        Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3) := by
    ext ⟨x, y, z⟩; simp [g, Set.graphOn, eq_comm]
  have hprod_dimH :
      dimH (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) = ENNReal.ofReal (3 / 2) := by
    rw [← himg_prod, BiLipschitzOnWith.dimH_image hbi_prod.biLipschitzOnWith, hsum_dimH]
  have hprod_lower :
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) := by
    rw [← himg_prod, BiLipschitzOnWith.lowerBoxDim_image hbi_prod.biLipschitzOnWith, hsum_lower]
  have hprod_upper :
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) := by
    rw [← himg_prod, BiLipschitzOnWith.upperBoxDim_image hbi_prod.biLipschitzOnWith, hsum_upper]
  have hprod_pack :
      Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) (Icc 2 3)) =
        ENNReal.ofReal (3 / 2) := by
    rw [← himg_prod, BiLipschitzWith.packingDim_image hbi_prod, hsum_pack]
  have hcomplex_dimH := (dimH_graphOn_eq_prod g h).trans hprod_dimH
  have hcomplex_lower := (lowerBoxDim_graphOn_eq_prod g h).trans hprod_lower
  have hcomplex_upper := (upperBoxDim_graphOn_eq_prod g h).trans hprod_upper
  have hcomplex_pack := (packingDim_graphOn_eq_prod g h).trans hprod_pack
  have hne : ENNReal.ofReal (3 / 2) ≠ (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]; intro heq
    linarith [(ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp heq]
  exact ⟨g, h, continuousOn_const, hh_cont, hh_lip01, hg_dimH, hg_lower, hg_upper, hg_pack,
    hcomplex_dimH, hcomplex_lower, hcomplex_upper, hcomplex_pack,
    hsum_dimH, hsum_lower, hsum_upper, hsum_pack,
    hprod_dimH, hprod_lower, hprod_upper, hprod_pack, hne⟩

end Complex
end Papers.arxiv_2204_03622
end
