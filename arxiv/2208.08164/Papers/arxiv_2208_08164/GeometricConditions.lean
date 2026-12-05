module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08164.OperatorEstimates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Geometric Propagation Conditions for Nonlocal Truncated and Eigenvalue Supersolutions

This module formalizes the geometric positivity-set conditions `G_{Ω, U, k}` (`SatisfiesGeomTrunc`)
and `\mathcal{G}_{Ω, U, k}` (`SatisfiesGeomEigen`), proves the implication
`\mathcal{G}_{Ω, U, k} → G_{Ω, U, k}`, establishes compactness of the Stiefel set of orthonormal
`k`-frames and the Fatou + lower-semicontinuity directional propagation lemma, and proves the
pointwise and global propagation of minima theorems for viscosity supersolutions of the $k$-th
fractional truncated Laplacian (`I^-_k`) and $k$-th fractional eigenvalue (`I_k`) equations.

## Main declarations

* `Papers.arxiv_2208_08164.SatisfiesGeomTrunc`,
  `Papers.arxiv_2208_08164.satisfiesGeomTrunc_def`,
  `Papers.arxiv_2208_08164.satisfiesGeomTrunc_iff`: geometric condition $G_{\Omega, U, k}$.
* `Papers.arxiv_2208_08164.SatisfiesGeomEigen`,
  `Papers.arxiv_2208_08164.satisfiesGeomEigen_def`,
  `Papers.arxiv_2208_08164.satisfiesGeomEigen_iff`,
  `Papers.arxiv_2208_08164.SatisfiesGeomEigen.satisfiesGeomTrunc`:
  geometric condition $\mathcal{G}_{\Omega, U, k}$ and its implication $G_{\Omega, U, k}$.
* `Papers.arxiv_2208_08164.isCompact_orthonormal`,
  `Papers.arxiv_2208_08164.forall_eq_zero_add_smul_of_tendsto_dirFracOp`:
  compactness of the Stiefel set of orthonormal $k$-frames and the Fatou + lower-semicontinuity
  propagation lemma along convergent unit directions.
* `Papers.arxiv_2208_08164.exists_orthonormal_notMem_positivitySet_at`,
  `Papers.arxiv_2208_08164.geomTrunc_positivitySet_of_supersol`: pointwise and global
  propagation of minima for viscosity supersolutions of $\mathcal{I}^-_k u \le 0$.
* `Papers.arxiv_2208_08164.exists_submodule_notMem_positivitySet_at`,
  `Papers.arxiv_2208_08164.geomEigen_positivitySet_of_supersol`: pointwise and global
  propagation of minima for viscosity supersolutions of $\mathcal{I}_k u \le 0$.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 1, Definition 1 (`SatisfiesGeomTrunc`), Definition `\label{def2}`
  (`SatisfiesGeomEigen`, `SatisfiesGeomEigen.satisfiesGeomTrunc`),
  Section 2, Theorem `\label{th1}` (`geomTrunc_positivitySet_of_supersol`,
  `exists_orthonormal_notMem_positivitySet_at`), and
  Section 3, Theorem `\label{th5}` (`geomEigen_positivitySet_of_supersol`,
  `exists_submodule_notMem_positivitySet_at`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

section GeometricDefinitions

variable {N : ℕ}

/-- Geometric condition `G_{Ω, U, k}`: `Ω \ U` is nonempty, and every `x ∈ Ω \ U` admits an
orthonormal `k`-frame `{ξ_i}_{i=1}^k` in `ℝ^N` such that `x + τ ξ_i ∉ U` for all `τ ∈ ℝ`
and `i : Fin k`. -/
def SatisfiesGeomTrunc (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  (Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U, ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
    Orthonormal ℝ ξ ∧ ∀ i : Fin k, ∀ τ : ℝ, x + τ • ξ i ∉ U

theorem satisfiesGeomTrunc_def (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) :
    SatisfiesGeomTrunc k Ω U = ((Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U,
      ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
        Orthonormal ℝ ξ ∧ ∀ i : Fin k, ∀ τ : ℝ, x + τ • ξ i ∉ U) := by
  rfl

@[simp, grind =]
theorem satisfiesGeomTrunc_iff (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) :
    SatisfiesGeomTrunc k Ω U ↔ (Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U,
      ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
        Orthonormal ℝ ξ ∧ ∀ i : Fin k, ∀ τ : ℝ, x + τ • ξ i ∉ U := by
  rfl

/-- Geometric condition `\mathcal{G}_{Ω, U, k}`: `Ω \ U` is nonempty, and every `x ∈ Ω \ U`
admits a `k`-dimensional linear subspace `V ⊆ ℝ^N` such that `x + v ∉ U` for all `v ∈ V`. -/
def SatisfiesGeomEigen (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  (Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U, ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    Module.finrank ℝ V = k ∧ ∀ v ∈ V, x + v ∉ U

theorem satisfiesGeomEigen_def (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) :
    SatisfiesGeomEigen k Ω U = ((Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U,
      ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        Module.finrank ℝ V = k ∧ ∀ v ∈ V, x + v ∉ U) := by
  rfl

@[simp, grind =]
theorem satisfiesGeomEigen_iff (k : ℕ) (Ω U : Set (EuclideanSpace ℝ (Fin N))) :
    SatisfiesGeomEigen k Ω U ↔ (Ω \ U).Nonempty ∧ ∀ x ∈ Ω \ U,
      ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        Module.finrank ℝ V = k ∧ ∀ v ∈ V, x + v ∉ U := by
  rfl

private lemma exists_orthonormal_mem_of_finrank_eq {k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV : Module.finrank ℝ V = k) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ ξ ∧ ∀ i : Fin k, ξ i ∈ V := by
  let b := stdOrthonormalBasis ℝ V
  refine ⟨fun i ↦ V.subtypeₗᵢ (b (Fin.cast hV.symm i)), ?_, fun i ↦ (b (Fin.cast hV.symm i)).2⟩
  exact (b.orthonormal.comp (Fin.cast hV.symm)
    (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))).comp_linearIsometry
    V.subtypeₗᵢ

/-- Geometric condition `\mathcal{G}_{Ω, U, k}` implies `G_{Ω, U, k}`. -/
theorem SatisfiesGeomEigen.satisfiesGeomTrunc {k : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (h : SatisfiesGeomEigen k Ω U) : SatisfiesGeomTrunc k Ω U := by
  rw [satisfiesGeomEigen_iff] at h
  rw [satisfiesGeomTrunc_iff]
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨V, hV_dim, hV_notMem⟩ := h.2 x hx
  obtain ⟨ξ, hξ_orth, hξ_mem⟩ := exists_orthonormal_mem_of_finrank_eq hV_dim
  exact ⟨ξ, hξ_orth, fun i τ ↦ hV_notMem (τ • ξ i) (V.smul_mem τ (hξ_mem i))⟩

end GeometricDefinitions

section StiefelCompactnessAndPropagation

/-- The Stiefel set of orthonormal `k`-frames in `ℝ^N` is compact. -/
theorem isCompact_orthonormal {N : ℕ} (k : ℕ) :
    IsCompact {ξ : Fin k → EuclideanSpace ℝ (Fin N) | Orthonormal ℝ ξ} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin k ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hsub : {ξ : Fin k → EuclideanSpace ℝ (Fin N) | Orthonormal ℝ ξ} ⊆
      Set.univ.pi fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    intro ξ hξ i _
    rw [Metric.mem_closedBall, dist_zero_right, hξ.norm_eq_one i]
  have hclosed : IsClosed {ξ : Fin k → EuclideanSpace ℝ (Fin N) | Orthonormal ℝ ξ} := by
    have heq : {ξ : Fin k → EuclideanSpace ℝ (Fin N) | Orthonormal ℝ ξ} =
        (⋂ i : Fin k, (fun ξ ↦ ‖ξ i‖) ⁻¹' {1}) ∩
          ⋂ i : Fin k, ⋂ j : Fin k,
            if i = j then Set.univ else (fun ξ ↦ ⟪ξ i, ξ j⟫_ℝ) ⁻¹' {0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Orthonormal, Pairwise]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i j ↦ ?_⟩
        split_ifs with hij
        · exact Set.mem_univ _
        · exact h2 hij
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i j hij ↦ ?_⟩
        have h := h2 i j
        simpa [hij] using h
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply i).norm).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    split_ifs
    · exact isClosed_univ
    · exact isClosed_singleton.preimage ((continuous_apply i).inner (continuous_apply j))
  exact hpi.of_isClosed_subset hclosed hsub

private lemma testSplice_zero_integrable_and_bound {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        IntegrableOn (dirFracIntegrand s ξ (testSplice u 0 x₀ δ) x₀) (Ioi (0 : ℝ))) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        |dirFracOp s ξ (testSplice u 0 x₀ δ) x₀| ≤ M) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  have hu_abs : ∀ x, |u x| ≤ B := fun x ↦
    Real.norm_eq_abs (u x) ▸ hB (u x) (Set.mem_range_self x)
  exact integrableOn_dirFracIntegrand_testSplice_and_bound hs hu_lsc.measurable hu_abs hδ
    contDiffOn_const

private lemma testSplice_zero_nonneg {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ testSplice u 0 x₀ δ y := by
  by_cases hy : y ∈ Metric.ball x₀ δ
  · rw [testSplice_of_mem hy]; exact le_rfl
  · rw [testSplice_of_notMem hy]; exact hu_nn y

private lemma dirFracOp_testSplice_zero_nonneg {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ dirFracOp s ξ (testSplice u 0 x₀ δ) x₀ := by
  rw [dirFracOp_def]
  refine mul_nonneg (fractionalDirConst_pos hs).le ?_
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ ?_
  rw [dirFracIntegrand_def, testSplice_self hδ]
  have h1 := testSplice_zero_nonneg hu_nn (x₀ + τ • ξ) (x₀ := x₀) (δ := δ)
  have h2 := testSplice_zero_nonneg hu_nn (x₀ - τ • ξ) (x₀ := x₀) (δ := δ)
  exact div_nonneg (by dsimp; linarith) (Real.rpow_nonneg hτ.le _)

private lemma eq_zero_of_ae_dirFracIntegrand_eq_zero {N : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_nn : ∀ x, 0 ≤ u x) {x₀ v : EuclideanSpace ℝ (Fin N)} (hx₀ : u x₀ = 0)
    (hae : (fun τ ↦ ENNReal.ofReal (dirFracIntegrand s v u x₀ τ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      0)
    {τ : ℝ} (hτ : 0 < τ) : u (x₀ + τ • v) = 0 := by
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hu_nn _)
  let S : Set ℝ := (fun t : ℝ ↦ x₀ + t • v) ⁻¹' (u ⁻¹' Ioi 0) ∩ Ioi 0
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hS_open : IsOpen S := ((hu_lsc.isOpen_preimage 0).preimage hcont).inter isOpen_Ioi
  have hS_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) S := by
    rw [Measure.restrict_apply hS_open.measurableSet, Set.inter_eq_left.mpr Set.inter_subset_right]
    exact hS_open.measure_pos volume ⟨τ, hpos, hτ⟩
  have hS_null : (volume.restrict (Ioi (0 : ℝ))) S = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae)
    have hnum : 0 < u (x₀ + t • v) + u (x₀ - t • v) - 2 * u x₀ := by
      have h1 : 0 < u (x₀ + t • v) := ht.1
      have h2 : 0 ≤ u (x₀ - t • v) := hu_nn _
      linarith
    have hgt : 0 < dirFracIntegrand s v u x₀ t := by
      rw [dirFracIntegrand_def]
      exact div_pos hnum (Real.rpow_pos_of_pos ht.2 _)
    exact (ENNReal.ofReal_pos.mpr hgt).ne'
  exact hS_pos.ne' hS_null

/-- Fatou and lower-semicontinuity propagation lemma: if `u ≥ 0` is bounded and lower
semicontinuous with `u x₀ = 0`, `ξ n → ξLim` with `‖ξ n‖ = 1`, `r n > 0` with `r n → 0`, and
`dirFracOp s (ξ n) (testSplice u 0 x₀ (r n)) x₀ ≤ a n` with `a n → 0`, then
`u (x₀ + τ • ξLim) = 0` for all `τ : ℝ`. -/
theorem forall_eq_zero_add_smul_of_tendsto_dirFracOp {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : u x₀ = 0)
    {ξ : ℕ → EuclideanSpace ℝ (Fin N)} {ξLim : EuclideanSpace ℝ (Fin N)}
    (hξ_lim : Tendsto ξ atTop (𝓝 ξLim)) (hξ_norm : ∀ n, ‖ξ n‖ = 1)
    {r a : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (ha_lim : Tendsto a atTop (𝓝 0))
    (hbound : ∀ n, dirFracOp s (ξ n) (testSplice u 0 x₀ (r n)) x₀ ≤ a n) :
    ∀ τ : ℝ, u (x₀ + τ • ξLim) = 0 := by
  let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ testSplice u 0 x₀ (r n)
  let f : ℕ → ℝ → ℝ := fun n τ ↦ dirFracIntegrand s (ξ n) (ψ n) x₀ τ
  have hf_int : ∀ n, Integrable (f n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    obtain ⟨_, _, hint, _⟩ := testSplice_zero_integrable_and_bound hs hu_lsc hu_bdd (hr_pos n)
    exact hint (ξ n) (hξ_norm n).le
  have hf_ae_nn : ∀ n, 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f n := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [show f n τ = dirFracIntegrand s (ξ n) (ψ n) x₀ τ from rfl, dirFracIntegrand_def]
    rw [show ψ n x₀ = 0 from testSplice_self (hr_pos n)]
    have h1 := testSplice_zero_nonneg hu_nn (x₀ + τ • ξ n) (x₀ := x₀) (δ := r n)
    have h2 := testSplice_zero_nonneg hu_nn (x₀ - τ • ξ n) (x₀ := x₀) (δ := r n)
    exact div_nonneg (by linarith) (Real.rpow_nonneg hτ.le _)
  have hcs_pos : 0 < fractionalDirConst s := fractionalDirConst_pos hs
  have hle_enn : ∀ n, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (f n τ) ≤
      ENNReal.ofReal (a n / fractionalDirConst s) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_ae_nn n)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hcs_pos, mul_comm, ← dirFracOp_def]
    exact hbound n
  have ha_enn : Tendsto (fun n ↦ ENNReal.ofReal (a n / fractionalDirConst s)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (by simpa using ha_lim.div_const (fractionalDirConst s))
  have hliminf_le : liminf (fun n ↦ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (f n τ)) atTop ≤ 0 :=
    (liminf_le_liminf (Eventually.of_forall hle_enn)).trans_eq ha_enn.liminf_eq
  have hptwise : ∀ τ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (dirFracIntegrand s ξLim u x₀ τ) ≤
        liminf (fun n ↦ ENNReal.ofReal (f n τ)) atTop := fun τ hτ ↦ by
    by_contra! hlt
    let L := liminf (fun n ↦ ENNReal.ofReal (f n τ)) atTop
    have hL_ne_top : L ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
    have hL_lt : L.toReal < dirFracIntegrand s ξLim u x₀ τ := ENNReal.toReal_lt_of_lt_ofReal hlt
    let c : ℝ := (L.toReal + dirFracIntegrand s ξLim u x₀ τ) / 2
    have hc_gt : L.toReal < c := by dsimp [c]; linarith
    have hc_lt : c < dirFracIntegrand s ξLim u x₀ τ := by dsimp [c]; linarith
    have hden_pos : 0 < τ ^ (1 + 2 * s) := Real.rpow_pos_of_pos hτ _
    rw [dirFracIntegrand_def, hx₀, mul_zero, sub_zero, lt_div_iff₀ hden_pos] at hc_lt
    let ε : ℝ := (u (x₀ + τ • ξLim) + u (x₀ - τ • ξLim) - c * τ ^ (1 + 2 * s)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let a₁ : ℝ := u (x₀ + τ • ξLim) - ε
    let a₂ : ℝ := u (x₀ - τ • ξLim) - ε
    have hev_p : ∀ᶠ n in atTop, a₁ < u (x₀ + τ • ξ n) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.smul hξ_lim)).eventually
        (hu_lsc (x₀ + τ • ξLim) a₁ (by dsimp [a₁]; linarith))
    have hev_m : ∀ᶠ n in atTop, a₂ < u (x₀ - τ • ξ n) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.smul hξ_lim)).eventually
        (hu_lsc (x₀ - τ • ξLim) a₂ (by dsimp [a₂]; linarith))
    have hev_r : ∀ᶠ n in atTop, r n < τ := hr_lim.eventually (gt_mem_nhds hτ)
    have hev_le : ∀ᶠ n in atTop, ENNReal.ofReal c ≤ ENNReal.ofReal (f n τ) := by
      filter_upwards [hev_p, hev_m, hev_r] with n hnp hnm hnr
      have hnot_p : x₀ + τ • ξ n ∉ Metric.ball x₀ (r n) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ.le, hξ_norm n, mul_one, not_lt]
        exact hnr.le
      have hnot_m : x₀ - τ • ξ n ∉ Metric.ball x₀ (r n) := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hτ.le, hξ_norm n, mul_one, not_lt]
        exact hnr.le
      have hfn : f n τ = (u (x₀ + τ • ξ n) + u (x₀ - τ • ξ n)) / τ ^ (1 + 2 * s) := by
        dsimp [f, ψ]
        rw [dirFracIntegrand_def, testSplice_of_notMem hnot_p, testSplice_of_notMem hnot_m,
          testSplice_self (hr_pos n)]
        simp only [Pi.zero_apply, mul_zero, sub_zero]
      have hlt_c : c < f n τ := by
        rw [hfn, lt_div_iff₀ hden_pos]
        have hsum : a₁ + a₂ = c * τ ^ (1 + 2 * s) := by dsimp [a₁, a₂, ε]; ring
        linarith
      exact ENNReal.ofReal_le_ofReal hlt_c.le
    have hle_L : ENNReal.ofReal c ≤ L := le_liminf_of_le (by isBoundedDefault) hev_le
    exact hc_gt.not_ge ((ENNReal.ofReal_le_iff_le_toReal hL_ne_top).mp hle_L)
  have hfatou : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (dirFracIntegrand s ξLim u x₀ τ) ≤ 0 := by
    calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (dirFracIntegrand s ξLim u x₀ τ)
        ≤ ∫⁻ τ in Ioi (0 : ℝ), liminf (fun n ↦ ENNReal.ofReal (f n τ)) atTop :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hptwise)
      _ ≤ liminf (fun n ↦ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (f n τ)) atTop :=
          lintegral_liminf_le' fun n ↦ (hf_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ 0 := hliminf_le
  have hmeas_g : Measurable (fun τ ↦ ENNReal.ofReal (dirFracIntegrand s ξLim u x₀ τ)) := by
    refine Measurable.ennreal_ofReal ?_
    rw [show dirFracIntegrand s ξLim u x₀ = fun τ ↦
        (u (x₀ + τ • ξLim) + u (x₀ - τ • ξLim) - 2 * u x₀) / τ ^ (1 + 2 * s) from
      funext (dirFracIntegrand_def s ξLim u x₀)]
    have hp : Measurable fun τ : ℝ ↦ u (x₀ + τ • ξLim) :=
      hu_lsc.measurable.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have hm : Measurable fun τ : ℝ ↦ u (x₀ - τ • ξLim) :=
      hu_lsc.measurable.comp (continuous_const.sub (continuous_id.smul continuous_const)).measurable
    have hden : Measurable fun τ : ℝ ↦ τ ^ (1 + 2 * s) :=
      continuous_id.measurable.pow_const (1 + 2 * s)
    exact ((hp.add hm).sub measurable_const).div hden
  have hae_zero :
      (fun τ ↦ ENNReal.ofReal (dirFracIntegrand s ξLim u x₀ τ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        0 :=
    (lintegral_eq_zero_iff hmeas_g).mp (le_antisymm hfatou zero_le)
  intro τ
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have hae_neg : (fun t ↦ ENNReal.ofReal (dirFracIntegrand s (-ξLim) u x₀ t)) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] 0 := by
      simpa only [dirFracIntegrand_neg] using hae_zero
    have heq : x₀ + τ • ξLim = x₀ + (-τ) • (-ξLim) := by simp [smul_neg, neg_smul]
    rw [heq]
    exact eq_zero_of_ae_dirFracIntegrand_eq_zero hu_lsc hu_nn hx₀ hae_neg (neg_pos.mpr hτ)
  · simp [hx₀]
  · exact eq_zero_of_ae_dirFracIntegrand_eq_zero hu_lsc hu_nn hx₀ hae_zero hτ

end StiefelCompactnessAndPropagation

section PropagationTheorems

/-- Pointwise propagation of minima for viscosity supersolutions of `I^-_k u ≤ 0`: at any
`x₀ ∈ Ω` with `u x₀ = 0`, there exists an orthonormal `k`-frame along whose lines `u` vanishes
everywhere. -/
theorem exists_orthonormal_notMem_positivitySet_at {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsTruncLaplViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω) (hx₀ : u x₀ = 0) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
      Orthonormal ℝ ξ ∧ ∀ i : Fin k, ∀ τ : ℝ, x₀ + τ • ξ i ∉ {x | 0 < u x} := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hstep : ∀ n : ℕ, ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
      Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) (testSplice u 0 x₀ (δ n)) x₀ < δ n := by
    intro n
    have hle : fracTruncLaplacian s k (testSplice u 0 x₀ (δ n)) x₀ ≤ 0 :=
      (isTruncLaplViscositySupersol_iff _ _ _ _).mp hu_sub
        x₀ hx₀Ω (δ n) (hδ_pos n) 0 contDiffOn_const hx₀.symm (fun x _ ↦ hu_nn x)
    obtain ⟨M, _, _, hM⟩ := testSplice_zero_integrable_and_bound hs hu_lsc hu_bdd (hδ_pos n)
    exact exists_orthonormal_sum_dirFracOp_lt hk (fun ξ hξ ↦ hM ξ hξ.le) hle (hδ_pos n)
  choose ξ hξ_orth hξ_sum using hstep
  obtain ⟨ξLim, hξLim_orth, φ, hφ_mono, hξ_lim⟩ :=
    (isCompact_orthonormal k).tendsto_subseq hξ_orth
  have hδ_lim : Tendsto (δ ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  refine ⟨ξLim, hξLim_orth, fun i τ ↦ ?_⟩
  have hzero : u (x₀ + τ • ξLim i) = 0 := by
    refine forall_eq_zero_add_smul_of_tendsto_dirFracOp hs hu_lsc hu_bdd hu_nn hx₀
      ((tendsto_pi_nhds.mp hξ_lim) i) (fun m ↦ (hξ_orth (φ m)).norm_eq_one i)
      (fun m ↦ hδ_pos (φ m)) hδ_lim hδ_lim (fun m ↦ ?_) τ
    have hle_sum : dirFracOp s (ξ (φ m) i) (testSplice u 0 x₀ (δ (φ m))) x₀ ≤
        ∑ j : Fin k, dirFracOp s (ξ (φ m) j) (testSplice u 0 x₀ (δ (φ m))) x₀ :=
      Finset.single_le_sum (fun j _ ↦ dirFracOp_testSplice_zero_nonneg hs hu_nn (hδ_pos _) _)
        (Finset.mem_univ i)
    exact (hle_sum.trans_lt (hξ_sum (φ m))).le
  simp [hzero]

/-- Characterization of the positivity set for viscosity supersolutions of `I^-_k u = 0` in `Ω`:
any bounded nonnegative lower semicontinuous viscosity supersolution attaining its minimum `0` on
`Ω` has positivity set `{x | 0 < u x}` satisfying `G_{Ω, U, k}`. -/
theorem geomTrunc_positivitySet_of_supersol {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsTruncLaplViscositySupersol s k Ω u) (hmin : IsLeast (u '' Ω) 0) :
    SatisfiesGeomTrunc k Ω {x | 0 < u x} := by
  rw [satisfiesGeomTrunc_iff]
  obtain ⟨x₀, hx₀Ω, hx₀⟩ := hmin.1
  refine ⟨⟨x₀, hx₀Ω, by simp [hx₀]⟩, fun x hx ↦ ?_⟩
  have hx_eq : u x = 0 := le_antisymm (not_lt.mp hx.2) (hu_nn x)
  exact exists_orthonormal_notMem_positivitySet_at hs hk hu_lsc hu_bdd hu_nn hu_sub hx.1 hx_eq

/-- Pointwise propagation of minima for viscosity supersolutions of `I_k u ≤ 0`: at any `x₀ ∈ Ω`
with `u x₀ = 0`, there exists a `k`-dimensional subspace `V` along which `u` vanishes
everywhere. -/
theorem exists_submodule_notMem_positivitySet_at {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsFracEigenViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω) (hx₀ : u x₀ = 0) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ V = k ∧ ∀ v ∈ V, x₀ + v ∉ {x | 0 < u x} := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hV_step : ∀ n : ℕ, ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ V = k ∧
        ∀ ξ ∈ V, ‖ξ‖ = 1 → dirFracOp s ξ (testSplice u 0 x₀ (δ n)) x₀ < δ n := by
    intro n
    have hle : fracEigenOp s k (testSplice u 0 x₀ (δ n)) x₀ ≤ 0 :=
      (isFracEigenViscositySupersol_iff _ _ _ _).mp hu_sub
        x₀ hx₀Ω (δ n) (hδ_pos n) 0 contDiffOn_const hx₀.symm (fun x _ ↦ hu_nn x)
    obtain ⟨M, _, _, hM⟩ := testSplice_zero_integrable_and_bound hs hu_lsc hu_bdd (hδ_pos n)
    exact exists_submodule_forall_unit_dirFracOp_lt hk1 hkN (fun ξ hξ ↦ hM ξ hξ.le) hle (hδ_pos n)
  choose V hV_dim hV_lt using hV_step
  have he_step : ∀ n : ℕ,
      ∃ e : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ e ∧ ∀ i : Fin k, e i ∈ V n :=
    fun n ↦ exists_orthonormal_mem_of_finrank_eq (hV_dim n)
  choose e he_orth he_mem using he_step
  obtain ⟨eLim, heLim_orth, φ, hφ_mono, he_lim⟩ :=
    (isCompact_orthonormal k).tendsto_subseq he_orth
  have hδ_lim : Tendsto (δ ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  let VLim : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range eLim)
  have hVLim_dim : Module.finrank ℝ VLim = k := by
    rw [finrank_span_eq_card heLim_orth.linearIndependent, Fintype.card_fin]
  refine ⟨VLim, hVLim_dim, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    simp [hx₀]
  · let η : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
    have hη_mem : η ∈ VLim := VLim.smul_mem _ hv
    have hη_norm : ‖η‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hη_mem
    let w : ℕ → EuclideanSpace ℝ (Fin N) := fun m ↦ ∑ i : Fin k, c i • e (φ m) i
    have hw_mem : ∀ m, w m ∈ V (φ m) := fun m ↦
      Submodule.sum_mem _ fun i _ ↦ (V (φ m)).smul_mem _ (he_mem (φ m) i)
    have hw_lim : Tendsto w atTop (𝓝 η) := by
      rw [← hc]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.smul ((tendsto_pi_nhds.mp he_lim) i)
    have hnorm_sum : ∀ {f : Fin k → EuclideanSpace ℝ (Fin N)}, Orthonormal ℝ f →
        ‖∑ i : Fin k, c i • f i‖ ^ 2 = ∑ i : Fin k, c i * c i := fun {f} hf ↦ by
      rw [← real_inner_self_eq_norm_sq, hf.inner_sum]
      simp
    have hw_norm : ∀ m, ‖w m‖ = 1 := fun m ↦ by
      have hsq : ‖w m‖ ^ 2 = 1 ^ 2 := by
        rw [hnorm_sum (he_orth (φ m)), ← hnorm_sum heLim_orth, hc, hη_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hzero : u (x₀ + ‖v‖ • η) = 0 :=
      forall_eq_zero_add_smul_of_tendsto_dirFracOp hs hu_lsc hu_bdd hu_nn hx₀
        hw_lim hw_norm (fun m ↦ hδ_pos (φ m)) hδ_lim hδ_lim
        (fun m ↦ (hV_lt (φ m) (w m) (hw_mem m) (hw_norm m)).le) ‖v‖
    have hv_eq : v = ‖v‖ • η := by
      dsimp [η]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
    rw [← hv_eq] at hzero
    simp [hzero]

/-- Characterization of the positivity set for viscosity supersolutions of `I_k u = 0` in `Ω`:
any bounded nonnegative lower semicontinuous viscosity supersolution attaining its minimum `0` on
`Ω` has positivity set `{x | 0 < u x}` satisfying `\mathcal{G}_{Ω, U, k}`. -/
theorem geomEigen_positivitySet_of_supersol {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsFracEigenViscositySupersol s k Ω u) (hmin : IsLeast (u '' Ω) 0) :
    SatisfiesGeomEigen k Ω {x | 0 < u x} := by
  rw [satisfiesGeomEigen_iff]
  obtain ⟨x₀, hx₀Ω, hx₀⟩ := hmin.1
  refine ⟨⟨x₀, hx₀Ω, by simp [hx₀]⟩, fun x hx ↦ ?_⟩
  have hx_eq : u x = 0 := le_antisymm (not_lt.mp hx.2) (hu_nn x)
  exact exists_submodule_notMem_positivitySet_at hs hk1 hkN hu_lsc hu_bdd hu_nn hu_sub hx.1 hx_eq

end PropagationTheorems

end Papers.arxiv_2208_08164
