module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.PrivacySynthesis

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Gaussian Product Randomness and Five-Cycle Witness for PPAC

This module constructs the canonical product-Gaussian randomness model for the Provably Private
Averaging Consensus (PPAC) protocol and establishes an explicit intended-domain joint non-vacuity
witness on the five-vertex cycle network `SimpleGraph.cycleGraph 5` under standard Lean axioms:

1. **Canonical Gaussian product randomness constructor**: for any finite simple graph `G`, map
   `m : V → V`, mean vector `μ`, and strictly positive variance vector `v`, the product measure
   `Measure.pi fun s ↦ ProbabilityTheory.gaussianReal (μ s) (v s)` simultaneously satisfies
   `IsPPACRandomness`, `IsPPACGaussian`, and `HasPPACFiniteSecondMoments` with exact source means
   and variances.
2. **Metric, neighbor-choice, and lazy consensus properties of $C_5$**: every vertex of
   `SimpleGraph.cycleGraph 5` has eccentricity `2`, its graph radius equals `2`, the clockwise
   shift `v ↦ v + 1` is a neighbor choice, and the lazy symmetric averaging matrix
   `(1 / 3) • (1 + G.adjMatrix ℝ)` satisfies `Matrix.IsConsensusMatrix` with deflated spectral
   radius `(W - Matrix.completeConsensus (Fin 5)).realSpectralRadius ≤ 4 / 5`.
3. **Pure-noise variance monotonicity and joint non-vacuity witness on $C_5$**: increasing the
   pure-noise variance monotonically decreases `ppacPrivacyLeakageInf` on `SimpleGraph.cycleGraph 5`
   for every distinct pair `i ≠ j`, and the explicit $C_5$ configuration simultaneously satisfies
   all hypotheses and conclusions of the privacy and convergence theorems.

## Main declarations

* `isPPACRandomness_pi_gaussianReal`: canonical product-Gaussian constructor for PPAC randomness.
* `eccent_cycleGraph_five`, `radius_cycleGraph_five`, `isNeighborChoice_cycleGraph_five_succ`,
  `isConsensusMatrix_cycleGraph_five_lazy`: metric, neighbor-choice, and consensus-matrix
  properties on `SimpleGraph.cycleGraph 5`.
* `ppacPrivacyLeakageInf_cycleGraph_five_le_of_le`, `exists_cycleGraph_five_ppac_witness`:
  pure-noise variance monotonicity and joint non-vacuity witness on `SimpleGraph.cycleGraph 5`.

## Source correspondence

*  in `appendix.tex` (lines 5, 58–65):
  `isPPACRandomness_pi_gaussianReal`, `eccent_cycleGraph_five`, `radius_cycleGraph_five`,
  `isNeighborChoice_cycleGraph_five_succ`, `isConsensusMatrix_cycleGraph_five_lazy`,
  `ppacPrivacyLeakageInf_cycleGraph_five_le_of_le`, `exists_cycleGraph_five_ppac_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open Filter MeasureTheory ProbabilityTheory InformationTheory Asymptotics
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Operator

section CycleGraphFiveWitness

/-- Canonical Gaussian product randomness constructor: for any finite graph `G`, map `m : V → V`,
mean vector `μ : PPACSourceIdx G m → ℝ`, and strictly positive variance parameters
`v : PPACSourceIdx G m → ℝ≥0` (`∀ s, v s ≠ 0`), the product Gaussian measure
`P = Measure.pi fun s ↦ gaussianReal (μ s) (v s)` on `Ω = PPACSourceIdx G m → ℝ` with coordinate
projections `u ω i = ω (Sum.inl i)` and `η ω p = ω (Sum.inr p)` simultaneously satisfies
`IsPPACRandomness`, `IsPPACGaussian`, and `HasPPACFiniteSecondMoments`, with exact source means
`μ` and source variances `s ↦ (v s : ℝ)`. -/
theorem isPPACRandomness_pi_gaussianReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (μ : PPACSourceIdx G m → ℝ) {v : PPACSourceIdx G m → ℝ≥0} (hv : ∀ s, v s ≠ 0) :
    let P : Measure (PPACSourceIdx G m → ℝ) :=
      Measure.pi fun s ↦ ProbabilityTheory.gaussianReal (μ s) (v s)
    let u : (PPACSourceIdx G m → ℝ) → V → ℝ := fun ω i ↦ ω (Sum.inl i)
    let η : (PPACSourceIdx G m → ℝ) → PPACNoiseIdx G m → ℝ := fun ω p ↦ ω (Sum.inr p)
    IsPPACRandomness G m u η P ∧
      IsPPACGaussian G m u η P ∧
      HasPPACFiniteSecondMoments G m u η P ∧
      (∀ s : PPACSourceIdx G m, ppacSourceMean G m u η P s = μ s) ∧
      (∀ s : PPACSourceIdx G m, ppacSourceVar G m u η P s = (v s : ℝ)) := by
  dsimp only
  let ν : PPACSourceIdx G m → Measure ℝ := fun s ↦ ProbabilityTheory.gaussianReal (μ s) (v s)
  let P : Measure (PPACSourceIdx G m → ℝ) := Measure.pi ν
  let u : (PPACSourceIdx G m → ℝ) → V → ℝ := fun ω i ↦ ω (Sum.inl i)
  let η : (PPACSourceIdx G m → ℝ) → PPACNoiseIdx G m → ℝ := fun ω p ↦ ω (Sum.inr p)
  have hsrc : ∀ (s : PPACSourceIdx G m) (ω : PPACSourceIdx G m → ℝ),
      ppacSourceRV G m u η ω s = ω s := fun s ω ↦ by
    rcases s with i | p <;>
      simp only [ppacSourceRV_apply, ppacSourceVec_inl, ppacSourceVec_inr, u, η]
  have hlaw : ∀ s : PPACSourceIdx G m,
      HasLaw (fun ω : PPACSourceIdx G m → ℝ ↦ ppacSourceRV G m u η ω s) (ν s) P := fun s ↦ by
    rw [funext (hsrc s)]
    exact (measurePreserving_eval ν s).hasLaw
  have hGauss : IsPPACGaussian G m u η P :=
    (isPPACGaussian_iff G m u η P).mpr fun s ↦ ⟨μ s, v s, hlaw s⟩
  have hRand : IsPPACRandomness G m u η P := by
    rw [isPPACRandomness_iff]
    refine ⟨?_, fun s ↦ TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal (hv s) (hlaw s)⟩
    rw [funext fun s ↦ funext (hsrc s)]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmean : ∀ s : PPACSourceIdx G m, ppacSourceMean G m u η P s = μ s := fun s ↦ by
    rw [ppacSourceMean_def]
    exact (integral_map (hlaw s).aemeasurable aestronglyMeasurable_id).symm.trans
      (by rw [(hlaw s).map_eq]; exact integral_id_gaussianReal)
  have hvar : ∀ s : PPACSourceIdx G m, ppacSourceVar G m u η P s = (v s : ℝ) := fun s ↦ by
    rw [ppacSourceVar_def]
    exact (variance_id_map (hlaw s).aemeasurable).symm.trans
      (by rw [(hlaw s).map_eq, variance_id_gaussianReal])
  exact ⟨hRand, hGauss, hGauss.hasPPACFiniteSecondMoments, hmean, hvar⟩

/-- Every vertex of the 5-cycle `SimpleGraph.cycleGraph 5` has eccentricity `2`. -/
theorem eccent_cycleGraph_five (u : Fin 5) : (SimpleGraph.cycleGraph 5).eccent u = 2 := by
  let G := SimpleGraph.cycleGraph 5
  have hadj_succ : ∀ x : Fin 5, G.Adj x (x + 1) :=
    fun x ↦ TauCeti.cycleGraph_adj_add_one (by omega) x
  have hadj_pred : ∀ x : Fin 5, G.Adj x (x - 1) := fun x ↦ by
    have h := (hadj_succ (x - 1)).symm
    rwa [sub_add_cancel] at h
  have hle2 : G.eccent u ≤ ((2 : ℕ) : ℕ∞) := by
    rw [G.eccent_le_iff]
    intro v
    rw [(add_sub_cancel u v).symm]
    rcases (by decide : ∀ d : Fin 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) (v - u) with
      h0 | h1 | h2 | h3 | h4
    · rw [h0, add_zero, G.edist_self]
      exact zero_le
    · rw [h1, G.edist_eq_one_iff_adj.mpr (hadj_succ u)]
      norm_num
    · rw [h2]
      have h12 : u + (1 : Fin 5) + 1 = u + 2 := add_assoc u 1 1
      calc G.edist u (u + 2) ≤ G.edist u (u + 1) + G.edist (u + 1) (u + 2) := G.edist_triangle
        _ = ((2 : ℕ) : ℕ∞) := by
            rw [G.edist_eq_one_iff_adj.mpr (hadj_succ u), ← h12,
              G.edist_eq_one_iff_adj.mpr (hadj_succ (u + 1))]
            rfl
    · rw [h3, show u + (3 : Fin 5) = u - 1 - 1 by fin_cases u <;> decide]
      calc G.edist u (u - 1 - 1)
          ≤ G.edist u (u - 1) + G.edist (u - 1) (u - 1 - 1) := G.edist_triangle
        _ = ((2 : ℕ) : ℕ∞) := by
            rw [G.edist_eq_one_iff_adj.mpr (hadj_pred u),
              G.edist_eq_one_iff_adj.mpr (hadj_pred (u - 1))]
            rfl
    · rw [h4, show u + (4 : Fin 5) = u - 1 by fin_cases u <;> decide,
        G.edist_eq_one_iff_adj.mpr (hadj_pred u)]
      norm_num
  have hnot_le1 : ¬ G.eccent u ≤ 1 := by
    rw [G.eccent_le_one_iff]
    intro hall
    exact (by fin_cases u <;> decide : ¬ G.Adj u (u + 2))
      (hall (u + 2) (by fin_cases u <;> decide))
  rcases ENat.le_natCast_iff.mp hle2 with ⟨k, hk_eq, hk_le⟩
  rw [hk_eq] at hnot_le1 ⊢
  have hk_gt1 : ¬ k ≤ 1 := fun h ↦ hnot_le1 (by exact_mod_cast h)
  obtain rfl : k = 2 := by omega
  rfl

/-- The radius of `SimpleGraph.cycleGraph 5` equals `2`. -/
theorem radius_cycleGraph_five : (SimpleGraph.cycleGraph 5).radius = 2 := by
  obtain ⟨u, hu⟩ := (SimpleGraph.cycleGraph 5).exists_eccent_eq_radius
  rw [← hu, eccent_cycleGraph_five u]

/-- The clockwise shift `v ↦ v + 1` is a valid neighbor choice on `SimpleGraph.cycleGraph 5`. -/
theorem isNeighborChoice_cycleGraph_five_succ :
    IsNeighborChoice (SimpleGraph.cycleGraph 5) (fun v ↦ v + 1) :=
  (isNeighborChoice_iff _ _).mpr fun v ↦ TauCeti.cycleGraph_adj_add_one (by omega) v

/-- The lazy symmetric consensus matrix `(1 / 3 : ℝ) • (1 + (SimpleGraph.cycleGraph 5).adjMatrix ℝ)`
on `Fin 5` is symmetric, entrywise nonnegative, shares off-diagonal support with `adjMatrix ℝ`, and
satisfies `Matrix.IsConsensusMatrix` with deflated spectral radius
`(W - Matrix.completeConsensus (Fin 5)).realSpectralRadius ≤ 4 / 5`. -/
theorem isConsensusMatrix_cycleGraph_five_lazy :
    let G := SimpleGraph.cycleGraph 5
    let W : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • (1 + G.adjMatrix ℝ)
    (∀ a b : Fin 5, 0 ≤ W a b) ∧
      SameOffDiagSupport W (G.adjMatrix ℝ) ∧
      W.IsSymm ∧
      (W - Matrix.completeConsensus (Fin 5)).realSpectralRadius ≤ 4 / 5 ∧
      W.IsConsensusMatrix := by
  dsimp only
  let G := SimpleGraph.cycleGraph 5
  let W : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • (1 + G.adjMatrix ℝ)
  have hnonneg : ∀ a b : Fin 5, 0 ≤ W a b := fun a b ↦ by
    by_cases hab : a = b <;> by_cases hadj : G.Adj a b <;>
      simp only [W, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, hab, hadj, ↓reduceIte, smul_eq_mul] <;> norm_num
  have hsupp : SameOffDiagSupport W (G.adjMatrix ℝ) := by
    rw [sameOffDiagSupport_adjMatrix_iff]
    intro a b hab
    simp only [W, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add,
      SimpleGraph.adjMatrix_apply, smul_eq_mul, mul_eq_zero]
    refine ⟨fun h ↦ ?_, fun hnadj ↦ Or.inr (by simp only [hnadj, ↓reduceIte])⟩
    rcases h with h3 | hadj <;> [norm_num at h3; (intro ha; simp [ha] at hadj)]
  have hsymm : W.IsSymm := (Matrix.isSymm_one.add G.isSymm_adjMatrix).smul (1 / 3 : ℝ)
  have hsum_adj : ∀ i : Fin 5, ∑ j : Fin 5, G.adjMatrix ℝ i j = 2 := fun i ↦ by
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin 5 ↦ G.Adj i j) = G.neighborFinset i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
    rw [hcard, G.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hsum_one : ∀ i : Fin 5, ∑ j : Fin 5, (if i = j then (1 : ℝ) else 0) = 1 := fun i ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hW1 : (W *ᵥ fun _ : Fin 5 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext i
    simp only [W, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_one i, hsum_adj i]
    norm_num
  have hWt1 : (Wᵀ *ᵥ fun _ : Fin 5 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by rwa [hsymm.eq]
  let E : Matrix (Fin 5) (Fin 5) ℝ := W - Matrix.completeConsensus (Fin 5)
  have hE_abs : ∀ i j : Fin 5,
      |E i j| =
        (1 / 5 : ℝ) - (1 / 15 : ℝ) * ((if i = j then (1 : ℝ) else 0) + G.adjMatrix ℝ i j) :=
    fun i j ↦ by
      simp only [E, W, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, Matrix.completeConsensus_apply, Fintype.card_fin, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, G.loopless.irrefl]
        norm_num
      · by_cases hadj : G.Adj i j <;> simp only [hij, hadj, ↓reduceIte] <;> norm_num
  let Eℂ : Matrix (Fin 5) (Fin 5) ℂ := E.map Complex.ofRealHom
  have hEℂ_norm : ‖Eℂ‖₊ ≤ (4 / 5 : ℝ≥0) := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    push_cast
    have hpt : ∀ j : Fin 5, ‖Eℂ i j‖ = |E i j| := fun j ↦ by
      simp only [Eℂ, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
        Real.norm_eq_abs]
    simp_rw [hpt, hE_abs i]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_one i, hsum_adj i]
    norm_num
  have hspec : E.realSpectralRadius ≤ 4 / 5 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4 / 5),
      Matrix.ofReal_realSpectralRadius_eq]
    have hsr : spectralRadius ℂ Eℂ ≤ (‖Eℂ‖₊ : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]
      exact iSup₂_le fun μ hμ ↦ by
        have hnorm := spectrum.norm_le_norm_mul_of_mem hμ
        have h1 : (‖(1 : Matrix (Fin 5) (Fin 5) ℂ)‖ : ℝ) = 1 := by simp
        have hle_real : ‖μ‖ ≤ (‖Eℂ‖₊ : ℝ) := by
          rw [coe_nnNorm]
          simpa only [h1, mul_one] using hnorm
        exact_mod_cast hle_real
    have h45 : (‖Eℂ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 5 : ℝ) := by
      rw [show (4 / 5 : ℝ) = ((4 / 5 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      exact ENNReal.coe_le_coe.mpr hEℂ_norm
    exact hsr.trans h45
  exact ⟨hnonneg, hsupp, hsymm, hspec,
    Matrix.isConsensusMatrix_iff.mpr ⟨hW1, hWt1, by linarith⟩⟩

/-- Pure-noise variance monotonicity on $G = C_5$: on `SimpleGraph.cycleGraph 5` with clockwise
neighbor choice `v ↦ v + 1`, any consensus matrix `W`, unit-variance Gaussian private values, and
independent identically distributed centered Gaussian pure noises of variance `v₁ ≤ v₂` (`v₁ ≠ 0`),
increasing the pure-noise variance from `v₁` to `v₂` monotonically decreases
`ppacPrivacyLeakageInf` for every `i ≠ j`. -/
theorem ppacPrivacyLeakageInf_cycleGraph_five_le_of_le (W : Matrix (Fin 5) (Fin 5) ℝ)
    {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hle : v₁ ≤ v₂) {i j : Fin 5} (hij : i ≠ j) :
    let G := SimpleGraph.cycleGraph 5
    let m : Fin 5 → Fin 5 := fun v ↦ v + 1
    let u : (PPACSourceIdx G m → ℝ) → Fin 5 → ℝ := fun ω k ↦ ω (Sum.inl k)
    let η : (PPACSourceIdx G m → ℝ) → PPACNoiseIdx G m → ℝ := fun ω p ↦ ω (Sum.inr p)
    let P₁ : Measure (PPACSourceIdx G m → ℝ) := Measure.pi
      (Sum.elim (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
        (fun _ ↦ ProbabilityTheory.gaussianReal 0 v₁))
    let P₂ : Measure (PPACSourceIdx G m → ℝ) := Measure.pi
      (Sum.elim (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
        (fun _ ↦ ProbabilityTheory.gaussianReal 0 v₂))
    ppacPrivacyLeakageInf G m W u η P₂ i j ≤ ppacPrivacyLeakageInf G m W u η P₁ i j := by
  dsimp only
  let G := SimpleGraph.cycleGraph 5
  let m : Fin 5 → Fin 5 := fun v ↦ v + 1
  have hm : IsNeighborChoice G m := isNeighborChoice_cycleGraph_five_succ
  have hno : ¬ HasGeneralizedLeaf G := not_hasGeneralizedLeaf_cycleGraph (by omega)
  have hv₂ : v₂ ≠ 0 := pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr hv₁).trans_le hle)
  let vf₁ : PPACSourceIdx G m → ℝ≥0 := Sum.elim (fun _ ↦ 1) (fun _ ↦ v₁)
  let vf₂ : PPACSourceIdx G m → ℝ≥0 := Sum.elim (fun _ ↦ 1) (fun _ ↦ v₂)
  obtain ⟨hRand₁, hGauss₁, _, _, hvar₁⟩ :=
    isPPACRandomness_pi_gaussianReal G m (fun _ ↦ 0) (v := vf₁)
      (fun | Sum.inl _ => one_ne_zero | Sum.inr _ => hv₁)
  obtain ⟨hRand₂, hGauss₂, _, _, hvar₂⟩ :=
    isPPACRandomness_pi_gaussianReal G m (fun _ ↦ 0) (v := vf₂)
      (fun | Sum.inl _ => one_ne_zero | Sum.inr _ => hv₂)
  have hP₁ : (Measure.pi fun s ↦ ProbabilityTheory.gaussianReal 0 (vf₁ s)) =
      Measure.pi (Sum.elim (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
        (fun _ ↦ ProbabilityTheory.gaussianReal 0 v₁)) := by
    congr 1
    ext (k | p) <;> rfl
  have hP₂ : (Measure.pi fun s ↦ ProbabilityTheory.gaussianReal 0 (vf₂ s)) =
      Measure.pi (Sum.elim (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
        (fun _ ↦ ProbabilityTheory.gaussianReal 0 v₂)) := by
    congr 1
    ext (k | p) <;> rfl
  rw [← hP₁, ← hP₂]
  refine ppacPrivacyLeakageInf_le_of_ppacSourceVar_ge hm hRand₁ hGauss₁ hRand₂ hGauss₂
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) ?_ ?_
  · rw [← ppacSourceVar_inl G m _ _ _ j, ← ppacSourceVar_inl G m _ _ _ j,
      hvar₂ (Sum.inl j), hvar₁ (Sum.inl j)]
    exact le_rfl
  · intro s
    rw [hvar₁ s.1, hvar₂ s.1]
    rcases s with ⟨k | p, _⟩
    · exact le_rfl
    · exact NNReal.coe_le_coe.mpr hle

/-- Intended-domain joint non-vacuity witness on $G = C_5$ (`SimpleGraph.cycleGraph 5`): the
five-node cycle network with clockwise neighbor choice `m v = v + 1`, lazy symmetric consensus
matrix `W = (1 / 3) • (1 + G.adjMatrix ℝ)`, and canonical independent standard normal sources
simultaneously satisfies all hypotheses of `ppac_main_theorem`, with `5` pure-noise fragments,
`10` total randomness sources, nontrivial radius and eccentricity equal to `2`, first-heard time
$\tau_1^{(0)} = 2$, last informative time $t_k \le 4$, rank preservation and deterministic
non-recoverability for all distinct node pairs, strictly positive and strictly finite asymptotic
privacy leakage $0 < (\pi_0^{(1)}(\infty)).\mathrm{toReal}$ and $\pi_0^{(1)}(\infty) < \top$,
exact consensus limit, deflated spectral-radius convergence rate
`(W - Matrix.completeConsensus (Fin 5)).realSpectralRadius`, and
$\mathcal{O}(\log((1 + \mu_{\max}^2 + \sigma_{\max}^2) / \varepsilon))$ expected convergence
time. -/
theorem exists_cycleGraph_five_ppac_witness :
    let G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
    ∃ (m : Fin 5 → Fin 5) (W : Matrix (Fin 5) (Fin 5) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (u : Ω → Fin 5 → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ),
      Fintype.card (Fin 5) = 5 ∧ G.Connected ∧ G.IsHamiltonian ∧ ¬ HasGeneralizedLeaf G ∧
      (G.eccent 0).toNat = 2 ∧ G.radius.toNat = 2 ∧ IsNeighborChoice G m ∧
      Fintype.card (PPACNoiseIdx G m) = 5 ∧ Fintype.card (PPACSourceIdx G m) = 10 ∧
      (∀ a b : Fin 5, 0 ≤ W a b) ∧ SameOffDiagSupport W (G.adjMatrix ℝ) ∧
      W.IsSymm ∧ W.IsConsensusMatrix ∧
      IsPPACRandomness G m u η P ∧ IsPPACGaussian G m u η P ∧
      HasPPACFiniteSecondMoments G m u η P ∧
      ppacMeanMax G m u η P = 0 ∧ ppacVarMax G m u η P = 1 ∧
      (∀ i j : Fin 5, i ≠ j → ∀ r : ℕ,
        (ppacInformativeSubmatrix G m W i j r).rank =
          (ppacInformativeMatrix G m W i r).rank) ∧
      (∀ i j : Fin 5, i ≠ j → ∀ t : ℕ,
        ¬ CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P) ∧
      0 < (ppacPrivacyLeakageInf G m W u η P 0 1).toReal ∧
      ppacPrivacyLeakageInf G m W u η P 0 1 < ⊤ ∧
      ppacLastInformativeTime G m W 0 ≤ 4 ∧
      ppacFirstHeardTime G m W 0 1 = 2 ∧
      (∀ (u₀ : Fin 5 → ℝ) (η₀ : PPACNoiseIdx G m → ℝ),
        Tendsto (fun t : ℕ ↦ ppacState G m W u₀ η₀ t) atTop (nhds (Matrix.consensusVec u₀))) ∧
      sSup ((fun p : (Fin 5 → ℝ) × (PPACNoiseIdx G m → ℝ) ↦
          Matrix.consensusAsymptoticRate W (ppacInit G m p.1 p.2)) ''
        { p : (Fin 5 → ℝ) × (PPACNoiseIdx G m → ℝ) |
          ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1 }) =
        (W - Matrix.completeConsensus (Fin 5)).realSpectralRadius ∧
      ((fun ε : ℝ ↦ ∫ ω, (ppacConvTimeRV G m W u η ε ω : ℝ) ∂P) =O[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ Real.log ((1 + ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P) / ε)) := by
  dsimp only
  set G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
  let m : Fin 5 → Fin 5 := fun v ↦ v + 1
  set W : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • (1 + G.adjMatrix ℝ)
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have hHam : G.IsHamiltonian := SimpleGraph.isHamiltonian_cycleGraph (by omega)
  have hno : ¬ HasGeneralizedLeaf G := not_hasGeneralizedLeaf_cycleGraph (by omega)
  have hm : IsNeighborChoice G m := isNeighborChoice_cycleGraph_five_succ
  have hW_props : (∀ a b : Fin 5, 0 ≤ W a b) ∧ SameOffDiagSupport W (G.adjMatrix ℝ) ∧
      W.IsSymm ∧ (W - Matrix.completeConsensus (Fin 5)).realSpectralRadius ≤ 4 / 5 ∧
      W.IsConsensusMatrix := isConsensusMatrix_cycleGraph_five_lazy
  obtain ⟨hW_nonneg, hW_supp, hW_symm, _, hW⟩ := hW_props
  have hedge_card : G.edgeFinset.card = 5 := by
    have hdeg : ∀ v : Fin 5, G.degree v = 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hcard_src : Fintype.card (PPACSourceIdx G m) = 10 := by
    rw [card_ppacSourceIdx G hm, hedge_card]
  have hcard_noise : Fintype.card (PPACNoiseIdx G m) = 5 := by
    rw [card_ppacNoiseIdx G hm, hedge_card, Fintype.card_fin]
  let P : Measure (PPACSourceIdx G m → ℝ) :=
    Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  let u : (PPACSourceIdx G m → ℝ) → Fin 5 → ℝ := fun ω i ↦ ω (Sum.inl i)
  let η : (PPACSourceIdx G m → ℝ) → PPACNoiseIdx G m → ℝ := fun ω p ↦ ω (Sum.inr p)
  obtain ⟨hRand, hGauss, hL2, hmean_zero, hvar_one⟩ :=
    isPPACRandomness_pi_gaussianReal G m (fun _ ↦ 0) (v := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  have hmeanMax : ppacMeanMax G m u η P = 0 := by
    obtain ⟨s, hs⟩ := exists_abs_ppacSourceMean_eq_ppacMeanMax G m u η P
    rw [← hs, hmean_zero s, abs_zero]
  have hvarMax : ppacVarMax G m u η P = 1 := by
    obtain ⟨s, hs⟩ := exists_ppacSourceVar_eq_ppacVarMax G m u η P
    rw [← hs, hvar_one s, NNReal.coe_one]
  obtain ⟨hmain_flow, _, hmain_priv, hmain_conv⟩ :=
    ppac_main_theorem hconn hm hW hW_nonneg hW_supp hRand hL2
  have hlast_le4 : ppacLastInformativeTime G m W 0 ≤ 4 := by
    obtain ⟨_, hle_deg, hdeg_le⟩ := (hmain_flow 0).2.2.2.2
    have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega
  have hdist02 : G.dist 0 (m 1) = 2 := by
    rw [show m 1 = 2 by decide]
    have hed_le : G.edist 0 2 ≤ ((2 : ℕ) : ℕ∞) := by
      calc G.edist 0 2 ≤ G.edist 0 1 + G.edist 1 2 := G.edist_triangle
        _ = ((2 : ℕ) : ℕ∞) := by
            rw [G.edist_eq_one_iff_adj.mpr (by decide : G.Adj 0 1),
              G.edist_eq_one_iff_adj.mpr (by decide : G.Adj 1 2)]
            rfl
    have hed_not_le1 : ¬ G.edist 0 2 ≤ 1 := by
      rw [G.edist_le_one_iff_adj_or_eq]
      exact fun h ↦ h.elim (by decide : ¬ G.Adj 0 2) (by decide : (0 : Fin 5) ≠ 2)
    rw [← (hconn 0 2).coe_dist_eq_edist] at hed_le hed_not_le1
    have hle2 : G.dist 0 2 ≤ 2 := by exact_mod_cast hed_le
    have hgt1 : ¬ G.dist 0 2 ≤ 1 := fun h ↦ hed_not_le1 (by exact_mod_cast h)
    omega
  have hfirst01 : ppacFirstHeardTime G m W 0 1 = 2 := by
    rw [ppacFirstHeardTime_eq_dist hconn hW_nonneg hW_supp 0 1, hdist02]
  have h01_ne : (0 : Fin 5) ≠ 1 := by decide
  refine ⟨m, W, PPACSourceIdx G m → ℝ, inferInstance, P, u, η,
    Fintype.card_fin 5, hconn, hHam, hno,
    by rw [eccent_cycleGraph_five 0]; rfl,
    by rw [radius_cycleGraph_five]; rfl,
    hm, hcard_noise, hcard_src, hW_nonneg, hW_supp, hW_symm, hW,
    hRand, hGauss, hL2, hmeanMax, hvarMax,
    fun i j hij r ↦ rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W r,
    hmain_priv.1.mp hno,
    (hmain_priv.2 hGauss hno 0 1 h01_ne).2.2.2,
    lt_top_iff_ne_top.mpr
      (ppacPrivacyLeakageInf_ne_top_of_not_hasGeneralizedLeaf_of_isPPACGaussian hno hm hRand
        hGauss h01_ne),
    hlast_le4, hfirst01, hmain_conv.1, hmain_conv.2.1, hmain_conv.2.2.2⟩

end CycleGraphFiveWitness

end Papers.arxiv_2202_09398
