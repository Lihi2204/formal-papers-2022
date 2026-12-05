module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10591.SpectralAnalysis

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Almost-Sure Pilot Subspace Observability for Isotropic and Multi-Subcarrier OFDM Pilots

This module formalizes almost-sure full row rank (`PosDef` of `(Uhᴴ * Xtr) * (Uhᴴ * Xtr)ᴴ`) for
both wideband isotropic complex Gaussian pilot ensembles (`β_tr ≥ r`) and frequency-selective
block-diagonal OFDM pilot ensembles across `N_p = |NpSet|` pilot subcarriers and `T_p` training
OFDM symbols (`β_tr = N_p * T_p ≥ r`, without restricting to `r ≤ T_p` per single subcarrier)
under standard Lean axioms.

## Main declarations

* **Wideband isotropic pilots**: `ae_posDef_mul_conjTranspose_complexMatrixGaussian` and
  `ae_posDef_isotropicPilotMeasure`.
* **Frequency-selective multi-subcarrier OFDM pilots**: `subcarrierSlice`,
  `mul_conjTranspose_ofdmTrainingMatrix`, `HasOFDMPilotObservability`, `ae_posDef_ofdmPilotMeasure`,
  `hasOFDMPilotObservability_of_posDef_le`, `hasOFDMPilotObservability_of_fullSubcarrierSlices`,
  and `ae_posDef_narrowbandPilotMeasure`.

## Source correspondence

Formalizes the probability-one full-rank pilot subspace observability step in Section
`\label{sec:ch_training}` (`\label{eq:subcar_measurements}`–`\label{eq:isotropic_pilots}`),
Appendix `\label{app:rate_asymp_thm_proof}` (line 865), and Appendix
`\label{app:af_thm_proof_modified}` in `main-one-col.tex`
(`arXiv:2207.10591v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Measurability and null-subspace lemmas for proper complex Gaussian vectors -/

private lemma mulVec_eq_sum_col {r : ℕ} {κ : Type*} [Fintype κ]
    (B : Matrix (Fin r) κ ℂ) (y : κ → ℂ) :
    B *ᵥ y = ∑ j : κ, y j • B.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma range_mulVecLin_eq_span_col {r : ℕ} {κ : Type*} [Fintype κ]
    (B : Matrix (Fin r) κ ℂ) :
    LinearMap.range B.mulVecLin = Submodule.span ℂ (Set.range B.col) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]

private lemma star_dotProduct_self_re {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : κ, Complex.normSq (x i) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma posDef_mul_conjTranspose_iff_span_eq_top {r : ℕ} {κ : Type*} [Fintype κ]
    (B : Matrix (Fin r) κ ℂ) :
    (B * Bᴴ).PosDef ↔ Submodule.span ℂ (Set.range B.col) = ⊤ := by
  rw [← range_mulVecLin_eq_span_col]
  refine ⟨fun hPos ↦ LinearMap.range_eq_top.mpr fun x ↦ ?_, fun htop ↦ ?_⟩
  · classical
    have hdet : IsUnit (B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
    refine ⟨Bᴴ *ᵥ ((B * Bᴴ)⁻¹ *ᵥ x), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self B, fun x hx ↦ ?_⟩
    have hBx : Bᴴ *ᵥ x ≠ 0 := by
      intro hzero
      obtain ⟨y, hy⟩ := (htop ▸ Submodule.mem_top : x ∈ LinearMap.range B.mulVecLin)
      have hxx : star x ⬝ᵥ x = 0 := by
        calc
          star x ⬝ᵥ x = star x ⬝ᵥ (B *ᵥ y) := by rw [← hy, Matrix.mulVecLin_apply]
          _ = star (Bᴴ *ᵥ x) ⬝ᵥ y := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                  Matrix.dotProduct_mulVec]
          _ = 0 := by rw [hzero, star_zero, zero_dotProduct]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hre : 0 < (star x ⬝ᵥ x).re := by
        rw [star_dotProduct_self_re]
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
          (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (x i)) (Finset.mem_univ i₀))
      rw [hxx, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hdot_re :
        (star x ⬝ᵥ (B * Bᴴ) *ᵥ x).re = ∑ j : κ, Complex.normSq ((Bᴴ *ᵥ x) j) := by
      have h1 : star x ⬝ᵥ (B * Bᴴ) *ᵥ x = star (Bᴴ *ᵥ x) ⬝ᵥ (Bᴴ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [h1, star_dotProduct_self_re]
    have hdot_im : (star x ⬝ᵥ (B * Bᴴ) *ᵥ x).im = 0 :=
      (Matrix.isHermitian_mul_conjTranspose_self B).im_star_dotProduct_mulVec_self x
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hBx
    refine Complex.pos_iff.mpr ⟨?_, hdot_im.symm⟩
    rw [hdot_re]
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg ((Bᴴ *ᵥ x) j))
        (Finset.mem_univ j₀))

private lemma measurableSet_matrix_rank_le {r : ℕ} {α κ : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Fintype κ]
    (M : α → Matrix (Fin r) κ ℂ) (hM : Continuous M) (k : ℕ) :
    MeasurableSet {w : α | (M w).rank ≤ k} := by
  have hset :
      {w : α | (M w).rank ≤ k} =
        ⋂ (f : Fin (k + 1) ↪ Fin r) (g : Fin (k + 1) ↪ κ),
          {w : α | ((M w).submatrix f g).det = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero
  rw [hset]
  have hcf : Countable (Fin (k + 1) ↪ Fin r) := Finite.to_countable
  have hcg : Countable (Fin (k + 1) ↪ κ) := Finite.to_countable
  refine MeasurableSet.iInter fun f ↦ MeasurableSet.iInter fun g ↦ ?_
  have hcont : Continuous fun w : α ↦ ((M w).submatrix f g).det :=
    Continuous.matrix_det <| continuous_matrix fun i j ↦
      (continuous_apply (g j)).comp ((continuous_apply (f i)).comp hM)
  exact (isClosed_eq hcont continuous_const).measurableSet

private lemma range_augmentCols_eq {r : ℕ} {α : Type*} [Fintype α]
    (S₀ : Submodule ℂ (Fin r → ℂ)) {dS : ℕ} (bS : Module.Basis (Fin dS) ℂ S₀)
    (v : α → (Fin r → ℂ)) :
    LinearMap.range
        (Matrix.of fun i (j : Fin dS ⊕ α) ↦
          match j with | Sum.inl a => (bS a : Fin r → ℂ) i | Sum.inr b => v b i).mulVecLin =
      S₀ ⊔ Submodule.span ℂ (Set.range v) := by
  rw [range_mulVecLin_eq_span_col]
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ (Submodule.span_le.mpr ?_))
  · rintro _ ⟨j, rfl⟩
    rcases j with a | b
    · exact Submodule.mem_sup_left (bS a).2
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨b, rfl⟩)
  · intro x hx
    have hrep : x = ∑ a : Fin dS, bS.repr ⟨x, hx⟩ a • (bS a : Fin r → ℂ) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (bS.sum_repr ⟨x, hx⟩).symm
    rw [hrep]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr b, rfl⟩

private lemma measurableSet_submodule_le_sup_span {r : ℕ} {κ : Type*} [Finite κ]
    (R₀ S₀ : Submodule ℂ (Fin r → ℂ)) :
    MeasurableSet {w : κ → (Fin r → ℂ) | R₀ ≤ S₀ ⊔ Submodule.span ℂ (Set.range w)} := by
  classical
  have := Fintype.ofFinite κ
  let dR := Module.finrank ℂ R₀
  let bR : Module.Basis (Fin dR) ℂ R₀ := Module.finBasis ℂ R₀
  let dS := Module.finrank ℂ S₀
  let bS : Module.Basis (Fin dS) ℂ S₀ := Module.finBasis ℂ S₀
  let M₁ : (κ → (Fin r → ℂ)) → Matrix (Fin r) (Fin dS ⊕ κ) ℂ := fun w ↦
    Matrix.of fun i j ↦ match j with
      | Sum.inl a => (bS a : Fin r → ℂ) i
      | Sum.inr b => w b i
  let M₂ : (κ → (Fin r → ℂ)) → Matrix (Fin r) (Fin dR ⊕ (Fin dS ⊕ κ)) ℂ := fun w ↦
    Matrix.of fun i j ↦ match j with
      | Sum.inl a => (bR a : Fin r → ℂ) i
      | Sum.inr b => M₁ w i b
  have hM₁_range : ∀ w, LinearMap.range (M₁ w).mulVecLin = S₀ ⊔ Submodule.span ℂ (Set.range w) :=
    fun w ↦ range_augmentCols_eq S₀ bS w
  have hM₂_range :
      ∀ w, LinearMap.range (M₂ w).mulVecLin = R₀ ⊔ (S₀ ⊔ Submodule.span ℂ (Set.range w)) := by
    intro w
    have haug :
        LinearMap.range (M₂ w).mulVecLin = R₀ ⊔ Submodule.span ℂ (Set.range (M₁ w).col) := by
      convert range_augmentCols_eq R₀ bR (M₁ w).col
      cases ‹Fin dR ⊕ (Fin dS ⊕ κ)› <;> rfl
    rw [haug, ← range_mulVecLin_eq_span_col, hM₁_range]
  have hset :
      {w : κ → (Fin r → ℂ) | R₀ ≤ S₀ ⊔ Submodule.span ℂ (Set.range w)} =
        ⋂ k ∈ Finset.range (r + 1),
          {w : κ → (Fin r → ℂ) | (M₁ w).rank ≤ k → (M₂ w).rank ≤ k} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    have hle_sub : LinearMap.range (M₁ w).mulVecLin ≤ LinearMap.range (M₂ w).mulVecLin := by
      rw [hM₁_range, hM₂_range]
      exact le_sup_right
    constructor
    · intro hR k _ hk1
      have heq_range : LinearMap.range (M₂ w).mulVecLin = LinearMap.range (M₁ w).mulVecLin := by
        rw [hM₁_range, hM₂_range]
        exact sup_eq_right.mpr hR
      have heq_rank : (M₂ w).rank = (M₁ w).rank := by
        rw [Matrix.rank, Matrix.rank, heq_range]
      exact heq_rank ▸ hk1
    · intro hk
      have hr1 : (M₁ w).rank < r + 1 :=
        Nat.lt_succ_of_le (by simpa [Matrix.rank, Module.finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range (M₁ w).mulVecLin))
      have hr2 : (M₂ w).rank ≤ (M₁ w).rank := hk (M₁ w).rank hr1 le_rfl
      have heq_range : LinearMap.range (M₁ w).mulVecLin = LinearMap.range (M₂ w).mulVecLin :=
        Submodule.eq_of_le_of_finrank_le hle_sub hr2
      rw [← hM₁_range w, heq_range, hM₂_range w]
      exact le_sup_left
  have hcont₁ : Continuous M₁ := continuous_matrix fun i j ↦ by
    cases j with
    | inl a => exact continuous_const
    | inr b => exact (continuous_apply i).comp (continuous_apply b)
  have hcont₂ : Continuous M₂ := continuous_matrix fun i j ↦ by
    cases j with
    | inl a => exact continuous_const
    | inr b => exact (continuous_apply b).comp ((continuous_apply i).comp hcont₁)
  rw [hset]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_matrix_rank_le M₁ hcont₁ k).imp (measurableSet_matrix_rank_le M₂ hcont₂ k)

private lemma properComplexGaussianMeasure_submodule_eq_zero {r : ℕ}
    (C : Matrix (Fin r) (Fin r) ℂ) (hC : C.PosSemidef)
    (S₀ : Submodule ℂ (Fin r → ℂ)) (hnot : ¬ LinearMap.range C.mulVecLin ≤ S₀) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) C
      (S₀ : Set (Fin r → ℂ)) = 0 := by
  classical
  let d : Fin r → ℝ := hC.isHermitian.eigenvalues
  let U : Matrix (Fin r) (Fin r) ℂ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hspec : C = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ :=
    hC.isHermitian.spectral_theorem
  let Ipos := {i : Fin r // 0 < d i}
  let Q : Matrix (Fin r) Ipos ℂ := Matrix.of fun a i ↦ U a i.1 * (Real.sqrt (d i.1) : ℂ)
  have hQQ : Q * Qᴴ = C := by
    rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hterm : ∀ i : Ipos,
        U a i.1 * (Real.sqrt (d i.1) : ℂ) * star (U b i.1 * (Real.sqrt (d i.1) : ℂ)) =
          U a i.1 * (d i.1 : ℂ) * star (U b i.1) := fun i ↦ by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (d i.1) : ℂ) * (Real.sqrt (d i.1) : ℂ) = (d i.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt i.2.le]
      calc
        U a i.1 * (Real.sqrt (d i.1) : ℂ) * ((Real.sqrt (d i.1) : ℂ) * star (U b i.1))
            = U a i.1 * ((Real.sqrt (d i.1) : ℂ) * (Real.sqrt (d i.1) : ℂ)) * star (U b i.1) := by
                ring
        _ = U a i.1 * (d i.1 : ℂ) * star (U b i.1) := by rw [hsq]
    simp_rw [hterm]
    have hsub :
        (∑ i : Ipos, U a i.1 * (d i.1 : ℂ) * star (U b i.1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < d i),
            U a i * (d i : ℂ) * star (U b i) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i : Fin r ↦ 0 < d i))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun i ↦ rfl
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with hi
    · rfl
    · have hdi : d i = 0 := le_antisymm (not_lt.mp hi) (hC.eigenvalues_nonneg i)
      simp [hdi]
  have hmap :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Ipos → ℂ) 1).map
          (fun z : Ipos → ℂ ↦ Q *ᵥ z) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) C := by
    have h := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Ipos → ℂ) (Matrix.PosDef.one (n := Ipos) (R := ℂ)).posSemidef Q 0
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one, hQQ] using h
  have hS₀_meas : MeasurableSet (S₀ : Set (Fin r → ℂ)) :=
    (Submodule.isClosed_of_finiteDimensional S₀).measurableSet
  let T : Submodule ℂ (Ipos → ℂ) := S₀.comap Q.mulVecLin
  have hT_ne_top : T ≠ ⊤ := by
    intro htop
    apply hnot
    rintro _ ⟨x, rfl⟩
    have hx : Qᴴ *ᵥ x ∈ T := htop ▸ Submodule.mem_top
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQQ] at hx
    exact hx
  let e : (Ipos → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Ipos ⊕ Ipos) :=
    TauCeti.complexToRealEuclidean Ipos
  let T_real : Submodule ℝ (EuclideanSpace ℝ (Ipos ⊕ Ipos)) :=
    (T.restrictScalars ℝ).map e.toLinearMap
  have hT_real_ne_top : T_real ≠ ⊤ := by
    intro htop
    apply hT_ne_top
    rw [Submodule.eq_top_iff']
    intro z
    have hez : e z ∈ T_real := htop ▸ Submodule.mem_top
    obtain ⟨z', hz', hzz'⟩ := Submodule.mem_map.mp hez
    exact e.injective hzz' ▸ hz'
  have hvol_T : volume (T : Set (Ipos → ℂ)) = 0 := by
    have hpre_T : e ⁻¹' (T_real : Set (EuclideanSpace ℝ (Ipos ⊕ Ipos))) = (T : Set (Ipos → ℂ)) := by
      ext z; simp [T_real, e.injective.eq_iff]
    rw [← hpre_T]
    exact (TauCeti.volume_preserving_complexToRealEuclidean.measure_preimage
      (Submodule.isClosed_of_finiteDimensional T_real).measurableSet.nullMeasurableSet).trans
      (MeasureTheory.Measure.addHaar_submodule volume T_real hT_real_ne_top)
  have hQ_cont : Continuous (fun z : Ipos → ℂ ↦ Q *ᵥ z) :=
    LinearMap.continuous_of_finiteDimensional Q.mulVecLin
  have hpre_eq : (fun z : Ipos → ℂ ↦ Q *ᵥ z) ⁻¹' (S₀ : Set (Fin r → ℂ)) =
      (T : Set (Ipos → ℂ)) := rfl
  rw [← hmap, Measure.map_apply hQ_cont.measurable hS₀_meas,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
      (0 : Ipos → ℂ) (Matrix.PosDef.one (n := Ipos) (R := ℂ)),
    hpre_eq, withDensity_apply _ (Submodule.isClosed_of_finiteDimensional T).measurableSet]
  exact setLIntegral_measure_zero (T : Set (Ipos → ℂ)) _ hvol_T

/-! ### 2. Wideband isotropic Gaussian pilot observability -/

private lemma ae_range_le_sup_span_properComplexGaussian {r : ℕ}
    (C : Matrix (Fin r) (Fin r) ℂ) (hC : C.PosSemidef) :
    ∀ (k p : ℕ), k ≤ p → ∀ (S₀ : Submodule ℂ (Fin r → ℂ)),
      r - Module.finrank ℂ S₀ ≤ k →
      ∀ᵐ w ∂(Measure.pi fun _ : Fin p ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) C),
        LinearMap.range C.mulVecLin ≤ S₀ ⊔ Submodule.span ℂ (Set.range w) := by
  intro k
  induction k with
  | zero =>
    intro p _ S₀ hdim
    have hle_r : r ≤ Module.finrank ℂ S₀ := Nat.le_of_sub_eq_zero (Nat.le_zero.mp hdim)
    have htop : S₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le S₀) (by simpa [Module.finrank_fin_fun] using hle_r))
    filter_upwards with w
    rw [htop, top_sup_eq]
    exact le_top
  | succ k ih =>
    intro p hkp S₀ hdim
    by_cases hle : LinearMap.range C.mulVecLin ≤ S₀
    · filter_upwards with w
      exact hle.trans le_sup_left
    · obtain ⟨p', rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ k) hkp))
      have hkp' : k ≤ p' := Nat.le_of_succ_le_succ hkp
      let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) C
      have hx_ae : ∀ᵐ x : Fin r → ℂ ∂μ, x ∉ S₀ :=
        compl_mem_ae_iff.mpr (properComplexGaussianMeasure_submodule_eq_zero C hC S₀ hle)
      have hprod_ae :
          ∀ᵐ q : (Fin r → ℂ) × (Fin p' → (Fin r → ℂ))
              ∂(μ.prod (Measure.pi fun j : Fin p' ↦
                (fun _ : Fin (p' + 1) ↦ μ) (Fin.succAbove 0 j))),
            LinearMap.range C.mulVecLin ≤
              S₀ ⊔ Submodule.span ℂ
                (Set.range (Fin.cons q.1 q.2 : Fin (p' + 1) → Fin r → ℂ)) := by
        have hmeas_cons :
            Measurable (fun q : (Fin r → ℂ) × (Fin p' → (Fin r → ℂ)) ↦
              (Fin.cons q.1 q.2 : Fin (p' + 1) → Fin r → ℂ)) := by
          refine measurable_pi_iff.mpr fun j ↦ Fin.cases ?_ ?_ j
          · exact measurable_fst
          · intro j'
            exact (measurable_pi_apply j').comp measurable_snd
        have hmeas_set :
            MeasurableSet
              {q : (Fin r → ℂ) × (Fin p' → (Fin r → ℂ)) |
                LinearMap.range C.mulVecLin ≤
                  S₀ ⊔ Submodule.span ℂ
                    (Set.range (Fin.cons q.1 q.2 : Fin (p' + 1) → Fin r → ℂ))} :=
          (measurableSet_submodule_le_sup_span (LinearMap.range C.mulVecLin) S₀).preimage
            hmeas_cons
        rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_set]
        filter_upwards [hx_ae] with x hx
        let S₁ : Submodule ℂ (Fin r → ℂ) := S₀ ⊔ Submodule.span ℂ {x}
        have hlt : S₀ < S₁ := lt_of_le_of_ne le_sup_left fun h ↦
          hx (h.symm ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
        have hfin_inc : Module.finrank ℂ S₀ + 1 ≤ Module.finrank ℂ S₁ :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hle_k : r - (Module.finrank ℂ S₀ + 1) ≤ k := by
          rw [Nat.sub_add_eq]
          omega
        have hdim₁ : r - Module.finrank ℂ S₁ ≤ k :=
          (Nat.sub_le_sub_left hfin_inc r).trans hle_k
        filter_upwards [ih p' hkp' S₁ hdim₁] with w' hw'
        have hspan_eq :
            S₁ ⊔ Submodule.span ℂ (Set.range w') =
              S₀ ⊔ Submodule.span ℂ
                (Set.range (Fin.cons x w' : Fin (p' + 1) → Fin r → ℂ)) := by
          rw [sup_assoc, ← Submodule.span_union, Set.singleton_union]
          congr 1
          ext y
          simp
        exact hspan_eq ▸ hw'
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (p' + 1) ↦ μ) 0
      have hmp_pull := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hprod_ae)
      filter_upwards [hmp_pull] with w hw
      have hcons_eq :
          (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p' + 1) ↦ Fin r → ℂ) 0) w).1
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p' + 1) ↦ Fin r → ℂ) 0) w).2 :
              Fin (p' + 1) → Fin r → ℂ) = w := by
        ext j i
        refine Fin.cases (by simp) (fun _ ↦ rfl) j
      rwa [hcons_eq] at hw

private lemma eq_of_isProbabilityMeasure_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    μ₁ = μ₂ := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hs, measure_univ, measure_univ]

private lemma map_curry_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 ≤ v) :
    ∀ p : ℕ,
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p × ι → ℂ)
          (v • (1 : Matrix (Fin p × ι) (Fin p × ι) ℂ))).map
          (fun (z : Fin p × ι → ℂ) (j : Fin p) (i : ι) ↦ z (j, i)) =
        Measure.pi fun _ : Fin p ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
            (v • (1 : Matrix ι ι ℂ)) := by
  intro p
  induction p with
  | zero => exact eq_of_isProbabilityMeasure_subsingleton _ _
  | succ p ih =>
    let μ₀ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
      (v • (1 : Matrix ι ι ℂ))
    have hC₀ : (v • (1 : Matrix ι ι ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hv
    have hCp : (v • (1 : Matrix (Fin p × ι) (Fin p × ι) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hv
    have hprod :=
      prod_properComplexGaussianMeasure_eq_map (0 : ι → ℂ) hC₀ (0 : Fin p × ι → ℂ) hCp
    let f_curry : (Fin p × ι → ℂ) → (Fin p → (ι → ℂ)) := fun z j i ↦ z (j, i)
    have hf_curry_meas : Measurable f_curry := by fun_prop
    have hstep1 :
        μ₀.prod (Measure.pi fun _ : Fin p ↦ μ₀) =
          (TauCeti.Probability.properComplexGaussianMeasure
              (Sum.elim (0 : ι → ℂ) (0 : Fin p × ι → ℂ))
              (Matrix.fromBlocks (v • (1 : Matrix ι ι ℂ)) 0 0
                (v • (1 : Matrix (Fin p × ι) (Fin p × ι) ℂ)))).map
            (fun w ↦ (w ∘ Sum.inl, f_curry (w ∘ Sum.inr))) := by
      rw [← ih, ← Measure.map_id (μ := μ₀), Measure.map_prod_map _ _ measurable_id hf_curry_meas,
        hprod, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    let e_idx : (ι ⊕ (Fin p × ι)) ≃ (Fin (p + 1) × ι) :=
      { toFun := Sum.elim (fun i ↦ (0, i)) (fun p' ↦ (p'.1.succ, p'.2))
        invFun := fun q : Fin (p + 1) × ι ↦
          (Fin.cases (motive := fun _ ↦ ι → ι ⊕ Fin p × ι)
            Sum.inl (fun j ↦ Sum.inr ∘ Prod.mk j) q.1) q.2
        left_inv := fun x ↦ by rcases x with i | ⟨j, i⟩ <;> rfl
        right_inv := fun ⟨j, i⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) j i }
    have hC_succ : (v • (1 : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hv
    have hcomp :=
      TauCeti.Probability.map_comp_properComplexGaussianMeasure
        (0 : Fin (p + 1) × ι → ℂ) hC_succ e_idx
    have hmean_eq :
        (0 : Fin (p + 1) × ι → ℂ) ∘ e_idx = Sum.elim (0 : ι → ℂ) (0 : Fin p × ι → ℂ) := by
      ext x
      rcases x with i | ⟨j, i⟩ <;> rfl
    have hcov_eq :
        (v • (1 : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) ℂ)).submatrix e_idx e_idx =
          Matrix.fromBlocks (v • (1 : Matrix ι ι ℂ)) 0 0
            (v • (1 : Matrix (Fin p × ι) (Fin p × ι) ℂ)) := by
      ext a b
      rcases a with i | ⟨j, i⟩ <;> rcases b with i' | ⟨j', i'⟩ <;>
        simp [e_idx, Matrix.one_apply, Prod.ext_iff, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [hmean_eq, hcov_eq] at hcomp
    have hmp :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (p + 1) ↦ μ₀) 0).symm
    rw [← hmp.map_eq, hstep1, ← hcomp,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    ext j i
    refine Fin.cases ?_ ?_ j
    · simp [e_idx]
    · intro j'
      simp [e_idx, f_curry]

private lemma measurePreserving_colMap_complexMatrixGaussian
    (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    MeasurePreserving
      (fun (X : Matrix ι (Fin p) ℂ) (j : Fin p) (i : ι) ↦ X i j)
      (complexMatrixGaussianMeasure ι (Fin p) v)
      (Measure.pi fun _ : Fin p ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (v • (1 : Matrix ι ι ℂ))) := by
  have hmeas_vec : Measurable (Matrix.vecLinearEquiv ℂ ι (Fin p)).symm :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [Matrix.vecLinearEquiv_symm_apply]
      exact measurable_pi_apply (j, i)
  refine ⟨by fun_prop, ?_⟩
  rw [complexMatrixGaussianMeasure_def, Measure.map_map (by fun_prop) hmeas_vec]
  have hcomp_eq :
      ((fun (X : Matrix ι (Fin p) ℂ) (j : Fin p) (i : ι) ↦ X i j) ∘
          ⇑(Matrix.vecLinearEquiv ℂ ι (Fin p)).symm) =
        fun (z : Fin p × ι → ℂ) (j : Fin p) (i : ι) ↦ z (j, i) := by
    funext z j i
    exact Matrix.vecLinearEquiv_symm_apply z i j
  rw [hcomp_eq]
  exact map_curry_properComplexGaussian hv p

/-- If `A : Matrix (Fin r) ι ℂ` has full row rank (`(A * Aᴴ).PosDef`), `r ≤ p`, and `0 < v`,
then for `a.e. X₀` under `complexMatrixGaussianMeasure ι (Fin p) v`, the matrix `A * X₀`
has full row rank (`((A * X₀) * (A * X₀)ᴴ).PosDef`). -/
theorem ae_posDef_mul_conjTranspose_complexMatrixGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r p : ℕ} (A : Matrix (Fin r) ι ℂ) (hA : (A * Aᴴ).PosDef) (hrp : r ≤ p)
    {v : ℝ} (hv : 0 < v) :
    ∀ᵐ X₀ ∂complexMatrixGaussianMeasure ι (Fin p) v, ((A * X₀) * (A * X₀)ᴴ).PosDef := by
  let C : Matrix (Fin r) (Fin r) ℂ := v • (A * Aᴴ)
  have hC : C.PosDef := hA.smul hv
  have hmp_col := measurePreserving_colMap_complexMatrixGaussian ι p hv.le
  have hmp_lin :
      MeasurePreserving (fun (cols : Fin p → (ι → ℂ)) (j : Fin p) ↦ A *ᵥ cols j)
        (Measure.pi fun _ : Fin p ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
            (v • (1 : Matrix ι ι ℂ)))
        (Measure.pi fun _ : Fin p ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) C) := by
    refine MeasureTheory.measurePreserving_pi _ _ fun j ↦ ⟨by fun_prop, ?_⟩
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : ι → ℂ) (Matrix.PosSemidef.one.smul hv.le) A 0
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] using haff
  have hmp := hmp_lin.comp hmp_col
  have hae :=
    ae_range_le_sup_span_properComplexGaussian C hC.posSemidef r p hrp ⊥ (by simp)
  have hae_pull := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hae)
  filter_upwards [hae_pull] with X₀ hX₀
  rw [bot_sup_eq] at hX₀
  have hC_top : LinearMap.range C.mulVecLin = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun x ↦ ⟨C⁻¹ *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),
      Matrix.one_mulVec]
  rw [hC_top, top_le_iff] at hX₀
  have hcol_fn :
      ((fun (cols : Fin p → (ι → ℂ)) (j : Fin p) ↦ A *ᵥ cols j) ∘
          (fun (X : Matrix ι (Fin p) ℂ) (j : Fin p) (i : ι) ↦ X i j)) X₀ =
        (A * X₀).col := by
    ext j i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol_fn] at hX₀
  exact (posDef_mul_conjTranspose_iff_span_eq_top (A * X₀)).mpr hX₀

/-- Under the normalized isotropic wideband pilot law `isotropicPilotMeasure M N β_tr 1`, if
`Uh : Matrix (ChannelIndex M N) (Fin r) ℂ` satisfies `(Uhᴴ * Uh).PosDef` (in particular
`Uhᴴ * Uh = 1`) and `r ≤ β_tr`, then `((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef` holds almost surely. -/
theorem ae_posDef_isotropicPilotMeasure {M N r β_tr : ℕ}
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ) (hUh : (Uhᴴ * Uh).PosDef) (hr : r ≤ β_tr) :
    ∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1, ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine ae_of_all _ fun X₀ ↦ ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_mul_conjTranspose_self _,
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · have hM : 0 < M := by
      by_contra! hM0
      have hM_eq : M = 0 := Nat.eq_zero_of_le_zero hM0
      subst hM_eq
      have hzero : Uhᴴ * Uh = 0 := by
        ext i j
        simp [Matrix.mul_apply]
      have hne0 : (Pi.single (⟨0, hr0⟩ : Fin r) (1 : ℂ) : Fin r → ℂ) ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
          (by simpa using congrArg (fun f : Fin r → ℂ ↦ f ⟨0, hr0⟩) h)
      have hpos := hUh.re_dotProduct_pos hne0
      rw [hzero, Matrix.zero_mulVec, dotProduct_zero, map_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [isotropicPilotMeasure_def]
    have hv : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    simpa only [one_div, Matrix.conjTranspose_conjTranspose] using
      ae_posDef_mul_conjTranspose_complexMatrixGaussian Uhᴴ
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hUh) hr hv

/-! ### 3. Multi-subcarrier OFDM pilot observability via Rado's subspace criterion -/

/-- Per-subcarrier `M × r` block of a wideband channel eigenvector matrix
`Uh : Matrix (ChannelIndex M N) (Fin r) ℂ` at subcarrier `n : Fin N`. -/
@[expose]
def subcarrierSlice {M N r : ℕ} (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ) (n : Fin N) :
    Matrix (Fin M) (Fin r) ℂ :=
  Matrix.of fun m i ↦ Uh (n, m) i

/-- Definitional expansion of `subcarrierSlice`. -/
theorem subcarrierSlice_def {M N r : ℕ} (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ) (n : Fin N) :
    subcarrierSlice Uh n = Matrix.of fun m i ↦ Uh (n, m) i := rfl

/-- Entrywise evaluation of `subcarrierSlice`. -/
@[simp, grind =]
theorem subcarrierSlice_apply {M N r : ℕ} (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (n : Fin N) (m : Fin M) (i : Fin r) :
    subcarrierSlice Uh n m i = Uh (n, m) i := rfl

/-- Block-sum decomposition of the projected OFDM training Gram matrix across pilot subcarriers. -/
theorem mul_conjTranspose_ofdmTrainingMatrix {M N T_p r : ℕ} (NpSet : Finset (Fin N))
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) :
    (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ =
      ∑ n : ↥NpSet,
        ((subcarrierSlice Uh n.1)ᴴ * Xsub n) * ((subcarrierSlice Uh n.1)ᴴ * Xsub n)ᴴ := by
  have hentry : ∀ (i : Fin r) (n : ↥NpSet) (t : Fin T_p),
      (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) i (n, t) =
        ((subcarrierSlice Uh n.1)ᴴ * Xsub n) i t := by
    intro i n t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ofdmTrainingMatrix_apply,
      subcarrierSlice_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single n.1 (fun n' _ hn' ↦ by simp [hn']) (by simp)]
    simp
  ext i j
  calc
    ((Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ) i j
        = ∑ nt : ↥NpSet × Fin T_p,
            (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) i nt *
              star ((Uhᴴ * ofdmTrainingMatrix NpSet Xsub) j nt) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ n : ↥NpSet, ∑ t : Fin T_p,
            ((subcarrierSlice Uh n.1)ᴴ * Xsub n) i t *
              star (((subcarrierSlice Uh n.1)ᴴ * Xsub n) j t) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hentry i n t, hentry j n t]
    _ = (∑ n : ↥NpSet,
            ((subcarrierSlice Uh n.1)ᴴ * Xsub n) * ((subcarrierSlice Uh n.1)ᴴ * Xsub n)ᴴ) i j := by
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma ae_span_eq_top_of_rado_pi_properComplexGaussian {r : ℕ} :
    ∀ (k : ℕ) (C : Fin k → Matrix (Fin r) (Fin r) ℂ), (∀ i, (C i).PosSemidef) →
      ∀ (S₀ : Submodule ℂ (Fin r → ℂ)),
        (∃ s : Finset (Fin k), s.card = r - Module.finrank ℂ S₀ ∧
          (∀ I : Finset (Fin k), I ⊆ s →
            Module.finrank ℂ S₀ + I.card ≤
              Module.finrank ℂ ↥(S₀ ⊔ ⨆ i ∈ I, LinearMap.range (C i).mulVecLin))) →
        ∀ᵐ w ∂(Measure.pi fun i : Fin k ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C i)),
          S₀ ⊔ Submodule.span ℂ (Set.range w) = ⊤ := by
  intro k
  induction k with
  | zero =>
    intro C _ S₀ ⟨s, hs_card, _⟩
    have hs0 : s.card = 0 := by simp [Finset.eq_empty_of_isEmpty s]
    have hle_r : r ≤ Module.finrank ℂ S₀ :=
      Nat.le_of_sub_eq_zero (hs_card.symm.trans hs0)
    have htop : S₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le S₀) (by simpa [Module.finrank_fin_fun] using hle_r))
    filter_upwards with w
    rw [htop, top_sup_eq]
  | succ k ih =>
    intro C hC S₀ ⟨s, hs_card, hRado⟩
    let μ : Fin (k + 1) → Measure (Fin r → ℂ) := fun i ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C i)
    let embSucc : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩
    let s' : Finset (Fin k) := s.preimage Fin.succ (Fin.succ_injective k).injOn
    have hmeas_cons :
        Measurable (fun q : (Fin r → ℂ) × (Fin k → (Fin r → ℂ)) ↦
          (Fin.cons q.1 q.2 : Fin (k + 1) → Fin r → ℂ)) := by
      refine measurable_pi_iff.mpr fun j ↦ Fin.cases ?_ ?_ j
      · exact measurable_fst
      · intro j'
        exact (measurable_pi_apply j').comp measurable_snd
    have hmeas_set :
        MeasurableSet
          {q : (Fin r → ℂ) × (Fin k → (Fin r → ℂ)) |
            (⊤ : Submodule ℂ (Fin r → ℂ)) ≤
              S₀ ⊔ Submodule.span ℂ
                (Set.range (Fin.cons q.1 q.2 : Fin (k + 1) → Fin r → ℂ))} :=
      (measurableSet_submodule_le_sup_span ⊤ S₀).preimage hmeas_cons
    by_cases h0s : (0 : Fin (k + 1)) ∈ s
    · have hs_eq : s = insert 0 (s'.map embSucc) := by
        ext j
        refine Fin.cases (by simp [h0s, embSucc]) (fun j' ↦ by simp [s', embSucc]) j
      have h0_not : (0 : Fin (k + 1)) ∉ s'.map embSucc := by
        simp [embSucc, Fin.succ_ne_zero]
      have hs'_card : s'.card + 1 = s.card := by
        have hc := congrArg Finset.card hs_eq
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_map] at hc
        omega
      let Wsub : Finset (Fin k) → Submodule ℂ (Fin r → ℂ) := fun J ↦
        S₀ ⊔ ⨆ j ∈ J, LinearMap.range (C j.succ).mulVecLin
      have hx_good_ae :
          ∀ᵐ x : Fin r → ℂ ∂μ 0,
            ∀ J : Finset (Fin k), ¬ LinearMap.range (C 0).mulVecLin ≤ Wsub J → x ∉ Wsub J := by
        rw [Filter.eventually_all]
        intro J
        by_cases hleJ : LinearMap.range (C 0).mulVecLin ≤ Wsub J
        · exact ae_of_all _ fun _ hnot ↦ absurd hleJ hnot
        · filter_upwards [compl_mem_ae_iff.mpr
            (properComplexGaussianMeasure_submodule_eq_zero (C 0) (hC 0) (Wsub J) hleJ)] with x hx _
          exact hx
      have hnot_le0 : ¬ LinearMap.range (C 0).mulVecLin ≤ Wsub ∅ := by
        intro hle
        have h1 := hRado {0} (Finset.singleton_subset_iff.mpr h0s)
        have hsup : (⨆ i ∈ ({0} : Finset (Fin (k + 1))), LinearMap.range (C i).mulVecLin) =
            LinearMap.range (C 0).mulVecLin := by simp
        have hW0 : Wsub ∅ = S₀ := by simp [Wsub]
        rw [hW0] at hle
        rw [hsup, sup_eq_left.mpr hle, Finset.card_singleton] at h1
        omega
      have hprod_ae :
          ∀ᵐ q : (Fin r → ℂ) × (Fin k → (Fin r → ℂ))
              ∂((μ 0).prod (Measure.pi fun j : Fin k ↦ μ (Fin.succAbove 0 j))),
            (⊤ : Submodule ℂ (Fin r → ℂ)) ≤
              S₀ ⊔ Submodule.span ℂ
                (Set.range (Fin.cons q.1 q.2 : Fin (k + 1) → Fin r → ℂ)) := by
        rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_set]
        filter_upwards [hx_good_ae] with x hx_good
        have hx : x ∉ S₀ := by simpa [Wsub] using hx_good ∅ hnot_le0
        let S₁ : Submodule ℂ (Fin r → ℂ) := S₀ ⊔ Submodule.span ℂ {x}
        have hlt : S₀ < S₁ := lt_of_le_of_ne le_sup_left fun h ↦
          hx (h.symm ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
        have hfin_eq : Module.finrank ℂ S₁ = Module.finrank ℂ S₀ + 1 := by
          refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt hlt)
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Submodule.span ℂ {x})
          have h2 : Module.finrank ℂ ↥(Submodule.span ℂ ({x} : Set (Fin r → ℂ))) ≤ 1 :=
            finrank_span_le_card ({x} : Set (Fin r → ℂ))
          change Module.finrank ℂ S₁ + _ = _ + _ at h1
          omega
        have hs'_card_eq : s'.card = r - Module.finrank ℂ S₁ := by rw [hfin_eq]; omega
        have hRado' : ∀ J : Finset (Fin k), J ⊆ s' →
            Module.finrank ℂ S₁ + J.card ≤
              Module.finrank ℂ ↥(S₁ ⊔ ⨆ j ∈ J, LinearMap.range (C j.succ).mulVecLin) := by
          intro J hJs'
          let Jsucc : Finset (Fin (k + 1)) := J.map embSucc
          have hJ_sub : Jsucc ⊆ s := fun y hy ↦ by
            rw [hs_eq]
            exact Finset.mem_insert_of_mem (Finset.map_subset_map.mpr hJs' hy)
          have h0_not_J : (0 : Fin (k + 1)) ∉ Jsucc := by simp [Jsucc, embSucc, Fin.succ_ne_zero]
          let W : Submodule ℂ (Fin r → ℂ) := ⨆ j ∈ J, LinearMap.range (C j.succ).mulVecLin
          have hW_eq : (⨆ i ∈ Jsucc, LinearMap.range (C i).mulVecLin) = W := by
            dsimp only [Jsucc, W]
            apply le_antisymm
            · refine iSup₂_le fun i hi ↦ ?_
              obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
              exact le_iSup₂_of_le j hj le_rfl
            · refine iSup₂_le fun j hj ↦ ?_
              exact le_iSup₂_of_le (embSucc j) (Finset.mem_map_of_mem embSucc hj) le_rfl
          have hbase := hRado Jsucc hJ_sub
          rw [hW_eq, Finset.card_map] at hbase
          have hSW_eq : S₁ ⊔ W = Wsub J ⊔ Submodule.span ℂ {x} := by
            dsimp only [S₁, Wsub, W]
            ac_rfl
          change Module.finrank ℂ S₁ + J.card ≤ Module.finrank ℂ ↥(S₁ ⊔ W)
          by_cases hleJ : LinearMap.range (C 0).mulVecLin ≤ Wsub J
          · have hins := hRado (insert 0 Jsucc) (Finset.insert_subset h0s hJ_sub)
            have hins_sup :
                S₀ ⊔ (⨆ i ∈ insert (0 : Fin (k + 1)) Jsucc, LinearMap.range (C i).mulVecLin) =
                  Wsub J := by
              rw [Finset.iSup_insert, hW_eq]
              apply le_antisymm
              · exact sup_le le_sup_left (sup_le hleJ le_sup_right)
              · exact sup_le_sup_left le_sup_right S₀
            rw [hins_sup, Finset.card_insert_of_notMem h0_not_J, Finset.card_map] at hins
            have hle_fin : Module.finrank ℂ ↥(Wsub J) ≤ Module.finrank ℂ ↥(S₁ ⊔ W) := by
              rw [hSW_eq]
              exact Submodule.finrank_mono le_sup_left
            rw [hfin_eq]
            omega
          · have hx_not : x ∉ Wsub J := hx_good J hleJ
            have hlt_J : Wsub J < S₁ ⊔ W := by
              rw [hSW_eq]
              exact lt_of_le_of_ne le_sup_left fun h ↦
                hx_not (h.symm ▸ Submodule.mem_sup_right
                  (Submodule.subset_span (Set.mem_singleton x)))
            have hinc_J := Submodule.finrank_lt_finrank_of_lt hlt_J
            change Module.finrank ℂ S₀ + J.card ≤ Module.finrank ℂ ↥(Wsub J) at hbase
            rw [hfin_eq]
            omega
        filter_upwards [ih (fun j ↦ C j.succ) (fun j ↦ hC j.succ) S₁
          ⟨s', hs'_card_eq, hRado'⟩] with wt hwt
        have hspan_eq :
            S₁ ⊔ Submodule.span ℂ (Set.range wt) =
              S₀ ⊔ Submodule.span ℂ
                (Set.range (Fin.cons x wt : Fin (k + 1) → Fin r → ℂ)) := by
          rw [sup_assoc, ← Submodule.span_union, Set.singleton_union]
          congr 1; ext y; simp
        exact (hspan_eq ▸ hwt).symm.le
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      have hmp_pull := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hprod_ae)
      filter_upwards [hmp_pull] with w hw
      have hcons_eq :
          (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin r → ℂ) 0) w).1
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin r → ℂ) 0) w).2 :
              Fin (k + 1) → Fin r → ℂ) = w := by
        ext j i
        refine Fin.cases (by simp) (fun _ ↦ rfl) j
      rw [hcons_eq] at hw
      exact top_unique hw
    · have hs_eq : s = s'.map embSucc := by
        ext j
        refine Fin.cases (by simp [h0s, embSucc]) (fun j' ↦ by simp [s', embSucc]) j
      have hs'_card : s'.card = r - Module.finrank ℂ S₀ := by
        have hc := congrArg Finset.card hs_eq
        rw [Finset.card_map] at hc
        exact hc.symm.trans hs_card
      have hRado' : ∀ J : Finset (Fin k), J ⊆ s' →
          Module.finrank ℂ S₀ + J.card ≤
            Module.finrank ℂ ↥(S₀ ⊔ ⨆ j ∈ J, LinearMap.range (C j.succ).mulVecLin) := by
        intro J hJs'
        let Jsucc : Finset (Fin (k + 1)) := J.map embSucc
        have hJ_sub : Jsucc ⊆ s := by
          rw [hs_eq]
          exact Finset.map_subset_map.mpr hJs'
        have hbase := hRado Jsucc hJ_sub
        have hW_eq : (⨆ i ∈ Jsucc, LinearMap.range (C i).mulVecLin) =
            ⨆ j ∈ J, LinearMap.range (C j.succ).mulVecLin := by
          dsimp only [Jsucc]
          apply le_antisymm
          · refine iSup₂_le fun i hi ↦ ?_
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
            exact le_iSup₂_of_le j hj le_rfl
          · refine iSup₂_le fun j hj ↦ ?_
            exact le_iSup₂_of_le (embSucc j) (Finset.mem_map_of_mem embSucc hj) le_rfl
        rwa [hW_eq, Finset.card_map] at hbase
      have htail_ae := ih (fun j ↦ C j.succ) (fun j ↦ hC j.succ) S₀ ⟨s', hs'_card, hRado'⟩
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      have hmeas_snd : MeasurableSet {q : (Fin r → ℂ) × (Fin k → Fin r → ℂ) |
          (⊤ : Submodule ℂ (Fin r → ℂ)) ≤ S₀ ⊔ Submodule.span ℂ (Set.range q.2)} :=
        (measurableSet_submodule_le_sup_span ⊤ S₀).preimage measurable_snd
      have hprod_ae :
          ∀ᵐ q : (Fin r → ℂ) × (Fin k → Fin r → ℂ)
              ∂((μ 0).prod (Measure.pi fun j : Fin k ↦ μ (Fin.succAbove 0 j))),
            (⊤ : Submodule ℂ (Fin r → ℂ)) ≤ S₀ ⊔ Submodule.span ℂ (Set.range q.2) := by
        rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_snd]
        refine ae_of_all _ fun _ ↦ ?_
        filter_upwards [htail_ae] with wt hwt
        exact hwt.symm.le
      have hmp_pull := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hprod_ae)
      filter_upwards [hmp_pull] with w hw
      refine top_unique
        (hw.trans (sup_le le_sup_left (le_trans (Submodule.span_mono ?_) le_sup_right)))
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, rfl⟩

/-- **Sharp Multi-Subcarrier OFDM Pilot Observability Criterion**:
given pilot subcarriers `NpSet : Finset (Fin N)`, `T_p` training OFDM symbols per pilot subcarrier,
and wideband channel eigenbasis `Uh : Matrix (ChannelIndex M N) (Fin r) ℂ`, `r` pilot columns across
`↥NpSet × Fin T_p` satisfy Rado's subspace-dimension condition (`I.card ≤ finrank` of the joint row
subspace of the pilot subcarriers in `I`), equivalently admitting a basis of `ℂ^r` selected from the
per-subcarrier subspaces `range (subcarrierSlice Uh n)ᴴ`. -/
@[expose]
def HasOFDMPilotObservability {M N r : ℕ} (NpSet : Finset (Fin N)) (T_p : ℕ)
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ) : Prop :=
  ∃ s : Finset (↥NpSet × Fin T_p), s.card = r ∧
    ∀ I : Finset (↥NpSet × Fin T_p), I ⊆ s →
      I.card ≤ Module.finrank ℂ
        ↥(⨆ p ∈ I, LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin)

/-- Under `ofdmPilotMeasure M N T_p NpSet 1`, if `HasOFDMPilotObservability NpSet T_p Uh` holds
(requiring only `r ≤ N_p * T_p` total pilot symbols rather than `r ≤ T_p` per single subcarrier),
the projected OFDM pilot Gram matrix
`((Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ).PosDef`
is positive definite almost surely. -/
theorem ae_posDef_ofdmPilotMeasure {M N T_p r : ℕ} (NpSet : Finset (Fin N))
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (hObs : HasOFDMPilotObservability NpSet T_p Uh) :
    ∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      ((Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ).PosDef := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine ae_of_all _ fun Xsub ↦ ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_mul_conjTranspose_self _,
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · obtain ⟨s, hs_card, hs_rado⟩ := hObs
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (hs_card ▸ hr0)
    have hM : 0 < M := by
      by_contra! hM0
      have hM_eq : M = 0 := Nat.eq_zero_of_le_zero hM0
      subst hM_eq
      have h1 := hs_rado {p₀} (Finset.singleton_subset_iff.mpr hp₀)
      have hbot : (⨆ p ∈ ({p₀} : Finset (↥NpSet × Fin T_p)),
          LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin) = ⊥ := by
        rw [Finset.iSup_singleton, eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        have hx0 : x = 0 := Subsingleton.elim x 0
        simp [hx0]
      rw [hbot, finrank_bot, Finset.card_singleton] at h1
      omega
    have hv : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
    let A : ↥NpSet → Matrix (Fin r) (Fin M) ℂ := fun n ↦ (subcarrierSlice Uh n.1)ᴴ
    let C : ↥NpSet → Matrix (Fin r) (Fin r) ℂ := fun n ↦ (M : ℝ)⁻¹ • (A n * (A n)ᴴ)
    have hC_psd : ∀ n, (C n).PosSemidef :=
      fun n ↦ (Matrix.posSemidef_self_mul_conjTranspose (A n)).smul hv.le
    have hrange_eq : ∀ n : ↥NpSet,
        LinearMap.range (C n).mulVecLin = LinearMap.range (A n).mulVecLin := by
      intro n
      have hker_eq : LinearMap.ker (C n).mulVecLin = LinearMap.ker (A n)ᴴ.mulVecLin := by
        ext x
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        constructor
        · intro hx
          have h0 : star x ⬝ᵥ (C n *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
          dsimp only [C] at h0
          rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.ofReal_inv,
            ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h0
          have hstar_vec : star x ᵥ* A n = star ((A n)ᴴ *ᵥ x) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [hstar_vec] at h0
          have hv0 : ((M : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
          exact dotProduct_star_self_eq_zero.mp
            ((mul_eq_zero.mp h0).resolve_left hv0)
        · intro hx
          dsimp only [C]
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, smul_zero]
      have hle : LinearMap.range (C n).mulVecLin ≤ LinearMap.range (A n).mulVecLin := by
        rintro _ ⟨x, rfl⟩
        exact ⟨(M : ℝ)⁻¹ • ((A n)ᴴ *ᵥ x), by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec]; simp [C]⟩
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have hrn1 := (C n).mulVecLin.finrank_range_add_finrank_ker
      have hrn2 := (A n)ᴴ.mulVecLin.finrank_range_add_finrank_ker
      have hrank_adj : Module.finrank ℂ (LinearMap.range (A n)ᴴ.mulVecLin) =
          Module.finrank ℂ (LinearMap.range (A n).mulVecLin) := by
        change (A n)ᴴ.rank = (A n).rank
        exact Matrix.rank_conjTranspose (A n)
      rw [hker_eq] at hrn1
      rw [hrank_adj] at hrn2
      omega
    let β_tr := Fintype.card (↥NpSet × Fin T_p)
    let eSig : (Σ _ : ↥NpSet, Fin T_p) ≃ (↥NpSet × Fin T_p) := Equiv.sigmaEquivProd ↥NpSet (Fin T_p)
    let eCol : (↥NpSet × Fin T_p) ≃ Fin β_tr := Fintype.equivFin (↥NpSet × Fin T_p)
    let eTot : (Σ _ : ↥NpSet, Fin T_p) ≃ Fin β_tr := eSig.trans eCol
    let C_col : Fin β_tr → Matrix (Fin r) (Fin r) ℂ := fun k ↦ C (eCol.symm k).1
    let μ_sub : ↥NpSet → Measure (Fin T_p → (Fin r → ℂ)) := fun n ↦
      Measure.pi fun _ : Fin T_p ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C n)
    have hmp_sub : ∀ n : ↥NpSet,
        MeasurePreserving
          (fun (X₀ : Matrix (Fin M) (Fin T_p) ℂ) (t : Fin T_p) ↦ A n *ᵥ fun m ↦ X₀ m t)
          (complexMatrixGaussianMeasure (Fin M) (Fin T_p) (M : ℝ)⁻¹) (μ_sub n) := by
      intro n
      have h1 := measurePreserving_colMap_complexMatrixGaussian (Fin M) T_p hv.le
      have h2 :
          MeasurePreserving (fun (cols : Fin T_p → (Fin M → ℂ)) (t : Fin T_p) ↦ A n *ᵥ cols t)
            (Measure.pi fun _ : Fin T_p ↦
              TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
                ((M : ℝ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)))
            (μ_sub n) := by
        refine MeasureTheory.measurePreserving_pi _ _ fun t ↦ ⟨by fun_prop, ?_⟩
        have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
          (0 : Fin M → ℂ) (Matrix.PosSemidef.one.smul hv.le) (A n) 0
        simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] using haff
      exact h2.comp h1
    have hmp_all :
        MeasurePreserving
          (fun (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (n : ↥NpSet) (t : Fin T_p) ↦
            A n *ᵥ fun m ↦ Xsub n m t)
          (ofdmPilotMeasure M N T_p NpSet 1) (Measure.pi μ_sub) := by
      rw [ofdmPilotMeasure_def]
      simpa only [one_div] using MeasureTheory.measurePreserving_pi _ _ hmp_sub
    have hmp_uncurry :=
      (TauCeti.measurePreserving_piCurry
        (fun (n : ↥NpSet) (_ : Fin T_p) ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C n))).symm
    let ν_fin : Fin β_tr → Measure (Fin r → ℂ) := fun k ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C_col k)
    have hmp_fin :=
      MeasureTheory.measurePreserving_piCongrLeft ν_fin eTot
    have hν_eq :
        (Measure.pi fun q : Σ _ : ↥NpSet, Fin T_p ↦ ν_fin (eTot q)) =
          Measure.pi fun q : Σ _ : ↥NpSet, Fin T_p ↦
            TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r → ℂ) (C q.1) := by
      congr 1
      funext q
      dsimp only [ν_fin, C_col, eTot, Equiv.trans_apply]
      rw [eCol.symm_apply_apply]
      rfl
    let sFin : Finset (Fin β_tr) := s.map eCol.toEmbedding
    have hsFin_card : sFin.card = r - Module.finrank ℂ (⊥ : Submodule ℂ (Fin r → ℂ)) := by
      simp [sFin, hs_card]
    have hsFin_rado : ∀ I : Finset (Fin β_tr), I ⊆ sFin →
        Module.finrank ℂ (⊥ : Submodule ℂ (Fin r → ℂ)) + I.card ≤
          Module.finrank ℂ ↥((⊥ : Submodule ℂ (Fin r → ℂ)) ⊔
            ⨆ k ∈ I, LinearMap.range (C_col k).mulVecLin) := by
      intro I hIs
      let I₀ : Finset (↥NpSet × Fin T_p) := I.map eCol.symm.toEmbedding
      have hI₀_sub : I₀ ⊆ s := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨p', hp', hp'k⟩ := Finset.mem_map.mp (hIs hk)
        change eCol p' = k at hp'k
        simpa [← hp'k] using hp'
      have hcard_eq : I₀.card = I.card := Finset.card_map _
      have hsup_eq :
          (⨆ k ∈ I, LinearMap.range (C_col k).mulVecLin) =
            ⨆ p ∈ I₀, LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin := by
        apply le_antisymm
        · refine iSup₂_le fun k hk ↦ ?_
          have hmem : eCol.symm k ∈ I₀ := Finset.mem_map_of_mem _ hk
          refine le_iSup₂_of_le (eCol.symm k) hmem ?_
          rw [show C_col k = C (eCol.symm k).1 from rfl, hrange_eq]
        · refine iSup₂_le fun p hp ↦ ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
          refine le_iSup₂_of_le k hk ?_
          simp only [Equiv.toEmbedding_apply]
          rw [show C_col k = C (eCol.symm k).1 from rfl, hrange_eq]
      rw [finrank_bot, zero_add, bot_sup_eq, hsup_eq, ← hcard_eq]
      exact hs_rado I₀ hI₀_sub
    have hae_fin := ae_span_eq_top_of_rado_pi_properComplexGaussian β_tr C_col
      (fun k ↦ hC_psd (eCol.symm k).1) ⊥ ⟨sFin, hsFin_card, hsFin_rado⟩
    have hae_sig := ae_of_ae_map hmp_fin.measurable.aemeasurable (hmp_fin.map_eq ▸ hae_fin)
    rw [hν_eq] at hae_sig
    have hae_sub := ae_of_ae_map hmp_uncurry.measurable.aemeasurable
      (hmp_uncurry.map_eq ▸ hae_sig)
    have hae_Xsub := ae_of_ae_map hmp_all.measurable.aemeasurable (hmp_all.map_eq ▸ hae_sub)
    filter_upwards [hae_Xsub] with Xsub hXsub
    rw [bot_sup_eq] at hXsub
    rw [posDef_mul_conjTranspose_iff_span_eq_top, ← top_le_iff, ← hXsub]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨eCol.symm k, ?_⟩
    ext i
    have hk_sig : eTot.symm k = ⟨(eCol.symm k).1, (eCol.symm k).2⟩ := rfl
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_piCurry_symm, hk_sig, Sigma.uncurry,
      Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (eCol.symm k).1.1
      (fun n'' _ hn'' ↦ by
        simp [ofdmTrainingMatrix_def, Matrix.of_apply, hn'']) (by simp)]
    simp [ofdmTrainingMatrix_def, Matrix.of_apply, A, subcarrierSlice_apply,
      Matrix.mulVec, dotProduct]

/-- When `(∑ n : ↥NpSet, (subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1).PosDef` and
`r ≤ T_p`, `HasOFDMPilotObservability NpSet T_p Uh` holds automatically: taking a basis of `ℂ^r`
from `⋃ n, range (subcarrierSlice Uh n)ᴴ` at distinct time slots `t : Fin T_p` satisfies Rado's
criterion. -/
theorem hasOFDMPilotObservability_of_posDef_le {M N T_p r : ℕ} (NpSet : Finset (Fin N))
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (hPos : (∑ n : ↥NpSet, (subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1).PosDef)
    (hrTp : r ≤ T_p) :
    HasOFDMPilotObservability NpSet T_p Uh := by
  let A : ↥NpSet → Matrix (Fin r) (Fin M) ℂ := fun n ↦ (subcarrierSlice Uh n.1)ᴴ
  have hsup_top : (⨆ n : ↥NpSet, LinearMap.range (A n).mulVecLin) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let S := ∑ n : ↥NpSet, A n * (A n)ᴴ
    have hS_pos : S.PosDef := by
      simpa only [S, A, Matrix.conjTranspose_conjTranspose] using hPos
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit
    let y := S⁻¹ *ᵥ x
    have hx : x = ∑ n : ↥NpSet, (A n * (A n)ᴴ) *ᵥ y := by
      rw [← Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    rw [hx]
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_
    exact ⟨(A n)ᴴ *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  let Uset : Set (Fin r → ℂ) := ⋃ n : ↥NpSet, (LinearMap.range (A n).mulVecLin : Set (Fin r → ℂ))
  have hspan_top : Submodule.span ℂ Uset = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using hsup_top
  obtain ⟨Bset, hBsub, hb_top, hb_li⟩ := exists_linearIndependent ℂ Uset
  rw [hspan_top] at hb_top
  let _ : Fintype Bset := Set.Finite.fintype hb_li.finite_of_isNoetherian
  have htop_le : (⊤ : Submodule ℂ (Fin r → ℂ)) ≤
      Submodule.span ℂ (Set.range ((↑) : Bset → Fin r → ℂ)) := by
    simpa only [Subtype.range_coe] using hb_top.ge
  have hcard_B : Fintype.card Bset = r := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb_li htop_le)
    simpa [Module.finrank_fin_fun] using h1.symm
  let eB : Fin r ≃ Bset := (finCongr hcard_B).symm.trans (Fintype.equivFin Bset).symm
  let v : Fin r → (Fin r → ℂ) := fun j ↦ (eB j).1
  have hv_li : LinearIndependent ℂ v :=
    hb_li.comp (fun j : Fin r ↦ eB j) eB.injective
  have hv_mem : ∀ j : Fin r, ∃ n : ↥NpSet, v j ∈ LinearMap.range (A n).mulVecLin := fun j ↦
    Set.mem_iUnion.mp (hBsub (eB j).2)
  classical
  choose n_of hn_of using hv_mem
  let emb : Fin r ↪ (↥NpSet × Fin T_p) :=
    ⟨fun j ↦ (n_of j, Fin.castLE hrTp j), fun j₁ j₂ h ↦
      Fin.castLE_injective hrTp (congrArg Prod.snd h)⟩
  refine ⟨Finset.univ.map emb, by simp, fun I hIs ↦ ?_⟩
  let J : Finset (Fin r) := I.preimage emb emb.injective.injOn
  have hIJ : I = J.map emb := by
    ext p
    simp only [J, Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun hp ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hIs hp); exact ⟨j, hp, rfl⟩,
      fun ⟨j, hp, heq⟩ ↦ heq ▸ hp⟩
  rw [hIJ, Finset.card_map]
  have hle_span :
      Submodule.span ℂ (Set.range (fun j : ↥J ↦ v j.1)) ≤
        ⨆ p ∈ J.map emb, LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (emb j.1)
      (Submodule.mem_iSup_of_mem (Finset.mem_map_of_mem emb j.2) (hn_of j.1))
  have hfin_v : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (fun j : ↥J ↦ v j.1))) = J.card := by
    have hli_J : LinearIndependent ℂ (fun j : ↥J ↦ v j.1) :=
      hv_li.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli_J, Fintype.card_coe]
  exact hfin_v ▸ Submodule.finrank_mono hle_span

/-- Multi-subcarrier sufficient condition for `HasOFDMPilotObservability` without requiring
`r ≤ T_p`: if every pilot subcarrier slice `(subcarrierSlice Uh n.1)ᴴ` spans `ℂ^r` (for instance in
a rich multipath or Kronecker angle-delay covariance where each subcarrier observes the `r`-mode
channel subspace) and `r ≤ Fintype.card ↥NpSet * T_p`, then `HasOFDMPilotObservability NpSet T_p Uh`
holds. -/
theorem hasOFDMPilotObservability_of_fullSubcarrierSlices {M N T_p r : ℕ}
    (NpSet : Finset (Fin N)) (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (hSlice : ∀ n : ↥NpSet, ((subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1).PosDef)
    (hr : r ≤ Fintype.card ↥NpSet * T_p) :
    HasOFDMPilotObservability NpSet T_p Uh := by
  let hequiv : (↥NpSet × Fin T_p) ≃ Fin (Fintype.card ↥NpSet * T_p) :=
    ((Fintype.equivFin ↥NpSet).prodCongr (Equiv.refl (Fin T_p))).trans finProdFinEquiv
  let emb : Fin r ↪ (↥NpSet × Fin T_p) :=
    ⟨fun j ↦ hequiv.symm (Fin.castLE hr j),
      fun j₁ j₂ h ↦ Fin.castLE_injective hr (hequiv.symm.injective h)⟩
  refine ⟨Finset.univ.map emb, by simp, fun I hIs ↦ ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  · have htop : LinearMap.range ((subcarrierSlice Uh p₀.1.1)ᴴ).mulVecLin = ⊤ := by
      let B := (subcarrierSlice Uh p₀.1.1)ᴴ
      have hB : (B * Bᴴ).PosDef := by
        simpa only [B, Matrix.conjTranspose_conjTranspose] using hSlice p₀.1
      have hdet : IsUnit (B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
      refine LinearMap.range_eq_top.mpr fun x ↦ ⟨Bᴴ *ᵥ ((B * Bᴴ)⁻¹ *ᵥ x), ?_⟩
      change B *ᵥ (Bᴴ *ᵥ ((B * Bᴴ)⁻¹ *ᵥ x)) = x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hsup_top :
        (⨆ p ∈ I, LinearMap.range ((subcarrierSlice Uh p₀.1.1)ᴴ).mulVecLin) ≤
          ⨆ p ∈ I, LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin := by
      -- simpler:
      exact iSup₂_le fun _ _ ↦ le_iSup₂_of_le p₀ hp₀ le_rfl
    have hsup_eq_top :
        (⨆ p ∈ I, LinearMap.range ((subcarrierSlice Uh p.1.1)ᴴ).mulVecLin) = ⊤ :=
      eq_top_iff.mpr (htop ▸ le_iSup₂_of_le p₀ hp₀ le_rfl)
    rw [hsup_eq_top, finrank_top, Module.finrank_fin_fun]
    simpa using Finset.card_le_card hIs

/-- Narrowband (`N = 1`, `NpSet = {0}`) specialization of `ae_posDef_ofdmPilotMeasure`: when
`(Uhᴴ * Uh).PosDef` (in particular `Uhᴴ * Uh = 1`) and `r ≤ T_p`, the projected pilot matrix
has full row rank almost surely. -/
theorem ae_posDef_narrowbandPilotMeasure {M T_p r : ℕ}
    (Uh : Matrix (ChannelIndex M 1) (Fin r) ℂ) (hUh : (Uhᴴ * Uh).PosDef) (hr : r ≤ T_p) :
    ∀ᵐ Xsub ∂ofdmPilotMeasure M 1 T_p ({0} : Finset (Fin 1)) 1,
      ((Uhᴴ * ofdmTrainingMatrix ({0} : Finset (Fin 1)) Xsub) *
        (Uhᴴ * ofdmTrainingMatrix ({0} : Finset (Fin 1)) Xsub)ᴴ).PosDef := by
  refine ae_posDef_ofdmPilotMeasure ({0} : Finset (Fin 1)) Uh
    (hasOFDMPilotObservability_of_posDef_le ({0} : Finset (Fin 1)) Uh ?_ hr)
  have hsum :
      (∑ n : ↥({0} : Finset (Fin 1)), (subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1) =
        Uhᴴ * Uh := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      subcarrierSlice_apply, Fintype.sum_prod_type]
    rw [Finset.univ_unique]
    simp only [Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero]
    rfl
  rwa [hsum]

end Papers.arxiv_2207_10591

end
