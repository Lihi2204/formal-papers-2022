module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent
public import Papers.arxiv_2210_00805.OneNeuron
public import Papers.arxiv_2210_00805.PieceMeasurability

import all Papers.arxiv_2210_00805.GradientDescent
import all Papers.arxiv_2210_00805.OneNeuron
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected and High-Probability Affine-Piece Bounds after One Gradient Descent Step

Formalization of Section 3.2 (`\label{sec:fullneuralNetwork}`, Theorem 3.4
`\label{thm:upperBoundOnPieces}` / `\label{eq:statementwithjprime}`), Equation (10), and
Appendix A.4 of
Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`).

## Main declarations

- `minPrefixEps`, `minPrefixEpsInv`: minimum effective relative perturbation
  `ε̂_{j'} = min_{l + 1 < j'} ε_l` and its safe reciprocal.
- `affinePieceCount_gdUpdateStep_le`: deterministic layer-by-layer breakpoint bound and
  suffix-splitting bound for a single perturbed
  gradient descent step.
- `integrable_affinePieceCount_gdUpdateStep`: Bochner integrability of the single-step affine
  piece count on `StepSampleSpace Φ`.
- `thm_upperBoundOnPieces`: Theorem 3.4, upper bound on the
  expected number of affine pieces of `R(Φ̂^ε)` along any line segment `κ ⊂ [0, 1]^d` for every
  split depth `1 ≤ j' ≤ L`.
- `goldenBound`, `goldenEquation`: Equation (10), Markov
  high-probability bound (`≤ 1/2`) at the optimal split depth `j' ≤ L`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section DeterministicPieceBound

private def castVecAffine {m n : ℕ} (h : m = n) : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun := castVec h.symm
  linear := { toFun := castVec h.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_vadd' _ _ := rfl

private def affineLayerAffine {m n : ℕ} (L : AffineLayer m n) : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun := L.eval
  linear :=
    { toFun := L.weight.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := Matrix.mulVec_smul _ }
  map_vadd' v x := by ext i; simp [AffineLayer.eval_def, Matrix.mulVec_add, add_assoc]

private lemma ncard_iUnion_fin_le_set :
    ∀ {n : ℕ} (C : Fin n → Set ℝ), (⋃ i, C i).ncard ≤ ∑ i, (C i).ncard
  | 0, _ => by simp
  | n + 1, C => by
    have hunion : (⋃ i : Fin (n + 1), C i) = C 0 ∪ ⋃ i : Fin n, C i.succ := by
      ext x; simp [Fin.exists_fin_succ]
    rw [hunion, Fin.sum_univ_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_iUnion_fin_le_set _) _)

private lemma nonAffineSet_comp_affine_le {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (B : F →ᵃ[ℝ] G) (f : ℝ → F) (S : Set ℝ) :
    nonAffineSet (B ∘ f) S ⊆ nonAffineSet f S := by
  intro t ht
  rw [mem_nonAffineSet_iff, notLocallyAffineOn_iff] at ht ⊢
  exact ⟨ht.1, fun ⟨δ, hδ, hf⟩ ↦ ht.2 ⟨δ, hδ, hf.comp_affineMap_left B⟩⟩

private lemma isPiecewiseAffineOn_comp_affine_left {E F G : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (B : F →ᵃ[ℝ] G) {f : E → F} {S : Set E}
    (hf : IsPiecewiseAffineOn f S) : IsPiecewiseAffineOn (B ∘ f) S := by
  rw [isPiecewiseAffineOn_iff] at hf ⊢
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, hP.comp_affine B⟩

private lemma finite_biUnion_neuronNonAffineSet (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) :
    (⋃ k : Fin (Φ.dimAt (j.1 + 1)),
      neuronNonAffineSet Φ ell X Y lam eps γ ω j k).Finite :=
  Set.finite_iUnion fun k ↦ finite_neuronNonAffineSet ω j k

private lemma ncard_biUnion_neuronNonAffineSet_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ) :
    ∀ (m : ℕ) (hm : m < Φ.length - 1),
      (⋃ k : Fin (Φ.dimAt (m + 1)),
        neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm⟩ k).ncard ≤
      ∑ j : Fin (m + 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
        (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard
  | 0, hm => by
    rw [Fin.sum_univ_one]
    have hsum_eq : (∑ k : Fin (Φ.dimAt ((0 : Fin 1).1 + 1)),
        (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨(0 : Fin 1).1, by omega⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨(0 : Fin 1).1, by omega⟩).ncard) =
        ∑ k : Fin (Φ.dimAt 1), (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨0, hm⟩ k).ncard := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [prevLayerNonAffineSet_def, Set.sdiff_empty]
      rfl
    rw [hsum_eq]
    exact ncard_iUnion_fin_le_set _
  | m + 1, hm => by
    have hm' : m < Φ.length - 1 := by omega
    have ih := ncard_biUnion_neuronNonAffineSet_le Φ ell X Y lam eps γ ω m hm'
    let prevU : Set ℝ := ⋃ r : Fin (Φ.dimAt (m + 1)),
      neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm'⟩ r
    let diffU : Set ℝ := ⋃ k : Fin (Φ.dimAt (m + 2)),
      (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩)
    have hprev_eq : ∀ k : Fin (Φ.dimAt (m + 2)),
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ = prevU :=
      fun _ ↦ prevLayerNonAffineSet_def _ _ _ _ _ _ _ _ _
    have hunion_sub : (⋃ k : Fin (Φ.dimAt (m + 2)),
        neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ k) ⊆ prevU ∪ diffU := by
      intro t ht
      rcases Set.mem_iUnion.mp ht with ⟨k, hk⟩
      by_cases hp : t ∈ prevU
      · exact Or.inl hp
      · rw [← hprev_eq k] at hp
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk, hp⟩)
    have hfin_prev : prevU.Finite :=
      finite_biUnion_neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm'⟩
    have hfin_diff : diffU.Finite := Set.finite_iUnion fun k ↦
      (finite_neuronNonAffineSet ω ⟨m + 1, hm⟩ k).subset Set.sdiff_subset
    have hnc_le : (⋃ k : Fin (Φ.dimAt (m + 2)),
        neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ k).ncard ≤
        prevU.ncard + diffU.ncard :=
      (Set.ncard_le_ncard hunion_sub (hfin_prev.union hfin_diff)).trans
        (Set.ncard_union_le prevU diffU)
    have hdiff_le : diffU.ncard ≤ ∑ k : Fin (Φ.dimAt (m + 2)),
        (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩).ncard :=
      ncard_iUnion_fin_le_set _
    rw [Fin.sum_univ_castSucc]
    exact hnc_le.trans (Nat.add_le_add ih hdiff_le)

private lemma affinePieceCount_prefix_preact_gdUpdateStep_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    {j' : ℕ} (hj'₁ : 1 ≤ j') (hj'₂ : j' ≤ Φ.length) :
    let Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
    affinePieceCount (fun t : ℝ ↦
      preact Ψ j' hj'₁ ((length_gdUpdateStep Φ ell X Y lam eps _ _).symm ▸ hj'₂)
        (castVec (inDim_gdUpdateStep Φ ell X Y lam eps _ _) (γ.coordAffineMap t)))
        (Set.Icc 0 γ.len) ≤
      1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
        (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard := by
  intro Ψ
  cases j' with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have haff_fn : (fun t : ℝ ↦
          preact Ψ 1 le_rfl ((length_gdUpdateStep Φ ell X Y lam eps _ _).symm ▸ hj'₂)
            (castVec (inDim_gdUpdateStep Φ ell X Y lam eps _ _) (γ.coordAffineMap t))) =
          ((affineLayerAffine (Ψ.layerAt 0)).comp
            ((castVecAffine (inDim_gdUpdateStep Φ ell X Y lam eps _ _).symm).comp
              γ.coordAffineMap)) := by
        ext t k
        rw [preact_one Ψ]
        rfl
      rw [haff_fn]
      exact (affinePieceCount_le
        (isAffineCover_of_isAffineOn (isAffineOn_affineMap _ _))).trans (Nat.le_add_right 1 _)
    | succ m =>
      have hm : m < Φ.length - 1 := by omega
      let F : ℝ → Fin (Ψ.dimAt (m + 2)) → ℝ := fun t r ↦
        preact Ψ (m + 2) (by omega) ((length_gdUpdateStep Φ ell X Y lam eps _ _).symm ▸ hj'₂)
          (castVec (inDim_gdUpdateStep Φ ell X Y lam eps _ _) (γ.coordAffineMap t)) r
      let G : ℝ → Fin (Φ.dimAt (m + 1)) → ℝ := fun t r ↦
        relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, hm⟩ r t)
      have hF_eq : F = (affineLayerAffine (Ψ.layerAt (m + 1))) ∘
          ((castVecAffine (dimAt_gdUpdateStep Φ ell X Y lam eps _ _ (m + 1)).symm) ∘ G) := by
        ext t k
        dsimp [F, G]
        rw [preact_succ Ψ (j := m + 1) (by omega)
          (by rw [length_gdUpdateStep]; exact hj'₂)]
        simp only [AffineLayer.eval_apply, affineLayerAffine,
          castVecAffine, AffineMap.coe_mk, Matrix.mulVec, dotProduct]
        change (∑ r : Fin (Ψ.dimAt (m + 1)), (Ψ.layerAt (m + 1)).weight k r *
            relu (preact Ψ (m + 1) _ _ (castVec _ (γ.coordAffineMap t)) r)) +
            (Ψ.layerAt (m + 1)).bias k =
          (∑ r : Fin (Ψ.dimAt (m + 1)), (Ψ.layerAt (m + 1)).weight k r *
            relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, hm⟩
              (r.cast (dimAt_gdUpdateStep Φ ell X Y lam eps _ _ (m + 1))) t)) +
            (Ψ.layerAt (m + 1)).bias k
        refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ ?_)
        simp only [updatedPreactLine_def]
        rfl
      have hF_sub : nonAffineSet F (Set.Icc 0 γ.len) ⊆ nonAffineSet G (Set.Icc 0 γ.len) := by
        rw [hF_eq]
        exact (nonAffineSet_comp_affine_le _ _ _).trans (nonAffineSet_comp_affine_le _ _ _)
      have hG_eq : nonAffineSet G (Set.Icc 0 γ.len) =
          ⋃ k : Fin (Φ.dimAt (m + 1)),
            neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm⟩ k := by
        have hpi := nonAffineSet_pi_eq_biUnion
          (fun k t ↦ relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, hm⟩ k t)) (Set.Icc 0 γ.len)
        change nonAffineSet G (Set.Icc 0 γ.len) = _
        rw [hpi]
        refine Set.iUnion_congr fun k ↦ ?_
        rw [neuronNonAffineSet_def]
      have hfin_U := finite_biUnion_neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm⟩
      have hfin_F : (nonAffineSet F (Set.Icc 0 γ.len)).Finite :=
        hfin_U.subset (hG_eq ▸ hF_sub)
      have hpc : affinePieceCount F (Set.Icc 0 γ.len) ≤
          1 + (nonAffineSet F (Set.Icc 0 γ.len)).ncard :=
        affinePieceCount_le_one_add_ncard_nonAffineSet F γ.len_pos.le hfin_F
      have hnc1 : (nonAffineSet F (Set.Icc 0 γ.len)).ncard ≤
          (⋃ k : Fin (Φ.dimAt (m + 1)),
            neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, hm⟩ k).ncard :=
        Set.ncard_le_ncard (hG_eq ▸ hF_sub) hfin_U
      have hnc2 := ncard_biUnion_neuronNonAffineSet_le Φ ell X Y lam eps γ ω m hm
      simpa [F, Nat.add_sub_cancel] using hpc.trans (Nat.add_le_add_left (hnc1.trans hnc2) 1)

private lemma preact_def_local (Φ : ANN) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    preact Φ j hj1 hj2 x =
      (Φ.prefix j).realizeAt relu (ANN.inDim_prefix Φ j) (ANN.outDim_prefix Φ hj1 hj2) x := rfl

private lemma preact_congr_idx (Ψ : ANN) (n m : ℕ) (hnm : n = m)
    (hn1 : 1 ≤ n) (hn2 : n ≤ Ψ.length) (hm1 : 1 ≤ m) (hm2 : m ≤ Ψ.length)
    (x : Fin Ψ.inDim → ℝ) (i : Fin (Ψ.dimAt m)) :
    preact Ψ n hn1 hn2 x (i.cast (congrArg Ψ.dimAt hnm.symm)) = preact Ψ m hm1 hm2 x i := by
  subst hnm
  rfl

private lemma gdUpdateStep_realize_comp_castVec_eq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ) :
    ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
        γ.coordAffineMap) =
      ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        γ.coordAffineMap) := rfl

/-- Deterministic layer-by-layer and suffix-splitting upper bound on `affinePieceCount` for a
single perturbed gradient descent update `gdUpdateStep` (`appendix.tex:298, 367–379`). -/
theorem affinePieceCount_gdUpdateStep_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (hpos : Φ.HasPosDims) (_hout : Φ.outDim = 1) {j' : ℕ} (hj'₁ : 1 ≤ j') (hj'₂ : j' ≤ Φ.length) :
    affinePieceCount
      ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
        γ.coordAffineMap) (Set.Icc 0 γ.len) ≤
      (1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
        (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard) *
      (2 * Φ.dims.sum) ^ (Φ.length - j') := by
  rw [gdUpdateStep_realize_comp_castVec_eq]
  let Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  have hΨpos : Ψ.HasPosDims := (hasPosDims_gdUpdateStep Φ ell X Y lam eps _ _).mpr hpos
  have hΨpos_dim : ∀ k ≤ Ψ.length, 0 < Ψ.dimAt k := (ANN.hasPosDims_iff Ψ).mp hΨpos
  have hΨlen : Ψ.length = Φ.length := length_gdUpdateStep Φ ell X Y lam eps _ _
  have hΨdims : Ψ.dims.sum = Φ.dims.sum := by rw [dims_gdUpdateStep]
  have hwidth : Ψ.maxHiddenWidth ≤ Φ.dims.sum := by
    rw [ANN.maxHiddenWidth_le_iff, ← hΨdims]
    intro k _ _
    exact Ψ.dimAt_le_sum_dims k
  let Γ : ℝ →ᵃ[ℝ] (Fin Ψ.inDim → ℝ) :=
    (castVecAffine (inDim_gdUpdateStep Φ ell X Y lam eps _ _).symm).comp γ.coordAffineMap
  have hΓ_eq : (Ψ.realize relu ∘ γ.coordAffineMap) = (Ψ.realize relu ∘ Γ) := by
    ext t i
    rfl
  rcases eq_or_lt_of_le hj'₂ with rfl | hj'lt
  · rw [Nat.sub_self, pow_zero, mul_one]
    have hpre_eq : (Ψ.realize relu ∘ Γ) =
        (castVecAffine ((congrArg Ψ.dimAt hΨlen.symm).trans Ψ.dimAt_length)) ∘
          (fun t : ℝ ↦
            preact Ψ Φ.length Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t)) := by
      ext t i
      change (Ψ.realize relu (Γ t)) i =
        castVec ((congrArg Ψ.dimAt hΨlen.symm).trans Ψ.dimAt_length).symm
          (preact Ψ Φ.length Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t)) i
      have hpl := preact_length Ψ (Γ t)
      have hpre := congrFun hpl (i.cast Ψ.dimAt_length.symm)
      simp only [castVec_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at hpre ⊢
      rw [← hpre]
      exact preact_congr_idx Ψ Ψ.length Φ.length hΨlen Ψ.one_le_length le_rfl
        Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t)
        (i.cast ((congrArg Ψ.dimAt hΨlen.symm).trans Ψ.dimAt_length).symm)
    have hpwa_pre : IsPiecewiseAffineOn
        (fun t : ℝ ↦
          preact Ψ Φ.length Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t))
        (Set.Icc 0 γ.len) := by
      have h_eq : (fun t : ℝ ↦
          preact Ψ Φ.length Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t)) =
          (castVecAffine ((congrArg Ψ.dimAt hΨlen.symm).trans Ψ.dimAt_length).symm) ∘
            (Ψ.realize relu ∘ Γ) := by
        ext t i
        change preact Ψ Φ.length Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t) i =
          castVec ((congrArg Ψ.dimAt hΨlen.symm).trans Ψ.dimAt_length)
            (Ψ.realize relu (Γ t)) i
        have hpl := preact_length Ψ (Γ t)
        have hpre := congrFun hpl (i.cast (congrArg Ψ.dimAt hΨlen.symm))
        simp only [castVec_apply, Fin.cast_cast] at hpre ⊢
        rw [← hpre]
        exact (preact_congr_idx Ψ Ψ.length Φ.length hΨlen Ψ.one_le_length le_rfl
          Φ.one_le_length (hΨlen.symm ▸ le_rfl) (Γ t) i).symm
      rw [h_eq]
      exact isPiecewiseAffineOn_comp_affine_left _
        (ANN.isPiecewiseAffineOn_realize_relu_comp_affine Ψ Γ
          (fun k _ hk₂ ↦ hΨpos_dim k hk₂.le) Set.ordConnected_Icc)
    rw [hΓ_eq, hpre_eq]
    exact (affinePieceCount_comp_affine_le _ hpwa_pre).trans
      (affinePieceCount_prefix_preact_gdUpdateStep_le Φ ell X Y lam eps γ ω hj'₁ le_rfl)
  · have hj'ltΨ : j' < Ψ.length := hΨlen ▸ hj'lt
    have hsuf := ANN.affinePieceCount_realize_line_le_suffix Ψ Γ 0 γ.len
      hj'₁ hj'ltΨ (fun k _ hk₂ ↦ hΨpos_dim k hk₂.le) hwidth
    rw [← hΓ_eq, hΨlen] at hsuf
    have hpref_eq : ((Ψ.prefix j').realize relu ∘ castVec (ANN.inDim_prefix Ψ j') ∘ Γ) =
        (castVecAffine (ANN.outDim_prefix Ψ hj'₁ hj'ltΨ.le).symm) ∘
          (fun t : ℝ ↦
            preact Ψ j' hj'₁ (hΨlen.symm ▸ hj'₂) (Γ t)) := by
      ext t i
      change ((Ψ.prefix j').realize relu (castVec (ANN.inDim_prefix Ψ j') (Γ t))) i =
        castVec (ANN.outDim_prefix Ψ hj'₁ hj'ltΨ.le)
          (preact Ψ j' hj'₁ (hΨlen.symm ▸ hj'₂) (Γ t)) i
      rw [preact_def_local]
      simp only [castVec_apply, ANN.realizeAt_def, Fin.cast_cast, Fin.cast_refl, id_eq]
    have hpwa_pre : IsPiecewiseAffineOn
        (fun t : ℝ ↦
          preact Ψ j' hj'₁ (hΨlen.symm ▸ hj'₂) (Γ t))
        (Set.Icc 0 γ.len) := by
      let Γ' : ℝ →ᵃ[ℝ] (Fin (Ψ.prefix j').inDim → ℝ) :=
        (castVecAffine (ANN.inDim_prefix Ψ j').symm).comp Γ
      have h_eq : (fun t : ℝ ↦
          preact Ψ j' hj'₁ (hΨlen.symm ▸ hj'₂) (Γ t)) =
          (castVecAffine (ANN.outDim_prefix Ψ hj'₁ hj'ltΨ.le)) ∘
            ((Ψ.prefix j').realize relu ∘ Γ') := by
        ext t i
        change preact Ψ j' hj'₁ (hΨlen.symm ▸ hj'₂) (Γ t) i =
          castVec (ANN.outDim_prefix Ψ hj'₁ hj'ltΨ.le).symm
            ((Ψ.prefix j').realize relu (Γ' t)) i
        rw [preact_def_local]
        simp only [castVec_apply, ANN.realizeAt_def]
        rfl
      rw [h_eq]
      refine isPiecewiseAffineOn_comp_affine_left _
        (ANN.isPiecewiseAffineOn_realize_relu_comp_affine (Ψ.prefix j') Γ'
          (fun k hk₁ hk₂ ↦ ?_) Set.ordConnected_Icc)
      rw [ANN.length_prefix Ψ hj'₁ hj'ltΨ.le] at hk₂
      rw [ANN.dimAt_prefix Ψ hj'₁ hj'ltΨ.le hk₂.le]
      exact hΨpos_dim k (by omega)
    have hpref_le : affinePieceCount
        ((Ψ.prefix j').realize relu ∘ castVec (ANN.inDim_prefix Ψ j') ∘ Γ)
        (Set.Icc 0 γ.len) ≤
        1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
          (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
            prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard := by
      rw [hpref_eq]
      exact (affinePieceCount_comp_affine_le _ hpwa_pre).trans
        (affinePieceCount_prefix_preact_gdUpdateStep_le Φ ell X Y lam eps γ ω hj'₁ hj'₂)
    exact hsuf.trans (Nat.mul_le_mul_right _ hpref_le)

private lemma affinePieceCount_gdUpdateStep_le_one (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) :
    affinePieceCount
      ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
        γ.coordAffineMap) (Set.Icc 0 γ.len) ≤
      (2 * Φ.dims.sum) ^ (Φ.length - 1) := by
  have hle := affinePieceCount_gdUpdateStep_le Φ ell X Y lam eps γ ω hpos hout
    le_rfl Φ.one_le_length
  have h0 : (∑ j : Fin (1 - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
      (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (Fin.cast (by omega) j)
  rw [h0, add_zero, one_mul] at hle
  exact hle

end DeterministicPieceBound

/-! ### 4. Theorem 3.4 and Equation (10) -/

section MainSingleStepTheorems

lemma prefixEps_nonempty {L : ℕ} {j' : ℕ} (h : ∃ l : Fin L, l.1 + 1 < j') :
    (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 < j').Nonempty :=
  let ⟨l, hl⟩ := h
  ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩

/-- Minimum prefix relative perturbation `ε̂_{j'} = min_{l + 1 < j'} ε_l` for `2 ≤ j'`
(`\label{eq:statementwithjprime}`, `theory.tex:81`). -/
noncomputable def minPrefixEps {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ)
    (h : ∃ l : Fin L, l.1 + 1 < j') : ℝ :=
  (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 < j').inf' (prefixEps_nonempty h) eps

lemma minPrefixEps_def {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ)
    (h : ∃ l : Fin L, l.1 + 1 < j') :
    minPrefixEps eps j' h =
      (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 < j').inf' (prefixEps_nonempty h) eps := by
  unfold minPrefixEps; rfl

/-- Reciprocal `ε̂_{j'}⁻¹` of the minimum prefix relative perturbation, returning `0` when
`j' ≤ 1` (`theory.tex:79–81`). -/
noncomputable def minPrefixEpsInv {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ) : ℝ :=
  if h : ∃ l : Fin L, l.1 + 1 < j' then (minPrefixEps eps j' h)⁻¹ else 0

lemma minPrefixEpsInv_def {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ) :
    minPrefixEpsInv eps j' =
      if h : ∃ l : Fin L, l.1 + 1 < j' then (minPrefixEps eps j' h)⁻¹ else 0 := by
  unfold minPrefixEpsInv; rfl

@[simp]
lemma minPrefixEpsInv_one {L : ℕ} (eps : Fin L → ℝ) :
    minPrefixEpsInv eps 1 = 0 := by
  rw [minPrefixEpsInv_def]
  have hne : ¬ ∃ l : Fin L, l.1 + 1 < 1 := fun ⟨l, hl⟩ ↦ by omega
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hne

lemma minPrefixEpsInv_of_two_le {L : ℕ} (eps : Fin L → ℝ) {j' : ℕ}
    (h : ∃ l : Fin L, l.1 + 1 < j') :
    minPrefixEpsInv eps j' = (minPrefixEps eps j' h)⁻¹ := by
  rw [minPrefixEpsInv_def]
  split_ifs
  rfl

private lemma inv_eps_le_minPrefixEpsInv {L : ℕ} (eps : Fin L → ℝ)
    (heps : ∀ l : Fin L, 0 < eps l) {j' : ℕ} (l : Fin L) (hl : l.1 + 1 < j') :
    (eps l)⁻¹ ≤ minPrefixEpsInv eps j' := by
  have hex : ∃ r : Fin L, r.1 + 1 < j' := ⟨l, hl⟩
  rw [minPrefixEpsInv_of_two_le eps hex, minPrefixEps_def]
  set s := Finset.univ.filter fun r : Fin L ↦ r.1 + 1 < j'
  have hl_mem : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  have hmin_pos : 0 < s.inf' (prefixEps_nonempty hex) eps :=
    (Finset.lt_inf'_iff (prefixEps_nonempty hex)).mpr fun r _ ↦ heps r
  exact (inv_le_inv₀ (heps l) hmin_pos).mpr (Finset.inf'_le eps hl_mem)

private lemma two_le_sum_dims_of_hasPosDims (Φ : ANN) (hpos : Φ.HasPosDims) :
    2 ≤ Φ.dims.sum := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single L =>
    have hpos' : (ANN.single L).HasPosDims := hpos
    rw [ANN.hasPosDims_single] at hpos'
    simp only [ANN.dims_mk, ANNChain.dims_single, List.sum_cons, List.sum_nil, add_zero]
    omega
  | cons head tail =>
    have hlen_tail := tail.one_le_length
    have h3 := ANN.three_le_sum_dims ⟨m, n, ANNChain.cons head tail⟩
      (by change 2 ≤ tail.length + 1; omega) hpos
    omega

/-- Bochner integrability of the single-step perturbed gradient descent affine piece count on
`StepSampleSpace Φ`. -/
theorem integrable_affinePieceCount_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) :
    Integrable (fun ω : StepSampleSpace Φ ↦
      (affinePieceCount
        ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
          castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)) (stepMeasure Φ) := by
  have hmeas : AEStronglyMeasurable (fun ω : StepSampleSpace Φ ↦
      (affinePieceCount
        ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
          castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)) (stepMeasure Φ) :=
    (measurable_affinePieceCount_gdUpdateStep Φ ell X Y lam eps γ hpos hout).aestronglyMeasurable
  let C : ℝ := ((2 * Φ.dims.sum) ^ (Φ.length - 1) : ℕ)
  refine integrable_of_le_of_le (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun _ ↦ C) hmeas
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
    (integrable_const 0) (integrable_const C)
  dsimp only [C]
  exact_mod_cast affinePieceCount_gdUpdateStep_le_one Φ ell X Y lam eps γ ω hpos hout

private lemma eq_zero_of_exactBiasUpdate_eq_zero (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν c₀ : ℝ) (γ : LineSegment Φ.inDim) (hγ : γ.set ⊆ Dom)
    (ω : StepSampleSpace Φ)
    (hA : AssumptionA Φ ell X Y lam eps Dom ν c₀ (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k = 0) :
    neuronNonAffineSet Φ ell X Y lam eps γ ω j k \
      prevLayerNonAffineSet Φ ell X Y lam eps γ ω j = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ⟨ht, _⟩
  rw [neuronNonAffineSet_def, mem_nonAffineSet_iff, notLocallyAffineOn_iff] at ht
  have hnonpos : ∀ s ∈ Set.Icc 0 γ.len,
      updatedPreactLine Φ ell X Y lam eps γ ω j k s ≤ 0 := fun s hs ↦ by
    rw [updatedPreactLine_def]
    exact hA.2 j k hu (γ.eval s) (hγ ((γ.mem_set_iff _).mpr ⟨s, hs, rfl⟩))
  have hzero_on : Set.EqOn
      (fun s ↦ relu (updatedPreactLine Φ ell X Y lam eps γ ω j k s))
      (0 : ℝ →ᵃ[ℝ] ℝ) (Set.Icc 0 γ.len) := fun s hs ↦
    relu_eq_zero_of_nonpos (hnonpos s hs)
  exact ht.2 ⟨1, zero_lt_one, (isAffineOn_affineMap (0 : ℝ →ᵃ[ℝ] ℝ) _).congr
    (hzero_on.symm.mono Set.inter_subset_left)⟩

/-- Theorem 3.4 (`\label{thm:upperBoundOnPieces}`,
`theory.tex:73–82`): upper bound on the expected number of affine pieces of `R(Φ̂^ε)` along a line
segment `γ ⊆ Dom` for every split depth `1 ≤ j' ≤ Φ.length`. -/
theorem thm_upperBoundOnPieces (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν c₀ : ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) (hlam : 0 < lam)
    (heps : ∀ l : Fin Φ.length, 0 < eps l) (_hν : 0 < ν) (_hc₀ : 0 < c₀)
    (hγ : γ.set ⊆ Dom)
    (hA : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionA Φ ell X Y lam eps Dom ν c₀ (stepBiasNoise ω) (stepWeightNoise ω))
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    {j' : ℕ} (hj'₁ : 1 ≤ j') (hj'₂ : j' ≤ Φ.length) :
    ∫ ω, (affinePieceCount
      ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
        γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ∂(stepMeasure Φ) ≤
      (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
        (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
      (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
  have hint_main := integrable_affinePieceCount_gdUpdateStep Φ ell X Y lam eps γ hpos hout
  rcases eq_or_lt_of_le hj'₁ with rfl | hj'2
  · simp only [Nat.cast_one, minPrefixEpsInv_one, mul_zero, zero_mul, add_zero, one_mul]
    have hpt : ∀ ω : StepSampleSpace Φ,
        (affinePieceCount
          ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
            castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ≤
        (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - 1) := fun ω ↦ by
      exact_mod_cast affinePieceCount_gdUpdateStep_le_one Φ ell X Y lam eps γ ω hpos hout
    calc ∫ ω, (affinePieceCount
          ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
            castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ∂(stepMeasure Φ)
        ≤ ∫ _ : StepSampleSpace Φ,
            (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - 1) ∂(stepMeasure Φ) :=
          integral_mono hint_main (integrable_const _) hpt
      _ = (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - 1) := by simp
  · have hL2 : 2 ≤ Φ.length := by omega
    have hN3 : 3 ≤ Φ.dims.sum := ANN.three_le_sum_dims Φ hL2 hpos
    let f : (Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1))) → StepSampleSpace Φ → ℝ :=
      fun ⟨j, k⟩ ω ↦ ((neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard : ℝ)
    have hf_meas : ∀ p, AEStronglyMeasurable (f p) (stepMeasure Φ) := fun ⟨j, k⟩ ↦
      (measurable_ncard_neuronNonAffineSet_diff_prevLayer
        Φ ell X Y lam eps γ ⟨j.1, by omega⟩ k).aestronglyMeasurable
    have hf_int : ∀ p, Integrable (f p) (stepMeasure Φ) := fun ⟨j, k⟩ ↦ by
      let K : ℝ := ((Φ.dims.sum ^ (j.1 + 1) : ℕ) : ℝ)
      refine integrable_of_le_of_le (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun _ ↦ K)
        (hf_meas ⟨j, k⟩) (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
        (Filter.Eventually.of_forall fun ω ↦ ?_) (integrable_const 0) (integrable_const K)
      set Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
      have hΨpos : Ψ.HasPosDims := (hasPosDims_gdUpdateStep Φ ell X Y lam eps _ _).mpr hpos
      have hj1 : 1 ≤ j.1 + 1 := by omega
      have hj2 : j.1 + 1 ≤ Ψ.length := by rw [length_gdUpdateStep]; omega
      let Γ : ℝ →ᵃ[ℝ] (Fin Ψ.inDim → ℝ) :=
        (castVecAffine (inDim_gdUpdateStep Φ ell X Y lam eps _ _).symm).comp γ.coordAffineMap
      have hpref := ANN.ncard_nonAffineSet_relu_prefix_le_sum_dims_pow Ψ hΨpos Γ 0 γ.len hj1 hj2
      rw [dims_gdUpdateStep] at hpref
      let G : Fin (Ψ.dimAt (j.1 + 1)) → ℝ → ℝ := fun r t ↦
        relu ((Ψ.prefix (j.1 + 1)).realizeAt relu
          (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ t) r)
      have hG_eq : (fun t ↦ multidimAct relu ((Ψ.prefix (j.1 + 1)).realizeAt relu
          (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ t))) =
          fun t r ↦ G r t := rfl
      have hbi := nonAffineSet_pi_eq_biUnion G (Set.Icc 0 γ.len)
      have hsub : neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k ⊆
          nonAffineSet (fun t r ↦ G r t) (Set.Icc 0 γ.len) := by
        rw [hbi]
        have hk_mem : neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k =
            nonAffineSet (G (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps _ _ (j.1 + 1)).symm))
              (Set.Icc 0 γ.len) := by
          rw [neuronNonAffineSet_def]
          rfl
        rw [hk_mem]
        exact Set.subset_iUnion (fun r ↦ nonAffineSet (G r) (Set.Icc 0 γ.len)) _
      have hfin_G : (nonAffineSet (fun t r ↦ G r t) (Set.Icc 0 γ.len)).Finite := by
        rw [hbi]
        refine Set.finite_iUnion fun r ↦ ?_
        have hcont_r : ContinuousOn (fun t ↦ (Ψ.prefix (j.1 + 1)).realizeAt relu
            (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ t) r)
            (Set.Icc 0 γ.len) :=
          (continuous_apply r).continuousOn.comp
            ((ANN.continuous_realizeAt (Ψ.prefix (j.1 + 1)) continuous_relu _
              (ANN.outDim_prefix Ψ hj1 hj2)).continuousOn.comp
              (continuous_castVec _ |>.comp ((PiLp.continuous_ofLp 2 _).comp
                γ.lipschitzWith_eval.continuous)).continuousOn (Set.mapsTo_univ _ _))
            (Set.mapsTo_univ _ _)
        have hfin_r : (nonAffineSet (fun t ↦ (Ψ.prefix (j.1 + 1)).realizeAt relu
            (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ t) r)
            (Set.Icc 0 γ.len)).Finite := by
          refine (ANN.finite_nonAffineSet_prefix_realize Ψ Γ 0 γ.len hj1 hj2).subset fun s hs ↦ ?_
          rw [nonAffineSet_pi_eq_biUnion _ (Set.Icc 0 γ.len)]
          exact Set.mem_iUnion.mpr ⟨r, hs⟩
        have hdiff := (ncard_nonAffineSet_relu_comp_diff_le (θ :=
          0) hcont_r hfin_r Set.Subset.rfl).1
        simpa only [G, add_zero] using (hdiff.union hfin_r).subset (Set.subset_sdiff_union _ _)
      have hle_nat : (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
          prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard ≤
          Φ.dims.sum ^ (j.1 + 1) :=
        (Set.ncard_le_ncard Set.sdiff_subset (finite_neuronNonAffineSet ω ⟨j.1, by omega⟩ k)).trans
          ((Set.ncard_le_ncard hsub hfin_G).trans (hG_eq ▸ hpref))
      dsimp only [f, K]
      exact_mod_cast hle_nat
    let S : StepSampleSpace Φ → ℝ :=
      fun ω ↦ (1 + ∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)), f p ω) *
        (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j')
    have hS_int : Integrable S (stepMeasure Φ) := by
      have hsum_int : Integrable
          (fun ω ↦ ∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)), f p ω)
          (stepMeasure Φ) :=
        integrable_finsetSum Finset.univ fun p _ ↦ hf_int p
      exact ((integrable_const (1 : ℝ)).add hsum_int).mul_const _
    have hpt_le : ∀ ω : StepSampleSpace Φ,
        (affinePieceCount
          ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
            castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ≤ S ω := fun ω ↦ by
      have hdet := affinePieceCount_gdUpdateStep_le Φ ell X Y lam eps γ ω hpos hout hj'₁ hj'₂
      have hdetR : (affinePieceCount
          ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
            castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ≤
          ((1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
            (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
              prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard) *
            (2 * Φ.dims.sum) ^ (Φ.length - j') : ℕ) := by
        exact_mod_cast hdet
      have hcast_eq : (((1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
          (neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩ k \
            prevLayerNonAffineSet Φ ell X Y lam eps γ ω ⟨j.1, by omega⟩).ncard) *
          (2 * Φ.dims.sum) ^ (Φ.length - j') : ℕ) : ℝ) = S ω := by
        dsimp [S, f]
        push_cast
        rw [Fintype.sum_sigma]
      exact hdetR.trans_eq hcast_eq
    have h_int_le : ∫ ω, (affinePieceCount
        ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
          castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ) ∂(stepMeasure Φ) ≤
        (1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
          ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ)) *
        (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
      have hint_eq : ∫ ω, S ω ∂(stepMeasure Φ) =
          (1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
            ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ)) *
          (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
        have hsum_int : Integrable
            (fun ω ↦ ∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)), f p ω)
            (stepMeasure Φ) :=
          integrable_finsetSum Finset.univ fun p _ ↦ hf_int p
        have h1_eq : ∫ _ : StepSampleSpace Φ, (1 : ℝ) ∂(stepMeasure Φ) = 1 := by
          simp
        calc ∫ ω, S ω ∂(stepMeasure Φ)
            = (∫ ω, (1 + ∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)), f p ω)
                ∂(stepMeasure Φ)) * (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') :=
              integral_mul_const _ _
          _ = ((∫ _ : StepSampleSpace Φ, (1 : ℝ) ∂(stepMeasure Φ)) +
                ∫ ω, (∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)), f p ω)
                ∂(stepMeasure Φ)) * (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
              rw [integral_add (integrable_const 1) hsum_int]
          _ = (1 + ∑ p : Σ j : Fin (j' - 1), Fin (Φ.dimAt (j.1 + 1)),
                ∫ ω, f p ω ∂(stepMeasure Φ)) * (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
              rw [h1_eq, integral_finsetSum Finset.univ fun p _ ↦ hf_int p]
          _ = (1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
                ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ)) *
              (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
              rw [Fintype.sum_sigma]
      exact (integral_mono hint_main hS_int hpt_le).trans_eq hint_eq
    have hterm_le : ∀ (j : Fin (j' - 1)) (k : Fin (Φ.dimAt (j.1 + 1))),
        ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ) ≤
          2 * γ.len * lam⁻¹ * (j' : ℝ) * minPrefixEpsInv eps j' * Real.log (Φ.dims.sum : ℝ) *
            dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| := by
      intro j k
      let j₀ : Fin (Φ.length - 1) := ⟨j.1, by omega⟩
      by_cases hu : exactBiasUpdate Φ ell X Y (j₀ + 1) k = 0
      · have hzero_ae : f ⟨j, k⟩ =ᵐ[stepMeasure Φ] (0 : StepSampleSpace Φ → ℝ) := by
          filter_upwards [hA] with ω hAω
          have hemp := eq_zero_of_exactBiasUpdate_eq_zero Φ ell X Y lam eps Dom ν c₀ γ hγ
            ω hAω j₀ k hu
          change ((neuronNonAffineSet Φ ell X Y lam eps γ ω j₀ k \
            prevLayerNonAffineSet Φ ell X Y lam eps γ ω j₀).ncard : ℝ) = 0
          rw [hemp, Set.ncard_empty, Nat.cast_zero]
        have hu' : exactBiasUpdate Φ ell X Y (j.1 + 1) k = 0 := hu
        rw [integral_congr_ae hzero_ae, Pi.zero_def, integral_zero, hu', abs_zero, dagger_zero,
          mul_zero]
      · have hexp := prop_gd_expectation_prevLayer hL2 hpos hout hlam heps hγ hB j₀ k hu
        have hlog_eq : Real.log ((Φ.dims.sum : ℝ) ^ (j₀.1 + 2)) =
            ((j₀.1 + 2 : ℕ) : ℝ) * Real.log (Φ.dims.sum : ℝ) :=
          Real.log_pow (Φ.dims.sum : ℝ) (j₀.1 + 2)
        have hj_lt : j.1 < j' - 1 := j.isLt
        have hj_le : ((j₀.1 + 2 : ℕ) : ℝ) ≤ (j' : ℝ) := by
          exact_mod_cast (by dsimp [j₀]; omega : j₀.1 + 2 ≤ j')
        have heps_le : (eps ⟨j₀.1, by omega⟩)⁻¹ ≤ minPrefixEpsInv eps j' :=
          inv_eps_le_minPrefixEpsInv eps heps ⟨j₀.1, by omega⟩ (by dsimp [j₀]; omega)
        have hdag : |exactBiasUpdate Φ ell X Y (j₀ + 1) k|⁻¹ =
            dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| := by
          exact (dagger_abs _).symm
        have hnonneg_c : 0 ≤ 2 * γ.len * lam⁻¹ *
            dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| * Real.log (Φ.dims.sum : ℝ) := by
          have := γ.len_pos.le
          have := dagger_nonneg |exactBiasUpdate Φ ell X Y (j.1 + 1) k|
          have : 0 ≤ Real.log (Φ.dims.sum : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Φ.dims.sum))
          positivity
        have heps_nonneg : 0 ≤ (eps ⟨j₀.1, by omega⟩)⁻¹ :=
          inv_nonneg.mpr (heps ⟨j₀.1, by omega⟩).le
        have h1 : (2 * γ.len / (lam * eps ⟨j₀.1, by omega⟩)) *
            |exactBiasUpdate Φ ell X Y (j₀ + 1) k|⁻¹ *
            Real.log ((Φ.dims.sum : ℝ) ^ (j₀.1 + 2)) =
            ((j₀.1 + 2 : ℕ) : ℝ) * (eps ⟨j₀.1, by omega⟩)⁻¹ *
              (2 * γ.len * lam⁻¹ * dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| *
                Real.log (Φ.dims.sum : ℝ)) := by
          rw [hlog_eq, hdag]
          ring
        have h2 : ((j₀.1 + 2 : ℕ) : ℝ) * (eps ⟨j₀.1, by omega⟩)⁻¹ ≤
            (j' : ℝ) * minPrefixEpsInv eps j' :=
          mul_le_mul hj_le heps_le heps_nonneg (by positivity)
        have h3 : ((j₀.1 + 2 : ℕ) : ℝ) * (eps ⟨j₀.1, by omega⟩)⁻¹ *
            (2 * γ.len * lam⁻¹ * dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| *
              Real.log (Φ.dims.sum : ℝ)) ≤
            (j' : ℝ) * minPrefixEpsInv eps j' *
              (2 * γ.len * lam⁻¹ * dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| *
                Real.log (Φ.dims.sum : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hnonneg_c
        have h4 : (j' : ℝ) * minPrefixEpsInv eps j' *
            (2 * γ.len * lam⁻¹ * dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| *
              Real.log (Φ.dims.sum : ℝ)) =
            2 * γ.len * lam⁻¹ * (j' : ℝ) * minPrefixEpsInv eps j' *
              Real.log (Φ.dims.sum : ℝ) *
              dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| := by ring
        exact hexp.trans (h1 ▸ (h3.trans_eq h4))
    obtain ⟨ω₀, hA₀⟩ := Filter.Eventually.exists hA
    have hdag_sum_le : ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
        dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| ≤ (Φ.dims.sum : ℝ) ^ ν * c₀ := by
      let g : Fin (Φ.length - 1) → ℝ := fun j ↦
        ∑ k : Fin (Φ.dimAt (j.1 + 1)), dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k|
      have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦
        Finset.sum_nonneg fun k _ ↦ dagger_nonneg _
      have hsub_sum : ∑ j : Fin (j' - 1), g ⟨j.1, by omega⟩ ≤
          ∑ j : Fin (Φ.length - 1), g j := by
        let emb : Fin (j' - 1) ↪ Fin (Φ.length - 1) :=
          ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
        have hmap : ∑ j : Fin (j' - 1), g (emb j) =
            ∑ j ∈ Finset.univ.map emb, g j :=
          (Finset.sum_map Finset.univ emb g).symm
        exact hmap ▸ Finset.sum_le_univ_sum_of_nonneg hg_nonneg
      exact hsub_sum.trans hA₀.1
    have hsum_inner : ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
        ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ) ≤
        (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
          (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ) := by
      let C₁ : ℝ :=
        2 * γ.len * lam⁻¹ * (j' : ℝ) * minPrefixEpsInv eps j' * Real.log (Φ.dims.sum : ℝ)
      have hC₁_nonneg : 0 ≤ C₁ := by
        have := γ.len_pos.le
        have hlog_nonneg : 0 ≤ Real.log (Φ.dims.sum : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Φ.dims.sum))
        have hmin_nonneg : 0 ≤ minPrefixEpsInv eps j' := by
          rw [minPrefixEpsInv_def]
          split_ifs with hex
          · rw [minPrefixEps_def]
            exact inv_nonneg.mpr ((Finset.le_inf'_iff (prefixEps_nonempty hex) eps).mpr
              fun r _ ↦ (heps r).le)
          · exact le_rfl
        positivity
      calc ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
            ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ)
          ≤ ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
              C₁ * dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_le j k
        _ = C₁ * ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
              dagger |exactBiasUpdate Φ ell X Y (j.1 + 1) k| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ C₁ * ((Φ.dims.sum : ℝ) ^ ν * c₀) :=
            mul_le_mul_of_nonneg_left hdag_sum_le hC₁_nonneg
        _ = (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
              (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ) := by
            dsimp [C₁]; ring
    have hpow_nonneg : 0 ≤ (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by positivity
    have hadd_le : 1 + ∑ j : Fin (j' - 1), ∑ k : Fin (Φ.dimAt (j.1 + 1)),
          ∫ ω, f ⟨j, k⟩ ω ∂(stepMeasure Φ) ≤
        1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
          (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ) := by
      linarith [hsum_inner]
    exact h_int_le.trans (mul_le_mul_of_nonneg_right hadd_le hpow_nonneg)

/-- Minimum of the Theorem 3.4 bound over split depths `1 ≤ j' ≤ Φ.length`
(`\label{eq:theGoldenEquation}`, `theory.tex:101`). -/
noncomputable def goldenBound (Φ : ANN) (γ : LineSegment Φ.inDim) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) : ℝ :=
  (Finset.Icc 1 Φ.length).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Φ.one_le_length⟩⟩
    fun j' ↦
      (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
        (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
      (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j')

lemma goldenBound_def (Φ : ANN) (γ : LineSegment Φ.inDim) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) :
    goldenBound Φ γ lam eps ν c₀ =
      (Finset.Icc 1 Φ.length).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Φ.one_le_length⟩⟩
        fun j' ↦
          (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
            (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
          (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
  unfold goldenBound; rfl

/-- Equation (10) (`\label{eq:theGoldenEquation}`, `theory.tex:99–102`): by Theorem 3.4 and
Markov's inequality, the probability that `R(Φ̂^ε)` has at least `2 * goldenBound ...` affine pieces
along `γ` is at most `1 / 2`. -/
theorem goldenEquation (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν c₀ : ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1) (hlam : 0 < lam)
    (heps : ∀ l : Fin Φ.length, 0 < eps l) (hν : 0 < ν) (hc₀ : 0 < c₀)
    (hγ : γ.set ⊆ Dom)
    (hA : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionA Φ ell X Y lam eps Dom ν c₀ (stepBiasNoise ω) (stepWeightNoise ω))
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω)) :
    stepMeasure Φ {ω : StepSampleSpace Φ |
      2 * goldenBound Φ γ lam eps ν c₀ ≤
        (affinePieceCount
          ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
            castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} ≤ (1 / 2 : ENNReal) := by
  let S : Finset ℕ := Finset.Icc 1 Φ.length
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Φ.one_le_length⟩⟩
  let g : ℕ → ℝ := fun j' ↦
    (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
      (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
    (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j')
  obtain ⟨j', hj'_mem, hj'_min⟩ := Finset.exists_min_image S g hS_ne
  have hj'₁ : 1 ≤ j' := (Finset.mem_Icc.mp hj'_mem).1
  have hj'₂ : j' ≤ Φ.length := (Finset.mem_Icc.mp hj'_mem).2
  have hgb_eq : goldenBound Φ γ lam eps ν c₀ = g j' := by
    rw [goldenBound_def]
    exact le_antisymm (Finset.inf'_le g hj'_mem)
      ((Finset.le_inf'_iff hS_ne g).mpr fun k hk ↦ hj'_min k hk)
  have hN2 : 2 ≤ Φ.dims.sum := two_le_sum_dims_of_hasPosDims Φ hpos
  have hlog_pos : 0 < Real.log (Φ.dims.sum : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Φ.dims.sum))
  have hmin_nonneg : 0 ≤ minPrefixEpsInv eps j' := by
    rw [minPrefixEpsInv_def]
    split_ifs with hex
    · rw [minPrefixEps_def]
      exact inv_nonneg.mpr ((Finset.le_inf'_iff (prefixEps_nonempty hex) eps).mpr
        fun r _ ↦ (heps r).le)
    · exact le_rfl
  have hgb_pos : 0 < goldenBound Φ γ lam eps ν c₀ := by
    rw [hgb_eq]
    have h1 : 0 < 1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
        (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ) := by
      have := γ.len_pos.le
      have : (0 : ℝ) < (Φ.dims.sum : ℝ) := by exact_mod_cast (by omega : 0 < Φ.dims.sum)
      positivity
    have h2 : 0 < (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
      have : (0 : ℝ) < (Φ.dims.sum : ℝ) := by exact_mod_cast (by omega : 0 < Φ.dims.sum)
      positivity
    exact mul_pos h1 h2
  let F : StepSampleSpace Φ → ℝ := fun ω ↦
    (affinePieceCount
      ((gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)).realize relu ∘
        castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) ∘
        γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)
  have hF_nonneg : 0 ≤ᵐ[stepMeasure Φ] F :=
    Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _
  have hF_int : Integrable F (stepMeasure Φ) :=
    integrable_affinePieceCount_gdUpdateStep Φ ell X Y lam eps γ hpos hout
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hF_nonneg hF_int
    (2 * goldenBound Φ γ lam eps ν c₀)
  have hthm := thm_upperBoundOnPieces Φ ell X Y lam eps Dom ν c₀ γ
    hpos hout hlam heps hν hc₀ hγ hA hB hj'₁ hj'₂
  change ∫ ω, F ω ∂(stepMeasure Φ) ≤ g j' at hthm
  rw [← hgb_eq] at hthm
  have hreal_le : (stepMeasure Φ).real {ω | 2 * goldenBound Φ γ lam eps ν c₀ ≤ F ω} ≤ 1 / 2 := by
    have hmul : (2 * goldenBound Φ γ lam eps ν c₀) *
        (stepMeasure Φ).real {ω | 2 * goldenBound Φ γ lam eps ν c₀ ≤ F ω} ≤
        goldenBound Φ γ lam eps ν c₀ := hmarkov.trans hthm
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * goldenBound Φ γ lam eps ν c₀)).mpr hmul
    have hhalf : goldenBound Φ γ lam eps ν c₀ / (2 * goldenBound Φ γ lam eps ν c₀) = 1 / 2 := by
      have hne : goldenBound Φ γ lam eps ν c₀ ≠ 0 := hgb_pos.ne'
      field_simp
    exact hdiv.trans_eq hhalf
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  calc stepMeasure Φ {ω | 2 * goldenBound Φ γ lam eps ν c₀ ≤ F ω}
      = ENNReal.ofReal ((stepMeasure Φ).real {ω | 2 * goldenBound Φ γ lam eps ν c₀ ≤ F ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hreal_le
    _ = (1 / 2 : ENNReal) := h12

end MainSingleStepTheorems

end Papers.arxiv_2210_00805
