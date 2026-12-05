module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2201_05250.InverseLearning

import PaperLib.Optimization.VariationalStability.InteriorConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inverse Problems in Machine Learning: Weak Consistency and ReLU/Softplus Networks

Completes Section 5 (and the Softplus/ReLU smoothing analysis from Section 3) of Johannes O.
Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`).

## Source correspondence
Read against `Royset_consistency_approx_rev.tex`:
- Section 5 (lines 766–768): `weightedSqLoss`, `convexOn_weightedSqLoss`,
  `tendstoGamma_weightedSqLoss`.
- Section 5 (Proposition 5.1 `\ref{eqn:InverseProp}`, lines 790–836): `IsActivationSubdiffStable`,
  `isWeaklyConsistentApprox_lifted_inverseLearning`.
- Section 3 & Section 5 (Example 3.1 `\ref{eGoal}`, lines 438–455, 774, 839–840): `reluActivation`,
  `softplusActivation`, `softplusActivation_sub_reluActivation_bounds`,
  `isActivationSubdiffStable_softplus_relu`, `isWeaklyConsistentApprox_softplus_relu_networks`,
  `exists_nontrivial_softplus_relu_inverseLearning`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2201_05250
open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Scalar Activation Subdifferential Stability and Weak Consistency -/

section ActivationStability
/-- Scalar activation subdifferential stability along `γSeq → γ` and subgradients `αSeq ν`. -/
def IsActivationSubdiffStable (gSeq : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ⦃γSeq : ℕ → ℝ⦄ ⦃γ : ℝ⦄ ⦃αSeq : ℕ → ℝ⦄, Tendsto γSeq atTop (𝓝 γ) →
    (∀ ν, αSeq ν ∈ innerLimitingSubdiff (fun t : ℝ ↦ (gSeq ν t : EReal)) (γSeq ν)) →
    Tendsto (fun ν ↦ gSeq ν (γSeq ν)) atTop (𝓝 (g γ)) ∧ Bornology.IsBounded (Set.range αSeq) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄ ⦃αBar : ℝ⦄, StrictMono ψ → Tendsto (fun m ↦ αSeq (ψ m)) atTop (𝓝 αBar) →
        αBar ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) γ
@[simp, grind =] theorem isActivationSubdiffStable_iff {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ} :
    IsActivationSubdiffStable gSeq g ↔
      ∀ ⦃γSeq : ℕ → ℝ⦄ ⦃γ : ℝ⦄ ⦃αSeq : ℕ → ℝ⦄, Tendsto γSeq atTop (𝓝 γ) →
        (∀ ν, αSeq ν ∈ innerLimitingSubdiff (fun t : ℝ ↦ (gSeq ν t : EReal)) (γSeq ν)) →
        Tendsto (fun ν ↦ gSeq ν (γSeq ν)) atTop (𝓝 (g γ)) ∧ Bornology.IsBounded (Set.range αSeq) ∧
          ∀ ⦃ψ : ℕ → ℕ⦄ ⦃αBar : ℝ⦄, StrictMono ψ → Tendsto (fun m ↦ αSeq (ψ m)) atTop (𝓝 αBar) →
            αBar ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) γ := Iff.rfl

private lemma IsActivationSubdiffStable.subseq_all {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hstab : IsActivationSubdiffStable gSeq g) (hlip : ∀ ν, LocallyLipschitz (gSeq ν))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {uSeq : ℕ → ℝ} {γ : ℝ} (hu : Tendsto uSeq atTop (𝓝 γ))
    {βSeq : ℕ → ℝ}
    (hβ : ∀ m, βSeq m ∈ innerLimitingSubdiff (fun t : ℝ ↦ (gSeq (φ m) t : EReal)) (uSeq m)) :
    Tendsto (fun m ↦ gSeq (φ m) (uSeq m)) atTop (𝓝 (g γ)) ∧ Bornology.IsBounded (Set.range βSeq) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄ ⦃αBar : ℝ⦄, StrictMono ψ → Tendsto (fun l ↦ βSeq (ψ l)) atTop (𝓝 αBar) →
        αBar ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) γ := by
  classical
  choose αDef hαDef using fun ν ↦ nonempty_innerLimitingSubdiff_of_locallyLipschitz (hlip ν) γ
  let inv : ℕ → ℕ := fun ν ↦ if h : ∃ m, φ m = ν then Classical.choose h else 0
  let γFull : ℕ → ℝ := fun ν ↦ if ∃ m, φ m = ν then uSeq (inv ν) else γ
  let αFull : ℕ → ℝ := fun ν ↦ if ∃ m, φ m = ν then βSeq (inv ν) else αDef ν
  have hsub (m : ℕ) : γFull (φ m) = uSeq m ∧ αFull (φ m) = βSeq m := by
    have hex : ∃ m', φ m' = φ m := ⟨m, rfl⟩
    simp [γFull, αFull, inv, hex, hφ.injective (Classical.choose_spec hex)]
  have hγ_lim : Tendsto γFull atTop (𝓝 γ) := fun U hU ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hu hU)
    refine eventually_atTop.2 ⟨φ M, fun ν hν ↦ ?_⟩; by_cases hex : ∃ m, φ m = ν
    · obtain ⟨m₀, rfl⟩ := hex; rw [(hsub m₀).1]; exact hM m₀ (hφ.le_iff_le.1 hν)
    · simp only [γFull, hex, ↓reduceIte]; exact mem_of_mem_nhds hU
  obtain ⟨hval, hbd, hcl⟩ := @hstab γFull γ αFull hγ_lim fun ν ↦ by
    by_cases hex : ∃ m, φ m = ν
    · obtain ⟨m₀, rfl⟩ := hex; rw [(hsub m₀).1, (hsub m₀).2]; exact hβ m₀
    · simp only [αFull, γFull, hex, ↓reduceIte]; exact hαDef ν
  exact ⟨(hval.comp hφ.tendsto_atTop).congr fun m ↦ by dsimp; rw [(hsub m).1],
    hbd.subset (by rintro _ ⟨m, rfl⟩; exact ⟨φ m, (hsub m).2⟩), fun ψ αBar hψ hlim ↦
      hcl (hφ.comp hψ) (hlim.congr fun l ↦ by dsimp; rw [(hsub _).2])⟩

private lemma IsActivationSubdiffStable.tendsto_apply_subseq {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hstab : IsActivationSubdiffStable gSeq g) (hlip : ∀ ν, LocallyLipschitz (gSeq ν))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {uSeq : ℕ → ℝ} {γ : ℝ} (hu : Tendsto uSeq atTop (𝓝 γ)) :
    Tendsto (fun m ↦ gSeq (φ m) (uSeq m)) atTop (𝓝 (g γ)) := by
  choose β hβ using fun m ↦ nonempty_innerLimitingSubdiff_of_locallyLipschitz (hlip (φ m)) (uSeq m)
  exact (hstab.subseq_all hlip hφ hu hβ).1

variable {s q : ℕ} {nDim : Fin (q + 1) → ℕ}
private lemma tendsto_euclidean {n : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ j, Tendsto (fun m ↦ (f m).ofLp j) atTop (𝓝 (v.ofLp j))) : Tendsto f atTop (𝓝 v) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto v.ofLp).comp (tendsto_pi_nhds.2 h)
private lemma inner_splitHead_add_splitTail {m₀ m₁ : ℕ} (g w : EuclideanSpace ℝ (Fin (m₀ + m₁))) :
    ⟪g, w⟫_ℝ = ⟪splitHead g, splitHead w⟫_ℝ + ⟪splitTail g, splitTail w⟫_ℝ := by
  simp only [PiLp.inner_apply]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; rfl
private lemma splitHead_sub {m₀ m₁ : ℕ} (a b : EuclideanSpace ℝ (Fin (m₀ + m₁))) :
    splitHead (a - b) = splitHead a - splitHead b := by ext; rfl
private lemma splitTail_sub {m₀ m₁ : ℕ} (a b : EuclideanSpace ℝ (Fin (m₀ + m₁))) :
    splitTail (a - b) = splitTail a - splitTail b := by ext; rfl
private lemma mem_innerLimitingSubdiff_liftedOuter_iff
    {hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ} (hh : ConvexOn ℝ Set.univ hHat)
    {z g : LiftedTargetSpace s q nDim} :
    g ∈ innerLimitingSubdiff (liftedOuter s q nDim hHat) z ↔ splitTail z = 0 ∧
      ∀ z₀', hHat (splitHead z) + ⟪splitHead g, z₀' - splitHead z⟫_ℝ ≤ hHat z₀' := by
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_liftedOuter hh)]
  have htop_iff : liftedOuter s q nDim hHat z ≠ ⊤ ↔ splitTail z = 0 := by
    by_cases h0 : splitTail z = 0 <;>
      simp [liftedOuter_apply, h0, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [htop_iff]; refine and_congr_right fun hz0 ↦ ?_
  have heval {w : LiftedTargetSpace s q nDim} (hw : splitTail w = 0) :
      (liftedOuter s q nDim hHat z + (⟪g, w - z⟫_ℝ : EReal) ≤ liftedOuter s q nDim hHat w) ↔
        hHat (splitHead z) + ⟪splitHead g, splitHead w - splitHead z⟫_ℝ ≤ hHat (splitHead w) := by
    rw [liftedOuter_apply, hz0, liftedOuter_apply, hw, charIndicator_of_mem rfl, add_zero, add_zero,
      inner_splitHead_add_splitTail, splitTail_sub, hw, hz0, sub_self, inner_zero_right, add_zero,
      splitHead_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ⟨fun hall z₀' ↦ ?_, fun hall z' ↦ ?_⟩
  · let z' : LiftedTargetSpace s q nDim := WithLp.toLp 2 fun idx ↦
      match finSumFinEquiv.symm idx with | .inl p => z₀'.ofLp p | .inr _ => 0
    have hhead : splitHead z' = z₀' := by ext p; simp [z']
    simpa only [hhead] using (heval (by ext p; simp [z'] : splitTail z' = 0)).1 (hall z')
  · by_cases hz' : splitTail z' = 0
    · exact (heval hz').2 (hall (splitHead z'))
    · simp [liftedOuter_apply, hz', EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
private lemma tendsto_matrix_entry {ι κ : Type*} {M : ℕ → Matrix ι κ ℝ} {M₀ : Matrix ι κ ℝ}
    (h : Tendsto M atTop (𝓝 M₀)) (j : ι) (l : κ) : Tendsto (fun m ↦ M m j l) atTop (𝓝 (M₀ j l)) :=
  (((continuous_apply l).comp (continuous_apply j : Continuous fun A : Matrix ι κ ℝ ↦ A j)).tendsto
    M₀).comp h
private def resC (net : Fin s → FeedForwardNet q nDim) (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
    LiftedPrimalSpace s q nDim := let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
  embedStageVec s q nDim qIdx.1 qIdx.2.1.castSucc
    (WithLp.toLp 2 fun l ↦ (net qIdx.1).weight qIdx.2.1 qIdx.2.2 l)
private def resE (s q : ℕ) (nDim : Fin (q + 1) → ℕ) (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
    LiftedPrimalSpace s q nDim := let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
  EuclideanSpace.single (stageCoordIdx s q nDim qIdx.1 qIdx.2.1.succ qIdx.2.2) (1 : ℝ)
private abbrev resBias (net : Fin s → FeedForwardNet q nDim)
    (p : Fin (s * ∑ k : Fin q, nDim k.succ)) : ℝ :=
  let qIdx := (liftedResidualIdxEquiv s q nDim).symm p; ((net qIdx.1).bias qIdx.2.1).ofLp qIdx.2.2
private abbrev resAct (net : Fin s → FeedForwardNet q nDim)
    (p : Fin (s * ∑ k : Fin q, nDim k.succ)) : ℝ → ℝ :=
  let qIdx := (liftedResidualIdxEquiv s q nDim).symm p; (net qIdx.1).activation qIdx.2.1 qIdx.2.2

section NetSeqHelpers
variable {netSeq : ℕ → Fin s → FeedForwardNet q nDim} {net : Fin s → FeedForwardNet q nDim}
  (hgSeq_lip : ∀ ν i k j, LocallyLipschitz ((netSeq ν i).activation k j))
  (hg_stab : ∀ i k j,
    IsActivationSubdiffStable (fun ν ↦ (netSeq ν i).activation k j) ((net i).activation k j))
  (hA : ∀ i k, Tendsto (fun ν ↦ (netSeq ν i).weight k) atTop (𝓝 ((net i).weight k)))
  (hb : ∀ i k, Tendsto (fun ν ↦ (netSeq ν i).bias k) atTop (𝓝 ((net i).bias k)))
include hA hb in
private lemma tendsto_mulVec_add_bias {φ : ℕ → ℕ} (hφ : StrictMono φ) (i : Fin s) (k : Fin q)
    (j : Fin (nDim k.succ)) {vSeq : ℕ → EuclideanSpace ℝ (Fin (nDim k.castSucc))}
    {v : EuclideanSpace ℝ (Fin (nDim k.castSucc))} (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun m ↦ (((netSeq (φ m) i).weight k).mulVec (vSeq m).ofLp) j +
      ((netSeq (φ m) i).bias k).ofLp j) atTop
      (𝓝 ((((net i).weight k).mulVec v.ofLp) j + ((net i).bias k).ofLp j)) := by
  simp only [Matrix.mulVec, dotProduct]
  exact (tendsto_finsetSum Finset.univ fun l _ ↦
    (tendsto_matrix_entry ((hA i k).comp hφ.tendsto_atTop) j l).mul
      (((PiLp.continuous_apply 2 _ l).tendsto v).comp hv)).add
    (((PiLp.continuous_apply 2 _ j).tendsto ((net i).bias k)).comp ((hb i k).comp hφ.tendsto_atTop))
include hgSeq_lip hg_stab hA hb in
private lemma tendsto_liftedMap_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {uSeq : ℕ → LiftedPrimalSpace s q nDim} {x : LiftedPrimalSpace s q nDim}
    (hu : Tendsto uSeq atTop (𝓝 x)) :
    Tendsto (fun m ↦ liftedMap (netSeq (φ m)) (uSeq m)) atTop (𝓝 (liftedMap net x)) := by
  have hcoord l := ((PiLp.continuous_apply 2 _ l).tendsto x).comp hu
  refine tendsto_euclidean fun idx ↦ ?_
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective idx
  · simp only [liftedMap_ofLp, Equiv.symm_apply_apply, packNetOutputs_ofLp, liftedStageVec_ofLp_eq]
    exact hcoord _
  · simp only [liftedMap_ofLp, Equiv.symm_apply_apply, liftedNetResidual_def,
      FeedForwardNet.layerMap_ofLp, PiLp.sub_apply]
    let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
    have hstage : Tendsto (fun m ↦ liftedStageVec (uSeq m) qIdx.1 qIdx.2.1.castSucc) atTop
        (𝓝 (liftedStageVec x qIdx.1 qIdx.2.1.castSucc)) := tendsto_euclidean fun l ↦ by
      simp only [liftedStageVec_ofLp_eq]; exact hcoord _
    exact ((hg_stab qIdx.1 qIdx.2.1 qIdx.2.2).tendsto_apply_subseq
      (fun ν ↦ hgSeq_lip ν qIdx.1 qIdx.2.1 qIdx.2.2) hφ
      (tendsto_mulVec_add_bias hA hb hφ qIdx.1 qIdx.2.1 qIdx.2.2 hstage)).sub
      (by simp only [liftedLayer_ofLp]; exact hcoord _)
include hgSeq_lip hg_stab hA hb in
private lemma tendsto_evalUpTo_and_forwardPass (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    (∀ i m, Tendsto (fun ν ↦ (netSeq ν i).evalUpTo m x₀) atTop (𝓝 ((net i).evalUpTo m x₀))) ∧
      Tendsto (fun ν ↦ forwardPassLifted (netSeq ν) x₀) atTop (𝓝 (forwardPassLifted net x₀)) := by
  have heval (i : Fin s) :
      ∀ m, Tendsto (fun ν ↦ (netSeq ν i).evalUpTo m x₀) atTop (𝓝 ((net i).evalUpTo m x₀)) :=
    Fin.induction tendsto_const_nhds fun k ih ↦ tendsto_euclidean fun j ↦ by
      simp only [FeedForwardNet.evalUpTo_succ, FeedForwardNet.layerMap_ofLp]
      exact (hg_stab i k j).tendsto_apply_subseq (fun ν ↦ hgSeq_lip ν i k j) strictMono_id
        (tendsto_mulVec_add_bias hA hb strictMono_id i k j ih)
  refine ⟨heval, tendsto_euclidean fun idx ↦ ?_⟩
  simp only [forwardPassLifted_def, mkLiftedPrimal_ofLp]
  exact match (liftedPrimalIdxEquiv s q nDim).symm idx with
  | .inl _ => tendsto_const_nhds
  | .inr ⟨i, k, j⟩ => ((PiLp.continuous_apply 2 _ j).tendsto _).comp (heval i k.succ)
include hA in
private lemma tendsto_resC (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
    Tendsto (fun ν ↦ resC (netSeq ν) p) atTop (𝓝 (resC net p)) := by
  simp only [resC, embedStageVec_def]; let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
  exact tendsto_finsetSum Finset.univ fun l _ ↦
    (tendsto_matrix_entry (hA qIdx.1 qIdx.2.1) qIdx.2.2 l).smul_const _
end NetSeqHelpers
/-- Weak consistency of lifted composite approximations for multi-layer neural network inverse
problems when `XHat` is nonempty and closed, `hHatSeq ν` and `hHat` are convex on `Set.univ` with
`hHatSeq` epi-converging to `hHat`, each scalar activation is locally Lipschitz and epi-regular with
`IsActivationSubdiffStable`, and weights and biases converge layerwise. -/
theorem isWeaklyConsistentApprox_lifted_inverseLearning
    {XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))} (hX_ne : XHat.Nonempty) (hX_cl : IsClosed XHat)
    {hHatSeq : ℕ → EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ}
    {hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ}
    (hhSeq : ∀ ν, ConvexOn ℝ Set.univ (hHatSeq ν)) (hh : ConvexOn ℝ Set.univ hHat)
    {netSeq : ℕ → Fin s → FeedForwardNet q nDim} {net : Fin s → FeedForwardNet q nDim}
    (hgSeq_lip : ∀ ν i k j, LocallyLipschitz ((netSeq ν i).activation k j))
    (hgSeq_reg : ∀ ν i k j γ,
      IsEpiRegularAt (fun t : ℝ ↦ ((netSeq ν i).activation k j t : EReal)) γ)
    (hg_lip : ∀ i k j, LocallyLipschitz ((net i).activation k j))
    (hg_reg : ∀ i k j γ, IsEpiRegularAt (fun t : ℝ ↦ ((net i).activation k j t : EReal)) γ)
    (hg_stab : ∀ i k j,
      IsActivationSubdiffStable (fun ν ↦ (netSeq ν i).activation k j) ((net i).activation k j))
    (hA : ∀ i k, Tendsto (fun ν ↦ (netSeq ν i).weight k) atTop (𝓝 ((net i).weight k)))
    (hb : ∀ i k, Tendsto (fun ν ↦ (netSeq ν i).bias k) atTop (𝓝 ((net i).bias k)))
    (hh_gamma : TauCeti.TendstoGamma (fun ν z₀ ↦ (hHatSeq ν z₀ : EReal))
      (fun z₀ ↦ (hHat z₀ : EReal))) :
    let X := liftedConstraintSet s q nDim XHat
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj X (liftedOuter s q nDim (hHatSeq ν)) (liftedMap (netSeq ν)))
      (fun ν ↦ compositeOptMap X (liftedOuter s q nDim (hHatSeq ν)) (liftedMap (netSeq ν)))
      (compositeObj X (liftedOuter s q nDim hHat) (liftedMap net))
      (compositeOptMap X (liftedOuter s q nDim hHat) (liftedMap net)) := by
  intro X
  have hp := isCompositeProblem_lifted hX_ne hX_cl hh hg_lip
  have hpSeq := fun ν ↦ isCompositeProblem_lifted hX_ne hX_cl (hhSeq ν) (hgSeq_lip ν)
  have hhSeq_conv := fun ν ↦ (inGamma0_coe_of_convexOn_univ (hhSeq ν)).convex_epigraph
  have hgamma_apply {zSeq : ℕ → _} {z₀} (hz : Tendsto zSeq atTop (𝓝 z₀)) :=
    hh_gamma.tendsto_apply_of_ne_top (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_top _) hhSeq_conv hz
  refine ⟨⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ X
    · have hF_lim := tendsto_liftedMap_subseq hgSeq_lip hg_stab hA hb strictMono_id hu
      by_cases htail : splitTail (liftedMap net x) = 0
      · rw [compositeObj_of_mem hx, liftedOuter_apply, htail, charIndicator_of_mem rfl, add_zero,
          ← (hgamma_apply ((continuous_splitHead.tendsto _).comp hF_lim)).liminf_eq]
        refine liminf_le_liminf (Eventually.of_forall fun ν ↦ ?_)
        by_cases huX : u ν ∈ X
        · rw [compositeObj_of_mem huX, liftedOuter_apply]
          by_cases hut : splitTail (liftedMap (netSeq ν) (u ν)) = 0 <;>
            simp [hut, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        · rw [compositeObj_of_notMem_of_ne_bot huX ((hpSeq ν).inGamma0.ne_bot _)]; exact le_top
      · have hev : ∀ᶠ ν in atTop,
            compositeObj X (liftedOuter s q nDim (hHatSeq ν)) (liftedMap (netSeq ν)) (u ν) = ⊤ := by
          filter_upwards [((continuous_splitTail.tendsto _).comp hF_lim).eventually_ne htail]
            with ν hne
          dsimp at hne; rw [compositeObj_apply, liftedOuter_apply,
            charIndicator_of_notMem (mem_singleton_iff.not.2 hne),
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
            EReal.add_top_of_ne_bot (charIndicator_ne_bot _ _)]
        rw [liminf_congr hev, liminf_const]; exact le_top
    · have hev := (hu.eventually (hp.isClosed.isOpen_compl.mem_nhds hx)).mono fun ν hnot ↦
        compositeObj_of_notMem_of_ne_bot (F := liftedMap (netSeq ν)) hnot
          ((hpSeq ν).inGamma0.ne_bot _)
      rw [liminf_congr hev, liminf_const]; exact le_top
  · by_cases hlt : compositeObj X (liftedOuter s q nDim hHat) (liftedMap net) x < ⊤
    · obtain ⟨hx₀, hx_eq⟩ := (compositeObj_lifted_lt_top_iff XHat hHat net x).1 hlt
      let x₀ := liftedInput x
      obtain ⟨heval, hfp_lim⟩ := tendsto_evalUpTo_and_forwardPass hgSeq_lip hg_stab hA hb x₀
      refine ⟨fun ν ↦ forwardPassLifted (netSeq ν) x₀, hx_eq ▸ hfp_lim, ?_⟩
      have hpack_lim : Tendsto (fun ν ↦ packNetOutputs fun i ↦ (netSeq ν i).eval x₀) atTop
          (𝓝 (packNetOutputs fun i ↦ (net i).eval x₀)) := tendsto_euclidean fun p ↦ by
        simp only [packNetOutputs_ofLp, FeedForwardNet.eval_apply]
        exact ((PiLp.continuous_apply 2 _ _).tendsto _).comp (heval _ (Fin.last q))
      conv_rhs => rw [hx_eq]
      dsimp only [X, x₀]; simp only [compositeObj_lifted_forwardPassLifted, directInverseObj_apply,
        charIndicator_of_mem hx₀, zero_add]
      exact (hgamma_apply hpack_lim).limsup_eq.le
    · rw [not_lt_top_iff.1 hlt]; exact ⟨fun _ ↦ x, tendsto_const_nhds, le_top⟩
  · rintro ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ hpt
    obtain ⟨φ, ptSeq, hφ, hpt_lim, hpt_mem⟩ :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hpt
    obtain ⟨⟨hx_lim, hy_lim, hz_lim⟩, hu_lim, hv_lim, hw_lim⟩ := by
      simpa only [Prod.tendsto_iff] using hpt_lim
    have hF_lim := tendsto_liftedMap_subseq hgSeq_lip hg_stab hA hb hφ hx_lim
    have hu_eq : u = liftedMap net x - z :=
      tendsto_nhds_unique hu_lim ((hF_lim.sub hz_lim).congr fun m ↦ ((hpt_mem m).1).symm)
    have hvy_mem : v + y ∈ innerLimitingSubdiff (liftedOuter s q nDim hHat) z := by
      have hvy_iff m := (mem_innerLimitingSubdiff_liftedOuter_iff (hhSeq (φ m))).1 (hpt_mem m).2.1
      refine (mem_innerLimitingSubdiff_liftedOuter_iff hh).2
        ⟨tendsto_nhds_unique ((continuous_splitTail.tendsto z).comp hz_lim)
          (tendsto_const_nhds.congr fun m ↦ ((hvy_iff m).1).symm), fun z₀' ↦ ?_⟩
      have hreal {zSeq : ℕ → _} {z₀} (hz : Tendsto zSeq atTop (𝓝 z₀)) :=
        (hh_gamma.comp hφ.tendsto_atTop).tendsto_toReal_of_ne_top (fun _ _ ↦ EReal.coe_ne_bot _)
          (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _) (fun m ↦ hhSeq_conv (φ m)) hz
      have hh_sub := hreal ((continuous_splitHead.tendsto z).comp hz_lim)
      have hh_rhs := hreal (tendsto_const_nhds (x := z₀'))
      simp only [EReal.toReal_coe] at hh_sub hh_rhs
      exact le_of_tendsto_of_tendsto (hh_sub.add
        (((continuous_splitHead.tendsto (v + y)).comp (hv_lim.add hy_lim)).inner (𝕜 := ℝ)
          (tendsto_const_nhds.sub ((continuous_splitHead.tendsto z).comp hz_lim)))) hh_rhs
        (Eventually.of_forall fun m ↦ (hvy_iff m).2 z₀')
    choose aSeq bSeq haSeq hbSeq hwSeq using fun m ↦ (hpt_mem m).2.2
    have hhead_sub (net' : Fin s → FeedForwardNet q nDim)
        (hlip' : ∀ i k j, LocallyLipschitz ((net' i).activation k j)) u' p :
        convexHull ℝ (innerLimitingSubdiff
          (fun x' ↦ ((liftedMap net' x').ofLp (finSumFinEquiv (.inl p)) : EReal)) u') =
        {EuclideanSpace.single (stageCoordIdx s q nDim (finProdFinEquiv.symm p).1 (Fin.last q)
          (finProdFinEquiv.symm p).2) (1 : ℝ)} := by
      let eIdx : LiftedPrimalSpace s q nDim := EuclideanSpace.single (stageCoordIdx s q nDim
        (finProdFinEquiv.symm p).1 (Fin.last q) (finProdFinEquiv.symm p).2) (1 : ℝ)
      rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        ((isCompositeProblem_lifted hX_ne hX_cl hh hlip').isLocallyLipschitzAt_coord _ u'),
        show (fun x' ↦ (liftedMap net' x').ofLp (finSumFinEquiv (.inl p))) = ⇑(innerSL ℝ eIdx) by
          ext x'; simp [eIdx, liftedMap_ofLp, packNetOutputs_ofLp, liftedStageVec_ofLp_eq,
            inner_single_one_left],
        (innerSL ℝ eIdx).hasStrictFDerivAt.clarkeGradSubdiff_eq_singleton]
    have htail_coord (net' : Fin s → FeedForwardNet q nDim) p :
        (fun x' : LiftedPrimalSpace s q nDim ↦
          ((liftedMap net' x').ofLp (finSumFinEquiv (.inr p)) : EReal)) =
        fun x' ↦ ((resAct net' p (⟪resC net' p, x'⟫_ℝ + resBias net' p) -
          ⟪resE s q nDim p, x'⟫_ℝ : ℝ) : EReal) := by
      ext x'; simp only [liftedMap_ofLp, Equiv.symm_apply_apply, resAct, resC, resBias, resE]
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      exact congrArg _ (liftedNetResidual_ofLp_eq_inner (net' qIdx.1) x' qIdx.1 qIdx.2.1 qIdx.2.2)
    have hres_ex (m : ℕ) (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
        ∃ α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (resAct (netSeq (φ m)) p t : EReal))
          (⟪resC (netSeq (φ m)) p, (ptSeq m).1.1⟫_ℝ + resBias (netSeq (φ m)) p),
          aSeq m (finSumFinEquiv (.inr p)) = α • resC (netSeq (φ m)) p - resE s q nDim p := by
      have hm := haSeq m (finSumFinEquiv (.inr p))
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      rwa [htail_coord (netSeq (φ m)) p, convexHull_innerLimitingSubdiff_comp_inner_sub
        (hgSeq_lip (φ m) qIdx.1 qIdx.2.1 qIdx.2.2) _ _ _ _
        (hgSeq_reg (φ m) qIdx.1 qIdx.2.1 qIdx.2.2 _)] at hm
    choose αSeq hα_mem ha_inr using hres_ex
    have hγ_lim (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
        Tendsto (fun m ↦ ⟪resC (netSeq (φ m)) p, (ptSeq m).1.1⟫_ℝ + resBias (netSeq (φ m)) p)
          atTop (𝓝 (⟪resC net p, x⟫_ℝ + resBias net p)) := by
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      exact (((tendsto_resC hA p).comp hφ.tendsto_atTop).inner hx_lim).add
        (((PiLp.continuous_apply 2 _ qIdx.2.2).tendsto _).comp
          ((hb qIdx.1 qIdx.2.1).comp hφ.tendsto_atTop))
    have hα_stab (p : Fin (s * ∑ k : Fin q, nDim k.succ)) :
        Bornology.IsBounded (Set.range fun m ↦ αSeq m p) ∧
        ∀ ⦃ψ : ℕ → ℕ⦄ ⦃αBar : ℝ⦄, StrictMono ψ → Tendsto (fun l ↦ αSeq (ψ l) p) atTop (𝓝 αBar) →
          αBar ∈ innerLimitingSubdiff (fun t : ℝ ↦ (resAct net p t : EReal))
            (⟪resC net p, x⟫_ℝ + resBias net p) := by
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      exact ((hg_stab qIdx.1 qIdx.2.1 qIdx.2.2).subseq_all
        (fun ν ↦ hgSeq_lip ν qIdx.1 qIdx.2.1 qIdx.2.2) hφ (hγ_lim p) (fun m ↦ hα_mem m p)).2
    choose R hR using fun p ↦ Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1 (hα_stab p).1
    obtain ⟨αBar, _, ψ, hψ, hα_conv⟩ :=
      (isCompact_univ_pi fun p ↦ isCompact_closedBall (0 : ℝ) (R p)).tendsto_subseq
        fun m p _ ↦ hR p ⟨m, rfl⟩
    have hα_coord := tendsto_pi_nhds.1 hα_conv
    let aBar : Fin (s * nDim (Fin.last q) + s * ∑ k : Fin q, nDim k.succ) →
        LiftedPrimalSpace s q nDim := fun idx ↦ match finSumFinEquiv.symm idx with
      | .inl p => EuclideanSpace.single (stageCoordIdx s q nDim (finProdFinEquiv.symm p).1
          (Fin.last q) (finProdFinEquiv.symm p).2) (1 : ℝ)
      | .inr p => αBar p • resC net p - resE s q nDim p
    have haBar (idx : Fin _) : Tendsto (fun l ↦ aSeq (ψ l) idx) atTop (𝓝 (aBar idx)) ∧
        aBar idx ∈ convexHull ℝ
          (innerLimitingSubdiff (fun x' ↦ ((liftedMap net x').ofLp idx : EReal)) x) := by
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective idx
      · simp only [aBar, Equiv.symm_apply_apply]
        exact ⟨tendsto_const_nhds.congr fun l ↦ (mem_singleton_iff.1
          (hhead_sub (netSeq (φ (ψ l))) (hgSeq_lip (φ (ψ l))) (ptSeq (ψ l)).1.1 p ▸
            haSeq (ψ l) (finSumFinEquiv (.inl p)))).symm, by rw [hhead_sub net hg_lip x p]; rfl⟩
      · simp only [aBar, Equiv.symm_apply_apply]
        let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
        have hc_sub := ((tendsto_resC hA p).comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
        refine ⟨(((hα_coord p).smul hc_sub).sub tendsto_const_nhds).congr fun l ↦
          (ha_inr (ψ l) p).symm, ?_⟩
        rw [htail_coord net p, convexHull_innerLimitingSubdiff_comp_inner_sub
          (hg_lip qIdx.1 qIdx.2.1 qIdx.2.2) _ _ _ _ (hg_reg qIdx.1 qIdx.2.1 qIdx.2.2 _)]
        exact ⟨αBar p, (hα_stab p).2 hψ (hα_coord p), rfl⟩
    let bBar : LiftedPrimalSpace s q nDim := w - ∑ idx, y.ofLp idx • aBar idx
    have hsum_lim := tendsto_finsetSum Finset.univ fun idx _ ↦
      (((PiLp.continuous_apply 2 _ idx).tendsto y).comp (hy_lim.comp hψ.tendsto_atTop)).smul
        (haBar idx).1
    have hb_lim : Tendsto (fun l ↦ bSeq (ψ l)) atTop (𝓝 bBar) :=
      ((hw_lim.comp hψ.tendsto_atTop).sub hsum_lim).congr fun l ↦ by
        dsimp only [Function.comp_apply]; rw [hwSeq (ψ l), add_sub_cancel_left]
    have hx_mem_seq (l : ℕ) : (ptSeq (ψ l)).1.1 ∈ X := by
      by_contra hnot; have hmem_b := hbSeq (ψ l)
      rwa [mem_innerLimitingSubdiff_iff,
        limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hmem_b
    have hx_mem : x ∈ X := hp.isClosed.mem_of_tendsto (hx_lim.comp hψ.tendsto_atTop)
      (Eventually.of_forall hx_mem_seq)
    have hbBar_mem : bBar ∈ innerLimitingSubdiff (charIndicator X) x := by
      rw [mem_innerLimitingSubdiff_iff]
      refine mem_limitingSubdiff_of_tendsto (charIndicator_ne_bot X x) (by simp [hx_mem])
        (fun l ↦ hbSeq (ψ l)) (hx_lim.comp hψ.tendsto_atTop) ?_
        (((innerSL ℝ).continuous.tendsto bBar).comp hb_lim)
      simp only [charIndicator_of_mem hx_mem]
      exact tendsto_const_nhds.congr fun l ↦ by simp [charIndicator_of_mem (hx_mem_seq l)]
    exact ⟨hu_eq, hvy_mem, aBar, bBar, fun idx ↦ (haBar idx).2, hbBar_mem, by simp [bBar]⟩
end ActivationStability
/-! ### Weighted Squared-Error Outer Loss -/
/-- Weighted squared-error outer loss `∑ i, p i * ‖t - unpackNetOutputs z₀ i‖ ^ 2`. -/
def weightedSqLoss {s nOut : ℕ} (p : Fin s → ℝ) (t : EuclideanSpace ℝ (Fin nOut))
    (z₀ : EuclideanSpace ℝ (Fin (s * nOut))) : ℝ :=
  ∑ i : Fin s, p i * ‖t - unpackNetOutputs z₀ i‖ ^ 2
theorem weightedSqLoss_def {s nOut : ℕ} (p : Fin s → ℝ) (t : EuclideanSpace ℝ (Fin nOut))
    (z₀ : EuclideanSpace ℝ (Fin (s * nOut))) :
    weightedSqLoss p t z₀ = ∑ i : Fin s, p i * ‖t - unpackNetOutputs z₀ i‖ ^ 2 := rfl
@[simp, grind =] theorem weightedSqLoss_packNetOutputs {s nOut : ℕ} (p : Fin s → ℝ)
    (t : EuclideanSpace ℝ (Fin nOut)) (y : Fin s → EuclideanSpace ℝ (Fin nOut)) :
    weightedSqLoss p t (packNetOutputs y) = ∑ i : Fin s, p i * ‖t - y i‖ ^ 2 := by
  simp [weightedSqLoss]
/-- Convexity of `weightedSqLoss p t` on `Set.univ` for nonnegative weights `∀ i, 0 ≤ p i`. -/
theorem convexOn_weightedSqLoss {s nOut : ℕ} {p : Fin s → ℝ} (hp : ∀ i, 0 ≤ p i)
    (t : EuclideanSpace ℝ (Fin nOut)) : ConvexOn ℝ Set.univ (weightedSqLoss p t) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [weightedSqLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hunpack : unpackNetOutputs (a • z₁ + b • z₂) i =
      a • unpackNetOutputs z₁ i + b • unpackNetOutputs z₂ i := by ext j; simp
  have hdiff : t - (a • unpackNetOutputs z₁ i + b • unpackNetOutputs z₂ i) =
      a • (t - unpackNetOutputs z₁ i) + b • (t - unpackNetOutputs z₂ i) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  set r₁ := ‖t - unpackNetOutputs z₁ i‖; set r₂ := ‖t - unpackNetOutputs z₂ i‖
  have htri := (norm_add_le (a • (t - unpackNetOutputs z₁ i))
    (b • (t - unpackNetOutputs z₂ i))).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖t - unpackNetOutputs (a • z₁ + b • z₂) i‖ ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
    rw [hunpack, hdiff]; refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq; nlinarith [sq_nonneg (r₁ - r₂), mul_nonneg ha hb]
  exact (mul_le_mul_of_nonneg_left hsq (hp i)).trans_eq (by ring)
/-- Epi-convergence of `weightedSqLoss (pSeq ν) (tSeq ν)` to `weightedSqLoss p t`. -/
theorem tendstoGamma_weightedSqLoss {s nOut : ℕ} {pSeq : ℕ → Fin s → ℝ} {p : Fin s → ℝ}
    {tSeq : ℕ → EuclideanSpace ℝ (Fin nOut)} {t : EuclideanSpace ℝ (Fin nOut)}
    (hpSeq : ∀ ν i, 0 ≤ pSeq ν i) (hp_lim : Tendsto pSeq atTop (𝓝 p))
    (ht_lim : Tendsto tSeq atTop (𝓝 t)) :
    TauCeti.TendstoGamma (fun ν z₀ ↦ (weightedSqLoss (pSeq ν) (tSeq ν) z₀ : EReal))
      (fun z₀ ↦ (weightedSqLoss p t z₀ : EReal)) := by
  have hp : ∀ i, 0 ≤ p i := fun i ↦ ge_of_tendsto (((continuous_apply i).tendsto p).comp hp_lim)
    (Eventually.of_forall fun ν ↦ hpSeq ν i)
  refine tendstoGamma_coe_of_convexOn_of_dense (fun ν ↦ convexOn_weightedSqLoss (hpSeq ν) (tSeq ν))
    (convexOn_weightedSqLoss hp t) dense_univ fun z₀ _ ↦
      tendsto_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).tendsto p).comp hp_lim).mul
        (((continuous_norm.tendsto _).comp (ht_lim.sub tendsto_const_nhds)).pow 2)

/-! ### ReLU and Rescaled Softplus Scalar Activations -/

/-- Rectified linear unit scalar activation `reluActivation γ = max 0 γ`. -/
def reluActivation (γ : ℝ) : ℝ := max 0 γ
@[simp, grind =] theorem reluActivation_apply (γ : ℝ) : reluActivation γ = max 0 γ := rfl
/-- `reluActivation` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 reluActivation :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, reluActivation_apply]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_right, max_eq_left, *] <;> rw [abs_le] <;>
      exact ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
        by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
/-- `reluActivation` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_reluActivation : LocallyLipschitz reluActivation :=
  lipschitzWith_reluActivation.locallyLipschitz
/-- `reluActivation` is convex on `Set.univ`. -/
theorem convexOn_reluActivation : ConvexOn ℝ Set.univ reluActivation :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [reluActivation_apply, smul_eq_mul]
    exact max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb))⟩

private lemma inGamma0_coe_real_of_convexOn_of_continuous {g : ℝ → ℝ}
    (hg_cvx : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g) :
    InGamma0 (fun t : ℝ ↦ (g t : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous,
    fun ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    at h₁ h₂ ⊢
  exact (by simpa only [smul_eq_mul] using hg_cvx.2 (mem_univ x₁) (mem_univ x₂) ha hb hab :
    g (a * x₁ + b * x₂) ≤ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
private lemma inGamma0_reluActivation : InGamma0 (fun t : ℝ ↦ (reluActivation t : EReal)) :=
  inGamma0_coe_real_of_convexOn_of_continuous convexOn_reluActivation
    lipschitzWith_reluActivation.continuous
private lemma mem_subdiff_relu_iff {γ α : ℝ} :
    α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (reluActivation t : EReal)) γ ↔
      ∀ γ', max 0 γ + (γ' - γ) * α ≤ max 0 γ' := by
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 inGamma0_reluActivation]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, true_and, RCLike.inner_apply, conj_trivial,
    ← EReal.coe_add, EReal.coe_le_coe_iff, reluActivation_apply]
/-- `reluActivation` is epi-regular at every point `γ : ℝ`. -/
theorem isEpiRegularAt_reluActivation (γ : ℝ) :
    IsEpiRegularAt (fun t : ℝ ↦ (reluActivation t : EReal)) γ :=
  isEpiRegularAt_of_convex_epigraph inGamma0_reluActivation.convex_epigraph
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
/-- For `γ < 0`, the Mordukhovich subdifferential of `reluActivation` at `γ` is `{0}`. -/
theorem innerLimitingSubdiff_reluActivation_of_neg {γ : ℝ} (hγ : γ < 0) :
    innerLimitingSubdiff (fun t : ℝ ↦ (reluActivation t : EReal)) γ = {0} := by
  ext α; rw [mem_subdiff_relu_iff, mem_singleton_iff]; simp only [max_eq_left hγ.le, zero_add]
  refine ⟨fun hall ↦ le_antisymm ?_ ?_, fun h0 γ' ↦ by rw [h0, mul_zero]; exact le_max_left 0 γ'⟩
  · have h1 := hall (γ / 2); rw [max_eq_left (by linarith : γ / 2 ≤ 0)] at h1; nlinarith
  · have h2 := hall (2 * γ); rw [max_eq_left (by linarith : 2 * γ ≤ 0)] at h2; nlinarith
/-- At `γ = 0`, the Mordukhovich subdifferential of `reluActivation` is `Set.Icc 0 1`. -/
theorem innerLimitingSubdiff_reluActivation_zero :
    innerLimitingSubdiff (fun t : ℝ ↦ (reluActivation t : EReal)) 0 = Set.Icc 0 1 := by
  ext α; rw [mem_subdiff_relu_iff, Set.mem_Icc]; simp only [max_self, zero_add, sub_zero]
  refine ⟨fun hall ↦ ⟨by have hm := hall (-1); simp at hm; linarith,
    by have hp := hall 1; simp at hp; linarith⟩, fun ⟨h0, h1⟩ γ' ↦ ?_⟩
  rcases le_total γ' 0 with hle | hge
  · rw [max_eq_left hle]; exact mul_nonpos_of_nonpos_of_nonneg hle h0
  · rw [max_eq_right hge]; nlinarith
/-- For `0 < γ`, the Mordukhovich subdifferential of `reluActivation` at `γ` is `{1}`. -/
theorem innerLimitingSubdiff_reluActivation_of_pos {γ : ℝ} (hγ : 0 < γ) :
    innerLimitingSubdiff (fun t : ℝ ↦ (reluActivation t : EReal)) γ = {1} := by
  ext α; rw [mem_subdiff_relu_iff, mem_singleton_iff]; simp only [max_eq_right hγ.le]
  refine ⟨fun hall ↦ le_antisymm ?_ ?_, fun h1 γ' ↦ by
    rw [h1, mul_one, add_sub_cancel]; exact le_max_right 0 γ'⟩
  · have h1 := hall (2 * γ); rw [max_eq_right (by linarith : 0 ≤ 2 * γ)] at h1; nlinarith
  · have h2 := hall (γ / 2); rw [max_eq_right (by linarith : 0 ≤ γ / 2)] at h2; nlinarith

/-- Rescaled Softplus scalar activation `(1 / θ) * Real.log (1 + Real.exp (θ * γ))`. -/
def softplusActivation (θ : ℝ) (γ : ℝ) : ℝ := (1 / θ) * Real.log (1 + Real.exp (θ * γ))
@[simp, grind =] theorem softplusActivation_apply (θ : ℝ) (γ : ℝ) :
    softplusActivation θ γ = (1 / θ) * Real.log (1 + Real.exp (θ * γ)) := rfl
/-- Exact derivative of `softplusActivation θ` at `γ` for `0 < θ`. -/
theorem hasDerivAt_softplusActivation {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    HasDerivAt (softplusActivation θ) (Real.exp (θ * γ) / (1 + Real.exp (θ * γ))) γ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (θ * t)) (Real.exp (θ * γ) * (θ * 1)) γ :=
    ((Real.hasDerivAt_exp (θ * γ)).comp γ ((hasDerivAt_id γ).const_mul θ)).const_add 1
  exact ((hexp.log (by positivity)).const_mul (1 / θ)).congr_deriv (by field_simp [hθ.ne'])
/-- Formula for `deriv (softplusActivation θ) γ` when `0 < θ`. -/
theorem deriv_softplusActivation_eq {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    deriv (softplusActivation θ) γ = Real.exp (θ * γ) / (1 + Real.exp (θ * γ)) :=
  (hasDerivAt_softplusActivation hθ γ).deriv
/-- For `0 < θ`, the derivative of `softplusActivation θ` lies strictly in `Set.Ioo 0 1`. -/
theorem deriv_softplusActivation_mem_Ioo {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    deriv (softplusActivation θ) γ ∈ Set.Ioo 0 1 := by
  rw [deriv_softplusActivation_eq hθ γ]
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
/-- For `0 < θ`, `softplusActivation θ` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_softplusActivation {θ : ℝ} (hθ : 0 < θ) : ContDiff ℝ 1 (softplusActivation θ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun γ ↦ (hasDerivAt_softplusActivation hθ γ).differentiableAt, ?_⟩
  rw [funext (deriv_softplusActivation_eq hθ)]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
    (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    fun _ ↦ by positivity
/-- For `0 < θ`, `softplusActivation θ` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_softplusActivation {θ : ℝ} (hθ : 0 < θ) :
    LipschitzWith 1 (softplusActivation θ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun γ ↦ (hasDerivAt_softplusActivation hθ γ).differentiableAt) fun γ ↦ ?_
  obtain ⟨h0, h1⟩ := deriv_softplusActivation_mem_Ioo hθ γ
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg h0.le, NNReal.coe_one]; exact h1.le
/-- For `0 < θ`, `softplusActivation θ` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_softplusActivation {θ : ℝ} (hθ : 0 < θ) :
    LocallyLipschitz (softplusActivation θ) :=
  (lipschitzWith_softplusActivation hθ).locallyLipschitz
/-- For `0 < θ`, `softplusActivation θ` is convex on `Set.univ`. -/
theorem convexOn_softplusActivation {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ Set.univ (softplusActivation θ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun γ ↦ (hasDerivAt_softplusActivation hθ γ).differentiableAt) fun x y hxy ↦ ?_
  rw [deriv_softplusActivation_eq hθ x, deriv_softplusActivation_eq hθ y]
  have heq (z : ℝ) : Real.exp (θ * z) / (1 + Real.exp (θ * z)) = 1 - 1 / (1 + Real.exp (θ * z)) :=
    by field_simp [show (1 + Real.exp (θ * z)) ≠ 0 by positivity]; ring
  have hexp := add_le_add_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hθ.le)) 1
  rw [heq x, heq y]
  linarith [one_div_le_one_div_of_le (by positivity : 0 < 1 + Real.exp (θ * x)) hexp]
/-- For `0 < θ`, `softplusActivation θ` is epi-regular at every point `γ : ℝ`. -/
theorem isEpiRegularAt_softplusActivation {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    IsEpiRegularAt (fun t : ℝ ↦ (softplusActivation θ t : EReal)) γ :=
  isEpiRegularAt_coe_of_contDiffAt (contDiff_softplusActivation hθ).contDiffAt
/-- Mordukhovich subdifferential of `softplusActivation θ` at `γ` for `0 < θ`. -/
theorem innerLimitingSubdiff_softplusActivation {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    innerLimitingSubdiff (fun t : ℝ ↦ (softplusActivation θ t : EReal)) γ =
      {Real.exp (θ * γ) / (1 + Real.exp (θ * γ))} := by
  have hg0 := inGamma0_coe_real_of_convexOn_of_continuous (convexOn_softplusActivation hθ)
    (lipschitzWith_softplusActivation hθ).continuous
  have hd := hasDerivAt_softplusActivation hθ γ
  have hsub : ∀ α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (softplusActivation θ t : EReal)) γ,
      α = Real.exp (θ * γ) / (1 + Real.exp (θ * γ)) := fun α hα ↦ by
    have hineq (γ' : ℝ) : softplusActivation θ γ + (γ' - γ) * α ≤ softplusActivation θ γ' := by
      have h := ((mem_innerLimitingSubdiff_iff_of_inGamma0 hg0).1 hα).2 γ'
      rwa [RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact le_antisymm
      (ge_of_tendsto hd.tendsto_slope_zero_right (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]; linarith [hineq (γ + t)]))
      (le_of_tendsto hd.tendsto_slope_zero_left (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        rw [smul_eq_mul, inv_mul_eq_div, div_le_iff_of_neg ht]; linarith [hineq (γ + t)]))
  obtain ⟨α₀, hα₀⟩ :=
    nonempty_innerLimitingSubdiff_of_locallyLipschitz (locallyLipschitz_softplusActivation hθ) γ
  exact Subset.antisymm (fun α hα ↦ mem_singleton_iff.2 (hsub α hα))
    (singleton_subset_iff.2 (hsub α₀ hα₀ ▸ hα₀))
/-- Uniform bounds `0 ≤ softplusActivation θ γ - reluActivation γ ≤ Real.log 2 / θ` for `0 < θ`. -/
theorem softplusActivation_sub_reluActivation_bounds {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    0 ≤ softplusActivation θ γ - reluActivation γ ∧
      softplusActivation θ γ - reluActivation γ ≤ Real.log 2 / θ := by
  rcases le_total γ 0 with hγ | hγ
  · rw [reluActivation_apply, max_eq_left hγ, sub_zero, softplusActivation_apply,
      one_div_mul_eq_div]
    have hexp_le := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le hγ)
    exact ⟨div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (θ * γ)])) hθ.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hθ.le⟩
  · rw [reluActivation_apply, max_eq_right hγ, softplusActivation_apply]
    have hsplit : 1 + Real.exp (θ * γ) = Real.exp (θ * γ) * (1 + Real.exp (-(θ * γ))) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    have hlog_eq : (1 / θ) * Real.log (1 + Real.exp (θ * γ)) - γ =
        Real.log (1 + Real.exp (-(θ * γ))) / θ := by
      rw [hsplit, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      field_simp [hθ.ne']; ring
    have hexp_le := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hθ.le hγ))
    rw [hlog_eq]; exact ⟨div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-(θ * γ))])) hθ.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hθ.le⟩
/-- Rescaled Softplus activations satisfy `IsActivationSubdiffStable` toward `reluActivation`. -/
theorem isActivationSubdiffStable_softplus_relu {θSeq : ℕ → ℝ} (hθ_pos : ∀ ν, 0 < θSeq ν)
    (hθ_lim : Tendsto θSeq atTop atTop) :
    IsActivationSubdiffStable (fun ν ↦ softplusActivation (θSeq ν)) reluActivation := by
  intro γSeq γ αSeq hγ_lim hα_mem
  have hα_eq (ν : ℕ) : αSeq ν = Real.exp (θSeq ν * γSeq ν) / (1 + Real.exp (θSeq ν * γSeq ν)) :=
    mem_singleton_iff.1 ((innerLimitingSubdiff_softplusActivation (hθ_pos ν) (γSeq ν)) ▸ hα_mem ν)
  have hα_icc (ν : ℕ) : αSeq ν ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hα_eq ν]; exact ⟨by positivity, ((div_lt_one (by positivity)).2 (by linarith)).le⟩
  refine ⟨?_, (Metric.isBounded_Icc (0 : ℝ) 1).subset (by rintro _ ⟨ν, rfl⟩; exact hα_icc ν),
    fun ψ αBar hψ hα_sub ↦ ?_⟩
  · have hdiff0 := squeeze_zero
      (fun ν ↦ (softplusActivation_sub_reluActivation_bounds (hθ_pos ν) (γSeq ν)).1)
      (fun ν ↦ (softplusActivation_sub_reluActivation_bounds (hθ_pos ν) (γSeq ν)).2)
      (tendsto_const_nhds.div_atTop hθ_lim)
    simpa using hdiff0.add ((lipschitzWith_reluActivation.continuous.tendsto γ).comp hγ_lim)
  · rcases lt_trichotomy γ 0 with hneg | rfl | hpos
    · rw [innerLimitingSubdiff_reluActivation_of_neg hneg, mem_singleton_iff]
      have hprod_bot := tendsto_atBot_mono' atTop (by
        filter_upwards [hγ_lim.eventually (Iio_mem_nhds (by linarith : γ < γ / 2))] with ν hν
        exact mul_le_mul_of_nonneg_left hν.le (hθ_pos ν).le)
        (hθ_lim.atTop_mul_const_of_neg (by linarith : γ / 2 < 0))
      have hexp0 := Real.tendsto_exp_atBot.comp hprod_bot
      have hdiv := hexp0.div (tendsto_const_nhds (x := (1 : ℝ)).add hexp0) (by norm_num)
      rw [zero_div] at hdiv
      exact tendsto_nhds_unique hα_sub ((hdiv.congr fun ν ↦ (hα_eq ν).symm).comp hψ.tendsto_atTop)
    · rw [innerLimitingSubdiff_reluActivation_zero]
      exact isClosed_Icc.mem_of_tendsto hα_sub (Eventually.of_forall fun m ↦ hα_icc (ψ m))
    · rw [innerLimitingSubdiff_reluActivation_of_pos hpos, mem_singleton_iff]
      have hprod_top := tendsto_atTop_mono' atTop (by
        filter_upwards [hγ_lim.eventually (Ioi_mem_nhds (half_lt_self hpos))] with ν hν
        exact mul_le_mul_of_nonneg_left hν.le (hθ_pos ν).le)
        (hθ_lim.atTop_mul_const (half_pos hpos))
      have hexp_top := tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp hprod_top)
      have h1 : Tendsto (fun ν ↦ 1 - 1 / (1 + Real.exp (θSeq ν * γSeq ν))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hexp_top)
      have hα1 : Tendsto αSeq atTop (𝓝 1) := h1.congr fun ν ↦ by
        rw [hα_eq ν]; field_simp [show (1 + Real.exp (θSeq ν * γSeq ν)) ≠ 0 by positivity]; ring
      exact tendsto_nhds_unique hα_sub (hα1.comp hψ.tendsto_atTop)
/-! ### Multi-Layer Softplus-to-ReLU Network Instantiation and Non-Vacuity -/
section NetConstructors
variable {q : ℕ} {nDim : Fin (q + 1) → ℕ}
  (A : ∀ k : Fin q, Matrix (Fin (nDim k.succ)) (Fin (nDim k.castSucc)) ℝ)
  (b : ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ)))
/-- Constructs a `q`-layer ReLU feed-forward network from weights `A` and biases `b`. -/
def reluFeedForwardNet : FeedForwardNet q nDim := ⟨A, b, fun _ _ ↦ reluActivation⟩
@[simp, grind =] theorem reluFeedForwardNet_weight (k : Fin q) :
    (reluFeedForwardNet A b).weight k = A k := rfl
@[simp, grind =] theorem reluFeedForwardNet_bias (k : Fin q) :
    (reluFeedForwardNet A b).bias k = b k := rfl
@[simp, grind =] theorem reluFeedForwardNet_activation (k : Fin q) (j : Fin (nDim k.succ)) :
    (reluFeedForwardNet A b).activation k j = reluActivation := rfl
/-- Constructs a `q`-layer rescaled Softplus feed-forward network with smoothing parameter `θ`. -/
def softplusFeedForwardNet (θ : ℝ) : FeedForwardNet q nDim := ⟨A, b, fun _ _ ↦ softplusActivation θ⟩
@[simp, grind =] theorem softplusFeedForwardNet_weight (θ : ℝ) (k : Fin q) :
    (softplusFeedForwardNet A b θ).weight k = A k := rfl
@[simp, grind =] theorem softplusFeedForwardNet_bias (θ : ℝ) (k : Fin q) :
    (softplusFeedForwardNet A b θ).bias k = b k := rfl
@[simp, grind =] theorem softplusFeedForwardNet_activation (θ : ℝ) (k : Fin q)
    (j : Fin (nDim k.succ)) :
    (softplusFeedForwardNet A b θ).activation k j = softplusActivation θ := rfl
end NetConstructors
/-- Weak consistency of rescaled Softplus network approximations to multi-layer ReLU networks under
weighted squared-error outer loss. -/
theorem isWeaklyConsistentApprox_softplus_relu_networks {s q : ℕ} {nDim : Fin (q + 1) → ℕ}
    {XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))} (hX_ne : XHat.Nonempty) (hX_cl : IsClosed XHat)
    {pSeq : ℕ → Fin s → ℝ} {p : Fin s → ℝ} (hpSeq : ∀ ν i, 0 ≤ pSeq ν i)
    (hp_lim : Tendsto pSeq atTop (𝓝 p)) {tSeq : ℕ → EuclideanSpace ℝ (Fin (nDim (Fin.last q)))}
    {t : EuclideanSpace ℝ (Fin (nDim (Fin.last q)))} (ht_lim : Tendsto tSeq atTop (𝓝 t))
    {θSeq : ℕ → ℝ} (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ_lim : Tendsto θSeq atTop atTop)
    {ASeq : ℕ → Fin s → ∀ k : Fin q, Matrix (Fin (nDim k.succ)) (Fin (nDim k.castSucc)) ℝ}
    {A : Fin s → ∀ k : Fin q, Matrix (Fin (nDim k.succ)) (Fin (nDim k.castSucc)) ℝ}
    (hA : ∀ i k, Tendsto (fun ν ↦ ASeq ν i k) atTop (𝓝 (A i k)))
    {bSeq : ℕ → Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))}
    {b : Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))}
    (hb : ∀ i k, Tendsto (fun ν ↦ bSeq ν i k) atTop (𝓝 (b i k))) :
    let X := liftedConstraintSet s q nDim XHat
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj X (liftedOuter s q nDim (weightedSqLoss (pSeq ν) (tSeq ν)))
        (liftedMap fun i ↦ softplusFeedForwardNet (ASeq ν i) (bSeq ν i) (θSeq ν)))
      (fun ν ↦ compositeOptMap X (liftedOuter s q nDim (weightedSqLoss (pSeq ν) (tSeq ν)))
        (liftedMap fun i ↦ softplusFeedForwardNet (ASeq ν i) (bSeq ν i) (θSeq ν)))
      (compositeObj X (liftedOuter s q nDim (weightedSqLoss p t))
        (liftedMap fun i ↦ reluFeedForwardNet (A i) (b i)))
      (compositeOptMap X (liftedOuter s q nDim (weightedSqLoss p t))
        (liftedMap fun i ↦ reluFeedForwardNet (A i) (b i))) := by
  intro X
  have hp : ∀ i, 0 ≤ p i := fun i ↦ ge_of_tendsto (((continuous_apply i).tendsto p).comp hp_lim)
    (Eventually.of_forall fun ν ↦ hpSeq ν i)
  exact isWeaklyConsistentApprox_lifted_inverseLearning hX_ne hX_cl
    (fun ν ↦ convexOn_weightedSqLoss (hpSeq ν) (tSeq ν)) (convexOn_weightedSqLoss hp t)
    (fun ν _ _ _ ↦ locallyLipschitz_softplusActivation (hθ_pos ν))
    (fun ν _ _ _ γ ↦ isEpiRegularAt_softplusActivation (hθ_pos ν) γ)
    (fun _ _ _ ↦ locallyLipschitz_reluActivation) (fun _ _ _ γ ↦ isEpiRegularAt_reluActivation γ)
    (fun _ _ _ ↦ isActivationSubdiffStable_softplus_relu hθ_pos hθ_lim)
    hA hb (tendstoGamma_weightedSqLoss hpSeq hp_lim ht_lim)
/-- Non-degenerate multi-network (`s = 2`), two-layer (`q = 2`), width-`2` Softplus-to-ReLU
instance establishing joint satisfiability and non-constant network evaluation on `XHat`. -/
theorem exists_nontrivial_softplus_relu_inverseLearning :
    let nDim : Fin 3 → ℕ := fun _ ↦ 2
    ∃ (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
      (hHatSeq : ℕ → EuclideanSpace ℝ (Fin (2 * nDim (Fin.last 2))) → ℝ)
      (hHat : EuclideanSpace ℝ (Fin (2 * nDim (Fin.last 2))) → ℝ)
      (netSeq : ℕ → Fin 2 → FeedForwardNet 2 nDim) (net : Fin 2 → FeedForwardNet 2 nDim)
      (x₀ y₀ : EuclideanSpace ℝ (Fin (nDim 0))),
      let X := liftedConstraintSet 2 2 nDim XHat
      (∀ ν, IsCompositeProblem X (liftedOuter 2 2 nDim (hHatSeq ν)) (liftedMap (netSeq ν))) ∧
      IsCompositeProblem X (liftedOuter 2 2 nDim hHat) (liftedMap net) ∧
      IsWeaklyConsistentApprox
        (fun ν ↦ compositeObj X (liftedOuter 2 2 nDim (hHatSeq ν)) (liftedMap (netSeq ν)))
        (fun ν ↦ compositeOptMap X (liftedOuter 2 2 nDim (hHatSeq ν)) (liftedMap (netSeq ν)))
        (compositeObj X (liftedOuter 2 2 nDim hHat) (liftedMap net))
        (compositeOptMap X (liftedOuter 2 2 nDim hHat) (liftedMap net)) ∧
      x₀ ∈ XHat ∧ y₀ ∈ XHat ∧ (net 0).eval x₀ ≠ (net 0).eval y₀ := by
  intro nDim; let XHat : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hX_ne : XHat.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let p : Fin 2 → ℝ := fun _ ↦ 1; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let θSeq : ℕ → ℝ := fun ν ↦ (ν : ℝ) + 1
  have hθ_pos : ∀ ν, 0 < θSeq ν := fun ν ↦ by dsimp [θSeq]; positivity
  have hθ_lim : Tendsto θSeq atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let A : Fin 2 → ∀ k : Fin 2, Matrix (Fin (nDim k.succ)) (Fin (nDim k.castSucc)) ℝ :=
    fun i _ ↦ (if i = 0 then (1 : ℝ) else 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let b : Fin 2 → ∀ k : Fin 2, EuclideanSpace ℝ (Fin (nDim k.succ)) := fun _ _ ↦ 0
  let net : Fin 2 → FeedForwardNet 2 nDim := fun i ↦ reluFeedForwardNet (A i) (b i)
  have hcvx := convexOn_weightedSqLoss (fun _ : Fin 2 ↦ zero_le_one) e₀
  refine ⟨XHat, fun _ ↦ weightedSqLoss p e₀, weightedSqLoss p e₀,
    fun ν i ↦ softplusFeedForwardNet (A i) (b i) (θSeq ν), net, 0, e₀,
    fun ν ↦ isCompositeProblem_lifted hX_ne Metric.isClosed_closedBall hcvx
      (fun _ _ _ ↦ locallyLipschitz_softplusActivation (hθ_pos ν)),
    isCompositeProblem_lifted hX_ne Metric.isClosed_closedBall hcvx
      (fun _ _ _ ↦ locallyLipschitz_reluActivation),
    isWeaklyConsistentApprox_softplus_relu_networks hX_ne Metric.isClosed_closedBall
      (fun _ _ ↦ zero_le_one) tendsto_const_nhds tendsto_const_nhds hθ_pos hθ_lim
      (fun _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ tendsto_const_nhds),
    Metric.mem_closedBall_self zero_le_one,
    by simp [XHat, e₀, Metric.mem_closedBall, dist_zero_right], fun heq ↦ ?_⟩
  have hl (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      ((net 0).layerMap k v).ofLp 0 = max 0 (v.ofLp 0) := by simp [net, A, b]
  have hev (u : EuclideanSpace ℝ (Fin 2)) :
      ((net 0).eval u).ofLp 0 = max 0 (max 0 (u.ofLp 0)) := by
    change ((net 0).evalUpTo (Fin.succ 1) u).ofLp 0 = _; rw [FeedForwardNet.evalUpTo_succ, hl]
    change max 0 (((net 0).evalUpTo (Fin.succ 0) u).ofLp 0) = _
    rw [FeedForwardNet.evalUpTo_succ, hl]; rfl
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  rw [hev, hev] at h0; simp [e₀] at h0
end Papers.arxiv_2201_05250
