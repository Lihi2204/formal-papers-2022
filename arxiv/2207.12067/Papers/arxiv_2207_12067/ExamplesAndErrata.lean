module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v1),
   https://arxiv.org/abs/2207.12067v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2207_12067.TwoStepRepresentation

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Intended-Domain Instantiations and Source-Errata Counterexamples (`arXiv:2207.12067v1`)

This module provides:

1. **Smooth embedding and intended-domain joint non-vacuity on the 2D torus**:
   On the paper's flagship toroidal world model $G = W = \mathrm{SO}(2) \times \mathrm{SO}(2)
   \cong S^1 \times S^1$ embedded in $W^* = O = \mathbb{R}^4$ via `torusFeatureMap` with
   block-diagonal rotation representation `torusBlockRep`:
   * `circleCoe_isSmoothEmbedding`, `torusFeatureMap_isSmoothEmbedding`: smooth embeddings of
     `Circle` into `ℂ` and `Circle × Circle` into `EuclideanSpace ℝ (Fin 4)`.
   * `torusBlockRep_injective`, `torus_isLinearWorldAction`: Assumption 1 (`IsLinearWorldAction`)
     holds on the 2D torus.
   * `torusHaar`, `torusRolloutMeasure`, `torus_joint_satisfiability`: joint intended-domain
     instantiation verifying that the hypotheses of `prop_inject_univ`, `prop_gmap_univ`,
     `prop_twosteps`, `prop_twosteps_nontrivial`, and `prop_twosteps_faithful` are simultaneously
     satisfied on `Circle × Circle`.
2. **Counterexample to Erratum 1 (Appendix A, Definition of Faithful Group Action)**:
   `torusAction_toPerm_not_surjective` and `torusAction_faithful_not_bijective` show on the 2D
   torus that a faithful action (`actionToPerm` injective) need not be bijective onto
   `Equiv.Perm W`.
3. **Counterexample to Erratum 2 (Section 4 & Appendix B.1, Proposition 1 `prop:twosteps`)**:
   On the compact Lie group $G = \mathrm{SO}(2) \cong S^1$ acting smoothly and linearly on the
   compact 1-manifold $W = S^1 \sqcup S^1$ embedded in $W^* = O = \mathbb{R}^4$ via
   `twoCircleEmbed` with injective representation `firstCircleRotRep` ($R(\theta) \oplus I_2$),
   taking the $G$-invariant support $S_i = \mathrm{range}(\mathrm{inr})$ (on which $G$ acts
   trivially) satisfies every hypothesis of Assumption 1 and Proposition 1, yet every continuous
   minimizer `(ρ, h, d)` restricts on $V = \mathrm{span}(h(b(S_i))) \cong \mathbb{R}^2$ to
   the trivial representation `ρ_V g = 1` (`prop_twosteps_nontrivial_counterexample`).

## Main declarations

* `circleCoe_isSmoothEmbedding`, `torusFeatureMap_isSmoothEmbedding`,
  `torusBlockRep_injective`, `torus_isLinearWorldAction`.
* `torusHaar`, `torusRolloutMeasure`, `torus_joint_satisfiability`.
* `torusAction_toPerm_not_surjective`, `torusAction_faithful_not_bijective`.
* `firstCircleMulAction`, `twoCircleEmbed`, `twoCircleEmbed_isSmoothEmbedding`,
  `firstCircleRotRep`, `firstCircleRotRep_injective`, `twoCircle_isLinearWorldAction`,
  `prop_twosteps_nontrivial_counterexample`.

## Source correspondence

* Section 3, Section 4 (`assum:linearworld`, `main.tex` lines 500–502):
  `torusFeatureMap_isSmoothEmbedding`, `torus_isLinearWorldAction`, `torus_joint_satisfiability`.
* Appendix A (`supplement.tex` lines 168–172): `torusAction_toPerm_not_surjective`,
  `torusAction_faithful_not_bijective`.
* Section 4 & Appendix B.1 (`prop:twosteps`, `main.tex` lines 526–530; `supplement.tex` lines
  219–224): `twoCircle_isLinearWorldAction`, `prop_twosteps_nontrivial_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

open MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal

/-! ### Smooth Embedding and Intended-Domain Joint Satisfiability on the 2D Torus -/

section TorusIntendedDomain

/-- The canonical inclusion `Circle → ℂ` is a smooth (`C^∞`) embedding. -/
theorem circleCoe_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) := contMDiff_coe_sphere
  have himm : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) := by
    refine hcm.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero
      (hcm.mdifferentiableAt (by simp)) ?_
    have hd : HasDerivAt (fun s : ℝ ↦ ((Circle.exp s : Circle) : ℂ))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * (1 * Complex.I)) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp
      simpa only [Circle.coe_exp, one_mul] using h1.comp_ofReal
    change deriv (fun s : ℝ ↦ ((Circle.exp s : Circle) : ℂ)) t ≠ 0
    rw [hd.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  exact ⟨himm, Topology.IsEmbedding.subtypeVal⟩

private noncomputable def complexProdEquivEuclidean4 :
    (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      invFun v := (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
      left_inv p := by
        ext <;> simp
      right_inv v := by
        ext i
        fin_cases i <;> simp
      map_add' p q := by
        ext i
        fin_cases i <;> simp
      map_smul' r p := by
        ext i
        fin_cases i <;> simp }

private noncomputable def complexProdDiffeomorph :
    (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))⟯
      EuclideanSpace ℝ (Fin 4) where
  toEquiv := complexProdEquivEuclidean4.toEquiv
  contMDiff_toFun :=
    complexProdEquivEuclidean4.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_invFun :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      complexProdEquivEuclidean4.symm.toContinuousLinearMap).contDiff.contMDiff.prodMk
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        complexProdEquivEuclidean4.symm.toContinuousLinearMap).contDiff.contMDiff

/-- The canonical 4D toroidal feature map `torusFeatureMap : Circle × Circle → EuclideanSpace ℝ
(Fin 4)` is a smooth (`C^∞`) embedding. -/
theorem torusFeatureMap_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ torusFeatureMap := by
  have hprod : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map (fun c : Circle ↦ (c : ℂ)) (fun c : Circle ↦ (c : ℂ))) :=
    circleCoe_isSmoothEmbedding.prodMap circleCoe_isSmoothEmbedding
  have hcomp := complexProdDiffeomorph.isSmoothEmbedding_comp (by simp) hprod
  have heq : (complexProdDiffeomorph ∘
      Prod.map (fun c : Circle ↦ (c : ℂ)) (fun c : Circle ↦ (c : ℂ))) =
      torusFeatureMap := by
    funext ⟨z₁, z₂⟩
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- The block-diagonal 2D toroidal representation `torusBlockRep` is injective (faithful). -/
theorem torusBlockRep_injective : Function.Injective torusBlockRep := by
  intro g₁ g₂ h
  have hval : (torusBlockRep g₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (torusBlockRep g₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    congrArg Units.val h
  let v : EuclideanSpace ℝ (Fin 4) := !₂[1, 0, 1, 0]
  have hv := congrArg (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ T v) hval
  have h0 : (g₁.1 : ℂ).re = (g₂.1 : ℂ).re := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hv
    simpa [v] using this
  have h1 : (g₁.1 : ℂ).im = (g₂.1 : ℂ).im := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) hv
    simpa [v] using this
  have h2 : (g₁.2 : ℂ).re = (g₂.2 : ℂ).re := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) hv
    simpa [v] using this
  have h3 : (g₁.2 : ℂ).im = (g₂.2 : ℂ).im := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) hv
    simpa [v] using this
  exact Prod.ext (Subtype.ext (Complex.ext h0 h1)) (Subtype.ext (Complex.ext h2 h3))

/-- Assumption 1 (`IsLinearWorldAction`) holds on the 2D torus `Circle × Circle` embedded into
`EuclideanSpace ℝ (Fin 4)` via `torusFeatureMap` and `torusBlockRep`. -/
theorem torus_isLinearWorldAction :
    IsLinearWorldAction ((𝓡 1).prod (𝓡 1)) torusFeatureMap torusBlockRep :=
  ⟨torusFeatureMap_isSmoothEmbedding, torusBlockRep_injective, torusFeatureMap_equivariant⟩

/-- Normalized Haar probability measure on the compact Lie group `Circle × Circle`. -/
noncomputable def torusHaar : Measure (Circle × Circle) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Circle × Circle))

private lemma torusHaar_isHaarMeasure : torusHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private lemma torusHaar_isProbabilityMeasure : IsProbabilityMeasure torusHaar :=
  ⟨by
    rw [torusHaar, ← TopologicalSpace.PositiveCompacts.coe_top (α := Circle × Circle)]
    exact Measure.haarMeasure_self⟩

/-- Two-step rollout probability measure `torusHaar × torusHaar × torusHaar` on
`(Circle × Circle) × (Fin 2 → Circle × Circle)`. -/
noncomputable def torusRolloutMeasure :
    Measure ((Circle × Circle) × (Fin 2 → Circle × Circle)) :=
  torusHaar.prod (Measure.pi fun _ : Fin 2 ↦ torusHaar)

private lemma torusRolloutMeasure_isFiniteMeasure : IsFiniteMeasure torusRolloutMeasure := by
  have : IsProbabilityMeasure torusHaar := torusHaar_isProbabilityMeasure
  unfold torusRolloutMeasure
  infer_instance

private lemma torusRolloutMeasure_map_stepTriple :
    torusRolloutMeasure.map (stepTriple (G := Circle × Circle) (W := Circle × Circle) 0 le_rfl) =
      (torusHaar.prod (torusHaar.prod torusHaar)).withDensity
        (fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
  have : torusHaar.IsHaarMeasure := torusHaar_isHaarMeasure
  have : IsProbabilityMeasure torusHaar := torusHaar_isProbabilityMeasure
  have hfun : stepTriple (G := Circle × Circle) (W := Circle × Circle) 0 le_rfl =
      Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Circle × Circle) := by
    funext ⟨w₀, g⟩
    rfl
  rw [hfun, torusRolloutMeasure,
    ((MeasurePreserving.id torusHaar).prod
      (MeasureTheory.measurePreserving_piFinTwo fun _ : Fin 2 ↦ torusHaar)).map_eq]
  simp

/-- Joint intended-domain satisfiability witness for Propositions 1, 2, and 4 on the 2D torus
`G = W = Circle × Circle`, `Wstar = O = EuclideanSpace ℝ (Fin 4)`: all hypotheses of
`prop_inject_univ`, `prop_gmap_univ`, `prop_twosteps`, `prop_twosteps_nontrivial`, and
`prop_twosteps_faithful` are simultaneously satisfied by `(torusBlockRep, id, id)`. -/
theorem torus_joint_satisfiability :
    let b : Circle × Circle → EuclideanSpace ℝ (Fin 4) := torusFeatureMap
    let ρ : Circle × Circle → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      fun g ↦ (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ (id '' (b '' Set.univ))
    Set.InjOn (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (Set.range b) ∧
      IsGroupStructured b id torusBlockRep.toMonoidHom ∧
      ∃ ρ_V : (Circle × Circle) →ₜ* (V →L[ℝ] V)ˣ,
        (∀ (g : Circle × Circle) (v : V),
          ((ρ_V g : V →L[ℝ] V) v : EuclideanSpace ℝ (Fin 4)) = ρ g v) ∧
        (∃ g : Circle × Circle, ρ_V g ≠ 1) ∧
        Function.Injective ρ_V := by
  have : torusHaar.IsHaarMeasure := torusHaar_isHaarMeasure
  have : IsProbabilityMeasure torusHaar := torusHaar_isProbabilityMeasure
  have : IsFiniteMeasure torusRolloutMeasure := torusRolloutMeasure_isFiniteMeasure
  have hsupp : tsupport (fun _ : (Circle × Circle) × (Circle × Circle) × (Circle × Circle) ↦
      (1 : ℝ)) = Set.univ ×ˢ Set.univ ×ˢ Set.univ := by
    rw [tsupport, Function.support_const one_ne_zero, closure_univ, Set.univ_prod_univ,
      Set.univ_prod_univ]
  have hρ_cont : Continuous
      (fun g : Circle × Circle ↦
        (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) :=
    Units.continuous_val.comp torusBlockRep.continuous
  have hpred_zero : ∀ q : (Circle × Circle) × (Fin 2 → Circle × Circle),
      subseqPredLoss 1 (fun g ↦ (torusBlockRep g : _ →L[ℝ] _)) id
        (rolloutObs torusFeatureMap q.1 q.2) q.2 = 0 := fun q ↦
    subseqPredLoss_eq_zero_of_equivariant 1 (fun i ↦ rolloutStates_succ q.1 q.2 i)
      torusFeatureMap_equivariant
  have hrec0_zero : ∀ q : (Circle × Circle) × (Fin 2 → Circle × Circle),
      subseqReconLoss 0 (fun g ↦ (torusBlockRep g : _ →L[ℝ] _)) id id
        (rolloutObs torusFeatureMap q.1 q.2) q.2 = 0 := fun q ↦
    subseqReconLoss_eq_zero_of_equivariant 0 (fun i ↦ rolloutStates_succ q.1 q.2 i)
      torusFeatureMap_equivariant (fun _ ↦ rfl)
  have hth_zero : ∀ q : (Circle × Circle) × (Fin 2 → Circle × Circle),
      theoryLoss 2 1 (fun g ↦ (torusBlockRep g : _ →L[ℝ] _)) id id
        (rolloutObs torusFeatureMap q.1 q.2) q.2 = 0 := fun q ↦ by
    rw [theoryLoss_def, rolloutObs_def,
      subseqPredLoss_eq_zero_of_equivariant 2 (fun i ↦ rolloutStates_succ q.1 q.2 i)
        torusFeatureMap_equivariant,
      subseqReconLoss_eq_zero_of_equivariant 2 (fun i ↦ rolloutStates_succ q.1 q.2 i)
        torusFeatureMap_equivariant (fun _ ↦ rfl),
      mul_zero, add_zero]
  have hinj := prop_inject_univ torusFeatureMap_isSmoothEmbedding torus_isLinearWorldAction
    (n := 2) (t := 0) le_rfl torusRolloutMeasure torusHaar torusHaar
    continuous_const (fun _ ↦ zero_le_one) torusRolloutMeasure_map_stepTriple hsupp
    (fun g ↦ (torusBlockRep g : _ →L[ℝ] _)) continuous_id continuous_id
    (fun h' d' _ _ ↦ by
      simp only [hrec0_zero, integral_zero]
      exact integral_nonneg fun q ↦ subseqReconLoss_nonneg 0 _ h' d' _ _)
  have hgmap := prop_gmap_univ torusFeatureMap_isSmoothEmbedding torus_isLinearWorldAction
    (n := 2) (t := 0) le_rfl torusRolloutMeasure torusHaar torusHaar
    continuous_const (fun _ ↦ zero_le_one) torusRolloutMeasure_map_stepTriple hsupp
    continuous_id (fun h' _ ↦ by
      simp only [hpred_zero, integral_zero]
      exact integral_nonneg fun q ↦ subseqPredLoss_nonneg 1 _ h' _ _)
  have hfaithful : ∀ g₁ g₂ : Circle × Circle,
      (∀ w ∈ (Set.univ : Set (Circle × Circle)), g₁ • w = g₂ • w) → g₁ = g₂ := by
    intro g₁ g₂ h
    have h1 := h (1, 1) (Set.mem_univ _)
    simpa only [torusAction_smul, mul_one] using h1
  obtain ⟨ρ_V, hres, hρ_inj, _, _⟩ := prop_twosteps_faithful
    torusFeatureMap_isSmoothEmbedding torus_isLinearWorldAction
    (n := 2) (t := 0) (k := 2) le_rfl le_rfl (γ := 1) zero_lt_one
    torusRolloutMeasure torusHaar torusHaar
    continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ Set.mem_univ _) hfaithful
    torusRolloutMeasure_map_stepTriple hsupp hρ_cont continuous_id continuous_id
    (fun ρ' h' d' _ _ _ ↦ by
      simp only [hth_zero, integral_zero]
      exact integral_nonneg fun q ↦ theoryLoss_nonneg zero_le_one 2 ρ' h' d' _ _)
  refine ⟨hinj, hgmap, ρ_V, hres, ?_, hρ_inj⟩
  refine ⟨(-1, 1), fun h1 ↦ ?_⟩
  have hneq : ((-1 : Circle), (1 : Circle)) ≠ (1 : Circle × Circle) := by
    intro heq
    have hfst : (-1 : Circle) = 1 := congrArg Prod.fst heq
    have hre : ((-1 : Circle) : ℂ).re = ((1 : Circle) : ℂ).re :=
      congrArg (fun c : Circle ↦ (c : ℂ).re) hfst
    norm_num at hre
  exact hneq (hρ_inj (h1.trans (map_one ρ_V).symm))

end TorusIntendedDomain

/-! ### Erratum 1 Counterexample: Faithful Action Need Not Be Bijective onto `Sym(X)` -/

section ErratumFaithfulAction

/-- Counterexample to the bijectivity claim in the definition of faithful group action
(`supplement.tex`, lines 168–172): on the paper's 2D torus `Circle × Circle`, the induced
permutation homomorphism `actionToPerm` is not surjective onto `Equiv.Perm (Circle × Circle)`
(a transposition of two distinct points fixes a third point, whereas every non-identity torus
translation is fixed-point-free). -/
theorem torusAction_toPerm_not_surjective :
    ¬ Function.Surjective (actionToPerm (Circle × Circle) (Circle × Circle)) := by
  classical
  intro hsurj
  let p₁ : Circle × Circle := (1, 1)
  let p₂ : Circle × Circle := (-1, 1)
  let p₃ : Circle × Circle := (1, -1)
  have hneg1_ne_1 : (-1 : Circle) ≠ 1 := by
    intro h
    have hre : ((-1 : Circle) : ℂ).re = ((1 : Circle) : ℂ).re :=
      congrArg (fun c : Circle ↦ (c : ℂ).re) h
    norm_num at hre
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hneg1_ne_1 (congrArg Prod.fst h).symm
  have hp₃₁ : p₃ ≠ p₁ := fun h ↦ hneg1_ne_1 (congrArg Prod.snd h)
  have hp₃₂ : p₃ ≠ p₂ := fun h ↦ hneg1_ne_1 (congrArg Prod.snd h)
  obtain ⟨g, hg⟩ := hsurj (Equiv.swap p₁ p₂)
  have hfix3 : g • p₃ = p₃ := by
    have h3 := congrArg (fun σ : Equiv.Perm (Circle × Circle) ↦ σ p₃) hg
    simpa only [actionToPerm_apply, Equiv.swap_apply_of_ne_of_ne hp₃₁ hp₃₂] using h3
  have hg_one : g = 1 := by
    have hmul : g * p₃ = p₃ := hfix3
    exact mul_right_cancel (hmul.trans (one_mul p₃).symm)
  have hmove1 : g • p₁ = p₂ := by
    have h1 := congrArg (fun σ : Equiv.Perm (Circle × Circle) ↦ σ p₁) hg
    simpa only [actionToPerm_apply, Equiv.swap_apply_left] using h1
  rw [hg_one, one_smul] at hmove1
  exact hp₁₂ hmove1

/-- The translation action of `Circle × Circle` on itself is faithful (`IsFaithfulAction`) yet its
induced homomorphism to `Equiv.Perm (Circle × Circle)` is not bijective. -/
theorem torusAction_faithful_not_bijective :
    IsFaithfulAction (Circle × Circle) (Circle × Circle) ∧
      ¬ Function.Bijective (actionToPerm (Circle × Circle) (Circle × Circle)) :=
  ⟨torusAction_isFaithful, fun hbij ↦ torusAction_toPerm_not_surjective hbij.2⟩

end ErratumFaithfulAction

/-! ### Erratum 2 Counterexample: Trivial `ρ_V` in Proposition 1 when `G` Fixes `S_i` -/

section ErratumTwoStepsNontrivial

/-- Action of `Circle` on the disjoint union `Circle ⊕ Circle` rotating the left component and
fixing the right component pointwise. -/
@[instance_reducible]
noncomputable def firstCircleMulAction : MulAction Circle (Circle ⊕ Circle) where
  smul g
    | Sum.inl c => Sum.inl (g * c)
    | Sum.inr c => Sum.inr c
  one_smul w := by
    cases w with
    | inl c => exact congrArg Sum.inl (one_mul c)
    | inr c => rfl
  mul_smul g₁ g₂ w := by
    cases w with
    | inl c => exact congrArg Sum.inl (mul_assoc g₁ g₂ c)
    | inr c => rfl

/-- Scoped instance equipping `Circle ⊕ Circle` with `firstCircleMulAction` for the Proposition 1
counterexample. -/
noncomputable scoped instance instMulActionCircleTwoCircle :
    MulAction Circle (Circle ⊕ Circle) :=
  firstCircleMulAction

/-- Smooth embedding of `Circle ⊕ Circle` into `EuclideanSpace ℝ (Fin 4)` placing the left copy on
the `(0, 1)` unit circle and the right copy on the `(2, 3)` unit circle. -/
noncomputable def twoCircleEmbed : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 4) :=
  Sum.elim
    (fun c ↦ !₂[(c : ℂ).re, (c : ℂ).im, 0, 0])
    (fun c ↦ !₂[0, 0, (c : ℂ).re, (c : ℂ).im])

private noncomputable def embLeftCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun z := !₂[z.re, z.im, 0, 0]
      map_add' z w := by ext i; fin_cases i <;> simp
      map_smul' r z := by ext i; fin_cases i <;> simp }

private noncomputable def embRightCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun z := !₂[0, 0, z.re, z.im]
      map_add' z w := by ext i; fin_cases i <;> simp
      map_smul' r z := by ext i; fin_cases i <;> simp }

private lemma embLeftCLM_injective : Function.Injective embLeftCLM := by
  intro z w h
  have h0 : z.re = w.re := by simpa [embLeftCLM] using congrArg (fun v ↦ v 0) h
  have h1 : z.im = w.im := by simpa [embLeftCLM] using congrArg (fun v ↦ v 1) h
  exact Complex.ext h0 h1

private lemma embRightCLM_injective : Function.Injective embRightCLM := by
  intro z w h
  have h2 : z.re = w.re := by simpa [embRightCLM] using congrArg (fun v ↦ v 2) h
  have h3 : z.im = w.im := by simpa [embRightCLM] using congrArg (fun v ↦ v 3) h
  exact Complex.ext h2 h3

private lemma twoCircleEmbed_injective : Function.Injective twoCircleEmbed := by
  intro x y hxy
  cases x with
  | inl c₁ =>
    cases y with
    | inl c₂ =>
      congr 1
      exact Subtype.ext (embLeftCLM_injective hxy)
    | inr c₂ =>
      have h0 : (c₁ : ℂ).re = 0 := by simpa [twoCircleEmbed] using congrArg (fun v ↦ v 0) hxy
      have h1 : (c₁ : ℂ).im = 0 := by simpa [twoCircleEmbed] using congrArg (fun v ↦ v 1) hxy
      exact absurd (Complex.ext h0 h1) (Circle.coe_ne_zero c₁)
  | inr c₁ =>
    cases y with
    | inl c₂ =>
      have h2 : (c₁ : ℂ).re = 0 := by simpa [twoCircleEmbed] using congrArg (fun v ↦ v 2) hxy
      have h3 : (c₁ : ℂ).im = 0 := by simpa [twoCircleEmbed] using congrArg (fun v ↦ v 3) hxy
      exact absurd (Complex.ext h2 h3) (Circle.coe_ne_zero c₁)
    | inr c₂ =>
      congr 1
      exact Subtype.ext (embRightCLM_injective hxy)

/-- `twoCircleEmbed : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 4)` is a smooth (`C^∞`) embedding of
the compact 1-manifold `Circle ⊕ Circle`. -/
theorem twoCircleEmbed_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ twoCircleEmbed := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) := contMDiff_coe_sphere
  have hL : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun c : Circle ↦ embLeftCLM (c : ℂ)) :=
    embLeftCLM.contDiff.contMDiff.comp hcoe
  have hR : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun c : Circle ↦ embRightCLM (c : ℂ)) :=
    embRightCLM.contDiff.contMDiff.comp hcoe
  have hcm : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ twoCircleEmbed :=
    hL.sumElim hR
  have himm : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ twoCircleEmbed := by
    refine hcm.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
    cases x with
    | inl c =>
      have hinl_imm :=
        (Manifold.IsSmoothEmbedding.sumInl (I := 𝓡 1) (M := Circle) (M' := Circle)
          (n := ∞)).isImmersion
      have hinl_inj : Function.Injective
          (mfderiv (𝓡 1) (𝓡 1) (Sum.inl : Circle → Circle ⊕ Circle) c) :=
        hinl_imm.mfderiv_injective (by simp) c
      have hinl_surj : Function.Surjective
          (mfderiv (𝓡 1) (𝓡 1) (Sum.inl : Circle → Circle ⊕ Circle) c) :=
        LinearMap.injective_iff_surjective.mp hinl_inj
      have hcomp_eq : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (twoCircleEmbed ∘ Sum.inl) c =
          (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) twoCircleEmbed (Sum.inl c)).comp
            (mfderiv (𝓡 1) (𝓡 1) (Sum.inl : Circle → Circle ⊕ Circle) c) :=
        mfderiv_comp c (hcm.mdifferentiableAt (by simp))
          (hinl_imm.contMDiff.mdifferentiableAt (by simp))
      have hL_eq : twoCircleEmbed ∘ (Sum.inl : Circle → Circle ⊕ Circle) =
          (fun z : ℂ ↦ embLeftCLM z) ∘ (fun c : Circle ↦ (c : ℂ)) := rfl
      have hL_inj : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) embLeftCLM (c : ℂ)) := by
        rw [mfderiv_eq_fderiv, embLeftCLM.fderiv]
        exact (NormedSpace.fromTangentSpace (embLeftCLM (c : ℂ))).symm.injective.comp
          (embLeftCLM_injective.comp (NormedSpace.fromTangentSpace (c : ℂ)).injective)
      have hcomp_inj : Function.Injective
          ((mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) twoCircleEmbed (Sum.inl c)).comp
            (mfderiv (𝓡 1) (𝓡 1) (Sum.inl : Circle → Circle ⊕ Circle) c)) := by
        rw [← hcomp_eq, hL_eq,
          mfderiv_comp c
            ((embLeftCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
            (hcoe.mdifferentiableAt (by simp))]
        exact hL_inj.comp
          (circleCoe_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) c)
      intro v w hvw
      obtain ⟨u, rfl⟩ := hinl_surj v
      obtain ⟨u', rfl⟩ := hinl_surj w
      exact congrArg (mfderiv (𝓡 1) (𝓡 1) (Sum.inl : Circle → Circle ⊕ Circle) c)
        (hcomp_inj (by simpa only [ContinuousLinearMap.comp_apply] using hvw))
    | inr c =>
      have hinr_imm :=
        (Manifold.IsSmoothEmbedding.sumInr (I := 𝓡 1) (M := Circle) (M' := Circle)
          (n := ∞)).isImmersion
      have hinr_inj : Function.Injective
          (mfderiv (𝓡 1) (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) c) :=
        hinr_imm.mfderiv_injective (by simp) c
      have hinr_surj : Function.Surjective
          (mfderiv (𝓡 1) (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) c) :=
        LinearMap.injective_iff_surjective.mp hinr_inj
      have hcomp_eq : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (twoCircleEmbed ∘ Sum.inr) c =
          (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) twoCircleEmbed (Sum.inr c)).comp
            (mfderiv (𝓡 1) (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) c) :=
        mfderiv_comp c (hcm.mdifferentiableAt (by simp))
          (hinr_imm.contMDiff.mdifferentiableAt (by simp))
      have hR_eq : twoCircleEmbed ∘ (Sum.inr : Circle → Circle ⊕ Circle) =
          (fun z : ℂ ↦ embRightCLM z) ∘ (fun c : Circle ↦ (c : ℂ)) := rfl
      have hR_inj : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) embRightCLM (c : ℂ)) := by
        rw [mfderiv_eq_fderiv, embRightCLM.fderiv]
        exact (NormedSpace.fromTangentSpace (embRightCLM (c : ℂ))).symm.injective.comp
          (embRightCLM_injective.comp (NormedSpace.fromTangentSpace (c : ℂ)).injective)
      have hcomp_inj : Function.Injective
          ((mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) twoCircleEmbed (Sum.inr c)).comp
            (mfderiv (𝓡 1) (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) c)) := by
        rw [← hcomp_eq, hR_eq,
          mfderiv_comp c
            ((embRightCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
            (hcoe.mdifferentiableAt (by simp))]
        exact hR_inj.comp
          (circleCoe_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) c)
      intro v w hvw
      obtain ⟨u, rfl⟩ := hinr_surj v
      obtain ⟨u', rfl⟩ := hinr_surj w
      exact congrArg (mfderiv (𝓡 1) (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) c)
        (hcomp_inj (by simpa only [ContinuousLinearMap.comp_apply] using hvw))
  exact ⟨himm, (hcm.continuous.isClosedEmbedding twoCircleEmbed_injective).isEmbedding⟩

/-- Continuous injective linear representation of `Circle` on `EuclideanSpace ℝ (Fin 4)` acting by
planar rotation on coordinates `(0, 1)` and as the identity on coordinates `(2, 3)`. -/
noncomputable def firstCircleRotRep :
    Circle →ₜ* (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))ˣ where
  toFun g := torusBlockRep (g, 1)
  map_one' := by
    change torusBlockRep (1, 1) = 1
    rw [← Prod.one_eq_mk, map_one]
  map_mul' g₁ g₂ := by
    change torusBlockRep (g₁ * g₂, 1) = torusBlockRep (g₁, 1) * torusBlockRep (g₂, 1)
    rw [← map_mul, Prod.mk_mul_mk, mul_one]
  continuous_toFun := torusBlockRep.continuous.comp (continuous_id.prodMk continuous_const)

/-- `firstCircleRotRep` is injective (faithful) on `EuclideanSpace ℝ (Fin 4)`. -/
theorem firstCircleRotRep_injective : Function.Injective firstCircleRotRep := by
  intro g₁ g₂ h
  have hpair : (g₁, (1 : Circle)) = (g₂, (1 : Circle)) := torusBlockRep_injective h
  exact congrArg Prod.fst hpair

private lemma twoCircleEmbed_equivariant (g : Circle) (w : Circle ⊕ Circle) :
    twoCircleEmbed (g • w) =
      (firstCircleRotRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (twoCircleEmbed w) := by
  cases w with
  | inl c =>
    change twoCircleEmbed (Sum.inl (g * c)) =
      (torusBlockRep (g, 1) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (twoCircleEmbed (Sum.inl c))
    ext i
    fin_cases i <;>
      simp [twoCircleEmbed, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    ring
  | inr c =>
    change twoCircleEmbed (Sum.inr c) =
      (torusBlockRep (g, 1) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (twoCircleEmbed (Sum.inr c))
    ext i
    fin_cases i <;>
      simp [twoCircleEmbed]

/-- Assumption 1 (`IsLinearWorldAction`) holds for `Circle` acting on `Circle ⊕ Circle` via
`twoCircleEmbed` and `firstCircleRotRep`. -/
theorem twoCircle_isLinearWorldAction :
    IsLinearWorldAction (𝓡 1) twoCircleEmbed firstCircleRotRep :=
  ⟨twoCircleEmbed_isSmoothEmbedding, firstCircleRotRep_injective, twoCircleEmbed_equivariant⟩

private noncomputable def circleHaar : Measure Circle :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

private lemma circleHaar_isHaarMeasure : circleHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private lemma circleHaar_isProbabilityMeasure : IsProbabilityMeasure circleHaar :=
  ⟨by
    rw [circleHaar, ← TopologicalSpace.PositiveCompacts.coe_top (α := Circle)]
    exact Measure.haarMeasure_self⟩

private lemma twoCircle_borelSpace : BorelSpace (Circle ⊕ Circle) := by
  constructor
  refine le_antisymm ?_ ?_
  · have h_inl : ∀ t : Set Circle, MeasurableSet t →
        MeasurableSet[borel (Circle ⊕ Circle)] (Sum.inl '' t) := by
      intro t ht
      rw [BorelSpace.measurable_eq (α := Circle)] at ht
      induction ht with
      | basic u hu =>
        exact MeasurableSpace.measurableSet_generateFrom (isOpenMap_inl _ hu)
      | empty =>
        simp
      | compl u _ hu =>
        have hcompl : (Sum.inl : Circle → Circle ⊕ Circle) '' uᶜ =
            Set.range Sum.inl \ (Sum.inl '' u) := by
          ext x
          cases x with
          | inl c => simp
          | inr c => simp
        rw [hcompl]
        exact (MeasurableSpace.measurableSet_generateFrom isOpen_range_inl).diff hu
      | iUnion f _ hf =>
        rw [Set.image_iUnion]
        exact MeasurableSet.iUnion hf
    have h_inr : ∀ t : Set Circle, MeasurableSet t →
        MeasurableSet[borel (Circle ⊕ Circle)] (Sum.inr '' t) := by
      intro t ht
      rw [BorelSpace.measurable_eq (α := Circle)] at ht
      induction ht with
      | basic u hu =>
        exact MeasurableSpace.measurableSet_generateFrom (isOpenMap_inr _ hu)
      | empty =>
        simp
      | compl u _ hu =>
        have hcompl : (Sum.inr : Circle → Circle ⊕ Circle) '' uᶜ =
            Set.range Sum.inr \ (Sum.inr '' u) := by
          ext x
          cases x with
          | inl c => simp
          | inr c => simp
        rw [hcompl]
        exact (MeasurableSpace.measurableSet_generateFrom isOpen_range_inr).diff hu
      | iUnion f _ hf =>
        rw [Set.image_iUnion]
        exact MeasurableSet.iUnion hf
    intro s hs
    rw [measurableSet_sum_iff] at hs
    have hunion : s =
        (Sum.inl '' ((Sum.inl : Circle → Circle ⊕ Circle) ⁻¹' s)) ∪
          (Sum.inr '' ((Sum.inr : Circle → Circle ⊕ Circle) ⁻¹' s)) := by
      ext x
      cases x <;> simp
    rw [hunion]
    exact (h_inl _ hs.1).union (h_inr _ hs.2)
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ measurableSet_sum_iff.mpr ?_
    exact ⟨(hU.preimage continuous_inl).measurableSet, (hU.preimage continuous_inr).measurableSet⟩

private lemma twoCircleMeasure_isOpenPosMeasure :
    (circleHaar.map (Sum.inl : Circle → Circle ⊕ Circle) +
      circleHaar.map (Sum.inr : Circle → Circle ⊕ Circle)).IsOpenPosMeasure := by
  have : circleHaar.IsHaarMeasure := circleHaar_isHaarMeasure
  have : BorelSpace (Circle ⊕ Circle) := twoCircle_borelSpace
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  rw [add_apply]
  cases x with
  | inl c =>
    have hpos : 0 < circleHaar.map (Sum.inl : Circle → Circle ⊕ Circle) U := by
      rw [Measure.map_apply measurable_inl hU.measurableSet]
      exact (hU.preimage continuous_inl).measure_pos circleHaar ⟨c, hx⟩
    exact (lt_of_lt_of_le hpos (le_self_add)).ne'
  | inr c =>
    have hpos : 0 < circleHaar.map (Sum.inr : Circle → Circle ⊕ Circle) U := by
      rw [Measure.map_apply measurable_inr hU.measurableSet]
      exact (hU.preimage continuous_inr).measure_pos circleHaar ⟨c, hx⟩
    exact (lt_of_lt_of_le hpos (le_add_self)).ne'

/-- Compiling counterexample to the non-triviality conclusion of Proposition 1 (`prop:twosteps`,
`supplement.tex` lines 219–224; `main.tex` lines 526–530): on the compact Lie group `G = Circle`
acting on the compact 1-manifold `W = Circle ⊕ Circle` via `twoCircleEmbed` and the injective
representation `firstCircleRotRep`, there exist a positive finite Borel measure `μ` on `W`,
Haar probability measure `μ_G` on `G`, continuous nonnegative density `p` with `G`-invariant
support `S_i = Set.range Sum.inr`, rollout probability measure `ν`, and continuous minimizer
`(ρ, h, d)` of `E[L_pred^2 + L_rec^2]` satisfying all hypotheses of Assumption 1 and Proposition 1,
yet every restricted representation `ρ_V : Circle →ₜ* (V →L[ℝ] V)ˣ` on
`V = Submodule.span ℝ (h '' (twoCircleEmbed '' S_i))` is identically trivial (`∀ g, ρ_V g = 1`),
even though `dim V = 2` (in particular `h '' (b '' S_i)` is non-trivial). -/
theorem prop_twosteps_nontrivial_counterexample :
    BorelSpace (Circle ⊕ Circle) ∧
    ∃ (ν : Measure ((Circle ⊕ Circle) × (Fin 2 → Circle)))
      (μ : Measure (Circle ⊕ Circle))
      (μ_G : Measure Circle)
      (p : (Circle ⊕ Circle) × Circle × Circle → ℝ)
      (S_i : Set (Circle ⊕ Circle))
      (ρ : Circle → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (d : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsFiniteMeasure ν ∧
      μ.IsOpenPosMeasure ∧ SFinite μ ∧
      μ_G.IsHaarMeasure ∧ IsProbabilityMeasure μ_G ∧
      Continuous p ∧ (∀ x, 0 ≤ p x) ∧
      (∀ (g : Circle) (w : Circle ⊕ Circle), w ∈ S_i → g • w ∈ S_i) ∧
      ν.map (stepTriple (G := Circle) (W := Circle ⊕ Circle) 0 le_rfl) =
        (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
      tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ ∧
      Continuous ρ ∧ Continuous h ∧ Continuous d ∧
      (∀ (ρ' : Circle → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (h' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (d' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
        Continuous ρ' → Continuous h' → Continuous d' →
        ∫ q, theoryLoss 2 1 ρ h d (rolloutObs twoCircleEmbed q.1 q.2) q.2 ∂ν ≤
          ∫ q, theoryLoss 2 1 ρ' h' d' (rolloutObs twoCircleEmbed q.1 q.2) q.2 ∂ν) ∧
      (let V : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
        Submodule.span ℝ (h '' (twoCircleEmbed '' S_i))
        ∀ ρ_V : Circle →ₜ* (V →L[ℝ] V)ˣ,
          (∀ (g : Circle) (v : V),
            ((ρ_V g : V →L[ℝ] V) v : EuclideanSpace ℝ (Fin 4)) = ρ g v) →
          ∀ g : Circle, ρ_V g = 1) := by
  have : circleHaar.IsHaarMeasure := circleHaar_isHaarMeasure
  have : IsProbabilityMeasure circleHaar := circleHaar_isProbabilityMeasure
  have : BorelSpace (Circle ⊕ Circle) := twoCircle_borelSpace
  let μL : Measure (Circle ⊕ Circle) := circleHaar.map (Sum.inl : Circle → Circle ⊕ Circle)
  let μR : Measure (Circle ⊕ Circle) := circleHaar.map (Sum.inr : Circle → Circle ⊕ Circle)
  let μ : Measure (Circle ⊕ Circle) := μL + μR
  have hμL_fin : IsFiniteMeasure μL := Measure.isFiniteMeasure_map circleHaar Sum.inl
  have hμR_fin : IsFiniteMeasure μR := Measure.isFiniteMeasure_map circleHaar Sum.inr
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_open : μ.IsOpenPosMeasure := twoCircleMeasure_isOpenPosMeasure
  let ν : Measure ((Circle ⊕ Circle) × (Fin 2 → Circle)) :=
    μR.prod (Measure.pi fun _ : Fin 2 ↦ circleHaar)
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let p : (Circle ⊕ Circle) × Circle × Circle → ℝ :=
    fun x ↦ Sum.elim (fun _ : Circle ↦ (0 : ℝ)) (fun _ : Circle ↦ (1 : ℝ)) x.1
  let S_i : Set (Circle ⊕ Circle) := Set.range Sum.inr
  let ρ : Circle → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun g ↦ (firstCircleRotRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  have hp_cont : Continuous p :=
    (Continuous.sumElim continuous_const continuous_const).comp continuous_fst
  have hp_nonneg : ∀ x, 0 ≤ p x := by
    rintro ⟨w, g₁, g₂⟩
    cases w <;> simp [p]
  have hS_inv : ∀ (g : Circle) (w : Circle ⊕ Circle), w ∈ S_i → g • w ∈ S_i := by
    rintro g _ ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  have hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ := by
    have hfun : Function.support p = S_i ×ˢ Set.univ ×ˢ Set.univ := by
      ext ⟨w, g₁, g₂⟩
      cases w <;> simp [p, S_i, Function.mem_support]
    have hclosed : IsClosed (S_i ×ˢ (Set.univ : Set Circle) ×ˢ (Set.univ : Set Circle)) :=
      (IsClosed.prod isClosed_range_inr (isClosed_univ.prod isClosed_univ))
    rw [tsupport, hfun, hclosed.closure_eq]
  have hdist : ν.map (stepTriple (G := Circle) (W := Circle ⊕ Circle) 0 le_rfl) =
      (μ.prod (circleHaar.prod circleHaar)).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    have hstep : stepTriple (G := Circle) (W := Circle ⊕ Circle) 0 le_rfl =
        Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Circle) := by
      funext ⟨w₀, g⟩
      rfl
    have hmap : ν.map (stepTriple (G := Circle) (W := Circle ⊕ Circle) 0 le_rfl) =
        μR.prod (circleHaar.prod circleHaar) := by
      rw [hstep]
      exact ((MeasurePreserving.id μR).prod
        (MeasureTheory.measurePreserving_piFinTwo fun _ : Fin 2 ↦ circleHaar)).map_eq
    rw [hmap]
    have hind : (fun x : (Circle ⊕ Circle) × Circle × Circle ↦ ENNReal.ofReal (p x)) =
        (S_i ×ˢ Set.univ ×ˢ Set.univ).indicator
          (1 : (Circle ⊕ Circle) × Circle × Circle → ℝ≥0∞) := by
      funext ⟨w, g₁, g₂⟩
      cases w <;> simp [p, S_i, Set.indicator]
    rw [hind, withDensity_indicator (measurableSet_range_inr.prod
      (MeasurableSet.univ.prod MeasurableSet.univ)), withDensity_one]
    have hμL_zero : (μL.prod (circleHaar.prod circleHaar)).restrict
        (S_i ×ˢ Set.univ ×ˢ Set.univ) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.prod_prod]
      have hL0 : μL S_i = 0 := by
        rw [Measure.map_apply measurable_inl measurableSet_range_inr]
        have hempty : (Sum.inl : Circle → Circle ⊕ Circle) ⁻¹' S_i = ∅ := by
          ext c
          simp [S_i]
        rw [hempty, measure_empty]
      rw [hL0, zero_mul]
    have hμR_full : (μR.prod (circleHaar.prod circleHaar)).restrict
        (S_i ×ˢ Set.univ ×ˢ Set.univ) = μR.prod (circleHaar.prod circleHaar) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have hcompl : (S_i ×ˢ (Set.univ : Set Circle) ×ˢ (Set.univ : Set Circle))ᶜ =
          (Set.range (Sum.inl : Circle → Circle ⊕ Circle)) ×ˢ Set.univ ×ˢ Set.univ := by
        ext ⟨w, g₁, g₂⟩
        cases w <;> simp [S_i]
      rw [ae_iff]
      change (μR.prod (circleHaar.prod circleHaar))
        ((S_i ×ˢ (Set.univ : Set Circle) ×ˢ (Set.univ : Set Circle))ᶜ) = 0
      rw [hcompl, Measure.prod_prod]
      have hR0 : μR (Set.range (Sum.inl : Circle → Circle ⊕ Circle)) = 0 := by
        rw [Measure.map_apply measurable_inr measurableSet_range_inl]
        have hempty : (Sum.inr : Circle → Circle ⊕ Circle) ⁻¹' Set.range Sum.inl = ∅ := by
          ext c
          simp
        rw [hempty, measure_empty]
      rw [hR0, zero_mul]
    rw [Measure.add_prod, Measure.restrict_add, hμL_zero, hμR_full, zero_add]
  have hρ_cont : Continuous ρ := Units.continuous_val.comp firstCircleRotRep.continuous
  have hth_zero : ∀ q : (Circle ⊕ Circle) × (Fin 2 → Circle),
      theoryLoss 2 1 ρ id id (rolloutObs twoCircleEmbed q.1 q.2) q.2 = 0 := fun q ↦ by
    rw [theoryLoss_def, rolloutObs_def,
      subseqPredLoss_eq_zero_of_equivariant 2 (fun i ↦ rolloutStates_succ q.1 q.2 i)
        twoCircleEmbed_equivariant,
      subseqReconLoss_eq_zero_of_equivariant 2 (fun i ↦ rolloutStates_succ q.1 q.2 i)
        twoCircleEmbed_equivariant (fun _ ↦ rfl),
      mul_zero, add_zero]
  refine ⟨twoCircle_borelSpace, ν, μ, circleHaar, p, S_i, ρ, id, id,
    hν_fin, hμ_open, inferInstance, circleHaar_isHaarMeasure, circleHaar_isProbabilityMeasure,
    hp_cont, hp_nonneg, hS_inv, hdist, hsupp, hρ_cont, continuous_id, continuous_id, ?_, ?_⟩
  · intro ρ' h' d' _ _ _
    simp only [hth_zero, integral_zero]
    exact integral_nonneg fun q ↦ theoryLoss_nonneg zero_le_one 2 ρ' h' d' _ _
  · dsimp only
    intro ρ_V hρ_V g
    apply Units.ext
    ext v i
    have hv_fix : ρ g (v : EuclideanSpace ℝ (Fin 4)) = v := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
      · rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
        exact (twoCircleEmbed_equivariant g (Sum.inr c)).symm
      · simp
      · intro x y _ _ hx hy
        rw [map_add, hx, hy]
      · intro a x _ hx
        rw [map_smul, hx]
    have hval := hρ_V g v
    rw [hv_fix] at hval
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) hval

end ErratumTwoStepsNontrivial

end Papers.arxiv_2207_12067
