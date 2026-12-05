module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2205_04543.BoundedAndContinuous
public import Papers.arxiv_2205_04543.ComparisonLipschitz

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Compactness Criteria in Generalized Lipschitz Spaces on Arbitrary Domains

This module formalizes Conditions (LDS) and (L) on the off-diagonal metric space $\tilde{X}$, their
equivalence with open-set and closed-set cover formulations and with Conditions (DS) and (B) under
de Leeuw's difference-quotient map, the resulting precompactness criteria on arbitrary metric
domains for $\mathrm{Lip}_\varphi(X, E)$, $\mathrm{Lip}_0(X, E)$, and $\mathrm{BLip}_\varphi(X, E)$,
and the counterexamples showing that open covers cannot be restricted to open balls and that
boundedness of $\mathrm{BLip}(X, \mathbb{R})$ subsets together with $\mathrm{Lip}(X, \mathbb{R})$
precompactness does not imply precompactness in $\mathrm{BLip}(X, \mathbb{R})$, proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2205_04543.SatisfiesConditionLDS`,
  `Papers.arxiv_2205_04543.SatisfiesConditionL`,
  `Papers.arxiv_2205_04543.SatisfiesConditionLDSOpen`,
  `Papers.arxiv_2205_04543.SatisfiesConditionLDSClosed`,
  `Papers.arxiv_2205_04543.SatisfiesConditionLOpen`,
  `Papers.arxiv_2205_04543.SatisfiesConditionLClosed`: vector and scalar difference-quotient
  finite-cover oscillation conditions on $\tilde{X}$, together with their open and closed variants.
* `Papers.arxiv_2205_04543.satisfiesConditionL_iff_conditionB_deLeeuw`,
  `Papers.arxiv_2205_04543.satisfiesConditionLDS_iff_conditionDS_deLeeuw`,
  `Papers.arxiv_2205_04543.satisfiesConditionL_lipSpace_iff_open`,
  `Papers.arxiv_2205_04543.satisfiesConditionL_lipSpace_iff_closed`,
  `Papers.arxiv_2205_04543.satisfiesConditionLDS_lipSpace_iff_open`,
  `Papers.arxiv_2205_04543.satisfiesConditionLDS_lipSpace_iff_closed`: de Leeuw bridges and
  open/closed cover regularity equivalences.
* `Papers.arxiv_2205_04543.totallyBounded_lipSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_lipSpace_finiteDimensional_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_lipSpace_pi_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_lipZeroSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_lipZeroSpace_pi_iff`: precompactness criteria in
  $\mathrm{Lip}_\varphi(X, E)$ and $\mathrm{Lip}_0(X, E)$ on arbitrary metric spaces.
* `Papers.arxiv_2205_04543.tentIccLip`,
  `Papers.arxiv_2205_04543.exists_ball_osc_eq_two_tentIccLip`,
  `Papers.arxiv_2205_04543.exists_ball_osc_eq_one_tentIccLip_pair`: counterexample on $[0, 2]$
  refuting open-ball replacements in Conditions (LDS) and (L).
* `Papers.arxiv_2205_04543.totallyBounded_blipSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_blipSpace_finiteDimensional_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_blipSpace_pi_iff`: precompactness criteria in
  $\mathrm{BLip}_\varphi(X, E)$ on arbitrary metric spaces.
* `Papers.arxiv_2205_04543.movingTentBLip`, `Papers.arxiv_2205_04543.movingTentBLipSet`,
  `Papers.arxiv_2205_04543.movingTentLipSet`,
  `Papers.arxiv_2205_04543.totallyBounded_movingTentLipSet`,
  `Papers.arxiv_2205_04543.not_satisfiesConditionB_sub_movingTentBLipSet`,
  `Papers.arxiv_2205_04543.not_satisfiesConditionDS_movingTentBLipSet`,
  `Papers.arxiv_2205_04543.isBounded_movingTentBLipSet`,
  `Papers.arxiv_2205_04543.not_totallyBounded_movingTentBLipSet`: moving-tent example on
  $\mathbb{R}$ demonstrating necessity of Conditions (B) and (DS) in $\mathrm{BLip}_\varphi(X, E)$.

## Source correspondence

* §5.4 (Conditions (LDS) and (L), Remark 22):
  `SatisfiesConditionLDS`, `satisfiesConditionLDS_iff`, `SatisfiesConditionL`,
  `SatisfiesConditionLDSOpen`, `SatisfiesConditionLDSClosed`, `SatisfiesConditionLOpen`,
  `SatisfiesConditionLClosed`, `satisfiesConditionL_iff_conditionB_deLeeuw`,
  `satisfiesConditionL_sub_iff_conditionB_deLeeuw`,
  `satisfiesConditionLDS_iff_conditionDS_deLeeuw`,
  `satisfiesConditionL_lipSpace_iff_open`, `satisfiesConditionL_lipSpace_iff_closed`,
  `satisfiesConditionLDS_lipSpace_iff_open`, `satisfiesConditionLDS_lipSpace_iff_closed`,
  `satisfiesConditionL_blipSpace_iff_open`, `satisfiesConditionL_blipSpace_iff_closed`,
  `satisfiesConditionLDS_blipSpace_iff_open`, `satisfiesConditionLDS_blipSpace_iff_closed`.
* §5.5 (Theorem 23 `\label{thm:compact_in_Lip}`, Theorem 24 `\label{thm:compact_in_Lip2}`,
  Remark 25 `\label{rem:Lip_0}`): `totallyBounded_evalSection_lipSpace_iff`,
  `totallyBounded_lipSpace_iff`, `isCompact_closure_lipSpace_iff`,
  `totallyBounded_lipSpace_finiteDimensional_iff`, `totallyBounded_lipSpace_pi_iff`,
  `totallyBounded_lipSpace_euclideanSpace_iff`, `totallyBounded_lipZeroSpace_iff`,
  `totallyBounded_lipZeroSpace_finiteDimensional_iff`, `totallyBounded_lipZeroSpace_pi_iff`,
  `totallyBounded_lipZeroSpace_euclideanSpace_iff`.
* §5.5 (Example 26 `\label{ex:balls_open_sets}`): `tentIccLip`,
  `exists_ball_osc_eq_two_tentIccLip`, `not_exists_openBall_cover_lds_tentIccLip`,
  `totallyBounded_tentIccLip_pair`, `exists_ball_osc_eq_one_tentIccLip_pair`,
  `not_exists_openBall_cover_l_sub_tentIccLip_pair`.
* §5.5 (Theorem 27 `\label{thm:compact_in_BLip}`, Theorem 28 `\label{thm:compact_in_BLip2}`):
  `totallyBounded_blipSpace_iff`, `isCompact_closure_blipSpace_iff`,
  `totallyBounded_blipSpace_finiteDimensional_iff`, `totallyBounded_blipSpace_pi_iff`,
  `totallyBounded_blipSpace_euclideanSpace_iff`.
* §5.5 (Example 29, moving-tent family on $\mathbb{R}$, lines 554–560): `movingTentBLip`,
  `movingTentBLipSet`, `movingTentLipSet`, `tendsto_norm_toLipSpace_movingTentBLip`,
  `totallyBounded_movingTentLipSet`, `satisfiesConditionL_sub_movingTentLipSet`,
  `satisfiesConditionLDS_movingTentLipSet`, `totallyBounded_evalSection_movingTentBLipSet`,
  `not_satisfiesConditionB_sub_movingTentBLipSet`, `not_satisfiesConditionDS_movingTentBLipSet`,
  `isBounded_movingTentBLipSet`, `not_cauchySeq_subseq_movingTentBLip`,
  `not_totallyBounded_movingTentBLipSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise

namespace Papers.arxiv_2205_04543

/-! ### Conditions (LDS) and (L), de Leeuw bridges, and open/closed covers -/

section ConditionL

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]

/-- Condition (L): for every `ε > 0`, the off-diagonal metric space `OffDiag X` admits a finite
cover on each piece of which the scalar difference-quotient oscillation
`|‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) - ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)|`
is uniformly at most `ε` across `f ∈ A`. -/
def SatisfiesConditionL (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
    ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
      |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
        ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionL`. -/
theorem satisfiesConditionL_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionL φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
          |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
            ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε := Iff.rfl

/-- Open-cover variant of Condition (L) on `OffDiag X`. -/
def SatisfiesConditionLOpen (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
        |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
          ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLOpen`. -/
theorem satisfiesConditionLOpen_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLOpen φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
        (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
            |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
              ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε := Iff.rfl

/-- Closed-cover variant of Condition (L) on `OffDiag X`. -/
def SatisfiesConditionLClosed (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
    (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
        |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
          ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLClosed`. -/
theorem satisfiesConditionLClosed_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLClosed φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
        (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
            |‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) -
              ‖f q.1.1 - f q.1.2‖ / φ (nndist q.1.1 q.1.2)| ≤ ε := Iff.rfl

/-- Condition (L) on `A : Set (LipZeroSpace X x₀ E)` coincides with Condition (L) on its canonical
image in `LipSpace idComparison X x₀ E`. -/
theorem satisfiesConditionL_lipZeroSpace_iff_lipSpace {x₀ : X}
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionL idComparison A ↔
      SatisfiesConditionL idComparison (LipZeroSpace.toLipSpace '' A) := by
  rw [satisfiesConditionL_def, satisfiesConditionL_def]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

private noncomputable def scalarQuotientBCF
    (φ : ComparisonFunction) (f : X → E) (hf : IsPhiLipschitz φ f) : OffDiag X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : OffDiag X ↦ ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2))
    (by
      have hfst : Continuous (fun p : OffDiag X ↦ p.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hsnd : Continuous (fun p : OffDiag X ↦ p.1.2) :=
        continuous_snd.comp continuous_subtype_val
      have hnum : Continuous (fun p : OffDiag X ↦ ‖f p.1.1 - f p.1.2‖) :=
        ((hf.continuous.comp hfst).sub (hf.continuous.comp hsnd)).norm
      have hden : Continuous (fun p : OffDiag X ↦ φ (nndist p.1.1 p.1.2)) :=
        φ.continuous.comp (continuous_nndist.comp (hfst.prodMk hsnd))
      exact hnum.div hden fun p ↦ (φ.apply_pos p.nndist_fst_snd_pos).ne')
    (lipSeminorm φ f)
    (by
      intro p
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (φ.apply_nonneg _))]
      exact hf.div_le_lipSeminorm p.2)

private theorem norm_scalarQuotientBCF
    (φ : ComparisonFunction) (f : X → E) (hf : IsPhiLipschitz φ f) (p : OffDiag X) :
    ‖scalarQuotientBCF φ f hf p‖ = ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) :=
  Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (φ.apply_nonneg _))

private theorem satisfiesConditionL_iff_scalarQuotient {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionL φ A ↔
      SatisfiesConditionB
        {g : OffDiag X →ᵇ ℝ |
          ∃ (f : F) (hf : f ∈ A), g = scalarQuotientBCF φ (f : X → E) (hA f hf)} := by
  rw [satisfiesConditionL_def, satisfiesConditionB_def]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ exists_congr fun U ↦ and_congr_right' ?_
  refine forall_congr' fun _ ↦ forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦ ⟨?_, ?_⟩
  · rintro h g ⟨f, hf, hg⟩; subst hg
    change |‖scalarQuotientBCF φ (f : X → E) (hA f hf) p‖ -
      ‖scalarQuotientBCF φ (f : X → E) (hA f hf) q‖| ≤ ε
    rw [norm_scalarQuotientBCF, norm_scalarQuotientBCF]; exact h f hf
  · intro h f hf
    have hfg := h (scalarQuotientBCF φ (f : X → E) (hA f hf)) ⟨f, hf, rfl⟩
    change |‖scalarQuotientBCF φ (f : X → E) (hA f hf) p‖ -
      ‖scalarQuotientBCF φ (f : X → E) (hA f hf) q‖| ≤ ε at hfg
    rwa [norm_scalarQuotientBCF, norm_scalarQuotientBCF] at hfg

/-- For any family `A` of `φ`-Lipschitz mappings, Condition (L) is equivalent to its open-cover
variant on `OffDiag X`. -/
theorem satisfiesConditionL_iff_open_of_isPhiLipschitz {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLOpen φ A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  let B : Set (OffDiag X →ᵇ ℝ) :=
    {g | ∃ (f : F) (hf : f ∈ A), g = scalarQuotientBCF φ (f : X → E) (hA f hf)}
  obtain ⟨N, U, hopen, hcov, hosc⟩ := satisfiesConditionBOpen_def B |>.mp
    ((satisfiesConditionB_cxe_iff_open B).mp ((satisfiesConditionL_iff_scalarQuotient hA).mp h))
    ε hε
  refine ⟨N, U, hopen, hcov, fun i p hp q hq f hf ↦ ?_⟩
  have hfg := hosc i p hp q hq (scalarQuotientBCF φ (f : X → E) (hA f hf)) ⟨f, hf, rfl⟩
  change |‖scalarQuotientBCF φ (f : X → E) (hA f hf) p‖ -
    ‖scalarQuotientBCF φ (f : X → E) (hA f hf) q‖| ≤ ε at hfg
  rwa [norm_scalarQuotientBCF, norm_scalarQuotientBCF] at hfg

/-- For any family `A` of `φ`-Lipschitz mappings, Condition (L) is equivalent to its closed-cover
variant on `OffDiag X`. -/
theorem satisfiesConditionL_iff_closed_of_isPhiLipschitz {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLClosed φ A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  let B : Set (OffDiag X →ᵇ ℝ) :=
    {g | ∃ (f : F) (hf : f ∈ A), g = scalarQuotientBCF φ (f : X → E) (hA f hf)}
  obtain ⟨N, U, hcl, hcov, hosc⟩ := satisfiesConditionBClosed_def B |>.mp
    ((satisfiesConditionB_cxe_iff_closed B).mp ((satisfiesConditionL_iff_scalarQuotient hA).mp h))
    ε hε
  refine ⟨N, U, hcl, hcov, fun i p hp q hq f hf ↦ ?_⟩
  have hfg := hosc i p hp q hq (scalarQuotientBCF φ (f : X → E) (hA f hf)) ⟨f, hf, rfl⟩
  change |‖scalarQuotientBCF φ (f : X → E) (hA f hf) p‖ -
    ‖scalarQuotientBCF φ (f : X → E) (hA f hf) q‖| ≤ ε at hfg
  rwa [norm_scalarQuotientBCF, norm_scalarQuotientBCF] at hfg

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (L) is equivalent to its open-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionL_lipSpace_iff_open {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLOpen φ A :=
  satisfiesConditionL_iff_open_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (L) is equivalent to its closed-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionL_lipSpace_iff_closed {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLClosed φ A :=
  satisfiesConditionL_iff_closed_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (BLipSpace φ X E)`, Condition (L) is equivalent to its open-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionL_blipSpace_iff_open {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLOpen φ A :=
  satisfiesConditionL_iff_open_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (BLipSpace φ X E)`, Condition (L) is equivalent to its closed-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionL_blipSpace_iff_closed {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionLClosed φ A :=
  satisfiesConditionL_iff_closed_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

end ConditionL

section ConditionLDSAndBridges

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CoeFun F (fun _ ↦ X → E)]

/-- Condition (LDS): for every `ε > 0`, the off-diagonal metric space `OffDiag X` admits a finite
cover on each piece of which the vector difference-quotient oscillation
`‖deLeeuwFun φ f p - deLeeuwFun φ f q‖` is uniformly at most `ε` across `f ∈ A`. -/
def SatisfiesConditionLDS (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
    ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLDS`. -/
theorem satisfiesConditionLDS_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLDS φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε :=
  Iff.rfl

/-- Explicit difference-quotient characterization of `SatisfiesConditionLDS`. -/
theorem satisfiesConditionLDS_iff (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLDS φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
          ‖(φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) -
            (φ (nndist q.1.1 q.1.2))⁻¹ • (f q.1.1 - f q.1.2)‖ ≤ ε := by
  simp only [satisfiesConditionLDS_def, deLeeuwFun_apply]

/-- Reformulation of `SatisfiesConditionL` in terms of `‖deLeeuwFun φ f ·‖` when `E` is a real
normed space. -/
theorem satisfiesConditionL_iff_deLeeuwFun (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionL φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)), (⋃ i, U i) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
          |‖deLeeuwFun φ f p‖ - ‖deLeeuwFun φ f q‖| ≤ ε := by
  simp only [satisfiesConditionL_def, norm_deLeeuwFun]

/-- Open-cover variant of Condition (LDS) on `OffDiag X`. -/
def SatisfiesConditionLDSOpen (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLDSOpen`. -/
theorem satisfiesConditionLDSOpen_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLDSOpen φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
        (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε :=
  Iff.rfl

/-- Closed-cover variant of Condition (LDS) on `OffDiag X`. -/
def SatisfiesConditionLDSClosed (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
    (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLDSClosed`. -/
theorem satisfiesConditionLDSClosed_def (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLDSClosed φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set (OffDiag X)),
        (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A, ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ ≤ ε :=
  Iff.rfl

/-- Condition (LDS) implies Condition (L) by the reverse triangle inequality. -/
theorem SatisfiesConditionLDS.satisfiesConditionL {φ : ComparisonFunction} {A : Set F}
    (h : SatisfiesConditionLDS φ A) : SatisfiesConditionL φ A := by
  rw [satisfiesConditionL_iff_deLeeuwFun]
  intro ε hε
  obtain ⟨N, U, hcov, hosc⟩ := h ε hε
  exact ⟨N, U, hcov, fun i p hp q hq f hf ↦
    (abs_norm_sub_norm_le _ _).trans (hosc i p hp q hq f hf)⟩

/-- Condition (LDS) is preserved under `A - A` for any function carrier whose subtraction evaluates
pointwise. -/
theorem SatisfiesConditionLDS.sub_of_coe_sub [Sub F]
    (hcoe : ∀ (f g : F) (x : X), (f - g) x = f x - g x)
    {φ : ComparisonFunction} {A : Set F} (h : SatisfiesConditionLDS φ A) :
    SatisfiesConditionLDS φ (A - A) := by
  intro ε hε
  obtain ⟨N, U, hcov, hosc⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, U, hcov, fun i p hp q hq z hz ↦ ?_⟩
  rcases Set.mem_sub.mp hz with ⟨f, hf, g, hg, rfl⟩
  have hfn : (CoeFun.coe (f - g) : X → E) = ⇑f - ⇑g := funext (hcoe f g)
  rw [hfn, deLeeuwFun_sub]
  calc
    ‖(deLeeuwFun φ f p - deLeeuwFun φ g p) - (deLeeuwFun φ f q - deLeeuwFun φ g q)‖
      = ‖(deLeeuwFun φ f p - deLeeuwFun φ f q) - (deLeeuwFun φ g p - deLeeuwFun φ g q)‖ := by
        abel_nf
    _ ≤ ‖deLeeuwFun φ f p - deLeeuwFun φ f q‖ + ‖deLeeuwFun φ g p - deLeeuwFun φ g q‖ :=
        norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hosc i p hp q hq f hf) (hosc i p hp q hq g hg)
    _ = ε := add_halves ε

/-- Condition (LDS) is preserved under taking `A - A` in `LipSpace φ X x₀ E`. -/
theorem SatisfiesConditionLDS.sub_lipSpace {x₀ : X} {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (h : SatisfiesConditionLDS φ A) :
    SatisfiesConditionLDS φ (A - A) := h.sub_of_coe_sub (fun _ _ _ ↦ rfl)

/-- Condition (LDS) is preserved under taking `A - A` in `BLipSpace φ X E`. -/
theorem SatisfiesConditionLDS.sub_blipSpace {φ : ComparisonFunction}
    {A : Set (BLipSpace φ X E)} (h : SatisfiesConditionLDS φ A) :
    SatisfiesConditionLDS φ (A - A) := h.sub_of_coe_sub (fun _ _ _ ↦ rfl)

/-- De Leeuw's map $\Phi \colon \mathrm{BLip}_\varphi(X, E) \to C_b(\tilde{X}, E)$ as a continuous
`ℝ`-linear operator on bounded $\varphi$-Lipschitz mappings (without fixing a basepoint). -/
noncomputable def blipDeLeeuwMap {φ : ComparisonFunction} :
    BLipSpace φ X E →L[ℝ] (OffDiag X →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ deLeeuwBCF φ f f.isPhiLipschitz
      map_add' := by intro f g; exact deLeeuwBCF_add φ f.isPhiLipschitz g.isPhiLipschitz
      map_smul' := by
        intro c f; ext p; simp only [RingHom.id_apply, smul_apply, deLeeuwBCF_apply]
        change (φ (nndist p.1.1 p.1.2))⁻¹ • (c • f p.1.1 - c • f p.1.2) =
          c • (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2)
        rw [← smul_sub, smul_comm] }
    1
    (by
      intro f; rw [one_mul]
      exact (norm_deLeeuwBCF φ f f.isPhiLipschitz).trans_le (BLipSpace.lipSeminorm_le_norm f))

@[simp, grind =]
theorem blipDeLeeuwMap_apply {φ : ComparisonFunction} (f : BLipSpace φ X E) (p : OffDiag X) :
    blipDeLeeuwMap f p = (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) := rfl

theorem blipDeLeeuwMap_eq_deLeeuwBCF {φ : ComparisonFunction} (f : BLipSpace φ X E) :
    blipDeLeeuwMap f = deLeeuwBCF φ f f.isPhiLipschitz := rfl

@[simp, grind =]
theorem norm_blipDeLeeuwMap {φ : ComparisonFunction} (f : BLipSpace φ X E) :
    ‖blipDeLeeuwMap f‖ = lipSeminorm φ f := norm_deLeeuwBCF φ f f.isPhiLipschitz

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (L) on `A` is equivalent to Condition (B) on the
de Leeuw image `deLeeuwMap '' A` in `C_b(OffDiag X, E)`. -/
theorem satisfiesConditionL_iff_conditionB_deLeeuw {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionB (deLeeuwMap '' A) := by
  rw [satisfiesConditionL_iff_deLeeuwFun, satisfiesConditionB_def]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (L) on `A - A` is equivalent to Condition (B) on
`deLeeuwMap '' A - deLeeuwMap '' A`. -/
theorem satisfiesConditionL_sub_iff_conditionB_deLeeuw {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionL φ (A - A) ↔ SatisfiesConditionB (deLeeuwMap '' A - deLeeuwMap '' A) := by
  rw [satisfiesConditionL_iff_conditionB_deLeeuw, Set.image_sub]

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (LDS) on `A` is equivalent to Condition (DS) on
the de Leeuw image `deLeeuwMap '' A` in `C_b(OffDiag X, E)`. -/
theorem satisfiesConditionLDS_iff_conditionDS_deLeeuw {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionDS (deLeeuwMap '' A) := by
  rw [satisfiesConditionLDS_def, satisfiesConditionDS_iff_exists_cover]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

/-- For `A : Set (BLipSpace φ X E)`, Condition (L) on `A` is equivalent to Condition (B) on
`blipDeLeeuwMap '' A`. -/
theorem satisfiesConditionL_blipSpace_iff_conditionB_deLeeuw {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionL φ A ↔ SatisfiesConditionB (blipDeLeeuwMap '' A) := by
  rw [satisfiesConditionL_iff_deLeeuwFun, satisfiesConditionB_def]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

/-- For `A : Set (BLipSpace φ X E)`, Condition (L) on `A - A` is equivalent to Condition (B) on
`blipDeLeeuwMap '' A - blipDeLeeuwMap '' A`. -/
theorem satisfiesConditionL_blipSpace_sub_iff_conditionB_deLeeuw {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionL φ (A - A) ↔
      SatisfiesConditionB (blipDeLeeuwMap '' A - blipDeLeeuwMap '' A) := by
  rw [satisfiesConditionL_blipSpace_iff_conditionB_deLeeuw, Set.image_sub]

/-- For `A : Set (BLipSpace φ X E)`, Condition (LDS) on `A` is equivalent to Condition (DS) on
`blipDeLeeuwMap '' A`. -/
theorem satisfiesConditionLDS_blipSpace_iff_conditionDS_deLeeuw {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionDS (blipDeLeeuwMap '' A) := by
  rw [satisfiesConditionLDS_def, satisfiesConditionDS_iff_exists_cover]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

/-- Condition (LDS) on `A : Set (LipZeroSpace X x₀ E)` coincides with Condition (LDS) on its
canonical image in `LipSpace idComparison X x₀ E`. -/
theorem satisfiesConditionLDS_lipZeroSpace_iff_lipSpace {x₀ : X}
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionLDS idComparison A ↔
      SatisfiesConditionLDS idComparison (LipZeroSpace.toLipSpace '' A) := by
  rw [satisfiesConditionLDS_def, satisfiesConditionLDS_def]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

/-- For `A : Set (LipZeroSpace X x₀ E)`, Condition (L) on `A` is equivalent to Condition (B) on
`deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)`. -/
theorem satisfiesConditionL_lipZeroSpace_iff_conditionB_deLeeuw {x₀ : X}
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionL idComparison A ↔
      SatisfiesConditionB (deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)) := by
  rw [satisfiesConditionL_lipZeroSpace_iff_lipSpace, satisfiesConditionL_iff_conditionB_deLeeuw]

/-- For `A : Set (LipZeroSpace X x₀ E)`, Condition (L) on `A - A` is equivalent to Condition (B) on
`deLeeuwMap '' (LipZeroSpace.toLipSpace '' A) - deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)`. -/
theorem satisfiesConditionL_lipZeroSpace_sub_iff_conditionB_deLeeuw {x₀ : X}
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionL idComparison (A - A) ↔
      SatisfiesConditionB
        (deLeeuwMap '' (LipZeroSpace.toLipSpace '' A) -
          deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)) := by
  have himg : LipZeroSpace.toLipSpace '' (A - A) =
      LipZeroSpace.toLipSpace '' A - LipZeroSpace.toLipSpace '' A :=
    Set.image_sub (LipZeroSpace.toLipSpaceLIE ℝ X x₀ E).toLinearMap.toAddMonoidHom
  rw [satisfiesConditionL_lipZeroSpace_iff_lipSpace, himg,
    satisfiesConditionL_sub_iff_conditionB_deLeeuw]

/-- For `A : Set (LipZeroSpace X x₀ E)`, Condition (LDS) on `A` is equivalent to Condition (DS) on
`deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)`. -/
theorem satisfiesConditionLDS_lipZeroSpace_iff_conditionDS_deLeeuw {x₀ : X}
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionLDS idComparison A ↔
      SatisfiesConditionDS (deLeeuwMap '' (LipZeroSpace.toLipSpace '' A)) := by
  rw [satisfiesConditionLDS_lipZeroSpace_iff_lipSpace,
    satisfiesConditionLDS_iff_conditionDS_deLeeuw]

/-- For any family `A` of `φ`-Lipschitz mappings into a real normed space `E`, Condition (LDS) is
equivalent to its open-cover variant on `OffDiag X`. -/
theorem satisfiesConditionLDS_iff_open_of_isPhiLipschitz {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSOpen φ A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  let B : Set (OffDiag X →ᵇ E) :=
    {g | ∃ (f : F) (hf : f ∈ A), g = deLeeuwBCF φ (f : X → E) (hA f hf)}
  have hDS : SatisfiesConditionDS B := by
    rw [satisfiesConditionDS_iff_exists_cover]; intro δ hδ
    obtain ⟨N, U, hcov, hosc⟩ := h δ hδ
    refine ⟨N, U, hcov, fun i p hp q hq g ⟨f, hf, hg⟩ ↦ ?_⟩
    subst hg; exact hosc i p hp q hq f hf
  obtain ⟨N, U, hopen, _, hcov, hosc⟩ :=
    satisfiesConditionDSOpen_def B |>.mp ((satisfiesConditionDS_cxe_iff_open B).mp hDS) ε hε
  exact ⟨N, U, hopen, hcov, fun i p hp q hq f hf ↦
    hosc i p hp q hq (deLeeuwBCF φ (f : X → E) (hA f hf)) ⟨f, hf, rfl⟩⟩

/-- For any family `A` of `φ`-Lipschitz mappings into a real normed space `E`, Condition (LDS) is
equivalent to its closed-cover variant on `OffDiag X`. -/
theorem satisfiesConditionLDS_iff_closed_of_isPhiLipschitz {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSClosed φ A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  let B : Set (OffDiag X →ᵇ E) :=
    {g | ∃ (f : F) (hf : f ∈ A), g = deLeeuwBCF φ (f : X → E) (hA f hf)}
  have hDS : SatisfiesConditionDS B := by
    rw [satisfiesConditionDS_iff_exists_cover]; intro δ hδ
    obtain ⟨N, U, hcov, hosc⟩ := h δ hδ
    refine ⟨N, U, hcov, fun i p hp q hq g ⟨f, hf, hg⟩ ↦ ?_⟩
    subst hg; exact hosc i p hp q hq f hf
  obtain ⟨N, U, hcl, _, hcov, hosc⟩ :=
    satisfiesConditionDSClosed_def B |>.mp ((satisfiesConditionDS_cxe_iff_closed B).mp hDS) ε hε
  exact ⟨N, U, hcl, hcov, fun i p hp q hq f hf ↦
    hosc i p hp q hq (deLeeuwBCF φ (f : X → E) (hA f hf)) ⟨f, hf, rfl⟩⟩

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (LDS) is equivalent to its open-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionLDS_lipSpace_iff_open {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSOpen φ A :=
  satisfiesConditionLDS_iff_open_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (LipSpace φ X x₀ E)`, Condition (LDS) is equivalent to its closed-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionLDS_lipSpace_iff_closed {x₀ : X} {φ : ComparisonFunction}
    (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSClosed φ A :=
  satisfiesConditionLDS_iff_closed_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (BLipSpace φ X E)`, Condition (LDS) is equivalent to its open-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionLDS_blipSpace_iff_open {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSOpen φ A :=
  satisfiesConditionLDS_iff_open_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- For `A : Set (BLipSpace φ X E)`, Condition (LDS) is equivalent to its closed-cover variant on
`OffDiag X`. -/
theorem satisfiesConditionLDS_blipSpace_iff_closed {φ : ComparisonFunction}
    (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionLDS φ A ↔ SatisfiesConditionLDSClosed φ A :=
  satisfiesConditionLDS_iff_closed_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

end ConditionLDSAndBridges

/-! ### Compactness criteria in $\mathrm{Lip}_\varphi(X, E)$ and $\mathrm{Lip}_0(X, E)$ -/

section LipSpaceCompactness

private theorem totallyBounded_prod_set {M₁ M₂ : Type*}
    [PseudoMetricSpace M₁] [PseudoMetricSpace M₂]
    {s : Set M₁} {t : Set M₂} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  rw [Metric.totallyBounded_iff] at hs ht ⊢
  intro ε hε
  obtain ⟨S, hSf, hSsub⟩ := hs ε hε
  obtain ⟨T, hTf, hTsub⟩ := ht ε hε
  refine ⟨S ×ˢ T, hSf.prod hTf, fun p hp ↦ ?_⟩
  obtain ⟨a, haS, hpa⟩ := Set.mem_iUnion₂.mp (hSsub hp.1)
  obtain ⟨b, hbT, hpb⟩ := Set.mem_iUnion₂.mp (hTsub hp.2)
  refine Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haS, hbT⟩, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt hpa hpb

private theorem totallyBounded_withLp_one_image_iff {α M₁ M₂ : Type*}
    [NormedAddCommGroup M₁] [NormedAddCommGroup M₂]
    {g : α → WithLp 1 (M₁ × M₂)} {f₁ : α → M₁} {f₂ : α → M₂}
    (hg₁ : ∀ a, (g a).fst = f₁ a) (hg₂ : ∀ a, (g a).snd = f₂ a) (A : Set α) :
    TotallyBounded (g '' A) ↔ TotallyBounded (f₁ '' A) ∧ TotallyBounded (f₂ '' A) := by
  have hfst : LipschitzWith 1 (fun z : WithLp 1 (M₁ × M₂) ↦ z.fst) :=
    LipschitzWith.mk_one fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have hsnd : LipschitzWith 1 (fun z : WithLp 1 (M₁ × M₂) ↦ z.snd) :=
    LipschitzWith.mk_one fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hto : LipschitzWith 2 (fun p : M₁ × M₂ ↦ WithLp.toLp 1 p) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1, Prod.dist_eq]
      change ‖u.1 - v.1‖ + ‖u.2 - v.2‖ ≤ 2 * max (dist u.1 v.1) (dist u.2 v.2)
      rw [dist_eq_norm, dist_eq_norm]
      linarith [le_max_left ‖u.1 - v.1‖ ‖u.2 - v.2‖, le_max_right ‖u.1 - v.1‖ ‖u.2 - v.2‖]
  constructor
  · intro htb
    have h₁ := htb.image hfst.uniformContinuous
    have h₂ := htb.image hsnd.uniformContinuous
    rw [Set.image_image] at h₁ h₂
    simpa only [hg₁, hg₂] using And.intro h₁ h₂
  · rintro ⟨h₁, h₂⟩
    refine ((totallyBounded_prod_set h₁ h₂).image hto.uniformContinuous).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(f₁ a, f₂ a), ⟨⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩⟩, ?_⟩
    rw [← hg₁ a, ← hg₂ a]; rfl

private theorem totallyBounded_smul_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {S : Set E} (hS : TotallyBounded S) : TotallyBounded (c • S) := by
  have hlip : LipschitzWith ‖c‖₊ (fun v : E ↦ c • v) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  exact hS.image hlip.uniformContinuous

private theorem totallyBounded_add_set {E : Type*} [NormedAddCommGroup E]
    {S T : Set E} (hS : TotallyBounded S) (hT : TotallyBounded T) : TotallyBounded (S + T) := by
  have hlip : LipschitzWith 2 (fun p : E × E ↦ p.1 + p.2) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, Prod.dist_eq]
      calc
        ‖(u.1 + u.2) - (v.1 + v.2)‖ = ‖(u.1 - v.1) + (u.2 - v.2)‖ := by abel_nf
        _ ≤ ‖u.1 - v.1‖ + ‖u.2 - v.2‖ := norm_add_le _ _
        _ = dist u.1 v.1 + dist u.2 v.2 := by rw [dist_eq_norm, dist_eq_norm]
        _ ≤ 2 * max (dist u.1 v.1) (dist u.2 v.2) := by
          linarith [le_max_left (dist u.1 v.1) (dist u.2 v.2),
            le_max_right (dist u.1 v.1) (dist u.2 v.2)]
  refine ((totallyBounded_prod_set hS hT).image hlip.uniformContinuous).subset ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

private theorem totallyBounded_sub_set {E : Type*} [NormedAddCommGroup E]
    {S T : Set E} (hS : TotallyBounded S) (hT : TotallyBounded T) : TotallyBounded (S - T) := by
  rw [sub_eq_add_neg]
  have hneg : TotallyBounded (-T) := by
    have hlip : LipschitzWith 1 (fun v : E ↦ -v) :=
      LipschitzWith.mk_one fun u v ↦ by simp [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]
    simpa [Set.image_neg_eq_neg] using hT.image hlip.uniformContinuous
  exact totallyBounded_add_set hS hneg

/-- For a subset `A` of `LipSpace φ X x₀ E`, precompactness of every pointwise evaluation section
`evalSection A x` (`x : X`) is equivalent to precompactness of the basepoint section
`evalSection A x₀` together with precompactness of every difference-quotient section
`evalSection (deLeeuwMap '' A) p` (`p : OffDiag X`). -/
theorem totallyBounded_evalSection_lipSpace_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} (A : Set (LipSpace φ X x₀ E)) :
    (∀ x : X, TotallyBounded (evalSection A x)) ↔
      TotallyBounded (evalSection A x₀) ∧
        ∀ p : OffDiag X, TotallyBounded (evalSection (deLeeuwMap '' A) p) := by
  constructor
  · intro hsec
    refine ⟨hsec x₀, fun p ↦ ?_⟩
    refine (totallyBounded_smul_set (φ (nndist p.1.1 p.1.2))⁻¹
      (totallyBounded_sub_set (hsec p.1.1) (hsec p.1.2))).subset ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f p.1.1 - f p.1.2, Set.sub_mem_sub (mem_evalSection.mpr ⟨f, hf, rfl⟩)
      (mem_evalSection.mpr ⟨f, hf, rfl⟩), rfl⟩
  · rintro ⟨hx₀, hp⟩ x
    by_cases hx : x = x₀
    · subst hx; exact hx₀
    · let p : OffDiag X := ⟨(x, x₀), hx⟩
      have hpos : 0 < φ (nndist x x₀) := φ.apply_pos (by exact_mod_cast dist_pos.mpr hx)
      refine (totallyBounded_add_set hx₀
        (totallyBounded_smul_set (φ (nndist x x₀)) (hp p))).subset ?_
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨f x₀, mem_evalSection.mpr ⟨f, hf, rfl⟩,
        φ (nndist x x₀) • deLeeuwMap f p,
        ⟨deLeeuwMap f p, mem_evalSection.mpr ⟨deLeeuwMap f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      change f x₀ + φ (nndist x x₀) • ((φ (nndist x x₀))⁻¹ • (f x - f x₀)) = f x
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

private theorem totallyBounded_lipSpace_iff_prod {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} (A : Set (LipSpace φ X x₀ E)) :
    TotallyBounded A ↔
      TotallyBounded (evalSection A x₀) ∧ TotallyBounded (deLeeuwMap '' A) := by
  rw [← totallyBounded_image_iff isometry_lipToProd.isUniformInducing,
    totallyBounded_withLp_one_image_iff lipToProd_fst lipToProd_snd]
  rfl

/-- Precompactness criterion in $\mathrm{Lip}_\varphi(X, E)$ on an arbitrary metric space $X$: a
nonempty subset $A$ is precompact if and only if $A - A$ satisfies Condition (L) and every
pointwise section $A(x)$ is precompact in $E$. -/
theorem totallyBounded_lipSpace_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionL φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_lipSpace_iff_prod, totallyBounded_cxe_iff (hA.image deLeeuwMap),
    ← satisfiesConditionL_sub_iff_conditionB_deLeeuw, totallyBounded_evalSection_lipSpace_iff]
  tauto

/-- Relative compactness criterion in $\mathrm{Lip}_\varphi(X, E)$ when $E$ is a Banach space. -/
theorem isCompact_closure_lipSpace_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionL φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_lipSpace_iff hA]

/-- Finite-dimensional precompactness criterion in $\mathrm{Lip}_\varphi(X, E)$: when $E$ is
finite-dimensional over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a nonempty subset $A$ is
precompact if and only if $A$ is norm bounded and satisfies Condition (LDS). -/
theorem totallyBounded_lipSpace_finiteDimensional_iff
    {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS φ A := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  constructor
  · intro hAtb
    have hde_tb : TotallyBounded (deLeeuwMap '' A) := hAtb.image deLeeuwMap.uniformContinuous
    have hDS : SatisfiesConditionDS (deLeeuwMap '' A) :=
      ((totallyBounded_cxe_finiteDimensional_iff (𝕜 := 𝕜) (hA.image deLeeuwMap)).mp hde_tb).1
    exact ⟨hAtb.isBounded, (satisfiesConditionLDS_iff_conditionDS_deLeeuw A).mpr hDS⟩
  · rintro ⟨hAbdd, hLDS⟩
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipSpace φ X x₀ E)).mp hAbdd
    have hx₀_bdd : Bornology.IsBounded (evalSection A x₀) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R, fun e he ↦ ?_⟩
      obtain ⟨f, hfA, rfl⟩ := mem_evalSection.mp he
      have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (LipSpace.norm_apply_basepoint_le f).trans hfR
    have hde_bdd : Bornology.IsBounded (deLeeuwMap '' A) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : OffDiag X →ᵇ E)).mpr ⟨R, ?_⟩
      rintro _ ⟨f, hfA, rfl⟩
      have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
      rw [Metric.mem_closedBall, dist_zero_right, norm_deLeeuwMap]
      exact (LipSpace.lipSeminorm_le_norm f).trans hfR
    have hDS : SatisfiesConditionDS (deLeeuwMap '' A) :=
      (satisfiesConditionLDS_iff_conditionDS_deLeeuw A).mp hLDS
    have hde_tb : TotallyBounded (deLeeuwMap '' A) :=
      (totallyBounded_cxe_finiteDimensional_iff_isBounded (𝕜 := 𝕜) (hA.image deLeeuwMap)).mpr
        ⟨hDS, hde_bdd⟩
    have hx₀_tb : TotallyBounded (evalSection A x₀) :=
      totallyBounded_closure.mp hx₀_bdd.isCompact_closure.totallyBounded
    exact (totallyBounded_lipSpace_iff_prod A).mpr ⟨hx₀_tb, hde_tb⟩

/-- Concrete specialization of the finite-dimensional $\mathrm{Lip}_\varphi$ precompactness
criterion to $E = \mathrm{Fin}\, n \to \mathbb{K}$ ($\mathbb{K}^n$ with supremum norm). -/
theorem totallyBounded_lipSpace_pi_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X] {x₀ : X}
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS φ A :=
  totallyBounded_lipSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Concrete specialization of the finite-dimensional $\mathrm{Lip}_\varphi$ precompactness
criterion to `EuclideanSpace 𝕜 (Fin n)` ($\mathbb{K}^n$ with Euclidean norm). -/
theorem totallyBounded_lipSpace_euclideanSpace_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X] {x₀ : X}
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ (EuclideanSpace 𝕜 (Fin n)))}
    (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS φ A :=
  totallyBounded_lipSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Precompactness criterion in the basepoint-vanishing Lipschitz space $\mathrm{Lip}_0(X, E)$ on
an arbitrary metric space $X$. -/
theorem totallyBounded_lipZeroSpace_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (LipZeroSpace X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionL idComparison (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  let ι := LipZeroSpace.toLipSpaceLIE ℝ X x₀ E
  rw [← totallyBounded_image_iff ι.isometry.isUniformInducing,
    totallyBounded_lipSpace_iff (hA.image ι)]
  have hsub : (ι '' A) - (ι '' A) = LipZeroSpace.toLipSpace '' (A - A) :=
    (Set.image_sub ι.toLinearMap.toAddMonoidHom).symm
  have hsec : ∀ x : X, evalSection (ι '' A) x = evalSection A x := fun x ↦ by
    ext e; simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]; rfl
  rw [hsub, ← satisfiesConditionL_lipZeroSpace_iff_lipSpace]
  simp_rw [hsec]

/-- Finite-dimensional precompactness criterion in $\mathrm{Lip}_0(X, E)$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem totallyBounded_lipZeroSpace_finiteDimensional_iff
    {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MetricSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : Set (LipZeroSpace X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS idComparison A := by
  let ι := LipZeroSpace.toLipSpaceLIE ℝ X x₀ E
  rw [← totallyBounded_image_iff ι.isometry.isUniformInducing,
    totallyBounded_lipSpace_finiteDimensional_iff (𝕜 := 𝕜) (hA.image ι)]
  have hb : Bornology.IsBounded (ι '' A) ↔ Bornology.IsBounded A := by
    simp only [Metric.isBounded_iff, Set.forall_mem_image, ι.isometry.dist_eq]
  have hlds : SatisfiesConditionLDS idComparison (ι '' A) ↔
      SatisfiesConditionLDS idComparison A :=
    (satisfiesConditionLDS_lipZeroSpace_iff_lipSpace A).symm
  rw [hb, hlds]

/-- Concrete specialization of the finite-dimensional $\mathrm{Lip}_0$ precompactness criterion to
$E = \mathrm{Fin}\, n \to \mathbb{K}$. -/
theorem totallyBounded_lipZeroSpace_pi_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X] {x₀ : X}
    {A : Set (LipZeroSpace X x₀ (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS idComparison A :=
  totallyBounded_lipZeroSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Concrete specialization of the finite-dimensional $\mathrm{Lip}_0$ precompactness criterion to
`EuclideanSpace 𝕜 (Fin n)`. -/
theorem totallyBounded_lipZeroSpace_euclideanSpace_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X] {x₀ : X}
    {A : Set (LipZeroSpace X x₀ (EuclideanSpace 𝕜 (Fin n)))} (hA : A.Nonempty) :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ SatisfiesConditionLDS idComparison A :=
  totallyBounded_lipZeroSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

end LipSpaceCompactness

/-! ### Counterexample on $[0, 2]$ refuting open-ball covers in Conditions (LDS) and (L) -/

section OpenBallCounterexample

/-- The tent function $f(x) = 1 - |x - 1|$ on $[0, 2]$ bundled as an element of
$\mathrm{Lip}([0, 2], \mathbb{R})$ with distinguished basepoint $0$. -/
def tentIccLip : LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ where
  toFun x := 1 - |(x : ℝ) - 1|
  isPhiLipschitz' := by
    refine isPhiLipschitz_of_le (C := 1) fun x y ↦ ?_
    rw [one_mul, idComparison_apply, coe_nndist, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs]
    calc
      |(1 - |(x : ℝ) - 1|) - (1 - |(y : ℝ) - 1|)|
        = |(|(y : ℝ) - 1| - |(x : ℝ) - 1|)| := by ring_nf
      _ ≤ |((y : ℝ) - 1) - ((x : ℝ) - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(x : ℝ) - (y : ℝ)| := by rw [← abs_neg]; ring_nf

@[simp, grind =]
theorem tentIccLip_apply (x : Set.Icc (0 : ℝ) 2) : tentIccLip x = 1 - |(x : ℝ) - 1| := rfl

private noncomputable def leftSeqIcc (k : ℕ) : Set.Icc (0 : ℝ) 2 :=
  ⟨1 - 1 / (k + 1 : ℝ), by
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hdiv : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
    exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]⟩⟩

private noncomputable def rightSeqIcc (k : ℕ) : Set.Icc (0 : ℝ) 2 :=
  ⟨1 + 1 / (k + 1 : ℝ), by
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hdiv : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
    exact ⟨by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity], by linarith⟩⟩

private def oneIcc : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num⟩

private noncomputable def leftOneOffDiag (k : ℕ) : OffDiag (Set.Icc (0 : ℝ) 2) :=
  ⟨(leftSeqIcc k, oneIcc), by
    intro h
    have hval : (leftSeqIcc k : ℝ) = (oneIcc : ℝ) := congrArg Subtype.val h
    change 1 - 1 / (k + 1 : ℝ) = 1 at hval
    linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]⟩

private theorem exists_infinite_leftOne_in_ball {N : ℕ}
    (c : Fin N → OffDiag (Set.Icc (0 : ℝ) 2)) (r : Fin N → ℝ)
    (hcov : (⋃ i, Metric.ball (c i) (r i)) = Set.univ) :
    ∃ i : Fin N, dist oneIcc (c i).1.2 < r i ∧
      {k : ℕ | leftOneOffDiag k ∈ Metric.ball (c i) (r i)}.Infinite := by
  have hmem : ∀ k : ℕ, ∃ i : Fin N, leftOneOffDiag k ∈ Metric.ball (c i) (r i) :=
    fun k ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (leftOneOffDiag k))
  choose idx hidx using hmem
  have _ : Nonempty (Fin N) := ⟨idx 0⟩
  obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber idx
  have hSinf : {k : ℕ | leftOneOffDiag k ∈ Metric.ball (c i) (r i)}.Infinite :=
    Set.Infinite.mono (fun k hk ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hk
      exact hk ▸ hidx k) (Set.infinite_coe_iff.mp hinf)
  obtain ⟨k₀, hk₀⟩ := hSinf.nonempty
  rw [Set.mem_ofPred_eq, Metric.mem_ball, OffDiag.dist_def] at hk₀
  exact ⟨i, (le_max_right _ _).trans_lt hk₀, hSinf⟩

private theorem tentIccLip_eq_coe_of_le_one {x : Set.Icc (0 : ℝ) 2} (hx : (x : ℝ) ≤ 1) :
    tentIccLip x = (x : ℝ) := by
  rw [tentIccLip_apply, abs_of_nonpos (by linarith)]; ring

private theorem deLeeuwFun_tentIccLip_of_le_one {u v : Set.Icc (0 : ℝ) 2}
    (hu : (u : ℝ) ≤ 1) (hv : (v : ℝ) ≤ 1) (huv : u ≠ v) :
    deLeeuwFun idComparison tentIccLip ⟨(u, v), huv⟩ =
      ((u : ℝ) - (v : ℝ)) / |(u : ℝ) - (v : ℝ)| := by
  rw [deLeeuwFun_apply, idComparison_apply, coe_nndist, Subtype.dist_eq, Real.dist_eq,
    tentIccLip_eq_coe_of_le_one hu, tentIccLip_eq_coe_of_le_one hv, smul_eq_mul, inv_mul_eq_div]

/-- For every finite open-ball cover of `OffDiag (Set.Icc (0 : ℝ) 2)`, at least one ball in the
cover contains two off-diagonal points `p, q` between which `deLeeuwFun idComparison tentIccLip`
oscillates by exactly `2`. -/
theorem exists_ball_osc_eq_two_tentIccLip {N : ℕ}
    (c : Fin N → OffDiag (Set.Icc (0 : ℝ) 2)) (r : Fin N → ℝ)
    (hcov : (⋃ i, Metric.ball (c i) (r i)) = Set.univ) :
    ∃ (i : Fin N) (p : OffDiag (Set.Icc (0 : ℝ) 2)) (q : OffDiag (Set.Icc (0 : ℝ) 2)),
      p ∈ Metric.ball (c i) (r i) ∧ q ∈ Metric.ball (c i) (r i) ∧
        ‖deLeeuwFun idComparison tentIccLip p - deLeeuwFun idComparison tentIccLip q‖ = 2 := by
  obtain ⟨i, hone_snd, hSinf⟩ := exists_infinite_leftOne_in_ball c r hcov
  obtain ⟨k₁, hk₁⟩ := hSinf.nonempty
  have hk₁_fst : dist (leftSeqIcc k₁) (c i).1.1 < r i := by
    rw [Set.mem_ofPred_eq, Metric.mem_ball, OffDiag.dist_def] at hk₁
    exact (le_max_left _ _).trans_lt hk₁
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sub_pos.mpr hone_snd)
  let m₁ : ℕ := max (k₁ + 1) M
  have hk₁_lt_m₁ : k₁ < m₁ := Nat.lt_of_succ_le (le_max_left _ _)
  have hm₁_div : 1 / (m₁ + 1 : ℝ) < r i - dist oneIcc (c i).1.2 := by
    have hle : (M + 1 : ℝ) ≤ (m₁ + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (le_max_right (k₁ + 1) M) 1
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle).trans_lt hM
  have hm₁_snd : dist (leftSeqIcc m₁) (c i).1.2 < r i := by
    have hd : dist (leftSeqIcc m₁) oneIcc = 1 / (m₁ + 1 : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(1 - 1 / (m₁ + 1 : ℝ)) - 1| = 1 / (m₁ + 1 : ℝ)
      rw [show (1 - 1 / (m₁ + 1 : ℝ)) - 1 = -(1 / (m₁ + 1 : ℝ)) by ring, abs_neg,
        abs_of_pos (by positivity)]
    linarith [dist_triangle (leftSeqIcc m₁) oneIcc (c i).1.2]
  obtain ⟨k₂, hk₂_mem, hm₁_lt_k₂⟩ := hSinf.exists_gt m₁
  have hk₂_fst : dist (leftSeqIcc k₂) (c i).1.1 < r i := by
    rw [Set.mem_ofPred_eq, Metric.mem_ball, OffDiag.dist_def] at hk₂_mem
    exact (le_max_left _ _).trans_lt hk₂_mem
  have hlt₁ : (leftSeqIcc k₁ : ℝ) < (leftSeqIcc m₁ : ℝ) := by
    change 1 - 1 / (k₁ + 1 : ℝ) < 1 - 1 / (m₁ + 1 : ℝ)
    have hcast : ((k₁ : ℝ) + 1) < (m₁ : ℝ) + 1 := by
      exact_mod_cast Nat.add_lt_add_right hk₁_lt_m₁ 1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < k₁ + 1) hcast]
  have hlt₂ : (leftSeqIcc m₁ : ℝ) < (leftSeqIcc k₂ : ℝ) := by
    change 1 - 1 / (m₁ + 1 : ℝ) < 1 - 1 / (k₂ + 1 : ℝ)
    have hcast : ((m₁ : ℝ) + 1) < (k₂ : ℝ) + 1 := by
      exact_mod_cast Nat.add_lt_add_right hm₁_lt_k₂ 1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < m₁ + 1) hcast]
  let p : OffDiag (Set.Icc (0 : ℝ) 2) :=
    ⟨(leftSeqIcc k₁, leftSeqIcc m₁), fun h ↦ hlt₁.ne (congrArg Subtype.val h)⟩
  let q : OffDiag (Set.Icc (0 : ℝ) 2) :=
    ⟨(leftSeqIcc k₂, leftSeqIcc m₁), fun h ↦ hlt₂.ne' (congrArg Subtype.val h)⟩
  refine ⟨i, p, q, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, OffDiag.dist_def]; exact max_lt hk₁_fst hm₁_snd
  · rw [Metric.mem_ball, OffDiag.dist_def]; exact max_lt hk₂_fst hm₁_snd
  · have hle_k₁ : (leftSeqIcc k₁ : ℝ) ≤ 1 := by
      change 1 - 1 / (k₁ + 1 : ℝ) ≤ 1; linarith [show (0 : ℝ) < 1 / (k₁ + 1 : ℝ) by positivity]
    have hle_m₁ : (leftSeqIcc m₁ : ℝ) ≤ 1 := by
      change 1 - 1 / (m₁ + 1 : ℝ) ≤ 1; linarith [show (0 : ℝ) < 1 / (m₁ + 1 : ℝ) by positivity]
    have hle_k₂ : (leftSeqIcc k₂ : ℝ) ≤ 1 := by
      change 1 - 1 / (k₂ + 1 : ℝ) ≤ 1; linarith [show (0 : ℝ) < 1 / (k₂ + 1 : ℝ) by positivity]
    have hp_val : deLeeuwFun idComparison tentIccLip p = -1 := by
      rw [deLeeuwFun_tentIccLip_of_le_one hle_k₁ hle_m₁ p.2,
        abs_of_neg (sub_neg.mpr hlt₁), div_neg, div_self (sub_ne_zero.mpr hlt₁.ne)]
    have hq_val : deLeeuwFun idComparison tentIccLip q = 1 := by
      rw [deLeeuwFun_tentIccLip_of_le_one hle_k₂ hle_m₁ q.2,
        abs_of_pos (sub_pos.mpr hlt₂), div_self (sub_ne_zero.mpr hlt₂.ne')]
    rw [hp_val, hq_val]; norm_num

/-- For `ε < 2`, the singleton `{tentIccLip}` admits no finite open-ball cover of
`OffDiag (Set.Icc (0 : ℝ) 2)` satisfying the Condition (LDS) oscillation bound `≤ ε`. -/
theorem not_exists_openBall_cover_lds_tentIccLip {ε : ℝ} (hε : ε < 2) :
    ¬ ∃ (N : ℕ) (c : Fin N → OffDiag (Set.Icc (0 : ℝ) 2)) (r : Fin N → ℝ),
      (∀ i, 0 < r i) ∧ (⋃ i, Metric.ball (c i) (r i)) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ Metric.ball (c i) (r i), ∀ q ∈ Metric.ball (c i) (r i),
          ∀ f ∈ ({tentIccLip} : Set (LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ)),
            ‖deLeeuwFun idComparison f p - deLeeuwFun idComparison f q‖ ≤ ε := by
  rintro ⟨N, c, r, _, hcov, hosc⟩
  obtain ⟨i, p, q, hp, hq, heq⟩ := exists_ball_osc_eq_two_tentIccLip c r hcov
  linarith [hosc i p hp q hq tentIccLip rfl]

/-- The two-element subset `{tentIccLip, 0}` of `LipSpace idComparison (Set.Icc (0 : ℝ) 2) 0 ℝ` is
precompact. -/
theorem totallyBounded_tentIccLip_pair :
    TotallyBounded
      ({tentIccLip, 0} : Set (LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ)) :=
  (Set.toFinite _).totallyBounded

/-- For the two-element precompact set `A = {tentIccLip, 0}` and every finite open-ball cover of
`OffDiag (Set.Icc (0 : ℝ) 2)`, there exist a ball in the cover, an element `h ∈ A - A`, and points
`p, q` in that ball whose scalar difference quotients differ by `1`. -/
theorem exists_ball_osc_eq_one_tentIccLip_pair {N : ℕ}
    (c : Fin N → OffDiag (Set.Icc (0 : ℝ) 2)) (r : Fin N → ℝ)
    (hcov : (⋃ i, Metric.ball (c i) (r i)) = Set.univ) :
    let A : Set (LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ) := {tentIccLip, 0}
    ∃ (i : Fin N) (h : LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ),
      h ∈ A - A ∧
        ∃ (p : OffDiag (Set.Icc (0 : ℝ) 2)) (q : OffDiag (Set.Icc (0 : ℝ) 2)),
          p ∈ Metric.ball (c i) (r i) ∧ q ∈ Metric.ball (c i) (r i) ∧
            |‖h p.1.1 - h p.1.2‖ / dist p.1.1 p.1.2 -
              ‖h q.1.1 - h q.1.2‖ / dist q.1.1 q.1.2| = 1 := by
  intro A
  obtain ⟨i, hone_snd, hSinf⟩ := exists_infinite_leftOne_in_ball c r hcov
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sub_pos.mpr hone_snd)
  obtain ⟨k, hk_mem, hMk⟩ := hSinf.exists_gt M
  have hk_cast : ((M : ℝ) + 1) < (k : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right hMk 1
  have hk_div : 1 / (k + 1 : ℝ) < r i - dist oneIcc (c i).1.2 :=
    (one_div_lt_one_div_of_lt (by positivity) hk_cast).trans hM
  have hk_ball : leftOneOffDiag k ∈ Metric.ball (c i) (r i) := hk_mem
  have hk_fst : dist (leftSeqIcc k) (c i).1.1 < r i := by
    rw [Set.mem_ofPred_eq, Metric.mem_ball, OffDiag.dist_def] at hk_mem
    exact (le_max_left _ _).trans_lt hk_mem
  have hpos_div : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  have hk_right_snd : dist (rightSeqIcc k) (c i).1.2 < r i := by
    have hd : dist (rightSeqIcc k) oneIcc = 1 / (k + 1 : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(1 + 1 / (k + 1 : ℝ)) - 1| = 1 / (k + 1 : ℝ)
      rw [show (1 + 1 / (k + 1 : ℝ)) - 1 = 1 / (k + 1 : ℝ) by ring, abs_of_pos hpos_div]
    linarith [dist_triangle (rightSeqIcc k) oneIcc (c i).1.2]
  let q : OffDiag (Set.Icc (0 : ℝ) 2) :=
    ⟨(leftSeqIcc k, rightSeqIcc k), fun h ↦ by
      have hval : (leftSeqIcc k : ℝ) = (rightSeqIcc k : ℝ) := congrArg Subtype.val h
      change 1 - 1 / (k + 1 : ℝ) = 1 + 1 / (k + 1 : ℝ) at hval; linarith⟩
  have hh_mem : tentIccLip ∈ A - A := by
    rw [← sub_zero tentIccLip]; exact Set.sub_mem_sub (by simp [A]) (by simp [A])
  refine ⟨i, tentIccLip, hh_mem, leftOneOffDiag k, q, hk_ball, ?_, ?_⟩
  · rw [Metric.mem_ball, OffDiag.dist_def]; exact max_lt hk_fst hk_right_snd
  · have hleft_val : tentIccLip (leftSeqIcc k) = 1 - 1 / (k + 1 : ℝ) := by
      rw [tentIccLip_apply]
      change 1 - |(1 - 1 / (k + 1 : ℝ)) - 1| = 1 - 1 / (k + 1 : ℝ)
      rw [show (1 - 1 / (k + 1 : ℝ)) - 1 = -(1 / (k + 1 : ℝ)) by ring, abs_neg,
        abs_of_pos hpos_div]
    have hone_val : tentIccLip oneIcc = 1 := by
      rw [tentIccLip_apply]; change 1 - |(1 : ℝ) - 1| = 1; norm_num
    have hright_val : tentIccLip (rightSeqIcc k) = 1 - 1 / (k + 1 : ℝ) := by
      rw [tentIccLip_apply]
      change 1 - |(1 + 1 / (k + 1 : ℝ)) - 1| = 1 - 1 / (k + 1 : ℝ)
      rw [show (1 + 1 / (k + 1 : ℝ)) - 1 = 1 / (k + 1 : ℝ) by ring, abs_of_pos hpos_div]
    have hdist_p : dist (leftOneOffDiag k).1.1 (leftOneOffDiag k).1.2 = 1 / (k + 1 : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(1 - 1 / (k + 1 : ℝ)) - 1| = 1 / (k + 1 : ℝ)
      rw [show (1 - 1 / (k + 1 : ℝ)) - 1 = -(1 / (k + 1 : ℝ)) by ring, abs_neg,
        abs_of_pos hpos_div]
    have hp_quot :
        ‖tentIccLip (leftOneOffDiag k).1.1 - tentIccLip (leftOneOffDiag k).1.2‖ /
          dist (leftOneOffDiag k).1.1 (leftOneOffDiag k).1.2 = 1 := by
      change ‖tentIccLip (leftSeqIcc k) - tentIccLip oneIcc‖ /
        dist (leftOneOffDiag k).1.1 (leftOneOffDiag k).1.2 = 1
      rw [hleft_val, hone_val, hdist_p, Real.norm_eq_abs,
        show (1 - 1 / (k + 1 : ℝ)) - 1 = -(1 / (k + 1 : ℝ)) by ring, abs_neg,
        abs_of_pos hpos_div, div_self hpos_div.ne']
    have hq_quot : ‖tentIccLip q.1.1 - tentIccLip q.1.2‖ / dist q.1.1 q.1.2 = 0 := by
      change ‖tentIccLip (leftSeqIcc k) - tentIccLip (rightSeqIcc k)‖ / dist q.1.1 q.1.2 = 0
      rw [hleft_val, hright_val, sub_self, norm_zero, zero_div]
    rw [hp_quot, hq_quot]; norm_num

/-- For `ε < 1`, the algebraic difference `A - A` of the precompact pair `A = {tentIccLip, 0}`
admits no finite open-ball cover of `OffDiag (Set.Icc (0 : ℝ) 2)` satisfying the Condition (L)
oscillation bound `≤ ε`. -/
theorem not_exists_openBall_cover_l_sub_tentIccLip_pair {ε : ℝ} (hε : ε < 1) :
    let A : Set (LipSpace idComparison (Set.Icc (0 : ℝ) 2) ⟨0, by norm_num⟩ ℝ) := {tentIccLip, 0}
    ¬ ∃ (N : ℕ) (c : Fin N → OffDiag (Set.Icc (0 : ℝ) 2)) (r : Fin N → ℝ),
      (∀ i, 0 < r i) ∧ (⋃ i, Metric.ball (c i) (r i)) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ Metric.ball (c i) (r i), ∀ q ∈ Metric.ball (c i) (r i),
          ∀ h ∈ A - A,
            |‖h p.1.1 - h p.1.2‖ / idComparison (nndist p.1.1 p.1.2) -
              ‖h q.1.1 - h q.1.2‖ / idComparison (nndist q.1.1 q.1.2)| ≤ ε := by
  intro A; rintro ⟨N, c, r, _, hcov, hosc⟩
  obtain ⟨i, h, hh, p, q, hp, hq, heq⟩ := exists_ball_osc_eq_one_tentIccLip_pair c r hcov
  have hle := hosc i p hp q hq h hh
  simp only [idComparison_apply, coe_nndist] at hle; linarith

end OpenBallCounterexample

/-! ### Compactness criteria in $\mathrm{BLip}_\varphi(X, E)$ on arbitrary domains -/

section BLipSpaceCompactness

private noncomputable def blipToBCFAddHom {φ : ComparisonFunction} {X : Type*} [MetricSpace X]
    {E : Type*} [NormedAddCommGroup E] : BLipSpace φ X E →+ (X →ᵇ E) where
  toFun := BLipSpace.toBCF
  map_zero' := rfl
  map_add' := BLipSpace.toBCF_add

private theorem totallyBounded_blipSpace_iff_prod {X : Type*} [MetricSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} (A : Set (BLipSpace φ X E)) :
    TotallyBounded A ↔
      TotallyBounded (BLipSpace.toBCF '' A) ∧ TotallyBounded (blipDeLeeuwMap '' A) := by
  rw [← totallyBounded_image_iff isometry_blipToProd.isUniformInducing,
    totallyBounded_withLp_one_image_iff blipToProd_fst blipToProd_snd]; rfl

/-- Precompactness criterion in $\mathrm{BLip}_\varphi(X, E)$ on an arbitrary metric space $X$: a
nonempty subset $A$ is precompact if and only if $A - A$ satisfies both Condition (L) and
Condition (B), and every pointwise evaluation section $A(x)$ is precompact in $E$. -/
theorem totallyBounded_blipSpace_iff {X : Type*} [MetricSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionL φ (A - A) ∧ SatisfiesConditionB (A - A) ∧
        ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_blipSpace_iff_prod,
    totallyBounded_cxe_iff (hA.image BLipSpace.toBCF),
    totallyBounded_cxe_iff (hA.image blipDeLeeuwMap),
    ← satisfiesConditionL_blipSpace_sub_iff_conditionB_deLeeuw]
  have hB : SatisfiesConditionB (BLipSpace.toBCF '' A - BLipSpace.toBCF '' A) ↔
      SatisfiesConditionB (A - A) := by
    have hsub : BLipSpace.toBCF '' A - BLipSpace.toBCF '' A = BLipSpace.toBCF '' (A - A) :=
      (Set.image_sub (blipToBCFAddHom (φ := φ) (X := X) (E := E))).symm
    rw [hsub, satisfiesConditionB_def, satisfiesConditionB_def]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl
  have hsec : ∀ x : X, evalSection (BLipSpace.toBCF '' A) x = evalSection A x := fun x ↦ by
    ext e; simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]; rfl
  have hde_sec : (∀ x : X, TotallyBounded (evalSection A x)) →
      ∀ p : OffDiag X, TotallyBounded (evalSection (blipDeLeeuwMap '' A) p) := by
    intro hAsec p
    refine (totallyBounded_smul_set (φ (nndist p.1.1 p.1.2))⁻¹
      (totallyBounded_sub_set (hAsec p.1.1) (hAsec p.1.2))).subset ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f p.1.1 - f p.1.2, Set.sub_mem_sub (mem_evalSection.mpr ⟨f, hf, rfl⟩)
      (mem_evalSection.mpr ⟨f, hf, rfl⟩), (blipDeLeeuwMap_apply f p).symm⟩
  rw [hB]; simp_rw [hsec]
  exact ⟨fun ⟨⟨hB', hsec'⟩, ⟨hL', _⟩⟩ ↦ ⟨hL', hB', hsec'⟩,
    fun ⟨hL', hB', hsec'⟩ ↦ ⟨⟨hB', hsec'⟩, ⟨hL', hde_sec hsec'⟩⟩⟩

/-- Relative compactness criterion in $\mathrm{BLip}_\varphi(X, E)$ when $E$ is a Banach space. -/
theorem isCompact_closure_blipSpace_iff {X : Type*} [MetricSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionL φ (A - A) ∧ SatisfiesConditionB (A - A) ∧
        ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_blipSpace_iff hA]

/-- Finite-dimensional precompactness criterion in $\mathrm{BLip}_\varphi(X, E)$: when $E$ is
finite-dimensional over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a nonempty subset $A$ is
precompact if and only if $A$ is norm bounded and satisfies both Condition (DS) and
Condition (LDS). -/
theorem totallyBounded_blipSpace_finiteDimensional_iff
    {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MetricSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      Bornology.IsBounded A ∧ SatisfiesConditionDS A ∧ SatisfiesConditionLDS φ A := by
  rw [totallyBounded_blipSpace_iff_prod,
    totallyBounded_cxe_finiteDimensional_iff_isBounded (𝕜 := 𝕜) (hA.image BLipSpace.toBCF),
    totallyBounded_cxe_finiteDimensional_iff_isBounded (𝕜 := 𝕜) (hA.image blipDeLeeuwMap),
    ← satisfiesConditionLDS_blipSpace_iff_conditionDS_deLeeuw]
  have hDS : SatisfiesConditionDS (BLipSpace.toBCF '' A) ↔ SatisfiesConditionDS A := by
    rw [satisfiesConditionDS_def, satisfiesConditionDS_def]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl
  have hbdd : Bornology.IsBounded A ↔
      Bornology.IsBounded (BLipSpace.toBCF '' A) ∧ Bornology.IsBounded (blipDeLeeuwMap '' A) := by
    constructor
    · intro hAbdd
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : BLipSpace φ X E)).mp hAbdd
      refine ⟨(Metric.isBounded_iff_subset_closedBall (0 : X →ᵇ E)).mpr ⟨R, ?_⟩,
        (Metric.isBounded_iff_subset_closedBall (0 : OffDiag X →ᵇ E)).mpr ⟨R, ?_⟩⟩
      · rintro _ ⟨f, hfA, rfl⟩
        have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
        rw [Metric.mem_closedBall, dist_zero_right]; exact (BLipSpace.norm_toBCF_le f).trans hfR
      · rintro _ ⟨f, hfA, rfl⟩
        have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
        rw [Metric.mem_closedBall, dist_zero_right, norm_blipDeLeeuwMap]
        exact (BLipSpace.lipSeminorm_le_norm f).trans hfR
    · rintro ⟨hb₁, hb₂⟩
      obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X →ᵇ E)).mp hb₁
      obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : OffDiag X →ᵇ E)).mp hb₂
      refine (Metric.isBounded_iff_subset_closedBall (0 : BLipSpace φ X E)).mpr ⟨R₁ + R₂, ?_⟩
      intro f hfA
      have hf₁ : ‖f.toBCF‖ ≤ R₁ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ ⟨f, hfA, rfl⟩
      have hf₂ : ‖blipDeLeeuwMap f‖ ≤ R₂ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ ⟨f, hfA, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, BLipSpace.norm_eq, ← norm_blipDeLeeuwMap]
      exact add_le_add hf₁ hf₂
  rw [hDS, hbdd]; tauto

/-- Concrete specialization of the finite-dimensional $\mathrm{BLip}_\varphi$ precompactness
criterion to $E = \mathrm{Fin}\, n \to \mathbb{K}$ ($\mathbb{K}^n$ with supremum norm). -/
theorem totallyBounded_blipSpace_pi_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔
      Bornology.IsBounded A ∧ SatisfiesConditionDS A ∧ SatisfiesConditionLDS φ A :=
  totallyBounded_blipSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Concrete specialization of the finite-dimensional $\mathrm{BLip}_\varphi$ precompactness
criterion to `EuclideanSpace 𝕜 (Fin n)` ($\mathbb{K}^n$ with Euclidean norm). -/
theorem totallyBounded_blipSpace_euclideanSpace_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*} [MetricSpace X]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X (EuclideanSpace 𝕜 (Fin n)))}
    (hA : A.Nonempty) :
    TotallyBounded A ↔
      Bornology.IsBounded A ∧ SatisfiesConditionDS A ∧ SatisfiesConditionLDS φ A :=
  totallyBounded_blipSpace_finiteDimensional_iff (𝕜 := 𝕜) hA

end BLipSpaceCompactness

/-! ### Moving-tent example on $\mathbb{R}$ separating $\mathrm{Lip}$ and $\mathrm{BLip}$ -/

section MovingTentExample

private theorem movingTent_piecewise_eq_max (n : ℕ) (x : ℝ) :
    (if x ∈ Set.Icc (0 : ℝ) (2 * (n + 1 : ℝ)) then 1 - |x / (n + 1 : ℝ) - 1| else 0) =
      max 0 (1 - |x / (n + 1 : ℝ) - 1|) := by
  have hL : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  split_ifs with hx
  · rcases hx with ⟨hx₀, hx₂⟩
    have hdiv₀ : 0 ≤ x / (n + 1 : ℝ) := div_nonneg hx₀ hL.le
    have hdiv₂ : x / (n + 1 : ℝ) ≤ 2 := (div_le_iff₀ hL).mpr hx₂
    have habs : |x / (n + 1 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (max_eq_right (by linarith)).symm
  · refine (max_eq_left ?_).symm
    have hnot : x < 0 ∨ 2 * (n + 1 : ℝ) < x := by by_contra! h; exact hx ⟨h.1, h.2⟩
    rcases hnot with hlt | hgt
    · have hdiv : x / (n + 1 : ℝ) < 0 := div_neg_of_neg_of_pos hlt hL
      have habs : 1 < |x / (n + 1 : ℝ) - 1| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    · have hdiv : 2 < x / (n + 1 : ℝ) := (lt_div_iff₀ hL).mpr hgt
      have habs : 1 < |x / (n + 1 : ℝ) - 1| := by rw [abs_of_pos (by linarith)]; linarith
      linarith

private theorem abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    exact abs_le.mpr
      ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
       by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩

private theorem movingTent_norm_sub_le (n : ℕ) (x y : ℝ) :
    ‖(if x ∈ Set.Icc (0 : ℝ) (2 * (n + 1 : ℝ)) then 1 - |x / (n + 1 : ℝ) - 1| else 0) -
      (if y ∈ Set.Icc (0 : ℝ) (2 * (n + 1 : ℝ)) then 1 - |y / (n + 1 : ℝ) - 1| else 0)‖ ≤
      1 / (n + 1 : ℝ) * idComparison (nndist x y) := by
  have hL : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [movingTent_piecewise_eq_max, movingTent_piecewise_eq_max, idComparison_apply, coe_nndist,
    Real.dist_eq, Real.norm_eq_abs]
  calc
    |max 0 (1 - |x / (n + 1 : ℝ) - 1|) - max 0 (1 - |y / (n + 1 : ℝ) - 1|)|
      ≤ |(1 - |x / (n + 1 : ℝ) - 1|) - (1 - |y / (n + 1 : ℝ) - 1|)| := abs_max_zero_sub_le _ _
    _ = |(|y / (n + 1 : ℝ) - 1| - |x / (n + 1 : ℝ) - 1|)| := by ring_nf
    _ ≤ |(y / (n + 1 : ℝ) - 1) - (x / (n + 1 : ℝ) - 1)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(x - y) / (n + 1 : ℝ)| := by rw [← abs_neg]; ring_nf
    _ = 1 / (n + 1 : ℝ) * |x - y| := by rw [abs_div, abs_of_pos hL, one_div_mul_eq_div]

/-- The $n$-th moving tent function on $\mathbb{R}$, equal to
$1 - \left|\frac{x}{n + 1} - 1\right|$ on $[0, 2(n + 1)]$ and $0$ elsewhere, bundled in
$\mathrm{BLip}(\mathbb{R}, \mathbb{R})$. -/
noncomputable def movingTentBLip (n : ℕ) : BLipSpace idComparison ℝ ℝ :=
  BLipSpace.ofNormLe
    (fun x : ℝ ↦
      if x ∈ Set.Icc (0 : ℝ) (2 * (n + 1 : ℝ)) then 1 - |x / (n + 1 : ℝ) - 1| else 0)
    (by exact isPhiLipschitz_of_le (movingTent_norm_sub_le n))
    1
    (by
      intro x
      rw [movingTent_piecewise_eq_max, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _)))

@[simp, grind =]
theorem movingTentBLip_apply (n : ℕ) (x : ℝ) :
    movingTentBLip n x =
      if x ∈ Set.Icc (0 : ℝ) (2 * (n + 1 : ℝ)) then 1 - |x / (n + 1 : ℝ) - 1| else 0 := rfl

/-- Representation of `movingTentBLip n x` as `max 0 (1 - |x / (n + 1) - 1|)`. -/
theorem movingTentBLip_eq_max (n : ℕ) (x : ℝ) :
    movingTentBLip n x = max 0 (1 - |x / (n + 1 : ℝ) - 1|) :=
  movingTent_piecewise_eq_max n x

private theorem movingTentBLip_nonneg (n : ℕ) (x : ℝ) : 0 ≤ movingTentBLip n x := by
  rw [movingTentBLip_eq_max]; exact le_max_left _ _

private theorem movingTentBLip_le_one (n : ℕ) (x : ℝ) : movingTentBLip n x ≤ 1 := by
  rw [movingTentBLip_eq_max]; exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

private theorem movingTentBLip_zero_arg (n : ℕ) : movingTentBLip n 0 = 0 := by
  rw [movingTentBLip_eq_max, zero_div, zero_sub, abs_neg, abs_one, sub_self, max_self]

private theorem movingTentBLip_peak (n : ℕ) : movingTentBLip n (n + 1 : ℝ) = 1 := by
  have hL : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [movingTentBLip_eq_max, div_self hL, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]

private theorem movingTentBLip_eq_zero_of_two_mul_le {n : ℕ} {x : ℝ}
    (hx : 2 * (n + 1 : ℝ) ≤ x) : movingTentBLip n x = 0 := by
  have hL : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiv : 2 ≤ x / (n + 1 : ℝ) := (le_div_iff₀ hL).mpr hx
  have habs : 1 ≤ |x / (n + 1 : ℝ) - 1| :=
    (by linarith : 1 ≤ x / (n + 1 : ℝ) - 1).trans (le_abs_self _)
  rw [movingTentBLip_eq_max]; exact max_eq_left (by linarith)

/-- Exact Lipschitz seminorm of `movingTentBLip n`: $|f_{n+1}|_1 = \frac{1}{n + 1}$. -/
theorem lipSeminorm_movingTentBLip (n : ℕ) :
    lipSeminorm idComparison (movingTentBLip n) = 1 / (n + 1 : ℝ) := by
  have hL : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine le_antisymm
    ((lipSeminorm_le_iff (movingTentBLip n).isPhiLipschitz (by positivity)).mpr
      (movingTent_norm_sub_le n)) ?_
  have h := (movingTentBLip n).isPhiLipschitz.div_le_lipSeminorm (x := (n + 1 : ℝ)) (y := 0)
    hL.ne'
  rwa [movingTentBLip_peak, movingTentBLip_zero_arg, sub_zero, norm_one, idComparison_apply,
    coe_nndist, Real.dist_eq, sub_zero, abs_of_pos hL] at h

/-- Exact $\mathrm{Lip}(\mathbb{R}, \mathbb{R})$ norm of `movingTentBLip n` with basepoint $0$:
$\|f_{n+1}\|_1 = \frac{1}{n + 1}$. -/
theorem norm_toLipSpace_movingTentBLip (n : ℕ) :
    ‖(movingTentBLip n).toLipSpace 0‖ = 1 / (n + 1 : ℝ) := by
  rw [LipSpace.norm_def, BLipSpace.toLipSpace_apply, movingTentBLip_zero_arg, norm_zero, zero_add,
    BLipSpace.coe_toLipSpace, lipSeminorm_movingTentBLip]

/-- The moving-tent family `{movingTentBLip n | n : ℕ} ∪ {0}` in $\mathrm{BLip}(\mathbb{R},
\mathbb{R})$. -/
noncomputable def movingTentBLipSet : Set (BLipSpace idComparison ℝ ℝ) :=
  Set.range movingTentBLip ∪ {0}

/-- Unfolding equation for `movingTentBLipSet`. -/
theorem movingTentBLipSet_def : movingTentBLipSet = Set.range movingTentBLip ∪ {0} := rfl

/-- The image of `movingTentBLipSet` in $\mathrm{Lip}(\mathbb{R}, \mathbb{R})$ with basepoint
$0$. -/
noncomputable def movingTentLipSet : Set (LipSpace idComparison ℝ (0 : ℝ) ℝ) :=
  (fun f : BLipSpace idComparison ℝ ℝ ↦ f.toLipSpace 0) '' movingTentBLipSet

/-- Unfolding equation for `movingTentLipSet`. -/
theorem movingTentLipSet_def :
    movingTentLipSet =
      (fun f : BLipSpace idComparison ℝ ℝ ↦ f.toLipSpace 0) '' movingTentBLipSet := rfl

/-- As $n \to \infty$, the $\mathrm{Lip}(\mathbb{R}, \mathbb{R})$ norm of `movingTentBLip n`
converges to $0$. -/
theorem tendsto_norm_toLipSpace_movingTentBLip :
    Tendsto (fun n : ℕ ↦ ‖(movingTentBLip n).toLipSpace (0 : ℝ)‖) atTop (𝓝 0) := by
  simp_rw [norm_toLipSpace_movingTentBLip]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The moving-tent family is precompact in $\mathrm{Lip}(\mathbb{R}, \mathbb{R})$. -/
theorem totallyBounded_movingTentLipSet : TotallyBounded movingTentLipSet := by
  have htend : Tendsto (fun n : ℕ ↦ (movingTentBLip n).toLipSpace (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa using tendsto_norm_toLipSpace_movingTentBLip
  refine htend.isCompact_insert_range.totallyBounded.subset ?_
  rintro _ ⟨f, ⟨n, rfl⟩ | rfl, rfl⟩
  · exact Set.mem_insert_of_mem _ ⟨n, rfl⟩
  · exact Set.mem_insert _ _

private theorem movingTentLipSet_nonempty : movingTentLipSet.Nonempty := ⟨0, 0, Or.inr rfl, rfl⟩

/-- The algebraic difference `movingTentLipSet - movingTentLipSet` satisfies Condition (L). -/
theorem satisfiesConditionL_sub_movingTentLipSet :
    SatisfiesConditionL idComparison (movingTentLipSet - movingTentLipSet) :=
  ((totallyBounded_lipSpace_iff movingTentLipSet_nonempty).mp totallyBounded_movingTentLipSet).1

/-- The moving-tent family `movingTentLipSet` satisfies Condition (LDS). -/
theorem satisfiesConditionLDS_movingTentLipSet :
    SatisfiesConditionLDS idComparison movingTentLipSet :=
  ((totallyBounded_lipSpace_finiteDimensional_iff (𝕜 := ℝ) movingTentLipSet_nonempty).mp
    totallyBounded_movingTentLipSet).2

/-- Every pointwise evaluation section `evalSection movingTentBLipSet x` (`x : ℝ`) is contained in
`[0, 1]` and is therefore precompact in `ℝ`. -/
theorem totallyBounded_evalSection_movingTentBLipSet (x : ℝ) :
    TotallyBounded (evalSection movingTentBLipSet x) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded.subset ?_
  rintro _ ⟨f, ⟨n, rfl⟩ | rfl, rfl⟩
  · exact ⟨movingTentBLip_nonneg n x, movingTentBLip_le_one n x⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The algebraic difference `movingTentBLipSet - movingTentBLipSet` does not satisfy
Condition (B). -/
theorem not_satisfiesConditionB_sub_movingTentBLipSet :
    ¬ SatisfiesConditionB (movingTentBLipSet - movingTentBLipSet) := by
  intro hB
  obtain ⟨N, U, hcov, hosc⟩ := satisfiesConditionB_def _ |>.mp hB (1 / 2) (by norm_num)
  have hmem : ∀ k : ℕ, ∃ i : Fin N, (k + 1 : ℝ) ∈ U i :=
    fun k ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (k + 1 : ℝ))
  choose idx hidx using hmem
  have _ : Nonempty (Fin N) := ⟨idx 0⟩
  obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber idx
  have hSinf : {k : ℕ | (k + 1 : ℝ) ∈ U i}.Infinite :=
    Set.Infinite.mono (fun k hk ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hk
      exact hk ▸ hidx k) (Set.infinite_coe_iff.mp hinf)
  obtain ⟨n, hn_mem⟩ := hSinf.nonempty
  obtain ⟨m, hm_mem, hnm⟩ := hSinf.exists_gt (2 * n + 1)
  have h2le : 2 * (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by
    exact_mod_cast (show 2 * (n + 1) ≤ m + 1 by omega)
  have hh_mem : movingTentBLip n ∈ movingTentBLipSet - movingTentBLipSet := by
    rw [← sub_zero (movingTentBLip n)]
    exact Set.sub_mem_sub (Or.inl ⟨n, rfl⟩) (Or.inr rfl)
  have hle := hosc i (n + 1 : ℝ) hn_mem (m + 1 : ℝ) hm_mem (movingTentBLip n) hh_mem
  change |‖movingTentBLip n (n + 1 : ℝ)‖ - ‖movingTentBLip n (m + 1 : ℝ)‖| ≤ 1 / 2 at hle
  rw [movingTentBLip_peak, movingTentBLip_eq_zero_of_two_mul_le h2le] at hle
  norm_num at hle

/-- The moving-tent family `movingTentBLipSet` does not satisfy Condition (DS). -/
theorem not_satisfiesConditionDS_movingTentBLipSet :
    ¬ SatisfiesConditionDS movingTentBLipSet := fun hDS ↦
  not_satisfiesConditionB_sub_movingTentBLipSet
    ((hDS.sub_of_coe_sub fun _ _ _ ↦ rfl).satisfiesConditionB)

/-- The moving-tent family `movingTentBLipSet` is bounded in the norm of
$\mathrm{BLip}(\mathbb{R}, \mathbb{R})$. -/
theorem isBounded_movingTentBLipSet : Bornology.IsBounded movingTentBLipSet := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : BLipSpace idComparison ℝ ℝ)).mpr ⟨2, ?_⟩
  intro f hf; rw [Metric.mem_closedBall, dist_zero_right]
  rcases hf with ⟨n, rfl⟩ | rfl
  · rw [BLipSpace.norm_eq, lipSeminorm_movingTentBLip]
    have hbcf : ‖(movingTentBLip n).toBCF‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
        rw [BLipSpace.toBCF_apply, Real.norm_of_nonneg (movingTentBLip_nonneg n x)]
        exact movingTentBLip_le_one n x
    have hsem : 1 / (n + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
    linarith
  · simp

/-- No subsequence of `movingTentBLip` is Cauchy in $\mathrm{BLip}(\mathbb{R}, \mathbb{R})$. -/
theorem not_cauchySeq_subseq_movingTentBLip (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ CauchySeq (movingTentBLip ∘ φ) := by
  intro hc
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc (1 / 2) (by norm_num)
  let l : ℕ := max K (2 * φ K + 1)
  have h2le : 2 * (φ K + 1 : ℝ) ≤ (φ l + 1 : ℝ) := by
    have h1 : 2 * φ K + 1 ≤ l := le_max_right _ _
    have h2 : l ≤ φ l := hφ.id_le l
    exact_mod_cast (show 2 * (φ K + 1) ≤ φ l + 1 by omega)
  have hdist := hK l (le_max_left _ _) K le_rfl
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hdist
  have hpt : 1 ≤ ‖movingTentBLip (φ l) - movingTentBLip (φ K)‖ := by
    calc
      (1 : ℝ) = ‖(movingTentBLip (φ l) - movingTentBLip (φ K)) (φ l + 1 : ℝ)‖ := by
        change 1 = ‖movingTentBLip (φ l) (φ l + 1 : ℝ) - movingTentBLip (φ K) (φ l + 1 : ℝ)‖
        rw [movingTentBLip_peak, movingTentBLip_eq_zero_of_two_mul_le h2le, sub_zero, norm_one]
      _ ≤ ‖movingTentBLip (φ l) - movingTentBLip (φ K)‖ := BLipSpace.norm_apply_le _ _
  linarith

/-- Despite being bounded in $\mathrm{BLip}(\mathbb{R}, \mathbb{R})$ and precompact in
$\mathrm{Lip}(\mathbb{R}, \mathbb{R})$, `movingTentBLipSet` is not precompact in
$\mathrm{BLip}(\mathbb{R}, \mathbb{R})$. -/
theorem not_totallyBounded_movingTentBLipSet : ¬ TotallyBounded movingTentBLipSet := by
  intro htb
  obtain ⟨φ, hφ, hc⟩ :=
    (totallyBounded_iff_forall_seq_has_cauchy_subseq movingTentBLipSet).mp htb
      movingTentBLip (fun n ↦ Or.inl ⟨n, rfl⟩)
  exact not_cauchySeq_subseq_movingTentBLip φ hφ hc

end MovingTentExample

end Papers.arxiv_2205_04543
