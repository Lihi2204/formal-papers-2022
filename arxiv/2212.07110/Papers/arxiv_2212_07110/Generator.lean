module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2212_07110.Defs
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Semigroup Generator and Compact Inverse for the Beam System (`arXiv:2212.07110v1`, §3)

Under standard Lean axioms, this module constructs the unbounded beam operator `𝒜` on the coupled
state Hilbert space `ℋ`, establishes its exact dissipativity identity, constructs its explicit
compact inverse via a `4 × 4` interface transmission system, and proves that `𝒜` generates a
`ℂ`-linear contraction `C₀`-semigroup.

## Main declarations

* `Papers.arxiv_2212_07110.beamDomain`, `Papers.arxiv_2212_07110.beamOperator`,
  `Papers.arxiv_2212_07110.domainV4`, `Papers.arxiv_2212_07110.domainV2`,
  `Papers.arxiv_2212_07110.domainW4`, `Papers.arxiv_2212_07110.domainW2`
* `Papers.arxiv_2212_07110.re_inner_beamOperator_self`
* `Papers.arxiv_2212_07110.beamInterfaceMatrix`,
  `Papers.arxiv_2212_07110.det_beamInterfaceMatrix`
* `Papers.arxiv_2212_07110.beamOperatorInv`, `Papers.arxiv_2212_07110.beamOperator_bijective`,
  `Papers.arxiv_2212_07110.isCompactOperator_beamOperatorInv`,
  `Papers.arxiv_2212_07110.hasCompactResolvent_beamOperator`
* `Papers.arxiv_2212_07110.beamContractionSemigroup`, `Papers.arxiv_2212_07110.beamSemigroup`,
  `Papers.arxiv_2212_07110.complexGenerator_beamSemigroup`

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`, §3, Lemma 3.1 `\label{propA}`):
  `beamDomain`, `beamOperator`, `re_inner_beamOperator_self`, `beamInterfaceMatrix`,
  `det_beamInterfaceMatrix`, `beamOperatorInv`, `beamOperator_bijective`,
  `isCompactOperator_beamOperatorInv`, `zero_mem_resolventSet_beamOperator`,
  `hasCompactResolvent_beamOperator`, `dense_beamOperator_domain`, `beamContractionSemigroup`,
  `beamSemigroup`, `beamSemigroup_isComplexLinear`, `complexGenerator_beamSemigroup`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Generator Domain `𝒟(𝒜)` and Unbounded Operator `𝒜` -/

/-- Predicate characterizing membership of `z` in the domain `𝒟(𝒜)` of the beam generator. -/
def MemBeamDomain (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : Prop :=
  ∃ (v₄ : HkOpen1D (intervalOpens 0 ℓ₀) 4) (V₂ : H2Left ℓ₀ hℓ₀)
    (w₄ : HkOpen1D (intervalOpens ℓ₀ ℓ) 4) (W₂ : H2Right ℓ₀ ℓ hℓ),
    hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) v₄ = z.v.val ∧
    hkValueL (intervalOpens 0 ℓ₀) 2 V₂.val = z.vVel ∧
    hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) w₄ = z.w.val ∧
    hkValueL (intervalOpens ℓ₀ ℓ) 2 W₂.val = z.wVel ∧
    h2LeftEvalRightL hℓ₀ V₂ = h2RightEvalLeftL hℓ W₂ ∧
    h2LeftDerivEvalRightL hℓ₀ V₂ = h2RightDerivEvalLeftL hℓ W₂ ∧
    hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) v₄ =
      hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) w₄ ∧
    hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) v₄ =
      hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) w₄ - h2RightDerivEvalLeftL hℓ W₂

/-- Complex linear subspace `𝒟(𝒜) ⊆ ℋ` forming the domain of the beam generator. -/
def beamDomain (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Submodule ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ) where
  carrier := {z | MemBeamDomain ℓ₀ ℓ hℓ₀ hℓ z}
  zero_mem' := ⟨0, 0, 0, 0, map_zero _, map_zero _, map_zero _, map_zero _,
    by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨v₄₁, V₂₁, w₄₁, W₂₁, hv₁, hV₁, hw₁, hW₁, ht₁, htd₁, hd2₁, hd3₁⟩
      ⟨v₄₂, V₂₂, w₄₂, W₂₂, hv₂, hV₂, hw₂, hW₂, ht₂, htd₂, hd2₂, hd3₂⟩
    exact ⟨v₄₁ + v₄₂, V₂₁ + V₂₂, w₄₁ + w₄₂, W₂₁ + W₂₂,
      by rw [map_add, hv₁, hv₂, BeamState.add_v, H2Left.add_val],
      by rw [H2Left.add_val, map_add, hV₁, hV₂, BeamState.add_vVel],
      by rw [map_add, hw₁, hw₂, BeamState.add_w, H2Right.add_val],
      by rw [H2Right.add_val, map_add, hW₁, hW₂, BeamState.add_wVel],
      by rw [map_add, map_add, ht₁, ht₂], by rw [map_add, map_add, htd₁, htd₂],
      by rw [map_add, map_add, hd2₁, hd2₂], by rw [map_add, map_add, map_add, hd3₁, hd3₂]; ring⟩
  smul_mem' := by
    rintro c z ⟨v₄, V₂, w₄, W₂, hv, hV, hw, hW, ht, htd, hd2, hd3⟩
    exact ⟨c • v₄, c • V₂, c • w₄, c • W₂,
      by rw [map_smul, hv, BeamState.smul_v, H2Left.smul_val],
      by rw [H2Left.smul_val, map_smul, hV, BeamState.smul_vVel],
      by rw [map_smul, hw, BeamState.smul_w, H2Right.smul_val],
      by rw [H2Right.smul_val, map_smul, hW, BeamState.smul_wVel],
      by rw [map_smul, map_smul, ht], by rw [map_smul, map_smul, htd],
      by rw [map_smul, map_smul, hd2],
      by rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hd3]; ring⟩

@[simp, grind =] theorem mem_beamDomain_iff {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : z ∈ beamDomain ℓ₀ ℓ hℓ₀ hℓ ↔ MemBeamDomain ℓ₀ ℓ hℓ₀ hℓ z :=
  Iff.rfl

section DomainWitnesses
variable {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}

private def beamDomainV4 (z : beamDomain ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (intervalOpens 0 ℓ₀) 4 :=
  z.2.choose
private def beamDomainV2 (z : beamDomain ℓ₀ ℓ hℓ₀ hℓ) : H2Left ℓ₀ hℓ₀ := z.2.choose_spec.choose
private def beamDomainW4 (z : beamDomain ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (intervalOpens ℓ₀ ℓ) 4 :=
  z.2.choose_spec.choose_spec.choose
private def beamDomainW2 (z : beamDomain ℓ₀ ℓ hℓ₀ hℓ) : H2Right ℓ₀ ℓ hℓ :=
  z.2.choose_spec.choose_spec.choose_spec.choose

private lemma beamDomain_specs (z : beamDomain ℓ₀ ℓ hℓ₀ hℓ) :
    hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) (beamDomainV4 z) = z.1.v.val ∧
    hkValueL (intervalOpens 0 ℓ₀) 2 (beamDomainV2 z).val = z.1.vVel ∧
    hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (beamDomainW4 z) = z.1.w.val ∧
    hkValueL (intervalOpens ℓ₀ ℓ) 2 (beamDomainW2 z).val = z.1.wVel ∧
    h2LeftEvalRightL hℓ₀ (beamDomainV2 z) = h2RightEvalLeftL hℓ (beamDomainW2 z) ∧
    h2LeftDerivEvalRightL hℓ₀ (beamDomainV2 z) = h2RightDerivEvalLeftL hℓ (beamDomainW2 z) := by
  have hs := z.2.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

/-- Unbounded generator `𝒜 : ℋ →ₗ.[ℂ] ℋ` of the locally structurally damped Euler-Bernoulli beam:
`𝒜(v, V, w, W) = (V, -v_xxxx, W, -w_xxxx + W_xx)` on `𝒟(𝒜)`. -/
def beamOperator (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →ₗ.[ℂ] BeamState ℓ₀ ℓ hℓ₀ hℓ where
  domain := beamDomain ℓ₀ ℓ hℓ₀ hℓ
  toFun :=
    { toFun z :=
        ⟨beamDomainV2 z, -hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl (beamDomainV4 z),
          beamDomainW2 z, -hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl (beamDomainW4 z) +
            hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (beamDomainW2 z).val,
          (beamDomain_specs z).2.2.2.2.1, (beamDomain_specs z).2.2.2.2.2⟩
      map_add' z₁ z₂ := by
        have s₁ := beamDomain_specs z₁; have s₂ := beamDomain_specs z₂
        have s₁₂ := beamDomain_specs (z₁ + z₂)
        have hv : beamDomainV4 (z₁ + z₂) = beamDomainV4 z₁ + beamDomainV4 z₂ :=
          hkLowerOrderLeL_injective _ 2 4 (by omega) (s₁₂.1.trans
            (by rw [Submodule.coe_add, BeamState.add_v, H2Left.add_val, map_add, s₁.1, s₂.1]))
        have hV : beamDomainV2 (z₁ + z₂) = beamDomainV2 z₁ + beamDomainV2 z₂ :=
          H2Left.ext (hkValueL_injective _ 2 (s₁₂.2.1.trans (by rw [Submodule.coe_add,
            BeamState.add_vVel, H2Left.add_val, map_add, s₁.2.1, s₂.2.1])))
        have hw : beamDomainW4 (z₁ + z₂) = beamDomainW4 z₁ + beamDomainW4 z₂ :=
          hkLowerOrderLeL_injective _ 2 4 (by omega) (s₁₂.2.2.1.trans (by rw [Submodule.coe_add,
            BeamState.add_w, H2Right.add_val, map_add, s₁.2.2.1, s₂.2.2.1]))
        have hW : beamDomainW2 (z₁ + z₂) = beamDomainW2 z₁ + beamDomainW2 z₂ :=
          H2Right.ext (hkValueL_injective _ 2 (s₁₂.2.2.2.1.trans (by rw [Submodule.coe_add,
            BeamState.add_wVel, H2Right.add_val, map_add, s₁.2.2.2.1, s₂.2.2.2.1])))
        exact BeamState.ext (by rw [BeamState.add_v]; exact hV)
          (by rw [BeamState.add_vVel]; dsimp only; rw [hv, map_add, neg_add])
          (by rw [BeamState.add_w]; exact hW)
          (by rw [BeamState.add_wVel]; dsimp only; rw [hw, hW, H2Right.add_val, map_add, map_add]
              abel)
      map_smul' c z := by
        have s := beamDomain_specs z; have sc := beamDomain_specs (c • z)
        have hv : beamDomainV4 (c • z) = c • beamDomainV4 z :=
          hkLowerOrderLeL_injective _ 2 4 (by omega) (sc.1.trans
            (by rw [Submodule.coe_smul_of_tower, BeamState.smul_v, H2Left.smul_val, map_smul, s.1]))
        have hV : beamDomainV2 (c • z) = c • beamDomainV2 z :=
          H2Left.ext (hkValueL_injective _ 2 (sc.2.1.trans (by rw [Submodule.coe_smul_of_tower,
            BeamState.smul_vVel, H2Left.smul_val, map_smul, s.2.1])))
        have hw : beamDomainW4 (c • z) = c • beamDomainW4 z :=
          hkLowerOrderLeL_injective _ 2 4 (by omega) (sc.2.2.1.trans
            (by rw [Submodule.coe_smul_of_tower, BeamState.smul_w, H2Right.smul_val,
              map_smul, s.2.2.1]))
        have hW : beamDomainW2 (c • z) = c • beamDomainW2 z :=
          H2Right.ext (hkValueL_injective _ 2 (sc.2.2.2.1.trans (by rw [Submodule.coe_smul_of_tower,
            BeamState.smul_wVel, H2Right.smul_val, map_smul, s.2.2.2.1])))
        dsimp only [RingHom.id_apply]
        exact BeamState.ext (by rw [BeamState.smul_v]; exact hV)
          (by rw [BeamState.smul_vVel]; dsimp only; rw [hv, map_smul, smul_neg])
          (by rw [BeamState.smul_w]; exact hW)
          (by rw [BeamState.smul_wVel]; dsimp only
              rw [hw, hW, H2Right.smul_val, map_smul, map_smul, smul_add, smul_neg]) }

@[simp, grind =] theorem beamOperator_domain (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain = beamDomain ℓ₀ ℓ hℓ₀ hℓ := by rfl
@[grind =] theorem mem_beamOperator_domain_iff (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain ↔ MemBeamDomain ℓ₀ ℓ hℓ₀ hℓ z := by rfl

/-- Unique `H⁴(0, ℓ₀)` lift of `z.v` for `z ∈ 𝒟(𝒜)`. -/
def domainV4 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) : HkOpen1D (intervalOpens 0 ℓ₀) 4 :=
  beamDomainV4 z
/-- Unique `H²_l(0, ℓ₀)` lift of `z.vVel` for `z ∈ 𝒟(𝒜)`. -/
def domainV2 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) : H2Left ℓ₀ hℓ₀ := beamDomainV2 z
/-- Unique `H⁴(ℓ₀, ℓ)` lift of `z.w` for `z ∈ 𝒟(𝒜)`. -/
def domainW4 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) : HkOpen1D (intervalOpens ℓ₀ ℓ) 4 :=
  beamDomainW4 z
/-- Unique `H²_r(ℓ₀, ℓ)` lift of `z.wVel` for `z ∈ 𝒟(𝒜)`. -/
def domainW2 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) : H2Right ℓ₀ ℓ hℓ := beamDomainW2 z

@[simp, grind =] theorem domainV4_spec (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) (domainV4 z) =
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val := (beamDomain_specs z).1
@[grind =] theorem domainV2_spec (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkValueL (intervalOpens 0 ℓ₀) 2 (domainV2 z).val = (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel :=
  (beamDomain_specs z).2.1
@[simp, grind =] theorem domainW4_spec (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 z) =
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val := (beamDomain_specs z).2.2.1
@[grind =] theorem domainW2_spec (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkValueL (intervalOpens ℓ₀ ℓ) 2 (domainW2 z).val = (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel :=
  (beamDomain_specs z).2.2.2.1

theorem domainV4_eq_of (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain)
    {v₄ : HkOpen1D (intervalOpens 0 ℓ₀) 4}
    (hv : hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) v₄ =
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val) : domainV4 z = v₄ :=
  hkLowerOrderLeL_injective _ 2 4 (by omega) ((domainV4_spec z).trans hv.symm)
theorem domainV2_eq_of (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) {V₂ : H2Left ℓ₀ hℓ₀}
    (hV : hkValueL (intervalOpens 0 ℓ₀) 2 V₂.val = (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel) :
    domainV2 z = V₂ := H2Left.ext (hkValueL_injective _ 2 ((domainV2_spec z).trans hV.symm))
theorem domainW4_eq_of (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain)
    {w₄ : HkOpen1D (intervalOpens ℓ₀ ℓ) 4}
    (hw : hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) w₄ =
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val) : domainW4 z = w₄ :=
  hkLowerOrderLeL_injective _ 2 4 (by omega) ((domainW4_spec z).trans hw.symm)
theorem domainW2_eq_of (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) {W₂ : H2Right ℓ₀ ℓ hℓ}
    (hW : hkValueL (intervalOpens ℓ₀ ℓ) 2 W₂.val = (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel) :
    domainW2 z = W₂ := H2Right.ext (hkValueL_injective _ 2 ((domainW2_spec z).trans hW.symm))

theorem domainV2_trans_val (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    h2LeftEvalRightL hℓ₀ (domainV2 z) = h2RightEvalLeftL hℓ (domainW2 z) :=
  (beamDomain_specs z).2.2.2.2.1
theorem domainV2_trans_deriv (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    h2LeftDerivEvalRightL hℓ₀ (domainV2 z) = h2RightDerivEvalLeftL hℓ (domainW2 z) :=
  (beamDomain_specs z).2.2.2.2.2

theorem domain_trans_val (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 0 < 4) (rightEndpt hℓ₀) (domainV4 z) =
      hkIterEvalL hℓ (by omega : 0 < 4) (leftEndpt hℓ) (domainW4 z) := by
  have h1 := hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 0 < 2) (by omega : 2 ≤ 4)
    (rightEndpt hℓ₀) (domainV4 z)
  have h2 := hkIterEvalL_hkLowerOrderLeL hℓ (by omega : 0 < 2) (by omega : 2 ≤ 4)
    (leftEndpt hℓ) (domainW4 z)
  have htr := z.1.trans_val; rw [domainV4_spec] at h1; rw [domainW4_spec] at h2
  rw [h2LeftEvalRightL_apply, h2RightEvalLeftL_apply] at htr; exact h1.symm.trans (htr.trans h2)

theorem domain_trans_d1 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (domainV4 z) =
      hkIterEvalL hℓ (by omega : 1 < 4) (leftEndpt hℓ) (domainW4 z) := by
  have h1 := hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 1 < 2) (by omega : 2 ≤ 4)
    (rightEndpt hℓ₀) (domainV4 z)
  have h2 := hkIterEvalL_hkLowerOrderLeL hℓ (by omega : 1 < 2) (by omega : 2 ≤ 4)
    (leftEndpt hℓ) (domainW4 z)
  have htr := z.1.trans_deriv; rw [domainV4_spec] at h1; rw [domainW4_spec] at h2
  rw [h2LeftDerivEvalRightL_apply, h2RightDerivEvalLeftL_apply] at htr
  exact h1.symm.trans (htr.trans h2)

theorem domain_trans_d2 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (domainV4 z) =
      hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) (domainW4 z) :=
  z.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
theorem domain_trans_d3 (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) (domainV4 z) =
      hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) (domainW4 z) -
        h2RightDerivEvalLeftL hℓ (domainW2 z) :=
  z.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2

@[simp, grind =] theorem domainV4_eval_zero (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 0 < 4) (leftEndpt hℓ₀) (domainV4 z) = 0 := by
  rw [← hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 0 < 2) (by omega : 2 ≤ 4)
    (leftEndpt hℓ₀) (domainV4 z), domainV4_spec]; exact z.1.v.eval_zero
@[simp, grind =] theorem domainV4_deriv_eval_zero (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ₀ (by omega : 1 < 4) (leftEndpt hℓ₀) (domainV4 z) = 0 := by
  rw [← hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 1 < 2) (by omega : 2 ≤ 4)
    (leftEndpt hℓ₀) (domainV4 z), domainV4_spec]; exact z.1.v.deriv_eval_zero
@[simp, grind =] theorem domainW4_eval_right (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ (by omega : 0 < 4) (rightEndpt hℓ) (domainW4 z) = 0 := by
  rw [← hkIterEvalL_hkLowerOrderLeL hℓ (by omega : 0 < 2) (by omega : 2 ≤ 4)
    (rightEndpt hℓ) (domainW4 z), domainW4_spec]; exact z.1.w.eval_right
@[simp, grind =] theorem domainW4_deriv_eval_right (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    hkIterEvalL hℓ (by omega : 1 < 4) (rightEndpt hℓ) (domainW4 z) = 0 := by
  rw [← hkIterEvalL_hkLowerOrderLeL hℓ (by omega : 1 < 2) (by omega : 2 ≤ 4)
    (rightEndpt hℓ) (domainW4 z), domainW4_spec]; exact z.1.w.deriv_eval_right

@[simp, grind =] theorem beamOperator_v (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ z).v = domainV2 z := by rfl
@[grind =] theorem beamOperator_vVel (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ z).vVel =
      -hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl (domainV4 z) := by rfl
@[simp, grind =] theorem beamOperator_w (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ z).w = domainW2 z := by rfl
@[grind =] theorem beamOperator_wVel (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ z).wVel =
      -hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl (domainW4 z) +
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (domainW2 z).val := by rfl
end DomainWitnesses

/-! ### 2. Dissipativity Identity -/

private lemma ibp_left_clamped {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (v₄ : HkOpen1D (intervalOpens 0 ℓ₀) 4) (u : HkOpen1D (intervalOpens 0 ℓ₀) 2)
    (hu0 : hkIterEvalL hℓ₀ (by omega : 0 < 2) (leftEndpt hℓ₀) u = 0)
    (hu1 : hkIterEvalL hℓ₀ (by omega : 1 < 2) (leftEndpt hℓ₀) u = 0) :
    ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl v₄,
        hkIterDerivL (intervalOpens 0 ℓ₀) 0 2 (by omega) u⟫_ℂ =
      star (hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) v₄) *
          hkIterEvalL hℓ₀ (by omega : 0 < 2) (rightEndpt hℓ₀) u -
        star (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) v₄) *
          hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀) u +
        ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega) v₄,
          hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl u⟫_ℂ := by
  have h := (inner_hkIterDerivL_succ_left hℓ₀ (by omega : 3 + 1 ≤ 4) (by omega : 0 + 1 ≤ 2)
    v₄ u).trans (by rw [inner_hkIterDerivL_succ_left hℓ₀ (by omega : 2 + 1 ≤ 4)
      (by omega : 1 + 1 ≤ 2) v₄ u])
  have h0 : hkIterEvalL hℓ₀ (by omega : 0 < 2) ⟨0, Set.left_mem_Icc.mpr hℓ₀.le⟩ u = 0 := hu0
  have h1 : hkIterEvalL hℓ₀ (by omega : 1 < 2) ⟨0, Set.left_mem_Icc.mpr hℓ₀.le⟩ u = 0 := hu1
  have hr : (⟨ℓ₀, Set.right_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = rightEndpt hℓ₀ := rfl
  rw [h0, h1, mul_zero, mul_zero, sub_zero, sub_zero, hr] at h
  dsimp only [Nat.reduceAdd] at h; linear_combination h

private lemma ibp_right_clamped {ℓ₀ ℓ : ℝ} (hℓ : ℓ₀ < ℓ)
    (w₄ : HkOpen1D (intervalOpens ℓ₀ ℓ) 4) (u : HkOpen1D (intervalOpens ℓ₀ ℓ) 2)
    (hu0 : hkIterEvalL hℓ (by omega : 0 < 2) (rightEndpt hℓ) u = 0)
    (hu1 : hkIterEvalL hℓ (by omega : 1 < 2) (rightEndpt hℓ) u = 0) :
    ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl w₄,
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 0 2 (by omega) u⟫_ℂ =
      -star (hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) w₄) *
          hkIterEvalL hℓ (by omega : 0 < 2) (leftEndpt hℓ) u +
        star (hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) w₄) *
          hkIterEvalL hℓ (by omega : 1 < 2) (leftEndpt hℓ) u +
        ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) w₄,
          hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl u⟫_ℂ := by
  have h := (inner_hkIterDerivL_succ_left hℓ (by omega : 3 + 1 ≤ 4) (by omega : 0 + 1 ≤ 2)
    w₄ u).trans (by rw [inner_hkIterDerivL_succ_left hℓ (by omega : 2 + 1 ≤ 4)
      (by omega : 1 + 1 ≤ 2) w₄ u])
  have h0 : hkIterEvalL hℓ (by omega : 0 < 2) ⟨ℓ, Set.right_mem_Icc.mpr hℓ.le⟩ u = 0 := hu0
  have h1 : hkIterEvalL hℓ (by omega : 1 < 2) ⟨ℓ, Set.right_mem_Icc.mpr hℓ.le⟩ u = 0 := hu1
  have hl : (⟨ℓ₀, Set.left_mem_Icc.mpr hℓ.le⟩ : Set.Icc ℓ₀ ℓ) = leftEndpt hℓ := rfl
  rw [h0, h1, mul_zero, mul_zero, zero_sub, zero_sub, hl] at h
  dsimp only [Nat.reduceAdd] at h; linear_combination h

/-- Exact dissipativity identity on `𝒟(𝒜)`: `Re ⟪𝒜 z, z⟫ = -‖W_x‖²_{L²(ℓ₀, ℓ)}`. -/
theorem re_inner_beamOperator_self {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}
    (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (⟪beamOperator ℓ₀ ℓ hℓ₀ hℓ z, (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re =
      -‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) (domainW2 z).val‖ ^ 2 := by
  have hibp_v := ibp_left_clamped hℓ₀ (domainV4 z) (domainV2 z).val
    (domainV2 z).eval_zero (domainV2 z).deriv_eval_zero
  have hibp_w := ibp_right_clamped hℓ (domainW4 z) (domainW2 z).val
    (domainW2 z).eval_right (domainW2 z).deriv_eval_right
  have hibp_W := inner_hkIterDerivL_succ_left hℓ (by omega : 1 + 1 ≤ 2) (by omega : 0 + 1 ≤ 2)
    (domainW2 z).val (domainW2 z).val
  have hW0 : hkIterEvalL hℓ (by omega : 0 < 2) ⟨ℓ, Set.right_mem_Icc.mpr hℓ.le⟩
      (domainW2 z).val = 0 := (domainW2 z).eval_right
  have hl : (⟨ℓ₀, Set.left_mem_Icc.mpr hℓ.le⟩ : Set.Icc ℓ₀ ℓ) = leftEndpt hℓ := rfl
  rw [hW0, mul_zero, zero_sub, hl] at hibp_W
  have htr0 := domainV2_trans_val z; rw [h2LeftEvalRightL_apply, h2RightEvalLeftL_apply] at htr0
  have htr1 := domainV2_trans_deriv z
  rw [h2LeftDerivEvalRightL_apply, h2RightDerivEvalLeftL_apply] at htr1
  have htr3 := domain_trans_d3 z; rw [h2RightDerivEvalLeftL_apply] at htr3
  have htot : ⟪beamOperator ℓ₀ ℓ hℓ₀ hℓ z, (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ =
      (⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl (domainV2 z).val,
          hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega) (domainV4 z)⟫_ℂ -
        ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega) (domainV4 z),
          hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl (domainV2 z).val⟫_ℂ) +
      (⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (domainW2 z).val,
          hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 z)⟫_ℂ -
        ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 z),
          hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (domainW2 z).val⟫_ℂ) -
      ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) (domainW2 z).val,
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) (domainW2 z).val⟫_ℂ := by
    rw [inner_beamState, beamOperator_v, beamOperator_vVel, beamOperator_w, beamOperator_wVel,
      H2Left.inner_def, H2Right.inner_def, ← domainV4_spec z, ← domainW4_spec z,
      ← domainV2_spec z, ← domainW2_spec z, hkIterDerivL_hkLowerOrderLeL,
      hkIterDerivL_hkLowerOrderLeL, ← hkIterDerivL_zero (intervalOpens 0 ℓ₀) 2 (by omega),
      ← hkIterDerivL_zero (intervalOpens ℓ₀ ℓ) 2 (by omega), inner_neg_left, inner_add_left,
      inner_neg_left, hibp_v, hibp_w]
    dsimp only [Nat.reduceAdd] at hibp_W; rw [hibp_W, htr0, htr1, domain_trans_d2 z, htr3, star_sub]
    ring
  have hskew : ∀ {Ω : Opens ℝ} (a b : Lp ℂ 2 ((volume : Measure ℝ).restrict Ω)),
      (⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ).re = 0 := fun a b ↦ by
    rw [← inner_conj_symm b a, Complex.sub_re, Complex.conj_re, sub_self]
  rw [htot, Complex.sub_re, Complex.add_re, hskew, hskew, add_zero, zero_sub]
  exact congrArg Neg.neg (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem re_inner_beamOperator_self_nonpos {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}
    (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    (⟪beamOperator ℓ₀ ℓ hℓ₀ hℓ z, (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_beamOperator_self]; exact neg_nonpos.mpr (sq_nonneg _)

/-! ### 3. Interface Matrix, Explicit Compact Inverse, and Bijectivity -/

/-- The `4 × 4` interface transmission matrix `𝐌` when inverting `𝒜`. -/
def beamInterfaceMatrix (ℓ₀ ℓ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (ℓ₀ : ℂ) ^ 3 | 0, 1 => (ℓ₀ : ℂ) ^ 2
    | 0, 2 => -((ℓ₀ : ℂ) - ℓ) ^ 3 | 0, 3 => -((ℓ₀ : ℂ) - ℓ) ^ 2
    | 1, 0 => 3 * (ℓ₀ : ℂ) ^ 2 | 1, 1 => 2 * (ℓ₀ : ℂ)
    | 1, 2 => -3 * ((ℓ₀ : ℂ) - ℓ) ^ 2 | 1, 3 => -2 * ((ℓ₀ : ℂ) - ℓ)
    | 2, 0 => 6 * (ℓ₀ : ℂ) | 2, 1 => 2 | 2, 2 => -6 * ((ℓ₀ : ℂ) - ℓ) | 2, 3 => -2
    | 3, 0 => 6 | 3, 1 => 0 | 3, 2 => -6 | 3, 3 => 0

/-- Exact determinant formula `det 𝐌 = 12 ℓ⁴`. -/
theorem det_beamInterfaceMatrix (ℓ₀ ℓ : ℝ) :
    Matrix.det (beamInterfaceMatrix ℓ₀ ℓ) = 12 * (ℓ : ℂ) ^ 4 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply]; norm_num [Fin.succAbove, Fin.lt_def, beamInterfaceMatrix]; ring

theorem isUnit_det_beamInterfaceMatrix {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    IsUnit (Matrix.det (beamInterfaceMatrix ℓ₀ ℓ)) := by
  rw [det_beamInterfaceMatrix]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num)
    (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hℓ₀.trans hℓ).ne')))

section InverseConstruction

private def shiftedPolyFun (c : ℝ) (n : ℕ) (x : ℝ) : ℂ := ((x : ℂ) - (c : ℂ)) ^ n
private lemma contDiff_shiftedPolyFun (c : ℝ) (n : ℕ) : ContDiff ℝ 4 (shiftedPolyFun c n) :=
  (Complex.ofRealCLM.contDiff.sub contDiff_const).pow n
private lemma deriv_const_mul_shiftedPolyFun_succ (a : ℂ) (c : ℝ) (n : ℕ) :
    deriv (fun x ↦ a * shiftedPolyFun c (n + 1) x) =
      fun x ↦ (a * (n + 1 : ℂ)) * shiftedPolyFun c n x := by
  ext x; have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (c : ℂ)) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (c : ℂ)
  exact (((h1.pow (n + 1)).const_mul a).congr_deriv (by simp [shiftedPolyFun]; ring)).deriv
private lemma deriv_const_mul_shiftedPolyFun_zero (a : ℂ) (c : ℝ) :
    deriv (fun x : ℝ ↦ a * shiftedPolyFun c 0 x) = 0 := by ext x; simp [shiftedPolyFun]
private def shiftedPolyHk {a b : ℝ} (hab : a < b) (c : ℝ) (n : ℕ) :
    HkOpen1D (intervalOpens a b) 4 :=
  hkOfContDiff hab 4 (fun x ↦ (1 : ℂ) * shiftedPolyFun c n x)
    (contDiff_const.mul (contDiff_shiftedPolyFun c n))

private lemma eval_shiftedCubic {a b : ℝ} (hab : a < b) (c : ℝ) (x : Set.Icc a b) :
    hkIterEvalL hab (by omega : 0 < 4) x (shiftedPolyHk hab c 3) = ((x.1 : ℂ) - c) ^ 3 ∧
    hkIterEvalL hab (by omega : 1 < 4) x (shiftedPolyHk hab c 3) = 3 * ((x.1 : ℂ) - c) ^ 2 ∧
    hkIterEvalL hab (by omega : 2 < 4) x (shiftedPolyHk hab c 3) = 6 * ((x.1 : ℂ) - c) ∧
    hkIterEvalL hab (by omega : 3 < 4) x (shiftedPolyHk hab c 3) = 6 :=
  ⟨by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero, shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ]; simp only [shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ]; simp only [shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ]; simp only [shiftedPolyFun]; ring⟩

private lemma eval_shiftedQuad {a b : ℝ} (hab : a < b) (c : ℝ) (x : Set.Icc a b) :
    hkIterEvalL hab (by omega : 0 < 4) x (shiftedPolyHk hab c 2) = ((x.1 : ℂ) - c) ^ 2 ∧
    hkIterEvalL hab (by omega : 1 < 4) x (shiftedPolyHk hab c 2) = 2 * ((x.1 : ℂ) - c) ∧
    hkIterEvalL hab (by omega : 2 < 4) x (shiftedPolyHk hab c 2) = 2 ∧
    hkIterEvalL hab (by omega : 3 < 4) x (shiftedPolyHk hab c 2) = 0 :=
  ⟨by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero, shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ]; simp only [shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ]; simp only [shiftedPolyFun]; ring,
   by simp only [shiftedPolyHk, hkIterEvalL_hkOfContDiff, iteratedDeriv_succ, iteratedDeriv_zero,
        deriv_const_mul_shiftedPolyFun_succ, deriv_const_mul_shiftedPolyFun_zero, Pi.zero_apply]⟩

private lemma d4_shiftedCubic {a b : ℝ} (hab : a < b) (c : ℝ) :
    hkIterDerivL (intervalOpens a b) 4 4 le_rfl (shiftedPolyHk hab c 3) = 0 := by
  dsimp only [shiftedPolyHk]; rw [Lp.ext_iff]
  filter_upwards [hkIterDerivL_hkOfContDiff_ae hab (j := 4) le_rfl _
      (contDiff_const.mul (contDiff_shiftedPolyFun c 3)), Lp.coeFn_zero ℂ 2 _] with t ht h0
  rw [ht, h0, Pi.zero_apply]; simp only [iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_const_mul_shiftedPolyFun_succ, deriv_const_mul_shiftedPolyFun_zero, Pi.zero_apply]

private lemma d4_shiftedQuad {a b : ℝ} (hab : a < b) (c : ℝ) :
    hkIterDerivL (intervalOpens a b) 4 4 le_rfl (shiftedPolyHk hab c 2) = 0 := by
  dsimp only [shiftedPolyHk]; rw [Lp.ext_iff]
  filter_upwards [hkIterDerivL_hkOfContDiff_ae hab (j := 4) le_rfl _
      (contDiff_const.mul (contDiff_shiftedPolyFun c 2)), Lp.coeFn_zero ℂ 2 _] with t ht h0
  rw [ht, h0, Pi.zero_apply]; simp only [iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_const_mul_shiftedPolyFun_succ, deriv_const_mul_shiftedPolyFun_zero, Pi.zero_apply,
    deriv_zero]

private def leftAntideriv4L {a b : ℝ} (hab : a < b) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b)) →L[ℂ]
      HkOpen1D (intervalOpens a b) 4 :=
  (leftAntiderivHkL hab 3).comp <| (leftAntiderivHkL hab 2).comp <|
    (leftAntiderivHkL hab 1).comp <| (leftAntiderivHkL hab 0).comp
      (hkZeroEquivLp (intervalOpens a b)).symm.toLinearIsometry.toContinuousLinearMap

private lemma d4_leftAntideriv4L {a b : ℝ} (hab : a < b)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    hkIterDerivL (intervalOpens a b) 4 4 le_rfl (leftAntideriv4L hab g) = g := by
  dsimp only [leftAntideriv4L, ContinuousLinearMap.comp_apply]
  rw [hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_succ_apply,
    hkDerivL_leftAntiderivHkL, hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL,
    hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_zero]
  exact hkValueL_zero_symm_hkZeroEquivLp _ g

private lemma clamped_leftAntideriv4L {a b : ℝ} (hab : a < b)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    hkIterEvalL hab (by omega : 0 < 4) (leftEndpt hab) (leftAntideriv4L hab g) = 0 ∧
    hkIterEvalL hab (by omega : 1 < 4) (leftEndpt hab) (leftAntideriv4L hab g) = 0 :=
  ⟨hkIterEvalL_zero_leftAntiderivHkL_left hab 3 _, by
    dsimp only [leftAntideriv4L, ContinuousLinearMap.comp_apply]
    rw [hkIterEvalL_succ_apply, hkDerivL_leftAntiderivHkL]
    exact hkIterEvalL_zero_leftAntiderivHkL_left hab 2 _⟩

private def rightAntideriv4L {a b : ℝ} (hab : a < b) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b)) →L[ℂ]
      HkOpen1D (intervalOpens a b) 4 :=
  (rightAntiderivHkL hab 3).comp <| (rightAntiderivHkL hab 2).comp <|
    (rightAntiderivHkL hab 1).comp <| (rightAntiderivHkL hab 0).comp
      (hkZeroEquivLp (intervalOpens a b)).symm.toLinearIsometry.toContinuousLinearMap

private lemma d4_rightAntideriv4L {a b : ℝ} (hab : a < b)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    hkIterDerivL (intervalOpens a b) 4 4 le_rfl (rightAntideriv4L hab g) = g := by
  dsimp only [rightAntideriv4L, ContinuousLinearMap.comp_apply]
  rw [hkIterDerivL_succ_apply, hkDerivL_rightAntiderivHkL, hkIterDerivL_succ_apply,
    hkDerivL_rightAntiderivHkL, hkIterDerivL_succ_apply, hkDerivL_rightAntiderivHkL,
    hkIterDerivL_succ_apply, hkDerivL_rightAntiderivHkL, hkIterDerivL_zero]
  exact hkValueL_zero_symm_hkZeroEquivLp _ g

private lemma clamped_rightAntideriv4L {a b : ℝ} (hab : a < b)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    hkIterEvalL hab (by omega : 0 < 4) (rightEndpt hab) (rightAntideriv4L hab g) = 0 ∧
    hkIterEvalL hab (by omega : 1 < 4) (rightEndpt hab) (rightAntideriv4L hab g) = 0 :=
  ⟨hkIterEvalL_zero_rightAntiderivHkL_right hab 3 _, by
    dsimp only [rightAntideriv4L, ContinuousLinearMap.comp_apply]
    rw [hkIterEvalL_succ_apply, hkDerivL_rightAntiderivHkL]
    exact hkIterEvalL_zero_rightAntiderivHkL_right hab 2 _⟩

private def invPL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] HkOpen1D (intervalOpens 0 ℓ₀) 4 :=
  -(leftAntideriv4L hℓ₀).comp (beamStateVVelL hℓ₀ hℓ)
private def invQL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] HkOpen1D (intervalOpens ℓ₀ ℓ) 4 :=
  (rightAntideriv4L hℓ).comp ((h2RightD2L hℓ).comp (beamStateWL hℓ₀ hℓ) - beamStateWVelL hℓ₀ hℓ)

private def invRhsVecL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Fin 4 → BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] ℂ
  | 0 => (hkIterEvalL hℓ (by omega : 0 < 4) (leftEndpt hℓ)).comp (invQL ℓ₀ ℓ hℓ₀ hℓ) -
      (hkIterEvalL hℓ₀ (by omega : 0 < 4) (rightEndpt hℓ₀)).comp (invPL ℓ₀ ℓ hℓ₀ hℓ)
  | 1 => (hkIterEvalL hℓ (by omega : 1 < 4) (leftEndpt hℓ)).comp (invQL ℓ₀ ℓ hℓ₀ hℓ) -
      (hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀)).comp (invPL ℓ₀ ℓ hℓ₀ hℓ)
  | 2 => (hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ)).comp (invQL ℓ₀ ℓ hℓ₀ hℓ) -
      (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀)).comp (invPL ℓ₀ ℓ hℓ₀ hℓ)
  | 3 => (hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ)).comp (invQL ℓ₀ ℓ hℓ₀ hℓ) -
      (hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀)).comp (invPL ℓ₀ ℓ hℓ₀ hℓ) -
      (h2RightDerivEvalLeftL hℓ).comp (beamStateWL hℓ₀ hℓ)

private def invCoeffL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (k : Fin 4) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] ℂ :=
  ∑ j : Fin 4, (beamInterfaceMatrix ℓ₀ ℓ)⁻¹ k j • invRhsVecL ℓ₀ ℓ hℓ₀ hℓ j

private lemma mulVec_invCoeffL {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    beamInterfaceMatrix ℓ₀ ℓ *ᵥ (fun k ↦ invCoeffL ℓ₀ ℓ hℓ₀ hℓ k z) =
      fun j ↦ invRhsVecL ℓ₀ ℓ hℓ₀ hℓ j z := by
  have ha : (fun k ↦ invCoeffL ℓ₀ ℓ hℓ₀ hℓ k z) =
      (beamInterfaceMatrix ℓ₀ ℓ)⁻¹ *ᵥ (fun j ↦ invRhsVecL ℓ₀ ℓ hℓ₀ hℓ j z) := by
    ext k; simp [invCoeffL, Matrix.mulVec, dotProduct]
  rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_beamInterfaceMatrix hℓ₀ hℓ),
    Matrix.one_mulVec]

private def invV4L (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] HkOpen1D (intervalOpens 0 ℓ₀) 4 :=
  (invCoeffL ℓ₀ ℓ hℓ₀ hℓ 0).smulRight (shiftedPolyHk hℓ₀ 0 3) +
    (invCoeffL ℓ₀ ℓ hℓ₀ hℓ 1).smulRight (shiftedPolyHk hℓ₀ 0 2) + invPL ℓ₀ ℓ hℓ₀ hℓ
private def invW4L (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] HkOpen1D (intervalOpens ℓ₀ ℓ) 4 :=
  (invCoeffL ℓ₀ ℓ hℓ₀ hℓ 2).smulRight (shiftedPolyHk hℓ ℓ 3) +
    (invCoeffL ℓ₀ ℓ hℓ₀ hℓ 3).smulRight (shiftedPolyHk hℓ ℓ 2) + invQL ℓ₀ ℓ hℓ₀ hℓ

private lemma invV4L_apply {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    invV4L ℓ₀ ℓ hℓ₀ hℓ z = invCoeffL ℓ₀ ℓ hℓ₀ hℓ 0 z • shiftedPolyHk hℓ₀ 0 3 +
      invCoeffL ℓ₀ ℓ hℓ₀ hℓ 1 z • shiftedPolyHk hℓ₀ 0 2 - leftAntideriv4L hℓ₀ z.vVel := by
  simp only [invV4L, invPL, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, beamStateVVelL_apply, sub_eq_add_neg]

private lemma invW4L_apply {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    invW4L ℓ₀ ℓ hℓ₀ hℓ z = invCoeffL ℓ₀ ℓ hℓ₀ hℓ 2 z • shiftedPolyHk hℓ ℓ 3 +
      invCoeffL ℓ₀ ℓ hℓ₀ hℓ 3 z • shiftedPolyHk hℓ ℓ 2 +
      rightAntideriv4L hℓ (h2RightD2L hℓ z.w - z.wVel) := by
  simp only [invW4L, invQL, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, beamStateWL_apply, beamStateWVelL_apply]

private lemma invV4L_clamped_zero {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ₀ (by omega : 0 < 2) (leftEndpt hℓ₀)
        (hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) (invV4L ℓ₀ ℓ hℓ₀ hℓ z)) = 0 ∧
      hkIterEvalL hℓ₀ (by omega : 1 < 2) (leftEndpt hℓ₀)
        (hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) (invV4L ℓ₀ ℓ hℓ₀ hℓ z)) = 0 := by
  have hc := eval_shiftedCubic hℓ₀ 0 (leftEndpt hℓ₀)
  have hq := eval_shiftedQuad hℓ₀ 0 (leftEndpt hℓ₀)
  have hp := clamped_leftAntideriv4L hℓ₀ z.vVel
  rw [hkIterEvalL_hkLowerOrderLeL, hkIterEvalL_hkLowerOrderLeL, invV4L_apply]
  exact ⟨by rw [map_sub, map_add, map_smul, map_smul, hc.1, hq.1, hp.1]; simp,
    by rw [map_sub, map_add, map_smul, map_smul, hc.2.1, hq.2.1, hp.2]; simp⟩

private lemma invW4L_clamped_right {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ (by omega : 0 < 2) (rightEndpt hℓ)
        (hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (invW4L ℓ₀ ℓ hℓ₀ hℓ z)) = 0 ∧
      hkIterEvalL hℓ (by omega : 1 < 2) (rightEndpt hℓ)
        (hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (invW4L ℓ₀ ℓ hℓ₀ hℓ z)) = 0 := by
  have hc := eval_shiftedCubic hℓ ℓ (rightEndpt hℓ)
  have hq := eval_shiftedQuad hℓ ℓ (rightEndpt hℓ)
  have hp := clamped_rightAntideriv4L hℓ (h2RightD2L hℓ z.w - z.wVel)
  rw [hkIterEvalL_hkLowerOrderLeL, hkIterEvalL_hkLowerOrderLeL, invW4L_apply]
  exact ⟨by rw [map_add, map_add, map_smul, map_smul, hc.1, hq.1, hp.1]; simp,
    by rw [map_add, map_add, map_smul, map_smul, hc.2.1, hq.2.1, hp.2]; simp⟩

private lemma inv_interface_eq {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ₀ (by omega : 0 < 4) (rightEndpt hℓ₀) (invV4L ℓ₀ ℓ hℓ₀ hℓ z) =
      hkIterEvalL hℓ (by omega : 0 < 4) (leftEndpt hℓ) (invW4L ℓ₀ ℓ hℓ₀ hℓ z) ∧
    hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (invV4L ℓ₀ ℓ hℓ₀ hℓ z) =
      hkIterEvalL hℓ (by omega : 1 < 4) (leftEndpt hℓ) (invW4L ℓ₀ ℓ hℓ₀ hℓ z) ∧
    hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (invV4L ℓ₀ ℓ hℓ₀ hℓ z) =
      hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) (invW4L ℓ₀ ℓ hℓ₀ hℓ z) ∧
    hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) (invV4L ℓ₀ ℓ hℓ₀ hℓ z) =
      hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) (invW4L ℓ₀ ℓ hℓ₀ hℓ z) -
        h2RightDerivEvalLeftL hℓ z.w := by
  have hM := mulVec_invCoeffL hℓ₀ hℓ z
  have h0 := congrFun hM 0; have h1 := congrFun hM 1
  have h2 := congrFun hM 2; have h3 := congrFun hM 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, beamInterfaceMatrix, Matrix.of_apply,
    invRhsVecL, sub_apply, ContinuousLinearMap.comp_apply, beamStateWL_apply] at h0 h1 h2 h3
  have hcv := eval_shiftedCubic hℓ₀ 0 (rightEndpt hℓ₀)
  have hqv := eval_shiftedQuad hℓ₀ 0 (rightEndpt hℓ₀)
  have hcw := eval_shiftedCubic hℓ ℓ (leftEndpt hℓ)
  have hqw := eval_shiftedQuad hℓ ℓ (leftEndpt hℓ)
  have hv_eq : invV4L ℓ₀ ℓ hℓ₀ hℓ z = invCoeffL ℓ₀ ℓ hℓ₀ hℓ 0 z • shiftedPolyHk hℓ₀ 0 3 +
      invCoeffL ℓ₀ ℓ hℓ₀ hℓ 1 z • shiftedPolyHk hℓ₀ 0 2 + invPL ℓ₀ ℓ hℓ₀ hℓ z := rfl
  have hw_eq : invW4L ℓ₀ ℓ hℓ₀ hℓ z = invCoeffL ℓ₀ ℓ hℓ₀ hℓ 2 z • shiftedPolyHk hℓ ℓ 3 +
      invCoeffL ℓ₀ ℓ hℓ₀ hℓ 3 z • shiftedPolyHk hℓ ℓ 2 + invQL ℓ₀ ℓ hℓ₀ hℓ z := rfl
  rw [hv_eq, hw_eq]
  exact ⟨by rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, hcv.1,
              hqv.1, hcw.1, hqw.1]; simp only [coe_rightEndpt, coe_leftEndpt, Complex.ofReal_zero,
              sub_zero, smul_eq_mul]; linear_combination h0,
         by rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, hcv.2.1,
              hqv.2.1, hcw.2.1, hqw.2.1]; simp only [coe_rightEndpt, coe_leftEndpt,
              Complex.ofReal_zero, sub_zero, smul_eq_mul]; linear_combination h1,
         by rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
              hcv.2.2.1, hqv.2.2.1, hcw.2.2.1, hqw.2.2.1]; simp only [coe_rightEndpt, coe_leftEndpt,
              Complex.ofReal_zero, sub_zero, smul_eq_mul]; linear_combination h2,
         by rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
              hcv.2.2.2, hqv.2.2.2, hcw.2.2.2, hqw.2.2.2]; simp only [smul_eq_mul]
            linear_combination h3⟩

private def invVH2L (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] H2Left ℓ₀ hℓ₀ :=
  (h2LeftD2Equiv hℓ₀).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega)).comp (invV4L ℓ₀ ℓ hℓ₀ hℓ))

private lemma invVH2L_val {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (invVH2L ℓ₀ ℓ hℓ₀ hℓ z).val =
      hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) (invV4L ℓ₀ ℓ hℓ₀ hℓ z) := by
  have hcl := invV4L_clamped_zero hℓ₀ hℓ z
  refine congrArg H2Left.val
    (a₂ := ⟨hkLowerOrderLeL _ 2 4 (by omega) (invV4L ℓ₀ ℓ hℓ₀ hℓ z), hcl.1, hcl.2⟩)
    ((h2LeftD2Equiv hℓ₀).injective ?_)
  dsimp only [invVH2L, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometryEquiv.apply_symm_apply, h2LeftD2Equiv_apply]
  exact (hkIterDerivL_hkLowerOrderLeL _ le_rfl (by omega) _).symm

private def invWH2L (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] H2Right ℓ₀ ℓ hℓ :=
  (h2RightD2Equiv hℓ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega)).comp (invW4L ℓ₀ ℓ hℓ₀ hℓ))

private lemma invWH2L_val {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (invWH2L ℓ₀ ℓ hℓ₀ hℓ z).val =
      hkLowerOrderLeL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (invW4L ℓ₀ ℓ hℓ₀ hℓ z) := by
  have hcl := invW4L_clamped_right hℓ₀ hℓ z
  refine congrArg H2Right.val
    (a₂ := ⟨hkLowerOrderLeL _ 2 4 (by omega) (invW4L ℓ₀ ℓ hℓ₀ hℓ z), hcl.1, hcl.2⟩)
    ((h2RightD2Equiv hℓ).injective ?_)
  dsimp only [invWH2L, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometryEquiv.apply_symm_apply, h2RightD2Equiv_apply]
  exact (hkIterDerivL_hkLowerOrderLeL _ le_rfl (by omega) _).symm

private def invVVelL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  (h2LeftLpL hℓ₀).comp (beamStateVL hℓ₀ hℓ)
private def invWVelL (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) :=
  (h2RightLpL hℓ).comp (beamStateWL hℓ₀ hℓ)

/-- Explicit bounded inverse `𝒜⁻¹ : ℋ →L[ℂ] ℋ` of the beam generator. -/
def beamOperatorInv (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] BeamState ℓ₀ ℓ hℓ₀ hℓ :=
  LinearMap.mkContinuous
    { toFun z :=
        ⟨invVH2L ℓ₀ ℓ hℓ₀ hℓ z, invVVelL ℓ₀ ℓ hℓ₀ hℓ z,
          invWH2L ℓ₀ ℓ hℓ₀ hℓ z, invWVelL ℓ₀ ℓ hℓ₀ hℓ z,
          by rw [h2LeftEvalRightL_apply, invVH2L_val, hkIterEvalL_hkLowerOrderLeL,
               h2RightEvalLeftL_apply, invWH2L_val, hkIterEvalL_hkLowerOrderLeL]
             exact (inv_interface_eq hℓ₀ hℓ z).1,
          by rw [h2LeftDerivEvalRightL_apply, invVH2L_val, hkIterEvalL_hkLowerOrderLeL,
               h2RightDerivEvalLeftL_apply, invWH2L_val, hkIterEvalL_hkLowerOrderLeL]
             exact (inv_interface_eq hℓ₀ hℓ z).2.1⟩
      map_add' _ _ := BeamState.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
      map_smul' _ _ :=
        BeamState.ext (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _) }
    (‖invVH2L ℓ₀ ℓ hℓ₀ hℓ‖ + ‖invVVelL ℓ₀ ℓ hℓ₀ hℓ‖ +
      ‖invWH2L ℓ₀ ℓ hℓ₀ hℓ‖ + ‖invWVelL ℓ₀ ℓ hℓ₀ hℓ‖)
    (fun z ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_sq_beamState]; dsimp only
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) ((invVH2L ℓ₀ ℓ hℓ₀ hℓ).le_opNorm z) 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) ((invVVelL ℓ₀ ℓ hℓ₀ hℓ).le_opNorm z) 2
      have hs3 := pow_le_pow_left₀ (norm_nonneg _) ((invWH2L ℓ₀ ℓ hℓ₀ hℓ).le_opNorm z) 2
      have hs4 := pow_le_pow_left₀ (norm_nonneg _) ((invWVelL ℓ₀ ℓ hℓ₀ hℓ).le_opNorm z) 2
      nlinarith [mul_nonneg (norm_nonneg (invVH2L ℓ₀ ℓ hℓ₀ hℓ)) (norm_nonneg z),
        mul_nonneg (norm_nonneg (invVVelL ℓ₀ ℓ hℓ₀ hℓ)) (norm_nonneg z),
        mul_nonneg (norm_nonneg (invWH2L ℓ₀ ℓ hℓ₀ hℓ)) (norm_nonneg z),
        mul_nonneg (norm_nonneg (invWVelL ℓ₀ ℓ hℓ₀ hℓ)) (norm_nonneg z)])

private lemma beamOperatorInv_vVel {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z).vVel = hkValueL (intervalOpens 0 ℓ₀) 2 z.v.val := by
  change invVVelL ℓ₀ ℓ hℓ₀ hℓ z = _
  dsimp only [invVVelL, ContinuousLinearMap.comp_apply]; rw [beamStateVL_apply, h2LeftLpL_apply]
private lemma beamOperatorInv_wVel {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z).wVel = hkValueL (intervalOpens ℓ₀ ℓ) 2 z.w.val := by
  change invWVelL ℓ₀ ℓ hℓ₀ hℓ z = _
  dsimp only [invWVelL, ContinuousLinearMap.comp_apply]; rw [beamStateWL_apply, h2RightLpL_apply]

theorem beamOperatorInv_mem_domain {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain := by
  have hint := inv_interface_eq hℓ₀ hℓ z
  exact ⟨invV4L ℓ₀ ℓ hℓ₀ hℓ z, z.v, invW4L ℓ₀ ℓ hℓ₀ hℓ z, z.w,
    (invVH2L_val hℓ₀ hℓ z).symm, (beamOperatorInv_vVel hℓ₀ hℓ z).symm,
    (invWH2L_val hℓ₀ hℓ z).symm, (beamOperatorInv_wVel hℓ₀ hℓ z).symm,
    z.trans_val, z.trans_deriv, hint.2.2.1, hint.2.2.2⟩

@[simp, grind =] theorem beamOperator_beamOperatorInv {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    beamOperator ℓ₀ ℓ hℓ₀ hℓ
      ⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z, beamOperatorInv_mem_domain hℓ₀ hℓ z⟩ = z := by
  set u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain :=
    ⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z, beamOperatorInv_mem_domain hℓ₀ hℓ z⟩
  have hv4 : domainV4 u = invV4L ℓ₀ ℓ hℓ₀ hℓ z := domainV4_eq_of u (invVH2L_val hℓ₀ hℓ z).symm
  have hV2 : domainV2 u = z.v := domainV2_eq_of u (beamOperatorInv_vVel hℓ₀ hℓ z).symm
  have hw4 : domainW4 u = invW4L ℓ₀ ℓ hℓ₀ hℓ z := domainW4_eq_of u (invWH2L_val hℓ₀ hℓ z).symm
  have hW2 : domainW2 u = z.w := domainW2_eq_of u (beamOperatorInv_wVel hℓ₀ hℓ z).symm
  refine BeamState.ext (by rw [beamOperator_v, hV2]) ?_ (by rw [beamOperator_w, hW2]) ?_
  · rw [beamOperator_vVel, hv4, invV4L_apply, map_sub, map_add, map_smul, map_smul,
      d4_shiftedCubic, d4_shiftedQuad, d4_leftAntideriv4L, smul_zero, smul_zero,
      add_zero, zero_sub, neg_neg]
  · rw [beamOperator_wVel, hw4, hW2, invW4L_apply, map_add, map_add, map_smul, map_smul,
      d4_shiftedCubic, d4_shiftedQuad, d4_rightAntideriv4L, smul_zero, smul_zero,
      add_zero, zero_add, h2RightD2L_apply]; abel

private lemma beamOperator_eq_zero_of_map_eq_zero {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) (hu : beamOperator ℓ₀ ℓ hℓ₀ hℓ u = 0) : u = 0 := by
  have hV2 : domainV2 u = 0 := by rw [← beamOperator_v, hu, BeamState.zero_v]
  have hW2 : domainW2 u = 0 := by rw [← beamOperator_w, hu, BeamState.zero_w]
  have hvVel : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel = 0 := by
    rw [← domainV2_spec u, hV2, H2Left.zero_val, map_zero]
  have hwVel : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel = 0 := by
    rw [← domainW2_spec u, hW2, H2Right.zero_val, map_zero]
  have hv4_d4 : hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl (domainV4 u) = 0 := by
    have h4 := congrArg BeamState.vVel hu
    rw [beamOperator_vVel, BeamState.zero_vVel, neg_eq_zero] at h4; exact h4
  have hw4_d4 : hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl (domainW4 u) = 0 := by
    have h4 := congrArg BeamState.wVel hu
    rw [beamOperator_wVel, hW2, H2Right.zero_val, map_zero, add_zero,
      BeamState.zero_wVel, neg_eq_zero] at h4; exact h4
  have hibp_v := ibp_left_clamped hℓ₀ (domainV4 u) (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val
    (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.eval_zero (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.deriv_eval_zero
  have hibp_w := ibp_right_clamped hℓ (domainW4 u) (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val
    (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.eval_right (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.deriv_eval_right
  have ht0 := (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).trans_val
  rw [h2LeftEvalRightL_apply, h2RightEvalLeftL_apply] at ht0
  have ht1 := (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).trans_deriv
  rw [h2LeftDerivEvalRightL_apply, h2RightDerivEvalLeftL_apply] at ht1
  have ht3 := domain_trans_d3 u; rw [hW2, map_zero, sub_zero] at ht3
  have hd2v : hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val =
      hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega) (domainV4 u) := by
    rw [← domainV4_spec u, hkIterDerivL_hkLowerOrderLeL]
  have hd2w : hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val =
      hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 u) := by
    rw [← domainW4_spec u, hkIterDerivL_hkLowerOrderLeL]
  rw [hv4_d4, inner_zero_left, ht0, ht1, domain_trans_d2 u, ht3, hd2v] at hibp_v
  rw [hw4_d4, inner_zero_left, hd2w] at hibp_w
  have hre := congrArg Complex.re (show ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega)
        (domainV4 u), hkIterDerivL (intervalOpens 0 ℓ₀) 2 4 (by omega) (domainV4 u)⟫_ℂ +
      ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 u),
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 4 (by omega) (domainW4 u)⟫_ℂ = 0 by
    linear_combination -hibp_v - hibp_w)
  rw [Complex.add_re, Complex.zero_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  obtain ⟨ha2, hb2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hre
  have hv_norm : ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ).v‖ = 0 := by
    rw [H2Left.norm_def, ← domainV4_spec u, hkIterDerivL_hkLowerOrderLeL]
    exact eq_zero_of_pow_eq_zero ha2
  have hw_norm : ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ).w‖ = 0 := by
    rw [H2Right.norm_def, ← domainW4_spec u, hkIterDerivL_hkLowerOrderLeL]
    exact eq_zero_of_pow_eq_zero hb2
  exact Subtype.ext (BeamState.ext (norm_eq_zero.mp hv_norm) hvVel (norm_eq_zero.mp hw_norm) hwVel)

private lemma beamOperator_injective {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Function.Injective (beamOperator ℓ₀ ℓ hℓ₀ hℓ) := fun u₁ u₂ h ↦
  sub_eq_zero.mp (beamOperator_eq_zero_of_map_eq_zero hℓ₀ hℓ (u₁ - u₂)
    (by rw [LinearPMap.map_sub, h, sub_self]))

@[simp, grind =] theorem beamOperatorInv_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain) :
    beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ (beamOperator ℓ₀ ℓ hℓ₀ hℓ u) = (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  congrArg Subtype.val (beamOperator_injective hℓ₀ hℓ
    (a₁ := ⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ (beamOperator ℓ₀ ℓ hℓ₀ hℓ u),
      beamOperatorInv_mem_domain hℓ₀ hℓ _⟩)
    (a₂ := u) (beamOperator_beamOperatorInv hℓ₀ hℓ (beamOperator ℓ₀ ℓ hℓ₀ hℓ u)))

private lemma isCompactOperator_prod_clm {E F G : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E →L[ℂ] F} {g : E →L[ℂ] G} (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (f.prod g) := by
  have heq : (f.prod g : E → F × G) =
      ((ContinuousLinearMap.inl ℂ F G).comp f + (ContinuousLinearMap.inr ℂ F G).comp g :
        E →L[ℂ] F × G) := by ext x <;> simp
  rw [heq]; exact ((hf.clm_comp (ContinuousLinearMap.inl ℂ F G)).add
    (hg.clm_comp (ContinuousLinearMap.inr ℂ F G)))

theorem isCompactOperator_beamOperatorInv {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    IsCompactOperator (beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ) := by
  have hc1 : IsCompactOperator (invVH2L ℓ₀ ℓ hℓ₀ hℓ) := by
    let S₁ := (hkDerivL (intervalOpens 0 ℓ₀) 2).comp
      ((hkDerivL (intervalOpens 0 ℓ₀) 3).comp (invV4L ℓ₀ ℓ hℓ₀ hℓ))
    let L₁ := (h2LeftD2Equiv hℓ₀).symm.toLinearIsometry.toContinuousLinearMap
    have heq : (invVH2L ℓ₀ ℓ hℓ₀ hℓ : BeamState ℓ₀ ℓ hℓ₀ hℓ → H2Left ℓ₀ hℓ₀) =
        L₁ ∘ hkValueL (intervalOpens 0 ℓ₀) 2 ∘ S₁ := by
      ext1 z; dsimp only [invVH2L, L₁, S₁, Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [hkIterDerivL_succ_apply, hkIterDerivL_succ_apply, hkIterDerivL_zero]
    rw [heq]; exact ((isCompactOperator_hkValueL hℓ₀ (by omega : 1 ≤ 2)).comp_clm S₁).clm_comp L₁
  have hc2 : IsCompactOperator (invVVelL ℓ₀ ℓ hℓ₀ hℓ) := by
    let S₂ := (h2LeftValL hℓ₀).comp (beamStateVL hℓ₀ hℓ)
    have heq : (invVVelL ℓ₀ ℓ hℓ₀ hℓ : BeamState ℓ₀ ℓ hℓ₀ hℓ → _) =
        hkValueL (intervalOpens 0 ℓ₀) 2 ∘ S₂ := by
      ext1 z; dsimp only [invVVelL, S₂, Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [h2LeftLpL_apply, h2LeftValL_apply]
    rw [heq]; exact (isCompactOperator_hkValueL hℓ₀ (by omega : 1 ≤ 2)).comp_clm S₂
  have hc3 : IsCompactOperator (invWH2L ℓ₀ ℓ hℓ₀ hℓ) := by
    let S₃ := (hkDerivL (intervalOpens ℓ₀ ℓ) 2).comp
      ((hkDerivL (intervalOpens ℓ₀ ℓ) 3).comp (invW4L ℓ₀ ℓ hℓ₀ hℓ))
    let L₃ := (h2RightD2Equiv hℓ).symm.toLinearIsometry.toContinuousLinearMap
    have heq : (invWH2L ℓ₀ ℓ hℓ₀ hℓ : BeamState ℓ₀ ℓ hℓ₀ hℓ → H2Right ℓ₀ ℓ hℓ) =
        L₃ ∘ hkValueL (intervalOpens ℓ₀ ℓ) 2 ∘ S₃ := by
      ext1 z; dsimp only [invWH2L, L₃, S₃, Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [hkIterDerivL_succ_apply, hkIterDerivL_succ_apply, hkIterDerivL_zero]
    rw [heq]; exact ((isCompactOperator_hkValueL hℓ (by omega : 1 ≤ 2)).comp_clm S₃).clm_comp L₃
  have hc4 : IsCompactOperator (invWVelL ℓ₀ ℓ hℓ₀ hℓ) := by
    let S₄ := (h2RightValL hℓ).comp (beamStateWL hℓ₀ hℓ)
    have heq : (invWVelL ℓ₀ ℓ hℓ₀ hℓ : BeamState ℓ₀ ℓ hℓ₀ hℓ → _) =
        hkValueL (intervalOpens ℓ₀ ℓ) 2 ∘ S₄ := by
      ext1 z; dsimp only [invWVelL, S₄, Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [h2RightLpL_apply, h2RightValL_apply]
    rw [heq]; exact (isCompactOperator_hkValueL hℓ (by omega : 1 ≤ 2)).comp_clm S₄
  let T := ((invVH2L ℓ₀ ℓ hℓ₀ hℓ).prod (invVVelL ℓ₀ ℓ hℓ₀ hℓ)).prod
    ((invWH2L ℓ₀ ℓ hℓ₀ hℓ).prod (invWVelL ℓ₀ ℓ hℓ₀ hℓ))
  obtain ⟨K, hK, hTK⟩ : IsCompactOperator T :=
    isCompactOperator_prod_clm (isCompactOperator_prod_clm hc1 hc2)
      (isCompactOperator_prod_clm hc3 hc4)
  let ι := ((beamStateVL hℓ₀ hℓ).prod (beamStateVVelL hℓ₀ hℓ)).prod
    ((beamStateWL hℓ₀ hℓ).prod (beamStateWVelL hℓ₀ hℓ))
  have hanti : AntilipschitzWith 2 ι := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [NNReal.coe_two, dist_eq_norm, dist_eq_norm, ← map_sub]; set d := x - y
    have hM : ‖ι d‖ = max (max ‖d.v‖ ‖d.vVel‖) (max ‖d.w‖ ‖d.wVel‖) := by
      dsimp only [ι]; simp only [ContinuousLinearMap.prod_apply, Prod.norm_def]
      rw [beamStateVL_apply, beamStateVVelL_apply, beamStateWL_apply, beamStateWVelL_apply]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_; rw [norm_sq_beamState, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _)
        (hM ▸ (le_max_left ‖d.v‖ ‖d.vVel‖).trans (le_max_left _ _)) 2,
      pow_le_pow_left₀ (norm_nonneg _)
        (hM ▸ (le_max_right ‖d.v‖ ‖d.vVel‖).trans (le_max_left _ _)) 2,
      pow_le_pow_left₀ (norm_nonneg _)
        (hM ▸ (le_max_left ‖d.w‖ ‖d.wVel‖).trans (le_max_right _ _)) 2,
      pow_le_pow_left₀ (norm_nonneg _)
        (hM ▸ (le_max_right ‖d.w‖ ‖d.wVel‖).trans (le_max_right _ _)) 2]
  have hT_eq : (T : BeamState ℓ₀ ℓ hℓ₀ hℓ → _) = ι ∘ beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ := by
    ext1 z; dsimp only [T, ι, Function.comp_apply]; simp only [ContinuousLinearMap.prod_apply]
    rw [beamStateVL_apply, beamStateVVelL_apply, beamStateWL_apply, beamStateWVelL_apply]; rfl
  exact ⟨ι ⁻¹' K, (hanti.isClosedEmbedding ι.uniformContinuous).isCompact_preimage hK,
    by rwa [← Set.preimage_comp, ← hT_eq]⟩

theorem exists_beamOperatorInv {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ R : BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] BeamState ℓ₀ ℓ hℓ₀ hℓ,
      IsCompactOperator R ∧
      (∀ z, ∃ hz : R z ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain,
        beamOperator ℓ₀ ℓ hℓ₀ hℓ ⟨R z, hz⟩ = z) ∧
      (∀ u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain,
        R (beamOperator ℓ₀ ℓ hℓ₀ hℓ u) = (u : BeamState ℓ₀ ℓ hℓ₀ hℓ)) :=
  ⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ, isCompactOperator_beamOperatorInv hℓ₀ hℓ,
    fun z ↦ ⟨beamOperatorInv_mem_domain hℓ₀ hℓ z, beamOperator_beamOperatorInv hℓ₀ hℓ z⟩,
    beamOperatorInv_beamOperator hℓ₀ hℓ⟩

/-- Bijectivity of `𝒜 : 𝒟(𝒜) → ℋ`. -/
theorem beamOperator_bijective {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Function.Bijective (beamOperator ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨beamOperator_injective hℓ₀ hℓ,
    fun z ↦ ⟨⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ z, beamOperatorInv_mem_domain hℓ₀ hℓ z⟩,
      beamOperator_beamOperatorInv hℓ₀ hℓ z⟩⟩

theorem isResolventAt_zero_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    LinearPMap.IsResolventAt (beamOperator ℓ₀ ℓ hℓ₀ hℓ) 0 (-beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ) where
  mem_domain y := Submodule.neg_mem _ (beamOperatorInv_mem_domain hℓ₀ hℓ y)
  smul_sub_apply y := by
    rw [zero_smul, zero_sub]
    change -beamOperator ℓ₀ ℓ hℓ₀ hℓ (-⟨beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ y,
      beamOperatorInv_mem_domain hℓ₀ hℓ y⟩) = y
    rw [LinearPMap.map_neg, neg_neg, beamOperator_beamOperatorInv]
  apply_smul_sub x := by
    rw [zero_smul, zero_sub, map_neg, FunLike.coe_neg, Pi.neg_apply, neg_neg,
      beamOperatorInv_beamOperator]

theorem zero_mem_resolventSet_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (0 : ℂ) ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet :=
  (isResolventAt_zero_beamOperator hℓ₀ hℓ).mem_resolventSet

theorem resolvent_zero_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent 0 = -beamOperatorInv ℓ₀ ℓ hℓ₀ hℓ :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_zero_beamOperator hℓ₀ hℓ)

/-- Compact resolvent property of `𝒜`. -/
theorem hasCompactResolvent_beamOperator {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (zero_mem_resolventSet_beamOperator hℓ₀ hℓ)
    (by rw [resolvent_zero_beamOperator]; exact (isCompactOperator_beamOperatorInv hℓ₀ hℓ).neg)
end InverseConstruction

/-! ### 4. Dense Domain, m-Dissipativity, and Contraction `C₀`-Semigroup Generation -/

theorem isDissipative_beamOperator_real {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    IsDissipative ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).restrictScalars ℝ) := by
  rw [isDissipative_iff]; intro lam hlam x
  let u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain :=
    ⟨x.1, ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).mem_restrictScalars_domain ℝ).mp x.2⟩
  have hact : lam • (x : BeamState ℓ₀ ℓ hℓ₀ hℓ) -
      (beamOperator ℓ₀ ℓ hℓ₀ hℓ).restrictScalars ℝ x =
      (lam : ℂ) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) - beamOperator ℓ₀ ℓ hℓ₀ hℓ u := by
    dsimp only [u]; rw [LinearPMap.restrictScalars_apply, Complex.coe_smul]
  rw [hact]; by_cases hu0 : ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ = 0
  · change lam * ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ≤ _; rw [hu0, mul_zero]; exact norm_nonneg _
  · have hupos : 0 < ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ)
      ((lam : ℂ) • (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) - beamOperator ℓ₀ ℓ hℓ₀ hℓ u)
      (u : BeamState ℓ₀ ℓ hℓ₀ hℓ))
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hcs
    have hdiss := re_inner_beamOperator_self_nonpos u
    exact le_of_mul_le_mul_right (by nlinarith) hupos

theorem isMDissipative_beamOperator_real {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    IsMDissipative ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).restrictScalars ℝ) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (beamOperator ℓ₀ ℓ hℓ₀ hℓ).isOpen_resolventSet 0
    (zero_mem_resolventSet_beamOperator hℓ₀ hℓ)
  have hε : 0 < δ / 2 := half_pos hδ
  have hε_mem : ((δ / 2 : ℝ) : ℂ) ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact half_lt_self hδ
  refine (isDissipative_beamOperator_real hℓ₀ hℓ).isMDissipative hε fun y ↦ ?_
  obtain ⟨u, hu⟩ := (LinearPMap.smul_sub_bijective hε_mem).2 y
  refine ⟨⟨u.1, ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).mem_restrictScalars_domain ℝ).mpr u.2⟩, ?_⟩
  dsimp only; rw [LinearPMap.restrictScalars_apply, ← Complex.coe_smul]; exact hu

/-- Density of `𝒟(𝒜)` in the state Hilbert space `ℋ`. -/
theorem dense_beamOperator_domain {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Dense ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain : Set (BeamState ℓ₀ ℓ hℓ₀ hℓ)) := by
  let K := (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain.topologicalClosure
  have : CompleteSpace K :=
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain.isClosed_topologicalClosure.completeSpace_coe
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]; intro y hy
  obtain ⟨x, hx⟩ := (isMDissipative_beamOperator_real hℓ₀ hℓ).smul_sub_surjective zero_lt_one y
  let u : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain :=
    ⟨x.1, ((beamOperator ℓ₀ ℓ hℓ₀ hℓ).mem_restrictScalars_domain ℝ).mp x.2⟩
  have hxu : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) - beamOperator ℓ₀ ℓ hℓ₀ hℓ u = y := by
    simpa [u, LinearPMap.restrictScalars_apply] using hx
  have huK : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) ∈ K :=
    (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain.le_topologicalClosure u.2
  have horth' : ⟪y, (u : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal K y).mp hy _ huK, map_zero]
  rw [← hxu, inner_sub_left] at horth'
  have hre := congrArg Complex.re horth'
  rw [Complex.sub_re, Complex.zero_re, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  have hdiss := re_inner_beamOperator_self_nonpos u
  have hu0 : (u : BeamState ℓ₀ ℓ hℓ₀ hℓ) = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(u : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖])
  have hu_sub : u = 0 := Subtype.ext hu0
  rw [← hxu, hu0, hu_sub, (beamOperator ℓ₀ ℓ hℓ₀ hℓ).map_zero, sub_zero]

theorem dense_beamOperator_real_domain {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Dense (((beamOperator ℓ₀ ℓ hℓ₀ hℓ).restrictScalars ℝ).domain :
      Set (BeamState ℓ₀ ℓ hℓ₀ hℓ)) := by
  rw [LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars]
  exact dense_beamOperator_domain hℓ₀ hℓ

/-- Contraction `C₀`-semigroup on `ℋ` generated by `𝒜` via the Lumer-Phillips theorem. -/
def beamContractionSemigroup {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ContractionSemigroup (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  (isMDissipative_beamOperator_real hℓ₀ hℓ).yosidaLimitSemigroup
    (dense_beamOperator_real_domain hℓ₀ hℓ)

/-- Underlying strongly continuous semigroup `(S(t))_{t ≥ 0}` on `ℋ`. -/
def beamSemigroup {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    StronglyContinuousSemigroup (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  (beamContractionSemigroup hℓ₀ hℓ).toStronglyContinuousSemigroup

theorem beamSemigroup_def {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    beamSemigroup hℓ₀ hℓ = (beamContractionSemigroup hℓ₀ hℓ).toStronglyContinuousSemigroup := by
  rfl

theorem generator_beamSemigroup {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).generator = (beamOperator ℓ₀ ℓ hℓ₀ hℓ).restrictScalars ℝ :=
  (isMDissipative_beamOperator_real hℓ₀ hℓ).yosidaLimitSemigroup_generator
    (dense_beamOperator_real_domain hℓ₀ hℓ)

/-- Every operator `S(t)` of the beam semigroup is `ℂ`-linear. -/
theorem beamSemigroup_isComplexLinear {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    (beamSemigroup hℓ₀ hℓ) (generator_beamSemigroup hℓ₀ hℓ)

/-- The complex infinitesimal generator of `(S(t))_{t ≥ 0}` coincides with `𝒜`. -/
theorem complexGenerator_beamSemigroup {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).complexGenerator (beamSemigroup_isComplexLinear hℓ₀ hℓ) =
      beamOperator ℓ₀ ℓ hℓ₀ hℓ :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    (beamSemigroup hℓ₀ hℓ) (beamSemigroup_isComplexLinear hℓ₀ hℓ)
    (generator_beamSemigroup hℓ₀ hℓ)

end Papers.arxiv_2212_07110
end
