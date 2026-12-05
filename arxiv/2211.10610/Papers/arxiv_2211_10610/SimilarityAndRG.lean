/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2211_10610.ModelDefs

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Similarities, Dynamical Renormalization Group, and Hamilton–Jacobi Invariance

This file formalizes the cosmological similarity group, its actions on parameters, curves, phase
space, and Hamilton–Jacobi functions, the `M₀ = 1` reduction, the renormalization group subgroup
`T_ren`, and the deformed Hamilton–Jacobi invariance results of Calin Iuliu Lazaroiu,
*On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`), proved under
standard Lean axioms.

## Main declarations

* `simGroupMulEquiv`, `cosmoSimExp`: isomorphism between `(ℝ², +)` and `CosmoSimilarityGroup`.
* `scaleTransform_one`, `scaleTransform_mul`, `iteratedDerivWithin_scaleTransform`,
  `isCosmoCurve_iff_scaleTransform_eompsi`: scale transform group action and `ψ = φ_{M₀}` ODE.
* `rhoPar_one`, `rhoPar_mul`, `rhoPar_free`, `rhoCurve_one`, `rhoCurve_mul`, `hatRho0_one`,
  `hatRho0_mul`: `MulAction` instances and freeness on parameters, curves, and phase space.
* `prop_sim`, `reducedPotential`, `cosmoParOrbitEquiv`: similarity invariance of cosmological
  curves, `M₀ = 1` reduction, and the orbit space bijection `Par / T ≃ Pot(ℝ) / ℝ_{>0}`.
* `phaseLift_rhoCurve`, `phaseOrbit_rhoCurve`, `cosmoRenormSubgroup`, `cosmoRenormEquiv`,
  `rhoRenPar`, `rhoRenCurve`, `hatRhoRen0`: phase-space equivariance and RG subgroup `T_ren`.
* `hjScaleAction_one`, `hjScaleAction_mul`, `prop_hjSim`, `prop_hjSim_regular`,
  `prop_hjSim_signed`, `prop_hatHJepsilon`, `prop_hjEpsilon_a`, `prop_hjEpsilon_b`:
  similarity invariance of Hamilton–Jacobi functions and equivalence of the `ε`-deformed HJ ODE.

## Source correspondence

* `single.tex`: Section 2 (`sec:sim`), Subsection 3.4
  (`subsec:HJsim`), and Section 4 (`prop:hatHJepsilon`, `prop:HJepsilon`).
-/

public section

namespace Papers.arxiv_2211_10610

open Set
open scoped ContDiff Pointwise

/-! ### 1. Cosmological similarity group and exponential isomorphism -/

/-- Multiplicative isomorphism `(Multiplicative ℝ × Multiplicative ℝ) ≃* CosmoSimilarityGroup`
realizing `(s₁, s₂) ↦ (exp s₁, exp s₂)`. -/
noncomputable def simGroupMulEquiv :
    (Multiplicative ℝ × Multiplicative ℝ) ≃* CosmoSimilarityGroup where
  toFun s := (mkPosReal (Real.exp s.1.toAdd) (Real.exp_pos _),
    mkPosReal (Real.exp s.2.toAdd) (Real.exp_pos _))
  invFun g := (Multiplicative.ofAdd (Real.log (g.1.1 : ℝ)),
    Multiplicative.ofAdd (Real.log (g.2.1 : ℝ)))
  left_inv s := by
    apply Prod.ext <;> exact Multiplicative.ext (by
      dsimp only; rw [mkPosReal_val, Real.log_exp]; rfl)
  right_inv g := by
    apply Prod.ext <;> exact Units.ext (NNReal.coe_injective (by
      rw [mkPosReal_val]
      change Real.exp (Real.log _) = _
      exact Real.exp_log (posReal_pos _)))
  map_mul' s t := by
    apply Prod.ext
    · exact Units.ext (NNReal.coe_injective (by
        rw [mkPosReal_val]
        change Real.exp (s.1.toAdd + t.1.toAdd) =
          (((mkPosReal (Real.exp s.1.toAdd) (Real.exp_pos _) *
            mkPosReal (Real.exp t.1.toAdd) (Real.exp_pos _)).1 : ℝ))
        rw [posReal_mul_val, mkPosReal_val, mkPosReal_val]
        exact Real.exp_add _ _))
    · exact Units.ext (NNReal.coe_injective (by
        rw [mkPosReal_val]
        change Real.exp (s.2.toAdd + t.2.toAdd) =
          (((mkPosReal (Real.exp s.2.toAdd) (Real.exp_pos _) *
            mkPosReal (Real.exp t.2.toAdd) (Real.exp_pos _)).1 : ℝ))
        rw [posReal_mul_val, mkPosReal_val, mkPosReal_val]
        exact Real.exp_add _ _))

@[simp]
theorem simGroupMulEquiv_apply (s : Multiplicative ℝ × Multiplicative ℝ) :
    simGroupMulEquiv s =
      (mkPosReal (Real.exp s.1.toAdd) (Real.exp_pos _),
        mkPosReal (Real.exp s.2.toAdd) (Real.exp_pos _)) := by
  rfl

@[simp]
theorem simGroupMulEquiv_symm_apply (g : CosmoSimilarityGroup) :
    simGroupMulEquiv.symm g =
      (Multiplicative.ofAdd (Real.log (g.1.1 : ℝ)),
        Multiplicative.ofAdd (Real.log (g.2.1 : ℝ))) := by
  rfl

/-- Componentwise exponential equivalence `ℝ × ℝ ≃ CosmoSimilarityGroup`. -/
noncomputable def cosmoSimExp : (ℝ × ℝ) ≃ CosmoSimilarityGroup where
  toFun s := (mkPosReal (Real.exp s.1) (Real.exp_pos _),
    mkPosReal (Real.exp s.2) (Real.exp_pos _))
  invFun g := (Real.log (g.1.1 : ℝ), Real.log (g.2.1 : ℝ))
  left_inv s := by
    apply Prod.ext <;> simp only [mkPosReal_val, Real.log_exp]
  right_inv g := by
    apply Prod.ext <;> exact Units.ext (NNReal.coe_injective
      (by simp only [mkPosReal_val, Real.exp_log (posReal_pos _)]))

@[simp]
theorem cosmoSimExp_apply (s : ℝ × ℝ) :
    cosmoSimExp s =
      (mkPosReal (Real.exp s.1) (Real.exp_pos _),
        mkPosReal (Real.exp s.2) (Real.exp_pos _)) := by
  rfl

@[simp]
theorem cosmoSimExp_symm_apply (g : CosmoSimilarityGroup) :
    cosmoSimExp.symm g = (Real.log (g.1.1 : ℝ), Real.log (g.2.1 : ℝ)) := by
  rfl

theorem cosmoSimExp_zero : cosmoSimExp (0 : ℝ × ℝ) = 1 := by
  apply Prod.ext <;> exact Units.ext (NNReal.coe_injective
    ((mkPosReal_val _ _).trans (Real.exp_zero.trans posReal_one_val.symm)))

theorem cosmoSimExp_add (a b : ℝ × ℝ) :
    cosmoSimExp (a + b) = cosmoSimExp a * cosmoSimExp b := by
  apply Prod.ext
  · exact Units.ext (NNReal.coe_injective (by
      rw [cosmoSimExp_apply, mkPosReal_val, Prod.fst_mul, cosmoSimExp_apply,
        cosmoSimExp_apply, posReal_mul_val, mkPosReal_val, mkPosReal_val]
      exact Real.exp_add a.1 b.1))
  · exact Units.ext (NNReal.coe_injective (by
      rw [cosmoSimExp_apply, mkPosReal_val, Prod.snd_mul, cosmoSimExp_apply,
        cosmoSimExp_apply, posReal_mul_val, mkPosReal_val, mkPosReal_val]
      exact Real.exp_add a.2 b.2))

theorem cosmoSimExp_neg (a : ℝ × ℝ) :
    cosmoSimExp (-a) = (cosmoSimExp a)⁻¹ := by
  apply Prod.ext
  · exact Units.ext (NNReal.coe_injective (by
      rw [cosmoSimExp_apply, mkPosReal_val]
      change Real.exp (-a.1) = (((cosmoSimExp a).1⁻¹).1 : ℝ)
      rw [posReal_inv_val, cosmoSimExp_apply, mkPosReal_val, Real.exp_neg]))
  · exact Units.ext (NNReal.coe_injective (by
      rw [cosmoSimExp_apply, mkPosReal_val]
      change Real.exp (-a.2) = (((cosmoSimExp a).2⁻¹).1 : ℝ)
      rw [posReal_inv_val, cosmoSimExp_apply, mkPosReal_val, Real.exp_neg]))

theorem cosmoSimExp_le_iff (a b : ℝ × ℝ) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ↔
      (((cosmoSimExp a).1.1 : ℝ) ≤ ((cosmoSimExp b).1.1 : ℝ) ∧
        ((cosmoSimExp a).2.1 : ℝ) ≤ ((cosmoSimExp b).2.1 : ℝ)) := by
  simp only [cosmoSimExp_apply, mkPosReal_val, Real.exp_le_exp]

/-! ### 2. Group action identities on scales, parameters, curves, phase space, and HJ curves -/

@[simp]
theorem scaleFun_one (f : ℝ → ℝ) : scaleFun 1 f = f := by
  ext t; rw [scaleFun_apply, div_one]

theorem scaleFun_mul (ε₁ ε₂ : ℝ) (f : ℝ → ℝ) :
    scaleFun (ε₁ * ε₂) f = scaleFun ε₁ (scaleFun ε₂ f) := by
  ext t; rw [scaleFun_apply, scaleFun_apply, scaleFun_apply, div_div]

@[simp]
theorem scaleTransform_one (γ : SmoothCurve) : scaleTransform 1 γ = γ := by
  apply SmoothCurve.ext
  · rw [scaleTransform_interval, posReal_one_val]; ext t; simp
  · ext t; classical
    by_cases ht : t ∈ (scaleTransform 1 γ).interval
    · rw [scaleTransform_apply 1 γ ht, posReal_one_val, div_one]
    · have ht' : t ∉ γ.interval := by simpa [scaleTransform_interval, posReal_one_val] using ht
      rw [scaleTransform_eq_zero_of_notMem 1 γ ht, γ.eq_zero_off t ht']

theorem scaleTransform_mul (ε₁ ε₂ : PosReal) (γ : SmoothCurve) :
    scaleTransform (ε₁ * ε₂) γ = scaleTransform ε₁ (scaleTransform ε₂ γ) := by
  have hint :
      (scaleTransform (ε₁ * ε₂) γ).interval =
        (scaleTransform ε₁ (scaleTransform ε₂ γ)).interval := by
    rw [scaleTransform_interval, scaleTransform_interval, scaleTransform_interval,
      posReal_mul_val, Set.image_image]
    congr 1; ext s; ring
  apply SmoothCurve.ext hint; ext t; classical
  by_cases ht : t ∈ (scaleTransform (ε₁ * ε₂) γ).interval
  · have ht1 : t ∈ (scaleTransform ε₁ (scaleTransform ε₂ γ)).interval := hint ▸ ht
    have ht2 : t / (ε₁.1 : ℝ) ∈ (scaleTransform ε₂ γ).interval := by
      rw [scaleTransform_interval] at ht1 ⊢; rcases ht1 with ⟨u, hu, rfl⟩
      simpa [mul_div_cancel_left₀ _ (posReal_pos ε₁).ne'] using hu
    rw [scaleTransform_apply (ε₁ * ε₂) γ ht,
      scaleTransform_apply ε₁ (scaleTransform ε₂ γ) ht1,
      scaleTransform_apply ε₂ γ ht2, posReal_mul_val, div_div]
  · have ht1 : t ∉ (scaleTransform ε₁ (scaleTransform ε₂ γ)).interval := hint ▸ ht
    rw [(scaleTransform (ε₁ * ε₂) γ).eq_zero_off t ht,
      (scaleTransform ε₁ (scaleTransform ε₂ γ)).eq_zero_off t ht1]

theorem scaleTransform_range (ε : PosReal) (γ : SmoothCurve) :
    scaleTransform ε γ '' (scaleTransform ε γ).interval = γ '' γ.interval := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' := ht; rw [scaleTransform_interval] at ht'; rcases ht' with ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [scaleTransform_apply ε γ ht, mul_div_cancel_left₀ _ (posReal_pos ε).ne']⟩
  · rintro ⟨s, hs, rfl⟩
    have hmem : (ε.1 : ℝ) * s ∈ (scaleTransform ε γ).interval := by
      rw [scaleTransform_interval]; exact ⟨s, hs, rfl⟩
    exact ⟨(ε.1 : ℝ) * s, hmem,
      by rw [scaleTransform_apply ε γ hmem, mul_div_cancel_left₀ _ (posReal_pos ε).ne']⟩

@[simp]
theorem scalePot_one (Φ : SmoothPosPotential) : scalePot 1 Φ = Φ := by
  apply Subtype.ext
  ext x
  rw [scalePot_apply, posReal_one_val, div_one]

theorem scalePot_mul (ε₁ ε₂ : PosReal) (Φ : SmoothPosPotential) :
    scalePot (ε₁ * ε₂) Φ = scalePot ε₁ (scalePot ε₂ Φ) := by
  apply Subtype.ext
  ext x
  rw [scalePot_apply, scalePot_apply, scalePot_apply, posReal_mul_val, div_div]

@[simp]
theorem rhoPar_one (p : CosmoPar) : rhoPar 1 p = p := by
  apply Prod.ext
  · rw [rhoPar_fst]
    apply Units.ext
    apply NNReal.coe_injective
    rw [posReal_mul_val, posRealSqrt_val]
    change Real.sqrt ((1 : PosReal).1 : ℝ) * (p.1.1 : ℝ) = (p.1.1 : ℝ)
    rw [posReal_one_val, Real.sqrt_one, one_mul]
  · apply Subtype.ext
    ext x
    rw [rhoPar_snd_apply]
    change (((1 : PosReal).1 : ℝ) / ((1 : PosReal).1 : ℝ) ^ 2) *
        p.2.1 (x / Real.sqrt ((1 : PosReal).1 : ℝ)) = p.2.1 x
    rw [posReal_one_val, one_pow, div_one, Real.sqrt_one, div_one, one_mul]

theorem rhoPar_mul (g h : CosmoSimilarityGroup) (p : CosmoPar) :
    rhoPar (g * h) p = rhoPar g (rhoPar h p) := by
  apply Prod.ext
  · rw [rhoPar_fst, rhoPar_fst, rhoPar_fst]
    apply Units.ext
    apply NNReal.coe_injective
    rw [posReal_mul_val, posReal_mul_val, posReal_mul_val, posRealSqrt_val, posRealSqrt_val,
      posRealSqrt_val, Prod.fst_mul, posReal_mul_val]
    rw [Real.sqrt_mul (posReal_pos g.1).le, mul_assoc]
  · apply Subtype.ext
    ext x
    rw [rhoPar_snd_apply, rhoPar_snd_apply, rhoPar_snd_apply]
    rw [Prod.fst_mul, Prod.snd_mul, posReal_mul_val, posReal_mul_val,
      Real.sqrt_mul (posReal_pos g.1).le, div_div]
    ring_nf

/-- Similarity action `rhoPar` of `CosmoSimilarityGroup` on parameter space `CosmoPar`. -/
noncomputable scoped instance instMulActionCosmoPar : MulAction CosmoSimilarityGroup CosmoPar where
  smul := rhoPar
  one_smul := rhoPar_one
  mul_smul := rhoPar_mul

theorem smul_cosmoPar_eq (g : CosmoSimilarityGroup) (p : CosmoPar) :
    g • p = rhoPar g p :=
  rfl

/-- The similarity action `rhoPar` of `CosmoSimilarityGroup` on `CosmoPar` is free. -/
theorem rhoPar_free {g h : CosmoSimilarityGroup} {p : CosmoPar}
    (hgh : rhoPar g p = rhoPar h p) : g = h := by
  have h1 : posRealSqrt g.1 * p.1 = posRealSqrt h.1 * p.1 := by
    have := congrArg Prod.fst hgh
    rwa [rhoPar_fst, rhoPar_fst] at this
  have hsqrt : posRealSqrt g.1 = posRealSqrt h.1 := mul_right_cancel h1
  have hg1 : g.1 = h.1 := by
    calc
      g.1 = posRealSqrt g.1 * posRealSqrt g.1 := (posRealSqrt_sq g.1).symm
      _ = posRealSqrt h.1 * posRealSqrt h.1 := by rw [hsqrt]
      _ = h.1 := posRealSqrt_sq h.1
  have h2 : (rhoPar g p).2.1 0 = (rhoPar h p).2.1 0 :=
    congrArg (fun q : CosmoPar ↦ q.2.1 0) hgh
  rw [rhoPar_snd_apply, rhoPar_snd_apply, zero_div, zero_div] at h2
  have hdiv : (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2 = (h.1.1 : ℝ) / (h.2.1 : ℝ) ^ 2 :=
    mul_right_cancel₀ (p.2.2.ne_zero 0) h2
  have hg1val : (g.1.1 : ℝ) = (h.1.1 : ℝ) := congrArg (fun u : PosReal ↦ (u.1 : ℝ)) hg1
  have hsq : (g.2.1 : ℝ) ^ 2 = (h.2.1 : ℝ) ^ 2 := by
    rw [hg1val] at hdiv
    have hinv : ((g.2.1 : ℝ) ^ 2)⁻¹ = ((h.2.1 : ℝ) ^ 2)⁻¹ :=
      mul_left_cancel₀ (posReal_pos h.1).ne' (by simpa [div_eq_mul_inv] using hdiv)
    exact inv_injective hinv
  have hg2 : g.2 = h.2 := by
    apply Units.ext
    apply NNReal.coe_injective
    nlinarith [posReal_pos g.2, posReal_pos h.2]
  exact Prod.ext hg1 hg2

theorem rhoPar_eq_self_iff (g : CosmoSimilarityGroup) (p : CosmoPar) :
    rhoPar g p = p ↔ g = 1 :=
  ⟨fun h ↦ rhoPar_free (h.trans (rhoPar_one p).symm), fun h ↦ by rw [h, rhoPar_one]⟩

@[simp]
theorem rhoCurve_one (γ : SmoothCurve) : rhoCurve 1 γ = γ := by
  apply SmoothCurve.ext
  · rw [rhoCurve_interval]
    ext t
    change (∃ s ∈ γ.interval, ((1 : PosReal).1 : ℝ) * s = t) ↔ t ∈ γ.interval
    simp
  · ext t
    classical
    by_cases ht : t ∈ (rhoCurve 1 γ).interval
    · rw [rhoCurve_apply 1 γ ht]
      change Real.sqrt ((1 : PosReal).1 : ℝ) * γ (t / ((1 : PosReal).1 : ℝ)) = γ t
      rw [posReal_one_val, Real.sqrt_one, div_one, one_mul]
    · have ht' : t ∉ γ.interval := by
        simpa [rhoCurve_interval, posReal_one_val] using ht
      rw [(rhoCurve 1 γ).eq_zero_off t ht, γ.eq_zero_off t ht']

theorem rhoCurve_mul (g h : CosmoSimilarityGroup) (γ : SmoothCurve) :
    rhoCurve (g * h) γ = rhoCurve g (rhoCurve h γ) := by
  have hint :
      (rhoCurve (g * h) γ).interval = (rhoCurve g (rhoCurve h γ)).interval := by
    rw [rhoCurve_interval, rhoCurve_interval, rhoCurve_interval, Prod.snd_mul, posReal_mul_val,
      Set.image_image]
    congr 1
    ext s
    ring
  apply SmoothCurve.ext hint
  ext t
  classical
  by_cases ht : t ∈ (rhoCurve (g * h) γ).interval
  · have ht1 : t ∈ (rhoCurve g (rhoCurve h γ)).interval := hint ▸ ht
    have ht2 : t / (g.2.1 : ℝ) ∈ (rhoCurve h γ).interval := by
      rw [rhoCurve_interval] at ht1 ⊢
      rcases ht1 with ⟨u, hu, rfl⟩
      simpa [mul_div_cancel_left₀ _ (posReal_pos g.2).ne'] using hu
    rw [rhoCurve_apply (g * h) γ ht, rhoCurve_apply g (rhoCurve h γ) ht1,
      rhoCurve_apply h γ ht2, Prod.fst_mul, Prod.snd_mul, posReal_mul_val, posReal_mul_val,
      Real.sqrt_mul (posReal_pos g.1).le, div_div, mul_assoc]
  · have ht1 : t ∉ (rhoCurve g (rhoCurve h γ)).interval := hint ▸ ht
    rw [(rhoCurve (g * h) γ).eq_zero_off t ht,
      (rhoCurve g (rhoCurve h γ)).eq_zero_off t ht1]

/-- Similarity action `rhoCurve` of `CosmoSimilarityGroup` on smooth curves `SmoothCurve`. -/
noncomputable scoped instance instMulActionSmoothCurve :
    MulAction CosmoSimilarityGroup SmoothCurve where
  smul := rhoCurve
  one_smul := rhoCurve_one
  mul_smul := rhoCurve_mul

theorem smul_smoothCurve_eq (g : CosmoSimilarityGroup) (γ : SmoothCurve) :
    g • γ = rhoCurve g γ :=
  rfl

@[simp]
theorem hatRho0_one (p : ℝ × ℝ) : hatRho0 1 p = p := by
  rcases p with ⟨x, v⟩
  rw [hatRho0_apply]
  change (Real.sqrt ((1 : PosReal).1 : ℝ) * x,
      (Real.sqrt ((1 : PosReal).1 : ℝ) / ((1 : PosReal).1 : ℝ)) * v) = (x, v)
  rw [posReal_one_val, Real.sqrt_one, div_one, one_mul, one_mul]

theorem hatRho0_mul (g h : CosmoSimilarityGroup) (p : ℝ × ℝ) :
    hatRho0 (g * h) p = hatRho0 g (hatRho0 h p) := by
  rcases p with ⟨x, v⟩
  rw [hatRho0_apply, hatRho0_apply, hatRho0_apply, Prod.fst_mul, Prod.snd_mul,
    posReal_mul_val, posReal_mul_val, Real.sqrt_mul (posReal_pos g.1).le]
  apply Prod.ext <;> ring

/-- Similarity action `hatRho0` of `CosmoSimilarityGroup` on phase space `ℝ × ℝ`. -/
noncomputable scoped instance instMulActionPhaseSpace :
    MulAction CosmoSimilarityGroup (ℝ × ℝ) where
  smul := hatRho0
  one_smul := hatRho0_one
  mul_smul := hatRho0_mul

theorem smul_phaseSpace_eq (g : CosmoSimilarityGroup) (p : ℝ × ℝ) :
    g • p = hatRho0 g p :=
  rfl

@[simp]
theorem hjScaleAction_one (H : SmoothCurve) : hjScaleAction 1 H = H := by
  apply SmoothCurve.ext
  · rw [hjScaleAction_interval]
    ext x
    change (∃ s ∈ H.interval, Real.sqrt ((1 : PosReal).1 : ℝ) * s = x) ↔ x ∈ H.interval
    simp
  · ext x
    classical
    by_cases hx : x ∈ (hjScaleAction 1 H).interval
    · rw [hjScaleAction_apply 1 H hx]
      change ((1 : PosReal).1 : ℝ)⁻¹ * H (x / Real.sqrt ((1 : PosReal).1 : ℝ)) = H x
      rw [posReal_one_val, Real.sqrt_one, inv_one, div_one, one_mul]
    · have hx' : x ∉ H.interval := by
        simpa [hjScaleAction_interval, posReal_one_val] using hx
      rw [(hjScaleAction 1 H).eq_zero_off x hx, H.eq_zero_off x hx']

theorem hjScaleAction_mul (g h : CosmoSimilarityGroup) (H : SmoothCurve) :
    hjScaleAction (g * h) H = hjScaleAction g (hjScaleAction h H) := by
  have hint :
      (hjScaleAction (g * h) H).interval = (hjScaleAction g (hjScaleAction h H)).interval := by
    rw [hjScaleAction_interval, hjScaleAction_interval, hjScaleAction_interval,
      Prod.fst_mul, posReal_mul_val, Set.image_image]
    congr 1
    ext s
    rw [Real.sqrt_mul (posReal_pos g.1).le, mul_assoc]
  apply SmoothCurve.ext hint
  ext x
  classical
  by_cases hx : x ∈ (hjScaleAction (g * h) H).interval
  · have hx1 : x ∈ (hjScaleAction g (hjScaleAction h H)).interval := hint ▸ hx
    have hx2 : x / Real.sqrt (g.1.1 : ℝ) ∈ (hjScaleAction h H).interval := by
      rw [hjScaleAction_interval] at hx1 ⊢
      rcases hx1 with ⟨u, hu, rfl⟩
      simpa [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'] using hu
    rw [hjScaleAction_apply (g * h) H hx, hjScaleAction_apply g (hjScaleAction h H) hx1,
      hjScaleAction_apply h H hx2, Prod.fst_mul, Prod.snd_mul, posReal_mul_val, posReal_mul_val,
      Real.sqrt_mul (posReal_pos g.1).le, div_div, mul_inv, mul_assoc]
  · have hx1 : x ∉ (hjScaleAction g (hjScaleAction h H)).interval := hint ▸ hx
    rw [(hjScaleAction (g * h) H).eq_zero_off x hx,
      (hjScaleAction g (hjScaleAction h H)).eq_zero_off x hx1]

/-! ### 3. Derivative scaling and the scaled cosmological equation -/

private theorem smul_set_eq_mul_image (c : ℝ) (s : Set ℝ) :
    (c • s : Set ℝ) = (fun t ↦ c * t) '' s :=
  rfl

private theorem iteratedDerivWithin_comp_mul_left_set
    (f : ℝ → ℝ) (c : ℝ) (s : Set ℝ) (k : ℕ) (x : ℝ) :
    iteratedDerivWithin k (fun t ↦ f (c * t)) s x =
      c ^ k * iteratedDerivWithin k f ((fun y ↦ c * y) '' s) (c * x) := by
  induction k generalizing x with
  | zero =>
    rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero, pow_zero, one_mul]
  | succ k ih =>
    have hfun :
        iteratedDerivWithin k (fun t ↦ f (c * t)) s =
          fun y ↦ c ^ k * iteratedDerivWithin k f ((fun z ↦ c * z) '' s) (c * y) :=
      funext ih
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, hfun,
      derivWithin_const_mul_field, derivWithin_comp_mul_left, smul_eq_mul,
      smul_set_eq_mul_image, pow_succ']
    ring

private theorem iteratedDerivWithin_scaled_mul
    {f g : ℝ → ℝ} {I : Set ℝ} {c α : ℝ}
    (hfg : ∀ s ∈ I, g (c * s) = α * f s) (k : ℕ) {s : ℝ} (hs : s ∈ I) :
    c ^ k * iteratedDerivWithin k g ((fun y ↦ c * y) '' I) (c * s) =
      α * iteratedDerivWithin k f I s := by
  rw [← iteratedDerivWithin_comp_mul_left_set g c I k s]
  have heq : Set.EqOn (fun t ↦ g (c * t)) (fun t ↦ α * f t) I := fun t ht ↦ hfg t ht
  rw [iteratedDerivWithin_congr heq hs, iteratedDerivWithin_const_mul_field]

private theorem iteratedDerivWithin_scaled_div
    {f g : ℝ → ℝ} {I : Set ℝ} {c α : ℝ} (hc : c ≠ 0)
    (hfg : ∀ s ∈ I, g (c * s) = α * f s) (k : ℕ) {t : ℝ}
    (ht : t ∈ (fun y ↦ c * y) '' I) :
    iteratedDerivWithin k g ((fun y ↦ c * y) '' I) t =
      α * c⁻¹ ^ k * iteratedDerivWithin k f I (t / c) := by
  rcases ht with ⟨s, hs, rfl⟩
  have h1 := iteratedDerivWithin_scaled_mul hfg k hs
  rw [mul_div_cancel_left₀ _ hc]
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc
  calc
    iteratedDerivWithin k g ((fun y ↦ c * y) '' I) (c * s)
      = (c ^ k)⁻¹ * (c ^ k * iteratedDerivWithin k g ((fun y ↦ c * y) '' I) (c * s)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hck, one_mul]
    _ = (c ^ k)⁻¹ * (α * iteratedDerivWithin k f I s) := by rw [h1]
    _ = α * c⁻¹ ^ k * iteratedDerivWithin k f I s := by rw [inv_pow]; ring

theorem iteratedDerivWithin_scaleTransform_mul (ε : PosReal) (γ : SmoothCurve)
    (k : ℕ) {t : ℝ} (ht : t ∈ γ.interval) :
    iteratedDerivWithin k γ γ.interval t =
      (ε.1 : ℝ) ^ k *
        iteratedDerivWithin k (scaleTransform ε γ) (scaleTransform ε γ).interval
          ((ε.1 : ℝ) * t) := by
  have hfg : ∀ s ∈ γ.interval, scaleTransform ε γ ((ε.1 : ℝ) * s) = 1 * γ s := by
    intro s hs
    have hmem : (ε.1 : ℝ) * s ∈ (scaleTransform ε γ).interval := by
      rw [scaleTransform_interval]
      exact ⟨s, hs, rfl⟩
    rw [one_mul, scaleTransform_apply ε γ hmem, mul_div_cancel_left₀ _ (posReal_pos ε).ne']
  have h := iteratedDerivWithin_scaled_mul hfg k ht
  rw [one_mul, ← scaleTransform_interval] at h
  exact h.symm

theorem iteratedDerivWithin_scaleTransform (ε : PosReal) (γ : SmoothCurve)
    (k : ℕ) {t : ℝ} (ht : t ∈ (scaleTransform ε γ).interval) :
    iteratedDerivWithin k (scaleTransform ε γ) (scaleTransform ε γ).interval t =
      (ε.1 : ℝ)⁻¹ ^ k * iteratedDerivWithin k γ γ.interval (t / (ε.1 : ℝ)) := by
  have hfg : ∀ s ∈ γ.interval, scaleTransform ε γ ((ε.1 : ℝ) * s) = 1 * γ s := by
    intro s hs
    have hmem : (ε.1 : ℝ) * s ∈ (scaleTransform ε γ).interval := by
      rw [scaleTransform_interval]
      exact ⟨s, hs, rfl⟩
    rw [one_mul, scaleTransform_apply ε γ hmem, mul_div_cancel_left₀ _ (posReal_pos ε).ne']
  rw [scaleTransform_interval] at ht ⊢
  have h := iteratedDerivWithin_scaled_div (posReal_pos ε).ne' hfg k ht
  rwa [one_mul] at h

theorem derivWithin_scaleTransform (ε : PosReal) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (scaleTransform ε γ).interval) :
    derivWithin (scaleTransform ε γ) (scaleTransform ε γ).interval t =
      (ε.1 : ℝ)⁻¹ * derivWithin γ γ.interval (t / (ε.1 : ℝ)) := by
  have h := iteratedDerivWithin_scaleTransform ε γ 1 ht
  simpa [iteratedDerivWithin_one] using h

/-- The cosmological equation for `φ` is equivalent to the `M₀`-scaled equation for
`ψ = scaleTransform M₀ φ`. -/
theorem isCosmoCurve_iff_scaleTransform_eompsi (M₀ : PosReal) (Φ : ℝ → ℝ)
    (γ : SmoothCurve) :
    IsCosmoCurve (M₀.1 : ℝ) Φ γ.interval γ ↔
      ∀ s ∈ (scaleTransform M₀ γ).interval,
        (M₀.1 : ℝ) ^ 2 *
            derivWithin (derivWithin (scaleTransform M₀ γ) (scaleTransform M₀ γ).interval)
              (scaleTransform M₀ γ).interval s +
          Real.sqrt
              ((M₀.1 : ℝ) ^ 2 *
                  derivWithin (scaleTransform M₀ γ) (scaleTransform M₀ γ).interval s ^ 2 +
                2 * Φ (scaleTransform M₀ γ s)) *
            derivWithin (scaleTransform M₀ γ) (scaleTransform M₀ γ).interval s +
          deriv Φ (scaleTransform M₀ γ s) = 0 := by
  let ψ := scaleTransform M₀ γ
  have h1 : ∀ t ∈ γ.interval,
      derivWithin γ γ.interval t = (M₀.1 : ℝ) * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) := by
    intro t ht
    simpa only [iteratedDerivWithin_one, pow_one] using
      iteratedDerivWithin_scaleTransform_mul M₀ γ 1 ht
  have h2 : ∀ t ∈ γ.interval,
      derivWithin (derivWithin γ γ.interval) γ.interval t =
        (M₀.1 : ℝ) ^ 2 *
          derivWithin (derivWithin ψ ψ.interval) ψ.interval ((M₀.1 : ℝ) * t) := by
    intro t ht
    have hm := iteratedDerivWithin_scaleTransform_mul M₀ γ 2 ht
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_zero] using hm
  rw [isCosmoCurve_def]
  constructor
  · rintro ⟨_, _, hode⟩ s hs
    have hs' := hs
    rw [scaleTransform_interval] at hs'
    rcases hs' with ⟨t, ht, rfl⟩
    have htode := hode t ht
    have hψval : ψ ((M₀.1 : ℝ) * t) = γ t := by
      rw [scaleTransform_apply M₀ γ hs, mul_div_cancel_left₀ _ (posReal_pos M₀).ne']
    have hhub :
        rescaledHubble (M₀.1 : ℝ) Φ (γ t, derivWithin γ γ.interval t) *
            derivWithin γ γ.interval t =
          Real.sqrt ((M₀.1 : ℝ) ^ 2 *
              derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) ^ 2 + 2 * Φ (γ t)) *
            derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) := by
      rw [rescaledHubble_apply, h1 t ht]
      have hsq :
          ((M₀.1 : ℝ) * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t)) ^ 2 + 2 * Φ (γ t) =
            (M₀.1 : ℝ) ^ 2 * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) ^ 2 + 2 * Φ (γ t) := by
        ring
      rw [hsq]
      field_simp [(posReal_pos M₀).ne']
    rw [h2 t ht, hhub] at htode
    rwa [hψval]
  · intro heom
    refine ⟨γ.nondeg, γ.smooth, fun t ht ↦ ?_⟩
    have hs : (M₀.1 : ℝ) * t ∈ ψ.interval := by
      rw [scaleTransform_interval]
      exact ⟨t, ht, rfl⟩
    have hseom := heom ((M₀.1 : ℝ) * t) hs
    have hψval : ψ ((M₀.1 : ℝ) * t) = γ t := by
      rw [scaleTransform_apply M₀ γ hs, mul_div_cancel_left₀ _ (posReal_pos M₀).ne']
    rw [hψval] at hseom
    rw [h2 t ht, rescaledHubble_apply, h1 t ht]
    have hhub :
        Real.sqrt (((M₀.1 : ℝ) * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t)) ^ 2 + 2 * Φ (γ t)) /
              (M₀.1 : ℝ) *
            ((M₀.1 : ℝ) * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t)) =
          Real.sqrt ((M₀.1 : ℝ) ^ 2 *
              derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) ^ 2 + 2 * Φ (γ t)) *
            derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) := by
      have hsq :
          ((M₀.1 : ℝ) * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t)) ^ 2 + 2 * Φ (γ t) =
            (M₀.1 : ℝ) ^ 2 * derivWithin ψ ψ.interval ((M₀.1 : ℝ) * t) ^ 2 + 2 * Φ (γ t) := by
        ring
      rw [hsq]
      field_simp [(posReal_pos M₀).ne']
    rw [hhub]
    exact hseom

/-! ### 4. Similarity invariance of cosmological curves and `M₀ = 1` reduction -/

theorem derivWithin_rhoCurve (g : CosmoSimilarityGroup) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (rhoCurve g γ).interval) :
    derivWithin (rhoCurve g γ) (rhoCurve g γ).interval t =
      (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * derivWithin γ γ.interval (t / (g.2.1 : ℝ)) := by
  have hfg : ∀ s ∈ γ.interval, rhoCurve g γ ((g.2.1 : ℝ) * s) = Real.sqrt (g.1.1 : ℝ) * γ s := by
    intro s hs
    have hmem : (g.2.1 : ℝ) * s ∈ (rhoCurve g γ).interval := by
      rw [rhoCurve_interval]
      exact ⟨s, hs, rfl⟩
    rw [rhoCurve_apply g γ hmem, mul_div_cancel_left₀ _ (posReal_pos g.2).ne']
  rw [rhoCurve_interval] at ht ⊢
  have h := iteratedDerivWithin_scaled_div (posReal_pos g.2).ne' hfg 1 ht
  simpa [iteratedDerivWithin_one, div_eq_mul_inv] using h

private theorem deriv_rhoPar_pot (g : CosmoSimilarityGroup) (p : CosmoPar) (x : ℝ) :
    deriv (rhoPar g p).2.1 (Real.sqrt (g.1.1 : ℝ) * x) =
      (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * deriv p.2.1 x := by
  have hfun : (rhoPar g p).2.1 =
      fun y ↦ ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 ((Real.sqrt (g.1.1 : ℝ))⁻¹ * y) := by
    ext y
    rw [rhoPar_snd_apply]
    congr 2
    rw [div_eq_inv_mul]
  have hd : Differentiable ℝ p.2.1 := p.2.2.contDiff.differentiable (by simp)
  have hsq : Real.sqrt (g.1.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'
  rw [hfun]
  have h1 : deriv (fun y ↦ ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
        p.2.1 ((Real.sqrt (g.1.1 : ℝ))⁻¹ * y)) (Real.sqrt (g.1.1 : ℝ) * x) =
      ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
        deriv (fun y ↦ p.2.1 ((Real.sqrt (g.1.1 : ℝ))⁻¹ * y)) (Real.sqrt (g.1.1 : ℝ) * x) :=
    deriv_const_mul _ ((hd _).comp _ (differentiableAt_const _ |>.mul differentiableAt_id))
  rw [h1, deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ hsq]
  have hg1 : (g.1.1 : ℝ) = Real.sqrt (g.1.1 : ℝ) * Real.sqrt (g.1.1 : ℝ) :=
    (Real.mul_self_sqrt (posReal_pos g.1).le).symm
  calc
    ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * ((Real.sqrt (g.1.1 : ℝ))⁻¹ * deriv p.2.1 x)
      = ((Real.sqrt (g.1.1 : ℝ) * Real.sqrt (g.1.1 : ℝ)) / (g.2.1 : ℝ) ^ 2) *
          ((Real.sqrt (g.1.1 : ℝ))⁻¹ * deriv p.2.1 x) := by rw [← hg1]
    _ = (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * deriv p.2.1 x := by
        field_simp [hsq, (posReal_pos g.2).ne']

private theorem rescaledHubble_rhoPar (g : CosmoSimilarityGroup) (p : CosmoPar) (x v : ℝ) :
    rescaledHubble ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1 (hatRho0 g (x, v)) =
      (g.2.1 : ℝ)⁻¹ * rescaledHubble (p.1.1 : ℝ) p.2.1 (x, v) := by
  rw [hatRho0_apply, rescaledHubble_apply, rescaledHubble_apply, rhoPar_fst,
    posReal_mul_val, posRealSqrt_val, rhoPar_snd_apply]
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hdiv : (Real.sqrt (g.1.1 : ℝ) * x) / Real.sqrt (g.1.1 : ℝ) = x :=
    mul_div_cancel_left₀ x hsqrt_pos.ne'
  rw [hdiv]
  have hinner :
      ((Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * v) ^ 2 +
          2 * (((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 x) =
        ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * (v ^ 2 + 2 * p.2.1 x) := by
    have hsq : Real.sqrt (g.1.1 : ℝ) ^ 2 = (g.1.1 : ℝ) := Real.sq_sqrt (posReal_pos g.1).le
    calc
      ((Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * v) ^ 2 +
          2 * (((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 x)
        = (Real.sqrt (g.1.1 : ℝ) ^ 2 / (g.2.1 : ℝ) ^ 2) * v ^ 2 +
            2 * (((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 x) := by ring
      _ = ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * (v ^ 2 + 2 * p.2.1 x) := by rw [hsq]; ring
  rw [hinner, Real.sqrt_mul (div_pos (posReal_pos g.1) (sq_pos_of_pos (posReal_pos g.2))).le,
    Real.sqrt_div (posReal_pos g.1).le, Real.sqrt_sq (posReal_pos g.2).le]
  field_simp [hsqrt_pos.ne', (posReal_pos g.2).ne', (posReal_pos p.1).ne']

/-- Similarity invariance of cosmological curves (`prop:sim`). -/
theorem prop_sim (g : CosmoSimilarityGroup) (p : CosmoPar) (γ : SmoothCurve) :
    IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ ↔
      IsCosmoCurve ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1
        (rhoCurve g γ).interval (rhoCurve g γ) := by
  have hfg : ∀ s ∈ γ.interval, rhoCurve g γ ((g.2.1 : ℝ) * s) = Real.sqrt (g.1.1 : ℝ) * γ s := by
    intro s hs
    have hmem : (g.2.1 : ℝ) * s ∈ (rhoCurve g γ).interval := by
      rw [rhoCurve_interval]
      exact ⟨s, hs, rfl⟩
    rw [rhoCurve_apply g γ hmem, mul_div_cancel_left₀ _ (posReal_pos g.2).ne']
  have h1 : ∀ s ∈ γ.interval,
      derivWithin (rhoCurve g γ) (rhoCurve g γ).interval ((g.2.1 : ℝ) * s) =
        (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * derivWithin γ γ.interval s := by
    intro s hs
    have hmem : (g.2.1 : ℝ) * s ∈ (rhoCurve g γ).interval := by
      rw [rhoCurve_interval]
      exact ⟨s, hs, rfl⟩
    rw [derivWithin_rhoCurve g γ hmem, mul_div_cancel_left₀ _ (posReal_pos g.2).ne']
  have h2 : ∀ s ∈ γ.interval,
      derivWithin (derivWithin (rhoCurve g γ) (rhoCurve g γ).interval)
          (rhoCurve g γ).interval ((g.2.1 : ℝ) * s) =
        (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
          derivWithin (derivWithin γ γ.interval) γ.interval s := by
    intro s hs
    have hm := iteratedDerivWithin_scaled_mul hfg 2 hs
    rw [← rhoCurve_interval] at hm
    have hm' :
        (g.2.1 : ℝ) ^ 2 *
            derivWithin (derivWithin (rhoCurve g γ) (rhoCurve g γ).interval)
              (rhoCurve g γ).interval ((g.2.1 : ℝ) * s) =
          Real.sqrt (g.1.1 : ℝ) * derivWithin (derivWithin γ γ.interval) γ.interval s := by
      simpa [iteratedDerivWithin_succ, iteratedDerivWithin_one] using hm
    calc
      derivWithin (derivWithin (rhoCurve g γ) (rhoCurve g γ).interval)
            (rhoCurve g γ).interval ((g.2.1 : ℝ) * s)
        = ((g.2.1 : ℝ) ^ 2)⁻¹ * ((g.2.1 : ℝ) ^ 2 *
            derivWithin (derivWithin (rhoCurve g γ) (rhoCurve g γ).interval)
              (rhoCurve g γ).interval ((g.2.1 : ℝ) * s)) := by
          field_simp [(posReal_pos g.2).ne']
      _ = ((g.2.1 : ℝ) ^ 2)⁻¹ *
            (Real.sqrt (g.1.1 : ℝ) * derivWithin (derivWithin γ γ.interval) γ.interval s) := by
          rw [hm']
      _ = (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
            derivWithin (derivWithin γ γ.interval) γ.interval s := by ring
  have hscale : Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2 ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr (posReal_pos g.1)) (sq_pos_of_pos (posReal_pos g.2))).ne'
  rw [isCosmoCurve_def, isCosmoCurve_def]
  constructor
  · rintro ⟨_, _, hode⟩
    refine ⟨(rhoCurve g γ).nondeg, (rhoCurve g γ).smooth, fun t ht ↦ ?_⟩
    have ht' := ht
    rw [rhoCurve_interval] at ht'
    rcases ht' with ⟨s, hs, rfl⟩
    rw [hfg s hs, h1 s hs, h2 s hs, deriv_rhoPar_pot]
    have hhub := rescaledHubble_rhoPar g p (γ s) (derivWithin γ γ.interval s)
    rw [hatRho0_apply] at hhub
    rw [hhub]
    have htot := hode s hs
    calc
      (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
            derivWithin (derivWithin γ γ.interval) γ.interval s +
          (g.2.1 : ℝ)⁻¹ * rescaledHubble (p.1.1 : ℝ) p.2.1 (γ s, derivWithin γ γ.interval s) *
            ((Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * derivWithin γ γ.interval s) +
          (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * deriv p.2.1 (γ s)
        = (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
            (derivWithin (derivWithin γ γ.interval) γ.interval s +
              rescaledHubble (p.1.1 : ℝ) p.2.1 (γ s, derivWithin γ γ.interval s) *
                derivWithin γ γ.interval s +
              deriv p.2.1 (γ s)) := by ring
      _ = 0 := by rw [htot, mul_zero]
  · rintro ⟨_, _, hode⟩
    refine ⟨γ.nondeg, γ.smooth, fun s hs ↦ ?_⟩
    have ht : (g.2.1 : ℝ) * s ∈ (rhoCurve g γ).interval := by
      rw [rhoCurve_interval]
      exact ⟨s, hs, rfl⟩
    have htot := hode ((g.2.1 : ℝ) * s) ht
    rw [hfg s hs, h1 s hs, h2 s hs, deriv_rhoPar_pot] at htot
    have hhub := rescaledHubble_rhoPar g p (γ s) (derivWithin γ γ.interval s)
    rw [hatRho0_apply] at hhub
    rw [hhub] at htot
    have hfac :
        (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) *
            (derivWithin (derivWithin γ γ.interval) γ.interval s +
              rescaledHubble (p.1.1 : ℝ) p.2.1 (γ s, derivWithin γ γ.interval s) *
                derivWithin γ γ.interval s +
              deriv p.2.1 (γ s)) = 0 := by
      linear_combination htot
    exact (mul_eq_zero.mp hfac).resolve_left hscale

/-- The solution set `Sol(M₀, Φ) ⊂ C(ℝ)` of cosmological curves of model `p = (M₀, Φ)`. -/
def solSet (p : CosmoPar) : Set SmoothCurve :=
  { γ : SmoothCurve | IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ }

@[simp]
theorem mem_solSet_iff (p : CosmoPar) (γ : SmoothCurve) :
    γ ∈ solSet p ↔ IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ :=
  Iff.rfl

theorem solSet_rhoCurve_image (g : CosmoSimilarityGroup) (p : CosmoPar) :
    rhoCurve g '' solSet p = solSet (rhoPar g p) := by
  ext γ'
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_solSet_iff] at hγ ⊢
    exact (prop_sim g p γ).mp hγ
  · intro hγ'
    refine ⟨rhoCurve g⁻¹ γ', ?_, ?_⟩
    · rw [mem_solSet_iff] at hγ' ⊢
      have hp : rhoPar g⁻¹ (rhoPar g p) = p := by
        rw [← rhoPar_mul, inv_mul_cancel, rhoPar_one]
      simpa [hp] using (prop_sim g⁻¹ (rhoPar g p) γ').mp hγ'
    · rw [← rhoCurve_mul, mul_inv_cancel, rhoCurve_one]

/-- The reduced curve `φ₀ = ρ₀(M₀⁻², 1)(φ) = φ / M₀`. -/
noncomputable def reducedCurve (M₀ : PosReal) (γ : SmoothCurve) : SmoothCurve :=
  rhoCurve (M₀⁻¹ * M₀⁻¹, 1) γ

@[simp]
theorem reducedCurve_interval (M₀ : PosReal) (γ : SmoothCurve) :
    (reducedCurve M₀ γ).interval = γ.interval := by
  rw [reducedCurve, rhoCurve_interval]
  ext t
  change (∃ s ∈ γ.interval, ((1 : PosReal).1 : ℝ) * s = t) ↔ t ∈ γ.interval
  simp

theorem reducedCurve_apply (M₀ : PosReal) (γ : SmoothCurve) {t : ℝ} (ht : t ∈ γ.interval) :
    reducedCurve M₀ γ t = (M₀.1 : ℝ)⁻¹ * γ t := by
  have ht' : t ∈ (reducedCurve M₀ γ).interval := (reducedCurve_interval M₀ γ).symm ▸ ht
  rw [reducedCurve, rhoCurve_apply _ γ ht', posReal_mul_val, posReal_inv_val, posReal_one_val,
    div_one, Real.sqrt_mul_self (inv_pos.mpr (posReal_pos M₀)).le]

/-- The reduced scalar potential `Φ₀(x) = M₀⁻² Φ(M₀ x)` eliminating `M₀`. -/
noncomputable def reducedPotential (p : CosmoPar) : SmoothPosPotential :=
  (rhoPar (p.1⁻¹ * p.1⁻¹, 1) p).2

@[simp]
theorem reducedPotential_apply (p : CosmoPar) (x : ℝ) :
    (reducedPotential p).1 x = p.2.1 ((p.1.1 : ℝ) * x) / (p.1.1 : ℝ) ^ 2 := by
  rw [reducedPotential, rhoPar_snd_apply, posReal_mul_val, posReal_inv_val, posReal_one_val,
    one_pow, div_one, Real.sqrt_mul_self (inv_pos.mpr (posReal_pos p.1)).le,
    div_inv_eq_mul, mul_comm x (p.1.1 : ℝ)]
  ring

theorem rhoPar_reduce (p : CosmoPar) :
    rhoPar (p.1⁻¹ * p.1⁻¹, 1) p = (1, reducedPotential p) := by
  apply Prod.ext
  · rw [rhoPar_fst]
    apply Units.ext
    apply NNReal.coe_injective
    rw [posReal_mul_val, posRealSqrt_val, posReal_mul_val, posReal_inv_val,
      Real.sqrt_mul_self (inv_pos.mpr (posReal_pos p.1)).le,
      inv_mul_cancel₀ (posReal_pos p.1).ne', posReal_one_val]
  · rfl

theorem isCosmoCurve_iff_reduced (p : CosmoPar) (γ : SmoothCurve) :
    IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ ↔
      IsCosmoCurve 1 (reducedPotential p).1
        (reducedCurve p.1 γ).interval (reducedCurve p.1 γ) := by
  have h := prop_sim (p.1⁻¹ * p.1⁻¹, 1) p γ
  rwa [rhoPar_reduce, posReal_one_val] at h

/-- Positive scalar multiplication on `SmoothPosPotential` by `PosReal`: `(c • Φ)(x) = c Φ(x)`. -/
noncomputable scoped instance instMulActionPosRealPot : MulAction PosReal SmoothPosPotential where
  smul c Φ := ⟨fun x ↦ (c.1 : ℝ) * Φ.1 x,
    (isSmoothPosPotential_def _).mpr ⟨ContDiff.mul contDiff_const Φ.2.contDiff,
      fun x ↦ mul_pos (posReal_pos c) (Φ.2.pos x)⟩⟩
  one_smul Φ := by
    apply Subtype.ext
    ext x
    change ((1 : PosReal).1 : ℝ) * Φ.1 x = Φ.1 x
    rw [posReal_one_val, one_mul]
  mul_smul c₁ c₂ Φ := by
    apply Subtype.ext
    ext x
    change ((c₁ * c₂).1 : ℝ) * Φ.1 x = (c₁.1 : ℝ) * ((c₂.1 : ℝ) * Φ.1 x)
    rw [posReal_mul_val, mul_assoc]

theorem posReal_smul_pot_apply (c : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (c • Φ).1 x = (c.1 : ℝ) * Φ.1 x :=
  rfl

/-- The unit-Planck-mass slice `Par₁ = {(M₀, Φ) ∈ Par | M₀ = 1}`. -/
def cosmoParOne : Set CosmoPar := { p : CosmoPar | p.1 = 1 }

@[simp]
theorem mem_cosmoParOne_iff (p : CosmoPar) : p ∈ cosmoParOne ↔ p.1 = 1 := Iff.rfl

/-- The scale subgroup `T₁ = {(1, ε) | ε > 0} ≤ T` stabilizing `Par₁`. -/
def cosmoScaleSubgroup : Subgroup CosmoSimilarityGroup where
  carrier := { g : CosmoSimilarityGroup | g.1 = 1 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.1 * b.1 = 1
    change a.1 = 1 at ha
    change b.1 = 1 at hb
    rw [ha, hb, mul_one]
  inv_mem' {a} ha := by
    change a.1⁻¹ = 1
    change a.1 = 1 at ha
    rw [ha, inv_one]

@[simp]
theorem mem_cosmoScaleSubgroup_iff (g : CosmoSimilarityGroup) :
    g ∈ cosmoScaleSubgroup ↔ g.1 = 1 :=
  Iff.rfl

/-- Isomorphism `PosReal ≃* cosmoScaleSubgroup` given by `ε ↦ (1, ε)`. -/
noncomputable def cosmoScaleEquiv : PosReal ≃* cosmoScaleSubgroup where
  toFun ε := ⟨(1, ε), rfl⟩
  invFun g := g.1.2
  left_inv _ := rfl
  right_inv g := Subtype.ext (Prod.ext g.2.symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul 1).symm rfl)

theorem rhoPar_mem_cosmoParOne_iff {g : CosmoSimilarityGroup} {p : CosmoPar}
    (hp : p ∈ cosmoParOne) :
    rhoPar g p ∈ cosmoParOne ↔ g ∈ cosmoScaleSubgroup := by
  rw [mem_cosmoParOne_iff] at hp ⊢
  rw [rhoPar_fst, hp, mul_one, mem_cosmoScaleSubgroup_iff]
  constructor
  · intro h
    calc
      g.1 = posRealSqrt g.1 * posRealSqrt g.1 := (posRealSqrt_sq g.1).symm
      _ = 1 * 1 := by rw [h]
      _ = 1 := one_mul 1
  · intro h
    exact Units.ext <| NNReal.coe_injective <| by
      rw [posRealSqrt_val, h, posReal_one_val, Real.sqrt_one]

theorem reducedPotential_rhoPar (g : CosmoSimilarityGroup) (p : CosmoPar) :
    reducedPotential (rhoPar g p) = (g.2⁻¹ * g.2⁻¹) • reducedPotential p := by
  apply Subtype.ext; ext x
  rw [reducedPotential_apply, posReal_smul_pot_apply, reducedPotential_apply, rhoPar_snd_apply,
    rhoPar_fst, posReal_mul_val, posRealSqrt_val]
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hdiv : (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ) * x) / Real.sqrt (g.1.1 : ℝ) =
      (p.1.1 : ℝ) * x := by
    field_simp [hsqrt_pos.ne']
  have hsq : (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ)) ^ 2 = (g.1.1 : ℝ) * (p.1.1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (posReal_pos g.1).le]
  rw [hdiv, hsq, posReal_mul_val, posReal_inv_val]
  field_simp [(posReal_pos g.1).ne', (posReal_pos g.2).ne', (posReal_pos p.1).ne']

/-- Bijection between the parameter orbit space `Par / T` and the projective positive-potential
quotient `P_+(Pot(ℝ)) = Pot(ℝ) / ℝ_{>0}`. -/
noncomputable def cosmoParOrbitEquiv :
    Quotient (MulAction.orbitRel CosmoSimilarityGroup CosmoPar) ≃
      Quotient (MulAction.orbitRel PosReal SmoothPosPotential) where
  toFun := Quotient.lift (fun p ↦ Quotient.mk _ (reducedPotential p)) <| by
    intro p₁ p₂ hp
    change MulAction.orbitRel CosmoSimilarityGroup CosmoPar p₁ p₂ at hp
    rcases (MulAction.orbitRel_apply.mp hp) with ⟨g, rfl⟩
    apply Quotient.sound
    change MulAction.orbitRel PosReal SmoothPosPotential _ _
    rw [MulAction.orbitRel_apply]
    dsimp only
    rw [smul_cosmoPar_eq]
    exact ⟨g.2⁻¹ * g.2⁻¹, (reducedPotential_rhoPar g p₂).symm⟩
  invFun := Quotient.lift (fun Φ ↦ Quotient.mk _ ((1 : PosReal), Φ)) <| by
    intro Φ₁ Φ₂ hΦ
    change MulAction.orbitRel PosReal SmoothPosPotential Φ₁ Φ₂ at hΦ
    rcases (MulAction.orbitRel_apply.mp hΦ) with ⟨c, rfl⟩
    apply Quotient.sound
    change MulAction.orbitRel CosmoSimilarityGroup CosmoPar _ _
    rw [MulAction.orbitRel_apply]
    refine ⟨(1, posRealSqrt c⁻¹), ?_⟩
    dsimp only
    rw [smul_cosmoPar_eq]
    apply Prod.ext
    · rw [rhoPar_fst]
      exact Units.ext <| NNReal.coe_injective <| by
        rw [posReal_mul_val, posRealSqrt_val, posReal_one_val, Real.sqrt_one, one_mul]
    · apply Subtype.ext; ext x
      rw [rhoPar_snd_apply, posReal_smul_pot_apply]
      dsimp only
      rw [posReal_one_val, posRealSqrt_val, posReal_inv_val, Real.sqrt_one, div_one,
        Real.sq_sqrt (inv_pos.mpr (posReal_pos c)).le, div_inv_eq_mul, one_mul]
  left_inv := Quotient.ind fun p ↦ by
    apply Quotient.sound
    change MulAction.orbitRel CosmoSimilarityGroup CosmoPar _ _
    rw [MulAction.orbitRel_apply]
    refine ⟨(p.1⁻¹ * p.1⁻¹, 1), ?_⟩
    dsimp only
    rw [smul_cosmoPar_eq, rhoPar_reduce]
  right_inv := Quotient.ind fun Φ ↦ by
    apply congrArg (Quotient.mk _)
    apply Subtype.ext; ext x
    rw [reducedPotential_apply, posReal_one_val, one_mul, one_pow, div_one]

/-! ### 5. Phase space equivariance and the renormalization subgroup `T_ren` -/

theorem phaseLift_rhoCurve (g : CosmoSimilarityGroup) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (rhoCurve g γ).interval) :
    phaseLift (rhoCurve g γ) (rhoCurve g γ).interval t =
      hatRho0 g (phaseLift γ γ.interval (t / (g.2.1 : ℝ))) := by
  rw [phaseLift_apply, phaseLift_apply, hatRho0_apply, rhoCurve_apply g γ ht,
    derivWithin_rhoCurve g γ ht]

theorem phaseOrbit_rhoCurve (g : CosmoSimilarityGroup) (γ : SmoothCurve) :
    phaseOrbit (rhoCurve g γ) (rhoCurve g γ).interval =
      hatRho0 g '' phaseOrbit γ γ.interval := by
  rw [phaseOrbit_def, phaseOrbit_def]
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' := ht
    rw [rhoCurve_interval] at ht'
    rcases ht' with ⟨s, hs, rfl⟩
    refine ⟨phaseLift γ γ.interval s, ⟨s, hs, rfl⟩, ?_⟩
    rw [phaseLift_rhoCurve g γ ht, mul_div_cancel_left₀ _ (posReal_pos g.2).ne']
  · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
    have ht : (g.2.1 : ℝ) * s ∈ (rhoCurve g γ).interval := by
      rw [rhoCurve_interval]; exact ⟨s, hs, rfl⟩
    refine ⟨(g.2.1 : ℝ) * s, ht, ?_⟩
    rw [phaseLift_rhoCurve g γ ht, mul_div_cancel_left₀ _ (posReal_pos g.2).ne']

theorem cosmoVectorField_hatRho0 (g : CosmoSimilarityGroup) (p : CosmoPar) (q : ℝ × ℝ) :
    cosmoVectorField ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1 (hatRho0 g q) =
      ((g.2.1 : ℝ)⁻¹ * (hatRho0 g (cosmoVectorField (p.1.1 : ℝ) p.2.1 q)).1,
        (g.2.1 : ℝ)⁻¹ * (hatRho0 g (cosmoVectorField (p.1.1 : ℝ) p.2.1 q)).2) := by
  rcases q with ⟨x, v⟩
  have hhub := rescaledHubble_rhoPar g p x v
  rw [hatRho0_apply] at hhub
  rw [hatRho0_apply, cosmoVectorField_apply, cosmoVectorField_apply, hatRho0_apply, hhub,
    deriv_rhoPar_pot]
  apply Prod.ext <;> ring

/-- The cosmological renormalization subgroup `T_ren = {(λ, ε) ∈ T | λ = ε²}`. -/
def cosmoRenormSubgroup : Subgroup CosmoSimilarityGroup where
  carrier := { g : CosmoSimilarityGroup | g.1 = g.2 * g.2 }
  one_mem' := (mul_one (1 : PosReal)).symm
  mul_mem' {a b} ha hb := by
    change a.1 * b.1 = (a.2 * b.2) * (a.2 * b.2)
    change a.1 = a.2 * a.2 at ha
    change b.1 = b.2 * b.2 at hb
    rw [ha, hb]; ac_rfl
  inv_mem' {a} ha := by
    change a.1⁻¹ = a.2⁻¹ * a.2⁻¹
    change a.1 = a.2 * a.2 at ha
    rw [ha, mul_inv]

@[simp]
theorem mem_cosmoRenormSubgroup_iff (g : CosmoSimilarityGroup) :
    g ∈ cosmoRenormSubgroup ↔ g.1 = g.2 * g.2 :=
  Iff.rfl

/-- Multiplicative isomorphism `PosReal ≃* cosmoRenormSubgroup` given by `ε ↦ (ε², ε)`. -/
noncomputable def cosmoRenormEquiv : PosReal ≃* cosmoRenormSubgroup where
  toFun ε := ⟨(ε * ε, ε), rfl⟩
  invFun g := g.1.2
  left_inv _ := rfl
  right_inv g := Subtype.ext (Prod.ext g.2.symm rfl)
  map_mul' a b := Subtype.ext <| Prod.ext (by
    change (a * b) * (a * b) = (a * a) * (b * b); ac_rfl) rfl

/-- Parameter action of `T_ren`: `ρ_ren^par(ε)(M₀, Φ) = (ε M₀, Φ_ε)`. -/
noncomputable def rhoRenPar (ε : PosReal) (p : CosmoPar) : CosmoPar :=
  rhoPar (ε * ε, ε) p

theorem rhoRenPar_eq (ε : PosReal) (p : CosmoPar) :
    rhoRenPar ε p = (ε * p.1, scalePot ε p.2) := by
  apply Prod.ext
  · rw [rhoRenPar, rhoPar_fst]
    exact Units.ext <| NNReal.coe_injective <| by
      rw [posReal_mul_val, posReal_mul_val, posRealSqrt_val, posReal_mul_val,
        Real.sqrt_mul_self (posReal_pos ε).le]
  · apply Subtype.ext; ext x
    rw [rhoRenPar, rhoPar_snd_apply, scalePot_apply]
    change (((ε.1 : ℝ) * (ε.1 : ℝ)) / (ε.1 : ℝ) ^ 2) *
        p.2.1 (x / Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ))) = p.2.1 (x / (ε.1 : ℝ))
    rw [Real.sqrt_mul_self (posReal_pos ε).le]
    field_simp [(posReal_pos ε).ne']

@[simp]
theorem rhoRenPar_one (p : CosmoPar) : rhoRenPar 1 p = p := by
  rw [rhoRenPar_eq, one_mul, scalePot_one]

theorem rhoRenPar_mul (ε₁ ε₂ : PosReal) (p : CosmoPar) :
    rhoRenPar (ε₁ * ε₂) p = rhoRenPar ε₁ (rhoRenPar ε₂ p) := by
  rw [rhoRenPar_eq, rhoRenPar_eq, rhoRenPar_eq, mul_assoc, scalePot_mul]

/-- Curve action of `T_ren`: `ρ_ren^0(ε)(φ) = ε φ_ε`. -/
noncomputable def rhoRenCurve (ε : PosReal) (γ : SmoothCurve) : SmoothCurve :=
  rhoCurve (ε * ε, ε) γ

@[simp]
theorem rhoRenCurve_interval (ε : PosReal) (γ : SmoothCurve) :
    (rhoRenCurve ε γ).interval = (fun s ↦ (ε.1 : ℝ) * s) '' γ.interval := by
  rw [rhoRenCurve, rhoCurve_interval]

theorem rhoRenCurve_apply (ε : PosReal) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (rhoRenCurve ε γ).interval) :
    rhoRenCurve ε γ t = (ε.1 : ℝ) * γ (t / (ε.1 : ℝ)) := by
  rw [rhoRenCurve, rhoCurve_apply _ γ ht]
  change Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ)) * γ (t / (ε.1 : ℝ)) = (ε.1 : ℝ) * γ (t / (ε.1 : ℝ))
  rw [Real.sqrt_mul_self (posReal_pos ε).le]

@[simp]
theorem rhoRenCurve_one (γ : SmoothCurve) : rhoRenCurve 1 γ = γ := by
  rw [rhoRenCurve, one_mul]; exact rhoCurve_one γ

theorem rhoRenCurve_mul (ε₁ ε₂ : PosReal) (γ : SmoothCurve) :
    rhoRenCurve (ε₁ * ε₂) γ = rhoRenCurve ε₁ (rhoRenCurve ε₂ γ) := by
  rw [rhoRenCurve, rhoRenCurve, rhoRenCurve, ← rhoCurve_mul]
  congr 1
  exact Prod.ext (by change (ε₁ * ε₂) * (ε₁ * ε₂) = (ε₁ * ε₁) * (ε₂ * ε₂); ac_rfl) rfl

/-- Phase space action of `T_ren`: `ρ̂_ren^0(ε)(x, v) = (ε x, v)`. -/
noncomputable def hatRhoRen0 (ε : PosReal) (q : ℝ × ℝ) : ℝ × ℝ :=
  hatRho0 (ε * ε, ε) q

@[simp]
theorem hatRhoRen0_apply (ε : PosReal) (x v : ℝ) :
    hatRhoRen0 ε (x, v) = ((ε.1 : ℝ) * x, v) := by
  rw [hatRhoRen0, hatRho0_apply]
  change (Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ)) * x,
      (Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ)) / (ε.1 : ℝ)) * v) = ((ε.1 : ℝ) * x, v)
  rw [Real.sqrt_mul_self (posReal_pos ε).le, div_self (posReal_pos ε).ne', one_mul]

@[simp]
theorem hatRhoRen0_one (q : ℝ × ℝ) : hatRhoRen0 1 q = q := by
  rcases q with ⟨x, v⟩
  rw [hatRhoRen0_apply, posReal_one_val, one_mul]

theorem hatRhoRen0_mul (ε₁ ε₂ : PosReal) (q : ℝ × ℝ) :
    hatRhoRen0 (ε₁ * ε₂) q = hatRhoRen0 ε₁ (hatRhoRen0 ε₂ q) := by
  rcases q with ⟨x, v⟩
  rw [hatRhoRen0_apply, hatRhoRen0_apply, hatRhoRen0_apply, posReal_mul_val, mul_assoc]

theorem rhoRen_isCosmoCurve_iff (ε : PosReal) (p : CosmoPar) (γ : SmoothCurve) :
    IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ ↔
      IsCosmoCurve ((rhoRenPar ε p).1.1 : ℝ) (rhoRenPar ε p).2.1
        (rhoRenCurve ε γ).interval (rhoRenCurve ε γ) :=
  prop_sim (ε * ε, ε) p γ

theorem rhoRen_eliminate_M0 (p : CosmoPar) (γ : SmoothCurve) :
    rhoRenPar p.1⁻¹ p = (1, scalePot p.1⁻¹ p.2) ∧
      (IsCosmoCurve (p.1.1 : ℝ) p.2.1 γ.interval γ ↔
        IsCosmoCurve 1 (scalePot p.1⁻¹ p.2).1
          (rhoRenCurve p.1⁻¹ γ).interval (rhoRenCurve p.1⁻¹ γ)) := by
  have hp : rhoRenPar p.1⁻¹ p = (1, scalePot p.1⁻¹ p.2) := by
    rw [rhoRenPar_eq, inv_mul_cancel]
  refine ⟨hp, ?_⟩
  have h := rhoRen_isCosmoCurve_iff p.1⁻¹ p γ
  rwa [hp, posReal_one_val] at h

/-! ### 6. Hamilton–Jacobi similarities and deformed Hamilton–Jacobi identities -/

theorem hjFnOfSpeed_scale (g : CosmoSimilarityGroup) (p : CosmoPar) (v : ℝ → ℝ) (x : ℝ) :
    hjFnOfSpeed ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1
        (fun y ↦ (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * v (y / Real.sqrt (g.1.1 : ℝ))) x =
      (g.2.1 : ℝ)⁻¹ * hjFnOfSpeed (p.1.1 : ℝ) p.2.1 v (x / Real.sqrt (g.1.1 : ℝ)) := by
  rw [hjFnOfSpeed_apply, hjFnOfSpeed_apply]
  have h := rescaledHubble_rhoPar g p (x / Real.sqrt (g.1.1 : ℝ)) (v (x / Real.sqrt (g.1.1 : ℝ)))
  rw [hatRho0_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'] at h
  exact h

theorem derivWithin_hjScaleAction (g : CosmoSimilarityGroup) (H : SmoothCurve) {x : ℝ}
    (hx : x ∈ (hjScaleAction g H).interval) :
    derivWithin (hjScaleAction g H) (hjScaleAction g H).interval x =
      ((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) *
        derivWithin H H.interval (x / Real.sqrt (g.1.1 : ℝ)) := by
  have hsqrt : Real.sqrt (g.1.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'
  have hfg : ∀ s ∈ H.interval,
      hjScaleAction g H (Real.sqrt (g.1.1 : ℝ) * s) = (g.2.1 : ℝ)⁻¹ * H s := by
    intro s hs
    have hmem : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
      rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
    rw [hjScaleAction_apply g H hmem, mul_div_cancel_left₀ _ hsqrt]
  rw [hjScaleAction_interval] at hx ⊢
  have h := iteratedDerivWithin_scaled_div hsqrt hfg 1 hx
  simpa [iteratedDerivWithin_one, div_eq_mul_inv] using h

private theorem hjScale_sqrt_add (g : CosmoSimilarityGroup) (p : CosmoPar)
    (H : SmoothCurve) (s : ℝ) :
    Real.sqrt (((rhoPar g p).1.1 : ℝ) ^ 2 *
        (((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) * derivWithin H H.interval s) ^ 2 +
      2 * (rhoPar g p).2.1 (Real.sqrt (g.1.1 : ℝ) * s) / ((rhoPar g p).1.1 : ℝ) ^ 2) =
      (g.2.1 : ℝ)⁻¹ * Real.sqrt ((p.1.1 : ℝ) ^ 2 *
        derivWithin H H.interval s ^ 2 + 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  rw [rhoPar_fst, posReal_mul_val, posRealSqrt_val, rhoPar_snd_apply,
    mul_div_cancel_left₀ _ hsqrt_pos.ne']
  have hinner :
      (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ)) ^ 2 *
          (((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) * derivWithin H H.interval s) ^ 2 +
        2 * (((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 s) /
          (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ)) ^ 2 =
      (g.2.1 : ℝ)⁻¹ ^ 2 *
        ((p.1.1 : ℝ) ^ 2 * derivWithin H H.interval s ^ 2 + 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2) := by
    have hsq : Real.sqrt (g.1.1 : ℝ) ^ 2 = (g.1.1 : ℝ) := Real.sq_sqrt (posReal_pos g.1).le
    field_simp [hsqrt_pos.ne', (posReal_pos g.2).ne', (posReal_pos p.1).ne']
    rw [hsq]; ring
  rw [hinner, Real.sqrt_mul (sq_nonneg (g.2.1 : ℝ)⁻¹),
    Real.sqrt_sq (inv_pos.mpr (posReal_pos g.2)).le]

private theorem hjScale_sqrt_sub (g : CosmoSimilarityGroup) (p : CosmoPar)
    (H : SmoothCurve) (s : ℝ) :
    Real.sqrt (((g.2.1 : ℝ)⁻¹ * H s) ^ 2 -
        2 * (rhoPar g p).2.1 (Real.sqrt (g.1.1 : ℝ) * s) / ((rhoPar g p).1.1 : ℝ) ^ 2) =
      (g.2.1 : ℝ)⁻¹ * Real.sqrt (H s ^ 2 - 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  rw [rhoPar_fst, posReal_mul_val, posRealSqrt_val, rhoPar_snd_apply,
    mul_div_cancel_left₀ _ hsqrt_pos.ne']
  have hrad :
      ((g.2.1 : ℝ)⁻¹ * H s) ^ 2 -
          2 * (((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 s) /
            (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ)) ^ 2 =
        (g.2.1 : ℝ)⁻¹ ^ 2 * (H s ^ 2 - 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2) := by
    have hsq : Real.sqrt (g.1.1 : ℝ) ^ 2 = (g.1.1 : ℝ) := Real.sq_sqrt (posReal_pos g.1).le
    field_simp [hsqrt_pos.ne', (posReal_pos g.2).ne', (posReal_pos p.1).ne']
    rw [hsq]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg (g.2.1 : ℝ)⁻¹),
    Real.sqrt_sq (inv_pos.mpr (posReal_pos g.2)).le]

/-- Similarity invariance of Hamilton–Jacobi functions (`prop:HJsim`). -/
theorem prop_hjSim (g : CosmoSimilarityGroup) (p : CosmoPar) (H : SmoothCurve) :
    IsHJFunction (p.1.1 : ℝ) p.2.1 H.interval H ↔
      IsHJFunction ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1
        (hjScaleAction g H).interval (hjScaleAction g H) := by
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hC1 : ContDiffOn ℝ 1 H H.interval := H.smooth.of_le (by simp)
  have hC1' : ContDiffOn ℝ 1 (hjScaleAction g H) (hjScaleAction g H).interval :=
    (hjScaleAction g H).smooth.of_le (by simp)
  rw [isHJFunction_def, isHJFunction_def]
  constructor
  · rintro ⟨_, _, hpos, heq⟩
    refine ⟨(hjScaleAction g H).nondeg, hC1', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx' := hx; rw [hjScaleAction_interval] at hx'
      rcases hx' with ⟨s, hs, rfl⟩
      rw [hjScaleAction_apply g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne']
      exact mul_pos (inv_pos.mpr (posReal_pos g.2)) (hpos s hs)
    · have hx' := hx; rw [hjScaleAction_interval] at hx'
      rcases hx' with ⟨s, hs, rfl⟩
      rw [hjScaleAction_apply g H hx, derivWithin_hjScaleAction g H hx,
        mul_div_cancel_left₀ _ hsqrt_pos.ne', hjScale_sqrt_add, heq s hs]
  · rintro ⟨_, _, hpos, heq⟩
    refine ⟨H.nondeg, hC1, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hx : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
        rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
      have hxs := hpos (Real.sqrt (g.1.1 : ℝ) * s) hx
      rw [hjScaleAction_apply g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne'] at hxs
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr (posReal_pos g.2))).mp hxs
    · have hx : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
        rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
      have hxs := heq (Real.sqrt (g.1.1 : ℝ) * s) hx
      rw [hjScaleAction_apply g H hx, derivWithin_hjScaleAction g H hx,
        mul_div_cancel_left₀ _ hsqrt_pos.ne', hjScale_sqrt_add] at hxs
      exact mul_left_cancel₀ (inv_pos.mpr (posReal_pos g.2)).ne' hxs

/-- Similarity invariance of regular Hamilton–Jacobi functions. -/
theorem prop_hjSim_regular (g : CosmoSimilarityGroup) (p : CosmoPar) (H : SmoothCurve) :
    IsRegularHJFunction (p.1.1 : ℝ) p.2.1 H.interval H ↔
      IsRegularHJFunction ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1
        (hjScaleAction g H).interval (hjScaleAction g H) := by
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hc : (g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ) ≠ 0 :=
    (div_pos (inv_pos.mpr (posReal_pos g.2)) hsqrt_pos).ne'
  rw [isRegularHJFunction_def, isRegularHJFunction_def, prop_hjSim g p H]
  apply and_congr_right; intro _
  constructor
  · intro hne x hx
    have hx' := hx; rw [hjScaleAction_interval] at hx'
    rcases hx' with ⟨s, hs, rfl⟩
    rw [derivWithin_hjScaleAction g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne']
    exact mul_ne_zero hc (hne s hs)
  · intro hne s hs
    have hx : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
      rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
    have h := hne (Real.sqrt (g.1.1 : ℝ) * s) hx
    rw [derivWithin_hjScaleAction g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne'] at h
    exact (mul_ne_zero_iff.mp h).2

/-- Similarity invariance of signed Hamilton–Jacobi functions, preserving signature `ξ`. -/
theorem prop_hjSim_signed (g : CosmoSimilarityGroup) (p : CosmoPar) (ξ : ℝ)
    (H : SmoothCurve) :
    IsSignedHJFunction (p.1.1 : ℝ) p.2.1 ξ H.interval H ↔
      IsSignedHJFunction ((rhoPar g p).1.1 : ℝ) (rhoPar g p).2.1 ξ
        (hjScaleAction g H).interval (hjScaleAction g H) := by
  have hsqrt_pos : 0 < Real.sqrt (g.1.1 : ℝ) := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hc : (g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ) ≠ 0 :=
    (div_pos (inv_pos.mpr (posReal_pos g.2)) hsqrt_pos).ne'
  have hC1 : ContDiffOn ℝ 1 H H.interval := H.smooth.of_le (by simp)
  have hC1' : ContDiffOn ℝ 1 (hjScaleAction g H) (hjScaleAction g H).interval :=
    (hjScaleAction g H).smooth.of_le (by simp)
  rw [isSignedHJFunction_def, isSignedHJFunction_def]
  constructor
  · rintro ⟨hξ, _, _, hpos, heq⟩
    refine ⟨hξ, (hjScaleAction g H).nondeg, hC1', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx' := hx; rw [hjScaleAction_interval] at hx'
      rcases hx' with ⟨s, hs, rfl⟩
      rw [hjScaleAction_apply g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne']
      exact mul_pos (inv_pos.mpr (posReal_pos g.2)) (hpos s hs)
    · have hx' := hx; rw [hjScaleAction_interval] at hx'
      rcases hx' with ⟨s, hs, rfl⟩
      rw [derivWithin_hjScaleAction g H hx, hjScaleAction_apply g H hx,
        mul_div_cancel_left₀ _ hsqrt_pos.ne', hjScale_sqrt_sub, heq s hs,
        rhoPar_fst, posReal_mul_val, posRealSqrt_val]
      ring
  · rintro ⟨hξ, _, _, hpos, heq⟩
    refine ⟨hξ, H.nondeg, hC1, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hx : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
        rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
      have hxs := hpos (Real.sqrt (g.1.1 : ℝ) * s) hx
      rw [hjScaleAction_apply g H hx, mul_div_cancel_left₀ _ hsqrt_pos.ne'] at hxs
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr (posReal_pos g.2))).mp hxs
    · have hx : Real.sqrt (g.1.1 : ℝ) * s ∈ (hjScaleAction g H).interval := by
        rw [hjScaleAction_interval]; exact ⟨s, hs, rfl⟩
      have hxs := heq (Real.sqrt (g.1.1 : ℝ) * s) hx
      rw [derivWithin_hjScaleAction g H hx, hjScaleAction_apply g H hx,
        mul_div_cancel_left₀ _ hsqrt_pos.ne', hjScale_sqrt_sub,
        rhoPar_fst, posReal_mul_val, posRealSqrt_val] at hxs
      have hxs' :
          ((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) * derivWithin H H.interval s =
            ((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) *
              ((ξ / (p.1.1 : ℝ)) * Real.sqrt (H s ^ 2 - 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2)) := by
        calc
          ((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) * derivWithin H H.interval s
            = (ξ / (Real.sqrt (g.1.1 : ℝ) * (p.1.1 : ℝ))) *
                ((g.2.1 : ℝ)⁻¹ * Real.sqrt (H s ^ 2 - 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2)) := hxs
          _ = ((g.2.1 : ℝ)⁻¹ / Real.sqrt (g.1.1 : ℝ)) *
                ((ξ / (p.1.1 : ℝ)) *
                  Real.sqrt (H s ^ 2 - 2 * p.2.1 s / (p.1.1 : ℝ) ^ 2)) := by ring
      exact mul_left_cancel₀ hc hxs'

/-- Hamilton–Jacobi RG scaling action `r_ren^0(ε)(H) = ε⁻¹ H_ε`. -/
noncomputable def hjRenScaleAction (ε : PosReal) (H : SmoothCurve) : SmoothCurve :=
  hjScaleAction (ε * ε, ε) H

@[simp]
theorem hjRenScaleAction_interval (ε : PosReal) (H : SmoothCurve) :
    (hjRenScaleAction ε H).interval = (fun s ↦ (ε.1 : ℝ) * s) '' H.interval := by
  rw [hjRenScaleAction, hjScaleAction_interval]
  congr 1; ext s
  rw [posReal_mul_val, Real.sqrt_mul_self (posReal_pos ε).le]

theorem hjRenScaleAction_apply (ε : PosReal) (H : SmoothCurve) {x : ℝ}
    (hx : x ∈ (hjRenScaleAction ε H).interval) :
    hjRenScaleAction ε H x = (ε.1 : ℝ)⁻¹ * H (x / (ε.1 : ℝ)) := by
  rw [hjRenScaleAction, hjScaleAction_apply _ H hx]
  change (ε.1 : ℝ)⁻¹ * H (x / Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ))) = (ε.1 : ℝ)⁻¹ * H (x / (ε.1 : ℝ))
  rw [Real.sqrt_mul_self (posReal_pos ε).le]

@[simp]
theorem hjRenScaleAction_one (H : SmoothCurve) : hjRenScaleAction 1 H = H := by
  rw [hjRenScaleAction, one_mul]; exact hjScaleAction_one H

theorem hjRenScaleAction_mul (ε₁ ε₂ : PosReal) (H : SmoothCurve) :
    hjRenScaleAction (ε₁ * ε₂) H = hjRenScaleAction ε₁ (hjRenScaleAction ε₂ H) := by
  rw [hjRenScaleAction, hjRenScaleAction, hjRenScaleAction, ← hjScaleAction_mul]
  congr 1
  exact Prod.ext (by change (ε₁ * ε₂) * (ε₁ * ε₂) = (ε₁ * ε₁) * (ε₂ * ε₂); ac_rfl) rfl

theorem hjRen_isHJFunction_iff (ε : PosReal) (p : CosmoPar) (H : SmoothCurve) :
    IsHJFunction (p.1.1 : ℝ) p.2.1 H.interval H ↔
      IsHJFunction ((rhoRenPar ε p).1.1 : ℝ) (rhoRenPar ε p).2.1
        (hjRenScaleAction ε H).interval (hjRenScaleAction ε H) :=
  prop_hjSim (ε * ε, ε) p H

theorem hjRen_isRegularHJFunction_iff (ε : PosReal) (p : CosmoPar) (H : SmoothCurve) :
    IsRegularHJFunction (p.1.1 : ℝ) p.2.1 H.interval H ↔
      IsRegularHJFunction ((rhoRenPar ε p).1.1 : ℝ) (rhoRenPar ε p).2.1
        (hjRenScaleAction ε H).interval (hjRenScaleAction ε H) :=
  prop_hjSim_regular (ε * ε, ε) p H

theorem hjRen_isSignedHJFunction_iff (ε : PosReal) (p : CosmoPar) (ξ : ℝ)
    (H : SmoothCurve) :
    IsSignedHJFunction (p.1.1 : ℝ) p.2.1 ξ H.interval H ↔
      IsSignedHJFunction ((rhoRenPar ε p).1.1 : ℝ) (rhoRenPar ε p).2.1 ξ
        (hjRenScaleAction ε H).interval (hjRenScaleAction ε H) :=
  prop_hjSim_signed (ε * ε, ε) p ξ H

theorem isDeformedHJFunction_iff_isHJFunction_rescaled {ε M₀ : ℝ} (hε : 0 < ε) (hM₀ : 0 < M₀)
    (Φ : ℝ → ℝ) (J : Set ℝ) (u : ℝ → ℝ) :
    IsDeformedHJFunction ε M₀ Φ J u ↔
      IsHJFunction (ε * M₀) Φ J (fun x ↦ ε⁻¹ * u x) := by
  rw [isDeformedHJFunction_def, isHJFunction_def]
  constructor
  · rintro ⟨hJ, hu, hpos, heq⟩
    refine ⟨hJ, contDiffOn_const.mul hu, fun x hx ↦ mul_pos (inv_pos.mpr hε) (hpos x hx), ?_⟩
    intro x hx
    rw [derivWithin_const_mul_field]
    have hrad :
        (ε * M₀) ^ 2 * (ε⁻¹ * derivWithin u J x) ^ 2 + 2 * Φ x / (ε * M₀) ^ 2 =
          ε⁻¹ ^ 2 * (ε ^ 2 * M₀ ^ 2 * derivWithin u J x ^ 2 + 2 * Φ x / M₀ ^ 2) := by
      field_simp [hε.ne', hM₀.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg ε⁻¹), Real.sqrt_sq (inv_pos.mpr hε).le, heq x hx]
  · rintro ⟨hJ, hH, hpos, heq⟩
    have hu : ContDiffOn ℝ 1 u J := by
      refine ((contDiffOn_const (c := ε)).mul hH).congr fun x _ ↦ ?_
      change u x = ε * (ε⁻¹ * u x)
      field_simp [hε.ne']
    refine ⟨hJ, hu, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (mul_pos_iff_of_pos_left (inv_pos.mpr hε)).mp (hpos x hx)
    · have hxs := heq x hx
      rw [derivWithin_const_mul_field] at hxs
      have hrad :
          (ε * M₀) ^ 2 * (ε⁻¹ * derivWithin u J x) ^ 2 + 2 * Φ x / (ε * M₀) ^ 2 =
            ε⁻¹ ^ 2 * (ε ^ 2 * M₀ ^ 2 * derivWithin u J x ^ 2 + 2 * Φ x / M₀ ^ 2) := by
        field_simp [hε.ne', hM₀.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg ε⁻¹), Real.sqrt_sq (inv_pos.mpr hε).le] at hxs
      exact mul_left_cancel₀ (inv_pos.mpr hε).ne' hxs

/-- Equivalence between families of `ε`-deformed Hamilton–Jacobi functions for `M₀ ∈ (0, μ)` and
families of Hamilton–Jacobi functions `H^{(M₀)} = ε⁻¹ u^{(M₀ / ε)}` for `M₀ ∈ (0, ε μ)`
(`prop:hatHJepsilon`). -/
theorem prop_hatHJepsilon {ε : ℝ} (hε : 0 < ε) (μ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    (∀ M₀ ∈ Set.Ioo 0 μ, IsDeformedHJFunction ε M₀ Φ J (u M₀)) ↔
      (∀ M₀ ∈ Set.Ioo 0 (ε * μ), IsHJFunction M₀ Φ J (fun x ↦ ε⁻¹ * u (M₀ / ε) x)) := by
  constructor
  · intro h M₀ hM₀
    have hm : M₀ / ε ∈ Set.Ioo 0 μ :=
      ⟨div_pos hM₀.1 hε, (div_lt_iff₀ hε).mpr (by linarith [hM₀.2])⟩
    have hdef :=
      (isDeformedHJFunction_iff_isHJFunction_rescaled hε hm.1 Φ J (u (M₀ / ε))).mp (h _ hm)
    rwa [mul_div_cancel₀ M₀ hε.ne'] at hdef
  · intro h M₀ hM₀
    have hm : ε * M₀ ∈ Set.Ioo 0 (ε * μ) :=
      ⟨mul_pos hε hM₀.1, mul_lt_mul_of_pos_left hM₀.2 hε⟩
    have hhj := h (ε * M₀) hm
    rw [mul_div_cancel_left₀ M₀ hε.ne'] at hhj
    exact (isDeformedHJFunction_iff_isHJFunction_rescaled hε hM₀.1 Φ J (u M₀)).mpr hhj

/-- First part of `prop:HJepsilon`: the `ε`-deformed HJ equation of `(M₀, Φ)` coincides with
the HJ equation of `(ε M₀, ε² Φ)`. -/
theorem prop_hjEpsilon_a {ε M₀ : ℝ} (hε : 0 < ε) (hM₀ : 0 < M₀) (Φ : ℝ → ℝ) (J : Set ℝ)
    (u : ℝ → ℝ) :
    IsDeformedHJFunction ε M₀ Φ J u ↔
      IsHJFunction (ε * M₀) (fun x ↦ ε ^ 2 * Φ x) J u := by
  rw [isDeformedHJFunction_def, isHJFunction_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  apply forall₂_congr; intro x _
  have hmul :
      ε ^ 2 * M₀ ^ 2 * derivWithin u J x ^ 2 + 2 * Φ x / M₀ ^ 2 =
        (ε * M₀) ^ 2 * derivWithin u J x ^ 2 + 2 * (ε ^ 2 * Φ x) / (ε * M₀) ^ 2 := by
    field_simp [hε.ne', hM₀.ne']
  rw [hmul]

theorem rhoPar_sq_one (ε : PosReal) (p : CosmoPar) :
    rhoPar (ε * ε, 1) p =
      (ε * p.1, ⟨fun x ↦ (ε.1 : ℝ) ^ 2 * (scalePot ε p.2).1 x,
        (isSmoothPosPotential_def _).mpr
          ⟨ContDiff.mul contDiff_const (scalePot ε p.2).2.contDiff,
          fun x ↦ mul_pos (sq_pos_of_pos (posReal_pos ε)) ((scalePot ε p.2).2.pos x)⟩⟩) := by
  apply Prod.ext
  · rw [rhoPar_fst]
    exact Units.ext <| NNReal.coe_injective <| by
      rw [posReal_mul_val, posRealSqrt_val, posReal_mul_val, posReal_mul_val,
        Real.sqrt_mul_self (posReal_pos ε).le]
  · apply Subtype.ext; ext x
    rw [rhoPar_snd_apply]
    dsimp only
    rw [scalePot_apply]
    change (((ε.1 : ℝ) * (ε.1 : ℝ)) / ((1 : PosReal).1 : ℝ) ^ 2) *
        p.2.1 (x / Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ))) =
      (ε.1 : ℝ) ^ 2 * p.2.1 (x / (ε.1 : ℝ))
    rw [posReal_one_val, one_pow, div_one, Real.sqrt_mul_self (posReal_pos ε).le, sq]

theorem hjScaleAction_sq_one (ε : PosReal) (H : SmoothCurve) :
    hjScaleAction (ε * ε, 1) H = scaleTransform ε H := by
  have hint : (hjScaleAction (ε * ε, 1) H).interval = (scaleTransform ε H).interval := by
    rw [hjScaleAction_interval, scaleTransform_interval]
    congr 1; ext s
    rw [posReal_mul_val, Real.sqrt_mul_self (posReal_pos ε).le]
  apply SmoothCurve.ext hint; ext x
  classical
  by_cases hx : x ∈ (hjScaleAction (ε * ε, 1) H).interval
  · have hx' : x ∈ (scaleTransform ε H).interval := hint ▸ hx
    rw [hjScaleAction_apply _ H hx, scaleTransform_apply ε H hx']
    change ((1 : PosReal).1 : ℝ)⁻¹ * H (x / Real.sqrt ((ε.1 : ℝ) * (ε.1 : ℝ))) = H (x / (ε.1 : ℝ))
    rw [posReal_one_val, inv_one, one_mul, Real.sqrt_mul_self (posReal_pos ε).le]
  · have hx' : x ∉ (scaleTransform ε H).interval := hint ▸ hx
    rw [(hjScaleAction (ε * ε, 1) H).eq_zero_off x hx, (scaleTransform ε H).eq_zero_off x hx']

/-- Second part of `prop:HJepsilon`: `H` is an HJ function of `(M₀, Φ)` iff `H_ε` is an
`ε`-deformed HJ function of `(M₀, Φ_ε)`. -/
theorem prop_hjEpsilon_b (ε M₀ : PosReal) (Φ : SmoothPosPotential) (H : SmoothCurve) :
    IsHJFunction (M₀.1 : ℝ) Φ.1 H.interval H ↔
      IsDeformedHJFunction (ε.1 : ℝ) (M₀.1 : ℝ) (scalePot ε Φ).1
        (scaleTransform ε H).interval (scaleTransform ε H) := by
  have hsim := prop_hjSim (ε * ε, 1) (M₀, Φ) H
  rw [rhoPar_sq_one, hjScaleAction_sq_one] at hsim
  have ha := prop_hjEpsilon_a (posReal_pos ε) (posReal_pos M₀) (scalePot ε Φ).1
    (scaleTransform ε H).interval (scaleTransform ε H)
  exact hsim.trans ha.symm

/-- Recovery formula (`rem:fHrec`): `H = u_{1/ε}` solves the HJ equation of `(M₀, Φ_{1/ε})` iff
`u` solves the `ε`-deformed HJ equation of `(M₀, Φ)`. -/
theorem rem_fHrec (ε M₀ : PosReal) (Φ : SmoothPosPotential) (u : SmoothCurve) :
    IsDeformedHJFunction (ε.1 : ℝ) (M₀.1 : ℝ) Φ.1 u.interval u ↔
      IsHJFunction (M₀.1 : ℝ) (scalePot ε⁻¹ Φ).1
        (scaleTransform ε⁻¹ u).interval (scaleTransform ε⁻¹ u) := by
  have h := prop_hjEpsilon_b ε M₀ (scalePot ε⁻¹ Φ) (scaleTransform ε⁻¹ u)
  have hΦ : scalePot ε (scalePot ε⁻¹ Φ) = Φ := by
    rw [← scalePot_mul, mul_inv_cancel, scalePot_one]
  have hu : scaleTransform ε (scaleTransform ε⁻¹ u) = u := by
    rw [← scaleTransform_mul, mul_inv_cancel, scaleTransform_one]
  rw [hΦ, hu] at h
  exact h.symm

theorem rem_fHrec_scalePot (ε M₀ : PosReal) (Φ : SmoothPosPotential) (u : SmoothCurve) :
    IsDeformedHJFunction (ε.1 : ℝ) (M₀.1 : ℝ) (scalePot ε Φ).1 u.interval u ↔
      IsHJFunction (M₀.1 : ℝ) Φ.1 (scaleTransform ε⁻¹ u).interval (scaleTransform ε⁻¹ u) := by
  have h := rem_fHrec ε M₀ (scalePot ε Φ) u
  have hΦ : scalePot ε⁻¹ (scalePot ε Φ) = Φ := by
    rw [← scalePot_mul, inv_mul_cancel, scalePot_one]
  rwa [hΦ] at h

end Papers.arxiv_2211_10610
