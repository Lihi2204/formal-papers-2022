module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.Classification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Joint Non-Vacuity Witnesses for Enneper Surfaces and Quadrics

Explicit non-parabolic surfaces of revolution witnessing `S.IsValid`,
`IsCoordFiniteTypeIII S.sign S.param S.normal S.domain`, and the Enneper (`IsEnneperSecondKind`
via `typeIII` and `typeIIIGen`, `IsEnneperThirdKind`) and quadric (`IsOnPseudosphere`,
`IsOnHyperbolicSpace`) branches of `classification_coordFiniteTypeIII`, proved under standard Lean
axioms.

## Main declarations

- `enneperSecondKind_typeIII_witness`, `enneperSecondKind_typeIIIGen_witness`,
  `enneperThirdKind_typeIII_witness`
- `pseudosphere_typeI_witness`, `hyperbolicSpace_typeII_witness`
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma J01_nonempty : (Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private lemma typeIII_cubic_nonParabolic_minimal {k : ℝ → ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo (1 : ℝ) 2))
    (hk' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv k s = σ * (3 * s ^ 2))
    (hk'' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv (deriv k) s = σ * (6 * s)) :
    IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) ∧
      IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 : ℝ) 2) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) y ∧
        IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIINormal k) y ∧
        gaussCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) y ≠ 0 ∧
        meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 : ℝ) 2 := hy.1
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hdk' : deriv k s = σ * (3 * s ^ 2) := hk' s hs
    have hdk'' : deriv (deriv k) s = σ * (6 * s) := hk'' s hs
    have hdk'0 : deriv k s ≠ 0 := by
      rw [hdk']
      exact mul_ne_zero hσ0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
    have hσk' : 0 < σ * deriv k s := by
      rw [hdk', show σ * (σ * (3 * s ^ 2)) = σ ^ 2 * (3 * s ^ 2) by ring, hσ2, one_mul]
      have : (0 : ℝ) < s := by linarith [hs.1]
      positivity
    rw [← fin2_eta y]
    have hI := typeIIIParam_firstFundForm hk hs (y 1)
    have hnd : IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hdk'0)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
    have hunit := typeIIIParam_isUnitNormalAt hk hs hdk'0 (y 1)
    have hcurv := typeIIIParam_curvatures hσ hk hs hs0 hσk' (y 1)
    have hK0 : gaussCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, y 1] ≠ 0 := by
      rw [hcurv.1, hdk'']
      exact div_ne_zero (mul_ne_zero hσ0 (mul_ne_zero (by norm_num) hs0))
        (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (pow_ne_zero 2 hdk'0))
    have hH0 : meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, y 1] = 0 := by
      rw [hcurv.2, hdk', hdk'']
      have hnum : s * (σ * (6 * s)) - 2 * (σ * (3 * s ^ 2)) = 0 := by ring
      rw [hnum, zero_div]
    exact ⟨hnd, hunit, hK0, hH0⟩
  exact ⟨isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩,
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩⟩

/-! ### 1. Enneper Surface Witnesses (Kinds 2 and 3) -/

/-- Joint non-vacuity witness for the 2nd-kind Enneper branch (`Type III`). -/
theorem enneperSecondKind_typeIII_witness :
    let S := SurfaceOfRevolution.typeIII 1 2 (Set.Ioo 0 1) (fun s ↦ s ^ 3)
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsEnneperSecondKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeIII, SurfaceOfRevolution.sign_typeIII,
    SurfaceOfRevolution.param_typeIII, SurfaceOfRevolution.normal_typeIII,
    SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII]
  set k : ℝ → ℝ := fun s ↦ s ^ 3
  have hk : ContDiffOn ℝ 3 k (Set.Ioo (1 : ℝ) 2) := (contDiff_id.pow 3).contDiffOn
  have hk1 : ∀ t : ℝ, deriv k t = 3 * t ^ 2 := fun t ↦ (hasDerivAt_pow 3 t).deriv
  have hk2 : ∀ t : ℝ, deriv (deriv k) t = 6 * t := fun t ↦ by
    have hfun : deriv k = fun x ↦ 3 * x ^ 2 := funext hk1
    rw [hfun, ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).deriv]
    norm_num
    ring
  obtain ⟨hnp, hmin⟩ := typeIII_cubic_nonParabolic_minimal (Or.inl rfl) hk
    (fun s _ ↦ by rw [hk1 s]; ring) (fun s _ ↦ by rw [hk2 s]; ring)
  have hpos : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 < deriv k s := fun s hs ↦ by
    rw [hk1 s]
    have : (0 : ℝ) < s := by linarith [hs.1]
    positivity
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hk, hnp⟩, ?_, ?_⟩
  · exact typeIII_minimal_implies_coordFiniteTypeIII J01_nonempty hk hnp hmin
  · exact (typeIII_minimal_enneper_branches (by norm_num) J01_nonempty hk hnp hmin).1 hpos

/-- Joint non-vacuity witness for the 2nd-kind Enneper branch (`typeIIIGen`). -/
theorem enneperSecondKind_typeIIIGen_witness :
    let f : ℝ → ℝ := fun s ↦ s ^ 3 - s
    let g : ℝ → ℝ := fun s ↦ s ^ 3 + s
    let S := SurfaceOfRevolution.typeIIIGen 1 2 (Set.Ioo 0 1) f g (typeIIIGenNormal f g)
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsEnneperSecondKind S.ambientParam S.domain := by
  intro f g S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeIIIGen, SurfaceOfRevolution.sign_typeIIIGen,
    SurfaceOfRevolution.param_typeIIIGen, SurfaceOfRevolution.normal_typeIIIGen,
    SurfaceOfRevolution.ambientParam_typeIIIGen, SurfaceOfRevolution.domain_typeIIIGen]
  have hf03 : ContDiffOn ℝ 3 f (Set.Ioo (0 : ℝ) 3) :=
    ((contDiff_id.pow 3).sub contDiff_id).contDiffOn
  have hg03 : ContDiffOn ℝ 3 g (Set.Ioo (0 : ℝ) 3) :=
    ((contDiff_id.pow 3).add contDiff_id).contDiffOn
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioo (0 : ℝ) 3 :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf12 : ContDiffOn ℝ 3 f (Set.Ioo (1 : ℝ) 2) := hf03.mono hsub
  have hg12 : ContDiffOn ℝ 3 g (Set.Ioo (1 : ℝ) 2) := hg03.mono hsub
  have hfd : ∀ t : ℝ, deriv f t = 3 * t ^ 2 - 1 := fun t ↦
    ((hasDerivAt_pow 3 t).sub (hasDerivAt_id' t)).deriv
  have hgd : ∀ t : ℝ, deriv g t = 3 * t ^ 2 + 1 := fun t ↦
    ((hasDerivAt_pow 3 t).add (hasDerivAt_id' t)).deriv
  have hh0 : ∀ t ∈ Set.Ioo (0 : ℝ) 3, f t - g t ≠ 0 := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [show f t - g t = -2 * t by dsimp [f, g]; ring]
    exact mul_ne_zero (by norm_num) ht0
  have hp : ∀ t ∈ Set.Ioo (0 : ℝ) 3, deriv g t - deriv f t ≠ 0 := fun t _ ↦ by
    rw [hgd t, hfd t]; norm_num
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 3, deriv f t + deriv g t ≠ 0 := fun t ht ↦ by
    rw [hfd t, hgd t]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [show (3 * t ^ 2 - 1) + (3 * t ^ 2 + 1) = 6 * t ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0)
  have hdet03 : ∀ t ∈ Set.Ioo (0 : ℝ) 3, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 := fun t ht ↦ by
    rw [show deriv g t ^ 2 - deriv f t ^ 2 = (deriv g t - deriv f t) * (deriv f t + deriv g t) by
      ring]
    exact mul_ne_zero (hp t ht) (hq t ht)
  have hdet12 : ∀ t ∈ Set.Ioo (1 : ℝ) 2, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 :=
    fun t ht ↦ hdet03 t (hsub ht)
  have hNcont : ContinuousOn (typeIIIGenNormal f g) (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) :=
    continuousOn_typeIIIGenNormal hf12 hg12 hdet12 (Set.Ioo 0 1)
  have hNunit03 : ∀ y ∈ paramRect (Set.Ioo (0 : ℝ) 3) (Set.Ioo 0 1),
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) y := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    rw [← fin2_eta y]
    exact typeIIIGenParam_isUnitNormalAt hf03 hg03 hy.1 (hdet03 (y 0) hy.1) (y 1)
  set u := typeIIIGenReparamU f g
  set k := typeIIIGenReparamK f g 0 3
  have hu_eq : ∀ t : ℝ, typeIIIGenReparamU f g t = t := fun t ↦ by
    rw [typeIIIGenReparamU_def]; dsimp [f, g]; ring
  have hk_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 3, k r = r ^ 3 := fun r hr ↦ by
    have hcu := typeIIIGenReparamK_comp_U hf03 hg03 hp hr
    rw [hu_eq r] at hcu
    dsimp only [k]
    rw [hcu]; dsimp [f, g]; ring
  have hk12 : ContDiffOn ℝ 3 k (Set.Ioo (1 : ℝ) 2) := by
    have him := typeIIIGenReparam_image_Ioo hf03 hg03 hp (a' := 1) (b' := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hcont := him.2.2.1
    rw [hu_eq 1, hu_eq 2] at hcont
    norm_num at hcont
    exact hcont
  have hk_ev : ∀ s ∈ Set.Ioo (1 : ℝ) 2, k =ᶠ[nhds s] fun r : ℝ ↦ r ^ 3 := fun s hs ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds (hsub hs)] with r hr
    exact hk_eq r hr
  have hk' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv k s = 1 * (3 * s ^ 2) := fun s hs ↦ by
    rw [(hk_ev s hs).deriv_eq, (hasDerivAt_pow 3 s).deriv]
    norm_num
  have hk'' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv (deriv k) s = 1 * (6 * s) := fun s hs ↦ by
    have hev' : deriv k =ᶠ[nhds s] fun r : ℝ ↦ 3 * r ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      rw [hk' r hr, one_mul]
    rw [hev'.deriv_eq, ((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).deriv]
    norm_num
    ring
  obtain ⟨hnp_k, hmin_k⟩ := typeIII_cubic_nonParabolic_minimal (Or.inl rfl) hk12 hk' hk''
  have hmin_eq : min (typeIIIGenReparamU f g 1) (typeIIIGenReparamU f g 2) = 1 := by
    rw [hu_eq 1, hu_eq 2]; norm_num
  have hmax_eq : max (typeIIIGenReparamU f g 1) (typeIIIGenReparamU f g 2) = 2 := by
    rw [hu_eq 1, hu_eq 2]; norm_num
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    refine (typeIIIGen_isNonParabolicOn_iff hf03 hg03 hh0 hp hq
      (by norm_num) (by norm_num) (by norm_num) hNunit03).mpr ?_
    rw [hmin_eq, hmax_eq]
    exact hnp_k
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    refine (typeIIIGen_isMinimal_iff hf03 hg03 hh0 hp hq
      (by norm_num) (by norm_num) (by norm_num) hNunit03).mpr ?_
    rw [hmin_eq, hmax_eq]
    exact hmin_k
  have hpos_det : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 < deriv g s ^ 2 - deriv f s ^ 2 := fun s hs ↦ by
    rw [hgd s, hfd s]
    have hs_pos : (0 : ℝ) < s := by linarith [hs.1]
    rw [show (3 * s ^ 2 + 1) ^ 2 - (3 * s ^ 2 - 1) ^ 2 = 12 * s ^ 2 by ring]
    positivity
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf12, hg12, hNcont, hnp⟩, ?_, ?_⟩
  · exact typeIIIGen_minimal_implies_coordFiniteTypeIII (by norm_num) isOpen_Ioo hf12 hg12 hNcont
      hnp hmin
  · exact (typeIIIGen_minimal_enneper_branches (by norm_num) J01_nonempty hf12 hg12 hnp hmin).1
      hpos_det

/-- Joint non-vacuity witness for the 3rd-kind Enneper branch (`Type III`). -/
theorem enneperThirdKind_typeIII_witness :
    let S := SurfaceOfRevolution.typeIII 1 2 (Set.Ioo 0 1) (fun s ↦ -s ^ 3)
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsEnneperThirdKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeIII, SurfaceOfRevolution.sign_typeIII,
    SurfaceOfRevolution.param_typeIII, SurfaceOfRevolution.normal_typeIII,
    SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII]
  set k : ℝ → ℝ := fun s ↦ -s ^ 3
  have hk : ContDiffOn ℝ 3 k (Set.Ioo (1 : ℝ) 2) := (contDiff_id.pow 3).neg.contDiffOn
  have hk1 : ∀ t : ℝ, deriv k t = -3 * t ^ 2 := fun t ↦ by
    rw [show k = fun x ↦ -x ^ 3 from rfl, ((hasDerivAt_pow 3 t).fun_neg).deriv]
    norm_num
  have hk2 : ∀ t : ℝ, deriv (deriv k) t = -6 * t := fun t ↦ by
    have hfun : deriv k = fun x ↦ -3 * x ^ 2 := funext hk1
    rw [hfun, ((hasDerivAt_pow 2 t).const_mul (-3 : ℝ)).deriv]
    norm_num
    ring
  obtain ⟨hnp, hmin⟩ := typeIII_cubic_nonParabolic_minimal (Or.inr rfl) hk
    (fun s _ ↦ by rw [hk1 s]; ring) (fun s _ ↦ by rw [hk2 s]; ring)
  have hneg : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv k s < 0 := fun s hs ↦ by
    rw [hk1 s]
    have : (0 : ℝ) < s := by linarith [hs.1]
    nlinarith [sq_pos_of_pos this]
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hk, hnp⟩, ?_, ?_⟩
  · exact typeIII_minimal_implies_coordFiniteTypeIII J01_nonempty hk hnp hmin
  · exact (typeIII_minimal_enneper_branches (by norm_num) J01_nonempty hk hnp hmin).2.1 hneg

/-! ### 2. Quadric Witnesses (`S²₁(0, 1)` and `H²(0, 1)`) -/

/-- Joint non-vacuity witness for the pseudosphere `S²₁(0, 1)` branch (`Type I`). -/
theorem pseudosphere_typeI_witness :
    let S := SurfaceOfRevolution.typeI (1 / 4) (3 / 4) (Set.Ioo 0 1) Real.cos Real.sin
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain 1 := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeI, SurfaceOfRevolution.sign_typeI,
    SurfaceOfRevolution.param_typeI, SurfaceOfRevolution.normal_typeI,
    SurfaceOfRevolution.ambientParam_typeI, SurfaceOfRevolution.domain_typeI]
  have hf : ContDiffOn ℝ 3 Real.cos (Set.Ioo (1 / 4) (3 / 4)) := Real.contDiff_cos.contDiffOn
  have hg : ContDiffOn ℝ 3 Real.sin (Set.Ioo (1 / 4) (3 / 4)) := Real.contDiff_sin.contDiffOn
  have hf_deriv : ∀ s : ℝ, deriv Real.cos s = -Real.sin s := fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hg_deriv : ∀ s : ℝ, deriv Real.sin s = Real.cos s := fun s ↦ (Real.hasDerivAt_sin s).deriv
  have hunit : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      deriv Real.cos s ^ 2 + deriv Real.sin s ^ 2 = 1 := fun s _ ↦ by
    rw [hf_deriv s, hg_deriv s, neg_sq]
    exact Real.sin_sq_add_cos_sq s
  set φ : ℝ → ℝ := fun s ↦ Real.pi / 2 + s
  have hφ : ContDiffOn ℝ 2 φ (Set.Ioo (1 / 4) (3 / 4)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  have hf' : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv Real.cos s = Real.cos (φ s) := fun s _ ↦ by
    rw [hf_deriv s]
    simp [φ, Real.cos_add]
  have hg' : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv Real.sin s = Real.sin (φ s) := fun s _ ↦ by
    rw [hg_deriv s]
    simp [φ, Real.sin_add]
  have hφ_deriv : ∀ s : ℝ, deriv φ s = 1 := fun s ↦ by
    have hd := ((hasDerivAt_const s (Real.pi / 2)).fun_add (hasDerivAt_id' s)).deriv
    dsimp only [φ]
    rw [hd, zero_add]
  have hcos_pos : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < Real.cos s := fun s hs ↦ by
    apply Real.cos_pos_of_mem_Ioo
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 / 4 : ℝ) (3 / 4)) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIParam Real.cos Real.sin) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIParam Real.cos Real.sin)
          (typeINormal Real.cos Real.sin) y ∧
        gaussCurv lorentzPPMSign (typeIParam Real.cos Real.sin)
          (typeINormal Real.cos Real.sin) y ≠ 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := hy.1
    have hf0 : Real.cos s ≠ 0 := ne_of_gt (hcos_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIParam_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIParam Real.cos Real.sin) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
    have hnu := typeIParam_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIParam_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hK0 : gaussCurv lorentzPPMSign (typeIParam Real.cos Real.sin)
        (typeINormal Real.cos Real.sin) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ_deriv s, ← hg' s hs, hg_deriv s, one_mul, div_self hf0]
      exact one_ne_zero
    exact ⟨hnd, hnu, hK0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIParam Real.cos Real.sin)
      (typeINormal Real.cos Real.sin) (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr hpt
  have hsph : IsOnPseudosphere lorentzPPMSign (typeIParam Real.cos Real.sin)
      (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) 1 := by
    refine isOnPseudosphere_iff.mpr fun y _ ↦ ?_
    rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign]
    simp only [typeIParam_zero, typeIParam_one, typeIParam_two]
    calc Real.cos (y 0) * Real.cosh (y 1) * (Real.cos (y 0) * Real.cosh (y 1)) +
          Real.sin (y 0) * Real.sin (y 0) -
          Real.cos (y 0) * Real.sinh (y 1) * (Real.cos (y 0) * Real.sinh (y 1))
        = Real.cos (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) +
          Real.sin (y 0) ^ 2 := by ring
      _ = Real.cos (y 0) ^ 2 + Real.sin (y 0) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_pow]
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit, hnp⟩, ?_, hsph⟩
  exact typeI_pseudosphere_implies_coordFiniteTypeIII J01_nonempty hf hg hunit hnp hsph

/-- Joint non-vacuity witness for the hyperbolic space `H²(0, 1)` branch (`Type II+`). -/
theorem hyperbolicSpace_typeII_witness :
    let S := SurfaceOfRevolution.typeII 1 2 (Set.Ioo 0 1) Real.sinh Real.cosh
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeII, SurfaceOfRevolution.sign_typeII,
    SurfaceOfRevolution.param_typeII, SurfaceOfRevolution.normal_typeII,
    SurfaceOfRevolution.ambientParam_typeII, SurfaceOfRevolution.domain_typeII]
  have hf : ContDiffOn ℝ 3 Real.sinh (Set.Ioo (1 : ℝ) 2) := Real.contDiff_sinh.contDiffOn
  have hg : ContDiffOn ℝ 3 Real.cosh (Set.Ioo (1 : ℝ) 2) := Real.contDiff_cosh.contDiffOn
  have hf_deriv : ∀ s : ℝ, deriv Real.sinh s = Real.cosh s :=
    fun s ↦ (Real.hasDerivAt_sinh s).deriv
  have hg_deriv : ∀ s : ℝ, deriv Real.cosh s = Real.sinh s :=
    fun s ↦ (Real.hasDerivAt_cosh s).deriv
  have hunit : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv Real.sinh s ^ 2 - deriv Real.cosh s ^ 2 = 1 :=
    fun s _ ↦ by rw [hf_deriv s, hg_deriv s]; exact Real.cosh_sq_sub_sinh_sq s
  have hf_pos' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 < deriv Real.sinh s :=
    fun s _ ↦ by rw [hf_deriv s]; exact Real.cosh_pos s
  have hφ : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Set.Ioo (1 : ℝ) 2) := contDiff_id.contDiffOn
  have hf' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv Real.sinh s = Real.cosh (id s) :=
    fun s _ ↦ hf_deriv s
  have hg' : ∀ s ∈ Set.Ioo (1 : ℝ) 2, deriv Real.cosh s = Real.sinh (id s) :=
    fun s _ ↦ hg_deriv s
  have hsinh_pos : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 < Real.sinh s :=
    fun s hs ↦ Real.sinh_pos_iff.mpr (by linarith [hs.1])
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 : ℝ) 2) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIIParam Real.sinh Real.cosh) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
          (typeIINormal Real.sinh Real.cosh) y ∧
        gaussCurv lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
          (typeIINormal Real.sinh Real.cosh) y ≠ 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 : ℝ) 2 := hy.1
    have hf0 : Real.sinh s ≠ 0 := ne_of_gt (hsinh_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIIPlus_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIIParam Real.sinh Real.cosh) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact pow_ne_zero 2 hf0
    have hnu := typeIIPlus_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIIPlus_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hK0 : gaussCurv lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
        (typeIINormal Real.sinh Real.cosh) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, show deriv (id : ℝ → ℝ) s = 1 from (hasDerivAt_id s).deriv, one_mul,
        id_eq, neg_div, div_self hf0]
      norm_num
    exact ⟨hnd, hnu, hK0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
      (typeIINormal Real.sinh Real.cosh) (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr hpt
  have hhyp : IsOnHyperbolicSpace lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) 1 := by
    refine isOnHyperbolicSpace_iff.mpr fun y _ ↦ ?_
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign]
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
    calc Real.sinh (y 0) * Real.cos (y 1) * (Real.sinh (y 0) * Real.cos (y 1)) +
          Real.sinh (y 0) * Real.sin (y 1) * (Real.sinh (y 0) * Real.sin (y 1)) -
          Real.cosh (y 0) * Real.cosh (y 0)
        = Real.sinh (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) -
          Real.cosh (y 0) ^ 2 := by ring
      _ = -(Real.cosh (y 0) ^ 2 - Real.sinh (y 0) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]; ring
      _ = -(1 ^ 2) := by rw [Real.cosh_sq_sub_sinh_sq, one_pow]
  have hunit_or : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
      deriv Real.sinh s ^ 2 - deriv Real.cosh s ^ 2 = 1 ∨
        deriv Real.sinh s ^ 2 - deriv Real.cosh s ^ 2 = -1 :=
    fun s hs ↦ Or.inl (hunit s hs)
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit_or, hnp⟩, ?_, hhyp⟩
  exact typeIIPlus_hyperbolic_implies_coordFiniteTypeIII J01_nonempty hf hg hunit hf_pos' hnp hhyp

end Papers.arxiv_2208_12578
