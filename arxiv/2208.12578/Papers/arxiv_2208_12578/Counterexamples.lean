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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Counterexamples to Source Statement Discrepancies

Self-contained disproofs under all standing and local hypotheses (proved under standard Lean
axioms) of four compiled-source discrepancies in `arXiv:2208.12578v1`
(`main.tex`):

1. `typeIIPlus_pseudosphere_counterexample` (`main.tex:578--580` and `\label{T10}`, `718--724`):
   `typeII 1 2 (Ioo 0 1) Real.sinh Real.cosh` is a valid non-parabolic `II+` surface of
   coordinate finite `III`-type lying on `H²(0, 1)`, yet on no `S²₁(0, c)`.
2. `typeIII_spacelike_no_pseudosphere_counterexample` (`main.tex:1916, 2062, 2081`): `typeIII 1
2 (Ioo 0 1) (fun s ↦ -1 / (4 * s))` is a valid non-parabolic
   spacelike (`k' > 0`) Type III surface `(4.43)` of coordinate finite `III`-type lying on
   `H²(0, 1)`, yet on no `S²₁(0, c)` (in either `lorentzMPPSign` or `lorentzPPMSign`).
3. `typeIIIGen_spacelike_no_pseudosphere_counterexample` (`main.tex:148--152, 2062, 2081`):
   `typeIIIGen 1 2 (Ioo 0 1) (fun s ↦ -1 / (4 * s) - s) (fun s ↦ -1 / (4 * s) + s)` is a
   valid non-parabolic spacelike (`0 < g'² - f'²`) general Type III surface `(2.3)` of
   coordinate finite `III`-type lying on `H²(0, 1)`, yet on no `S²₁(0, c)`.
4. `typeIII_enneper_third_kind_counterexample` (`main.tex:2055`, Case I):
   `typeIII 1 2 (Ioo 0 1) (fun s ↦ -s ^ 3)` is a valid non-parabolic minimal Type III surface
   with `k' < 0` realizing Enneper's surface of the 3rd kind (`a < 0`) and not the 2nd kind.
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma negInv4_contDiffOn {a b : ℝ} (ha : 0 ≤ a) :
    ContDiffOn ℝ 3 (fun s : ℝ ↦ -1 / (4 * s)) (Set.Ioo a b) :=
  contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun s hs ↦
    mul_ne_zero (by norm_num) (by linarith [hs.1])

private lemma negInv4_hasDerivAt {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -1 / (4 * t)) (1 / (4 * s ^ 2)) s := by
  have h := (hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id s).const_mul 4)
    (mul_ne_zero (by norm_num) hs)
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp [hs]
  ring

private lemma negInv4_deriv_hasDerivAt {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / (4 * t ^ 2)) (-1 / (2 * s ^ 3)) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_pow 2 s).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  refine h.congr_deriv ?_
  norm_num
  field_simp [hs]
  ring

private lemma negInv4_derivs_of_eqOn {a b : ℝ} {k : ℝ → ℝ} (ha : 0 ≤ a)
    (hk_eq : ∀ s ∈ Set.Ioo a b, k s = -1 / (4 * s)) :
    (∀ s ∈ Set.Ioo a b, deriv k s = 1 / (4 * s ^ 2)) ∧
      (∀ s ∈ Set.Ioo a b, deriv (deriv k) s = -1 / (2 * s ^ 3)) := by
  have hk' : ∀ s ∈ Set.Ioo a b, deriv k s = 1 / (4 * s ^ 2) := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hev : k =ᶠ[nhds s] fun t ↦ -1 / (4 * t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk_eq
    exact ((negInv4_hasDerivAt hs0).congr_of_eventuallyEq hev).deriv
  refine ⟨hk', fun s hs ↦ ?_⟩
  have hs0 : s ≠ 0 := by linarith [hs.1]
  have hev : deriv k =ᶠ[nhds s] fun t ↦ 1 / (4 * t ^ 2) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk'
  exact ((negInv4_deriv_hasDerivAt hs0).congr_of_eventuallyEq hev).deriv

private lemma typeIIIParam_negInv4_nonParabolic {k : ℝ → ℝ} {J : Set ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo 1 2))
    (hk_eq : ∀ s ∈ Set.Ioo 1 2, k s = -1 / (4 * s)) :
    IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo 1 2) J) := by
  obtain ⟨hk', hk''⟩ := negInv4_derivs_of_eqOn (by norm_num) hk_eq
  rw [isNonParabolicOn_iff]
  intro y hy
  rw [mem_paramRect_iff] at hy
  have hs0 : y 0 ≠ 0 := by linarith [hy.1.1]
  have hpos : 0 < deriv k (y 0) := by
    rw [hk' (y 0) hy.1]
    positivity
  have hsigma : 0 < 1 * deriv k (y 0) := by simpa using hpos
  rw [← fin2_eta y]
  refine ⟨?_, typeIIIParam_isUnitNormalAt hk hy.1 (ne_of_gt hpos) (y 1), ?_⟩
  · rw [isNonDegenerateAt_iff, typeIIIParam_firstFundForm hk hy.1 (y 1),
      Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk' (y 0) hy.1]
    positivity
  · rw [(typeIIIParam_curvatures (Or.inl rfl) hk hy.1 hs0 hsigma (y 1)).1,
      hk' (y 0) hy.1, hk'' (y 0) hy.1]
    have hK : (-1 / (2 * y 0 ^ 3)) / (8 * y 0 * (1 / (4 * y 0 ^ 2)) ^ 2) = -1 := by
      field_simp [hs0]
      ring
    rw [hK]
    norm_num

/-- Explicit counterexample showing a valid non-parabolic Type II+ surface of revolution lying on
`H²(0, 1)` satisfies `Δ^{III} x = A x` yet lies on no pseudosphere `S²₁(0, c)`. -/
theorem typeIIPlus_pseudosphere_counterexample :
    let S := SurfaceOfRevolution.typeII 1 2 (Set.Ioo 0 1) Real.sinh Real.cosh
    S.IsValid ∧
      (∀ s ∈ Set.Ioo 1 2, deriv Real.sinh s ^ 2 - deriv Real.cosh s ^ 2 = 1) ∧
      IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 ∧
      ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
  intro S
  have hJne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hsh_cd : ContDiffOn ℝ 3 Real.sinh (Set.Ioo 1 2) := Real.contDiff_sinh.contDiffOn
  have hch_cd : ContDiffOn ℝ 3 Real.cosh (Set.Ioo 1 2) := Real.contDiff_cosh.contDiffOn
  have hsh' : ∀ s ∈ Set.Ioo 1 2, deriv Real.sinh s = Real.cosh (id s) := fun s _ ↦
    (Real.hasDerivAt_sinh s).deriv
  have hch' : ∀ s ∈ Set.Ioo 1 2, deriv Real.cosh s = Real.sinh (id s) := fun s _ ↦
    (Real.hasDerivAt_cosh s).deriv
  have hunit : ∀ s ∈ Set.Ioo 1 2, deriv Real.sinh s ^ 2 - deriv Real.cosh s ^ 2 = 1 :=
    fun s hs ↦ by
      rw [hsh' s hs, hch' s hs]
      exact Real.cosh_sq_sub_sinh_sq s
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
      (typeIINormal Real.sinh Real.cosh) (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    rw [isNonParabolicOn_iff]
    intro y hy
    rw [mem_paramRect_iff] at hy
    have hsh_pos : 0 < Real.sinh (y 0) := Real.sinh_pos_iff.mpr (by linarith [hy.1.1])
    have hsh0 : Real.sinh (y 0) ≠ 0 := ne_of_gt hsh_pos
    rw [← fin2_eta y]
    refine ⟨?_, typeIIPlus_isUnitNormalAt hsh_cd hch_cd hunit hy.1 (y 1), ?_⟩
    · rw [isNonDegenerateAt_iff, typeIIPlus_firstFundForm hsh_cd hch_cd hunit hy.1 (y 1),
        Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      positivity
    · rw [(typeIIPlus_curvatures hsh_cd hch_cd contDiff_id.contDiffOn hsh' hch' hy.1 hsh0
        (y 1)).2.1]
      simp [hsh0]
  have hval : S.IsValid := by
    rw [SurfaceOfRevolution.isValid_typeII]
    exact ⟨by norm_num, isOpen_Ioo, hJne, hsh_cd, hch_cd,
      fun s hs ↦ Or.inl (hunit s hs), hnp⟩
  have hhyp_raw : IsOnHyperbolicSpace lorentzPPMSign (typeIIParam Real.sinh Real.cosh)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) 1 := by
    rw [isOnHyperbolicSpace_iff]
    intro y hy
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign]
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
    calc Real.sinh (y 0) * Real.cos (y 1) * (Real.sinh (y 0) * Real.cos (y 1)) +
          Real.sinh (y 0) * Real.sin (y 1) * (Real.sinh (y 0) * Real.sin (y 1)) -
          Real.cosh (y 0) * Real.cosh (y 0)
        = Real.sinh (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) -
          Real.cosh (y 0) ^ 2 := by ring
      _ = -(Real.cosh (y 0) ^ 2 - Real.sinh (y 0) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]; ring
      _ = -1 ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq]; norm_num
  have hhyp : IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 := by
    rw [SurfaceOfRevolution.ambientParam_typeII, SurfaceOfRevolution.domain_typeII]
    exact hhyp_raw
  have hft : IsCoordFiniteTypeIII S.sign S.param S.normal S.domain := by
    rw [SurfaceOfRevolution.sign_typeII, SurfaceOfRevolution.param_typeII,
      SurfaceOfRevolution.normal_typeII, SurfaceOfRevolution.domain_typeII]
    exact typeIIPlus_hyperbolic_implies_coordFiniteTypeIII hJne hsh_cd hch_cd hunit
      (fun s hs ↦ by rw [hsh' s hs]; exact Real.cosh_pos s) hnp hhyp_raw
  have hno : ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
    intro c hsph
    rw [SurfaceOfRevolution.ambientParam_typeII, SurfaceOfRevolution.domain_typeII] at hsph
    exact typeIIPlus_no_pseudosphere (by norm_num) hJne hsh_cd hch_cd hunit hsph
  exact ⟨hval, hunit, hft, hhyp, hno⟩

/-- Explicit counterexample showing a valid non-parabolic spacelike (`k' > 0`) Type III surface
of revolution `(4.43)` lying on `H²(0, 1)` satisfies `Δ^{III} x = A x` yet lies on no
pseudosphere `S²₁(0, c)`. -/
theorem typeIII_spacelike_no_pseudosphere_counterexample :
    let k : ℝ → ℝ := fun s ↦ -1 / (4 * s)
    let S := SurfaceOfRevolution.typeIII 1 2 (Set.Ioo 0 1) k
    S.IsValid ∧
      (∀ s ∈ Set.Ioo 1 2, 0 < deriv k s) ∧
      IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsOnHyperbolicSpace lorentzMPPSign S.param S.domain 1 ∧
      IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 ∧
      (∀ c : ℝ, ¬ IsOnPseudosphere lorentzMPPSign S.param S.domain c) ∧
      ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
  intro k S
  have hJne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hk_cd : ContDiffOn ℝ 3 k (Set.Ioo 1 2) := negInv4_contDiffOn (by norm_num)
  have hk' : ∀ s ∈ Set.Ioo 1 2, deriv k s = 1 / (4 * s ^ 2) :=
    (negInv4_derivs_of_eqOn (by norm_num) fun _ _ ↦ rfl).1
  have hk_pos : ∀ s ∈ Set.Ioo 1 2, 0 < deriv k s := fun s hs ↦ by
    rw [hk' s hs]
    have hs_pos : 0 < s := by linarith [hs.1]
    positivity
  have hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) :=
    typeIIIParam_negInv4_nonParabolic hk_cd fun _ _ ↦ rfl
  have hval : S.IsValid := by
    rw [SurfaceOfRevolution.isValid_typeIII]
    exact ⟨by norm_num, isOpen_Ioo, hJne, hk_cd, hnp⟩
  have hhyp_mpp_raw : IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) 1 := by
    rw [isOnHyperbolicSpace_iff]
    intro y hy
    rw [mem_paramRect_iff] at hy
    have hs0 : y 0 ≠ 0 := by linarith [hy.1.1]
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, ← fin2_eta y, typeIIIParam_signedInner_self]
    dsimp only [k]
    field_simp [hs0]
  have hhyp_mpp : IsOnHyperbolicSpace lorentzMPPSign S.param S.domain 1 := by
    rw [SurfaceOfRevolution.param_typeIII, SurfaceOfRevolution.domain_typeIII]
    exact hhyp_mpp_raw
  have hhyp_ppm : IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 := by
    rw [SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII,
      swapCoordEquiv_isOnHyperbolicSpace_iff]
    exact hhyp_mpp_raw
  have hft : IsCoordFiniteTypeIII S.sign S.param S.normal S.domain := by
    rw [SurfaceOfRevolution.sign_typeIII, SurfaceOfRevolution.param_typeIII,
      SurfaceOfRevolution.normal_typeIII, SurfaceOfRevolution.domain_typeIII]
    exact typeIII_hyperbolicSpace_implies_coordFiniteTypeIII hJne hk_cd hnp hhyp_mpp_raw
  have hno_mpp_raw : ∀ c : ℝ, ¬ IsOnPseudosphere lorentzMPPSign (typeIIIParam k)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) c := by
    intro c hsph
    by_cases hc : c = 0
    · subst hc
      have hmem : (![3 / 2, 1 / 2] : Fin 2 → ℝ) ∈ paramRect (Set.Ioo (1 : ℝ) 2) (Set.Ioo 0 1) :=
        mem_paramRect_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hpt := (isOnPseudosphere_iff.mp hsph) ![3 / 2, 1 / 2] hmem
      rw [mem_pseudoSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hpt
      dsimp only [k] at hpt
      norm_num at hpt
    · exact typeIII_pos_no_pseudosphere (by norm_num) hJne hk_pos hc hsph
  have hno_mpp : ∀ c : ℝ, ¬ IsOnPseudosphere lorentzMPPSign S.param S.domain c := by
    intro c hsph
    rw [SurfaceOfRevolution.param_typeIII, SurfaceOfRevolution.domain_typeIII] at hsph
    exact hno_mpp_raw c hsph
  have hno_ppm : ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
    intro c hsph
    rw [SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII,
      swapCoordEquiv_isOnPseudosphere_iff] at hsph
    exact hno_mpp_raw c hsph
  exact ⟨hval, hk_pos, hft, hhyp_mpp, hhyp_ppm, hno_mpp, hno_ppm⟩

/-- Explicit counterexample showing a valid non-parabolic spacelike (`0 < g'² - f'²`) general
Type III surface of revolution `(2.3)` lying on `H²(0, 1)` satisfies `Δ^{III} x = A x` yet
lies on no pseudosphere `S²₁(0, c)`. -/
theorem typeIIIGen_spacelike_no_pseudosphere_counterexample :
    let f : ℝ → ℝ := fun s ↦ -1 / (4 * s) - s
    let g : ℝ → ℝ := fun s ↦ -1 / (4 * s) + s
    let S := SurfaceOfRevolution.typeIIIGen 1 2 (Set.Ioo 0 1) f g (typeIIIGenNormal f g)
    S.IsValid ∧
      (∀ s ∈ Set.Ioo 1 2, 0 < deriv g s ^ 2 - deriv f s ^ 2) ∧
      IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 ∧
      ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
  intro f g S
  have hJne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hf_ab : ContDiffOn ℝ 3 f (Set.Ioo 0 3) :=
    (negInv4_contDiffOn (le_refl 0)).sub contDiffOn_id
  have hg_ab : ContDiffOn ℝ 3 g (Set.Ioo 0 3) :=
    (negInv4_contDiffOn (le_refl 0)).add contDiffOn_id
  have hf_12 : ContDiffOn ℝ 3 f (Set.Ioo 1 2) :=
    hf_ab.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_12 : ContDiffOn ℝ 3 g (Set.Ioo 1 2) :=
    hg_ab.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf'_ab : ∀ s ∈ Set.Ioo 0 3, deriv f s = 1 / (4 * s ^ 2) - 1 := fun s hs ↦
    ((negInv4_hasDerivAt (by linarith [hs.1])).sub (hasDerivAt_id s)).deriv
  have hg'_ab : ∀ s ∈ Set.Ioo 0 3, deriv g s = 1 / (4 * s ^ 2) + 1 := fun s hs ↦
    ((negInv4_hasDerivAt (by linarith [hs.1])).add (hasDerivAt_id s)).deriv
  have hh0_ab : ∀ s ∈ Set.Ioo 0 3, f s - g s ≠ 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := by linarith [hs.1]
    rw [show f s - g s = -2 * s by dsimp only [f, g]; ring]
    exact mul_ne_zero (by norm_num) hs0
  have hp_ab : ∀ s ∈ Set.Ioo 0 3, deriv g s - deriv f s ≠ 0 := fun s hs ↦ by
    rw [hg'_ab s hs, hf'_ab s hs]
    norm_num
  have hq_ab : ∀ s ∈ Set.Ioo 0 3, deriv f s + deriv g s ≠ 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := by linarith [hs.1]
    rw [hf'_ab s hs, hg'_ab s hs,
      show (1 / (4 * s ^ 2) - 1) + (1 / (4 * s ^ 2) + 1) = 1 / (2 * s ^ 2) by ring]
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
  have hpos_ab : ∀ s ∈ Set.Ioo 0 3, 0 < deriv g s ^ 2 - deriv f s ^ 2 := fun s hs ↦ by
    have hs0 : s ≠ 0 := by linarith [hs.1]
    rw [hg'_ab s hs, hf'_ab s hs]
    have hsq : (1 / (4 * s ^ 2) + 1) ^ 2 - (1 / (4 * s ^ 2) - 1) ^ 2 = 1 / s ^ 2 := by
      field_simp [hs0]
      ring
    rw [hsq]
    positivity
  have hpos_12 : ∀ s ∈ Set.Ioo 1 2, 0 < deriv g s ^ 2 - deriv f s ^ 2 := fun s hs ↦
    hpos_ab s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdet_ab : ∀ s ∈ Set.Ioo 0 3, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0 := fun s hs ↦
    ne_of_gt (hpos_ab s hs)
  have hdet_12 : ∀ s ∈ Set.Ioo 1 2, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0 := fun s hs ↦
    ne_of_gt (hpos_12 s hs)
  have hu_eq : ∀ s : ℝ, typeIIIGenReparamU f g s = s := fun s ↦ by
    rw [typeIIIGenReparamU_def]
    dsimp only [f, g]
    ring
  have hk_eq : ∀ r ∈ Set.Ioo (1 : ℝ) 2, typeIIIGenReparamK f g 0 3 r = -1 / (4 * r) := by
    intro r hr
    have hr_ab : r ∈ Set.Ioo 0 3 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    calc typeIIIGenReparamK f g 0 3 r
        = typeIIIGenReparamK f g 0 3 (typeIIIGenReparamU f g r) := by rw [hu_eq r]
      _ = (f r + g r) / 2 := typeIIIGenReparamK_comp_U hf_ab hg_ab hp_ab hr_ab
      _ = -1 / (4 * r) := by dsimp only [f, g]; ring
  have hk_cd : ContDiffOn ℝ 3 (typeIIIGenReparamK f g 0 3) (Set.Ioo 1 2) := by
    have him := (typeIIIGenReparam_image_Ioo hf_ab hg_ab hp_ab (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)).2.2.1
    simpa [hu_eq] using him
  have hnp_iii : IsNonParabolicOn lorentzMPPSign (typeIIIParam (typeIIIGenReparamK f g 0 3))
      (typeIIINormal (typeIIIGenReparamK f g 0 3)) (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) :=
    typeIIIParam_negInv4_nonParabolic hk_cd hk_eq
  have hNunit : ∀ y ∈ paramRect (Set.Ioo 0 3) (Set.Ioo 0 1),
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) y := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    rw [← fin2_eta y]
    exact typeIIIGenParam_isUnitNormalAt hf_ab hg_ab hy.1 (hdet_ab (y 0) hy.1) (y 1)
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    have hiff := typeIIIGen_isNonParabolicOn_iff (J := Set.Ioo 0 1) hf_ab hg_ab hh0_ab hp_ab hq_ab
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) hNunit
    simpa [hu_eq] using hiff.mpr (by simpa [hu_eq] using hnp_iii)
  have hNcont : ContinuousOn (typeIIIGenNormal f g) (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) :=
    continuousOn_typeIIIGenNormal hf_12 hg_12 hdet_12 (Set.Ioo 0 1)
  have hval : S.IsValid := by
    rw [SurfaceOfRevolution.isValid_typeIIIGen]
    exact ⟨by norm_num, isOpen_Ioo, hJne, hf_12, hg_12, hNcont, hnp⟩
  have hhyp_raw : IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) 1 := by
    rw [isOnHyperbolicSpace_iff]
    intro y hy
    rw [mem_paramRect_iff] at hy
    have hs0 : y 0 ≠ 0 := by linarith [hy.1.1]
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign, typeIIIGenParam_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [f, g]
    field_simp [hs0]
    ring
  have hhyp : IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain 1 := by
    rw [SurfaceOfRevolution.ambientParam_typeIIIGen, SurfaceOfRevolution.domain_typeIIIGen]
    exact hhyp_raw
  have hft : IsCoordFiniteTypeIII S.sign S.param S.normal S.domain := by
    rw [SurfaceOfRevolution.sign_typeIIIGen, SurfaceOfRevolution.param_typeIIIGen,
      SurfaceOfRevolution.normal_typeIIIGen, SurfaceOfRevolution.domain_typeIIIGen]
    exact typeIIIGen_hyperbolicSpace_implies_coordFiniteTypeIII (by norm_num) isOpen_Ioo
      hf_12 hg_12 hNcont hnp hhyp_raw
  have hno : ∀ c : ℝ, ¬ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c := by
    intro c hsph
    rw [SurfaceOfRevolution.ambientParam_typeIIIGen, SurfaceOfRevolution.domain_typeIIIGen]
      at hsph
    by_cases hc : c = 0
    · subst hc
      have hmem : (![3 / 2, 1 / 2] : Fin 2 → ℝ) ∈ paramRect (Set.Ioo (1 : ℝ) 2) (Set.Ioo 0 1) :=
        mem_paramRect_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hpt := (isOnPseudosphere_iff.mp hsph) ![3 / 2, 1 / 2] hmem
      rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign, typeIIIGenParam_def] at hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hpt
      dsimp only [f, g] at hpt
      norm_num at hpt
    · exact typeIIIGen_spacelike_no_pseudosphere (by norm_num) hJne hf_12 hg_12 hpos_12 hc hsph
  exact ⟨hval, hpos_12, hft, hhyp, hno⟩

/-- Explicit counterexample showing a valid non-parabolic minimal Type III surface `(4.43)`
with `k' < 0` realizes Enneper's surface of the 3rd kind (`a < 0`) and not the 2nd kind. -/
theorem typeIII_enneper_third_kind_counterexample :
    let k : ℝ → ℝ := fun s ↦ -s ^ 3
    let S := SurfaceOfRevolution.typeIII 1 2 (Set.Ioo 0 1) k
    S.IsValid ∧
      IsMinimalHypersurfaceOn S.sign S.param S.normal S.domain ∧
      IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      (∀ s ∈ Set.Ioo 1 2, deriv k s < 0) ∧
      IsEnneperThirdKind S.ambientParam S.domain ∧
      ¬ IsEnneperSecondKind S.ambientParam S.domain := by
  intro k S
  have hJne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hk_cd : ContDiffOn ℝ 3 k (Set.Ioo 1 2) := (contDiffOn_id.pow 3).neg
  have hk'_all : ∀ s : ℝ, deriv k s = -3 * s ^ 2 := fun s ↦ by
    have hd : HasDerivAt k (-3 * s ^ 2) s := by
      have h := (hasDerivAt_pow 3 s).neg
      refine h.congr_deriv ?_
      norm_num
    exact hd.deriv
  have hk''_all : ∀ s : ℝ, deriv (deriv k) s = -6 * s := fun s ↦ by
    have heq : deriv k = fun t ↦ -3 * t ^ 2 := funext hk'_all
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ ↦ -3 * t ^ 2) (-6 * s) s := by
      have h := (hasDerivAt_pow 2 s).const_mul (-3 : ℝ)
      refine h.congr_deriv ?_
      norm_num
      ring
    exact hd.deriv
  have hk_neg : ∀ s ∈ Set.Ioo 1 2, deriv k s < 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := by linarith [hs.1]
    rw [hk'_all s]
    nlinarith [sq_pos_of_ne_zero hs0]
  have hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    rw [isNonParabolicOn_iff]
    intro y hy
    rw [mem_paramRect_iff] at hy
    have hs0 : y 0 ≠ 0 := by linarith [hy.1.1]
    have hneg : deriv k (y 0) < 0 := hk_neg (y 0) hy.1
    have hsigma : 0 < (-1) * deriv k (y 0) := by linarith
    rw [← fin2_eta y]
    refine ⟨?_, typeIIIParam_isUnitNormalAt hk_cd hy.1 (ne_of_lt hneg) (y 1), ?_⟩
    · rw [isNonDegenerateAt_iff, typeIIIParam_firstFundForm hk_cd hy.1 (y 1),
        Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hk'_all (y 0)]
      nlinarith [sq_pos_of_ne_zero hs0]
    · rw [(typeIIIParam_curvatures (Or.inr rfl) hk_cd hy.1 hs0 hsigma (y 1)).1,
        hk'_all (y 0), hk''_all (y 0)]
      exact div_ne_zero (mul_ne_zero (by norm_num) hs0)
        (mul_ne_zero (mul_ne_zero (by norm_num) hs0)
          (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))))
  have hval : S.IsValid := by
    rw [SurfaceOfRevolution.isValid_typeIII]
    exact ⟨by norm_num, isOpen_Ioo, hJne, hk_cd, hnp⟩
  have hmin_raw : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo 1 2) (Set.Ioo 0 1)) := by
    rw [isMinimalHypersurfaceOn_iff]
    intro y hy
    obtain ⟨hnd, hN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
    rw [mem_paramRect_iff] at hy
    have hs0 : y 0 ≠ 0 := by linarith [hy.1.1]
    have hsigma : 0 < (-1) * deriv k (y 0) := by linarith [hk_neg (y 0) hy.1]
    refine ⟨hnd, hN, ?_⟩
    rw [← fin2_eta y,
      typeIIIParam_meanCurv_eq_zero_iff (Or.inr rfl) hk_cd hy.1 hs0 hsigma (y 1),
      hk'_all (y 0), hk''_all (y 0)]
    ring
  have hmin : IsMinimalHypersurfaceOn S.sign S.param S.normal S.domain := by
    rw [SurfaceOfRevolution.sign_typeIII, SurfaceOfRevolution.param_typeIII,
      SurfaceOfRevolution.normal_typeIII, SurfaceOfRevolution.domain_typeIII]
    exact hmin_raw
  have hft : IsCoordFiniteTypeIII S.sign S.param S.normal S.domain := by
    rw [SurfaceOfRevolution.sign_typeIII, SurfaceOfRevolution.param_typeIII,
      SurfaceOfRevolution.normal_typeIII, SurfaceOfRevolution.domain_typeIII]
    exact typeIII_minimal_implies_coordFiniteTypeIII hJne hk_cd hnp hmin_raw
  have h3rd : IsEnneperThirdKind S.ambientParam S.domain := by
    rw [SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII]
    exact (typeIII_minimal_enneper_branches (by norm_num : (1 : ℝ) < 2) hJne hk_cd hnp
      hmin_raw).2.1 hk_neg
  have hno2nd : ¬ IsEnneperSecondKind S.ambientParam S.domain := by
    intro h2
    rw [SurfaceOfRevolution.ambientParam_typeIII, SurfaceOfRevolution.domain_typeIII,
      isEnneperSecondKind_iff] at h2
    obtain ⟨a, b, ha_pos, him⟩ := h2
    have hrel : ∀ s ∈ Set.Ioo (1 : ℝ) 2, -s ^ 3 = a * s ^ 3 + b := by
      intro s hs
      have hmem : (![s, 1 / 2] : Fin 2 → ℝ) ∈ paramRect (Set.Ioo (1 : ℝ) 2) (Set.Ioo 0 1) :=
        mem_paramRect_iff.mpr ⟨hs, ⟨by norm_num, by norm_num⟩⟩
      have hp := mem_enneperSurfaceSetPPM_iff.mp (him ![s, 1 / 2] hmem)
      rw [swapCoordEquiv_swapCoordEquiv, mem_enneperSurfaceSetMPP_iff] at hp
      obtain ⟨r, φ, _, heq⟩ := hp
      have h0 := congr_fun heq 0
      have h1 := congr_fun heq 1
      have h2 := congr_fun heq 2
      simp only [typeIIIParam_zero, typeIIIParam_one, typeIIIParam_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
      have hrs : r = s := by linarith
      rw [hrs] at h0 h2
      have hphi : φ = 1 / 2 :=
        (mul_left_cancel₀ (show (-2 * s : ℝ) ≠ 0 by linarith [hs.1]) h2).symm
      rw [hphi] at h0
      dsimp only [k] at h0
      linarith
    have h1 := hrel (5 / 4) (by norm_num)
    have h2' := hrel (3 / 2) (by norm_num)
    norm_num at h1 h2'
    linarith
  exact ⟨hval, hmin, hft, hk_neg, h3rd, hno2nd⟩

end Papers.arxiv_2208_12578
