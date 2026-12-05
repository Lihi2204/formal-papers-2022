module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactAbelianHankel
public import Papers.arxiv_2208_06215.CircleBridge
public import Papers.arxiv_2208_06215.Defs

import PaperLib.Analysis.Fourier.PontryaginTopology
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
# The Unimodular Case (`arXiv:2208.06215v1`, Section 3.2)

This module formalizes Section 3.2 (`main.tex:257-295`) on unimodular generalized semicharacters
($|\mu(\chi)| = 1$ for all $\chi \in \widehat{G}_+$), proved under standard Lean axioms:

1. **Pontryagin duality without extra `T2Space G` (`exists_eval_eq_of_compact`)**: for any
   compact commutative topological group $G$, `PontryaginDual G` is discrete and every character
   $\Phi : \widehat{G} \to \mathbb{T}$ is evaluation at some $g \in G$, obtained by descending
   along `SeparationQuotient.mkMonoidHom` and applying `PontryaginDual.surjective_evalHom`.
2. **Unimodular semicharacter extension (`unimodularExt`)**: extending a unimodular generalized
   semicharacter $\mu : \widehat{G}_+ \to \mathbb{T}$ to $\widetilde{\mu} : \widehat{G} \to
   \mathbb{T}$ via $\widetilde{\mu}(\chi^{-1}\chi') = \mu(\chi)^{-1}\mu(\chi')$, realizing it as
   evaluation at some $g \in G$ (`exists_char_eq_of_isSemiCharacter_norm_one`).
3. **Theorem 2 (`thm2_repaired`, `thm2_necessity`, `thm2_sufficiency`, `thm2_norm_eq`) and Case-1
   erratum (`thm2_literal_counterexample`)**: a bounded operator $A : H^2(G) \to H^2_-(G)$ is
   $\mu$-Hankel iff $A = H_\varphi U_g$ for some $\varphi \in L^\infty(G)$ and $g \in G$
   satisfying $\chi(g) = \mu(\chi)$ for all $\chi \in \widehat{G}_+$, in which case
   $\|A\| = \mathrm{dist}_{L^\infty}(\varphi, H^\infty(G))$. Without the character-compatibility
   condition $\chi(g) = \mu(\chi)$, the literal "if" direction of Theorem 2 fails on `Circle`,
   whereas `thm2_circle_witness` gives a concrete nonzero compact $\mu$-Hankel witness.
4. **Corollary 1 (`cor1`)**: a nonzero compact $\mu$-Hankel operator exists iff
   `HasLeastPosChar G`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Pontryagin Evaluation for Compact Abelian Groups -/

section CompactEvaluation

private lemma norm_sub_one_lt_one_iff (z : Circle) :
    ‖(z : ℂ) - 1‖ < 1 ↔ (1 : ℝ) / 2 < (z : ℂ).re := by
  have hsq : ‖(z : ℂ) - 1‖ < 1 ↔ ‖(z : ℂ) - 1‖ ^ 2 < 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg ((z : ℂ) - 1)]
    · intro h
      nlinarith [norm_nonneg ((z : ℂ) - 1)]
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h1
    linarith
  have hcalc : ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  rw [hsq, hcalc]
  constructor <;> intro h <;> linarith

private lemma one_sub_sq_re_ge (z : Circle) (hz : (1 : ℝ) / 2 < (z : ℂ).re) :
    3 * (1 - (z : ℂ).re) ≤ 1 - ((z ^ 2 : Circle) : ℂ).re := by
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h1
    linarith
  have hzle : (z : ℂ).re ≤ 1 := by
    nlinarith [sq_nonneg (z : ℂ).im]
  have hsq_re : ((z ^ 2 : Circle) : ℂ).re = 2 * (z : ℂ).re ^ 2 - 1 := by
    rw [Circle.coe_pow, sq, Complex.mul_re]
    linarith
  have hfac : 1 - ((z ^ 2 : Circle) : ℂ).re = 2 * (1 + (z : ℂ).re) * (1 - (z : ℂ).re) := by
    rw [hsq_re]
    ring
  rw [hfac]
  nlinarith [sub_nonneg.mpr hzle]

private lemma circle_eq_one_of_forall_pow_norm_lt {z : Circle}
    (hz : ∀ n : ℕ, ‖((z ^ n : Circle) : ℂ) - 1‖ < 1) : z = 1 := by
  by_contra hne
  have hre_le : (z : ℂ).re ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h1
    exact (abs_le.mp h1).2
  have hre_lt : (z : ℂ).re < 1 := by
    refine lt_of_le_of_ne hre_le fun hre1 ↦ hne (Circle.ext ?_)
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h1
      linarith
    have him : (z : ℂ).im = 0 := by nlinarith
    exact Complex.ext hre1 him
  have hpos : 0 < 1 - (z : ℂ).re := sub_pos.mpr hre_lt
  have hgrow : ∀ k : ℕ, (3 : ℝ) ^ k * (1 - (z : ℂ).re) ≤ 1 - ((z ^ (2 ^ k) : Circle) : ℂ).re := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : z ^ (2 ^ (k + 1)) = (z ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hk_gt : (1 : ℝ) / 2 < ((z ^ (2 ^ k) : Circle) : ℂ).re :=
        (norm_sub_one_lt_one_iff (z ^ (2 ^ k))).mp (hz (2 ^ k))
      rw [hpow]
      calc (3 : ℝ) ^ (k + 1) * (1 - (z : ℂ).re)
          = 3 * ((3 : ℝ) ^ k * (1 - (z : ℂ).re)) := by ring
        _ ≤ 3 * (1 - ((z ^ (2 ^ k) : Circle) : ℂ).re) := by linarith
        _ ≤ 1 - (((z ^ (2 ^ k)) ^ 2 : Circle) : ℂ).re := one_sub_sq_re_ge _ hk_gt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 : ℝ) / 2 / (1 - (z : ℂ).re))
    (by norm_num : (1 : ℝ) < 3)
  have h1 : (1 : ℝ) / 2 < (3 : ℝ) ^ k * (1 - (z : ℂ).re) := (div_lt_iff₀ hpos).mp hk
  have h2 : (1 : ℝ) / 2 < ((z ^ (2 ^ k) : Circle) : ℂ).re :=
    (norm_sub_one_lt_one_iff (z ^ (2 ^ k))).mp (hz (2 ^ k))
  linarith [hgrow k]

private lemma discreteTopology_pontryaginDual (G : Type*) [CommGroup G] [TopologicalSpace G]
    [CompactSpace G] :
    DiscreteTopology (PontryaginDual G) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun γ₀ ↦ ?_
  have heq : ({γ₀} : Set (PontryaginDual G)) = PontryaginDual.compactBall γ₀ Set.univ 1 := by
    ext γ
    rw [Set.mem_singleton_iff, PontryaginDual.mem_compactBall_iff]
    constructor
    · rintro rfl x _
      simp
    · intro hball
      refine PontryaginDual.ext fun x ↦ ?_
      have hz : γ x * (γ₀ x)⁻¹ = 1 := by
        refine circle_eq_one_of_forall_pow_norm_lt fun n ↦ ?_
        have hxn := hball (x ^ n) (Set.mem_univ _)
        have hpow : (γ x * (γ₀ x)⁻¹) ^ n = γ (x ^ n) * (γ₀ (x ^ n))⁻¹ := by
          rw [mul_pow, inv_pow, map_pow, map_pow]
        have hcoe : ((γ (x ^ n) * (γ₀ (x ^ n))⁻¹ : Circle) : ℂ) =
            (γ (x ^ n) : ℂ) * ((γ₀ (x ^ n) : ℂ))⁻¹ := by
          rw [Circle.coe_mul]
          rfl
        have hmul : (((γ x * (γ₀ x)⁻¹) ^ n : Circle) : ℂ) - 1 =
            ((γ (x ^ n) : ℂ) - (γ₀ (x ^ n) : ℂ)) * ((γ₀ (x ^ n) : ℂ))⁻¹ := by
          rw [hpow, hcoe]
          field_simp [Circle.coe_ne_zero]
        rw [hmul, norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one]
        exact hxn
      exact mul_inv_eq_one.mp hz
  rw [heq]
  exact PontryaginDual.isOpen_compactBall γ₀ isCompact_univ 1

/-- Every group homomorphism $\Phi : \widehat{G} \to \mathbb{T}$ on the Pontryagin dual of a
(not necessarily Hausdorff) compact commutative topological group $G$ is evaluation at some
$g \in G$. -/
theorem exists_eval_eq_of_compact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Φ : PontryaginDual G →* Circle) :
    ∃ g : G, ∀ χ : PontryaginDual G, χ g = Φ χ := by
  let q : G →ₜ* SeparationQuotient G :=
    ⟨SeparationQuotient.mkMonoidHom, SeparationQuotient.continuous_mk⟩
  let m : PontryaginDual (SeparationQuotient G) →ₜ* PontryaginDual G := PontryaginDual.map q
  have hm_surj : Function.Surjective m := by
    intro χ
    have hinv : ∀ x y : G, Inseparable x y → χ x = χ y := fun x y hxy ↦
      (hxy.map (map_continuous χ)).eq
    let χ' : PontryaginDual (SeparationQuotient G) :=
      { toFun := SeparationQuotient.lift χ hinv
        map_one' := by
          change SeparationQuotient.lift χ hinv (SeparationQuotient.mk 1) = 1
          rw [SeparationQuotient.lift_mk, map_one]
        map_mul' := SeparationQuotient.forall.2 fun x ↦
          SeparationQuotient.forall.2 fun y ↦ by
            rw [← SeparationQuotient.mk_mul, SeparationQuotient.lift_mk,
              SeparationQuotient.lift_mk, SeparationQuotient.lift_mk, map_mul]
        continuous_toFun := SeparationQuotient.continuous_lift (map_continuous χ) }
    refine ⟨χ', PontryaginDual.ext fun x ↦ ?_⟩
    exact SeparationQuotient.lift_mk hinv x
  have _ : CompactSpace (SeparationQuotient G) := isCompact_univ_iff.mp <| by
    rw [← SeparationQuotient.range_mk]
    exact isCompact_range SeparationQuotient.continuous_mk
  have _ : DiscreteTopology (PontryaginDual (SeparationQuotient G)) :=
    discreteTopology_pontryaginDual (SeparationQuotient G)
  let Ψ : PontryaginDual (PontryaginDual (SeparationQuotient G)) :=
    { toFun := fun ψ ↦ Φ (m ψ)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun ψ₁ ψ₂ ↦ by rw [map_mul, map_mul]
      continuous_toFun := continuous_of_discreteTopology }
  obtain ⟨g₀, hg₀⟩ := PontryaginDual.surjective_evalHom (G := SeparationQuotient G) Ψ
  obtain ⟨g, rfl⟩ := SeparationQuotient.surjective_mk g₀
  refine ⟨g, fun χ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := hm_surj χ
  have hval := congrArg (fun ω : PontryaginDual (PontryaginDual (SeparationQuotient G)) ↦ ω ψ) hg₀
  rw [PontryaginDual.evalHom_apply] at hval
  exact hval

end CompactEvaluation

/-! ### 2. Unimodular Semicharacter Extension -/

section UnimodularExtension

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private def muToCircle {μ : positiveCone G → ℂ}
    (hμ : IsSemiCharacter μ) (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) :
    positiveCone G →* Circle where
  toFun χ := ⟨μ χ, mem_sphere_zero_iff_norm.mpr (hμ_norm χ)⟩
  map_one' := Circle.ext hμ.map_one
  map_mul' χ ψ := Circle.ext (hμ.map_mul χ ψ)

private lemma muToCircle_coe {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) (χ : positiveCone G) :
    (muToCircle hμ hμ_norm χ : ℂ) = μ χ :=
  rfl

private def toCircleExtFun {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) (ζ : PontryaginDual G) : Circle :=
  if h : 1 ≤ ζ then muToCircle hμ hμ_norm ⟨ζ, (mem_positiveCone_iff G ζ).mpr h⟩
  else (muToCircle hμ hμ_norm
    ⟨ζ⁻¹, (mem_positiveCone_iff G ζ⁻¹).mpr (one_lt_inv'.mpr (lt_of_not_ge h)).le⟩)⁻¹

private lemma toCircleExtFun_eq_inv_mul {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) {ζ : PontryaginDual G}
    {a b : positiveCone G} (hζ : ζ = a.1⁻¹ * b.1) :
    toCircleExtFun hμ hμ_norm ζ = (muToCircle hμ hμ_norm a)⁻¹ * muToCircle hμ hμ_norm b := by
  dsimp only [toCircleExtFun]
  split_ifs with h
  · let c : positiveCone G := ⟨ζ, (mem_positiveCone_iff G ζ).mpr h⟩
    have hmul : a * c = b := Subtype.ext <| by
      change a.1 * ζ = b.1
      rw [hζ, ← mul_assoc, mul_inv_cancel, one_mul]
    have hmap : muToCircle hμ hμ_norm a * muToCircle hμ hμ_norm c = muToCircle hμ hμ_norm b := by
      rw [← map_mul, hmul]
    exact eq_inv_mul_iff_mul_eq.mpr hmap
  · let c : positiveCone G :=
      ⟨ζ⁻¹, (mem_positiveCone_iff G ζ⁻¹).mpr (one_lt_inv'.mpr (lt_of_not_ge h)).le⟩
    have hmul : b * c = a := Subtype.ext <| by
      change b.1 * ζ⁻¹ = a.1
      rw [hζ, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    have hmap : muToCircle hμ hμ_norm b * muToCircle hμ hμ_norm c = muToCircle hμ hμ_norm a := by
      rw [← map_mul, hmul]
    have h1 : muToCircle hμ hμ_norm a * (muToCircle hμ hμ_norm c)⁻¹ =
        muToCircle hμ hμ_norm b := by
      rw [← hmap, mul_assoc, mul_inv_cancel, mul_one]
    exact eq_inv_mul_iff_mul_eq.mpr h1

/-- Canonical extension of a unimodular generalized semicharacter
$\mu : \widehat{G}_+ \to \mathbb{T}$ to a group homomorphism
$\widetilde{\mu} : \widehat{G} \to \mathbb{T}$, satisfying
$\widetilde{\mu}(\chi^{-1}\chi') = \mu(\chi)^{-1}\mu(\chi')$. -/
def unimodularExt {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) : PontryaginDual G →* Circle where
  toFun := toCircleExtFun hμ hμ_norm
  map_one' := by
    rw [toCircleExtFun_eq_inv_mul hμ hμ_norm (a := 1) (b := 1) (by simp), map_one, inv_one,
      one_mul]
  map_mul' ζ₁ ζ₂ := by
    rcases le_or_gt 1 ζ₁ with h₁ | h₁ <;> rcases le_or_gt 1 ζ₂ with h₂ | h₂
    · let b₁ : positiveCone G := ⟨ζ₁, (mem_positiveCone_iff G ζ₁).mpr h₁⟩
      let b₂ : positiveCone G := ⟨ζ₂, (mem_positiveCone_iff G ζ₂).mpr h₂⟩
      have h12 : ζ₁ * ζ₂ = (1 * 1 : positiveCone G).1⁻¹ * (b₁ * b₂).1 := by simp [b₁, b₂]
      rw [toCircleExtFun_eq_inv_mul hμ hμ_norm h12,
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := 1) (b := b₁) (by simp [b₁]),
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := 1) (b := b₂) (by simp [b₂])]
      simp [map_mul]
    · let b₁ : positiveCone G := ⟨ζ₁, (mem_positiveCone_iff G ζ₁).mpr h₁⟩
      let a₂ : positiveCone G := ⟨ζ₂⁻¹, (mem_positiveCone_iff G ζ₂⁻¹).mpr (one_lt_inv'.mpr h₂).le⟩
      have h12 : ζ₁ * ζ₂ = (1 * a₂).1⁻¹ * (b₁ * 1).1 := by
        simp [b₁, a₂, mul_comm]
      rw [toCircleExtFun_eq_inv_mul hμ hμ_norm h12,
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := 1) (b := b₁) (by simp [b₁]),
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := a₂) (b := 1) (by simp [a₂])]
      simp [mul_comm]
    · let a₁ : positiveCone G := ⟨ζ₁⁻¹, (mem_positiveCone_iff G ζ₁⁻¹).mpr (one_lt_inv'.mpr h₁).le⟩
      let b₂ : positiveCone G := ⟨ζ₂, (mem_positiveCone_iff G ζ₂).mpr h₂⟩
      have h12 : ζ₁ * ζ₂ = (a₁ * 1).1⁻¹ * (1 * b₂).1 := by simp [a₁, b₂]
      rw [toCircleExtFun_eq_inv_mul hμ hμ_norm h12,
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := a₁) (b := 1) (by simp [a₁]),
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := 1) (b := b₂) (by simp [b₂])]
      simp
    · let a₁ : positiveCone G := ⟨ζ₁⁻¹, (mem_positiveCone_iff G ζ₁⁻¹).mpr (one_lt_inv'.mpr h₁).le⟩
      let a₂ : positiveCone G := ⟨ζ₂⁻¹, (mem_positiveCone_iff G ζ₂⁻¹).mpr (one_lt_inv'.mpr h₂).le⟩
      have h12 : ζ₁ * ζ₂ = (a₁ * a₂).1⁻¹ * (1 * 1 : positiveCone G).1 := by
        simp [a₁, a₂, mul_inv_rev, mul_comm]
      rw [toCircleExtFun_eq_inv_mul hμ hμ_norm h12,
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := a₁) (b := 1) (by simp [a₁]),
        toCircleExtFun_eq_inv_mul hμ hμ_norm (a := a₂) (b := 1) (by simp [a₂])]
      simp [map_mul, mul_inv_rev, mul_comm]

/-- `unimodularExt hμ hμ_norm` extends `μ` on `positiveCone G`. -/
@[simp]
theorem unimodularExt_apply_coe {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) (χ : positiveCone G) :
    (unimodularExt hμ hμ_norm χ.1 : ℂ) = μ χ := by
  change (toCircleExtFun hμ hμ_norm χ.1 : ℂ) = μ χ
  have h1 : χ.1 = (1 : positiveCone G).1⁻¹ * χ.1 := by simp
  rw [toCircleExtFun_eq_inv_mul hμ hμ_norm h1, map_one, inv_one, one_mul, muToCircle_coe]

/-- Formula for `unimodularExt` on quotients $\chi^{-1}\psi$ with
$\chi, \psi \in \widehat{G}_+$. -/
theorem unimodularExt_apply_inv_mul {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) (χ ψ : positiveCone G) :
    (unimodularExt hμ hμ_norm (χ.1⁻¹ * ψ.1) : ℂ) = (μ χ)⁻¹ * μ ψ := by
  change (toCircleExtFun hμ hμ_norm (χ.1⁻¹ * ψ.1) : ℂ) = (μ χ)⁻¹ * μ ψ
  rw [toCircleExtFun_eq_inv_mul hμ hμ_norm (a := χ) (b := ψ) rfl,
    Circle.coe_mul, Circle.coe_inv_eq_conj, muToCircle_coe, muToCircle_coe]
  congr 1
  have hsq : μ χ * starRingEnd ℂ (μ χ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm χ, one_pow, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right hsq

/-- Value of `unimodularExt` on the inverse of a positive character. -/
theorem unimodularExt_apply_inv_coe {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) (χ : positiveCone G) :
    (unimodularExt hμ hμ_norm χ.1⁻¹ : ℂ) = (μ χ)⁻¹ := by
  have h := unimodularExt_apply_inv_mul hμ hμ_norm χ 1
  rw [Submonoid.coe_one, mul_one, hμ.map_one, mul_one] at h
  exact h

/-- Every unimodular generalized semicharacter $\mu : \widehat{G}_+ \to \mathbb{T}$ on a compact
abelian group is realized as $\mu(\chi) = \chi(g)$ for some $g \in G$. -/
theorem exists_char_eq_of_isSemiCharacter_norm_one [IsTopologicalGroup G] [CompactSpace G]
    {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) :
    ∃ g : G, ∀ χ : positiveCone G, (χ.1 g : ℂ) = μ χ := by
  obtain ⟨g, hg⟩ := exists_eval_eq_of_compact (unimodularExt hμ hμ_norm)
  refine ⟨g, fun χ ↦ ?_⟩
  rw [hg χ.1, unimodularExt_apply_coe]

end UnimodularExtension

/-! ### 3. Theorem 2 (`thm2`): Characterization, Norm Formula, and Literal Erratum -/

section Theorem2

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private lemma norm_comp_linearIsometryEquiv {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : F →L[ℂ] H) (U : E ≃ₗᵢ[ℂ] F) :
    ‖T ∘L U.toLinearIsometry.toContinuousLinearMap‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    calc ‖(T ∘L U.toLinearIsometry.toContinuousLinearMap) x‖
        = ‖T (U x)‖ := rfl
      _ ≤ ‖T‖ * ‖U x‖ := T.le_opNorm (U x)
      _ = ‖T‖ * ‖x‖ := by rw [U.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    calc ‖T y‖
        = ‖(T ∘L U.toLinearIsometry.toContinuousLinearMap) (U.symm y)‖ := by
          simp
      _ ≤ ‖T ∘L U.toLinearIsometry.toContinuousLinearMap‖ * ‖U.symm y‖ :=
          (T ∘L U.toLinearIsometry.toContinuousLinearMap).le_opNorm (U.symm y)
      _ = ‖T ∘L U.toLinearIsometry.toContinuousLinearMap‖ * ‖y‖ := by
          rw [U.symm.norm_map]

/-- Operator norm identity for a Hankel operator precomposed with a Hardy translation:
$\|H_\varphi U_g\| = \mathrm{dist}_{L^\infty}(\varphi, H^\infty(G))$. -/
theorem norm_hankelOp_comp_translateHardy (g : G) (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    ‖hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap‖ =
      Metric.infDist φ (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) := by
  rw [norm_comp_linearIsometryEquiv, norm_hankelOp_eq_infDist_hInfty]

/-- Whenever $A = H_\varphi U_g$, $\|A\| = \mathrm{dist}_{L^\infty}(\varphi, H^\infty(G))$. -/
theorem thm2_norm_eq {A : HardySpace G →L[ℂ] NegHardySpace G}
    {g : G} {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hA : A = hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap) :
    ‖A‖ = Metric.infDist φ (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) := by
  rw [hA, norm_hankelOp_comp_translateHardy]

/-- Necessity direction of Theorem 2 (`main.tex:266-282`): every bounded $\mu$-Hankel operator
for a unimodular generalized semicharacter $\mu$ factors as
$A = H_\varphi \circ T_g$ with $\varphi \in L^\infty(G)$ and $\chi(g) = \mu(\chi)$ on
$\widehat{G}_+$. -/
theorem thm2_necessity {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1)
    {A : HardySpace G →L[ℂ] NegHardySpace G} {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (hA : IsMuHankel μ a A) :
    ∃ (g : G) (φ : Lp ℂ ∞ (TauCeti.haarProb G)),
      (∀ χ : positiveCone G, (χ.1 g : ℂ) = μ χ) ∧
        A = hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨g, hg⟩ := exists_char_eq_of_isSemiCharacter_norm_one hμ hμ_norm
  let U : HardySpace G ≃ₗᵢ[ℂ] HardySpace G := translateHardy G g
  let H : HardySpace G →L[ℂ] NegHardySpace G :=
    A ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  have hUinv_basis (χ : positiveCone G) :
      U.symm (hardyBasis G χ) = (χ.1 g : ℂ)⁻¹ • hardyBasis G χ := by
    have h1 := congrArg U.symm (translateHardy_hardyBasis g χ)
    rw [U.symm_apply_apply, map_smul] at h1
    have hmul := congrArg (fun x : HardySpace G ↦ (χ.1 g : ℂ)⁻¹ • x) h1
    rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul] at hmul
    exact hmul.symm
  have hH_entry (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ⟪negHardyBasis G ξ, H (hardyBasis G χ)⟫_ℂ = a (posConeMulStrict χ ξ) := by
    change ⟪negHardyBasis G ξ, A (U.symm (hardyBasis G χ))⟫_ℂ = _
    rw [hUinv_basis, map_smul, inner_smul_right, (isMuHankel_iff μ a A).mp hA χ ξ,
      ← hg χ, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  have hH_eq : IsHankelEq H := by
    rw [isHankelEq_def]
    intro χ
    refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ ψ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, posShift_hardyBasis, hH_entry]
    have hadj : (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L H)
        (hardyBasis G ψ) = (ContinuousLinearMap.adjoint (negShift χ)) (H (hardyBasis G ψ)) := by
      rw [adjoint_negShift χ]
      rfl
    rw [hadj, ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis, hH_entry]
    congr 1
    exact Subtype.ext (by
      simp only [coe_posConeMulStrict, Submonoid.coe_mul]
      rw [mul_assoc]
      exact mul_left_comm χ.1 ψ.1 ξ.1)
  obtain ⟨φ, hφ_eq, -⟩ := exists_hankelOp_eq_of_hankelEq hH_eq
  refine ⟨g, φ, hg, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hφ_eq]
  change A f = A (U.symm (U f))
  rw [U.symm_apply_apply]

private lemma isMuHankel_of_generalizedHankelEq {μ : positiveCone G → ℂ}
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hghe : ∀ χ : positiveCone G,
      A ∘L posShift χ =
        μ χ • (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L A)) :
    IsMuHankel μ (fun ξ ↦ ⟪negHardyBasis G ξ, A (hardyBasis G 1)⟫_ℂ) A := by
  rw [isMuHankel_iff]
  intro χ ξ
  have h1 : hardyBasis G χ = posShift χ (hardyBasis G 1) := by
    rw [posShift_hardyBasis, mul_one]
  have hstep := congrArg (fun T : HardySpace G →L[ℂ] NegHardySpace G ↦ T (hardyBasis G 1))
    (hghe χ)
  rw [ContinuousLinearMap.comp_apply, ← h1] at hstep
  rw [hstep, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
  congr 1
  have hadj : (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L A)
      (hardyBasis G 1) = (ContinuousLinearMap.adjoint (negShift χ)) (A (hardyBasis G 1)) := by
    rw [adjoint_negShift χ]
    rfl
  rw [hadj, ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis]
  congr 2
  exact Subtype.ext (coe_posConeMulStrict χ ξ).symm

/-- Explicit-symbol sufficiency for Theorem 2 (`main.tex:284-286`): if $\chi(g) = \mu(\chi)$ on
$\widehat{G}_+$, then $H_\varphi \circ T_g$ satisfies the generalized Hankel equation and is
$\mu$-Hankel with symbol $\xi \mapsto \widehat{\varphi}(\xi^{-1})$. -/
theorem isMuHankel_hankelOp_comp_translateHardy {μ : positiveCone G → ℂ} {g : G}
    (φ : Lp ℂ ∞ (TauCeti.haarProb G)) (hg : ∀ χ : positiveCone G, (χ.1 g : ℂ) = μ χ) :
    IsMuHankel μ (fun ξ ↦ PontryaginDual.fourierCoeff (φ : G → ℂ) ξ.1⁻¹)
      (hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap) := by
  have hghe : ∀ χ : positiveCone G,
      (hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap) ∘L
          posShift χ =
        μ χ • (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L
          (hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap)) := by
    intro χ
    rw [ContinuousLinearMap.comp_assoc, translateHardy_comp_posShift g χ, hg χ,
      ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
      (isHankelEq_def _).mp (isHankelEq_hankelOp φ) χ]
    simp only [ContinuousLinearMap.comp_assoc]
  have hmu := isMuHankel_of_generalizedHankelEq hghe
  have ha_eq : (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦
        ⟪negHardyBasis G ξ,
          (hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap)
            (hardyBasis G 1)⟫_ℂ) =
      fun ξ ↦ PontryaginDual.fourierCoeff (φ : G → ℂ) ξ.1⁻¹ := by
    funext ξ
    change ⟪negHardyBasis G ξ, hankelOp G φ (translateHardy G g (hardyBasis G 1))⟫_ℂ = _
    rw [translateHardy_hardyBasis, Submonoid.coe_one, PontryaginDual.one_apply, Circle.coe_one,
      one_smul, inner_negHardyBasis_hankelOp_hardyBasis, Submonoid.coe_one, one_mul]
  rwa [ha_eq] at hmu

/-- Sufficiency direction of Theorem 2 (`main.tex:284-286`): if $A = H_\varphi \circ T_g$ with
$\chi(g) = \mu(\chi)$ on $\widehat{G}_+$, then $A$ is $\mu$-Hankel. -/
theorem thm2_sufficiency {μ : positiveCone G → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    {g : G} {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hg : ∀ χ : positiveCone G, (χ.1 g : ℂ) = μ χ)
    (hA : A = hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap) :
    ∃ a : {ξ : PontryaginDual G // 1 < ξ} → ℂ, IsMuHankel μ a A :=
  ⟨_, hA ▸ isMuHankel_hankelOp_comp_translateHardy φ hg⟩

/-- **Repaired Theorem 2** (`main.tex:260-264`): for a unimodular generalized semicharacter
$\mu : \widehat{G}_+ \to \mathbb{T}$, a bounded operator $A : H^2(G) \to H^2_-(G)$ is
$\mu$-Hankel if and only if $A = H_\varphi \circ T_g$ for some $g \in G$ satisfying
$\chi(g) = \mu(\chi)$ on $\widehat{G}_+$ and some $\varphi \in L^\infty(G)$. -/
theorem thm2_repaired {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    (∃ a : {ξ : PontryaginDual G // 1 < ξ} → ℂ, IsMuHankel μ a A) ↔
      ∃ (g : G) (φ : Lp ℂ ∞ (TauCeti.haarProb G)),
        (∀ χ : positiveCone G, (χ.1 g : ℂ) = μ χ) ∧
          A = hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap :=
  ⟨fun ⟨_, hA⟩ ↦ thm2_necessity hμ hμ_norm hA,
   fun ⟨_, _, hg, hA⟩ ↦ thm2_sufficiency hg hA⟩

end Theorem2

section CircleCounterexample

open scoped Papers.arxiv_2208_06215

/-- **Case-1 erratum counterexample for literal Theorem 2** (`main.tex:260-264`): without
requiring $\chi(g) = \mu(\chi)$ on $\widehat{G}_+$, an operator $A = H_\varphi \circ T_g$ with
$\varphi \in L^\infty(G)$ and $g \in G$ need not be $\mu$-Hankel. On `Circle` with $\mu \equiv 1$,
$g = -1$, and $\varphi(z) = z^{-2}$, $\mu$ is a unimodular generalized semicharacter, yet
$A = H_\varphi \circ T_{-1}$ fails to be $\mu$-Hankel for any symbol $a$. -/
theorem thm2_literal_counterexample :
    let μ : positiveCone Circle → ℂ := fun _ ↦ 1
    let g : Circle := -1
    let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-2))
    let A : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
      hankelOp Circle φ ∘L (translateHardy Circle g).toLinearIsometry.toContinuousLinearMap
    IsSemiCharacter μ ∧ (∀ χ : positiveCone Circle, ‖μ χ‖ = 1) ∧
      ¬ ∃ a : {ξ : PontryaginDual Circle // 1 < ξ} → ℂ, IsMuHankel μ a A := by
  dsimp only
  refine ⟨isSemiCharacter_const_one, fun _ ↦ norm_one, ?_⟩
  rintro ⟨a, ha⟩
  let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-2))
  let A : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
    hankelOp Circle φ ∘L
      (translateHardy Circle (-1 : Circle)).toLinearIsometry.toContinuousLinearMap
  have hfour :
      PontryaginDual.fourierCoeff (φ : Circle → ℂ) (PontryaginDual.zpowHom (-2)) = 1 := by
    have hcongr : PontryaginDual.fourierCoeff (φ : Circle → ℂ) (PontryaginDual.zpowHom (-2)) =
        PontryaginDual.fourierCoeff (PontryaginDual.toContinuousMap (PontryaginDual.zpowHom (-2)))
          (PontryaginDual.zpowHom (-2)) := by
      rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_charToLinfty (PontryaginDual.zpowHom (-2))] with z hz
      rw [hz, PontryaginDual.toContinuousMap_apply]
    rw [hcongr, PontryaginDual.fourierCoeff_toContinuousMap]
    simp
  have h1 : ⟪negHardyBasis Circle (circleStrictChar 1), A (hardyBasis Circle 1)⟫_ℂ = 1 := by
    change ⟪negHardyBasis Circle (circleStrictChar 1),
      hankelOp Circle φ (translateHardy Circle (-1 : Circle) (hardyBasis Circle 1))⟫_ℂ = 1
    rw [translateHardy_hardyBasis, Submonoid.coe_one, PontryaginDual.one_apply, Circle.coe_one,
      one_smul, inner_negHardyBasis_hankelOp_hardyBasis]
    have hinv : ((1 : positiveCone Circle).1 * (circleStrictChar 1).1)⁻¹ =
        PontryaginDual.zpowHom (-2) := by
      rw [Submonoid.coe_one, one_mul, coe_circleStrictChar, ← PontryaginDual.zpowHom_neg]
      norm_num
    rw [hinv, hfour]
  have h2 : ⟪negHardyBasis Circle (circleStrictChar 0),
      A (hardyBasis Circle (circlePosChar 1))⟫_ℂ = -1 := by
    change ⟪negHardyBasis Circle (circleStrictChar 0),
      hankelOp Circle φ
        (translateHardy Circle (-1 : Circle) (hardyBasis Circle (circlePosChar 1)))⟫_ℂ = -1
    rw [translateHardy_hardyBasis, coe_circlePosChar, PontryaginDual.zpowHom_apply, Nat.cast_one,
      zpow_one, Circle.coe_neg, Circle.coe_one, map_smul, inner_smul_right,
      inner_negHardyBasis_hankelOp_hardyBasis]
    have hinv : ((circlePosChar 1).1 * (circleStrictChar 0).1)⁻¹ =
        PontryaginDual.zpowHom (-2) := by
      rw [coe_circlePosChar, coe_circleStrictChar, ← PontryaginDual.zpowHom_add,
        ← PontryaginDual.zpowHom_neg]
      norm_num
    rw [hinv, hfour, mul_one]
  have ha1 := (isMuHankel_iff (fun _ ↦ 1) a A).mp ha 1 (circleStrictChar 1)
  have ha2 := (isMuHankel_iff (fun _ ↦ 1) a A).mp ha (circlePosChar 1) (circleStrictChar 0)
  have heq_idx : posConeMulStrict (1 : positiveCone Circle) (circleStrictChar 1) =
      posConeMulStrict (circlePosChar 1) (circleStrictChar 0) := by
    refine Subtype.ext ?_
    simp only [coe_posConeMulStrict, Submonoid.coe_one, one_mul, coe_circlePosChar,
      coe_circleStrictChar, ← PontryaginDual.zpowHom_add]
    norm_num
  rw [h1, one_mul] at ha1
  rw [h2, one_mul, ← heq_idx] at ha2
  have hcontra : (1 : ℂ) = -1 := ha1.trans ha2.symm
  norm_num at hcontra

/-- Positive joint-satisfiability witness on `Circle` for Theorem 2 and Corollary 1: for the
nonconstant unimodular semicharacter $\mu(\chi) = \chi(-1)$ and
$\varphi(z) = z^{-1}$, the operator $A = H_\varphi \circ T_{-1}$ is a nonzero compact $\mu$-Hankel
operator of norm `1`. -/
theorem thm2_circle_witness :
    let μ : positiveCone Circle → ℂ := fun χ ↦ (χ.1 (-1 : Circle) : ℂ)
    let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-1))
    let A : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
      hankelOp Circle φ ∘L
        (translateHardy Circle (-1 : Circle)).toLinearIsometry.toContinuousLinearMap
    IsSemiCharacter μ ∧ (∀ χ : positiveCone Circle, ‖μ χ‖ = 1) ∧
      (∃ a : {ξ : PontryaginDual Circle // 1 < ξ} → ℂ, IsMuHankel μ a A) ∧
      IsCompactOperator A ∧ A ≠ 0 ∧ ‖A‖ = 1 := by
  dsimp only
  let μ : positiveCone Circle → ℂ := fun χ ↦ (χ.1 (-1 : Circle) : ℂ)
  let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-1))
  let A : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
    hankelOp Circle φ ∘L
      (translateHardy Circle (-1 : Circle)).toLinearIsometry.toContinuousLinearMap
  have hμ : IsSemiCharacter μ := (isSemiCharacter_iff μ).mpr
    ⟨by simp [μ], fun χ ψ ↦ by simp [μ, PontryaginDual.mul_apply, Circle.coe_mul]⟩
  have hμ_norm : ∀ χ : positiveCone Circle, ‖μ χ‖ = 1 := fun χ ↦ Circle.norm_coe _
  have hA_mu : ∃ a : {ξ : PontryaginDual Circle // 1 < ξ} → ℂ, IsMuHankel μ a A :=
    thm2_sufficiency (fun _ ↦ rfl) rfl
  have hχ₁ := zpowHom_one_isLeast_strictPosCone
  let χ₁Strict : {ξ : PontryaginDual Circle // 1 < ξ} :=
    ⟨PontryaginDual.zpowHom 1, (mem_strictPosCone_iff Circle _).mp hχ₁.1⟩
  have hrank : hankelOp Circle φ =
      InnerProductSpace.rankOne ℂ (negHardyBasis Circle χ₁Strict) (hardyBasis Circle 1) := by
    dsimp [φ]
    rw [PontryaginDual.zpowHom_neg 1]
    exact hankelOp_charToLinfty_least_inv hχ₁
  have hH_comp : IsCompactOperator (hankelOp Circle φ) := by
    let v := negHardyBasis Circle χ₁Strict
    let u := hardyBasis Circle 1
    rw [hrank]
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (InnerProductSpace.rankOne ℂ v u).toLinearMap one_pos).mpr ?_
    let K : Set (NegHardySpace Circle) := (fun c : ℂ ↦ c • v) '' Metric.closedBall 0 ‖u‖
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) ‖u‖).image (continuous_id.smul continuous_const)
    refine hK_comp.of_isClosed_subset isClosed_closure
      (hK_comp.isClosed.closure_subset_iff.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟪u, x⟫_ℂ, ?_, (InnerProductSpace.rankOne_apply v u x).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (norm_inner_le_norm u x).trans (mul_le_of_le_one_right (norm_nonneg u) hx)
  have hA_comp : IsCompactOperator A := hH_comp.comp_clm _
  have hA_norm : ‖A‖ = 1 := by
    change ‖hankelOp Circle φ ∘L
        (translateHardy Circle (-1 : Circle)).toLinearIsometry.toContinuousLinearMap‖ = 1
    rw [norm_comp_linearIsometryEquiv, hrank, InnerProductSpace.norm_rankOne,
      (negHardyBasis Circle).orthonormal.norm_eq_one χ₁Strict,
      (hardyBasis Circle).orthonormal.norm_eq_one 1, mul_one]
  have hA_ne : A ≠ 0 := ne_of_apply_ne norm (by rw [hA_norm, norm_zero]; exact one_ne_zero)
  exact ⟨hμ, hμ_norm, hA_mu, hA_comp, hA_ne, hA_norm⟩

end CircleCounterexample

/-! ### 4. Corollary 1 (`cor1`): Nonzero Compact $\mu$-Hankel Operators -/

section Corollary1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- **Corollary 1** (`main.tex:290-294`): when $|\mu(\chi)| = 1$ for all $\chi \in \widehat{G}_+$,
a nonzero compact $\mu$-Hankel operator on $G$ exists if and only if $\widehat{G}$ has a least
strictly positive element (`HasLeastPosChar G`). -/
theorem cor1 {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hμ_norm : ∀ χ : positiveCone G, ‖μ χ‖ = 1) :
    (∃ (A : HardySpace G →L[ℂ] NegHardySpace G)
        (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ),
        IsMuHankel μ a A ∧ IsCompactOperator A ∧ A ≠ 0) ↔
      HasLeastPosChar G := by
  constructor
  · rintro ⟨A, a, hA, hcomp, hne⟩
    obtain ⟨g, φ, -, hA_eq⟩ := thm2_necessity hμ hμ_norm hA
    have hH_eq : hankelOp G φ =
        A ∘L (translateHardy G g).symm.toLinearIsometry.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [hA_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    have hH_comp : IsCompactOperator (hankelOp G φ) := by
      rw [hH_eq]
      exact hcomp.comp_clm _
    have hH_ne : hankelOp G φ ≠ 0 := by
      intro hzero
      apply hne
      rw [hA_eq, hzero, ContinuousLinearMap.zero_comp]
    exact (exists_ne_zero_isCompactOperator_hankelOp_iff G).mp ⟨φ, hH_comp, hH_ne⟩
  · intro hleast
    obtain ⟨φ, hcomp, hne⟩ := (exists_ne_zero_isCompactOperator_hankelOp_iff G).mpr hleast
    obtain ⟨g, hg⟩ := exists_char_eq_of_isSemiCharacter_norm_one hμ hμ_norm
    let A : HardySpace G →L[ℂ] NegHardySpace G :=
      hankelOp G φ ∘L (translateHardy G g).toLinearIsometry.toContinuousLinearMap
    obtain ⟨a, ha⟩ := thm2_sufficiency hg (rfl : A = _)
    have hA_comp : IsCompactOperator A := hcomp.comp_clm _
    have hA_ne : A ≠ 0 := by
      intro hzero
      apply hne
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have h1 := congrArg (fun T : HardySpace G →L[ℂ] NegHardySpace G ↦
        T ((translateHardy G g).symm f)) hzero
      simp only [A, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
        zero_apply] at h1
      exact h1
    exact ⟨A, a, ha, hA_comp, hA_ne⟩

end Corollary1

end Papers.arxiv_2208_06215
