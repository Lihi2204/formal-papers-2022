module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.Characteristics
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curvilinear Parallelogram Identity and Mean-Value Property

This module formalizes Lemma 1 (integral representation, Eq. (3.1)), Theorem 1 (the curvilinear
parallelogram identity, Eq. (4.1), including an oriented boundary-closure extension), and
Theorem 2 (the converse mean-value theorem) from Sections 3 and 4 of
`char_pal_gen.tex`.

## Main declarations

* `charParallelogram_inter_eq_image_inv`, `isCharVertex_gammaInv`,
  `areOppositeVertices_gammaInv`: geometric identification of `Π ∩ Ω` and vertices `A, B, C, D`.
* `continuousOn_kernelKTilde_of_solution`: continuity of `K̃` along `C²` functions on `Ω'`.
* `lemma_3_1`: Lemma 1 (Eq. (3.1)), equivalence between Eq. (2.1) for `C²` functions and the
  characteristic integral representation.
* `theorem_4_1`, `theorem_4_1_oriented`, `theorem_4_1_rect_boundary`,
  `theorem_4_1_rect_boundary_oriented`, `theorem_4_1_closure`: Theorem 1 (Eq. (4.1)) and its
  oriented / boundary-limit extensions.
* `tendsto_avg_rect_integral`, `tendsto_diffQuot_rect_partialX₁X₂`, `theorem_4_2`: Theorem 2,
  converse characterizing `C²` solutions of Eq. (2.1) by Eq. (4.1).

## Source correspondence

* `char_pal_gen.tex`:
  - Section 3 (, , lines 163–206): `lemma_3_1`.
  - Section 4 (, , lines 227–258): `theorem_4_1`,
    `theorem_4_1_oriented`, `theorem_4_1_closure`.
  - Section 4 (, lines 260–328): `tendsto_avg_rect_integral`,
    `tendsto_diffQuot_rect_partialX₁X₂`, `theorem_4_2`.

## Formalization Notes

None in the mathematical claims; in `char_pal_gen.tex` lines 228 and 262 the fourth vertex label
`D` is omitted before its tuple `(\gamma_1^{-1}(l_2, r_1), \gamma_2^{-1}(l_2, r_1))`, and line
254 labels Eq. (4.3) as .
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Parallelogram geometry and kernel continuity -/

section GeometryAndContinuity

/-- Inside `Ω`, the curvilinear parallelogram `Π ∩ Ω` is the `γInv`-image of `[l₁, l₂] × [r₁, r₂]`
whenever `[l₁, l₂] × [r₁, r₂] ⊆ Ω'`. -/
theorem charParallelogram_inter_eq_image_inv {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {l₁ l₂ r₁ r₂ : ℝ} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (hrect : Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ Ω') :
    charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω = γInv '' (Icc l₁ l₂ ×ˢ Icc r₁ r₂) := by
  ext x
  constructor
  · rintro ⟨hxP, hxΩ⟩
    rw [mem_charParallelogram_iff] at hxP
    exact ⟨(γ₁ x, γ₂ x), hxP, hd.left_inv hxΩ⟩
  · rintro ⟨z, hz, rfl⟩
    have hzΩ' : z ∈ Ω' := hrect hz
    refine ⟨?_, hd.mapsTo_inv hzΩ'⟩
    have hinv := hd.right_inv hzΩ'
    have h1 : γ₁ (γInv z) = z.1 := congrArg Prod.fst hinv
    have h2 : γ₂ (γInv z) = z.2 := congrArg Prod.snd hinv
    rw [mem_charParallelogram_iff, h1, h2]
    exact hz

/-- Corner images under `γInv` are vertices of `charParallelogram`. -/
theorem isCharVertex_gammaInv {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {l₁ l₂ r₁ r₂ y₁ y₂ : ℝ} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (hy₁ : y₁ = l₁ ∨ y₁ = l₂) (hy₂ : y₂ = r₁ ∨ y₂ = r₂) (hz : (y₁, y₂) ∈ Ω') :
    IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ (γInv (y₁, y₂)) := by
  have hinv := hd.right_inv hz
  have h1 : γ₁ (γInv (y₁, y₂)) = y₁ := congrArg Prod.fst hinv
  have h2 : γ₂ (γInv (y₁, y₂)) = y₂ := congrArg Prod.snd hinv
  rw [isCharVertex_iff, h1, h2]
  exact ⟨hy₁, hy₂⟩

/-- Opposite corner images `(l₁, r₁)` and `(l₂, r₂)` under `γInv` are opposite vertices when
`l₁ ≠ l₂` and `r₁ ≠ r₂`. -/
theorem areOppositeVertices_gammaInv {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {l₁ l₂ r₁ r₂ : ℝ} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (hl : l₁ ≠ l₂) (hr : r₁ ≠ r₂) (hz₁ : (l₁, r₁) ∈ Ω') (hz₂ : (l₂, r₂) ∈ Ω') :
    AreOppositeVertices γ₁ γ₂ l₁ l₂ r₁ r₂ (γInv (l₁, r₁)) (γInv (l₂, r₂)) := by
  have hinv₁ := hd.right_inv hz₁
  have hinv₂ := hd.right_inv hz₂
  have h11 : γ₁ (γInv (l₁, r₁)) = l₁ := congrArg Prod.fst hinv₁
  have h12 : γ₂ (γInv (l₁, r₁)) = r₁ := congrArg Prod.snd hinv₁
  have h21 : γ₁ (γInv (l₂, r₂)) = l₂ := congrArg Prod.fst hinv₂
  have h22 : γ₂ (γInv (l₂, r₂)) = r₂ := congrArg Prod.snd hinv₂
  rw [areOppositeVertices_iff, h11, h12, h21, h22]
  exact ⟨isCharVertex_gammaInv hd (Or.inl rfl) (Or.inl rfl) hz₁,
    isCharVertex_gammaInv hd (Or.inr rfl) (Or.inr rfl) hz₂, hl, hr⟩

/-- `partialX₁X₂ (u ∘ γInv) z` equals `kernelKTilde` at `z ∈ Ω'` whenever `u` solves Eq. (2.1) at
`γInv z`. -/
private lemma partialX₁X₂_comp_inv_eq_kernelKTilde {a b c : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') (hu : ContDiffOn ℝ 2 u Ω)
    {z : ℝ × ℝ} (hz : z ∈ Ω')
    (hsol : hyperbolicOp a b c u (γInv z) =
      f (γInv z, (u (γInv z), partialX₁ u (γInv z), partialX₂ u (γInv z)))) :
    partialX₁X₂ (u ∘ γInv) z =
      kernelKTilde a b c f γ₁ γ₂ γInv z
        (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z)) := by
  have hx : γInv z ∈ Ω := hd.mapsTo_inv hz
  have hzx : (γ₁ (γInv z), γ₂ (γInv z)) = z := hd.right_inv hz
  have hux_diff : DifferentiableAt ℝ u (γInv z) :=
    (hu.contDiffAt (hd.isOpen_dom.mem_nhds hx)).differentiableAt (by norm_num)
  have hcomp := hyperbolicOp_comp_eq h₁ h₂ hd hu hx
  have hp1 := partialX₁_comp_inv hd hx hux_diff
  have hp2 := partialX₂_comp_inv hd hx hux_diff
  rw [hzx] at hcomp hp1 hp2
  have hbeta : betaCoeff a b c γ₁ γ₂ (γInv z) ≠ 0 := betaCoeff_ne_zero hhyp h₁ h₂ hd hx
  rw [hp1, hp2] at hcomp
  have hK : betaCoeff a b c γ₁ γ₂ (γInv z) * partialX₁X₂ (u ∘ γInv) z =
      kernelK a b c f γ₁ γ₂ γInv z (u (γInv z))
        (partialX₁ u (γInv z)) (partialX₂ u (γInv z)) := by
    rw [kernelK_apply]
    linarith [hsol, hcomp]
  rw [kernelKTilde_apply, ← hK, ← mul_assoc, inv_mul_cancel₀ hbeta, one_mul]

/-- Conversely, if `partialX₁X₂ (u ∘ γInv) (γ₁ x, γ₂ x)` equals `kernelKTilde`, then `u` satisfies
Eq. (2.1) at `x ∈ Ω`. -/
private lemma hyperbolicOp_eq_of_partialX₁X₂_comp_inv_eq {a b c : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') (hu : ContDiffOn ℝ 2 u Ω)
    {x : ℝ × ℝ} (hx : x ∈ Ω)
    (heq : partialX₁X₂ (u ∘ γInv) (γ₁ x, γ₂ x) =
      kernelKTilde a b c f γ₁ γ₂ γInv (γ₁ x, γ₂ x)
        (u x) (partialX₁ u x) (partialX₂ u x)) :
    hyperbolicOp a b c u x = f (x, (u x, partialX₁ u x, partialX₂ u x)) := by
  have hux_diff : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hd.isOpen_dom.mem_nhds hx)).differentiableAt (by norm_num)
  have hcomp := hyperbolicOp_comp_eq h₁ h₂ hd hu hx
  have hp1 := partialX₁_comp_inv hd hx hux_diff
  have hp2 := partialX₂_comp_inv hd hx hux_diff
  have hbeta : betaCoeff a b c γ₁ γ₂ x ≠ 0 := betaCoeff_ne_zero hhyp h₁ h₂ hd hx
  rw [heq, kernelKTilde_apply, kernelK_apply, hd.left_inv hx, ← mul_assoc,
    mul_inv_cancel₀ hbeta, one_mul, hp1, hp2] at hcomp
  linarith [hcomp]

/-- Continuity of `hyperbolicOp a b c v` on an open set `Ω`. -/
private lemma continuousOn_hyperbolicOp {a b c v : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) (hc : ContinuousOn c Ω)
    (hv : ContDiffOn ℝ 2 v Ω) :
    ContinuousOn (hyperbolicOp a b c v) Ω := by
  have h11 := continuousOn_partialX₁X₁ hΩ hv
  have h12 := continuousOn_partialX₁X₂ hΩ hv
  have h22 := continuousOn_partialX₂X₂ hΩ hv
  have heq : EqOn (hyperbolicOp a b c v)
      (fun x ↦ a x * partialX₁X₁ v x + 2 * b x * partialX₁X₂ v x +
        c x * partialX₂X₂ v x) Ω :=
    fun x _ ↦ hyperbolicOp_apply a b c v x
  exact (((ha.mul h11).add ((continuousOn_const.mul hb).mul h12)).add (hc.mul h22)).congr heq

/-- Continuity of `z ↦ kernelKTilde ... z (u (γInv z)) (∂₁ u (γInv z)) (∂₂ u (γInv z))` on `Ω'`.
-/
theorem continuousOn_kernelKTilde_of_solution {a b c : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) (hc : ContinuousOn c Ω)
    (hf : ContinuousOn f (Ω ×ˢ univ)) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fun z ↦ kernelKTilde a b c f γ₁ γ₂ γInv z
      (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))) Ω' := by
  have hΩ := hd.isOpen_dom
  have hΩ' := hd.isOpen_codom
  have hinv_cont : ContinuousOn γInv Ω' := hd.contDiffOn_inv.continuousOn
  have hmaps : MapsTo γInv Ω' Ω := hd.mapsTo_inv
  have hu_cont : ContinuousOn (fun z ↦ u (γInv z)) Ω' := hu.continuousOn.comp hinv_cont hmaps
  have hu1_cont : ContinuousOn (fun z ↦ partialX₁ u (γInv z)) Ω' :=
    (continuousOn_partialX₁ hΩ (hu.of_le (by norm_num))).comp hinv_cont hmaps
  have hu2_cont : ContinuousOn (fun z ↦ partialX₂ u (γInv z)) Ω' :=
    (continuousOn_partialX₂ hΩ (hu.of_le (by norm_num))).comp hinv_cont hmaps
  have hf_comp : ContinuousOn (fun z ↦ f (γInv z, (u (γInv z), partialX₁ u (γInv z),
      partialX₂ u (γInv z)))) Ω' :=
    hf.comp (hinv_cont.prodMk (hu_cont.prodMk (hu1_cont.prodMk hu2_cont)))
      fun z hz ↦ ⟨hmaps hz, mem_univ _⟩
  have hA1 : ContinuousOn (fun z ↦ hyperbolicOp a b c γ₁ (γInv z)) Ω' :=
    (continuousOn_hyperbolicOp hΩ ha hb hc hd.contDiffOn_γ₁).comp hinv_cont hmaps
  have hA2 : ContinuousOn (fun z ↦ hyperbolicOp a b c γ₂ (γInv z)) Ω' :=
    (continuousOn_hyperbolicOp hΩ ha hb hc hd.contDiffOn_γ₂).comp hinv_cont hmaps
  have hj11 : ContinuousOn (partialX₁ (fun w ↦ (γInv w).1)) Ω' :=
    continuousOn_partialX₁ hΩ' (hd.contDiffOn_γ₁Inv.of_le (by norm_num))
  have hj12 : ContinuousOn (partialX₁ (fun w ↦ (γInv w).2)) Ω' :=
    continuousOn_partialX₁ hΩ' (hd.contDiffOn_γ₂Inv.of_le (by norm_num))
  have hj21 : ContinuousOn (partialX₂ (fun w ↦ (γInv w).1)) Ω' :=
    continuousOn_partialX₂ hΩ' (hd.contDiffOn_γ₁Inv.of_le (by norm_num))
  have hj22 : ContinuousOn (partialX₂ (fun w ↦ (γInv w).2)) Ω' :=
    continuousOn_partialX₂ hΩ' (hd.contDiffOn_γ₂Inv.of_le (by norm_num))
  have hK_cont : ContinuousOn (fun z ↦ kernelK a b c f γ₁ γ₂ γInv z
      (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))) Ω' := by
    have heq : EqOn (fun z ↦ kernelK a b c f γ₁ γ₂ γInv z
          (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z)))
        (fun z ↦ f (γInv z, (u (γInv z), partialX₁ u (γInv z), partialX₂ u (γInv z))) -
          hyperbolicOp a b c γ₁ (γInv z) *
            (partialX₁ u (γInv z) * partialX₁ (fun w ↦ (γInv w).1) z +
              partialX₂ u (γInv z) * partialX₁ (fun w ↦ (γInv w).2) z) -
          hyperbolicOp a b c γ₂ (γInv z) *
            (partialX₁ u (γInv z) * partialX₂ (fun w ↦ (γInv w).1) z +
              partialX₂ u (γInv z) * partialX₂ (fun w ↦ (γInv w).2) z)) Ω' :=
      fun z _ ↦ kernelK_apply ..
    exact ((hf_comp.sub (hA1.mul ((hu1_cont.mul hj11).add (hu2_cont.mul hj12)))).sub
      (hA2.mul ((hu1_cont.mul hj21).add (hu2_cont.mul hj22)))).congr heq
  have hg11 : ContinuousOn (partialX₁ γ₁) Ω :=
    continuousOn_partialX₁ hΩ (hd.contDiffOn_γ₁.of_le (by norm_num))
  have hg12 : ContinuousOn (partialX₂ γ₁) Ω :=
    continuousOn_partialX₂ hΩ (hd.contDiffOn_γ₁.of_le (by norm_num))
  have hg21 : ContinuousOn (partialX₁ γ₂) Ω :=
    continuousOn_partialX₁ hΩ (hd.contDiffOn_γ₂.of_le (by norm_num))
  have hg22 : ContinuousOn (partialX₂ γ₂) Ω :=
    continuousOn_partialX₂ hΩ (hd.contDiffOn_γ₂.of_le (by norm_num))
  have hbeta_cont : ContinuousOn (fun z ↦ betaCoeff a b c γ₁ γ₂ (γInv z)) Ω' := by
    have hbetaΩ : ContinuousOn (betaCoeff a b c γ₁ γ₂) Ω := by
      have heq : EqOn (betaCoeff a b c γ₁ γ₂)
          (fun x ↦ 2 * (a x * partialX₁ γ₁ x * partialX₁ γ₂ x +
            b x * (partialX₂ γ₂ x * partialX₁ γ₁ x + partialX₂ γ₁ x * partialX₁ γ₂ x) +
            c x * partialX₂ γ₁ x * partialX₂ γ₂ x)) Ω :=
        fun x _ ↦ betaCoeff_apply ..
      exact (continuousOn_const.mul
        ((((ha.mul hg11).mul hg21).add (hb.mul ((hg22.mul hg11).add (hg12.mul hg21)))).add
          ((hc.mul hg12).mul hg22))).congr heq
    exact hbetaΩ.comp hinv_cont hmaps
  have hbeta_inv_cont : ContinuousOn (fun z ↦ (betaCoeff a b c γ₁ γ₂ (γInv z))⁻¹) Ω' :=
    hbeta_cont.inv₀ fun z hz ↦ betaCoeff_ne_zero hhyp h₁ h₂ hd (hmaps hz)
  exact (hbeta_inv_cont.mul hK_cont).congr fun z _ ↦
    kernelKTilde_apply a b c f γ₁ γ₂ γInv z
      (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))

end GeometryAndContinuity

/-! ### Lemma 1 (Integral Representation, Eq. (3.1)) -/

section Lemma1

/-- **Lemma 1 (Eq. (3.1))**: Let `Π ∩ Ω` be a curvilinear characteristic parallelogram with
`[l₁, l₂] × [r₁, r₂] ⊆ Ω'` (`l₁ < l₂`, `r₁ < r₂`), `(l⁽⁰⁾, r⁽⁰⁾) ∈ [l₁, l₂] × [r₁, r₂]`,
`a, b, c ∈ C²(Ω)`, `f ∈ C¹(Ω × ℝ³)`, and `u ∈ C²(Ω)`. Then `u` satisfies Eq. (2.1) on `Π ∩ Ω` if
and only if `u` admits the characteristic integral representation (3.1) for some
`g₁ ∈ C²([l₁, l₂])`, `g₂ ∈ C²([r₁, r₂])`. -/
theorem lemma_3_1 {a b c : ℝ × ℝ → ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    {l₁ l₂ r₁ r₂ l₀ r₀ : ℝ} (hl : l₁ < l₂) (hr : r₁ < r₂)
    (hl₀ : l₀ ∈ Icc l₁ l₂) (hr₀ : r₀ ∈ Icc r₁ r₂)
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') (hrect : Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ Ω')
    (ha : ContDiffOn ℝ 2 a Ω) (hb : ContDiffOn ℝ 2 b Ω) (hc : ContDiffOn ℝ 2 c Ω)
    (hf : ContDiffOn ℝ 1 f (Ω ×ˢ univ)) (hu : ContDiffOn ℝ 2 u Ω) :
    IsSemilinearSolution a b c f u (charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω) ↔
      ∃ g₁ g₂ : ℝ → ℝ, ContDiffOn ℝ 2 g₁ (Icc l₁ l₂) ∧ ContDiffOn ℝ 2 g₂ (Icc r₁ r₂) ∧
        ∀ x ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω,
          u x = g₁ (γ₁ x) + g₂ (γ₂ x) +
            ∫ z₁ in l₀..γ₁ x, ∫ z₂ in r₀..γ₂ x,
              kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
                (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂)))
                (partialX₂ u (γInv (z₁, z₂))) := by
  set v : ℝ × ℝ → ℝ := u ∘ γInv
  set W : ℝ × ℝ → ℝ := fun z ↦ kernelKTilde a b c f γ₁ γ₂ γInv z
    (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))
  have hv_c2 : ContDiffOn ℝ 2 v Ω' := hu.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hW_cont : ContinuousOn W Ω' := continuousOn_kernelKTilde_of_solution hhyp h₁ h₂ hd
    ha.continuousOn hb.continuousOn hc.continuousOn hf.continuousOn hu
  constructor
  · intro hsol
    refine ⟨fun y₁ ↦ v (y₁, r₀), fun y₂ ↦ v (l₀, y₂) - v (l₀, r₀), ?_, ?_, fun x hx ↦ ?_⟩
    · exact hv_c2.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun y₁ hy₁ ↦ hrect ⟨hy₁, hr₀⟩
    · exact (hv_c2.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y₂ hy₂ ↦ hrect ⟨hl₀, hy₂⟩).sub contDiffOn_const
    · have hxP := (mem_charParallelogram_iff ..).mp hx.1
      have hsub : uIcc l₀ (γ₁ x) ×ˢ uIcc r₀ (γ₂ x) ⊆ Icc l₁ l₂ ×ˢ Icc r₁ r₂ :=
        Set.prod_mono (uIcc_subset_Icc hl₀ hxP.1) (uIcc_subset_Icc hr₀ hxP.2)
      have hftc := intervalIntegral_intervalIntegral_partialX₁X₂ hd.isOpen_codom hv_c2
        (hsub.trans hrect)
      have hint_eq : (∫ z₁ in l₀..γ₁ x, ∫ z₂ in r₀..γ₂ x, W (z₁, z₂)) =
          ∫ z₁ in l₀..γ₁ x, ∫ z₂ in r₀..γ₂ x, partialX₁X₂ v (z₁, z₂) := by
        refine intervalIntegral.integral_congr fun z₁ hz₁ ↦
          intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
        have hz_rect : (z₁, z₂) ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂ :=
          hsub (show (z₁, z₂) ∈ _ from ⟨hz₁, hz₂⟩)
        have hz_in : γInv (z₁, z₂) ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω := by
          rw [charParallelogram_inter_eq_image_inv hd hrect]
          exact ⟨(z₁, z₂), hz_rect, rfl⟩
        exact (partialX₁X₂_comp_inv_eq_kernelKTilde hhyp h₁ h₂ hd hu (hrect hz_rect)
          ((isSemilinearSolution_iff ..).mp hsol (γInv (z₁, z₂)) hz_in)).symm
      rw [hint_eq, hftc]
      have hux : v (γ₁ x, γ₂ x) = u x := congrArg u (hd.left_inv hx.2)
      linarith [hux]
  · rintro ⟨g₁, g₂, hg₁, hg₂, hrep⟩
    have hv_rep : ∀ y₁ ∈ Icc l₁ l₂, ∀ y₂ ∈ Icc r₁ r₂,
        v (y₁, y₂) = g₁ y₁ + g₂ y₂ + ∫ z₁ in l₀..y₁, ∫ z₂ in r₀..y₂, W (z₁, z₂) := by
      intro y₁ hy₁ y₂ hy₂
      have hzΩ' : (y₁, y₂) ∈ Ω' := hrect ⟨hy₁, hy₂⟩
      have hx_in : γInv (y₁, y₂) ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω := by
        rw [charParallelogram_inter_eq_image_inv hd hrect]
        exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, rfl⟩
      have hinv := hd.right_inv hzΩ'
      have h1 : γ₁ (γInv (y₁, y₂)) = y₁ := congrArg Prod.fst hinv
      have h2 : γ₂ (γInv (y₁, y₂)) = y₂ := congrArg Prod.snd hinv
      have heq := hrep (γInv (y₁, y₂)) hx_in
      rw [h1, h2] at heq
      exact heq
    have hW_rect : ContinuousOn (fun p : ℝ × ℝ ↦ W (p.2, p.1)) (Icc r₁ r₂ ×ˢ Icc l₁ l₂) :=
      (hW_cont.mono hrect).comp (continuousOn_snd.prodMk continuousOn_fst)
        fun p hp ↦ ⟨hp.2, hp.1⟩
    have hp1_eq : ∀ z₁ ∈ Ioo l₁ l₂, ∀ y₂ ∈ Icc r₁ r₂,
        partialX₁ v (z₁, y₂) = deriv g₁ z₁ + ∫ z₂ in r₀..y₂, W (z₁, z₂) := by
      intro z₁ hz₁ y₂ hy₂
      have hinner_cont : ContinuousOn (fun t ↦ ∫ z₂ in r₀..y₂, W (t, z₂)) (Icc l₁ l₂) :=
        intervalIntegral.continuousOn_integral_of_continuousOn
          (F := fun z₂ t ↦ W (t, z₂)) hW_rect continuousOn_const continuousOn_const
          (fun _ _ ↦ hr₀) (fun _ _ ↦ hy₂)
      have hz₁_nhds : Icc l₁ l₂ ∈ 𝓝 z₁ := Icc_mem_nhds hz₁.1 hz₁.2
      have hg₁_diff : HasDerivAt g₁ (deriv g₁ z₁) z₁ :=
        ((hg₁.contDiffAt hz₁_nhds).differentiableAt (by norm_num)).hasDerivAt
      have hint_diff : HasDerivAt (fun t ↦ ∫ s in l₀..t, ∫ z₂ in r₀..y₂, W (s, z₂))
          (∫ z₂ in r₀..y₂, W (z₁, z₂)) z₁ :=
        intervalIntegral.integral_hasDerivAt_right
          ((hinner_cont.mono (uIcc_subset_Icc hl₀ ⟨hz₁.1.le, hz₁.2.le⟩)).intervalIntegrable)
          (hinner_cont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo z₁ hz₁)
          (hinner_cont.continuousAt hz₁_nhds)
      have hsum_diff : HasDerivAt
          (fun t ↦ g₁ t + g₂ y₂ + ∫ s in l₀..t, ∫ z₂ in r₀..y₂, W (s, z₂))
          (deriv g₁ z₁ + ∫ z₂ in r₀..y₂, W (z₁, z₂)) z₁ := by
        simpa using (hg₁_diff.fun_add (hasDerivAt_const z₁ (g₂ y₂))).fun_add hint_diff
      have hev : (fun t ↦ v (t, y₂)) =ᶠ[𝓝 z₁]
          fun t ↦ g₁ t + g₂ y₂ + ∫ s in l₀..t, ∫ z₂ in r₀..y₂, W (s, z₂) :=
        Filter.eventually_of_mem hz₁_nhds fun t ht ↦ hv_rep t ht y₂ hy₂
      have hv_slice : HasDerivAt (fun t ↦ v (t, y₂)) (partialX₁ v (z₁, y₂)) z₁ :=
        hasDerivAt_slice_x₁ (x := (z₁, y₂))
          ((hv_c2.contDiffAt (hd.isOpen_codom.mem_nhds
            (hrect (show (z₁, y₂) ∈ _ from ⟨⟨hz₁.1.le, hz₁.2.le⟩, hy₂⟩)))).differentiableAt
            (by norm_num))
      exact hv_slice.unique (hsum_diff.congr_of_eventuallyEq hev)
    have hpde_open : ∀ z ∈ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂, partialX₁X₂ v z = W z := by
      rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
      have hy₂_nhds : Icc r₁ r₂ ∈ 𝓝 y₂ := Icc_mem_nhds hy₂.1 hy₂.2
      have hslice_cont : ContinuousOn (fun z₂ ↦ W (y₁, z₂)) (Icc r₁ r₂) :=
        (hW_cont.mono hrect).comp (continuousOn_const.prodMk continuousOn_id)
          fun z₂ hz₂ ↦ ⟨⟨hy₁.1.le, hy₁.2.le⟩, hz₂⟩
      have hint2_diff : HasDerivAt (fun s ↦ ∫ z₂ in r₀..s, W (y₁, z₂)) (W (y₁, y₂)) y₂ :=
        intervalIntegral.integral_hasDerivAt_right
          ((hslice_cont.mono (uIcc_subset_Icc hr₀ ⟨hy₂.1.le, hy₂.2.le⟩)).intervalIntegrable)
          (hslice_cont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo y₂ hy₂)
          (hslice_cont.continuousAt hy₂_nhds)
      have hsum2_diff : HasDerivAt (fun s ↦ deriv g₁ y₁ + ∫ z₂ in r₀..s, W (y₁, z₂))
          (W (y₁, y₂)) y₂ := by
        simpa using (hasDerivAt_const y₂ (deriv g₁ y₁)).fun_add hint2_diff
      have hev2 : (fun s ↦ partialX₁ v (y₁, s)) =ᶠ[𝓝 y₂]
          fun s ↦ deriv g₁ y₁ + ∫ z₂ in r₀..s, W (y₁, z₂) :=
        Filter.eventually_of_mem hy₂_nhds fun s hs ↦ hp1_eq y₁ hy₁ s hs
      have hv_partial1_cont : ContDiffAt ℝ 1 (partialX₁ v) (y₁, y₂) :=
        (contDiffOn_partialX₁ hd.isOpen_codom hv_c2).contDiffAt
          (hd.isOpen_codom.mem_nhds
            (hrect (show (y₁, y₂) ∈ _ from ⟨⟨hy₁.1.le, hy₁.2.le⟩, ⟨hy₂.1.le, hy₂.2.le⟩⟩)))
      have hv21 : HasDerivAt (fun s ↦ partialX₁ v (y₁, s)) (partialX₂X₁ v (y₁, y₂)) y₂ := by
        simpa only [partialX₂X₁_apply, partialX₂_apply] using
          hasDerivAt_slice_x₂ (x := (y₁, y₂)) (hv_partial1_cont.differentiableAt one_ne_zero)
      have h21_eq : partialX₂X₁ v (y₁, y₂) = W (y₁, y₂) :=
        hv21.unique (hsum2_diff.congr_of_eventuallyEq hev2)
      have hv_symm : partialX₁X₂ v (y₁, y₂) = partialX₂X₁ v (y₁, y₂) :=
        partialX₁X₂_eq_partialX₂X₁ (hv_c2.contDiffAt (hd.isOpen_codom.mem_nhds
          (hrect (show (y₁, y₂) ∈ _ from ⟨⟨hy₁.1.le, hy₁.2.le⟩, ⟨hy₂.1.le, hy₂.2.le⟩⟩))))
      exact hv_symm.trans h21_eq
    have hpde_closed : ∀ z ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂, partialX₁X₂ v z = W z := by
      have hclosure : Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ closure (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂) := by
        rw [closure_prod_eq, closure_Ioo hl.ne, closure_Ioo hr.ne]
      have hv12_cont : ContinuousOn (partialX₁X₂ v) (Icc l₁ l₂ ×ˢ Icc r₁ r₂) :=
        (continuousOn_partialX₁X₂ hd.isOpen_codom hv_c2).mono hrect
      exact Set.EqOn.of_subset_closure hpde_open hv12_cont (hW_cont.mono hrect)
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hclosure
    rw [isSemilinearSolution_iff]
    intro x hx
    have hxP := (mem_charParallelogram_iff ..).mp hx.1
    have hpt := hpde_closed (γ₁ x, γ₂ x) hxP
    dsimp only [v, W] at hpt
    rw [hd.left_inv hx.2] at hpt
    exact hyperbolicOp_eq_of_partialX₁X₂_comp_inv_eq hhyp h₁ h₂ hd hu hx.2 hpt

end Lemma1

/-! ### Theorem 1 (Curvilinear Parallelogram Identity, Eq. (4.1)) -/

section Theorem1

/-- Oriented version of Theorem 1: valid for any `l₁, l₂, r₁, r₂ : ℝ` (not requiring `l₁ ≤ l₂` or
`r₁ ≤ r₂`) provided `[min l₁ l₂, max l₁ l₂] × [min r₁ r₂, max r₁ r₂] ⊆ Ω'`. -/
theorem theorem_4_1_oriented {a b c : ℝ × ℝ → ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    {l₁ l₂ r₁ r₂ : ℝ}
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsSemilinearSolution a b c f u Ω)
    (hrect : uIcc l₁ l₂ ×ˢ uIcc r₁ r₂ ⊆ Ω') :
    u (γInv (l₁, r₁)) - u (γInv (l₁, r₂)) + u (γInv (l₂, r₂)) - u (γInv (l₂, r₁)) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂,
        kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
          (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂))) (partialX₂ u (γInv (z₁, z₂))) := by
  set v : ℝ × ℝ → ℝ := u ∘ γInv
  have hv_c2 : ContDiffOn ℝ 2 v Ω' := hu.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hftc := intervalIntegral_intervalIntegral_partialX₁X₂ hd.isOpen_codom hv_c2 hrect
  have hint_eq : (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂,
        kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
          (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂))) (partialX₂ u (γInv (z₁, z₂)))) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, partialX₁X₂ v (z₁, z₂) := by
    refine intervalIntegral.integral_congr fun z₁ hz₁ ↦
      intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
    have hzΩ' : (z₁, z₂) ∈ Ω' :=
      hrect (show (z₁, z₂) ∈ _ from ⟨hz₁, hz₂⟩)
    exact (partialX₁X₂_comp_inv_eq_kernelKTilde hhyp h₁ h₂ hd hu hzΩ'
      ((isSemilinearSolution_iff ..).mp hsol (γInv (z₁, z₂)) (hd.mapsTo_inv hzΩ'))).symm
  rw [hint_eq, hftc]
  rfl

/-- **Theorem 1 (Eq. (4.1), curvilinear parallelogram identity)**: For any `C²` solution `u` of
Eq. (2.1) on `Ω` with `a, b, c ∈ C²(Ω)`, `f ∈ C¹(Ω × ℝ³)`, hyperbolicity `b² - ac > 0`, and
characteristic diffeomorphism `(γ₁, γ₂)`, any curvilinear characteristic parallelogram `Π` with
`[l₁, l₂] × [r₁, r₂] ⊆ Ω'` (`l₁ ≤ l₂`, `r₁ ≤ r₂`) and vertices `A = γ⁻¹(l₁, r₁)`,
`B = γ⁻¹(l₁, r₂)`, `C = γ⁻¹(l₂, r₂)`, `D = γ⁻¹(l₂, r₁)` satisfies
`u(A) - u(B) + u(C) - u(D) = ∫_{l₁}^{l₂} dz₁ ∫_{r₁}^{r₂} K̃(z, u, ∂_{x₁}u, ∂_{x₂}u) dz₂`. -/
theorem theorem_4_1 {a b c : ℝ × ℝ → ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    {l₁ l₂ r₁ r₂ : ℝ} (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂)
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (ha : ContDiffOn ℝ 2 a Ω) (hb : ContDiffOn ℝ 2 b Ω) (hc : ContDiffOn ℝ 2 c Ω)
    (hf : ContDiffOn ℝ 1 f (Ω ×ˢ univ)) (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsSemilinearSolution a b c f u Ω)
    (hrect : Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ Ω') :
    u (γInv (l₁, r₁)) - u (γInv (l₁, r₂)) + u (γInv (l₂, r₂)) - u (γInv (l₂, r₁)) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂,
        kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
          (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂))) (partialX₂ u (γInv (z₁, z₂))) := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hr with rfl | hrt
  · simp
  have hsol_sub : IsSemilinearSolution a b c f u (charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω) :=
    (isSemilinearSolution_iff ..).mpr fun x hx ↦ (isSemilinearSolution_iff ..).mp hsol x hx.2
  obtain ⟨g₁, g₂, _, _, hrep⟩ := (lemma_3_1 hlt hrt (left_mem_Icc.mpr hl) (left_mem_Icc.mpr hr)
    hhyp h₁ h₂ hd hrect ha hb hc hf hu).mp hsol_sub
  have hmem : ∀ y₁ ∈ Icc l₁ l₂, ∀ y₂ ∈ Icc r₁ r₂,
      γInv (y₁, y₂) ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ∩ Ω := by
    intro y₁ hy₁ y₂ hy₂
    rw [charParallelogram_inter_eq_image_inv hd hrect]
    exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, rfl⟩
  have hval : ∀ y₁ ∈ Icc l₁ l₂, ∀ y₂ ∈ Icc r₁ r₂,
      u (γInv (y₁, y₂)) = g₁ y₁ + g₂ y₂ +
        ∫ z₁ in l₁..y₁, ∫ z₂ in r₁..y₂,
          kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
            (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂)))
            (partialX₂ u (γInv (z₁, z₂))) := by
    intro y₁ hy₁ y₂ hy₂
    have hzΩ' : (y₁, y₂) ∈ Ω' := hrect ⟨hy₁, hy₂⟩
    have hinv := hd.right_inv hzΩ'
    have h1 : γ₁ (γInv (y₁, y₂)) = y₁ := congrArg Prod.fst hinv
    have h2 : γ₂ (γInv (y₁, y₂)) = y₂ := congrArg Prod.snd hinv
    have heq := hrep (γInv (y₁, y₂)) (hmem y₁ hy₁ y₂ hy₂)
    rw [h1, h2] at heq
    exact heq
  have hA := hval l₁ (left_mem_Icc.mpr hl) r₁ (left_mem_Icc.mpr hr)
  have hB := hval l₁ (left_mem_Icc.mpr hl) r₂ (right_mem_Icc.mpr hr)
  have hC := hval l₂ (right_mem_Icc.mpr hl) r₂ (right_mem_Icc.mpr hr)
  have hD := hval l₂ (right_mem_Icc.mpr hl) r₁ (left_mem_Icc.mpr hr)
  simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero] at hA hB hD
  linarith [hA, hB, hC, hD]

/-- Boundary-closure rectangle extension of Eq. (4.1): if `v` is continuous on the closed
rectangle `[l₁, l₂] × [r₁, r₂]` (`l₁ < l₂`, `r₁ < r₂`), `C²` on the open interior
`(l₁, l₂) × (r₁, r₂)` with `partialX₁X₂ v = W` there, and `W` is continuous on the closed
rectangle, then the rectangle FTC identity extends up to the boundary. -/
theorem theorem_4_1_rect_boundary {v W : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    (hl : l₁ < l₂) (hr : r₁ < r₂)
    (hv_cont : ContinuousOn v (Icc l₁ l₂ ×ˢ Icc r₁ r₂))
    (hW_cont : ContinuousOn W (Icc l₁ l₂ ×ˢ Icc r₁ r₂))
    (hv_smooth : ContDiffOn ℝ 2 v (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂))
    (hv_pde : ∀ z ∈ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂, partialX₁X₂ v z = W z) :
    v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂) := by
  set δ := min ((l₂ - l₁) / 4) ((r₂ - r₁) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hopen : IsOpen (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂) := isOpen_Ioo.prod isOpen_Ioo
  have hK_comp : IsCompact (Icc l₁ l₂ ×ˢ Icc r₁ r₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn
    ⟨(l₁, r₁), show (l₁, r₁) ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂ from ⟨⟨le_rfl, hl.le⟩, ⟨le_rfl, hr.le⟩⟩⟩
    (continuous_norm.comp_continuousOn hW_cont)
  set M : ℝ := ‖W p₀‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hW_bound : ∀ z ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂, |W z| ≤ M := fun z hz ↦ by
    have hle := isMaxOn_iff.mp hp₀ z hz
    simpa [M, Real.norm_eq_abs] using hle
  have h_eps_eq : ∀ ε ∈ Ioo 0 δ,
      v (l₁ + ε, r₁ + ε) - v (l₁ + ε, r₂ - ε) + v (l₂ - ε, r₂ - ε) - v (l₂ - ε, r₁ + ε) =
        ∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂) := by
    intro ε hε
    have hε₁ : ε < (l₂ - l₁) / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε₂ : ε < (r₂ - r₁) / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hsub : uIcc (l₁ + ε) (l₂ - ε) ×ˢ uIcc (r₁ + ε) (r₂ - ε) ⊆ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂ := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Set.prod_mono (fun z hz ↦ ⟨by linarith [hz.1, hε.1], by linarith [hz.2, hε.1]⟩)
        (fun z hz ↦ ⟨by linarith [hz.1, hε.1], by linarith [hz.2, hε.1]⟩)
    have hftc := intervalIntegral_intervalIntegral_partialX₁X₂ hopen hv_smooth hsub
    have hint : (∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) =
        ∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), partialX₁X₂ v (z₁, z₂) := by
      refine intervalIntegral.integral_congr fun z₁ hz₁ ↦
        intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
      exact (hv_pde (z₁, z₂) (hsub
        (show (z₁, z₂) ∈ uIcc (l₁ + ε) (l₂ - ε) ×ˢ uIcc (r₁ + ε) (r₂ - ε) from ⟨hz₁, hz₂⟩))).symm
    rw [hint, hftc]
  have hcorner : ∀ (a₀ b₀ s₁ s₂ : ℝ),
      (a₀, b₀) ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂ →
      (∀ ε ∈ Ioo 0 δ, (a₀ + s₁ * ε, b₀ + s₂ * ε) ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂) →
      Tendsto (fun ε : ℝ ↦ v (a₀ + s₁ * ε, b₀ + s₂ * ε)) (𝓝[Ioo 0 δ] 0) (𝓝 (v (a₀, b₀))) := by
    intro a₀ b₀ s₁ s₂ hab hmem
    refine (hv_cont (a₀, b₀) hab).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous (fun ε : ℝ ↦ (a₀ + s₁ * ε, b₀ + s₂ * ε)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_const.add (continuous_const.mul continuous_id))
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo 0 δ))
    · exact eventually_mem_nhdsWithin.mono fun ε hε ↦ hmem ε hε
  have h_tendsto_lhs : Tendsto (fun ε : ℝ ↦
        v (l₁ + ε, r₁ + ε) - v (l₁ + ε, r₂ - ε) + v (l₂ - ε, r₂ - ε) - v (l₂ - ε, r₁ + ε))
      (𝓝[Ioo 0 δ] 0) (𝓝 (v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁))) := by
    have h11 := hcorner l₁ r₁ 1 1 ⟨⟨le_rfl, hl.le⟩, ⟨le_rfl, hr.le⟩⟩ fun ε hε ↦ by
      have hε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact ⟨⟨by linarith [hε.1], by linarith⟩, ⟨by linarith [hε.1], by linarith⟩⟩
    have h12 := hcorner l₁ r₂ 1 (-1) ⟨⟨le_rfl, hl.le⟩, ⟨hr.le, le_rfl⟩⟩ fun ε hε ↦ by
      have hε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact ⟨⟨by linarith [hε.1], by linarith⟩, ⟨by linarith, by linarith [hε.1]⟩⟩
    have h22 := hcorner l₂ r₂ (-1) (-1) ⟨⟨hl.le, le_rfl⟩, ⟨hr.le, le_rfl⟩⟩ fun ε hε ↦ by
      have hε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith [hε.1]⟩, ⟨by linarith, by linarith [hε.1]⟩⟩
    have h21 := hcorner l₂ r₁ (-1) 1 ⟨⟨hl.le, le_rfl⟩, ⟨le_rfl, hr.le⟩⟩ fun ε hε ↦ by
      have hε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith [hε.1]⟩, ⟨by linarith [hε.1], by linarith⟩⟩
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h11 h12 h22 h21
    exact ((h11.sub h12).add h22).sub h21
  have h_tendsto_rhs : Tendsto (fun ε : ℝ ↦
        ∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂))
      (𝓝[Ioo 0 δ] 0) (𝓝 (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hC_pos : 0 < 2 * M * ((l₂ - l₁) + (r₂ - r₁)) + 1 := by positivity
    have h_small : ∀ᶠ ε in 𝓝[Ioo 0 δ] 0, ε ∈ Ioo 0 δ ∧
        (2 * M * ((l₂ - l₁) + (r₂ - r₁)) + 1) * ε < η := by
      refine eventually_mem_nhdsWithin.and ?_
      have ht : Tendsto (fun ε : ℝ ↦ (2 * M * ((l₂ - l₁) + (r₂ - r₁)) + 1) * ε)
          (𝓝[Ioo 0 δ] 0) (𝓝 ((2 * M * ((l₂ - l₁) + (r₂ - r₁)) + 1) * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo 0 δ))
      rw [mul_zero] at ht
      exact ht (Iio_mem_nhds hη)
    filter_upwards [h_small] with ε ⟨hε, hε_eta⟩
    have hε₁ : ε < (l₂ - l₁) / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε₂ : ε < (r₂ - r₁) / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hint_slice : ∀ z₁ ∈ Icc l₁ l₂, ∀ a b : ℝ, a ∈ Icc r₁ r₂ → b ∈ Icc r₁ r₂ →
        IntervalIntegrable (fun z₂ ↦ W (z₁, z₂)) volume a b := fun z₁ hz₁ a b ha hb ↦
      ((hW_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun z₂ hz₂ ↦ ⟨hz₁, hz₂⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have h_inner_diff : ∀ z₁ ∈ Icc l₁ l₂,
        |(∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) - ∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤
          2 * M * ε := by
      intro z₁ hz₁
      have hr₁ε : r₁ + ε ∈ Icc r₁ r₂ := ⟨by linarith [hε.1], by linarith⟩
      have hr₂ε : r₂ - ε ∈ Icc r₁ r₂ := ⟨by linarith, by linarith [hε.1]⟩
      have hs1 := integral_add_adjacent_intervals
        (hint_slice z₁ hz₁ r₁ (r₁ + ε) ⟨le_rfl, hr.le⟩ hr₁ε)
        (hint_slice z₁ hz₁ (r₁ + ε) (r₂ - ε) hr₁ε hr₂ε)
      have hs2 := integral_add_adjacent_intervals
        (hint_slice z₁ hz₁ r₁ (r₂ - ε) ⟨le_rfl, hr.le⟩ hr₂ε)
        (hint_slice z₁ hz₁ (r₂ - ε) r₂ hr₂ε ⟨hr.le, le_rfl⟩)
      have hdiff_eq : (∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) -
            ∫ z₂ in r₁..r₂, W (z₁, z₂) =
          -(∫ z₂ in r₁..(r₁ + ε), W (z₁, z₂)) -
            ∫ z₂ in (r₂ - ε)..r₂, W (z₁, z₂) := by linarith [hs1, hs2]
      have hb1 : |∫ z₂ in r₁..(r₁ + ε), W (z₁, z₂)| ≤ M * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun z₂ ↦ W (z₁, z₂)) (a := r₁) (b := r₁ + ε) (C := M) fun z₂ hz₂ ↦ by
          simpa [Real.norm_eq_abs] using hW_bound (z₁, z₂)
            ⟨hz₁, uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hr₁ε (uIoc_subset_uIcc hz₂)⟩
        simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hb
      have hb2 : |∫ z₂ in (r₂ - ε)..r₂, W (z₁, z₂)| ≤ M * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun z₂ ↦ W (z₁, z₂)) (a := r₂ - ε) (b := r₂) (C := M) fun z₂ hz₂ ↦ by
          simpa [Real.norm_eq_abs] using hW_bound (z₁, z₂)
            ⟨hz₁, uIcc_subset_Icc hr₂ε ⟨hr.le, le_rfl⟩ (uIoc_subset_uIcc hz₂)⟩
        simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hb
      rw [hdiff_eq]
      calc |-(∫ z₂ in r₁..(r₁ + ε), W (z₁, z₂)) - ∫ z₂ in (r₂ - ε)..r₂, W (z₁, z₂)|
          ≤ |-(∫ z₂ in r₁..(r₁ + ε), W (z₁, z₂))| +
              |∫ z₂ in (r₂ - ε)..r₂, W (z₁, z₂)| := abs_sub _ _
        _ ≤ M * ε + M * ε := by rw [abs_neg]; exact add_le_add hb1 hb2
        _ = 2 * M * ε := by ring
    have h_outer_cont : ∀ a b : ℝ, a ∈ Icc r₁ r₂ → b ∈ Icc r₁ r₂ →
        ContinuousOn (fun z₁ ↦ ∫ z₂ in a..b, W (z₁, z₂)) (Icc l₁ l₂) := fun a b ha hb ↦
      intervalIntegral.continuousOn_integral_of_continuousOn
        (F := fun z₂ z₁ ↦ W (z₁, z₂))
        (hW_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩)
        continuousOn_const continuousOn_const (fun _ _ ↦ ha) (fun _ _ ↦ hb)
    have hl₁ε : l₁ + ε ∈ Icc l₁ l₂ := ⟨by linarith [hε.1], by linarith⟩
    have hl₂ε : l₂ - ε ∈ Icc l₁ l₂ := ⟨by linarith, by linarith [hε.1]⟩
    have hr₁ε : r₁ + ε ∈ Icc r₁ r₂ := ⟨by linarith [hε.1], by linarith⟩
    have hr₂ε : r₂ - ε ∈ Icc r₁ r₂ := ⟨by linarith, by linarith [hε.1]⟩
    have h_full_int : ∀ a b : ℝ, a ∈ Icc l₁ l₂ → b ∈ Icc l₁ l₂ →
        IntervalIntegrable (fun z₁ ↦ ∫ z₂ in r₁..r₂, W (z₁, z₂)) volume a b := fun a b ha hb ↦
      ((h_outer_cont r₁ r₂ ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩).mono
        (uIcc_subset_Icc ha hb)).intervalIntegrable
    have h_shrunk_int : IntervalIntegrable (fun z₁ ↦ ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂))
        volume (l₁ + ε) (l₂ - ε) :=
      ((h_outer_cont (r₁ + ε) (r₂ - ε) hr₁ε hr₂ε).mono
        (uIcc_subset_Icc hl₁ε hl₂ε)).intervalIntegrable
    have h_t1 : |(∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) -
          ∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤
        2 * M * (l₂ - l₁) * ε := by
      rw [← intervalIntegral.integral_sub h_shrunk_int
        (h_full_int (l₁ + ε) (l₂ - ε) hl₁ε hl₂ε)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun z₁ ↦ (∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) -
          ∫ z₂ in r₁..r₂, W (z₁, z₂))
        (a := l₁ + ε) (b := l₂ - ε) (C := 2 * M * ε) fun z₁ hz₁ ↦ by
        simpa [Real.norm_eq_abs] using h_inner_diff z₁
          (uIcc_subset_Icc hl₁ε hl₂ε (uIoc_subset_uIcc hz₁))
      have hlen : |(l₂ - ε) - (l₁ + ε)| ≤ l₂ - l₁ := by
        rw [abs_of_nonneg (by linarith)]; linarith [hε.1]
      calc |∫ z₁ in (l₁ + ε)..(l₂ - ε),
            ((∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂)) - ∫ z₂ in r₁..r₂, W (z₁, z₂))|
          ≤ (2 * M * ε) * |(l₂ - ε) - (l₁ + ε)| := by simpa [Real.norm_eq_abs] using hb
        _ ≤ (2 * M * ε) * (l₂ - l₁) :=
            mul_le_mul_of_nonneg_left hlen (mul_nonneg (mul_nonneg two_pos.le hM_nonneg) hε.1.le)
        _ = 2 * M * (l₂ - l₁) * ε := by ring
    have h_outer_bound : ∀ z₁ ∈ Icc l₁ l₂, |∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤ M * (r₂ - r₁) := by
      intro z₁ hz₁
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun z₂ ↦ W (z₁, z₂)) (a := r₁) (b := r₂) (C := M) fun z₂ hz₂ ↦ by
        simpa [Real.norm_eq_abs] using hW_bound (z₁, z₂)
          ⟨hz₁, uIcc_subset_Icc ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ (uIoc_subset_uIcc hz₂)⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.le)] using hb
    have h_t2 : |(∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)) -
          ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤
        2 * M * (r₂ - r₁) * ε := by
      have hs1 := integral_add_adjacent_intervals
        (h_full_int l₁ (l₁ + ε) ⟨le_rfl, hl.le⟩ hl₁ε)
        (h_full_int (l₁ + ε) (l₂ - ε) hl₁ε hl₂ε)
      have hs2 := integral_add_adjacent_intervals
        (h_full_int l₁ (l₂ - ε) ⟨le_rfl, hl.le⟩ hl₂ε)
        (h_full_int (l₂ - ε) l₂ hl₂ε ⟨hl.le, le_rfl⟩)
      have hdiff_eq : (∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)) -
            ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂) =
          -(∫ z₁ in l₁..(l₁ + ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)) -
            ∫ z₁ in (l₂ - ε)..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂) := by linarith [hs1, hs2]
      have hb1 : |∫ z₁ in l₁..(l₁ + ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤
          M * (r₂ - r₁) * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun z₁ ↦ ∫ z₂ in r₁..r₂, W (z₁, z₂))
          (a := l₁) (b := l₁ + ε) (C := M * (r₂ - r₁)) fun z₁ hz₁ ↦ by
          simpa [Real.norm_eq_abs] using h_outer_bound z₁
            (uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hl₁ε (uIoc_subset_uIcc hz₁))
        simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hb
      have hb2 : |∫ z₁ in (l₂ - ε)..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)| ≤
          M * (r₂ - r₁) * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun z₁ ↦ ∫ z₂ in r₁..r₂, W (z₁, z₂))
          (a := l₂ - ε) (b := l₂) (C := M * (r₂ - r₁)) fun z₁ hz₁ ↦ by
          simpa [Real.norm_eq_abs] using h_outer_bound z₁
            (uIcc_subset_Icc hl₂ε ⟨hl.le, le_rfl⟩ (uIoc_subset_uIcc hz₁))
        simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hb
      rw [hdiff_eq]
      calc |-(∫ z₁ in l₁..(l₁ + ε), ∫ z₂ in r₁..r₂, W (z₁, z₂)) -
              ∫ z₁ in (l₂ - ε)..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)|
          ≤ |-(∫ z₁ in l₁..(l₁ + ε), ∫ z₂ in r₁..r₂, W (z₁, z₂))| +
              |∫ z₁ in (l₂ - ε)..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)| := abs_sub _ _
        _ ≤ M * (r₂ - r₁) * ε + M * (r₂ - r₁) * ε := by
            rw [abs_neg]; exact add_le_add hb1 hb2
        _ = 2 * M * (r₂ - r₁) * ε := by ring
    rw [Real.dist_eq]
    have htri := abs_sub_le
      (∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂))
      (∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in r₁..r₂, W (z₁, z₂))
      (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂))
    have hε_pos : 0 < ε := hε.1
    linarith
  have h_eq_nhds : (fun ε : ℝ ↦
        v (l₁ + ε, r₁ + ε) - v (l₁ + ε, r₂ - ε) + v (l₂ - ε, r₂ - ε) - v (l₂ - ε, r₁ + ε)) =ᶠ[
      𝓝[Ioo 0 δ] 0]
      fun ε : ℝ ↦ ∫ z₁ in (l₁ + ε)..(l₂ - ε), ∫ z₂ in (r₁ + ε)..(r₂ - ε), W (z₁, z₂) :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ h_eps_eq ε hε
  have hne_bot : (𝓝[Ioo 0 δ] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hδ.ne]; exact ⟨le_rfl, hδ.le⟩)
  exact tendsto_nhds_unique (h_tendsto_lhs.congr' h_eq_nhds) h_tendsto_rhs

/-- Oriented boundary-closure rectangle extension of Eq. (4.1) allowing arbitrary orientations
`l₁ ≠ l₂` and `r₁ ≠ r₂`. -/
theorem theorem_4_1_rect_boundary_oriented {v W : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    (hl : l₁ ≠ l₂) (hr : r₁ ≠ r₂)
    (hv_cont : ContinuousOn v (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂))
    (hW_cont : ContinuousOn W (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂))
    (hv_smooth : ContDiffOn ℝ 2 v (Ioo (min l₁ l₂) (max l₁ l₂) ×ˢ Ioo (min r₁ r₂) (max r₁ r₂)))
    (hv_pde : ∀ z ∈ Ioo (min l₁ l₂) (max l₁ l₂) ×ˢ Ioo (min r₁ r₂) (max r₁ r₂),
      partialX₁X₂ v z = W z) :
    v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂) := by
  have hbase := theorem_4_1_rect_boundary
    (min_lt_max.mpr hl) (min_lt_max.mpr hr) hv_cont hW_cont hv_smooth hv_pde
  rcases lt_or_gt_of_ne hl with hl_lt | hl_gt <;>
    rcases lt_or_gt_of_ne hr with hr_lt | hr_gt
  · simpa [min_eq_left hl_lt.le, max_eq_right hl_lt.le,
      min_eq_left hr_lt.le, max_eq_right hr_lt.le] using hbase
  · have h' : v (l₁, r₂) - v (l₁, r₁) + v (l₂, r₁) - v (l₂, r₂) =
        ∫ z₁ in l₁..l₂, ∫ z₂ in r₂..r₁, W (z₁, z₂) := by
      simpa [min_eq_left hl_lt.le, max_eq_right hl_lt.le,
        min_eq_right hr_gt.le, max_eq_left hr_gt.le] using hbase
    have hint_symm : (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)) =
        -∫ z₁ in l₁..l₂, ∫ z₂ in r₂..r₁, W (z₁, z₂) := by
      simp_rw [intervalIntegral.integral_symm r₂ r₁, intervalIntegral.integral_neg]
    linarith [h', hint_symm]
  · have h' : v (l₂, r₁) - v (l₂, r₂) + v (l₁, r₂) - v (l₁, r₁) =
        ∫ z₁ in l₂..l₁, ∫ z₂ in r₁..r₂, W (z₁, z₂) := by
      simpa [min_eq_right hl_gt.le, max_eq_left hl_gt.le,
        min_eq_left hr_lt.le, max_eq_right hr_lt.le] using hbase
    have hint_symm : (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)) =
        -∫ z₁ in l₂..l₁, ∫ z₂ in r₁..r₂, W (z₁, z₂) :=
      intervalIntegral.integral_symm l₂ l₁
    linarith [h', hint_symm]
  · have h' : v (l₂, r₂) - v (l₂, r₁) + v (l₁, r₁) - v (l₁, r₂) =
        ∫ z₁ in l₂..l₁, ∫ z₂ in r₂..r₁, W (z₁, z₂) := by
      simpa [min_eq_right hl_gt.le, max_eq_left hl_gt.le,
        min_eq_right hr_gt.le, max_eq_left hr_gt.le] using hbase
    have hint_symm : (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)) =
        ∫ z₁ in l₂..l₁, ∫ z₂ in r₂..r₁, W (z₁, z₂) := by
      rw [intervalIntegral.integral_symm l₂ l₁]
      simp_rw [intervalIntegral.integral_symm r₂ r₁, intervalIntegral.integral_neg, neg_neg]
    linarith [h', hint_symm]

/-- Boundary-closure extension of Theorem 1 (Eq. (4.1)): holds when `u` is continuous on the
closed curvilinear parallelogram `γInv '' ([l₁, l₂] × [r₁, r₂])`, `C²` and solving Eq. (2.1) on
its open interior `Ω₀ = γInv '' ((l₁, l₂) × (r₁, r₂))`, and `W` is a continuous extension of
`kernelKTilde` on `[l₁, l₂] × [r₁, r₂]`. -/
theorem theorem_4_1_closure {a b c : ℝ × ℝ → ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ} (hl : l₁ < l₂) (hr : r₁ < r₂)
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (hrect : Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ Ω')
    (hu_cont : ContinuousOn u (γInv '' (Icc l₁ l₂ ×ˢ Icc r₁ r₂)))
    (hu_smooth : ContDiffOn ℝ 2 u (γInv '' (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂)))
    (hsol : IsSemilinearSolution a b c f u (γInv '' (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂)))
    (hW_cont : ContinuousOn W (Icc l₁ l₂ ×ˢ Icc r₁ r₂))
    (hW_eq : ∀ z ∈ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂,
      W z = kernelKTilde a b c f γ₁ γ₂ γInv z
        (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))) :
    u (γInv (l₁, r₁)) - u (γInv (l₁, r₂)) + u (γInv (l₂, r₂)) - u (γInv (l₂, r₁)) =
      ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂) := by
  set Ω₀' : Set (ℝ × ℝ) := Ioo l₁ l₂ ×ˢ Ioo r₁ r₂
  set Ω₀ : Set (ℝ × ℝ) := γInv '' Ω₀'
  have hΩ₀'_open : IsOpen Ω₀' := isOpen_Ioo.prod isOpen_Ioo
  have hΩ₀'_sub : Ω₀' ⊆ Icc l₁ l₂ ×ˢ Icc r₁ r₂ :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hΩ₀_sub : Ω₀ ⊆ Ω := fun x ⟨z, hz, hzx⟩ ↦ hzx ▸ hd.mapsTo_inv (hrect (hΩ₀'_sub hz))
  have hΩ₀_open : IsOpen Ω₀ := by
    have hpre : Ω₀ = Ω ∩ (fun x ↦ (γ₁ x, γ₂ x)) ⁻¹' Ω₀' := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzΩ' : z ∈ Ω' := hrect (hΩ₀'_sub hz)
        refine ⟨hd.mapsTo_inv hzΩ', ?_⟩
        simpa [hd.right_inv hzΩ'] using hz
      · rintro ⟨hxΩ, hx'⟩
        exact ⟨(γ₁ x, γ₂ x), hx', hd.left_inv hxΩ⟩
    rw [hpre]
    exact hd.contDiffOn_fwd.continuousOn.isOpen_inter_preimage hd.isOpen_dom hΩ₀'_open
  have hd₀ : IsCharDiffeoOn γ₁ γ₂ γInv Ω₀ Ω₀' :=
    (isCharDiffeoOn_iff ..).mpr
      ⟨hΩ₀_open, hΩ₀'_open, hd.contDiffOn_fwd.mono hΩ₀_sub,
        hd.contDiffOn_inv.mono (hΩ₀'_sub.trans hrect),
        fun x ⟨z, hz, hzx⟩ ↦ by
          dsimp only
          rw [← hzx, hd.right_inv (hrect (hΩ₀'_sub hz))]
          exact hz,
        mapsTo_image γInv Ω₀', hd.leftInvOn.mono hΩ₀_sub,
        hd.rightInvOn.mono (hΩ₀'_sub.trans hrect)⟩
  have hv_cont : ContinuousOn (u ∘ γInv) (Icc l₁ l₂ ×ˢ Icc r₁ r₂) :=
    hu_cont.comp (hd.contDiffOn_inv.continuousOn.mono hrect) (mapsTo_image γInv _)
  have hv_smooth : ContDiffOn ℝ 2 (u ∘ γInv) Ω₀' :=
    hu_smooth.comp hd₀.contDiffOn_inv hd₀.mapsTo_inv
  have hv_pde : ∀ z ∈ Ω₀', partialX₁X₂ (u ∘ γInv) z = W z := fun z hz ↦ by
    have hloc := partialX₁X₂_comp_inv_eq_kernelKTilde
      ((isHyperbolicOn_iff ..).mpr fun x hx ↦ (isHyperbolicOn_iff ..).mp hhyp x (hΩ₀_sub hx))
      ((isCharacteristicOn_iff ..).mpr fun x hx ↦
        (isCharacteristicOn_iff ..).mp h₁ x (hΩ₀_sub hx))
      ((isCharacteristicOn_iff ..).mpr fun x hx ↦
        (isCharacteristicOn_iff ..).mp h₂ x (hΩ₀_sub hx))
      hd₀ hu_smooth hz ((isSemilinearSolution_iff ..).mp hsol (γInv z) ⟨z, hz, rfl⟩)
    exact hloc.trans (hW_eq z hz).symm
  exact theorem_4_1_rect_boundary hl hr hv_cont hW_cont hv_smooth hv_pde

end Theorem1

/-! ### Theorem 2 (Converse Mean-Value Theorem) -/

section Theorem2

private lemma rect_subset_of_ball {Ω' : Set (ℝ × ℝ)} {l₁ r₁ δ : ℝ}
    (hball : Metric.ball (l₁, r₁) δ ⊆ Ω') {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hp_ball : p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :
    Icc l₁ (l₁ + p.1) ×ˢ Icc r₁ (r₁ + p.2) ⊆ Ω' := by
  have hp_norm : dist p (0, 0) < δ := by simpa using hp_ball
  have hp1_lt : |p.1| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp_norm
  have hp2_lt : |p.2| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hp_norm
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt
    (by rw [abs_of_nonneg (sub_nonneg.mpr hz₁.1)]; linarith [hz₁.2, abs_of_pos hp1, hp1_lt])
    (by rw [abs_of_nonneg (sub_nonneg.mpr hz₂.1)]; linarith [hz₂.2, abs_of_pos hp2, hp2_lt])

/-- Average integral of a continuous function `W` over `[l₁, l₁ + l] × [r₁, r₁ + r]` converges to
`W (l₁, r₁)` as `(l, r) → (0, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem tendsto_avg_rect_integral {W : ℝ × ℝ → ℝ} {Ω' : Set (ℝ × ℝ)} {l₁ r₁ : ℝ}
    (hΩ' : IsOpen Ω') (hW : ContinuousOn W Ω') (hz : (l₁, r₁) ∈ Ω') :
    Tendsto (fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ * ∫ z₁ in l₁..(l₁ + p.1), ∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂))
      (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 (W (l₁, r₁))) := by
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hΩ' (l₁, r₁) hz
  have hW_at : ContinuousAt W (l₁, r₁) := hW.continuousAt (hΩ'.mem_nhds hz)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.continuousAt_iff.mp hW_at (ε / 2) (half_pos hε)
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ :=
    eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ))
  filter_upwards [hsmall] with p ⟨hp_pos, hp_ball⟩
  have hp1_pos : 0 < p.1 := hp_pos.1
  have hp2_pos : 0 < p.2 := hp_pos.2
  have hp1_le : l₁ ≤ l₁ + p.1 := le_add_of_nonneg_right hp1_pos.le
  have hp2_le : r₁ ≤ r₁ + p.2 := le_add_of_nonneg_right hp2_pos.le
  have hrect_sub : Icc l₁ (l₁ + p.1) ×ˢ Icc r₁ (r₁ + p.2) ⊆ Ω' :=
    rect_subset_of_ball (fun z hz ↦ hball₀ (Metric.ball_subset_ball (min_le_left _ _) hz))
      hp1_pos hp2_pos hp_ball
  have hdiff_bound : ∀ z₁ ∈ Icc l₁ (l₁ + p.1), ∀ z₂ ∈ Icc r₁ (r₁ + p.2),
      |W (z₁, z₂) - W (l₁, r₁)| ≤ ε / 2 := by
    intro z₁ hz₁ z₂ hz₂
    have hmem := rect_subset_of_ball (Metric.ball_subset_ball (min_le_right δ₀ δ₁))
      hp1_pos hp2_pos hp_ball (show (z₁, z₂) ∈ _ from ⟨hz₁, hz₂⟩)
    exact (Real.dist_eq _ _ ▸ hball₁ hmem).le
  have hint_slice : ∀ z₁ ∈ Icc l₁ (l₁ + p.1),
      IntervalIntegrable (fun z₂ ↦ W (z₁, z₂)) volume r₁ (r₁ + p.2) := fun z₁ hz₁ ↦
    (((hW.mono hrect_sub).comp (continuousOn_const.prodMk continuousOn_id)
      fun z₂ hz₂ ↦ ⟨hz₁, hz₂⟩).mono (uIcc_of_le hp2_le).subset).intervalIntegrable
  have houter_cont : ContinuousOn (fun z₁ ↦ ∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂))
      (Icc l₁ (l₁ + p.1)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (F := fun z₂ z₁ ↦ W (z₁, z₂))
      ((hW.mono hrect_sub).comp (continuousOn_snd.prodMk continuousOn_fst)
        fun q hq ↦ ⟨hq.2, hq.1⟩)
      continuousOn_const continuousOn_const
      (fun _ _ ↦ left_mem_Icc.mpr hp2_le) (fun _ _ ↦ right_mem_Icc.mpr hp2_le)
  have houter_int : IntervalIntegrable (fun z₁ ↦ ∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂))
      volume l₁ (l₁ + p.1) :=
    (houter_cont.mono (uIcc_of_le hp1_le).subset).intervalIntegrable
  have hconst_int : ∫ z₁ in l₁..(l₁ + p.1), ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁) =
      (p.1 * p.2) * W (l₁, r₁) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsub_eq : (p.1 * p.2)⁻¹ * (∫ z₁ in l₁..(l₁ + p.1), ∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) -
        W (l₁, r₁) =
      (p.1 * p.2)⁻¹ * ∫ z₁ in l₁..(l₁ + p.1),
        ((∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) - ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁)) := by
    rw [intervalIntegral.integral_sub houter_int intervalIntegrable_const, hconst_int]
    have hne : p.1 * p.2 ≠ 0 := mul_ne_zero hp1_pos.ne' hp2_pos.ne'
    field_simp [hne]
  have hinner_bd : ∀ z₁ ∈ uIoc l₁ (l₁ + p.1),
      |(∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) - ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁)| ≤
        (ε / 2) * p.2 := by
    intro z₁ hz₁
    have hz₁_Icc : z₁ ∈ Icc l₁ (l₁ + p.1) := uIcc_of_le hp1_le ▸ uIoc_subset_uIcc hz₁
    rw [← intervalIntegral.integral_sub (hint_slice z₁ hz₁_Icc) intervalIntegrable_const]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun z₂ ↦ W (z₁, z₂) - W (l₁, r₁)) (a := r₁) (b := r₁ + p.2) (C := ε / 2)
      fun z₂ hz₂ ↦ by
        have hz₂_Icc : z₂ ∈ Icc r₁ (r₁ + p.2) := uIcc_of_le hp2_le ▸ uIoc_subset_uIcc hz₂
        simpa [Real.norm_eq_abs] using hdiff_bound z₁ hz₁_Icc z₂ hz₂_Icc
    simpa [Real.norm_eq_abs, abs_of_pos hp2_pos] using hb
  have houter_bd : |∫ z₁ in l₁..(l₁ + p.1),
        ((∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) - ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁))| ≤
      (ε / 2) * p.2 * p.1 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun z₁ ↦ (∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) -
        ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁))
      (a := l₁) (b := l₁ + p.1) (C := (ε / 2) * p.2) fun z₁ hz₁ ↦ by
      simpa [Real.norm_eq_abs] using hinner_bd z₁ hz₁
    simpa [Real.norm_eq_abs, abs_of_pos hp1_pos] using hb
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_inv, abs_of_pos (mul_pos hp1_pos hp2_pos)]
  calc (p.1 * p.2)⁻¹ * |∫ z₁ in l₁..(l₁ + p.1),
          ((∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂)) - ∫ z₂ in r₁..(r₁ + p.2), W (l₁, r₁))|
      ≤ (p.1 * p.2)⁻¹ * ((ε / 2) * p.2 * p.1) :=
        mul_le_mul_of_nonneg_left houter_bd (inv_nonneg.mpr (mul_pos hp1_pos hp2_pos).le)
    _ = ε / 2 := by
        have hne : p.1 * p.2 ≠ 0 := mul_ne_zero hp1_pos.ne' hp2_pos.ne'
        field_simp [hne]
    _ < ε := half_lt_self hε

/-- Mixed difference quotient of a `C²` function `v` over `[l₁, l₁ + l] × [r₁, r₁ + r]` converges
to `partialX₁X₂ v (l₁, r₁)` as `(l, r) → (0, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem tendsto_diffQuot_rect_partialX₁X₂ {v : ℝ × ℝ → ℝ} {Ω' : Set (ℝ × ℝ)} {l₁ r₁ : ℝ}
    (hΩ' : IsOpen Ω') (hv : ContDiffOn ℝ 2 v Ω') (hz : (l₁, r₁) ∈ Ω') :
    Tendsto (fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ *
          (v (l₁, r₁) - v (l₁, r₁ + p.2) + v (l₁ + p.1, r₁ + p.2) - v (l₁ + p.1, r₁)))
      (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 (partialX₁X₂ v (l₁, r₁))) := by
  have havg := tendsto_avg_rect_integral hΩ' (continuousOn_partialX₁X₂ hΩ' hv) hz
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ' (l₁, r₁) hz
  have h_eq : (fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ *
          (v (l₁, r₁) - v (l₁, r₁ + p.2) + v (l₁ + p.1, r₁ + p.2) - v (l₁ + p.1, r₁))) =ᶠ[
      𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)]
      fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ *
          ∫ z₁ in l₁..(l₁ + p.1), ∫ z₂ in r₁..(r₁ + p.2), partialX₁X₂ v (z₁, z₂) := by
    have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
        p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ_pos))
    filter_upwards [hsmall] with p ⟨hp_pos, hp_ball⟩
    have hp1_pos : 0 < p.1 := hp_pos.1
    have hp2_pos : 0 < p.2 := hp_pos.2
    have hrect : uIcc l₁ (l₁ + p.1) ×ˢ uIcc r₁ (r₁ + p.2) ⊆ Ω' := by
      rw [uIcc_of_le (le_add_of_nonneg_right hp1_pos.le),
        uIcc_of_le (le_add_of_nonneg_right hp2_pos.le)]
      exact rect_subset_of_ball hball hp1_pos hp2_pos hp_ball
    rw [intervalIntegral_intervalIntegral_partialX₁X₂ hΩ' hv hrect]
  exact havg.congr' h_eq.symm

/-- **Theorem 2 (Converse mean-value theorem)**: Let `a, b, c ∈ C²(Ω)`, `f ∈ C¹(Ω × ℝ³)`,
`u ∈ C²(Ω)`, `b² - ac > 0` on `Ω`, and `(γ₁, γ₂)` be a `C²` characteristic diffeomorphism
`hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω'`. If Eq. (4.1) holds for every curvilinear characteristic
parallelogram with `[l₁, l₂] × [r₁, r₂] ⊆ Ω'` (`l₁ < l₂`, `r₁ < r₂`), then `u` is a solution of
Eq. (2.1) on `Ω`. -/
theorem theorem_4_2 {a b c : ℝ × ℝ → ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    (ha : ContDiffOn ℝ 2 a Ω) (hb : ContDiffOn ℝ 2 b Ω) (hc : ContDiffOn ℝ 2 c Ω)
    (hf : ContDiffOn ℝ 1 f (Ω ×ˢ univ)) (hu : ContDiffOn ℝ 2 u Ω)
    (hpara : ∀ l₁ l₂ r₁ r₂ : ℝ, l₁ < l₂ → r₁ < r₂ → Icc l₁ l₂ ×ˢ Icc r₁ r₂ ⊆ Ω' →
      u (γInv (l₁, r₁)) - u (γInv (l₁, r₂)) + u (γInv (l₂, r₂)) - u (γInv (l₂, r₁)) =
        ∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂,
          kernelKTilde a b c f γ₁ γ₂ γInv (z₁, z₂)
            (u (γInv (z₁, z₂))) (partialX₁ u (γInv (z₁, z₂))) (partialX₂ u (γInv (z₁, z₂)))) :
    IsSemilinearSolution a b c f u Ω := by
  set v : ℝ × ℝ → ℝ := u ∘ γInv
  set W : ℝ × ℝ → ℝ := fun z ↦ kernelKTilde a b c f γ₁ γ₂ γInv z
    (u (γInv z)) (partialX₁ u (γInv z)) (partialX₂ u (γInv z))
  have hv_c2 : ContDiffOn ℝ 2 v Ω' := hu.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hW_cont : ContinuousOn W Ω' := continuousOn_kernelKTilde_of_solution hhyp h₁ h₂ hd
    ha.continuousOn hb.continuousOn hc.continuousOn hf.continuousOn hu
  rw [isSemilinearSolution_iff]
  intro x hx
  set l₁ := γ₁ x
  set r₁ := γ₂ x
  have hzΩ' : (l₁, r₁) ∈ Ω' := hd.mapsTo_fwd hx
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hd.isOpen_codom (l₁, r₁) hzΩ'
  have h_eq : (fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ *
          (v (l₁, r₁) - v (l₁, r₁ + p.2) + v (l₁ + p.1, r₁ + p.2) - v (l₁ + p.1, r₁))) =ᶠ[
      𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)]
      fun p : ℝ × ℝ ↦
        (p.1 * p.2)⁻¹ * ∫ z₁ in l₁..(l₁ + p.1), ∫ z₂ in r₁..(r₁ + p.2), W (z₁, z₂) := by
    have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
        p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ_pos))
    filter_upwards [hsmall] with p ⟨hp_pos, hp_ball⟩
    have hp1_pos : 0 < p.1 := hp_pos.1
    have hp2_pos : 0 < p.2 := hp_pos.2
    have hrect : Icc l₁ (l₁ + p.1) ×ˢ Icc r₁ (r₁ + p.2) ⊆ Ω' :=
      rect_subset_of_ball hball hp1_pos hp2_pos hp_ball
    have hp := hpara l₁ (l₁ + p.1) r₁ (r₁ + p.2) (by linarith) (by linarith) hrect
    exact congrArg ((p.1 * p.2)⁻¹ * ·) hp
  have ht_lhs := tendsto_diffQuot_rect_partialX₁X₂ hd.isOpen_codom hv_c2 hzΩ'
  have ht_rhs := tendsto_avg_rect_integral hd.isOpen_codom hW_cont hzΩ'
  have hne_bot : (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] ((0 : ℝ), (0 : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioi]
    exact ⟨le_rfl, le_rfl⟩
  have hpt : partialX₁X₂ v (l₁, r₁) = W (l₁, r₁) :=
    tendsto_nhds_unique (ht_lhs.congr' h_eq) ht_rhs
  dsimp only [v, W, l₁, r₁] at hpt
  rw [hd.left_inv hx] at hpt
  exact hyperbolicOp_eq_of_partialX₁X₂_comp_inv_eq hhyp h₁ h₂ hd hu hx hpt

end Theorem2

end Papers.arxiv_2204_09408

end
