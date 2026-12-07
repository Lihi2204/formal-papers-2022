module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.Defs
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman Distances and Bregman Proximal Operators (Section 4)

Formalizes Section 4 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):

* Bregman distance `bregmanDist`, inner-product formula, and three-point identity.
* Relational Bregman proximal operator `IsBregmanProx` `(e-prox-opt)` and its subdifferential
  equivalence `isBregmanProx_iff_mem_subdifferential`.
* Bregman proximal three-point inequalities `bregmanProx_three_point` `(e-prox-cond)` and
  `bregmanProx_smul_three_point`, uniqueness under strict convexity, and recovery of the Euclidean
  proximal operator `VariationalAnalysis.proximalOp` `(e-prox)`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (subdifferential)
open VariationalAnalysis (InGamma0 proximalOp halfNormSq)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

section PrivateCalculus

private lemma convexOn_tangent_le' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh : ConvexOn ℝ D h) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ h x) :
    h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hg : HasDerivAt g ⟪gradient h x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt 0 hline
    have hcomp' : HasDerivAt g (fderiv ℝ h x (y - x)) 0 := hcomp
    rwa [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp'
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ h y - h x := fun t ht ↦ by
    have hmem := hh.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hmem
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    rw [div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hmem
    linarith
  have hlim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 ⟪gradient h x, y - x⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg.hasDerivWithinAt
  have hle : ⟪gradient h x, y - x⟫_ℝ ≤ h y - h x :=
    le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

private lemma coe_mul_ne_bot {E : Type*} {f : E → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    {τ : ℝ} (hτ : 0 < τ) (z : E) : (τ : EReal) * f z ≠ ⊥ := by
  cases hfz : f z with
  | bot => exact absurd hfz (hf_bot z)
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hτ]; simp

private lemma convex_epigraph_coe_mul {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f : E → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) {τ : ℝ} (hτ : 0 < τ) :
    Convex ℝ {p : E × ℝ | (τ : EReal) * f p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a₁ a₂ ha₁ ha₂ hsum
  change (τ : EReal) * f p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change (τ : EReal) * f p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change (τ : EReal) * f (a₁ • p₁ + a₂ • p₂).1 ≤ ((a₁ • p₁ + a₂ • p₂).2 : EReal)
  have hdiv {x : E} {r : ℝ} (hr : (τ : EReal) * f x ≤ (r : EReal)) :
      ((x, r / τ) : E × ℝ) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    change f x ≤ ((r / τ : ℝ) : EReal)
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => rw [hfx, EReal.coe_mul_top_of_pos hτ] at hr; exact absurd hr (by simp)
    | coe s =>
      rw [hfx, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hr
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hτ]
      linarith
  have hc := hf_conv (hdiv hp₁) (hdiv hp₂) ha₁ ha₂ hsum
  change f (a₁ • p₁.1 + a₂ • p₂.1) ≤ ((a₁ * (p₁.2 / τ) + a₂ * (p₂.2 / τ) : ℝ) : EReal) at hc
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  cases hfc : f (a₁ • p₁.1 + a₂ • p₂.1) with
  | bot => exact absurd hfc (hf_bot _)
  | top => rw [hfc] at hc; exact absurd hc (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [hfc, EReal.coe_le_coe_iff] at hc
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hc hτ.le
    have halg : τ * (a₁ * (p₁.2 / τ) + a₂ * (p₂.2 / τ)) = a₁ * p₁.2 + a₂ * p₂.2 := by
      field_simp [hτ.ne']
    linarith

end PrivateCalculus

section BregmanDistBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bregman distance generated by a kernel `φ : E → EReal`, defined via
`PaperLib.Optimization.erealBregmanDiv φ x y`. -/
def bregmanDist (φ : E → EReal) (x y : E) : ℝ := PaperLib.Optimization.erealBregmanDiv φ x y

theorem bregmanDist_def (φ : E → EReal) (x y : E) :
    bregmanDist φ x y = PaperLib.Optimization.erealBregmanDiv φ x y := (rfl)

@[simp, grind =] theorem bregmanDist_self (φ : E → EReal) (x : E) : bregmanDist φ x x = 0 := by
  rw [bregmanDist_def, PaperLib.Optimization.erealBregmanDiv_def, bregmanDivergence_def]
  simp

@[simp] theorem bregmanDist_halfNormSq (x y : E) :
    bregmanDist (halfNormSq : E → EReal) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [bregmanDist_def, PaperLib.Optimization.erealBregmanDiv_def]
  have h : (fun z : E ↦ ((halfNormSq : E → EReal) z).toReal) =
      fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; simp [VariationalAnalysis.toReal_halfNormSq, one_div]
  rw [h, bregmanDivergence_half_norm_sq]

/-- Relational specification of `xHat = prox_f^φ(y, a)` `(e-prox-opt)`:
`xHat ∈ effDom f ∩ interior (effDom φ)` and `xHat` minimizes `x ↦ (f x).toReal + ⟪a, x⟫ + d(x, y)`
over `x ∈ effDom f ∩ effDom φ`. -/
def IsBregmanProx (φ f : E → EReal) (y a xHat : E) : Prop :=
  xHat ∈ effDom f ∩ interior (effDom φ) ∧
    ∀ x ∈ effDom f ∩ effDom φ,
      (f xHat).toReal + ⟪a, xHat⟫_ℝ + bregmanDist φ xHat y ≤
        (f x).toReal + ⟪a, x⟫_ℝ + bregmanDist φ x y

theorem isBregmanProx_def (φ f : E → EReal) (y a xHat : E) :
    IsBregmanProx φ f y a xHat ↔
      xHat ∈ effDom f ∩ interior (effDom φ) ∧
        ∀ x ∈ effDom f ∩ effDom φ,
          (f xHat).toReal + ⟪a, xHat⟫_ℝ + bregmanDist φ xHat y ≤
            (f x).toReal + ⟪a, x⟫_ℝ + bregmanDist φ x y :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanProx_iff {φ f : E → EReal} {y a xHat : E} :
    IsBregmanProx φ f y a xHat ↔
      xHat ∈ effDom f ∩ interior (effDom φ) ∧
        ∀ x ∈ effDom f ∩ effDom φ,
          (f xHat).toReal + ⟪a, xHat⟫_ℝ + bregmanDist φ xHat y ≤
            (f x).toReal + ⟪a, x⟫_ℝ + bregmanDist φ x y :=
  (Iff.rfl)

end BregmanDistBasic

section BregmanProximalSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem bregmanDist_eq_inner {φ : E → EReal} {y : E}
    (hy : DifferentiableAt ℝ (fun z ↦ (φ z).toReal) y) (x : E) :
    bregmanDist φ x y =
      (φ x).toReal - (φ y).toReal - ⟪gradient (fun z ↦ (φ z).toReal) y, x - y⟫_ℝ :=
  PaperLib.Optimization.erealBregmanDiv_eq_inner hy x

theorem bregmanDist_three_point {φ : E → EReal} {y z : E}
    (hy : DifferentiableAt ℝ (fun u ↦ (φ u).toReal) y)
    (hz : DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z) (x : E) :
    bregmanDist φ x z = bregmanDist φ x y + bregmanDist φ y z +
      ⟪gradient (fun u ↦ (φ u).toReal) y - gradient (fun u ↦ (φ u).toReal) z, x - y⟫_ℝ :=
  PaperLib.Optimization.erealBregmanDiv_three_point hy hz x

/-- Nonnegativity of `bregmanDist φ x y` on `effDom φ × interior (effDom φ)` when `(φ ·).toReal`
is convex on `effDom φ` and differentiable on `interior (effDom φ)`. -/
theorem bregmanDist_nonneg_of_convexOn {φ : E → EReal}
    (hφ_conv : ConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    {x y : E} (hx : x ∈ effDom φ) (hy : y ∈ interior (effDom φ)) :
    0 ≤ bregmanDist φ x y := by
  have hdy := hφ_diff y hy
  rw [bregmanDist_eq_inner hdy]
  linarith [convexOn_tangent_le' hφ_conv (interior_subset hy) hx hdy]

/-- Equivalence between the Bregman-distance proximal objective and the tilted kernel objective:
`xHat = prox_f^φ(y, a)` holds iff `xHat ∈ effDom f ∩ interior (effDom φ)` and `xHat` minimizes
`x ↦ (f x).toReal + ⟪a, x⟫_ℝ + (φ x).toReal - ⟪∇φ(y), x⟫_ℝ` over `effDom f ∩ effDom φ`. -/
theorem isBregmanProx_iff_tilted {φ f : E → EReal} {y : E}
    (hy : DifferentiableAt ℝ (fun u ↦ (φ u).toReal) y) (a xHat : E) :
    IsBregmanProx φ f y a xHat ↔
      xHat ∈ effDom f ∩ interior (effDom φ) ∧
        ∀ x ∈ effDom f ∩ effDom φ,
          (f xHat).toReal + ⟪a, xHat⟫_ℝ + (φ xHat).toReal -
              ⟪gradient (fun u ↦ (φ u).toReal) y, xHat⟫_ℝ ≤
            (f x).toReal + ⟪a, x⟫_ℝ + (φ x).toReal -
              ⟪gradient (fun u ↦ (φ u).toReal) y, x⟫_ℝ := by
  rw [isBregmanProx_iff]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  rw [bregmanDist_eq_inner hy xHat, bregmanDist_eq_inner hy x, inner_sub_right, inner_sub_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Subdifferential characterization of the Bregman proximal operator `(e-prox-opt)`:
`xHat = prox_f^φ(y, a)` holds iff `xHat ∈ interior (effDom φ)` and
`∇φ(y) - ∇φ(xHat) - a ∈ ∂f(xHat)`. -/
theorem isBregmanProx_iff_mem_subdifferential {φ f : E → EReal}
    (hφ_conv : ConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {y : E} (hy : y ∈ interior (effDom φ)) (a xHat : E) :
    IsBregmanProx φ f y a xHat ↔
      xHat ∈ interior (effDom φ) ∧
        gradient (fun z ↦ (φ z).toReal) y - gradient (fun z ↦ (φ z).toReal) xHat - a ∈
          subdifferential (innerₗ E) f xHat := by
  have hdy := hφ_diff y hy
  constructor
  · rintro ⟨⟨hxf, hxint⟩, hmin⟩
    have hxf' : f xHat ≠ ⊤ := (mem_effDom_iff.1 hxf)
    refine ⟨hxint, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      hf_bot hxf').2 fun x hx_dom ↦ ?_⟩
    have hdx := hφ_diff xHat hxint
    have hf_on : ConvexOn ℝ (effDom f) (fun u ↦ (f u).toReal) := by
      have hon := TauCeti.convexOn_toReal hf_conv hf_bot
      simpa [effDom_def] using hon
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), xHat + t • (x - xHat) ∈ interior (effDom φ) := by
      have hcont : Continuous (fun t : ℝ ↦ xHat + t • (x - xHat)) := by fun_prop
      have ht0 : Tendsto (fun t : ℝ ↦ xHat + t • (x - xHat)) (𝓝 0) (𝓝 xHat) := by
        simpa using hcont.tendsto 0
      exact nhdsWithin_le_nhds (ht0 (isOpen_interior.mem_nhds hxint))
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slope (fun s : ℝ ↦ -(φ (xHat + s • (x - xHat))).toReal) 0 t ≤
          (f x).toReal - (f xHat).toReal +
            ⟪a - gradient (fun z ↦ (φ z).toReal) y, x - xHat⟫_ℝ := by
      filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with t ht_int ht01
      have htf : xHat + t • (x - xHat) ∈ effDom f := by
        rw [mem_effDom_iff, show xHat + t • (x - xHat) = (1 - t) • xHat + t • x by module]
        exact (TauCeti.convex_setOf_ne_top hf_conv) hxf' hx_dom (sub_nonneg.2 ht01.2.le)
          ht01.1.le (sub_add_cancel 1 t)
      have hle := hmin _ ⟨htf, interior_subset ht_int⟩
      rw [bregmanDist_eq_inner hdy, bregmanDist_eq_inner hdy] at hle
      have hf_t : (f (xHat + t • (x - xHat))).toReal ≤
          (1 - t) * (f xHat).toReal + t * (f x).toReal := by
        rw [show xHat + t • (x - xHat) = (1 - t) • xHat + t • x by module]
        simpa only [smul_eq_mul] using hf_on.2 hxf (mem_effDom_iff.2 hx_dom)
          (sub_nonneg.2 ht01.2.le) ht01.1.le (sub_add_cancel 1 t)
      have ha1 : ⟪a, xHat + t • (x - xHat)⟫_ℝ - ⟪a, xHat⟫_ℝ = t * ⟪a, x - xHat⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]; ring
      have hp1 : ⟪gradient (fun z ↦ (φ z).toReal) y, (xHat + t • (x - xHat)) - y⟫_ℝ -
          ⟪gradient (fun z ↦ (φ z).toReal) y, xHat - y⟫_ℝ =
          t * ⟪gradient (fun z ↦ (φ z).toReal) y, x - xHat⟫_ℝ := by
        rw [show xHat + t • (x - xHat) - y = (xHat - y) + t • (x - xHat) by abel,
          inner_add_right, real_inner_smul_right]; ring
      have hnum : -((φ (xHat + t • (x - xHat))).toReal - (φ xHat).toReal) ≤
          t * ((f x).toReal - (f xHat).toReal +
            ⟪a - gradient (fun z ↦ (φ z).toReal) y, x - xHat⟫_ℝ) := by
        rw [inner_sub_left]; linarith
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
      rw [div_le_iff₀ ht01.1]
      linarith
    have hderiv : HasDerivAt (fun s : ℝ ↦ -(φ (xHat + s • (x - xHat))).toReal)
        (-⟪gradient (fun z ↦ (φ z).toReal) xHat, x - xHat⟫_ℝ) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ xHat + s • (x - xHat)) (x - xHat) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xHat)).const_add xHat
      have hφ' : HasFDerivAt (fun z ↦ (φ z).toReal) (fderiv ℝ (fun z ↦ (φ z).toReal) xHat)
          (xHat + (0 : ℝ) • (x - xHat)) := by
        simpa using hdx.hasFDerivAt
      have hcomp := (hφ'.comp_hasDerivAt 0 hline).neg
      have hcomp' : HasDerivAt (fun s : ℝ ↦ -(φ (xHat + s • (x - xHat))).toReal)
          (-fderiv ℝ (fun z ↦ (φ z).toReal) xHat (x - xHat)) 0 := hcomp
      rwa [hdx.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp'
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
    have hfin := le_of_tendsto hlim hslope
    rw [innerₗ_apply_apply, real_inner_comm _ (x - xHat), inner_sub_left, inner_sub_left]
    rw [inner_sub_left] at hfin
    linarith
  · rintro ⟨hxint, hsub⟩
    have hxf : xHat ∈ effDom f :=
      mem_effDom_iff.2 (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub)
    refine ⟨⟨hxf, hxint⟩, fun x ⟨hx_f, hx_phi⟩ ↦ ?_⟩
    have hdx := hφ_diff xHat hxint
    have hsub_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
      (mem_effDom_iff.1 hx_f)
    rw [innerₗ_apply_apply, real_inner_comm _ (x - xHat), inner_sub_left, inner_sub_left,
      inner_sub_right a x xHat] at hsub_le
    have hphi_nonneg : 0 ≤ bregmanDist φ x xHat := by
      rw [bregmanDist_eq_inner hdx]
      have ht := convexOn_tangent_le' hφ_conv (interior_subset hxint) hx_phi hdx
      linarith
    have h3 := bregmanDist_three_point hdx hdy x
    rw [inner_sub_left] at h3
    linarith

/-- **Bregman proximal three-point inequality** `(e-prox-cond)`: if `xHat` solves `prox_f^φ(y, a)`,
then for all `x ∈ effDom f ∩ effDom φ`,
`(f xHat).toReal + ⟪a, xHat⟫ + d(xHat, y) + d(x, xHat) - d(x, y) ≤ (f x).toReal + ⟪a, x⟫`. -/
theorem bregmanProx_three_point {φ f : E → EReal}
    (hφ_conv : ConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {y a xHat : E} (hy : y ∈ interior (effDom φ)) (hprox : IsBregmanProx φ f y a xHat)
    {x : E} (hx : x ∈ effDom f ∩ effDom φ) :
    (f xHat).toReal + ⟪a, xHat⟫_ℝ + bregmanDist φ xHat y + bregmanDist φ x xHat -
        bregmanDist φ x y ≤
      (f x).toReal + ⟪a, x⟫_ℝ := by
  obtain ⟨hxint, hsub⟩ :=
    (isBregmanProx_iff_mem_subdifferential hφ_conv hφ_diff hf_bot hf_conv hy a xHat).1 hprox
  have hdx := hφ_diff xHat hxint
  have hdy := hφ_diff y hy
  have hsub_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
    (mem_effDom_iff.1 hx.1)
  rw [innerₗ_apply_apply, real_inner_comm _ (x - xHat), inner_sub_left, inner_sub_left,
    inner_sub_right a x xHat] at hsub_le
  have h3 := bregmanDist_three_point hdx hdy x
  rw [inner_sub_left] at h3
  linarith

/-- Three-point equivalence `(e-prox-cond)` for the Bregman proximal operator:
`xHat = prox_f^φ(y, a)` holds iff `xHat ∈ effDom f ∩ interior (effDom φ)` and the three-point
inequality `(f xHat).toReal + ⟪a, xHat⟫ + d(xHat, y) + d(x, xHat) - d(x, y) ≤ (f x).toReal + ⟪a, x⟫`
holds for all `x ∈ effDom f ∩ effDom φ`. -/
theorem isBregmanProx_iff_three_point {φ f : E → EReal}
    (hφ_conv : ConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {y : E} (hy : y ∈ interior (effDom φ)) (a xHat : E) :
    IsBregmanProx φ f y a xHat ↔
      xHat ∈ effDom f ∩ interior (effDom φ) ∧
        ∀ x ∈ effDom f ∩ effDom φ,
          (f xHat).toReal + ⟪a, xHat⟫_ℝ + bregmanDist φ xHat y + bregmanDist φ x xHat -
              bregmanDist φ x y ≤
            (f x).toReal + ⟪a, x⟫_ℝ := by
  refine ⟨fun hprox ↦ ⟨hprox.1, fun x hx ↦
      bregmanProx_three_point hφ_conv hφ_diff hf_bot hf_conv hy hprox hx⟩, ?_⟩
  rintro ⟨hxHat, h3⟩
  rw [isBregmanProx_iff]
  refine ⟨hxHat, fun x hx ↦ ?_⟩
  have hnn := bregmanDist_nonneg_of_convexOn hφ_conv hφ_diff hx.2 hxHat.2
  linarith [h3 x hx]

/-- Three-point inequality for scaled proximal parameter `τ * f` `(τ > 0)`:
`τ * (f xHat - f x) ≤ d(x, y) - d(xHat, y) - d(x, xHat) + ⟪a, x - xHat⟫`. -/
theorem bregmanProx_smul_three_point {φ f : E → EReal}
    (hφ_conv : ConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {τ : ℝ} (hτ : 0 < τ) {y a xHat : E} (hy : y ∈ interior (effDom φ))
    (hprox : IsBregmanProx φ (fun z ↦ (τ : EReal) * f z) y a xHat)
    {x : E} (hx : x ∈ effDom f ∩ effDom φ) :
    τ * ((f xHat).toReal - (f x).toReal) ≤
      bregmanDist φ x y - bregmanDist φ xHat y - bregmanDist φ x xHat + ⟪a, x - xHat⟫_ℝ := by
  have hf_smul_bot : ∀ z, (τ : EReal) * f z ≠ ⊥ := coe_mul_ne_bot hf_bot hτ
  have hf_smul_conv : Convex ℝ {p : E × ℝ | (τ : EReal) * f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_coe_mul hf_bot hf_conv hτ
  have hx_smul : x ∈ effDom (fun z ↦ (τ : EReal) * f z) ∩ effDom φ := by
    refine ⟨?_, hx.2⟩
    have hfx : f x ≠ ⊤ := mem_effDom_iff.1 hx.1
    rw [mem_effDom_iff]
    cases hval : f x with
    | bot => exact absurd hval (hf_bot x)
    | top => exact absurd hval hfx
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  have h3 := bregmanProx_three_point hφ_conv hφ_diff hf_smul_bot hf_smul_conv hy hprox hx_smul
  have hdom_xHat : (τ : EReal) * f xHat ≠ ⊤ :=
    (mem_effDom_iff (φ := fun z ↦ (τ : EReal) * f z)).1 hprox.1.1
  have hfxHat : f xHat ≠ ⊤ := by
    intro ht
    rw [ht, EReal.coe_mul_top_of_pos hτ] at hdom_xHat
    exact hdom_xHat rfl
  have htr1 : ((τ : EReal) * f xHat).toReal = τ * (f xHat).toReal := by
    cases hfxH : f xHat with
    | bot => exact absurd hfxH (hf_bot xHat)
    | top => exact absurd hfxH hfxHat
    | coe r => simp [← EReal.coe_mul]
  have htr2 : ((τ : EReal) * f x).toReal = τ * (f x).toReal := by
    cases hfx' : f x with
    | bot => exact absurd hfx' (hf_bot x)
    | top => exact absurd hfx' (mem_effDom_iff.1 hx.1)
    | coe r => simp [← EReal.coe_mul]
  rw [htr1, htr2] at h3
  rw [inner_sub_right, mul_sub]
  linarith

/-- Uniqueness of the Bregman proximal point when `φ` is strictly convex on `effDom φ`. -/
theorem isBregmanProx_unique_of_strictConvexOn {φ f : E → EReal}
    (hφ_sc : StrictConvexOn ℝ (effDom φ) (fun z ↦ (φ z).toReal))
    (hφ_diff : ∀ z ∈ interior (effDom φ), DifferentiableAt ℝ (fun u ↦ (φ u).toReal) z)
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {y : E} (hy : y ∈ interior (effDom φ)) {a x₁ x₂ : E}
    (h₁ : IsBregmanProx φ f y a x₁) (h₂ : IsBregmanProx φ f y a x₂) :
    x₁ = x₂ := by
  by_contra hne
  have h₁_3 := bregmanProx_three_point hφ_sc.convexOn hφ_diff hf_bot hf_conv hy h₁
    ⟨h₂.1.1, interior_subset h₂.1.2⟩
  have h₂_3 := bregmanProx_three_point hφ_sc.convexOn hφ_diff hf_bot hf_conv hy h₂
    ⟨h₁.1.1, interior_subset h₁.1.2⟩
  have hsc1 : 0 < bregmanDist φ x₂ x₁ := by
    have hdx1 := hφ_diff x₁ h₁.1.2
    rw [bregmanDist_eq_inner hdx1]
    set m : E := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    have hm_dom : m ∈ effDom φ :=
      hφ_sc.1 (interior_subset h₁.1.2) (interior_subset h₂.1.2) (by positivity) (by positivity)
        (by norm_num)
    have htan := convexOn_tangent_le' hφ_sc.convexOn (interior_subset h₁.1.2) hm_dom hdx1
    have hstrict : (φ m).toReal < (1 / 2 : ℝ) * (φ x₁).toReal + (1 / 2 : ℝ) * (φ x₂).toReal := by
      simpa only [smul_eq_mul] using hφ_sc.2 (interior_subset h₁.1.2) (interior_subset h₂.1.2)
        hne (by positivity) (by positivity) (by norm_num)
    have hm_sub : m - x₁ = (1 / 2 : ℝ) • (x₂ - x₁) := by
      dsimp only [m]
      rw [show (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ - x₁ =
        (-(1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ by module]
      module
    rw [hm_sub, real_inner_smul_right] at htan
    linarith
  have hnn2 : 0 ≤ bregmanDist φ x₁ x₂ := by
    have hdx2 := hφ_diff x₂ h₂.1.2
    rw [bregmanDist_eq_inner hdx2]
    have htan := convexOn_tangent_le' hφ_sc.convexOn (interior_subset h₂.1.2)
      (interior_subset h₁.1.2) hdx2
    linarith
  linarith

/-- Scaled Bregman proximal operator equivalence for Euclidean kernel:
`IsBregmanProx halfNormSq (fun z ↦ (τ : EReal) * f z) y (τ • a) xHat ↔
xHat = proximalOp f τ (y - τ • a)` for `τ : ℝ≥0`, `0 < τ`. -/
theorem isBregmanProx_halfNormSq_smul_iff {f : E → EReal} (hf : InGamma0 f) {τ : ℝ≥0}
    (hτ : 0 < τ) (y a xHat : E) :
    IsBregmanProx halfNormSq (fun z ↦ ((τ : ℝ) : EReal) * f z) y ((τ : ℝ) • a) xHat ↔
      xHat = proximalOp f τ (y - (τ : ℝ) • a) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hdom : effDom (halfNormSq : E → EReal) = univ := by
    ext z; rw [mem_effDom_iff]; simp [VariationalAnalysis.halfNormSq_ne_top]
  have htoReal : (fun u : E ↦ ((halfNormSq : E → EReal) u).toReal) =
      fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    ext u; simp [VariationalAnalysis.toReal_halfNormSq, one_div]
  have hgrad_half : ∀ z : E, HasGradientAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_half_norm_sq z using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hφ_conv : ConvexOn ℝ (effDom (halfNormSq : E → EReal))
      (fun z ↦ ((halfNormSq : E → EReal) z).toReal) := by
    rw [hdom, htoReal]
    exact (convexOn_univ_iff_bregmanDivergence_nonneg
      (fun z ↦ (hgrad_half z).differentiableAt)).2 fun u v ↦ by
      rw [bregmanDivergence_half_norm_sq]; positivity
  have hφ_diff : ∀ z ∈ interior (effDom (halfNormSq : E → EReal)),
      DifferentiableAt ℝ (fun u : E ↦ ((halfNormSq : E → EReal) u).toReal) z := by
    intro z _
    rw [htoReal]
    exact (hgrad_half z).differentiableAt
  have hgrad : ∀ z : E, gradient (fun u : E ↦ ((halfNormSq : E → EReal) u).toReal) z = z := by
    intro z
    rw [htoReal]
    exact (hgrad_half z).gradient
  have hf_smul_bot : ∀ z, ((τ : ℝ) : EReal) * f z ≠ ⊥ := coe_mul_ne_bot hf.ne_bot hτ_pos
  have hf_smul_conv : Convex ℝ {p : E × ℝ | ((τ : ℝ) : EReal) * f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_coe_mul hf.ne_bot hf.convex_epigraph hτ_pos
  have hy : y ∈ interior (effDom (halfNormSq : E → EReal)) := by rw [hdom, interior_univ]; trivial
  rw [isBregmanProx_iff_mem_subdifferential hφ_conv hφ_diff hf_smul_bot hf_smul_conv hy
    ((τ : ℝ) • a) xHat, hdom, interior_univ]
  simp only [mem_univ, true_and, hgrad]
  have hsub_iff : y - xHat - (τ : ℝ) • a ∈
      subdifferential (innerₗ E) (fun z ↦ ((τ : ℝ) : EReal) * f z) xHat ↔
      (τ : ℝ)⁻¹ • ((y - (τ : ℝ) • a) - xHat) ∈ subdifferential (innerₗ E) f xHat := by
    rw [show y - xHat - (τ : ℝ) • a = (y - (τ : ℝ) • a) - xHat by abel]
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    cases hfx : f xHat with
    | bot => exact absurd hfx (hf.ne_bot xHat)
    | top => simp [EReal.coe_mul_top_of_pos hτ_pos]
    | coe rx =>
      simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
        true_and]
      refine forall_congr' fun z ↦ ?_
      cases hfz : f z with
      | bot => exact absurd hfz (hf.ne_bot z)
      | top => simp [EReal.coe_mul_top_of_pos hτ_pos]
      | coe rz =>
        rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
          EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply,
          real_inner_smul_right]
        exact ⟨fun h ↦ by
            have := mul_le_mul_of_nonneg_left h (inv_pos.2 hτ_pos).le
            field_simp [hτ_pos.ne'] at this ⊢; linarith,
          fun h ↦ by
            have := mul_le_mul_of_nonneg_left h hτ_pos.le
            field_simp [hτ_pos.ne'] at this ⊢; linarith⟩
  rw [hsub_iff, ← VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (VariationalAnalysis.isProperPotential_iff.2 ⟨hf.ne_bot, hf.exists_ne_top⟩)
    hf.convex_epigraph hf.lowerSemicontinuous hτ]

/-- Recovery of the Euclidean proximal operator `(e-prox)`:
for `φ = halfNormSq` and `f ∈ Γ₀`, `IsBregmanProx halfNormSq f y a xHat ↔
xHat = proximalOp f 1 (y - a)`. -/
theorem isBregmanProx_halfNormSq_iff {f : E → EReal} (hf : InGamma0 f) (y a xHat : E) :
    IsBregmanProx halfNormSq f y a xHat ↔ xHat = proximalOp f 1 (y - a) := by
  simpa using isBregmanProx_halfNormSq_smul_iff hf zero_lt_one y a xHat

end BregmanProximalSection

end Papers.arxiv_2203_00252

end

end
