module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.BakerDomain

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complete Invariance of the Baker Domain and Inclusion $A \subseteq U$

This module proves the complete invariance $F^{-1}(U) = U$ of the Baker domain $U$ of `skewMap`
and the resulting inclusion $A = \bigcup_{n \in \mathbb{N}} F^{-n}(L) \subseteq U$ needed for
Lemma 4 (`\label{l4}`) of Ramanpreet Kaur, *Baker domain for a transcendental skew-product*
(`arXiv:2212.04426v2`, Section 2, lines 115--116 and 149--154), under standard Lean axioms.

Because $F(z, w) = (h(z + w),\, h(2w) + 1)$ factors as a product of copies of the one-variable
entire function $h(\zeta) = e^{-\zeta} + \zeta$ composed with a linear shear, we prove
$F^{-1}(U) = U$ directly by:
1. showing that $h^{-1}(\{\mathrm{Re}\,\zeta > 1/2\})$ is path-connected, so the preimage of
   $R = \{\mathrm{Re}\,z > 1/2,\; \mathrm{Re}\,w > 3/2\} \subseteq U$ is path-connected and
   contained in $U$;
2. proving that connected subsets of $h^{-1}(\overline{B}(0, M))$ are bounded, which yields
   path-lifting for $h$ along any path avoiding the critical values $\{1 + 2\pi i k : k \in
   \mathbb{Z}\}$;
3. showing that removing the critical-value lines $\Sigma$ from the open connected domain $U$
   preserves path-connectedness, and lifting paths in $U \setminus \Sigma$ to connect any point of
   $F^{-1}(U)$ into $F^{-1}(R) \subseteq U$.

## Main declarations

* `Papers.arxiv_2212_04426.halfRightQuadrant`: the convex domain
  $\{\mathrm{Re}\,z > 1/2,\; \mathrm{Re}\,w > 3/2\} \subseteq U$.
* `Papers.arxiv_2212_04426.halfRightQuadrant_subset_bakerDomain`,
  `Papers.arxiv_2212_04426.isPathConnected_preimage_halfRightQuadrant`,
  `Papers.arxiv_2212_04426.preimage_halfRightQuadrant_subset_bakerDomain`: path-connectedness
  and inclusion $F^{-1}(R) \subseteq U$.
* `Papers.arxiv_2212_04426.preimage_bakerDomain_eq`,
  `Papers.arxiv_2212_04426.preimage_iterate_bakerDomain_eq`: complete invariance
  $F^{-n}(U) = U$.
* `Papers.arxiv_2212_04426.absorbingUnion_subset_bakerDomain`: the inclusion $A \subseteq U$.

## Source correspondence

* `main.tex`, Section 2, lines 115--116 and 149--154 (second
  inclusion of $U = A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$).
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-! ### The One-Variable Factor $h(\zeta) = e^{-\zeta} + \zeta$ -/

private def baseMap (ζ : ℂ) : ℂ := Complex.exp (-ζ) + ζ

private lemma baseMap_re (ζ : ℂ) :
    (baseMap ζ).re = Real.exp (-ζ.re) * Real.cos ζ.im + ζ.re := by
  simp [baseMap, Complex.exp_re]

private lemma baseMap_im (ζ : ℂ) :
    (baseMap ζ).im = -Real.exp (-ζ.re) * Real.sin ζ.im + ζ.im := by
  simp [baseMap, Complex.exp_im]

private lemma continuous_baseMap : Continuous baseMap :=
  (Complex.continuous_exp.comp continuous_neg).add continuous_id

private lemma skewMap_eq_baseMap (p : ℂ × ℂ) :
    skewMap p = (baseMap (p.1 + p.2), baseMap (2 * p.2) + 1) := by
  ext <;> simp [skewMap_def, skewFst_def, baseMap, add_assoc]

private lemma hasStrictDerivAt_baseMap (ζ : ℂ) :
    HasStrictDerivAt baseMap (1 - Complex.exp (-ζ)) ζ := by
  have h1 : HasStrictDerivAt (fun z : ℂ ↦ -z) (-1) ζ := (hasStrictDerivAt_id ζ).neg
  have h2 : HasStrictDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (Complex.exp (-ζ) * (-1)) ζ :=
    (Complex.hasStrictDerivAt_exp (-ζ)).comp ζ h1
  exact (h2.add (hasStrictDerivAt_id ζ)).congr_deriv (by ring)

private def critVals : Set ℂ :=
  {c : ℂ | ∃ k : ℤ, c = 1 + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)}

private lemma deriv_baseMap_ne_zero {ζ : ℂ} (hζ : baseMap ζ ∉ critVals) :
    1 - Complex.exp (-ζ) ≠ 0 := by
  intro h0
  have hexp : Complex.exp (-ζ) = 1 := sub_eq_zero.mp h0 |>.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hζeq : ζ = 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) := by
    have : -ζ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    push_cast
    linear_combination -this
  apply hζ
  refine ⟨-k, ?_⟩
  rw [baseMap, hexp, hζeq]

private lemma localInverse_baseMap {ζ : ℂ} (hζ : baseMap ζ ∉ critVals) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      ζ ∈ e.source ∧ baseMap ζ ∈ e.target ∧ (e : ℂ → ℂ) = baseMap := by
  set c : ℂ := 1 - Complex.exp (-ζ)
  have hc : c ≠ 0 := deriv_baseMap_ne_zero hζ
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z ↦ c * z
      invFun := fun z ↦ c⁻¹ * z
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring
      left_inv := fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hc]
      right_inv := fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hfd : HasStrictFDerivAt baseMap (L : ℂ →L[ℂ] ℂ) ζ := by
    have hsd := (hasStrictDerivAt_baseMap ζ).hasStrictFDerivAt
    have hEq : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ (1 - Complex.exp (-ζ)) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [L, c, smul_eq_mul, mul_comm]
    rwa [hEq]
  refine ⟨hfd.toOpenPartialHomeomorph baseMap, hfd.mem_toOpenPartialHomeomorph_source, ?_,
    hfd.toOpenPartialHomeomorph_coe⟩
  simpa [hfd.toOpenPartialHomeomorph_coe] using hfd.image_mem_toOpenPartialHomeomorph_target

/-! ### Path-Connectedness of $h^{-1}(\{\mathrm{Re} > 1/2\})$ and $F^{-1}(R)$ -/

private def halfPreimage : Set ℂ := baseMap ⁻¹' {ζ : ℂ | (1 / 2 : ℝ) < ζ.re}

private lemma mem_halfPreimage_iff {ζ : ℂ} :
    ζ ∈ halfPreimage ↔ (1 / 2 : ℝ) < Real.exp (-ζ.re) * Real.cos ζ.im + ζ.re := by
  simp [halfPreimage, baseMap_re]

private lemma mem_halfPreimage_of_two_le_re {ζ : ℂ} (h : 2 ≤ ζ.re) : ζ ∈ halfPreimage := by
  rw [mem_halfPreimage_iff]
  have hexp : Real.exp (-ζ.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcos : -1 ≤ Real.cos ζ.im := Real.neg_one_le_cos ζ.im
  have hprod : -Real.exp (-ζ.re) ≤ Real.exp (-ζ.re) * Real.cos ζ.im := by
    nlinarith [Real.exp_pos (-ζ.re)]
  linarith

private lemma mem_halfPreimage_of_im_two_pi_int (x : ℝ) (k : ℤ) :
    (⟨x, (k : ℝ) * (2 * Real.pi)⟩ : ℂ) ∈ halfPreimage := by
  rw [mem_halfPreimage_iff]
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [← zero_add ((k : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  simp only [hcos, mul_one]
  linarith

private lemma joinedIn_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a b : E} (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ S) :
    JoinedIn S a b := by
  refine ⟨{
    toFun := fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
    continuous_toFun :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    source' := by simp
    target' := by simp }, fun t ↦ h t t.2.1 t.2.2⟩

private lemma isPathConnected_halfPreimage : IsPathConnected halfPreimage := by
  refine ⟨(2 : ℂ), mem_halfPreimage_of_two_le_re (by simp), fun ζ hζ ↦ ?_⟩
  have hseg_right : ∀ w : ℂ, 2 ≤ w.re → JoinedIn halfPreimage w (2 : ℂ) := fun w hw ↦ by
    refine joinedIn_segment fun t ht0 ht1 ↦ mem_halfPreimage_of_two_le_re ?_
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat]
    nlinarith
  by_cases hcos : 0 ≤ Real.cos ζ.im
  · let q : ℝ := ζ.im / (2 * Real.pi)
    let k : ℤ := round q
    let y₁ : ℝ := (k : ℝ) * (2 * Real.pi)
    let θ : ℝ := ζ.im - y₁
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hq_abs : |q - (k : ℝ)| ≤ 1 / 2 := abs_sub_round q
    have hθ_abs : |θ| ≤ Real.pi := by
      have hθ_eq : θ = (q - (k : ℝ)) * (2 * Real.pi) := by
        dsimp only [θ, q, y₁]
        field_simp [h2pi.ne']
      rw [hθ_eq, abs_mul, abs_of_pos h2pi]
      nlinarith
    have hcos_θ : Real.cos θ = Real.cos ζ.im := by
      have hy : ζ.im = θ + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ, y₁]; ring
      rw [hy, Real.cos_add_int_mul_two_pi]
    have hθ_half : |θ| ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hneg : Real.cos |θ| < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (hθ_abs.trans_lt (by linarith [Real.pi_pos]))
      rw [Real.cos_abs, hcos_θ] at hneg
      linarith
    let p₁ : ℂ := ⟨ζ.re, y₁⟩
    let p₂ : ℂ := ⟨max ζ.re 2, y₁⟩
    have hj1 : JoinedIn halfPreimage ζ p₁ := by
      refine joinedIn_segment fun t ht0 ht1 ↦ ?_
      rw [mem_halfPreimage_iff]
      have hre : ((1 - t) • ζ + t • p₁).re = ζ.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, p₁]
        ring
      have him : ((1 - t) • ζ + t • p₁).im = (1 - t) * θ + y₁ := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, p₁, θ]
        ring
      rw [hre, him, Real.cos_add_int_mul_two_pi]
      have hcos_ge : Real.cos ζ.im ≤ Real.cos ((1 - t) * θ) := by
        rw [← hcos_θ, ← Real.cos_abs θ, ← Real.cos_abs ((1 - t) * θ)]
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
        · exact ⟨abs_nonneg _, by
            rw [abs_mul, abs_of_nonneg (by linarith)]
            nlinarith [abs_nonneg θ, Real.pi_pos]⟩
        · exact ⟨abs_nonneg _, hθ_abs⟩
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg θ]
      have hmem := mem_halfPreimage_iff.mp hζ
      nlinarith [Real.exp_pos (-ζ.re)]
    have hj2 : JoinedIn halfPreimage p₁ p₂ := by
      refine joinedIn_segment fun t _ _ ↦ ?_
      have hEq : (1 - t) • p₁ + t • p₂ =
          ⟨(1 - t) * ζ.re + t * max ζ.re 2, (k : ℝ) * (2 * Real.pi)⟩ := by
        apply Complex.ext
        · simp [Complex.real_smul, p₁, p₂]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, p₁, p₂, y₁]
          ring
      rw [hEq]
      exact mem_halfPreimage_of_im_two_pi_int _ k
    have hj3 : JoinedIn halfPreimage p₂ (2 : ℂ) := hseg_right p₂ (le_max_right _ _)
    exact (hj1.trans hj2).trans hj3 |>.symm
  · push Not at hcos
    let p₂ : ℂ := ⟨max ζ.re 2, ζ.im⟩
    have hj1 : JoinedIn halfPreimage ζ p₂ := by
      refine joinedIn_segment fun t ht0 ht1 ↦ ?_
      rw [mem_halfPreimage_iff]
      have hre : ((1 - t) • ζ + t • p₂).re = (1 - t) * ζ.re + t * max ζ.re 2 := by
        simp [Complex.real_smul, p₂]
      have him : ((1 - t) • ζ + t • p₂).im = ζ.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, p₂]
        ring
      rw [hre, him]
      have hge : ζ.re ≤ (1 - t) * ζ.re + t * max ζ.re 2 := by
        nlinarith [le_max_left ζ.re 2]
      have hexp_le : Real.exp (-((1 - t) * ζ.re + t * max ζ.re 2)) ≤ Real.exp (-ζ.re) :=
        Real.exp_le_exp.mpr (by linarith)
      have hmem := mem_halfPreimage_iff.mp hζ
      nlinarith
    have hj2 : JoinedIn halfPreimage p₂ (2 : ℂ) := hseg_right p₂ (le_max_right _ _)
    exact (hj1.trans hj2).symm

/-- The convex open rectangle $R = \{(z, w) \in \mathbb{C}^2 : \mathrm{Re}\,z > 1/2,\;
\mathrm{Re}\,w > 3/2\} \subseteq U$. -/
def halfRightQuadrant : Set (ℂ × ℂ) := {p | (1 / 2 : ℝ) < p.1.re ∧ (3 / 2 : ℝ) < p.2.re}

/-- Definitional formula for `halfRightQuadrant`. -/
theorem halfRightQuadrant_def :
    halfRightQuadrant = {p | (1 / 2 : ℝ) < p.1.re ∧ (3 / 2 : ℝ) < p.2.re} := by rfl

/-- Simp characterization of membership in `halfRightQuadrant`. -/
@[simp, grind =]
theorem mem_halfRightQuadrant_iff {p : ℂ × ℂ} :
    p ∈ halfRightQuadrant ↔ (1 / 2 : ℝ) < p.1.re ∧ (3 / 2 : ℝ) < p.2.re := by rfl

/-- `skewMap` maps `halfRightQuadrant` into `rightQuadrant`. -/
theorem mapsTo_skewMap_halfRightQuadrant_rightQuadrant :
    MapsTo skewMap halfRightQuadrant rightQuadrant := by
  intro p hp
  rw [mem_halfRightQuadrant_iff] at hp
  rw [mem_rightQuadrant_iff, skewMap_fst, skewMap_snd, skewFst_def, skewSnd_def]
  have hsum : (2 : ℝ) < (p.1 + p.2).re := by simp; linarith
  have hexp1 : Real.exp (-(p.1 + p.2).re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hre1 : -Real.exp (-(p.1 + p.2).re) ≤ (Complex.exp (-(p.1 + p.2))).re := by
    have hle := (abs_le.mp (Complex.abs_re_le_norm (Complex.exp (-(p.1 + p.2))))).1
    rw [Complex.norm_exp, Complex.neg_re] at hle
    exact hle
  have hexp2 : Real.exp (-2 * p.2.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hre2 : -Real.exp (-2 * p.2.re) ≤ (Complex.exp (-2 * p.2)).re := by
    have hle := (abs_le.mp (Complex.abs_re_le_norm (Complex.exp (-2 * p.2)))).1
    rw [Complex.norm_exp] at hle
    simpa [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat] using hle
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re] at hsum ⊢
    linarith
  · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re]
    linarith

/-- `halfRightQuadrant` is contained in `bakerDomain`. -/
theorem halfRightQuadrant_subset_bakerDomain : halfRightQuadrant ⊆ bakerDomain := by
  have hconv : Convex ℝ halfRightQuadrant := by
    intro x hx y hy a b ha hb hab
    rw [mem_halfRightQuadrant_iff] at hx hy ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
      Complex.smul_re, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · refine ⟨?_, ?_⟩ <;> nlinarith
  have hsub_fatou : halfRightQuadrant ⊆ fatouSet skewMap :=
    mapsTo_skewMap_halfRightQuadrant_rightQuadrant.subset_preimage.trans
      ((preimage_mono rightQuadrant_subset_fatouSet).trans
        (preimage_fatouSet_subset differentiable_skewMap))
  have h24 : ((2 : ℂ), (4 : ℂ)) ∈ halfRightQuadrant := by simp; norm_num
  rw [bakerDomain_def]
  exact (hconv.isConnected ⟨(2, 4), h24⟩).isPreconnected.subset_connectedComponentIn h24 hsub_fatou

/-- The preimage `skewMap ⁻¹' halfRightQuadrant` is path-connected. -/
theorem isPathConnected_preimage_halfRightQuadrant :
    IsPathConnected (skewMap ⁻¹' halfRightQuadrant) := by
  let ψ : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1 - q.2 / 2, q.2 / 2)
  have hψ_cont : Continuous ψ :=
    (continuous_fst.sub (continuous_snd.div_const 2)).prodMk (continuous_snd.div_const 2)
  have himg : ψ '' (halfPreimage ×ˢ halfPreimage) = skewMap ⁻¹' halfRightQuadrant := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
      have hz : u - v / 2 = z := congrArg Prod.fst hEq
      have hw : v / 2 = w := congrArg Prod.snd hEq
      have hzw : z + w = u := by linear_combination -hz - hw
      have h2w : 2 * w = v := by linear_combination -2 * hw
      rw [mem_preimage, skewMap_eq_baseMap, mem_halfRightQuadrant_iff, hzw, h2w]
      have hu' : (1 / 2 : ℝ) < (baseMap u).re := hu
      have hv' : (1 / 2 : ℝ) < (baseMap v).re := hv
      exact ⟨hu', by simp only [Complex.add_re, Complex.one_re]; linarith⟩
    · intro h
      rw [mem_preimage, skewMap_eq_baseMap, mem_halfRightQuadrant_iff] at h
      refine ⟨(z + w, 2 * w), ⟨h.1, ?_⟩, ?_⟩
      · have h2 : (3 / 2 : ℝ) < (baseMap (2 * w)).re + 1 := by
          simpa only [Complex.add_re, Complex.one_re] using h.2
        change (1 / 2 : ℝ) < (baseMap (2 * w)).re
        linarith
      · ext <;> simp [ψ]
  rw [← himg]
  exact (isPathConnected_halfPreimage.prod isPathConnected_halfPreimage).image hψ_cont

/-- The preimage `skewMap ⁻¹' halfRightQuadrant` is contained in `bakerDomain`. -/
theorem preimage_halfRightQuadrant_subset_bakerDomain :
    skewMap ⁻¹' halfRightQuadrant ⊆ bakerDomain := by
  have h24 : ((2 : ℂ), (4 : ℂ)) ∈ skewMap ⁻¹' halfRightQuadrant := by
    have hmem : skewMap (2, 4) ∈ invariantSet :=
      mapsTo_skewMap_invariantSet two_four_mem_invariantSet
    have hre := mem_invariantSet_iff_re.mp hmem
    exact mem_halfRightQuadrant_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_fatou : skewMap ⁻¹' halfRightQuadrant ⊆ fatouSet skewMap :=
    (preimage_mono (halfRightQuadrant_subset_bakerDomain.trans
      isFatouComponent_bakerDomain.subset_fatouSet)).trans
      (preimage_fatouSet_subset differentiable_skewMap)
  rw [bakerDomain_def]
  exact isPathConnected_preimage_halfRightQuadrant.isConnected.isPreconnected
    |>.subset_connectedComponentIn h24 hsub_fatou

/-! ### Boundedness of Connected Preimages and Path-Lifting for $h$ -/

private lemma bounded_connected_preimage_baseMap {M : ℝ} (hM : 0 ≤ M) {S : Set ℂ}
    (hS : IsConnected S) (hbound : ∀ ζ ∈ S, ‖baseMap ζ‖ ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ ζ ∈ S, ‖ζ‖ ≤ R := by
  obtain ⟨ζ₀, hζ₀⟩ := hS.nonempty
  let X₀ : ℝ := 2 * M + 4
  have hX₀_pos : 0 < X₀ := by positivity
  have hcos_small : ∀ ζ ∈ S, ζ.re ≤ -X₀ → |Real.cos ζ.im| < 1 / 2 := fun ζ hζ hre ↦ by
    set t : ℝ := -ζ.re
    have ht : X₀ ≤ t := by linarith
    have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hgt : 2 * (M + t) < Real.exp t := by nlinarith
    have hre_le : |(baseMap ζ).re| ≤ M := (Complex.abs_re_le_norm _).trans (hbound ζ hζ)
    have habs_re : |ζ.re| = t := by
      rw [abs_of_neg (by linarith)]
    have hprod : Real.exp t * |Real.cos ζ.im| ≤ M + t := by
      have hEq : Real.exp t * Real.cos ζ.im = (baseMap ζ).re - ζ.re := by
        rw [baseMap_re]; ring
      calc
        Real.exp t * |Real.cos ζ.im| = |Real.exp t * Real.cos ζ.im| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos t)]
        _ = |(baseMap ζ).re - ζ.re| := by rw [hEq]
        _ ≤ |(baseMap ζ).re| + |ζ.re| := abs_sub _ _
        _ ≤ M + t := by linarith
    have hpos : 0 < Real.exp t := Real.exp_pos t
    nlinarith
  have hnorm_right : ∀ ζ ∈ S, -X₀ ≤ ζ.re → ‖ζ‖ ≤ M + Real.exp X₀ := fun ζ hζ hre ↦ by
    have hexp : ‖Complex.exp (-ζ)‖ ≤ Real.exp X₀ := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith)
    have htri : ‖ζ‖ ≤ ‖baseMap ζ‖ + ‖Complex.exp (-ζ)‖ := by
      have hEq : ζ = baseMap ζ - Complex.exp (-ζ) := by simp [baseMap]
      calc
        ‖ζ‖ = ‖baseMap ζ - Complex.exp (-ζ)‖ := by conv_lhs => rw [hEq]
        _ ≤ ‖baseMap ζ‖ + ‖Complex.exp (-ζ)‖ := norm_sub_le _ _
    linarith [hbound ζ hζ]
  obtain ⟨K, hK⟩ := exists_nat_gt ((max (M + Real.exp X₀) |ζ₀.im|) / Real.pi)
  have hKpi : max (M + Real.exp X₀) |ζ₀.im| < (K : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp hK
  have hKpi_bound : M + Real.exp X₀ < (K : ℝ) * Real.pi :=
    (le_max_left _ _).trans_lt hKpi
  have hKpi_im0 : |ζ₀.im| < (K : ℝ) * Real.pi :=
    (le_max_right _ _).trans_lt hKpi
  have him_ne : ∀ ζ ∈ S, |ζ.im| ≠ (K : ℝ) * Real.pi := fun ζ hζ hEq ↦ by
    by_cases hre : -X₀ ≤ ζ.re
    · have him_le : |ζ.im| ≤ M + Real.exp X₀ :=
        (Complex.abs_im_le_norm ζ).trans (hnorm_right ζ hζ hre)
      linarith
    · push Not at hre
      have hcos_lt := hcos_small ζ hζ hre.le
      have habs_cos : |Real.cos ζ.im| = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hEq with hpos | hneg
        · rw [hpos, Real.cos_nat_mul_pi]; simp
        · rw [hneg, Real.cos_neg, Real.cos_nat_mul_pi]; simp
      linarith
  have him_lt : ∀ ζ ∈ S, |ζ.im| < (K : ℝ) * Real.pi := fun ζ hζ ↦ by
    have him_conn : IsPreconnected (Complex.im '' S) :=
      hS.isPreconnected.image Complex.im Complex.continuous_im.continuousOn
    by_contra hge
    push Not at hge
    rcases le_or_gt 0 ζ.im with hnn | hneg
    · have hmem : (K : ℝ) * Real.pi ∈ Complex.im '' S := by
        have h1 : ζ₀.im ≤ (K : ℝ) * Real.pi := (le_abs_self _).trans hKpi_im0.le
        have h2 : (K : ℝ) * Real.pi ≤ ζ.im := by rwa [abs_of_nonneg hnn] at hge
        exact him_conn.Icc_subset ⟨ζ₀, hζ₀, rfl⟩ ⟨ζ, hζ, rfl⟩ ⟨h1, h2⟩
      obtain ⟨w, hwS, hwim⟩ := hmem
      have hKnn : (0 : ℝ) ≤ (K : ℝ) * Real.pi := by positivity
      exact him_ne w hwS (by rw [hwim, abs_of_nonneg hKnn])
    · have hmem : -((K : ℝ) * Real.pi) ∈ Complex.im '' S := by
        have h1 : ζ.im ≤ -((K : ℝ) * Real.pi) := by rw [abs_of_neg hneg] at hge; linarith
        have h2 : -((K : ℝ) * Real.pi) ≤ ζ₀.im := by linarith [(abs_le.mp hKpi_im0.le).1]
        exact him_conn.Icc_subset ⟨ζ, hζ, rfl⟩ ⟨ζ₀, hζ₀, rfl⟩ ⟨h1, h2⟩
      obtain ⟨w, hwS, hwim⟩ := hmem
      have hKnn : (0 : ℝ) ≤ (K : ℝ) * Real.pi := by positivity
      exact him_ne w hwS (by rw [hwim, abs_neg, abs_of_nonneg hKnn])
  let B : ℝ := Real.log (2 * ((K : ℝ) * Real.pi + M) + 1)
  refine ⟨max (M + Real.exp X₀) (max X₀ B + (K : ℝ) * Real.pi) + 1, by positivity, fun ζ hζ ↦ ?_⟩
  by_cases hre : -X₀ ≤ ζ.re
  · exact (hnorm_right ζ hζ hre).trans
      ((le_max_left _ _).trans (by linarith))
  · push Not at hre
    have hcos_lt := hcos_small ζ hζ hre.le
    have hsin_sq : (1 / 2 : ℝ) ^ 2 < |Real.sin ζ.im| ^ 2 := by
      rw [sq_abs]
      have h1 := Real.sin_sq_add_cos_sq ζ.im
      have h2 : (Real.cos ζ.im) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.cos ζ.im)]
      linarith
    have hsin_gt : (1 / 2 : ℝ) < |Real.sin ζ.im| := by
      nlinarith [abs_nonneg (Real.sin ζ.im)]
    have him_base : |(baseMap ζ).im| ≤ M := (Complex.abs_im_le_norm _).trans (hbound ζ hζ)
    have hprod_sin : Real.exp (-ζ.re) * |Real.sin ζ.im| ≤ (K : ℝ) * Real.pi + M := by
      have hEq : Real.exp (-ζ.re) * Real.sin ζ.im = ζ.im - (baseMap ζ).im := by
        rw [baseMap_im]; ring
      calc
        Real.exp (-ζ.re) * |Real.sin ζ.im| = |Real.exp (-ζ.re) * Real.sin ζ.im| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = |ζ.im - (baseMap ζ).im| := by rw [hEq]
        _ ≤ |ζ.im| + |(baseMap ζ).im| := abs_sub _ _
        _ ≤ (K : ℝ) * Real.pi + M := add_le_add (him_lt ζ hζ).le him_base
    have hexp_le : Real.exp (-ζ.re) ≤ 2 * ((K : ℝ) * Real.pi + M) + 1 := by
      nlinarith [Real.exp_pos (-ζ.re)]
    have hre_neg : -ζ.re ≤ B := by
      have hpos : 0 < 2 * ((K : ℝ) * Real.pi + M) + 1 := by positivity
      calc
        -ζ.re = Real.log (Real.exp (-ζ.re)) := (Real.log_exp _).symm
        _ ≤ B := Real.log_le_log (Real.exp_pos _) hexp_le
    have hre_abs : |ζ.re| ≤ max X₀ B := by
      rw [abs_of_neg (by linarith)]
      exact hre_neg.trans (le_max_right _ _)
    have htri := Complex.norm_le_abs_re_add_abs_im ζ
    have him_le := (him_lt ζ hζ).le
    have hmax := le_max_right (M + Real.exp X₀) (max X₀ B + (K : ℝ) * Real.pi)
    linarith

private lemma lift_eqOn_of_isPreconnected {I : Set ℝ} (hI : IsPreconnected I) {a : ℝ}
    (ha : a ∈ I) {γ σ₁ σ₂ : ℝ → ℂ} (hγ_crit : ∀ s ∈ I, γ s ∉ critVals)
    (hσ₁ : ContinuousOn σ₁ I) (hσ₂ : ContinuousOn σ₂ I) (h0 : σ₁ a = σ₂ a)
    (hl₁ : ∀ s ∈ I, baseMap (σ₁ s) = γ s) (hl₂ : ∀ s ∈ I, baseMap (σ₂ s) = γ s) :
    EqOn σ₁ σ₂ I := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  let f₁ : I → ℂ := fun x ↦ σ₁ x.1
  let f₂ : I → ℂ := fun x ↦ σ₂ x.1
  have hf₁ : Continuous f₁ := continuousOn_iff_continuous_domRestrict.mp hσ₁
  have hf₂ : Continuous f₂ := continuousOn_iff_continuous_domRestrict.mp hσ₂
  let E : Set I := {x | f₁ x = f₂ x}
  have hE_closed : IsClosed E := isClosed_eq hf₁ hf₂
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcrit : baseMap (σ₁ x.1) ∉ critVals := by
      rw [hl₁ x.1 x.2]
      exact hγ_crit x.1 x.2
    obtain ⟨e, hsrc, _, hcoe⟩ := localInverse_baseMap hcrit
    have h1 : f₁ ⁻¹' e.source ∈ 𝓝 x :=
      hf₁.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
    have h2 : f₂ ⁻¹' e.source ∈ 𝓝 x := by
      have hx2 : f₂ x ∈ e.source := by
        change σ₂ x.1 ∈ e.source
        have hxeq : σ₁ x.1 = σ₂ x.1 := hx
        rwa [← hxeq]
      exact hf₂.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx2)
    filter_upwards [Filter.inter_mem h1 h2] with y ⟨hy1, hy2⟩
    have hEq : e (f₁ y) = e (f₂ y) := by
      change (e : ℂ → ℂ) (σ₁ y.1) = (e : ℂ → ℂ) (σ₂ y.1)
      rw [hcoe, hl₁ y.1 y.2, hl₂ y.1 y.2]
    exact e.injOn hy1 hy2 hEq
  have hE_univ : E = Set.univ :=
    IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨a, ha⟩, h0⟩
  intro s hs
  have : (⟨s, hs⟩ : I) ∈ E := by rw [hE_univ]; trivial
  exact this

private lemma exists_lift_baseMap {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγ_crit : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ critVals) {ζ₀ : ℂ} (hζ₀ : baseMap ζ₀ = γ 0) :
    ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ σ 0 = ζ₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, baseMap (σ s) = γ s := by
  let J : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 t) ∧ σ 0 = ζ₀ ∧
      ∀ s ∈ Icc 0 t, baseMap (σ s) = γ s}
  have h0J : (0 : ℝ) ∈ J := by
    refine ⟨⟨le_rfl, by norm_num⟩, fun _ ↦ ζ₀, continuousOn_const, rfl, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hζ₀]
  have hJ_bdd : BddAbove J := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hJ_down : ∀ {t s : ℝ}, t ∈ J → 0 ≤ s → s ≤ t → s ∈ J := fun {t s} ht hs0 hst ↦ by
    obtain ⟨⟨_, ht1⟩, σ, hσc, hσ0, hσl⟩ := ht
    refine ⟨⟨hs0, hst.trans ht1⟩, σ, hσc.mono (Icc_subset_Icc_right hst), hσ0,
      fun u hu ↦ hσl u ⟨hu.1, hu.2.trans hst⟩⟩
  let T : ℝ := sSup J
  have hT0 : 0 ≤ T := le_csSup hJ_bdd h0J
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0J⟩ (fun _ ht ↦ ht.1.2)
  have hTJ : T ∈ J := by
    rcases hT0.eq_or_lt with h0 | hTpos
    · rwa [← h0]
    · have hIco_sub : Ico (0 : ℝ) T ⊆ J := fun s hs ↦ by
        obtain ⟨t, htJ, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ hs.2
        exact hJ_down htJ hs.1 hst.le
      have hchoose : ∀ s : ℝ, s ∈ Ico (0 : ℝ) T →
          ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 s) ∧ σ 0 = ζ₀ ∧
            ∀ u ∈ Icc 0 s, baseMap (σ u) = γ u := fun s hs ↦ (hIco_sub hs).2
      let σ_all : ℝ → ℂ := fun s ↦
        if hs : s ∈ Ico (0 : ℝ) T then (hchoose s hs).choose s else ζ₀
      have hσ_agree : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) {σ : ℝ → ℂ},
          ContinuousOn σ (Icc 0 t) → σ 0 = ζ₀ → (∀ u ∈ Icc 0 t, baseMap (σ u) = γ u) →
            EqOn σ_all σ (Icc 0 t) := fun {t} ht {σ} hσc hσ0 hσl u hu ↦ by
        have hu_ico : u ∈ Ico (0 : ℝ) T := ⟨hu.1, hu.2.trans_lt ht.2⟩
        have hspec := (hchoose u hu_ico).choose_spec
        have heq := lift_eqOn_of_isPreconnected isPreconnected_Icc ⟨le_rfl, hu.1⟩
          (fun v hv ↦ hγ_crit v ⟨hv.1, hv.2.trans (hu.2.trans (ht.2.le.trans hT1))⟩)
          hspec.1 (hσc.mono (Icc_subset_Icc_right hu.2)) (hspec.2.1.trans hσ0.symm)
          hspec.2.2 (fun v hv ↦ hσl v ⟨hv.1, hv.2.trans hu.2⟩)
        simpa only [σ_all, dite_eq_left, hu_ico] using heq ⟨hu.1, le_rfl⟩
      have hσ_all_0 : σ_all 0 = ζ₀ := by
        have h0' : (0 : ℝ) ∈ Ico (0 : ℝ) T := ⟨le_rfl, hTpos⟩
        simpa only [σ_all, dite_eq_left, h0'] using (hchoose 0 h0').choose_spec.2.1
      have hσ_all_lift : ∀ s ∈ Ico (0 : ℝ) T, baseMap (σ_all s) = γ s := fun s hs ↦ by
        simpa only [σ_all, dite_eq_left, hs] using (hchoose s hs).choose_spec.2.2 s ⟨hs.1, le_rfl⟩
      have hσ_all_cont : ContinuousOn σ_all (Ico 0 T) := by
        intro s hs
        let t : ℝ := (s + T) / 2
        have ht_ico : t ∈ Ico (0 : ℝ) T := by
          dsimp only [t]
          exact ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
        have hst : s < t := by dsimp only [t]; linarith [hs.2]
        obtain ⟨σ, hσc, hσ0, hσl⟩ := hchoose t ht_ico
        have hnhds : Icc (0 : ℝ) t ∈ 𝓝[Ico 0 T] s := by
          refine mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hst, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2.1, hu1.le⟩⟩
        exact (hσc.continuousWithinAt ⟨hs.1, hst.le⟩).mono_of_mem_nhdsWithin hnhds
          |>.congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun u hu ↦ hσ_agree ht_ico hσc hσ0 hσl hu)
          (hσ_agree ht_ico hσc hσ0 hσl ⟨hs.1, hst.le⟩)
      have hγ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ M := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hγ).isBounded.subset_closedBall 0
        refine ⟨max C 0, le_max_right _ _, fun s hs ↦ ?_⟩
        have hm : ‖γ s‖ ≤ C := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hC (mem_image_of_mem γ hs)
        exact hm.trans (le_max_left _ _)
      obtain ⟨M, hM0, hM⟩ := hγ_bdd
      have hS_conn : IsConnected (σ_all '' Ico 0 T) :=
        ⟨⟨σ_all 0, 0, ⟨le_rfl, hTpos⟩, rfl⟩,
          isPreconnected_Ico.image σ_all hσ_all_cont⟩
      obtain ⟨R, hR0, hR⟩ := bounded_connected_preimage_baseMap hM0 hS_conn (by
        rintro _ ⟨s, hs, rfl⟩
        rw [hσ_all_lift s hs]
        exact hM s ⟨hs.1, hs.2.le.trans hT1⟩)
      let seq : ℕ → ℝ := fun n ↦ T * (1 - 1 / ((n : ℝ) + 2))
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ico (0 : ℝ) T := fun n ↦ by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hn
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨by dsimp only [seq]; nlinarith, by dsimp only [seq]; nlinarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝 T) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ T * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (T * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
        simpa [seq] using h1
      have hseq_cb : ∀ n : ℕ, σ_all (seq n) ∈ closedBall (0 : ℂ) R := fun n ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact hR _ ⟨seq n, hseq_mem n, rfl⟩
      obtain ⟨ζ_star, _, φ, hφ, hφ_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hseq_cb
      have hbase_star : baseMap ζ_star = γ T := by
        have hl1 : Tendsto (fun n ↦ baseMap (σ_all (seq (φ n)))) atTop (𝓝 (baseMap ζ_star)) :=
          (continuous_baseMap.tendsto ζ_star).comp hφ_tend
        have hl2 : Tendsto (fun n ↦ γ (seq (φ n))) atTop (𝓝 (γ T)) := by
          have hsub : Tendsto (seq ∘ φ) atTop (𝓝[Icc 0 1] T) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hseq_tend.comp hφ.tendsto_atTop)
              (Eventually.of_forall fun n ↦ ⟨(hseq_mem (φ n)).1, (hseq_mem (φ n)).2.le.trans hT1⟩)
          exact (hγ T ⟨hT0, hT1⟩).tendsto.comp hsub
        have heq : (fun n ↦ baseMap (σ_all (seq (φ n)))) = fun n ↦ γ (seq (φ n)) := by
          funext n; exact hσ_all_lift _ (hseq_mem (φ n))
        rw [heq] at hl1
        exact tendsto_nhds_unique hl1 hl2
      have hcrit_star : baseMap ζ_star ∉ critVals := by
        rw [hbase_star]; exact hγ_crit T ⟨hT0, hT1⟩
      obtain ⟨e, hsrc, htgt, hcoe⟩ := localInverse_baseMap hcrit_star
      rw [hbase_star] at htgt
      have hγ_ev : γ ⁻¹' e.target ∈ 𝓝[Icc 0 1] T :=
        (hγ T ⟨hT0, hT1⟩) (e.open_target.mem_nhds htgt)
      obtain ⟨δ, hδ, hδ_tgt⟩ := Metric.mem_nhdsWithin_iff.mp hγ_ev
      have h1_ev : ∀ᶠ n in atTop, T - δ < seq (φ n) := by
        have hlt : T - δ < T := by linarith
        exact (hseq_tend.comp hφ.tendsto_atTop).eventually (Ioi_mem_nhds hlt)
      have h2_ev : ∀ᶠ n in atTop, σ_all (seq (φ n)) ∈ e.source :=
        hφ_tend.eventually (e.open_source.mem_nhds hsrc)
      obtain ⟨n₀, hn₀1, hn₀2⟩ := (h1_ev.and h2_ev).exists
      let s₀ : ℝ := seq (φ n₀)
      have hs₀_ico : s₀ ∈ Ico (0 : ℝ) T := hseq_mem (φ n₀)
      have hγ_tail_tgt : ∀ s ∈ Icc s₀ T, γ s ∈ e.target := fun s hs ↦ by
        have hdist : dist s T < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          linarith [hs.1, hn₀1]
        exact hδ_tgt ⟨mem_ball.mpr hdist, ⟨hs₀_ico.1.trans hs.1, hs.2.trans hT1⟩⟩
      have hinv_cont : ContinuousOn (e.symm ∘ γ) (Icc s₀ T) :=
        e.symm.continuousOn.comp (hγ.mono fun s hs ↦ ⟨hs₀_ico.1.trans hs.1, hs.2.trans hT1⟩)
          hγ_tail_tgt
      have hinv_lift : ∀ s ∈ Icc s₀ T, baseMap ((e.symm ∘ γ) s) = γ s := fun s hs ↦ by
        have h1 : e (e.symm (γ s)) = γ s := e.right_inv (hγ_tail_tgt s hs)
        simpa only [Function.comp_apply, hcoe] using h1
      have hinv_s0 : σ_all s₀ = (e.symm ∘ γ) s₀ := by
        have h1 : e.symm (e (σ_all s₀)) = σ_all s₀ := e.left_inv hn₀2
        have h2 : e (σ_all s₀) = γ s₀ := by
          rw [hcoe, hσ_all_lift s₀ hs₀_ico]
        rw [Function.comp_apply, ← h2, h1]
      have htail_eq : EqOn σ_all (e.symm ∘ γ) (Ico s₀ T) :=
        lift_eqOn_of_isPreconnected isPreconnected_Ico ⟨le_rfl, hs₀_ico.2⟩
          (fun s hs ↦ hγ_crit s ⟨hs₀_ico.1.trans hs.1, hs.2.le.trans hT1⟩)
          (hσ_all_cont.mono (Ico_subset_Ico_left hs₀_ico.1))
          (hinv_cont.mono Ico_subset_Icc_self) hinv_s0
          (fun s hs ↦ hσ_all_lift s ⟨hs₀_ico.1.trans hs.1, hs.2⟩)
          (fun s hs ↦ hinv_lift s ⟨hs.1, hs.2.le⟩)
      let σ_ext : ℝ → ℂ := fun s ↦ if s < T then σ_all s else e.symm (γ s)
      refine ⟨⟨hT0, hT1⟩, σ_ext, ?_, ?_, ?_⟩
      · intro s hs
        by_cases hlt : s < T
        · have hnhds : Ico (0 : ℝ) T ∈ 𝓝[Icc 0 T] s :=
            mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2.1, hu1⟩⟩
          exact (hσ_all_cont.continuousWithinAt ⟨hs.1, hlt⟩).mono_of_mem_nhdsWithin hnhds
            |>.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun u hu ↦ by simp [σ_ext, hu.2])
            (by simp [σ_ext, hlt])
        · have hsT : s = T := le_antisymm hs.2 (not_lt.mp hlt)
          subst hsT
          have hnhds : Ioc s₀ T ∈ 𝓝[Icc 0 T] T :=
            mem_nhdsWithin.mpr ⟨Ioi s₀, isOpen_Ioi, hs₀_ico.2, fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, hu2.2⟩⟩
          have hsub : Ioc s₀ T ⊆ Icc s₀ T := Ioc_subset_Icc_self
          have hnhds' : Icc s₀ T ∈ 𝓝[Icc 0 T] T := Filter.mem_of_superset hnhds hsub
          exact (hinv_cont.continuousWithinAt ⟨hs₀_ico.2.le, le_rfl⟩).mono_of_mem_nhdsWithin hnhds'
            |>.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun u hu ↦ by
              by_cases huT : u < T
              · simp only [σ_ext, huT, ↓reduceIte]
                exact htail_eq ⟨hu.1.le, huT⟩
              · simp [σ_ext, huT])
            (by simp [σ_ext])
      · simp [σ_ext, hTpos, hσ_all_0]
      · intro s hs
        by_cases hlt : s < T
        · simpa [σ_ext, hlt] using hσ_all_lift s ⟨hs.1, hlt⟩
        · have hsT : s = T := le_antisymm hs.2 (not_lt.mp hlt)
          subst hsT
          simpa [σ_ext] using hinv_lift T ⟨hs₀_ico.2.le, le_rfl⟩
  have hT_eq_one : T = 1 := by
    by_contra hne
    have hTlt : T < 1 := lt_of_le_of_ne hT1 hne
    obtain ⟨_, σ, hσc, hσ0, hσl⟩ := hTJ
    have hcrit : baseMap (σ T) ∉ critVals := by
      rw [hσl T ⟨hT0, le_rfl⟩]
      exact hγ_crit T ⟨hT0, hT1⟩
    obtain ⟨e, hsrc, htgt, hcoe⟩ := localInverse_baseMap hcrit
    rw [hσl T ⟨hT0, le_rfl⟩] at htgt
    have hγ_ev : γ ⁻¹' e.target ∈ 𝓝[Icc 0 1] T :=
      (hγ T ⟨hT0, hT1⟩) (e.open_target.mem_nhds htgt)
    obtain ⟨δ, hδ, hδ_tgt⟩ := Metric.mem_nhdsWithin_iff.mp hγ_ev
    let T' : ℝ := min 1 (T + δ / 2)
    have hTT' : T < T' := lt_min hTlt (by linarith)
    have hT'1 : T' ≤ 1 := min_le_left _ _
    have hγ_ext : ∀ s ∈ Icc T T', γ s ∈ e.target := fun s hs ↦ by
      have hdist : dist s T < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, min_le_right 1 (T + δ / 2)]
      exact hδ_tgt ⟨mem_ball.mpr hdist, ⟨hT0.trans hs.1, hs.2.trans hT'1⟩⟩
    let σ_ext : ℝ → ℂ := fun s ↦ if s ≤ T then σ s else e.symm (γ s)
    have hmatch : e.symm (γ T) = σ T := by
      have h1 : e (σ T) = γ T := by
        rw [hcoe, hσl T ⟨hT0, le_rfl⟩]
      rw [← h1, e.left_inv hsrc]
    have hinv_cont : ContinuousOn (e.symm ∘ γ) (Icc T T') :=
      e.symm.continuousOn.comp (hγ.mono fun s hs ↦ ⟨hT0.trans hs.1, hs.2.trans hT'1⟩) hγ_ext
    have hσ_ext_cont : ContinuousOn σ_ext (Icc 0 T') := by
      have h1 : ContinuousOn σ_ext (Icc 0 T) :=
        hσc.congr fun s hs ↦ by simp [σ_ext, hs.2]
      have h2 : ContinuousOn σ_ext (Icc T T') :=
        hinv_cont.congr fun s hs ↦ by
          by_cases hle : s ≤ T
          · have hsT : s = T := le_antisymm hle hs.1
            subst hsT
            simp [σ_ext, hmatch]
          · simp [σ_ext, hle]
      have hunion : Icc (0 : ℝ) T' = Icc 0 T ∪ Icc T T' :=
        (Icc_union_Icc_eq_Icc hT0 hTT'.le).symm
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hT'J : T' ∈ J := by
      refine ⟨⟨hT0.trans hTT'.le, hT'1⟩, σ_ext, hσ_ext_cont, by simp [σ_ext, hT0, hσ0],
        fun s hs ↦ ?_⟩
      by_cases hle : s ≤ T
      · simpa [σ_ext, hle] using hσl s ⟨hs.1, hle⟩
      · have hgt : T ≤ s := le_of_not_ge hle
        have h1 : e (e.symm (γ s)) = γ s := e.right_inv (hγ_ext s ⟨hgt, hs.2⟩)
        simpa only [σ_ext, hle, ↓reduceIte, hcoe] using h1
    exact hTT'.not_ge (le_csSup hJ_bdd hT'J)
  rw [hT_eq_one] at hTJ
  exact hTJ.2

/-! ### Path-Connectedness of $U \setminus \Sigma$ and Complete Invariance -/

private def critLines : Set (ℂ × ℂ) :=
  {q | q.1 ∈ critVals ∨ (q.2 - 1) ∈ critVals}

private lemma critVals_dist_ge {c₁ c₂ : ℂ} (h₁ : c₁ ∈ critVals) (h₂ : c₂ ∈ critVals)
    (hne : c₁ ≠ c₂) : 2 * Real.pi ≤ dist c₁ c₂ := by
  obtain ⟨k₁, rfl⟩ := h₁
  obtain ⟨k₂, rfl⟩ := h₂
  have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
  have hdiff :
      (1 + 2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ)) -
        (1 + 2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((k₁ - k₂ : ℤ) : ℂ) := by
    push_cast; ring
  rw [dist_eq_norm, hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
  have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  nlinarith [Real.pi_pos]

private lemma isPathConnected_ball_sdiff_singleton (c a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPathConnected (ball c ρ \ {a}) := by
  have hne : (ball c ρ \ {a}).Nonempty := by
    by_cases hca : c = a
    · refine ⟨c + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
      · simp [mem_ball, dist_eq_norm, abs_of_pos hρ]; linarith
      · intro hEq
        rw [Set.mem_singleton_iff] at hEq
        have h0 : ((ρ / 2 : ℝ) : ℂ) = 0 := by linear_combination hEq - hca
        exact (Complex.ofReal_ne_zero.mpr (by linarith)) h0
    · exact ⟨c, mem_ball_self hρ, hca⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_cases hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x₀ + t • y ≠ a
  · refine joinedIn_segment fun t ht0 ht1 ↦ ⟨?_, hseg t ht0 ht1⟩
    exact (convex_ball c ρ) hx₀.1 hy.1 (by linarith) ht0 (by linarith)
  · push Not at hseg
    have hxy : x₀ ≠ y := by
      rintro rfl
      obtain ⟨t, _, _, ht⟩ := hseg
      have : (1 - t) • x₀ + t • x₀ = x₀ := by
        rw [← add_smul]; simp
      exact hx₀.2 (this ▸ ht)
    let m : ℂ := ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y)
    have hm_ball : m ∈ ball c ρ :=
      (convex_ball c ρ) hx₀.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    let r : ℝ := (ρ - dist m c) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr (mem_ball.mp hm_ball))
    let v : ℂ := Complex.I * (y - x₀)
    have hv_ne : v ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hxy.symm)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let d : ℂ := m + ((r / ‖v‖ : ℝ) : ℂ) * v
    have hd_ball : d ∈ ball c ρ := by
      rw [mem_ball]
      calc
        dist d c ≤ dist d m + dist m c := dist_triangle d m c
        _ = ‖((r / ‖v‖ : ℝ) : ℂ) * v‖ + dist m c := by simp [d, dist_eq_norm]
        _ = r + dist m c := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hv_norm.ne']
        _ < ρ := by dsimp only [r]; linarith [mem_ball.mp hm_ball]
    have hnot_collinear : ∀ (p : ℂ), (p = x₀ ∨ p = y) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • d ≠ a := by
      obtain ⟨t₀, _, _, ht₀⟩ := hseg
      intro p hp t _ _ hEq
      have ha_eq : a = x₀ + (t₀ : ℂ) * (y - x₀) := by
        rw [← ht₀]; simp [Complex.real_smul]; ring
      have hd_eq : d = x₀ + (((1 / 2 : ℝ) : ℂ) + ((r / ‖v‖ : ℝ) : ℂ) * Complex.I) * (y - x₀) := by
        simp [d, m, v, Complex.real_smul]; ring
      have hsub : ((1 - t) • p + t • d) - a = 0 := sub_eq_zero.mpr hEq
      rcases hp with hp | hp
      · rw [hp] at hEq hsub
        have hfac : ((((t * (1 / 2) - t₀ : ℝ) : ℂ) +
            ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I)) * (y - x₀) = 0 := by
          calc
            ((((t * (1 / 2) - t₀ : ℝ) : ℂ) +
                ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I)) * (y - x₀)
                = ((1 - t) • x₀ + t • d) - a := by
                  rw [hd_eq, ha_eq]; simp [Complex.real_smul]; ring
            _ = 0 := hsub
        have hzero : (((t * (1 / 2) - t₀ : ℝ) : ℂ) +
            ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I) = 0 :=
          (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hxy.symm)
        have him : t * (r / ‖v‖) = 0 := by simpa using congrArg Complex.im hzero
        have ht_zero : t = 0 := (mul_eq_zero.mp him).resolve_right (div_pos hr hv_norm).ne'
        have hx₀a : x₀ = a := by simpa [ht_zero] using hEq
        exact hx₀.2 hx₀a
      · rw [hp] at hEq hsub
        have hfac : ((((1 - t / 2 - t₀ : ℝ) : ℂ) +
            ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I)) * (y - x₀) = 0 := by
          calc
            ((((1 - t / 2 - t₀ : ℝ) : ℂ) +
                ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I)) * (y - x₀)
                = ((1 - t) • y + t • d) - a := by
                  rw [hd_eq, ha_eq]; simp [Complex.real_smul]; ring
            _ = 0 := hsub
        have hzero : (((1 - t / 2 - t₀ : ℝ) : ℂ) +
            ((t * (r / ‖v‖) : ℝ) : ℂ) * Complex.I) = 0 :=
          (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hxy.symm)
        have him : t * (r / ‖v‖) = 0 := by simpa using congrArg Complex.im hzero
        have ht_zero : t = 0 := (mul_eq_zero.mp him).resolve_right (div_pos hr hv_norm).ne'
        have hya : y = a := by simpa [ht_zero] using hEq
        exact hy.2 hya
    have hj1 : JoinedIn (ball c ρ \ {a}) x₀ d :=
      joinedIn_segment fun t ht0 ht1 ↦
        ⟨(convex_ball c ρ) hx₀.1 hd_ball (by linarith) ht0 (by linarith),
          hnot_collinear x₀ (Or.inl rfl) t ht0 ht1⟩
    have hj2 : JoinedIn (ball c ρ \ {a}) y d :=
      joinedIn_segment fun t ht0 ht1 ↦
        ⟨(convex_ball c ρ) hy.1 hd_ball (by linarith) ht0 (by linarith),
          hnot_collinear y (Or.inr rfl) t ht0 ht1⟩
    exact hj1.trans hj2.symm

private lemma isPathConnected_ball_sdiff_critVals (c : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi) : IsPathConnected (ball c ρ \ critVals) := by
  by_cases hex : ∃ a ∈ ball c ρ, a ∈ critVals
  · obtain ⟨a, ha_ball, ha_crit⟩ := hex
    have hEq : ball c ρ \ critVals = ball c ρ \ {a} := by
      ext z
      refine ⟨fun ⟨hz, hnc⟩ ↦ ⟨hz, fun hza ↦ hnc (hza ▸ ha_crit)⟩,
        fun ⟨hz, hne⟩ ↦ ⟨hz, fun hzc ↦ ?_⟩⟩
      have hge := critVals_dist_ge hzc ha_crit hne
      have hlt : dist z a < 2 * Real.pi := by
        calc
          dist z a ≤ dist z c + dist c a := dist_triangle z c a
          _ = dist z c + dist a c := by rw [dist_comm c a]
          _ < ρ + ρ := add_lt_add (mem_ball.mp hz) (mem_ball.mp ha_ball)
          _ < 2 * Real.pi := by linarith
      linarith
    rw [hEq]
    exact isPathConnected_ball_sdiff_singleton c a hρ0
  · push Not at hex
    have hEq : ball c ρ \ critVals = ball c ρ :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr hex)
    rw [hEq]
    exact (convex_ball c ρ).isPathConnected ⟨c, mem_ball_self hρ0⟩

private lemma isPathConnected_polydisc_sdiff_critLines (q : ℂ × ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi) :
    IsPathConnected ((ball q.1 ρ ×ˢ ball q.2 ρ) \ critLines) := by
  have h1 : IsPathConnected (ball q.1 ρ \ critVals) :=
    isPathConnected_ball_sdiff_critVals q.1 hρ0 hρpi
  have h2 : IsPathConnected (ball q.2 ρ \ (fun w : ℂ ↦ w - 1) ⁻¹' critVals) := by
    have hshift := isPathConnected_ball_sdiff_critVals (q.2 - 1) hρ0 hρpi
    have himg : (fun w : ℂ ↦ w + 1) '' (ball (q.2 - 1) ρ \ critVals) =
        ball q.2 ρ \ (fun w : ℂ ↦ w - 1) ⁻¹' critVals := by
      ext w
      constructor
      · rintro ⟨u, ⟨hu_ball, hu_nc⟩, rfl⟩
        refine ⟨?_, by simpa using hu_nc⟩
        simpa [mem_ball, dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc] using hu_ball
      · rintro ⟨hw_ball, hw_nc⟩
        refine ⟨w - 1, ⟨?_, hw_nc⟩, sub_add_cancel w 1⟩
        simpa [mem_ball, dist_eq_norm] using hw_ball
    rw [← himg]
    exact hshift.image (continuous_id.add continuous_const)
  have hEq : (ball q.1 ρ ×ˢ ball q.2 ρ) \ critLines =
      (ball q.1 ρ \ critVals) ×ˢ (ball q.2 ρ \ (fun w : ℂ ↦ w - 1) ⁻¹' critVals) := by
    ext ⟨z, w⟩
    simp only [Set.mem_sdiff, Set.mem_prod, critLines, Set.mem_ofPred_eq, not_or, Set.mem_preimage]
    tauto
  rw [hEq]
  exact h1.prod h2

private lemma two_four_not_mem_critLines : ((2 : ℂ), (4 : ℂ)) ∉ critLines := by
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · have hre := congrArg Complex.re hk
    simp at hre
  · have hre := congrArg Complex.re hk
    simp at hre
    norm_num at hre

private lemma isPathConnected_bakerDomain_sdiff_critLines :
    IsPathConnected (bakerDomain \ critLines) := by
  let q₀ : ℂ × ℂ := (2, 4)
  have hq₀_mem : q₀ ∈ bakerDomain \ critLines :=
    ⟨invariantSet_subset_bakerDomain two_four_mem_invariantSet, two_four_not_mem_critLines⟩
  let P₀ : Set (ℂ × ℂ) := {q ∈ bakerDomain \ critLines | JoinedIn (bakerDomain \ critLines) q₀ q}
  let E : Set (ℂ × ℂ) :=
    {q ∈ bakerDomain | ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧
      ball q.1 ρ ×ˢ ball q.2 ρ ⊆ bakerDomain ∧ (ball q.1 ρ ×ˢ ball q.2 ρ) \ critLines ⊆ P₀}
  have hU_open : IsOpen bakerDomain := isFatouComponent_bakerDomain.isOpen
  have hpoly : ∀ q ∈ bakerDomain,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ ball q.1 ρ ×ˢ ball q.2 ρ ⊆ bakerDomain := fun q hq ↦ by
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU_open q hq
    refine ⟨min (r / 2) (Real.pi / 2), lt_min (half_pos hr0) (half_pos Real.pi_pos),
      (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos), fun p ⟨hp1, hp2⟩ ↦ hr ?_⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hp1).trans_le ((min_le_left _ _).trans (half_le_self hr0.le)))
      ((mem_ball.mp hp2).trans_le ((min_le_left _ _).trans (half_le_self hr0.le)))
  have hq₀E : q₀ ∈ E := by
    obtain ⟨ρ, hρ0, hρpi, hsub⟩ := hpoly q₀ hq₀_mem.1
    refine ⟨hq₀_mem.1, ρ, hρ0, hρpi, hsub, fun p hp ↦ ?_⟩
    have hpc := isPathConnected_polydisc_sdiff_critLines q₀ hρ0 hρpi
    have hq₀_in : q₀ ∈ (ball q₀.1 ρ ×ˢ ball q₀.2 ρ) \ critLines :=
      ⟨⟨mem_ball_self hρ0, mem_ball_self hρ0⟩, two_four_not_mem_critLines⟩
    have hj := hpc.joinedIn q₀ hq₀_in p hp
    exact ⟨⟨hsub hp.1, hp.2⟩, hj.mono fun x hx ↦ ⟨hsub hx.1, hx.2⟩⟩
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqU, ρ, hρ0, hρpi, hsub, hsubP⟩
    have hopen : IsOpen (ball q.1 ρ ×ˢ ball q.2 ρ) := isOpen_ball.prod isOpen_ball
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨mem_ball_self hρ0, mem_ball_self hρ0⟩) ?_
    intro p ⟨hp1, hp2⟩
    let ρ' : ℝ := min (ρ - dist p.1 q.1) (ρ - dist p.2 q.2)
    have hρ'0 : 0 < ρ' := lt_min (sub_pos.mpr (mem_ball.mp hp1)) (sub_pos.mpr (mem_ball.mp hp2))
    have hρ'pi : ρ' < Real.pi := by
      have : ρ' ≤ ρ := (min_le_left _ _).trans (by linarith [dist_nonneg (x := p.1) (y := q.1)])
      linarith
    have hsub' : ball p.1 ρ' ×ˢ ball p.2 ρ' ⊆ ball q.1 ρ ×ˢ ball q.2 ρ := fun x ⟨hx1, hx2⟩ ↦ by
      refine ⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩
      · have h1 := dist_triangle x.1 p.1 q.1
        have h2 := mem_ball.mp hx1
        have h3 := min_le_left (ρ - dist p.1 q.1) (ρ - dist p.2 q.2)
        linarith
      · have h1 := dist_triangle x.2 p.2 q.2
        have h2 := mem_ball.mp hx2
        have h3 := min_le_right (ρ - dist p.1 q.1) (ρ - dist p.2 q.2)
        linarith
    exact ⟨hsub ⟨hp1, hp2⟩, ρ', hρ'0, hρ'pi, hsub'.trans hsub,
      (sdiff_subset_sdiff_left hsub').trans hsubP⟩
  have hcompl_open : IsOpen (bakerDomain \ E) := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqU, hqnotE⟩
    obtain ⟨ρ, hρ0, hρpi, hsub⟩ := hpoly q hqU
    have hpc := isPathConnected_polydisc_sdiff_critLines q hρ0 hρpi
    have hdisj : Disjoint ((ball q.1 ρ ×ˢ ball q.2 ρ) \ critLines) P₀ := by
      rw [Set.disjoint_left]
      intro a ha haP
      apply hqnotE
      refine ⟨hqU, ρ, hρ0, hρpi, hsub, fun p hp ↦ ?_⟩
      have hj : JoinedIn (bakerDomain \ critLines) a p :=
        (hpc.joinedIn a ha p hp).mono fun x hx ↦ ⟨hsub hx.1, hx.2⟩
      exact ⟨⟨hsub hp.1, hp.2⟩, haP.2.trans hj⟩
    have hopen : IsOpen (ball q.1 ρ ×ˢ ball q.2 ρ) := isOpen_ball.prod isOpen_ball
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨mem_ball_self hρ0, mem_ball_self hρ0⟩) ?_
    intro p ⟨hp1, hp2⟩
    refine ⟨hsub ⟨hp1, hp2⟩, fun hpE ↦ ?_⟩
    obtain ⟨_, ρ', hρ'0, hρ'pi, _, hsubP'⟩ := hpE
    let δ : ℝ := min ρ' (min (ρ - dist p.1 q.1) (ρ - dist p.2 q.2))
    have hδ0 : 0 < δ :=
      lt_min hρ'0 (lt_min (sub_pos.mpr (mem_ball.mp hp1)) (sub_pos.mpr (mem_ball.mp hp2)))
    have hδpi : δ < Real.pi := (min_le_left _ _).trans_lt hρ'pi
    obtain ⟨x, hx⟩ := (isPathConnected_polydisc_sdiff_critLines p hδ0 hδpi).nonempty
    have hx_q : x ∈ (ball q.1 ρ ×ˢ ball q.2 ρ) \ critLines := by
      refine ⟨⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩, hx.2⟩
      · have h1 := dist_triangle x.1 p.1 q.1
        have h2 := mem_ball.mp hx.1.1
        have h3 : δ ≤ ρ - dist p.1 q.1 :=
          (min_le_right ρ' _).trans (min_le_left (ρ - dist p.1 q.1) _)
        linarith
      · have h1 := dist_triangle x.2 p.2 q.2
        have h2 := mem_ball.mp hx.1.2
        have h3 : δ ≤ ρ - dist p.2 q.2 :=
          (min_le_right ρ' _).trans (min_le_right _ (ρ - dist p.2 q.2))
        linarith
    have hx_p : x ∈ (ball p.1 ρ' ×ˢ ball p.2 ρ') \ critLines :=
      ⟨⟨ball_subset_ball (min_le_left _ _) hx.1.1, ball_subset_ball (min_le_left _ _) hx.1.2⟩, hx.2⟩
    exact Set.disjoint_left.mp hdisj hx_q (hsubP' hx_p)
  have hE_eq : bakerDomain ⊆ E := by
    have hconn := isFatouComponent_bakerDomain.isConnected.isPreconnected
    have hcov : bakerDomain ⊆ E ∪ (bakerDomain \ E) := fun x hx ↦ by
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · exact Or.inr ⟨hx, hxE⟩
    have hdisj : bakerDomain ∩ (E ∩ (bakerDomain \ E)) = ∅ := by ext x; simp
    have hnot : ¬ (bakerDomain ∩ (bakerDomain \ E)).Nonempty := by
      intro hne
      have h1 : (bakerDomain ∩ E).Nonempty := ⟨q₀, hq₀_mem.1, hq₀E⟩
      exact (hconn E (bakerDomain \ E) hE_open hcompl_open hcov h1 hne).ne_empty hdisj
    intro x hx
    by_contra hxnotE
    exact hnot ⟨x, hx, hx, hxnotE⟩
  refine ⟨q₀, hq₀_mem, fun q hq ↦ ?_⟩
  obtain ⟨_, ρ, hρ0, _, _, hsubP⟩ := hE_eq hq.1
  exact (hsubP ⟨⟨mem_ball_self hρ0, mem_ball_self hρ0⟩, hq.2⟩).2

/-- Complete invariance of `bakerDomain` under `skewMap`:
`skewMap ⁻¹' bakerDomain = bakerDomain`. -/
theorem preimage_bakerDomain_eq : skewMap ⁻¹' bakerDomain = bakerDomain := by
  refine Subset.antisymm ?_ mapsTo_skewMap_bakerDomain.subset_preimage
  intro p₀ hp₀
  have hpre_open : IsOpen (skewMap ⁻¹' bakerDomain) :=
    isFatouComponent_bakerDomain.isOpen.preimage differentiable_skewMap.continuous
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open p₀ hp₀
  have himg_open : IsOpen (skewMap '' ball p₀ r) := isOpenMap_skewMap _ isOpen_ball
  obtain ⟨ρ, hρ0, hρ_sub⟩ := Metric.isOpen_iff.mp himg_open (skewMap p₀)
    (mem_image_of_mem skewMap (mem_ball_self hr0))
  let ρ' : ℝ := min (ρ / 2) (Real.pi / 2)
  have hρ'0 : 0 < ρ' := lt_min (half_pos hρ0) (half_pos Real.pi_pos)
  have hρ'pi : ρ' < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  obtain ⟨q₁, hq₁_poly, hq₁_nc⟩ :=
    (isPathConnected_polydisc_sdiff_critLines (skewMap p₀) hρ'0 hρ'pi).nonempty
  have hq₁_ball : q₁ ∈ ball (skewMap p₀) ρ := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hq₁_poly.1).trans_le ((min_le_left _ _).trans (half_le_self hρ0.le)))
      ((mem_ball.mp hq₁_poly.2).trans_le ((min_le_left _ _).trans (half_le_self hρ0.le)))
  obtain ⟨p₁, hp₁_ball, hp₁_eq⟩ := hρ_sub hq₁_ball
  have hq₁_mem : q₁ ∈ bakerDomain \ critLines := ⟨hp₁_eq ▸ hr_sub hp₁_ball, hq₁_nc⟩
  have hq₀_mem : ((2 : ℂ), (4 : ℂ)) ∈ bakerDomain \ critLines :=
    ⟨invariantSet_subset_bakerDomain two_four_mem_invariantSet, two_four_not_mem_critLines⟩
  obtain ⟨γ, hγ_mem⟩ :=
    isPathConnected_bakerDomain_sdiff_critLines.joinedIn q₁ hq₁_mem (2, 4) hq₀_mem
  let γ₁ : ℝ → ℂ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).1
  let γ₂ : ℝ → ℂ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).2 - 1
  have hproj_cont : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 1) :=
    (continuous_fst.comp (γ.continuous.comp hproj_cont)).continuousOn
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 1) :=
    ((continuous_snd.comp (γ.continuous.comp hproj_cont)).sub continuous_const).continuousOn
  have hγ₁_crit : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∉ critVals := fun s _ ↦ by
    have h := (hγ_mem (Set.projIcc 0 1 zero_le_one s)).2
    exact fun h1 ↦ h (Or.inl h1)
  have hγ₂_crit : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∉ critVals := fun s _ ↦ by
    have h := (hγ_mem (Set.projIcc 0 1 zero_le_one s)).2
    exact fun h2 ↦ h (Or.inr h2)
  have hbase₁ : baseMap (p₁.1 + p₁.2) = γ₁ 0 := by
    have h0 : γ (Set.projIcc 0 1 zero_le_one 0) = q₁ := by
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
      rw [this, γ.source]
    have hEq := congrArg Prod.fst (skewMap_eq_baseMap p₁ |>.symm.trans hp₁_eq)
    simpa only [γ₁, h0] using hEq
  have hbase₂ : baseMap (2 * p₁.2) = γ₂ 0 := by
    have h0 : γ (Set.projIcc 0 1 zero_le_one 0) = q₁ := by
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
      rw [this, γ.source]
    have hEq := congrArg Prod.snd (skewMap_eq_baseMap p₁ |>.symm.trans hp₁_eq)
    simp only [γ₂, h0]
    linear_combination hEq
  obtain ⟨σ₁, hσ₁c, hσ₁0, hσ₁l⟩ := exists_lift_baseMap hγ₁_cont hγ₁_crit hbase₁
  obtain ⟨σ₂, hσ₂c, hσ₂0, hσ₂l⟩ := exists_lift_baseMap hγ₂_cont hγ₂_crit hbase₂
  let σ : ℝ → ℂ × ℂ := fun t ↦ (σ₁ t - σ₂ t / 2, σ₂ t / 2)
  have hσ_cont : ContinuousOn σ (Icc 0 1) :=
    (hσ₁c.sub (hσ₂c.div_const 2)).prodMk (hσ₂c.div_const 2)
  have hσ0 : σ 0 = p₁ := by
    ext <;> simp [σ, hσ₁0, hσ₂0]
  have hσ_fatou : σ '' Icc 0 1 ⊆ fatouSet skewMap := by
    rintro _ ⟨t, ht, rfl⟩
    have hFt : skewMap (σ t) = γ (Set.projIcc 0 1 zero_le_one t) := by
      rw [skewMap_eq_baseMap]
      have h1 : (σ t).1 + (σ t).2 = σ₁ t := by dsimp only [σ]; ring
      have h2 : 2 * (σ t).2 = σ₂ t := by dsimp only [σ]; ring
      rw [h1, h2, hσ₁l t ht, hσ₂l t ht]
      ext
      · rfl
      · simp [γ₂]
    have hmemU : skewMap (σ t) ∈ bakerDomain := by
      rw [hFt]
      exact (hγ_mem (Set.projIcc 0 1 zero_le_one t)).1
    exact preimage_fatouSet_subset differentiable_skewMap
      (isFatouComponent_bakerDomain.subset_fatouSet hmemU)
  have hσ1_mem : σ 1 ∈ bakerDomain := by
    have hF1 : skewMap (σ 1) = (2, 4) := by
      rw [skewMap_eq_baseMap]
      have h1 : (σ 1).1 + (σ 1).2 = σ₁ 1 := by dsimp only [σ]; ring
      have h2 : 2 * (σ 1).2 = σ₂ 1 := by dsimp only [σ]; ring
      rw [h1, h2, hσ₁l 1 ⟨zero_le_one, le_rfl⟩, hσ₂l 1 ⟨zero_le_one, le_rfl⟩]
      ext
      · simp [γ₁, γ.target]
      · simp [γ₂, γ.target]
    have hhrq : σ 1 ∈ skewMap ⁻¹' halfRightQuadrant := by
      rw [mem_preimage, hF1, mem_halfRightQuadrant_iff]
      norm_num
    exact preimage_halfRightQuadrant_subset_bakerDomain hhrq
  have hp₁_mem : p₁ ∈ bakerDomain := by
    have hconn : IsPreconnected (σ '' Icc 0 1) := isPreconnected_Icc.image σ hσ_cont
    have hsub : σ '' Icc 0 1 ⊆ connectedComponentIn (fatouSet skewMap) (σ 1) :=
      hconn.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hσ_fatou
    have heq : connectedComponentIn (fatouSet skewMap) (σ 1) = bakerDomain := by
      rw [bakerDomain_def] at hσ1_mem ⊢
      exact (connectedComponentIn_eq hσ1_mem).symm
    rw [heq] at hsub
    exact hsub ⟨0, ⟨le_rfl, zero_le_one⟩, hσ0⟩
  have hball_fatou : ball p₀ r ⊆ fatouSet skewMap :=
    hr_sub.trans ((preimage_mono isFatouComponent_bakerDomain.subset_fatouSet).trans
      (preimage_fatouSet_subset differentiable_skewMap))
  have hball_sub : ball p₀ r ⊆ connectedComponentIn (fatouSet skewMap) p₁ :=
    (convex_ball p₀ r).isPreconnected.subset_connectedComponentIn hp₁_ball hball_fatou
  have heq_p1 : connectedComponentIn (fatouSet skewMap) p₁ = bakerDomain := by
    rw [bakerDomain_def] at hp₁_mem ⊢
    exact (connectedComponentIn_eq hp₁_mem).symm
  rw [heq_p1] at hball_sub
  exact hball_sub (mem_ball_self hr0)

/-- Complete invariance of `bakerDomain` under every iterate `skewMap^[n]`. -/
theorem preimage_iterate_bakerDomain_eq (n : ℕ) : skewMap^[n] ⁻¹' bakerDomain = bakerDomain := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp, ih, preimage_bakerDomain_eq]

/-- Every point of the absorbing union $A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$ lies in the
Baker domain $U$. -/
theorem absorbingUnion_subset_bakerDomain : absorbingUnion ⊆ bakerDomain := by
  intro p hp
  obtain ⟨n, hn⟩ := mem_absorbingUnion_iff.mp hp
  have hmem : p ∈ skewMap^[n] ⁻¹' bakerDomain := invariantSet_subset_bakerDomain hn
  rwa [preimage_iterate_bakerDomain_eq n] at hmem

end Papers.arxiv_2212_04426
