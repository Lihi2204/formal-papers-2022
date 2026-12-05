/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross,
   "Continuity of the roots of a polynomial", arXiv:2206.13013 (v3),
   https://arxiv.org/abs/2206.13013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2206_13013.Defs

/-!
# The Inverse Theorem for Epsilon-Aligned Polynomials

This module proves the inverse characterization of $\varepsilon$-alignment from Section 2 of
Nathanson and Ross (`arXiv:2206.13013v3`), together with sharp quantitative versions of the
bounded-coefficient inverse theorem and counterexamples to the literal statement over $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2206_13013.forall_isEpsAligned_iff_exists_C_mul_of_ne_zero`,
  `Papers.arxiv_2206_13013.forall_isEpsAligned_iff_exists_C_mul`: two nonzero polynomials of
  the same degree over an algebraically closed normed field are $\varepsilon$-aligned for every
  $\varepsilon > 0$ if and only if one is a nonzero scalar multiple of the other.
* `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned`:
  normalized inverse theorem for fixed `f` and arbitrary `g` of the same degree.
* `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_monic`: monic
  inverse theorem for fixed monic `f` and monic `g` of the same degree.
* `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded` and
  `Papers.arxiv_2206_13013.exists_eps_exists_C_mul_isPolyDeltaDeformation_of_isEpsAligned_bounded`
  give the inverse theorem and existential-scalar corollary for fixed `f` and `g` of the same
  degree with bounded leading coefficient.
* `Papers.arxiv_2206_13013.not_inverse_uniform_monic_degree_two`: counterexample over
  $\mathbb{C}$ showing that even for monic polynomials of degree $2$, $\varepsilon$ cannot be
  chosen independently of `f`.
* `Papers.arxiv_2206_13013.not_inverse_fixed_poly_unbounded_lead`: counterexample over
  $\mathbb{C}$ showing that even for fixed `f = X - 1` of degree $1$, $\varepsilon$ cannot be
  chosen independently of the leading coefficient of `g`.
* `Papers.arxiv_2206_13013.not_inverse_literal_degree_one`: direct disproof over $\mathbb{C}$
  of the literal Section 2 inverse statement in degree $1$ (without symmetric alignment).

## Source correspondence

* `main.tex` (`arXiv:2206.13013v3`, Section 2, lines 307–426):
  * Preliminary inverse observation (lines 311–316):
    `Papers.arxiv_2206_13013.forall_isEpsAligned_iff_exists_C_mul` and
    `Papers.arxiv_2206_13013.forall_isEpsAligned_iff_exists_C_mul_of_ne_zero`.
  * Amended inverse theorem:
    `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned`,
    `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_monic`,
    `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded`, and
  `Papers.arxiv_2206_13013.exists_eps_exists_C_mul_isPolyDeltaDeformation_of_isEpsAligned_bounded`
    (lines 353–426).

## Formalization notes

* **Statement discrepancy in Section 2 (`main.tex`, lines 353–426,
  `arXiv:2206.13013v3`)**: The literal statement quantifies $\varepsilon = \varepsilon(\delta) > 0$
  uniformly over all pairs $(f, g)$ of degree $n$, whereas the proof fixes $f$ and uses
  $\delta / |b_n|$ in the continuity estimate for the elementary symmetric functions (requiring a
  bound on $|b_n|$ as well). Without fixing $f$ and either normalizing or bounding the leading
  coefficient of $g$, the literal statement fails over $\mathbb{C}$, as shown by
  `Papers.arxiv_2206_13013.not_inverse_uniform_monic_degree_two`,
  `Papers.arxiv_2206_13013.not_inverse_fixed_poly_unbounded_lead`, and
  `Papers.arxiv_2206_13013.not_inverse_literal_degree_one`.
-/

public section

namespace Papers.arxiv_2206_13013

open Polynomial

open scoped Topology

/-! ### 1. Exact alignment implies scalar proportionality -/

section ExactAlignment

/-- Two nonzero polynomials `f` and `g` of equal degree over an algebraically closed normed field
are `ε`-aligned for every `ε > 0` if and only if `g = C c * f` for some nonzero scalar `c`. -/
theorem forall_isEpsAligned_iff_exists_C_mul_of_ne_zero {K : Type*} [NormedField K]
    [IsAlgClosed K] {f g : K[X]} (hf : f ≠ 0) (hg : g.degree = f.degree) :
    (∀ ε > 0, IsEpsAligned ε f g) ↔ ∃ c : K, c ≠ 0 ∧ g = C c * f := by
  classical
  constructor
  · intro h
    have hg0 : g ≠ 0 := (h 1 one_pos).ne_zero_right
    obtain ⟨ε₀, hε₀, hsep⟩ := exists_eps_ball_separated f
    have hmem : ∀ ω ∈ g.roots, ω ∈ f.roots := by
      intro ω hω
      obtain ⟨ζ, ⟨hζ, hωζ₀⟩, huniq⟩ :=
        (h ε₀ hε₀).existsUnique_ball_of_mem_roots hsep hω
      have hball_all : ∀ ε', 0 < ε' → ε' ≤ ε₀ → ω ∈ Metric.ball ζ ε' := by
        intro ε' hε' hε'le
        have hsep' : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε' ≤ ‖z - w‖ :=
          fun z hz w hw hzw ↦ by linarith [hsep z hz w hw hzw]
        obtain ⟨ζ', ⟨hζ', hωζ'⟩, -⟩ :=
          (h ε' hε').existsUnique_ball_of_mem_roots hsep' hω
        have hζ'_eq : ζ' = ζ :=
          huniq ζ' ⟨hζ', Metric.ball_subset_ball hε'le hωζ'⟩
        exact hζ'_eq ▸ hωζ'
      have hω_eq : ω = ζ := by
        by_contra hne
        have hdist_pos : 0 < dist ω ζ := dist_pos.mpr hne
        have hmem_min := hball_all (min ε₀ (dist ω ζ)) (lt_min hε₀ hdist_pos) (min_le_left _ _)
        rw [Metric.mem_ball] at hmem_min
        exact (lt_of_lt_of_le hmem_min (min_le_right _ _)).false
      exact hω_eq ▸ hζ
    have hcountP :=
      (isEpsAligned_iff_forall_countP_eq_of_separated hε₀ hf hg hsep).mp (h ε₀ hε₀)
    have hroots : g.roots = f.roots := by
      ext x
      rw [count_roots, count_roots]
      by_cases hx : x ∈ f.roots
      · rw [← hcountP x hx, ← count_roots]
        change g.roots.countP (x = ·) =
          @Multiset.countP K (· ∈ Metric.ball x ε₀)
            (fun _ ↦ Classical.propDecidable _) g.roots
        refine Multiset.countP_congr rfl fun ω hω ↦ propext ⟨?_, ?_⟩
        · intro hωx
          subst hωx
          exact Metric.mem_ball_self hε₀
        · intro hball
          by_contra hne
          have hsep_xω := hsep x hx ω (hmem ω hω) hne
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
          linarith
      · have hxg : x ∉ g.roots := fun h ↦ hx (hmem x h)
        rw [rootMultiplicity_eq_zero (fun h ↦ hx ((mem_roots hf).mpr h)),
          rootMultiplicity_eq_zero (fun h ↦ hxg ((mem_roots hg0).mpr h))]
    refine ⟨g.leadingCoeff / f.leadingCoeff,
      div_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hf), ?_⟩
    calc
      g = C g.leadingCoeff * (g.roots.map fun a ↦ X - C a).prod :=
        (IsAlgClosed.splits g).eq_prod_roots
      _ = C (g.leadingCoeff / f.leadingCoeff) *
            (C f.leadingCoeff * (f.roots.map fun a ↦ X - C a).prod) := by
        rw [hroots, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hf)]
      _ = C (g.leadingCoeff / f.leadingCoeff) * f := by
        rw [← (IsAlgClosed.splits f).eq_prod_roots]
  · rintro ⟨c, hc, rfl⟩ ε hε
    exact (IsEpsAligned.refl hε hf).C_mul_right hc

/-- Two polynomials `f` and `g` of degree `n` over an algebraically closed normed field are
`ε`-aligned for every `ε > 0` if and only if `g = C c * f` for some nonzero scalar `c`. -/
theorem forall_isEpsAligned_iff_exists_C_mul {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {f g : K[X]} (hf : f.degree = (n : WithBot ℕ)) (hg : g.degree = (n : WithBot ℕ)) :
    (∀ ε > 0, IsEpsAligned ε f g) ↔ ∃ c : K, c ≠ 0 ∧ g = C c * f :=
  forall_isEpsAligned_iff_exists_C_mul_of_ne_zero
    (ne_zero_of_coe_le_degree hf.ge) (hg.trans hf.symm)

end ExactAlignment

/-! ### 2. Sharp quantitative inverse theorems -/

section RepairedInverse

/-- For a fixed polynomial `f` of degree `n` over an algebraically closed normed field and `δ > 0`,
there exists `ε > 0` such that whenever `g` has degree `n` and is `ε`-aligned to `f`, the monic
normalization `C g.leadingCoeff⁻¹ * g` is a `δ`-deformation of `C f.leadingCoeff⁻¹ * f`. -/
theorem exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned
    {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) → IsEpsAligned ε f g →
      IsPolyDeltaDeformation n δ (C f.leadingCoeff⁻¹ * f) (C g.leadingCoeff⁻¹ * g) := by
  have hf0 : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
  obtain ⟨ζ₀, hζ₀⟩ := exists_isRootEnumeration_of_degree_eq hf
  have hcont :
      ∀ᶠ t : Fin n → K in 𝓝 ζ₀, ∀ i : Fin (n + 1),
        ‖(∏ j : Fin n, (X - C (t j))).coeff i - (∏ j : Fin n, (X - C (ζ₀ j))).coeff i‖ < δ := by
    rw [Filter.eventually_all]
    intro i
    have hci : ContinuousAt
        (fun t : Fin n → K ↦ (∏ j ∈ Finset.univ, (X - C (t j))).coeff i) ζ₀ :=
      (TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ i).continuousAt
    simpa only [Metric.mem_ball, dist_eq_norm] using hci.eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hcont
  obtain ⟨εsep, hεsep, hsep⟩ := exists_eps_ball_separated f
  refine ⟨min ε₁ εsep, lt_min hε₁ hεsep, fun g hg haligned ↦ ?_⟩
  have hg0 : g ≠ 0 := ne_zero_of_coe_le_degree hg.ge
  obtain ⟨ω₀, hω₀⟩ := exists_isRootEnumeration_of_degree_eq hg
  have hsep_min : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * min ε₁ εsep ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ by linarith [hsep z hz w hw hzw, min_le_right ε₁ εsep]
  obtain ⟨σ, hσ⟩ :=
    haligned.exists_perm_isSeqDeltaDeformation_of_separated hf hg hζ₀ hω₀ hsep_min
  have hdist : dist (ω₀ ∘ σ) ζ₀ < ε₁ := by
    rw [dist_pi_lt_iff hε₁]
    intro j
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (hσ.norm_sub_lt j) (min_le_left ε₁ εsep)
  have hcoeff := hball hdist
  have hprod_f : C f.leadingCoeff⁻¹ * f = ∏ j : Fin n, (X - C (ζ₀ j)) := by
    conv_lhs => arg 2; rw [(IsAlgClosed.splits f).eq_prod_roots, hζ₀, Multiset.map_map]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0), C_1, one_mul,
      Finset.prod_eq_multiset_prod]
    rfl
  have hprod_g : C g.leadingCoeff⁻¹ * g = ∏ j : Fin n, (X - C ((ω₀ ∘ σ) j)) := by
    conv_lhs => arg 2; rw [(IsAlgClosed.splits g).eq_prod_roots, hω₀, Multiset.map_map]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), C_1, one_mul]
    have hperm : ∏ j : Fin n, (X - C ((ω₀ ∘ σ) j)) = ∏ j : Fin n, (X - C (ω₀ j)) :=
      Equiv.prod_comp σ (fun j ↦ X - C (ω₀ j))
    rw [hperm, Finset.prod_eq_multiset_prod]
    rfl
  refine isPolyDeltaDeformation_iff.mpr ⟨?_, ?_, hδ, fun i ↦ ?_⟩
  · rw [degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)), hf]
  · rw [degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)), hg]
  · simpa only [hprod_f, hprod_g] using hcoeff i

/-- For a fixed monic polynomial `f` of degree `n` over an algebraically closed normed field and
`δ > 0`, there exists `ε > 0` such that every monic polynomial `g` of degree `n` that is
`ε`-aligned to `f` is a `δ`-deformation of `f`. -/
theorem exists_eps_isPolyDeltaDeformation_of_isEpsAligned_monic
    {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ g : K[X], g.Monic → g.natDegree = n → IsEpsAligned ε f g →
      IsPolyDeltaDeformation n δ f g := by
  have hfdeg : f.degree = (n : WithBot ℕ) := (degree_eq_natDegree hf.ne_zero).trans (by rw [hdeg])
  obtain ⟨ε, hε, hnorm⟩ := exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned hfdeg hδ
  refine ⟨ε, hε, fun g hg hgdeg hal ↦ ?_⟩
  have hgdeg' : g.degree = (n : WithBot ℕ) :=
    (degree_eq_natDegree hg.ne_zero).trans (by rw [hgdeg])
  simpa only [hf.leadingCoeff, hg.leadingCoeff, inv_one, C_1, one_mul] using hnorm g hgdeg' hal

/-- For a fixed polynomial `f` of degree `n` over an algebraically closed normed field and
`δ, B > 0`, there exists `ε > 0` such that whenever `g` has degree `n`, `‖g.leadingCoeff‖ ≤ B`,
and `g` is `ε`-aligned to `f`, `g` is a `δ`-deformation of
`C (g.leadingCoeff / f.leadingCoeff) * f`. -/
theorem exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded
    {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) :
    ∃ ε > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) → ‖g.leadingCoeff‖ ≤ B →
      IsEpsAligned ε f g →
      IsPolyDeltaDeformation n δ (C (g.leadingCoeff / f.leadingCoeff) * f) g := by
  obtain ⟨ε, hε, hnorm⟩ :=
    exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned hf (div_pos hδ hB)
  refine ⟨ε, hε, fun g hg hgB hal ↦ ?_⟩
  have hg0 : g ≠ 0 := ne_zero_of_coe_le_degree hg.ge
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hscaled := (hnorm g hg hal).C_mul hlc
  have hleft : C g.leadingCoeff * (C f.leadingCoeff⁻¹ * f) =
      C (g.leadingCoeff / f.leadingCoeff) * f := by
    rw [← mul_assoc, ← C_mul, div_eq_mul_inv]
  have hright : C g.leadingCoeff * (C g.leadingCoeff⁻¹ * g) = g := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  rw [hleft, hright] at hscaled
  have htol : ‖g.leadingCoeff‖ * (δ / B) ≤ δ := by
    calc
      ‖g.leadingCoeff‖ * (δ / B) ≤ B * (δ / B) :=
        mul_le_mul_of_nonneg_right hgB (div_pos hδ hB).le
      _ = δ := mul_div_cancel₀ δ hB.ne'
  exact hscaled.mono htol

/-- Corollary of
`Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded`: under the
same hypotheses, there exists a nonzero scalar `c` such that `g` is a `δ`-deformation of
`C c * f`. -/
theorem exists_eps_exists_C_mul_isPolyDeltaDeformation_of_isEpsAligned_bounded
    {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) :
    ∃ ε > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) → ‖g.leadingCoeff‖ ≤ B →
      IsEpsAligned ε f g → ∃ c : K, c ≠ 0 ∧ IsPolyDeltaDeformation n δ (C c * f) g := by
  have hf0 : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
  obtain ⟨ε, hε, hdef⟩ :=
    exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded hf hδ hB
  refine ⟨ε, hε, fun g hg hgB hal ↦ ?_⟩
  have hg0 : g ≠ 0 := ne_zero_of_coe_le_degree hg.ge
  exact ⟨g.leadingCoeff / f.leadingCoeff,
    div_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hf0),
    hdef g hg hgB hal⟩

end RepairedInverse

/-! ### 3. Counterexamples to the uniform literal statement over `ℂ` -/

section Counterexamples

private theorem one_le_countP_mem_ball_of_mem {α : Type*} [SeminormedAddCommGroup α]
    {m : Multiset α} {z w : α} {ε : ℝ} (hw : w ∈ m) (hball : w ∈ Metric.ball z ε) :
    1 ≤ @Multiset.countP α (· ∈ Metric.ball z ε) (fun _ ↦ Classical.propDecidable _) m := by
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hw
  rw [hm', @Multiset.countP_cons_of_pos α (· ∈ Metric.ball z ε)
    (fun _ ↦ Classical.propDecidable _) w m' hball]
  exact Nat.le_add_left 1 _

/-- Over `ℂ`, even for monic polynomials of degree `2`, no `ε > 0` depending only on `δ > 0`
guarantees that mutually `ε`-aligned monic polynomials `f` and `g` satisfy
`IsPolyDeltaDeformation 2 δ (C c * f) g` for some `c ≠ 0`. -/
theorem not_inverse_uniform_monic_degree_two :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ f g : ℂ[X], f.Monic → g.Monic → f.natDegree = 2 → g.natDegree = 2 →
        IsEpsAligned ε f g → IsEpsAligned ε g f →
        ∃ c : ℂ, c ≠ 0 ∧ IsPolyDeltaDeformation 2 δ (C c * f) g) := by
  classical
  intro H
  obtain ⟨ε, hε, hfor⟩ := H 1 zero_lt_one
  let r : ℝ := max (4 / ε) (3 * ε)
  let R : ℂ := (r : ℂ)
  let a : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hr_ge_3 : 3 * ε ≤ r := le_max_right _ _
  have hr_ge_4 : 4 / ε ≤ r := le_max_left _ _
  have hr_pos : 0 < r := by linarith
  have hR_ne_zero : R ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have ha_ne_R : a ≠ R := by
    intro h
    have hre := congrArg Complex.re h
    simp only [a, R, Complex.ofReal_re] at hre
    linarith
  let f : ℂ[X] := X * (X - C R)
  let g : ℂ[X] := (X - C a) * (X - C R)
  have hf_monic : f.Monic := monic_X.mul (monic_X_sub_C R)
  have hg_monic : g.Monic := (monic_X_sub_C a).mul (monic_X_sub_C R)
  have hf_deg : f.natDegree = 2 := by
    rw [monic_X.natDegree_mul (monic_X_sub_C R), natDegree_X, natDegree_X_sub_C]
  have hg_deg : g.natDegree = 2 := by
    rw [(monic_X_sub_C a).natDegree_mul (monic_X_sub_C R), natDegree_X_sub_C, natDegree_X_sub_C]
  have hdeg_eq : g.degree = f.degree := by
    rw [degree_eq_natDegree hg_monic.ne_zero, degree_eq_natDegree hf_monic.ne_zero,
      hf_deg, hg_deg]
  have hf_roots : f.roots = {(0 : ℂ), R} := by
    simp [f, roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero R)), roots_X, roots_X_sub_C]
  have hg_roots : g.roots = {a, R} := by
    simp [g, roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero R)), roots_X_sub_C]
  have ha_ball : a ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hzero_ball : (0 : ℂ) ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hal_fg : IsEpsAligned ε f g := by
    refine isEpsAligned_iff.mpr ⟨hε, hf_monic.ne_zero, hdeg_eq, fun ζ hζ ↦ ?_⟩
    rw [hf_roots] at hζ
    rcases Multiset.mem_cons.mp hζ with rfl | hζR
    · have hrm : f.rootMultiplicity 0 = 1 := by
        rw [← count_roots, hf_roots]
        simp [hR_ne_zero.symm]
      rw [hrm]
      have ha_mem : a ∈ g.roots := by rw [hg_roots]; simp
      exact one_le_countP_mem_ball_of_mem ha_mem ha_ball
    · obtain rfl := Multiset.mem_singleton.mp hζR
      have hrm : f.rootMultiplicity R = 1 := by
        rw [← count_roots, hf_roots]
        simp [hR_ne_zero]
      rw [hrm]
      have hR_mem : R ∈ g.roots := by rw [hg_roots]; simp
      exact one_le_countP_mem_ball_of_mem hR_mem (Metric.mem_ball_self hε)
  have hal_gf : IsEpsAligned ε g f := by
    refine isEpsAligned_iff.mpr ⟨hε, hg_monic.ne_zero, hdeg_eq.symm, fun ζ hζ ↦ ?_⟩
    rw [hg_roots] at hζ
    rcases Multiset.mem_cons.mp hζ with rfl | hζR
    · have hrm : g.rootMultiplicity a = 1 := by
        rw [← count_roots, hg_roots]
        simp [ha_ne_R]
      rw [hrm]
      have h0_mem : (0 : ℂ) ∈ f.roots := by rw [hf_roots]; simp
      exact one_le_countP_mem_ball_of_mem h0_mem hzero_ball
    · obtain rfl := Multiset.mem_singleton.mp hζR
      have hrm : g.rootMultiplicity R = 1 := by
        rw [← count_roots, hg_roots]
        simp [ha_ne_R.symm]
      rw [hrm]
      have hR_mem : R ∈ f.roots := by rw [hf_roots]; simp
      exact one_le_countP_mem_ball_of_mem hR_mem (Metric.mem_ball_self hε)
  obtain ⟨c, -, hdef⟩ := hfor f g hf_monic hg_monic hf_deg hg_deg hal_fg hal_gf
  have hc0 := hdef.coeff_sub_norm_lt (Nat.zero_le 2)
  have hcf0 : (C c * f).coeff 0 = 0 := by
    simp [f]
  have hg0_coeff : g.coeff 0 = a * R := by
    rw [coeff_zero_eq_eval_zero]
    simp [g]
  rw [hcf0, hg0_coeff, sub_zero, norm_mul] at hc0
  have hnorm_a : ‖a‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnorm_R : ‖R‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  rw [hnorm_a, hnorm_R] at hc0
  have hge2 : 2 ≤ (ε / 2) * r := by
    calc
      (2 : ℝ) = (ε / 2) * (4 / ε) := by field_simp; norm_num
      _ ≤ (ε / 2) * r := mul_le_mul_of_nonneg_left hr_ge_4 (by linarith)
  linarith

/-- Over `ℂ`, even for fixed `f = X - 1` of degree `1`, no `ε > 0` depending only on `δ > 0`
guarantees that mutually `ε`-aligned degree-`1` polynomials `g` satisfy
`IsPolyDeltaDeformation 1 δ (C c * f) g` for some `c ≠ 0` when the leading coefficient of `g` is
unbounded. -/
theorem not_inverse_fixed_poly_unbounded_lead :
    ¬ (∀ f : ℂ[X], f.degree = (1 : WithBot ℕ) → ∀ δ : ℝ, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ g : ℂ[X], g.degree = (1 : WithBot ℕ) →
          IsEpsAligned ε f g → IsEpsAligned ε g f →
          ∃ c : ℂ, c ≠ 0 ∧ IsPolyDeltaDeformation 1 δ (C c * f) g) := by
  classical
  intro H
  let f : ℂ[X] := X - 1
  have hf_deg : f.degree = (1 : WithBot ℕ) := by
    simpa [f] using degree_X_sub_C (1 : ℂ)
  obtain ⟨ε, hε, hfor⟩ := H f hf_deg 1 zero_lt_one
  let m : ℝ := 4 / ε
  let M : ℂ := (m : ℂ)
  let e : ℂ := ((ε / 2 : ℝ) : ℂ)
  let w : ℂ := 1 + e
  let g : ℂ[X] := C M * (X - C w)
  have hm_pos : 0 < m := div_pos (by norm_num) hε
  have hM_ne : M ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hf_ne : f ≠ 0 := ne_zero_of_coe_le_degree hf_deg.ge
  have hg_deg : g.degree = (1 : WithBot ℕ) := by
    rw [degree_C_mul hM_ne, degree_X_sub_C]
  have hg_ne : g ≠ 0 := ne_zero_of_coe_le_degree hg_deg.ge
  have hf_roots : f.roots = {(1 : ℂ)} := by
    simpa [f] using roots_X_sub_C (1 : ℂ)
  have hg_roots : g.roots = {w} := by
    rw [roots_C_mul _ hM_ne, roots_X_sub_C]
  have hw_ball : w ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm, show w - 1 = e by ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h1_ball : (1 : ℂ) ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - w = -e by ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hal_fg : IsEpsAligned ε f g := by
    refine isEpsAligned_iff.mpr ⟨hε, hf_ne, hg_deg.trans hf_deg.symm, fun ζ hζ ↦ ?_⟩
    rw [hf_roots] at hζ
    obtain rfl := Multiset.mem_singleton.mp hζ
    have hrm : f.rootMultiplicity 1 = 1 := by
      rw [← count_roots, hf_roots]
      simp
    rw [hrm]
    have hw_mem : w ∈ g.roots := by rw [hg_roots]; simp
    exact one_le_countP_mem_ball_of_mem hw_mem hw_ball
  have hal_gf : IsEpsAligned ε g f := by
    refine isEpsAligned_iff.mpr ⟨hε, hg_ne, hf_deg.trans hg_deg.symm, fun ζ hζ ↦ ?_⟩
    rw [hg_roots] at hζ
    obtain rfl := Multiset.mem_singleton.mp hζ
    have hrm : g.rootMultiplicity w = 1 := by
      rw [← count_roots, hg_roots]
      simp
    rw [hrm]
    have h1_mem : (1 : ℂ) ∈ f.roots := by rw [hf_roots]; simp
    exact one_le_countP_mem_ball_of_mem h1_mem h1_ball
  obtain ⟨c, -, hdef⟩ := hfor g hg_deg hal_fg hal_gf
  have hc1 := hdef.coeff_sub_norm_lt (by norm_num : 1 ≤ 1)
  have hc0 := hdef.coeff_sub_norm_lt (Nat.zero_le 1)
  have hcf1 : (C c * f).coeff 1 = c := by simp [f, coeff_one]
  have hcf0 : (C c * f).coeff 0 = -c := by simp [f]
  have hg1 : g.coeff 1 = M := by simp [g]
  have hg0 : g.coeff 0 = -(M * w) := by simp [g]
  rw [hcf1, hg1] at hc1
  rw [hcf0, hg0] at hc0
  have hMe : M * e = (2 : ℂ) := by
    have hr : m * (ε / 2) = 2 := by
      dsimp only [m]
      field_simp
      norm_num
    calc
      M * e = ((m * (ε / 2) : ℝ) : ℂ) := by dsimp only [M, e]; push_cast; rfl
      _ = (2 : ℂ) := by rw [hr]; norm_num
  have hsum : (M - c) + (-(M * w) - -c) = -(M * e) := by
    dsimp only [w]
    ring
  have hle : ‖-(M * e)‖ ≤ ‖M - c‖ + ‖-(M * w) - -c‖ := by
    rw [← hsum]
    exact norm_add_le _ _
  have hnorm2 : ‖-(M * e)‖ = 2 := by
    rw [norm_neg, hMe]
    norm_num
  linarith

/-- Over `ℂ`, the literal uniform quantifier order of the Section 2 inverse theorem fails
already in degree `1`: no `ε > 0` depending only on `δ > 0` guarantees that any two
`ε`-aligned degree-`1` polynomials `f` and `g` satisfy
`IsPolyDeltaDeformation 1 δ (C c * f) g` for some `c ≠ 0`. -/
theorem not_inverse_literal_degree_one :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ f g : ℂ[X], f.degree = (1 : WithBot ℕ) → g.degree = (1 : WithBot ℕ) →
        IsEpsAligned ε f g →
        ∃ c : ℂ, c ≠ 0 ∧ IsPolyDeltaDeformation 1 δ (C c * f) g) := by
  intro H
  apply not_inverse_fixed_poly_unbounded_lead
  intro f hf δ hδ
  obtain ⟨ε, hε, hfor⟩ := H δ hδ
  exact ⟨ε, hε, fun g hg hal _ ↦ hfor f g hf hg hal⟩

end Counterexamples

end Papers.arxiv_2206_13013
