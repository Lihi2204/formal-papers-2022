module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.Basic
public import PaperLib.Analysis.Viscosity.StationaryHJExt

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient

/-!
# Change of Variable and Hypercube Truncation

Formalizes the smooth cutoff change of variable and hypercube boundary smallness estimates from
Section 2 of `arXiv:2206.09824v1`.

## Main declarations

* `hypercubeDomain`: open hypercube $\Omega = (-R, R)^d \subset \mathbb{R}^d$, together with
  openness, monotonicity, nonemptiness, and closure/annulus properties.
* `not_exists_strict_cutoff_on_proper_subdomain`: impossibility of a continuous function
  satisfying $\chi(\mathbf{x}) > c$ on $G$ and $\chi(\mathbf{x}) \in (\delta, c)$ on all of
  $\Omega \setminus G$ whenever $\emptyset \ne G \subsetneq \Omega$.
* `IsDomainCutoff`, `explicitDomainCutoff`, `isDomainCutoff_explicitDomainCutoff`: sharp smooth
  domain cutoff specification $\chi_\delta \in C^\infty(\mathbb{R}^d)$ and an explicit concentric
  smooth bump witness on $G = (-r_0, r_0)^d \subset (-R, R)^d$.
* `scaledVar`, `transformedHamiltonian`: scaled variable $v = \chi_\delta u$ and transformed
  Hamilton–Jacobi operator $F(\mathbf{x}, v, \nabla v)$.
* `transformedHamiltonian_growth_bound`: cancellation of the $\delta \to 0^+$ denominator blow-up
  under polynomial Hamiltonian growth `HasPolynomialGrowth`.
* `contDiff_transformedHamiltonian`: $C^2$ regularity of the transformed operator.
* `proposition_2_1_subsolution_equiv`, `proposition_2_1_supersolution_equiv`,
  `proposition_2_1_viscosity_equiv`: equivalence of viscosity subsolutions, supersolutions, and
  solutions before and after the multiplicative change of variable.
* `boundary_vanishing_grad_cutoff`, `boundary_smallness_estimates`: vanishing of
  $\nabla\chi_\delta$ and $\delta$-scaling of $v$ and $\nabla v$ on $\partial \Omega$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`), Section 2
(`\label{sec_changevariable}`, lines 235–430):
* Cutoff specification `\eqref{chi}` (`IsDomainCutoff`, `isDomainCutoff_explicitDomainCutoff`).
* Multiplicative change of variable `\eqref{2,1}` (`scaledVar`) and transformed operator
  `\eqref{HJv}` (`transformedHamiltonian`).
* Remark 2.1 (`transformedHamiltonian_growth_bound`, lines 288–298).
* Proposition 2.1 (`\label{thm1}`, `proposition_2_1_viscosity_equiv`, lines 302–385).
* Boundary smallness `\eqref{2.1010}`–`\eqref{2.1111}` (`boundary_vanishing_grad_cutoff`,
  `boundary_smallness_estimates`, lines 406–429).

## Formalization Notes

* In `\eqref{chi}` (`main.tex` line 247 of `arXiv:2206.09824v1`), the strict condition
  $\chi_\delta(\mathbf{x}) \in (\delta, c)$ on all of $\Omega \setminus G$ is impossible for any
  continuous function whenever $\emptyset \ne G \subsetneq \Omega = (-R, R)^d$, as proved in
  `not_exists_strict_cutoff_on_proper_subdomain`: along a line segment inside the convex cube
  $\Omega$ joining $\mathbf{x}_1 \in G$ ($\chi_\delta(\mathbf{x}_1) > c$) to
  $\mathbf{x}_2 \in \Omega \setminus G$ ($\chi_\delta(\mathbf{x}_2) < c$), the Intermediate Value
  Theorem yields $\mathbf{z} \in \Omega$ with $\chi_\delta(\mathbf{z}) = c$. In `IsDomainCutoff`,
  this is repaired sharply to $\chi_\delta(\mathbf{x}) \in (\delta, c]$ on $\Omega \setminus G$
  and $\chi_\delta(\mathbf{x}) \in (\delta, c)$ on $\Omega \setminus \overline{G}$, witnessed on
  every nonempty concentric cube $G = (-r_0, r_0)^d$ ($0 < r_0 < R$) by
  `isDomainCutoff_explicitDomainCutoff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology Viscosity
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Hypercube Domain and Smooth Cutoff Functions -/

section HypercubeAndCutoff

variable {d : ℕ}

/-- Open hypercube domain $\Omega = (-R, R)^d \subset \mathbb{R}^d$. -/
@[expose]
def hypercubeDomain (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i| < R}

theorem hypercubeDomain_def (R : ℝ) :
    hypercubeDomain (d := d) R = {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < R} := rfl

@[simp, grind =]
theorem mem_hypercubeDomain_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercubeDomain R ↔ ∀ i, |x i| < R := Iff.rfl

/-- The hypercube domain `hypercubeDomain R` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_hypercubeDomain (R : ℝ) : IsOpen (hypercubeDomain (d := d) R) := by
  have heq : hypercubeDomain (d := d) R =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| < R} := by
    ext x
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
  exact continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous

/-- Monotonicity of `hypercubeDomain R` with respect to `R`. -/
theorem hypercubeDomain_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    hypercubeDomain (d := d) R₁ ⊆ hypercubeDomain R₂ := fun _ hx i ↦
  lt_of_lt_of_le (hx i) hR

/-- For `0 < r₀`, the open hypercube `hypercubeDomain r₀` is nonempty. -/
theorem hypercubeDomain_nonempty {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (hypercubeDomain (d := d) r₀).Nonempty :=
  ⟨0, fun _ ↦ by simp [hr₀]⟩

private lemma isClosed_closedHypercube (r₀ : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ r₀} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ r₀} =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ r₀} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous

private lemma closure_hypercubeDomain_subset_closedHypercube (r₀ : ℝ) :
    closure (hypercubeDomain (d := d) r₀) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ r₀} :=
  (isClosed_closedHypercube r₀).closure_subset_iff.mpr fun _ hx i ↦ (hx i).le

/-- The closure of `hypercubeDomain r₀` is contained in `hypercubeDomain R` when `r₀ < R`. -/
theorem closure_hypercubeDomain_subset {r₀ R : ℝ} (hr : r₀ < R) :
    closure (hypercubeDomain (d := d) r₀) ⊆ hypercubeDomain R := fun _ hx i ↦
  lt_of_le_of_lt (closure_hypercubeDomain_subset_closedHypercube r₀ hx i) hr

/-- For `1 ≤ d` and `0 ≤ r₀ < R`, the strict exterior annulus
`hypercubeDomain R \ closure (hypercubeDomain r₀)` is nonempty. -/
theorem hypercubeDomain_diff_closure_nonempty (hd : 1 ≤ d) {r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    (hypercubeDomain (d := d) R \ closure (hypercubeDomain r₀)).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨((r₀ + R) / 2) • EuclideanSpace.single i₀ (1 : ℝ), fun i ↦ ?_, fun hcl ↦ ?_⟩
  · simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_zero]; linarith
  · have hle := closure_hypercubeDomain_subset_closedHypercube r₀ hcl i₀
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
      mul_one, abs_of_pos (by linarith : 0 < (r₀ + R) / 2)] at hle
    linarith

/-- For `1 ≤ d` and `0 ≤ r₀ < R`, the annular complement
`hypercubeDomain R \ hypercubeDomain r₀` is nonempty. -/
theorem hypercubeDomain_diff_nonempty (hd : 1 ≤ d) {r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    (hypercubeDomain (d := d) R \ hypercubeDomain r₀).Nonempty :=
  (hypercubeDomain_diff_closure_nonempty hd hr₀ hR).mono
    (Set.sdiff_subset_sdiff_right subset_closure)

/-- No continuous function on `EuclideanSpace ℝ (Fin d)` can simultaneously exceed `c` on a
nonempty subset `G ⊆ hypercubeDomain R` and lie strictly in `(δ, c)` throughout a nonempty
complement `hypercubeDomain R \ G`. -/
theorem not_exists_strict_cutoff_on_proper_subdomain
    {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    (hG_sub : G ⊆ hypercubeDomain R) (hG_ne : G.Nonempty)
    (hdiff_ne : (hypercubeDomain R \ G).Nonempty) :
    ¬ ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous χ ∧ (∀ x ∈ G, c < χ x) ∧
        (∀ x ∈ hypercubeDomain R \ G, χ x ∈ Set.Ioo δ c) := by
  rintro ⟨χ, hχ_cont, hG_gt, hdiff_mem⟩
  obtain ⟨x₁, hx₁G⟩ := hG_ne
  obtain ⟨x₂, hx₂Ω, hx₂G⟩ := hdiff_ne
  have hx₁Ω : x₁ ∈ hypercubeDomain R := hG_sub hx₁G
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x₁ + t • x₂
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ hypercubeDomain R := by
    intro t ⟨ht0, ht1⟩ i
    have htri : |((1 - t) • x₁ + t • x₂) i| ≤ (1 - t) * |x₁ i| + t * |x₂ i| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |(1 - t) * x₁ i + t * x₂ i|
          ≤ |(1 - t) * x₁ i| + |t * x₂ i| := abs_add_le _ _
        _ = (1 - t) * |x₁ i| + t * |x₂ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    have hx₁i : |x₁ i| < R := hx₁Ω i
    have hx₂i : |x₂ i| < R := hx₂Ω i
    by_cases ht_eq : t = 0
    · subst ht_eq; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      nlinarith
  have hf_cont : ContinuousOn (fun t ↦ χ (γ t)) (Set.Icc 0 1) :=
    (hχ_cont.comp hγ_cont).continuousOn
  have h0 : γ 0 = x₁ := by simp [γ]
  have h1 : γ 1 = x₂ := by simp [γ]
  have hc_lt : c < χ (γ 0) := by rw [h0]; exact hG_gt x₁ hx₁G
  have hlt_c : χ (γ 1) < c := by rw [h1]; exact (hdiff_mem x₂ ⟨hx₂Ω, hx₂G⟩).2
  have hc_mem : c ∈ (fun t ↦ χ (γ t)) '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one hf_cont ⟨hlt_c.le, hc_lt.le⟩
  obtain ⟨t, ht_Icc, hχt⟩ := hc_mem
  by_cases htG : γ t ∈ G
  · exact absurd (hG_gt (γ t) htG) (by linarith)
  · exact absurd (hdiff_mem (γ t) ⟨hγ_mem t ht_Icc, htG⟩).2 (by linarith)

/-- Smooth domain cutoff predicate: $\chi \in C^\infty(\mathbb{R}^d)$ with $0 < R$ and
$0 < \delta < c$ satisfies $G \subseteq \Omega = (-R, R)^d$, $\chi(\mathbf{x}) > c$ on $G$,
$\chi(\mathbf{x}) \in (\delta, c]$ on $\Omega \setminus G$,
$\chi(\mathbf{x}) \in (\delta, c)$ on $\Omega \setminus \overline{G}$, and
$\chi(\mathbf{x}) = \delta$ on $\mathbb{R}^d \setminus \Omega$. -/
@[expose]
def IsDomainCutoff (G : Set (EuclideanSpace ℝ (Fin d))) (R δ c : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < R ∧ 0 < δ ∧ δ < c ∧ G ⊆ hypercubeDomain R ∧ ContDiff ℝ ∞ χ ∧
    (∀ x ∈ G, c < χ x) ∧
    (∀ x ∈ hypercubeDomain R \ G, χ x ∈ Set.Ioc δ c) ∧
    (∀ x ∈ hypercubeDomain R \ closure G, χ x ∈ Set.Ioo δ c) ∧
    (∀ x ∈ (hypercubeDomain R)ᶜ, χ x = δ)

theorem isDomainCutoff_def (G : Set (EuclideanSpace ℝ (Fin d))) (R δ c : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDomainCutoff G R δ c χ =
      (0 < R ∧ 0 < δ ∧ δ < c ∧ G ⊆ hypercubeDomain R ∧ ContDiff ℝ ∞ χ ∧
        (∀ x ∈ G, c < χ x) ∧
        (∀ x ∈ hypercubeDomain R \ G, χ x ∈ Set.Ioc δ c) ∧
        (∀ x ∈ hypercubeDomain R \ closure G, χ x ∈ Set.Ioo δ c) ∧
        (∀ x ∈ (hypercubeDomain R)ᶜ, χ x = δ)) := rfl

@[simp]
theorem isDomainCutoff_iff {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDomainCutoff G R δ c χ ↔
      0 < R ∧ 0 < δ ∧ δ < c ∧ G ⊆ hypercubeDomain R ∧ ContDiff ℝ ∞ χ ∧
        (∀ x ∈ G, c < χ x) ∧
        (∀ x ∈ hypercubeDomain R \ G, χ x ∈ Set.Ioc δ c) ∧
        (∀ x ∈ hypercubeDomain R \ closure G, χ x ∈ Set.Ioo δ c) ∧
        (∀ x ∈ (hypercubeDomain R)ᶜ, χ x = δ) := Iff.rfl

/-- Strict positivity of a smooth domain cutoff function everywhere on $\mathbb{R}^d$. -/
theorem IsDomainCutoff.pos {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsDomainCutoff G R δ c χ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < χ x := by
  obtain ⟨_, hδ, hδc, _, _, hG, hΩG, _, hout⟩ := hχ
  by_cases hxG : x ∈ G
  · exact lt_trans (lt_trans hδ hδc) (hG x hxG)
  · by_cases hxΩ : x ∈ hypercubeDomain R
    · exact lt_trans hδ (hΩG x ⟨hxΩ, hxG⟩).1
    · rw [hout x hxΩ]
      exact hδ

/-- Lower bound $\delta \le \chi(\mathbf{x})$ everywhere on $\mathbb{R}^d$. -/
theorem IsDomainCutoff.ge_delta {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsDomainCutoff G R δ c χ)
    (x : EuclideanSpace ℝ (Fin d)) : δ ≤ χ x := by
  obtain ⟨_, _, hδc, _, _, hG, hΩG, _, hout⟩ := hχ
  by_cases hxG : x ∈ G
  · exact le_of_lt (lt_trans hδc (hG x hxG))
  · by_cases hxΩ : x ∈ hypercubeDomain R
    · exact le_of_lt (hΩG x ⟨hxΩ, hxG⟩).1
    · rw [hout x hxΩ]

/-- Smooth hypercube bump profile built from `Real.smoothTransition` on concentric hypercubes
`hypercubeDomain r₀` and `hypercubeDomain R`:
$\prod_{i=1}^d \bigl(1 - \psi((x_i^2 - r_0^2)/(R^2 - r_0^2))\bigr)$. -/
def hypercubeBumpProfile (r₀ R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (1 - Real.smoothTransition ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)))

/-- Two-stage smooth domain cutoff function built from concentric `hypercubeBumpProfile` factors,
exceeding `c` on `hypercubeDomain r₀`, taking values in `(δ, c]` on
`hypercubeDomain R \ hypercubeDomain r₀` and strictly in `(δ, c)` on
`hypercubeDomain R \ closure (hypercubeDomain r₀)`, and equal to `δ` outside
`hypercubeDomain R`. -/
def explicitDomainCutoff (r₀ R δ c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ + (c - δ) * hypercubeBumpProfile r₀ R x +
    (c - δ) * hypercubeBumpProfile 0 r₀ x

private lemma contDiff_hypercubeBumpProfile (r₀ R : ℝ) :
    ContDiff ℝ ∞ (hypercubeBumpProfile (d := d) r₀ R) := by
  have heq : hypercubeBumpProfile (d := d) r₀ R =
      ∏ i : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦
        1 - Real.smoothTransition ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)) := by
    ext x
    simp [hypercubeBumpProfile]
  rw [heq]
  refine Finset.prod_induction
    (fun i : Fin d ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
      1 - Real.smoothTransition ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)))
    (fun g ↦ ContDiff ℝ ∞ g) (fun _ _ hg hh ↦ hg.mul hh) contDiff_const fun i _ ↦ ?_
  have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff
  have harg : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)) :=
    ((hcoord.pow 2).sub contDiff_const).div_const (R ^ 2 - r₀ ^ 2)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp harg)

private lemma hypercubeBumpProfile_le_one (r₀ R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hypercubeBumpProfile r₀ R x ≤ 1 := by
  unfold hypercubeBumpProfile
  refine (Finset.prod_induction _ (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ?_).2
  refine ⟨?_, ?_⟩
  · linarith [Real.smoothTransition.le_one ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))]
  · linarith [Real.smoothTransition.nonneg ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))]

private lemma hypercubeBumpProfile_eq_one_of_mem {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeDomain r₀) :
    hypercubeBumpProfile r₀ R x = 1 := by
  unfold hypercubeBumpProfile
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hsq : x i ^ 2 < r₀ ^ 2 := by
    have hxi : |x i| < r₀ := hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  have hden : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
  have hle : (x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

private lemma hypercubeBumpProfile_pos_of_mem {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeDomain R) :
    0 < hypercubeBumpProfile r₀ R x := by
  unfold hypercubeBumpProfile
  refine Finset.prod_pos fun i _ ↦ ?_
  have hsq : x i ^ 2 < R ^ 2 := by
    have hxi : |x i| < R := hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  have hden : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
  have hlt : (x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  linarith [Real.smoothTransition.lt_one_of_lt_one hlt]

private lemma hypercubeBumpProfile_lt_one_of_not_mem_closure {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R)
    {x : EuclideanSpace ℝ (Fin d)} (hxcl : x ∉ closure (hypercubeDomain r₀)) :
    hypercubeBumpProfile r₀ R x < 1 := by
  have hex : ∃ i : Fin d, r₀ < |x i| := by
    by_contra! hall
    apply hxcl
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < min (ε / (↑d + 1)) (r₀ / 2) :=
      lt_min (div_pos hε (by positivity)) (half_pos hr₀)
    set t : ℝ := 1 - min (ε / (↑d + 1)) (r₀ / 2) / r₀
    have ht_pos : 0 < t := by
      dsimp [t]
      have hlt : min (ε / (↑d + 1)) (r₀ / 2) / r₀ < 1 :=
        (div_lt_one hr₀).mpr (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀))
      linarith
    have ht_lt : t < 1 := by
      dsimp [t]
      have hpos : 0 < min (ε / (↑d + 1)) (r₀ / 2) / r₀ := div_pos hε' hr₀
      linarith
    refine ⟨t • x, fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
      calc t * |x i| ≤ t * r₀ := mul_le_mul_of_nonneg_left (hall i) ht_pos.le
        _ < 1 * r₀ := mul_lt_mul_of_pos_right ht_lt hr₀
        _ = r₀ := one_mul r₀
    · rw [dist_eq_norm]
      have hsub : x - t • x = (1 - t) • x := by
        ext i; simp [sub_mul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hdecomp : x = ∑ i : Fin d, EuclideanSpace.single i (x i) := by
        ext j
        simp [Pi.single_apply]
      have hnorm_x : ‖x‖ ≤ (↑d : ℝ) * r₀ := by
        calc ‖x‖ = ‖∑ i : Fin d, EuclideanSpace.single i (x i)‖ := by rw [← hdecomp]
          _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, |x i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_eq]
              simp [Real.sqrt_sq_eq_abs]
          _ ≤ ∑ _i : Fin d, r₀ := Finset.sum_le_sum fun i _ ↦ hall i
          _ = (↑d : ℝ) * r₀ := by simp
      have h1t : (1 - t) * r₀ = min (ε / (↑d + 1)) (r₀ / 2) := by
        dsimp [t]; field_simp [hr₀.ne']; ring
      calc (1 - t) * ‖x‖ ≤ (1 - t) * ((↑d : ℝ) * r₀) :=
            mul_le_mul_of_nonneg_left hnorm_x (by linarith)
        _ = (↑d : ℝ) * ((1 - t) * r₀) := by ring
        _ = (↑d : ℝ) * min (ε / (↑d + 1)) (r₀ / 2) := by rw [h1t]
        _ ≤ (↑d : ℝ) * (ε / (↑d + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg d)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨i₀, hi₀⟩ := hex
  unfold hypercubeBumpProfile
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀_nonneg : 0 ≤ 1 - Real.smoothTransition ((x i₀ ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)) := by
    linarith [Real.smoothTransition.le_one ((x i₀ ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))]
  have hi₀_lt : 1 - Real.smoothTransition ((x i₀ ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2)) < 1 := by
    have hsq : r₀ ^ 2 < x i₀ ^ 2 := by
      nlinarith [abs_nonneg (x i₀), sq_abs (x i₀)]
    have hden : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
    have hpos : 0 < (x i₀ ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2) :=
      div_pos (by linarith) hden
    linarith [Real.smoothTransition.pos_of_pos hpos]
  have hrest_le :
      ∏ i ∈ Finset.univ.erase i₀,
        (1 - Real.smoothTransition ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))) ≤ 1 := by
    refine (Finset.prod_induction _ (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
      (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ?_).2
    refine ⟨?_, ?_⟩
    · linarith [Real.smoothTransition.le_one ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))]
    · linarith [Real.smoothTransition.nonneg ((x i ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2))]
  nlinarith

private lemma hypercubeBumpProfile_eq_zero_of_not_mem {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ hypercubeDomain R) :
    hypercubeBumpProfile r₀ R x = 0 := by
  simp only [mem_hypercubeDomain_iff, not_forall, not_lt] at hx
  obtain ⟨i₀, hi₀⟩ := hx
  unfold hypercubeBumpProfile
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  have hsq : R ^ 2 ≤ x i₀ ^ 2 := by
    nlinarith [abs_nonneg (x i₀), sq_abs (x i₀)]
  have hden : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
  have hge : 1 ≤ (x i₀ ^ 2 - r₀ ^ 2) / (R ^ 2 - r₀ ^ 2) :=
    (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Smoothness of `explicitDomainCutoff`. -/
theorem contDiff_explicitDomainCutoff (r₀ R δ c : ℝ) :
    ContDiff ℝ ∞ (explicitDomainCutoff (d := d) r₀ R δ c) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_hypercubeBumpProfile r₀ R))).add
    (contDiff_const.mul (contDiff_hypercubeBumpProfile 0 r₀))

/-- On `hypercubeDomain r₀`, `explicitDomainCutoff r₀ R δ c` strictly exceeds `c`. -/
theorem explicitDomainCutoff_gt_on_inner {r₀ R δ c : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hδc : δ < c) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeDomain r₀) :
    c < explicitDomainCutoff r₀ R δ c x := by
  unfold explicitDomainCutoff
  rw [hypercubeBumpProfile_eq_one_of_mem hr₀.le hR hx]
  have hpos := hypercubeBumpProfile_pos_of_mem le_rfl hr₀ hx
  nlinarith

/-- On `hypercubeDomain R \ hypercubeDomain r₀`, `explicitDomainCutoff r₀ R δ c` lies in
`(δ, c]`. -/
theorem explicitDomainCutoff_mem_Ioc_on_annulus {r₀ R δ c : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hδc : δ < c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ hypercubeDomain R \ hypercubeDomain r₀) :
    explicitDomainCutoff r₀ R δ c x ∈ Set.Ioc δ c := by
  unfold explicitDomainCutoff
  rw [hypercubeBumpProfile_eq_zero_of_not_mem le_rfl hr₀ hx.2]
  have hpos := hypercubeBumpProfile_pos_of_mem hr₀.le hR hx.1
  have hle := hypercubeBumpProfile_le_one r₀ R x
  exact ⟨by nlinarith, by nlinarith⟩

/-- On the strict exterior annulus `hypercubeDomain R \ closure (hypercubeDomain r₀)`,
`explicitDomainCutoff r₀ R δ c` lies strictly in `(δ, c)`. -/
theorem explicitDomainCutoff_mem_Ioo_exterior {r₀ R δ c : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hδc : δ < c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ hypercubeDomain R \ closure (hypercubeDomain r₀)) :
    explicitDomainCutoff r₀ R δ c x ∈ Set.Ioo δ c := by
  unfold explicitDomainCutoff
  have hx_not_r₀ : x ∉ hypercubeDomain r₀ := fun h ↦ hx.2 (subset_closure h)
  rw [hypercubeBumpProfile_eq_zero_of_not_mem le_rfl hr₀ hx_not_r₀]
  have hpos := hypercubeBumpProfile_pos_of_mem hr₀.le hR hx.1
  have hlt := hypercubeBumpProfile_lt_one_of_not_mem_closure hr₀ hR hx.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Outside `hypercubeDomain R`, `explicitDomainCutoff r₀ R δ c` equals `δ`. -/
theorem explicitDomainCutoff_eq_delta_outside {r₀ R δ c : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (hypercubeDomain R)ᶜ) :
    explicitDomainCutoff r₀ R δ c x = δ := by
  unfold explicitDomainCutoff
  have hx_not_r₀ : x ∉ hypercubeDomain r₀ := fun h ↦ hx (hypercubeDomain_mono hR.le h)
  rw [hypercubeBumpProfile_eq_zero_of_not_mem hr₀.le hR hx,
    hypercubeBumpProfile_eq_zero_of_not_mem le_rfl hr₀ hx_not_r₀]
  ring

/-- Nonempty concentric-cube cutoff witness: for `0 < r₀ < R` and `0 < δ < c`,
`explicitDomainCutoff r₀ R δ c` satisfies `IsDomainCutoff (hypercubeDomain r₀) R δ c`. -/
theorem isDomainCutoff_explicitDomainCutoff {r₀ R δ c : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hδ : 0 < δ) (hδc : δ < c) :
    IsDomainCutoff (hypercubeDomain (d := d) r₀) R δ c
      (explicitDomainCutoff r₀ R δ c) :=
  ⟨lt_trans hr₀ hR, hδ, hδc, hypercubeDomain_mono hR.le,
    contDiff_explicitDomainCutoff r₀ R δ c,
    fun _ hx ↦ explicitDomainCutoff_gt_on_inner hr₀ hR hδc hx,
    fun _ hx ↦ explicitDomainCutoff_mem_Ioc_on_annulus hr₀ hR hδc hx,
    fun _ hx ↦ explicitDomainCutoff_mem_Ioo_exterior hr₀ hR hδc hx,
    fun _ hx ↦ explicitDomainCutoff_eq_delta_outside hr₀ hR hx⟩

end HypercubeAndCutoff

/-! ### Change of Variable and Transformed Hamilton–Jacobi Operator -/

section TransformedEquation

variable {d : ℕ}

/-- Scaled dependent variable $v(\mathbf{x}) = \chi(\mathbf{x}) u(\mathbf{x})$. -/
@[expose]
def scaledVar (χ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χ x * u x

theorem scaledVar_def (χ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledVar χ u = fun x ↦ χ x * u x := rfl

@[simp, grind =]
theorem scaledVar_apply (χ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledVar χ u x = χ x * u x := rfl

/-- Transformed stationary Hamilton–Jacobi operator under $v = \chi u$:
$$F(\mathbf{x}, s, \mathbf{p}) = \chi(\mathbf{x})^{2k}\Bigl[\lambda \frac{s}{\chi(\mathbf{x})} +
H\Bigl(\mathbf{x},
\frac{\chi(\mathbf{x})\mathbf{p} - s\nabla\chi(\mathbf{x})}{\chi(\mathbf{x})^2}\Bigr)\Bigr].$$ -/
@[expose]
def transformedHamiltonian (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam k : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (χ z.1) ^ (2 * k) *
    (lam * (z.2.1 / χ z.1) +
      H (z.1, ((χ z.1) ^ 2)⁻¹ • (χ z.1 • z.2.2 - z.2.1 • gradient χ z.1)))

theorem transformedHamiltonian_def
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam k : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ) :
    transformedHamiltonian H lam k χ = fun z ↦
      (χ z.1) ^ (2 * k) *
        (lam * (z.2.1 / χ z.1) +
          H (z.1, ((χ z.1) ^ 2)⁻¹ • (χ z.1 • z.2.2 - z.2.1 • gradient χ z.1))) := rfl

@[simp, grind =]
theorem transformedHamiltonian_apply
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam k : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    transformedHamiltonian H lam k χ (x, s, p) =
      (χ x) ^ (2 * k) *
        (lam * (s / χ x) +
          H (x, ((χ x) ^ 2)⁻¹ • (χ x • p - s • gradient χ x))) := rfl

/-- Identification of `transformedHamiltonian H lam k χ` with
`Viscosity.mulTransformHamiltonian (fun x ↦ (χ x) ^ (2 * k)) χ (stationaryHJOperator lam H)`. -/
theorem transformedHamiltonian_eq_mulTransformHamiltonian
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam k : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ) :
    transformedHamiltonian H lam k χ =
      mulTransformHamiltonian (fun x ↦ (χ x) ^ (2 * k)) χ (stationaryHJOperator lam H) := by
  rw [transformedHamiltonian_def, mulTransformHamiltonian_def]
  rfl

/-- Under `HasPolynomialGrowth C k H` and `0 < χ x`, the prefactor `χ(x)^{2k}` cancels the
$\chi(\mathbf{x})^{-2k}$ denominator growth:
$$|\chi(\mathbf{x})^{2k} H(\mathbf{x}, \chi(\mathbf{x})^{-2}(\chi(\mathbf{x})\mathbf{p} -
s\nabla\chi(\mathbf{x})))| \le C \|\chi(\mathbf{x})\mathbf{p} - s\nabla\chi(\mathbf{x})\|^k.$$ -/
theorem transformedHamiltonian_growth_bound
    {C k : ℝ} {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPolynomialGrowth C k H) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hχ_pos : 0 < χ x)
    (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    |(χ x) ^ (2 * k) * H (x, ((χ x) ^ 2)⁻¹ • (χ x • p - s • gradient χ x))| ≤
      C * ‖χ x • p - s • gradient χ x‖ ^ k := by
  obtain ⟨_, _, hgrowth⟩ := hH
  have hpow_pos : 0 < (χ x) ^ (2 * k) := Real.rpow_pos_of_pos hχ_pos (2 * k)
  rw [abs_mul, abs_of_pos hpow_pos]
  set q : EuclideanSpace ℝ (Fin d) :=
    ((χ x) ^ 2)⁻¹ • (χ x • p - s • gradient χ x)
  have hnorm_q : ‖q‖ = ((χ x) ^ 2)⁻¹ * ‖χ x • p - s • gradient χ x‖ := by
    dsimp [q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (χ x)))]
  have hcancel : (χ x) ^ (2 * k) * (((χ x) ^ 2)⁻¹) ^ k = 1 := by
    have hsq_pos : 0 < (χ x) ^ 2 := sq_pos_of_pos hχ_pos
    rw [Real.inv_rpow hsq_pos.le, ← Real.rpow_natCast (χ x) 2,
      ← Real.rpow_mul hχ_pos.le, ← Real.rpow_neg hχ_pos.le, ← Real.rpow_add hχ_pos]
    have hexp : 2 * k + -((2 : ℕ) * k) = 0 := by push_cast; ring
    rw [hexp, Real.rpow_zero]
  calc (χ x) ^ (2 * k) * |H (x, q)|
      ≤ (χ x) ^ (2 * k) * (C * ‖q‖ ^ k) :=
        mul_le_mul_of_nonneg_left (hgrowth x q) hpow_pos.le
    _ = (χ x) ^ (2 * k) * (C * ((((χ x) ^ 2)⁻¹) ^ k * ‖χ x • p - s • gradient χ x‖ ^ k)) := by
        rw [hnorm_q, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg (χ x))) (norm_nonneg _)]
    _ = C * ((χ x) ^ (2 * k) * (((χ x) ^ 2)⁻¹) ^ k) * ‖χ x • p - s • gradient χ x‖ ^ k := by
        ring
    _ = C * ‖χ x • p - s • gradient χ x‖ ^ k := by
        rw [hcancel, mul_one]

/-- If `H` is of class $C^2$ and `χ` is smooth and strictly positive everywhere, then
`transformedHamiltonian H lam k χ` is of class $C^2$. -/
theorem contDiff_transformedHamiltonian
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 2 H) (lam k : ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_pos : ∀ x, 0 < χ x) :
    ContDiff ℝ 2 (transformedHamiltonian H lam k χ) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hgrad_cd : ContDiff ℝ ∞ (gradient χ) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ χ) := contDiff_succ_iff_fderiv.mp hχ |>.2.2
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hfd
  have hgrad2 : ContDiff ℝ 2 (gradient χ) := hgrad_cd.of_le (by simp)
  have hx_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1) :=
    contDiff_fst
  have hs_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hχx_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ χ z.1) :=
    hχ2.comp hx_cd
  have hχpow_base : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (χ x) ^ (2 * k)) :=
    hχ2.rpow_const_of_ne fun x ↦ (hχ_pos x).ne'
  have hχpow_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ (χ z.1) ^ (2 * k)) :=
    hχpow_base.comp hx_cd
  have hχinv2_cd : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦ ((χ z.1) ^ 2)⁻¹) :=
    ((hχ2.pow 2).inv fun x ↦ pow_ne_zero 2 (hχ_pos x).ne').comp hx_cd
  have hterm1 : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        lam * (z.2.1 / χ z.1)) :=
    contDiff_const.mul (hs_cd.div hχx_cd fun z ↦ (hχ_pos z.1).ne')
  have hvec : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        ((χ z.1) ^ 2)⁻¹ • (χ z.1 • z.2.2 - z.2.1 • gradient χ z.1)) :=
    hχinv2_cd.smul ((hχx_cd.smul hp_cd).sub (hs_cd.smul (hgrad2.comp hx_cd)))
  exact hχpow_cd.mul (hterm1.add (hH.comp (hx_cd.prodMk hvec)))

/-- For `χ ∈ C^1(ℝ^d)` with `χ > 0` everywhere, `u` is a viscosity subsolution of
`stationaryHJOperator lam H` if and only if `v = scaledVar χ u` is a viscosity subsolution of
`transformedHamiltonian H lam k χ`. -/
theorem proposition_2_1_subsolution_equiv
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {lam k : ℝ} {χ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) :
    IsPaperViscositySubsolution (stationaryHJOperator lam H) u ↔
      IsPaperViscositySubsolution (transformedHamiltonian H lam k χ) (scaledVar χ u) := by
  rw [isPaperViscositySubsolution_iff_strictGlobal, isPaperViscositySubsolution_iff_strictGlobal,
    transformedHamiltonian_eq_mulTransformHamiltonian, scaledVar_def]
  exact isStrictGlobalFirstOrderSubsolution_iff_mulTransformHamiltonian hχ hχ_pos
    fun x ↦ Real.rpow_pos_of_pos (hχ_pos x) (2 * k)

/-- For `χ ∈ C^1(ℝ^d)` with `χ > 0` everywhere, `u` is a viscosity supersolution of
`stationaryHJOperator lam H` if and only if `v = scaledVar χ u` is a viscosity supersolution of
`transformedHamiltonian H lam k χ`. -/
theorem proposition_2_1_supersolution_equiv
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {lam k : ℝ} {χ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) :
    IsPaperViscositySupersolution (stationaryHJOperator lam H) u ↔
      IsPaperViscositySupersolution (transformedHamiltonian H lam k χ)
        (scaledVar χ u) := by
  rw [isPaperViscositySupersolution_iff_strictGlobal,
    isPaperViscositySupersolution_iff_strictGlobal,
    transformedHamiltonian_eq_mulTransformHamiltonian, scaledVar_def]
  exact isStrictGlobalFirstOrderSupersolution_iff_mulTransformHamiltonian hχ hχ_pos
    fun x ↦ Real.rpow_pos_of_pos (hχ_pos x) (2 * k)

/-- For `χ ∈ C^1(ℝ^d)` with `χ > 0` everywhere, $u$ is a viscosity solution of
`stationaryHJOperator lam H` if and only if $v = \chi u$ is a viscosity solution of
`transformedHamiltonian H lam k χ`. -/
theorem proposition_2_1_viscosity_equiv
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {lam k : ℝ} {χ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) :
    IsPaperViscositySolution (stationaryHJOperator lam H) u ↔
      IsPaperViscositySolution (transformedHamiltonian H lam k χ) (scaledVar χ u) := by
  rw [isPaperViscositySolution_iff_strictGlobal, isPaperViscositySolution_iff_strictGlobal,
    transformedHamiltonian_eq_mulTransformHamiltonian, scaledVar_def]
  exact isStrictGlobalFirstOrderSolution_iff_mulTransformHamiltonian hχ hχ_pos
    fun x ↦ Real.rpow_pos_of_pos (hχ_pos x) (2 * k)

end TransformedEquation

/-! ### Boundary Smallness Estimates on the Hypercube Frontier -/

section BoundaryEstimates

variable {d : ℕ}

private lemma gradient_mul_at {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = f x • gradient g x + g x • gradient f x := by
  have hfd : HasFDerivAt (fun y ↦ f y * g y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (f x • gradient g x + g x • gradient f x)) x := by
    refine (hf.hasFDerivAt.smul hg.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ← toDual_gradient, toDual_apply_apply, map_add, map_smul, smul_eq_mul]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- On the topological boundary $\partial \Omega$ of $\Omega = (-R, R)^d$, any smooth domain
cutoff `χ` satisfies $\chi(\mathbf{x}) = \delta$ and $\nabla \chi(\mathbf{x}) = 0$. -/
theorem boundary_vanishing_grad_cutoff
    {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsDomainCutoff G R δ c χ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (hypercubeDomain R)) :
    χ x = δ ∧ gradient χ x = 0 := by
  obtain ⟨_, _, _, _, hχ_cd, _, _, _, hout⟩ := hχ
  have hopen : IsOpen (hypercubeDomain (d := d) R) := isOpen_hypercubeDomain R
  rw [hopen.frontier_eq] at hx
  obtain ⟨_, hx_not_mem⟩ := hx
  have hχx : χ x = δ := hout x hx_not_mem
  refine ⟨hχx, ?_⟩
  simp only [mem_hypercubeDomain_iff, not_forall, not_lt] at hx_not_mem
  obtain ⟨i₀, hi₀⟩ := hx_not_mem
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | R < |y i₀|}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i₀).continuous)
  have hχ_const_U : ∀ y ∈ U, χ y = δ := fun y hy ↦
    hout y fun hyΩ ↦ not_lt_of_ge hy.le (hyΩ i₀)
  have hgrad_U : ∀ y ∈ U, gradient χ y = 0 := fun y hy ↦ by
    have hev : χ =ᶠ[𝓝 y] fun _ ↦ δ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hy) hχ_const_U
    rw [hev.gradient_eq]
    simp [gradient]
  let sgn : ℝ := if 0 ≤ x i₀ then 1 else -1
  let seq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ x + (((n : ℝ) + 1)⁻¹ * sgn) • EuclideanSpace.single i₀ (1 : ℝ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ U := fun n ↦ by
    dsimp [U, seq, sgn]
    simp only [Pi.single_apply, ↓reduceIte, mul_one]
    have hpos_step : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    split_ifs with hxi
    · rw [abs_of_nonneg hxi] at hi₀
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hxi
      rw [abs_of_neg hxi] at hi₀
      rw [abs_of_neg (by linarith)]
      linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    have h0 : Tendsto
        (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ * sgn) • EuclideanSpace.single i₀ (1 : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * sgn) atTop (𝓝 (0 * sgn)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const sgn
      rw [zero_mul] at h1
      simpa using h1.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
    simpa [seq] using tendsto_const_nhds.add h0
  have hgrad_cont : Continuous (gradient χ) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ χ) := contDiff_succ_iff_fderiv.mp hχ_cd |>.2.2
    exact
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hfd).continuous
  refine tendsto_nhds_unique (hgrad_cont.continuousAt.tendsto.comp hseq_tendsto) ?_
  exact tendsto_const_nhds.congr'
    (Filter.Eventually.of_forall fun n ↦ (hgrad_U (seq n) (hseq_mem n)).symm)

/-- On the topological boundary $\partial \Omega$ of $\Omega = (-R, R)^d$, the scaled variable
$v = \chi u$ satisfies $|v(\mathbf{x})| = \delta |u(\mathbf{x})|$ and, whenever $u$ is
differentiable at $\mathbf{x}$, $\|\nabla v(\mathbf{x})\| = \delta \|\nabla u(\mathbf{x})\|$. -/
theorem boundary_smallness_estimates
    {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ u : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsDomainCutoff G R δ c χ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (hypercubeDomain R)) :
    |scaledVar χ u x| = δ * |u x| ∧
      (DifferentiableAt ℝ u x → ‖gradient (scaledVar χ u) x‖ = δ * ‖gradient u x‖) := by
  obtain ⟨hχx, hgradχ⟩ := boundary_vanishing_grad_cutoff hχ hx
  have hδ_pos : 0 < δ := hχ.2.1
  refine ⟨?_, fun hu ↦ ?_⟩
  · simp only [scaledVar_apply, hχx, abs_mul, abs_of_pos hδ_pos]
  · have hχ_diff : DifferentiableAt ℝ χ x :=
      hχ.2.2.2.2.1.differentiable (by simp) x
    have hgrad_v : gradient (scaledVar χ u) x = δ • gradient u x := by
      change gradient (fun y ↦ χ y * u y) x = δ • gradient u x
      rw [gradient_mul_at hχ_diff hu, hχx, hgradχ, smul_zero, add_zero]
    rw [hgrad_v, norm_smul, Real.norm_of_nonneg hδ_pos.le]

end BoundaryEstimates

end Papers.arxiv_2206_09824
