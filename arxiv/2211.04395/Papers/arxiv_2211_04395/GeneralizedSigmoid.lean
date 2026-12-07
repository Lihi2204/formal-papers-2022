module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v2), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Sigmoids, Negative Entropy, and Bregman Divergences

This module formalizes the scalar and vector generalized sigmoid calculus, Legendre-conjugate
generalized negative entropy, and induced Bregman divergences for `arXiv:2211.04395v2`:

1. **Generalized sigmoids and antiderivative potentials**:
   `IsGeneralizedSigmoid` ($\sigma : \mathbb{R} \to \mathbb{R}$ differentiable with
   $\sigma'(u) > 0$ for all $u \in \mathbb{R}$) and `IsSigmoidIntegral` ($\phi'(u) = \sigma(u)$),
   together with the canonical Fundamental-Theorem-of-Calculus potential
   `sigmoidIntegral σ u = ∫ t in (0 : ℝ)..u, σ t`, global strict convexity of $\phi$, and open
   convexity of `Set.range σ`.
2. **Generalized inverse sigmoid and negative entropy**:
   `invSigmoid σ` ($u(z) = \sigma^{-1}(z)$ on `Set.range σ`) and
   `genNegEntropy σ φ z = z * invSigmoid σ z - φ (invSigmoid σ z)`, its identification with the
   Legendre–Fenchel conjugate of $\phi$ on `Set.range σ`, first and second derivative identities
   $\psi'(z) = u(z)$ and $\psi''(z) = (\sigma'(u(z)))^{-1}$, and strict convexity on
   `Set.range σ`.
3. **Vector extensions and Bregman divergences**:
   `sigVec`, `invSigVec`, and `genNegEntropyVec` on `EuclideanSpace ℝ (Fin K)`, convexity of the
   vector negative entropy on $(\mathrm{range} \sigma)^K$, closed-form scalar and vector
   Bregman divergences via `bregmanDivergence`, nonnegativity, zero-characterization, and convexity
   in the first argument.

## Main declarations

- `Papers.arxiv_2211_04395.IsGeneralizedSigmoid`,
  `Papers.arxiv_2211_04395.IsSigmoidIntegral`,
  `Papers.arxiv_2211_04395.sigmoidIntegral`,
  `Papers.arxiv_2211_04395.invSigmoid`,
  `Papers.arxiv_2211_04395.genNegEntropy`.
- `Papers.arxiv_2211_04395.sigVec`,
  `Papers.arxiv_2211_04395.invSigVec`,
  `Papers.arxiv_2211_04395.genNegEntropyVec`.
- `Papers.arxiv_2211_04395.strictConvexOn_genNegEntropy`,
  `Papers.arxiv_2211_04395.convexOn_genNegEntropyVec`,
  `Papers.arxiv_2211_04395.strictConvexOn_genNegEntropyVec`,
  `Papers.arxiv_2211_04395.bregmanDiv_genNegEntropy_eq`,
  `Papers.arxiv_2211_04395.bregmanDiv_genNegEntropyVec_eq_sum`,
  `Papers.arxiv_2211_04395.convexOn_bregmanDiv_genNegEntropy`,
  `Papers.arxiv_2211_04395.convexOn_bregmanDiv_genNegEntropyVec`.

## Source correspondence

- `arXiv:2211.04395v2`, Section 3.3:
  - Definition 1: `IsGeneralizedSigmoid`, `sigVec`.
  - Definition 2: `IsSigmoidIntegral`, `sigmoidIntegral` (using the
    antiderivative $\phi'(u) = \sigma(u)$ rather than $\int_{-\infty}^u \sigma(t)\,dt$; see
    `README.md`, `## Formalization Notes`).
  - Definition 3: `invSigmoid`, `invSigVec`.
  - Definition 4: `genNegEntropy`, `genNegEntropyVec`.
  - Corollary 1: `strictConvexOn_genNegEntropy`,
    `convexOn_genNegEntropyVec`, `strictConvexOn_genNegEntropyVec`.
  - Definition 5: `bregmanDiv_genNegEntropy_eq`,
    `bregmanDiv_genNegEntropyVec_eq_sum`.
  - Corollary 2: `convexOn_bregmanDiv_genNegEntropy`,
    `strictConvexOn_bregmanDiv_genNegEntropy`, `convexOn_bregmanDiv_genNegEntropyVec`,
    `strictConvexOn_bregmanDiv_genNegEntropyVec`.

## Formalization notes

- Replaces the improper lower limit $-\infty$ in Definition 2 with the
  antiderivative condition $\phi'(u) = \sigma(u)$ so that bounded-away-from-zero and linear
  activations (such as $\tanh$ and $\mathrm{id}$) are covered without divergent integrals.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti (fenchelConjugate)
open scoped InnerProductSpace

namespace Papers.arxiv_2211_04395

/-! ### Generalized Sigmoids and Antiderivative Potentials -/

section SigmoidPotentials

/-- A scalar generalized sigmoid $\sigma : \mathbb{R} \to \mathbb{R}$: globally differentiable on
$\mathbb{R}$ with strictly positive derivative $\sigma'(u) > 0$ at every $u \in \mathbb{R}$. -/
def IsGeneralizedSigmoid (σ : ℝ → ℝ) : Prop :=
  Differentiable ℝ σ ∧ ∀ u : ℝ, 0 < deriv σ u

theorem isGeneralizedSigmoid_def (σ : ℝ → ℝ) :
    IsGeneralizedSigmoid σ ↔ Differentiable ℝ σ ∧ ∀ u : ℝ, 0 < deriv σ u :=
  Iff.rfl

@[simp, grind =]
theorem isGeneralizedSigmoid_iff {σ : ℝ → ℝ} :
    IsGeneralizedSigmoid σ ↔ Differentiable ℝ σ ∧ ∀ u : ℝ, 0 < deriv σ u :=
  Iff.rfl

/-- Antiderivative condition for a generalized sigmoid potential $\phi : \mathbb{R} \to \mathbb{R}$:
$\phi$ is differentiable everywhere on $\mathbb{R}$ with $\phi'(u) = \sigma(u)$. -/
def IsSigmoidIntegral (σ φ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, HasDerivAt φ (σ u) u

theorem isSigmoidIntegral_def (σ φ : ℝ → ℝ) :
    IsSigmoidIntegral σ φ ↔ ∀ u : ℝ, HasDerivAt φ (σ u) u :=
  Iff.rfl

@[simp, grind =]
theorem isSigmoidIntegral_iff {σ φ : ℝ → ℝ} :
    IsSigmoidIntegral σ φ ↔ ∀ u : ℝ, HasDerivAt φ (σ u) u :=
  Iff.rfl

/-- Canonical antiderivative potential $\phi(u) = \int_0^u \sigma(t)\,dt$ associated to a
generalized sigmoid $\sigma$. -/
noncomputable def sigmoidIntegral (σ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, σ t

theorem sigmoidIntegral_def (σ : ℝ → ℝ) (u : ℝ) :
    sigmoidIntegral σ u = ∫ t in (0 : ℝ)..u, σ t :=
  rfl

@[simp, grind =]
theorem sigmoidIntegral_zero (σ : ℝ → ℝ) : sigmoidIntegral σ 0 = 0 := by
  simp [sigmoidIntegral]

private lemma strictConvexOn_of_hasDerivAt_strictMono {s : Set ℝ} (hs : Convex ℝ s)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hmono : StrictMonoOn f' s) :
    StrictConvexOn ℝ s f := by
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt hs
    (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt)]
  intro x hx y hy hxy
  simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 : (x - y) * f' x - (x - y) * f' y = (f' x - f' y) * (x - y) := by ring
    rw [h1]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono hx hy hlt)) (sub_neg.mpr hlt)
  · have h1 : (x - y) * f' x - (x - y) * f' y = (f' x - f' y) * (x - y) := by ring
    rw [h1]
    exact mul_pos (sub_pos.mpr (hmono hy hx hgt)) (sub_pos.mpr hgt)

namespace IsGeneralizedSigmoid

/-- A generalized sigmoid is globally continuous. -/
theorem continuous {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) : Continuous σ :=
  hσ.1.continuous

/-- A generalized sigmoid has strictly positive derivative everywhere. -/
theorem deriv_pos {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) (u : ℝ) : 0 < deriv σ u :=
  hσ.2 u

/-- A generalized sigmoid is strictly increasing on $\mathbb{R}$. -/
theorem strictMono {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) : StrictMono σ :=
  strictMono_of_hasDerivAt_pos (fun u ↦ (hσ.1 u).hasDerivAt) hσ.2

/-- A generalized sigmoid is injective on $\mathbb{R}$. -/
theorem injective {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) : Function.Injective σ :=
  hσ.strictMono.injective

/-- The canonical integral `sigmoidIntegral σ` satisfies `IsSigmoidIntegral σ`. -/
theorem isSigmoidIntegral_sigmoidIntegral {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    IsSigmoidIntegral σ (sigmoidIntegral σ) := by
  intro u
  exact intervalIntegral.integral_hasDerivAt_right
    (hσ.continuous.intervalIntegrable 0 u)
    (hσ.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
    hσ.continuous.continuousAt

/-- Every generalized sigmoid admits an antiderivative potential $\phi$ with $\phi' = \sigma$. -/
theorem exists_isSigmoidIntegral {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    ∃ φ : ℝ → ℝ, IsSigmoidIntegral σ φ :=
  ⟨sigmoidIntegral σ, hσ.isSigmoidIntegral_sigmoidIntegral⟩

end IsGeneralizedSigmoid

namespace IsSigmoidIntegral

/-- An antiderivative potential $\phi$ of a generalized sigmoid is globally differentiable. -/
theorem differentiable {σ φ : ℝ → ℝ} (hφ : IsSigmoidIntegral σ φ) : Differentiable ℝ φ :=
  fun u ↦ (hφ u).differentiableAt

/-- An antiderivative potential $\phi$ is globally continuous. -/
theorem continuous {σ φ : ℝ → ℝ} (hφ : IsSigmoidIntegral σ φ) : Continuous φ :=
  hφ.differentiable.continuous

/-- The derivative of $\phi$ at $u$ equals $\sigma(u)$. -/
theorem deriv_eq {σ φ : ℝ → ℝ} (hφ : IsSigmoidIntegral σ φ) (u : ℝ) : deriv φ u = σ u :=
  (hφ u).deriv

/-- The gradient of $\phi : \mathbb{R} \to \mathbb{R}$ at $u$ equals $\sigma(u)$. -/
theorem gradient_eq {σ φ : ℝ → ℝ} (hφ : IsSigmoidIntegral σ φ) (u : ℝ) :
    gradient φ u = σ u := by
  rw [gradient_eq_deriv, hφ.deriv_eq u, RCLike.conj_to_real]

/-- An antiderivative potential $\phi$ of a generalized sigmoid is strictly convex on
$\mathbb{R}$. -/
theorem strictConvexOn_univ {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) : StrictConvexOn ℝ univ φ :=
  strictConvexOn_of_hasDerivAt_strictMono convex_univ (fun u _ ↦ hφ u)
    (fun _ _ _ _ huv ↦ hσ.strictMono huv)

/-- An antiderivative potential $\phi$ of a generalized sigmoid is convex on $\mathbb{R}$. -/
theorem convexOn_univ {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) : ConvexOn ℝ univ φ :=
  (hφ.strictConvexOn_univ hσ).convexOn

/-- The image $\mathrm{range}(\sigma)$ of a generalized sigmoid is open in $\mathbb{R}$. -/
theorem isOpen_range {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) : IsOpen (Set.range σ) := by
  have h := (hφ.strictConvexOn_univ hσ).isOpen_range_gradient hφ.differentiable
  have hrg : Set.range (gradient φ) = Set.range σ := by
    ext z; simp [hφ.gradient_eq]
  rwa [hrg] at h

/-- The image $\mathrm{range}(\sigma)$ of a generalized sigmoid is convex in $\mathbb{R}$. -/
theorem convex_range {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) : Convex ℝ (Set.range σ) := by
  have h := (hφ.strictConvexOn_univ hσ).convex_range_gradient hφ.differentiable
  have hrg : Set.range (gradient φ) = Set.range σ := by
    ext z; simp [hφ.gradient_eq]
  rwa [hrg] at h

/-- Any two antiderivative potentials of $\sigma$ differ by a constant. -/
theorem eq_add_const {σ φ₁ φ₂ : ℝ → ℝ} (h₁ : IsSigmoidIntegral σ φ₁)
    (h₂ : IsSigmoidIntegral σ φ₂) (u : ℝ) :
    φ₁ u = φ₂ u + (φ₁ 0 - φ₂ 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ φ₁ s - φ₂ s) 0 t := fun t ↦ by
    have hsub := (h₁ t).sub (h₂ t)
    rw [sub_self] at hsub
    exact hsub
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ φ₁ t - φ₂ t) (fun _ ↦ 0) hlt
      (h₁.continuous.sub h₂.continuous).continuousOn (fun t _ ↦ hderiv t)
    have hzero : (φ₁ 0 - φ₂ 0) - (φ₁ u - φ₂ u) = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · ring
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ φ₁ t - φ₂ t) (fun _ ↦ 0) hgt
      (h₁.continuous.sub h₂.continuous).continuousOn (fun t _ ↦ hderiv t)
    have hzero : (φ₁ u - φ₂ u) - (φ₁ 0 - φ₂ 0) = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

end IsSigmoidIntegral

/-- The range of a generalized sigmoid is open in $\mathbb{R}$. -/
theorem IsGeneralizedSigmoid.isOpen_range {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    IsOpen (Set.range σ) :=
  hσ.isSigmoidIntegral_sigmoidIntegral.isOpen_range hσ

/-- The range of a generalized sigmoid is convex in $\mathbb{R}$. -/
theorem IsGeneralizedSigmoid.convex_range {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    Convex ℝ (Set.range σ) :=
  hσ.isSigmoidIntegral_sigmoidIntegral.convex_range hσ

end SigmoidPotentials

/-! ### Generalized Inverse Sigmoid and Generalized Negative Entropy -/

section InverseAndNegEntropy

/-- The generalized inverse sigmoid $u(z) = \sigma^{-1}(z)$, defined on $\mathbb{R}$ via
`Function.invFun σ` (and strictly inverse to $\sigma$ on $\mathrm{range}(\sigma)$). -/
noncomputable def invSigmoid (σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Function.invFun σ z

theorem invSigmoid_def (σ : ℝ → ℝ) (z : ℝ) :
    invSigmoid σ z = Function.invFun σ z :=
  rfl

/-- The generalized negative entropy $\psi(z) = z u(z) - \phi(u(z))$ associated to a generalized
sigmoid $\sigma$ and its antiderivative potential $\phi$. -/
noncomputable def genNegEntropy (σ φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * invSigmoid σ z - φ (invSigmoid σ z)

theorem genNegEntropy_def (σ φ : ℝ → ℝ) (z : ℝ) :
    genNegEntropy σ φ z = z * invSigmoid σ z - φ (invSigmoid σ z) :=
  rfl

section ScalarProperties

/-- Left inverse identity: $u(\sigma(u_0)) = u_0$ for all $u_0 \in \mathbb{R}$. -/
theorem invSigmoid_apply_sig {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) (u₀ : ℝ) :
    invSigmoid σ (σ u₀) = u₀ :=
  Function.leftInverse_invFun hσ.injective u₀

/-- Right inverse identity: $\sigma(u(z)) = z$ for every $z \in \mathrm{range}(\sigma)$. -/
theorem sig_invSigmoid_of_mem {σ : ℝ → ℝ} {z : ℝ} (hz : z ∈ Set.range σ) :
    σ (invSigmoid σ z) = z :=
  Function.invFun_eq hz

/-- Uniqueness characterization of the inverse sigmoid on $\mathrm{range}(\sigma)$:
for $z \in \mathrm{range}(\sigma)$ and $u \in \mathbb{R}$, $u(z) = u \iff \sigma(u) = z$. -/
theorem invSigmoid_eq_iff_of_mem {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    {z : ℝ} (hz : z ∈ Set.range σ) (u : ℝ) :
    invSigmoid σ z = u ↔ σ u = z :=
  ⟨fun h ↦ h ▸ sig_invSigmoid_of_mem hz, fun h ↦ h ▸ invSigmoid_apply_sig hσ u⟩

/-- The inverse sigmoid `invSigmoid σ` is strictly increasing on $\mathrm{range}(\sigma)$. -/
theorem strictMonoOn_invSigmoid {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    StrictMonoOn (invSigmoid σ) (Set.range σ) := by
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hlt
  rw [invSigmoid_apply_sig hσ u₁, invSigmoid_apply_sig hσ u₂]
  exact hσ.strictMono.lt_iff_lt.mp hlt

/-- The inverse sigmoid `invSigmoid σ` is continuous on $\mathrm{range}(\sigma)$. -/
theorem continuousOn_invSigmoid {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) :
    ContinuousOn (invSigmoid σ) (Set.range σ) := by
  have hsc := hσ.isSigmoidIntegral_sigmoidIntegral.strictConvexOn_univ hσ
  have hdiff := hσ.isSigmoidIntegral_sigmoidIntegral.differentiable
  let homeo := hsc.gradientHomeomorph hdiff
  have hrange : Set.range σ = Set.range (gradient (sigmoidIntegral σ)) := by
    ext w; simp [hσ.isSigmoidIntegral_sigmoidIntegral.gradient_eq]
  let e : Set.range σ ≃ₜ Set.range (gradient (sigmoidIntegral σ)) := Homeomorph.setCongr hrange
  let g : Set.range σ → ℝ := fun x ↦ homeo.symm (e x)
  have hg_cont : Continuous g := homeo.symm.continuous.comp e.continuous
  have hcont_ext :
      ContinuousOn (Function.extend Subtype.val g (fun _ ↦ 0)) (Set.range σ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg_cont.congr fun x ↦ (Subtype.coe_injective.extend_apply g (fun _ ↦ (0 : ℝ)) x).symm
  refine hcont_ext.congr ?_
  rintro w ⟨u, rfl⟩
  have hmem_sig : σ u ∈ Set.range σ := ⟨u, rfl⟩
  have heq_ext : Function.extend Subtype.val g (fun _ ↦ 0) (σ u) = g ⟨σ u, hmem_sig⟩ := by
    change Function.extend Subtype.val g (fun _ ↦ 0)
      ((⟨σ u, hmem_sig⟩ : Set.range σ) : ℝ) = _
    exact Subtype.coe_injective.extend_apply g (fun _ ↦ (0 : ℝ)) ⟨σ u, hmem_sig⟩
  rw [heq_ext, invSigmoid_apply_sig hσ u]
  apply hσ.injective
  have happ := congrArg Subtype.val (homeo.apply_symm_apply (e ⟨σ u, hmem_sig⟩))
  rw [hsc.gradientHomeomorph_apply_coe, hσ.isSigmoidIntegral_sigmoidIntegral.gradient_eq] at happ
  exact happ.symm

/-- The inverse sigmoid `invSigmoid σ` is continuous at every point of
$\mathrm{range}(\sigma)$. -/
theorem continuousAt_invSigmoid {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    {z : ℝ} (hz : z ∈ Set.range σ) :
    ContinuousAt (invSigmoid σ) z :=
  (continuousOn_invSigmoid hσ z hz).continuousAt (hσ.isOpen_range.mem_nhds hz)

/-- Derivative of the inverse sigmoid `invSigmoid σ` on $\mathrm{range}(\sigma)$:
$u'(z) = (\sigma'(u(z)))^{-1}$. -/
theorem hasDerivAt_invSigmoid {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    {z : ℝ} (hz : z ∈ Set.range σ) :
    HasDerivAt (invSigmoid σ) (deriv σ (invSigmoid σ z))⁻¹ z := by
  set u := invSigmoid σ z
  have hu_deriv : HasDerivAt σ (deriv σ (invSigmoid σ (σ u))) (invSigmoid σ (σ u)) := by
    rw [invSigmoid_apply_sig hσ u]
    exact (hσ.1 u).hasDerivAt
  have hne : deriv σ (invSigmoid σ (σ u)) ≠ 0 := by
    rw [invSigmoid_apply_sig hσ u]
    exact (hσ.deriv_pos u).ne'
  have hinv : ∀ᶠ y in 𝓝 (σ u), σ (invSigmoid σ y) = y := by
    filter_upwards [hσ.isOpen_range.mem_nhds ⟨u, rfl⟩] with y hy
    exact sig_invSigmoid_of_mem hy
  have hcont : ContinuousAt (invSigmoid σ) (σ u) := continuousAt_invSigmoid hσ ⟨u, rfl⟩
  have hres := hu_deriv.of_local_left_inverse hcont hne hinv
  have hres' : HasDerivAt (invSigmoid σ) (deriv σ (invSigmoid σ (σ u)))⁻¹ (σ u) := hres
  rw [invSigmoid_apply_sig hσ u, sig_invSigmoid_of_mem hz] at hres'
  exact hres'

/-- Derivative value of `invSigmoid σ` on $\mathrm{range}(\sigma)$. -/
theorem deriv_invSigmoid {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    {z : ℝ} (hz : z ∈ Set.range σ) :
    deriv (invSigmoid σ) z = (deriv σ (invSigmoid σ z))⁻¹ :=
  (hasDerivAt_invSigmoid hσ hz).deriv

/-- First derivative of the generalized negative entropy $\psi(z) = z u(z) - \phi(u(z))$ on
$\mathrm{range}(\sigma)$: $\psi'(z) = u(z)$. -/
theorem hasDerivAt_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    HasDerivAt (genNegEntropy σ φ) (invSigmoid σ z) z := by
  have hu := hasDerivAt_invSigmoid hσ hz
  have hφu : HasDerivAt φ z (invSigmoid σ z) := by
    simpa [sig_invSigmoid_of_mem hz] using hφ (invSigmoid σ z)
  have hsub := ((hasDerivAt_id z).mul hu).sub (hφu.comp z hu)
  refine hsub.congr_deriv ?_
  simp only [id_eq, one_mul]
  ring

/-- Derivative value `deriv (genNegEntropy σ φ) z = invSigmoid σ z` for
$z \in \mathrm{range}(\sigma)$. -/
theorem deriv_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    deriv (genNegEntropy σ φ) z = invSigmoid σ z :=
  (hasDerivAt_genNegEntropy hσ hφ hz).deriv

/-- The generalized negative entropy `genNegEntropy σ φ` is differentiable at every point of
$\mathrm{range}(\sigma)$. -/
theorem differentiableAt_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    DifferentiableAt ℝ (genNegEntropy σ φ) z :=
  (hasDerivAt_genNegEntropy hσ hφ hz).differentiableAt

/-- The generalized negative entropy `genNegEntropy σ φ` is differentiable on
$\mathrm{range}(\sigma)$. -/
theorem differentiableOn_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) :
    DifferentiableOn ℝ (genNegEntropy σ φ) (Set.range σ) :=
  fun _ hz ↦ (differentiableAt_genNegEntropy hσ hφ hz).differentiableWithinAt

/-- Second derivative of the generalized negative entropy $\psi$ on $\mathrm{range}(\sigma)$:
$\psi''(z) = u'(z) = (\sigma'(u(z)))^{-1}$. -/
theorem hasDerivAt_deriv_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    HasDerivAt (deriv (genNegEntropy σ φ)) (deriv σ (invSigmoid σ z))⁻¹ z := by
  refine (hasDerivAt_invSigmoid hσ hz).congr_of_eventuallyEq ?_
  filter_upwards [hσ.isOpen_range.mem_nhds hz] with w hw
  exact deriv_genNegEntropy hσ hφ hw

/-- Strict positivity of the second derivative $\psi''(z) > 0$ on $\mathrm{range}(\sigma)$. -/
theorem second_deriv_genNegEntropy_pos {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    0 < deriv (deriv (genNegEntropy σ φ)) z := by
  rw [(hasDerivAt_deriv_genNegEntropy hσ hφ hz).deriv]
  exact inv_pos.mpr (hσ.deriv_pos (invSigmoid σ z))

/-- Identification of `genNegEntropy σ φ` with the real representative of the Legendre–Fenchel
conjugate $\phi^\star(z)$ on $\mathrm{range}(\sigma)$:
$\psi(z) = (\phi^\star(z)).\mathrm{toReal}$ for all $z \in \mathrm{range}(\sigma)$. -/
theorem genNegEntropy_eq_fenchelConjugate_toReal {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : ℝ} (hz : z ∈ Set.range σ) :
    genNegEntropy σ φ z =
      (fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (φ t : EReal)) z).toReal := by
  set u := invSigmoid σ z
  have hsu : σ u = z := sig_invSigmoid_of_mem hz
  have hsc := hφ.strictConvexOn_univ hσ
  have hgrad : gradient φ u = z := by rw [hφ.gradient_eq u, hsu]
  have hconj := (hsc.fenchelConjugate_eq_iff_gradient_eq (hφ u).differentiableAt).mpr hgrad
  rw [hconj, EReal.toReal_coe]
  simp only [RCLike.inner_apply, conj_trivial, genNegEntropy_def, u]

/-- **Corollary 1 (scalar)**: the generalized negative entropy $\psi$ is strictly convex on
$\mathrm{range}(\sigma)$. -/
theorem strictConvexOn_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) :
    StrictConvexOn ℝ (Set.range σ) (genNegEntropy σ φ) := by
  refine strictConvexOn_of_hasDerivAt_strictMono hσ.convex_range
    (fun z hz ↦ hasDerivAt_genNegEntropy hσ hφ hz) ?_
  intro z₁ hz₁ z₂ hz₂ hlt
  exact strictMonoOn_invSigmoid hσ hz₁ hz₂ hlt

/-- The generalized negative entropy $\psi$ is convex on $\mathrm{range}(\sigma)$. -/
theorem convexOn_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) : ConvexOn ℝ (Set.range σ) (genNegEntropy σ φ) :=
  (strictConvexOn_genNegEntropy hσ hφ).convexOn

end ScalarProperties

/-! ### Vector Extensions on `EuclideanSpace ℝ (Fin K)` -/

section VectorProperties

/-- Componentwise generalized sigmoid $\boldsymbol{\sigma}(\boldsymbol{u}) =
[\sigma(u_1), \ldots, \sigma(u_K)]^T$ on `EuclideanSpace ℝ (Fin K)`. -/
def sigVec {K : ℕ} (σ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ σ (u k))

theorem sigVec_def {K : ℕ} (σ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    sigVec σ u = WithLp.toLp 2 (fun k ↦ σ (u k)) :=
  rfl

@[simp, grind =]
theorem sigVec_apply {K : ℕ} (σ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    sigVec σ u k = σ (u k) :=
  rfl

/-- Componentwise sigmoid integral potential $\boldsymbol{\phi}(\boldsymbol{u}) =
[\phi(u_1), \ldots, \phi(u_K)]^T$ on `EuclideanSpace ℝ (Fin K)`. -/
def sigIntegralVec {K : ℕ} (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ φ (u k))

theorem sigIntegralVec_def {K : ℕ} (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    sigIntegralVec φ u = WithLp.toLp 2 (fun k ↦ φ (u k)) :=
  rfl

@[simp, grind =]
theorem sigIntegralVec_apply {K : ℕ} (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    sigIntegralVec φ u k = φ (u k) :=
  rfl

/-- Sum-of-potentials identity $\langle \boldsymbol{e}, \boldsymbol{\phi}(\boldsymbol{u}) \rangle
= \sum_{k=1}^K \phi(u_k)$. -/
theorem inner_ones_sigIntegralVec {K : ℕ} (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    ⟪WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ)), sigIntegralVec φ u⟫_ℝ = ∑ k : Fin K, φ (u k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct, sigIntegralVec_apply]

/-- Componentwise generalized inverse sigmoid $\boldsymbol{u}(\boldsymbol{z}) =
[u(z_1), \ldots, u(z_K)]^T$ on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def invSigVec {K : ℕ} (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ invSigmoid σ (z k))

theorem invSigVec_def {K : ℕ} (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin K)) :
    invSigVec σ z = WithLp.toLp 2 (fun k ↦ invSigmoid σ (z k)) :=
  rfl

@[simp, grind =]
theorem invSigVec_apply {K : ℕ} (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    invSigVec σ z k = invSigmoid σ (z k) :=
  rfl

/-- Vector generalized negative entropy $\boldsymbol{e}^T \boldsymbol{\psi}(\boldsymbol{z}) =
\sum_{k=1}^K \psi(z_k)$ on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def genNegEntropyVec {K : ℕ} (σ φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k : Fin K, genNegEntropy σ φ (z k)

theorem genNegEntropyVec_def {K : ℕ} (σ φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin K)) :
    genNegEntropyVec σ φ z = ∑ k : Fin K, genNegEntropy σ φ (z k) :=
  rfl

/-- Domain $(\mathrm{range} \sigma)^K \subseteq \mathbb{R}^K$ of valid vector outputs for a
generalized sigmoid $\sigma$. -/
def sigRangeVec (σ : ℝ → ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {z | ∀ k : Fin K, z k ∈ Set.range σ}

theorem sigRangeVec_def (σ : ℝ → ℝ) (K : ℕ) :
    sigRangeVec σ K = {z | ∀ k : Fin K, z k ∈ Set.range σ} :=
  rfl

@[simp, grind =]
theorem mem_sigRangeVec_iff {σ : ℝ → ℝ} {K : ℕ} {z : EuclideanSpace ℝ (Fin K)} :
    z ∈ sigRangeVec σ K ↔ ∀ k : Fin K, z k ∈ Set.range σ :=
  Iff.rfl

/-- Inner-product expansion of the vector generalized negative entropy:
$\sum_k \psi(z_k) = \langle \boldsymbol{z}, \boldsymbol{u}(\boldsymbol{z}) \rangle -
\sum_k \phi(u(z_k))$. -/
theorem genNegEntropyVec_eq_inner_sub_sum {K : ℕ} (σ φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) :
    genNegEntropyVec σ φ z =
      ⟪z, invSigVec σ z⟫_ℝ - ∑ k : Fin K, φ (invSigmoid σ (z k)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [genNegEntropyVec_def, genNegEntropy_def, dotProduct, invSigVec_apply,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Helper: Fréchet and Euclidean gradient of a coordinate-separable sum
$F(\boldsymbol{z}) = \sum_{k=1}^K f_k(z_k)$ on `EuclideanSpace ℝ (Fin K)`. -/
theorem hasGradientAt_sum_coords {K : ℕ} (f : Fin K → ℝ → ℝ) (g : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (hf : ∀ k : Fin K, HasDerivAt (f k) (g k) (z k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, f k (w k))
      (WithLp.toLp 2 g) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ f k (w k))
        ((g k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)) z := fun k ↦
    (hf k).comp_hasFDerivAt z (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).hasFDerivAt
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, f k (w k))
      (∑ k : Fin K, (g k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)) z :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm k
  convert hsum using 1
  ext h
  rw [sum_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The vector generalized sigmoid maps into `sigRangeVec σ K`. -/
theorem sigVec_mem_sigRangeVec {K : ℕ} (σ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    sigVec σ u ∈ sigRangeVec σ K :=
  fun k ↦ ⟨u k, rfl⟩

/-- Left inverse identity for vector sigmoids:
$\boldsymbol{u}(\boldsymbol{\sigma}(\boldsymbol{u}_0)) = \boldsymbol{u}_0$. -/
theorem invSigVec_apply_sigVec {K : ℕ} {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (u₀ : EuclideanSpace ℝ (Fin K)) :
    invSigVec σ (sigVec σ u₀) = u₀ := by
  ext k
  exact invSigmoid_apply_sig hσ (u₀ k)

/-- Right inverse identity for vector sigmoids on $(\mathrm{range} \sigma)^K$:
$\boldsymbol{\sigma}(\boldsymbol{u}(\boldsymbol{z})) = \boldsymbol{z}$. -/
theorem sigVec_invSigVec_of_mem {K : ℕ} (σ : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin K)}
    (hz : z ∈ sigRangeVec σ K) :
    sigVec σ (invSigVec σ z) = z := by
  ext k
  exact sig_invSigmoid_of_mem (hz k)

/-- Uniqueness characterization of $\boldsymbol{u}(\boldsymbol{z})$ on
$(\mathrm{range} \sigma)^K$. -/
theorem invSigVec_eq_iff_of_mem {K : ℕ} {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K)
    (u : EuclideanSpace ℝ (Fin K)) :
    invSigVec σ z = u ↔ sigVec σ u = z := by
  constructor
  · intro h
    ext k
    exact (invSigmoid_eq_iff_of_mem hσ (hz k) (u k)).mp (congrArg (fun v ↦ v k) h)
  · intro h
    ext k
    exact (invSigmoid_eq_iff_of_mem hσ (hz k) (u k)).mpr (congrArg (fun v ↦ v k) h)

/-- The domain `sigRangeVec σ K` is convex in `EuclideanSpace ℝ (Fin K)`. -/
theorem convex_sigRangeVec {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) (K : ℕ) :
    Convex ℝ (sigRangeVec σ K) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab k
  exact hσ.convex_range (hz₁ k) (hz₂ k) ha hb hab

/-- The domain `sigRangeVec σ K` is open in `EuclideanSpace ℝ (Fin K)`. -/
theorem isOpen_sigRangeVec {σ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ) (K : ℕ) :
    IsOpen (sigRangeVec σ K) := by
  rw [isOpen_iff_eventually]
  intro z hz
  have hev : ∀ k : Fin K, ∀ᶠ w : EuclideanSpace ℝ (Fin K) in 𝓝 z, w k ∈ Set.range σ :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).continuousAt.tendsto.eventually
      (hσ.isOpen_range.mem_nhds (hz k))
  simpa only [eventually_all, mem_sigRangeVec_iff] using hev

/-- Euclidean gradient of the vector generalized negative entropy on
$(\mathrm{range} \sigma)^K$:
$\nabla_{\boldsymbol{z}} \boldsymbol{\Psi}(\boldsymbol{z}) = \boldsymbol{u}(\boldsymbol{z})$. -/
theorem hasGradientAt_genNegEntropyVec {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K) :
    HasGradientAt (genNegEntropyVec σ φ) (invSigVec σ z) z := by
  change HasGradientAt (fun w : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, genNegEntropy σ φ (w k))
    (WithLp.toLp 2 (fun k ↦ invSigmoid σ (z k))) z
  exact hasGradientAt_sum_coords (fun _ ↦ genNegEntropy σ φ) (fun k ↦ invSigmoid σ (z k)) z
    fun k ↦ hasDerivAt_genNegEntropy hσ hφ (hz k)

/-- Gradient value `gradient (genNegEntropyVec σ φ) z = invSigVec σ z` for
$\boldsymbol{z} \in (\mathrm{range} \sigma)^K$. -/
theorem gradient_genNegEntropyVec {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K) :
    gradient (genNegEntropyVec σ φ) z = invSigVec σ z :=
  (hasGradientAt_genNegEntropyVec hσ hφ hz).gradient

/-- Differentiability of `genNegEntropyVec σ φ` at every $\boldsymbol{z} \in
(\mathrm{range} \sigma)^K$. -/
theorem differentiableAt_genNegEntropyVec {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K) :
    DifferentiableAt ℝ (genNegEntropyVec σ φ) z :=
  (hasGradientAt_genNegEntropyVec hσ hφ hz).differentiableAt

/-- **Corollary 1 (vector)**: the vector generalized negative entropy
$\boldsymbol{z} \mapsto \sum_{k=1}^K \psi(z_k)$ is strictly convex on
$(\mathrm{range} \sigma)^K$. -/
theorem strictConvexOn_genNegEntropyVec {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) (K : ℕ) :
    StrictConvexOn ℝ (sigRangeVec σ K) (genNegEntropyVec σ φ) := by
  refine ⟨convex_sigRangeVec hσ K, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_genNegEntropy hσ hφ
  have hle : ∀ k : Fin K, genNegEntropy σ φ ((a • z₁ + b • z₂) k) ≤
      a * genNegEntropy σ φ (z₁ k) + b * genNegEntropy σ φ (z₂ k) := fun k ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hconv.2 (hz₁ k) (hz₂ k) ha.le hb.le hab
  have hex : ∃ k₀ : Fin K, z₁ k₀ ≠ z₂ k₀ := by
    by_contra! hall
    exact hne (by ext k; exact hall k)
  obtain ⟨k₀, hk₀⟩ := hex
  have hlt : genNegEntropy σ φ ((a • z₁ + b • z₂) k₀) <
      a * genNegEntropy σ φ (z₁ k₀) + b * genNegEntropy σ φ (z₂ k₀) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (strictConvexOn_genNegEntropy hσ hφ).2 (hz₁ k₀) (hz₂ k₀) hk₀ ha hb hab
  have hsum_lt : ∑ k : Fin K, genNegEntropy σ φ ((a • z₁ + b • z₂) k) <
      ∑ k : Fin K, (a * genNegEntropy σ φ (z₁ k) + b * genNegEntropy σ φ (z₂ k)) :=
    Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
  simpa only [genNegEntropyVec_def, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using
    hsum_lt

/-- **Corollary 1 (vector, convex form)**: the vector generalized negative entropy is convex on
$(\mathrm{range} \sigma)^K$. -/
theorem convexOn_genNegEntropyVec {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) (K : ℕ) :
    ConvexOn ℝ (sigRangeVec σ K) (genNegEntropyVec σ φ) :=
  (strictConvexOn_genNegEntropyVec hσ hφ K).convexOn

end VectorProperties

/-! ### Generalized Bregman Divergences -/

section BregmanDivergence

/-- **Definition 5 (scalar Bregman divergence formula)**: for
$z, v \in \mathrm{range}(\sigma)$,
$B(z \| v) = \psi(z) - \psi(v) - \psi'(v)(z - v) =
z[u(z) - u(v)] - \phi(u(z)) + \phi(u(v))$. -/
theorem bregmanDiv_genNegEntropy_eq {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z v : ℝ} (hv : v ∈ Set.range σ) :
    bregmanDivergence (genNegEntropy σ φ) z v =
      z * (invSigmoid σ z - invSigmoid σ v) - φ (invSigmoid σ z) + φ (invSigmoid σ v) := by
  rw [(hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, genNegEntropy_def]
  ring

/-- **Definition 5 (vector Bregman divergence separable sum formula)**: for
$\boldsymbol{z}, \boldsymbol{v} \in (\mathrm{range} \sigma)^K$,
$B(\boldsymbol{z} \| \boldsymbol{v}) = \sum_{k=1}^K B(z_k \| v_k)$. -/
theorem bregmanDiv_genNegEntropyVec_eq_sum {K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    {z v : EuclideanSpace ℝ (Fin K)} (hv : v ∈ sigRangeVec σ K) :
    bregmanDivergence (genNegEntropyVec σ φ) z v =
      ∑ k : Fin K, bregmanDivergence (genNegEntropy σ φ) (z k) (v k) := by
  rw [(hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
  simp only [genNegEntropyVec_def, genNegEntropy_def, dotProduct, PiLp.sub_apply, invSigVec_apply,
    bregmanDiv_genNegEntropy_eq hσ hφ (hv _)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Inner-product expansion of the vector Bregman divergence: for
$\boldsymbol{z}, \boldsymbol{v} \in (\mathrm{range} \sigma)^K$,
$B(\boldsymbol{z} \| \boldsymbol{v}) = \langle \boldsymbol{z}, \boldsymbol{u}(\boldsymbol{z}) -
\boldsymbol{u}(\boldsymbol{v}) \rangle - \sum_k \phi(u(z_k)) + \sum_k \phi(u(v_k))$. -/
theorem bregmanDiv_genNegEntropyVec_eq_inner {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z v : EuclideanSpace ℝ (Fin K)} (hv : v ∈ sigRangeVec σ K) :
    bregmanDivergence (genNegEntropyVec σ φ) z v =
      ⟪z, invSigVec σ z - invSigVec σ v⟫_ℝ -
        ∑ k : Fin K, φ (invSigmoid σ (z k)) + ∑ k : Fin K, φ (invSigmoid σ (v k)) := by
  rw [bregmanDiv_genNegEntropyVec_eq_sum hσ hφ hv,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [bregmanDiv_genNegEntropy_eq hσ hφ (hv _), dotProduct, PiLp.sub_apply,
    invSigVec_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Gradient-based Bregman divergence identity on $(\mathrm{range} \sigma)^K$:
$B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v}) = \boldsymbol{\Psi}(\boldsymbol{z}) -
\boldsymbol{\Psi}(\boldsymbol{v}) - \langle \nabla \boldsymbol{\Psi}(\boldsymbol{v}),
\boldsymbol{z} - \boldsymbol{v} \rangle$. -/
theorem bregmanDiv_genNegEntropyVec_eq_sub_inner_grad {K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    {z v : EuclideanSpace ℝ (Fin K)} (hv : v ∈ sigRangeVec σ K) :
    bregmanDivergence (genNegEntropyVec σ φ) z v =
      genNegEntropyVec σ φ z - genNegEntropyVec σ φ v -
        ⟪gradient (genNegEntropyVec σ φ) v, z - v⟫_ℝ := by
  rw [(hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z,
    InnerProductSpace.toDual_apply_apply, gradient_genNegEntropyVec hσ hφ hv]

/-- **Corollary 2 (scalar)**: for fixed $v \in \mathrm{range}(\sigma)$, the Bregman divergence
$z \mapsto B_{\mathrm{gensig}}(z \| v)$ is strictly convex on $\mathrm{range}(\sigma)$. -/
theorem strictConvexOn_bregmanDiv_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {v : ℝ} (hv : v ∈ Set.range σ) :
    StrictConvexOn ℝ (Set.range σ) (fun z ↦ bregmanDivergence (genNegEntropy σ φ) z v) := by
  refine ⟨hσ.convex_range, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_genNegEntropy hσ hφ).2 hz₁ hz₂ hne ha hb hab
  have h1 := (hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z₁
  have h2 := (hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z₂
  have h12 :=
    (hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq (a • z₁ + b • z₂)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1 h2 h12 hsc ⊢
  rw [h1, h2, h12]
  have hlin : (a + b) * genNegEntropy σ φ v = genNegEntropy σ φ v := by rw [hab, one_mul]
  have hlin2 : (a + b) * (v * invSigmoid σ v) = v * invSigmoid σ v := by rw [hab, one_mul]
  linarith

/-- **Corollary 2 (scalar, convex form)**: for fixed $v \in \mathrm{range}(\sigma)$,
$z \mapsto B_{\mathrm{gensig}}(z \| v)$ is convex on $\mathrm{range}(\sigma)$. -/
theorem convexOn_bregmanDiv_genNegEntropy {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {v : ℝ} (hv : v ∈ Set.range σ) :
    ConvexOn ℝ (Set.range σ) (fun z ↦ bregmanDivergence (genNegEntropy σ φ) z v) :=
  (strictConvexOn_bregmanDiv_genNegEntropy hσ hφ hv).convexOn

/-- **Corollary 2 (vector)**: for fixed $\boldsymbol{v} \in (\mathrm{range} \sigma)^K$,
the vector Bregman divergence
$\boldsymbol{z} \mapsto B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v})$ is strictly convex on
$(\mathrm{range} \sigma)^K$. -/
theorem strictConvexOn_bregmanDiv_genNegEntropyVec {K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    {v : EuclideanSpace ℝ (Fin K)} (hv : v ∈ sigRangeVec σ K) :
    StrictConvexOn ℝ (sigRangeVec σ K)
      (fun z ↦ bregmanDivergence (genNegEntropyVec σ φ) z v) := by
  refine ⟨convex_sigRangeVec hσ K, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_genNegEntropyVec hσ hφ K).2 hz₁ hz₂ hne ha hb hab
  have h1 := (hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z₁
  have h2 := (hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z₂
  have h12 := (hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq
    (a • z₁ + b • z₂)
  simp only [InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_right,
    inner_sub_right, inner_smul_right] at h1 h2 h12 hsc ⊢
  rw [h1, h2, h12]
  have hlin1 : (a + b) * genNegEntropyVec σ φ v = genNegEntropyVec σ φ v := by rw [hab, one_mul]
  have hlin2 : (a + b) * ⟪invSigVec σ v, v⟫_ℝ = ⟪invSigVec σ v, v⟫_ℝ := by rw [hab, one_mul]
  linarith

/-- **Corollary 2 (vector, convex form)**: for fixed
$\boldsymbol{v} \in (\mathrm{range} \sigma)^K$,
$\boldsymbol{z} \mapsto B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v})$ is convex on
$(\mathrm{range} \sigma)^K$. -/
theorem convexOn_bregmanDiv_genNegEntropyVec {K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    {v : EuclideanSpace ℝ (Fin K)} (hv : v ∈ sigRangeVec σ K) :
    ConvexOn ℝ (sigRangeVec σ K)
      (fun z ↦ bregmanDivergence (genNegEntropyVec σ φ) z v) :=
  (strictConvexOn_bregmanDiv_genNegEntropyVec hσ hφ hv).convexOn

/-- Nonnegativity of the scalar Bregman divergence on $\mathrm{range}(\sigma)$:
$B_{\mathrm{gensig}}(z \| v) \ge 0$. -/
theorem bregmanDiv_genNegEntropy_nonneg {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z v : ℝ} (hz : z ∈ Set.range σ) (hv : v ∈ Set.range σ) :
    0 ≤ bregmanDivergence (genNegEntropy σ φ) z v := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hσ.convex_range
    (fun w hw ↦ (hasDerivAt_genNegEntropy hσ hφ hw).hasFDerivAt.hasFDerivWithinAt)).mp
    (convexOn_genNegEntropy hσ hφ) z hz v hv
  rw [(hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z]
  linarith

/-- Strict positivity and zero-characterization of the scalar Bregman divergence on
$\mathrm{range}(\sigma)$: $B_{\mathrm{gensig}}(z \| v) = 0 \iff z = v$. -/
theorem bregmanDiv_genNegEntropy_eq_zero_iff {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z v : ℝ} (hz : z ∈ Set.range σ) (hv : v ∈ Set.range σ) :
    bregmanDivergence (genNegEntropy σ φ) z v = 0 ↔ z = v := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ bregmanDivergence_self (genNegEntropy σ φ) v⟩
  have hlt := (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt hσ.convex_range
    (fun w hw ↦ (hasDerivAt_genNegEntropy hσ hφ hw).hasFDerivAt.hasFDerivWithinAt)).mp
    (strictConvexOn_genNegEntropy hσ hφ) z hz v hv hne
  rw [(hasDerivAt_genNegEntropy hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z] at h0
  linarith

/-- Nonnegativity of the vector Bregman divergence on $(\mathrm{range} \sigma)^K$:
$B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v}) \ge 0$. -/
theorem bregmanDiv_genNegEntropyVec_nonneg {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {z v : EuclideanSpace ℝ (Fin K)}
    (hz : z ∈ sigRangeVec σ K) (hv : v ∈ sigRangeVec σ K) :
    0 ≤ bregmanDivergence (genNegEntropyVec σ φ) z v := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_sigRangeVec hσ K)
    (fun w hw ↦ (hasGradientAt_genNegEntropyVec hσ hφ hw).hasFDerivAt.hasFDerivWithinAt)).mp
    (convexOn_genNegEntropyVec hσ hφ K) z hz v hv
  rw [(hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z]
  linarith

/-- Strict positivity and zero-characterization of the vector Bregman divergence on
$(\mathrm{range} \sigma)^K$: $B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v}) = 0 \iff
\boldsymbol{z} = \boldsymbol{v}$. -/
theorem bregmanDiv_genNegEntropyVec_eq_zero_iff {K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    {z v : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K) (hv : v ∈ sigRangeVec σ K) :
    bregmanDivergence (genNegEntropyVec σ φ) z v = 0 ↔ z = v := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ bregmanDivergence_self (genNegEntropyVec σ φ) v⟩
  have hlt := (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt (convex_sigRangeVec hσ K)
    (fun w hw ↦ (hasGradientAt_genNegEntropyVec hσ hφ hw).hasFDerivAt.hasFDerivWithinAt)).mp
    (strictConvexOn_genNegEntropyVec hσ hφ K) z hz v hv hne
  rw [(hasGradientAt_genNegEntropyVec hσ hφ hv).hasFDerivAt.bregmanDivergence_eq z] at h0
  linarith

end BregmanDivergence

end InverseAndNegEntropy

end Papers.arxiv_2211_04395
