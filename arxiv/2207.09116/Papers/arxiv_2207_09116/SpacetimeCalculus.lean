module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Spacetime Domains, Partial Derivatives, and Totalization-Safe $C^1$ Norm

Spacetime strips `halfStripDomain`, `fullStripDomain`, `rectStripDomain`, classical `fderivWithin`
coordinate partial derivatives `partialT`, `partialX`, bounded-$C^1$ norm `c1NormOn` / `MemBC1On`,
and 2-component `EuclideanSpace ℝ (Fin 2)` calculus helpers for `arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.halfStripDomain`,
  `Papers.arxiv_2207_09116.fullStripDomain`,
  `Papers.arxiv_2207_09116.rectStripDomain`,
  `Papers.arxiv_2207_09116.partialT`, `Papers.arxiv_2207_09116.partialX`,
  `Papers.arxiv_2207_09116.eC1NormOn`, `Papers.arxiv_2207_09116.c1NormOn`,
  `Papers.arxiv_2207_09116.MemBC1On`,
  `Papers.arxiv_2207_09116.norm_add_partials_le_c1NormOn`,
  `Papers.arxiv_2207_09116.memBC1On_and_c1NormOn_le_of_bound`,
  `Papers.arxiv_2207_09116.vec2OfComponents`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Filter Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### 1. Spacetime Domains, Partial Derivatives, and Totalization-Safe $C^1$ Norm -/

section SpacetimeCalculus

/-- Forward spacetime half-strip $[0, \infty) \times [0, L]$. -/
def halfStripDomain (L : ℝ) : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Icc 0 L

theorem halfStripDomain_def (L : ℝ) : halfStripDomain L = Set.Ici 0 ×ˢ Set.Icc 0 L := rfl

@[simp, grind =]
theorem mem_halfStripDomain_iff {L : ℝ} {p : ℝ × ℝ} :
    p ∈ halfStripDomain L ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ L :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Full-time spacetime strip $\mathbb{R} \times [0, L]$. -/
def fullStripDomain (L : ℝ) : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 L

theorem fullStripDomain_def (L : ℝ) : fullStripDomain L = Set.univ ×ˢ Set.Icc 0 L := rfl

@[simp, grind =]
theorem mem_fullStripDomain_iff {L : ℝ} {p : ℝ × ℝ} :
    p ∈ fullStripDomain L ↔ 0 ≤ p.2 ∧ p.2 ≤ L := by simp [fullStripDomain_def]

/-- Bounded spacetime rectangle $[a, b] \times [0, L]$. -/
def rectStripDomain (a b L : ℝ) : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 L

theorem rectStripDomain_def (a b L : ℝ) :
    rectStripDomain a b L = Set.Icc a b ×ˢ Set.Icc 0 L := rfl

@[simp, grind =]
theorem mem_rectStripDomain_iff {a b L : ℝ} {p : ℝ × ℝ} :
    p ∈ rectStripDomain a b L ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ 0 ≤ p.2 ∧ p.2 ≤ L :=
  ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- Unique differentiability on `halfStripDomain L` for $L > 0$. -/
theorem uniqueDiffOn_halfStripDomain {L : ℝ} (hL : 0 < L) :
    UniqueDiffOn ℝ (halfStripDomain L) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ici 0) (uniqueDiffOn_Icc hL)

/-- Unique differentiability on `fullStripDomain L` for $L > 0$. -/
theorem uniqueDiffOn_fullStripDomain {L : ℝ} (hL : 0 < L) :
    UniqueDiffOn ℝ (fullStripDomain L) :=
  UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hL)

/-- Unique differentiability on `rectStripDomain a b L` for $a < b$ and $L > 0$. -/
theorem uniqueDiffOn_rectStripDomain {a b L : ℝ} (hab : a < b) (hL : 0 < L) :
    UniqueDiffOn ℝ (rectStripDomain a b L) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hL)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Temporal partial derivative $\partial_t f(p) = Df|_{\Omega}(p)(1, 0)$ within $\Omega$. -/
def partialT (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderivWithin ℝ f Ω p (1, 0)

theorem partialT_def (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT Ω f p = fderivWithin ℝ f Ω p (1, 0) := rfl

/-- Spatial partial derivative $\partial_x f(p) = Df|_{\Omega}(p)(0, 1)$ within $\Omega$. -/
def partialX (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderivWithin ℝ f Ω p (0, 1)

theorem partialX_def (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX Ω f p = fderivWithin ℝ f Ω p (0, 1) := rfl

/-- Compute `partialT` from a `HasFDerivWithinAt` witness on a `UniqueDiffOn` domain. -/
theorem partialT_eq_of_hasFDerivWithinAt {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E}
    {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : HasFDerivWithinAt f L Ω p) : partialT Ω f p = L (1, 0) := by
  rw [partialT_def, hf.fderivWithin (hΩ p hp)]

/-- Compute `partialX` from a `HasFDerivWithinAt` witness on a `UniqueDiffOn` domain. -/
theorem partialX_eq_of_hasFDerivWithinAt {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E}
    {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : HasFDerivWithinAt f L Ω p) : partialX Ω f p = L (0, 1) := by
  rw [partialX_def, hf.fderivWithin (hΩ p hp)]

/-- Vanishing of `partialT` on a constant map. -/
theorem partialT_const {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (c : E) : partialT Ω (fun _ ↦ c) p = 0 :=
  partialT_eq_of_hasFDerivWithinAt hΩ hp (hasFDerivWithinAt_const c p Ω)

/-- Vanishing of `partialX` on a constant map. -/
theorem partialX_const {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (c : E) : partialX Ω (fun _ ↦ c) p = 0 :=
  partialX_eq_of_hasFDerivWithinAt hΩ hp (hasFDerivWithinAt_const c p Ω)

/-- Linearity of `partialT` under addition. -/
theorem partialT_add {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialT Ω (fun q ↦ f q + g q) p = partialT Ω f p + partialT Ω g p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.add hg.hasFDerivWithinAt)
  change partialT Ω (fun q ↦ f q + g q) p = _ at h; rw [h]; rfl

/-- Linearity of `partialX` under addition. -/
theorem partialX_add {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialX Ω (fun q ↦ f q + g q) p = partialX Ω f p + partialX Ω g p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.add hg.hasFDerivWithinAt)
  change partialX Ω (fun q ↦ f q + g q) p = _ at h; rw [h]; rfl

/-- Linearity of `partialT` under subtraction. -/
theorem partialT_sub {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialT Ω (fun q ↦ f q - g q) p = partialT Ω f p - partialT Ω g p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt)
  change partialT Ω (fun q ↦ f q - g q) p = _ at h; rw [h]; rfl

/-- Linearity of `partialX` under subtraction. -/
theorem partialX_sub {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialX Ω (fun q ↦ f q - g q) p = partialX Ω f p - partialX Ω g p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt)
  change partialX Ω (fun q ↦ f q - g q) p = _ at h; rw [h]; rfl

/-- Linearity of `partialT` under scalar multiplication. -/
theorem partialT_const_smul {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (c : ℝ) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialT Ω (fun q ↦ c • f q) p = c • partialT Ω f p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.const_smul c)
  change partialT Ω (fun q ↦ c • f q) p = _ at h; rw [h]; rfl

/-- Linearity of `partialX` under scalar multiplication. -/
theorem partialX_const_smul {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (c : ℝ) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialX Ω (fun q ↦ c • f q) p = c • partialX Ω f p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.const_smul c)
  change partialX Ω (fun q ↦ c • f q) p = _ at h; rw [h]; rfl

/-- Product rule for `partialT` on scalar functions. -/
theorem partialT_mul {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialT Ω (fun q ↦ f q * g q) p = partialT Ω f p * g p + f p * partialT Ω g p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.mul hg.hasFDerivWithinAt)
  change partialT Ω (fun q ↦ f q * g q) p = _ at h; rw [h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    partialT_def]; ring

/-- Product rule for `partialX` on scalar functions. -/
theorem partialX_mul {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hf : DifferentiableWithinAt ℝ f Ω p) (hg : DifferentiableWithinAt ℝ g Ω p) :
    partialX Ω (fun q ↦ f q * g q) p = partialX Ω f p * g p + f p * partialX Ω g p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp (hf.hasFDerivWithinAt.mul hg.hasFDerivWithinAt)
  change partialX Ω (fun q ↦ f q * g q) p = _ at h; rw [h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    partialX_def]; ring

/-- Scalar chain rule for `partialT`. -/
theorem partialT_comp_scalar {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hg : HasDerivAt g g' (f p)) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialT Ω (fun q ↦ g (f q)) p = g' * partialT Ω f p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp
    (hg.hasFDerivAt.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt)
  change partialT Ω (fun q ↦ g (f q)) p = _ at h; rw [h]; simp [partialT_def, mul_comm]

/-- Scalar chain rule for `partialX`. -/
theorem partialX_comp_scalar {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {p : ℝ × ℝ} (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω)
    (hg : HasDerivAt g g' (f p)) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialX Ω (fun q ↦ g (f q)) p = g' * partialX Ω f p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp
    (hg.hasFDerivAt.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt)
  change partialX Ω (fun q ↦ g (f q)) p = _ at h; rw [h]; simp [partialX_def, mul_comm]

/-- Time-only chain rule $\partial_t (g \circ \mathrm{fst})(p) = g'(p_1)$. -/
theorem partialT_comp_fst {Ω : Set (ℝ × ℝ)} {g : ℝ → E} {g' : E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (hg : HasDerivAt g g' p.1) :
    partialT Ω (fun q ↦ g q.1) p = g' := by
  have hcomp := hg.hasFDerivAt.comp_hasFDerivWithinAt p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt (s := Ω))
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp hcomp
  change partialT Ω (fun q ↦ g q.1) p = _ at h; rw [h]; simp

/-- Spatial vanishing $\partial_x (g \circ \mathrm{fst})(p) = 0$. -/
theorem partialX_comp_fst {Ω : Set (ℝ × ℝ)} {g : ℝ → E} {g' : E} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (hg : HasDerivAt g g' p.1) :
    partialX Ω (fun q ↦ g q.1) p = 0 := by
  have hcomp := hg.hasFDerivAt.comp_hasFDerivWithinAt p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt (s := Ω))
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp hcomp
  change partialX Ω (fun q ↦ g q.1) p = _ at h; rw [h]; simp

/-- Temporal slice derivative along `t ↦ (t, x₀)` in `halfStripDomain L`. -/
theorem hasDerivWithinAt_slice_t_halfStrip {L : ℝ} {f : ℝ × ℝ → E} {t₀ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc 0 L)
    (hf : DifferentiableWithinAt ℝ f (halfStripDomain L) (t₀, x₀)) :
    HasDerivWithinAt (fun t ↦ f (t, x₀)) (partialT (halfStripDomain L) f (t₀, x₀))
      (Set.Ici 0) t₀ := by
  have hinj : Set.MapsTo (fun t : ℝ ↦ (t, x₀)) (Set.Ici 0) (halfStripDomain L) :=
    fun t ht ↦ ⟨ht, hx₀⟩
  have hγ : HasDerivWithinAt (fun t : ℝ ↦ (t, x₀)) (1, 0) (Set.Ici 0) t₀ :=
    (hasDerivAt_id t₀).hasDerivWithinAt.prodMk (hasDerivAt_const t₀ x₀).hasDerivWithinAt
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hγ hinj

/-- Spatial slice derivative along `x ↦ (t₀, x)` in `halfStripDomain L`. -/
theorem hasDerivWithinAt_slice_x_halfStrip {L : ℝ} {f : ℝ × ℝ → E} {t₀ x₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hf : DifferentiableWithinAt ℝ f (halfStripDomain L) (t₀, x₀)) :
    HasDerivWithinAt (fun x ↦ f (t₀, x)) (partialX (halfStripDomain L) f (t₀, x₀))
      (Set.Icc 0 L) x₀ := by
  have hinj : Set.MapsTo (fun x : ℝ ↦ (t₀, x)) (Set.Icc 0 L) (halfStripDomain L) :=
    fun x hx ↦ ⟨ht₀, hx⟩
  have hγ : HasDerivWithinAt (fun x : ℝ ↦ (t₀, x)) (0, 1) (Set.Icc 0 L) x₀ :=
    (hasDerivAt_const x₀ t₀).hasDerivWithinAt.prodMk (hasDerivAt_id x₀).hasDerivWithinAt
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt x₀ hγ hinj

/-- Temporal slice derivative along `t ↦ (t, x₀)` in `fullStripDomain L`. -/
theorem hasDerivAt_slice_t_fullStrip {L : ℝ} {f : ℝ × ℝ → E} {t₀ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc 0 L)
    (hf : DifferentiableWithinAt ℝ f (fullStripDomain L) (t₀, x₀)) :
    HasDerivAt (fun t ↦ f (t, x₀)) (partialT (fullStripDomain L) f (t₀, x₀)) t₀ := by
  rw [← hasDerivWithinAt_univ]
  have hinj : Set.MapsTo (fun t : ℝ ↦ (t, x₀)) Set.univ (fullStripDomain L) :=
    fun _ _ ↦ ⟨trivial, hx₀⟩
  have hγ : HasDerivWithinAt (fun t : ℝ ↦ (t, x₀)) (1, 0) Set.univ t₀ :=
    (hasDerivAt_id t₀).hasDerivWithinAt.prodMk (hasDerivAt_const t₀ x₀).hasDerivWithinAt
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hγ hinj

/-- Extended-real $C^1$ supremum norm
$\sup_{p \in \Omega}(\|f(p)\|_e + \|\partial_t f(p)\|_e + \|\partial_x f(p)\|_e)$ on $\Omega$. -/
def eC1NormOn (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) : ENNReal :=
  ⨆ p ∈ Ω, (‖f p‖ₑ + ‖partialT Ω f p‖ₑ + ‖partialX Ω f p‖ₑ)

theorem eC1NormOn_def (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) :
    eC1NormOn Ω f = ⨆ p ∈ Ω, (‖f p‖ₑ + ‖partialT Ω f p‖ₑ + ‖partialX Ω f p‖ₑ) := rfl

/-- Real-valued $C^1$ norm on $\Omega$, guarded by `MemBC1On`. -/
def c1NormOn (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) : ℝ := (eC1NormOn Ω f).toReal

theorem c1NormOn_def (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) :
    c1NormOn Ω f = (eC1NormOn Ω f).toReal := rfl

/-- Nonnegativity of `c1NormOn`. -/
theorem c1NormOn_nonneg (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) : 0 ≤ c1NormOn Ω f :=
  ENNReal.toReal_nonneg

/-- Membership in $BC^1(\Omega; E)$: $C^1$ on $\Omega$ with finite `eC1NormOn`. -/
def MemBC1On (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ eC1NormOn Ω f < ⊤

theorem memBC1On_def (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) :
    MemBC1On Ω f ↔ ContDiffOn ℝ 1 f Ω ∧ eC1NormOn Ω f < ⊤ := Iff.rfl

/-- Pointwise bound $\|f(p)\| + \|\partial_t f(p)\| + \|\partial_x f(p)\| \le \|f\|_{C^1(\Omega)}$
for $f \in BC^1(\Omega; E)$ and $p \in \Omega$. -/
theorem norm_add_partials_le_c1NormOn {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E}
    (hf : MemBC1On Ω f) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ‖f p‖ + ‖partialT Ω f p‖ + ‖partialX Ω f p‖ ≤ c1NormOn Ω f := by
  have hle : ‖f p‖ₑ + ‖partialT Ω f p‖ₑ + ‖partialX Ω f p‖ₑ ≤ eC1NormOn Ω f :=
    le_biSup (fun q ↦ ‖f q‖ₑ + ‖partialT Ω f q‖ₑ + ‖partialX Ω f q‖ₑ) hp
  have hreal : ENNReal.ofReal (‖f p‖ + ‖partialT Ω f p‖ + ‖partialX Ω f p‖) =
      ‖f p‖ₑ + ‖partialT Ω f p‖ₑ + ‖partialX Ω f p‖ₑ := by
    rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
  rw [← hreal] at hle; rw [c1NormOn_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).mp hle

/-- Criterion for `MemBC1On` and `c1NormOn Ω f ≤ B` from a uniform pointwise bound $B \ge 0$. -/
theorem memBC1On_and_c1NormOn_le_of_bound {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {B : ℝ}
    (hcd : ContDiffOn ℝ 1 f Ω) (hB : 0 ≤ B)
    (hbnd : ∀ p ∈ Ω, ‖f p‖ + ‖partialT Ω f p‖ + ‖partialX Ω f p‖ ≤ B) :
    MemBC1On Ω f ∧ c1NormOn Ω f ≤ B := by
  have he : eC1NormOn Ω f ≤ ENNReal.ofReal B := by
    rw [eC1NormOn_def]
    refine iSup₂_le fun p hp ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbnd p hp)
  refine ⟨⟨hcd, lt_of_le_of_lt he ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [c1NormOn_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB)

end SpacetimeCalculus

/-! ### 2. Two-Component Euclidean Vector Helpers -/

section EuclideanVec2

/-- Two-component vector $(x_0, x_1)^T$ in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2OfComponents (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x₀ • EuclideanSpace.single 0 (1 : ℝ) + x₁ • EuclideanSpace.single 1 (1 : ℝ)

theorem vec2OfComponents_def (x₀ x₁ : ℝ) :
    vec2OfComponents x₀ x₁ =
      x₀ • EuclideanSpace.single 0 (1 : ℝ) + x₁ • EuclideanSpace.single 1 (1 : ℝ) := rfl

@[simp, grind =]
theorem vec2OfComponents_zero_apply (x₀ x₁ : ℝ) : vec2OfComponents x₀ x₁ 0 = x₀ := by
  simp [vec2OfComponents_def]

@[simp, grind =]
theorem vec2OfComponents_one_apply (x₀ x₁ : ℝ) : vec2OfComponents x₀ x₁ 1 = x₁ := by
  simp [vec2OfComponents_def]

@[simp, grind =]
theorem vec2OfComponents_zero_zero : vec2OfComponents 0 0 = 0 := by
  simp [vec2OfComponents_def]

@[simp, grind =]
theorem vec2OfComponents_eta (v : EuclideanSpace ℝ (Fin 2)) :
    vec2OfComponents (v 0) (v 1) = v := by
  ext i; fin_cases i <;> simp

/-- $C^n$ regularity of `vec2OfComponents` from componentwise $C^n$ regularity. -/
theorem contDiffOn_vec2OfComponents {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω) :
    ContDiffOn ℝ n (fun q ↦ vec2OfComponents (f q) (g q)) Ω :=
  (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)

/-- Coordinate projection of a $C^n$ `EuclideanSpace ℝ (Fin 2)` map is $C^n$. -/
theorem contDiffOn_coord_of_euclidean2 {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hm : ContDiffOn ℝ n m Ω) (i : Fin 2) :
    ContDiffOn ℝ n (fun q ↦ m q i) Ω :=
  ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp_contDiffOn
    hm

theorem partialT_euclidean2_apply {Ω : Set (ℝ × ℝ)}
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (hm : DifferentiableWithinAt ℝ m Ω p) (i : Fin 2) :
    partialT Ω m p i = partialT Ω (fun q ↦ m q i) p := by
  have h := partialT_eq_of_hasFDerivWithinAt hΩ hp
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p hm.hasFDerivWithinAt)
  change partialT Ω (fun q ↦ m q i) p = _ at h; exact h.symm

theorem partialX_euclidean2_apply {Ω : Set (ℝ × ℝ)}
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (hm : DifferentiableWithinAt ℝ m Ω p) (i : Fin 2) :
    partialX Ω m p i = partialX Ω (fun q ↦ m q i) p := by
  have h := partialX_eq_of_hasFDerivWithinAt hΩ hp
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p hm.hasFDerivWithinAt)
  change partialX Ω (fun q ↦ m q i) p = _ at h; exact h.symm

end EuclideanVec2

end Papers.arxiv_2207_09116

end
