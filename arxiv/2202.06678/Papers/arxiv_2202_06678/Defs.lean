module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosanna Campagna and Costanza Conti,
   "Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines", arXiv:2202.06678 (v1),
   https://arxiv.org/abs/2202.06678. Original paper copyright (c) 2022 Rosanna Campagna and
   Costanza Conti, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exponential-Polynomial Spaces, Difference Operators, and HP-Spline Penalty Matrices

This module develops the foundational function spaces, exponential second-order finite-difference
operators, and discrete penalty matrices underlying penalized hyperbolic-polynomial splines
(HP-splines):

1. **Exponential-polynomial and cubic polynomial spaces (`expPolySpace2`, `expPolySpace4`,
   `cubicPolySpace`)**: the generators $x \mapsto e^{\alpha x}$ and $x \mapsto x e^{\alpha x}$,
   the two-dimensional space
   $\mathbb{E}_{2,\alpha} = \mathrm{span}\{e^{\alpha x}, x e^{\alpha x}\}$, the four-generator
   hyperbolic-polynomial segment space
   $\mathbb{E}_{4,\alpha} = \mathrm{span}\{e^{\alpha x}, x e^{\alpha x}, e^{-\alpha x},
   x e^{-\alpha x}\}$, and the classical cubic polynomial space
   $\mathrm{span}\{1, x, x^2, x^3\}$, together with explicit coordinate characterizations,
   translation invariance, zero-counting uniqueness via Rolle's theorem, interval restriction
   injectivity, and exact `Module.finrank` formulas globally on `ℝ` and on `[a, b]` (`a < b`).
2. **Exponential second-order difference operators (`expDiff2Fun`, `expDiff2Seq`,
   `expDiff2Fin`)**: the backward second-order exponential difference operator
   $\Delta_2^{h,\alpha}$ acting on functions `ℝ → ℝ`, bi-infinite sequences `ℤ → ℝ`, and finite
   coefficient vectors `Fin (n + 2) → ℝ`, with linearity, annihilation of $\mathbb{E}_{2,-\alpha}$,
   non-annihilation of $e^{\alpha x}$ when $h \ne 0$ and $\alpha \ne 0$, $\alpha = 0$ reduction to
   standard second differences, and exact two-parameter kernel characterizations.
3. **Discrete HP-spline penalty matrices (`hpPenaltyMatrix`, `displayedPenaltyMatrix`)**: both
   the operator-consistent band matrix representing `expDiff2Fin` in the penalized objective and
   normal equations and the literal displayed band matrix, together with matrix-vector product
   formulas, quadratic penalty identity, kernel descriptions, coincidence at $\alpha = 0$, and the
   exact scalar-rescaling / frequency-sign comparison
   `displayedPenaltyMatrix n h α = Real.exp (-2 * α * h) • hpPenaltyMatrix n h (-α)`.

## Main declarations

* `expGen₀`, `expGen₀_def`, `expGen₁`, `expGen₁_def`, `expPolySpace2`, `mem_expPolySpace2_iff`,
  `comp_sub_mem_expPolySpace2`, `eq_zero_of_mem_expPolySpace2_of_eval_eq_zero`,
  `finrank_expPolySpace2`
* `expPolySpace4`, `expPolySpace4_eq_sup`, `mem_expPolySpace4_iff`, `comp_sub_mem_expPolySpace4`,
  `eq_zero_of_mem_expPolySpace4_of_four_zeros`, `eq_zero_of_mem_expPolySpace4_of_eqOn_Icc`,
  `finrank_expPolySpace4_of_ne_zero`, `finrank_map_funLeft_Icc_expPolySpace4_of_ne_zero`
* `cubicPolySpace`, `mem_cubicPolySpace_iff`, `expPolySpace4_zero_le_cubicPolySpace`,
  `comp_sub_mem_cubicPolySpace`, `eq_zero_of_mem_cubicPolySpace_of_four_zeros`,
  `eq_zero_of_mem_cubicPolySpace_of_eqOn_Icc`, `finrank_cubicPolySpace`,
  `finrank_map_funLeft_Icc_cubicPolySpace`
* `expDiff2Fun`, `expDiff2Fun_eq_zero_of_mem_expPolySpace2_neg`,
  `expDiff2Fun_neg_eq_zero_of_mem_expPolySpace2`, `expDiff2Fun_expGen₀_ne_zero`
* `expDiff2Seq`, `expDiff2Seq_eq_zero_iff`, `expDiff2Fin`, `expDiff2Seq_natCast_add_two`,
  `expDiff2Fin_eq_zero_iff`
* `hpPenaltyMatrix`, `hpPenaltyMatrix_mulVec`, `dotProduct_hpPenaltyMatrix_mulVec`,
  `hpPenaltyMatrix_mulVec_eq_zero_iff`, `displayedPenaltyMatrix`,
  `displayedPenaltyMatrix_zero_eq_hpPenaltyMatrix`,
  `displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg`

## Source correspondence

* Section 1, Eq. `\eqref{def:E4}` (, lines 128--130, 180, 183,
  237): `expGen₀`, `expGen₁`, `expPolySpace2`, `expPolySpace4`, `cubicPolySpace`, and their
  algebraic/dimension properties.
* Section 1, Eq. `\eqref{def:problemEP}` (, lines 140,
  144--147, 173--180) and Section 3 (, lines 271--273, 297--318): `expDiff2Fun`,
  `expDiff2Seq`, `expDiff2Fin`, `hpPenaltyMatrix`, and `displayedPenaltyMatrix`.

## Formalization Notes

* Penalty matrix band ordering (Section 1, lines 173--179 vs. Eq. `\eqref{def:problemEP}` and
  Section 3, lines 302--305, 314--318): the minimization objective `\eqref{def:problemEP}`, the
  sequence operator definition on line 147, and the proofs in Section 3 use the difference entries
  $(\Delta_2^{h,\alpha} \mathbf{a})_{r+2} = e^{-2\alpha h} a_r - 2 e^{-\alpha h} a_{r+1} +
  a_{r+2}$ (formalized as `hpPenaltyMatrix`), whereas the displayed $n \times (n + 2)$ matrix on
  lines 173--179 lists the row band entries in reversed order
  $[1, -2 e^{-\alpha h}, e^{-2\alpha h}]$ (formalized as `displayedPenaltyMatrix`). Both matrices
  are formalized and related by `displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg` and
  `displayedPenaltyMatrix_zero_eq_hpPenaltyMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2202_06678

/-! ### 1. Exponential-Polynomial and Cubic Polynomial Function Spaces -/

/-- Zeroth exponential-polynomial generator $x \mapsto e^{\alpha x}$ of frequency `α : ℝ`. -/
noncomputable def expGen₀ (α : ℝ) : ℝ → ℝ := fun x ↦ Real.exp (α * x)

theorem expGen₀_def (α : ℝ) : expGen₀ α = fun x ↦ Real.exp (α * x) := rfl

@[simp, grind =]
theorem expGen₀_apply (α x : ℝ) : expGen₀ α x = Real.exp (α * x) := rfl

/-- At zero frequency, `expGen₀ 0` is the constant function `1`. -/
@[simp]
theorem expGen₀_zero : expGen₀ 0 = fun _ ↦ 1 := by ext x; simp

/-- First exponential-polynomial generator $x \mapsto x e^{\alpha x}$ of frequency `α : ℝ`. -/
noncomputable def expGen₁ (α : ℝ) : ℝ → ℝ := fun x ↦ x * Real.exp (α * x)

theorem expGen₁_def (α : ℝ) : expGen₁ α = fun x ↦ x * Real.exp (α * x) := rfl

@[simp, grind =]
theorem expGen₁_apply (α x : ℝ) : expGen₁ α x = x * Real.exp (α * x) := rfl

/-- At zero frequency, `expGen₁ 0` is the identity function `x ↦ x`. -/
@[simp]
theorem expGen₁_zero : expGen₁ 0 = fun x ↦ x := by ext x; simp

/-- Two-dimensional exponential-polynomial space
$\mathbb{E}_{2,\alpha} = \mathrm{span}_{\mathbb{R}}\{e^{\alpha x}, x e^{\alpha x}\}$ inside
`ℝ → ℝ`. -/
noncomputable def expPolySpace2 (α : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {expGen₀ α, expGen₁ α}

theorem expPolySpace2_def (α : ℝ) :
    expPolySpace2 α = Submodule.span ℝ {expGen₀ α, expGen₁ α} := rfl

/-- The generator `expGen₀ α` belongs to `expPolySpace2 α`. -/
theorem expGen₀_mem_expPolySpace2 (α : ℝ) : expGen₀ α ∈ expPolySpace2 α :=
  Submodule.subset_span (by simp)

/-- The generator `expGen₁ α` belongs to `expPolySpace2 α`. -/
theorem expGen₁_mem_expPolySpace2 (α : ℝ) : expGen₁ α ∈ expPolySpace2 α :=
  Submodule.subset_span (by simp)

@[simp, grind =]
theorem mem_expPolySpace2_iff {α : ℝ} {f : ℝ → ℝ} :
    f ∈ expPolySpace2 α ↔
      ∃ c₀ c₁ : ℝ, ∀ x : ℝ, f x = (c₀ + c₁ * x) * Real.exp (α * x) := by
  rw [expPolySpace2_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨c₀, c₁, fun x ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expGen₀_apply, expGen₁_apply]; ring
  · rintro ⟨c₀, c₁, hf⟩
    refine ⟨c₀, c₁, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expGen₀_apply, expGen₁_apply, hf x]
    ring

/-- The space `expPolySpace2 α` is invariant under right translation `x ↦ f (x - τ)`. -/
theorem comp_sub_mem_expPolySpace2 {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 α) (τ : ℝ) :
    (fun x ↦ f (x - τ)) ∈ expPolySpace2 α := by
  rcases mem_expPolySpace2_iff.mp hf with ⟨c₀, c₁, hfc⟩
  refine mem_expPolySpace2_iff.mpr
    ⟨(c₀ - c₁ * τ) * Real.exp (-α * τ), c₁ * Real.exp (-α * τ), fun x ↦ ?_⟩
  rw [hfc (x - τ), show α * (x - τ) = α * x + -α * τ by ring, Real.exp_add]; ring

/-- The space `expPolySpace2 α` is invariant under left translation `x ↦ f (x + τ)`. -/
theorem comp_add_mem_expPolySpace2 {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 α) (τ : ℝ) :
    (fun x ↦ f (x + τ)) ∈ expPolySpace2 α := by
  simpa [sub_neg_eq_add] using comp_sub_mem_expPolySpace2 hf (-τ)

/-- Any function in `expPolySpace2 α` vanishing at two distinct points `x₁ ≠ x₂` is identically
zero on `ℝ`. -/
theorem eq_zero_of_mem_expPolySpace2_of_eval_eq_zero {α : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ expPolySpace2 α) {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) (h₁ : f x₁ = 0) (h₂ : f x₂ = 0) :
    f = 0 := by
  rcases mem_expPolySpace2_iff.mp hf with ⟨c₀, c₁, hfc⟩
  have hl₁ : c₀ + c₁ * x₁ = 0 := (mul_eq_zero.mp (hfc x₁ ▸ h₁)).resolve_right (Real.exp_ne_zero _)
  have hl₂ : c₀ + c₁ * x₂ = 0 := (mul_eq_zero.mp (hfc x₂ ▸ h₂)).resolve_right (Real.exp_ne_zero _)
  have hc₁ : c₁ = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hne) (by linarith)
  have hc₀ : c₀ = 0 := by linarith [hc₁ ▸ hl₁]
  ext x; simp [hfc x, hc₀, hc₁]

/-- Finite-dimensionality of `expPolySpace2 α` over `ℝ` for every `α : ℝ`. -/
instance instFiniteExpPolySpace2 (α : ℝ) : Module.Finite ℝ (expPolySpace2 α) :=
  Module.Finite.span_of_finite ℝ (Set.toFinite _)

/-- For every real frequency `α : ℝ` (including `α = 0`), `expPolySpace2 α` has dimension `2`. -/
theorem finrank_expPolySpace2 (α : ℝ) : Module.finrank ℝ (expPolySpace2 α) = 2 := by
  let v : Fin 2 → ℝ → ℝ := ![expGen₀ α, expGen₁ α]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_fun hg 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, expGen₀_apply, expGen₁_apply,
      mul_zero, Real.exp_zero, mul_one, add_zero] at h0
    have h1 := congr_fun hg 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, expGen₀_apply, expGen₁_apply,
      h0, zero_mul, zero_add, mul_one, one_mul] at h1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range v = {expGen₀ α, expGen₁ α} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [expPolySpace2_def, ← hrange, finrank_span_eq_card hv_li, Fintype.card_fin]

/-- Four-generator hyperbolic-polynomial space
$\mathbb{E}_{4,\alpha} = \mathrm{span}_{\mathbb{R}}\{e^{\alpha x}, x e^{\alpha x}, e^{-\alpha x},
x e^{-\alpha x}\}$ inside `ℝ → ℝ`. -/
noncomputable def expPolySpace4 (α : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {expGen₀ α, expGen₁ α, expGen₀ (-α), expGen₁ (-α)}

theorem expPolySpace4_def (α : ℝ) :
    expPolySpace4 α = Submodule.span ℝ {expGen₀ α, expGen₁ α, expGen₀ (-α), expGen₁ (-α)} := rfl

/-- Decomposition of `expPolySpace4 α` as the supremum `expPolySpace2 α ⊔ expPolySpace2 (-α)`. -/
theorem expPolySpace4_eq_sup (α : ℝ) :
    expPolySpace4 α = expPolySpace2 α ⊔ expPolySpace2 (-α) := by
  have hset : ({expGen₀ α, expGen₁ α, expGen₀ (-α), expGen₁ (-α)} : Set (ℝ → ℝ)) =
      {expGen₀ α, expGen₁ α} ∪ {expGen₀ (-α), expGen₁ (-α)} := by
    ext f; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [expPolySpace4_def, hset, Submodule.span_union, ← expPolySpace2_def, ← expPolySpace2_def]

/-- Sign symmetry $\mathbb{E}_{4,-\alpha} = \mathbb{E}_{4,\alpha}$. -/
@[simp]
theorem expPolySpace4_neg (α : ℝ) : expPolySpace4 (-α) = expPolySpace4 α := by
  rw [expPolySpace4_eq_sup, neg_neg, sup_comm, ← expPolySpace4_eq_sup]

/-- At zero frequency, `expPolySpace4 0` collapses to `expPolySpace2 0`. -/
theorem expPolySpace4_zero : expPolySpace4 0 = expPolySpace2 0 := by
  rw [expPolySpace4_eq_sup, neg_zero, sup_idem]

/-- Inclusion $\mathbb{E}_{2,\alpha} \le \mathbb{E}_{4,\alpha}$. -/
theorem expPolySpace2_le_expPolySpace4 (α : ℝ) : expPolySpace2 α ≤ expPolySpace4 α := by
  rw [expPolySpace4_eq_sup]; exact le_sup_left

/-- Inclusion $\mathbb{E}_{2,-\alpha} \le \mathbb{E}_{4,\alpha}$. -/
theorem expPolySpace2_neg_le_expPolySpace4 (α : ℝ) : expPolySpace2 (-α) ≤ expPolySpace4 α := by
  rw [expPolySpace4_eq_sup]; exact le_sup_right

@[simp, grind =]
theorem mem_expPolySpace4_iff {α : ℝ} {f : ℝ → ℝ} :
    f ∈ expPolySpace4 α ↔
      ∃ c₀ c₁ d₀ d₁ : ℝ, ∀ x : ℝ,
        f x = (c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x) := by
  rw [expPolySpace4_eq_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    rcases mem_expPolySpace2_iff.mp hg with ⟨c₀, c₁, hgc⟩
    rcases mem_expPolySpace2_iff.mp hh with ⟨d₀, d₁, hhc⟩
    exact ⟨c₀, c₁, d₀, d₁, fun x ↦ by simp [Pi.add_apply, hgc x, hhc x]⟩
  · rintro ⟨c₀, c₁, d₀, d₁, hf⟩
    refine ⟨fun x ↦ (c₀ + c₁ * x) * Real.exp (α * x),
      mem_expPolySpace2_iff.mpr ⟨c₀, c₁, fun _ ↦ rfl⟩,
      fun x ↦ (d₀ + d₁ * x) * Real.exp (-α * x),
      mem_expPolySpace2_iff.mpr ⟨d₀, d₁, fun _ ↦ rfl⟩, ?_⟩
    ext x
    simp [Pi.add_apply, hf x]

/-- The space `expPolySpace4 α` is invariant under right translation `x ↦ f (x - τ)`. -/
theorem comp_sub_mem_expPolySpace4 {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace4 α) (τ : ℝ) :
    (fun x ↦ f (x - τ)) ∈ expPolySpace4 α := by
  rw [expPolySpace4_eq_sup, Submodule.mem_sup] at hf ⊢
  rcases hf with ⟨g, hg, h, hh, rfl⟩
  exact ⟨fun x ↦ g (x - τ), comp_sub_mem_expPolySpace2 hg τ,
    fun x ↦ h (x - τ), comp_sub_mem_expPolySpace2 hh τ, rfl⟩

/-- The space `expPolySpace4 α` is invariant under left translation `x ↦ f (x + τ)`. -/
theorem comp_add_mem_expPolySpace4 {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace4 α) (τ : ℝ) :
    (fun x ↦ f (x + τ)) ∈ expPolySpace4 α := by
  simpa [sub_neg_eq_add] using comp_sub_mem_expPolySpace4 hf (-τ)

private lemma hasDerivAt_affine_mul_exp (a b β x : ℝ) :
    HasDerivAt (fun t ↦ (a + b * t) * Real.exp (β * t))
      ((β * a + b + β * b * x) * Real.exp (β * x)) x := by
  have hlin : HasDerivAt (fun t ↦ a + b * t) (0 + b * 1) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  have hexp : HasDerivAt (fun t ↦ Real.exp (β * t)) (Real.exp (β * x) * (β * 1)) x :=
    ((hasDerivAt_id x).const_mul β).exp
  convert hlin.mul hexp using 1
  ring

private lemma rolle_zero_of_hasDerivAt {g g' : ℝ → ℝ} (hd : ∀ x : ℝ, HasDerivAt g (g' x) x)
    {u v : ℝ} (huv : u < v) (hu : g u = 0) (hv : g v = 0) :
    ∃ ξ ∈ Set.Ioo u v, g' ξ = 0 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  exact exists_hasDerivAt_eq_zero huv hcont.continuousOn (hu.trans hv.symm) fun x _ ↦ hd x

private lemma expPolySpace4_coeffs_eq_zero_of_four_zeros {α : ℝ} (hα : α ≠ 0)
    {c₀ c₁ d₀ d₁ t₀ t₁ t₂ t₃ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hz0 : (c₀ + c₁ * t₀) * Real.exp (α * t₀) + (d₀ + d₁ * t₀) * Real.exp (-α * t₀) = 0)
    (hz1 : (c₀ + c₁ * t₁) * Real.exp (α * t₁) + (d₀ + d₁ * t₁) * Real.exp (-α * t₁) = 0)
    (hz2 : (c₀ + c₁ * t₂) * Real.exp (α * t₂) + (d₀ + d₁ * t₂) * Real.exp (-α * t₂) = 0)
    (hz3 : (c₀ + c₁ * t₃) * Real.exp (α * t₃) + (d₀ + d₁ * t₃) * Real.exp (-α * t₃) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ d₀ = 0 ∧ d₁ = 0 := by
  let g : ℝ → ℝ := fun x ↦ (c₀ + c₁ * x) * Real.exp (2 * α * x) + (d₀ + d₁ * x)
  let g₁ : ℝ → ℝ := fun x ↦ (2 * α * c₀ + c₁ + 2 * α * c₁ * x) * Real.exp (2 * α * x) + d₁
  let g₂ : ℝ → ℝ :=
    fun x ↦ (4 * α ^ 2 * c₀ + 4 * α * c₁ + 4 * α ^ 2 * c₁ * x) * Real.exp (2 * α * x)
  have hg_eq : ∀ x : ℝ, g x = Real.exp (α * x) *
      ((c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x)) := by
    intro x
    have hexp2 : Real.exp (α * x) * Real.exp (α * x) = Real.exp (2 * α * x) := by
      rw [← Real.exp_add]; ring_nf
    have hexp0 : Real.exp (α * x) * Real.exp (-α * x) = 1 := by rw [← Real.exp_add]; simp
    calc
      g x = (c₀ + c₁ * x) * (Real.exp (α * x) * Real.exp (α * x)) +
          (d₀ + d₁ * x) * (Real.exp (α * x) * Real.exp (-α * x)) := by
        dsimp only [g]; rw [hexp2, hexp0, mul_one]
      _ = Real.exp (α * x) *
          ((c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x)) := by ring
  have hgz0 : g t₀ = 0 := by rw [hg_eq, hz0, mul_zero]
  have hgz1 : g t₁ = 0 := by rw [hg_eq, hz1, mul_zero]
  have hgz2 : g t₂ = 0 := by rw [hg_eq, hz2, mul_zero]
  have hgz3 : g t₃ = 0 := by rw [hg_eq, hz3, mul_zero]
  have hdg : ∀ x : ℝ, HasDerivAt g (g₁ x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t ↦ d₀ + d₁ * t) (0 + d₁ * 1) x :=
      (hasDerivAt_const x d₀).add ((hasDerivAt_id x).const_mul d₁)
    convert (hasDerivAt_affine_mul_exp c₀ c₁ (2 * α) x).add hlin using 1
    simp only [g₁]; ring
  have hdg₁ : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := fun x ↦ by
    convert (hasDerivAt_affine_mul_exp (2 * α * c₀ + c₁) (2 * α * c₁) (2 * α) x).add
      (hasDerivAt_const x d₁) using 1
    simp only [g₂]; ring
  rcases rolle_zero_of_hasDerivAt hdg h01 hgz0 hgz1 with ⟨u₀, hu₀, hgu₀⟩
  rcases rolle_zero_of_hasDerivAt hdg h12 hgz1 hgz2 with ⟨u₁, hu₁, hgu₁⟩
  rcases rolle_zero_of_hasDerivAt hdg h23 hgz2 hgz3 with ⟨u₂, hu₂, hgu₂⟩
  rcases rolle_zero_of_hasDerivAt hdg₁ (lt_trans hu₀.2 hu₁.1) hgu₀ hgu₁ with ⟨v₀, hv₀, hgv₀⟩
  rcases rolle_zero_of_hasDerivAt hdg₁ (lt_trans hu₁.2 hu₂.1) hgu₁ hgu₂ with ⟨v₁, hv₁, hgv₁⟩
  have hv_ne : v₀ ≠ v₁ := ne_of_lt (lt_trans hv₀.2 hv₁.1)
  have hg₂_mem : g₂ ∈ expPolySpace2 (2 * α) :=
    mem_expPolySpace2_iff.mpr ⟨4 * α ^ 2 * c₀ + 4 * α * c₁, 4 * α ^ 2 * c₁, fun _ ↦ rfl⟩
  have hg₂_zero : g₂ = 0 := eq_zero_of_mem_expPolySpace2_of_eval_eq_zero hg₂_mem hv_ne hgv₀ hgv₁
  have hv_at0 : 4 * α ^ 2 * c₀ + 4 * α * c₁ = 0 := by simpa [g₂] using congr_fun hg₂_zero 0
  have hv_at1 : 4 * α ^ 2 * c₀ + 4 * α * c₁ + 4 * α ^ 2 * c₁ = 0 := by
    simpa [g₂] using congr_fun hg₂_zero 1
  have hα2 : 4 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  have hc₁ : c₁ = 0 := mul_left_cancel₀ hα2 (by linarith)
  have hc₀ : c₀ = 0 := mul_left_cancel₀ hα2 (by rw [hc₁, mul_zero, add_zero] at hv_at0; linarith)
  have hd0 : d₀ + d₁ * t₀ = 0 := by linarith [show g t₀ = d₀ + d₁ * t₀ by simp [g, hc₀, hc₁], hgz0]
  have hd1 : d₀ + d₁ * t₁ = 0 := by linarith [show g t₁ = d₀ + d₁ * t₁ by simp [g, hc₀, hc₁], hgz1]
  have hd₁ : d₁ = 0 := mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt h01)) (by linarith)
  exact ⟨hc₀, hc₁, by linarith [hd₁ ▸ hd0], hd₁⟩

/-- For nonzero frequency `α ≠ 0`, any function in `expPolySpace4 α` vanishing at four strictly
increasing real points `t₀ < t₁ < t₂ < t₃` is identically zero on `ℝ`. -/
theorem eq_zero_of_mem_expPolySpace4_of_four_zeros {α : ℝ} (hα : α ≠ 0) {f : ℝ → ℝ}
    (hf : f ∈ expPolySpace4 α) {t₀ t₁ t₂ t₃ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (hz0 : f t₀ = 0) (hz1 : f t₁ = 0) (hz2 : f t₂ = 0) (hz3 : f t₃ = 0) :
    f = 0 := by
  rcases mem_expPolySpace4_iff.mp hf with ⟨c₀, c₁, d₀, d₁, hfc⟩
  obtain ⟨hc₀, hc₁, hd₀, hd₁⟩ := expPolySpace4_coeffs_eq_zero_of_four_zeros hα h01 h12 h23
    (hfc t₀ ▸ hz0) (hfc t₁ ▸ hz1) (hfc t₂ ▸ hz2) (hfc t₃ ▸ hz3)
  ext x; simp [hfc x, hc₀, hc₁, hd₀, hd₁]

/-- For nonzero frequency `α ≠ 0` and nontrivial closed interval `[a, b]` (`a < b`), any function
in `expPolySpace4 α` that vanishes on `Set.Icc a b` is identically zero on `ℝ`. -/
theorem eq_zero_of_mem_expPolySpace4_of_eqOn_Icc {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace4 α) (hz : ∀ x ∈ Set.Icc a b, f x = 0) :
    f = 0 := by
  let t₁ : ℝ := a + (b - a) / 3
  let t₂ : ℝ := a + 2 * (b - a) / 3
  exact eq_zero_of_mem_expPolySpace4_of_four_zeros hα hf (t₀ := a) (t₁ := t₁) (t₂ := t₂) (t₃ := b)
    (by dsimp [t₁]; linarith) (by dsimp [t₁, t₂]; linarith) (by dsimp [t₂]; linarith)
    (hz a ⟨le_rfl, hab.le⟩) (hz t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩)
    (hz t₂ ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩) (hz b ⟨hab.le, le_rfl⟩)

/-- Finite-dimensionality of `expPolySpace4 α` over `ℝ` for every `α : ℝ`. -/
instance instFiniteExpPolySpace4 (α : ℝ) : Module.Finite ℝ (expPolySpace4 α) :=
  Module.Finite.span_of_finite ℝ (Set.toFinite _)

/-- At zero frequency, `expPolySpace4 0` has dimension `2` (showing sharpness of `α ≠ 0` in
`finrank_expPolySpace4_of_ne_zero`). -/
theorem finrank_expPolySpace4_zero : Module.finrank ℝ (expPolySpace4 0) = 2 := by
  rw [expPolySpace4_zero, finrank_expPolySpace2]

/-- For nonzero frequency `α ≠ 0`, `expPolySpace4 α` has exact dimension `4`. -/
theorem finrank_expPolySpace4_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    Module.finrank ℝ (expPolySpace4 α) = 4 := by
  let v : Fin 4 → ℝ → ℝ := ![expGen₀ α, expGen₁ α, expGen₀ (-α), expGen₁ (-α)]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have eval_eq : ∀ x : ℝ,
        (g 0 + g 1 * x) * Real.exp (α * x) + (g 2 + g 3 * x) * Real.exp (-α * x) = 0 := by
      intro x
      have hx := congr_fun hg x
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, expGen₀_apply,
        expGen₁_apply] at hx
      linarith
    obtain ⟨hg0, hg1, hg2, hg3⟩ := expPolySpace4_coeffs_eq_zero_of_four_zeros hα
      (t₀ := 0) (t₁ := 1) (t₂ := 2) (t₃ := 3)
      zero_lt_one one_lt_two (by norm_num)
      (eval_eq 0) (eval_eq 1) (eval_eq 2) (eval_eq 3)
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range v = {expGen₀ α, expGen₁ α, expGen₀ (-α), expGen₁ (-α)} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [expPolySpace4_def, ← hrange, finrank_span_eq_card hv_li, Fintype.card_fin]

private lemma finrank_map_funLeft_Icc_eq_of_eqOn {S : Submodule ℝ (ℝ → ℝ)}
    {a b : ℝ} (hinj : ∀ f ∈ S, (∀ x ∈ Set.Icc a b, f x = 0) → f = 0) :
    Module.finrank ℝ (S.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Set.Icc a b → ℝ))) =
      Module.finrank ℝ S := by
  let L : (ℝ → ℝ) →ₗ[ℝ] (Set.Icc a b → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hker : Function.Injective (L.domRestrict S) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext x
    have hfx : ∀ y ∈ Set.Icc a b, f.1 y = 0 := fun y hy ↦ congr_fun hf ⟨y, hy⟩
    exact congr_fun (hinj f.1 f.2 hfx) x
  have hrange : LinearMap.range (L.domRestrict S) = S.map L := by
    ext g
    simp
  rw [← hrange]
  exact (LinearEquiv.ofInjective (L.domRestrict S) hker).finrank_eq.symm

/-- When `α ≠ 0` and `a < b`, the restriction of `expPolySpace4 α` to `Set.Icc a b` has dimension
`4`. -/
theorem finrank_map_funLeft_Icc_expPolySpace4_of_ne_zero {α a b : ℝ} (hα : α ≠ 0) (hab : a < b) :
    Module.finrank ℝ
      ((expPolySpace4 α).map (LinearMap.funLeft ℝ ℝ (Subtype.val : Set.Icc a b → ℝ))) = 4 := by
  rw [finrank_map_funLeft_Icc_eq_of_eqOn
    (fun _ hf hz ↦ eq_zero_of_mem_expPolySpace4_of_eqOn_Icc hα hab hf hz),
    finrank_expPolySpace4_of_ne_zero hα]

/-- Classical four-dimensional cubic polynomial space
$\mathrm{span}_{\mathbb{R}}\{1, x, x^2, x^3\}$ inside `ℝ → ℝ`. -/
def cubicPolySpace : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ ↦ 1, fun x ↦ x, fun x ↦ x ^ 2, fun x ↦ x ^ 3}

theorem cubicPolySpace_def :
    cubicPolySpace = Submodule.span ℝ {fun _ ↦ 1, fun x ↦ x, fun x ↦ x ^ 2, fun x ↦ x ^ 3} :=
  rfl

/-- Finite-dimensionality of `cubicPolySpace` over `ℝ`. -/
instance instFiniteCubicPolySpace : Module.Finite ℝ cubicPolySpace :=
  Module.Finite.span_of_finite ℝ (Set.toFinite _)

@[simp, grind =]
theorem mem_cubicPolySpace_iff {f : ℝ → ℝ} :
    f ∈ cubicPolySpace ↔
      ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ x : ℝ, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
  have hset : ({(fun _ : ℝ ↦ (1 : ℝ)), (fun x : ℝ ↦ x), (fun x : ℝ ↦ x ^ 2),
      (fun x : ℝ ↦ x ^ 3)} : Set (ℝ → ℝ)) =
      {(fun _ : ℝ ↦ (1 : ℝ)), (fun x : ℝ ↦ x)} ∪ {(fun x : ℝ ↦ x ^ 2), (fun x : ℝ ↦ x ^ 3)} := by
    ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [cubicPolySpace_def, hset, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    rw [Submodule.mem_span_pair] at hg hh
    rcases hg with ⟨c₀, c₁, rfl⟩
    rcases hh with ⟨c₂, c₃, rfl⟩
    exact ⟨c₀, c₁, c₂, c₃, fun x ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  · rintro ⟨c₀, c₁, c₂, c₃, hf⟩
    refine ⟨c₀ • (fun _ ↦ 1) + c₁ • (fun x ↦ x), Submodule.mem_span_pair.mpr ⟨c₀, c₁, rfl⟩,
      c₂ • (fun x ↦ x ^ 2) + c₃ • (fun x ↦ x ^ 3), Submodule.mem_span_pair.mpr ⟨c₂, c₃, rfl⟩, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf x]; ring

/-- At zero frequency, the span `expPolySpace4 0` of the four generators is contained in
`cubicPolySpace`. -/
theorem expPolySpace4_zero_le_cubicPolySpace : expPolySpace4 0 ≤ cubicPolySpace := by
  rw [expPolySpace4_zero, expPolySpace2_def, Submodule.span_le, Set.pair_subset_iff, expGen₀_zero,
    expGen₁_zero]
  exact ⟨mem_cubicPolySpace_iff.mpr ⟨1, 0, 0, 0, fun _ ↦ by ring⟩,
    mem_cubicPolySpace_iff.mpr ⟨0, 1, 0, 0, fun _ ↦ by ring⟩⟩

/-- The cubic polynomial space `cubicPolySpace` is invariant under right translation
`x ↦ f (x - τ)`. -/
theorem comp_sub_mem_cubicPolySpace {f : ℝ → ℝ} (hf : f ∈ cubicPolySpace) (τ : ℝ) :
    (fun x ↦ f (x - τ)) ∈ cubicPolySpace := by
  rcases mem_cubicPolySpace_iff.mp hf with ⟨c₀, c₁, c₂, c₃, hfc⟩
  refine mem_cubicPolySpace_iff.mpr ⟨c₀ - c₁ * τ + c₂ * τ ^ 2 - c₃ * τ ^ 3,
    c₁ - 2 * c₂ * τ + 3 * c₃ * τ ^ 2, c₂ - 3 * c₃ * τ, c₃, fun x ↦ ?_⟩
  rw [hfc (x - τ)]; ring

/-- The cubic polynomial space `cubicPolySpace` is invariant under left translation
`x ↦ f (x + τ)`. -/
theorem comp_add_mem_cubicPolySpace {f : ℝ → ℝ} (hf : f ∈ cubicPolySpace) (τ : ℝ) :
    (fun x ↦ f (x + τ)) ∈ cubicPolySpace := by
  simpa [sub_neg_eq_add] using comp_sub_mem_cubicPolySpace hf (-τ)

private lemma cubic_coeffs_eq_zero_of_four_zeros {c₀ c₁ c₂ c₃ t₀ t₁ t₂ t₃ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hz0 : c₀ + c₁ * t₀ + c₂ * t₀ ^ 2 + c₃ * t₀ ^ 3 = 0)
    (hz1 : c₀ + c₁ * t₁ + c₂ * t₁ ^ 2 + c₃ * t₁ ^ 3 = 0)
    (hz2 : c₀ + c₁ * t₂ + c₂ * t₂ ^ 2 + c₃ * t₂ ^ 3 = 0)
    (hz3 : c₀ + c₁ * t₃ + c₂ * t₃ ^ 2 + c₃ * t₃ ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h02 : t₀ < t₂ := lt_trans h01 h12
  have h03 : t₀ < t₃ := lt_trans h02 h23
  have h13 : t₁ < t₃ := lt_trans h12 h23
  have hq1 : c₁ + c₂ * (t₁ + t₀) + c₃ * (t₁ ^ 2 + t₁ * t₀ + t₀ ^ 2) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h01)) (by linarith)
  have hq2 : c₁ + c₂ * (t₂ + t₀) + c₃ * (t₂ ^ 2 + t₂ * t₀ + t₀ ^ 2) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h02)) (by linarith)
  have hq3 : c₁ + c₂ * (t₃ + t₀) + c₃ * (t₃ ^ 2 + t₃ * t₀ + t₀ ^ 2) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h03)) (by linarith)
  have hl2 : c₂ + c₃ * (t₂ + t₁ + t₀) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h12)) (by linarith)
  have hl3 : c₂ + c₃ * (t₃ + t₁ + t₀) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h13)) (by linarith)
  have hc₃ : c₃ = 0 := mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h23)) (by linarith)
  have hc₂ : c₂ = 0 := by linarith [hc₃ ▸ hl2]
  have hc₁ : c₁ = 0 := by rw [hc₂, hc₃] at hq1; linarith
  have hc₀ : c₀ = 0 := by rw [hc₁, hc₂, hc₃] at hz0; linarith
  exact ⟨hc₀, hc₁, hc₂, hc₃⟩

/-- Any cubic polynomial in `cubicPolySpace` vanishing at four strictly increasing points
`t₀ < t₁ < t₂ < t₃` is identically zero on `ℝ`. -/
theorem eq_zero_of_mem_cubicPolySpace_of_four_zeros {f : ℝ → ℝ} (hf : f ∈ cubicPolySpace)
    {t₀ t₁ t₂ t₃ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hz0 : f t₀ = 0) (hz1 : f t₁ = 0) (hz2 : f t₂ = 0) (hz3 : f t₃ = 0) :
    f = 0 := by
  rcases mem_cubicPolySpace_iff.mp hf with ⟨c₀, c₁, c₂, c₃, hfc⟩
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := cubic_coeffs_eq_zero_of_four_zeros h01 h12 h23
    (hfc t₀ ▸ hz0) (hfc t₁ ▸ hz1) (hfc t₂ ▸ hz2) (hfc t₃ ▸ hz3)
  ext x; simp [hfc x, hc₀, hc₁, hc₂, hc₃]

/-- On any nontrivial closed interval `[a, b]` (`a < b`), a cubic polynomial in `cubicPolySpace`
vanishing on `Set.Icc a b` is identically zero on `ℝ`. -/
theorem eq_zero_of_mem_cubicPolySpace_of_eqOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ cubicPolySpace) (hz : ∀ x ∈ Set.Icc a b, f x = 0) :
    f = 0 := by
  let t₁ : ℝ := a + (b - a) / 3
  let t₂ : ℝ := a + 2 * (b - a) / 3
  exact eq_zero_of_mem_cubicPolySpace_of_four_zeros hf (t₀ := a) (t₁ := t₁) (t₂ := t₂) (t₃ := b)
    (by dsimp [t₁]; linarith) (by dsimp [t₁, t₂]; linarith) (by dsimp [t₂]; linarith)
    (hz a ⟨le_rfl, hab.le⟩) (hz t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩)
    (hz t₂ ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩) (hz b ⟨hab.le, le_rfl⟩)

/-- The cubic polynomial space `cubicPolySpace` has exact dimension `4`. -/
theorem finrank_cubicPolySpace : Module.finrank ℝ cubicPolySpace = 4 := by
  let v : Fin 4 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x, fun x ↦ x ^ 2, fun x ↦ x ^ 3]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have eval_eq : ∀ x : ℝ, g 0 + g 1 * x + g 2 * x ^ 2 + g 3 * x ^ 3 = 0 := by
      intro x
      have hx := congr_fun hg x
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
      linarith
    obtain ⟨hg0, hg1, hg2, hg3⟩ := cubic_coeffs_eq_zero_of_four_zeros
      (t₀ := 0) (t₁ := 1) (t₂ := 2) (t₃ := 3)
      zero_lt_one one_lt_two (by norm_num)
      (eval_eq 0) (eval_eq 1) (eval_eq 2) (eval_eq 3)
    intro i
    fin_cases i <;> assumption
  have hrange :
      Set.range v = {fun _ : ℝ ↦ (1 : ℝ), fun x ↦ x, fun x ↦ x ^ 2, fun x ↦ x ^ 3} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [cubicPolySpace_def, ← hrange, finrank_span_eq_card hv_li, Fintype.card_fin]

/-- For `a < b`, the restriction of `cubicPolySpace` to `Set.Icc a b` has dimension `4`. -/
theorem finrank_map_funLeft_Icc_cubicPolySpace {a b : ℝ} (hab : a < b) :
    Module.finrank ℝ
      (cubicPolySpace.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Set.Icc a b → ℝ))) = 4 := by
  rw [finrank_map_funLeft_Icc_eq_of_eqOn
    (fun _ hf hz ↦ eq_zero_of_mem_cubicPolySpace_of_eqOn_Icc hab hf hz), finrank_cubicPolySpace]

/-! ### 2. Exponential Second-Order Difference Operators and Penalty Matrices -/

/-- Backward second-order exponential difference operator $\Delta_2^{h,\alpha}$ on functions
`u : ℝ → ℝ`, defined by
$(\Delta_2^{h,\alpha} u)(x) = u(x) - 2 e^{-\alpha h} u(x - h) + e^{-2\alpha h} u(x - 2h)$. -/
noncomputable def expDiff2Fun (h α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - 2 * Real.exp (-α * h) * u (x - h) + Real.exp (-2 * α * h) * u (x - 2 * h)

theorem expDiff2Fun_def (h α : ℝ) (u : ℝ → ℝ) :
    expDiff2Fun h α u =
      fun x ↦ u x - 2 * Real.exp (-α * h) * u (x - h) + Real.exp (-2 * α * h) * u (x - 2 * h) := rfl

@[simp, grind =]
theorem expDiff2Fun_apply (h α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    expDiff2Fun h α u x =
      u x - 2 * Real.exp (-α * h) * u (x - h) + Real.exp (-2 * α * h) * u (x - 2 * h) := rfl

/-- Additivity of `expDiff2Fun h α` in the function argument. -/
theorem expDiff2Fun_add (h α : ℝ) (u v : ℝ → ℝ) :
    expDiff2Fun h α (u + v) = expDiff2Fun h α u + expDiff2Fun h α v := by
  ext x; simp only [expDiff2Fun_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `expDiff2Fun h α` in the function argument. -/
theorem expDiff2Fun_smul (h α c : ℝ) (u : ℝ → ℝ) :
    expDiff2Fun h α (c • u) = c • expDiff2Fun h α u := by
  ext x; simp only [expDiff2Fun_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Finite-sum linearity of `expDiff2Fun h α`. -/
theorem expDiff2Fun_sum {ι : Type*} (h α : ℝ) (s : Finset ι) (u : ι → ℝ → ℝ) :
    expDiff2Fun h α (∑ i ∈ s, u i) = ∑ i ∈ s, expDiff2Fun h α (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, expDiff2Fun_add, ih, Finset.sum_insert hi]

/-- At zero frequency `α = 0`, `expDiff2Fun h 0` reduces to the classical backward second-order
difference `u x - 2 * u (x - h) + u (x - 2 * h)`. -/
theorem expDiff2Fun_zero (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    expDiff2Fun h 0 u x = u x - 2 * u (x - h) + u (x - 2 * h) := by simp

private lemma exp_mul_exp {a b c : ℝ} (h : a + b = c) :
    Real.exp a * Real.exp b = Real.exp c := by
  rw [← Real.exp_add, h]

private lemma exp_mul_coeff_exp (a d b c : ℝ) (h : a + b = c) :
    Real.exp a * (d * Real.exp b) = d * Real.exp c := by
  rw [← mul_left_comm, exp_mul_exp h]

/-- The exponential difference operator `expDiff2Fun h α` annihilates $x \mapsto e^{-\alpha x}$. -/
@[simp]
theorem expDiff2Fun_expGen₀_neg (h α : ℝ) : expDiff2Fun h α (expGen₀ (-α)) = 0 := by
  ext x
  simp only [expDiff2Fun_apply, expGen₀_apply, Pi.zero_apply, mul_assoc]
  rw [exp_mul_exp (c := -α * x) (by ring), exp_mul_exp (c := -α * x) (by ring)]
  ring

/-- The exponential difference operator `expDiff2Fun h α` annihilates
$x \mapsto x e^{-\alpha x}$. -/
@[simp]
theorem expDiff2Fun_expGen₁_neg (h α : ℝ) : expDiff2Fun h α (expGen₁ (-α)) = 0 := by
  ext x
  simp only [expDiff2Fun_apply, expGen₁_apply, Pi.zero_apply, mul_assoc]
  rw [exp_mul_coeff_exp _ _ _ (-α * x) (by ring), exp_mul_coeff_exp _ _ _ (-α * x) (by ring)]
  ring

/-- Every function `f ∈ expPolySpace2 (-α)` is annihilated by `expDiff2Fun h α`. -/
theorem expDiff2Fun_eq_zero_of_mem_expPolySpace2_neg {h α : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ expPolySpace2 (-α)) : expDiff2Fun h α f = 0 := by
  rw [expPolySpace2_def, Submodule.mem_span_pair] at hf
  rcases hf with ⟨c₀, c₁, rfl⟩
  rw [expDiff2Fun_add, expDiff2Fun_smul, expDiff2Fun_smul, expDiff2Fun_expGen₀_neg,
    expDiff2Fun_expGen₁_neg, smul_zero, smul_zero, add_zero]

/-- Reversing the sign of the frequency in the difference operator annihilates `expPolySpace2 α`. -/
theorem expDiff2Fun_neg_eq_zero_of_mem_expPolySpace2 {h α : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ expPolySpace2 α) : expDiff2Fun h (-α) f = 0 := by
  apply expDiff2Fun_eq_zero_of_mem_expPolySpace2_neg
  simpa using hf

/-- When `h ≠ 0` and `α ≠ 0`, `expDiff2Fun h α` does not annihilate `expGen₀ α`
($x \mapsto e^{\alpha x}$). -/
theorem expDiff2Fun_expGen₀_ne_zero {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0) :
    expDiff2Fun h α (expGen₀ α) ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero 0
  simp only [expDiff2Fun_apply, expGen₀_apply, Pi.zero_apply, mul_zero, Real.exp_zero,
    zero_sub] at h0
  have h1 : Real.exp (-α * h) * Real.exp (α * -h) = Real.exp (-2 * α * h) :=
    exp_mul_exp (by ring)
  have h2 : Real.exp (-2 * α * h) * Real.exp (α * -(2 * h)) = Real.exp (-2 * α * h) ^ 2 := by
    rw [sq, exp_mul_exp (c := -4 * α * h) (by ring), exp_mul_exp (c := -4 * α * h) (by ring)]
  have hsq : (1 - Real.exp (-2 * α * h)) ^ 2 = 0 := by
    rw [mul_assoc] at h0
    linarith [h0, h1, h2]
  have hexp1 : Real.exp (-2 * α * h) = 1 := by linarith [sq_eq_zero_iff.mp hsq]
  have hprod : -2 * α * h = 0 := (Real.exp_eq_one_iff (-2 * α * h)).mp hexp1
  exact mul_ne_zero (mul_ne_zero (by norm_num) hα) hh hprod

/-- Backward second-order exponential difference operator $\Delta_2^{h,\alpha}$ on bi-infinite
sequences `a : ℤ → ℝ`, defined by
$(\Delta_2^{h,\alpha} a)_j = a_j - 2 e^{-\alpha h} a_{j - 1} + e^{-2\alpha h} a_{j - 2}$. -/
noncomputable def expDiff2Seq (h α : ℝ) (a : ℤ → ℝ) (j : ℤ) : ℝ :=
  a j - 2 * Real.exp (-α * h) * a (j - 1) + Real.exp (-2 * α * h) * a (j - 2)

theorem expDiff2Seq_def (h α : ℝ) (a : ℤ → ℝ) :
    expDiff2Seq h α a =
      fun j ↦ a j - 2 * Real.exp (-α * h) * a (j - 1) + Real.exp (-2 * α * h) * a (j - 2) := rfl

@[simp, grind =]
theorem expDiff2Seq_apply (h α : ℝ) (a : ℤ → ℝ) (j : ℤ) :
    expDiff2Seq h α a j =
      a j - 2 * Real.exp (-α * h) * a (j - 1) + Real.exp (-2 * α * h) * a (j - 2) := rfl

/-- Additivity of `expDiff2Seq h α` in the sequence argument. -/
theorem expDiff2Seq_add (h α : ℝ) (a b : ℤ → ℝ) :
    expDiff2Seq h α (a + b) = expDiff2Seq h α a + expDiff2Seq h α b := by
  ext j; simp only [expDiff2Seq_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `expDiff2Seq h α` in the sequence argument. -/
theorem expDiff2Seq_smul (h α c : ℝ) (a : ℤ → ℝ) :
    expDiff2Seq h α (c • a) = c • expDiff2Seq h α a := by
  ext j; simp only [expDiff2Seq_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Finite-sum linearity of `expDiff2Seq h α`. -/
theorem expDiff2Seq_sum {ι : Type*} (h α : ℝ) (s : Finset ι) (a : ι → ℤ → ℝ) :
    expDiff2Seq h α (∑ i ∈ s, a i) = ∑ i ∈ s, expDiff2Seq h α (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, expDiff2Seq_add, ih, Finset.sum_insert hi]

/-- At zero frequency `α = 0`, `expDiff2Seq h 0` reduces to the classical backward second-order
sequence difference `a j - 2 * a (j - 1) + a (j - 2)`. -/
theorem expDiff2Seq_zero (h : ℝ) (a : ℤ → ℝ) (j : ℤ) :
    expDiff2Seq h 0 a j = a j - 2 * a (j - 1) + a (j - 2) := by simp

/-- Exact kernel characterization for `expDiff2Seq h α` on `ℤ → ℝ`: a sequence is annihilated if
and only if it has the form $a_j = (c_0 + c_1 j) e^{-\alpha h j}$. -/
theorem expDiff2Seq_eq_zero_iff {h α : ℝ} {a : ℤ → ℝ} :
    expDiff2Seq h α a = 0 ↔
      ∃ c₀ c₁ : ℝ, ∀ j : ℤ, a j = (c₀ + c₁ * (j : ℝ)) * Real.exp (-α * h * (j : ℝ)) := by
  constructor
  · intro hz
    let b : ℤ → ℝ := fun j ↦ Real.exp (α * h * (j : ℝ)) * a j
    have hb_rec : ∀ j : ℤ, b (j + 2) - 2 * b (j + 1) + b j = 0 := by
      intro j
      have hj := congr_fun hz (j + 2)
      simp only [expDiff2Seq_apply, Pi.zero_apply,
        show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at hj
      have he1 : Real.exp (α * h * ((j + 2 : ℤ) : ℝ)) * Real.exp (-α * h) =
          Real.exp (α * h * ((j + 1 : ℤ) : ℝ)) := exp_mul_exp (by push_cast; ring)
      have he2 : Real.exp (α * h * ((j + 2 : ℤ) : ℝ)) * Real.exp (-2 * α * h) =
          Real.exp (α * h * (j : ℝ)) := exp_mul_exp (by push_cast; ring)
      calc
        b (j + 2) - 2 * b (j + 1) + b j
          = Real.exp (α * h * ((j + 2 : ℤ) : ℝ)) *
              (a (j + 2) - 2 * Real.exp (-α * h) * a (j + 1) +
                Real.exp (-2 * α * h) * a j) := by
            simp only [b, ← he1, ← he2]; ring
        _ = 0 := by rw [hj, mul_zero]
    have hb_pair : ∀ j : ℤ,
        b j = b 0 + (b 1 - b 0) * (j : ℝ) ∧
          b (j + 1) = b 0 + (b 1 - b 0) * ((j + 1 : ℤ) : ℝ) := by
      intro j
      induction j using Int.induction_on with
      | zero => constructor <;> (push_cast; ring)
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hstep : b ((k : ℤ) + 2) = 2 * b ((k : ℤ) + 1) - b k := by linarith [hb_rec k]
        rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by omega, hstep, ih.1, ih.2]
        push_cast; ring
      | pred k ih =>
        have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
        refine ⟨?_, by rw [hk]; exact ih.1⟩
        have hrec := hb_rec (-(k : ℤ) - 1)
        rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by omega, hk] at hrec
        have hstep : b (-(k : ℤ) - 1) = 2 * b (-(k : ℤ)) - b (-(k : ℤ) + 1) := by linarith
        rw [hstep, ih.1, ih.2]
        push_cast; ring
    refine ⟨b 0, b 1 - b 0, fun j ↦ ?_⟩
    have hexp_inv : Real.exp (α * h * (j : ℝ)) * Real.exp (-α * h * (j : ℝ)) = 1 := by
      rw [exp_mul_exp (c := 0) (by ring), Real.exp_zero]
    calc
      a j = b j * Real.exp (-α * h * (j : ℝ)) := by
        simp only [b]; rw [mul_right_comm, hexp_inv, one_mul]
      _ = (b 0 + (b 1 - b 0) * (j : ℝ)) * Real.exp (-α * h * (j : ℝ)) := by rw [(hb_pair j).1]
  · rintro ⟨c₀, c₁, ha⟩
    ext j
    simp only [expDiff2Seq_apply, Pi.zero_apply, ha j, ha (j - 1), ha (j - 2)]
    rw [mul_assoc 2, exp_mul_coeff_exp _ _ _ (-α * h * (j : ℝ)) (by push_cast; ring),
      exp_mul_coeff_exp _ _ _ (-α * h * (j : ℝ)) (by push_cast; ring)]
    push_cast; ring

/-- Finite-vector exponential second-order difference operator sending a coefficient vector
`a : Fin (n + 2) → ℝ` to `Fin n → ℝ` via
$(\Delta_2^{h,\alpha} a)_r = a_{r+2} - 2 e^{-\alpha h} a_{r+1} + e^{-2\alpha h} a_r$. -/
noncomputable def expDiff2Fin {n : ℕ} (h α : ℝ) (a : Fin (n + 2) → ℝ) (r : Fin n) : ℝ :=
  a r.succ.succ - 2 * Real.exp (-α * h) * a (Fin.castSucc r.succ) +
    Real.exp (-2 * α * h) * a (Fin.castSucc (Fin.castSucc r))

theorem expDiff2Fin_def {n : ℕ} (h α : ℝ) (a : Fin (n + 2) → ℝ) :
    expDiff2Fin h α a = fun r ↦
      a r.succ.succ - 2 * Real.exp (-α * h) * a (Fin.castSucc r.succ) +
        Real.exp (-2 * α * h) * a (Fin.castSucc (Fin.castSucc r)) := rfl

@[simp, grind =]
theorem expDiff2Fin_apply {n : ℕ} (h α : ℝ) (a : Fin (n + 2) → ℝ) (r : Fin n) :
    expDiff2Fin h α a r =
      a r.succ.succ - 2 * Real.exp (-α * h) * a (Fin.castSucc r.succ) +
        Real.exp (-2 * α * h) * a (Fin.castSucc (Fin.castSucc r)) := rfl

/-- Additivity of `expDiff2Fin h α` in the vector argument. -/
theorem expDiff2Fin_add {n : ℕ} (h α : ℝ) (a b : Fin (n + 2) → ℝ) :
    expDiff2Fin h α (a + b) = expDiff2Fin h α a + expDiff2Fin h α b := by
  ext r; simp only [expDiff2Fin_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `expDiff2Fin h α` in the vector argument. -/
theorem expDiff2Fin_smul {n : ℕ} (h α c : ℝ) (a : Fin (n + 2) → ℝ) :
    expDiff2Fin h α (c • a) = c • expDiff2Fin h α a := by
  ext r; simp only [expDiff2Fin_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Finite-sum linearity of `expDiff2Fin h α`. -/
theorem expDiff2Fin_sum {ι : Type*} {n : ℕ} (h α : ℝ) (s : Finset ι)
    (a : ι → Fin (n + 2) → ℝ) :
    expDiff2Fin h α (∑ i ∈ s, a i) = ∑ i ∈ s, expDiff2Fin h α (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext r; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, expDiff2Fin_add, ih, Finset.sum_insert hi]

/-- At zero frequency `α = 0`, `expDiff2Fin h 0` reduces to the finite second difference
`a r.succ.succ - 2 * a (Fin.castSucc r.succ) + a (Fin.castSucc (Fin.castSucc r))`. -/
theorem expDiff2Fin_zero {n : ℕ} (h : ℝ) (a : Fin (n + 2) → ℝ) (r : Fin n) :
    expDiff2Fin h 0 a r =
      a r.succ.succ - 2 * a (Fin.castSucc r.succ) + a (Fin.castSucc (Fin.castSucc r)) := by simp

/-- Bridge between the bi-infinite sequence difference `expDiff2Seq` at index `(r : ℕ) + 2` and
the finite-vector difference `expDiff2Fin` on the truncated coefficient vector
`j ↦ c (j : ℤ)`. -/
theorem expDiff2Seq_natCast_add_two {n : ℕ} (h α : ℝ) (c : ℤ → ℝ) (r : Fin n) :
    expDiff2Seq h α c ((r : ℕ) + 2 : ℤ) =
      expDiff2Fin h α (fun j : Fin (n + 2) ↦ c (j : ℤ)) r := by
  simp only [expDiff2Seq_apply, expDiff2Fin_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  have h2 : ((r : ℕ) : ℤ) + 1 + 1 = ((r : ℕ) : ℤ) + 2 := by omega
  have h1 : ((r : ℕ) : ℤ) + 2 - 1 = ((r : ℕ) : ℤ) + 1 := by omega
  have h0 : ((r : ℕ) : ℤ) + 2 - 2 = ((r : ℕ) : ℤ) := by omega
  rw [h2, h1, h0]

/-- Exact kernel characterization for `expDiff2Fin h α` on `Fin (n + 2) → ℝ`: a finite vector is
annihilated if and only if $a_j = (c_0 + c_1 j) e^{-\alpha h j}$ for all $j \in \{0, \dots,
n + 1\}$. -/
theorem expDiff2Fin_eq_zero_iff {n : ℕ} {h α : ℝ} {a : Fin (n + 2) → ℝ} :
    expDiff2Fin h α a = 0 ↔
      ∃ c₀ c₁ : ℝ, ∀ j : Fin (n + 2),
        a j = (c₀ + c₁ * (j : ℝ)) * Real.exp (-α * h * (j : ℝ)) := by
  constructor
  · intro hz
    let c₀ : ℝ := a 0
    let c₁ : ℝ := a 1 * Real.exp (α * h) - a 0
    have hnat : ∀ k : ℕ, (hk : k < n + 2) →
        a ⟨k, hk⟩ = (c₀ + c₁ * (k : ℝ)) * Real.exp (-α * h * (k : ℝ)) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 =>
          have h0 : (⟨0, hk⟩ : Fin (n + 2)) = 0 := rfl
          simp [h0, c₀]
        | 1 =>
          have h1 : (⟨1, hk⟩ : Fin (n + 2)) = 1 := rfl
          have hexp : Real.exp (α * h) * Real.exp (-α * h) = 1 := by
            rw [← Real.exp_add]
            simp
          rw [h1]
          calc
            a 1 = a 1 * (Real.exp (α * h) * Real.exp (-α * h)) := by rw [hexp, mul_one]
            _ = (c₀ + c₁ * ((1 : ℕ) : ℝ)) * Real.exp (-α * h * ((1 : ℕ) : ℝ)) := by
              simp only [c₀, c₁, Nat.cast_one, mul_one]
              ring
        | m + 2 =>
          let r : Fin n := ⟨m, by omega⟩
          have hr := congr_fun hz r
          simp only [expDiff2Fin_apply, Pi.zero_apply] at hr
          have hss : r.succ.succ = ⟨m + 2, hk⟩ := rfl
          have hs : Fin.castSucc r.succ = ⟨m + 1, by omega⟩ := rfl
          have hcc : Fin.castSucc (Fin.castSucc r) = ⟨m, by omega⟩ := rfl
          rw [hss, hs, hcc] at hr
          have hstep :
              a ⟨m + 2, hk⟩ =
                2 * (Real.exp (-α * h) * a ⟨m + 1, by omega⟩) -
                  Real.exp (-2 * α * h) * a ⟨m, by omega⟩ := by linarith
          rw [hstep, ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega),
            exp_mul_coeff_exp _ _ _ (-α * h * ((m + 2 : ℕ) : ℝ)) (by push_cast; ring),
            exp_mul_coeff_exp _ _ _ (-α * h * ((m + 2 : ℕ) : ℝ)) (by push_cast; ring)]
          push_cast; ring
    exact ⟨c₀, c₁, fun j ↦ hnat j.1 j.2⟩
  · rintro ⟨c₀, c₁, ha⟩
    let c : ℤ → ℝ := fun k ↦ (c₀ + c₁ * (k : ℝ)) * Real.exp (-α * h * (k : ℝ))
    have hc : expDiff2Seq h α c = 0 := expDiff2Seq_eq_zero_iff.mpr ⟨c₀, c₁, fun _ ↦ rfl⟩
    have ha_eq : a = fun j : Fin (n + 2) ↦ c (j : ℤ) := by ext j; simp [c, ha j]
    ext r
    rw [ha_eq, ← expDiff2Seq_natCast_add_two, hc]
    rfl

/-- Operator-consistent $n \times (n + 2)$ HP-spline discrete penalty matrix representing
`expDiff2Fin h α`, with row `r` having band entries `e^{-2αh}` at `r`, `-2 e^{-αh}` at `r + 1`,
and `1` at `r + 2`. -/
noncomputable def hpPenaltyMatrix (n : ℕ) (h α : ℝ) : Matrix (Fin n) (Fin (n + 2)) ℝ :=
  Matrix.of fun r j ↦
    (if j = Fin.castSucc (Fin.castSucc r) then Real.exp (-2 * α * h) else 0) +
      (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
      (if j = r.succ.succ then 1 else 0)

theorem hpPenaltyMatrix_def (n : ℕ) (h α : ℝ) :
    hpPenaltyMatrix n h α = Matrix.of fun r j ↦
      (if j = Fin.castSucc (Fin.castSucc r) then Real.exp (-2 * α * h) else 0) +
        (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
        (if j = r.succ.succ then 1 else 0) := rfl

@[simp, grind =]
theorem hpPenaltyMatrix_apply (n : ℕ) (h α : ℝ) (r : Fin n) (j : Fin (n + 2)) :
    hpPenaltyMatrix n h α r j =
      (if j = Fin.castSucc (Fin.castSucc r) then Real.exp (-2 * α * h) else 0) +
        (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
        (if j = r.succ.succ then 1 else 0) := rfl

/-- Matrix-vector multiplication by `hpPenaltyMatrix n h α` computes `expDiff2Fin h α`. -/
@[simp]
theorem hpPenaltyMatrix_mulVec (n : ℕ) (h α : ℝ) (a : Fin (n + 2) → ℝ) :
    Matrix.mulVec (hpPenaltyMatrix n h α) a = expDiff2Fin h α a := by
  ext r
  simp only [Matrix.mulVec, dotProduct, hpPenaltyMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, expDiff2Fin_apply]
  ring

/-- The squared Euclidean penalty `(D a)ᵀ (D a)` equals the sum of squared finite differences
`∑ r, (expDiff2Fin h α a r) ^ 2`. -/
theorem dotProduct_hpPenaltyMatrix_mulVec (n : ℕ) (h α : ℝ) (a : Fin (n + 2) → ℝ) :
    dotProduct (Matrix.mulVec (hpPenaltyMatrix n h α) a)
      (Matrix.mulVec (hpPenaltyMatrix n h α) a) =
      ∑ r : Fin n, (expDiff2Fin h α a r) ^ 2 := by
  simp only [hpPenaltyMatrix_mulVec, dotProduct, sq]

/-- Nullspace characterization of `hpPenaltyMatrix n h α`. -/
theorem hpPenaltyMatrix_mulVec_eq_zero_iff {n : ℕ} {h α : ℝ} {a : Fin (n + 2) → ℝ} :
    Matrix.mulVec (hpPenaltyMatrix n h α) a = 0 ↔
      ∃ c₀ c₁ : ℝ, ∀ j : Fin (n + 2),
        a j = (c₀ + c₁ * (j : ℝ)) * Real.exp (-α * h * (j : ℝ)) := by
  rw [hpPenaltyMatrix_mulVec, expDiff2Fin_eq_zero_iff]

/-- Literal $n \times (n + 2)$ band matrix with row `r` entries `1` at `r`, `-2 e^{-αh}` at
`r + 1`, and `e^{-2αh}` at `r + 2`. -/
noncomputable def displayedPenaltyMatrix (n : ℕ) (h α : ℝ) : Matrix (Fin n) (Fin (n + 2)) ℝ :=
  Matrix.of fun r j ↦
    (if j = Fin.castSucc (Fin.castSucc r) then 1 else 0) +
      (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
      (if j = r.succ.succ then Real.exp (-2 * α * h) else 0)

theorem displayedPenaltyMatrix_def (n : ℕ) (h α : ℝ) :
    displayedPenaltyMatrix n h α = Matrix.of fun r j ↦
      (if j = Fin.castSucc (Fin.castSucc r) then 1 else 0) +
        (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
        (if j = r.succ.succ then Real.exp (-2 * α * h) else 0) := rfl

@[simp, grind =]
theorem displayedPenaltyMatrix_apply (n : ℕ) (h α : ℝ) (r : Fin n) (j : Fin (n + 2)) :
    displayedPenaltyMatrix n h α r j =
      (if j = Fin.castSucc (Fin.castSucc r) then 1 else 0) +
        (if j = Fin.castSucc r.succ then -2 * Real.exp (-α * h) else 0) +
        (if j = r.succ.succ then Real.exp (-2 * α * h) else 0) := rfl

/-- Matrix-vector multiplication by `displayedPenaltyMatrix n h α`. -/
@[simp]
theorem displayedPenaltyMatrix_mulVec (n : ℕ) (h α : ℝ) (a : Fin (n + 2) → ℝ) :
    Matrix.mulVec (displayedPenaltyMatrix n h α) a = fun r ↦
      a (Fin.castSucc (Fin.castSucc r)) - 2 * Real.exp (-α * h) * a (Fin.castSucc r.succ) +
        Real.exp (-2 * α * h) * a r.succ.succ := by
  ext r
  simp only [Matrix.mulVec, dotProduct, displayedPenaltyMatrix_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- At zero frequency `α = 0`, `displayedPenaltyMatrix n h 0` coincides with
`hpPenaltyMatrix n h 0`. -/
theorem displayedPenaltyMatrix_zero_eq_hpPenaltyMatrix (n : ℕ) (h : ℝ) :
    displayedPenaltyMatrix n h 0 = hpPenaltyMatrix n h 0 := by
  ext r j
  simp only [displayedPenaltyMatrix_apply, hpPenaltyMatrix_apply, neg_zero, zero_mul, mul_zero,
    Real.exp_zero]

/-- Exact comparison between `displayedPenaltyMatrix` and `hpPenaltyMatrix`:
`displayedPenaltyMatrix n h α` equals `Real.exp (-2 * α * h) • hpPenaltyMatrix n h (-α)`. -/
theorem displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg (n : ℕ) (h α : ℝ) :
    displayedPenaltyMatrix n h α = Real.exp (-2 * α * h) • hpPenaltyMatrix n h (-α) := by
  ext r j
  simp only [displayedPenaltyMatrix_apply, Matrix.smul_apply, hpPenaltyMatrix_apply, smul_eq_mul,
    mul_add, mul_ite, mul_zero, mul_one, neg_neg]
  have h0 : Real.exp (-2 * α * h) * Real.exp (-2 * -α * h) = 1 := by
    rw [exp_mul_exp (c := 0) (by ring), Real.exp_zero]
  rw [h0, exp_mul_coeff_exp _ _ _ (-α * h) (by ring)]

/-- Nullspace characterization of `displayedPenaltyMatrix n h α`: its kernel consists of sequences
of the form $a_j = (c_0 + c_1 j) e^{+\alpha h j}$ (with opposite frequency sign to
`hpPenaltyMatrix`). -/
theorem displayedPenaltyMatrix_mulVec_eq_zero_iff {n : ℕ} {h α : ℝ} {a : Fin (n + 2) → ℝ} :
    Matrix.mulVec (displayedPenaltyMatrix n h α) a = 0 ↔
      ∃ c₀ c₁ : ℝ, ∀ j : Fin (n + 2),
        a j = (c₀ + c₁ * (j : ℝ)) * Real.exp (α * h * (j : ℝ)) := by
  rw [displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg, Matrix.smul_mulVec,
    smul_eq_zero_iff_right (Real.exp_ne_zero _), hpPenaltyMatrix_mulVec_eq_zero_iff]
  simp only [neg_neg]

end Papers.arxiv_2202_06678
