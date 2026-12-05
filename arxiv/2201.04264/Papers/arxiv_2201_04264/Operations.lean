module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import «Papers».arxiv_2201_04264.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Convertible Nonconvex Functions: Closure Operations and Baire Counterexamples

Algebraic and analytic closure properties for convertible and exact convertible nonconvex functions
(Proposition 1 and Corollary 1), together with Dirichlet/Baire-category counterexamples showing
which operations in Proposition 1 require exactness or nonnegative scalar coefficients.

## Main declarations

- **Proposition 1 (positive closure)**: `IsConvertibleNonconvex.smul_nonneg`,
  `IsConvertibleNonconvex.add_linear_comb_nonneg`, `IsConvertibleNonconvex.comp_monotone_convex`,
  `IsConvertibleNonconvex.sup`, `IsConvertibleNonconvex.exp_mul_nonneg`.
- **Proposition 1 (Baire counterexamples)**: `dirichletFun`,
  `isConvertibleNonconvex_dirichletFun`, `isFsigma_sublevel_of_isConvertibleNonconvex`,
  `not_isFsigma_irrational`, `not_isConvertibleNonconvex_neg_dirichletFun`,
  `prop1_i_counterexample`, `prop1_ii_counterexample`, `prop1_iii_counterexample`,
  `prop1_vi_counterexample`, `prop1_vii_counterexample`.
- **Corollary 1 (exact closure)**: `IsExactConvertibleNonconvex.smul`,
  `IsExactConvertibleNonconvex.add_linear_comb`, `IsExactConvertibleNonconvex.mul`,
  `IsExactConvertibleNonconvex.comp_monotone_convex`, `IsExactConvertibleNonconvex.sup`,
  `IsExactConvertibleNonconvex.div`, `IsExactConvertibleNonconvex.neg_log`,
  `IsExactConvertibleNonconvex.exp_mul_nonneg`.

## Source correspondence

Anchored to Section 2 (`arXiv:2201.04264v1`, lines 260–323) of
`CNP2_arXiv.tex`:
- Proposition 1 (lines 262–280): positive closure laws `(i)`–`(ii)` (nonnegative coefficients),
  `(iv)`, `(v)`, `(viii)`, together with Dirichlet/Baire-category counterexamples for general
  non-exact convertible nonconvex functions in `(i)`, `(ii)`, `(iii)`, `(vi)`, and `(vii)`.
- Corollary 1 (lines 320–322): exact closure for all eight operations `(i)`–`(viii)` (with the
  standard domain conditions `∀ x, f₂ x ≠ 0` for `f₁ / f₂` and `∀ x, 0 < f₁ x` for `-log f₁`).

## Formalization notes

1. Proposition 1 (`arXiv:2201.04264v1`, lines 262–280): for non-exact convertible nonconvex
   functions, parts `(i)` (with `α < 0`), `(ii)` (with negative coefficients), `(iii)`, `(vi)`,
   and `(vii)` fail in general, witnessed on `ℝ` by `dirichletFun` whose sublevel sets are `Fσ`
   while the irrationals are not `Fσ` (`prop1_i_counterexample` through `prop1_vii_counterexample`).
   All eight operations hold for exact convertible nonconvex functions (Corollary 1).
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

/-! ### Private convexity and projection helpers -/

private lemma convexOn_comp_linear {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {φ : W → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (L : V →ₗ[ℝ] W) :
    ConvexOn ℝ Set.univ (fun z ↦ φ (L z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  change φ (L (a • z₁ + b • z₂)) ≤ a • φ (L z₁) + b • φ (L z₂)
  rw [L.map_add, L.map_smul, L.map_smul]
  exact hφ.2 (mem_univ (L z₁)) (mem_univ (L z₂)) ha hb hab

private lemma convexOn_even_pow_comp_affine {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : Even k) (L : V →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ (L z - c) ^ k) :=
  (Even.convexOn_pow (𝕜 := ℝ) hk).comp_affineMap (L.toAffineMap - AffineMap.const ℝ V c)

private lemma convexOn_even_pow_comp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : Even k) (L : V →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ k) :=
  convexOn_comp_linear (Even.convexOn_pow (𝕜 := ℝ) hk) L

private lemma convexOn_sq_comp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ 2) :=
  convexOn_even_pow_comp_linear even_two L

private lemma convexOn_comp_monotone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ : ℝ → ℝ} {g : V → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hmono : Monotone φ)
    (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (fun z ↦ φ (g z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  change φ (g (a • z₁ + b • z₂)) ≤ a • φ (g z₁) + b • φ (g z₂)
  have h1 : g (a • z₁ + b • z₂) ≤ a • g z₁ + b • g z₂ :=
    hg.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  exact (hmono h1).trans (hφ.2 (mem_univ (g z₁)) (mem_univ (g z₂)) ha hb hab)

private lemma convexOn_exp_comp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → ℝ} (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (fun z ↦ Real.exp (g z)) :=
  convexOn_comp_monotone convexOn_exp Real.exp_monotone hg

private lemma convexOn_sub_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → ℝ} (hg : ConvexOn ℝ Set.univ g) (L : V →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ g z - L z) :=
  (hg.add ((-L).convexOn convex_univ)).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

private noncomputable def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

private noncomputable def sndCoordCLM {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {d : ℕ} (i : Fin d) : WithLp 2 (E × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  coordCLM i ∘L sndLpCLM

private def projLeftLM {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] :
    WithLp 2 (E × WithLp 2 (F₁ × F₂)) →ₗ[ℝ] WithLp 2 (E × F₁) where
  toFun z := pairLp (fstLp z) (fstLp (sndLp z))
  map_add' _ _ := by simp only [fstLp_add, sndLp_add, pairLp_add]
  map_smul' _ _ := by simp only [fstLp_smul, sndLp_smul, pairLp_smul, RingHom.id_apply]

private def projRightLM {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] :
    WithLp 2 (E × WithLp 2 (F₁ × F₂)) →ₗ[ℝ] WithLp 2 (E × F₂) where
  toFun z := pairLp (fstLp z) (sndLp (sndLp z))
  map_add' _ _ := by simp only [fstLp_add, sndLp_add, pairLp_add]
  map_smul' _ _ := by simp only [fstLp_smul, sndLp_smul, pairLp_smul, RingHom.id_apply]

private def sndSndLM {E F₁ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] : WithLp 2 (E × WithLp 2 (F₁ × ℝ)) →ₗ[ℝ] ℝ where
  toFun z := sndLp (sndLp z)
  map_add' _ _ := by simp only [sndLp_add]
  map_smul' _ _ := by simp only [sndLp_smul, RingHom.id_apply]

private def sndFstSndLM {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] :
    WithLp 2 (E × WithLp 2 (WithLp 2 (F₁ × ℝ) × F₂)) →ₗ[ℝ] ℝ where
  toFun z := sndLp (fstLp (sndLp z))
  map_add' _ _ := by simp only [fstLp_add, sndLp_add]
  map_smul' _ _ := by simp only [fstLp_smul, sndLp_smul, RingHom.id_apply]

private def sndSndSndLM {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] :
    WithLp 2 (E × WithLp 2 (F₁ × WithLp 2 (F₂ × ℝ))) →ₗ[ℝ] ℝ where
  toFun z := sndLp (sndLp (sndLp z))
  map_add' _ _ := by simp only [sndLp_add]
  map_smul' _ _ := by simp only [sndLp_smul, RingHom.id_apply]

private def sndFstFstSndLM {E F₁ F₂ F₃ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    [AddCommGroup F₃] [Module ℝ F₃] :
    WithLp 2 (E × WithLp 2 (WithLp 2 (WithLp 2 (F₁ × ℝ) × F₂) × F₃)) →ₗ[ℝ] ℝ where
  toFun z := sndLp (fstLp (fstLp (sndLp z)))
  map_add' _ _ := by simp only [fstLp_add, sndLp_add]
  map_smul' _ _ := by simp only [fstLp_smul, sndLp_smul, RingHom.id_apply]

private def sndSndFstSndLM {E F₁ F₂ F₃ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    [AddCommGroup F₃] [Module ℝ F₃] :
    WithLp 2 (E × WithLp 2 (WithLp 2 (F₁ × WithLp 2 (F₂ × ℝ)) × F₃)) →ₗ[ℝ] ℝ where
  toFun z := sndLp (sndLp (fstLp (sndLp z)))
  map_add' _ _ := by simp only [fstLp_add, sndLp_add]
  map_smul' _ _ := by simp only [fstLp_smul, sndLp_smul, RingHom.id_apply]

private def sndSndCoordLM {E F₀ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₀] [Module ℝ F₀] {d : ℕ} (i : Fin d) :
    WithLp 2 (E × WithLp 2 (F₀ × EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ where
  toFun z := (sndLp (sndLp z)) i
  map_add' _ _ := by simp only [sndLp_add, PiLp.add_apply]
  map_smul' _ _ := by simp only [sndLp_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]

@[simp] private lemma projLeftLM_apply {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (z : WithLp 2 (E × WithLp 2 (F₁ × F₂))) :
    projLeftLM z = pairLp (fstLp z) (fstLp (sndLp z)) := rfl

@[simp] private lemma projRightLM_apply {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (z : WithLp 2 (E × WithLp 2 (F₁ × F₂))) :
    projRightLM z = pairLp (fstLp z) (sndLp (sndLp z)) := rfl

@[simp] private lemma sndSndLM_apply {E F₁ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] (z : WithLp 2 (E × WithLp 2 (F₁ × ℝ))) :
    sndSndLM z = sndLp (sndLp z) := rfl

@[simp] private lemma sndFstSndLM_apply {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (z : WithLp 2 (E × WithLp 2 (WithLp 2 (F₁ × ℝ) × F₂))) :
    sndFstSndLM z = sndLp (fstLp (sndLp z)) := rfl

@[simp] private lemma sndSndSndLM_apply {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (z : WithLp 2 (E × WithLp 2 (F₁ × WithLp 2 (F₂ × ℝ)))) :
    sndSndSndLM z = sndLp (sndLp (sndLp z)) := rfl

@[simp] private lemma sndFstFstSndLM_apply {E F₁ F₂ F₃ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    [AddCommGroup F₃] [Module ℝ F₃]
    (z : WithLp 2 (E × WithLp 2 (WithLp 2 (WithLp 2 (F₁ × ℝ) × F₂) × F₃))) :
    sndFstFstSndLM z = sndLp (fstLp (fstLp (sndLp z))) := rfl

@[simp] private lemma sndSndFstSndLM_apply {E F₁ F₂ F₃ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    [AddCommGroup F₃] [Module ℝ F₃]
    (z : WithLp 2 (E × WithLp 2 (WithLp 2 (F₁ × WithLp 2 (F₂ × ℝ)) × F₃))) :
    sndSndFstSndLM z = sndLp (sndLp (fstLp (sndLp z))) := rfl

@[simp] private lemma sndSndCoordLM_apply {E F₀ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₀] [Module ℝ F₀] {d : ℕ} (i : Fin d)
    (z : WithLp 2 (E × WithLp 2 (F₀ × EuclideanSpace ℝ (Fin d)))) :
    sndSndCoordLM i z = (sndLp (sndLp z)) i := rfl

private lemma isExact_of_unique_value {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s r : ℕ} {form : ConvertibleForm E F s r} {f : E → ℝ}
    (hconv : form.IsConvex) (hwit : ∀ x, ∃ y, pairLp x y ∈ form.feasibleSet)
    (heq : ∀ z ∈ form.feasibleSet, form.g z = f (fstLp z)) : form.IsExact f := by
  rw [ConvertibleForm.isExact_iff, ConvertibleForm.represents_iff]
  refine ⟨⟨hconv, fun x ↦ ?_⟩, heq⟩
  obtain ⟨yBar, hyBar⟩ := hwit x
  have hfg : f x = form.g (pairLp x yBar) := by
    simpa [fstLp_pairLp] using (heq (pairLp x yBar) hyBar).symm
  refine ⟨yBar, hyBar, hfg, fun y hy ↦ ?_⟩
  have hgy : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using heq (pairLp x y) hy
  linarith

/-- Pair two convertible forms by combining their auxiliary variables and constraints while
combining lifted objectives via `comb`. -/
private lemma isConvertibleNonconvex_combine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f₁ f₂ : E → ℝ} (hf₁ : IsConvertibleNonconvex f₁) (hf₂ : IsConvertibleNonconvex f₂)
    (comb : ℝ → ℝ → ℝ)
    (hconv_comb : ∀ {m₁ m₂ : ℕ}
      {u v : WithLp 2 (E × WithLp 2 (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))) → ℝ},
      ConvexOn ℝ Set.univ u → ConvexOn ℝ Set.univ v →
      ConvexOn ℝ Set.univ (fun z ↦ comb (u z) (v z)))
    (hmono_comb : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → comb a₁ b₁ ≤ comb a₂ b₂) :
    IsConvertibleNonconvex (fun x ↦ comb (f₁ x) (f₂ x)) := by
  rw [isConvertibleNonconvex_iff] at hf₁ hf₂
  obtain ⟨m₁, s₁, r₁, form₁, hrep₁⟩ := hf₁
  obtain ⟨m₂, s₂, r₂, form₂, hrep₂⟩ := hf₂
  let F := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))
  let p₁ := projLeftLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := EuclideanSpace ℝ (Fin m₂))
  let p₂ := projRightLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := EuclideanSpace ℝ (Fin m₂))
  let form : ConvertibleForm E F (s₁ + s₂) (r₁ + r₂) :=
    { g := fun z ↦ comb (form₁.g (p₁ z)) (form₂.g (p₂ z))
      gIneq := fun i z ↦ Fin.addCases (fun i₁ ↦ form₁.gIneq i₁ (p₁ z))
        (fun i₂ ↦ form₂.gIneq i₂ (p₂ z)) i
      hEq := fun j z ↦ Fin.addCases (fun j₁ ↦ form₁.hEq j₁ (p₁ z))
        (fun j₂ ↦ form₂.hEq j₂ (p₂ z)) j }
  have hrep : form.Represents (fun x ↦ comb (f₁ x) (f₂ x)) := by
    rw [ConvertibleForm.represents_iff] at hrep₁ hrep₂ ⊢
    have hconv : form.IsConvex := by
      rw [ConvertibleForm.isConvex_iff]
      refine ⟨hconv_comb (convexOn_comp_linear hrep₁.1.1 p₁) (convexOn_comp_linear hrep₂.1.1 p₂),
        fun i ↦ ?_, fun j ↦ ?_⟩
      · refine Fin.addCases (m := s₁) (n := s₂) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simpa only [form, Fin.addCases_left] using convexOn_comp_linear (hrep₁.1.2.1 i₁) p₁
        · simpa only [form, Fin.addCases_right] using convexOn_comp_linear (hrep₂.1.2.1 i₂) p₂
      · refine Fin.addCases (m := r₁) (n := r₂) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simpa only [form, Fin.addCases_left] using convexOn_comp_linear (hrep₁.1.2.2 j₁) p₁
        · simpa only [form, Fin.addCases_right] using convexOn_comp_linear (hrep₂.1.2.2 j₂) p₂
    refine ⟨hconv, fun x ↦ ?_⟩
    obtain ⟨y₁, hy₁, hf₁g, hmin₁⟩ := hrep₁.2 x
    obtain ⟨y₂, hy₂, hf₂g, hmin₂⟩ := hrep₂.2 x
    have hy12 : pairLp y₁ y₂ ∈ form.fiberSet x := by
      rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy₁ hy₂ ⊢
      refine ⟨fun i ↦ Fin.addCases (m := s₁) (n := s₂) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i,
        fun j ↦ Fin.addCases (m := r₁) (n := r₂) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j⟩
      · simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
          using hy₁.1 i₁
      · simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
          using hy₂.1 i₂
      · simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
          using hy₁.2 j₁
      · simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
          using hy₂.2 j₂
    refine ⟨pairLp y₁ y₂, hy12, ?_, fun y hy ↦ ?_⟩
    · change comb (f₁ x) (f₂ x) = comb (form₁.g (pairLp x y₁)) (form₂.g (pairLp x y₂))
      rw [hf₁g, hf₂g]
    · rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
      have h1 : fstLp y ∈ form₁.fiberSet x := by
        rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
        exact ⟨fun i₁ ↦ by
            have := hy.1 (Fin.castAdd s₂ i₁)
            simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
              using this,
          fun j₁ ↦ by
            have := hy.2 (Fin.castAdd r₂ j₁)
            simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
              using this⟩
      have h2 : sndLp y ∈ form₂.fiberSet x := by
        rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
        exact ⟨fun i₂ ↦ by
            have := hy.1 (Fin.natAdd s₁ i₂)
            simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
              using this,
          fun j₂ ↦ by
            have := hy.2 (Fin.natAdd r₁ j₂)
            simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
              using this⟩
      exact hmono_comb (hmin₁ _ h1) (hmin₂ _ h2)
  exact IsConvertibleNonconvex.of_form_finiteDimensional form hrep

/-! ### Proposition 1: Positive closure operations for convertible nonconvex functions -/

section Prop1Positive

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nonnegative scalar multiples preserve `IsConvertibleNonconvex`. -/
theorem IsConvertibleNonconvex.smul_nonneg {f : E → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hf : IsConvertibleNonconvex f) : IsConvertibleNonconvex (fun x ↦ α * f x) := by
  rw [isConvertibleNonconvex_iff] at hf ⊢
  obtain ⟨m, s, r, form, hrep⟩ := hf
  rw [ConvertibleForm.represents_iff] at hrep
  refine ⟨m, s, r, ⟨fun z ↦ α * form.g z, form.gIneq, form.hEq⟩, ?_⟩
  rw [ConvertibleForm.represents_iff]
  refine ⟨⟨hrep.1.1.smul hα, hrep.1.2.1, hrep.1.2.2⟩, fun x ↦ ?_⟩
  obtain ⟨yBar, hyBar, hfg, hmin⟩ := hrep.2 x
  exact ⟨yBar, hyBar, by change α * f x = α * form.g (pairLp x yBar); rw [hfg],
    fun y hy ↦ mul_le_mul_of_nonneg_left (hmin y hy) hα⟩

/-- Nonnegative linear combinations preserve `IsConvertibleNonconvex`. -/
theorem IsConvertibleNonconvex.add_linear_comb_nonneg {f₁ f₂ : E → ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hf₁ : IsConvertibleNonconvex f₁) (hf₂ : IsConvertibleNonconvex f₂) :
    IsConvertibleNonconvex (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) :=
  isConvertibleNonconvex_combine hf₁ hf₂ (fun a b ↦ α₁ * a + α₂ * b)
    (fun hu hv ↦ (hu.smul hα₁).add (hv.smul hα₂))
    (fun ha hb ↦ add_le_add (mul_le_mul_of_nonneg_left ha hα₁) (mul_le_mul_of_nonneg_left hb hα₂))

/-- Composition with a monotone increasing convex function preserves `IsConvertibleNonconvex`. -/
theorem IsConvertibleNonconvex.comp_monotone_convex {f : E → ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hmono : Monotone φ) (hf : IsConvertibleNonconvex f) :
    IsConvertibleNonconvex (φ ∘ f) := by
  rw [isConvertibleNonconvex_iff] at hf ⊢
  obtain ⟨m, s, r, form, hrep⟩ := hf
  rw [ConvertibleForm.represents_iff] at hrep
  refine ⟨m, s, r, ⟨fun z ↦ φ (form.g z), form.gIneq, form.hEq⟩, ?_⟩
  rw [ConvertibleForm.represents_iff]
  refine ⟨⟨convexOn_comp_monotone hφ hmono hrep.1.1, hrep.1.2.1, hrep.1.2.2⟩, fun x ↦ ?_⟩
  obtain ⟨yBar, hyBar, hfg, hmin⟩ := hrep.2 x
  exact ⟨yBar, hyBar, by change φ (f x) = φ (form.g (pairLp x yBar)); rw [hfg],
    fun y hy ↦ hmono (hmin y hy)⟩

/-- Pointwise maximum of two convertible nonconvex functions is convertible nonconvex. -/
theorem IsConvertibleNonconvex.sup {f₁ f₂ : E → ℝ}
    (hf₁ : IsConvertibleNonconvex f₁) (hf₂ : IsConvertibleNonconvex f₂) :
    IsConvertibleNonconvex (fun x ↦ max (f₁ x) (f₂ x)) :=
  isConvertibleNonconvex_combine hf₁ hf₂ max (fun hu hv ↦ hu.sup hv) (fun ha hb ↦ max_le_max ha hb)

/-- For `0 ≤ a` (in particular `1 < a`), `x ↦ Real.exp (a * f₁ x)` preserves
`IsConvertibleNonconvex`. -/
theorem IsConvertibleNonconvex.exp_mul_nonneg {f₁ : E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf₁ : IsConvertibleNonconvex f₁) :
    IsConvertibleNonconvex (fun x ↦ Real.exp (a * f₁ x)) :=
  (hf₁.smul_nonneg ha).comp_monotone_convex convexOn_exp Real.exp_monotone

end Prop1Positive

/-! ### Proposition 1: Dirichlet function and Baire-category counterexamples -/

section Prop1Counterexamples

/-- Dirichlet indicator of the irrationals on `ℝ`: `0` on `ℚ` and `1` on `ℝ \ ℚ`. -/
noncomputable def dirichletFun (x : ℝ) : ℝ :=
  @ite _ (∃ q : ℚ, (q : ℝ) = x) (Classical.dec _) 0 1

theorem dirichletFun_def (x : ℝ) :
    dirichletFun x = @ite _ (∃ q : ℚ, (q : ℝ) = x) (Classical.dec _) 0 1 := rfl

private lemma dirichletFun_eq_zero_of_rat {x : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x) :
    dirichletFun x = 0 := by classical simp [dirichletFun_def, hx]

private lemma dirichletFun_eq_one_of_not_rat {x : ℝ} (hx : ¬ ∃ q : ℚ, (q : ℝ) = x) :
    dirichletFun x = 1 := by classical simp [dirichletFun_def, hx]

private noncomputable def intEnvelope (z : ℝ) : ℝ :=
  ⨆ n : ℤ, ((n : ℝ) * z - (n : ℝ) ^ 2 / 2)

private lemma intEnvelope_bddAbove (z : ℝ) :
    BddAbove (Set.range fun n : ℤ ↦ (n : ℝ) * z - (n : ℝ) ^ 2 / 2) := by
  refine ⟨z ^ 2 / 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  linarith [sq_nonneg (z - (n : ℝ))]

private lemma intEnvelope_le_half_sq (z : ℝ) : intEnvelope z ≤ z ^ 2 / 2 :=
  ciSup_le fun n ↦ by linarith [sq_nonneg (z - (n : ℝ))]

private lemma intEnvelope_eq_half_sq_iff (z : ℝ) :
    intEnvelope z = z ^ 2 / 2 ↔ ∃ n : ℤ, (n : ℝ) = z := by
  constructor
  · intro heq
    let k : ℤ := ⌊z⌋
    have hk_le : (k : ℝ) ≤ z := Int.floor_le z
    have hlt_k1 : z < (k : ℝ) + 1 := Int.lt_floor_add_one z
    by_cases hkz : (k : ℝ) = z
    · exact ⟨k, hkz⟩
    · exfalso
      have hpos1 : 0 < z - (k : ℝ) :=
        lt_of_le_of_ne (sub_nonneg.2 hk_le) (fun h ↦ hkz (by linarith))
      have hpos2 : 0 < (k : ℝ) + 1 - z := by linarith
      let δ : ℝ := min ((z - (k : ℝ)) ^ 2 / 2) (((k : ℝ) + 1 - z) ^ 2 / 2)
      have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
      have hle : intEnvelope z ≤ z ^ 2 / 2 - δ := by
        refine ciSup_le fun n ↦ ?_
        have hdiff : z ^ 2 / 2 - ((n : ℝ) * z - (n : ℝ) ^ 2 / 2) = (z - (n : ℝ)) ^ 2 / 2 := by ring
        rcases (show n ≤ k ∨ k + 1 ≤ n by omega) with hnk | hkn
        · have hnk' : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.2 hnk
          have hsq : (z - (k : ℝ)) ^ 2 ≤ (z - (n : ℝ)) ^ 2 := by nlinarith
          linarith [min_le_left ((z - (k : ℝ)) ^ 2 / 2) (((k : ℝ) + 1 - z) ^ 2 / 2)]
        · have hkn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
          have hsq : ((k : ℝ) + 1 - z) ^ 2 ≤ (z - (n : ℝ)) ^ 2 := by nlinarith
          linarith [min_le_right ((z - (k : ℝ)) ^ 2 / 2) (((k : ℝ) + 1 - z) ^ 2 / 2)]
      linarith
  · rintro ⟨n, rfl⟩
    refine le_antisymm (intEnvelope_le_half_sq (n : ℝ)) ?_
    have hge : (n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / 2 ≤ intEnvelope (n : ℝ) :=
      le_ciSup (intEnvelope_bddAbove (n : ℝ)) n
    linarith

private lemma convexOn_intEnvelope : ConvexOn ℝ Set.univ intEnvelope := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine ciSup_le fun n ↦ ?_
  have h1 : (n : ℝ) * z₁ - (n : ℝ) ^ 2 / 2 ≤ intEnvelope z₁ :=
    le_ciSup (intEnvelope_bddAbove z₁) n
  have h2 : (n : ℝ) * z₂ - (n : ℝ) ^ 2 / 2 ≤ intEnvelope z₂ :=
    le_ciSup (intEnvelope_bddAbove z₂) n
  have hlhs : (n : ℝ) * (a * z₁ + b * z₂) - (n : ℝ) ^ 2 / 2 =
      a * ((n : ℝ) * z₁ - (n : ℝ) ^ 2 / 2) + b * ((n : ℝ) * z₂ - (n : ℝ) ^ 2 / 2) := by
    calc (n : ℝ) * (a * z₁ + b * z₂) - (n : ℝ) ^ 2 / 2
        = (n : ℝ) * (a * z₁ + b * z₂) - (a + b) * ((n : ℝ) ^ 2 / 2) := by rw [hab, one_mul]
      _ = a * ((n : ℝ) * z₁ - (n : ℝ) ^ 2 / 2) + b * ((n : ℝ) * z₂ - (n : ℝ) ^ 2 / 2) := by ring
  rw [hlhs]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private noncomputable def dirichletForm :
    ConvertibleForm ℝ (EuclideanSpace ℝ (Fin 9)) 1 9 where
  g z := (sndLp z) 7
  gIneq _ z := 1 - (sndLp z) 1
  hEq j z := match j with
    | ⟨0, _⟩ => (sndLp z) 0 ^ 2 / 2 - (sndLp z) 2
    | ⟨1, _⟩ => intEnvelope ((sndLp z) 0) - (sndLp z) 2
    | ⟨2, _⟩ => (sndLp z) 1 ^ 2 / 2 - (sndLp z) 3
    | ⟨3, _⟩ => intEnvelope ((sndLp z) 1) - (sndLp z) 3
    | ⟨4, _⟩ => (1 / 2 : ℝ) * ((sndLp z) 1 + fstLp z) ^ 2 - (sndLp z) 4 -
        (1 / 2 : ℝ) * (sndLp z) 5
    | ⟨5, _⟩ => (sndLp z) 1 ^ 2 + fstLp z ^ 2 - (sndLp z) 5
    | ⟨6, _⟩ => (sndLp z) 7 ^ 2 - (sndLp z) 7
    | ⟨7, _⟩ => ((sndLp z) 4 - (sndLp z) 0 + (sndLp z) 7 - 1) ^ 2 - (sndLp z) 8
    | ⟨8, _⟩ => ((sndLp z) 4 - (sndLp z) 0) ^ 2 + ((sndLp z) 7 - 1) ^ 2 - (sndLp z) 8

private lemma dirichletForm_isConvex : dirichletForm.IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  let X : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 9)) →ₗ[ℝ] ℝ := fstLpCLM.toLinearMap
  let Y : Fin 9 → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 9)) →ₗ[ℝ] ℝ :=
    fun i ↦ (sndCoordCLM (E := ℝ) (d := 9) i).toLinearMap
  refine ⟨(Y 7).convexOn convex_univ, fun _ ↦
    ((convexOn_const (1 : ℝ) convex_univ).add ((-Y 1).convexOn convex_univ)).congr
      fun _ _ ↦ (sub_eq_add_neg _ _).symm, fun j ↦ ?_⟩
  fin_cases j
  · exact convexOn_sub_linear (((convexOn_sq_comp_linear (Y 0)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun z _ ↦ by
        change (1 / 2 : ℝ) * (sndLp z) 0 ^ 2 = (sndLp z) 0 ^ 2 / 2; ring) (Y 2)
  · exact convexOn_sub_linear (convexOn_comp_linear convexOn_intEnvelope (Y 0)) (Y 2)
  · exact convexOn_sub_linear (((convexOn_sq_comp_linear (Y 1)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun z _ ↦ by
        change (1 / 2 : ℝ) * (sndLp z) 1 ^ 2 = (sndLp z) 1 ^ 2 / 2; ring) (Y 3)
  · exact convexOn_sub_linear (convexOn_comp_linear convexOn_intEnvelope (Y 1)) (Y 3)
  · exact (convexOn_sub_linear
      ((convexOn_sq_comp_linear (Y 1 + X)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Y 4 + (1 / 2 : ℝ) • Y 5)).congr fun z _ ↦ by
        change (1 / 2 : ℝ) * ((sndLp z) 1 + fstLp z) ^ 2 -
            ((sndLp z) 4 + (1 / 2 : ℝ) * (sndLp z) 5) =
          (1 / 2 : ℝ) * ((sndLp z) 1 + fstLp z) ^ 2 - (sndLp z) 4 -
            (1 / 2 : ℝ) * (sndLp z) 5
        ring
  · exact convexOn_sub_linear
      ((convexOn_sq_comp_linear (Y 1)).add (convexOn_sq_comp_linear X)) (Y 5)
  · exact convexOn_sub_linear (convexOn_sq_comp_linear (Y 7)) (Y 7)
  · exact convexOn_sub_linear (convexOn_even_pow_comp_affine even_two (Y 4 - Y 0 + Y 7) 1) (Y 8)
  · exact convexOn_sub_linear ((convexOn_sq_comp_linear (Y 4 - Y 0)).add
      (convexOn_even_pow_comp_affine even_two (Y 7) 1)) (Y 8)

/-- The Dirichlet indicator `dirichletFun` is convertible nonconvex on `ℝ`. -/
theorem isConvertibleNonconvex_dirichletFun : IsConvertibleNonconvex dirichletFun := by
  rw [isConvertibleNonconvex_iff]
  refine ⟨9, 1, 9, dirichletForm, ?_⟩
  rw [ConvertibleForm.represents_iff]
  refine ⟨dirichletForm_isConvex, fun x ↦ ?_⟩
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨r, rfl⟩ := hrat
    let p : ℤ := r.num
    let q : ℤ := (r.den : ℤ)
    have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by
      have h1 : (1 : ℕ) ≤ r.den := r.den_pos
      have h2 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast h1
      simpa only [q, Int.cast_natCast] using h2
    have hqx : (q : ℝ) * (r : ℝ) = (p : ℝ) := by
      rw [Rat.cast_def]
      have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      dsimp only [p, q]; push_cast; field_simp [hden_ne]
    let yBar : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![
      (p : ℝ), (q : ℝ), (p : ℝ) ^ 2 / 2, (q : ℝ) ^ 2 / 2,
      (p : ℝ), (q : ℝ) ^ 2 + (r : ℝ) ^ 2, 0, 0, 1]
    have hyBar : yBar ∈ dirichletForm.fiberSet (r : ℝ) := by
      rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
      refine ⟨fun i ↦ by fin_cases i; change 1 - (q : ℝ) ≤ 0; linarith, fun j ↦ ?_⟩
      fin_cases j
      · change (p : ℝ) ^ 2 / 2 - (p : ℝ) ^ 2 / 2 = 0; ring
      · change intEnvelope (p : ℝ) - (p : ℝ) ^ 2 / 2 = 0
        rw [(intEnvelope_eq_half_sq_iff (p : ℝ)).2 ⟨p, rfl⟩]; ring
      · change (q : ℝ) ^ 2 / 2 - (q : ℝ) ^ 2 / 2 = 0; ring
      · change intEnvelope (q : ℝ) - (q : ℝ) ^ 2 / 2 = 0
        rw [(intEnvelope_eq_half_sq_iff (q : ℝ)).2 ⟨q, rfl⟩]; ring
      · change (1 / 2 : ℝ) * ((q : ℝ) + (r : ℝ)) ^ 2 - (p : ℝ) -
          (1 / 2 : ℝ) * ((q : ℝ) ^ 2 + (r : ℝ) ^ 2) = 0; linarith
      · change (q : ℝ) ^ 2 + (r : ℝ) ^ 2 - ((q : ℝ) ^ 2 + (r : ℝ) ^ 2) = 0; ring
      · change (0 : ℝ) ^ 2 - 0 = 0; ring
      · change ((p : ℝ) - (p : ℝ) + 0 - 1) ^ 2 - 1 = 0; ring
      · change ((p : ℝ) - (p : ℝ)) ^ 2 + (0 - 1) ^ 2 - 1 = 0; ring
    refine ⟨yBar, hyBar, by rw [dirichletFun_eq_zero_of_rat ⟨r, rfl⟩]; rfl, fun y hy ↦ ?_⟩
    rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
    have hbin := hy.2 6; change y 7 ^ 2 - y 7 = 0 at hbin
    change (0 : ℝ) ≤ y 7
    rcases mul_eq_zero.1 (show y 7 * (y 7 - 1) = 0 by linarith) with h | h <;> linarith
  · let yBar : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![
      0, 1, 0, 1 / 2, x, 1 + x ^ 2, 0, 1, x ^ 2]
    have hyBar : yBar ∈ dirichletForm.fiberSet x := by
      rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
      refine ⟨fun i ↦ by fin_cases i; change 1 - (1 : ℝ) ≤ 0; norm_num, fun j ↦ ?_⟩
      fin_cases j
      · change (0 : ℝ) ^ 2 / 2 - 0 = 0; ring
      · change intEnvelope 0 - 0 = 0
        rw [(intEnvelope_eq_half_sq_iff 0).2 ⟨0, by norm_num⟩]; norm_num
      · change (1 : ℝ) ^ 2 / 2 - 1 / 2 = 0; ring
      · change intEnvelope 1 - 1 / 2 = 0
        rw [(intEnvelope_eq_half_sq_iff 1).2 ⟨1, by norm_num⟩]; norm_num
      · change (1 / 2 : ℝ) * (1 + x) ^ 2 - x - (1 / 2 : ℝ) * (1 + x ^ 2) = 0; ring
      · change (1 : ℝ) ^ 2 + x ^ 2 - (1 + x ^ 2) = 0; ring
      · change (1 : ℝ) ^ 2 - 1 = 0; ring
      · change (x - 0 + 1 - 1) ^ 2 - x ^ 2 = 0; ring
      · change (x - 0) ^ 2 + (1 - 1) ^ 2 - x ^ 2 = 0; ring
    refine ⟨yBar, hyBar, by rw [dirichletFun_eq_one_of_not_rat hrat]; rfl, fun y hy ↦ ?_⟩
    rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
    have hi := hy.1 0; change 1 - y 1 ≤ 0 at hi
    have h0 := hy.2 0; have h1 := hy.2 1; have h2 := hy.2 2; have h3 := hy.2 3
    have h4 := hy.2 4; have h5 := hy.2 5; have h6 := hy.2 6; have h7 := hy.2 7; have h8 := hy.2 8
    change y 0 ^ 2 / 2 - y 2 = 0 at h0; change intEnvelope (y 0) - y 2 = 0 at h1
    change y 1 ^ 2 / 2 - y 3 = 0 at h2; change intEnvelope (y 1) - y 3 = 0 at h3
    change (1 / 2 : ℝ) * (y 1 + x) ^ 2 - y 4 - (1 / 2 : ℝ) * y 5 = 0 at h4
    change y 1 ^ 2 + x ^ 2 - y 5 = 0 at h5; change y 7 ^ 2 - y 7 = 0 at h6
    change (y 4 - y 0 + y 7 - 1) ^ 2 - y 8 = 0 at h7
    change (y 4 - y 0) ^ 2 + (y 7 - 1) ^ 2 - y 8 = 0 at h8
    obtain ⟨p, hp⟩ := (intEnvelope_eq_half_sq_iff (y 0)).1 (by linarith)
    obtain ⟨q, hq⟩ := (intEnvelope_eq_half_sq_iff (y 1)).1 (by linarith)
    have hy4 : y 4 = y 1 * x := by linarith
    have hne : y 4 - y 0 ≠ 0 := fun hzero ↦ by
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hp_eq : (p : ℝ) = x * (q : ℝ) := by
        have h1' : y 0 = y 1 * x := by linarith
        rw [← hp, ← hq] at h1'; linarith
      exact hrat ⟨(p : ℚ) / (q : ℚ), by
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hq_ne]; exact hp_eq⟩
    rcases mul_eq_zero.1 (show (y 4 - y 0) * (y 7 - 1) = 0 by nlinarith) with h | h
    · exact absurd h hne
    · change (1 : ℝ) ≤ y 7; linarith

/-- Every sublevel set `{x : ℝ | f x ≤ c}` of a convertible nonconvex function `f : ℝ → ℝ` is
`Fσ` (a countable union of closed subsets of `ℝ`). -/
theorem isFsigma_sublevel_of_isConvertibleNonconvex {f : ℝ → ℝ}
    (hf : IsConvertibleNonconvex f) (c : ℝ) :
    ∃ F : ℕ → Set ℝ, (∀ k, IsClosed (F k)) ∧ {x : ℝ | f x ≤ c} = ⋃ k : ℕ, F k := by
  rw [isConvertibleNonconvex_iff] at hf
  obtain ⟨m, s, r, form, hrep⟩ := hf
  have hconv := hrep.isConvex
  rw [ConvertibleForm.isConvex_iff] at hconv
  let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    {z ∈ form.feasibleSet | form.g z ≤ c}
  have hg_cont : Continuous form.g := continuousOn_univ.1 (hconv.1.continuousOn isOpen_univ)
  have hgI_cont : ∀ i, Continuous (form.gIneq i) := fun i ↦
    continuousOn_univ.1 ((hconv.2.1 i).continuousOn isOpen_univ)
  have hhE_cont : ∀ j, Continuous (form.hEq j) := fun j ↦
    continuousOn_univ.1 ((hconv.2.2 j).continuousOn isOpen_univ)
  have hS_closed : IsClosed S := by
    have hfeas1 : IsClosed {z | ∀ i, form.gIneq i z ≤ 0} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le (hgI_cont i) continuous_const
    have hfeas2 : IsClosed {z | ∀ j, form.hEq j z = 0} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun j ↦ isClosed_eq (hhE_cont j) continuous_const
    have hfeas : IsClosed form.feasibleSet := by
      rw [ConvertibleForm.feasibleSet_def]
      exact hfeas1.inter hfeas2
    exact hfeas.inter (isClosed_le hg_cont continuous_const)
  have hproj : {x : ℝ | f x ≤ c} = fstLp '' S := by
    ext x
    constructor
    · intro hx
      have hx' : f x ≤ c := hx
      obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
      have hgx : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using hy.2
      exact ⟨pairLp x y, ⟨hy.1, by linarith⟩, fstLp_pairLp x y⟩
    · rintro ⟨z, ⟨hzf, hzg⟩, rfl⟩
      exact (hrep.f_le_g_of_mem_feasibleSet hzf).trans hzg
  refine ⟨fun k ↦ fstLp '' (S ∩ Metric.closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) k),
    fun k ↦ (((isCompact_closedBall _ _).inter_left hS_closed).image continuous_fstLp).isClosed,
    ?_⟩
  rw [hproj]; ext x
  simp only [mem_image, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨z, hzS, hzx⟩ ↦ let ⟨k, hk⟩ := exists_nat_ge ‖z‖; ⟨k, z, ⟨hzS, hk⟩, hzx⟩,
    fun ⟨_, z, ⟨hzS, _⟩, hzx⟩ ↦ ⟨z, hzS, hzx⟩⟩

/-- The set of irrational real numbers is not `Fσ` (by the Baire category theorem and density
of `ℚ` in `ℝ`). -/
theorem not_isFsigma_irrational :
    ¬ ∃ F : ℕ → Set ℝ, (∀ k, IsClosed (F k)) ∧
      {x : ℝ | ¬ ∃ q : ℚ, (q : ℝ) = x} = ⋃ k : ℕ, F k := by
  rintro ⟨F, hclosed, hunion⟩
  let G : ℕ ⊕ ℚ → Set ℝ := Sum.elim F (fun q : ℚ ↦ {(q : ℝ)})
  have hG_closed : ∀ i, IsClosed (G i) := fun i ↦ by
    cases i with
    | inl k => exact hclosed k
    | inr q => exact isClosed_singleton
  have hG_univ : ⋃ i, G i = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := hrat; exact ⟨Sum.inr q, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (show x ∈ ⋃ k : ℕ, F k from hunion ▸ hrat)
      exact ⟨Sum.inl k, hk⟩
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hG_closed hG_univ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hεpos, hball⟩ := hx
  cases i with
  | inl k =>
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hq_Fk : (q : ℝ) ∈ F k := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact (show (q : ℝ) ∈ {y : ℝ | ¬ ∃ r : ℚ, (r : ℝ) = y} from
      hunion.symm ▸ mem_iUnion.2 ⟨k, hq_Fk⟩) ⟨q, rfl⟩
  | inr q =>
    have h1 : x ∈ ({(q : ℝ)} : Set ℝ) := hball (Metric.mem_ball_self hεpos)
    have h2 : x + ε / 2 ∈ ({(q : ℝ)} : Set ℝ) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    simp only [mem_singleton_iff] at h1 h2; linarith

/-- `-dirichletFun` is not convertible nonconvex on `ℝ`. -/
theorem not_isConvertibleNonconvex_neg_dirichletFun :
    ¬ IsConvertibleNonconvex (fun x : ℝ ↦ -dirichletFun x) := by
  intro hconv
  obtain ⟨F, hclosed, hsub⟩ := isFsigma_sublevel_of_isConvertibleNonconvex hconv (-1)
  refine not_isFsigma_irrational ⟨F, hclosed, ?_⟩
  rw [← hsub]; ext x; simp only [Set.mem_ofPred_eq]
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · rw [dirichletFun_eq_zero_of_rat hrat]
    exact ⟨fun h ↦ absurd hrat h, fun h ↦ by linarith⟩
  · rw [dirichletFun_eq_one_of_not_rat hrat]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ hrat⟩

private lemma isExactConvertibleNonconvex_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) : IsExactConvertibleNonconvex (fun _ : E ↦ c) := by
  rw [isExactConvertibleNonconvex_iff]
  refine ⟨0, 0, 0, ⟨fun _ ↦ c, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩,
    isExact_of_unique_value ⟨convexOn_const c convex_univ, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j⟩ (fun _ ↦ ⟨0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩) (fun _ _ ↦ rfl)⟩

/-- Counterexample to Proposition 1 `(i)` for negative scalars (`α = -1 ≠ 0`). -/
theorem prop1_i_counterexample :
    ∃ (f₁ : ℝ → ℝ) (α : ℝ), α ≠ 0 ∧ IsConvertibleNonconvex f₁ ∧
      ¬ IsConvertibleNonconvex (fun x ↦ α * f₁ x) :=
  ⟨dirichletFun, -1, by norm_num, isConvertibleNonconvex_dirichletFun, by
    simpa only [neg_one_mul] using not_isConvertibleNonconvex_neg_dirichletFun⟩

/-- Counterexample to Proposition 1 `(ii)` for negative coefficients (`α₁ = -1, α₂ = -1`). -/
theorem prop1_ii_counterexample :
    ∃ (f₁ f₂ : ℝ → ℝ) (α₁ α₂ : ℝ), α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      IsConvertibleNonconvex f₁ ∧ IsConvertibleNonconvex f₂ ∧
      ¬ IsConvertibleNonconvex (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) :=
  ⟨dirichletFun, fun _ ↦ 0, -1, -1, by norm_num, by norm_num,
    isConvertibleNonconvex_dirichletFun,
    (isExactConvertibleNonconvex_const (E := ℝ) 0).isConvertibleNonconvex, by
      simpa only [neg_one_mul, mul_zero, add_zero] using
        not_isConvertibleNonconvex_neg_dirichletFun⟩

/-- Counterexample to Proposition 1 `(iii)` (`f₁ = dirichletFun`, `f₂ = -1`). -/
theorem prop1_iii_counterexample :
    ∃ f₁ f₂ : ℝ → ℝ, IsConvertibleNonconvex f₁ ∧ IsConvertibleNonconvex f₂ ∧
      ¬ IsConvertibleNonconvex (fun x ↦ f₁ x * f₂ x) :=
  ⟨dirichletFun, fun _ ↦ -1, isConvertibleNonconvex_dirichletFun,
    (isExactConvertibleNonconvex_const (E := ℝ) (-1)).isConvertibleNonconvex, by
      simpa only [mul_neg_one] using not_isConvertibleNonconvex_neg_dirichletFun⟩

private lemma isConvertibleNonconvex_one_add_dirichlet :
    IsConvertibleNonconvex (fun x : ℝ ↦ 1 + dirichletFun x) := by
  have h := IsConvertibleNonconvex.add_linear_comb_nonneg (α₁ := 1) (α₂ := 1)
    (by norm_num) (by norm_num)
    (isExactConvertibleNonconvex_const (E := ℝ) 1).isConvertibleNonconvex
    isConvertibleNonconvex_dirichletFun
  simpa only [one_mul] using h

private lemma one_le_one_add_dirichlet (x : ℝ) : 1 ≤ 1 + dirichletFun x := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · rw [dirichletFun_eq_zero_of_rat hrat]; norm_num
  · rw [dirichletFun_eq_one_of_not_rat hrat]; norm_num

/-- Counterexample to Proposition 1 `(vi)` (`f₁ = 1`, `f₂ = 1 + dirichletFun ≥ 1`). -/
theorem prop1_vi_counterexample :
    ∃ f₁ f₂ : ℝ → ℝ, (∀ x, 1 ≤ f₂ x) ∧ IsConvertibleNonconvex f₁ ∧
      IsConvertibleNonconvex f₂ ∧ ¬ IsConvertibleNonconvex (fun x ↦ f₁ x / f₂ x) := by
  refine ⟨fun _ ↦ 1, fun x ↦ 1 + dirichletFun x, one_le_one_add_dirichlet,
    (isExactConvertibleNonconvex_const (E := ℝ) 1).isConvertibleNonconvex,
    isConvertibleNonconvex_one_add_dirichlet, fun hdiv ↦ ?_⟩
  obtain ⟨F, hclosed, hsub⟩ := isFsigma_sublevel_of_isConvertibleNonconvex hdiv (1 / 2)
  refine not_isFsigma_irrational ⟨F, hclosed, ?_⟩
  rw [← hsub]; ext x; simp only [Set.mem_ofPred_eq]
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · rw [dirichletFun_eq_zero_of_rat hrat]; exact ⟨fun h ↦ absurd hrat h, fun h ↦ by norm_num at h⟩
  · rw [dirichletFun_eq_one_of_not_rat hrat]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ hrat⟩

/-- Counterexample to Proposition 1 `(vii)` (`f₁ = 1 + dirichletFun ≥ 1`, `-Real.log ∘ f₁`). -/
theorem prop1_vii_counterexample :
    ∃ f₁ : ℝ → ℝ, (∀ x, 1 ≤ f₁ x) ∧ IsConvertibleNonconvex f₁ ∧
      ¬ IsConvertibleNonconvex (fun x ↦ -Real.log (f₁ x)) := by
  refine ⟨fun x ↦ 1 + dirichletFun x, one_le_one_add_dirichlet,
    isConvertibleNonconvex_one_add_dirichlet, fun hlog ↦ ?_⟩
  obtain ⟨F, hclosed, hsub⟩ := isFsigma_sublevel_of_isConvertibleNonconvex hlog (-Real.log 2)
  refine not_isFsigma_irrational ⟨F, hclosed, ?_⟩
  rw [← hsub]; ext x; simp only [Set.mem_ofPred_eq]
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · rw [dirichletFun_eq_zero_of_rat hrat, add_zero, Real.log_one, neg_zero]
    exact ⟨fun h ↦ absurd hrat h, fun h ↦ by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩
  · rw [dirichletFun_eq_one_of_not_rat hrat]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ hrat⟩

end Prop1Counterexamples

/-! ### Corollary 1: Closure of exact convertible nonconvex functions under all 8 operations -/

section Corollary1

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma exists_exact_scalar_form {f : E → ℝ} (hf : IsExactConvertibleNonconvex f) :
    ∃ (m s r : ℕ) (form : ConvertibleForm E (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) s r),
      form.IsConvex ∧ (∀ x, ∃ y, pairLp x y ∈ form.feasibleSet) ∧
      (∀ z ∈ form.feasibleSet, sndLp (sndLp z) = f (fstLp z)) := by
  rw [isExactConvertibleNonconvex_iff] at hf
  obtain ⟨m, s, r, form₀, hex⟩ := hf
  let F := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)
  let p := projLeftLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m)) (F₂ := ℝ)
  let z1 := sndSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m))
  let form : ConvertibleForm E F s (r + 1) :=
    { g := fun z ↦ z1 z
      gIneq := fun i z ↦ form₀.gIneq i (p z)
      hEq := fun j z ↦ Fin.lastCases (form₀.g (p z) - z1 z) (fun j₀ ↦ form₀.hEq j₀ (p z)) j }
  have hconv₀ := hex.represents.isConvex
  rw [ConvertibleForm.isConvex_iff] at hconv₀
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    refine ⟨z1.convexOn convex_univ, fun i ↦ convexOn_comp_linear (hconv₀.2.1 i) p, fun j ↦ ?_⟩
    refine Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j
    · simp only [form, Fin.lastCases_last]
      exact convexOn_sub_linear (convexOn_comp_linear hconv₀.1 p) z1
    · simp only [form, Fin.lastCases_castSucc]
      exact convexOn_comp_linear (hconv₀.2.2 j₀) p
  refine ⟨m, s, r + 1, form, hconv, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hex.represents.exists_mem_exactSet x
    refine ⟨pairLp y₀ (f x), ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j⟩
    · simpa only [form, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp] using hy₀.1.1 i
    · simp only [form, Fin.lastCases_last, p, projLeftLM_apply, z1, sndSndLM_apply,
        fstLp_pairLp, sndLp_pairLp]
      have hgx : form₀.g (pairLp x y₀) = f x := by simpa [fstLp_pairLp] using hy₀.2
      linarith
    · simp only [form, Fin.lastCases_castSucc, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
      exact hy₀.1.2 j₀
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hp_feas : p z ∈ form₀.feasibleSet := by
      rw [ConvertibleForm.mem_feasibleSet_iff]
      exact ⟨fun i ↦ hz.1 i, fun j₀ ↦ by
        have := hz.2 j₀.castSucc; simpa only [form, Fin.lastCases_castSucc] using this⟩
    have hlast := hz.2 (Fin.last r)
    simp only [form, Fin.lastCases_last, z1, sndSndLM_apply] at hlast
    have heq := hex.eq_of_mem_feasibleSet hp_feas
    have hfst : fstLp (p z) = fstLp z := rfl
    rw [hfst] at heq; linarith

/-- Any real scalar multiple `α * f` of an exact convertible nonconvex function is exact
convertible nonconvex. -/
theorem IsExactConvertibleNonconvex.smul {f : E → ℝ} (α : ℝ)
    (hf : IsExactConvertibleNonconvex f) :
    IsExactConvertibleNonconvex (fun x ↦ α * f x) := by
  obtain ⟨m, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_scalar_form hf
  let F := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)
  let z1 := sndSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m))
  let form : ConvertibleForm E F s r := ⟨fun z ↦ α * z1 z, form₀.gIneq, form₀.hEq⟩
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff] at hconv₀ ⊢
    exact ⟨(α • z1).convexOn convex_univ, hconv₀.2.1, hconv₀.2.2⟩
  have hex : form.IsExact (fun x ↦ α * f x) :=
    isExact_of_unique_value hconv hwit₀ fun z hz ↦ by
      change α * sndLp (sndLp z) = α * f (fstLp z)
      rw [heq₀ z hz]
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

private lemma exists_exact_pair_scalar_form {f₁ f₂ : E → ℝ}
    (hf₁ : IsExactConvertibleNonconvex f₁) (hf₂ : IsExactConvertibleNonconvex f₂) :
    ∃ (m₁ m₂ s r : ℕ)
      (form : ConvertibleForm E
        (WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ) ×
          WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))) s r),
      form.IsConvex ∧ (∀ x, ∃ y, pairLp x y ∈ form.feasibleSet) ∧
      (∀ z ∈ form.feasibleSet,
        sndLp (fstLp (sndLp z)) = f₁ (fstLp z) ∧ sndLp (sndLp (sndLp z)) = f₂ (fstLp z)) := by
  obtain ⟨m₁, s₁, r₁, form₁, hconv₁, hwit₁, heq₁⟩ := exists_exact_scalar_form hf₁
  obtain ⟨m₂, s₂, r₂, form₂, hconv₂, hwit₂, heq₂⟩ := exists_exact_scalar_form hf₂
  let F₁ := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ)
  let F₂ := WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ)
  let F := WithLp 2 (F₁ × F₂)
  let p₁ := projLeftLM (E := E) (F₁ := F₁) (F₂ := F₂)
  let p₂ := projRightLM (E := E) (F₁ := F₁) (F₂ := F₂)
  let form : ConvertibleForm E F (s₁ + s₂) (r₁ + r₂) :=
    { g := fun _ ↦ 0
      gIneq := fun i z ↦ Fin.addCases (fun i₁ ↦ form₁.gIneq i₁ (p₁ z))
        (fun i₂ ↦ form₂.gIneq i₂ (p₂ z)) i
      hEq := fun j z ↦ Fin.addCases (fun j₁ ↦ form₁.hEq j₁ (p₁ z))
        (fun j₂ ↦ form₂.hEq j₂ (p₂ z)) j }
  rw [ConvertibleForm.isConvex_iff] at hconv₁ hconv₂
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    refine ⟨convexOn_const 0 convex_univ, fun i ↦ ?_, fun j ↦ ?_⟩
    · refine Fin.addCases (m := s₁) (n := s₂) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa only [form, Fin.addCases_left] using convexOn_comp_linear (hconv₁.2.1 i₁) p₁
      · simpa only [form, Fin.addCases_right] using convexOn_comp_linear (hconv₂.2.1 i₂) p₂
    · refine Fin.addCases (m := r₁) (n := r₂) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simpa only [form, Fin.addCases_left] using convexOn_comp_linear (hconv₁.2.2 j₁) p₁
      · simpa only [form, Fin.addCases_right] using convexOn_comp_linear (hconv₂.2.2 j₂) p₂
  refine ⟨m₁, m₂, s₁ + s₂, r₁ + r₂, form, hconv, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y₁, hy₁⟩ := hwit₁ x; obtain ⟨y₂, hy₂⟩ := hwit₂ x
    refine ⟨pairLp y₁ y₂, ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff] at hy₁ hy₂ ⊢
    refine ⟨fun i ↦ Fin.addCases (m := s₁) (n := s₂) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i,
      fun j ↦ Fin.addCases (m := r₁) (n := r₂) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j⟩
    · simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
        using hy₁.1 i₁
    · simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
        using hy₂.1 i₂
    · simpa only [form, Fin.addCases_left, p₁, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
        using hy₁.2 j₁
    · simpa only [form, Fin.addCases_right, p₂, projRightLM_apply, fstLp_pairLp, sndLp_pairLp]
        using hy₂.2 j₂
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have h1 : p₁ z ∈ form₁.feasibleSet := by
      rw [ConvertibleForm.mem_feasibleSet_iff]
      exact ⟨fun i₁ ↦ by
          have := hz.1 (Fin.castAdd s₂ i₁); simpa only [form, Fin.addCases_left] using this,
        fun j₁ ↦ by
          have := hz.2 (Fin.castAdd r₂ j₁); simpa only [form, Fin.addCases_left] using this⟩
    have h2 : p₂ z ∈ form₂.feasibleSet := by
      rw [ConvertibleForm.mem_feasibleSet_iff]
      exact ⟨fun i₂ ↦ by
          have := hz.1 (Fin.natAdd s₁ i₂); simpa only [form, Fin.addCases_right] using this,
        fun j₂ ↦ by
          have := hz.2 (Fin.natAdd r₁ j₂); simpa only [form, Fin.addCases_right] using this⟩
    exact ⟨heq₁ (p₁ z) h1, heq₂ (p₂ z) h2⟩

/-- Any real linear combination `α₁ * f₁ + α₂ * f₂` of exact convertible nonconvex functions is
exact convertible nonconvex. -/
theorem IsExactConvertibleNonconvex.add_linear_comb {f₁ f₂ : E → ℝ} (α₁ α₂ : ℝ)
    (hf₁ : IsExactConvertibleNonconvex f₁) (hf₂ : IsExactConvertibleNonconvex f₂) :
    IsExactConvertibleNonconvex (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) := by
  obtain ⟨m₁, m₂, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_pair_scalar_form hf₁ hf₂
  let F := WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let z1 := sndFstSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let z2 := sndSndSndLM (E := E) (F₁ := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ))
    (F₂ := EuclideanSpace ℝ (Fin m₂))
  let form : ConvertibleForm E F s r := ⟨fun z ↦ α₁ * z1 z + α₂ * z2 z, form₀.gIneq, form₀.hEq⟩
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff] at hconv₀ ⊢
    exact ⟨(α₁ • z1 + α₂ • z2).convexOn convex_univ, hconv₀.2.1, hconv₀.2.2⟩
  have hex : form.IsExact (fun x ↦ α₁ * f₁ x + α₂ * f₂ x) :=
    isExact_of_unique_value hconv hwit₀ fun z hz ↦ by
      obtain ⟨h1, h2⟩ := heq₀ z hz
      change α₁ * sndLp (fstLp (sndLp z)) + α₂ * sndLp (sndLp (sndLp z)) =
        α₁ * f₁ (fstLp z) + α₂ * f₂ (fstLp z)
      rw [h1, h2]
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

/-- The product `f₁ * f₂` of exact convertible nonconvex functions is exact convertible nonconvex
(via polarization `0.5 (z₁ + z₂)² - 0.5 z₃`, `z₁² + z₂² - z₃ = 0`). -/
theorem IsExactConvertibleNonconvex.mul {f₁ f₂ : E → ℝ}
    (hf₁ : IsExactConvertibleNonconvex f₁) (hf₂ : IsExactConvertibleNonconvex f₂) :
    IsExactConvertibleNonconvex (fun x ↦ f₁ x * f₂ x) := by
  obtain ⟨m₁, m₂, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_pair_scalar_form hf₁ hf₂
  let F₀ := WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let F := WithLp 2 (F₀ × ℝ)
  let p := projLeftLM (E := E) (F₁ := F₀) (F₂ := ℝ)
  let z1 := sndFstFstSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ)) (F₃ := ℝ)
  let z2 := sndSndFstSndLM (E := E) (F₁ := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ))
    (F₂ := EuclideanSpace ℝ (Fin m₂)) (F₃ := ℝ)
  let z3 := sndSndLM (E := E) (F₁ := F₀)
  let form : ConvertibleForm E F s (r + 1) :=
    { g := fun z ↦ (1 / 2 : ℝ) * (z1 z + z2 z) ^ 2 - (1 / 2 : ℝ) * z3 z
      gIneq := fun i z ↦ form₀.gIneq i (p z)
      hEq := fun j z ↦ Fin.lastCases (z1 z ^ 2 + z2 z ^ 2 - z3 z)
        (fun j₀ ↦ form₀.hEq j₀ (p z)) j }
  rw [ConvertibleForm.isConvex_iff] at hconv₀
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    refine ⟨convexOn_sub_linear
        ((convexOn_sq_comp_linear (z1 + z2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
        ((1 / 2 : ℝ) • z3),
      fun i ↦ convexOn_comp_linear (hconv₀.2.1 i) p, fun j ↦ ?_⟩
    refine Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j
    · simp only [form, Fin.lastCases_last]
      exact convexOn_sub_linear ((convexOn_sq_comp_linear z1).add (convexOn_sq_comp_linear z2)) z3
    · simp only [form, Fin.lastCases_castSucc]
      exact convexOn_comp_linear (hconv₀.2.2 j₀) p
  have hex : form.IsExact (fun x ↦ f₁ x * f₂ x) := by
    refine isExact_of_unique_value hconv (fun x ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨y₀, hy₀⟩ := hwit₀ x
      obtain ⟨h1, h2⟩ := heq₀ (pairLp x y₀) hy₀
      simp only [fstLp_pairLp, sndLp_pairLp] at h1 h2
      refine ⟨pairLp y₀ (f₁ x ^ 2 + f₂ x ^ 2), ?_⟩
      rw [ConvertibleForm.mem_feasibleSet_iff] at hy₀ ⊢
      refine ⟨fun i ↦ ?_, fun j ↦ Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j⟩
      · simpa only [form, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp] using hy₀.1 i
      · simp only [form, Fin.lastCases_last, z1, z2, z3, sndFstFstSndLM_apply,
          sndSndFstSndLM_apply, sndSndLM_apply, fstLp_pairLp, sndLp_pairLp, h1, h2]
        ring
      · simp only [form, Fin.lastCases_castSucc, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
        exact hy₀.2 j₀
    · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
      have hp : p z ∈ form₀.feasibleSet := by
        rw [ConvertibleForm.mem_feasibleSet_iff]
        exact ⟨fun i ↦ hz.1 i, fun j₀ ↦ by
          have := hz.2 j₀.castSucc; simpa only [form, Fin.lastCases_castSucc] using this⟩
      obtain ⟨h1, h2⟩ := heq₀ (p z) hp
      have hlast := hz.2 (Fin.last r)
      simp only [form, Fin.lastCases_last, z1, z2, z3, sndFstFstSndLM_apply,
        sndSndFstSndLM_apply, sndSndLM_apply] at hlast
      change (1 / 2 : ℝ) * (sndLp (fstLp (fstLp (sndLp z))) + sndLp (sndLp (fstLp (sndLp z)))) ^ 2 -
        (1 / 2 : ℝ) * sndLp (sndLp z) = f₁ (fstLp z) * f₂ (fstLp z)
      have h1' : sndLp (fstLp (fstLp (sndLp z))) = f₁ (fstLp z) := h1
      have h2' : sndLp (sndLp (fstLp (sndLp z))) = f₂ (fstLp z) := h2
      rw [h1', h2'] at hlast ⊢; linarith
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

/-- Composition with a monotone increasing convex function preserves
`IsExactConvertibleNonconvex`. -/
theorem IsExactConvertibleNonconvex.comp_monotone_convex {f : E → ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hmono : Monotone φ) (hf : IsExactConvertibleNonconvex f) :
    IsExactConvertibleNonconvex (φ ∘ f) := by
  rw [isExactConvertibleNonconvex_iff] at hf ⊢
  obtain ⟨m, s, r, form₀, hex⟩ := hf
  have hconv₀ := hex.represents.isConvex
  rw [ConvertibleForm.isConvex_iff] at hconv₀
  let form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r :=
    ⟨fun z ↦ φ (form₀.g z), form₀.gIneq, form₀.hEq⟩
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    exact ⟨convexOn_comp_monotone hφ hmono hconv₀.1, hconv₀.2.1, hconv₀.2.2⟩
  refine ⟨m, s, r, form, isExact_of_unique_value hconv
    (fun x ↦ let ⟨y, hy⟩ := hex.represents.exists_mem_exactSet x; ⟨y, hy.1⟩)
    (fun z hz ↦ congrArg φ (hex.eq_of_mem_feasibleSet hz))⟩

/-- Pointwise maximum of exact convertible nonconvex functions is exact convertible nonconvex. -/
theorem IsExactConvertibleNonconvex.sup {f₁ f₂ : E → ℝ}
    (hf₁ : IsExactConvertibleNonconvex f₁) (hf₂ : IsExactConvertibleNonconvex f₂) :
    IsExactConvertibleNonconvex (fun x ↦ max (f₁ x) (f₂ x)) := by
  obtain ⟨m₁, m₂, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_pair_scalar_form hf₁ hf₂
  let F := WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let z1 := sndFstSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let z2 := sndSndSndLM (E := E) (F₁ := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ))
    (F₂ := EuclideanSpace ℝ (Fin m₂))
  let form : ConvertibleForm E F s r := ⟨fun z ↦ max (z1 z) (z2 z), form₀.gIneq, form₀.hEq⟩
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff] at hconv₀ ⊢
    exact ⟨(z1.convexOn convex_univ).sup (z2.convexOn convex_univ), hconv₀.2.1, hconv₀.2.2⟩
  have hex : form.IsExact (fun x ↦ max (f₁ x) (f₂ x)) :=
    isExact_of_unique_value hconv hwit₀ fun z hz ↦ by
      obtain ⟨h1, h2⟩ := heq₀ z hz
      change max (sndLp (fstLp (sndLp z))) (sndLp (sndLp (sndLp z))) =
        max (f₁ (fstLp z)) (f₂ (fstLp z))
      rw [h1, h2]
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

/-- Quotient `f₁ / f₂` of exact convertible nonconvex functions is exact convertible nonconvex
when `f₂` is everywhere nonzero. -/
theorem IsExactConvertibleNonconvex.div {f₁ f₂ : E → ℝ} (h₂ne : ∀ x, f₂ x ≠ 0)
    (hf₁ : IsExactConvertibleNonconvex f₁) (hf₂ : IsExactConvertibleNonconvex f₂) :
    IsExactConvertibleNonconvex (fun x ↦ f₁ x / f₂ x) := by
  obtain ⟨m₁, m₂, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_pair_scalar_form hf₁ hf₂
  let F₀ := WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ))
  let F := WithLp 2 (F₀ × EuclideanSpace ℝ (Fin 2))
  let p := projLeftLM (E := E) (F₁ := F₀) (F₂ := EuclideanSpace ℝ (Fin 2))
  let z1 := sndFstFstSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m₁))
    (F₂ := WithLp 2 (EuclideanSpace ℝ (Fin m₂) × ℝ)) (F₃ := EuclideanSpace ℝ (Fin 2))
  let z2 := sndSndFstSndLM (E := E) (F₁ := WithLp 2 (EuclideanSpace ℝ (Fin m₁) × ℝ))
    (F₂ := EuclideanSpace ℝ (Fin m₂)) (F₃ := EuclideanSpace ℝ (Fin 2))
  let y3 := sndSndCoordLM (E := E) (F₀ := F₀) (d := 2) 0
  let y4 := sndSndCoordLM (E := E) (F₀ := F₀) (d := 2) 1
  let form : ConvertibleForm E F s (r + 2) :=
    { g := fun z ↦ y3 z
      gIneq := fun i z ↦ form₀.gIneq i (p z)
      hEq := fun j z ↦ Fin.addCases (fun j₀ ↦ form₀.hEq j₀ (p z))
        (fun k : Fin 2 ↦ match k with
          | ⟨0, _⟩ => (1 / 4 : ℝ) * (y3 z + z2 z) ^ 2 - y4 z - z1 z
          | ⟨1, _⟩ => (1 / 4 : ℝ) * (y3 z - z2 z) ^ 2 - y4 z) j }
  rw [ConvertibleForm.isConvex_iff] at hconv₀
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    refine ⟨y3.convexOn convex_univ, fun i ↦ convexOn_comp_linear (hconv₀.2.1 i) p, fun j ↦ ?_⟩
    refine Fin.addCases (m := r) (n := 2) (fun j₀ ↦ ?_) (fun k ↦ ?_) j
    · simpa only [form, Fin.addCases_left] using convexOn_comp_linear (hconv₀.2.2 j₀) p
    · fin_cases k
      · simp only [form, Fin.addCases_right]
        exact (convexOn_sub_linear
          ((convexOn_sq_comp_linear (y3 + z2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 4))
          (y4 + z1)).congr fun z _ ↦ by simp only [LinearMap.add_apply, smul_eq_mul]; ring
      · simp only [form, Fin.addCases_right]
        exact convexOn_sub_linear
          ((convexOn_sq_comp_linear (y3 - z2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)) y4
  have hex : form.IsExact (fun x ↦ f₁ x / f₂ x) := by
    refine isExact_of_unique_value hconv (fun x ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨y₀, hy₀⟩ := hwit₀ x
      obtain ⟨h1, h2⟩ := heq₀ (pairLp x y₀) hy₀
      simp only [fstLp_pairLp, sndLp_pairLp] at h1 h2
      let qx : ℝ := f₁ x / f₂ x
      let yAux : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![qx, (1 / 4 : ℝ) * (qx - f₂ x) ^ 2]
      refine ⟨pairLp y₀ yAux, ?_⟩
      rw [ConvertibleForm.mem_feasibleSet_iff] at hy₀ ⊢
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa only [form, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp] using hy₀.1 i
      · refine Fin.addCases (m := r) (n := 2) (fun j₀ ↦ ?_) (fun k ↦ ?_) j
        · simpa only [form, Fin.addCases_left, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
            using hy₀.2 j₀
        · fin_cases k
          · simp only [form, Fin.addCases_right]
            change (1 / 4 : ℝ) * (qx + sndLp (sndLp y₀)) ^ 2 -
              (1 / 4 : ℝ) * (qx - f₂ x) ^ 2 - sndLp (fstLp y₀) = 0
            rw [h1, h2]; linarith [div_mul_cancel₀ (f₁ x) (h₂ne x)]
          · simp only [form, Fin.addCases_right]
            change (1 / 4 : ℝ) * (qx - sndLp (sndLp y₀)) ^ 2 -
              (1 / 4 : ℝ) * (qx - f₂ x) ^ 2 = 0
            rw [h2]; ring
    · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
      have hp : p z ∈ form₀.feasibleSet := by
        rw [ConvertibleForm.mem_feasibleSet_iff]
        exact ⟨fun i ↦ hz.1 i, fun j₀ ↦ by
          have := hz.2 (Fin.castAdd 2 j₀); simpa only [form, Fin.addCases_left] using this⟩
      obtain ⟨h1, h2⟩ := heq₀ (p z) hp
      have he0 := hz.2 (Fin.natAdd r 0); have he1 := hz.2 (Fin.natAdd r 1)
      simp only [form, Fin.addCases_right] at he0 he1
      change (1 / 4 : ℝ) * ((sndLp (sndLp z)) 0 + sndLp (sndLp (fstLp (sndLp z)))) ^ 2 -
        (sndLp (sndLp z)) 1 - sndLp (fstLp (fstLp (sndLp z))) = 0 at he0
      change (1 / 4 : ℝ) * ((sndLp (sndLp z)) 0 - sndLp (sndLp (fstLp (sndLp z)))) ^ 2 -
        (sndLp (sndLp z)) 1 = 0 at he1
      have h1' : sndLp (fstLp (fstLp (sndLp z))) = f₁ (fstLp z) := h1
      have h2' : sndLp (sndLp (fstLp (sndLp z))) = f₂ (fstLp z) := h2
      rw [h1', h2'] at he0; rw [h2'] at he1
      change (sndLp (sndLp z)) 0 = f₁ (fstLp z) / f₂ (fstLp z)
      exact (eq_div_iff (h₂ne (fstLp z))).2 (by linarith)
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

/-- `-Real.log ∘ f₁` is exact convertible nonconvex when `f₁` is exact convertible nonconvex and
strictly positive everywhere. -/
theorem IsExactConvertibleNonconvex.neg_log {f₁ : E → ℝ} (hpos : ∀ x, 0 < f₁ x)
    (hf₁ : IsExactConvertibleNonconvex f₁) :
    IsExactConvertibleNonconvex (fun x ↦ -Real.log (f₁ x)) := by
  obtain ⟨m, s, r, form₀, hconv₀, hwit₀, heq₀⟩ := exists_exact_scalar_form hf₁
  let F₀ := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)
  let F := WithLp 2 (F₀ × ℝ)
  let p := projLeftLM (E := E) (F₁ := F₀) (F₂ := ℝ)
  let z1 := sndFstSndLM (E := E) (F₁ := EuclideanSpace ℝ (Fin m)) (F₂ := ℝ)
  let y2 := sndSndLM (E := E) (F₁ := F₀)
  let form : ConvertibleForm E F s (r + 1) :=
    { g := fun z ↦ y2 z
      gIneq := fun i z ↦ form₀.gIneq i (p z)
      hEq := fun j z ↦ Fin.lastCases (Real.exp (-y2 z) - z1 z) (fun j₀ ↦ form₀.hEq j₀ (p z)) j }
  rw [ConvertibleForm.isConvex_iff] at hconv₀
  have hconv : form.IsConvex := by
    rw [ConvertibleForm.isConvex_iff]
    refine ⟨y2.convexOn convex_univ, fun i ↦ convexOn_comp_linear (hconv₀.2.1 i) p, fun j ↦ ?_⟩
    refine Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j
    · simp only [form, Fin.lastCases_last]
      exact convexOn_sub_linear (convexOn_exp_comp ((-y2).convexOn convex_univ)) z1
    · simp only [form, Fin.lastCases_castSucc]
      exact convexOn_comp_linear (hconv₀.2.2 j₀) p
  have hex : form.IsExact (fun x ↦ -Real.log (f₁ x)) := by
    refine isExact_of_unique_value hconv (fun x ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨y₀, hy₀⟩ := hwit₀ x
      have h1 := heq₀ (pairLp x y₀) hy₀
      simp only [fstLp_pairLp, sndLp_pairLp] at h1
      refine ⟨pairLp y₀ (-Real.log (f₁ x)), ?_⟩
      rw [ConvertibleForm.mem_feasibleSet_iff] at hy₀ ⊢
      refine ⟨fun i ↦ ?_, fun j ↦ Fin.lastCases (n := r) ?_ (fun j₀ ↦ ?_) j⟩
      · simpa only [form, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp] using hy₀.1 i
      · simp only [form, Fin.lastCases_last, y2, z1, sndSndLM_apply, sndFstSndLM_apply,
          fstLp_pairLp, sndLp_pairLp, h1, neg_neg, Real.exp_log (hpos x), sub_self]
      · simp only [form, Fin.lastCases_castSucc, p, projLeftLM_apply, fstLp_pairLp, sndLp_pairLp]
        exact hy₀.2 j₀
    · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
      have hp : p z ∈ form₀.feasibleSet := by
        rw [ConvertibleForm.mem_feasibleSet_iff]
        exact ⟨fun i ↦ hz.1 i, fun j₀ ↦ by
          have := hz.2 j₀.castSucc; simpa only [form, Fin.lastCases_castSucc] using this⟩
      have h1 := heq₀ (p z) hp
      have hlast := hz.2 (Fin.last r)
      simp only [form, Fin.lastCases_last, y2, z1, sndSndLM_apply, sndFstSndLM_apply] at hlast
      have h1' : sndLp (fstLp (sndLp z)) = f₁ (fstLp z) := h1
      rw [h1'] at hlast
      have hlog := congrArg Real.log (show Real.exp (-sndLp (sndLp z)) = f₁ (fstLp z) by linarith)
      rw [Real.log_exp] at hlog
      change sndLp (sndLp z) = -Real.log (f₁ (fstLp z)); linarith
  exact IsExactConvertibleNonconvex.of_form_finiteDimensional form hex

/-- For `0 ≤ a` (in particular `1 < a`), `x ↦ Real.exp (a * f₁ x)` is exact convertible nonconvex
whenever `f₁` is. -/
theorem IsExactConvertibleNonconvex.exp_mul_nonneg {f₁ : E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf₁ : IsExactConvertibleNonconvex f₁) :
    IsExactConvertibleNonconvex (fun x ↦ Real.exp (a * f₁ x)) :=
  hf₁.comp_monotone_convex (convexOn_exp_comp ((LinearMap.mul ℝ ℝ a).convexOn convex_univ))
    fun _ _ ht ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht ha)

end Corollary1

end Papers.arxiv_2201_04264
