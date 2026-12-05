module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.ConstitutiveMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# First-Order Variation Operator and Coframe Variation Expansion

This module formalizes Section 2.3 ("Variation operator on differential forms", `main.tex` lines
244–308) of Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`):

1. **First-order variational calculus on smooth `1`-parameter families (`Definition 3`,
   `\label{2.2--1}`–`\label{2.2--5}`)**:
   - `HasFunVariation`, `HasUntwistedVariation`, and `HasTwistedVariation` defined via pointwise
     derivatives `HasDerivAt · · 0` of smooth `1`-parameter families of scalar functions, untwisted
     `k`-forms, and twisted `k`-forms (allowing completely independent variations of physical fields
     `A` and coframes `ϑ^α` via affine perturbations `s ↦ A₀ + s • δA`).
   - Linearity over non-dynamical scalar fields, exterior-product Leibniz rules, commutation
     with the exterior derivative `d` on affine and finite-span
     families, and the `1`-form coframe variation formulas.
2. **Coframe expansion of form variations**:
   - Automatic differentiability of dual frame vectors and coframe components along any smooth
     coframe family (`exists_untwistedComponent_variation`), together with the general `p`-form
     variation decomposition `δA = (1 / p!) (δA_{α₁⋯α_p}) ϑ^{α₁} ∧ ⋯ ∧ ϑ^{α_p} + δϑ^α ∧ (e_α ⌋ A)`
     (`untwisted_variation_expansion`).

## Main declarations

- `Papers.arxiv_2211_03092.HasFunVariation`,
  `Papers.arxiv_2211_03092.HasUntwistedVariation`,
  `Papers.arxiv_2211_03092.HasTwistedVariation`
- `Papers.arxiv_2211_03092.SmoothCoframe.hasUntwistedVariation_basisForm`,
  `Papers.arxiv_2211_03092.SmoothCoframe.exists_untwistedComponent_variation`,
  `Papers.arxiv_2211_03092.SmoothCoframe.untwisted_variation_expansion`,
  `Papers.arxiv_2211_03092.SmoothCoframe.oneForm_variation_expansion`,
  `Papers.arxiv_2211_03092.SmoothCoframe.oneForm_variation_interior_expansion`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - `\label{2.2--1}`–`\label{2.2--5}` (lines 258–284):
    `HasUntwistedVariation.linearComb`, `HasTwistedVariation.linearComb`,
    `HasUntwistedVariation.wedge`, `HasTwistedVariation.wedgeLeft`,
    `HasTwistedVariation.wedgeRight`, `hasUntwistedVariation_extDeriv_affine`,
    `hasTwistedVariation_extDeriv_affine`, `SmoothCoframe.oneForm_variation_expansion`,
    `SmoothCoframe.oneForm_variation_interior_expansion`.
  - `\label{2.2--6}` (lines 286–307): `SmoothCoframe.untwisted_variation_expansion`,
    `SmoothCoframe.exists_untwistedComponent_variation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

section RealCalculusHelpers

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t₀ : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t₀) :
    DifferentiableAt ℝ (fun t ↦ ∏ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t₀ : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t₀) :
    DifferentiableAt ℝ (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact differentiableAt_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (t₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const t₀ 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_matrix_det {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hM : ∀ r c : Fin n, DifferentiableAt ℝ (fun t ↦ M t r c) t₀) :
    DifferentiableAt ℝ (fun t ↦ (M t).det) t₀ := by
  have heq : (fun t ↦ (M t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, M t (σ r) r := by
    funext t
    exact Matrix.det_apply' (M t)
  rw [heq]
  refine differentiableAt_finset_sum Finset.univ
    (fun σ t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, M t (σ r) r) t₀ fun σ _ ↦ ?_
  exact (differentiableAt_const _).mul
    (differentiableAt_finset_prod Finset.univ (fun r t ↦ M t (σ r) r) t₀
      fun r _ ↦ hM (σ r) r)

private theorem hasDerivAt_fin_prod :
    ∀ {p : ℕ} (f f' : Fin p → ℝ) (g : Fin p → ℝ → ℝ),
      (∀ i : Fin p, g i 0 = f i) →
      (∀ i : Fin p, HasDerivAt (g i) (f' i) 0) →
      HasDerivAt (fun s ↦ ∏ i : Fin p, g i s)
        (∑ i : Fin p, f' i * ∏ j ∈ Finset.univ.erase i, f j) 0
  | 0, _, _, _, _, _ => by
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | m + 1, f, f', g, hg0, hgd => by
    have hprod : (fun s ↦ ∏ i : Fin (m + 1), g i s) =
        fun s ↦ g 0 s * ∏ j : Fin m, g j.succ s := by
      funext s
      exact Fin.prod_univ_succ (fun i ↦ g i s)
    rw [hprod]
    have ih := hasDerivAt_fin_prod (f ∘ Fin.succ) (f' ∘ Fin.succ) (fun j ↦ g j.succ)
      (fun j ↦ hg0 j.succ) (fun j ↦ hgd j.succ)
    have hmul := (hgd 0).mul ih
    have h0_val : (∏ j : Fin m, g j.succ 0) = ∏ j : Fin m, f j.succ := by
      refine Finset.prod_congr rfl fun j _ ↦ hg0 j.succ
    rw [hg0 0, h0_val] at hmul
    refine hmul.congr_deriv ?_
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · congr 1
      have herase0 : (Finset.univ.erase (0 : Fin (m + 1))).image
          (fun x : Fin (m + 1) ↦ x) = Finset.univ.map (Fin.succEmb m) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
          exists_eq_right, Finset.mem_map]
        constructor
        · intro hx
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hx
          exact ⟨j, by simp⟩
        · rintro ⟨j, _, hxj⟩
          rw [← hxj]
          exact Fin.succ_ne_zero j
      have hmap : (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), f j) =
          ∏ j : Fin m, f j.succ := by
        have heq_s : Finset.univ.erase (0 : Fin (m + 1)) = Finset.univ.map (Fin.succEmb m) := by
          simpa using herase0
        rw [heq_s, Finset.prod_map]
        rfl
      rw [hmap]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply]
      have herase_succ :
          (∏ k ∈ Finset.univ.erase j.succ, f k) =
            f 0 * ∏ k ∈ Finset.univ.erase j, f k.succ := by
        have hmem0 : (0 : Fin (m + 1)) ∈ Finset.univ.erase j.succ := by
          simp [(Fin.succ_ne_zero j).symm]
        rw [← Finset.mul_prod_erase _ _ hmem0]
        congr 1
        have hs : (Finset.univ.erase j.succ).erase 0 =
            (Finset.univ.erase j).map (Fin.succEmb m) := by
          ext x
          simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_map]
          constructor
          · rintro ⟨hx0, hxj⟩
            obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
            exact ⟨k, fun hkj ↦ hxj (congrArg Fin.succ hkj), by simp⟩
          · rintro ⟨k, hkj, hkx⟩
            rw [← hkx]
            exact ⟨Fin.succ_ne_zero k, fun h ↦ hkj (Fin.succ_inj.mp h)⟩
        rw [hs, Finset.prod_map]
        rfl
      rw [herase_succ]
      ring

private theorem alternating_apply_sum_smul {W : Type*} [AddCommGroup W] [Module ℝ W] :
    ∀ {p n : ℕ} (ξ : W [⋀^Fin p]→ₗ[ℝ] ℝ) (b : Fin n → W) (c : Fin p → Fin n → ℝ),
      ξ (fun j ↦ ∑ γ : Fin n, c j γ • b γ) =
        ∑ γ : Fin p → Fin n, (∏ j : Fin p, c j (γ j)) * ξ (fun j ↦ b (γ j))
  | 0, n, ξ, b, c => by
    rw [Finset.univ_unique (α := Fin 0 → Fin n), Finset.sum_singleton, Fin.prod_univ_zero,
      one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | m + 1, n, ξ, b, c => by
    have hcur : ξ (fun j ↦ ∑ γ : Fin n, c j γ • b γ) =
        (ξ.curryLeft (∑ α : Fin n, c 0 α • b α))
          (fun j : Fin m ↦ ∑ γ : Fin n, c j.succ γ • b γ) := by
      change ξ _ = ξ (Matrix.vecCons _ _)
      congr 1
      ext j
      refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hcur, map_sum]
    simp_rw [LinearMap.map_smul]
    have happ :
        (∑ α : Fin n, c 0 α • ξ.curryLeft (b α))
            (fun j : Fin m ↦ ∑ γ : Fin n, c j.succ γ • b γ) =
          ∑ α : Fin n, c 0 α *
            (ξ.curryLeft (b α)) (fun j : Fin m ↦ ∑ γ : Fin n, c j.succ γ • b γ) := by
      have hsum_eval :
          ∀ (s : Finset (Fin n)) (g : Fin n → W [⋀^Fin m]→ₗ[ℝ] ℝ) (u : Fin m → W),
            (∑ α ∈ s, g α) u = ∑ α ∈ s, g α u := by
        intro s g u
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_eval]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [smul_eq_mul]
    rw [happ]
    simp_rw [alternating_apply_sum_smul (p := m) _ b (fun j ↦ c j.succ), Finset.mul_sum]
    rw [← Finset.sum_product']
    let e : Fin n × (Fin m → Fin n) ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun ⟨α, γ'⟩ ↦ Matrix.vecCons α γ'
        invFun := fun γ ↦ (γ 0, γ ∘ Fin.succ)
        left_inv := fun ⟨α, γ'⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun γ ↦ by ext j; refine Fin.cases rfl (fun _ ↦ rfl) j }
    refine Fintype.sum_equiv e _ _ fun ⟨α, γ'⟩ ↦ ?_
    change c 0 α * ((∏ j : Fin m, c j.succ (γ' j)) *
        ξ (Matrix.vecCons (b α) (fun j ↦ b (γ' j)))) =
      (∏ j : Fin (m + 1), c j (Matrix.vecCons α γ' j)) *
        ξ (fun j ↦ b (Matrix.vecCons α γ' j))
    rw [Fin.prod_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hvec : Matrix.vecCons (b α) (fun j ↦ b (γ' j)) =
        fun j ↦ b (Matrix.vecCons α γ' j) := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hvec, mul_assoc]

end RealCalculusHelpers

section VariationOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- First-order variation `δf : C^∞⟮I, M; ℝ⟯` of a `1`-parameter family `f : ℝ → C^∞⟮I, M; ℝ⟯` of
smooth scalar functions at `s = 0`. -/
def HasFunVariation (f : ℝ → C^∞⟮I, M; ℝ⟯) (δf : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ x : M, HasDerivAt (fun s ↦ f s x) (δf x) 0

/-- Uniqueness of scalar-function variations. -/
theorem HasFunVariation.unique {f : ℝ → C^∞⟮I, M; ℝ⟯} {δf₁ δf₂ : C^∞⟮I, M; ℝ⟯}
    (h₁ : HasFunVariation f δf₁) (h₂ : HasFunVariation f δf₂) : δf₁ = δf₂ := by
  ext x
  exact (h₁ x).unique (h₂ x)

/-- A non-dynamical (constant) scalar function has zero variation. -/
theorem hasFunVariation_const (f₀ : C^∞⟮I, M; ℝ⟯) :
    HasFunVariation (fun _ ↦ f₀) 0 :=
  fun _ ↦ hasDerivAt_const 0 _

/-- Every smooth scalar variation `δf` at `f₀` is realized by `s ↦ f₀ + s • δf`. -/
theorem hasFunVariation_affine (f₀ δf : C^∞⟮I, M; ℝ⟯) :
    HasFunVariation (fun s ↦ f₀ + s • δf) δf := by
  intro x
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δf x)).const_add (f₀ x)

theorem HasFunVariation.add {f g : ℝ → C^∞⟮I, M; ℝ⟯} {δf δg : C^∞⟮I, M; ℝ⟯}
    (hf : HasFunVariation f δf) (hg : HasFunVariation g δg) :
    HasFunVariation (fun s ↦ f s + g s) (δf + δg) :=
  fun x ↦ (hf x).add (hg x)

theorem HasFunVariation.sub {f g : ℝ → C^∞⟮I, M; ℝ⟯} {δf δg : C^∞⟮I, M; ℝ⟯}
    (hf : HasFunVariation f δf) (hg : HasFunVariation g δg) :
    HasFunVariation (fun s ↦ f s - g s) (δf - δg) :=
  fun x ↦ (hf x).sub (hg x)

theorem HasFunVariation.mul {f g : ℝ → C^∞⟮I, M; ℝ⟯} {δf δg : C^∞⟮I, M; ℝ⟯}
    (hf : HasFunVariation f δf) (hg : HasFunVariation g δg) :
    HasFunVariation (fun s ↦ f s * g s) (δf * g 0 + f 0 * δg) :=
  fun x ↦ (hf x).mul (hg x)

variable [IsManifold I ∞ M]

/-- First-order variation `δA : SmoothForm I M ℝ k` of a `1`-parameter family
`A : ℝ → SmoothForm I M ℝ k` of untwisted differential `k`-forms at `s = 0`
(`main.tex` lines 258–278). -/
def HasUntwistedVariation {k : ℕ} (A : ℝ → SmoothForm I M ℝ k) (δA : SmoothForm I M ℝ k) : Prop :=
  ∀ (x : M) (v : Fin k → TangentSpace I x),
    HasDerivAt (F := ℝ) (fun s ↦ (A s).1 x v) (δA.1 x v) 0

theorem hasUntwistedVariation_iff {k : ℕ} (A : ℝ → SmoothForm I M ℝ k) (δA : SmoothForm I M ℝ k) :
    HasUntwistedVariation A δA ↔
      ∀ (x : M) (v : Fin k → TangentSpace I x),
        HasDerivAt (F := ℝ) (fun s ↦ (A s).1 x v) (δA.1 x v) 0 :=
  Iff.rfl

/-- First-order variation `δη : TwistedForm I M ℝ k` of a `1`-parameter family
`η : ℝ → TwistedForm I M ℝ k` of twisted differential `k`-forms at `s = 0`
(`main.tex` lines 258–278). -/
def HasTwistedVariation [FiniteDimensional ℝ E] {k : ℕ} (η : ℝ → TwistedForm I M ℝ k)
    (δη : TwistedForm I M ℝ k) : Prop :=
  ∀ (p : OrientationCover I M) (v : Fin k → TangentSpace I p),
    HasDerivAt (F := ℝ) (fun s ↦ (η s).toCoverForm.1 p v) (δη.toCoverForm.1 p v) 0

theorem hasTwistedVariation_iff [FiniteDimensional ℝ E] {k : ℕ} (η : ℝ → TwistedForm I M ℝ k)
    (δη : TwistedForm I M ℝ k) :
    HasTwistedVariation η δη ↔
      ∀ (p : OrientationCover I M) (v : Fin k → TangentSpace I p),
        HasDerivAt (F := ℝ) (fun s ↦ (η s).toCoverForm.1 p v) (δη.toCoverForm.1 p v) 0 :=
  Iff.rfl

theorem hasTwistedVariation_iff_toCoverForm [FiniteDimensional ℝ E] {k : ℕ}
    (η : ℝ → TwistedForm I M ℝ k) (δη : TwistedForm I M ℝ k) :
    HasTwistedVariation η δη ↔
      HasUntwistedVariation (fun s ↦ (η s).toCoverForm) δη.toCoverForm :=
  Iff.rfl

/-- Uniqueness of untwisted differential-form variations. -/
theorem HasUntwistedVariation.unique {k : ℕ} {A : ℝ → SmoothForm I M ℝ k}
    {δA₁ δA₂ : SmoothForm I M ℝ k} (h₁ : HasUntwistedVariation A δA₁)
    (h₂ : HasUntwistedVariation A δA₂) : δA₁ = δA₂ := by
  apply Subtype.ext; funext x; ext v
  exact (h₁ x v).unique (h₂ x v)

/-- Uniqueness of twisted differential-form variations. -/
theorem HasTwistedVariation.unique [FiniteDimensional ℝ E] {k : ℕ} {η : ℝ → TwistedForm I M ℝ k}
    {δη₁ δη₂ : TwistedForm I M ℝ k} (h₁ : HasTwistedVariation η δη₁)
    (h₂ : HasTwistedVariation η δη₂) : δη₁ = δη₂ := by
  ext1
  exact HasUntwistedVariation.unique h₁ h₂

/-- A non-dynamical (constant) untwisted `k`-form has zero variation. -/
theorem hasUntwistedVariation_const {k : ℕ} (A₀ : SmoothForm I M ℝ k) :
    HasUntwistedVariation (fun _ ↦ A₀) 0 :=
  fun _ _ ↦ hasDerivAt_const 0 _

/-- A non-dynamical (constant) twisted `k`-form has zero variation. -/
theorem hasTwistedVariation_const [FiniteDimensional ℝ E] {k : ℕ} (η₀ : TwistedForm I M ℝ k) :
    HasTwistedVariation (fun _ ↦ η₀) 0 :=
  fun _ _ ↦ hasDerivAt_const 0 _

/-- Every smooth untwisted `k`-form variation `δA` at `A₀` is realized by `s ↦ A₀ + s • δA`. -/
theorem hasUntwistedVariation_affine {k : ℕ} (A₀ δA : SmoothForm I M ℝ k) :
    HasUntwistedVariation (fun s ↦ A₀ + s • δA) δA := by
  intro x v
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((δA.1 x v : ℝ))).const_add ((A₀.1 x v : ℝ))

/-- Every smooth twisted `k`-form variation `δη` at `η₀` is realized by `s ↦ η₀ + s • δη`. -/
theorem hasTwistedVariation_affine [FiniteDimensional ℝ E] {k : ℕ}
    (η₀ δη : TwistedForm I M ℝ k) :
    HasTwistedVariation (fun s ↦ η₀ + s • δη) δη := by
  intro p v
  simpa using
    ((hasDerivAt_id (0 : ℝ)).smul_const ((δη.toCoverForm.1 p v : ℝ))).const_add
      ((η₀.toCoverForm.1 p v : ℝ))

theorem HasUntwistedVariation.add {k : ℕ} {A B : ℝ → SmoothForm I M ℝ k}
    {δA δB : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA)
    (hB : HasUntwistedVariation B δB) :
    HasUntwistedVariation (fun s ↦ A s + B s) (δA + δB) :=
  fun x v ↦ (hA x v).add (hB x v)

theorem HasUntwistedVariation.sub {k : ℕ} {A B : ℝ → SmoothForm I M ℝ k}
    {δA δB : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA)
    (hB : HasUntwistedVariation B δB) :
    HasUntwistedVariation (fun s ↦ A s - B s) (δA - δB) :=
  fun x v ↦ (hA x v).sub (hB x v)

theorem HasUntwistedVariation.neg {k : ℕ} {A : ℝ → SmoothForm I M ℝ k}
    {δA : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ -A s) (-δA) :=
  fun x v ↦ (hA x v).neg

theorem HasUntwistedVariation.smul_real {k : ℕ} (c : ℝ) {A : ℝ → SmoothForm I M ℝ k}
    {δA : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ c • A s) (c • δA) :=
  fun x v ↦ (hA x v).const_smul c

theorem HasUntwistedVariation.smul_const_fun {k : ℕ} (α : C^∞⟮I, M; ℝ⟯)
    {A : ℝ → SmoothForm I M ℝ k} {δA : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ α • A s) (α • δA) := by
  intro x v
  simpa [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul] using (hA x v).const_mul (α x)

/-- **Linearity over non-dynamical scalar fields (`main.tex` `\label{2.2--1}`, untwisted).** -/
theorem HasUntwistedVariation.linearComb {k : ℕ} (α β : C^∞⟮I, M; ℝ⟯)
    {A B : ℝ → SmoothForm I M ℝ k} {δA δB : SmoothForm I M ℝ k}
    (hA : HasUntwistedVariation A δA) (hB : HasUntwistedVariation B δB) :
    HasUntwistedVariation (fun s ↦ α • A s + β • B s) (α • δA + β • δB) :=
  (hA.smul_const_fun α).add (hB.smul_const_fun β)

theorem HasUntwistedVariation.sum {ι : Type*} (u : Finset ι) {k : ℕ}
    {A : ι → ℝ → SmoothForm I M ℝ k} {δA : ι → SmoothForm I M ℝ k}
    (hA : ∀ i ∈ u, HasUntwistedVariation (A i) (δA i)) :
    HasUntwistedVariation (fun s ↦ ∑ i ∈ u, A i s) (∑ i ∈ u, δA i) := by
  intro x v
  simpa [smoothForm_sum_apply] using
    hasDerivAt_finset_sum u (fun i s ↦ ((A i s).1 x v : ℝ)) (fun i ↦ ((δA i).1 x v : ℝ)) 0
      fun i hi ↦ hA i hi x v

theorem HasUntwistedVariation.castUntwisted {k l : ℕ} (h : k = l)
    {A : ℝ → SmoothForm I M ℝ k} {δA : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ Papers.arxiv_2211_03092.castUntwisted h (A s))
      (Papers.arxiv_2211_03092.castUntwisted h δA) := by
  cases h
  simp_rw [castUntwisted_rfl]
  exact hA

theorem HasUntwistedVariation.interior_const {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {A : ℝ → SmoothForm I M ℝ (k + 1)}
    {δA : SmoothForm I M ℝ (k + 1)} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ (A s).interior X) (δA.interior X) := by
  intro x v
  simp only [SmoothForm.interior_apply]
  exact hA x (Matrix.vecCons (X x) v)

/-- Scalar-times-form Leibniz rule `δ(f • A) = δf • A₀ + f₀ • δA` (untwisted). -/
theorem HasUntwistedVariation.smul_fun {k : ℕ} {f : ℝ → C^∞⟮I, M; ℝ⟯} {δf : C^∞⟮I, M; ℝ⟯}
    {A : ℝ → SmoothForm I M ℝ k} {δA : SmoothForm I M ℝ k}
    (hf : HasFunVariation f δf) (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ f s • A s) (δf • A 0 + f 0 • δA) := by
  intro x v
  have hm : HasDerivAt (F := ℝ) (fun s ↦ f s x * (A s).1 x v)
      (δf x * (A 0).1 x v + f 0 x * δA.1 x v) 0 :=
    (hf x).mul (hA x v)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [smul_eq_mul]
  · simp [smul_eq_mul]

/-- **Exterior-product Leibniz rule (`main.tex` `\label{2.2--2}`, untwisted).**
`δ(A ∧ B) = (δA) ∧ B₀ + A₀ ∧ (δB)`. -/
theorem HasUntwistedVariation.wedge {k l : ℕ} {A : ℝ → SmoothForm I M ℝ k}
    {δA : SmoothForm I M ℝ k} {B : ℝ → SmoothForm I M ℝ l} {δB : SmoothForm I M ℝ l}
    (hA : HasUntwistedVariation A δA) (hB : HasUntwistedVariation B δB) :
    HasUntwistedVariation (fun s ↦ SmoothForm.wedge (A s) (B s))
      (SmoothForm.wedge δA (B 0) + SmoothForm.wedge (A 0) δB) := by
  intro x v
  have heq (s : ℝ) :
      ((SmoothForm.wedge (A s) (B s)).1 x v : ℝ) =
        ((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin (k + l)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((A s).1 x (fun i ↦ v (σ (Fin.castAdd l i))) : ℝ) *
                ((B s).1 x (fun j ↦ v (σ (Fin.natAdd k j))) : ℝ)) := by
    rw [SmoothForm.wedge_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hd :
      HasDerivAt (fun s ↦ ((SmoothForm.wedge (A s) (B s)).1 x v : ℝ))
        (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin (k + l)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((δA.1 x (fun i ↦ v (σ (Fin.castAdd l i))) : ℝ) *
                  ((B 0).1 x (fun j ↦ v (σ (Fin.natAdd k j))) : ℝ)) +
                ((A 0).1 x (fun i ↦ v (σ (Fin.castAdd l i))) : ℝ) *
                  (δB.1 x (fun j ↦ v (σ (Fin.natAdd k j))) : ℝ))) 0 := by
    simp_rw [heq]
    refine HasDerivAt.const_mul _ (hasDerivAt_finset_sum Finset.univ _ _ 0 fun σ _ ↦ ?_)
    exact HasDerivAt.const_mul _ ((hA x _).mul (hB x _))
  refine hd.congr_deriv ?_
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.wedge_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul, mul_add,
    Finset.sum_add_distrib]

/-- **Commutation of `δ` with exterior derivative `d` (`main.tex` `\label{2.2--3}`, untwisted).**
For any finite smooth-parameter family `A s = ∑ i, c_i(s) • B_i`, `δ(dA) = d(δA)`. -/
theorem hasUntwistedVariation_extDeriv_sum {ι : Type*} (u : Finset ι) {k : ℕ}
    (c : ι → ℝ → ℝ) (c' : ι → ℝ) (hc : ∀ i ∈ u, HasDerivAt (c i) (c' i) 0)
    (B : ι → SmoothForm I M ℝ k) :
    HasUntwistedVariation (fun s ↦ mextDerivₗ I k (∑ i ∈ u, c i s • B i))
      (mextDerivₗ I k (∑ i ∈ u, c' i • B i)) := by
  have hlin (s : ℝ) :
      mextDerivₗ I k (∑ i ∈ u, c i s • B i) = ∑ i ∈ u, c i s • mextDerivₗ I k (B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  simp_rw [hlin, map_sum, map_smul]
  refine HasUntwistedVariation.sum u fun i hi x v ↦ ?_
  simpa using (hc i hi).smul_const (((mextDerivₗ I k (B i)).1 x v : ℝ))

/-- **Commutation `δ(dA) = d(δA)` on affine `k`-form perturbations.** -/
theorem hasUntwistedVariation_extDeriv_affine {k : ℕ} (A₀ δA : SmoothForm I M ℝ k) :
    HasUntwistedVariation (fun s ↦ mextDerivₗ I k (A₀ + s • δA)) (mextDerivₗ I k δA) := by
  have hlin (s : ℝ) : mextDerivₗ I k (A₀ + s • δA) = mextDerivₗ I k A₀ + s • mextDerivₗ I k δA := by
    rw [map_add, map_smul]
  simp_rw [hlin]
  exact hasUntwistedVariation_affine (mextDerivₗ I k A₀) (mextDerivₗ I k δA)

theorem HasUntwistedVariation.liftUntwisted {k : ℕ} {A : ℝ → SmoothForm I M ℝ k}
    {δA : SmoothForm I M ℝ k} (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ TwistedForm.liftUntwisted (A s))
      (TwistedForm.liftUntwisted δA) := by
  intro p v
  simp only [TwistedForm.liftUntwisted_apply]
  exact hA p.proj _

section TwistedVariationAlgebra

variable [FiniteDimensional ℝ E]

theorem HasTwistedVariation.add {k : ℕ} {η₁ η₂ : ℝ → TwistedForm I M ℝ k}
    {δη₁ δη₂ : TwistedForm I M ℝ k} (h₁ : HasTwistedVariation η₁ δη₁)
    (h₂ : HasTwistedVariation η₂ δη₂) :
    HasTwistedVariation (fun s ↦ η₁ s + η₂ s) (δη₁ + δη₂) :=
  HasUntwistedVariation.add h₁ h₂

theorem HasTwistedVariation.sub {k : ℕ} {η₁ η₂ : ℝ → TwistedForm I M ℝ k}
    {δη₁ δη₂ : TwistedForm I M ℝ k} (h₁ : HasTwistedVariation η₁ δη₁)
    (h₂ : HasTwistedVariation η₂ δη₂) :
    HasTwistedVariation (fun s ↦ η₁ s - η₂ s) (δη₁ - δη₂) :=
  HasUntwistedVariation.sub h₁ h₂

theorem HasTwistedVariation.neg {k : ℕ} {η : ℝ → TwistedForm I M ℝ k}
    {δη : TwistedForm I M ℝ k} (h : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ -η s) (-δη) :=
  HasUntwistedVariation.neg h

theorem HasTwistedVariation.smul_real {k : ℕ} (c : ℝ) {η : ℝ → TwistedForm I M ℝ k}
    {δη : TwistedForm I M ℝ k} (h : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ c • η s) (c • δη) :=
  HasUntwistedVariation.smul_real c h

theorem HasTwistedVariation.smul_const_fun {k : ℕ} (α : C^∞⟮I, M; ℝ⟯)
    {η : ℝ → TwistedForm I M ℝ k} {δη : TwistedForm I M ℝ k} (h : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ α • η s) (α • δη) := by
  intro p v
  simpa [TwistedForm.toCoverForm_smul_contMDiffMap] using
    (HasUntwistedVariation.smul_const_fun (TwistedForm.liftSmoothFun α) h) p v

/-- **Linearity over non-dynamical scalar fields (`main.tex` `\label{2.2--1}`, twisted).** -/
theorem HasTwistedVariation.linearComb {k : ℕ} (α β : C^∞⟮I, M; ℝ⟯)
    {η₁ η₂ : ℝ → TwistedForm I M ℝ k} {δη₁ δη₂ : TwistedForm I M ℝ k}
    (h₁ : HasTwistedVariation η₁ δη₁) (h₂ : HasTwistedVariation η₂ δη₂) :
    HasTwistedVariation (fun s ↦ α • η₁ s + β • η₂ s) (α • δη₁ + β • δη₂) :=
  (h₁.smul_const_fun α).add (h₂.smul_const_fun β)

theorem HasTwistedVariation.sum {ι : Type*} (u : Finset ι) {k : ℕ}
    {η : ι → ℝ → TwistedForm I M ℝ k} {δη : ι → TwistedForm I M ℝ k}
    (h : ∀ i ∈ u, HasTwistedVariation (η i) (δη i)) :
    HasTwistedVariation (fun s ↦ ∑ i ∈ u, η i s) (∑ i ∈ u, δη i) := by
  intro p v
  simpa [TwistedForm.toCoverForm_sum, smoothForm_sum_apply] using
    hasDerivAt_finset_sum u (fun i s ↦ ((η i s).toCoverForm.1 p v : ℝ))
      (fun i ↦ ((δη i).toCoverForm.1 p v : ℝ)) 0 fun i hi ↦ h i hi p v

theorem HasTwistedVariation.cast {k l : ℕ} (heq : k = l) {η : ℝ → TwistedForm I M ℝ k}
    {δη : TwistedForm I M ℝ k} (h : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ TwistedForm.cast heq (η s)) (TwistedForm.cast heq δη) := by
  cases heq
  simp_rw [TwistedForm.cast_rfl]
  exact h

theorem HasTwistedVariation.interior_const {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {η : ℝ → TwistedForm I M ℝ (k + 1)}
    {δη : TwistedForm I M ℝ (k + 1)} (h : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ (η s).interior X) (δη.interior X) := by
  intro p v
  simpa [TwistedForm.toCoverForm_interior] using
    (HasUntwistedVariation.interior_const (TwistedForm.liftVectorField X) h) p v

/-- Scalar-times-form Leibniz rule `δ(f • η) = δf • η₀ + f₀ • δη` (twisted). -/
theorem HasTwistedVariation.smul_fun {k : ℕ} {f : ℝ → C^∞⟮I, M; ℝ⟯} {δf : C^∞⟮I, M; ℝ⟯}
    {η : ℝ → TwistedForm I M ℝ k} {δη : TwistedForm I M ℝ k}
    (hf : HasFunVariation f δf) (hη : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ f s • η s) (δf • η 0 + f 0 • δη) := by
  intro p v
  have hm : HasDerivAt (F := ℝ) (fun s ↦ f s p.proj * (η s).toCoverForm.1 p v)
      (δf p.proj * (η 0).toCoverForm.1 p v + f 0 p.proj * δη.toCoverForm.1 p v) 0 :=
    (hf p.proj).mul (hη p v)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [TwistedForm.toCoverForm_smul_contMDiffMap, TwistedForm.liftSmoothFun_apply, smul_eq_mul]
  · simp [TwistedForm.toCoverForm_smul_contMDiffMap, TwistedForm.liftSmoothFun_apply, smul_eq_mul]

/-- **Exterior-product Leibniz rule (`main.tex` `\label{2.2--2}`, untwisted ∧ twisted).** -/
theorem HasTwistedVariation.wedgeLeft {k l : ℕ} {A : ℝ → SmoothForm I M ℝ k}
    {δA : SmoothForm I M ℝ k} {η : ℝ → TwistedForm I M ℝ l} {δη : TwistedForm I M ℝ l}
    (hA : HasUntwistedVariation A δA) (hη : HasTwistedVariation η δη) :
    HasTwistedVariation (fun s ↦ TwistedForm.wedgeLeft (A s) (η s))
      (TwistedForm.wedgeLeft δA (η 0) + TwistedForm.wedgeLeft (A 0) δη) := by
  intro p v
  simpa [TwistedForm.toCoverForm_wedgeLeft] using (hA.liftUntwisted.wedge hη) p v

/-- **Exterior-product Leibniz rule (`main.tex` `\label{2.2--2}`, twisted ∧ untwisted).** -/
theorem HasTwistedVariation.wedgeRight {k l : ℕ} {η : ℝ → TwistedForm I M ℝ k}
    {δη : TwistedForm I M ℝ k} {B : ℝ → SmoothForm I M ℝ l} {δB : SmoothForm I M ℝ l}
    (hη : HasTwistedVariation η δη) (hB : HasUntwistedVariation B δB) :
    HasTwistedVariation (fun s ↦ TwistedForm.wedgeRight (η s) (B s))
      (TwistedForm.wedgeRight δη (B 0) + TwistedForm.wedgeRight (η 0) δB) := by
  intro p v
  simpa [TwistedForm.toCoverForm_wedgeRight] using
    (HasUntwistedVariation.wedge hη hB.liftUntwisted) p v

/-- **Commutation `δ(dη) = d(δη)` on affine twisted `k`-form perturbations.** -/
theorem hasTwistedVariation_extDeriv_affine {k : ℕ} (η₀ δη : TwistedForm I M ℝ k) :
    HasTwistedVariation (fun s ↦ TwistedForm.extDeriv k (η₀ + s • δη))
      (TwistedForm.extDeriv k δη) := by
  have hlin (s : ℝ) :
      TwistedForm.extDeriv k (η₀ + s • δη) =
        TwistedForm.extDeriv k η₀ + s • TwistedForm.extDeriv k δη := by
    rw [map_add, map_smul]
  simp_rw [hlin]
  exact hasTwistedVariation_affine (TwistedForm.extDeriv k η₀) (TwistedForm.extDeriv k δη)

end TwistedVariationAlgebra

end VariationOperator

namespace SmoothCoframe

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem wedge_one_one_swap_untwisted {m : ℕ} (θ₁ θ₂ : SmoothForm I M ℝ 1)
    (φ : SmoothForm I M ℝ m) :
    castUntwisted (Nat.add_comm 1 (m + 1))
        (SmoothForm.wedge θ₁ (castUntwisted (Nat.add_comm 1 m) (SmoothForm.wedge θ₂ φ))) =
      -castUntwisted (Nat.add_comm 1 (m + 1))
        (SmoothForm.wedge θ₂ (castUntwisted (Nat.add_comm 1 m) (SmoothForm.wedge θ₁ φ))) := by
  have ha1 := congrArg (castUntwisted (show (1 + 1) + m = (m + 1) + 1 by omega))
    (wedge_assoc_castUntwisted θ₁ θ₂ φ)
  have ha2 := congrArg (castUntwisted (show (1 + 1) + m = (m + 1) + 1 by omega))
    (wedge_assoc_castUntwisted θ₂ θ₁ φ)
  rw [castUntwisted_castUntwisted] at ha1 ha2
  rw [wedge_castUntwisted_right, wedge_castUntwisted_right, castUntwisted_castUntwisted,
    castUntwisted_castUntwisted, ← ha1, ← ha2, wedge_comm_castUntwisted θ₁ θ₂]
  simp only [mul_one, pow_one, neg_one_smul, LinearMap.neg_apply, map_neg]
  rw [wedge_castUntwisted_left, castUntwisted_castUntwisted]

/-- Variation of a coframe basis `p`-form:
`δ(ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (p - 1)}) = ∑ α, δϑ^α ∧ (e_α ⌋ (ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (p - 1)}))`
(`main.tex` `\label{2.3--4}` for the identity map). -/
theorem hasUntwistedVariation_basisForm (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α)) :
    ∀ {p : ℕ} (idx : Fin p → Fin n),
      HasUntwistedVariation (fun s ↦ (C s).basisForm idx)
        (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) ((C 0).basisForm idx))
  | 0, idx => by
    simp only [basisForm_zero, wedgeInteriorUntwisted_zero, Finset.sum_const_zero]
    exact hasUntwistedVariation_const _
  | m + 1, idx => by
    have ih := hasUntwistedVariation_basisForm C hϑ (idx ∘ Fin.succ)
    have hstep := ((hϑ (idx 0)).wedge ih).castUntwisted (Nat.add_comm 1 m)
    simp_rw [← basisForm_succ] at hstep
    have heq :
        castUntwisted (Nat.add_comm 1 m)
            (SmoothForm.wedge (δϑ (idx 0)) ((C 0).basisForm (idx ∘ Fin.succ)) +
              SmoothForm.wedge ((C 0).coframe (idx 0))
                (∑ α : Fin n,
                  wedgeInteriorUntwisted (δϑ α) ((C 0).frame α)
                    ((C 0).basisForm (idx ∘ Fin.succ)))) =
          ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) ((C 0).basisForm idx) := by
      rw [map_add]
      conv_rhs =>
        arg 2; ext α
        rw [basisForm_succ, wedgeInteriorUntwisted_succ,
          (C 0).interior_wedge_coframe_untwisted α (idx 0)]
      simp_rw [map_sub, Finset.sum_sub_distrib, wedge_smul_contMDiffMap_right,
        castUntwisted_smul_contMDiffMap]
      have hfirst :
          (∑ α : Fin n,
              kroneckerFun (I := I) (M := M) α (idx 0) •
                castUntwisted (Nat.add_comm 1 m)
                  (SmoothForm.wedge (δϑ α) ((C 0).basisForm (idx ∘ Fin.succ)))) =
            castUntwisted (Nat.add_comm 1 m)
              (SmoothForm.wedge (δϑ (idx 0)) ((C 0).basisForm (idx ∘ Fin.succ))) := by
        rw [Finset.sum_eq_single (idx 0)]
        · rw [kroneckerFun_self, one_smul]
        · intro α _ hne
          rw [kroneckerFun_of_ne hne, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hfirst]
      cases m with
      | zero =>
        simp
      | succ r =>
        simp only [wedgeInteriorUntwisted_succ, map_sum]
        simp_rw [wedge_one_one_swap_untwisted (δϑ _) ((C 0).coframe (idx 0)),
          Finset.sum_neg_distrib, sub_neg_eq_add]
    rwa [heq] at hstep

private theorem hasDerivAt_dualFrameMatrix (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (x : M) (γ β : Fin n) :
    HasDerivAt (fun s ↦ ((C 0).coframe γ).1 x ![(C s).frame β x])
      (-SmoothForm.evalVectorField (δϑ γ) ((C 0).frame β) x) 0 := by
  let matM : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    Matrix.of fun a c ↦ ((C s).coframe a).1 x ![(C 0).frame c x]
  let matN : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    Matrix.of fun c b ↦ ((C 0).coframe c).1 x ![(C s).frame b x]
  have hMN (s : ℝ) : matM s * matN s = 1 := by
    ext a b
    simp only [Matrix.mul_apply, matM, matN, Matrix.of_apply, Matrix.one_apply]
    have hrepr :
        (∑ c : Fin n, (((C 0).coframe c).1 x ![(C s).frame b x]) • (C 0).frame c x) =
          (C s).frame b x := by
      have hr := ((C 0).frameBasisAt x).sum_repr ((C s).frame b x)
      simpa only [frameBasisAt_repr, frameBasisAt_apply] using hr
    have happ := congrArg
      (fun u : TangentSpace I x ↦ SmoothForm.degreeOneEquiv ((C s).coframe a) x u) hrepr
    simp only [map_sum, map_smul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec,
      (C s).coframe_apply_frame] at happ
    simp_rw [mul_comm (((C s).coframe a).1 x ![(C 0).frame _ x])]
    rw [happ]
    by_cases hba : b = a
    · subst hba; simp
    · have hab : a ≠ b := Ne.symm hba
      simp [hba, hab]
  have hNM (s : ℝ) : matN s * matM s = 1 := mul_eq_one_comm.mp (hMN s)
  have hM0 : matM 0 = 1 := by
    ext a c
    simp only [matM, Matrix.of_apply, (C 0).coframe_apply_frame, Matrix.one_apply]
    by_cases hca : c = a
    · subst hca; simp
    · have hac : a ≠ c := Ne.symm hca
      simp [hca, hac]
  have hN0 : matN 0 = 1 := by
    have h := hNM 0
    rwa [hM0, mul_one] at h
  have hN_cramer (s : ℝ) : matN s = (matM s).det⁻¹ • (matM s).adjugate := by
    have hdet1 : (matM s).det * (matN s).det = 1 := by
      rw [← Matrix.det_mul, hMN s, Matrix.det_one]
    have hdet_ne : (matM s).det ≠ 0 := left_ne_zero_of_mul_eq_one hdet1
    have hadj := congrArg (matN s * ·) (Matrix.mul_adjugate (matM s))
    rw [← mul_assoc, hNM s, one_mul, Matrix.mul_smul, mul_one] at hadj
    rw [hadj, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hM_deriv (a c : Fin n) :
      HasDerivAt (fun s ↦ matM s a c) ((δϑ a).1 x ![(C 0).frame c x]) 0 :=
    hϑ a x ![(C 0).frame c x]
  have hN_diff (c b : Fin n) : DifferentiableAt ℝ (fun s ↦ matN s c b) 0 := by
    have heq : (fun s ↦ matN s c b) = fun s ↦ (matM s).det⁻¹ * (matM s).adjugate c b := by
      funext s
      rw [hN_cramer s, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    have hdet_d : DifferentiableAt ℝ (fun s ↦ (matM s).det) 0 :=
      differentiableAt_matrix_det matM 0 fun a d ↦ (hM_deriv a d).differentiableAt
    have hdet0 : (matM 0).det ≠ 0 := by rw [hM0, Matrix.det_one]; exact one_ne_zero
    have hadj_d : DifferentiableAt ℝ (fun s ↦ (matM s).adjugate c b) 0 := by
      simp_rw [Matrix.adjugate_apply]
      refine differentiableAt_matrix_det _ 0 fun r d ↦ ?_
      by_cases hr : r = b
      · subst hr; simp [differentiableAt_const]
      · simp only [Matrix.updateRow_ne hr]
        exact (hM_deriv r d).differentiableAt
    exact (hdet_d.inv hdet0).mul hadj_d
  have hprod_deriv := hasDerivAt_finset_sum Finset.univ
    (fun c s ↦ matM s γ c * matN s c β)
    (fun c ↦ ((δϑ γ).1 x ![(C 0).frame c x] : ℝ) * matN 0 c β +
      matM 0 γ c * deriv (fun s ↦ matN s c β) 0) 0
    fun c _ ↦ (hM_deriv γ c).mul (hN_diff c β).hasDerivAt
  have hprod_const :
      (fun s ↦ ∑ c : Fin n, matM s γ c * matN s c β) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) γ β := by
    funext s
    exact congrArg (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P γ β) (hMN s)
  rw [hprod_const] at hprod_deriv
  have hzero := hprod_deriv.unique (hasDerivAt_const 0 _)
  have hsum_eval :
      (∑ c : Fin n,
          ((δϑ γ).1 x ![(C 0).frame c x] * matN 0 c β +
            matM 0 γ c * deriv (fun s ↦ matN s c β) 0)) =
        (δϑ γ).1 x ![(C 0).frame β x] + deriv (fun s ↦ matN s γ β) 0 := by
    rw [Finset.sum_add_distrib, hM0, hN0]
    congr 1
    · rw [Finset.sum_eq_single β]
      · simp
      · intro c _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum_eval] at hzero
  have hderiv_eq : deriv (fun s ↦ matN s γ β) 0 =
      -SmoothForm.evalVectorField (δϑ γ) ((C 0).frame β) x := by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    linarith
  have hd := (hN_diff γ β).hasDerivAt
  rwa [hderiv_eq] at hd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffMap_prod_apply {ι : Type*} (s : Finset ι)
    (g : ι → C^∞⟮I, M; ℝ⟯) (x : M) :
    (∏ j ∈ s, g j) x = ∏ j ∈ s, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- Explicit smooth component variations `δ(A_{idx})` along any smooth coframe family `C` and
smooth `p`-form family `A`, together with the coframe variation formula. -/
theorem exists_untwistedComponent_variation (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p : ℕ} {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p}
    (hA : HasUntwistedVariation A δA) :
    ∃ δA_comp : (Fin p → Fin n) → C^∞⟮I, M; ℝ⟯,
      (∀ idx : Fin p → Fin n,
        HasFunVariation (fun s ↦ (C s).untwistedComponent (A s) idx) (δA_comp idx)) ∧
      δA = (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n, δA_comp idx • (C 0).basisForm idx) +
        ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0) := by
  let δA_comp : (Fin p → Fin n) → C^∞⟮I, M; ℝ⟯ := fun idx ↦
    ∑ γ : Fin p → Fin n,
      ((∑ i : Fin p,
          (-SmoothForm.evalVectorField (δϑ (γ i)) ((C 0).frame (idx i))) *
            ∏ j ∈ Finset.univ.erase i, kroneckerFun (idx j) (γ j)) *
          (C 0).untwistedComponent (A 0) γ +
        (∏ j : Fin p, kroneckerFun (idx j) (γ j)) * (C 0).untwistedComponent δA γ)
  have hcomp : ∀ idx : Fin p → Fin n,
      HasFunVariation (fun s ↦ (C s).untwistedComponent (A s) idx) (δA_comp idx) := by
    intro idx x
    have heq (s : ℝ) :
        (C s).untwistedComponent (A s) idx x =
          ∑ γ : Fin p → Fin n,
            (∏ j : Fin p, ((C 0).coframe (γ j)).1 x ![(C s).frame (idx j) x]) *
              (A s).1 x (fun j ↦ (C 0).frame (γ j) x) := by
      rw [(C s).untwistedComponent_apply]
      have hvec : (fun j : Fin p ↦ (C s).frame (idx j) x) =
          fun j : Fin p ↦
            ∑ γ : Fin n, (((C 0).coframe γ).1 x ![(C s).frame (idx j) x]) • (C 0).frame γ x := by
        ext j
        have hr := ((C 0).frameBasisAt x).sum_repr ((C s).frame (idx j) x)
        simpa only [frameBasisAt_repr, frameBasisAt_apply] using hr.symm
      rw [hvec]
      exact alternating_apply_sum_smul ((A s).1 x).toAlternatingMap (fun γ ↦ (C 0).frame γ x)
        (fun j γ ↦ ((C 0).coframe γ).1 x ![(C s).frame (idx j) x])
    simp_rw [heq]
    have hd := hasDerivAt_finset_sum (Finset.univ : Finset (Fin p → Fin n))
      (fun γ s ↦
        (∏ j : Fin p, (((C 0).coframe (γ j)).1 x ![(C s).frame (idx j) x] : ℝ)) *
          ((A s).1 x (fun j ↦ (C 0).frame (γ j) x) : ℝ)) _ 0
      fun γ _ ↦
        (hasDerivAt_fin_prod
          (fun j ↦ kroneckerFun (I := I) (M := M) (idx j) (γ j) x)
          (fun j ↦ -SmoothForm.evalVectorField (δϑ (γ j)) ((C 0).frame (idx j)) x)
          (fun j s ↦ (((C 0).coframe (γ j)).1 x ![(C s).frame (idx j) x] : ℝ))
          (fun j ↦ by rw [(C 0).coframe_apply_frame, kroneckerFun_apply])
          (fun j ↦ hasDerivAt_dualFrameMatrix C hϑ x (γ j) (idx j))).mul
          (hA x (fun j ↦ (C 0).frame (γ j) x))
    refine hd.congr_deriv ?_
    simp only [δA_comp, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_neg, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
      contMDiffMap_prod_apply, (C 0).coframe_apply_frame, kroneckerFun_apply,
      untwistedComponent_apply]
  refine ⟨δA_comp, hcomp, ?_⟩
  have hexp_var :
      HasUntwistedVariation
        (fun s ↦ (p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n, (C s).untwistedComponent (A s) idx • (C s).basisForm idx)
        ((p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n,
            (δA_comp idx • (C 0).basisForm idx +
              (C 0).untwistedComponent (A 0) idx •
                ∑ α : Fin n,
                  wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) ((C 0).basisForm idx))) := by
    refine (HasUntwistedVariation.sum Finset.univ fun idx _ ↦ ?_).smul_real _
    exact HasUntwistedVariation.smul_fun (hcomp idx) (hasUntwistedVariation_basisForm C hϑ idx)
  have hA_eq :
      (fun s ↦ (p.factorial : ℝ)⁻¹ •
        ∑ idx : Fin p → Fin n, (C s).untwistedComponent (A s) idx • (C s).basisForm idx) = A := by
    funext s
    exact ((C s).untwistedExpansion (A s)).symm
  rw [hA_eq] at hexp_var
  rw [hA.unique hexp_var, Finset.sum_add_distrib, smul_add]
  congr 1
  have hpull :
      (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n,
            (C 0).untwistedComponent (A 0) idx •
              ∑ α : Fin n,
                wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) ((C 0).basisForm idx)) =
        ∑ α : Fin n,
          wedgeInteriorUntwisted (δϑ α) ((C 0).frame α)
            ((p.factorial : ℝ)⁻¹ •
              ∑ idx : Fin p → Fin n,
                (C 0).untwistedComponent (A 0) idx • (C 0).basisForm idx) := by
    let W (α : Fin n) : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ p :=
      { toFun := wedgeInteriorUntwisted (δϑ α) ((C 0).frame α)
        map_add' := wedgeInteriorUntwisted_add_right _ _
        map_smul' := fun c φ ↦ wedgeInteriorUntwisted_smul_right c _ _ φ }
    have hlhs1 :
        (p.factorial : ℝ)⁻¹ •
            (∑ idx : Fin p → Fin n,
              (C 0).untwistedComponent (A 0) idx •
                ∑ α : Fin n,
                  wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) ((C 0).basisForm idx)) =
          ∑ α : Fin n,
            (p.factorial : ℝ)⁻¹ •
              ∑ idx : Fin p → Fin n,
                (C 0).untwistedComponent (A 0) idx • W α ((C 0).basisForm idx) := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      rfl
    rw [hlhs1]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (p.factorial : ℝ)⁻¹ • ∑ idx : Fin p → Fin n,
        (C 0).untwistedComponent (A 0) idx • W α ((C 0).basisForm idx) =
      W α ((p.factorial : ℝ)⁻¹ • ∑ idx : Fin p → Fin n,
        (C 0).untwistedComponent (A 0) idx • (C 0).basisForm idx)
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    exact (wedgeInteriorUntwisted_smul_contMDiffMap_right _ _ _ _).symm
  rw [hpull, ← (C 0).untwistedExpansion (A 0)]

/-- **Coframe expansion of `p`-form variations (`main.tex` `\label{2.2--6}`).**
For any `1`-parameter smooth coframe family `C` and untwisted `p`-form family `A`,
`δA = (1 / p!) ∑_{idx} (δA_{idx}) ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (p - 1)} + ∑_α δϑ^α ∧ (e_α ⌋ A₀)`. -/
theorem untwisted_variation_expansion (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p : ℕ} {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p}
    (hA : HasUntwistedVariation A δA)
    {δA_comp : (Fin p → Fin n) → C^∞⟮I, M; ℝ⟯}
    (hcomp : ∀ idx, HasFunVariation (fun s ↦ (C s).untwistedComponent (A s) idx) (δA_comp idx)) :
    δA = (p.factorial : ℝ)⁻¹ •
        (∑ idx : Fin p → Fin n, δA_comp idx • (C 0).basisForm idx) +
      ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0) := by
  obtain ⟨δf, hδf, heq⟩ := exists_untwistedComponent_variation C hϑ hA
  have hsame (idx : Fin p → Fin n) : δf idx = δA_comp idx := (hδf idx).unique (hcomp idx)
  simp_rw [hsame] at heq
  exact heq

/-- **`1`-form coframe variation rule (`main.tex` `\label{2.2--4}`).**
For a `1`-form `A = ∑_α A_α ϑ^α`, `δA = ∑_α (δA_α) ϑ^α + ∑_α A_α (δϑ^α)`. -/
theorem oneForm_variation_expansion (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {A : ℝ → SmoothForm I M ℝ 1} {δA : SmoothForm I M ℝ 1}
    (hA : HasUntwistedVariation A δA)
    {δA_comp : Fin n → C^∞⟮I, M; ℝ⟯}
    (hcomp : ∀ α, HasFunVariation (fun s ↦ SmoothForm.evalVectorField (A s) ((C s).frame α))
      (δA_comp α)) :
    δA = (∑ α : Fin n, δA_comp α • (C 0).coframe α) +
      ∑ α : Fin n, SmoothForm.evalVectorField (A 0) ((C 0).frame α) • δϑ α := by
  have hexp (s : ℝ) : A s = ∑ α : Fin n,
      SmoothForm.evalVectorField (A s) ((C s).frame α) • (C s).coframe α := by
    refine (C s).ext_untwisted_of_frame fun x idx ↦ ?_
    rw [smoothForm_sum_apply]
    have hv : (fun j : Fin 1 ↦ (C s).frame (idx j) x) = ![(C s).frame (idx 0) x] := by
      ext i; fin_cases i; rfl
    rw [hv, Finset.sum_eq_single (idx 0)]
    · rw [SmoothForm.smul_contMDiffMap_apply, (C s).coframe_apply_frame, smul_eq_mul,
        SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
      simp
    · intro α _ hne
      rw [SmoothForm.smul_contMDiffMap_apply, (C s).coframe_apply_frame, smul_eq_mul]
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hvar :
      HasUntwistedVariation
        (fun s ↦ ∑ α : Fin n,
          SmoothForm.evalVectorField (A s) ((C s).frame α) • (C s).coframe α)
        (∑ α : Fin n,
          (δA_comp α • (C 0).coframe α +
            SmoothForm.evalVectorField (A 0) ((C 0).frame α) • δϑ α)) :=
    HasUntwistedVariation.sum Finset.univ fun α _ ↦
      HasUntwistedVariation.smul_fun (hcomp α) (hϑ α)
  simp_rw [← hexp] at hvar
  rw [hA.unique hvar, Finset.sum_add_distrib]

/-- **Interior-product form of the `1`-form variation rule (`main.tex` `\label{2.2--5}`).** -/
theorem oneForm_variation_interior_expansion (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {A : ℝ → SmoothForm I M ℝ 1} {δA : SmoothForm I M ℝ 1}
    (hA : HasUntwistedVariation A δA)
    {δA_comp : Fin n → C^∞⟮I, M; ℝ⟯}
    (hcomp : ∀ α, HasFunVariation (fun s ↦ SmoothForm.evalVectorField (A s) ((C s).frame α))
      (δA_comp α)) :
    δA = (∑ α : Fin n, δA_comp α • (C 0).coframe α) +
      ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0) := by
  rw [oneForm_variation_expansion C hϑ hA hcomp]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [wedgeInteriorUntwisted_succ, interior_oneForm_eq_ofFunction, wedge_ofFunction_right,
    castUntwisted_rfl]

end SmoothCoframe

end Papers.arxiv_2211_03092
