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

public import PaperLib.Geometry.Manifold.TwistedForm

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Coframe-Frame Duality, Basis Expansions, and Interior-Wedge Identities

This module formalizes Section 2.1 ("Operations on differential forms") of Yakov Itin,
*Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`, `main.tex` lines 131–196) on
arbitrary `n`-dimensional smooth (`C^∞`) manifolds `M` modeled on `(E, H, I)`:

1. **Zero-form equivalence and degree transport**: `zeroFormEquiv` identifying `SmoothForm I M ℝ 0`
   with `C^∞⟮I, M; ℝ⟯`, and `castUntwisted` for `ℝ`- and `C^∞(M, ℝ)`-linear degree transport.
2. **Smooth coframe and dual frame fields** (`SmoothCoframe`): smooth `1`-forms `ϑ^α` and smooth
   vector fields `e_α` (`α : Fin n`) satisfying Kronecker duality `e_α ⌋ ϑ^β = δ_α^β`
   (`main.tex` Eq. (13)), inducing pointwise tangent bases on both `M` and
   `OrientationCover I M`.
3. **All-degree `1`-form wedge-contraction**: `wedgeInteriorUntwisted` and `wedgeInteriorTwisted`
   encoding `θ ∧ (X ⌋ A)` uniformly across all degrees `k : ℕ` (vanishing in degree `0` and
   agreeing with `θ ∧ (X ⌋ A)` in positive degrees).
4. **Coframe basis expansions and top-form scalar extraction**: basis `k`-forms
   `ϑ^{α₁} ∧ ⋯ ∧ ϑ^{α_k}`, untwisted coframe expansion
   `A = (1 / k!) A_{α₁⋯α_k} ϑ^{α₁} ∧ ⋯ ∧ ϑ^{α_k}` and twisted pseudo-scalar coframe expansion
   (`main.tex` Eq. (14)), plus top-form scalar extraction `topFormRatio` relative to
   any prescribed nowhere-vanishing twisted volume element `vol`.
5. **Proposition 1 and top-form corollary** (`main.tex` Eq. (16)): proved for both
untwisted and twisted `k`-forms of every degree `k : ℕ`.

## Main declarations

- `Papers.arxiv_2211_03092.zeroFormEquiv`, `Papers.arxiv_2211_03092.SmoothCoframe`,
  `Papers.arxiv_2211_03092.IsVolumeElement`
- `Papers.arxiv_2211_03092.wedgeInteriorUntwisted`,
  `Papers.arxiv_2211_03092.wedgeInteriorTwisted`
- `Papers.arxiv_2211_03092.SmoothCoframe.basisForm`,
  `Papers.arxiv_2211_03092.SmoothCoframe.untwistedExpansion`,
  `Papers.arxiv_2211_03092.SmoothCoframe.twistedExpansion`,
  `Papers.arxiv_2211_03092.SmoothCoframe.topFormRatio`
- `Papers.arxiv_2211_03092.SmoothCoframe.interior_wedge_coframe_untwisted`,
  `Papers.arxiv_2211_03092.SmoothCoframe.interior_wedge_coframe_twisted`
- `Papers.arxiv_2211_03092.SmoothCoframe.sum_coframe_wedge_interior_untwisted`,
  `Papers.arxiv_2211_03092.SmoothCoframe.sum_coframe_wedge_interior_twisted`
- `Papers.arxiv_2211_03092.SmoothCoframe.sum_interior_coframe_wedge_untwisted`,
  `Papers.arxiv_2211_03092.SmoothCoframe.sum_interior_coframe_wedge_twisted`
- `Papers.arxiv_2211_03092.SmoothCoframe.coframe_wedge_interior_top_untwisted`,
  `Papers.arxiv_2211_03092.SmoothCoframe.coframe_wedge_interior_top_twisted`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Eq. (13) (lines 157–159): `SmoothCoframe`, `SmoothCoframe.interior_coframe`.
  - Eq. (14) (lines 162–165): `SmoothCoframe.untwistedExpansion`,
    `SmoothCoframe.twistedExpansion`.
  - Proposition 1, Eq. (16) (lines 173–177):
    `SmoothCoframe.interior_wedge_coframe_untwisted`,
    `SmoothCoframe.interior_wedge_coframe_twisted`.
  - Proposition 1, Eq. (17) (lines 179–182):
    `SmoothCoframe.sum_coframe_wedge_interior_untwisted`,
    `SmoothCoframe.sum_coframe_wedge_interior_twisted`,
    `SmoothCoframe.sum_interior_coframe_wedge_untwisted`,
    `SmoothCoframe.sum_interior_coframe_wedge_twisted`.
  - Top-form identity Eq. (19) (lines 193–196):
    `SmoothCoframe.coframe_wedge_interior_top_untwisted`,
    `SmoothCoframe.coframe_wedge_interior_top_twisted`.

## Formalization Notes

In introductory background Eq. (9) (`main.tex` line 142), the graded
commutativity sign of exterior multiplication is printed with exponent `k + ℓ` rather than the
standard `k * ℓ`; all proofs in the paper use `(-1)^(k * ℓ)`.
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

namespace Papers.arxiv_2211_03092

section KroneckerFun

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Kronecker delta `δ_α^β` valued in smooth real functions `C^∞⟮I, M; ℝ⟯`. -/
def kroneckerFun {n : ℕ} (α β : Fin n) : C^∞⟮I, M; ℝ⟯ :=
  if α = β then 1 else 0

@[simp]
theorem kroneckerFun_apply {n : ℕ} (α β : Fin n) (x : M) :
    kroneckerFun (I := I) (M := M) α β x = if α = β then 1 else 0 := by
  unfold kroneckerFun
  split_ifs <;> rfl

@[simp]
theorem kroneckerFun_self {n : ℕ} (α : Fin n) :
    kroneckerFun (I := I) (M := M) α α = 1 := by
  simp [kroneckerFun]

theorem kroneckerFun_of_ne {n : ℕ} {α β : Fin n} (h : α ≠ β) :
    kroneckerFun (I := I) (M := M) α β = 0 := by
  simp [kroneckerFun, h]

theorem kroneckerFun_comm {n : ℕ} (α β : Fin n) :
    kroneckerFun (I := I) (M := M) α β = kroneckerFun β α := by
  unfold kroneckerFun
  by_cases h : α = β
  · subst h; rfl
  · have h' : β ≠ α := Ne.symm h
    simp [h, h']

end KroneckerFun

section UntwistedHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private def zeroFormToFun (φ : SmoothForm I M ℝ 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ φ.1 x 0,
    isSmoothForm_ofFunction_iff.mp (RoughForm.eq_ofFunction φ.1 ▸ φ.isSmoothForm)⟩

/-- Linear equivalence between smooth `0`-forms on `M` and smooth real-valued functions
`C^∞⟮I, M; ℝ⟯`. -/
def zeroFormEquiv : SmoothForm I M ℝ 0 ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := zeroFormToFun
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  invFun := SmoothForm.ofFunction
  left_inv φ := by
    apply Subtype.ext
    rw [SmoothForm.coe_ofFunction]
    exact (RoughForm.eq_ofFunction φ.1).symm
  right_inv f := ContMDiffMap.ext (congrFun (SmoothForm.ofFunction_apply_zero f))

@[simp]
theorem zeroFormEquiv_apply (φ : SmoothForm I M ℝ 0) (x : M) :
    zeroFormEquiv φ x = φ.1 x 0 := by
  rfl

@[simp]
theorem zeroFormEquiv_symm_apply (f : C^∞⟮I, M; ℝ⟯) :
    zeroFormEquiv.symm f = SmoothForm.ofFunction f := by
  rfl

@[simp]
theorem zeroFormEquiv_ofFunction (f : C^∞⟮I, M; ℝ⟯) :
    zeroFormEquiv (SmoothForm.ofFunction f) = f :=
  zeroFormEquiv.apply_symm_apply f

@[simp]
theorem ofFunction_zeroFormEquiv (φ : SmoothForm I M ℝ 0) :
    SmoothForm.ofFunction (zeroFormEquiv φ) = φ :=
  zeroFormEquiv.symm_apply_apply φ

/-- Degree transport for untwisted smooth differential forms. -/
def castUntwisted {k l : ℕ} (h : k = l) : SmoothForm I M ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ l :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h

@[simp]
theorem castUntwisted_rfl {k : ℕ} (φ : SmoothForm I M ℝ k) : castUntwisted rfl φ = φ := by
  rfl

theorem castUntwisted_castUntwisted {k l m : ℕ} (h₁ : k = l) (h₂ : l = m)
    (φ : SmoothForm I M ℝ k) :
    castUntwisted h₂ (castUntwisted h₁ φ) = castUntwisted (h₁.trans h₂) φ := by
  cases h₁; cases h₂; rfl

@[simp]
theorem castUntwisted_smul_contMDiffMap {k l : ℕ} (h : k = l) (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) :
    castUntwisted h (f • φ) = f • castUntwisted h φ := by
  cases h; rfl

@[simp]
theorem castUntwisted_apply {k l : ℕ} (h : k = l) (φ : SmoothForm I M ℝ k) (x : M)
    (v : Fin l → TangentSpace I x) :
    (castUntwisted h φ).1 x v = φ.1 x (v ∘ Fin.cast h) := by
  cases h; rfl

@[simp]
theorem wedge_ofFunction_left {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    castUntwisted (Nat.zero_add k) (SmoothForm.wedge (SmoothForm.ofFunction f) φ) = f • φ := by
  apply Subtype.ext; funext x; ext v
  rw [castUntwisted_apply, SmoothForm.wedge_comm, zero_mul, pow_zero, one_smul,
    SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, mul_comm]
  congr 2

@[simp]
theorem wedge_ofFunction_right {k : ℕ} (φ : SmoothForm I M ℝ k) (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.wedge φ (SmoothForm.ofFunction f) = f • φ := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, mul_comm]

@[simp]
theorem interior_oneForm_eq_ofFunction (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    θ.interior X = SmoothForm.ofFunction (SmoothForm.evalVectorField θ X) := by
  apply Subtype.ext; funext x; ext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  rw [SmoothForm.interior_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  congr 1; ext i; fin_cases i; rfl

theorem wedge_smul_contMDiffMap_left {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (f • φ) ψ = f • SmoothForm.wedge φ ψ := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.wedge_apply, SmoothForm.smul_contMDiffMap_apply, SmoothForm.wedge_apply]
  simp only [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, Finset.mul_sum,
    Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem wedge_smul_contMDiffMap_right {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ (f • ψ) = f • SmoothForm.wedge φ ψ := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.wedge_apply, SmoothForm.smul_contMDiffMap_apply, SmoothForm.wedge_apply]
  simp only [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, Finset.mul_sum,
    Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem wedge_castUntwisted_left {k k' l : ℕ} (hk : k = k') (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (castUntwisted hk φ) ψ =
      castUntwisted (congrArg (· + l) hk) (SmoothForm.wedge φ ψ) := by
  cases hk; rfl

theorem wedge_castUntwisted_right {k l l' : ℕ} (hl : l = l') (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ (castUntwisted hl ψ) =
      castUntwisted (congrArg (k + ·) hl) (SmoothForm.wedge φ ψ) := by
  cases hl; rfl

theorem wedge_comm_castUntwisted {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ ψ =
      (-1 : ℝ) ^ (k * l) • castUntwisted (Nat.add_comm l k) (SmoothForm.wedge ψ φ) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    castUntwisted_apply]
  exact SmoothForm.wedge_comm φ ψ x v

theorem wedge_assoc_castUntwisted {k l m : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) (χ : SmoothForm I M ℝ m) :
    SmoothForm.wedge (SmoothForm.wedge φ ψ) χ =
      castUntwisted (Nat.add_assoc k l m).symm (SmoothForm.wedge φ (SmoothForm.wedge ψ χ)) := by
  apply Subtype.ext; funext x; ext v
  rw [castUntwisted_apply]
  exact SmoothForm.wedge_assoc_apply φ ψ χ x v

theorem smoothForm_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → SmoothForm I M ℝ k)
    (x : M) (v : Fin k → TangentSpace I x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

/-- All-degree operation `θ ∧ (X ⌋ A)` on untwisted smooth `k`-forms: vanishes when `k = 0`
(since `X ⌋ A = 0` on `0`-forms) and equals `θ ∧ (X ⌋ A)` in degree `1 + m = m + 1` when
`k = m + 1`. -/
def wedgeInteriorUntwisted :
    ∀ {k : ℕ}, SmoothForm I M ℝ 1 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      SmoothForm I M ℝ k → SmoothForm I M ℝ k
  | 0, _, _, _ => 0
  | m + 1, θ, X, A => castUntwisted (Nat.add_comm 1 m) (SmoothForm.wedge θ (A.interior X))

@[simp]
theorem wedgeInteriorUntwisted_zero (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ 0) :
    wedgeInteriorUntwisted θ X A = 0 := by
  rfl

@[simp]
theorem wedgeInteriorUntwisted_succ {m : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ (m + 1)) :
    wedgeInteriorUntwisted θ X A =
      castUntwisted (Nat.add_comm 1 m) (SmoothForm.wedge θ (A.interior X)) := by
  rfl

@[simp]
theorem wedgeInteriorUntwisted_zero_form {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    wedgeInteriorUntwisted θ X (0 : SmoothForm I M ℝ k) = 0 := by
  cases k with
  | zero => rfl
  | succ _ => simp

@[simp]
theorem wedgeInteriorUntwisted_zero_oneForm {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted (0 : SmoothForm I M ℝ 1) X A = 0 := by
  cases k with
  | zero => rfl
  | succ _ => simp

@[simp]
theorem wedgeInteriorUntwisted_add_right {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A B : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted θ X (A + B) =
      wedgeInteriorUntwisted θ X A + wedgeInteriorUntwisted θ X B := by
  cases k with
  | zero => simp
  | succ _ => simp [SmoothForm.interior_add, map_add]

@[simp]
theorem wedgeInteriorUntwisted_sub_right {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A B : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted θ X (A - B) =
      wedgeInteriorUntwisted θ X A - wedgeInteriorUntwisted θ X B := by
  cases k with
  | zero => simp
  | succ _ => simp [SmoothForm.interior_sub, map_sub]

@[simp]
theorem wedgeInteriorUntwisted_add_left {k : ℕ} (θ₁ θ₂ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted (θ₁ + θ₂) X A =
      wedgeInteriorUntwisted θ₁ X A + wedgeInteriorUntwisted θ₂ X A := by
  cases k with
  | zero => simp
  | succ _ => simp [map_add]

@[simp]
theorem wedgeInteriorUntwisted_smul_right {k : ℕ} (c : ℝ) (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted θ X (c • A) = c • wedgeInteriorUntwisted θ X A := by
  cases k with
  | zero => simp
  | succ _ => simp [SmoothForm.interior_smul, map_smul]

@[simp]
theorem wedgeInteriorUntwisted_smul_contMDiffMap_left {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted (f • θ) X A = f • wedgeInteriorUntwisted θ X A := by
  cases k with
  | zero => simp
  | succ _ => simp [wedge_smul_contMDiffMap_left]

@[simp]
theorem wedgeInteriorUntwisted_smul_contMDiffMap_right {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted θ X (f • A) = f • wedgeInteriorUntwisted θ X A := by
  cases k with
  | zero => simp
  | succ _ => simp [SmoothForm.interior_smul_contMDiffMap, wedge_smul_contMDiffMap_right]

/-- General antiderivation identity `X ⌋ (θ ∧ A) = (X ⌋ θ) • A - θ ∧ (X ⌋ A)` for any smooth
`1`-form `θ`, smooth vector field `X`, and untwisted `k`-form `A` (`k : ℕ`). -/
theorem interior_wedge_oneForm_untwisted {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (A : SmoothForm I M ℝ k) :
    (castUntwisted (Nat.add_comm 1 k) (SmoothForm.wedge θ A)).interior X =
      SmoothForm.evalVectorField θ X • A - wedgeInteriorUntwisted θ X A := by
  cases k with
  | zero =>
    apply Subtype.ext; funext x; ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp only [SmoothForm.interior_apply, castUntwisted_apply, SmoothForm.wedge_apply_zero_right,
      wedgeInteriorUntwisted_zero, sub_zero, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
    congr 2; ext i; fin_cases i; rfl
  | succ m =>
    have hcast :
        (castUntwisted (Nat.add_comm 1 (m + 1)) (SmoothForm.wedge θ A)).interior X =
          castUntwisted (Nat.add_comm 1 m) ((SmoothForm.wedge θ A).interior X) := by
      apply Subtype.ext; funext x; ext v
      rw [SmoothForm.interior_apply, castUntwisted_apply, castUntwisted_apply,
        SmoothForm.interior_apply]
      congr 1; ext j
      rcases j with ⟨_ | j, hj⟩ <;> rfl
    rw [hcast]
    apply Subtype.ext; funext x; ext v
    rw [castUntwisted_apply, SmoothForm.coe_interior, SmoothForm.coe_wedge,
      RoughForm.interior_wedge_apply]
    rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.smul_contMDiffMap_apply, wedgeInteriorUntwisted_succ, castUntwisted_apply,
      SmoothForm.coe_wedge, ← SmoothForm.coe_interior]
    have hfirst :
        (RoughForm.wedge (θ.interior X).1 A.1) x
            ((v ∘ Fin.cast (Nat.add_comm 1 m)) ∘ Fin.cast (show 0 + (m + 1) = 1 + m by omega)) =
          SmoothForm.evalVectorField θ X x • A.1 x v := by
      have hc := congrArg (fun ξ : SmoothForm I M ℝ (m + 1) ↦ ξ.1 x v)
        (wedge_ofFunction_left (SmoothForm.evalVectorField θ X) A)
      rw [castUntwisted_apply, SmoothForm.smul_contMDiffMap_apply,
        ← interior_oneForm_eq_ofFunction, SmoothForm.coe_wedge] at hc
      exact hc
    rw [hfirst]
    simp only [zero_add, pow_one, neg_one_smul, sub_eq_add_neg, SmoothForm.coe_interior]

end UntwistedHelpers

section TwistedHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem wedgeLeft_cast_left {k k' l : ℕ} (hk : k = k') (φ : SmoothForm I M ℝ k)
    (η : TwistedForm I M ℝ l) :
    TwistedForm.wedgeLeft (castUntwisted hk φ) η =
      TwistedForm.cast (congrArg (· + l) hk) (TwistedForm.wedgeLeft φ η) := by
  cases hk
  rw [castUntwisted_rfl, TwistedForm.cast_rfl]

theorem wedgeLeft_cast_right {k l l' : ℕ} (hl : l = l') (φ : SmoothForm I M ℝ k)
    (η : TwistedForm I M ℝ l) :
    TwistedForm.wedgeLeft φ (TwistedForm.cast hl η) =
      TwistedForm.cast (congrArg (k + ·) hl) (TwistedForm.wedgeLeft φ η) := by
  cases hl
  rw [TwistedForm.cast_rfl, TwistedForm.cast_rfl]

@[simp]
theorem wedgeLeft_ofFunction {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M ℝ k) :
    TwistedForm.cast (Nat.zero_add k) (TwistedForm.wedgeLeft (SmoothForm.ofFunction f) η) =
      f • η := by
  ext1
  apply Subtype.ext; funext p; ext v
  rw [TwistedForm.toCoverForm_cast, SmoothForm.cast_apply, TwistedForm.toCoverForm_wedgeLeft,
    TwistedForm.liftUntwisted_ofFunction, SmoothForm.wedge_comm, zero_mul, pow_zero, one_smul,
    SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    TwistedForm.liftSmoothFun_apply, TwistedForm.toCoverForm_smul_contMDiffMap,
    SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, smul_eq_mul, mul_comm]
  congr 2

@[simp]
theorem wedgeRight_ofFunction {k : ℕ} (η : TwistedForm I M ℝ k) (f : C^∞⟮I, M; ℝ⟯) :
    TwistedForm.wedgeRight η (SmoothForm.ofFunction f) = f • η := by
  ext1
  apply Subtype.ext; funext p; ext v
  rw [TwistedForm.toCoverForm_wedgeRight, TwistedForm.liftUntwisted_ofFunction,
    SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
    TwistedForm.liftSmoothFun_apply, smul_eq_mul, mul_comm]

/-- All-degree operation `θ ∧ (X ⌋ η)` on twisted smooth `k`-forms: vanishes when `k = 0` and
equals `θ ∧ (X ⌋ η)` in degree `1 + m = m + 1` when `k = m + 1`. -/
def wedgeInteriorTwisted :
    ∀ {k : ℕ}, SmoothForm I M ℝ 1 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      TwistedForm I M ℝ k → TwistedForm I M ℝ k
  | 0, _, _, _ => 0
  | m + 1, θ, X, η => TwistedForm.cast (Nat.add_comm 1 m) (TwistedForm.wedgeLeft θ (η.interior X))

@[simp]
theorem wedgeInteriorTwisted_zero (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ 0) :
    wedgeInteriorTwisted θ X η = 0 := by
  rfl

@[simp]
theorem wedgeInteriorTwisted_succ {m : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ (m + 1)) :
    wedgeInteriorTwisted θ X η =
      TwistedForm.cast (Nat.add_comm 1 m) (TwistedForm.wedgeLeft θ (η.interior X)) := by
  rfl

@[simp]
theorem wedgeInteriorTwisted_zero_form {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    wedgeInteriorTwisted θ X (0 : TwistedForm I M ℝ k) = 0 := by
  cases k with
  | zero => rfl
  | succ _ => simp

@[simp]
theorem wedgeInteriorTwisted_zero_oneForm {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted (0 : SmoothForm I M ℝ 1) X η = 0 := by
  cases k with
  | zero => rfl
  | succ _ => simp

@[simp]
theorem wedgeInteriorTwisted_add_right {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η₁ η₂ : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted θ X (η₁ + η₂) =
      wedgeInteriorTwisted θ X η₁ + wedgeInteriorTwisted θ X η₂ := by
  cases k with
  | zero => simp
  | succ _ => simp [map_add]

@[simp]
theorem wedgeInteriorTwisted_sub_right {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η₁ η₂ : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted θ X (η₁ - η₂) =
      wedgeInteriorTwisted θ X η₁ - wedgeInteriorTwisted θ X η₂ := by
  cases k with
  | zero => simp
  | succ _ => simp [map_sub]

@[simp]
theorem wedgeInteriorTwisted_add_left {k : ℕ} (θ₁ θ₂ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted (θ₁ + θ₂) X η =
      wedgeInteriorTwisted θ₁ X η + wedgeInteriorTwisted θ₂ X η := by
  cases k with
  | zero => simp
  | succ _ => simp [map_add]

@[simp]
theorem wedgeInteriorTwisted_smul_right {k : ℕ} (c : ℝ) (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted θ X (c • η) = c • wedgeInteriorTwisted θ X η := by
  cases k with
  | zero => simp
  | succ _ => simp [map_smul]

@[simp]
theorem wedgeInteriorTwisted_smul_contMDiffMap_left {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted (f • θ) X η = f • wedgeInteriorTwisted θ X η := by
  cases k with
  | zero => simp
  | succ _ => simp

@[simp]
theorem wedgeInteriorTwisted_smul_contMDiffMap_right {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted θ X (f • η) = f • wedgeInteriorTwisted θ X η := by
  cases k with
  | zero => simp
  | succ _ => simp

/-- General antiderivation identity `X ⌋ (θ ∧ η) = (X ⌋ θ) • η - θ ∧ (X ⌋ η)` for any smooth
`1`-form `θ`, smooth vector field `X`, and twisted `k`-form `η` (`k : ℕ`). -/
theorem interior_wedge_oneForm_twisted {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : TwistedForm I M ℝ k) :
    (TwistedForm.cast (Nat.add_comm 1 k) (TwistedForm.wedgeLeft θ η)).interior X =
      SmoothForm.evalVectorField θ X • η - wedgeInteriorTwisted θ X η := by
  cases k with
  | zero =>
    have hc : TwistedForm.cast (Nat.add_comm 1 0) (TwistedForm.wedgeLeft θ η) =
        TwistedForm.wedgeLeft θ η :=
      TwistedForm.cast_rfl _
    rw [hc, TwistedForm.interior_wedgeLeft_zero_right, interior_oneForm_eq_ofFunction]
    have hw := wedgeLeft_ofFunction (SmoothForm.evalVectorField θ X) η
    rw [TwistedForm.cast_rfl] at hw
    simpa [wedgeInteriorTwisted_zero] using hw
  | succ m =>
    rw [TwistedForm.interior_cast (Nat.add_comm 1 (m + 1)),
      TwistedForm.interior_wedgeLeft_apply, map_add, TwistedForm.cast_cast,
      interior_oneForm_eq_ofFunction, wedgeLeft_ofFunction]
    simp [wedgeInteriorTwisted_succ, pow_one, sub_eq_add_neg]

end TwistedHelpers

section SmoothCoframe

/-- A nowhere-vanishing smooth twisted top-form on an `n`-dimensional smooth manifold `M`,
representing a volume element (density) `"vol"` (`main.tex` lines 167–171). -/
def IsVolumeElement {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (vol : TwistedForm I M ℝ n) : Prop :=
  ∀ p : OrientationCover I M, vol.toCoverForm.1 p ≠ 0

@[simp]
theorem isVolumeElement_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (vol : TwistedForm I M ℝ n) :
    IsVolumeElement vol ↔ ∀ p : OrientationCover I M, vol.toCoverForm.1 p ≠ 0 :=
  Iff.rfl

/-- A smooth coframe `ϑ^α` (`α : Fin n`) and dual smooth frame `e_α` on an `n`-dimensional smooth
manifold `M` (`Module.finrank ℝ E = n`), satisfying Kronecker duality `e_α ⌋ ϑ^β = δ_α^β`
(`main.tex` Eq. (13)). -/
structure SmoothCoframe {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (n : ℕ) where
  /-- Smooth coframe `1`-forms `ϑ^α`. -/
  coframe : Fin n → SmoothForm I M ℝ 1
  /-- Smooth dual frame vector fields `e_α`. -/
  frame : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Identification of `n` with the dimension of `M`. -/
  dim_eq : Module.finrank ℝ E = n
  /-- Kronecker duality `e_α ⌋ ϑ^β = δ_α^β`. -/
  eval_duality : ∀ α β : Fin n,
    SmoothForm.evalVectorField (coframe β) (frame α) = kroneckerFun α β

namespace SmoothCoframe

section AlgebraicAlternating

private theorem alt_sum_apply {ι W : Type*} [AddCommGroup W] [Module ℝ W] {k : ℕ}
    (s : Finset ι) (g : ι → W [⋀^Fin k]→ₗ[ℝ] ℝ) (v : Fin k → W) :
    (∑ i ∈ s, g i) v = ∑ i ∈ s, g i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change g a v + (∑ i ∈ s, g i) v = g a v + ∑ i ∈ s, g i v
    rw [ih]

private theorem eq_of_apply_basis_alt {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ W) :
    ∀ {k : ℕ} {f g : W [⋀^Fin k]→ₗ[ℝ] ℝ},
      (∀ idx : Fin k → Fin n, f (fun j ↦ b (idx j)) = g (fun j ↦ b (idx j))) → f = g
  | 0, f, g, h => by
    ext v
    have hv : v = fun j ↦ b (Fin.elim0 j) := Subsingleton.elim _ _
    rw [hv]
    exact h Fin.elim0
  | m + 1, f, g, h => by
    ext v
    have hv0 : v = Matrix.vecCons (v 0) (v ∘ Fin.succ) := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hv0, ← b.sum_repr (v 0)]
    have hlin (φ : W [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
        φ (Matrix.vecCons (∑ α : Fin n, b.repr (v 0) α • b α) (v ∘ Fin.succ)) =
          ∑ α : Fin n, b.repr (v 0) α * (φ.curryLeft (b α)) (v ∘ Fin.succ) := by
      have hc : φ (Matrix.vecCons (∑ α : Fin n, b.repr (v 0) α • b α) (v ∘ Fin.succ)) =
          (φ.curryLeft (∑ α : Fin n, b.repr (v 0) α • b α)) (v ∘ Fin.succ) := rfl
      rw [hc, map_sum, alt_sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
    rw [hlin f, hlin g]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα : f.curryLeft (b α) = g.curryLeft (b α) :=
      eq_of_apply_basis_alt b fun idx ↦ by
        change f (Matrix.vecCons (b α) (fun j ↦ b (idx j))) =
          g (Matrix.vecCons (b α) (fun j ↦ b (idx j)))
        have hcons : Matrix.vecCons (b α) (fun j ↦ b (idx j)) =
            fun j ↦ b (Matrix.vecCons α idx j) := by
          ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        rw [hcons]
        exact h (Matrix.vecCons α idx)
    rw [hα]

private theorem alternating_sum_det_kronecker {W : Type*} [AddCommGroup W] [Module ℝ W]
    {n k : ℕ} (ξ : W [⋀^Fin k]→ₗ[ℝ] ℝ) (f : Fin n → W) (μ : Fin k → Fin n) :
    (k.factorial : ℝ)⁻¹ *
        ∑ idx : Fin k → Fin n,
          ξ (fun j ↦ f (idx j)) *
            Matrix.det (Matrix.of fun r s : Fin k ↦ if idx r = μ s then (1 : ℝ) else 0) =
      ξ (fun j ↦ f (μ j)) := by
  have hsum :
      (∑ idx : Fin k → Fin n,
          ξ (fun j ↦ f (idx j)) *
            Matrix.det (Matrix.of fun r s : Fin k ↦ if idx r = μ s then (1 : ℝ) else 0)) =
        (k.factorial : ℝ) * ξ (fun j ↦ f (μ j)) := by
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (σ : Equiv.Perm (Fin k)) :
        (∑ idx : Fin k → Fin n,
            ξ (fun j ↦ f (idx j)) *
              ((Equiv.Perm.sign σ : ℤ) * ∏ r : Fin k, if idx (σ r) = μ r then (1 : ℝ) else 0)) =
          ξ (fun j ↦ f (μ j)) := by
      rw [Finset.sum_eq_single (fun s ↦ μ (σ⁻¹ s))]
      · have hprod : (∏ r : Fin k, if μ (σ⁻¹ (σ r)) = μ r then (1 : ℝ) else 0) = 1 := by simp
        rw [hprod, mul_one]
        have halt := ξ.map_perm (fun j ↦ f (μ j)) σ⁻¹
        change ξ ((fun j ↦ f (μ j)) ∘ (σ⁻¹ : Equiv.Perm (Fin k))) *
            ((Equiv.Perm.sign σ : ℤ) : ℝ) =
          ξ (fun j ↦ f (μ j))
        rw [halt, Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_inv]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          exact_mod_cast Int.isUnit_mul_self (Equiv.Perm.sign σ).isUnit
        calc (((Equiv.Perm.sign σ : ℤ) : ℝ) * ξ (fun j ↦ f (μ j))) * ((Equiv.Perm.sign σ : ℤ) : ℝ)
            = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
                ξ (fun j ↦ f (μ j)) := by ring
          _ = ξ (fun j ↦ f (μ j)) := by rw [hsq, one_mul]
      · intro idx _ hne
        have hex : ∃ r : Fin k, idx (σ r) ≠ μ r := by
          by_contra hall
          push Not at hall
          apply hne
          exact funext fun s ↦ by simpa using hall (σ⁻¹ s)
        obtain ⟨r, hr⟩ := hex
        have hp0 : (∏ s : Fin k, if idx (σ s) = μ s then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        rw [hp0, mul_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private theorem alternating_vecCons_succAbove {W : Type*} [AddCommGroup W] [Module ℝ W] :
    ∀ {m : ℕ} (ξ : W [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (v : Fin (m + 1) → W) (j : Fin (m + 1)),
      (-1 : ℝ) ^ (j : ℕ) * ξ (Matrix.vecCons (v j) (v ∘ j.succAbove)) = ξ v
  | 0, ξ, v, j => by
    fin_cases j
    change (-1 : ℝ) ^ 0 * ξ (Matrix.vecCons (v 0) (v ∘ (0 : Fin 1).succAbove)) = ξ v
    rw [pow_zero, one_mul]
    congr 1; ext i; fin_cases i; rfl
  | r + 1, ξ, v, j => by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · change (-1 : ℝ) ^ 0 * ξ (Matrix.vecCons (v 0) (v ∘ (0 : Fin (r + 2)).succAbove)) = ξ v
      rw [pow_zero, one_mul]
      congr 1; ext t
      refine Fin.cases rfl (fun _ ↦ rfl) t
    · let u : Fin (r + 2) → W := Matrix.vecCons (v k.succ) (v ∘ k.succ.succAbove)
      have h01 : (0 : Fin (r + 2)) ≠ 1 := by simp
      have hswap := ξ.map_swap u h01
      have hu_swap :
          u ∘ Equiv.swap 0 1 =
            Matrix.vecCons (v 0)
              (Matrix.vecCons ((v ∘ Fin.succ) k) ((v ∘ Fin.succ) ∘ k.succAbove)) := by
        ext t
        refine Fin.cases ?_ (fun t₁ ↦ ?_) t
        · have h0 : k.succ.succAbove 0 = 0 := by
            ext; simp [Fin.succAbove]
          simp [u, h0]
        · refine Fin.cases ?_ (fun t₂ ↦ ?_) t₁
          · simp [u]
          · have h2 : Equiv.swap (0 : Fin (r + 2)) 1 t₂.succ.succ = t₂.succ.succ :=
              Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            have hs : k.succ.succAbove t₂.succ = (k.succAbove t₂).succ :=
              Fin.succ_succAbove_succ k t₂
            simp [u, h2, hs]
      rw [hu_swap] at hswap
      have hcur := alternating_vecCons_succAbove (ξ.curryLeft (v 0)) (v ∘ Fin.succ) k
      change (-1 : ℝ) ^ (k : ℕ) *
        ξ (Matrix.vecCons (v 0)
          (Matrix.vecCons ((v ∘ Fin.succ) k) ((v ∘ Fin.succ) ∘ k.succAbove))) =
        ξ (Matrix.vecCons (v 0) (v ∘ Fin.succ)) at hcur
      have hv0 : Matrix.vecCons (v 0) (v ∘ Fin.succ) = v := by
        ext t; refine Fin.cases rfl (fun _ ↦ rfl) t
      rw [hv0] at hcur
      have hneg : ξ u = -ξ (Matrix.vecCons (v 0)
          (Matrix.vecCons ((v ∘ Fin.succ) k) ((v ∘ Fin.succ) ∘ k.succAbove))) := by
        linarith
      change (-1 : ℝ) ^ (k.succ : ℕ) * ξ u = ξ v
      rw [Fin.val_succ, pow_succ, hneg]
      linarith

end AlgebraicAlternating

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Interior-product formulation `e_α ⌋ ϑ^β = δ_α^β` of frame-coframe duality.
-/
theorem interior_coframe (C : SmoothCoframe I M n) (α β : Fin n) :
    (C.coframe β).interior (C.frame α) =
      SmoothForm.ofFunction (kroneckerFun (I := I) (M := M) α β) := by
  rw [interior_oneForm_eq_ofFunction, C.eval_duality]

@[simp]
theorem coframe_apply_frame (C : SmoothCoframe I M n) (α β : Fin n) (x : M) :
    (C.coframe β).1 x ![C.frame α x] = if α = β then 1 else 0 := by
  have h := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (C.eval_duality α β)
  rwa [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    kroneckerFun_apply] at h

private theorem linearIndependent_frameAt (C : SmoothCoframe I M n) (x : M) :
    LinearIndependent ℝ (fun α : Fin n ↦ C.frame α x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg β
  have hval := congrArg (fun v : TangentSpace I x ↦ SmoothForm.degreeOneEquiv (C.coframe β) x v) hg
  simp only [map_sum, map_smul, smul_eq_mul, map_zero,
    SmoothForm.degreeOneEquiv_apply_apply_vec, C.coframe_apply_frame] at hval
  simpa using hval

/-- Pointwise basis of `TangentSpace I x` formed by the frame vectors `e_α(x)`. -/
def frameBasisAt (C : SmoothCoframe I M n) (x : M) :
    Module.Basis (Fin n) ℝ (TangentSpace I x) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun α : Fin n ↦ C.frame α x)
    (C.linearIndependent_frameAt x) (by simpa using C.dim_eq.symm)

@[simp]
theorem frameBasisAt_apply (C : SmoothCoframe I M n) (x : M) (α : Fin n) :
    C.frameBasisAt x α = C.frame α x := by
  simp [frameBasisAt]

@[simp]
theorem frameBasisAt_repr (C : SmoothCoframe I M n) (x : M) (v : TangentSpace I x) (β : Fin n) :
    (C.frameBasisAt x).repr v β = (C.coframe β).1 x ![v] := by
  have hv := (C.frameBasisAt x).sum_repr v
  have hval := congrArg (fun u : TangentSpace I x ↦ SmoothForm.degreeOneEquiv (C.coframe β) x u)
    hv.symm
  simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_sum, map_smul, smul_eq_mul,
    frameBasisAt_apply, C.coframe_apply_frame] at hval
  simpa using hval.symm

theorem liftCoframe_apply_liftFrame (C : SmoothCoframe I M n) (α β : Fin n)
    (p : OrientationCover I M) :
    (TwistedForm.liftUntwisted (C.coframe β)).1 p ![TwistedForm.liftVectorField (C.frame α) p] =
      if α = β then 1 else 0 := by
  have h := congrArg (fun φ : SmoothForm I (OrientationCover I M) ℝ 0 ↦ φ.1 p 0)
    (TwistedForm.interior_liftUntwisted (C.coframe β) (C.frame α))
  rw [SmoothForm.interior_apply, C.interior_coframe, TwistedForm.liftUntwisted_ofFunction,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, TwistedForm.liftSmoothFun_apply,
    kroneckerFun_apply] at h
  convert h using 2
  ext i; fin_cases i; rfl

private theorem linearIndependent_coverFrameAt (C : SmoothCoframe I M n)
    (p : OrientationCover I M) :
    LinearIndependent ℝ (fun α : Fin n ↦ TwistedForm.liftVectorField (C.frame α) p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg β
  have hval := congrArg
    (fun v : TangentSpace I p ↦
      SmoothForm.degreeOneEquiv (TwistedForm.liftUntwisted (C.coframe β)) p v) hg
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, SmoothForm.degreeOneEquiv_apply_apply_vec,
    C.liftCoframe_apply_liftFrame] at hval
  simpa using hval

/-- Pointwise basis of `TangentSpace I p` (`p : OrientationCover I M`) formed by the lifted frame
vectors `liftVectorField (e_α) p`. -/
def coverFrameBasisAt (C : SmoothCoframe I M n) (p : OrientationCover I M) :
    Module.Basis (Fin n) ℝ (TangentSpace I p) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun α : Fin n ↦ TwistedForm.liftVectorField (C.frame α) p)
    (C.linearIndependent_coverFrameAt p) (by simpa using C.dim_eq.symm)

@[simp]
theorem coverFrameBasisAt_apply (C : SmoothCoframe I M n) (p : OrientationCover I M)
    (α : Fin n) :
    C.coverFrameBasisAt p α = TwistedForm.liftVectorField (C.frame α) p := by
  change (basisOfLinearIndependentOfCardEqFinrank'
    (fun β : Fin n ↦ TwistedForm.liftVectorField (C.frame β) p)
    (C.linearIndependent_coverFrameAt p) (by simpa using C.dim_eq.symm)) α = _
  simp

/-- Extensionality of untwisted `k`-forms by evaluation on `k`-tuples of frame vectors `e_α`. -/
theorem ext_untwisted_of_frame (C : SmoothCoframe I M n) {k : ℕ} {A B : SmoothForm I M ℝ k}
    (h : ∀ (x : M) (idx : Fin k → Fin n),
      A.1 x (fun j ↦ C.frame (idx j) x) = B.1 x (fun j ↦ C.frame (idx j) x)) :
    A = B := by
  apply Subtype.ext; funext x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact eq_of_apply_basis_alt (C.frameBasisAt x) fun idx ↦ by
    have hb : (fun j ↦ C.frameBasisAt x (idx j)) = fun j ↦ C.frame (idx j) x := by
      ext j; exact C.frameBasisAt_apply x (idx j)
    rw [hb]
    exact h x idx

/-- Extensionality of twisted `k`-forms by evaluation on `k`-tuples of lifted frame vectors. -/
theorem ext_twisted_of_frame (C : SmoothCoframe I M n) {k : ℕ} {η₁ η₂ : TwistedForm I M ℝ k}
    (h : ∀ (p : OrientationCover I M) (idx : Fin k → Fin n),
      η₁.toCoverForm.1 p (fun j ↦ TwistedForm.liftVectorField (C.frame (idx j)) p) =
        η₂.toCoverForm.1 p (fun j ↦ TwistedForm.liftVectorField (C.frame (idx j)) p)) :
    η₁ = η₂ := by
  ext1; apply Subtype.ext; funext p
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact eq_of_apply_basis_alt (C.coverFrameBasisAt p) fun idx ↦ by
    have hb : (fun j ↦ C.coverFrameBasisAt p (idx j)) =
        fun j ↦ TwistedForm.liftVectorField (C.frame (idx j)) p := by
      ext j; exact C.coverFrameBasisAt_apply p (idx j)
    rw [hb]
    exact h p idx

/-- Every untwisted `k`-form with `k > n` vanishes on an `n`-dimensional manifold. -/
theorem eq_zero_untwisted_of_gt (C : SmoothCoframe I M n) {k : ℕ} (hk : n < k)
    (A : SmoothForm I M ℝ k) : A = 0 := by
  refine C.ext_untwisted_of_frame fun x idx ↦ ?_
  obtain ⟨i, j, hij, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simpa using hk)
  exact A.1 x |>.map_eq_zero_of_eq _ (by simp [hidx]) hij

/-- Every twisted `k`-form with `k > n` vanishes on an `n`-dimensional manifold. -/
theorem eq_zero_twisted_of_gt (C : SmoothCoframe I M n) {k : ℕ} (hk : n < k)
    (η : TwistedForm I M ℝ k) : η = 0 := by
  refine C.ext_twisted_of_frame fun p idx ↦ ?_
  obtain ⟨i, j, hij, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simpa using hk)
  exact η.toCoverForm.1 p |>.map_eq_zero_of_eq _ (by simp [hidx]) hij

/-- **Proposition 1, Eq. (16) (untwisted).** For every untwisted `k`-form `A`,
`e_α ⌋ (ϑ^β ∧ A) = δ_α^β A - ϑ^β ∧ (e_α ⌋ A)`. -/
theorem interior_wedge_coframe_untwisted (C : SmoothCoframe I M n) {k : ℕ} (α β : Fin n)
    (A : SmoothForm I M ℝ k) :
    (castUntwisted (Nat.add_comm 1 k) (SmoothForm.wedge (C.coframe β) A)).interior (C.frame α) =
      (kroneckerFun (I := I) (M := M) α β) • A -
        wedgeInteriorUntwisted (C.coframe β) (C.frame α) A := by
  rw [interior_wedge_oneForm_untwisted, C.eval_duality]

/-- **Proposition 1, Eq. (16) (twisted).** For every twisted `k`-form `η`,
`e_α ⌋ (ϑ^β ∧ η) = δ_α^β η - ϑ^β ∧ (e_α ⌋ η)`. -/
theorem interior_wedge_coframe_twisted (C : SmoothCoframe I M n) {k : ℕ} (α β : Fin n)
    (η : TwistedForm I M ℝ k) :
    (TwistedForm.cast (Nat.add_comm 1 k)
        (TwistedForm.wedgeLeft (C.coframe β) η)).interior (C.frame α) =
      (kroneckerFun (I := I) (M := M) α β) • η -
        wedgeInteriorTwisted (C.coframe β) (C.frame α) η := by
  rw [interior_wedge_oneForm_twisted, C.eval_duality]

/-- Basis `k`-form `ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (k - 1)}` built from the coframe `C`. -/
def basisForm (C : SmoothCoframe I M n) : ∀ {k : ℕ}, (Fin k → Fin n) → SmoothForm I M ℝ k
  | 0, _ => SmoothForm.ofFunction 1
  | _ + 1, idx =>
    castUntwisted (Nat.add_comm 1 _)
      (SmoothForm.wedge (C.coframe (idx 0)) (C.basisForm (idx ∘ Fin.succ)))

@[simp]
theorem basisForm_zero (C : SmoothCoframe I M n) (idx : Fin 0 → Fin n) :
    C.basisForm idx = SmoothForm.ofFunction 1 := by rfl

@[simp]
theorem basisForm_succ (C : SmoothCoframe I M n) {m : ℕ} (idx : Fin (m + 1) → Fin n) :
    C.basisForm idx =
      castUntwisted (Nat.add_comm 1 m)
        (SmoothForm.wedge (C.coframe (idx 0)) (C.basisForm (idx ∘ Fin.succ))) := by rfl

/-- Alternating contraction expansion of a basis `(m + 1)`-form along `e_α`:
`e_α ⌋ (ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx m}) = ∑ i, (-1)^i δ_α^{idx i} ϑ^{idx ∘ i.succAbove}`. -/
theorem interior_basisForm (C : SmoothCoframe I M n) :
    ∀ {m : ℕ} (idx : Fin (m + 1) → Fin n) (α : Fin n),
      (C.basisForm idx).interior (C.frame α) =
        ∑ i : Fin (m + 1),
          (-1 : ℝ) ^ (i : ℕ) •
            ((kroneckerFun (I := I) (M := M) α (idx i)) • C.basisForm (idx ∘ i.succAbove))
  | 0, idx, α => by
    have hb : C.basisForm idx = C.coframe (idx 0) := by
      rw [basisForm_succ, basisForm_zero, wedge_ofFunction_right, one_smul, castUntwisted_rfl]
    rw [hb, C.interior_coframe, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      basisForm_zero]
    apply Subtype.ext; funext x; ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    simp
  | r + 1, idx, α => by
    rw [basisForm_succ, C.interior_wedge_coframe_untwisted, wedgeInteriorUntwisted_succ,
      C.interior_basisForm (idx ∘ Fin.succ) α]
    rw [map_sum, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, LinearEquiv.map_smul, wedge_smul_contMDiffMap_right,
      castUntwisted_smul_contMDiffMap]
    have hsucc : (idx ∘ Fin.succ) ∘ j.succAbove = (idx ∘ j.succ.succAbove) ∘ Fin.succ :=
      funext fun t ↦ congrArg idx (Fin.succ_succAbove_succ j t).symm
    have h0 : idx 0 = (idx ∘ j.succ.succAbove) 0 := by
      simp [Fin.succAbove]
    rw [hsucc, h0, ← basisForm_succ (C := C) (idx ∘ j.succ.succAbove)]
    rw [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
    rfl

/-- Pointwise determinant formula `(ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (k - 1)})(e_{μ 0}, …, e_{μ (k - 1)})
= det_{r, s}(δ^{idx r}_{μ s})`. -/
theorem basisForm_apply_frame (C : SmoothCoframe I M n) {k : ℕ} (idx μ : Fin k → Fin n) (x : M) :
    (C.basisForm idx).1 x (fun j ↦ C.frame (μ j) x) =
      Matrix.det (Matrix.of fun r s : Fin k ↦ if idx r = μ s then (1 : ℝ) else 0) := by
  induction k with
  | zero =>
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  | succ m ih =>
    have heval :
        (C.basisForm idx).1 x (fun j ↦ C.frame (μ j) x) =
          ((C.basisForm idx).interior (C.frame (μ 0))).1 x
            (fun j : Fin m ↦ C.frame ((μ ∘ Fin.succ) j) x) := by
      rw [SmoothForm.interior_apply]
      congr 1; ext j
      refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [heval, C.interior_basisForm idx (μ 0), smoothForm_sum_apply, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, kroneckerFun_apply, Matrix.of_apply]
    rw [ih (idx ∘ i.succAbove) (μ ∘ Fin.succ)]
    have hkc : (if μ 0 = idx i then (1 : ℝ) else 0) = if idx i = μ 0 then 1 else 0 := by
      by_cases h : μ 0 = idx i
      · simp [h]
      · have h' : idx i ≠ μ 0 := Ne.symm h
        simp [h, h']
    rw [hkc]
    change (-1 : ℝ) ^ (i : ℕ) *
        ((if idx i = μ 0 then 1 else 0) *
          Matrix.det (Matrix.submatrix (Matrix.of fun r s : Fin (m + 1) ↦
            if idx r = μ s then (1 : ℝ) else 0) i.succAbove Fin.succ)) = _
    ring

/-- Iterated interior contraction of an untwisted `k`-form along `e_{idx 0}, …, e_{idx (k - 1)}`,
yielding the smooth component function `A_{idx 0, …, idx (k - 1)}`. -/
def untwistedComponent (C : SmoothCoframe I M n) :
    ∀ {k : ℕ}, SmoothForm I M ℝ k → (Fin k → Fin n) → C^∞⟮I, M; ℝ⟯
  | 0, A, _ => zeroFormEquiv A
  | _ + 1, A, idx => C.untwistedComponent (A.interior (C.frame (idx 0))) (idx ∘ Fin.succ)

@[simp]
theorem untwistedComponent_apply (C : SmoothCoframe I M n) {k : ℕ} (A : SmoothForm I M ℝ k)
    (idx : Fin k → Fin n) (x : M) :
    C.untwistedComponent A idx x = A.1 x (fun j ↦ C.frame (idx j) x) := by
  induction k with
  | zero =>
    rw [untwistedComponent, zeroFormEquiv_apply]
    congr 1; ext j; exact Fin.elim0 j
  | succ m ih =>
    rw [untwistedComponent, ih (A.interior (C.frame (idx 0))) (idx ∘ Fin.succ)]
    simp only [SmoothForm.interior_apply]
    congr 1; ext j
    refine Fin.cases rfl (fun _ ↦ rfl) j

/-- Iterated interior contraction of a twisted `k`-form along `e_{idx 0}, …, e_{idx (k - 1)}`,
yielding the pseudo-scalar (twisted `0`-form) component `η_{idx}`. -/
def twistedComponent (C : SmoothCoframe I M n) :
    ∀ {k : ℕ}, TwistedForm I M ℝ k → (Fin k → Fin n) → TwistedForm I M ℝ 0
  | 0, η, _ => η
  | _ + 1, η, idx => C.twistedComponent (η.interior (C.frame (idx 0))) (idx ∘ Fin.succ)

theorem twistedComponent_apply (C : SmoothCoframe I M n) {k : ℕ} (η : TwistedForm I M ℝ k)
    (idx : Fin k → Fin n) (p : OrientationCover I M) :
    (C.twistedComponent η idx).toCoverForm.1 p 0 =
      η.toCoverForm.1 p (fun j ↦ TwistedForm.liftVectorField (C.frame (idx j)) p) := by
  induction k with
  | zero =>
    congr 1; ext j; exact Fin.elim0 j
  | succ m ih =>
    rw [twistedComponent, ih (η.interior (C.frame (idx 0))) (idx ∘ Fin.succ)]
    simp only [TwistedForm.toCoverForm_interior, SmoothForm.interior_apply]
    congr 1; ext j
    refine Fin.cases rfl (fun _ ↦ rfl) j

/-- **Coframe basis expansion for untwisted `k`-forms (`main.tex` Eq. (14)).**
Every untwisted `k`-form `A` expands as
`A = (1 / k!) ∑_{idx} A_{idx 0, …, idx (k - 1)} ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (k - 1)}`. -/
theorem untwistedExpansion (C : SmoothCoframe I M n) {k : ℕ} (A : SmoothForm I M ℝ k) :
    A = (k.factorial : ℝ)⁻¹ •
      ∑ idx : Fin k → Fin n, C.untwistedComponent A idx • C.basisForm idx := by
  symm
  refine C.ext_untwisted_of_frame fun x μ ↦ ?_
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smoothForm_sum_apply, smul_eq_mul]
  have hsum :
      (∑ idx : Fin k → Fin n,
          (C.untwistedComponent A idx • C.basisForm idx).1 x (fun j ↦ C.frame (μ j) x)) =
        ∑ idx : Fin k → Fin n,
          (A.1 x).toAlternatingMap (fun j ↦ C.frame (idx j) x) *
            Matrix.det (Matrix.of fun r s : Fin k ↦ if idx r = μ s then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, C.untwistedComponent_apply,
      C.basisForm_apply_frame]
    rfl
  rw [hsum]
  exact alternating_sum_det_kronecker (A.1 x).toAlternatingMap (fun α ↦ C.frame α x) μ

theorem liftUntwisted_apply_frame (C : SmoothCoframe I M n) :
    ∀ {k : ℕ} (φ : SmoothForm I M ℝ k) (μ : Fin k → Fin n) (p : OrientationCover I M),
      (TwistedForm.liftUntwisted φ).1 p
          (fun j ↦ TwistedForm.liftVectorField (C.frame (μ j)) p) =
        φ.1 p.proj (fun j ↦ C.frame (μ j) p.proj)
  | 0, φ, μ, p => by
    have h0 : (fun j : Fin 0 ↦ TwistedForm.liftVectorField (C.frame (μ j)) p) = 0 :=
      Subsingleton.elim _ _
    have h0' : (fun j : Fin 0 ↦ C.frame (μ j) p.proj) = 0 := Subsingleton.elim _ _
    rw [h0, h0']
    have hφ : φ = SmoothForm.ofFunction (zeroFormEquiv φ) := (ofFunction_zeroFormEquiv φ).symm
    conv_lhs => rw [hφ, TwistedForm.liftUntwisted_ofFunction]
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, TwistedForm.liftSmoothFun_apply,
      zeroFormEquiv_apply]
  | m + 1, φ, μ, p => by
    have hlhs :
        (TwistedForm.liftUntwisted φ).1 p
            (fun j ↦ TwistedForm.liftVectorField (C.frame (μ j)) p) =
          ((TwistedForm.liftUntwisted φ).interior
            (TwistedForm.liftVectorField (C.frame (μ 0)))).1 p
            (fun j : Fin m ↦ TwistedForm.liftVectorField (C.frame ((μ ∘ Fin.succ) j)) p) := by
      rw [SmoothForm.interior_apply]
      congr 1; ext j
      refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hlhs, TwistedForm.interior_liftUntwisted,
      C.liftUntwisted_apply_frame (φ.interior (C.frame (μ 0))) (μ ∘ Fin.succ) p,
      SmoothForm.interior_apply]
    congr 1; ext j
    refine Fin.cases rfl (fun _ ↦ rfl) j

/-- **Coframe basis expansion for twisted `k`-forms (`main.tex` Eq. (14)).**
Every twisted `k`-form `η` expands in the coframe basis with pseudo-scalar (twisted `0`-form)
components `η_{idx}` as
`η = (1 / k!) ∑_{idx} η_{idx} ∧ (ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (k - 1)})`. -/
theorem twistedExpansion (C : SmoothCoframe I M n) {k : ℕ} (η : TwistedForm I M ℝ k) :
    η = (k.factorial : ℝ)⁻¹ •
      ∑ idx : Fin k → Fin n,
        TwistedForm.cast (Nat.zero_add k)
          (TwistedForm.wedgeRight (C.twistedComponent η idx) (C.basisForm idx)) := by
  symm
  refine C.ext_twisted_of_frame fun p μ ↦ ?_
  rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, TwistedForm.toCoverForm_sum, smoothForm_sum_apply,
    smul_eq_mul]
  have hsum :
      (∑ idx : Fin k → Fin n,
          (TwistedForm.cast (Nat.zero_add k)
            (TwistedForm.wedgeRight (C.twistedComponent η idx) (C.basisForm idx))).toCoverForm.1 p
              (fun j ↦ TwistedForm.liftVectorField (C.frame (μ j)) p)) =
        ∑ idx : Fin k → Fin n,
          (η.toCoverForm.1 p).toAlternatingMap
              (fun j ↦ TwistedForm.liftVectorField (C.frame (idx j)) p) *
            Matrix.det (Matrix.of fun r s : Fin k ↦ if idx r = μ s then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [TwistedForm.toCoverForm_cast, SmoothForm.cast_apply, TwistedForm.toCoverForm_wedgeRight,
      SmoothForm.wedge_comm, zero_mul, pow_zero, one_smul, SmoothForm.wedge_apply_zero_right]
    have hcomp :
        (((fun j ↦ TwistedForm.liftVectorField (C.frame (μ j)) p) ∘
            Fin.cast (Nat.zero_add k)) ∘ Fin.cast (Nat.add_comm k 0)) =
          fun j ↦ TwistedForm.liftVectorField (C.frame (μ j)) p := by
      ext j; rfl
    rw [hcomp, C.liftUntwisted_apply_frame, C.basisForm_apply_frame, C.twistedComponent_apply,
      mul_comm]
    rfl
  rw [hsum]
  exact alternating_sum_det_kronecker (η.toCoverForm.1 p).toAlternatingMap
    (fun α ↦ TwistedForm.liftVectorField (C.frame α) p) μ

private theorem oneForm_wedge_apply_frame (C : SmoothCoframe I M n) :
    ∀ {m : ℕ} (θ : SmoothForm I M ℝ 1) (φ : SmoothForm I M ℝ m) (x : M)
      (μ : Fin (m + 1) → Fin n),
      (castUntwisted (Nat.add_comm 1 m) (SmoothForm.wedge θ φ)).1 x
          (fun j ↦ C.frame (μ j) x) =
        ∑ j : Fin (m + 1),
          (-1 : ℝ) ^ (j : ℕ) * θ.1 x ![C.frame (μ j) x] *
            φ.1 x (fun t ↦ C.frame (μ (j.succAbove t)) x)
  | 0, θ, φ, x, μ => by
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, castUntwisted_apply]
    rw [SmoothForm.wedge_apply_zero_right]
    congr 2
    · ext i; fin_cases i; rfl
    · ext i; exact Fin.elim0 i
  | r + 1, θ, φ, x, μ => by
    have heval :
        (castUntwisted (Nat.add_comm 1 (r + 1)) (SmoothForm.wedge θ φ)).1 x
            (fun j ↦ C.frame (μ j) x) =
          ((castUntwisted (Nat.add_comm 1 (r + 1)) (SmoothForm.wedge θ φ)).interior
            (C.frame (μ 0))).1 x (fun j : Fin (r + 1) ↦ C.frame ((μ ∘ Fin.succ) j) x) := by
      rw [SmoothForm.interior_apply]
      congr 1; ext j
      refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [heval, interior_wedge_oneForm_untwisted, wedgeInteriorUntwisted_succ,
      Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, SmoothForm.evalVectorField_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [C.oneForm_wedge_apply_frame θ (φ.interior (C.frame (μ 0))) x (μ ∘ Fin.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Function.comp_def,
      SmoothForm.interior_apply]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvec :
        Matrix.vecCons (C.frame (μ 0) x)
            (fun t : Fin r ↦ C.frame (μ (j.succAbove t).succ) x) =
          fun t : Fin (r + 1) ↦ C.frame (μ (j.succ.succAbove t)) x := by
      ext t
      refine Fin.cases ?_ (fun s ↦ ?_) t
      · have h0 : j.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        simp [h0]
      · simp
    rw [hvec, Fin.val_succ, pow_succ]
    ring

/-- Pullback of a smooth coframe-frame pair on `M` to `OrientationCover I M`. -/
def toCoverCoframe (C : SmoothCoframe I M n) :
    SmoothCoframe I (OrientationCover I M) n where
  coframe α := TwistedForm.liftUntwisted (C.coframe α)
  frame α := TwistedForm.liftVectorField (C.frame α)
  dim_eq := C.dim_eq
  eval_duality α β := by
    ext p
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      C.liftCoframe_apply_liftFrame, kroneckerFun_apply]

/-- **Proposition 1, first identity of Eq. (17) (untwisted).** For every untwisted
`k`-form `A`, `∑ α, ϑ^α ∧ (e_α ⌋ A) = k • A`. -/
theorem sum_coframe_wedge_interior_untwisted (C : SmoothCoframe I M n) {k : ℕ}
    (A : SmoothForm I M ℝ k) :
    (∑ α : Fin n, wedgeInteriorUntwisted (C.coframe α) (C.frame α) A) = (k : ℝ) • A := by
  cases k with
  | zero => simp
  | succ m =>
    refine C.ext_untwisted_of_frame fun x μ ↦ ?_
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smoothForm_sum_apply, smul_eq_mul]
    have hlhs :
        (∑ α : Fin n,
            (wedgeInteriorUntwisted (C.coframe α) (C.frame α) A).1 x
              (fun j ↦ C.frame (μ j) x)) =
          ∑ α : Fin n, ∑ j : Fin (m + 1),
            (-1 : ℝ) ^ (j : ℕ) * (if μ j = α then 1 else 0) *
              (A.1 x).toAlternatingMap (Matrix.vecCons (C.frame α x)
                (fun t ↦ C.frame (μ (j.succAbove t)) x)) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [wedgeInteriorUntwisted_succ, C.oneForm_wedge_apply_frame]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [C.coframe_apply_frame, SmoothForm.interior_apply]
      rfl
    rw [hlhs, Finset.sum_comm]
    have hterm (j : Fin (m + 1)) :
        (∑ α : Fin n,
          (-1 : ℝ) ^ (j : ℕ) * (if μ j = α then 1 else 0) *
            (A.1 x).toAlternatingMap
              (Matrix.vecCons (C.frame α x) (fun t ↦ C.frame (μ (j.succAbove t)) x))) =
          A.1 x (fun t ↦ C.frame (μ t) x) := by
      rw [Finset.sum_eq_single (μ j)]
      · simp only [↓reduceIte, mul_one]
        exact alternating_vecCons_succAbove (A.1 x).toAlternatingMap
          (fun t ↦ C.frame (μ t) x) j
      · intro α _ hne
        have hne' : μ j ≠ α := Ne.symm hne
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Proposition 1, first identity of Eq. (17) (twisted).** For every twisted `k`-form
`η`, `∑ α, ϑ^α ∧ (e_α ⌋ η) = k • η`. -/
theorem sum_coframe_wedge_interior_twisted (C : SmoothCoframe I M n) {k : ℕ}
    (η : TwistedForm I M ℝ k) :
    (∑ α : Fin n, wedgeInteriorTwisted (C.coframe α) (C.frame α) η) = (k : ℝ) • η := by
  cases k with
  | zero => simp
  | succ m =>
    ext1
    rw [TwistedForm.toCoverForm_sum, TwistedForm.toCoverForm_smul_real]
    have hterm (α : Fin n) :
        (wedgeInteriorTwisted (C.coframe α) (C.frame α) η).toCoverForm =
          wedgeInteriorUntwisted (C.toCoverCoframe.coframe α) (C.toCoverCoframe.frame α)
            η.toCoverForm := by
      rw [wedgeInteriorTwisted_succ, wedgeInteriorUntwisted_succ, TwistedForm.toCoverForm_cast,
        TwistedForm.toCoverForm_wedgeLeft, TwistedForm.toCoverForm_interior]
      rfl
    simp_rw [hterm]
    exact C.toCoverCoframe.sum_coframe_wedge_interior_untwisted η.toCoverForm

/-- **Proposition 1, second identity of Eq. (17) (untwisted).** For every untwisted
`k`-form `A`, `∑ α, e_α ⌋ (ϑ^α ∧ A) = (n - k) • A`. -/
theorem sum_interior_coframe_wedge_untwisted (C : SmoothCoframe I M n) {k : ℕ}
    (A : SmoothForm I M ℝ k) :
    (∑ α : Fin n,
        (castUntwisted (Nat.add_comm 1 k) (SmoothForm.wedge (C.coframe α) A)).interior
          (C.frame α)) =
      ((n : ℝ) - (k : ℝ)) • A := by
  simp_rw [C.interior_wedge_coframe_untwisted, kroneckerFun_self, one_smul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    C.sum_coframe_wedge_interior_untwisted, sub_smul]

/-- **Proposition 1, second identity of Eq. (17) (twisted).** For every twisted `k`-form
`η`, `∑ α, e_α ⌋ (ϑ^α ∧ η) = (n - k) • η`. -/
theorem sum_interior_coframe_wedge_twisted (C : SmoothCoframe I M n) {k : ℕ}
    (η : TwistedForm I M ℝ k) :
    (∑ α : Fin n,
        (TwistedForm.cast (Nat.add_comm 1 k)
          (TwistedForm.wedgeLeft (C.coframe α) η)).interior (C.frame α)) =
      ((n : ℝ) - (k : ℝ)) • η := by
  simp_rw [C.interior_wedge_coframe_twisted, kroneckerFun_self, one_smul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    C.sum_coframe_wedge_interior_twisted, sub_smul]

/-- **Top-form identity Eq. (19) (untwisted).** For a top `n`-form `A`,
`ϑ^β ∧ (e_α ⌋ A) = δ_α^β A`. -/
theorem coframe_wedge_interior_top_untwisted (C : SmoothCoframe I M n) (α β : Fin n)
    (A : SmoothForm I M ℝ n) :
    wedgeInteriorUntwisted (C.coframe β) (C.frame α) A =
      (kroneckerFun (I := I) (M := M) α β) • A := by
  have htop : SmoothForm.wedge (C.coframe β) A = 0 :=
    C.eq_zero_untwisted_of_gt (by omega) _
  have hid := C.interior_wedge_coframe_untwisted α β A
  rw [htop, map_zero, SmoothForm.interior_zero] at hid
  exact (sub_eq_zero.mp hid.symm).symm

/-- **Top-form identity Eq. (19) (twisted).** For a twisted top `n`-form `η`,
`ϑ^β ∧ (e_α ⌋ η) = δ_α^β η`. -/
theorem coframe_wedge_interior_top_twisted (C : SmoothCoframe I M n) (α β : Fin n)
    (η : TwistedForm I M ℝ n) :
    wedgeInteriorTwisted (C.coframe β) (C.frame α) η =
      (kroneckerFun (I := I) (M := M) α β) • η := by
  have htop : TwistedForm.wedgeLeft (C.coframe β) η = 0 :=
    C.eq_zero_twisted_of_gt (by omega) _
  have hid := C.interior_wedge_coframe_twisted α β η
  rw [htop, map_zero, TwistedForm.interior_zero] at hid
  exact (sub_eq_zero.mp hid.symm).symm

private def coverPointAt (C : SmoothCoframe I M n) (x : M) : OrientationCover I M :=
  ⟨x, _root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr C.dim_eq.symm)
    (C.frameBasisAt x).orientation⟩

private theorem coverPointAt_proj (C : SmoothCoframe I M n) (x : M) :
    (C.coverPointAt x).proj = x :=
  rfl

private theorem twistedComponent_vol_ne_zero (C : SmoothCoframe I M n)
    {vol : TwistedForm I M ℝ n} (hvol : IsVolumeElement vol) (p : OrientationCover I M) :
    (C.twistedComponent vol (id : Fin n → Fin n)).toCoverForm.1 p 0 ≠ 0 := by
  rw [C.twistedComponent_apply]
  intro h0
  apply hvol p
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have heq := (vol.toCoverForm.1 p).toAlternatingMap.eq_smul_basis_det (C.coverFrameBasisAt p)
  change (vol.toCoverForm.1 p).toAlternatingMap =
    (vol.toCoverForm.1 p (C.coverFrameBasisAt p)) • (C.coverFrameBasisAt p).det at heq
  have hc : (C.coverFrameBasisAt p : Fin n → TangentSpace I p) =
      fun j ↦ TwistedForm.liftVectorField (C.frame ((id : Fin n → Fin n) j)) p := by
    ext j; simp
  rw [hc, h0, zero_smul] at heq
  exact heq

private theorem wedgeTwisted_zero_apply_proj (η₁ η₂ : TwistedForm I M ℝ 0)
    (p : OrientationCover I M) :
    zeroFormEquiv (TwistedForm.wedgeTwisted η₁ η₂) p.proj =
      η₁.toCoverForm.1 p 0 * η₂.toCoverForm.1 p 0 := by
  let ψ := TwistedForm.wedgeTwisted η₁ η₂
  have hψ : ψ = SmoothForm.ofFunction (zeroFormEquiv ψ) := (ofFunction_zeroFormEquiv ψ).symm
  have hlift : (TwistedForm.liftUntwisted ψ).1 p 0 = zeroFormEquiv ψ p.proj := by
    conv_lhs => rw [hψ, TwistedForm.liftUntwisted_ofFunction]
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, TwistedForm.liftSmoothFun_apply]
  rw [← hlift]
  have hp := congrArg (fun φ : SmoothForm I (OrientationCover I M) ℝ 0 ↦ φ.1 p 0)
    (TwistedForm.liftUntwisted_wedgeTwisted η₁ η₂)
  rw [hp, SmoothForm.wedge_apply_zero_right]

private theorem wedgeTwisted_vol_self_ne_zero (C : SmoothCoframe I M n)
    {vol : TwistedForm I M ℝ n} (hvol : IsVolumeElement vol) (x : M) :
    zeroFormEquiv
      (TwistedForm.wedgeTwisted
        (C.twistedComponent vol (id : Fin n → Fin n))
        (C.twistedComponent vol (id : Fin n → Fin n))) x ≠ 0 := by
  let p := C.coverPointAt x
  have hx : p.proj = x := C.coverPointAt_proj x
  rw [← hx, wedgeTwisted_zero_apply_proj (I := I)]
  exact mul_ne_zero (C.twistedComponent_vol_ne_zero hvol p)
    (C.twistedComponent_vol_ne_zero hvol p)

/-- Smooth function `L : C^∞⟮I, M; ℝ⟯` satisfying `ξ = L • vol` for any twisted top-form `ξ` and
nowhere-vanishing twisted volume element `vol`. -/
def topFormRatio (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (ξ : TwistedForm I M ℝ n) : C^∞⟮I, M; ℝ⟯ :=
  let num := zeroFormEquiv
    (TwistedForm.wedgeTwisted
      (C.twistedComponent ξ (id : Fin n → Fin n))
      (C.twistedComponent vol (id : Fin n → Fin n)))
  let den := zeroFormEquiv
    (TwistedForm.wedgeTwisted
      (C.twistedComponent vol (id : Fin n → Fin n))
      (C.twistedComponent vol (id : Fin n → Fin n)))
  (⟨fun x ↦ num x / den x,
    num.contMDiff.div₀ den.contMDiff fun x ↦ C.wedgeTwisted_vol_self_ne_zero hvol x⟩ :
    C^∞⟮I, M; ℝ⟯)

theorem topFormRatio_apply_proj (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (ξ : TwistedForm I M ℝ n) (p : OrientationCover I M) :
    C.topFormRatio vol hvol ξ p.proj =
      (C.twistedComponent ξ (id : Fin n → Fin n)).toCoverForm.1 p 0 /
        (C.twistedComponent vol (id : Fin n → Fin n)).toCoverForm.1 p 0 := by
  change zeroFormEquiv _ p.proj / zeroFormEquiv _ p.proj = _
  rw [wedgeTwisted_zero_apply_proj (I := I), wedgeTwisted_zero_apply_proj (I := I)]
  have hne := C.twistedComponent_vol_ne_zero hvol p
  field_simp [hne]

/-- Every twisted top-form `ξ` equals `(C.topFormRatio vol hvol ξ) • vol`. -/
@[simp]
theorem topFormRatio_smul_vol (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (ξ : TwistedForm I M ℝ n) :
    C.topFormRatio vol hvol ξ • vol = ξ := by
  ext1; apply Subtype.ext; funext p
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have hξ := (ξ.toCoverForm.1 p).toAlternatingMap.eq_smul_basis_det (C.coverFrameBasisAt p)
  have hv := (vol.toCoverForm.1 p).toAlternatingMap.eq_smul_basis_det (C.coverFrameBasisAt p)
  ext u
  change ((C.topFormRatio vol hvol ξ • vol).toCoverForm.1 p) u = (ξ.toCoverForm.1 p) u
  rw [TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
    TwistedForm.liftSmoothFun_apply, C.topFormRatio_apply_proj, smul_eq_mul]
  have hu_ξ := congrArg (fun f : TangentSpace I p [⋀^Fin n]→ₗ[ℝ] ℝ ↦ f u) hξ
  have hu_v := congrArg (fun f : TangentSpace I p [⋀^Fin n]→ₗ[ℝ] ℝ ↦ f u) hv
  simp only [smul_apply, smul_eq_mul] at hu_ξ hu_v
  change _ / _ * ((vol.toCoverForm.1 p).toAlternatingMap u) = (ξ.toCoverForm.1 p).toAlternatingMap u
  rw [hu_ξ, hu_v, C.twistedComponent_apply, C.twistedComponent_apply]
  have hc : (fun j ↦ TwistedForm.liftVectorField (C.frame ((id : Fin n → Fin n) j)) p) =
      C.coverFrameBasisAt p := by
    ext j; simp
  rw [hc]
  have hne : vol.toCoverForm.1 p (C.coverFrameBasisAt p) ≠ 0 := by
    rw [← hc, ← C.twistedComponent_apply]
    exact C.twistedComponent_vol_ne_zero hvol p
  change (ξ.toCoverForm.1 p) (C.coverFrameBasisAt p) /
      (vol.toCoverForm.1 p) (C.coverFrameBasisAt p) *
      ((vol.toCoverForm.1 p) (C.coverFrameBasisAt p) * (C.coverFrameBasisAt p).det u) =
    (ξ.toCoverForm.1 p) (C.coverFrameBasisAt p) * (C.coverFrameBasisAt p).det u
  field_simp [hne]

/-- Uniqueness of the scalar density representation `f • vol = ξ`. -/
theorem eq_topFormRatio_iff (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (f : C^∞⟮I, M; ℝ⟯) (ξ : TwistedForm I M ℝ n) :
    f • vol = ξ ↔ f = C.topFormRatio vol hvol ξ := by
  constructor
  · rintro rfl
    ext x
    let p := C.coverPointAt x
    have hx : p.proj = x := C.coverPointAt_proj x
    rw [← hx, C.topFormRatio_apply_proj, C.twistedComponent_apply, C.twistedComponent_apply]
    simp only [TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
      TwistedForm.liftSmoothFun_apply, smul_eq_mul]
    have hne := C.twistedComponent_vol_ne_zero hvol p
    rw [C.twistedComponent_apply] at hne
    field_simp [hne]
  · rintro rfl
    exact C.topFormRatio_smul_vol vol hvol ξ

end SmoothCoframe

end SmoothCoframe

end Papers.arxiv_2211_03092
