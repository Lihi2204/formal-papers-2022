module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.SymplecticForm

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# World-Vector Bilinear Form $h$, Real Metric $g$, and Lorentz Signature

This module formalizes Section 2 (lines 437--507) of Roger Plymen, "$2$-Spinors via Linear
Algebra" (`arXiv:2204.12842v1`).

Given the symplectic form $\varepsilon$ on $S$ and its conjugate $\overline{\varepsilon}$ on
$\overline{S}$, we construct the symmetric complex bilinear form
$h = \varepsilon \otimes \overline{\varepsilon}$ on $S \otimes_\mathbb{C} \overline{S}$, its
real-valued restriction $g = h|_V$ to the fixed-point subspace $V = \mathrm{Fix}(J)$, the
associated Lorentz quadratic form $Q(x) = g(x, x)$, the Penrose--Rindler orthonormal tetrad
$\{u_0, u_1, u_2, u_3\} \subset V$, and the theorem that $(V, Q)$ is nondegenerate of rank $4$
and signature $+ - - -$ (`sigPos = 1`, `sigNeg = 3`).

## Main declarations

- `Papers.arxiv_2204_12842.worldBilinComplex`,
  `Papers.arxiv_2204_12842.worldBilinComplex_isSymm`,
  `Papers.arxiv_2204_12842.worldBilinComplex_eq_wedge_factor`: the complex symmetric bilinear
  form $h$ and its conceptual factorization through
  $\bigwedge^2 S \otimes \bigwedge^2 \overline{S}$.
- `Papers.arxiv_2204_12842.worldBilinReal`,
  `Papers.arxiv_2204_12842.worldQuadraticForm`: the real bilinear form $g = h|_V$ and Lorentz
  quadratic form $Q(x) = g(x, x)$.
- `Papers.arxiv_2204_12842.worldTetrad`, `Papers.arxiv_2204_12842.worldBasis`: the
  orthonormal tetrad $\{u_0, u_1, u_2, u_3\} \subset V$.
- `Papers.arxiv_2204_12842.worldQuadraticForm_equiv_lorentz`,
  `Papers.arxiv_2204_12842.worldQuadraticForm_rank_and_signature`: equivalence with
  $p_0^2 - p_1^2 - p_2^2 - p_3^2$, nondegeneracy, rank $4$, and signature $+ - - -$.

## Source correspondence

- `main.tex` lines 437--507.

## Formalization Notes

- Minor display-parenthesis omission in `main.tex` lines 477 and 479: `u_1`
  and `u_3` omit outer parentheses before `/\sqrt 2`, whereas the proof (lines 491, 498) and
  the cited Penrose--Rindler formula `[3.1.20]` use $(e_1 \cdot \overline{e_2} +
  e_2 \cdot \overline{e_1})/\sqrt{2}$ and $(e_1 \cdot \overline{e_1} -
  e_2 \cdot \overline{e_2})/\sqrt{2}$.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2204_12842

open ConjugateSpace

section WorldMetric

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

private theorem real_smul_tensor (r : ℝ) (u : S ⊗[ℂ] ConjugateSpace S) :
    r • u = (r : ℂ) • u := by
  rw [← algebraMap_smul ℂ r u, Complex.coe_algebraMap]

/-- The complex symmetric bilinear form $h(a \otimes \overline{b}, c \otimes \overline{d}) =
\varepsilon(a, c)\,\overline{\varepsilon}(\overline{b}, \overline{d})$ on
$S \otimes_\mathbb{C} \overline{S}$ (`main.tex` line 439). -/
noncomputable def worldBilinComplex (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    LinearMap.BilinForm ℂ (S ⊗[ℂ] ConjugateSpace S) :=
  LinearMap.BilinForm.tmul (symplecticForm φ) (conjSymplecticForm φ)

@[simp] theorem worldBilinComplex_tmul (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (a c : S) (b d : ConjugateSpace S) :
    worldBilinComplex φ (a ⊗ₜ[ℂ] b) (c ⊗ₜ[ℂ] d) =
      symplecticForm φ a c * conjSymplecticForm φ b d := by
  change LinearMap.BilinForm.tensorDistrib ℂ ℂ
      ((symplecticForm φ) ⊗ₜ[ℂ] (conjSymplecticForm φ)) (a ⊗ₜ[ℂ] b) (c ⊗ₜ[ℂ] d) = _
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- $h$ is a symmetric complex bilinear form on $S \otimes_\mathbb{C} \overline{S}$
(`main.tex` line 444). -/
theorem worldBilinComplex_isSymm (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldBilinComplex φ).IsSymm := by
  refine LinearMap.BilinForm.IsSymm.mk fun u v ↦ ?_
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [worldBilinComplex_tmul, symplecticForm_skew φ a c,
        conjSymplecticForm_skew φ b d]
      ring
    | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]

/-- Conceptual factorization of $h$ through
$\bigwedge^2 S \otimes_\mathbb{C} \bigwedge^2 \overline{S}
\simeq_\mathbb{C} \mathbb{C} \otimes_\mathbb{C} \mathbb{C} \simeq_\mathbb{C} \mathbb{C}$
(`main.tex` lines 454--458). -/
theorem worldBilinComplex_eq_wedge_factor (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (a c : S) (b d : ConjugateSpace S) :
    worldBilinComplex φ (a ⊗ₜ[ℂ] b) (c ⊗ₜ[ℂ] d) =
      (TensorProduct.lid ℂ ℂ
        ((TensorProduct.map φ.toLinearMap (conjSymplecticIso φ).toLinearMap)
          (exteriorPower.ιMulti ℂ 2 ![a, c] ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 2 ![b, d]))) := by
  simp [symplecticForm_apply, conjSymplecticForm_apply, smul_eq_mul]

/-- Compatibility of $h$ with the conjugation involution $J$:
$h(Ju, Jv) = \overline{h(u, v)}$. -/
theorem worldBilinComplex_spinorConj (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (u v : S ⊗[ℂ] ConjugateSpace S) :
    worldBilinComplex φ (spinorConj S u) (spinorConj S v) =
      starRingEnd ℂ (worldBilinComplex φ u v) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨b, rfl⟩ : ∃ b₀, toConj b₀ = b := ⟨b.ofConj, toConj_ofConj b⟩
    induction v using TensorProduct.inductionOn with
    | tmul c d =>
      obtain ⟨d, rfl⟩ : ∃ d₀, toConj d₀ = d := ⟨d.ofConj, toConj_ofConj d⟩
      simp only [spinorConj_tmul, worldBilinComplex_tmul, conjSymplecticForm_toConj, map_mul,
        starRingEnd_self_apply, mul_comm]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add]
      rw [hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [hu₁, hu₂]

/-- On vectors fixed by $J$ (elements of $V$), $h$ takes real values (`main.tex` line 447). -/
theorem worldBilinComplex_mem_worldSubspace_im (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    {u v : S ⊗[ℂ] ConjugateSpace S} (hu : u ∈ worldSubspace S) (hv : v ∈ worldSubspace S) :
    (worldBilinComplex φ u v).im = 0 := by
  have hconj := worldBilinComplex_spinorConj φ u v
  rw [(mem_worldSubspace S).mp hu, (mem_worldSubspace S).mp hv] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- The real symmetric bilinear form $g = h|_V$ on $V$ (`main.tex` line 449). -/
noncomputable def worldBilinReal (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    LinearMap.BilinForm ℝ (worldSubspace S) :=
  LinearMap.mk₂ ℝ (fun u v ↦ (worldBilinComplex φ (u : S ⊗[ℂ] ConjugateSpace S) v).re)
    (fun u₁ u₂ v ↦ by simp [map_add])
    (fun r u v ↦ by
      rw [Submodule.coe_smul, real_smul_tensor, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Complex.re_ofReal_mul]
      rfl)
    (fun u v₁ v₂ ↦ by simp [map_add])
    (fun r u v ↦ by
      rw [Submodule.coe_smul, real_smul_tensor, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rfl)

@[simp] theorem worldBilinReal_apply (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (u v : worldSubspace S) :
    ((worldBilinReal φ u v : ℝ) : ℂ) = worldBilinComplex φ u v :=
  Complex.ext rfl (worldBilinComplex_mem_worldSubspace_im φ u.2 v.2).symm

theorem worldBilinReal_isSymm (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldBilinReal φ).IsSymm := by
  refine LinearMap.BilinForm.IsSymm.mk fun u v ↦ ?_
  have h : ((worldBilinReal φ u v : ℝ) : ℂ) = ((worldBilinReal φ v u : ℝ) : ℂ) := by
    rw [worldBilinReal_apply, worldBilinReal_apply, (worldBilinComplex_isSymm φ).eq]
  exact Complex.ofReal_injective h

/-- The Lorentz quadratic form $Q(x) = g(x, x)$ on $V$ (`main.tex` lines 451, 462). -/
noncomputable def worldQuadraticForm (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    QuadraticForm ℝ (worldSubspace S) :=
  (worldBilinReal φ).toQuadraticMap

@[simp] theorem worldQuadraticForm_apply (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x : worldSubspace S) :
    worldQuadraticForm φ x = worldBilinReal φ x x :=
  (rfl)

@[simp] theorem worldQuadraticForm_polarBilin (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldQuadraticForm φ).polarBilin = 2 • worldBilinReal φ := by
  ext u v
  simp [QuadraticMap.polar, (worldBilinReal_isSymm φ).eq u v, two_mul]
  ring

/-- The Penrose--Rindler tetrad $\{u_0, u_1, u_2, u_3\} \subset S \otimes_\mathbb{C} \overline{S}$
determined by a basis $\{e_1, e_2\}$ of $S$ (`main.tex` lines 474--480). -/
noncomputable def worldTetradTensor (e : Module.Basis (Fin 2) ℂ S) :
    Fin 4 → S ⊗[ℂ] ConjugateSpace S
  | 0 => ((Real.sqrt 2)⁻¹ : ℝ) • (e 0 ⊗ₜ[ℂ] toConj (e 0) + e 1 ⊗ₜ[ℂ] toConj (e 1))
  | 1 => ((Real.sqrt 2)⁻¹ : ℝ) • (e 0 ⊗ₜ[ℂ] toConj (e 1) + e 1 ⊗ₜ[ℂ] toConj (e 0))
  | 2 => ((Real.sqrt 2)⁻¹ : ℝ) •
      (Complex.I • (e 0 ⊗ₜ[ℂ] toConj (e 1) - e 1 ⊗ₜ[ℂ] toConj (e 0)))
  | 3 => ((Real.sqrt 2)⁻¹ : ℝ) • (e 0 ⊗ₜ[ℂ] toConj (e 0) - e 1 ⊗ₜ[ℂ] toConj (e 1))

@[simp] theorem worldTetradTensor_zero (e : Module.Basis (Fin 2) ℂ S) :
    worldTetradTensor e 0 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e 0 ⊗ₜ[ℂ] toConj (e 0) + e 1 ⊗ₜ[ℂ] toConj (e 1)) := by
  rw [worldTetradTensor, real_smul_tensor]

@[simp] theorem worldTetradTensor_one (e : Module.Basis (Fin 2) ℂ S) :
    worldTetradTensor e 1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e 0 ⊗ₜ[ℂ] toConj (e 1) + e 1 ⊗ₜ[ℂ] toConj (e 0)) := by
  rw [worldTetradTensor, real_smul_tensor]

@[simp] theorem worldTetradTensor_two (e : Module.Basis (Fin 2) ℂ S) :
    worldTetradTensor e 2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.I • (e 0 ⊗ₜ[ℂ] toConj (e 1) - e 1 ⊗ₜ[ℂ] toConj (e 0))) := by
  rw [worldTetradTensor, real_smul_tensor]

@[simp] theorem worldTetradTensor_three (e : Module.Basis (Fin 2) ℂ S) :
    worldTetradTensor e 3 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e 0 ⊗ₜ[ℂ] toConj (e 0) - e 1 ⊗ₜ[ℂ] toConj (e 1)) := by
  rw [worldTetradTensor, real_smul_tensor]

theorem worldTetradTensor_mem_worldSubspace (e : Module.Basis (Fin 2) ℂ S) (i : Fin 4) :
    worldTetradTensor e i ∈ worldSubspace S := by
  rw [mem_worldSubspace]
  fin_cases i <;>
    simp [worldTetradTensor, real_smul_tensor, Complex.conj_I, smul_sub] <;>
    abel

/-- The tetrad $\{u_0, u_1, u_2, u_3\}$ as elements of the real subspace $V$ (`main.tex` line
486). -/
noncomputable def worldTetrad (e : Module.Basis (Fin 2) ℂ S) (i : Fin 4) : worldSubspace S :=
  ⟨worldTetradTensor e i, worldTetradTensor_mem_worldSubspace e i⟩

@[simp] theorem coe_worldTetrad (e : Module.Basis (Fin 2) ℂ S) (i : Fin 4) :
    (worldTetrad e i : S ⊗[ℂ] ConjugateSpace S) = worldTetradTensor e i :=
  (rfl)

private theorem worldBilinComplex_worldTetradTensor_eq (e : Module.Basis (Fin 2) ℂ S)
    (i j : Fin 4) :
    worldBilinComplex (basisSymplecticIso e) (worldTetradTensor e i) (worldTetradTensor e j) =
      if i = j then if i = 0 then 1 else -1 else 0 := by
  have h00 : symplecticForm (basisSymplecticIso e) (e 0) (e 0) = 0 :=
    symplecticForm_self _ _
  have h11 : symplecticForm (basisSymplecticIso e) (e 1) (e 1) = 0 :=
    symplecticForm_self _ _
  have h01 : symplecticForm (basisSymplecticIso e) (e 0) (e 1) = 1 :=
    symplecticForm_basis_zero_one e
  have h10 : symplecticForm (basisSymplecticIso e) (e 1) (e 0) = -1 :=
    symplecticForm_basis_one_zero e
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    norm_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp only [worldTetradTensor, real_smul_tensor, map_smul, LinearMap.smul_apply, map_add,
      LinearMap.add_apply, map_sub, LinearMap.sub_apply, worldBilinComplex_tmul,
      conjSymplecticForm_toConj, h00, h11, h01, h10, map_zero, map_one, map_neg, smul_eq_mul] <;>
    ring_nf <;>
    (try simp only [Complex.I_sq, hsq]) <;>
    norm_num

@[simp] theorem worldBilinReal_worldTetrad (e : Module.Basis (Fin 2) ℂ S) (i j : Fin 4) :
    worldBilinReal (basisSymplecticIso e) (worldTetrad e i) (worldTetrad e j) =
      if i = j then if i = 0 then 1 else -1 else 0 := by
  apply Complex.ofReal_injective
  rw [worldBilinReal_apply, coe_worldTetrad, coe_worldTetrad,
    worldBilinComplex_worldTetradTensor_eq]
  split_ifs <;> simp

theorem worldTetrad_linearIndependent (e : Module.Basis (Fin 2) ℂ S) :
    LinearIndependent ℝ (worldTetrad e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun x ↦ worldBilinReal (basisSymplecticIso e) x (worldTetrad e j)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    map_zero, LinearMap.zero_apply, smul_eq_mul, worldBilinReal_worldTetrad] at h
  rw [Finset.sum_eq_single j] at h
  · simp only [ite_true] at h
    split_ifs at h <;> linarith
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The Penrose--Rindler tetrad $\{u_0, u_1, u_2, u_3\}$ forms a real basis of $V$
(`main.tex` line 625). -/
noncomputable def worldBasis (e : Module.Basis (Fin 2) ℂ S) :
    Module.Basis (Fin 4) ℝ (worldSubspace S) :=
  basisOfLinearIndependentOfCardEqFinrank (worldTetrad_linearIndependent e) (by
    rw [Fintype.card_fin, finrank_worldSubspace S (Module.finrank_eq_card_basis e)])

@[simp] theorem worldBasis_apply (e : Module.Basis (Fin 2) ℂ S) (i : Fin 4) :
    worldBasis e i = worldTetrad e i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

private theorem worldQuadraticForm_basis_nondegenerate (e : Module.Basis (Fin 2) ℂ S) :
    (worldQuadraticForm (basisSymplecticIso e)).Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_isOrthoᵢ (b := worldBasis e) (fun i j hij ↦ ?_)
    (fun i ↦ ?_)
  · change (2 : ℝ)⁻¹ * (worldQuadraticForm (basisSymplecticIso e)).polarBilin
      (worldBasis e i) (worldBasis e j) = 0
    simp [worldBilinReal_worldTetrad, hij]
  · fin_cases i <;> simp [worldBilinReal_worldTetrad]

/-- The quadratic form $Q$ on $V$ is isometrically equivalent to $p_0^2 - p_1^2 - p_2^2 - p_3^2$
with respect to the tetrad basis $\{u_0, u_1, u_2, u_3\}$ (`main.tex` lines 467--506). -/
noncomputable def worldQuadraticForm_isometryEquiv_weightedSumSquares
    (e : Module.Basis (Fin 2) ℂ S) :
    (worldQuadraticForm (basisSymplecticIso e)).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)) := by
  have h4 : Module.finrank ℝ (worldSubspace S) = 4 :=
    finrank_worldSubspace S (Module.finrank_eq_card_basis e)
  let b : Module.Basis (Fin (Module.finrank ℝ (worldSubspace S))) ℝ (worldSubspace S) :=
    (worldBasis e).reindex (finCongr h4.symm)
  have hortho : (QuadraticMap.associated (R := ℝ)
      (worldQuadraticForm (basisSymplecticIso e))).IsOrthoᵢ b := by
    intro i j hij
    change (2 : ℝ)⁻¹ * (worldQuadraticForm (basisSymplecticIso e)).polarBilin
      (b i) (b j) = 0
    simp [b, worldBilinReal_worldTetrad, hij]
  have heq : (fun i ↦ worldQuadraticForm (basisSymplecticIso e) (b i)) ∘ finCongr h4.symm =
      (![1, -1, -1, -1] : Fin 4 → ℝ) := by
    ext i
    fin_cases i <;> simp [b, worldBilinReal_worldTetrad]
  refine (QuadraticForm.isometryEquivWeightedSumSquares
    (worldQuadraticForm (basisSymplecticIso e)) b hortho).trans ?_
  refine (QuadraticForm.isometryEquivWeightedSumSquaresReindex _ (finCongr h4.symm)).trans ?_
  exact QuadraticForm.weightedSumSquaresCongr heq

private theorem worldQuadraticForm_scale_isometryEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    ∃ (e : Module.Basis (Fin 2) ℂ S), Nonempty
      ((worldQuadraticForm φ).IsometryEquiv (worldQuadraticForm (basisSymplecticIso e))) := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  let e : Module.Basis (Fin 2) ℂ S := (Module.finBasis ℂ S).reindex (finCongr hS)
  have hnonzero : ∀ (ψ₁ ψ₂ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ),
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x, ψ₁ x = c * ψ₂ x := by
    intro ψ₁ ψ₂
    refine ⟨ψ₁ (ψ₂.symm 1), fun hc ↦ ?_, fun x ↦ ?_⟩
    · have h0 : ψ₂.symm 1 = 0 := ψ₁.injective (by simp [hc])
      have h1 := congrArg ψ₂ h0
      simp at h1
    · have hx : x = ψ₂ x • ψ₂.symm 1 := by
        apply ψ₂.injective
        simp [smul_eq_mul]
      conv_lhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨c, hc0, hc⟩ := hnonzero φ (basisSymplecticIso e)
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hQ_scale : ∀ v : worldSubspace S,
      worldQuadraticForm φ v = (‖c‖ ^ 2) * worldQuadraticForm (basisSymplecticIso e) v := by
    intro v
    apply Complex.ofReal_injective
    simp only [worldQuadraticForm_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      worldBilinReal_apply]
    have hcomp : ∀ u w : S ⊗[ℂ] ConjugateSpace S,
        worldBilinComplex φ u w = (c * starRingEnd ℂ c) *
          worldBilinComplex (basisSymplecticIso e) u w := by
      intro u w
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
        obtain ⟨b, rfl⟩ : ∃ b₀, toConj b₀ = b := ⟨b.ofConj, toConj_ofConj b⟩
        induction w using TensorProduct.inductionOn with
        | tmul a' b' =>
          obtain ⟨b', rfl⟩ : ∃ b₀', toConj b₀' = b' := ⟨b'.ofConj, toConj_ofConj b'⟩
          simp only [worldBilinComplex_tmul, symplecticForm_apply, conjSymplecticForm_toConj, hc,
            map_mul]
          ring
        | add w₁ w₂ hw₁ hw₂ =>
          simp only [map_add]
          rw [hw₁, hw₂, mul_add]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, LinearMap.add_apply]
        rw [hu₁, hu₂, mul_add]
    rw [hcomp v v]
    congr 1
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  refine ⟨e, ⟨⟨LinearEquiv.smulOfNeZero ℝ (worldSubspace S) ‖c‖ hnorm_pos.ne', fun v ↦ ?_⟩⟩⟩
  change worldQuadraticForm (basisSymplecticIso e) (‖c‖ • v) = worldQuadraticForm φ v
  rw [QuadraticMap.map_smul, hQ_scale v, smul_eq_mul]
  ring

/-- For any symplectic isomorphism $\varphi : \bigwedge^2 S \simeq_\mathbb{C} \mathbb{C}$, the
quadratic form $(V, Q)$ is equivalent to $p_0^2 - p_1^2 - p_2^2 - p_3^2$ (`main.tex` lines
460--506). -/
theorem worldQuadraticForm_equiv_lorentz (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldQuadraticForm φ).Equivalent
      (QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)) := by
  obtain ⟨e, ⟨hiso⟩⟩ := worldQuadraticForm_scale_isometryEquiv hS φ
  exact ⟨hiso.trans (worldQuadraticForm_isometryEquiv_weightedSumSquares e)⟩

/-- The Lorentz quadratic form $Q$ on $V$ is nondegenerate (`main.tex` line 464). -/
theorem worldQuadraticForm_nondegenerate (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : (worldQuadraticForm φ).Nondegenerate := by
  obtain ⟨e, ⟨hiso⟩⟩ := worldQuadraticForm_scale_isometryEquiv hS φ
  exact (QuadraticMap.IsometryEquiv.nondegenerate_iff hiso).mpr
    (worldQuadraticForm_basis_nondegenerate e)

/-- The real bilinear form $g = h|_V$ is nondegenerate (`main.tex` lines 464, 599). -/
theorem worldBilinReal_nondegenerate (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : (worldBilinReal φ).Nondegenerate := by
  have hpol : (worldQuadraticForm φ).polarBilin.Nondegenerate :=
    QuadraticMap.nondegenerate_polar_iff.mpr (worldQuadraticForm_nondegenerate hS φ)
  rw [worldQuadraticForm_polarBilin] at hpol
  refine ⟨fun x hx ↦ hpol.1 x fun y ↦ ?_, fun y hy ↦ hpol.2 y fun x ↦ ?_⟩
  · simp [hx y]
  · simp [hy x]

/-- The positive index of inertia of $(V, Q)$ is $1$ (`main.tex` lines 464, 502--504). -/
theorem sigPos_worldQuadraticForm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    _root_.sigPos (worldQuadraticForm φ) = 1 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (worldQuadraticForm_equiv_lorentz hS φ)]
  have hset : ({i : Fin 4 | (0 : ℝ) < ![1, -1, -1, -1] i} : Set (Fin 4)) = {0} := by
    ext i
    fin_cases i <;> simp
  rw [hset, Set.ncard_singleton]

/-- The negative index of inertia of $(V, Q)$ is $3$ (`main.tex` lines 464, 502--504). -/
theorem sigNeg_worldQuadraticForm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    _root_.sigNeg (worldQuadraticForm φ) = 3 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (worldQuadraticForm_equiv_lorentz hS φ)]
  have hset : ({i : Fin 4 | (![1, -1, -1, -1] : Fin 4 → ℝ) i < 0} : Set (Fin 4)) =
      ({1, 2, 3} : Set (Fin 4)) := by
    ext i
    fin_cases i <;> norm_num
  rw [hset, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- **Theorem (`main.tex` lines 460--465)**: $Q(x) = h(x, x)$ on $V = \mathrm{Fix}(J)$ is a
nondegenerate quadratic form of rank $4$ and signature $1 - 3 = -2$ (`+ - - -`). -/
theorem worldQuadraticForm_rank_and_signature (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldQuadraticForm φ).Nondegenerate ∧
      Module.finrank ℝ (worldSubspace S) = 4 ∧
      _root_.sigPos (worldQuadraticForm φ) = 1 ∧
      _root_.sigNeg (worldQuadraticForm φ) = 3 :=
  ⟨worldQuadraticForm_nondegenerate hS φ, finrank_worldSubspace S hS,
    sigPos_worldQuadraticForm hS φ, sigNeg_worldQuadraticForm hS φ⟩

end WorldMetric

end Papers.arxiv_2204_12842
