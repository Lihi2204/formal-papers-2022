module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Linear Algebra and Random-Polynomial Appendix Lemmas

Formalizes the linear-algebra perturbation lemmas and almost-sure random-matrix polynomial
nonsingularity results from the appendix of Allen G. Hart (2022), *Generalised Synchronisations,
Embeddings, and Approximations for Continuous Time Reservoir Computers*, `arXiv:2211.09515`.

## Main declarations

- `eventually_det_sub_smul_ne_zero`, `exists_pos_det_sub_smul_ne_zero`: small `ε > 0`
  nonsingularity of `A - ε • B` whenever `B.det ≠ 0`.
- `eventually_linearIndependent_add_smul`, `exists_pos_linearIndependent_add_smul`: rectangular
  column-perturbation independence of `u + ε • w` for small `ε > 0`.
- `nullSingletonClass_of_absolutelyContinuous`, `nullSingletonClass_map_of_absolutelyContinuous`,
  `measure_eval_mvPolynomial_real_eq_zero`, `measure_eval_mvPolynomial_eq_zero`,
  `nonZeroPolynomial_ae_ne_zero`, `measure_eval_mvPolynomial_eq_zero_of_nullSingletonClass`:
  nonzero multivariate polynomials vanish a.s. on independent atomless real RVs.
- `measure_det_aeval_mulVec_eq_zero`, `ae_linearIndependent_aeval_mulVec_of_natDegree_lt`,
  `ae_linearIndependent_aeval_mulVec`: almost-sure nonsingularity and linear independence of
  `{p_j(A) C}` for independent atomless symmetric random `A` and `C`.
- `conditions_hold_as`, `conditions_hold_as_nonvacuity`: almost-sure invertibility of
  `A + λ_j I` and linear independence of `{(A + λ_j I)⁻¹ C}` for distinct `λ_j` and `q ≤ N`,
  with a concrete `N = 2`, `q = 2` product-uniform SPD witness.

## Source correspondence

- `\label{A-epsB_lemma}` (`elsarticle-template-num.tex:1193-1199`):
  `exists_pos_det_sub_smul_ne_zero`, `eventually_det_sub_smul_ne_zero`, and rectangular corollary
  `exists_pos_linearIndependent_add_smul` (used in `\label{embedding_thm}`).
- `\label{non_zero_polynomial_lemma}` (`elsarticle-template-num.tex:1201-1207`):
  `measure_eval_mvPolynomial_eq_zero`, `nonZeroPolynomial_ae_ne_zero`.
- `\label{poly_lemma}` (`elsarticle-template-num.tex:1209-1216`):
  `measure_det_aeval_mulVec_eq_zero`, `ae_linearIndependent_aeval_mulVec_of_natDegree_lt`,
  `ae_linearIndependent_aeval_mulVec`.
- `\label{conditions_hold_as}` (`elsarticle-template-num.tex:1109-1116`):
  `conditions_hold_as` and non-vacuity witness `conditions_hold_as_nonvacuity`.

## Formalization Notes

- `\label{A-epsB_lemma}` states `det(A) = 0`; `exists_pos_det_sub_smul_ne_zero` omits that
  unnecessary hypothesis.
- `\label{conditions_hold_as}` omits `q ≤ N`; `conditions_hold_as` adds `q ≤ N`.
- `\label{poly_lemma}` and `\label{conditions_hold_as}` assume `A` is positive definite, which
  is unneeded for the algebraic a.s. linear-independence conclusions once `A` is symmetric with
  independent atomless upper-triangular entries; `conditions_hold_as_nonvacuity` shows joint
  satisfiability with a.s. positive definiteness.
-/

public section

namespace Papers.arxiv_2211_09515

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section MatrixPerturbation

/-- **Matrix determinant perturbation**: if `A, B : Matrix n n 𝕜` over `𝕜` (`[RCLike 𝕜]`)
satisfy `B.det ≠ 0`, then `(A - (ε : 𝕜) • B).det ≠ 0` holds for all sufficiently small `ε > 0`
in `𝓝[>] (0 : ℝ)`. -/
theorem eventually_det_sub_smul_ne_zero
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (hB : B.det ≠ 0) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), (A - (ε : 𝕜) • B).det ≠ 0 := by
  let Q : Polynomial 𝕜 :=
    (Matrix.of fun i j ↦ Polynomial.C (A i j) * Polynomial.X - Polynomial.C (B i j)).det
  have hQ_eval : ∀ s : 𝕜, Q.eval s = (s • A - B).det := fun s ↦ by
    have hmat :
        (Polynomial.evalRingHom s).mapMatrix
          (Matrix.of fun i j ↦ Polynomial.C (A i j) * Polynomial.X - Polynomial.C (B i j)) =
          s • A - B := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    dsimp [Q]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmat]
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQ_eval 0, zero_smul, zero_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  let R₀ : ℝ := (∑ z ∈ Q.roots.toFinset, ‖z‖) + 1
  have hR₀_pos : 0 < R₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hR₀_pos)), self_mem_nhdsWithin]
    with ε hε_lt hε_pos
  have hε_cast_ne : (ε : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hε_pos.ne'
  have hnorm : R₀ < ‖(ε : 𝕜)⁻¹‖ := by
    rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hε_pos]
    exact (lt_inv_comm₀ hR₀_pos hε_pos).mpr hε_lt
  have hQ_inv_ne : Q.eval (ε : 𝕜)⁻¹ ≠ 0 := fun hev ↦ by
    have hle : ‖(ε : 𝕜)⁻¹‖ ≤ ∑ z ∈ Q.roots.toFinset, ‖z‖ :=
      Finset.single_le_sum (fun z _ ↦ norm_nonneg z)
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hev))
    linarith
  rw [show A - (ε : 𝕜) • B = (ε : 𝕜) • ((ε : 𝕜)⁻¹ • A - B) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hε_cast_ne, one_smul],
    Matrix.det_smul, ← hQ_eval (ε : 𝕜)⁻¹]
  exact mul_ne_zero (pow_ne_zero _ hε_cast_ne) hQ_inv_ne

/-- **Existence of nonsingular matrix perturbation**: if `A, B : Matrix n n 𝕜` over `𝕜`
(`[RCLike 𝕜]`) satisfy `B.det ≠ 0`, then there exists `ε > 0` with `(A - (ε : 𝕜) • B).det ≠ 0`. -/
theorem exists_pos_det_sub_smul_ne_zero
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (hB : B.det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A - (ε : 𝕜) • B).det ≠ 0 := by
  obtain ⟨ε, hdet, hpos⟩ :=
    ((eventually_det_sub_smul_ne_zero A B hB).and eventually_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hdet⟩

/-- **Column-perturbation independence (filter form)**: if `u, w : Fin q → V` are vector
families in a `𝕜`-module (`[RCLike 𝕜]`) and `w` is linearly independent, then
`fun j ↦ u j + (ε : 𝕜) • w j` is linearly independent for all sufficiently small `ε > 0`. -/
theorem eventually_linearIndependent_add_smul
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {q : ℕ} (u w : Fin q → V) (hw : LinearIndependent 𝕜 w) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), LinearIndependent 𝕜 (fun j ↦ u j + (ε : 𝕜) • w j) := by
  let S := Submodule.span 𝕜 (Set.range w)
  let b : Module.Basis (Fin q) 𝕜 S := Module.Basis.span hw
  let f₀ : S →ₗ[𝕜] (Fin q → 𝕜) := b.constr 𝕜 (fun j ↦ Pi.single j (1 : 𝕜))
  obtain ⟨π, hπ⟩ := f₀.exists_extend
  have hπ_w : ∀ j : Fin q, π (w j) = Pi.single j (1 : 𝕜) := fun j ↦ by
    have hsub : w j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    calc π (w j) = (π ∘ₗ S.subtype) ⟨w j, hsub⟩ := rfl
      _ = f₀ ⟨w j, hsub⟩ := LinearMap.congr_fun hπ ⟨w j, hsub⟩
      _ = f₀ (b j) := by rw [← Module.Basis.span_apply hw j]
      _ = Pi.single j (1 : 𝕜) := b.constr_basis 𝕜 (fun j ↦ Pi.single j (1 : 𝕜)) j
  let M_u : Matrix (Fin q) (Fin q) 𝕜 := Matrix.of fun i j ↦ π (u j) i
  have hneg_one : (-1 : Matrix (Fin q) (Fin q) 𝕜).det ≠ 0 := by
    rw [Matrix.det_neg, Matrix.det_one, mul_one]; exact pow_ne_zero _ (by norm_num)
  filter_upwards [eventually_det_sub_smul_ne_zero M_u (-1) hneg_one] with ε hdet
  have hdet' : (M_u + (ε : 𝕜) • (1 : Matrix (Fin q) (Fin q) 𝕜)).det ≠ 0 := by
    simpa [smul_neg, sub_neg_eq_add] using hdet
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdet'
  have hcomp :
      (M_u + (ε : 𝕜) • (1 : Matrix (Fin q) (Fin q) 𝕜)).col =
        π ∘ (fun j ↦ u j + (ε : 𝕜) • w j) := by
    ext j i
    simp [Matrix.col_apply, M_u, Matrix.one_apply, hπ_w j, Pi.single_apply, eq_comm]
  rw [hcomp] at hcols
  exact hcols.of_comp π

/-- **Existence of linearly independent column perturbation**: if `u, w : Fin q → V` in a
`𝕜`-module (`[RCLike 𝕜]`) satisfy `LinearIndependent 𝕜 w`, then there exists `ε > 0` such that
`fun j ↦ u j + (ε : 𝕜) • w j` is linearly independent. -/
theorem exists_pos_linearIndependent_add_smul
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {q : ℕ} (u w : Fin q → V) (hw : LinearIndependent 𝕜 w) :
    ∃ ε : ℝ, 0 < ε ∧ LinearIndependent 𝕜 (fun j ↦ u j + (ε : 𝕜) • w j) := by
  obtain ⟨ε, hli, hpos⟩ :=
    ((eventually_linearIndependent_add_smul u w hw).and eventually_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hli⟩

end MatrixPerturbation

section RandomPolynomials

/-- A measure `μ` that is absolutely continuous with respect to an atomless measure `ν`
(`NullSingletonClass ν`) is itself atomless (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [NullSingletonClass ν] (hμν : μ ≪ ν) : NullSingletonClass μ :=
  ⟨fun x ↦ hμν (measure_singleton x)⟩

/-- If the pushforward measure `P.map X` on `ℝ` is absolutely continuous with respect to Lebesgue
measure `volume`, then `P.map X` has no atoms (`NullSingletonClass (P.map X)`). -/
theorem nullSingletonClass_map_of_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : P.map X ≪ volume) : NullSingletonClass (P.map X) :=
  nullSingletonClass_of_absolutelyContinuous hX

private noncomputable def reMvPoly {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

private noncomputable def imMvPoly {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).im

private lemma eval_ofReal_re {ι : Type*} (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).re = MvPolynomial.eval x (reMvPoly p) := by
  rw [MvPolynomial.eval_eq, reMvPoly, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show (∏ i ∈ d.support, (x i : ℂ) ^ d i) = ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) by simp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    MvPolynomial.eval_monomial, Finsupp.prod]

private lemma eval_ofReal_im {ι : Type*} (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).im = MvPolynomial.eval x (imMvPoly p) := by
  rw [MvPolynomial.eval_eq, imMvPoly, map_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show (∏ i ∈ d.support, (x i : ℂ) ^ d i) = ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) by simp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    MvPolynomial.eval_monomial, Finsupp.prod]

private lemma reMvPoly_or_imMvPoly_ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    reMvPoly p ≠ 0 ∨ imMvPoly p ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hp
  have hc : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hre : (reMvPoly p).coeff d = (p.coeff d).re := by
    rw [reMvPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hbd; simp [MvPolynomial.coeff_monomial, hbd]
    · exact fun hmem ↦ (hmem hd).elim
  have him : (imMvPoly p).coeff d = (p.coeff d).im := by
    rw [imMvPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hbd; simp [MvPolynomial.coeff_monomial, hbd]
    · exact fun hmem ↦ (hmem hd).elim
  by_cases hre0 : (p.coeff d).re = 0
  · exact Or.inr fun h0 ↦ hc (Complex.ext hre0
      (him ▸ (by rw [h0]; rfl : (imMvPoly p).coeff d = 0)))
  · exact Or.inl fun h0 ↦ hre0 (hre ▸ (by rw [h0]; rfl : (reMvPoly p).coeff d = 0))

/-- **Real nonzero multivariate polynomial zero-locus nullity**: if `X : ι → Ω → ℝ`
(`[Finite ι]`) are measurable, mutually independent, and atomless (`NullSingletonClass` on each
pushforward `P.map (X i)`), then any nonzero `p : MvPolynomial ι ℝ` vanishes on `X` with
probability zero. -/
theorem measure_eval_mvPolynomial_real_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hns : ∀ i (x : ℝ), P {ω | X i ω = x} = 0)
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    P {ω | MvPolynomial.eval (fun i ↦ X i ω) p = 0} = 0 := by
  have := Fintype.ofFinite ι
  have hnull : ∀ i, NullSingletonClass (P.map (X i)) := fun i ↦ ⟨fun x ↦ by
    rw [Measure.map_apply (hmeas i) (measurableSet_singleton x)]; exact hns i x⟩
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas i).aemeasurable).mpr ‹_›
  rw [show {ω | MvPolynomial.eval (fun i ↦ X i ω) p = 0} =
      ((fun ω i ↦ X i ω) ⁻¹' {x | MvPolynomial.eval x p = 0}) from rfl,
    ← Measure.map_apply (Measurable.of_eval hmeas)
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero p),
    hindep.map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun i ↦ P.map (X i)) p hp

/-- **Complex nonzero multivariate polynomial zero-locus nullity**: if `X : ι → Ω → ℝ`
(`[Finite ι]`) are measurable, mutually independent, and each `X i` is non-singular
(`∀ i x, P {ω | X i ω = x} = 0`), then for any nonzero `p : MvPolynomial ι ℂ`,
`P {ω | MvPolynomial.eval (fun i ↦ (X i ω : ℂ)) p = 0} = 0`. -/
theorem measure_eval_mvPolynomial_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hns : ∀ i (x : ℝ), P {ω | X i ω = x} = 0)
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    P {ω | MvPolynomial.eval (fun i ↦ (X i ω : ℂ)) p = 0} = 0 := by
  rcases reMvPoly_or_imMvPoly_ne_zero hp with hre | him
  · refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_eval_mvPolynomial_real_eq_zero hmeas hindep hns (reMvPoly p) hre)
    simpa [Set.mem_ofPred_eq, eval_ofReal_re] using congrArg Complex.re hω
  · refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_eval_mvPolynomial_real_eq_zero hmeas hindep hns (imMvPoly p) him)
    simpa [Set.mem_ofPred_eq, eval_ofReal_im] using congrArg Complex.im hω

/-- **Almost-everywhere nonvanishing of complex multivariate polynomials**: under the
hypotheses of `measure_eval_mvPolynomial_eq_zero`, `MvPolynomial.eval (fun i ↦ (X i ω : ℂ)) p ≠ 0`
holds `P`-almost surely. -/
theorem nonZeroPolynomial_ae_ne_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hns : ∀ i (x : ℝ), P {ω | X i ω = x} = 0)
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∀ᵐ ω ∂P, MvPolynomial.eval (fun i ↦ (X i ω : ℂ)) p ≠ 0 := by
  rw [ae_iff]; simpa using measure_eval_mvPolynomial_eq_zero hmeas hindep hns p hp

/-- Convenience variant of `measure_eval_mvPolynomial_eq_zero` taking `[NullSingletonClass]`
instances on each marginal pushforward `P.map (X i)` directly. -/
theorem measure_eval_mvPolynomial_eq_zero_of_nullSingletonClass
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    [∀ i, NullSingletonClass (P.map (X i))]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    P {ω | MvPolynomial.eval (fun i ↦ (X i ω : ℂ)) p = 0} = 0 :=
  measure_eval_mvPolynomial_eq_zero hmeas hindep (fun i x ↦ by
    have h : (P.map (X i)) {x} = 0 := measure_singleton x
    rwa [Measure.map_apply (hmeas i) (measurableSet_singleton x)] at h) p hp

end RandomPolynomials

section RandomMatrixPolynomials

private noncomputable def symmMatrixPoly (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ) :=
  Matrix.of fun i j ↦
    if h : i ≤ j then MvPolynomial.X (Sum.inl ⟨(i, j), h⟩)
    else MvPolynomial.X (Sum.inl ⟨(j, i), le_of_not_ge h⟩)

private noncomputable def vecPoly (N : ℕ) :
    Fin N → MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ :=
  fun k ↦ MvPolynomial.X (Sum.inr k)

private noncomputable def symmEvalPt {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : Fin N → ℝ) :
    {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N → ℂ :=
  Sum.elim (fun p ↦ (A p.1.1 p.1.2 : ℂ)) (fun i ↦ (C i : ℂ))

private lemma aeval_symmMatrixPoly {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (C : Fin N → ℝ) :
    (MvPolynomial.aeval (symmEvalPt A C)).mapMatrix (symmMatrixPoly N) =
      A.map Complex.ofReal := by
  ext i j
  by_cases h : i ≤ j
  · simp [symmMatrixPoly, symmEvalPt, h]
  · simp [symmMatrixPoly, symmEvalPt, h, hA.apply i j]

private lemma aeval_vecPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : Fin N → ℝ) :
    (fun k ↦ MvPolynomial.aeval (symmEvalPt A C) (vecPoly N k)) = fun k ↦ (C k : ℂ) := by
  ext k; simp [vecPoly, symmEvalPt]

private lemma mapMatrix_aeval_polynomial {R S n : Type*} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] [Fintype n] [DecidableEq n] (φ : R →ₐ[ℂ] S) (M : Matrix n n R)
    (Q : Polynomial ℂ) :
    φ.mapMatrix (Polynomial.aeval M Q) = Polynomial.aeval (φ.mapMatrix M) Q := by
  simpa only [Polynomial.aeval_def] using
    Polynomial.algHom_eval₂_algebraMap Q (AlgHom.mapMatrix φ) M

private lemma map_mulVec_aeval {R S n : Type*} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] [Fintype n] [DecidableEq n] (φ : R →ₐ[ℂ] S) (M : Matrix n n R)
    (v : n → R) (i : n) :
    φ ((M *ᵥ v) i) = ((φ.mapMatrix M) *ᵥ (fun k ↦ φ (v k))) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma aeval_diagonal_poly {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (Q : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal d) Q = Matrix.diagonal (fun i ↦ Q.eval (d i)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Polynomial.eval_add]
    ext i j; by_cases h : i = j <;> simp [h]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
      Polynomial.eval_monomial]
    ext i j; by_cases h : i = j <;> simp [h]

private noncomputable def aevalColsPoly (N : ℕ) {q : ℕ} (p : Fin q → Polynomial ℂ) :
    Matrix (Fin N) (Fin q) (MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ) :=
  Matrix.of fun i j ↦ (Polynomial.aeval (symmMatrixPoly N) (p j) *ᵥ vecPoly N) i

private lemma aeval_aevalColsPoly {N q : ℕ} (p : Fin q → Polynomial ℂ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (C : Fin N → ℝ) :
    (aevalColsPoly N p).map (MvPolynomial.aeval (symmEvalPt A C)) =
      Matrix.of fun i j ↦
        (Polynomial.aeval (A.map Complex.ofReal) (p j) *ᵥ (fun k ↦ (C k : ℂ))) i := by
  ext i j
  dsimp [aevalColsPoly]
  rw [← MvPolynomial.coe_aeval_eq_eval]
  change (MvPolynomial.aeval (symmEvalPt A C))
    ((Polynomial.aeval (symmMatrixPoly N) (p j) *ᵥ vecPoly N) i) = _
  rw [map_mulVec_aeval, mapMatrix_aeval_polynomial, aeval_symmMatrixPoly hA C, aeval_vecPoly A C]

private lemma linearIndependent_cols_at_diagWitness {N q : ℕ} (p : Fin q → Polynomial ℂ)
    (hp_li : LinearIndependent ℂ p) (hp_deg : ∀ j, (p j).natDegree < N) :
    LinearIndependent ℂ
      (Matrix.of fun (i : Fin N) (j : Fin q) ↦
        (Polynomial.aeval ((Matrix.diagonal fun k : Fin N ↦ ((k : ℝ) + 1)).map Complex.ofReal)
          (p j) *ᵥ (fun _ ↦ (1 : ℂ))) i).col := by
  let d : Fin N → ℂ := fun i ↦ (i : ℂ) + 1
  have hd_inj : Function.Injective d := fun i j hij ↦
    Fin.ext (Nat.cast_injective (add_right_cancel hij))
  have hA_diag :
      (Matrix.diagonal fun k : Fin N ↦ ((k : ℝ) + 1)).map Complex.ofReal = Matrix.diagonal d := by
    ext i j; by_cases h : i = j <;> simp [d, h]
  let K : Matrix (Fin N) (Fin q) ℂ := Matrix.of fun k j ↦ (p j).coeff k
  have hK_li : LinearIndependent ℂ K.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hcoeff : ∀ m : ℕ, (∑ r : Fin q, c r • p r).coeff m = ∑ r : Fin q, c r * (p r).coeff m :=
      fun m ↦ by
        change (Polynomial.lcoeff ℂ m) (∑ r : Fin q, c r • p r) = _
        simp [map_sum, map_smul, smul_eq_mul]
    have hQ_zero : (∑ r : Fin q, c r • p r) = 0 := by
      ext m; rw [hcoeff m, Polynomial.coeff_zero]
      by_cases hm : m < N
      · simpa [Matrix.col_apply, K] using congr_fun hc ⟨m, hm⟩
      · exact Finset.sum_eq_zero fun r _ ↦ by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (hp_deg r) (le_of_not_gt hm)), mul_zero]
    exact (Fintype.linearIndependent_iff.mp hp_li) c hQ_zero j
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde d
  have hV_inj : Function.Injective V.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det V).mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hd_inj).isUnit)
  have hmat :
      Matrix.of (fun (i : Fin N) (j : Fin q) ↦
        (Polynomial.aeval ((Matrix.diagonal fun k : Fin N ↦ ((k : ℝ) + 1)).map Complex.ofReal)
          (p j) *ᵥ (fun _ ↦ (1 : ℂ))) i) = V * K := by
    ext i j
    rw [Matrix.of_apply, hA_diag, aeval_diagonal_poly, Matrix.mulVec_diagonal, mul_one,
      Matrix.mul_apply]
    simp only [V, Matrix.vandermonde_apply, K, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (hp_deg j), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcols_eq :
      (Matrix.of fun (i : Fin N) (j : Fin q) ↦
        (Polynomial.aeval ((Matrix.diagonal fun k : Fin N ↦ ((k : ℝ) + 1)).map Complex.ofReal)
          (p j) *ᵥ (fun _ ↦ (1 : ℂ))) i).col = V.mulVecLin ∘ K.col := by
    ext j i
    simpa [Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun M : Matrix (Fin N) (Fin q) ℂ ↦ M i j) hmat
  rw [hcols_eq]; exact hK_li.map' V.mulVecLin (LinearMap.ker_eq_bot.mpr hV_inj)

/-- **Rectangular Krylov-polynomial almost-sure linear independence**: if `A` is symmetric and
the upper-triangular entries of `A` together with the entries of `C` are measurable, mutually
independent, and non-singular (`∀ x, P {ω | entry ω = x} = 0`), then for any linearly independent
family `p : Fin q → Polynomial ℂ` with `(p j).natDegree < N`, the vectors `p_j(A) C` are
linearly independent `P`-almost surely. -/
theorem ae_linearIndependent_aeval_mulVec_of_natDegree_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N q : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → Fin N → ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hA_meas : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, Measurable (fun ω ↦ A ω p.1.1 p.1.2))
    (hC_meas : ∀ i : Fin N, Measurable (fun ω ↦ C ω i))
    (hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P)
    (hA_ns : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, ∀ x : ℝ, P {ω | A ω p.1.1 p.1.2 = x} = 0)
    (hC_ns : ∀ i : Fin N, ∀ x : ℝ, P {ω | C ω i = x} = 0)
    (p : Fin q → Polynomial ℂ)
    (hp_li : LinearIndependent ℂ p) (hp_deg : ∀ j, (p j).natDegree < N) :
    ∀ᵐ ω ∂P, LinearIndependent ℂ
      (fun j : Fin q ↦
        Polynomial.aeval ((A ω).map Complex.ofReal) (p j) *ᵥ (fun k ↦ (C ω k : ℂ))) := by
  have hrows₀ : LinearIndependent ℂ
      ((Matrix.of fun (i : Fin N) (j : Fin q) ↦
        (Polynomial.aeval ((Matrix.diagonal fun k : Fin N ↦ ((k : ℝ) + 1)).map Complex.ofReal)
          (p j) *ᵥ (fun _ ↦ (1 : ℂ))) i)ᵀ).row := by
    simpa using linearIndependent_cols_at_diagWitness p hp_li hp_deg
  obtain ⟨row, hrow_det⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrows₀
  let A₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i : Fin N ↦ ((i : ℝ) + 1)
  let C₀ : Fin N → ℝ := fun _ ↦ 1
  have hrow_det' :
      ((Matrix.of fun i j ↦
        (Polynomial.aeval (A₀.map Complex.ofReal) (p j) *ᵥ
          (fun k ↦ (C₀ k : ℂ))) i).submatrix row id).det ≠ 0 := by
    rw [← Matrix.det_transpose]; simpa [A₀, C₀, Matrix.transpose_submatrix] using hrow_det
  let Q : MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ :=
    ((aevalColsPoly N p).submatrix row id).det
  have hQ_eval_at : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) (v : Fin N → ℝ),
      MvPolynomial.eval (symmEvalPt M v) Q =
        ((Matrix.of fun i j ↦
          (Polynomial.aeval (M.map Complex.ofReal) (p j) *ᵥ
            (fun k ↦ (v k : ℂ))) i).submatrix row id).det := fun M hM v ↦ by
    dsimp [Q]; rw [← MvPolynomial.coe_aeval_eq_eval]
    refine (AlgHom.map_det (MvPolynomial.aeval (symmEvalPt M v)) _).trans
      (congrArg Matrix.det ?_)
    rw [show (MvPolynomial.aeval (symmEvalPt M v)).mapMatrix
        ((aevalColsPoly N p).submatrix row id) =
        ((aevalColsPoly N p).map (MvPolynomial.aeval (symmEvalPt M v))).submatrix row id from rfl,
      aeval_aevalColsPoly p hM v]
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦
    hrow_det' (by rw [← hQ_eval_at A₀ (Matrix.isSymm_diagonal _) C₀, hQ0, map_zero])
  let X : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N → Ω → ℝ :=
    Sum.elim (fun p ω ↦ A ω p.1.1 p.1.2) (fun i ω ↦ C ω i)
  filter_upwards
    [nonZeroPolynomial_ae_ne_zero (Sum.rec hA_meas hC_meas) hindep (Sum.rec hA_ns hC_ns) Q hQ_ne]
    with ω hω
  have hpt : (fun e ↦ (X e ω : ℂ)) = symmEvalPt (A ω) (C ω) := funext fun e ↦ by cases e <;> rfl
  rw [hpt, hQ_eval_at (A ω) (hSymm ω) (C ω)] at hω
  have hsub_cols := Matrix.linearIndependent_cols_of_det_ne_zero hω
  let proj : (Fin N → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
    { toFun := fun v i ↦ v (row i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp :
      ((Matrix.of fun i j ↦
        (Polynomial.aeval ((A ω).map Complex.ofReal) (p j) *ᵥ
          (fun k ↦ (C ω k : ℂ))) i).submatrix row id).col =
        proj ∘ (fun j : Fin q ↦
          Polynomial.aeval ((A ω).map Complex.ofReal) (p j) *ᵥ (fun k ↦ (C ω k : ℂ))) := by
    ext j i; rfl
  rw [hcomp] at hsub_cols; exact hsub_cols.of_comp proj

/-- **Square Krylov-polynomial determinant nonsingularity**: for `N` linearly independent
polynomials `p : Fin N → Polynomial ℂ` of degree `< N`, the matrix `[p_1(A)C, ..., p_N(A)C]` has
nonzero determinant almost surely. -/
theorem measure_det_aeval_mulVec_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → Fin N → ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hA_meas : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, Measurable (fun ω ↦ A ω p.1.1 p.1.2))
    (hC_meas : ∀ i : Fin N, Measurable (fun ω ↦ C ω i))
    (hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P)
    (hA_ns : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, ∀ x : ℝ, P {ω | A ω p.1.1 p.1.2 = x} = 0)
    (hC_ns : ∀ i : Fin N, ∀ x : ℝ, P {ω | C ω i = x} = 0)
    (p : Fin N → Polynomial ℂ)
    (hp_li : LinearIndependent ℂ p) (hp_deg : ∀ j, (p j).natDegree < N) :
    P {ω | (Matrix.of fun i j ↦
      (Polynomial.aeval ((A ω).map Complex.ofReal) (p j) *ᵥ (fun k ↦ (C ω k : ℂ))) i).det = 0} =
      0 := by
  have hae := ae_linearIndependent_aeval_mulVec_of_natDegree_lt
    hSymm hA_meas hC_meas hindep hA_ns hC_ns p hp_li hp_deg
  refine measure_mono_null (fun ω hdet ↦ ?_) (ae_iff.mp hae)
  intro hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hli)).ne_zero hdet

/-- **Square Krylov-polynomial almost-sure linear independence**: vector linear-independence form
for `N` linearly independent polynomials of degree `< N`. -/
theorem ae_linearIndependent_aeval_mulVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → Fin N → ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hA_meas : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, Measurable (fun ω ↦ A ω p.1.1 p.1.2))
    (hC_meas : ∀ i : Fin N, Measurable (fun ω ↦ C ω i))
    (hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P)
    (hA_ns : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, ∀ x : ℝ, P {ω | A ω p.1.1 p.1.2 = x} = 0)
    (hC_ns : ∀ i : Fin N, ∀ x : ℝ, P {ω | C ω i = x} = 0)
    (p : Fin N → Polynomial ℂ)
    (hp_li : LinearIndependent ℂ p) (hp_deg : ∀ j, (p j).natDegree < N) :
    ∀ᵐ ω ∂P, LinearIndependent ℂ
      (fun j : Fin N ↦
        Polynomial.aeval ((A ω).map Complex.ofReal) (p j) *ᵥ (fun k ↦ (C ω k : ℂ))) :=
  ae_linearIndependent_aeval_mulVec_of_natDegree_lt
    hSymm hA_meas hC_meas hindep hA_ns hC_ns p hp_li hp_deg

end RandomMatrixPolynomials

section ResolventIndependence

private lemma ae_isUnit_add_smul_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N q : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → Fin N → ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hA_meas : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, Measurable (fun ω ↦ A ω p.1.1 p.1.2))
    (hC_meas : ∀ i : Fin N, Measurable (fun ω ↦ C ω i))
    (hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P)
    (hA_ns : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, ∀ x : ℝ, P {ω | A ω p.1.1 p.1.2 = x} = 0)
    (hC_ns : ∀ i : Fin N, ∀ x : ℝ, P {ω | C ω i = x} = 0)
    (lam : Fin q → ℂ) :
    ∀ᵐ ω ∂P, ∀ j : Fin q, IsUnit ((A ω).map Complex.ofReal + lam j • 1) := by
  rw [ae_all_iff]; intro j
  let M_poly :
      Matrix (Fin N) (Fin N) (MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ) :=
    symmMatrixPoly N + lam j • 1
  let Q : MvPolynomial ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N) ℂ := M_poly.det
  have hQ_eval : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) (v : Fin N → ℝ),
      MvPolynomial.eval (symmEvalPt M v) Q = (M.map Complex.ofReal + lam j • 1).det :=
    fun M hM v ↦ by
      dsimp [Q]; rw [← MvPolynomial.coe_aeval_eq_eval]
      refine (AlgHom.map_det (MvPolynomial.aeval (symmEvalPt M v)) M_poly).trans
        (congrArg Matrix.det ?_)
      dsimp [M_poly]; rw [map_add, map_smul, map_one, aeval_symmMatrixPoly hM v]
  let r₀ : ℝ := ‖lam j‖ + 1
  have hr₀_ne : (r₀ : ℂ) + lam j ≠ 0 := fun h0 ↦ by
    have hnorm : ‖lam j‖ = r₀ := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    linarith [show r₀ = ‖lam j‖ + 1 from rfl]
  let A₀ : Matrix (Fin N) (Fin N) ℝ := r₀ • 1
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
    have hdet_ne : (A₀.map Complex.ofReal + lam j • 1).det ≠ 0 := by
      rw [show A₀.map Complex.ofReal + lam j • 1 = ((r₀ : ℂ) + lam j) • 1 by
          ext r s; by_cases hrs : r = s <;> simp [A₀, hrs],
        Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hr₀_ne
    exact hdet_ne (by rw [← hQ_eval A₀ (Matrix.isSymm_one.smul r₀) 0, hQ0, map_zero])
  let X : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ Fin N → Ω → ℝ :=
    Sum.elim (fun p ω ↦ A ω p.1.1 p.1.2) (fun i ω ↦ C ω i)
  filter_upwards
    [nonZeroPolynomial_ae_ne_zero (Sum.rec hA_meas hC_meas) hindep (Sum.rec hA_ns hC_ns) Q hQ_ne]
    with ω hω
  rw [show (fun e ↦ (X e ω : ℂ)) = symmEvalPt (A ω) (C ω) from funext fun e ↦ by cases e <;> rfl,
    hQ_eval (A ω) (hSymm ω) (C ω)] at hω
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hω.isUnit

/-- **Almost-sure resolvent linear independence**: for `q ≤ N`, pairwise distinct complex
scalars `lam : Fin q → ℂ`, symmetric random matrix `A`, and random vector `C` whose upper
triangular entries of `A` and entries of `C` are measurable, mutually independent, and
non-singular, almost surely `A + lam j • 1` is invertible for every `j` and the vectors
`(A + lam j • 1)⁻¹ *ᵥ C` are linearly independent over `ℂ`. -/
theorem conditions_hold_as
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N q : ℕ} (hqN : q ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → Fin N → ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hA_meas : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, Measurable (fun ω ↦ A ω p.1.1 p.1.2))
    (hC_meas : ∀ i : Fin N, Measurable (fun ω ↦ C ω i))
    (hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P)
    (hA_ns : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, ∀ x : ℝ, P {ω | A ω p.1.1 p.1.2 = x} = 0)
    (hC_ns : ∀ i : Fin N, ∀ x : ℝ, P {ω | C ω i = x} = 0)
    (lam : Fin q → ℂ) (hlam : Function.Injective lam) :
    ∀ᵐ ω ∂P,
      (∀ j : Fin q, IsUnit ((A ω).map Complex.ofReal + lam j • 1)) ∧
      LinearIndependent ℂ (fun j : Fin q ↦
        ((A ω).map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C ω k : ℂ))) := by
  cases q with
  | zero =>
    exact Filter.Eventually.of_forall fun _ ↦ ⟨fun j ↦ j.elim0, linearIndependent_empty_type⟩
  | succ q' =>
    let p : Fin (q' + 1) → Polynomial ℂ := fun j ↦
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam i))
    have hp_deg : ∀ j : Fin (q' + 1), (p j).natDegree < N := fun j ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (lam i)]
      simpa using lt_of_lt_of_le (Nat.lt_succ_self q') hqN
    have hp_li : LinearIndependent ℂ p := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have hev' : (∑ j : Fin (q' + 1), c j * (p j).eval (-lam k)) = 0 := by
        have hsum_eval : Polynomial.eval (-lam k) (∑ j : Fin (q' + 1), c j • p j) =
            ∑ j : Fin (q' + 1), c j * (p j).eval (-lam k) := by
          rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.smul_eq_C_mul]
        rw [← hsum_eval, hc, Polynomial.eval_zero]
      have hsum :
          (∑ j : Fin (q' + 1), c j * (p j).eval (-lam k)) = c k * (p k).eval (-lam k) := by
        refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
        have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
        rw [show (p j).eval (-lam k) = 0 by
          dsimp [p]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hmem (by simp),
          mul_zero]
      rw [hsum] at hev'
      have hpk_ne : (p k).eval (-lam k) ≠ 0 := by
        dsimp [p]; rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h0 ↦ (Finset.mem_erase.mp hi).1 (hlam (eq_of_neg_add_eq_zero h0).symm)
      exact (mul_eq_zero.mp hev').resolve_right hpk_ne
    let Q_prod : Polynomial ℂ := ∏ i : Fin (q' + 1), (Polynomial.X + Polynomial.C (lam i))
    have hQ_prod : ∀ j : Fin (q' + 1), Q_prod = p j * (Polynomial.X + Polynomial.C (lam j)) :=
      fun j ↦ (Finset.prod_erase_mul Finset.univ
        (fun i ↦ Polynomial.X + Polynomial.C (lam i)) (Finset.mem_univ j)).symm
    filter_upwards
      [ae_isUnit_add_smul_one hSymm hA_meas hC_meas hindep hA_ns hC_ns lam,
       ae_linearIndependent_aeval_mulVec_of_natDegree_lt
         hSymm hA_meas hC_meas hindep hA_ns hC_ns p hp_li hp_deg] with ω hunit hpoly
    refine ⟨hunit, ?_⟩
    let A_c : Matrix (Fin N) (Fin N) ℂ := (A ω).map Complex.ofReal
    let C_c : Fin N → ℂ := fun k ↦ (C ω k : ℂ)
    let M_prod : Matrix (Fin N) (Fin N) ℂ := Polynomial.aeval A_c Q_prod
    have hcomp :
        (fun j : Fin (q' + 1) ↦ Polynomial.aeval A_c (p j) *ᵥ C_c) =
          M_prod.mulVecLin ∘ (fun j : Fin (q' + 1) ↦ (A_c + lam j • 1)⁻¹ *ᵥ C_c) := by
      ext j i
      have hM : M_prod = Polynomial.aeval A_c (p j) * (A_c + lam j • 1) := by
        dsimp [M_prod]; rw [hQ_prod j, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one]
      have hdet : IsUnit (A_c + lam j • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit j)
      simp only [Function.comp_apply]
      rw [Matrix.mulVecLin_apply, hM, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [hcomp] at hpoly; exact hpoly.of_comp M_prod.mulVecLin

/-- **Non-vacuity witness for `conditions_hold_as`**: constructs a concrete `N = 2`, `q = 2`
product probability measure on symmetric matrices `A = diag(2, 2) + perturbation` and vectors `C`
with uniform marginals on `[2, 3]` (diagonal), `[-1/2, 1/2]` (off-diagonal), and `[0, 1]` (`C`),
satisfying symmetry, almost-sure positive definiteness, independence, absolute continuity with
respect to Lebesgue measure, and the conclusions of `conditions_hold_as` for every injective
`lam : Fin 2 → ℂ`. -/
theorem conditions_hold_as_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : Ω → Matrix (Fin 2) (Fin 2) ℝ) (C : Ω → Fin 2 → ℝ),
      (∀ ω, (A ω).IsSymm) ∧
      (∀ᵐ ω ∂P, (A ω).PosDef) ∧
      (∀ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2},
        Measurable (fun ω ↦ A ω p.1.1 p.1.2) ∧
          P.map (fun ω ↦ A ω p.1.1 p.1.2) ≪ (volume : Measure ℝ)) ∧
      (∀ i : Fin 2,
        Measurable (fun ω ↦ C ω i) ∧ P.map (fun ω ↦ C ω i) ≪ (volume : Measure ℝ)) ∧
      iIndepFun
        (Sum.elim (fun (p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
          (fun i ω ↦ C ω i)) P ∧
      ∀ (lam : Fin 2 → ℂ), Function.Injective lam →
        ∀ᵐ ω ∂P,
          (∀ j : Fin 2, IsUnit ((A ω).map Complex.ofReal + lam j • 1)) ∧
          LinearIndependent ℂ (fun j : Fin 2 ↦
            ((A ω).map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C ω k : ℂ))) := by
  let Idx := {p : Fin 2 × Fin 2 // p.1 ≤ p.2} ⊕ Fin 2
  let Ω := Idx → ℝ
  let lo : Idx → ℝ := Sum.elim (fun p ↦ if p.1.1 = p.1.2 then 2 else -(1 / 2)) (fun _ ↦ 0)
  let hi : Idx → ℝ := Sum.elim (fun p ↦ if p.1.1 = p.1.2 then 3 else (1 / 2)) (fun _ ↦ 1)
  let μ : Idx → Measure ℝ := fun e ↦ volume.restrict (Set.Icc (lo e) (hi e))
  have hμ_prob : ∀ e, IsProbabilityMeasure (μ e) := fun e ↦ ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc,
      show hi e - lo e = 1 by cases e with
        | inl p => by_cases h : p.1.1 = p.1.2 <;> simp [lo, hi, h] <;> norm_num
        | inr _ => simp [lo, hi],
      ENNReal.ofReal_one]⟩
  let P : Measure Ω := Measure.pi μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let A : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦
    if h : i ≤ j then ω (Sum.inl ⟨(i, j), h⟩) else ω (Sum.inl ⟨(j, i), le_of_not_ge h⟩)
  let C : Ω → Fin 2 → ℝ := fun ω i ↦ ω (Sum.inr i)
  have hSymm : ∀ ω, (A ω).IsSymm := fun ω ↦ by
    ext i j; by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
    · have hij := le_antisymm h1 h2; subst hij; simp [A]
    · simp [A, h1, h2]
    · simp [A, h1, h2]
    · exact absurd (le_of_not_ge h1) h2
  have hA_meas : ∀ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2},
      Measurable (fun ω ↦ A ω p.1.1 p.1.2) := fun p ↦ by
    rw [show (fun ω : Ω ↦ A ω p.1.1 p.1.2) = fun ω ↦ ω (Sum.inl p) by ext ω; simp [A, p.2]]
    exact measurable_pi_apply (Sum.inl p)
  have hC_meas : ∀ i : Fin 2, Measurable (fun ω ↦ C ω i) :=
    fun i ↦ measurable_pi_apply (Sum.inr i)
  have hindep : iIndepFun
      (Sum.elim (fun (p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2}) ω ↦ A ω p.1.1 p.1.2)
        (fun i ω ↦ C ω i)) P := by
    rw [show Sum.elim (fun (p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2}) (ω : Ω) ↦ A ω p.1.1 p.1.2)
        (fun i (ω : Ω) ↦ C ω i) = fun e (ω : Ω) ↦ ω e by
      ext e ω; cases e with | inl p => simp [A, p.2] | inr i => rfl]
    exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have h_ac : ∀ e : Idx, P.map (fun ω : Ω ↦ ω e) ≪ (volume : Measure ℝ) := fun e ↦ by
    rw [(measurePreserving_eval μ e).map_eq]; exact Measure.restrict_le_self.absolutelyContinuous
  have hA_ac : ∀ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2},
      P.map (fun ω ↦ A ω p.1.1 p.1.2) ≪ (volume : Measure ℝ) := fun p ↦ by
    simpa [show (fun ω : Ω ↦ A ω p.1.1 p.1.2) = fun ω ↦ ω (Sum.inl p) by ext ω; simp [A, p.2]]
      using h_ac (Sum.inl p)
  have h_ns : ∀ (f : Ω → ℝ), Measurable f → P.map f ≪ (volume : Measure ℝ) →
      ∀ x : ℝ, P {ω | f ω = x} = 0 := fun f hm hac x ↦ by
    have : NullSingletonClass (P.map f) := nullSingletonClass_map_of_absolutelyContinuous hac
    change P (f ⁻¹' {x}) = 0; rw [← Measure.map_apply hm (measurableSet_singleton x)]
    exact measure_singleton x
  have hae_box : ∀ᵐ ω ∂P, ∀ e : Idx, ω e ∈ Set.Icc (lo e) (hi e) := by
    rw [ae_all_iff]; intro e; rw [ae_iff]
    rw [show {ω : Ω | ¬ω e ∈ Set.Icc (lo e) (hi e)} =
        Function.eval e ⁻¹' (Set.Icc (lo e) (hi e))ᶜ from rfl,
      (measurePreserving_eval μ e).measure_preimage measurableSet_Icc.compl.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have hae_posdef : ∀ᵐ ω ∂P, (A ω).PosDef := by
    filter_upwards [hae_box] with ω hω
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simpa [Matrix.IsHermitian] using (hSymm ω).eq) fun x hx ↦ ?_
    have h00 := hω (Sum.inl ⟨(0, 0), le_rfl⟩)
    have h11 := hω (Sum.inl ⟨(1, 1), le_rfl⟩)
    have h01 := hω (Sum.inl ⟨(0, 1), by decide⟩)
    simp only [lo, hi, Sum.elim_inl, ite_true, Fin.reduceEq, ite_false,
      Set.mem_Icc] at h00 h11 h01
    have hx_ne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hdot : star x ⬝ᵥ (A ω *ᵥ x) =
        A ω 0 0 * x 0 ^ 2 + 2 * A ω 0 1 * x 0 * x 1 + A ω 1 1 * x 1 ^ 2 := by
      have hA10 : A ω 1 0 = A ω 0 1 := (hSymm ω).apply 1 0
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hA10]; ring
    rw [hdot, show A ω 0 0 = ω (Sum.inl ⟨(0, 0), le_rfl⟩) by simp [A],
      show A ω 1 1 = ω (Sum.inl ⟨(1, 1), le_rfl⟩) by simp [A],
      show A ω 0 1 = ω (Sum.inl ⟨(0, 1), by decide⟩) by simp [A, show (0 : Fin 2) ≤ 1 by decide]]
    set b := ω (Sum.inl ⟨(0, 1), by decide⟩)
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [h01.1, h01.2]
    have hq1 : 0 ≤ (x 0 + b * x 1) ^ 2 := sq_nonneg _
    have hq2 : 0 ≤ (1 - b ^ 2) * x 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h00.1 (sq_nonneg (x 0)),
      mul_le_mul_of_nonneg_right h11.1 (sq_nonneg (x 1)),
      show (x 0 + b * x 1) ^ 2 + (1 - b ^ 2) * x 1 ^ 2 + x 0 ^ 2 + x 1 ^ 2 =
        2 * x 0 ^ 2 + 2 * b * x 0 * x 1 + 2 * x 1 ^ 2 by ring]
  exact ⟨Ω, inferInstance, P, hP_prob, A, C, hSymm, hae_posdef,
    fun p ↦ ⟨hA_meas p, hA_ac p⟩, fun i ↦ ⟨hC_meas i, h_ac (Sum.inr i)⟩, hindep,
    fun lam hlam ↦ conditions_hold_as le_rfl hSymm hA_meas hC_meas hindep
      (fun p ↦ h_ns _ (hA_meas p) (hA_ac p))
      (fun i ↦ h_ns _ (hC_meas i) (h_ac (Sum.inr i))) lam hlam⟩

end ResolventIndependence

end Papers.arxiv_2211_09515
