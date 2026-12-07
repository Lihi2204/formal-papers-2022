module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v2),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2204_07329.Defs
public import Papers.arxiv_2204_07329.Preliminaries
public import Papers.arxiv_2204_07329.QuadraticCVaR
import Mathlib.Analysis.Matrix.Order

/-!
# Worst-Case CVaR for Stacked i.i.d. Disturbance Sequences

Formalization of Lemma 2.4 (`lem:aug`) of Masako Kishida, *"Risk-Aware Stability, Ultimate
Boundedness, and Positive Invariance"* (`arXiv:2204.07329v2`), establishing the Kronecker-product
covariance representation for stacked uncorrelated zero-mean random vectors and the exact
worst-case CVaR formula
`\sup_{P \in \mathcal{P}_{\mathrm{aug}}} P\text{-CVaR}_\varepsilon[\|A\bar{\xi}\|^2] =`
`\varepsilon^{-1}\mathrm{Tr}((I_m \otimes \Sigma) A^\top A)`,
together with prefix/suffix projection lemmas for `IidAmbiguitySet`.

## Main declarations

- `Papers.arxiv_2204_07329.flattenVec_unflattenVec` and
  `Papers.arxiv_2204_07329.unflattenVec_flattenVec`: Mutual inverse identities between tuple and
  stacked representations of `m` vectors in `\mathbb{R}^n`.
- `Papers.arxiv_2204_07329.worstCaseCVaR_iid_quadratic_eq`: Exact worst-case CVaR of
  `\|A\bar{\xi}\|^2` over `IidAmbiguitySet m Sigma` (`Lemma 2.4`, `lem:aug`).
- `Papers.arxiv_2204_07329.map_init_mem_iidAmbiguitySet` and
  `Papers.arxiv_2204_07329.map_last_mem_momentAmbiguitySet`: Prefix and final-step marginal
  membership lemmas used in inductive positive invariance proofs.

## Source correspondence

- Lemma 2.4 (`root2.tex:195-213`, `lem:aug`): `worstCaseCVaR_iid_quadratic_eq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

open MeasureTheory
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

section Helpers

private theorem toEuclideanLin_coord {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) (i : ι₁) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι₂, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private def flattenVecFin {m n : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m * n)) :=
  WithLp.toLp 2 (fun idx ↦
    (ξ (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2)

private def unflattenVecFin {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m * n))) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun s ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (finProdFinEquiv (s, i)))

private theorem flattenVecFin_unflattenVecFin {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m * n))) :
    flattenVecFin (unflattenVecFin z) = z := by
  ext idx
  have h := finProdFinEquiv.apply_symm_apply idx
  simp only [flattenVecFin, unflattenVecFin, WithLp.ofLp_toLp]
  exact congrArg z.ofLp h

private theorem continuous_flattenVecFin {m n : ℕ} :
    Continuous (@flattenVecFin m n) := by
  let e_mn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m * n) ↦ ℝ)
  let e_n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have heq : (@flattenVecFin m n) = fun ξ ↦ e_mn.symm (fun idx ↦
      e_n (ξ (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2) := by
    ext ξ idx
    simp [flattenVecFin, e_mn, e_n]
  rw [heq]
  refine e_mn.symm.continuous.comp (continuous_pi fun idx ↦ ?_)
  exact (continuous_apply (finProdFinEquiv.symm idx).2).comp
    (e_n.continuous.comp (continuous_apply (finProdFinEquiv.symm idx).1))

private theorem measurable_flattenVecFin {m n : ℕ} :
    Measurable (@flattenVecFin m n) :=
  continuous_flattenVecFin.measurable

private theorem continuous_unflattenVecFin {m n : ℕ} :
    Continuous (@unflattenVecFin m n) := by
  let e_mn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m * n) ↦ ℝ)
  let e_n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have heq : (@unflattenVecFin m n) = fun z s ↦
      e_n.symm (fun i ↦ e_mn z (finProdFinEquiv (s, i))) := by
    ext z s i
    simp [unflattenVecFin, e_mn, e_n]
  rw [heq]
  refine continuous_pi fun s ↦ e_n.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_apply (finProdFinEquiv (s, i))).comp e_mn.continuous

private theorem measurable_unflattenVecFin {m n : ℕ} :
    Measurable (@unflattenVecFin m n) :=
  continuous_unflattenVecFin.measurable

private def kronCovFin {m n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma)

private theorem kronCovFin_posSemidef {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef) :
    (kronCovFin (m := m) Sigma).PosSemidef := by
  rw [kronCovFin, Matrix.reindex_apply]
  exact ((Matrix.PosSemidef.one (n := Fin m) (R := ℝ)).kronecker hSigma).submatrix
    finProdFinEquiv.symm

private theorem isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} [IsProbabilityMeasure P] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem integrable_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ}
    (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := by
  classical
  have h : ∀ S : Finset ι, Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
          ext x
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hf a).add ih
  exact h Finset.univ

private theorem map_flattenVecFin_mem_momentAmbiguitySet {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} {P : Measure (Fin m → EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ IidAmbiguitySet m Sigma) :
    P.map flattenVecFin ∈ MomentAmbiguitySet 0 (kronCovFin (m := m) Sigma) := by
  rw [mem_iidAmbiguitySet_iff] at hP
  obtain ⟨hprob, hsq, hmean, hcov⟩ := hP
  rw [mem_momentAmbiguitySet_iff]
  have hmeas : Measurable (@flattenVecFin m n) := measurable_flattenVecFin
  have haemeas : AEMeasurable (@flattenVecFin m n) P := hmeas.aemeasurable
  refine ⟨isProbabilityMeasure_map_of_measurable hmeas, ?_, ?_, ?_⟩
  · rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) haemeas]
    have hnorm_sum : ((fun z : EuclideanSpace ℝ (Fin (m * n)) ↦ ‖z‖ ^ 2) ∘ flattenVecFin) =
        fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ ∑ s : Fin m, ‖ξ s‖ ^ 2 := by
      ext ξ
      simp only [Function.comp_apply]
      rw [EuclideanSpace.norm_sq_eq]
      have hreidx : ∑ idx : Fin (m * n), ‖(flattenVecFin ξ).ofLp idx‖ ^ 2 =
          ∑ p : Fin m × Fin n, ‖(ξ p.1).ofLp p.2‖ ^ 2 :=
        Equiv.sum_comp (e := finProdFinEquiv.symm)
          (g := fun p : Fin m × Fin n ↦ ‖(ξ p.1).ofLp p.2‖ ^ 2)
      rw [hreidx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hnorm_sum]
    exact integrable_sum_univ hsq
  · intro idx
    have hm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦ z.ofLp idx) (P.map flattenVecFin) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    simp only [flattenVecFin, WithLp.ofLp_toLp, PiLp.zero_apply]
    exact hmean (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  · intro idx₁ idx₂
    have hm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦
          (z.ofLp idx₁ - (0 : EuclideanSpace ℝ (Fin (m * n))).ofLp idx₁) *
            (z.ofLp idx₂ - (0 : EuclideanSpace ℝ (Fin (m * n))).ofLp idx₂))
        (P.map flattenVecFin) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    simp only [PiLp.zero_apply, sub_zero, flattenVecFin, WithLp.ofLp_toLp, kronCovFin,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    exact hcov (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
      (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2

private theorem map_unflattenVecFin_mem_iidAmbiguitySet {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin (m * n)))}
    (hQ : Q ∈ MomentAmbiguitySet 0 (kronCovFin (m := m) Sigma)) :
    Q.map unflattenVecFin ∈ IidAmbiguitySet m Sigma := by
  rw [mem_momentAmbiguitySet_iff] at hQ
  obtain ⟨hprob, hsq, hmean, hcov⟩ := hQ
  rw [mem_iidAmbiguitySet_iff]
  have hmeas : Measurable (@unflattenVecFin m n) := measurable_unflattenVecFin
  have haemeas : AEMeasurable (@unflattenVecFin m n) Q := hmeas.aemeasurable
  refine ⟨isProbabilityMeasure_map_of_measurable hmeas, ?_, ?_, ?_⟩
  · intro s
    have hm : AEStronglyMeasurable
        (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ ‖ξ s‖ ^ 2) (Q.map unflattenVecFin) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integrable_map_measure hm haemeas]
    have hle : ∀ z : EuclideanSpace ℝ (Fin (m * n)),
        ‖((fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ ‖ξ s‖ ^ 2) ∘ unflattenVecFin) z‖ ≤
          ‖z‖ ^ 2 := by
      intro z
      simp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hreidx : ∑ idx : Fin (m * n), ‖z.ofLp idx‖ ^ 2 =
          ∑ p : Fin m × Fin n, ‖z.ofLp (finProdFinEquiv p)‖ ^ 2 :=
        (Equiv.sum_comp (e := finProdFinEquiv)
          (g := fun idx : Fin (m * n) ↦ ‖z.ofLp idx‖ ^ 2)).symm
      rw [hreidx, Fintype.sum_prod_type]
      have hnonneg : ∀ s' ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ ∑ i : Fin n, ‖z.ofLp (finProdFinEquiv (s', i))‖ ^ 2 := fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hterm := Finset.single_le_sum hnonneg (Finset.mem_univ s)
      simpa [unflattenVecFin] using hterm
    exact hsq.mono' (hm.comp_aemeasurable haemeas) (Filter.Eventually.of_forall hle)
  · intro s i
    have hm : AEStronglyMeasurable
        (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ (ξ s).ofLp i) (Q.map unflattenVecFin) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    simpa [unflattenVecFin] using hmean (finProdFinEquiv (s, i))
  · intro s₁ s₂ i j
    have hm : AEStronglyMeasurable
        (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ (ξ s₁).ofLp i * (ξ s₂).ofLp j)
        (Q.map unflattenVecFin) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    have h := hcov (finProdFinEquiv (s₁, i)) (finProdFinEquiv (s₂, j))
    simp only [PiLp.zero_apply, sub_zero, kronCovFin, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul] at h
    simpa [unflattenVecFin] using h

private theorem toEuclideanLin_flattenVec_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m × Fin n) ℝ)
    (ξ : Fin m → EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (flattenVec ξ) =
      (A.submatrix id finProdFinEquiv.symm).toEuclideanLin (flattenVecFin ξ) := by
  ext i
  rw [toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [flattenVec_apply, Matrix.submatrix_apply, id_eq, flattenVecFin, WithLp.ofLp_toLp]
  exact (Equiv.sum_comp (e := finProdFinEquiv.symm)
    (g := fun p : Fin m × Fin n ↦ A i p * (ξ p.1).ofLp p.2)).symm

private theorem kronCovFin_trace_submatrix_eq {l m n : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin l) (Fin m × Fin n) ℝ) :
    ((kronCovFin (m := m) Sigma) *
      (A.submatrix id finProdFinEquiv.symm)ᵀ *
      (A.submatrix id finProdFinEquiv.symm)).trace =
      (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma) * Aᵀ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kronCovFin,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  have houter := Equiv.sum_comp (e := finProdFinEquiv.symm)
    (g := fun p : Fin m × Fin n ↦
      ∑ j : Fin l, (∑ j₁ : Fin (m * n),
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma) p (finProdFinEquiv.symm j₁) *
          A j (finProdFinEquiv.symm j₁)) *
        A j p)
  rw [houter]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine congrArg (· * A j p₁) ?_
  exact Equiv.sum_comp (e := finProdFinEquiv.symm)
    (g := fun p₂ : Fin m × Fin n ↦
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma) p₁ p₂ * A j p₂)

end Helpers

public section

/-- `flattenVec` is a left inverse of `unflattenVec`. -/
@[simp, grind =]
theorem flattenVec_unflattenVec {m n : ℕ} (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    flattenVec (unflattenVec z) = z := by
  ext p
  simp

/-- `unflattenVec` is a left inverse of `flattenVec`. -/
@[simp, grind =]
theorem unflattenVec_flattenVec {m n : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin n)) :
    unflattenVec (flattenVec ξ) = ξ := by
  ext s i
  simp

/-- Nonemptiness of `IidAmbiguitySet m Sigma` for any positive semidefinite `Sigma`. -/
theorem iidAmbiguitySet_nonempty {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef) :
    (IidAmbiguitySet m Sigma).Nonempty := by
  obtain ⟨Q, hQ⟩ := momentAmbiguitySet_nonempty (kronCovFin_posSemidef (m := m) hSigma)
  exact ⟨Q.map unflattenVecFin, map_unflattenVecFin_mem_iidAmbiguitySet hQ⟩

/-- **Lemma 2.4 (`lem:aug`)**: Worst-case CVaR of a quadratic form `\|A\bar{\xi}\|^2` over
`IidAmbiguitySet m Sigma` equals
`\varepsilon^{-1} \mathrm{Tr}((I_m \otimes \Sigma) A^\top A)`. -/
theorem worstCaseCVaR_iid_quadratic_eq {l m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (A : Matrix (Fin l) (Fin m × Fin n) ℝ) :
    worstCaseCVaR (IidAmbiguitySet m Sigma) ε (fun ξ ↦ ‖A.toEuclideanLin (flattenVec ξ)‖ ^ 2) =
      ε⁻¹ * (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma) * Aᵀ * A).trace := by
  let A' : Matrix (Fin l) (Fin (m * n)) ℝ := A.submatrix id finProdFinEquiv.symm
  have hloss : (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ‖A.toEuclideanLin (flattenVec ξ)‖ ^ 2) =
      fun ξ ↦ ‖A'.toEuclideanLin (flattenVecFin ξ)‖ ^ 2 :=
    funext fun ξ ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (toEuclideanLin_flattenVec_eq A ξ)
  rw [hloss]
  have himg : ((fun P ↦ cvar P ε (fun ξ ↦ ‖A'.toEuclideanLin (flattenVecFin ξ)‖ ^ 2)) ''
      IidAmbiguitySet m Sigma) =
      ((fun Q ↦ cvar Q ε (fun z ↦ ‖A'.toEuclideanLin z‖ ^ 2)) ''
        MomentAmbiguitySet 0 (kronCovFin (m := m) Sigma)) := by
    ext y
    constructor
    · rintro ⟨P, hP, rfl⟩
      have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
      have hQ := map_flattenVecFin_mem_momentAmbiguitySet hP
      refine ⟨P.map flattenVecFin, hQ, ?_⟩
      dsimp only
      have hint := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ A' 0 0
      simp only [add_zero] at hint
      exact cvar_map measurable_flattenVecFin hint ε
    · rintro ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hP := map_unflattenVecFin_mem_iidAmbiguitySet hQ
      refine ⟨Q.map unflattenVecFin, hP, ?_⟩
      dsimp only
      have hint : Integrable (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦
          ‖A'.toEuclideanLin (flattenVecFin ξ)‖ ^ 2) (Q.map unflattenVecFin) := by
        have hcomp : (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦
            ‖A'.toEuclideanLin (flattenVecFin ξ)‖ ^ 2) =
            (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦ ‖A'.toEuclideanLin z‖ ^ 2) ∘
              flattenVecFin := rfl
        rw [hcomp]
        have haemeas : AEMeasurable (@flattenVecFin m n) (Q.map unflattenVecFin) :=
          (measurable_flattenVecFin (m := m) (n := n)).aemeasurable
        have hQ' : (Q.map unflattenVecFin).map flattenVecFin = Q := by
          rw [Measure.map_map measurable_flattenVecFin measurable_unflattenVecFin]
          have hid : (@flattenVecFin m n ∘ @unflattenVecFin m n) = id :=
            funext flattenVecFin_unflattenVecFin
          rw [hid, Measure.map_id]
        have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ A' 0 0
        simp only [add_zero] at hintQ
        rw [← hQ'] at hintQ
        exact (integrable_map_measure hintQ.aestronglyMeasurable haemeas).mp hintQ
      rw [cvar_map measurable_unflattenVecFin hint]
      exact congrArg (cvar Q ε) (funext fun z ↦ by simp [flattenVecFin_unflattenVecFin])
  rw [worstCaseCVaR_def, himg, ← worstCaseCVaR_def,
    worstCaseCVaR_zero_mean_quadratic_eq (kronCovFin_posSemidef (m := m) hSigma) hε A']
  exact congrArg (ε⁻¹ * ·) (kronCovFin_trace_submatrix_eq Sigma A)

/-- Integrability of a shifted quadratic loss `\|A\bar{\xi} + b\|^2` under any
`P ∈ IidAmbiguitySet m Sigma`. -/
theorem integrable_iid_shifted_quadratic {l m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {P : Measure (Fin m → EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ IidAmbiguitySet m Sigma)
    (A : Matrix (Fin l) (Fin m × Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin l)) :
    Integrable (fun ξ ↦ ‖A.toEuclideanLin (flattenVec ξ) + b‖ ^ 2) P := by
  let A' : Matrix (Fin l) (Fin (m * n)) ℝ := A.submatrix id finProdFinEquiv.symm
  have hloss : (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ‖A.toEuclideanLin (flattenVec ξ) + b‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦ ‖A'.toEuclideanLin z + b‖ ^ 2) ∘
        flattenVecFin :=
    funext fun ξ ↦ by simp [A', toEuclideanLin_flattenVec_eq A ξ]
  rw [hloss]
  have hQ := map_flattenVecFin_mem_momentAmbiguitySet hP
  have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ A' b 0
  simp only [add_zero] at hintQ
  exact (integrable_map_measure hintQ.aestronglyMeasurable
    (measurable_flattenVecFin (m := m) (n := n)).aemeasurable).mp hintQ

/-- Upper bound on `cvar P ε` of a shifted quadratic loss `\|A\bar{\xi} + b\|^2` for any
`P ∈ IidAmbiguitySet m Sigma` (combining `Lemma 2.3` and `Lemma 2.4`). -/
theorem cvar_iid_shifted_quadratic_le {l m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {P : Measure (Fin m → EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ IidAmbiguitySet m Sigma)
    (A : Matrix (Fin l) (Fin m × Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin l)) :
    cvar P ε (fun ξ ↦ ‖A.toEuclideanLin (flattenVec ξ) + b‖ ^ 2) ≤
      ε⁻¹ * ((((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Sigma) * Aᵀ * A).trace + ‖b‖ ^ 2) := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  let A' : Matrix (Fin l) (Fin (m * n)) ℝ := A.submatrix id finProdFinEquiv.symm
  have hloss : (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ‖A.toEuclideanLin (flattenVec ξ) + b‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦ ‖A'.toEuclideanLin z + b‖ ^ 2) ∘
        flattenVecFin :=
    funext fun ξ ↦ by simp [A', toEuclideanLin_flattenVec_eq A ξ]
  have hQ := map_flattenVecFin_mem_momentAmbiguitySet hP
  have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ A' b 0
  simp only [add_zero] at hintQ
  rw [hloss, ← cvar_map measurable_flattenVecFin hintQ ε]
  have hb := (worstCaseCVaR_zero_mean_quadratic_bounds
    (kronCovFin_posSemidef (m := m) hSigma) hε A' b 0).2
  simp only [add_zero, zero_add] at hb
  have hbdd : BddAbove
      ((fun Q ↦ cvar Q ε (fun z ↦ ‖A'.toEuclideanLin z + b‖ ^ 2)) ''
        MomentAmbiguitySet 0 (kronCovFin (m := m) Sigma)) := by
    refine ⟨ε⁻¹ * (((kronCovFin (m := m) Sigma) * A'ᵀ * A').trace + ‖b‖ ^ 2), ?_⟩
    rintro _ ⟨Q, hQ', rfl⟩
    have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ').1
    have hintQ' := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ' A' b 0
    simp only [add_zero] at hintQ'
    have hobj := cvar_le_obj hintQ' hε 0
    have hmax : (fun z : EuclideanSpace ℝ (Fin (m * n)) ↦
        max (‖A'.toEuclideanLin z + b‖ ^ 2 - 0) 0) =
        fun z ↦ ‖A'.toEuclideanLin z + b‖ ^ 2 := by
      ext z; simp
    rw [hmax, zero_add] at hobj
    have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ' A' b 0
    simp only [add_zero] at hexp
    rw [hexp] at hobj
    exact hobj
  have hle := (le_worstCaseCVaR hQ ε (fun z ↦ ‖A'.toEuclideanLin z + b‖ ^ 2) hbdd).trans
    (by simpa [add_zero] using hb)
  simpa only [A', kronCovFin_trace_submatrix_eq Sigma A] using hle

/-- Prefix projection of a `(k + 1)`-step i.i.d. ambiguity measure lies in
`IidAmbiguitySet k Sigma`. -/
theorem map_init_mem_iidAmbiguitySet {k n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {P : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ IidAmbiguitySet (k + 1) Sigma) :
    P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ fun s : Fin k ↦ w s.castSucc) ∈
      IidAmbiguitySet k Sigma := by
  rw [mem_iidAmbiguitySet_iff] at hP ⊢
  obtain ⟨hprob, hsq, hmean, hcov⟩ := hP
  have hmeas : Measurable
      (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ fun s : Fin k ↦ w s.castSucc) :=
    (continuous_pi fun s : Fin k ↦ continuous_apply s.castSucc).measurable
  have haemeas : AEMeasurable
      (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ fun s : Fin k ↦ w s.castSucc) P :=
    hmeas.aemeasurable
  refine ⟨isProbabilityMeasure_map_of_measurable hmeas, ?_, ?_, ?_⟩
  · intro s
    have hm : AEStronglyMeasurable
        (fun ξ : Fin k → EuclideanSpace ℝ (Fin n) ↦ ‖ξ s‖ ^ 2)
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦
          fun s : Fin k ↦ w s.castSucc)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integrable_map_measure hm haemeas]
    exact hsq s.castSucc
  · intro s i
    have hm : AEStronglyMeasurable
        (fun ξ : Fin k → EuclideanSpace ℝ (Fin n) ↦ (ξ s).ofLp i)
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦
          fun s : Fin k ↦ w s.castSucc)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    exact hmean s.castSucc i
  · intro s₁ s₂ i j
    have hm : AEStronglyMeasurable
        (fun ξ : Fin k → EuclideanSpace ℝ (Fin n) ↦ (ξ s₁).ofLp i * (ξ s₂).ofLp j)
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦
          fun s : Fin k ↦ w s.castSucc)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    have h := hcov s₁.castSucc s₂.castSucc i j
    simpa [Fin.castSucc_inj] using h

/-- Final-coordinate marginal of a `(k + 1)`-step i.i.d. ambiguity measure lies in
`MomentAmbiguitySet 0 Sigma`. -/
theorem map_last_mem_momentAmbiguitySet {k n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {P : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ IidAmbiguitySet (k + 1) Sigma) :
    P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k)) ∈
      MomentAmbiguitySet 0 Sigma := by
  rw [mem_iidAmbiguitySet_iff] at hP
  obtain ⟨hprob, hsq, hmean, hcov⟩ := hP
  rw [mem_momentAmbiguitySet_iff]
  have hmeas : Measurable
      (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k)) :=
    measurable_pi_apply (Fin.last k)
  have haemeas : AEMeasurable
      (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k)) P :=
    hmeas.aemeasurable
  refine ⟨isProbabilityMeasure_map_of_measurable hmeas, ?_, ?_, ?_⟩
  · have hm : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integrable_map_measure hm haemeas]
    exact hsq (Fin.last k)
  · intro i
    have hm : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i)
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    simpa using hmean (Fin.last k) i
  · intro i j
    have hm : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (ξ.ofLp i - (0 : EuclideanSpace ℝ (Fin n)).ofLp i) *
            (ξ.ofLp j - (0 : EuclideanSpace ℝ (Fin n)).ofLp j))
        (P.map (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ w (Fin.last k))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map haemeas hm]
    have h := hcov (Fin.last k) (Fin.last k) i j
    simpa using h

end

end Papers.arxiv_2204_07329
