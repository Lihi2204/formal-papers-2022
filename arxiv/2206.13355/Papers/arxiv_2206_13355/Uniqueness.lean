module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Sang T. Truong, Jeffrey
   Uhlmann, "A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint
   for Recommendation System", arXiv:2206.13355 (v1), https://arxiv.org/abs/2206.13355v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2206_13355.Algorithm

/-!
# Uniqueness and Unit Consistency of LLI and TCA

Formalization of the main theoretical guarantees in Section 3.3.1 and Section 3.3.2 of
`arXiv:2206.13355v1`:

1. **Theorem 1 (`main.tex:212–218`)**: Existence and uniqueness of the LLI-normalized
   tensor `A'` for any tensor `A` with strictly positive observed entries, together with
   gauge-kernel characterization and invariance under Hadamard multiplication `Z_k ⊙ T_k`.
2. **Theorem 2 (`main.tex:240–243`)**: Uniqueness of `TCA(A, k)` for `0 < k` (`k`-dimensional
   subtensors with `k ≥ 1` free modes) whenever `A` is fully supported, proved via
   an exact parity-balanced involution on the `2^D` hypercube corners around each unobserved
   entry.
3. **Theorem 3 (`main.tex:293–296`)**: Unit consistency `Z *_k TCA(A, k) = TCA(Z *_k A, k)`
   and LLI scaling invariance `LLI(Z *_k A, k) = LLI(A, k)` for any strictly positive subtensor
   scaling vector `Z`.

## Main declarations

- `lliSolution_unique_tensor`, `exists_lliSolution`, `existsUnique_lliSolution_tensor`:
  existence and uniqueness of `A'` across all LLI solutions `(A', Z)`.
- `lliSolution_hadamard_kernel`, `isKernelScaling_div_of_isLLISolution`: gauge invariance under
  Hadamard products with `IsKernelScaling` and ratio characterization.
- `lliTensor`, `lliScaling`, `tca`, `mca`: canonical LLI and TCA/MCA operators.
- `tcaOfScaling_unique_of_isFullySupported`, `tca_eq_tcaOfScaling_of_isFullySupported`:
  uniqueness of `TCA(A, k)` for fully supported tensors (`0 < k`).
- `tcaOfScaling_unit_consistent`, `lliTensor_latentScale`, `tca_unit_consistent`:
  unit consistency equivariance and LLI scaling invariance.
- `uniqueness_and_unit_consistency_nonvacuous`, `tcaOfScaling_not_unique_without_fullSupport`,
  `tcaOfScaling_not_unique_at_k_zero`, `tca_unit_consistent_unguarded_false`,
  `tca_unit_consistent_at_k_zero_false`:
  non-vacuity witness for Theorems 1–3 and sharpness counterexamples without full support or at
  `k = 0`.

## Source correspondence

- `lliSolution_unique_tensor`, `exists_lliSolution`, `existsUnique_lliSolution_tensor`,
  `lliSolution_hadamard_kernel`, `isKernelScaling_div_of_isLLISolution`:
  `main.tex` Section 3.3.1, Theorem 1 (`main.tex:212–218`).
- `tcaOfScaling_unique_of_isFullySupported`, `tca_eq_tcaOfScaling_of_isFullySupported`,
  `tcaOfScaling_not_unique_without_fullSupport`, `tcaOfScaling_not_unique_at_k_zero`:
  `main.tex` Section 3.3.1, Theorem 2 (`main.tex:240–243`) and remark at `main.tex:231`.
- `tcaOfScaling_unit_consistent`, `lliTensor_latentScale`, `tca_unit_consistent`,
  `tca_unit_consistent_unguarded_false`, `tca_unit_consistent_at_k_zero_false`:
  `main.tex` Section 3.3.2, Theorem 3 (`main.tex:293–296`).

## Source notes

None in this module; the parity argument in `tcaOfScaling_unique_of_isFullySupported` retains
all `2^D - 1` observed corners (including `i + s`) and therefore holds for both even and odd `D`
whenever `0 < k` (`k`-dimensional subtensors with `k ≥ 1` free modes).
-/

namespace Papers.arxiv_2206_13355

public section

private theorem sum_subtensorObsIndices_log_eq_zero {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (hsol : IsLLISolution A k A' Z)
    (p : SubtensorIdx I k) :
    ∑ i ∈ subtensorObsIndices A p, Real.log (A' i) = 0 := by
  have hobs_eq : obsIndices A' = obsIndices A := hsol.obsIndices_eq
  have hprod : ∏ i ∈ subtensorObsIndices A p, A' i = 1 := hsol.subtensor_prod_eq_one p
  have hne0 : ∀ i ∈ subtensorObsIndices A p, A' i ≠ 0 := by
    intro i hi
    have hiA : i ∈ obsIndices A := (mem_subtensorObsIndices.mp hi).1
    rw [← hobs_eq] at hiA
    exact mem_obsIndices.mp hiA
  calc
    (∑ i ∈ subtensorObsIndices A p, Real.log (A' i))
      = Real.log (∏ i ∈ subtensorObsIndices A p, A' i) := (Real.log_prod hne0).symm
    _ = 0 := by simp [hprod]

private theorem log_entry_eq_logLatentShift {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (hsol : IsLLISolution A k A' Z)
    {i : (d : Fin D) → Fin (I d)} (hi : i ∈ obsIndices A) :
    Real.log (A' i) = logLatentShift (fun p ↦ Real.log (Z p)) (fun j ↦ Real.log (A j)) i := by
  have hposA : 0 < A i := hA.pos_of_ne_zero (mem_obsIndices.mp hi)
  have hposZ : ∀ p ∈ containingSubtensors k i, 0 < Z p := fun p _ ↦ hsol.scale_pos p
  rw [hsol.eq_latentScale, latentScale_apply, logLatentShift_apply,
    Real.log_mul (Finset.prod_pos hposZ).ne' hposA.ne',
    Real.log_prod (fun p hp ↦ (hposZ p hp).ne'), add_comm]

/-- **Theorem 1 (`main.tex:212–218`, Uniqueness of `A'`)**: Any two LLI solutions
`(A₁', Z₁)` and `(A₂', Z₂)` for `(A, k)` produce the exact same normalized tensor `A₁' = A₂'`. -/
theorem lliSolution_unique_tensor {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ}
    {A₁' A₂' : RTensor I} {Z₁ Z₂ : SubtensorIdx I k → ℝ}
    (h₁ : IsLLISolution A k A₁' Z₁) (h₂ : IsLLISolution A k A₂' Z₂) :
    A₁' = A₂' := by
  classical
  let δ : SubtensorIdx I k → ℝ := fun p ↦ Real.log (Z₁ p) - Real.log (Z₂ p)
  have hsub_sum : ∀ p : SubtensorIdx I k,
      ∑ i ∈ subtensorObsIndices A p, ∑ q ∈ containingSubtensors k i, δ q = 0 := by
    intro p
    have h1p := sum_subtensorObsIndices_log_eq_zero h₁ p
    have h2p := sum_subtensorObsIndices_log_eq_zero h₂ p
    have hdiff : ∑ i ∈ subtensorObsIndices A p, (Real.log (A₁' i) - Real.log (A₂' i)) = 0 := by
      rw [Finset.sum_sub_distrib, h1p, h2p, sub_self]
    refine Eq.trans ?_ hdiff
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiobs : i ∈ obsIndices A := (mem_subtensorObsIndices.mp hi).1
    rw [log_entry_eq_logLatentShift hA h₁ hiobs, log_entry_eq_logLatentShift hA h₂ hiobs,
      logLatentShift_apply, logLatentShift_apply]
    have hsub_inner :
        (∑ q ∈ containingSubtensors k i, Real.log (Z₁ q)) -
          (∑ q ∈ containingSubtensors k i, Real.log (Z₂ q)) =
        ∑ q ∈ containingSubtensors k i, δ q :=
      (Finset.sum_sub_distrib _ _).symm
    linarith
  have henergy : ∑ i ∈ obsIndices A, (∑ p ∈ containingSubtensors k i, δ p) ^ 2 = 0 := by
    have h0 : ∑ p : SubtensorIdx I k,
        δ p * ∑ i ∈ subtensorObsIndices A p, ∑ q ∈ containingSubtensors k i, δ q = 0 := by
      simp [hsub_sum]
    have hswap :
        (∑ p : SubtensorIdx I k,
          δ p * ∑ i ∈ subtensorObsIndices A p, ∑ q ∈ containingSubtensors k i, δ q) =
        ∑ i ∈ obsIndices A, (∑ p ∈ containingSubtensors k i, δ p) ^ 2 := by
      have hlhs :
          (∑ p : SubtensorIdx I k,
            δ p * ∑ i ∈ subtensorObsIndices A p, ∑ q ∈ containingSubtensors k i, δ q) =
          ∑ p : SubtensorIdx I k, ∑ i ∈ obsIndices A,
            if memSubtensor i p then δ p * ∑ q ∈ containingSubtensors k i, δ q else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        have hsub : subtensorObsIndices A p = (obsIndices A).filter fun i ↦ memSubtensor i p := by
          rw [subtensorObsIndices_def]
        rw [hsub, Finset.sum_filter]
      have hrhs :
          (∑ i ∈ obsIndices A, (∑ p ∈ containingSubtensors k i, δ p) ^ 2) =
          ∑ i ∈ obsIndices A, ∑ p : SubtensorIdx I k,
            if memSubtensor i p then δ p * ∑ q ∈ containingSubtensors k i, δ q else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        have hcont : containingSubtensors k i = Finset.univ.filter fun p ↦ memSubtensor i p := by
          rw [containingSubtensors_def]
        rw [hcont, Finset.sum_filter]
      rw [hlhs, hrhs, Finset.sum_comm]
    linarith
  have hshift_eq : ∀ i ∈ obsIndices A, ∑ p ∈ containingSubtensors k i, δ p = 0 := by
    have hnonneg : ∀ i ∈ obsIndices A, 0 ≤ (∑ p ∈ containingSubtensors k i, δ p) ^ 2 :=
      fun i _ ↦ sq_nonneg _
    intro i hi
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp henergy i hi
    exact sq_eq_zero_iff.mp hsq0
  ext i
  by_cases hi : i ∈ obsIndices A
  · have hsum_eq :
        (∑ p ∈ containingSubtensors k i, Real.log (Z₁ p)) =
          ∑ p ∈ containingSubtensors k i, Real.log (Z₂ p) := by
      have h0 := hshift_eq i hi
      dsimp [δ] at h0
      rw [Finset.sum_sub_distrib] at h0
      linarith
    have hi1 : i ∈ obsIndices A₁' := by rwa [h₁.obsIndices_eq]
    have hi2 : i ∈ obsIndices A₂' := by rwa [h₂.obsIndices_eq]
    have hpos1 : 0 < A₁' i := (h₁.isPosOnObs hA).pos_of_ne_zero (mem_obsIndices.mp hi1)
    have hpos2 : 0 < A₂' i := (h₂.isPosOnObs hA).pos_of_ne_zero (mem_obsIndices.mp hi2)
    have hlog1 := log_entry_eq_logLatentShift hA h₁ hi
    have hlog2 := log_entry_eq_logLatentShift hA h₂ hi
    rw [logLatentShift_apply] at hlog1 hlog2
    have hlog_eq : Real.log (A₁' i) = Real.log (A₂' i) := by linarith
    exact Real.log_injOn_pos hpos1 hpos2 hlog_eq
  · have hAi : A i = 0 := by simpa using hi
    rw [h₁.eq_latentScale, h₂.eq_latentScale, latentScale_apply, latentScale_apply, hAi]
    simp

/-- **Theorem 1 (`main.tex:212–218`, Existence)**: Every tensor `A` with strictly
positive observed entries admits an LLI solution `(A', Z_k)`. -/
theorem exists_lliSolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) :
    ∃ (A' : RTensor I) (Z : SubtensorIdx I k → ℝ), IsLLISolution A k A' Z := by
  classical
  let M : (SubtensorIdx I k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (obsIndices A) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ ∑ p ∈ containingSubtensors k i.1, z p
      map_add' := fun z₁ z₂ ↦ by
        ext i
        simp [Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext i
        simp [Finset.mul_sum] }
  let K : Submodule ℝ (EuclideanSpace ℝ (obsIndices A)) := LinearMap.range M
  let v : EuclideanSpace ℝ (obsIndices A) := WithLp.toLp 2 fun i ↦ -Real.log (A i.1)
  have hmem : K.starProjection v ∈ LinearMap.range M := Submodule.starProjection_apply_mem K v
  rcases hmem with ⟨z, hz⟩
  let Z : SubtensorIdx I k → ℝ := fun p ↦ Real.exp (z p)
  refine ⟨latentScale Z A, Z, ?_⟩
  rw [isLLISolution_iff]
  refine ⟨rfl, fun p ↦ Real.exp_pos _, fun p ↦ ?_⟩
  have horth : inner ℝ (v - K.starProjection v) (M (Pi.single p 1)) = 0 :=
    Submodule.starProjection_inner_eq_zero v (M (Pi.single p 1))
      (LinearMap.mem_range_self M (Pi.single p 1))
  rw [← hz] at horth
  have hinner :
      (∑ i : obsIndices A,
        (M (Pi.single p 1)).ofLp i * (v.ofLp i - (M z).ofLp i)) = 0 := by
    simpa [PiLp.inner_apply, real_inner_comm] using horth
  have hsum0 :
      ∑ i ∈ subtensorObsIndices A p,
        (Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q) = 0 := by
    have hattach :
        (∑ i : obsIndices A,
          (if memSubtensor i.1 p then (1 : ℝ) else 0) *
            (-Real.log (A i.1) - ∑ q ∈ containingSubtensors k i.1, z q)) = 0 := by
      refine Eq.trans ?_ hinner
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hMp : (M (Pi.single p 1)).ofLp i = if memSubtensor i.1 p then 1 else 0 := by
        dsimp [M]
        rw [Finset.sum_pi_single']
        simp [mem_containingSubtensors]
      rw [hMp]
      rfl
    have hfilt :
        (∑ i ∈ obsIndices A,
          (if memSubtensor i p then (1 : ℝ) else 0) *
            (-Real.log (A i) - ∑ q ∈ containingSubtensors k i, z q)) = 0 := by
      have hatt2 := Finset.sum_attach (obsIndices A) (fun i ↦
        (if memSubtensor i p then (1 : ℝ) else 0) *
          (-Real.log (A i) - ∑ q ∈ containingSubtensors k i, z q))
      exact hatt2.symm.trans hattach
    have hsub : subtensorObsIndices A p = (obsIndices A).filter fun i ↦ memSubtensor i p := by
      rw [subtensorObsIndices_def]
    rw [hsub, Finset.sum_filter]
    have hneg :
        (∑ i ∈ obsIndices A,
          if memSubtensor i p then
            -(Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q)
          else 0) = 0 := by
      refine Eq.trans ?_ hfilt
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have hneg2 :
        (∑ i ∈ obsIndices A,
          if memSubtensor i p then Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q else 0) =
          0 := by
      have hcongr :
          (∑ i ∈ obsIndices A,
            -(if memSubtensor i p then
              -(Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q)
            else 0)) =
          ∑ i ∈ obsIndices A,
            if memSubtensor i p then
              Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q
            else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [Finset.sum_neg_distrib] at hcongr
      linarith
    exact hneg2
  calc
    ∏ i ∈ subtensorObsIndices A p, latentScale Z A i
      = ∏ i ∈ subtensorObsIndices A p,
          Real.exp (logLatentShift z (fun j ↦ Real.log (A j)) i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          exact (exp_logLatentShift_eq_latentScale hA z (mem_subtensorObsIndices.mp hi).1).symm
    _ = Real.exp (∑ i ∈ subtensorObsIndices A p,
          (Real.log (A i) + ∑ q ∈ containingSubtensors k i, z q)) := by
          rw [← Real.exp_sum]
          simp only [logLatentShift_apply]
    _ = 1 := by simp [hsum0]

/-- **Theorem 1 (`main.tex:212–218`, Gauge Kernel Invariance)**: If `(A', Z_k)` is an
LLI solution and `T_k` satisfies `IsKernelScaling A k T_k`, then `(A', Z_k ⊙ T_k)` is also an
LLI solution. -/
theorem lliSolution_hadamard_kernel {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {k : ℕ} {A' : RTensor I} {Z T : SubtensorIdx I k → ℝ}
    (hsol : IsLLISolution A k A' Z) (hT : IsKernelScaling A k T) :
    IsLLISolution A k A' (fun p ↦ Z p * T p) := by
  rw [isKernelScaling_iff] at hT
  rw [isLLISolution_iff]
  refine ⟨?_, fun p ↦ mul_pos (hsol.scale_pos p) (hT.1 p), hsol.subtensor_prod_eq_one⟩
  ext i
  rw [hsol.eq_latentScale, latentScale_apply, latentScale_apply]
  by_cases hi : i ∈ obsIndices A
  · have hT1 : ∏ p ∈ containingSubtensors k i, T p = 1 := hT.2 i hi
    have hsplit : (∏ p ∈ containingSubtensors k i, Z p * T p) =
        (∏ p ∈ containingSubtensors k i, Z p) * (∏ p ∈ containingSubtensors k i, T p) :=
      Finset.prod_mul_distrib
    rw [hsplit, hT1, mul_one]
  · have hAi : A i = 0 := by simpa using hi
    simp [hAi]

/-- **Theorem 1 (`main.tex:212–218`, Existence and Uniqueness)**: For any tensor `A` with
strictly positive observed entries and any `k`, there exists a unique LLI-normalized tensor `A'`
realized by a positive latent vector `Z` and preserving `obsIndices A' = obsIndices A`. -/
theorem existsUnique_lliSolution_tensor {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) :
    ∃! A' : RTensor I,
      (∃ Z : SubtensorIdx I k → ℝ, IsLLISolution A k A' Z) ∧
        obsIndices A' = obsIndices A := by
  obtain ⟨A', Z, hsol⟩ := exists_lliSolution hA k
  refine ⟨A', ⟨⟨Z, hsol⟩, hsol.obsIndices_eq⟩, ?_⟩
  rintro A'' ⟨⟨Z'', hsol''⟩, -⟩
  exact lliSolution_unique_tensor hA hsol'' hsol

/-- **Theorem 1 (`main.tex:212–218`, Gauge Kernel Ratio)**: The coordinatewise ratio
`Z₂ / Z₁` of any two LLI scaling vectors for `(A, k)` belongs to the gauge kernel
`IsKernelScaling A k`. -/
theorem isKernelScaling_div_of_isLLISolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ}
    {A₁' A₂' : RTensor I} {Z₁ Z₂ : SubtensorIdx I k → ℝ}
    (h₁ : IsLLISolution A k A₁' Z₁) (h₂ : IsLLISolution A k A₂' Z₂) :
    IsKernelScaling A k (fun p ↦ Z₂ p / Z₁ p) := by
  rw [isKernelScaling_iff]
  refine ⟨fun p ↦ div_pos (h₂.scale_pos p) (h₁.scale_pos p), fun j hj ↦ ?_⟩
  have hA'eq : A₁' = A₂' := lliSolution_unique_tensor hA h₁ h₂
  have hj_eq : A₂' j = A₁' j := congrFun hA'eq.symm j
  rw [h₁.eq_latentScale, h₂.eq_latentScale, latentScale_apply, latentScale_apply] at hj_eq
  have hAj : A j ≠ 0 := mem_obsIndices.mp hj
  have hprod_eq :
      (∏ p ∈ containingSubtensors k j, Z₂ p) = ∏ p ∈ containingSubtensors k j, Z₁ p :=
    mul_right_cancel₀ hAj hj_eq
  have hprod_ne : (∏ p ∈ containingSubtensors k j, Z₁ p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ (h₁.scale_pos p).ne'
  calc
    (∏ p ∈ containingSubtensors k j, Z₂ p / Z₁ p)
      = (∏ p ∈ containingSubtensors k j, Z₂ p) / ∏ p ∈ containingSubtensors k j, Z₁ p :=
          Finset.prod_div_distrib (f := Z₂) (g := Z₁)
    _ = 1 := by rw [hprod_eq, div_self hprod_ne]

/-- Canonical LLI-normalized tensor `A' = LLI(A, k)` for `A` positive on observed entries. -/
noncomputable def lliTensor {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) : RTensor I :=
  (exists_lliSolution hA k).choose

/-- Canonical LLI scaling vector `Z_k` realizing `lliTensor hA k`. -/
noncomputable def lliScaling {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) : SubtensorIdx I k → ℝ :=
  (exists_lliSolution hA k).choose_spec.choose

theorem lliScaling_def {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) :
    lliScaling hA k = (exists_lliSolution hA k).choose_spec.choose := by
  rfl

theorem lliTensor_isLLISolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) :
    IsLLISolution A k (lliTensor hA k) (lliScaling hA k) :=
  (exists_lliSolution hA k).choose_spec.choose_spec

theorem lliTensor_eq_of_isLLISolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (hsol : IsLLISolution A k A' Z) :
    lliTensor hA k = A' :=
  lliSolution_unique_tensor hA (lliTensor_isLLISolution hA k) hsol

/-- Canonical completed tensor `TCA(A, k)` using `lliScaling hA k`. -/
noncomputable def tca {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) : RTensor I :=
  tcaOfScaling A k (lliScaling hA k)

theorem tca_def {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ) :
    tca hA k = tcaOfScaling A k (lliScaling hA k) := by
  rfl

/-- Canonical 2D matrix completion `MCA(A) ≡ TCA(A, 1)`. -/
noncomputable def mca {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A) : RTensor I :=
  tca hA 1

theorem mca_def {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A) :
    mca hA = tca hA 1 := by
  rfl

private def zeroCornersCount {D : ℕ} (Δ : Fin D → Bool) : ℕ :=
  by classical exact (Finset.univ.filter fun d ↦ Δ d = false).card

private theorem card_even_corners_eq_card_odd_corners {D : ℕ} {I : Fin D → ℕ}
    {k : ℕ} (hk : 0 < k)
    (i : (d : Fin D) → Fin (I d)) (s : Fin D → ℕ) (hs : ∀ d, (i d).1 + s d < I d)
    (p : SubtensorIdx I k) :
    (by classical exact (Finset.univ.filter fun Δ : Fin D → Bool ↦
        Even (zeroCornersCount Δ) ∧ memSubtensor (cornerIdx i s hs Δ) p).card) =
      (by classical exact (Finset.univ.filter fun Δ : Fin D → Bool ↦
        ¬ Even (zeroCornersCount Δ) ∧ memSubtensor (cornerIdx i s hs Δ) p).card) := by
  classical
  obtain ⟨d₀, hd₀_none⟩ := p.exists_coords_eq_none hk
  let flip : (Fin D → Bool) → (Fin D → Bool) := fun Δ ↦ Function.update Δ d₀ (!Δ d₀)
  have hflip_invol : ∀ Δ, flip (flip Δ) = Δ := by
    intro Δ
    ext d
    dsimp [flip]
    by_cases hd : d = d₀
    · subst hd; simp
    · simp [hd]
  have hflip_mem : ∀ Δ, memSubtensor (cornerIdx i s hs (flip Δ)) p ↔
      memSubtensor (cornerIdx i s hs Δ) p := by
    intro Δ
    simp only [memSubtensor_iff, cornerIdx_apply]
    constructor
    · intro h d v hpd
      have hne : d ≠ d₀ := fun hd ↦ by subst hd; rw [hd₀_none] at hpd; cases hpd
      have h1 := h d v hpd
      simpa [flip, hne] using h1
    · intro h d v hpd
      have hne : d ≠ d₀ := fun hd ↦ by subst hd; rw [hd₀_none] at hpd; cases hpd
      have h1 := h d v hpd
      simpa [flip, hne] using h1
  have hflip_even : ∀ Δ, Even (zeroCornersCount (flip Δ)) ↔ ¬ Even (zeroCornersCount Δ) := by
    intro Δ
    let S := Finset.univ.erase d₀
    have hdecomp : ∀ Γ : Fin D → Bool,
        zeroCornersCount Γ =
          (S.filter fun d ↦ Γ d = false).card + if Γ d₀ = false then 1 else 0 := by
      intro Γ
      dsimp [zeroCornersCount, S]
      have hsplit := Finset.card_filter_add_card_filter_not (fun d ↦ d = d₀)
        (s := Finset.univ.filter fun d ↦ Γ d = false)
      have h1 : ((Finset.univ.filter fun d ↦ Γ d = false).filter fun d ↦ d = d₀).card =
          if Γ d₀ = false then 1 else 0 := by
        by_cases hΓ : Γ d₀ = false
        · have heq : ((Finset.univ.filter fun d : Fin D ↦ Γ d = false).filter fun d ↦ d = d₀) =
              {d₀} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hΓ, h⟩⟩
          simp [hΓ, heq]
        · have heq : ((Finset.univ.filter fun d : Fin D ↦ Γ d = false).filter fun d ↦ d = d₀) =
              ∅ := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h1 h2
            exact hΓ (h2 ▸ h1)
          simp [hΓ, heq]
      have h2 : ((Finset.univ.filter fun d ↦ Γ d = false).filter fun d ↦ ¬ d = d₀) =
          ((Finset.univ.erase d₀).filter fun d ↦ Γ d = false) := by
        ext d
        simp [and_comm]
      rw [h1, h2, add_comm] at hsplit
      exact hsplit.symm
    have hsame_S : (S.filter fun d ↦ flip Δ d = false) = (S.filter fun d ↦ Δ d = false) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_erase, S]
      constructor
      · rintro ⟨⟨hne, huniv⟩, hval⟩
        refine ⟨⟨hne, huniv⟩, ?_⟩
        simpa [flip, hne] using hval
      · rintro ⟨⟨hne, huniv⟩, hval⟩
        refine ⟨⟨hne, huniv⟩, ?_⟩
        simpa [flip, hne] using hval
    have h0 := hdecomp Δ
    have h1 := hdecomp (flip Δ)
    rw [hsame_S] at h1
    have hflip_def : flip Δ = Function.update Δ d₀ (!Δ d₀) := rfl
    rw [hflip_def] at h1 ⊢
    cases hΔ0 : Δ d₀
    · simp only [hΔ0, Function.update_self, Bool.not_false, Bool.true_eq_false,
        ↓reduceIte, add_zero] at h0 h1 ⊢
      rw [h0, h1, Nat.even_add_one, not_not]
    · simp only [hΔ0, Function.update_self, Bool.not_true, ↓reduceIte,
        Bool.true_eq_false, add_zero] at h0 h1 ⊢
      rw [h0, h1, Nat.even_add_one]
  refine Finset.card_bij (fun Δ _ ↦ flip Δ) ?_ ?_ ?_
  · intro Δ hΔ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΔ ⊢
    exact ⟨fun h ↦ (hflip_even Δ).mp h hΔ.1, (hflip_mem Δ).mpr hΔ.2⟩
  · intro Δ₁ _ Δ₂ _ hEq
    calc
      Δ₁ = flip (flip Δ₁) := (hflip_invol Δ₁).symm
      _ = flip (flip Δ₂) := by rw [hEq]
      _ = Δ₂ := hflip_invol Δ₂
  · intro Δ hΔ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΔ ⊢
    refine ⟨flip Δ, ⟨?_, (hflip_mem Δ).mpr hΔ.2⟩, hflip_invol Δ⟩
    have hev := hflip_even Δ
    tauto

/-- **Theorem 2 (Uniqueness of Tensor Completion Algorithm)**: For `0 < k` (`k`-dimensional
subtensors with `k ≥ 1` free modes) and a fully supported tensor `A` with positive observed
entries, `tcaOfScaling A k Z` is uniquely determined independent of the choice of LLI scaling
vector `Z`. -/
theorem tcaOfScaling_unique_of_isFullySupported {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ} (hk : 0 < k)
    (hsupp : IsFullySupported A)
    {A₁' A₂' : RTensor I} {Z₁ Z₂ : SubtensorIdx I k → ℝ}
    (h₁ : IsLLISolution A k A₁' Z₁) (h₂ : IsLLISolution A k A₂' Z₂) :
    tcaOfScaling A k Z₁ = tcaOfScaling A k Z₂ := by
  classical
  rw [isFullySupported_iff] at hsupp
  let T : SubtensorIdx I k → ℝ := fun p ↦ Z₂ p / Z₁ p
  have hTobs : ∀ j ∈ obsIndices A, ∏ p ∈ containingSubtensors k j, T p = 1 :=
    (isKernelScaling_iff.mp (isKernelScaling_div_of_isLLISolution hA h₁ h₂)).2
  ext i
  by_cases hi : i ∈ obsIndices A
  · simp [tcaOfScaling_apply_of_mem_obsIndices, hi]
  · have hunobs : i ∈ unobsIndices A := not_mem_obsIndices_iff_mem_unobsIndices.mp hi
    obtain ⟨s, hs, hcorners⟩ := hsupp i hunobs
    let hs2 : ∀ d, (i d).1 + s d < I d := fun d ↦ (hs d).2
    let evenC : Finset (Fin D → Bool) := Finset.univ.filter fun Δ ↦ Even (zeroCornersCount Δ)
    let oddC : Finset (Fin D → Bool) := Finset.univ.filter fun Δ ↦ ¬ Even (zeroCornersCount Δ)
    have hbalance :
        (∏ Δ ∈ evenC, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) =
          ∏ Δ ∈ oddC, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p := by
      have hexp_sub : ∀ S : Finset (Fin D → Bool),
          (∏ Δ ∈ S, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) =
            ∏ p : SubtensorIdx I k,
              (T p) ^ (S.filter fun Δ ↦ memSubtensor (cornerIdx i s hs2 Δ) p).card := by
        intro S
        have h1 :
            (∏ Δ ∈ S, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) =
              ∏ Δ ∈ S, ∏ p : SubtensorIdx I k,
                if memSubtensor (cornerIdx i s hs2 Δ) p then T p else 1 := by
          refine Finset.prod_congr rfl fun Δ _ ↦ ?_
          rw [containingSubtensors_def, Finset.prod_filter]
        rw [h1, Finset.prod_comm]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [hexp_sub evenC, hexp_sub oddC]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hcard_eq := card_even_corners_eq_card_odd_corners hk i s hs2 p
      have hfev : (evenC.filter fun Δ ↦ memSubtensor (cornerIdx i s hs2 Δ) p) =
          Finset.univ.filter fun Δ ↦
            Even (zeroCornersCount Δ) ∧ memSubtensor (cornerIdx i s hs2 Δ) p := by
        ext Δ
        simp only [evenC, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfodd : (oddC.filter fun Δ ↦ memSubtensor (cornerIdx i s hs2 Δ) p) =
          Finset.univ.filter fun Δ ↦
            ¬ Even (zeroCornersCount Δ) ∧ memSubtensor (cornerIdx i s hs2 Δ) p := by
        ext Δ
        simp only [oddC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfev, hfodd, hcard_eq]
    have hT_corner_i : ∏ p ∈ containingSubtensors k i, T p = 1 := by
      let Δ₀ : Fin D → Bool := fun _ ↦ false
      have hsplit_one : ∀ S : Finset (Fin D → Bool), Δ₀ ∈ S →
          (∏ Δ ∈ S, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) =
            ∏ p ∈ containingSubtensors k i, T p := by
        intro S hmem
        rw [← Finset.mul_prod_erase S _ hmem]
        have herase : (∏ Δ ∈ S.erase Δ₀,
            ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) = 1 :=
          Finset.prod_eq_one fun Δ hΔ ↦ hTobs _ (hcorners Δ (Finset.ne_of_mem_erase hΔ))
        rw [herase, mul_one, cornerIdx_false]
      by_cases hev0 : Even (zeroCornersCount Δ₀)
      · have hΔ₀_mem : Δ₀ ∈ evenC := by simp [evenC, hev0]
        have hodd_one :
            (∏ Δ ∈ oddC, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) = 1 :=
          Finset.prod_eq_one fun Δ hΔ ↦ hTobs _ (hcorners Δ fun h ↦ by
            rw [h] at hΔ
            simp only [oddC, Finset.mem_filter, Finset.mem_univ, true_and] at hΔ
            exact hΔ hev0)
        rw [hsplit_one evenC hΔ₀_mem] at hbalance
        linarith
      · have hΔ₀_mem : Δ₀ ∈ oddC := by
          simp only [oddC, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hev0
        have heven_one :
            (∏ Δ ∈ evenC, ∏ p ∈ containingSubtensors k (cornerIdx i s hs2 Δ), T p) = 1 :=
          Finset.prod_eq_one fun Δ hΔ ↦ hTobs _ (hcorners Δ fun h ↦ by
            rw [h] at hΔ
            simp only [evenC, Finset.mem_filter, Finset.mem_univ, true_and] at hΔ
            exact hev0 hΔ)
        rw [hsplit_one oddC hΔ₀_mem] at hbalance
        linarith
    rw [tcaOfScaling_apply_of_mem_unobsIndices Z₁ hunobs,
      tcaOfScaling_apply_of_mem_unobsIndices Z₂ hunobs]
    have hZ1_ne : (∏ p ∈ containingSubtensors k i, Z₁ p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ (h₁.scale_pos p).ne'
    have hprod_Z :
        (∏ p ∈ containingSubtensors k i, Z₂ p) = ∏ p ∈ containingSubtensors k i, Z₁ p := by
      have hdiv :
          (∏ p ∈ containingSubtensors k i, Z₂ p) / (∏ p ∈ containingSubtensors k i, Z₁ p) = 1 := by
        rw [← Finset.prod_div_distrib (f := Z₂) (g := Z₁)]
        exact hT_corner_i
      exact (div_eq_one_iff_eq hZ1_ne).mp hdiv
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, hprod_Z]

/-- Every LLI solution `(A', Z)` agrees with the canonical completion `tca hA k` on fully
supported tensors with `0 < k` (`k`-dimensional subtensors with `k ≥ 1` free modes). -/
theorem tca_eq_tcaOfScaling_of_isFullySupported {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ} (hk : 0 < k)
    (hsupp : IsFullySupported A)
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (hsol : IsLLISolution A k A' Z) :
    tca hA k = tcaOfScaling A k Z :=
  tcaOfScaling_unique_of_isFullySupported hA hk hsupp (lliTensor_isLLISolution hA k) hsol

/-- **Theorem 3 (`main.tex:293–296`, Scaling-Level Unit Consistency)**: Rescaling `A` by
a strictly positive vector `Z` shifts any LLI scaling `Z_k` to `Z_k ⊙ Z⁻¹` and satisfies
`Z *_k TCA_{Z_k}(A, k) = TCA_{Z_k ⊙ Z⁻¹}(Z *_k A, k)`. -/
theorem tcaOfScaling_unit_consistent {D : ℕ} {I : Fin D → ℕ}
    (A : RTensor I) (k : ℕ)
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, 0 < Z p)
    {A' : RTensor I} {Z_k : SubtensorIdx I k → ℝ} (hsol : IsLLISolution A k A' Z_k) :
    IsLLISolution (latentScale Z A) k A' (fun p ↦ Z_k p * (Z p)⁻¹) ∧
      latentScale Z (tcaOfScaling A k Z_k) =
        tcaOfScaling (latentScale Z A) k (fun p ↦ Z_k p * (Z p)⁻¹) := by
  have hZne : ∀ p, Z p ≠ 0 := fun p ↦ (hZ p).ne'
  refine ⟨?_, ?_⟩
  · rw [isLLISolution_iff]
    refine ⟨?_, fun p ↦ mul_pos (hsol.scale_pos p) (inv_pos.mpr (hZ p)), fun p ↦ ?_⟩
    · rw [← latentScale_mul]
      have hcancel : (fun p ↦ Z_k p * (Z p)⁻¹ * Z p) = Z_k := by
        ext p
        rw [mul_assoc, inv_mul_cancel₀ (hZne p), mul_one]
      rw [hcancel, ← hsol.eq_latentScale]
    · rw [subtensorObsIndices_latentScale hZne]
      exact hsol.subtensor_prod_eq_one p
  · ext i
    by_cases hi : i ∈ obsIndices A
    · have hiZ : i ∈ obsIndices (latentScale Z A) := by
        rwa [obsIndices_latentScale hZne]
      rw [latentScale_apply, tcaOfScaling_apply_of_mem_obsIndices Z_k hi,
        tcaOfScaling_apply_of_mem_obsIndices _ hiZ, latentScale_apply]
    · have hunobs : i ∈ unobsIndices A := not_mem_obsIndices_iff_mem_unobsIndices.mp hi
      have hunobsZ : i ∈ unobsIndices (latentScale Z A) := by
        rwa [unobsIndices_latentScale hZne]
      rw [latentScale_apply, tcaOfScaling_apply_of_mem_unobsIndices Z_k hunobs,
        tcaOfScaling_apply_of_mem_unobsIndices _ hunobsZ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [mul_inv, inv_inv, mul_comm]

/-- LLI invariance under positive latent scaling (`main.tex:298`, proof of Theorem 3):
`LLI(Z *_k A, k) = LLI(A, k)` for any strictly positive scaling vector `Z`. -/
theorem lliTensor_latentScale {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ)
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, 0 < Z p) :
    lliTensor (isPosOnObs_latentScale hA hZ) k = lliTensor hA k :=
  lliTensor_eq_of_isLLISolution (isPosOnObs_latentScale hA hZ)
    (tcaOfScaling_unit_consistent A k hZ (lliTensor_isLLISolution hA k)).1

/-- **Theorem 3 (`main.tex:293–296`, Canonical Unit Consistency)**: For a fully
supported tensor `A` with positive observed entries and `0 < k` (`k`-dimensional subtensors
with `k ≥ 1` free modes), `Z *_k TCA(A, k) = TCA(Z *_k A, k)` for every strictly positive
scaling vector `Z`. -/
theorem tca_unit_consistent {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ} (hk : 0 < k)
    (hsupp : IsFullySupported A)
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, 0 < Z p) :
    latentScale Z (tca hA k) = tca (isPosOnObs_latentScale hA hZ) k := by
  have hZne : ∀ p, Z p ≠ 0 := fun p ↦ (hZ p).ne'
  have hZsupp : IsFullySupported (latentScale Z A) := by
    rw [isFullySupported_iff] at hsupp ⊢
    intro i hi
    rw [unobsIndices_latentScale hZne] at hi
    obtain ⟨s, hs, hcorners⟩ := hsupp i hi
    refine ⟨s, hs, fun Δ hΔ ↦ ?_⟩
    rw [obsIndices_latentScale hZne]
    exact hcorners Δ hΔ
  obtain ⟨hsolZ, heq⟩ := tcaOfScaling_unit_consistent A k hZ (lliTensor_isLLISolution hA k)
  rw [tca_def, heq, ← tca_eq_tcaOfScaling_of_isFullySupported
    (isPosOnObs_latentScale hA hZ) hk hZsupp hsolZ]

private def subIdx2 (m v : Fin 2) : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 where
  coords := fun d ↦ if d = m then some v else none
  card_eq := by fin_cases m <;> decide +revert

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem prod_containingSubtensors_fin2
    (f : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ) (i : (d : Fin 2) → Fin 2) :
    (∏ p ∈ containingSubtensors 1 i, f p) =
      f (subIdx2 0 (i 0)) * f (subIdx2 1 (i 1)) := by
  have hne : subIdx2 0 (i 0) ≠ subIdx2 1 (i 1) := by
    intro h
    have h0 := congrArg (fun p ↦ p.coords 0) h
    simp [subIdx2] at h0
  have hset : containingSubtensors 1 i = {subIdx2 0 (i 0), subIdx2 1 (i 1)} := by
    ext p
    rw [mem_containingSubtensors, memSubtensor_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      cases hp0 : p.coords 0 with
      | none =>
        cases hp1 : p.coords 1 with
        | none =>
          have hall : (Finset.univ.filter fun d : Fin 2 ↦ (p.coords d).isNone) =
              Finset.univ := by
            ext d; fin_cases d <;> simp [hp0, hp1]
          have hcard := p.card_eq
          rw [hall] at hcard
          exact absurd hcard (by decide)
        | some v1 =>
          have hv1 : i 1 = v1 := hp 1 v1 hp1
          subst hv1
          right
          ext d
          fin_cases d <;> simp [subIdx2, hp0, hp1]
      | some v0 =>
        have hv0 : i 0 = v0 := hp 0 v0 hp0
        subst hv0
        cases hp1 : p.coords 1 with
        | none =>
          left
          ext d
          fin_cases d <;> simp [subIdx2, hp0, hp1]
        | some v1 =>
          have hemp : (Finset.univ.filter fun d : Fin 2 ↦ (p.coords d).isNone) = ∅ := by
            ext d; fin_cases d <;> simp [hp0, hp1]
          have hcard := p.card_eq
          rw [hemp] at hcard
          exact absurd hcard (by decide)
    · rintro (rfl | rfl) <;>
        · intro d v hd
          (fin_cases d <;> simp [subIdx2] at hd)
          simp [hd]
  rw [hset, Finset.prod_pair hne]

/-- Non-vacuity witness for Theorems 1–3: a concrete `2 × 2` tensor `A` with positive observed
entries, full support, a nonempty unobserved set, a nontrivial gauge-kernel scaling `T ≠ 1`,
and a nontrivial positive subtensor scaling `Z ≠ 1`. -/
theorem uniqueness_and_unit_consistency_nonvacuous :
    ∃ (A : RTensor (fun _ : Fin 2 ↦ 2))
      (T Z : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      (unobsIndices A).Nonempty ∧
      (IsKernelScaling A 1 T ∧ ∃ p, T p ≠ 1) ∧
      ((∀ p, 0 < Z p) ∧ ∃ p, Z p ≠ 1) := by
  let A : RTensor (fun _ : Fin 2 ↦ 2) := fun i ↦
    if i 0 = 0 then (if i 1 = 0 then 0 else 1) else (if i 1 = 0 then 2 else 4)
  let T : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ := fun p ↦
    if (p.coords 0).isSome then 2 else 1 / 2
  let Z : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ := fun _ ↦ 2
  refine ⟨A, T, Z, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨fun _ ↦ by norm_num, ⟨subIdx2 0 0, by norm_num⟩⟩⟩
  · rw [isPosOnObs_iff]
    intro i hi
    rcases fin2_eq_zero_or_one (i 0) with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (i 1) with h1 | h1 <;> simp [A, h0, h1] at hi ⊢
  · rw [isFullySupported_iff]
    intro i hi
    rw [mem_unobsIndices] at hi
    have hi0 : i 0 = 0 ∧ i 1 = 0 := by
      rcases fin2_eq_zero_or_one (i 0) with h0 | h0 <;>
        rcases fin2_eq_zero_or_one (i 1) with h1 | h1 <;> simp [A, h0, h1] at hi ⊢
    refine ⟨![1, 1], fun d ↦ by fin_cases d <;> simp [hi0.1, hi0.2], fun Δ hΔ ↦ ?_⟩
    rw [mem_obsIndices]
    cases b0 : Δ 0 <;> cases b1 : Δ 1
    · exact absurd (by ext d; fin_cases d <;> simp [b0, b1]) hΔ
    · simp [A, cornerIdx_apply, b0, b1, hi0.1, hi0.2]
    · simp [A, cornerIdx_apply, b0, b1, hi0.1, hi0.2]
    · simp [A, cornerIdx_apply, b0, b1, hi0.1, hi0.2]
  · exact ⟨![0, 0], mem_unobsIndices.mpr (by simp [A])⟩
  · rw [isKernelScaling_iff]
    refine ⟨fun p ↦ by dsimp [T]; split_ifs <;> norm_num, fun i _ ↦ ?_⟩
    rw [prod_containingSubtensors_fin2]
    norm_num [T, subIdx2]
  · exact ⟨subIdx2 0 0, by norm_num [T, subIdx2]⟩

/-- Sharpness counterexample for Theorem 2 (`main.tex` line 231): on the `2 × 2` identity
tensor `A` (which is positive on observed entries but not fully supported), `(A, Z₁)` and
`(A, Z₂)` are both LLI solutions yet `tcaOfScaling A 1 Z₁ ≠ tcaOfScaling A 1 Z₂`. -/
theorem tcaOfScaling_not_unique_without_fullSupport :
    ∃ (A : RTensor (fun _ : Fin 2 ↦ 2))
      (Z₁ Z₂ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ),
      IsPosOnObs A ∧
      IsLLISolution A 1 A Z₁ ∧
      IsLLISolution A 1 A Z₂ ∧
      tcaOfScaling A 1 Z₁ ≠ tcaOfScaling A 1 Z₂ := by
  let A : RTensor (fun _ : Fin 2 ↦ 2) := fun i ↦ if i 0 = i 1 then 1 else 0
  let Z₁ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ := fun _ ↦ 1
  let Z₂ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ := fun p ↦
    if p.coords 0 = some 0 then 2
    else if p.coords 1 = some 0 then 1 / 2
    else 1
  have hprodA : ∀ p : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1,
      ∏ i ∈ subtensorObsIndices A p, A i = 1 := by
    intro p
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hiobs : A i ≠ 0 := mem_obsIndices.mp (mem_subtensorObsIndices.mp hi).1
    dsimp [A] at hiobs ⊢
    split_ifs at hiobs ⊢ <;> simp_all
  refine ⟨A, Z₁, Z₂, ?_, ?_, ?_, ?_⟩
  · rw [isPosOnObs_iff]
    intro i hi
    dsimp [A] at hi ⊢
    split_ifs at hi ⊢ <;> simp_all
  · rw [isLLISolution_iff]
    exact ⟨(latentScale_one A).symm, fun _ ↦ zero_lt_one, hprodA⟩
  · rw [isLLISolution_iff]
    refine ⟨?_, fun p ↦ by dsimp [Z₂]; split_ifs <;> norm_num, hprodA⟩
    ext i
    rw [latentScale_apply, prod_containingSubtensors_fin2]
    rcases fin2_eq_zero_or_one (i 0) with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (i 1) with h1 | h1 <;>
      norm_num [A, Z₂, subIdx2, h0, h1]
  · intro heq
    have hi0 : (![0, 1] : (d : Fin 2) → Fin 2) ∈ unobsIndices A := by
      rw [mem_unobsIndices]
      norm_num [A]
    have h01 := congrFun heq ![0, 1]
    rw [tcaOfScaling_apply_of_mem_unobsIndices Z₁ hi0,
      tcaOfScaling_apply_of_mem_unobsIndices Z₂ hi0,
      prod_containingSubtensors_fin2, prod_containingSubtensors_fin2] at h01
    norm_num [Z₁, Z₂, subIdx2] at h01

private def singletonSubtensor {D : ℕ} {I : Fin D → ℕ} (i : (d : Fin D) → Fin (I d)) :
    SubtensorIdx I 0 where
  coords := fun d ↦ some (i d)
  card_eq := by simp

private theorem memSubtensor_singleton_iff {D : ℕ} {I : Fin D → ℕ}
    (i j : (d : Fin D) → Fin (I d)) :
    memSubtensor i (singletonSubtensor j) ↔ i = j := by
  rw [memSubtensor_iff]
  constructor
  · intro h
    funext d
    exact h d (j d) rfl
  · rintro rfl d v hv
    simp only [singletonSubtensor, Option.some.injEq] at hv
    exact hv

private theorem containingSubtensors_zero {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) :
    containingSubtensors 0 i = {singletonSubtensor i} := by
  classical
  ext p
  rw [mem_containingSubtensors, memSubtensor_iff, Finset.mem_singleton]
  constructor
  · intro hp
    ext d
    have hnone : (Finset.univ.filter fun d' ↦ (p.coords d').isNone) = ∅ :=
      Finset.card_eq_zero.mp p.card_eq
    have hnot : ¬ (p.coords d).isNone := by
      intro hd
      have : d ∈ Finset.univ.filter fun d' ↦ (p.coords d').isNone :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
      rw [hnone] at this
      exact Finset.notMem_empty d this
    cases hc : p.coords d with
    | none => simp [hc] at hnot
    | some v =>
      have hid : i d = v := hp d v hc
      simp [singletonSubtensor, hid]
  · rintro rfl
    exact (memSubtensor_iff.mp ((memSubtensor_singleton_iff i i).mpr rfl))

/-- Sharpness counterexample for `0 < k` in Theorem 2: at `k = 0` (singleton subtensors), even
on a fully supported `2 × 2` tensor `A` with positive observed entries and a nonempty unobserved
set, `(A, Z₁)` and `(A, Z₂)` are both LLI solutions yet
`tcaOfScaling A 0 Z₁ ≠ tcaOfScaling A 0 Z₂`. -/
theorem tcaOfScaling_not_unique_at_k_zero :
    ∃ (A : RTensor (fun _ : Fin 2 ↦ 2))
      (Z₁ Z₂ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      (unobsIndices A).Nonempty ∧
      IsLLISolution A 0 A Z₁ ∧
      IsLLISolution A 0 A Z₂ ∧
      tcaOfScaling A 0 Z₁ ≠ tcaOfScaling A 0 Z₂ := by
  let A : RTensor (fun _ : Fin 2 ↦ 2) := fun i ↦ if i = ![0, 0] then 0 else 1
  let Z₁ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ := fun _ ↦ 1
  let Z₂ : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ :=
    fun p ↦ if p = singletonSubtensor ![0, 0] then 2 else 1
  have hprod : ∀ (Z : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ),
      (∀ i, i ≠ ![0, 0] → Z (singletonSubtensor i) = 1) →
      (∀ p, 0 < Z p) →
      IsLLISolution A 0 A Z := by
    intro Z hZ1 hZpos
    rw [isLLISolution_iff]
    refine ⟨?_, hZpos, fun p ↦ ?_⟩
    · ext i
      rw [latentScale_apply, containingSubtensors_zero, Finset.prod_singleton]
      by_cases hi : i = ![0, 0]
      · simp [A, hi]
      · simp [A, hi, hZ1 i hi]
    · refine Finset.prod_eq_one fun i hi ↦ ?_
      have hiobs : A i ≠ 0 := mem_obsIndices.mp (mem_subtensorObsIndices.mp hi).1
      dsimp [A] at hiobs ⊢
      split_ifs at hiobs ⊢ <;> simp_all
  refine ⟨A, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPosOnObs_iff]
    intro i hi
    dsimp [A] at hi ⊢
    split_ifs at hi ⊢ <;> simp_all
  · rw [isFullySupported_iff]
    intro i hi
    rw [mem_unobsIndices] at hi
    have hi0 : i = ![0, 0] := by
      dsimp [A] at hi
      by_contra hne
      simp [hne] at hi
    subst hi0
    refine ⟨![1, 1], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
    rw [mem_obsIndices]
    cases b0 : Δ 0 <;> cases b1 : Δ 1
    · exact absurd (by ext d; fin_cases d <;> simp [b0, b1]) hΔ
    all_goals
      intro h0
      dsimp [A] at h0
      split_ifs at h0 with hc
      · have h0d := congrFun hc 0
        have h1d := congrFun hc 1
        simp [cornerIdx_apply, b0, b1] at h0d h1d
      · exact one_ne_zero h0
  · exact ⟨![0, 0], mem_unobsIndices.mpr (by simp [A])⟩
  · exact hprod Z₁ (fun _ _ ↦ rfl) (fun _ ↦ zero_lt_one)
  · refine hprod Z₂ (fun i hi ↦ ?_) (fun p ↦ by dsimp [Z₂]; split_ifs <;> norm_num)
    dsimp [Z₂]
    split_ifs with h
    · exfalso
      apply hi
      have hp := (memSubtensor_singleton_iff i ![0, 0]).mp
        (by rw [← h]; exact (memSubtensor_singleton_iff i i).mpr rfl)
      exact hp
    · rfl
  · intro heq
    have hun : (![0, 0] : (d : Fin 2) → Fin 2) ∈ unobsIndices A :=
      mem_unobsIndices.mpr (by simp [A])
    have h00 := congrFun heq ![0, 0]
    rw [tcaOfScaling_apply_of_mem_unobsIndices Z₁ hun,
      tcaOfScaling_apply_of_mem_unobsIndices Z₂ hun,
      containingSubtensors_zero, Finset.prod_singleton, Finset.prod_singleton] at h00
    norm_num [Z₁, Z₂] at h00

private theorem tca_ne_zero_of_unobs {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ)
    {i : (d : Fin D) → Fin (I d)} (hi : i ∈ unobsIndices A) :
    tca hA k i ≠ 0 := by
  rw [tca_def, tcaOfScaling_apply_of_mem_unobsIndices _ hi]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
    inv_ne_zero ((lliTensor_isLLISolution hA k).scale_pos p).ne'

/-- Sharpness of `IsFullySupported A` in Theorem 3: without full support, canonical operator
unit consistency `Z *_k tca hA k = tca hZA k` fails (and in fact cannot hold for any completion
that is nonzero on unobserved entries). -/
theorem tca_unit_consistent_unguarded_false :
    ¬ (∀ {A : RTensor (fun _ : Fin 2 ↦ 2)} (hA : IsPosOnObs A)
      {Z : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ} (hZ : ∀ p, 0 < Z p),
      latentScale Z (tca hA 1) = tca (isPosOnObs_latentScale hA hZ) 1) := by
  intro h
  let A : RTensor (fun _ : Fin 2 ↦ 2) := fun i ↦ if i 0 = i 1 then 1 else 0
  have hA : IsPosOnObs A := by
    rw [isPosOnObs_iff]
    intro i hi
    dsimp [A] at hi ⊢
    split_ifs at hi ⊢ <;> simp_all
  let T : SubtensorIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ := fun p ↦
    if p.coords 0 = some 0 then 2
    else if p.coords 1 = some 0 then 1 / 2
    else 1
  have hTpos : ∀ p, 0 < T p := fun p ↦ by dsimp [T]; split_ifs <;> norm_num
  have hTA : latentScale T A = A := by
    ext i
    rw [latentScale_apply, prod_containingSubtensors_fin2]
    rcases fin2_eq_zero_or_one (i 0) with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (i 1) with h1 | h1 <;>
      norm_num [A, T, subIdx2, h0, h1]
  have heq := congrFun (h hA hTpos) ![0, 1]
  have h01 : (![0, 1] : (d : Fin 2) → Fin 2) ∈ unobsIndices A := by
    rw [mem_unobsIndices]
    norm_num [A]
  have hne : tca hA 1 ![0, 1] ≠ 0 := tca_ne_zero_of_unobs hA 1 h01
  have hrhs : tca (isPosOnObs_latentScale hA hTpos) 1 ![0, 1] = tca hA 1 ![0, 1] := by
    have hsub : ∀ {B : RTensor (fun _ : Fin 2 ↦ 2)} (hB : IsPosOnObs B),
        B = A → tca hB 1 ![0, 1] = tca hA 1 ![0, 1] := by
      rintro B hB rfl
      rfl
    exact hsub (isPosOnObs_latentScale hA hTpos) hTA
  rw [hrhs, latentScale_apply, prod_containingSubtensors_fin2] at heq
  norm_num [T, subIdx2] at heq
  exact hne (by linarith)

/-- Sharpness of `0 < k` in Theorem 3: at `k = 0`, even on a fully supported tensor `A`,
canonical operator unit consistency `Z *_0 tca hA 0 = tca hZA 0` fails. -/
theorem tca_unit_consistent_at_k_zero_false :
    ¬ (∀ {A : RTensor (fun _ : Fin 2 ↦ 2)} (hA : IsPosOnObs A)
      (_hsupp : IsFullySupported A)
      {Z : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ} (hZ : ∀ p, 0 < Z p),
      latentScale Z (tca hA 0) = tca (isPosOnObs_latentScale hA hZ) 0) := by
  intro h
  let A₀ : RTensor (fun _ : Fin 2 ↦ 2) := fun i ↦ if i = ![0, 0] then 0 else 1
  have hA₀ : IsPosOnObs A₀ := by
    rw [isPosOnObs_iff]
    intro i hi
    dsimp [A₀] at hi ⊢
    split_ifs at hi ⊢ <;> simp_all
  have hsupp₀ : IsFullySupported A₀ := by
    rw [isFullySupported_iff]
    intro i hi
    rw [mem_unobsIndices] at hi
    have hi0 : i = ![0, 0] := by
      dsimp [A₀] at hi
      by_contra hne
      simp [hne] at hi
    subst hi0
    refine ⟨![1, 1], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
    rw [mem_obsIndices]
    cases b0 : Δ 0 <;> cases b1 : Δ 1
    · exact absurd (by ext d; fin_cases d <;> simp [b0, b1]) hΔ
    all_goals
      intro h0
      dsimp [A₀] at h0
      split_ifs at h0 with hc
      · have h0d := congrFun hc 0
        have h1d := congrFun hc 1
        simp [cornerIdx_apply, b0, b1] at h0d h1d
      · exact one_ne_zero h0
  let T : SubtensorIdx (fun _ : Fin 2 ↦ 2) 0 → ℝ :=
    fun p ↦ if p = singletonSubtensor ![0, 0] then 2 else 1
  have hTpos : ∀ p, 0 < T p := fun p ↦ by dsimp [T]; split_ifs <;> norm_num
  have hTA : latentScale T A₀ = A₀ := by
    ext i
    rw [latentScale_apply, containingSubtensors_zero, Finset.prod_singleton]
    by_cases hi : i = ![0, 0]
    · simp [A₀, hi]
    · have hne : singletonSubtensor i ≠ singletonSubtensor ![0, 0] := by
        intro heq
        apply hi
        exact (memSubtensor_singleton_iff i ![0, 0]).mp
          (by rw [← heq]; exact (memSubtensor_singleton_iff i i).mpr rfl)
      simp [A₀, T, hi, hne]
  have heq := congrFun (h hA₀ hsupp₀ hTpos) ![0, 0]
  have h00 : (![0, 0] : (d : Fin 2) → Fin 2) ∈ unobsIndices A₀ :=
    mem_unobsIndices.mpr (by simp [A₀])
  have hne : tca hA₀ 0 ![0, 0] ≠ 0 := tca_ne_zero_of_unobs hA₀ 0 h00
  have hrhs : tca (isPosOnObs_latentScale hA₀ hTpos) 0 ![0, 0] = tca hA₀ 0 ![0, 0] := by
    have hsub : ∀ {B : RTensor (fun _ : Fin 2 ↦ 2)} (hB : IsPosOnObs B),
        B = A₀ → tca hB 0 ![0, 0] = tca hA₀ 0 ![0, 0] := by
      rintro B hB rfl
      rfl
    exact hsub (isPosOnObs_latentScale hA₀ hTpos) hTA
  rw [hrhs, latentScale_apply, containingSubtensors_zero, Finset.prod_singleton] at heq
  norm_num [T] at heq
  exact hne (by linarith)

end

end Papers.arxiv_2206_13355
