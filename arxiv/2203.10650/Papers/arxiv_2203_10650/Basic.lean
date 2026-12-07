module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import TauCeti.Analysis.InnerProductSpace.Gram.Factor

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Hankel Operators, Shift Identities, and Douglas Contraction Factorization

Foundational definitions and operator-theoretic lemmas for Hankel operators on
$\ell^2(\mathbb{Z}_+)$ and the Douglas contraction $\Sigma^*$, following Sections 0, 1, and 2.1 of
Zhehui Liang and Sergei Treil, *A dynamical system approach to the inverse spectral problem for
Hankel operators: a model case* (`arXiv:2203.10650v6`), proved under standard Lean axioms.

## Main declarations

* **Standard basis and shift operators on $\ell^2(\mathbb{N}, \mathbb{C})$**: `stdBasisVec`,
  `inner_stdBasisVec_left`, `inner_stdBasisVec_right`, `forwardShift_stdBasisVec`,
  `backwardShift_stdBasisVec_zero`, `backwardShift_stdBasisVec_succ`,
  `forwardShift_pow_stdBasisVec_zero`, `topologicalClosure_span_stdBasisVec`,
  `forwardShift_comp_backwardShift`, `ext_l2_of_stdBasisVec`.
* **Hankel operators on $\ell^2(\mathbb{N}, \mathbb{C})$**: `IsHankel`, `isHankel_iff_exists_seq`,
  `IsHankel.inner_stdBasisVec_eq`, `IsHankel.isSelfAdjoint_comp_forwardShift`,
  `IsHankel.ker_le_ker_comp_forwardShift`, `IsHankel.forwardShift_mem_ker`,
  `IsHankel.backwardShift_mem_orthogonal_ker`, `apply_mem_orthogonal_ker_of_isSelfAdjoint`,
  `IsHankel.comp_forwardShift_apply_mem_orthogonal_ker`, `IsHankel.comp_forwardShift_sq`.
* **Douglas contraction factorization and the contraction $\Sigma^*$**:
  `eq_of_comp_eq_of_denseRange`, `forall_norm_le_iff_adjoint_comp_self_le_one`,
  `exists_contraction_comp_eq_of_norm_le`, `existsUnique_contraction_comp_eq_of_norm_le`,
  `douglas_contraction_factorization`, `douglas_apply_on_range_and_adjoint`, `douglasSigmaAdj`,
  `douglasSigma`, `denseRange_of_isSelfAdjoint_ker_eq_bot`, `douglasSigmaAdj_apply_self`,
  `one_sub_douglasSigma_comp_douglasSigmaAdj`, `norm_sq_sub_norm_douglasSigmaAdj_sq`,
  `norm_le_one_of_one_sub_douglasSigma_comp_douglasSigmaAdj`.

## Source correspondence

* Sections 0 & 1 (shift operators $S, S^*$ and Hankel commutation $\Gamma S = S^* \Gamma$):
  `stdBasisVec`, `forwardShift_comp_backwardShift`, `IsHankel`, `isHankel_iff_exists_seq`.
* Section 2.1, Equation : `IsHankel.comp_forwardShift_sq`.
* Section 2.1, Lemma  and Remarks , :
  `douglas_contraction_factorization`, `douglas_apply_on_range_and_adjoint`, `douglasSigmaAdj`,
  `douglasSigma`, `douglasSigmaAdj_comp_self`, `douglasSigmaAdj_apply_self`,
  `self_comp_douglasSigma`, `eq_douglasSigmaAdj_of_comp_eq`.
* Section 2.1, Equations , , :
  `one_sub_douglasSigma_comp_douglasSigmaAdj`, `norm_sq_sub_norm_douglasSigmaAdj_sq`,
  `norm_le_one_of_one_sub_douglasSigma_comp_douglasSigmaAdj`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Topology lp

/-! ### Standard basis and unilateral shifts on `ℓ²(ℕ, ℂ)` -/

/-- The `n`-th standard unit basis vector `e_n` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def stdBasisVec (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)

theorem stdBasisVec_def (n : ℕ) : stdBasisVec n = lp.single 2 n (1 : ℂ) := by rfl

@[simp, grind =]
theorem stdBasisVec_apply_self (n : ℕ) : stdBasisVec n n = 1 := by
  rw [stdBasisVec_def]; exact lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

theorem stdBasisVec_apply_of_ne (n : ℕ) {m : ℕ} (h : m ≠ n) : stdBasisVec n m = 0 := by
  rw [stdBasisVec_def]; exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) h

/-- Coordinatewise evaluation of `stdBasisVec n`. -/
theorem stdBasisVec_apply (n m : ℕ) : stdBasisVec n m = if m = n then 1 else 0 := by
  by_cases h : m = n <;> [subst h; skip] <;> simp [*, stdBasisVec_apply_of_ne]

@[simp]
theorem norm_stdBasisVec (n : ℕ) : ‖stdBasisVec n‖ = 1 := by simp [stdBasisVec_def]

theorem stdBasisVec_ne_zero (n : ℕ) : stdBasisVec n ≠ 0 := fun h ↦ by
  have hnorm : ‖stdBasisVec n‖ = 0 := by simp [h]
  rw [norm_stdBasisVec] at hnorm; exact one_ne_zero hnorm

@[simp, grind =]
theorem inner_stdBasisVec_left (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪stdBasisVec n, x⟫_ℂ = x n := by
  rw [stdBasisVec_def, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

@[simp, grind =]
theorem inner_stdBasisVec_right (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ⟪x, stdBasisVec n⟫_ℂ = starRingEnd ℂ (x n) := by
  rw [← inner_conj_symm, inner_stdBasisVec_left]

@[simp, grind =]
theorem forwardShift_stdBasisVec (n : ℕ) :
    forwardShift (stdBasisVec n) = stdBasisVec (n + 1) := by
  ext m; cases m with
  | zero =>
    rw [forwardShift_apply_zero, stdBasisVec_apply_of_ne (n + 1) (Nat.zero_ne_add_one n)]
  | succ k =>
    rw [forwardShift_apply_succ, stdBasisVec_apply, stdBasisVec_apply]; simp

@[simp, grind =]
theorem backwardShift_stdBasisVec_zero : backwardShift (stdBasisVec 0) = 0 := by
  ext m
  rw [backwardShift_apply, lp.coeFn_zero, Pi.zero_apply,
    stdBasisVec_apply_of_ne 0 (Nat.succ_ne_zero m)]

@[simp, grind =]
theorem backwardShift_stdBasisVec_succ (n : ℕ) :
    backwardShift (stdBasisVec (n + 1)) = stdBasisVec n := by
  ext m; rw [backwardShift_apply, stdBasisVec_apply, stdBasisVec_apply]; simp

/-- Iterating the unilateral forward shift `k` times sends `e_n` to `e_{n + k}`. -/
theorem forwardShift_pow_stdBasisVec (k n : ℕ) :
    (forwardShift ^ k) (stdBasisVec n) = stdBasisVec (n + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, forwardShift_stdBasisVec, Nat.add_assoc]

/-- Iterating the unilateral forward shift `k` times on `e_0` yields `e_k`. -/
theorem forwardShift_pow_stdBasisVec_zero (k : ℕ) :
    (forwardShift ^ k) (stdBasisVec 0) = stdBasisVec k := by
  simpa using forwardShift_pow_stdBasisVec k 0

/-- The linear span of the standard basis vectors `(e_n)_{n ≥ 0}` is dense in `ℓ²(ℕ, ℂ)`. -/
theorem topologicalClosure_span_stdBasisVec :
    (Submodule.span ℂ (Set.range stdBasisVec)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx; ext n
  have hmem : stdBasisVec n ∈ Submodule.span ℂ (Set.range stdBasisVec) :=
    Submodule.subset_span ⟨n, rfl⟩
  have h0 := (Submodule.mem_orthogonal _ _).mp hx (stdBasisVec n) hmem
  rwa [inner_stdBasisVec_left] at h0

/-- The shift projection identity `S S† = 1 - e_0 e_0†` on `ℓ²(ℕ, ℂ)`. -/
theorem forwardShift_comp_backwardShift :
    forwardShift ∘L backwardShift =
      1 - InnerProductSpace.rankOne ℂ (stdBasisVec 0) (stdBasisVec 0) := by
  ext x m
  simp only [comp_apply, sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply,
    inner_stdBasisVec_left, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases m with
  | zero => rw [forwardShift_apply_zero, stdBasisVec_apply_self, mul_one, sub_self]
  | succ k =>
    rw [forwardShift_apply_succ, backwardShift_apply,
      stdBasisVec_apply_of_ne 0 (Nat.succ_ne_zero k), mul_zero, sub_zero]

/-- Extensionality of bounded operators on `ℓ²(ℕ, ℂ)` along the standard basis vectors. -/
theorem ext_l2_of_stdBasisVec {A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (h : ∀ n : ℕ, A (stdBasisVec n) = B (stdBasisVec n)) : A = B := by
  have hsub : Submodule.span ℂ (Set.range stdBasisVec) ≤ (A - B).ker := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; simp [LinearMap.mem_ker, h n]
  have htop : (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ≤ (A - B).ker := by
    rw [← topologicalClosure_span_stdBasisVec]
    exact Submodule.topologicalClosure_minimal _ hsub (A - B).isClosed_ker
  refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp ?_
  have hx : x ∈ (A - B).ker := htop Submodule.mem_top
  exact hx

section SelfAdjointHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every value of a self-adjoint bounded operator `T` lies in `(ker T)ᗮ`. -/
theorem apply_mem_orthogonal_ker_of_isSelfAdjoint
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    T x ∈ (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro y hy
  rw [LinearMap.mem_ker, coe_coe] at hy
  rw [← hT.adjoint_eq, adjoint_inner_right, hy, inner_zero_left]

private lemma self_comp_rankOne_comp_self_of_isSelfAdjoint
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (v : H) :
    T ∘L InnerProductSpace.rankOne ℂ v v ∘L T = InnerProductSpace.rankOne ℂ (T v) (T v) := by
  ext x; simp only [comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [← adjoint_inner_left, hT.adjoint_eq]
end SelfAdjointHelpers

/-! ### Hankel operators on `ℓ²(ℕ, ℂ)` -/

section Hankel
variable {Γ Γ₁ Γ₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}

/-- A bounded linear operator `Γ` on `ℓ²(ℕ, ℂ)` is a *Hankel operator* if it intertwines the
forward shift with the backward shift: `Γ ∘L forwardShift = backwardShift ∘L Γ`. -/
def IsHankel (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  Γ ∘L forwardShift = backwardShift ∘L Γ

theorem isHankel_def (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    IsHankel Γ = (Γ ∘L forwardShift = backwardShift ∘L Γ) := by rfl

@[grind =]
theorem isHankel_iff : IsHankel Γ ↔ Γ ∘L forwardShift = backwardShift ∘L Γ := by rfl

theorem IsHankel.comp_forwardShift_eq (hΓ : IsHankel Γ) :
    Γ ∘L forwardShift = backwardShift ∘L Γ := hΓ

theorem IsHankel.apply_forwardShift (hΓ : IsHankel Γ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Γ (forwardShift x) = backwardShift (Γ x) := DFunLike.congr_fun hΓ x

/-- Matrix entries of a Hankel operator along the standard basis depend only on `j + k`. -/
theorem IsHankel.inner_stdBasisVec_eq (hΓ : IsHankel Γ) (j k : ℕ) :
    ⟪stdBasisVec j, Γ (stdBasisVec k)⟫_ℂ = ⟪stdBasisVec 0, Γ (stdBasisVec (j + k))⟫_ℂ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [inner_stdBasisVec_left, ← backwardShift_apply, ← hΓ.apply_forwardShift,
      forwardShift_stdBasisVec, ← inner_stdBasisVec_left, ih (k + 1)]
    congr 3; omega

/-- A bounded operator on `ℓ²(ℕ, ℂ)` is Hankel if and only if its matrix entries in the standard
basis depend only on the sum of the indices. -/
theorem isHankel_iff_exists_seq :
    IsHankel Γ ↔
      ∃ γ : ℕ → ℂ, ∀ j k : ℕ, ⟪stdBasisVec j, Γ (stdBasisVec k)⟫_ℂ = γ (j + k) := by
  refine ⟨fun hΓ ↦ ⟨fun n ↦ ⟪stdBasisVec 0, Γ (stdBasisVec n)⟫_ℂ, hΓ.inner_stdBasisVec_eq⟩,
    fun ⟨γ, hγ⟩ ↦ isHankel_iff.mpr <| ext_l2_of_stdBasisVec fun k ↦ ?_⟩
  ext j
  rw [comp_apply, comp_apply, forwardShift_stdBasisVec, backwardShift_apply,
    ← inner_stdBasisVec_left, ← inner_stdBasisVec_left, hγ j (k + 1), hγ (j + 1) k]
  congr 1; omega

@[simp]
theorem isHankel_zero : IsHankel (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  simp [isHankel_iff]

/-- The sum of two Hankel operators is Hankel. -/
theorem IsHankel.add (h₁ : IsHankel Γ₁) (h₂ : IsHankel Γ₂) : IsHankel (Γ₁ + Γ₂) := by
  rw [isHankel_iff, add_comp, comp_add, h₁.comp_forwardShift_eq, h₂.comp_forwardShift_eq]

/-- The negation of a Hankel operator is Hankel. -/
theorem IsHankel.neg (hΓ : IsHankel Γ) : IsHankel (-Γ) := by
  rw [isHankel_iff, neg_comp, comp_neg, hΓ.comp_forwardShift_eq]

/-- The difference of two Hankel operators is Hankel. -/
theorem IsHankel.sub (h₁ : IsHankel Γ₁) (h₂ : IsHankel Γ₂) : IsHankel (Γ₁ - Γ₂) :=
  sub_eq_add_neg Γ₁ Γ₂ ▸ h₁.add h₂.neg

/-- Scalar multiples of a Hankel operator are Hankel. -/
theorem IsHankel.smul (hΓ : IsHankel Γ) (c : ℂ) : IsHankel (c • Γ) := by
  rw [isHankel_iff, smul_comp, comp_smul, hΓ.comp_forwardShift_eq]

/-- The Hilbert-space adjoint of a Hankel operator is Hankel. -/
theorem IsHankel.adjoint (hΓ : IsHankel Γ) : IsHankel (Γ†) := by
  rw [isHankel_iff]
  simpa only [adjoint_comp, adjoint_forwardShift, adjoint_backwardShift] using
    (congrArg ContinuousLinearMap.adjoint hΓ.comp_forwardShift_eq).symm

/-- Right-composing a Hankel operator `Γ` with the forward shift yields a Hankel operator. -/
theorem IsHankel.comp_forwardShift (hΓ : IsHankel Γ) : IsHankel (Γ ∘L forwardShift) := by
  rw [isHankel_iff, hΓ.comp_forwardShift_eq, comp_assoc, ← hΓ.comp_forwardShift_eq]

/-- If `Γ` is a self-adjoint Hankel operator, then `Γ ∘L forwardShift` is also self-adjoint. -/
theorem IsHankel.isSelfAdjoint_comp_forwardShift (hΓ : IsHankel Γ) (hsa : IsSelfAdjoint Γ) :
    IsSelfAdjoint (Γ ∘L forwardShift) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_forwardShift, hsa.adjoint_eq,
    ← hΓ.comp_forwardShift_eq]

/-- For a Hankel operator `Γ`, `ker Γ ≤ ker (Γ ∘L forwardShift)`. -/
theorem IsHankel.ker_le_ker_comp_forwardShift (hΓ : IsHankel Γ) :
    LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤
      LinearMap.ker ((Γ ∘L forwardShift) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro x hx; rw [LinearMap.mem_ker, coe_coe] at hx ⊢
  rw [hΓ.comp_forwardShift_eq, comp_apply, hx, map_zero]

/-- The kernel of a Hankel operator is invariant under the unilateral forward shift. -/
theorem IsHankel.forwardShift_mem_ker (hΓ : IsHankel Γ) {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :
    forwardShift x ∈ LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [LinearMap.mem_ker, coe_coe] at hx ⊢; rw [hΓ.apply_forwardShift, hx, map_zero]

/-- The orthogonal complement `(ker Γ)ᗮ` of the kernel of a Hankel operator is invariant under the
backward shift. -/
theorem IsHankel.backwardShift_mem_orthogonal_ker (hΓ : IsHankel Γ) {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ (LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ) :
    backwardShift x ∈ (LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy; rw [← adjoint_forwardShift, adjoint_inner_right]
  exact hx (forwardShift y) (hΓ.forwardShift_mem_ker hy)

/-- For a self-adjoint Hankel operator `Γ`, `(Γ ∘L forwardShift) x` lies in `(ker Γ)ᗮ`. -/
theorem IsHankel.comp_forwardShift_apply_mem_orthogonal_ker
    (hΓ : IsHankel Γ) (hsa : IsSelfAdjoint Γ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (Γ ∘L forwardShift) x ∈
      (LinearMap.ker (Γ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ := by
  rw [hΓ.comp_forwardShift_eq, comp_apply]
  exact hΓ.backwardShift_mem_orthogonal_ker (apply_mem_orthogonal_ker_of_isSelfAdjoint hsa x)

/-- For a self-adjoint Hankel operator `Γ`, `(Γ ∘L S) ^ 2 = Γ ^ 2 - u u†` where `u = Γ e_0`. -/
theorem IsHankel.comp_forwardShift_sq (hΓ : IsHankel Γ) (hsa : IsSelfAdjoint Γ) :
    (Γ ∘L forwardShift) ^ 2 =
      Γ ^ 2 - InnerProductSpace.rankOne ℂ (Γ (stdBasisVec 0)) (Γ (stdBasisVec 0)) := by
  calc (Γ ∘L forwardShift) ^ 2
      = (Γ ∘L forwardShift) ∘L (backwardShift ∘L Γ) := by
          rw [sq, mul_def, hΓ.comp_forwardShift_eq]
    _ = Γ ∘L (forwardShift ∘L backwardShift) ∘L Γ := by simp only [comp_assoc]
    _ = Γ ^ 2 - Γ ∘L InnerProductSpace.rankOne ℂ (stdBasisVec 0) (stdBasisVec 0) ∘L Γ := by
          rw [forwardShift_comp_backwardShift, sq, mul_def, sub_comp, comp_sub, one_def, id_comp]
    _ = Γ ^ 2 - InnerProductSpace.rankOne ℂ (Γ (stdBasisVec 0)) (Γ (stdBasisVec 0)) := by
          rw [self_comp_rankOne_comp_self_of_isSelfAdjoint hsa]
end Hankel

/-! ### Douglas contraction factorization and the contraction `Σ*` -/

section DenseRangeCancel
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Right-cancellation of continuous linear maps along an operator with dense range. -/
theorem eq_of_comp_eq_of_denseRange {A T₁ T₂ : H →L[ℂ] H}
    (hdense : DenseRange A) (h : T₁ ∘L A = T₂ ∘L A) : T₁ = T₂ :=
  DFunLike.coe_injective <|
    hdense.equalizer T₁.continuous T₂.continuous (funext fun x ↦ DFunLike.congr_fun h x)
end DenseRangeCancel

section DouglasAndSigma
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pointwise norm majorization `∀ h, ‖B h‖ ≤ ‖A h‖` is equivalent to `B† ∘L B ≤ A† ∘L A`. -/
theorem forall_norm_le_iff_adjoint_comp_self_le_one (A B : H →L[ℂ] H) :
    (∀ h : H, ‖B h‖ ≤ ‖A h‖) ↔ B† ∘L B ≤ A† ∘L A := by
  simpa only [one_mul, one_pow, RCLike.ofReal_one, one_smul] using
    forall_norm_le_iff_adjoint_comp_self_le B A zero_le_one

/-- Under `∀ h, ‖B h‖ ≤ ‖A h‖`, there exists a contraction `T` (`‖T‖ ≤ 1`) with `B = T ∘L A`. -/
theorem exists_contraction_comp_eq_of_norm_le {A B : H →L[ℂ] H} (h : ∀ h : H, ‖B h‖ ≤ ‖A h‖) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ B = T ∘L A :=
  ⟨B.factorThru A, B.norm_factorThru_le zero_le_one (fun x ↦ by simpa using h x),
    (B.factorThru_comp ⟨1, fun x ↦ by simpa using h x⟩).symm⟩

/-- Under `∀ h, ‖B h‖ ≤ ‖A h‖` and `DenseRange A`, there exists a unique contraction `T`
(`‖T‖ ≤ 1`) satisfying `B = T ∘L A`. -/
theorem existsUnique_contraction_comp_eq_of_norm_le
    {A B : H →L[ℂ] H} (h : ∀ h : H, ‖B h‖ ≤ ‖A h‖) (hdense : DenseRange A) :
    ∃! T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ B = T ∘L A :=
  ⟨B.factorThru A,
    ⟨B.norm_factorThru_le zero_le_one (fun x ↦ by simpa using h x),
      (B.factorThru_comp ⟨1, fun x ↦ by simpa using h x⟩).symm⟩,
    fun _ ⟨_, hTB⟩ ↦ eq_of_comp_eq_of_denseRange hdense
      (hTB.symm.trans (B.factorThru_comp ⟨1, fun x ↦ by simpa using h x⟩).symm)⟩

/-- **Douglas Contraction Factorization Lemma.** For bounded operators `A, B` on a complete complex
Hilbert space `H`:
1. `(∀ h, ‖B h‖ ≤ ‖A h‖)` is equivalent to `B† ∘L B ≤ A† ∘L A`;
2. if `∀ h, ‖B h‖ ≤ ‖A h‖`, there exists a contraction `T` (`‖T‖ ≤ 1`) with `B = T ∘L A`;
3. if moreover `A` has dense range, such a contraction `T` is unique. -/
theorem douglas_contraction_factorization (A B : H →L[ℂ] H) :
    ((∀ h : H, ‖B h‖ ≤ ‖A h‖) ↔ B† ∘L B ≤ A† ∘L A) ∧
      ((∀ h : H, ‖B h‖ ≤ ‖A h‖) → ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ B = T ∘L A) ∧
      ((∀ h : H, ‖B h‖ ≤ ‖A h‖) → DenseRange A → ∃! T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ B = T ∘L A) :=
  ⟨forall_norm_le_iff_adjoint_comp_self_le_one A B,
    exists_contraction_comp_eq_of_norm_le, existsUnique_contraction_comp_eq_of_norm_le⟩

/-- Dense-domain and adjoint relations for the Douglas factor `T` when `ker A = ⊥` and
`DenseRange A`: on `range A`, `T (A x) = B x` determines `T` uniquely on `range A`, and `A†` maps
`T† y` to `B† y` for all `y : H` (`B†.range ≤ A†.range`). -/
theorem douglas_apply_on_range_and_adjoint {A B T : H →L[ℂ] H}
    (hker : LinearMap.ker (A : H →ₗ[ℂ] H) = ⊥) (hB : B = T ∘L A) :
    (∀ x₁ x₂ : H, A x₁ = A x₂ → B x₁ = B x₂) ∧
      (∀ x : H, T (A x) = B x) ∧
      A† ∘L T† = B† ∧
      LinearMap.range ((B†) : H →ₗ[ℂ] H) ≤ LinearMap.range ((A†) : H →ₗ[ℂ] H) := by
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp hker
  refine ⟨fun x₁ x₂ hx ↦ by rw [hinj hx], fun x ↦ by rw [hB, comp_apply], ?_, ?_⟩
  · simpa only [adjoint_comp] using (congrArg ContinuousLinearMap.adjoint hB).symm
  · rintro _ ⟨y, rfl⟩
    exact ⟨(T†) y, by rw [coe_coe, coe_coe, ← comp_apply, ← adjoint_comp, ← hB]⟩

/-- The canonical Douglas factor `Σ* = R₁.factorThru R` satisfying `Σ* ∘L R = R₁` when `R₁` is
majorized by `R`. -/
def douglasSigmaAdj (R R₁ : H →L[ℂ] H) : H →L[ℂ] H := R₁.factorThru R

/-- The adjoint `Σ = (Σ*)†` of the canonical Douglas factor `douglasSigmaAdj R R₁`. -/
def douglasSigma (R R₁ : H →L[ℂ] H) : H →L[ℂ] H := (douglasSigmaAdj R R₁)†

theorem douglasSigmaAdj_def (R R₁ : H →L[ℂ] H) : douglasSigmaAdj R R₁ = R₁.factorThru R := by rfl
theorem douglasSigma_def (R R₁ : H →L[ℂ] H) : douglasSigma R R₁ = (douglasSigmaAdj R R₁)† := by rfl

@[simp, grind =]
theorem adjoint_douglasSigmaAdj (R R₁ : H →L[ℂ] H) :
    (douglasSigmaAdj R R₁)† = douglasSigma R R₁ := by rfl

@[simp, grind =]
theorem adjoint_douglasSigma (R R₁ : H →L[ℂ] H) :
    (douglasSigma R R₁)† = douglasSigmaAdj R R₁ := by rw [douglasSigma_def, adjoint_adjoint]

/-- A self-adjoint bounded operator with trivial kernel on a complete complex Hilbert space has
dense range. -/
theorem denseRange_of_isSelfAdjoint_ker_eq_bot
    {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) :
    DenseRange R := by
  change Dense (R.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    R.orthogonal_range, hR.adjoint_eq]
  exact hker

variable {R R₁ : H →L[ℂ] H} {p q : H}

/-- Quadratic-form identity `‖R h‖ ^ 2 - ‖R₁ h‖ ^ 2 = ‖⟪p, h⟫_ℂ‖ ^ 2` for self-adjoint operators
satisfying `R ^ 2 - R₁ ^ 2 = p p†`. -/
theorem norm_sq_sub_norm_sq_of_sq_sub_sq_eq_rankOne (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (h : H) :
    ‖R h‖ ^ 2 - ‖R₁ h‖ ^ 2 = ‖⟪p, h⟫_ℂ‖ ^ 2 := by
  have hre := congrArg RCLike.re (congrArg (fun T : H →L[ℂ] H ↦ ⟪T h, h⟫_ℂ) hdiff)
  have hsq (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) : RCLike.re ⟪(S ^ 2) h, h⟫_ℂ = ‖S h‖ ^ 2 := by
    rw [sq, mul_apply_eq_comp, ← adjoint_inner_right, hS.adjoint_eq, inner_self_eq_norm_sq]
  have hrk : RCLike.re ⟪InnerProductSpace.rankOne ℂ p p h, h⟫_ℂ = ‖⟪p, h⟫_ℂ‖ ^ 2 := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_left, mul_comm, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simpa only [sub_apply, inner_sub_left, map_sub, hsq R hR, hsq R₁ hR₁, hrk] using hre

/-- Pointwise norm majorization `‖R₁ h‖ ≤ ‖R h‖` under `R ^ 2 - R₁ ^ 2 = p p†`. -/
theorem norm_le_of_sq_sub_sq_eq_rankOne (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (h : H) : ‖R₁ h‖ ≤ ‖R h‖ := by
  have hsq := norm_sq_sub_norm_sq_of_sq_sub_sq_eq_rankOne hR hR₁ hdiff h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖⟪p, h⟫_ℂ‖])

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`, `‖douglasSigmaAdj R R₁‖ ≤ 1`. -/
theorem opNorm_douglasSigmaAdj_le_one (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) : ‖douglasSigmaAdj R R₁‖ ≤ 1 :=
  R₁.norm_factorThru_le zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_le_of_sq_sub_sq_eq_rankOne hR hR₁ hdiff x

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`, `‖douglasSigma R R₁‖ ≤ 1`. -/
theorem opNorm_douglasSigma_le_one (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) : ‖douglasSigma R R₁‖ ≤ 1 := by
  rw [douglasSigma_def, LinearIsometryEquiv.norm_map]
  exact opNorm_douglasSigmaAdj_le_one hR hR₁ hdiff

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`, `Σ* ∘L R = R₁`. -/
theorem douglasSigmaAdj_comp_self (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) : douglasSigmaAdj R R₁ ∘L R = R₁ :=
  R₁.factorThru_comp ⟨1, fun x ↦ by
    rw [one_mul]; exact norm_le_of_sq_sub_sq_eq_rankOne hR hR₁ hdiff x⟩

/-- Dense-range evaluation of `Σ*`: on the dense set `range R`, `Σ* (R x) = R₁ x`. -/
theorem douglasSigmaAdj_apply_self (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (x : H) :
    douglasSigmaAdj R R₁ (R x) = R₁ x :=
  DFunLike.congr_fun (douglasSigmaAdj_comp_self hR hR₁ hdiff) x

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`, `R ∘L Σ = R₁`. -/
theorem self_comp_douglasSigma (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) : R ∘L douglasSigma R R₁ = R₁ := by
  simpa only [adjoint_comp, adjoint_douglasSigmaAdj, hR.adjoint_eq, hR₁.adjoint_eq] using
    congrArg ContinuousLinearMap.adjoint (douglasSigmaAdj_comp_self hR hR₁ hdiff)

/-- When `R` is self-adjoint with trivial kernel, any bounded operator `T` satisfying `T ∘L R = R₁`
coincides with `douglasSigmaAdj R R₁`. -/
theorem eq_douglasSigmaAdj_of_comp_eq {T : H →L[ℂ] H}
    (hR : IsSelfAdjoint R) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) (hT : T ∘L R = R₁) :
    T = douglasSigmaAdj R R₁ := by
  have hbd : ∃ C : ℝ, ∀ x : H, ‖R₁ x‖ ≤ C * ‖R x‖ :=
    ⟨‖T‖, fun x ↦ by rw [← hT, comp_apply]; exact T.le_opNorm (R x)⟩
  exact eq_of_comp_eq_of_denseRange (denseRange_of_isSelfAdjoint_ker_eq_bot hR hker)
    (hT.trans (R₁.factorThru_comp hbd).symm)

/-- **Defect identity for `Σ*`.** When `R, R₁` are self-adjoint with `ker R = ⊥`,
`R ^ 2 - R₁ ^ 2 = p p†`, and `p = R q`, the Douglas contraction satisfies `1 - Σ ∘L Σ* = q q†`. -/
theorem one_sub_douglasSigma_comp_douglasSigmaAdj
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q) :
    1 - douglasSigma R R₁ ∘L douglasSigmaAdj R R₁ = InnerProductSpace.rankOne ℂ q q := by
  have hR₁_sq : R₁ ^ 2 = R ∘L (douglasSigma R R₁ ∘L douglasSigmaAdj R R₁) ∘L R := by
    calc R₁ ^ 2
        = (R ∘L douglasSigma R R₁) ∘L (douglasSigmaAdj R R₁ ∘L R) := by
          rw [sq, mul_def, self_comp_douglasSigma hR hR₁ hdiff,
            douglasSigmaAdj_comp_self hR hR₁ hdiff]
      _ = R ∘L (douglasSigma R R₁ ∘L douglasSigmaAdj R R₁) ∘L R := by simp only [comp_assoc]
  have hconj : R ∘L (1 - douglasSigma R R₁ ∘L douglasSigmaAdj R R₁) ∘L R =
      R ∘L InnerProductSpace.rankOne ℂ q q ∘L R := by
    rw [self_comp_rankOne_comp_self_of_isSelfAdjoint hR q, ← hp, ← hdiff, hR₁_sq, sq, mul_def,
      sub_comp, comp_sub, one_def, id_comp]
  have hinj : Function.Injective R := LinearMap.ker_eq_bot.mp hker
  refine eq_of_comp_eq_of_denseRange (denseRange_of_isSelfAdjoint_ker_eq_bot hR hker) ?_
  ext x; exact hinj (DFunLike.congr_fun hconj x)

private lemma norm_sq_sub_norm_douglasSigmaAdj_sq_of_defect
    (hdef : 1 - douglasSigma R R₁ ∘L douglasSigmaAdj R R₁ = InnerProductSpace.rankOne ℂ q q)
    (x : H) : ‖x‖ ^ 2 - ‖douglasSigmaAdj R R₁ x‖ ^ 2 = ‖⟪q, x⟫_ℂ‖ ^ 2 := by
  have hre := congrArg RCLike.re (congrArg (fun T : H →L[ℂ] H ↦ ⟪T x, x⟫_ℂ) hdef)
  have hlhs : RCLike.re ⟪(1 - douglasSigma R R₁ ∘L douglasSigmaAdj R R₁) x, x⟫_ℂ =
      ‖x‖ ^ 2 - ‖douglasSigmaAdj R R₁ x‖ ^ 2 := by
    rw [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub, douglasSigma_def,
      adjoint_inner_left, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have hrk : RCLike.re ⟪InnerProductSpace.rankOne ℂ q q x, x⟫_ℂ = ‖⟪q, x⟫_ℂ‖ ^ 2 := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_left, mul_comm, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simpa only [hlhs, hrk] using hre

/-- **Quadratic-form defect identity for `Σ*`.** Under `R ^ 2 - R₁ ^ 2 = p p†`, `ker R = ⊥`, and
`p = R q`, every `x : H` satisfies `‖x‖ ^ 2 - ‖douglasSigmaAdj R R₁ x‖ ^ 2 = ‖⟪q, x⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_sub_norm_douglasSigmaAdj_sq
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q) (x : H) :
    ‖x‖ ^ 2 - ‖douglasSigmaAdj R R₁ x‖ ^ 2 = ‖⟪q, x⟫_ℂ‖ ^ 2 :=
  norm_sq_sub_norm_douglasSigmaAdj_sq_of_defect
    (one_sub_douglasSigma_comp_douglasSigmaAdj hR hR₁ hker hdiff hp) x

/-- When `1 - Σ ∘L Σ* = q q†`, the defect vector `q` has norm at most `1` (`‖q‖ ≤ 1`). -/
theorem norm_le_one_of_one_sub_douglasSigma_comp_douglasSigmaAdj
    (hdef : 1 - douglasSigma R R₁ ∘L douglasSigmaAdj R R₁ = InnerProductSpace.rankOne ℂ q q) :
    ‖q‖ ≤ 1 := by
  have hreal := norm_sq_sub_norm_douglasSigmaAdj_sq_of_defect hdef q
  have hqq : ‖⟪q, q⟫_ℂ‖ ^ 2 = ‖q‖ ^ 4 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg q)]
    ring
  rw [hqq] at hreal
  by_cases hq : ‖q‖ = 0
  · linarith
  · have hpos : 0 < ‖q‖ ^ 2 := sq_pos_of_ne_zero hq
    have hle4 : ‖q‖ ^ 4 ≤ ‖q‖ ^ 2 := by linarith [sq_nonneg ‖douglasSigmaAdj R R₁ q‖]
    exact (sq_le_one_iff₀ (norm_nonneg q)).mp (by nlinarith)
end DouglasAndSigma

end Papers.arxiv_2203_10650

end
