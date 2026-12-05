module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Weyl Additive Eigenvalue Inequalities and Common-Eigenvector Equality Criterion

This module formalizes So's equality characterization for Weyl's additive eigenvalue inequalities
for sums $C = A + B$ of Hermitian matrices (over `ℝ` or `ℂ`), together with the two-sided
extremal eigenvalue bounds and common-eigenvector criteria, under standard Lean axioms.

## Main declarations

- **Equality criterion for Weyl's additive inequalities (`C = A + B`)**:
  `isHermitian_eigenvalues₀_add_le`, `isHermitian_eigenvalues₀_add_eq_iff`,
  `isHermitian_le_eigenvalues₀_add`, `isHermitian_le_eigenvalues₀_add_eq_iff`.
- **Two-sided min/max Weyl bounds and equality criteria**:
  `isHermitian_le_eigenvalues₀_add_last`, `isHermitian_eigenvalues₀_add_zero_le`,
  `isHermitian_eigenvalues₀_add_last_eq_iff`, `isHermitian_eigenvalues₀_add_zero_eq_iff`,
  `isHermitian_eigenvalues₀_le_add_of_posSemidef`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 300–312):
- Lemma 3.1 (Lines 300–308, So 1994): `isHermitian_eigenvalues₀_add_le`,
  `isHermitian_eigenvalues₀_add_eq_iff`, `isHermitian_le_eigenvalues₀_add`,
  `isHermitian_le_eigenvalues₀_add_eq_iff`.
- Immediate min/max corollary (Lines 309–312): `isHermitian_le_eigenvalues₀_add_last`,
  `isHermitian_eigenvalues₀_add_zero_le`, `isHermitian_eigenvalues₀_add_last_eq_iff`,
  `isHermitian_eigenvalues₀_add_zero_eq_iff`.

## Formalization Notes

None in Lines 300–312.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Operator-Level Weyl Equality Criteria -/

section OperatorWeylEquality

private lemma isSymmetric_apply_eq_of_mem_spanIndices_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {s : Set (Fin n)} {c : ℝ} (hc : ∀ i ∈ s, hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ (hT.eigenvectorBasis hn).spanIndices s)
    (heq : RCLike.re ⟪T x, x⟫_𝕜 = c * ‖x‖ ^ 2) :
    T x = (c : 𝕜) • x := by
  set b := hT.eigenvectorBasis hn
  have hsum_x : ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right x
  have hdiff : ∑ i : Fin n, (c - hT.eigenvalues hn i) * ‖b.repr x i‖ ^ 2 = 0 := by
    have hdiag := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x
    have hc_sum : c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 := by
      rw [← Finset.mul_sum, hsum_x]
    rw [← heq, hdiag] at hc_sum
    have hsub :
        (∑ i : Fin n, c * ‖b.repr x i‖ ^ 2) -
          ∑ i : Fin n, hT.eigenvalues hn i * ‖b.repr x i‖ ^ 2 = 0 := sub_eq_zero.mpr hc_sum.symm
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hsub
    ring
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (c - hT.eigenvalues hn i) * ‖b.repr x i‖ ^ 2 := fun i _ ↦ by
    by_cases hi : i ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg _)
    · rw [b.repr_eq_zero_of_mem_spanIndices hx hi]
      simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff
  apply b.repr.injective
  ext i
  have hi0 := hzero i (Finset.mem_univ i)
  have hTxi : (b.repr (T x)).ofLp i = (hT.eigenvalues hn i : 𝕜) * (b.repr x).ofLp i :=
    b.repr_apply_of_eigenbasis T (hT.apply_eigenvectorBasis hn) x i
  have hcxi : (b.repr ((c : 𝕜) • x)).ofLp i = (c : 𝕜) * (b.repr x).ofLp i := by
    simp [RCLike.real_smul_eq_coe_mul]
  change (b.repr (T x)).ofLp i = (b.repr ((c : 𝕜) • x)).ofLp i
  rw [hTxi, hcxi]
  rcases mul_eq_zero.mp hi0 with hval | hnorm
  · rw [sub_eq_zero.mp hval]
  · have hxi : (b.repr x).ofLp i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    simp [hxi]

private lemma isSymmetric_apply_eq_of_mem_spanIndices_ge {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {s : Set (Fin n)} {c : ℝ} (hc : ∀ i ∈ s, c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ (hT.eigenvectorBasis hn).spanIndices s)
    (heq : RCLike.re ⟪T x, x⟫_𝕜 = c * ‖x‖ ^ 2) :
    T x = (c : 𝕜) • x := by
  set b := hT.eigenvectorBasis hn
  have hsum_x : ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right x
  have hdiff : ∑ i : Fin n, (hT.eigenvalues hn i - c) * ‖b.repr x i‖ ^ 2 = 0 := by
    have hdiag := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x
    have hc_sum : c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 := by
      rw [← Finset.mul_sum, hsum_x]
    rw [← heq, hdiag] at hc_sum
    have hsub :
        (∑ i : Fin n, hT.eigenvalues hn i * ‖b.repr x i‖ ^ 2) -
          ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 = 0 := sub_eq_zero.mpr hc_sum
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hsub
    ring
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (hT.eigenvalues hn i - c) * ‖b.repr x i‖ ^ 2 := fun i _ ↦ by
    by_cases hi : i ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg _)
    · rw [b.repr_eq_zero_of_mem_spanIndices hx hi]
      simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff
  apply b.repr.injective
  ext i
  have hi0 := hzero i (Finset.mem_univ i)
  have hTxi : (b.repr (T x)).ofLp i = (hT.eigenvalues hn i : 𝕜) * (b.repr x).ofLp i :=
    b.repr_apply_of_eigenbasis T (hT.apply_eigenvectorBasis hn) x i
  have hcxi : (b.repr ((c : 𝕜) • x)).ofLp i = (c : 𝕜) * (b.repr x).ofLp i := by
    simp [RCLike.real_smul_eq_coe_mul]
  change (b.repr (T x)).ofLp i = (b.repr ((c : 𝕜) • x)).ofLp i
  rw [hTxi, hcxi]
  rcases mul_eq_zero.mp hi0 with hval | hnorm
  · rw [sub_eq_zero.mp hval]
  · have hxi : (b.repr x).ofLp i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    simp [hxi]

private lemma isSymmetric_eigenvalues_add_eq_iff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    {T S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {i j k : Fin n} (hk : (i : ℕ) + j ≤ k) :
    (hT.add hS).eigenvalues hn k = hT.eigenvalues hn i + hS.eigenvalues hn j ↔
      ∃ x : E, x ≠ 0 ∧ (T + S) x = ((hT.add hS).eigenvalues hn k : 𝕜) • x ∧
        T x = (hT.eigenvalues hn i : 𝕜) • x ∧ S x = (hS.eigenvalues hn j : 𝕜) • x := by
  constructor
  · intro heq
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.inf_inf_ne_bot_of_finrank_lt
        (U := ((hT.add hS).eigenvectorBasis hn).spanIndices ↑(Finset.Iic k))
        (V := (hT.eigenvectorBasis hn).spanIndices ↑(Finset.Ici i))
        (W := (hS.eigenvectorBasis hn).spanIndices ↑(Finset.Ici j))
        (by simp only [OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.card_Ici]; omega))
    obtain ⟨⟨hxTS, hxT⟩, hxS⟩ := hx
    have hlow := (hT.add hS).le_re_inner_apply_self_of_mem_spanIndices hn
      (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS
    have hTup := hT.re_inner_apply_self_le_of_mem_spanIndices hn
      (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT
    have hSup := hS.re_inner_apply_self_le_of_mem_spanIndices hn
      (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS
    have hsum :
        RCLike.re ⟪(T + S) x, x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 + RCLike.re ⟪S x, x⟫_𝕜 := by
      rw [LinearMap.add_apply, inner_add_left, map_add]
    have hmul :
        (hT.add hS).eigenvalues hn k * ‖x‖ ^ 2 =
          hT.eigenvalues hn i * ‖x‖ ^ 2 + hS.eigenvalues hn j * ‖x‖ ^ 2 := by
      rw [heq]; ring
    have heqTS : RCLike.re ⟪(T + S) x, x⟫_𝕜 = (hT.add hS).eigenvalues hn k * ‖x‖ ^ 2 := by
      linarith
    have heqT : RCLike.re ⟪T x, x⟫_𝕜 = hT.eigenvalues hn i * ‖x‖ ^ 2 := by linarith
    have heqS : RCLike.re ⟪S x, x⟫_𝕜 = hS.eigenvalues hn j * ‖x‖ ^ 2 := by linarith
    refine ⟨x, hx0, ?_, ?_, ?_⟩
    · exact isSymmetric_apply_eq_of_mem_spanIndices_ge (hT.add hS) hn
        (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS heqTS
    · exact isSymmetric_apply_eq_of_mem_spanIndices_le hT hn
        (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT heqT
    · exact isSymmetric_apply_eq_of_mem_spanIndices_le hS hn
        (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS heqS
  · rintro ⟨x, hx0, hxTS, hxT, hxS⟩
    have hcombine :
        ((hT.add hS).eigenvalues hn k : 𝕜) • x =
          ((hT.eigenvalues hn i + hS.eigenvalues hn j : ℝ) : 𝕜) • x := by
      rw [← hxTS, LinearMap.add_apply, hxT, hxS, RCLike.ofReal_add, add_smul]
    have hdiff :
        (((hT.add hS).eigenvalues hn k - (hT.eigenvalues hn i + hS.eigenvalues hn j) : ℝ) :
          𝕜) • x = 0 := by
      rw [RCLike.ofReal_sub, sub_smul, hcombine, sub_self]
    rcases smul_eq_zero.mp hdiff with hcoef | hx_zero
    · have hreal :
          (hT.add hS).eigenvalues hn k - (hT.eigenvalues hn i + hS.eigenvalues hn j) = 0 := by
        exact_mod_cast hcoef
      exact sub_eq_zero.mp hreal
    · exact absurd hx_zero hx0

private lemma isSymmetric_le_eigenvalues_add_eq_iff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    {T S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {i j k : Fin n} (hk : (k : ℕ) + n ≤ i + j + 1) :
    hT.eigenvalues hn i + hS.eigenvalues hn j = (hT.add hS).eigenvalues hn k ↔
      ∃ x : E, x ≠ 0 ∧ (T + S) x = ((hT.add hS).eigenvalues hn k : 𝕜) • x ∧
        T x = (hT.eigenvalues hn i : 𝕜) • x ∧ S x = (hS.eigenvalues hn j : 𝕜) • x := by
  constructor
  · intro heq
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.inf_inf_ne_bot_of_finrank_lt
        (U := ((hT.add hS).eigenvectorBasis hn).spanIndices ↑(Finset.Ici k))
        (V := (hT.eigenvectorBasis hn).spanIndices ↑(Finset.Iic i))
        (W := (hS.eigenvectorBasis hn).spanIndices ↑(Finset.Iic j))
        (by simp only [OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.card_Ici]; omega))
    obtain ⟨⟨hxTS, hxT⟩, hxS⟩ := hx
    have hup := (hT.add hS).re_inner_apply_self_le_of_mem_spanIndices hn
      (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS
    have hTlow := hT.le_re_inner_apply_self_of_mem_spanIndices hn
      (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT
    have hSlow := hS.le_re_inner_apply_self_of_mem_spanIndices hn
      (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS
    have hsum :
        RCLike.re ⟪(T + S) x, x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 + RCLike.re ⟪S x, x⟫_𝕜 := by
      rw [LinearMap.add_apply, inner_add_left, map_add]
    have hmul :
        (hT.add hS).eigenvalues hn k * ‖x‖ ^ 2 =
          hT.eigenvalues hn i * ‖x‖ ^ 2 + hS.eigenvalues hn j * ‖x‖ ^ 2 := by
      rw [← heq]; ring
    have heqTS : RCLike.re ⟪(T + S) x, x⟫_𝕜 = (hT.add hS).eigenvalues hn k * ‖x‖ ^ 2 := by
      linarith
    have heqT : RCLike.re ⟪T x, x⟫_𝕜 = hT.eigenvalues hn i * ‖x‖ ^ 2 := by linarith
    have heqS : RCLike.re ⟪S x, x⟫_𝕜 = hS.eigenvalues hn j * ‖x‖ ^ 2 := by linarith
    refine ⟨x, hx0, ?_, ?_, ?_⟩
    · exact isSymmetric_apply_eq_of_mem_spanIndices_le (hT.add hS) hn
        (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS heqTS
    · exact isSymmetric_apply_eq_of_mem_spanIndices_ge hT hn
        (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT heqT
    · exact isSymmetric_apply_eq_of_mem_spanIndices_ge hS hn
        (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS heqS
  · rintro ⟨x, hx0, hxTS, hxT, hxS⟩
    have hcombine :
        ((hT.add hS).eigenvalues hn k : 𝕜) • x =
          ((hT.eigenvalues hn i + hS.eigenvalues hn j : ℝ) : 𝕜) • x := by
      rw [← hxTS, LinearMap.add_apply, hxT, hxS, RCLike.ofReal_add, add_smul]
    have hdiff :
        (((hT.add hS).eigenvalues hn k - (hT.eigenvalues hn i + hS.eigenvalues hn j) : ℝ) :
          𝕜) • x = 0 := by
      rw [RCLike.ofReal_sub, sub_smul, hcombine, sub_self]
    rcases smul_eq_zero.mp hdiff with hcoef | hx_zero
    · have hreal :
          (hT.add hS).eigenvalues hn k - (hT.eigenvalues hn i + hS.eigenvalues hn j) = 0 := by
        exact_mod_cast hcoef
      exact (sub_eq_zero.mp hreal).symm
    · exact absurd hx_zero hx0

end OperatorWeylEquality

/-! ### 2. Matrix-Level Weyl Inequalities and Equality Characterization -/

section MatrixWeylEquality

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Weyl's additive inequality**, upper form: for Hermitian matrices `A` and `B` and
zero-based indices with `i + j ≤ k`, `λ_k(A + B) ≤ λ_i(A) + λ_j(B)`. -/
theorem isHermitian_eigenvalues₀_add_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  hA.eigenvalues₀_add_le hB hk

/-- **Weyl's additive inequality**, lower form: for Hermitian matrices `A` and `B` and
zero-based indices with `k + |ι| ≤ i + j + 1`, `λ_i(A) + λ_j(B) ≤ λ_k(A + B)`. -/
theorem isHermitian_le_eigenvalues₀_add {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k :=
  hA.le_eigenvalues₀_add hB hk

private lemma euclideanLin_eigenvector_iff {A : Matrix ι ι 𝕜} {μ : ℝ} {x : EuclideanSpace 𝕜 ι} :
    Matrix.toEuclideanLin A x = (μ : 𝕜) • x ↔ A *ᵥ x.ofLp = μ • x.ofLp := by
  constructor
  · intro hx
    have hfun := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp) hx
    simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using hfun
  · intro hx
    apply (WithLp.equiv 2 (ι → 𝕜)).injective
    simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using hx

/-- **So's equality characterization for Weyl's upper inequality**: for Hermitian matrices
`A` and `B` with `i + j ≤ k`, `(A + B)` attains `λ_k(A + B) = λ_i(A) + λ_j(B)` if and only if
there exists a nonzero common eigenvector `x : ι → 𝕜` of `A + B`, `A`, and `B` with eigenvalues
`λ_k(A + B)`, `λ_i(A)`, and `λ_j(B)`. -/
theorem isHermitian_eigenvalues₀_add_eq_iff {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k = hA.eigenvalues₀ i + hB.eigenvalues₀ j ↔
      ∃ x : ι → 𝕜, x ≠ 0 ∧
        (A + B) *ᵥ x = (hA.add hB).eigenvalues₀ k • x ∧
        A *ᵥ x = hA.eigenvalues₀ i • x ∧
        B *ᵥ x = hB.eigenvalues₀ j • x := by
  have hA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hAB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  have hcongr :
      (hA'.add hB').eigenvalues finrank_euclideanSpace =
        hAB'.eigenvalues finrank_euclideanSpace :=
    LinearMap.IsSymmetric.eigenvalues_congr
      (map_add Matrix.toEuclideanLin A B).symm (hA'.add hB') hAB' finrank_euclideanSpace
  have hiff := isSymmetric_eigenvalues_add_eq_iff hA' hB' finrank_euclideanSpace hk
  change _ ↔ _ at hiff
  rw [show hA'.eigenvalues finrank_euclideanSpace i = hA.eigenvalues₀ i from rfl,
    show hB'.eigenvalues finrank_euclideanSpace j = hB.eigenvalues₀ j from rfl,
    hcongr,
    show hAB'.eigenvalues finrank_euclideanSpace k = (hA.add hB).eigenvalues₀ k from rfl] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hxAB, hxA, hxB⟩
    refine ⟨x.ofLp, fun h0 ↦ hx0 (PiLp.ext (congrFun h0)), ?_, ?_, ?_⟩
    · have hxAB' : Matrix.toEuclideanLin (A + B) x = ((hA.add hB).eigenvalues₀ k : 𝕜) • x := by
        simpa [map_add] using hxAB
      exact euclideanLin_eigenvector_iff.mp hxAB'
    · exact euclideanLin_eigenvector_iff.mp hxA
    · exact euclideanLin_eigenvector_iff.mp hxB
  · rintro ⟨x, hx0, hxAB, hxA, hxB⟩
    refine ⟨WithLp.toLp 2 x,
      fun h0 ↦ hx0 (funext fun u ↦ congrFun (congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp) h0) u),
      ?_, ?_, ?_⟩
    · rw [LinearMap.add_apply, ← LinearMap.add_apply (Matrix.toEuclideanLin A),
        ← map_add Matrix.toEuclideanLin A B]
      exact euclideanLin_eigenvector_iff.mpr hxAB
    · exact euclideanLin_eigenvector_iff.mpr hxA
    · exact euclideanLin_eigenvector_iff.mpr hxB

/-- **So's equality characterization for Weyl's lower inequality**: for Hermitian matrices
`A` and `B` with `k + |ι| ≤ i + j + 1`, `λ_i(A) + λ_j(B) = λ_k(A + B)` if and only if
there exists a nonzero common eigenvector `x : ι → 𝕜` of `A + B`, `A`, and `B` with eigenvalues
`λ_k(A + B)`, `λ_i(A)`, and `λ_j(B)`. -/
theorem isHermitian_le_eigenvalues₀_add_eq_iff {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j = (hA.add hB).eigenvalues₀ k ↔
      ∃ x : ι → 𝕜, x ≠ 0 ∧
        (A + B) *ᵥ x = (hA.add hB).eigenvalues₀ k • x ∧
        A *ᵥ x = hA.eigenvalues₀ i • x ∧
        B *ᵥ x = hB.eigenvalues₀ j • x := by
  have hA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hAB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  have hcongr :
      (hA'.add hB').eigenvalues finrank_euclideanSpace =
        hAB'.eigenvalues finrank_euclideanSpace :=
    LinearMap.IsSymmetric.eigenvalues_congr
      (map_add Matrix.toEuclideanLin A B).symm (hA'.add hB') hAB' finrank_euclideanSpace
  have hiff := isSymmetric_le_eigenvalues_add_eq_iff hA' hB' finrank_euclideanSpace hk
  change _ ↔ _ at hiff
  rw [show hA'.eigenvalues finrank_euclideanSpace i = hA.eigenvalues₀ i from rfl,
    show hB'.eigenvalues finrank_euclideanSpace j = hB.eigenvalues₀ j from rfl,
    hcongr,
    show hAB'.eigenvalues finrank_euclideanSpace k = (hA.add hB).eigenvalues₀ k from rfl] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hxAB, hxA, hxB⟩
    refine ⟨x.ofLp, fun h0 ↦ hx0 (PiLp.ext (congrFun h0)), ?_, ?_, ?_⟩
    · have hxAB' : Matrix.toEuclideanLin (A + B) x = ((hA.add hB).eigenvalues₀ k : 𝕜) • x := by
        simpa [map_add] using hxAB
      exact euclideanLin_eigenvector_iff.mp hxAB'
    · exact euclideanLin_eigenvector_iff.mp hxA
    · exact euclideanLin_eigenvector_iff.mp hxB
  · rintro ⟨x, hx0, hxAB, hxA, hxB⟩
    refine ⟨WithLp.toLp 2 x,
      fun h0 ↦ hx0 (funext fun u ↦ congrFun (congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp) h0) u),
      ?_, ?_, ?_⟩
    · rw [LinearMap.add_apply, ← LinearMap.add_apply (Matrix.toEuclideanLin A),
        ← map_add Matrix.toEuclideanLin A B]
      exact euclideanLin_eigenvector_iff.mpr hxAB
    · exact euclideanLin_eigenvector_iff.mpr hxA
    · exact euclideanLin_eigenvector_iff.mpr hxB

/-- Lower extremal Weyl bound: `λ_i(A) + λ_{min}(B) ≤ λ_i(A + B)` for Hermitian `A` and `B`. -/
theorem isHermitian_le_eigenvalues₀_add_last [Nonempty ι] {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i +
        hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (hA.add hB).eigenvalues₀ i :=
  isHermitian_le_eigenvalues₀_add hA hB (by dsimp; omega)

/-- Equality characterization in `λ_i(A) + λ_{min}(B) = λ_i(A + B)`. -/
theorem isHermitian_eigenvalues₀_add_last_eq_iff [Nonempty ι] {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i +
        hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (hA.add hB).eigenvalues₀ i ↔
      ∃ x : ι → 𝕜, x ≠ 0 ∧
        (A + B) *ᵥ x = (hA.add hB).eigenvalues₀ i • x ∧
        A *ᵥ x = hA.eigenvalues₀ i • x ∧
        B *ᵥ x =
          hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x :=
  isHermitian_le_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)

/-- Upper extremal Weyl bound: `λ_i(A + B) ≤ λ_i(A) + λ_{max}(B)` for Hermitian `A` and `B`. -/
theorem isHermitian_eigenvalues₀_add_zero_le [Nonempty ι] {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    (hA.add hB).eigenvalues₀ i ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  isHermitian_eigenvalues₀_add_le hA hB (by dsimp; omega)

/-- Equality characterization in `λ_i(A + B) = λ_i(A) + λ_{max}(B)`. -/
theorem isHermitian_eigenvalues₀_add_zero_eq_iff [Nonempty ι] {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    (hA.add hB).eigenvalues₀ i = hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      ∃ x : ι → 𝕜, x ≠ 0 ∧
        (A + B) *ᵥ x = (hA.add hB).eigenvalues₀ i • x ∧
        A *ᵥ x = hA.eigenvalues₀ i • x ∧
        B *ᵥ x = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x :=
  isHermitian_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)

section PosSemidefMonotonicity

open scoped ComplexOrder

/-- Adding a positive semidefinite Hermitian matrix `B` does not decrease any sorted eigenvalue of a
Hermitian matrix `A`. -/
theorem isHermitian_eigenvalues₀_le_add_of_posSemidef {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ (hA.add hB.isHermitian).eigenvalues₀ i := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact Fin.elim0 (i.cast (Fintype.card_eq_zero_iff.mpr hE))
  · have hi := isHermitian_le_eigenvalues₀_add_last hA hB.isHermitian i
    have hnn := hB.eigenvalues₀_nonneg
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    linarith

end PosSemidefMonotonicity

end MatrixWeylEquality

end Papers.arxiv_2204_03787
