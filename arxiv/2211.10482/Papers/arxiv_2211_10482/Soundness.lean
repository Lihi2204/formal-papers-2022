module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10482.ReductionProps

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 & Section 6.2: Soundness of Special-Case Structure Inference Rules (`arXiv:2211.10482`)

This module formalizes the five special-case structure inference rules and the default rule of
Figure 9 (`main.tex:702-758, 792`) together with their parts of the Main Soundness Theorem
(`main.tex:1122-1126`) in *Compiling Structured Tensor Algebra* (`arXiv:2211.10482`):

- **Rule 1 (Self outer product, `main.tex:709-716`)**: concrete counterexamples refuting both
  the literal fourth term `(y = y') * (z = z') * (y > z)` (`literal_rule1_counterexample`) and
  unsorted terms 1–3 when `M_R ≠ 0` (`literal_rule1_swapped_term4_still_fails_with_MR`), plus
  the sharp repaired rule over any linearly ordered finite index type (`rule1SelfOuterSolution`,
  `soundness_rule1_selfOuter`, `rule1SelfOuterSolution_isTight`).
- **Rule 2 (Disjoint outer product, `main.tex:720-725`)**: unconditional soundness for both
  `projImpl` and tight `exactImpl`.
- **Rule 3 (Identical-structure addition, `main.tex:732-736`)**: cancellation counterexample for
  exact support `⌊P_T(T)⌋`, unconditional soundness for `projImpl`, and tightness under
  non-cancellation.
- **Rule 4 (Direct sum, `main.tex:742-747`)**: unconditional soundness for both `projImpl` and
  tight `exactImpl`, index-equivalence transport `ReductionSolution.reindex`, and the
  `Fin (m + n)` index-shift specialization.
- **Rule 5 (Constant indicator box tensor, `main.tex:753-757`)**: unconditional tight soundness
  for nonempty boxes (`∀ j, b j < c j ∧ b j < dims j`), plus the empty-box exact-support
  counterexample.
- **Default rule (`main.tex:792`)**: unconditional tight soundness.
-/

public section

namespace Papers.arxiv_2211_10482

open scoped Matrix Kronecker

section Rule1SelfOuter

/-- Literal unique-set formula from Figure 9 Rule 1 (`main.tex:711`). -/
@[expose] public noncomputable def literalRule1Unique {ι : Type*} [LinearOrder ι] (M_U : ι → ℝ) :
    ι × ι → ℝ :=
  fun p ↦ propInd (M_U p.1 = 1 ∧ M_U p.2 = 1 ∧ p.1 ≤ p.2)

public theorem literalRule1Unique_apply {ι : Type*} [LinearOrder ι] (M_U : ι → ℝ) (y z : ι) :
    literalRule1Unique M_U (y, z) = propInd (M_U y = 1 ∧ M_U z = 1 ∧ y ≤ z) := by
  rfl

/-- Literal redundancy-map formula from Figure 9 Rule 1 (`main.tex:712-715`), where the fourth
disjunct literally writes `(y = y') * (z = z') * (y > z)`. -/
@[expose] public noncomputable def literalRule1Redundancy {ι : Type*} [LinearOrder ι]
    (M_U : ι → ℝ) (M_R : Matrix ι ι ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun p q ↦
    propInd
      ((M_R p.1 q.1 = 1 ∧ M_R p.2 q.2 = 1) ∨
       (M_U p.1 = 1 ∧ p.1 = q.1 ∧ M_R p.2 q.2 = 1) ∨
       (M_R p.1 q.1 = 1 ∧ M_U p.2 = 1 ∧ p.2 = q.2) ∨
       (M_U p.1 = 1 ∧ p.1 = q.1 ∧ M_U p.2 = 1 ∧ p.2 = q.2 ∧ p.2 < p.1))

public theorem literalRule1Redundancy_apply {ι : Type*} [LinearOrder ι]
    (M_U : ι → ℝ) (M_R : Matrix ι ι ℝ) (y z y' z' : ι) :
    literalRule1Redundancy M_U M_R (y, z) (y', z') =
      propInd
        ((M_R y y' = 1 ∧ M_R z z' = 1) ∨
         (M_U y = 1 ∧ y = y' ∧ M_R z z' = 1) ∨
         (M_R y y' = 1 ∧ M_U z = 1 ∧ z = z') ∨
         (M_U y = 1 ∧ y = y' ∧ M_U z = 1 ∧ z = z' ∧ z < y)) := by
  rfl

/-- Variant of Figure 9 Rule 1 where only Term 4 is swapped to `(y' = z) * (z' = y)`, leaving
Terms 1–3 uncanonicalized. -/
@[expose] public noncomputable def term4SwappedRule1Redundancy {ι : Type*} [LinearOrder ι]
    (M_U : ι → ℝ) (M_R : Matrix ι ι ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun p q ↦
    propInd
      ((M_R p.1 q.1 = 1 ∧ M_R p.2 q.2 = 1) ∨
       (M_U p.1 = 1 ∧ p.1 = q.1 ∧ M_R p.2 q.2 = 1) ∨
       (M_R p.1 q.1 = 1 ∧ M_U p.2 = 1 ∧ p.2 = q.2) ∨
       (M_U p.1 = 1 ∧ q.1 = p.2 ∧ M_U p.2 = 1 ∧ q.2 = p.1 ∧ p.2 < p.1))

public theorem term4SwappedRule1Redundancy_apply {ι : Type*} [LinearOrder ι]
    (M_U : ι → ℝ) (M_R : Matrix ι ι ℝ) (y z y' z' : ι) :
    term4SwappedRule1Redundancy M_U M_R (y, z) (y', z') =
      propInd
        ((M_R y y' = 1 ∧ M_R z z' = 1) ∨
         (M_U y = 1 ∧ y = y' ∧ M_R z z' = 1) ∨
         (M_R y y' = 1 ∧ M_U z = 1 ∧ z = z') ∨
         (M_U y = 1 ∧ y' = z ∧ M_U z = 1 ∧ z' = y ∧ z < y)) := by
  rfl

/-- Counterexample to literal Figure 9 Rule 1 (`main.tex:709-716`) and Example `main.tex:1028-1029`:
for `M = (1, 1)` on `Fin 2` with the identity tight solution (`M_U = (1, 1)`, `M_R = 0`), the
literal Rule 1 redundancy map fails reconstruction Property (5) at `(1, 0)`. -/
public theorem literal_rule1_counterexample :
    ∃ (M : Fin 2 → ℝ) (solM : ReductionSolution M),
      solM.IsTight ∧
      tensorOuter M M ≠
        tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) +
          literalRule1Redundancy (projImpl solM).U (projImpl solM).R *ᵥ
            tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) := by
  let M : Fin 2 → ℝ := fun _ ↦ 1
  let solM : ReductionSolution M :=
    { R := Matrix.diagonal fun _ ↦ 1
      P := Matrix.diagonal fun _ ↦ 1
      isPartialInj_R := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isPartialInjRel
      isCoordProj_P := isCoordProj_diagonal fun _ ↦ Or.inr rfl
      reconstruct := by ext i; simp [M]
      proj_comp_recon := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem
      recon_comp_proj := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem }
  refine ⟨M, solM, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext i
    have h1 : (solM.P *ᵥ M) i = 1 := by simp [solM, M]
    rw [forget_apply_of_ne_zero (by rw [h1]; norm_num)]
    simp [solM]
  · intro hrec
    have h10 := congrFun hrec (1, 0)
    have hT10 : tensorOuter M M (1, 0) = 1 := by simp [tensorOuter_apply, M]
    have hU10 : literalRule1Unique (projImpl solM).U (1, 0) = 0 := by
      rw [literalRule1Unique, propInd_of_neg]
      intro h
      exact absurd h.2.2 (by decide)
    have hTC10 : tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) (1, 0) =
        0 := by
      rw [tensorHadamard_apply, hU10, zero_mul]
    have hTRmul : (literalRule1Redundancy (projImpl solM).U (projImpl solM).R *ᵥ
        tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M)) (1, 0) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q = (1, 0)
      · rw [hq, hTC10, mul_zero]
      · have hR : literalRule1Redundancy (projImpl solM).U (projImpl solM).R (1, 0) q = 0 := by
          rw [literalRule1Redundancy, Matrix.of_apply, propInd_of_neg]
          simp only [projImpl_R, solM, sub_self, Matrix.zero_apply, zero_ne_one, false_and,
            and_false, false_or]
          rintro ⟨_, h1, _, h2, _⟩
          exact hq (Prod.ext h1.symm h2.symm)
        rw [hR, zero_mul]
    rw [hT10, Pi.add_apply, hTC10, hTRmul] at h10
    norm_num at h10

/-- Counterexample showing that even after swapping Term 4 to `(y' = z) * (z' = y)`, Terms 1–3
of literal Figure 9 Rule 1 still fail reconstruction when `M_R ≠ 0`: for `M = (1, 2, 1)` on `Fin 3`
with `M_U = (1, 1, 0)` and `M_R(2, 0) = 1`, entry `(1, 2)` is mapped to `(1, 0) ∉ T_U`. -/
public theorem literal_rule1_swapped_term4_still_fails_with_MR :
    ∃ (M : Fin 3 → ℝ) (solM : ReductionSolution M),
      solM.IsTight ∧
      tensorOuter M M ≠
        tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) +
          term4SwappedRule1Redundancy (projImpl solM).U (projImpl solM).R *ᵥ
            tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) := by
  let M : Fin 3 → ℝ := fun i ↦ if i = 1 then 2 else 1
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i ↦ if i = 2 then 0 else 1
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 then (if j = 0 then 1 else 0) else (if j = i then 1 else 0)
  let solM : ReductionSolution M :=
    { R := R
      P := P
      isPartialInj_R := by
        constructor
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [R]
        · intro i
          fin_cases i <;> simp [R]
      isCoordProj_P := isCoordProj_diagonal fun i ↦ by fin_cases i <;> simp
      reconstruct := by
        ext i
        fin_cases i <;> simp [R, P, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      proj_comp_recon := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [R, P, Matrix.diagonal_mul]
      recon_comp_proj := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [R, P, Matrix.mul_diagonal] }
  refine ⟨M, solM, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext i
    have hPM : ∀ k : Fin 3, (solM.P *ᵥ M) k = (if k = 2 then 0 else 1) * M k := fun k ↦ by
      simp [solM, P, Matrix.mulVec_diagonal]
    fin_cases i
    · rw [forget_apply_of_ne_zero (by rw [hPM]; simp [M])]
      simp [solM, P]
    · rw [forget_apply_of_ne_zero (by rw [hPM]; simp [M])]
      simp [solM, P]
    · rw [forget_apply_of_eq_zero (by rw [hPM]; simp)]
      simp [solM, P]
  · intro hrec
    have h12 := congrFun hrec (1, 2)
    have hT12 : tensorOuter M M (1, 2) = 2 := by simp [tensorOuter_apply, M]
    have hU2 : (projImpl solM).U 2 = 0 := by simp [projImpl_U, solM, P]
    have hU12 : literalRule1Unique (projImpl solM).U (1, 2) = 0 := by
      rw [literalRule1Unique, propInd_of_neg]
      intro h
      rw [hU2] at h
      norm_num at h
    have hTC12 : tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) (1, 2) =
        0 := by
      rw [tensorHadamard_apply, hU12, zero_mul]
    have hTC10 : tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M) (1, 0) =
        0 := by
      rw [tensorHadamard_apply, literalRule1Unique, propInd_of_neg, zero_mul]
      intro h
      exact absurd h.2.2 (by decide)
    have hTRmul : (term4SwappedRule1Redundancy (projImpl solM).U (projImpl solM).R *ᵥ
        tensorHadamard (literalRule1Unique (projImpl solM).U) (tensorOuter M M)) (1, 2) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q = (1, 0)
      · rw [hq, hTC10, mul_zero]
      · have hR : term4SwappedRule1Redundancy (projImpl solM).U (projImpl solM).R (1, 2) q = 0 := by
          rw [term4SwappedRule1Redundancy, Matrix.of_apply, propInd_of_neg]
          rcases q with ⟨q1, q2⟩
          rintro (⟨hm1, _⟩ | ⟨_, h1, hm2⟩ | ⟨hm1, _⟩ | ⟨_, _, hu2, _⟩)
          · have : (projImpl solM).R 1 q1 = 0 := by
              rw [projImpl_R]; fin_cases q1 <;> simp [solM, R, P]
            linarith
          · have hq2 : q2 = 0 := by
              rw [projImpl_R] at hm2
              fin_cases q2
              · rfl
              · simp [solM, R, P] at hm2
              · simp [solM, R, P] at hm2
            exact hq (Prod.ext h1.symm hq2)
          · have : (projImpl solM).R 1 q1 = 0 := by
              rw [projImpl_R]; fin_cases q1 <;> simp [solM, R, P]
            linarith
          · rw [hU2] at hu2; norm_num at hu2
        rw [hR, zero_mul]
    rw [hT12, Pi.add_apply, hTC12, hTRmul] at h12
    norm_num at h12

/-- Symmetrization coordinate projection `P_sym` keeping pairs `(y, z)` with `y ≤ z`. -/
@[expose] public def symmProj (ι : Type*) [LinearOrder ι] : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.diagonal fun p : ι × ι ↦ if p.1 ≤ p.2 then 1 else 0

public theorem symmProj_apply {ι : Type*} [LinearOrder ι] (p q : ι × ι) :
    symmProj ι p q = if p = q then (if p.1 ≤ p.2 then 1 else 0) else 0 := by
  by_cases h : p = q
  · subst h
    simp [symmProj]
  · simp [symmProj, h]

/-- Symmetrization partial injective relation `R_sym` mapping `(y, z)` to `(min y z, max y z)`. -/
@[expose] public def symmRecon (ι : Type*) [LinearOrder ι] : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun p q : ι × ι ↦
    if p.1 ≤ p.2 then (if q = p then 1 else 0)
    else (if q = (p.2, p.1) then 1 else 0)

public theorem symmRecon_apply {ι : Type*} [LinearOrder ι] (p q : ι × ι) :
    symmRecon ι p q =
      if p.1 ≤ p.2 then (if q = p then 1 else 0)
      else (if q = (p.2, p.1) then 1 else 0) := by
  rfl

public theorem isCoordProj_symmProj (ι : Type*) [LinearOrder ι] :
    IsCoordProj (symmProj ι) :=
  isCoordProj_diagonal fun p ↦ by split_ifs <;> simp

public theorem isPartialInjRel_symmRecon (ι : Type*) [Fintype ι] [LinearOrder ι] :
    IsPartialInjRel (symmRecon ι) := by
  constructor
  · intro p q
    simp only [symmRecon, Matrix.of_apply]
    split_ifs <;> simp
  · intro p
    simp only [symmRecon, Matrix.of_apply]
    split_ifs with hle
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    · rw [Finset.sum_eq_single (p.2, p.1)]
      · simp
      · intro q _ hq
        simp [hq]
      · intro hp
        exact absurd (Finset.mem_univ _) hp

private theorem symmRecon_mulVec_symmProj {ι : Type*} [Fintype ι] [LinearOrder ι] (A : ι → ℝ) :
    symmRecon ι *ᵥ (symmProj ι *ᵥ tensorOuter A A) = tensorOuter A A := by
  ext ⟨y, z⟩
  have hdiag : ∀ p : ι × ι,
      (symmProj ι *ᵥ tensorOuter A A) p = (if p.1 ≤ p.2 then 1 else 0) * (A p.1 * A p.2) :=
    fun ⟨a, b⟩ ↦ by rw [symmProj, Matrix.mulVec_diagonal, tensorOuter_apply]
  rw [tensorOuter_apply]
  simp only [Matrix.mulVec, dotProduct, symmRecon, Matrix.of_apply]
  by_cases hle : y ≤ z
  · rw [Finset.sum_eq_single (y, z)]
    · have hd := hdiag (y, z)
      simp only [Matrix.mulVec, dotProduct] at hd
      rw [hd]
      simp [hle]
    · intro q _ hq
      simp [hle, hq]
    · intro hp
      exact absurd (Finset.mem_univ _) hp
  · have hzy : z ≤ y := le_of_not_ge hle
    rw [Finset.sum_eq_single (z, y)]
    · have hd := hdiag (z, y)
      simp only [Matrix.mulVec, dotProduct] at hd
      rw [hd]
      simp only [hle, ↓reduceIte, hzy, one_mul]
      exact mul_comm (A z) (A y)
    · intro q _ hq
      simp [hle, hq]
    · intro hp
      exact absurd (Finset.mem_univ _) hp

private theorem symmProj_mul_symmRecon {ι : Type*} [Fintype ι] [LinearOrder ι] :
    symmProj ι * symmRecon ι = symmProj ι := by
  ext ⟨y, z⟩ q
  simp only [symmProj, symmRecon, Matrix.diagonal_mul, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hle : y ≤ z
  · by_cases hq : (y, z) = q
    · subst hq
      simp [hle]
    · simp [hle, hq, Ne.symm hq]
  · simp [hle]

private theorem symmRecon_mul_symmProj {ι : Type*} [Fintype ι] [LinearOrder ι] :
    symmRecon ι * symmProj ι = symmRecon ι := by
  ext ⟨y, z⟩ ⟨u, v⟩
  simp only [symmProj, symmRecon, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hle : y ≤ z
  · by_cases hq : (u, v) = (y, z)
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      simp [hle]
    · simp [hle, hq]
  · have hzy : z ≤ y := le_of_not_ge hle
    by_cases hq : (u, v) = (z, y)
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      simp [hle, hzy]
    · simp [hle, hq]

private theorem symmRecon_mul_kronecker_diag {ι : Type*} [Fintype ι] [LinearOrder ι] (u : ι → ℝ) :
    symmRecon ι * (Matrix.diagonal u ⊗ₖ Matrix.diagonal u) =
      (Matrix.diagonal u ⊗ₖ Matrix.diagonal u) * symmRecon ι := by
  ext ⟨y, z⟩ ⟨a, b⟩
  rw [Matrix.diagonal_kronecker_diagonal]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, symmRecon, Matrix.of_apply]
  by_cases hle : y ≤ z
  · by_cases hq : (a, b) = (y, z)
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      simp [hle]
    · simp [hle, hq]
  · by_cases hq : (a, b) = (z, y)
    · have hcomm : u y * u z = u z * u y := mul_comm (u y) (u z)
      rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      simp only [hle, ↓reduceIte, one_mul, mul_one]
      exact hcomm.symm
    · simp [hle, hq]

/-- Repaired Rule 1 (`main.tex:709-716`, `main.tex:1137`): given any `solM : ReductionSolution M`
over a linearly ordered finite index type `ι`, composing `solM ⊗ solM` with `(R_sym, P_sym)`
yields a compatible `ReductionSolution (tensorOuter M M)`. -/
public def rule1SelfOuterSolution {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : ι → ℝ} (solM : ReductionSolution M) :
    ReductionSolution (tensorOuter M M) where
  R := (solM.R ⊗ₖ solM.R) * symmRecon ι
  P := symmProj ι * (solM.P ⊗ₖ solM.P)
  isPartialInj_R := (solM.isPartialInj_R.kronecker solM.isPartialInj_R).comp
    (isPartialInjRel_symmRecon ι)
  isCoordProj_P := by
    have hPdiag := solM.isCoordProj_P.eq_diagonal_diag
    rw [hPdiag, Matrix.diagonal_kronecker_diagonal, symmProj, Matrix.diagonal_mul_diagonal]
    refine isCoordProj_diagonal fun ⟨a, b⟩ ↦ ?_
    dsimp only [Pi.mul_apply]
    rcases solM.isCoordProj_P.diag_eq_zero_or_one a with h1 | h1 <;>
      rcases solM.isCoordProj_P.diag_eq_zero_or_one b with h2 | h2 <;>
      by_cases hle : a ≤ b <;>
      simp only [h1, h2, hle, ↓reduceIte] <;> norm_num
  reconstruct := by
    rw [← Matrix.mulVec_mulVec _ (solM.R ⊗ₖ solM.R),
      ← Matrix.mulVec_mulVec _ (symmProj ι), kronecker_mulVec_tensorOuter,
      symmRecon_mulVec_symmProj, kronecker_mulVec_tensorOuter, solM.reconstruct]
  proj_comp_recon := by
    have hPdiag := solM.isCoordProj_P.eq_diagonal_diag
    have hPR : (solM.P ⊗ₖ solM.P) * (solM.R ⊗ₖ solM.R) = solM.P ⊗ₖ solM.P := by
      rw [← Matrix.mul_kronecker_mul, solM.proj_comp_recon]
    calc
      symmProj ι * (solM.P ⊗ₖ solM.P) * ((solM.R ⊗ₖ solM.R) * symmRecon ι)
        = symmProj ι * ((solM.P ⊗ₖ solM.P) * (solM.R ⊗ₖ solM.R)) * symmRecon ι := by
          simp only [Matrix.mul_assoc]
      _ = symmProj ι * (solM.P ⊗ₖ solM.P) * symmRecon ι := by rw [hPR]
      _ = symmProj ι * ((solM.P ⊗ₖ solM.P) * symmRecon ι) := by simp only [Matrix.mul_assoc]
      _ = symmProj ι * (symmRecon ι * (solM.P ⊗ₖ solM.P)) := by
          rw [hPdiag, symmRecon_mul_kronecker_diag]
      _ = (symmProj ι * symmRecon ι) * (solM.P ⊗ₖ solM.P) := by simp only [Matrix.mul_assoc]
      _ = symmProj ι * (solM.P ⊗ₖ solM.P) := by rw [symmProj_mul_symmRecon]
  recon_comp_proj := by
    have hPdiag := solM.isCoordProj_P.eq_diagonal_diag
    have hRP : (solM.R ⊗ₖ solM.R) * (solM.P ⊗ₖ solM.P) = solM.R ⊗ₖ solM.R := by
      rw [← Matrix.mul_kronecker_mul, solM.recon_comp_proj]
    calc
      (solM.R ⊗ₖ solM.R) * symmRecon ι * (symmProj ι * (solM.P ⊗ₖ solM.P))
        = (solM.R ⊗ₖ solM.R) * (symmRecon ι * symmProj ι) * (solM.P ⊗ₖ solM.P) := by
          simp only [Matrix.mul_assoc]
      _ = (solM.R ⊗ₖ solM.R) * (symmRecon ι * (solM.P ⊗ₖ solM.P)) := by
          rw [symmRecon_mul_symmProj, Matrix.mul_assoc]
      _ = (solM.R ⊗ₖ solM.R) * ((solM.P ⊗ₖ solM.P) * symmRecon ι) := by
          rw [hPdiag, symmRecon_mul_kronecker_diag]
      _ = ((solM.R ⊗ₖ solM.R) * (solM.P ⊗ₖ solM.P)) * symmRecon ι := by
          simp only [Matrix.mul_assoc]
      _ = (solM.R ⊗ₖ solM.R) * symmRecon ι := by rw [hRP]

private theorem mul_symmRecon_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : Matrix (ι × ι) (ι × ι) ℝ) (y z y' z' : ι) :
    (B * symmRecon ι) (y, z) (y', z') =
      (if y' ≤ z' then B (y, z) (y', z') else 0) +
      (if y' < z' then B (y, z) (z', y') else 0) := by
  simp only [Matrix.mul_apply]
  rcases lt_trichotomy y' z' with hlt | rfl | hgt
  · have hle : y' ≤ z' := le_of_lt hlt
    have hpt : ∀ p : ι × ι, B (y, z) p * symmRecon ι p (y', z') =
        (if p = (y', z') then B (y, z) (y', z') else 0) +
        (if p = (z', y') then B (y, z) (z', y') else 0) := by
      intro ⟨a, b⟩
      simp only [symmRecon, Matrix.of_apply]
      by_cases hp1 : (a, b) = (y', z')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
        have hne : (a, b) ≠ (b, a) := fun h ↦ absurd (Prod.mk.inj h).1 (ne_of_lt hlt)
        simp [hle, hne]
      · by_cases hp2 : (a, b) = (z', y')
        · obtain ⟨ha, hb⟩ := Prod.mk.inj hp2
          rw [ha, hb]
          have hnle : ¬ z' ≤ y' := not_le_of_gt hlt
          have hne : (z', y') ≠ (y', z') := fun h ↦ absurd (Prod.mk.inj h).1 (ne_of_gt hlt)
          simp [hnle, hne]
        · by_cases hab : a ≤ b
          · simp [hab, hp1, hp2, Ne.symm hp1]
          · have hneq : (y', z') ≠ (b, a) := fun h ↦ hp2 (Prod.ext (Prod.mk.inj h).2.symm
              (Prod.mk.inj h).1.symm)
            simp [hab, hp1, hp2, hneq]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp [hle, hlt]
  · have hpt : ∀ p : ι × ι, B (y, z) p * symmRecon ι p (y', y') =
        if p = (y', y') then B (y, z) (y', y') else 0 := by
      intro ⟨a, b⟩
      simp only [symmRecon, Matrix.of_apply]
      by_cases hp : (a, b) = (y', y')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        simp
      · by_cases hab : a ≤ b
        · simp [hab, hp, Ne.symm hp]
        · have hba : b < a := lt_of_not_ge hab
          have hneq : (y', y') ≠ (b, a) := fun h ↦
            ne_of_lt hba ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
          simp [hab, hp, hneq]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  · have hnle : ¬ y' ≤ z' := not_le_of_gt hgt
    have hnlt : ¬ y' < z' := not_lt_of_gt hgt
    have hzero : ∀ p : ι × ι, B (y, z) p * symmRecon ι p (y', z') = 0 := by
      intro ⟨a, b⟩
      simp only [symmRecon, Matrix.of_apply]
      by_cases hab : a ≤ b
      · have hne : (y', z') ≠ (a, b) := fun h ↦ by
          obtain ⟨hy, hz⟩ := Prod.mk.inj h
          rw [hy, hz] at hnle
          exact hnle hab
        simp [hab, hne]
      · have hba : b < a := lt_of_not_ge hab
        have hne : (y', z') ≠ (b, a) := fun h ↦ by
          have hyb := (Prod.mk.inj h).1
          have hza := (Prod.mk.inj h).2
          rw [hyb, hza] at hgt
          exact absurd hgt (lt_asymm hba)
        simp [hab, hne]
    simp [hzero, hnle, hnlt]

/-- Soundness Theorem for repaired Rule 1 (`main.tex:709-716, 1122-1126`): exact entrywise
formulas for both the unique set `T_U` and the canonicalized redundancy map `T_R` for any
`solM : ReductionSolution M` (including `M_R ≠ 0`). -/
public theorem soundness_rule1_selfOuter {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : ι → ℝ} (solM : ReductionSolution M) :
    (∀ y z : ι,
      (projImpl (rule1SelfOuterSolution solM)).U (y, z) =
        (projImpl solM).U y * (projImpl solM).U z * (if y ≤ z then 1 else 0)) ∧
    (∀ y z y' z' : ι,
      (projImpl (rule1SelfOuterSolution solM)).R (y, z) (y', z') =
        (if y' ≤ z' then
          (projImpl solM).R y y' * (projImpl solM).R z z' +
            (if y = y' then (projImpl solM).U y else 0) * (projImpl solM).R z z' +
            (projImpl solM).R y y' * (if z = z' then (projImpl solM).U z else 0)
        else 0) +
        (if y' < z' then
          (projImpl solM).R y z' * (projImpl solM).R z y' +
            (if y = z' then (projImpl solM).U y else 0) * (projImpl solM).R z y' +
            (projImpl solM).R y z' * (if z = y' then (projImpl solM).U z else 0)
        else 0) +
        (projImpl solM).U y * (projImpl solM).U z *
          (if z < y ∧ y' = z ∧ z' = y then 1 else 0)) := by
  have hPdiag := solM.isCoordProj_P.eq_diagonal_diag
  constructor
  · intro y z
    rw [projImpl_U, projImpl_U]
    change (symmProj ι * (solM.P ⊗ₖ solM.P)).diag (y, z) = _
    conv_lhs =>
      rw [hPdiag, Matrix.diagonal_kronecker_diagonal, symmProj, Matrix.diagonal_mul_diagonal,
        Matrix.diag_diagonal]
    dsimp only [Pi.mul_apply]
    ring
  · intro y z y' z'
    have hRdecomp : solM.R = (projImpl solM).R + Matrix.diagonal (projImpl solM).U := by
      rw [projImpl_R, projImpl_U, ← hPdiag]
      abel
    have hDiagPart :
        (((Matrix.diagonal (projImpl solM).U ⊗ₖ Matrix.diagonal (projImpl solM).U) *
            symmRecon ι) -
          symmProj ι * (solM.P ⊗ₖ solM.P)) (y, z) (y', z') =
        (projImpl solM).U y * (projImpl solM).U z *
          (if z < y ∧ y' = z ∧ z' = y then 1 else 0) := by
      have hPP : solM.P ⊗ₖ solM.P =
          Matrix.diagonal (projImpl solM).U ⊗ₖ Matrix.diagonal (projImpl solM).U := by
        rw [projImpl_U, ← hPdiag]
      rw [Matrix.sub_apply, hPP, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul,
        symmProj, Matrix.diagonal_mul_diagonal]
      simp only [symmRecon, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hle : y ≤ z
      · have hlt : ¬ z < y := not_lt.mpr hle
        by_cases hq : (y', z') = (y, z)
        · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          simp [hle, hlt]
        · have hne : (y, z) ≠ (y', z') := fun h ↦ hq h.symm
          simp [hle, hlt, hq, hne]
      · have hlt : z < y := lt_of_not_ge hle
        by_cases hq : (y', z') = (z, y)
        · have hne : (y, z) ≠ (y', z') := by
            rw [hq]
            intro h
            have hyz := (Prod.mk.inj h).1
            exact absurd hyz.le hle
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          simp [hle, hlt, hne]
        · have hne : ¬ (z < y ∧ y' = z ∧ z' = y) := fun ⟨_, h1, h2⟩ ↦ hq (Prod.ext h1 h2)
          by_cases hdiag : (y, z) = (y', z')
          · simp [hle, hq, hne, hdiag]
          · simp [hle, hq, hne, hdiag]
    have hKron : solM.R ⊗ₖ solM.R =
        ((projImpl solM).R ⊗ₖ (projImpl solM).R +
          Matrix.diagonal (projImpl solM).U ⊗ₖ (projImpl solM).R +
          (projImpl solM).R ⊗ₖ Matrix.diagonal (projImpl solM).U) +
        (Matrix.diagonal (projImpl solM).U ⊗ₖ Matrix.diagonal (projImpl solM).U) := by
      rw [hRdecomp, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
      abel
    rw [projImpl_R]
    change (((solM.R ⊗ₖ solM.R) * symmRecon ι) - symmProj ι * (solM.P ⊗ₖ solM.P))
      (y, z) (y', z') = _
    rw [hKron, Matrix.add_mul, add_sub_assoc, Matrix.add_apply, hDiagPart]
    rw [mul_symmRecon_apply]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]

/-- Specialization of `soundness_rule1_selfOuter` when `M_R = 0`, yielding
`T_R((y, z), (y', z')) = M_U(y) * M_U(z) * (y > z) * (y' = z) * (z' = y)`. -/
public theorem soundness_rule1_selfOuter_of_R_eq_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : ι → ℝ} (solM : ReductionSolution M) (hMR0 : (projImpl solM).R = 0) :
    ∀ y z y' z' : ι,
      (projImpl (rule1SelfOuterSolution solM)).R (y, z) (y', z') =
        (projImpl solM).U y * (projImpl solM).U z *
          (if z < y ∧ y' = z ∧ z' = y then 1 else 0) := by
  intro y z y' z'
  rw [(soundness_rule1_selfOuter solM).2 y z y' z', hMR0]
  simp

/-- Tightness of repaired Rule 1: if `solM` is tight (`M_U = ⌊M_C⌋`), then
`rule1SelfOuterSolution solM` is also tight (`exactImpl = projImpl`). -/
public theorem rule1SelfOuterSolution_isTight {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : ι → ℝ} {solM : ReductionSolution M} (ht : solM.IsTight) :
    (rule1SelfOuterSolution solM).IsTight := by
  rw [ReductionSolution.isTight_iff] at ht ⊢
  ext ⟨y, z⟩
  have hU := (soundness_rule1_selfOuter solM).1 y z
  rw [projImpl_U, projImpl_U] at hU
  rw [hU]
  have hPT : ((rule1SelfOuterSolution solM).P *ᵥ tensorOuter M M) (y, z) =
      (if y ≤ z then 1 else 0) * ((solM.P *ᵥ M) y * (solM.P *ᵥ M) z) := by
    change ((symmProj ι * (solM.P ⊗ₖ solM.P)) *ᵥ tensorOuter M M) (y, z) = _
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorOuter, symmProj, Matrix.mulVec_diagonal,
      tensorOuter_apply]
  have hy := congrFun ht y
  have hz := congrFun ht z
  rw [hy, hz]
  by_cases hle : y ≤ z
  · by_cases hMy : (solM.P *ᵥ M) y = 0 <;> by_cases hMz : (solM.P *ᵥ M) z = 0
    · rw [forget_apply_of_eq_zero hMy, forget_apply_of_eq_zero hMz,
        forget_apply_of_eq_zero (by rw [hPT, hMy]; ring)]
      ring
    · rw [forget_apply_of_eq_zero hMy, forget_apply_of_ne_zero hMz,
        forget_apply_of_eq_zero (by rw [hPT, hMy]; ring)]
      ring
    · rw [forget_apply_of_ne_zero hMy, forget_apply_of_eq_zero hMz,
        forget_apply_of_eq_zero (by rw [hPT, hMz]; ring)]
      ring
    · rw [forget_apply_of_ne_zero hMy, forget_apply_of_ne_zero hMz,
        forget_apply_of_ne_zero (by
          rw [hPT]
          simp only [hle, ↓reduceIte, one_mul]
          exact mul_ne_zero hMy hMz)]
      simp [hle]
  · simp only [hle, ↓reduceIte, mul_zero]
    rw [forget_apply_of_eq_zero (by rw [hPT]; simp [hle])]

end Rule1SelfOuter

section Rule2DisjointOuter

/-- Figure 9 Rule 2 (`main.tex:720-725, 1129-1137`): Kronecker product of reduction solutions for
disjoint outer product `T(y, z) = M(y) * V(z)`. -/
public def rule2OuterSolution {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    ReductionSolution (tensorOuter M V) where
  R := solM.R ⊗ₖ solV.R
  P := solM.P ⊗ₖ solV.P
  isPartialInj_R := solM.isPartialInj_R.kronecker solV.isPartialInj_R
  isCoordProj_P := solM.isCoordProj_P.kronecker solV.isCoordProj_P
  reconstruct := by
    rw [kronecker_mulVec_tensorOuter, kronecker_mulVec_tensorOuter,
      solM.reconstruct, solV.reconstruct]
  proj_comp_recon := by
    rw [← Matrix.mul_kronecker_mul, solM.proj_comp_recon, solV.proj_comp_recon]
  recon_comp_proj := by
    rw [← Matrix.mul_kronecker_mul, solM.recon_comp_proj, solV.recon_comp_proj]

/-- Soundness Theorem for Figure 9 Rule 2 (`main.tex:720-725, 1129-1137`): `projImpl` matches
the paper's unique set and redundancy map formulas verbatim. -/
public theorem soundness_rule2_outer {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    (projImpl (rule2OuterSolution solM solV)).U =
      tensorOuter (projImpl solM).U (projImpl solV).U ∧
    ∀ y y' : ι, ∀ z z' : κ,
      (projImpl (rule2OuterSolution solM solV)).R (y, z) (y', z') =
        (projImpl solM).R y y' * (projImpl solV).R z z' +
        (if y = y' then (projImpl solM).U y else 0) * (projImpl solV).R z z' +
        (projImpl solM).R y y' * (if z = z' then (projImpl solV).U z else 0) := by
  have hPM := solM.isCoordProj_P.eq_diagonal_diag
  have hPV := solV.isCoordProj_P.eq_diagonal_diag
  constructor
  · ext ⟨y, z⟩
    simp [projImpl_U, rule2OuterSolution, tensorOuter_apply]
  · intro y y' z z'
    simp only [projImpl_R, projImpl_U, rule2OuterSolution, Matrix.sub_apply,
      Matrix.kroneckerMap_apply]
    have hPMy : solM.P y y' = if y = y' then solM.P.diag y else 0 := by
      conv_lhs => rw [hPM]
      rw [Matrix.diagonal_apply]
    have hPVz : solV.P z z' = if z = z' then solV.P.diag z else 0 := by
      conv_lhs => rw [hPV]
      rw [Matrix.diagonal_apply]
    rw [← hPMy, ← hPVz]
    ring

/-- Exact-support tightness for Figure 9 Rule 2 (`main.tex:1130`): if `solM` and `solV` are tight,
so is `rule2OuterSolution solM solV` (so `exactImpl` matches verbatim). -/
public theorem rule2OuterSolution_isTight {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    {solM : ReductionSolution M} {solV : ReductionSolution V}
    (htM : solM.IsTight) (htV : solV.IsTight) :
    (rule2OuterSolution solM solV).IsTight := by
  rw [ReductionSolution.isTight_iff] at htM htV ⊢
  ext ⟨y, z⟩
  change (solM.P ⊗ₖ solV.P).diag (y, z) = forget ((solM.P ⊗ₖ solV.P) *ᵥ tensorOuter M V) (y, z)
  rw [kronecker_mulVec_tensorOuter, forget_tensorOuter, tensorOuter_apply, ← htM, ← htV]
  simp [Matrix.diag_apply, Matrix.kroneckerMap_apply]

end Rule2DisjointOuter

section Rule3AddSame

/-- Counterexample showing why exact support `T_U = ⌊P_T(T)⌋` fails for Figure 9 Rule 3
(`main.tex:732-736`) under additive cancellation: for `M = (1, 1)` and `V = (-1, -1)` with
identical tight structures `M_U = V_U = (1, 0)`, no linear map `P_T` satisfies
`⌊P_T(M + V)⌋ = M_U`. -/
public theorem rule3_exact_support_cancellation_counterexample :
    ∃ (M V : Fin 2 → ℝ) (solM : ReductionSolution M) (solV : ReductionSolution V),
      solM.IsTight ∧ solV.IsTight ∧
      (projImpl solM).U = (projImpl solV).U ∧
      (projImpl solM).R = (projImpl solV).R ∧
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, forget (P *ᵥ (M + V)) ≠ (projImpl solM).U := by
  let M : Fin 2 → ℝ := fun _ ↦ 1
  let V : Fin 2 → ℝ := fun _ ↦ -1
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hP : IsCoordProj P := isCoordProj_diagonal fun i ↦ by fin_cases i <;> simp
  have hR : IsPartialInjRel R := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [R]
    · intro i; fin_cases i <;> simp [R]
  have hPR : P * R = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, R, Matrix.diagonal_mul]
  have hRP : R * P = R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, R, Matrix.mul_diagonal]
  let solM : ReductionSolution M :=
    { R := R, P := P, isPartialInj_R := hR, isCoordProj_P := hP,
      reconstruct := by ext i; fin_cases i <;> simp [R, P, M, Matrix.mulVec, dotProduct],
      proj_comp_recon := hPR, recon_comp_proj := hRP }
  let solV : ReductionSolution V :=
    { R := R, P := P, isPartialInj_R := hR, isCoordProj_P := hP,
      reconstruct := by ext i; fin_cases i <;> simp [R, P, V, Matrix.mulVec, dotProduct],
      proj_comp_recon := hPR, recon_comp_proj := hRP }
  refine ⟨M, V, solM, solV, ?_, ?_, by rw [projImpl_U, projImpl_U],
    by rw [projImpl_R, projImpl_R], ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext i
    have hPM : ∀ k : Fin 2, (solM.P *ᵥ M) k = (if k = 0 then 1 else 0) * M k := fun k ↦ by
      simp [solM, P, Matrix.mulVec_diagonal]
    fin_cases i
    · rw [forget_apply_of_ne_zero (by rw [hPM]; simp [M])]; simp [solM, P]
    · rw [forget_apply_of_eq_zero (by rw [hPM]; simp)]; simp [solM, P]
  · rw [ReductionSolution.isTight_iff]
    ext i
    have hPV : ∀ k : Fin 2, (solV.P *ᵥ V) k = (if k = 0 then 1 else 0) * V k := fun k ↦ by
      simp [solV, P, Matrix.mulVec_diagonal]
    fin_cases i
    · rw [forget_apply_of_ne_zero (by rw [hPV]; simp [V])]; simp [solV, P]
    · rw [forget_apply_of_eq_zero (by rw [hPV]; simp)]; simp [solV, P]
  · intro Q hQ
    have hMV : M + V = 0 := by ext i; simp [M, V]
    rw [hMV, Matrix.mulVec_zero, forget_zero] at hQ
    have h0 := congrFun hQ 0
    simp [projImpl_U, solM, P] at h0

/-- Figure 9 Rule 3 (`main.tex:732-736, 1138`): addition of tensors sharing the same unique set
and redundancy map preserves the solution `(R_M, P_M)`. -/
public def rule3AddSameSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M V : ι → ℝ} (solM : ReductionSolution M) (solV : ReductionSolution V)
    (hU : (projImpl solM).U = (projImpl solV).U)
    (hR : (projImpl solM).R = (projImpl solV).R) :
    ReductionSolution (M + V) where
  R := solM.R
  P := solM.P
  isPartialInj_R := solM.isPartialInj_R
  isCoordProj_P := solM.isCoordProj_P
  reconstruct := by
    have hPeq : solM.P = solV.P := by
      rw [solM.isCoordProj_P.eq_diagonal_diag, solV.isCoordProj_P.eq_diagonal_diag]
      rw [projImpl_U, projImpl_U] at hU
      rw [hU]
    have hReq : solM.R = solV.R := by
      rw [projImpl_R, projImpl_R] at hR
      calc
        solM.R = (solM.R - solM.P) + solM.P := by abel
        _ = (solV.R - solV.P) + solV.P := by rw [hR, hPeq]
        _ = solV.R := by abel
    rw [Matrix.mulVec_add, Matrix.mulVec_add, solM.reconstruct, hPeq, hReq, solV.reconstruct]
  proj_comp_recon := solM.proj_comp_recon
  recon_comp_proj := solM.recon_comp_proj

/-- Soundness Theorem for Figure 9 Rule 3 (`main.tex:732-736`): `T_U = M_U` and `T_R = M_R`. -/
public theorem soundness_rule3_addSame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M V : ι → ℝ} (solM : ReductionSolution M) (solV : ReductionSolution V)
    (hU : (projImpl solM).U = (projImpl solV).U)
    (hR : (projImpl solM).R = (projImpl solV).R) :
    (projImpl (rule3AddSameSolution solM solV hU hR)).U = (projImpl solM).U ∧
    (projImpl (rule3AddSameSolution solM solV hU hR)).R = (projImpl solM).R := by
  have hP : (rule3AddSameSolution solM solV hU hR).P = solM.P := rfl
  have hR' : (rule3AddSameSolution solM solV hU hR).R = solM.R := rfl
  simp [projImpl_U, projImpl_R, hP, hR']

/-- Tightness of Rule 3 under non-cancellation on the unique set. -/
public theorem rule3AddSameSolution_isTight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M V : ι → ℝ} (solM : ReductionSolution M) (solV : ReductionSolution V)
    (hU : (projImpl solM).U = (projImpl solV).U)
    (hR : (projImpl solM).R = (projImpl solV).R)
    (hnc : ∀ i, (projImpl solM).U i = 1 → M i + V i ≠ 0) :
    (rule3AddSameSolution solM solV hU hR).IsTight := by
  have hP : (rule3AddSameSolution solM solV hU hR).P = solM.P := rfl
  rw [ReductionSolution.isTight_iff, hP]
  ext i
  rcases solM.isCoordProj_P.diag_eq_zero_or_one i with h0 | h1
  · rw [h0, forget_apply_of_eq_zero]
    rw [solM.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, h0, zero_mul]
  · rw [h1, forget_apply_of_ne_zero]
    rw [solM.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, h1, one_mul]
    exact hnc i (by rw [projImpl_U]; exact h1)

end Rule3AddSame

section Rule4DirectSum

/-- Figure 9 Rule 4 (`main.tex:742-747, 1138`): block-diagonal direct sum of reduction solutions
for `T = M ⊕ V`. -/
public def rule4DirectSumSolution {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    ReductionSolution (tensorDirectSum M V) where
  R := Matrix.fromBlocks solM.R 0 0 solV.R
  P := Matrix.fromBlocks solM.P 0 0 solV.P
  isPartialInj_R := solM.isPartialInj_R.fromBlocks_diag solV.isPartialInj_R
  isCoordProj_P := solM.isCoordProj_P.fromBlocks_diag solV.isCoordProj_P
  reconstruct := by
    rw [fromBlocks_mulVec_tensorDirectSum, fromBlocks_mulVec_tensorDirectSum,
      solM.reconstruct, solV.reconstruct]
  proj_comp_recon := by
    rw [Matrix.fromBlocks_multiply]
    simp [solM.proj_comp_recon, solV.proj_comp_recon]
  recon_comp_proj := by
    rw [Matrix.fromBlocks_multiply]
    simp [solM.recon_comp_proj, solV.recon_comp_proj]

/-- Soundness Theorem for Figure 9 Rule 4 (`main.tex:742-747, 1138`): `projImpl` matches the
direct sum of unique sets and redundancy maps verbatim. -/
public theorem soundness_rule4_directSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    (projImpl (rule4DirectSumSolution solM solV)).U =
      tensorDirectSum (projImpl solM).U (projImpl solV).U ∧
    (projImpl (rule4DirectSumSolution solM solV)).R =
      Matrix.fromBlocks (projImpl solM).R 0 0 (projImpl solV).R := by
  have hP : (rule4DirectSumSolution solM solV).P = Matrix.fromBlocks solM.P 0 0 solV.P := rfl
  have hR : (rule4DirectSumSolution solM solV).R = Matrix.fromBlocks solM.R 0 0 solV.R := rfl
  constructor
  · ext x
    cases x <;> simp [projImpl_U, hP]
  · ext x y
    cases x <;> cases y <;> simp [projImpl_R, hP, hR]

/-- Exact-support tightness for Figure 9 Rule 4: if `solM` and `solV` are tight, so is
`rule4DirectSumSolution solM solV`. -/
public theorem rule4DirectSumSolution_isTight {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : ι → ℝ} {V : κ → ℝ}
    {solM : ReductionSolution M} {solV : ReductionSolution V}
    (htM : solM.IsTight) (htV : solV.IsTight) :
    (rule4DirectSumSolution solM solV).IsTight := by
  rw [ReductionSolution.isTight_iff] at htM htV ⊢
  ext x
  change (Matrix.fromBlocks solM.P 0 0 solV.P).diag x =
    forget (Matrix.fromBlocks solM.P 0 0 solV.P *ᵥ tensorDirectSum M V) x
  rw [fromBlocks_mulVec_tensorDirectSum, forget_tensorDirectSum]
  cases x with
  | inl i =>
    have hi := congrFun htM i
    simpa [Matrix.diag_apply] using hi
  | inr j =>
    have hj := congrFun htV j
    simpa [Matrix.diag_apply] using hj

/-- Shifted-index form of Figure 9 Rule 4 on `Fin (m + n)` (`main.tex:742-746`):
`T(x) = M(x)` for `x < m` and `T(x) = V(x - m)` for `x ≥ m`. -/
@[expose] public def tensorConcatFin {m n : ℕ} (M : Fin m → ℝ) (V : Fin n → ℝ) : Fin (m + n) → ℝ :=
  fun x ↦ tensorDirectSum M V (finSumFinEquiv.symm x)

public theorem tensorConcatFin_apply {m n : ℕ} (M : Fin m → ℝ) (V : Fin n → ℝ) (x : Fin (m + n)) :
    tensorConcatFin M V x = tensorDirectSum M V (finSumFinEquiv.symm x) := by
  rfl

/-- Transport of any `ReductionSolution` along an index equivalence `e : ι ≃ κ`. -/
public def ReductionSolution.reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {T : ι → ℝ} (sol : ReductionSolution T) :
    ReductionSolution (T ∘ e.symm) where
  R := Matrix.reindex e e sol.R
  P := Matrix.reindex e e sol.P
  isPartialInj_R := by
    constructor
    · intro i j
      exact sol.isPartialInj_R.entry_zero_or_one (e.symm i) (e.symm j)
    · intro i
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm]
      exact sol.isPartialInj_R.row_sum_le_one (e.symm i)
  isCoordProj_P := by
    rw [sol.isCoordProj_P.eq_diagonal_diag]
    have h := isCoordProj_diagonal (u := sol.P.diag ∘ e.symm)
      (fun k ↦ sol.isCoordProj_P.diag_eq_zero_or_one (e.symm k))
    rwa [← Matrix.submatrix_diagonal_equiv sol.P.diag e.symm] at h
  reconstruct := by
    have hmul : ∀ (A : Matrix ι ι ℝ) (v : ι → ℝ) (k : κ),
        (Matrix.reindex e e A *ᵥ (v ∘ e.symm)) k = (A *ᵥ v) (e.symm k) := by
      intro A v k
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun j ↦ A (e.symm k) j * v j)
    have hP : Matrix.reindex e e sol.P *ᵥ (T ∘ e.symm) = (sol.P *ᵥ T) ∘ e.symm := by
      ext j
      exact hmul sol.P T j
    ext k
    rw [hP, hmul sol.R (sol.P *ᵥ T) k, sol.reconstruct]
    rfl
  proj_comp_recon := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun k ↦ sol.P (e.symm i) k * sol.R k (e.symm j))]
    exact congrFun (congrFun sol.proj_comp_recon (e.symm i)) (e.symm j)
  recon_comp_proj := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun k ↦ sol.R (e.symm i) k * sol.P k (e.symm j))]
    exact congrFun (congrFun sol.recon_comp_proj (e.symm i)) (e.symm j)

/-- Rule 4 specialized to `Fin (m + n)` via `finSumFinEquiv`, matching `y = x - d`
(`main.tex:742-746`). -/
public def rule4ConcatFinSolution {m n : ℕ} {M : Fin m → ℝ} {V : Fin n → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    ReductionSolution (tensorConcatFin M V) :=
  (rule4DirectSumSolution solM solV).reindex finSumFinEquiv

public theorem ReductionSolution.reindex_R {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {T : ι → ℝ} (sol : ReductionSolution T) :
    (sol.reindex e).R = Matrix.reindex e e sol.R := by rfl

public theorem ReductionSolution.reindex_P {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {T : ι → ℝ} (sol : ReductionSolution T) :
    (sol.reindex e).P = Matrix.reindex e e sol.P := by rfl

public theorem projImpl_reindex_U {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {T : ι → ℝ} (sol : ReductionSolution T) (k : κ) :
    (projImpl (sol.reindex e)).U k = (projImpl sol).U (e.symm k) := by
  rw [projImpl_U, projImpl_U, ReductionSolution.reindex_P e sol]
  simp

public theorem projImpl_reindex_R {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {T : ι → ℝ} (sol : ReductionSolution T)
    (i j : κ) :
    (projImpl (sol.reindex e)).R i j = (projImpl sol).R (e.symm i) (e.symm j) := by
  rw [projImpl_R, projImpl_R, ReductionSolution.reindex_R e sol,
    ReductionSolution.reindex_P e sol]
  simp

end Rule4DirectSum

section Rule5AndDefault

/-- Box indicator tensor `T(x) = [b ≤ x < c]` (`main.tex:753`) on `MultiIdx dims`. -/
@[expose] public def boxTensor {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ) : MultiIdx dims → ℝ :=
  fun x ↦ if ∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j then 1 else 0

public theorem boxTensor_apply {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ) (x : MultiIdx dims) :
    boxTensor b c x = if ∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j then 1 else 0 := by
  rfl

/-- Lower-corner index `bIdx` inside a nonempty box `∀ j, b j < c j ∧ b j < dims j`. -/
@[expose] public def boxCorner {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ)
    (hbc : ∀ j : Fin k, b j < c j ∧ b j < dims j) : MultiIdx dims :=
  fun j ↦ ⟨b j, (hbc j).2⟩

public theorem boxCorner_apply {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ)
    (hbc : ∀ j : Fin k, b j < c j ∧ b j < dims j) (j : Fin k) :
    boxCorner b c hbc j = ⟨b j, (hbc j).2⟩ := by
  rfl

/-- Figure 9 Rule 5 (`main.tex:753-757`): for a nonempty box `∀ j, b j < c j ∧ b j < dims j`,
the unique set is the singleton `x = b` and the redundancy map maps every other box point to `b`. -/
public def rule5BoxSolution {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ)
    (hbc : ∀ j : Fin k, b j < c j ∧ b j < dims j) :
    ReductionSolution (boxTensor (dims := dims) b c) :=
  let bIdx := boxCorner b c hbc
  { R := Matrix.of fun x x' : MultiIdx dims ↦
      if (∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j) ∧ x' = bIdx then 1 else 0
    P := Matrix.diagonal fun x : MultiIdx dims ↦ if x = bIdx then 1 else 0
    isPartialInj_R := by
      constructor
      · intro x x'
        dsimp only [Matrix.of_apply]
        split_ifs <;> simp
      · intro x
        dsimp only [Matrix.of_apply]
        by_cases hx : ∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j
        · rw [Finset.sum_eq_single bIdx]
          · simp [hx]
          · intro x' _ hx'
            simp [hx, hx']
          · intro hb
            exact absurd (Finset.mem_univ bIdx) hb
        · simp [hx]
    isCoordProj_P := isCoordProj_diagonal fun x ↦ by split_ifs <;> simp
    reconstruct := by
      ext x
      have hPb : ((Matrix.diagonal fun y : MultiIdx dims ↦ if y = bIdx then (1 : ℝ) else 0) *ᵥ
          boxTensor (dims := dims) b c) bIdx = 1 := by
        rw [Matrix.mulVec_diagonal]
        simp only [↓reduceIte, one_mul, boxTensor]
        have hbIn : ∀ j : Fin k, b j ≤ (bIdx j).val ∧ (bIdx j).val < c j :=
          fun j ↦ ⟨le_rfl, (hbc j).1⟩
        simp [hbIn]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, boxTensor]
      by_cases hx : ∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j
      · rw [Finset.sum_eq_single bIdx]
        · simp only [hx, and_self]
          simpa [Matrix.mulVec, dotProduct, boxTensor] using hPb
        · intro x' _ hx'
          simp [hx, hx']
        · intro hb
          exact absurd (Finset.mem_univ bIdx) hb
      · simp [hx]
    proj_comp_recon := by
      ext x x'
      simp only [Matrix.diagonal_mul, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hx : x = bIdx
      · subst hx
        have hbIn : ∀ j : Fin k, b j ≤ (bIdx j).val ∧ (bIdx j).val < c j :=
          fun j ↦ ⟨le_rfl, (hbc j).1⟩
        by_cases hx' : bIdx = x'
        · subst hx'
          simp [hbIn]
        · simp [hbIn, hx', Ne.symm hx']
      · simp [hx]
    recon_comp_proj := by
      ext x x'
      simp only [Matrix.mul_diagonal, Matrix.of_apply]
      by_cases hx' : x' = bIdx
      · subst hx'
        simp
      · simp [hx'] }

/-- Soundness Theorem for Figure 9 Rule 5 (`main.tex:753-757`): `rule5BoxSolution` is tight and
its `exactImpl = projImpl` matches Rule 5 verbatim. -/
public theorem soundness_rule5_box {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ)
    (hbc : ∀ j : Fin k, b j < c j ∧ b j < dims j) :
    (rule5BoxSolution (dims := dims) b c hbc).IsTight ∧
    (∀ x : MultiIdx dims,
      (projImpl (rule5BoxSolution (dims := dims) b c hbc)).U x =
        if x = boxCorner b c hbc then 1 else 0) ∧
    (∀ x x' : MultiIdx dims,
      (projImpl (rule5BoxSolution (dims := dims) b c hbc)).R x x' =
        if (∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j) ∧
           x ≠ boxCorner b c hbc ∧ x' = boxCorner b c hbc
        then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext x
    change (Matrix.diagonal fun y : MultiIdx dims ↦
        if y = boxCorner b c hbc then (1 : ℝ) else 0).diag x =
      forget ((Matrix.diagonal fun y : MultiIdx dims ↦
        if y = boxCorner b c hbc then (1 : ℝ) else 0) *ᵥ
        boxTensor (dims := dims) b c) x
    rw [Matrix.diag_diagonal]
    by_cases hx : x = boxCorner b c hbc
    · subst hx
      have hbIn : ∀ j : Fin k, b j ≤ (boxCorner b c hbc j).val ∧ (boxCorner b c hbc j).val < c j :=
        fun j ↦ ⟨le_rfl, (hbc j).1⟩
      simp only [↓reduceIte]
      rw [forget_apply_of_ne_zero]
      rw [Matrix.mulVec_diagonal]
      simp [boxTensor, hbIn]
    · simp only [hx, ↓reduceIte]
      rw [forget_apply_of_eq_zero]
      rw [Matrix.mulVec_diagonal]
      simp [hx]
  · intro x
    simp [projImpl_U, rule5BoxSolution]
  · intro x x'
    simp only [projImpl_R, rule5BoxSolution, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hx : x = boxCorner b c hbc
    · subst hx
      have hbIn : ∀ j : Fin k, b j ≤ (boxCorner b c hbc j).val ∧ (boxCorner b c hbc j).val < c j :=
        fun j ↦ ⟨le_rfl, (hbc j).1⟩
      by_cases hx' : boxCorner b c hbc = x'
      · subst hx'
        simp [hbIn]
      · simp [hbIn, hx', Ne.symm hx']
    · by_cases hx' : x' = boxCorner b c hbc
      · subst hx'
        by_cases hbox : ∀ j : Fin k, b j ≤ (x j).val ∧ (x j).val < c j
        · simp [hbox, hx]
        · simp [hbox, hx]
      · by_cases hxx' : x = x'
        · subst hxx'
          simp [hx]
        · simp [hx, hx', hxx']

/-- Empty-box edge case for Rule 5 (`b = c`): when the box is empty, `boxTensor = 0` so no
linear map `P` can have exact support `⌊P(T)⌋ = [x = b]`. -/
public theorem rule5_empty_box_exact_support_counterexample :
    ∀ P : Matrix (MultiIdx (fun _ : Fin 1 ↦ 2)) (MultiIdx (fun _ : Fin 1 ↦ 2)) ℝ,
      forget (P *ᵥ boxTensor (dims := fun _ : Fin 1 ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0)) ≠
        fun x : MultiIdx (fun _ : Fin 1 ↦ 2) ↦ if x = (fun _ ↦ ⟨0, by norm_num⟩) then 1 else 0 := by
  intro P h
  have hbox0 : boxTensor (dims := fun _ : Fin 1 ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    ext x
    simp only [boxTensor, Pi.zero_apply, ite_eq_right_iff]
    intro hx
    have h0 := hx 0
    omega
  rw [hbox0, Matrix.mulVec_zero, forget_zero] at h
  have h0 := congrFun h (fun _ ↦ ⟨0, by norm_num⟩)
  simp at h0

/-- Default rule of Figure 9 caption (`main.tex:792`): `T_U = ⌊T⌋`, `T_R = ∅`. -/
public noncomputable def defaultRuleSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℝ) : ReductionSolution T where
  R := Matrix.diagonal (forget T)
  P := Matrix.diagonal (forget T)
  isPartialInj_R := (isCoordProj_diagonal (forget_eq_zero_or_one T)).isPartialInjRel
  isCoordProj_P := isCoordProj_diagonal (forget_eq_zero_or_one T)
  reconstruct := by
    rw [Matrix.mulVec_mulVec,
      (isCoordProj_diagonal (forget_eq_zero_or_one T)).isOrthogonalProj.idem,
      diagonal_mulVec_eq_tensorHadamard, tensorHadamard_comm, tensorHadamard_forget]
  proj_comp_recon := (isCoordProj_diagonal (forget_eq_zero_or_one T)).isOrthogonalProj.idem
  recon_comp_proj := (isCoordProj_diagonal (forget_eq_zero_or_one T)).isOrthogonalProj.idem

/-- Soundness and tightness of the default rule (`main.tex:792`). -/
public theorem soundness_default_rule {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℝ) :
    (defaultRuleSolution T).IsTight ∧
    projImpl (defaultRuleSolution T) = ⟨forget T, 0, T⟩ := by
  have hPT : Matrix.diagonal (forget T) *ᵥ T = T := by
    rw [diagonal_mulVec_eq_tensorHadamard, tensorHadamard_comm, tensorHadamard_forget]
  refine ⟨?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    change (Matrix.diagonal (forget T)).diag = forget (Matrix.diagonal (forget T) *ᵥ T)
    rw [Matrix.diag_diagonal, hPT]
  · ext i
    · simp [projImpl_U, defaultRuleSolution]
    · simp [projImpl_R, defaultRuleSolution]
    · simp [projImpl_C, defaultRuleSolution, hPT]

end Rule5AndDefault

end Papers.arxiv_2211_10482
