module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, "Separable symmetric tensors
   and separable anti-symmetric tensors", arXiv:2202.12792 (v1),
   https://arxiv.org/abs/2202.12792. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace

/-!
# CP Rank, Symmetric Tensors, and Anti-Symmetric Tensors

Formalization of outer products, CP rank, mode permutations, symmetrization and anti-symmetrization
operators, exterior and symmetric wedge products, Gram determinant and permanent identities,
singular-value Frobenius norm formulas, the bowtie product, and order-2 / order-4 examples from
Changqing Xu, *Separable symmetric tensors and separable anti-symmetric tensors*,
`arXiv:2202.12792v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_12792.outerProd`, `Papers.arxiv_2202_12792.cpRank`,
  `Papers.arxiv_2202_12792.mapModes`, `Papers.arxiv_2202_12792.cpRank_ofMatrix_eq_rank`.
* `Papers.arxiv_2202_12792.permTensor`, `Papers.arxiv_2202_12792.inversionCount`,
  `Papers.arxiv_2202_12792.IsSigmaSymm`, `Papers.arxiv_2202_12792.IsSigmaSignSymm`,
  `Papers.arxiv_2202_12792.IsAntiSymmetric`.
* `Papers.arxiv_2202_12792.symmOp`, `Papers.arxiv_2202_12792.antiSymmOp`,
  `Papers.arxiv_2202_12792.extWedge`, `Papers.arxiv_2202_12792.symmWedge`,
  `Papers.arxiv_2202_12792.IsSeparableSymm`, `Papers.arxiv_2202_12792.IsSeparableAntiSymm`,
  `Papers.arxiv_2202_12792.IsSeparable`.
* `Papers.arxiv_2202_12792.tensorInner_extWedge`,
  `Papers.arxiv_2202_12792.tensorInner_symmWedge`,
  `Papers.arxiv_2202_12792.frobNorm_extWedge_cols`,
  `Papers.arxiv_2202_12792.extWedge_eq_zero_iff_not_linearIndependent`.
* `Papers.arxiv_2202_12792.bowtieProd`, `Papers.arxiv_2202_12792.signedBowtieProd`,
  `Papers.arxiv_2202_12792.symmBowtieProd`,
  `Papers.arxiv_2202_12792.isSeparableAntiSymm_ofMatrix_iff_rank_eq_two`,
  `Papers.arxiv_2202_12792.finrank_sigmaSymmSubspace_example38`,
  `Papers.arxiv_2202_12792.finrank_betaSignSymmSubspace_example38`,
  `Papers.arxiv_2202_12792.finrank_betaSymmSubspace_example38`.

## Source correspondence

* Section 1 (`\label{eq: cpdecomp01}`, lines 213–222): `outerProd`, `cpRank`, `mapModes`,
  `cpRank_eq_sInf_ne_zero`, `cpRank_ofMatrix_eq_rank`.
* Section 3 (`\label{eq: Asigma}`–`\label{exm02}`, lines 357–518): `permTensor`,
  `inversionCount`, `symmOp`, `antiSymmOp`, `extWedge`, `symmWedge`, `tensorInner_extWedge`,
  `tensorInner_symmWedge`, `frobNorm_extWedge_cols`,
  `extWedge_eq_zero_iff_not_linearIndependent`, `signedBowtieProd_extWedge`,
  `symmBowtieProd_symmWedge`, `example37Matrix_skew_rank_two`,
  `isSeparableAntiSymm_ofMatrix_iff_rank_eq_two`, `finrank_sigmaSymmSubspace_example38`,
  `finrank_betaSignSymmSubspace_example38`, `finrank_betaSymmSubspace_example38`.

## Formalization notes

* Section 3, lines 367–375 (`\label{eq: symperm}`): With factor `1 / \sqrt{m!}`, a nonzero
  symmetric tensor `A` of order `m ≥ 2` satisfies `symmOp A = \sqrt{m!} • A ≠ A`
  (`symmOp_ne_self_witness`).
* Section 3, lines 484–498 (`\label{eq: bowtie}`, `\label{th:th3-6}`): The unsigned bowtie formula
  with prefactor `1 / p` fails anti-symmetry (`bowtieProd_extWedge_ne_witness`); `signedBowtieProd`
  with `(-1) ^ (p - j) / \sqrt{p + 1}` satisfies `signedBowtieProd_extWedge`.
* Section 3, Example 3.8 (`\label{exm02}`, lines 509–517): For `\beta = (12)` on
  `\mathcal{T}_{4;2}`, the `\beta`-symmetric subspace has dimension `12`, while `4` is the
  dimension of the `\beta`-sign-symmetric (`\beta(A) = -A`) subspace.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2202_12792

/-! ### Section 1: Rank-1 outer products, mode-linear maps, and CP rank -/

section OuterProd
variable {m n n' : ℕ} {R : Type*} [CommSemiring R]

/-- Rank-1 outer product `v 0 × v 1 × ⋯ × v (m - 1)` of `m` vectors in `Fin n → R`. -/
def outerProd (v : Fin m → Fin n → R) : CubicTensor m n R := fun idx ↦ ∏ k : Fin m, v k (idx k)
theorem outerProd_def (v : Fin m → Fin n → R) :
    outerProd v = fun idx ↦ ∏ k : Fin m, v k (idx k) := by rfl
@[simp, grind =] theorem outerProd_apply (v : Fin m → Fin n → R) (idx : Fin m → Fin n) :
    outerProd v idx = ∏ k : Fin m, v k (idx k) := by rfl

/-- Slotwise additivity of `outerProd` in mode `k`. -/
theorem outerProd_update_add (v : Fin m → Fin n → R) (k : Fin m) (u w : Fin n → R) :
    outerProd (Function.update v k (u + w)) =
      outerProd (Function.update v k u) + outerProd (Function.update v k w) := by
  funext idx; simp only [outerProd_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hc (y : Fin n → R) : ∏ j ∈ Finset.univ.erase k, Function.update v k y j (idx j) =
      ∏ j ∈ Finset.univ.erase k, v j (idx j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self, Pi.add_apply, hc, add_mul]

/-- Slotwise scalar homogeneity of `outerProd` in mode `k`. -/
theorem outerProd_update_smul (v : Fin m → Fin n → R) (k : Fin m) (c : R) (u : Fin n → R) :
    outerProd (Function.update v k (c • u)) = c • outerProd (Function.update v k u) := by
  funext idx; simp only [outerProd_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem outerProd_zero_of_eq_zero {v : Fin m → Fin n → R} {k : Fin m} (hk : v k = 0) :
    outerProd v = 0 := funext fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Over a nontrivial domain-like semiring, `outerProd v = 0` iff some factor vector vanishes. -/
theorem outerProd_eq_zero_iff [NoZeroDivisors R] [Nontrivial R] (v : Fin m → Fin n → R) :
    outerProd v = 0 ↔ ∃ k : Fin m, v k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ outerProd_zero_of_eq_zero hk⟩
  by_contra! hne
  choose idx hidx using fun k ↦ show ∃ i : Fin n, v k i ≠ 0 by
    by_contra! hall; exact hne k (funext hall)
  rcases Finset.prod_eq_zero_iff.mp (congrFun h idx) with ⟨k, _, hk⟩; exact hidx k hk

/-- Homogeneous polynomial of a rank-1 outer product: `(outerProd v) x^m = ∏ k, (v k ⬝ᵥ x)`. -/
theorem homogForm_outerProd (v : Fin m → Fin n → R) (x : Fin n → R) :
    (outerProd v).homogForm x = ∏ k : Fin m, (v k ⬝ᵥ x) := by
  rw [CubicTensor.homogForm_def]; simp only [outerProd_apply, ← Finset.prod_mul_distrib, dotProduct]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (k : Fin m) (i : Fin n) ↦ v k i * x i).symm

/-- Vector contraction `(outerProd v) x^{m-1}` of a rank-1 outer product when `0 < m`. -/
theorem vecContract_outerProd (hm : 0 < m) (v : Fin m → Fin n → R) (x : Fin n → R) :
    (outerProd v).vecContract x = (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (v k ⬝ᵥ x)) • v ⟨0, hm⟩ := by
  funext i; rw [CubicTensor.vecContract_apply_of_pos hm, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm⟩ = i then outerProd v idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
        else 0) = v ⟨0, hm⟩ i * if idx ⟨0, hm⟩ = i then
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (v k (idx k) * x (idx k)) else 0 := by
    by_cases hi : idx ⟨0, hm⟩ = i
    · simp only [hi, ↓reduceIte, outerProd_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ v k (idx k)) (Finset.mem_univ ⟨0, hm⟩),
        hi, mul_assoc, ← Finset.prod_mul_distrib]
    · simp [hi]
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  let f : Fin m → Fin n → R := fun k j ↦
    if k = ⟨0, hm⟩ then (if j = i then 1 else 0) else v k j * x j
  have hprod : ∏ k : Fin m, ∑ j : Fin n, f k j = ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (v k ⬝ᵥ x) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ j : Fin n, f k j) (Finset.mem_univ ⟨0, hm⟩),
      show (∑ j : Fin n, f ⟨0, hm⟩ j) = 1 by simp [f], one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk, dotProduct]
  rw [← hprod, show (∏ k : Fin m, ∑ j : Fin n, f k j) =
      ∑ idx : Fin m → Fin n, ∏ k : Fin m, f k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum f]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hi : idx ⟨0, hm⟩ = i
  · simp only [hi, ↓reduceIte,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (idx k)) (Finset.mem_univ ⟨0, hm⟩), f,
      one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  · simp only [hi, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp [f, hi])).symm

@[simp] theorem toMatrix_outerProd_two (u w : Fin n → R) :
    (outerProd ![u, w]).toMatrix = Matrix.vecMulVec u w := by
  ext i j
  simp [CubicTensor.toMatrix_apply, outerProd_apply, Fin.prod_univ_two, Matrix.vecMulVec_apply]
@[simp] theorem ofMatrix_vecMulVec (u w : Fin n → R) :
    CubicTensor.ofMatrix (Matrix.vecMulVec u w) = outerProd ![u, w] := by
  rw [← toMatrix_outerProd_two, CubicTensor.ofMatrix_toMatrix]

/-- Simultaneous mode-wise action of linear maps `L k : (Fin n → R) →ₗ[R] (Fin n' → R)`. -/
def mapModes (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (A : CubicTensor m n R) : CubicTensor m n' R :=
  fun idx ↦ ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, L k (Pi.single (jdx k) 1) (idx k)
theorem mapModes_def (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R)) (A : CubicTensor m n R) :
    mapModes L A =
      fun idx ↦ ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, L k (Pi.single (jdx k) 1) (idx k) :=
  by rfl
@[simp, grind =] theorem mapModes_apply (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (A : CubicTensor m n R) (idx : Fin m → Fin n') :
    mapModes L A idx =
      ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, L k (Pi.single (jdx k) 1) (idx k) := by rfl
@[simp] theorem mapModes_zero (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R)) :
    mapModes L (0 : CubicTensor m n R) = 0 := by funext idx; simp [mapModes_apply]
@[simp] theorem mapModes_add (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (A B : CubicTensor m n R) : mapModes L (A + B) = mapModes L A + mapModes L B := by
  funext idx; simp only [mapModes_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
@[simp] theorem mapModes_smul (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (c : R) (A : CubicTensor m n R) : mapModes L (c • A) = c • mapModes L A := by
  funext idx; simp only [mapModes_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem mapModes_sum {ι : Type*} (s : Finset ι)
    (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R)) (f : ι → CubicTensor m n R) :
    mapModes L (∑ i ∈ s, f i) = ∑ i ∈ s, mapModes L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, mapModes_add, ih, Finset.sum_insert ha]

@[simp] theorem mapModes_outerProd (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (v : Fin m → Fin n → R) : mapModes L (outerProd v) = outerProd (fun k ↦ L k (v k)) := by
  funext idx; rw [mapModes_apply, outerProd_apply]
  have hlin (k : Fin m) : L k (v k) (idx k) = ∑ j : Fin n, v k j * L k (Pi.single j 1) (idx k) := by
    conv_lhs => rw [show v k = ∑ j : Fin n, v k j • Pi.single j (1 : R) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  simp_rw [hlin, show (∏ k : Fin m, ∑ j : Fin n, v k j * L k (Pi.single j 1) (idx k)) =
      ∑ jdx : Fin m → Fin n, ∏ k : Fin m, (v k (jdx k) * L k (Pi.single (jdx k) 1) (idx k)) by
    simpa [Fintype.piFinset_univ] using
      Fintype.prod_sum fun (k : Fin m) (j : Fin n) ↦ v k j * L k (Pi.single j 1) (idx k)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib, outerProd_apply]

end OuterProd

section CPRank
variable {m n n' : ℕ} {R : Type*} [CommSemiring R]

/-- The CP rank of an order-`m`, dimension-`n` tensor over `R`: the smallest `r : ℕ` such that
`A` is a sum of `r` rank-1 outer products. -/
noncomputable def cpRank (A : CubicTensor m n R) : ℕ :=
  sInf {r : ℕ | ∃ v : Fin r → Fin m → Fin n → R, A = ∑ j : Fin r, outerProd (v j)}
theorem cpRank_def (A : CubicTensor m n R) : cpRank A =
    sInf {r : ℕ | ∃ v : Fin r → Fin m → Fin n → R, A = ∑ j : Fin r, outerProd (v j)} := by rfl

/-- Standard basis decomposition into `n ^ m` rank-1 outer products when `0 < m`. -/
theorem exists_eq_sum_outerProd (hm : 0 < m) (A : CubicTensor m n R) :
    ∃ v : Fin (n ^ m) → Fin m → Fin n → R, A = ∑ j : Fin (n ^ m), outerProd (v j) := by
  let e : (Fin m → Fin n) ≃ Fin (n ^ m) :=
    (Fintype.equivFin (Fin m → Fin n)).trans (finCongr (by simp))
  refine ⟨fun j k ↦ if k = ⟨0, hm⟩ then A (e.symm j) • Pi.single (e.symm j k) 1
    else Pi.single (e.symm j k) 1, funext fun idx ↦ ?_⟩
  rw [Finset.sum_apply, ← e.sum_comp, Finset.sum_eq_single idx]
  · rw [outerProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
    simp only [Equiv.symm_apply_apply, ↓reduceIte, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    rw [Finset.prod_eq_one fun x hx ↦ by simp [Finset.ne_of_mem_erase hx], mul_one]
  · intro jdx _ hjne
    have ⟨k, hk⟩ : ∃ k : Fin m, jdx k ≠ idx k := by by_contra! hall; exact hjne (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by
      simp only [Equiv.symm_apply_apply]; split_ifs <;> simp [Pi.single_eq_of_ne hk.symm])
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

theorem exists_eq_sum_outerProd_cpRank (hm : 0 < m) (A : CubicTensor m n R) :
    ∃ v : Fin (cpRank A) → Fin m → Fin n → R, A = ∑ j : Fin (cpRank A), outerProd (v j) := by
  have hmem := Nat.sInf_mem (s := {r : ℕ | ∃ v : Fin r → Fin m → Fin n → R,
    A = ∑ j : Fin r, outerProd (v j)}) ⟨n ^ m, exists_eq_sum_outerProd hm A⟩
  rw [← cpRank_def] at hmem; exact Set.mem_ofPred_eq.mp hmem

theorem cpRank_le_of_eq_sum {A : CubicTensor m n R} {r : ℕ}
    (v : Fin r → Fin m → Fin n → R) (h : A = ∑ j : Fin r, outerProd (v j)) :
    cpRank A ≤ r := by rw [cpRank_def]; exact Nat.sInf_le ⟨v, h⟩
theorem le_cpRank_iff (hm : 0 < m) {A : CubicTensor m n R} {r : ℕ} :
    r ≤ cpRank A ↔
      ∀ s : ℕ, (∃ v : Fin s → Fin m → Fin n → R, A = ∑ j : Fin s, outerProd (v j)) → r ≤ s :=
  le_csInf_iff ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨n ^ m, exists_eq_sum_outerProd hm A⟩
theorem cpRank_le_pow (hm : 0 < m) (A : CubicTensor m n R) : cpRank A ≤ n ^ m :=
  let ⟨v, hv⟩ := exists_eq_sum_outerProd hm A; cpRank_le_of_eq_sum v hv
@[simp] theorem cpRank_zero : cpRank (0 : CubicTensor m n R) = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨Fin.elim0, by simp⟩)

theorem cpRank_eq_zero_iff (hm : 0 < m) (A : CubicTensor m n R) : cpRank A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ cpRank_zero⟩
  set r₀ := cpRank A
  obtain ⟨v, hv⟩ : ∃ v : Fin r₀ → Fin m → Fin n → R, A = ∑ j : Fin r₀, outerProd (v j) :=
    exists_eq_sum_outerProd_cpRank hm A
  rw [hv]; funext idx; rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h0 ▸ j)

theorem cpRank_eq_sInf_outerProd_ne_zero (hm : 0 < m) (A : CubicTensor m n R) :
    cpRank A = sInf {r : ℕ | ∃ v : Fin r → Fin m → Fin n → R,
      (∀ j, outerProd (v j) ≠ 0) ∧ A = ∑ j : Fin r, outerProd (v j)} := by
  classical
  set r₀ := cpRank A
  obtain ⟨v, hv⟩ : ∃ v : Fin r₀ → Fin m → Fin n → R, A = ∑ j : Fin r₀, outerProd (v j) :=
    exists_eq_sum_outerProd_cpRank hm A
  have hmem : r₀ ∈ {r : ℕ | ∃ w : Fin r → Fin m → Fin n → R,
      (∀ j, outerProd (w j) ≠ 0) ∧ A = ∑ j : Fin r, outerProd (w j)} := by
    refine ⟨v, fun j hj0 ↦ ?_, hv⟩
    have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero fun hz ↦ Fin.elim0 (hz ▸ j)
    let s : Finset (Fin r₀) := Finset.univ.erase j
    have hs : s.card < r₀ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt hr0_pos Nat.one_pos
    let e : Fin s.card ≃ s := s.equivFin.symm
    exact hs.not_ge <| cpRank_le_of_eq_sum (fun i ↦ v (e i).1) <| by
      rw [hv, ← Finset.add_sum_erase Finset.univ (fun i ↦ outerProd (v i)) (Finset.mem_univ j),
        hj0, zero_add, ← Finset.sum_coe_sort s (fun i ↦ outerProd (v i)),
        ← e.sum_comp (fun x : s ↦ outerProd (v x.1))]
  exact le_antisymm (le_csInf ⟨r₀, hmem⟩ fun _ ⟨w, _, hw⟩ ↦ cpRank_le_of_eq_sum w hw)
    (Nat.sInf_le hmem)

/-- Over a nontrivial semiring without zero divisors and `0 < m`, `cpRank A` equals the minimum
`r` over CP decompositions with strictly nonzero factor vectors. -/
theorem cpRank_eq_sInf_ne_zero [NoZeroDivisors R] [Nontrivial R] (hm : 0 < m)
    (A : CubicTensor m n R) : cpRank A = sInf {r : ℕ | ∃ v : Fin r → Fin m → Fin n → R,
      (∀ j k, v j k ≠ 0) ∧ A = ∑ j : Fin r, outerProd (v j)} := by
  rw [cpRank_eq_sInf_outerProd_ne_zero hm]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, ne_eq, outerProd_eq_zero_iff, not_exists]

theorem cpRank_outerProd_eq_one {v : Fin m → Fin n → R} (hv : outerProd v ≠ 0) :
    cpRank (outerProd v) = 1 := by
  have h1 : (1 : ℕ) ∈ {r : ℕ | ∃ w : Fin r → Fin m → Fin n → R,
      outerProd v = ∑ j : Fin r, outerProd (w j)} := ⟨fun _ ↦ v, by simp⟩
  have h0 : (0 : ℕ) ∉ {r : ℕ | ∃ w : Fin r → Fin m → Fin n → R,
      outerProd v = ∑ j : Fin r, outerProd (w j)} := fun ⟨_, hw⟩ ↦ hv (by simpa using hw)
  have hle : cpRank (outerProd v) ≤ 1 := cpRank_le_of_eq_sum (fun _ : Fin 1 ↦ v) (by simp)
  have hne : cpRank (outerProd v) ≠ 0 := fun hz ↦
    (Nat.sInf_eq_zero.mp hz).elim h0 fun hempty ↦ Set.notMem_empty 1 (hempty ▸ h1)
  omega

theorem cpRank_add_le (hm : 0 < m) (A B : CubicTensor m n R) :
    cpRank (A + B) ≤ cpRank A + cpRank B := by
  set rA := cpRank A; set rB := cpRank B
  obtain ⟨vA, hvA⟩ : ∃ vA : Fin rA → Fin m → Fin n → R, A = ∑ j, outerProd (vA j) :=
    exists_eq_sum_outerProd_cpRank hm A
  obtain ⟨vB, hvB⟩ : ∃ vB : Fin rB → Fin m → Fin n → R, B = ∑ j, outerProd (vB j) :=
    exists_eq_sum_outerProd_cpRank hm B
  refine cpRank_le_of_eq_sum (Fin.append vA vB) ?_
  rw [Fin.sum_univ_add, hvA, hvB]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem cpRank_mapModes_le (hm : 0 < m) (L : ∀ _ : Fin m, (Fin n → R) →ₗ[R] (Fin n' → R))
    (A : CubicTensor m n R) : cpRank (mapModes L A) ≤ cpRank A := by
  set r := cpRank A
  obtain ⟨v, hv⟩ : ∃ v : Fin r → Fin m → Fin n → R, A = ∑ j, outerProd (v j) :=
    exists_eq_sum_outerProd_cpRank hm A
  refine cpRank_le_of_eq_sum (fun j k ↦ L k (v j k)) ?_
  rw [hv, mapModes_sum]; exact Finset.sum_congr rfl fun j _ ↦ mapModes_outerProd L (v j)

end CPRank

section CPRankField
variable {m n : ℕ} {F : Type*} [Field F]

theorem cpRank_smul_le (hm : 0 < m) (c : F) (A : CubicTensor m n F) :
    cpRank (c • A) ≤ cpRank A := by
  set r := cpRank A
  obtain ⟨v, hv⟩ : ∃ v : Fin r → Fin m → Fin n → F, A = ∑ j, outerProd (v j) :=
    exists_eq_sum_outerProd_cpRank hm A
  refine cpRank_le_of_eq_sum (fun j ↦ Function.update (v j) ⟨0, hm⟩ (c • v j ⟨0, hm⟩)) ?_
  rw [hv, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    simpa [Function.update_eq_self] using (outerProd_update_smul (v j) ⟨0, hm⟩ c (v j ⟨0, hm⟩)).symm
theorem cpRank_smul_eq (hm : 0 < m) {c : F} (hc : c ≠ 0) (A : CubicTensor m n F) :
    cpRank (c • A) = cpRank A :=
  le_antisymm (cpRank_smul_le hm c A) <| by
    simpa [inv_smul_smul₀ hc] using cpRank_smul_le hm c⁻¹ (c • A)

/-- Order-2 matrix bridge over a field: `cpRank (CubicTensor.ofMatrix M) = M.rank`. -/
@[simp] theorem cpRank_ofMatrix_eq_rank (M : Matrix (Fin n) (Fin n) F) :
    cpRank (CubicTensor.ofMatrix M) = M.rank := by
  classical
  apply le_antisymm
  · let W := Submodule.span F (Set.range M.col)
    let b : Module.Basis (Fin M.rank) F W :=
      (Module.finBasis F W).reindex (finCongr (Matrix.rank_eq_finrank_span_cols M).symm)
    have hcol (l : Fin n) : M.col l ∈ W := Submodule.subset_span ⟨l, rfl⟩
    let coeff : Fin M.rank → Fin n → F := fun j l ↦ b.repr ⟨M.col l, hcol l⟩ j
    refine cpRank_le_of_eq_sum (fun j ↦ ![(b j : Fin n → F), coeff j]) (funext fun idx ↦ ?_)
    have hd := congrFun (congrArg Subtype.val (b.sum_repr ⟨M.col (idx 1), hcol (idx 1)⟩)) (idx 0)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hd
    rw [CubicTensor.ofMatrix_apply, show M (idx 0) (idx 1) = M.col (idx 1) (idx 0) from rfl,
      ← hd, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [outerProd_apply, Fin.prod_univ_two, coeff, mul_comm]
  · set r := cpRank (CubicTensor.ofMatrix M)
    obtain ⟨v, hv⟩ : ∃ v : Fin r → Fin 2 → Fin n → F,
        CubicTensor.ofMatrix M = ∑ j : Fin r, outerProd (v j) :=
      exists_eq_sum_outerProd_cpRank (by decide : 0 < 2) (CubicTensor.ofMatrix M)
    have hM : M = ∑ j : Fin r, Matrix.vecMulVec (v j 0) (v j 1) := by
      ext i l; simpa [CubicTensor.ofMatrix_apply, Finset.sum_apply, outerProd_apply,
        Fin.prod_univ_two, Matrix.sum_apply, Matrix.vecMulVec_apply] using congrFun hv ![i, l]
    rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span F (Set.range M.col) ≤
        Submodule.span F ((Finset.univ.image fun j : Fin r ↦ v j 0) : Set (Fin n → F)) := by
      rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
      rw [show M.col l = ∑ j : Fin r, (v j 1 l) • v j 0 by
        ext i; simp [hM, Matrix.col_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]]
      exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact (Submodule.finrank_mono hsub).trans
      ((finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp)))

end CPRankField

/-! ### Section 2: Mode permutations, inversion numbers, and symmetry / anti-symmetry -/

section ModePermutations
variable {m n : ℕ}

/-- Permute the modes of `A` by `σ : Equiv.Perm (Fin m)`: `(permTensor σ A) idx = A (idx ∘ σ)`. -/
def permTensor {R : Type*} (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) :
    CubicTensor m n R := fun idx ↦ A (idx ∘ σ)
theorem permTensor_def {R : Type*} (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) :
    permTensor σ A = fun idx ↦ A (idx ∘ σ) := by rfl
@[simp, grind =] theorem permTensor_apply {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : CubicTensor m n R) (idx : Fin m → Fin n) : permTensor σ A idx = A (idx ∘ σ) := by rfl
@[simp] theorem permTensor_one {R : Type*} (A : CubicTensor m n R) :
    permTensor (1 : Equiv.Perm (Fin m)) A = A := by rfl
theorem permTensor_mul {R : Type*} (τ σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) :
    permTensor (τ * σ) A = permTensor τ (permTensor σ A) := by rfl
@[simp] theorem permTensor_zero {R : Type*} [Zero R] (σ : Equiv.Perm (Fin m)) :
    permTensor σ (0 : CubicTensor m n R) = 0 := by rfl
@[simp] theorem permTensor_add {R : Type*} [Add R] (σ : Equiv.Perm (Fin m))
    (A B : CubicTensor m n R) : permTensor σ (A + B) = permTensor σ A + permTensor σ B := by rfl
@[simp] theorem permTensor_smul {S R : Type*} [SMul S R] (σ : Equiv.Perm (Fin m))
    (c : S) (A : CubicTensor m n R) : permTensor σ (c • A) = c • permTensor σ A := by rfl
theorem permTensor_sum {ι R : Type*} [AddCommMonoid R] (σ : Equiv.Perm (Fin m))
    (s : Finset ι) (f : ι → CubicTensor m n R) :
    permTensor σ (∑ i ∈ s, f i) = ∑ i ∈ s, permTensor σ (f i) := by
  funext idx; simp [permTensor_apply, Finset.sum_apply]

@[simp] theorem permTensor_outerProd {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin m))
    (v : Fin m → Fin n → R) :
    permTensor σ (outerProd v) = outerProd (fun k ↦ v (σ.symm k)) := by
  funext idx; simp only [permTensor_apply, outerProd_apply, Function.comp_apply]
  exact (Equiv.prod_comp σ.symm (fun k ↦ v k (idx (σ k)))).symm.trans <|
    Finset.prod_congr rfl fun k _ ↦ by simp

/-- Inversion number `τ(σ)` of `σ : Equiv.Perm (Fin m)`. -/
def inversionCount (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card
theorem inversionCount_def (σ : Equiv.Perm (Fin m)) : inversionCount σ =
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card :=
  by rfl

/-- `(-1) ^ inversionCount σ` coincides with `(Equiv.Perm.sign σ : ℤ)`. -/
theorem neg_one_pow_inversionCount (σ : Equiv.Perm (Fin m)) :
    ((-1 : ℤ) ^ inversionCount σ) = (Equiv.Perm.sign σ : ℤ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Finset.prod_sigma', Units.coe_prod]
  let P : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
  rw [show (∏ p ∈ (Finset.univ : Finset (Fin m)).sigma Finset.Ioi,
      (((if σ p.1 < σ p.2 then (1 : ℤˣ) else -1) : ℤˣ) : ℤ)) =
      ∏ p ∈ P, (if σ p.1 < σ p.2 then (1 : ℤ) else -1) from
    Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ by simpa [P] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa [P] using hp, rfl⟩) (fun _ _ ↦ by split_ifs <;> rfl)]
  let Q : Finset (Fin m × Fin m) := P.filter fun p ↦ ¬ σ p.1 < σ p.2
  have hQ : Q = (Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
    ext ⟨i, j⟩
    simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    exact fun hij ↦ ⟨fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hij.ne' (σ.injective heq),
      fun hlt ↦ not_lt_of_gt hlt⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p ↦ σ p.1 < σ p.2),
    Finset.prod_eq_one fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2], one_mul,
    show (∏ p ∈ Q, (if σ p.1 < σ p.2 then (1 : ℤ) else -1)) = ∏ _ ∈ Q, (-1 : ℤ) from
      Finset.prod_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2],
    Finset.prod_const, hQ, inversionCount_def]

/-- A tensor `A` is `σ`-symmetric if `permTensor σ A = A`. -/
def IsSigmaSymm {R : Type*} (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) : Prop :=
  permTensor σ A = A
theorem isSigmaSymm_def {R : Type*} (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) :
    IsSigmaSymm σ A = (permTensor σ A = A) := by rfl
@[simp, grind =] theorem isSigmaSymm_iff {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : CubicTensor m n R) : IsSigmaSymm σ A ↔ permTensor σ A = A := Iff.rfl
theorem isSymmetric_iff_forall_isSigmaSymm {R : Type*} (A : CubicTensor m n R) :
    A.IsSymmetric ↔ ∀ σ : Equiv.Perm (Fin m), IsSigmaSymm σ A := by
  simp [CubicTensor.isSymmetric_iff, isSigmaSymm_iff, funext_iff]

/-- A tensor `A` is `σ`-sign-symmetric if `permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A`. -/
def IsSigmaSignSymm {R : Type*} [Ring R] (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n R) :
    Prop := permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A
theorem isSigmaSignSymm_def {R : Type*} [Ring R] (σ : Equiv.Perm (Fin m))
    (A : CubicTensor m n R) :
    IsSigmaSignSymm σ A = (permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A) := by rfl
@[simp, grind =] theorem isSigmaSignSymm_iff {R : Type*} [Ring R] (σ : Equiv.Perm (Fin m))
    (A : CubicTensor m n R) :
    IsSigmaSignSymm σ A ↔ permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A := Iff.rfl
theorem isSigmaSignSymm_iff_inversionCount {R : Type*} [Ring R] (σ : Equiv.Perm (Fin m))
    (A : CubicTensor m n R) :
    IsSigmaSignSymm σ A ↔ permTensor σ A = ((-1 : ℤ) ^ inversionCount σ) • A := by
  rw [isSigmaSignSymm_iff, neg_one_pow_inversionCount]

/-- A tensor `A` is anti-symmetric if it is `σ`-sign-symmetric for all `σ : Equiv.Perm (Fin m)`. -/
def IsAntiSymmetric {R : Type*} [Ring R] (A : CubicTensor m n R) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), IsSigmaSignSymm σ A
theorem isAntiSymmetric_def {R : Type*} [Ring R] (A : CubicTensor m n R) :
    IsAntiSymmetric A = ∀ σ : Equiv.Perm (Fin m), IsSigmaSignSymm σ A := by rfl
@[simp, grind =] theorem isAntiSymmetric_iff {R : Type*} [Ring R] (A : CubicTensor m n R) :
    IsAntiSymmetric A ↔ ∀ σ : Equiv.Perm (Fin m), permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A :=
  Iff.rfl

/-- Repeated-index vanishing: when `2` is invertible in `R`, an anti-symmetric tensor vanishes on
any multi-index `idx` with `idx i = idx j` for distinct modes `i ≠ j`. -/
theorem IsAntiSymmetric.apply_eq_zero_of_eq {R : Type*} [Ring R] [Invertible (2 : R)]
    {A : CubicTensor m n R} (hA : IsAntiSymmetric A) {idx : Fin m → Fin n}
    {i j : Fin m} (hij : i ≠ j) (heq : idx i = idx j) : A idx = 0 := by
  have hswap := congrFun (isAntiSymmetric_iff A |>.mp hA (Equiv.swap i j)) idx
  have hcomp : idx ∘ Equiv.swap i j = idx := funext fun k ↦ by
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [heq]
    · by_cases hkj : k = j
      · subst hkj; simp [heq.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [permTensor_apply, hcomp, Equiv.Perm.sign_swap hij] at hswap
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply] at hswap
  have h2 : (2 : R) * A idx = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hswap
  simpa [← mul_assoc] using congrArg (⅟(2 : R) * ·) h2

/-- Order-2 bridge: `(CubicTensor.ofMatrix M)` is anti-symmetric if and only if `Mᵀ = -M`. -/
theorem isAntiSymmetric_ofMatrix_iff {R : Type*} [Ring R]
    (M : Matrix (Fin n) (Fin n) R) : IsAntiSymmetric (CubicTensor.ofMatrix M) ↔ Mᵀ = -M := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_,
    fun h ↦ (isAntiSymmetric_iff _).mpr fun σ ↦ funext fun idx ↦ ?_⟩
  · have hswap := congrFun (isAntiSymmetric_iff _ |>.mp h (Equiv.swap (0 : Fin 2) 1)) ![i, j]
    rw [permTensor_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hswap
    simpa [CubicTensor.ofMatrix_apply, Matrix.transpose_apply] using hswap
  · have h0 := (σ 0).isLt; have h1 := (σ 1).isLt
    have hne : (σ 0).val ≠ (σ 1).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with hv | hv
    · have hσ : σ = 1 := by
        ext k; fin_cases k
        · exact hv
        · change (σ 1).val = 1; omega
      rw [hσ]; simp
    · have hσ : σ = Equiv.swap 0 1 := by
        ext k; fin_cases k
        · exact hv
        · change (σ 1).val = 0; omega
      rw [hσ, permTensor_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simpa [CubicTensor.ofMatrix_apply, Matrix.transpose_apply] using
        congrFun (congrFun h (idx 0)) (idx 1)

end ModePermutations

/-! ### Section 3: Symmetrization, anti-symmetrization, and exterior / symmetric wedge products -/

section SymmAntiSymmOps
variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Symmetrization operator `\mathcal{S}(A) = (m!)^{-1/2} ∑_{σ ∈ S_m} σ(A)`. -/
noncomputable def symmOp (A : CubicTensor m n 𝕜) : CubicTensor m n 𝕜 :=
  (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) • ∑ σ : Equiv.Perm (Fin m), permTensor σ A
theorem symmOp_def (A : CubicTensor m n 𝕜) : symmOp A =
    (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) • ∑ σ : Equiv.Perm (Fin m), permTensor σ A := by rfl
@[simp, grind =] theorem symmOp_apply (A : CubicTensor m n 𝕜) (idx : Fin m → Fin n) :
    symmOp A idx =
      algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ * ∑ σ : Equiv.Perm (Fin m), A (idx ∘ σ) := by
  simp [symmOp_def, Finset.sum_apply]

/-- Anti-symmetrization operator `\mathcal{L}(A) = (m!)^{-1/2} ∑_{σ ∈ S_m} (-1)^{τ(σ)} σ(A)`. -/
noncomputable def antiSymmOp (A : CubicTensor m n 𝕜) : CubicTensor m n 𝕜 :=
  (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • permTensor σ A
theorem antiSymmOp_def (A : CubicTensor m n 𝕜) : antiSymmOp A =
    (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) •
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • permTensor σ A := by rfl
@[simp, grind =] theorem antiSymmOp_apply (A : CubicTensor m n 𝕜) (idx : Fin m → Fin n) :
    antiSymmOp A idx = algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • A (idx ∘ σ) := by
  simp [antiSymmOp_def, Finset.sum_apply]

@[simp] theorem symmOp_zero : symmOp (0 : CubicTensor m n 𝕜) = 0 := by simp [symmOp_def]
@[simp] theorem antiSymmOp_zero : antiSymmOp (0 : CubicTensor m n 𝕜) = 0 := by simp [antiSymmOp_def]
theorem symmOp_add (A B : CubicTensor m n 𝕜) : symmOp (A + B) = symmOp A + symmOp B := by
  simp [symmOp_def, Finset.sum_add_distrib, smul_add]
theorem antiSymmOp_add (A B : CubicTensor m n 𝕜) :
    antiSymmOp (A + B) = antiSymmOp A + antiSymmOp B := by
  simp [antiSymmOp_def, Finset.sum_add_distrib, smul_add]
theorem symmOp_smul (c : 𝕜) (A : CubicTensor m n 𝕜) : symmOp (c • A) = c • symmOp A := by
  funext idx; simp only [symmOp_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
theorem antiSymmOp_smul (c : 𝕜) (A : CubicTensor m n 𝕜) :
    antiSymmOp (c • A) = c • antiSymmOp A := by
  funext idx; simp only [antiSymmOp_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
  rw [show (∑ x : Equiv.Perm (Fin m), ((Equiv.Perm.sign x : ℤ) : 𝕜) * (c * A (idx ∘ x))) =
      c * ∑ x : Equiv.Perm (Fin m), ((Equiv.Perm.sign x : ℤ) : 𝕜) * A (idx ∘ x) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- `symmOp` bundled as a `𝕜`-linear endomorphism of `CubicTensor m n 𝕜`. -/
noncomputable def symmOpLinearMap : CubicTensor m n 𝕜 →ₗ[𝕜] CubicTensor m n 𝕜 :=
  ⟨⟨symmOp, symmOp_add⟩, symmOp_smul⟩

/-- `antiSymmOp` bundled as a `𝕜`-linear endomorphism of `CubicTensor m n 𝕜`. -/
noncomputable def antiSymmOpLinearMap : CubicTensor m n 𝕜 →ₗ[𝕜] CubicTensor m n 𝕜 :=
  ⟨⟨antiSymmOp, antiSymmOp_add⟩, antiSymmOp_smul⟩

@[simp] theorem permTensor_symmOp (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n 𝕜) :
    permTensor σ (symmOp A) = symmOp A := by
  rw [symmOp_def, permTensor_smul, permTensor_sum]; simp_rw [← permTensor_mul]
  congr 1; exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ ↦ permTensor τ A)

@[simp] theorem symmOp_permTensor (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n 𝕜) :
    symmOp (permTensor σ A) = symmOp A := by
  rw [symmOp_def, symmOp_def]; simp_rw [← permTensor_mul]
  congr 1; exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ ↦ permTensor τ A)

theorem isSymmetric_symmOp (A : CubicTensor m n 𝕜) : (symmOp A).IsSymmetric :=
  (isSymmetric_iff_forall_isSigmaSymm _).mpr fun σ ↦ permTensor_symmOp σ A

theorem permTensor_antiSymmOp (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n 𝕜) :
    permTensor σ (antiSymmOp A) = (Equiv.Perm.sign σ : ℤ) • antiSymmOp A := by
  rw [antiSymmOp_def, permTensor_smul, permTensor_sum, smul_comm]; congr 1
  rw [Finset.smul_sum]; simp_rw [permTensor_smul, ← permTensor_mul]
  refine Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
    (fun τ ↦ (Equiv.Perm.sign τ : ℤ) • permTensor (σ * τ) A) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  change (Equiv.Perm.sign (σ⁻¹ * θ) : ℤ) • permTensor (σ * (σ⁻¹ * θ)) A = _
  rw [← mul_assoc, mul_inv_cancel, one_mul, map_mul, Equiv.Perm.sign_inv, Units.val_mul, mul_smul]

theorem antiSymmOp_permTensor (σ : Equiv.Perm (Fin m)) (A : CubicTensor m n 𝕜) :
    antiSymmOp (permTensor σ A) = (Equiv.Perm.sign σ : ℤ) • antiSymmOp A := by
  rw [antiSymmOp_def, antiSymmOp_def, smul_comm]; congr 1
  rw [Finset.smul_sum]; simp_rw [← permTensor_mul]
  refine Equiv.sum_comp (Equiv.mulRight σ⁻¹)
    (fun τ ↦ (Equiv.Perm.sign τ : ℤ) • permTensor (τ * σ) A) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  change (Equiv.Perm.sign (θ * σ⁻¹) : ℤ) • permTensor ((θ * σ⁻¹) * σ) A = _
  rw [mul_assoc, inv_mul_cancel, mul_one, map_mul, Equiv.Perm.sign_inv, Units.val_mul,
    mul_comm (Equiv.Perm.sign θ : ℤ), mul_smul]

theorem isAntiSymmetric_antiSymmOp (A : CubicTensor m n 𝕜) : IsAntiSymmetric (antiSymmOp A) :=
  fun σ ↦ permTensor_antiSymmOp σ A

/-- Exact scaling of `symmOp` on symmetric tensors: `A.IsSymmetric` iff
`symmOp A = \sqrt{m!} • A`. -/
theorem isSymmetric_iff_symmOp_eq_sqrt_smul (A : CubicTensor m n 𝕜) :
    A.IsSymmetric ↔ symmOp A = (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)) • A := by
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsqrt_ne : Real.sqrt m.factorial ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  refine ⟨fun hA ↦ funext fun idx ↦ ?_, fun h ↦ ?_⟩
  · rw [symmOp_apply, Pi.smul_apply, smul_eq_mul,
      show (∑ σ : Equiv.Perm (Fin m), A (idx ∘ σ)) = (m.factorial : 𝕜) * A idx by
        rw [CubicTensor.isSymmetric_iff] at hA; simp [hA, Fintype.card_perm],
      ← mul_assoc, ← map_natCast (algebraMap ℝ 𝕜), ← map_mul]
    congr 2; rw [inv_mul_eq_div, div_eq_iff hsqrt_ne, Real.mul_self_sqrt hpos.le]
  · have hne : algebraMap ℝ 𝕜 (Real.sqrt m.factorial) ≠ 0 :=
      fun hz ↦ hsqrt_ne ((RingHom.injective (algebraMap ℝ 𝕜)) (hz.trans (map_zero _).symm))
    rw [show A = (algebraMap ℝ 𝕜 (Real.sqrt m.factorial))⁻¹ • symmOp A by
      rw [h, inv_smul_smul₀ hne]]
    exact CubicTensor.isSymmetric_smul _ (isSymmetric_symmOp A)

/-- Homogeneous polynomial scaling: `(symmOp A).homogForm x = \sqrt{m!} * A.homogForm x`. -/
theorem homogForm_symmOp (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (symmOp A).homogForm x = Real.sqrt m.factorial * A.homogForm x := by
  simp only [CubicTensor.homogForm_def, symmOp_apply, RCLike.ofReal_real_eq_id, id_eq,
    mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hperm (σ : Equiv.Perm (Fin m)) :
      (∑ idx : Fin m → Fin n, A (idx ∘ σ) * ∏ k : Fin m, x (idx k)) = A.homogForm x := by
    let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
      ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    rw [CubicTensor.homogForm_def, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [show ((idx ∘ σ.symm) ∘ σ) = idx from funext fun k ↦ by simp]
    congr 1; exact Equiv.prod_comp σ.symm (fun k ↦ x (idx k))
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]; congr 1
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]

/-- Discrepancy witness: the nonzero symmetric identity tensor `A : CubicTensor 2 2 ℝ` satisfies
`symmOp A = \sqrt{2} • A ≠ A`. -/
theorem symmOp_ne_self_witness :
    ∃ A : CubicTensor 2 2 ℝ, A.IsSymmetric ∧ A ≠ 0 ∧ symmOp A ≠ A := by
  refine ⟨CubicTensor.identity 2 2, (CubicTensor.isDiagonal_identity 2 2).isSymmetric, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (fun _ ↦ 0)
    rw [CubicTensor.identity_apply_const (by decide : 0 < 2)] at h1; exact one_ne_zero h1
  · intro heq
    have hscale := (isSymmetric_iff_symmOp_eq_sqrt_smul (𝕜 := ℝ)
      (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ)).mp
      (CubicTensor.isDiagonal_identity 2 2).isSymmetric
    rw [heq] at hscale
    have hval := congrFun hscale (fun _ ↦ 0)
    simp only [CubicTensor.identity_apply_const (by decide : 0 < 2), RCLike.ofReal_real_eq_id,
      id_eq, Pi.smul_apply, smul_eq_mul, mul_one, Nat.factorial_two, Nat.cast_ofNat] at hval
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hval
    norm_num [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq

/-- Exterior wedge product `v 0 ∧ ⋯ ∧ v (m - 1) = \mathcal{L}(v 0 × ⋯ × v (m - 1))`. -/
noncomputable def extWedge (v : Fin m → Fin n → 𝕜) : CubicTensor m n 𝕜 := antiSymmOp (outerProd v)
theorem extWedge_def (v : Fin m → Fin n → 𝕜) : extWedge v = antiSymmOp (outerProd v) := by rfl

/-- Symmetric vee product `v 0 ∨ ⋯ ∨ v (m - 1) = \mathcal{S}(v 0 × ⋯ × v (m - 1))`. -/
noncomputable def symmWedge (v : Fin m → Fin n → 𝕜) : CubicTensor m n 𝕜 := symmOp (outerProd v)
theorem symmWedge_def (v : Fin m → Fin n → 𝕜) : symmWedge v = symmOp (outerProd v) := by rfl

theorem extWedge_eq_sum_perm (v : Fin m → Fin n → 𝕜) :
    extWedge v = (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) •
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • outerProd (fun k ↦ v (σ k)) := by
  rw [extWedge_def, antiSymmOp_def]; congr 1; simp_rw [permTensor_outerProd]
  refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ) • outerProd (fun k ↦ v (σ.symm k))) |>.symm.trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Equiv.Perm.sign_inv]; rfl

theorem symmWedge_eq_sum_perm (v : Fin m → Fin n → 𝕜) :
    symmWedge v = (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) •
      ∑ σ : Equiv.Perm (Fin m), outerProd (fun k ↦ v (σ k)) := by
  rw [symmWedge_def, symmOp_def]; congr 1; simp_rw [permTensor_outerProd]
  refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
    (fun σ ↦ outerProd (fun k ↦ v (σ.symm k))) |>.symm.trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

@[simp, grind =] theorem extWedge_apply_eq_det (v : Fin m → Fin n → 𝕜) (idx : Fin m → Fin n) :
    extWedge v idx =
      algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ * (Matrix.of fun k j ↦ v k (idx j)).det := by
  rw [extWedge_eq_sum_perm, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.det_apply]; congr 1

@[simp, grind =] theorem symmWedge_apply_eq_permanent (v : Fin m → Fin n → 𝕜)
    (idx : Fin m → Fin n) : symmWedge v idx =
      algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ * (Matrix.of fun k j ↦ v k (idx j)).permanent := by
  rw [symmWedge_eq_sum_perm, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.permanent]
  congr 1

end SymmAntiSymmOps

section SeparablePredicates
variable {m n : ℕ}

/-- A real cubic tensor `A` is separable symmetric if `A = symmWedge v` for some `m` vectors. -/
def IsSeparableSymm (A : CubicTensor m n ℝ) : Prop := ∃ v : Fin m → Fin n → ℝ, A = symmWedge v
theorem isSeparableSymm_def (A : CubicTensor m n ℝ) :
    IsSeparableSymm A = ∃ v : Fin m → Fin n → ℝ, A = symmWedge v := by rfl
@[simp, grind =] theorem isSeparableSymm_iff (A : CubicTensor m n ℝ) :
    IsSeparableSymm A ↔ ∃ v : Fin m → Fin n → ℝ, A = symmWedge v := Iff.rfl

/-- A real cubic tensor `A` is separable anti-symmetric (SAS) if `A = extWedge v`. -/
def IsSeparableAntiSymm (A : CubicTensor m n ℝ) : Prop := ∃ v : Fin m → Fin n → ℝ, A = extWedge v
theorem isSeparableAntiSymm_def (A : CubicTensor m n ℝ) :
    IsSeparableAntiSymm A = ∃ v : Fin m → Fin n → ℝ, A = extWedge v := by rfl
@[simp, grind =] theorem isSeparableAntiSymm_iff (A : CubicTensor m n ℝ) :
    IsSeparableAntiSymm A ↔ ∃ v : Fin m → Fin n → ℝ, A = extWedge v := Iff.rfl

/-- A real cubic tensor `A` is separable if it is separable symmetric or separable
anti-symmetric. -/
def IsSeparable (A : CubicTensor m n ℝ) : Prop := IsSeparableSymm A ∨ IsSeparableAntiSymm A
theorem isSeparable_def (A : CubicTensor m n ℝ) :
    IsSeparable A = (IsSeparableSymm A ∨ IsSeparableAntiSymm A) := by rfl
@[simp, grind =] theorem isSeparable_iff (A : CubicTensor m n ℝ) :
    IsSeparable A ↔ IsSeparableSymm A ∨ IsSeparableAntiSymm A := Iff.rfl

end SeparablePredicates

/-! ### Section 4: Tensor inner product, Gram matrix, singular values, and wedge multilinearity -/

section InnerGramWedge
variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Sesquilinear inner product `⟨A, B⟩ = ∑ idx, star (A idx) * B idx` on `CubicTensor m n 𝕜`. -/
def tensorInner (A B : CubicTensor m n 𝕜) : 𝕜 := ∑ idx : Fin m → Fin n, star (A idx) * B idx
theorem tensorInner_def (A B : CubicTensor m n 𝕜) :
    tensorInner A B = ∑ idx : Fin m → Fin n, star (A idx) * B idx := by rfl

@[simp] theorem tensorInner_real_eq (A B : CubicTensor m n ℝ) :
    tensorInner A B = ∑ idx : Fin m → Fin n, A idx * B idx := by simp [tensorInner_def]

/-- Frobenius norm `‖A‖ = √(∑ idx, ‖A idx‖ ^ 2)` of a cubic tensor. -/
noncomputable def frobNorm (A : CubicTensor m n 𝕜) : ℝ :=
  Real.sqrt (∑ idx : Fin m → Fin n, ‖A idx‖ ^ 2)
theorem frobNorm_def (A : CubicTensor m n 𝕜) :
    frobNorm A = Real.sqrt (∑ idx : Fin m → Fin n, ‖A idx‖ ^ 2) := by rfl

theorem tensorInner_self_eq_sum_norm_sq (A : CubicTensor m n 𝕜) :
    tensorInner A A = algebraMap ℝ 𝕜 (∑ idx : Fin m → Fin n, ‖A idx‖ ^ 2) := by
  rw [tensorInner_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.star_def, RCLike.conj_mul, map_pow]

@[simp] theorem frobNorm_eq_zero_iff (A : CubicTensor m n 𝕜) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

/-- Gram matrix `G_{i, j} = ∑ k, star (u i k) * v j k` of two `m`-tuples of vectors. -/
def gramMatrix (u v : Fin m → Fin n → 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ ∑ k : Fin n, star (u i k) * v j k
theorem gramMatrix_def (u v : Fin m → Fin n → 𝕜) :
    gramMatrix u v = Matrix.of fun i j ↦ ∑ k : Fin n, star (u i k) * v j k := by rfl

@[simp, grind =] theorem gramMatrix_apply (u v : Fin m → Fin n → 𝕜) (i j : Fin m) :
    gramMatrix u v i j = ∑ k : Fin n, star (u i k) * v j k := by rfl
theorem gramMatrix_real_apply (u v : Fin m → Fin n → ℝ) (i j : Fin m) :
    gramMatrix u v i j = u i ⬝ᵥ v j := by simp [gramMatrix_apply, dotProduct]

private lemma tensorInner_permTensor_left (σ : Equiv.Perm (Fin m)) (A B : CubicTensor m n 𝕜) :
    tensorInner (permTensor σ A) B = tensorInner A (permTensor σ.symm B) := by
  simp only [tensorInner_def, permTensor_apply]
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [show ((idx ∘ σ.symm) ∘ σ) = idx from funext fun k ↦ by simp]

private lemma tensorInner_outerProd (u v : Fin m → Fin n → 𝕜) :
    tensorInner (outerProd u) (outerProd v) = ∏ i : Fin m, gramMatrix u v i i := by
  simp only [tensorInner_def, outerProd_apply, star_prod, ← Finset.prod_mul_distrib,
    gramMatrix_apply]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (i : Fin m) (k : Fin n) ↦ star (u i k) * v i k).symm

private lemma star_sqrt_inv_mul_factorial :
    star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) *
      algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ * (m.factorial : 𝕜) = 1 := by
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hst : star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) =
      algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ := by
    rw [RCLike.star_def]; exact RCLike.conj_ofReal (Real.sqrt m.factorial)⁻¹
  rw [hst, ← map_natCast (algebraMap ℝ 𝕜), ← map_mul, ← map_mul,
    show (Real.sqrt m.factorial)⁻¹ * (Real.sqrt m.factorial)⁻¹ * (m.factorial : ℝ) = 1 by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'], map_one]

/-- Inner product of exterior wedge products equals the Gram determinant. -/
theorem tensorInner_extWedge (u v : Fin m → Fin n → 𝕜) :
    tensorInner (extWedge u) (extWedge v) = (gramMatrix u v).det := by
  rw [extWedge_def, extWedge_def, tensorInner_def]
  simp only [antiSymmOp_apply, star_mul, star_sum, star_zsmul]
  have hswap : (∑ idx : Fin m → Fin n,
      (∑ θ : Equiv.Perm (Fin m), (Equiv.Perm.sign θ : ℤ) • star (outerProd u (idx ∘ θ))) *
        star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) *
      (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ *
        ∑ κ : Equiv.Perm (Fin m), (Equiv.Perm.sign κ : ℤ) • outerProd v (idx ∘ κ))) =
      star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) *
        algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ *
        ∑ θ : Equiv.Perm (Fin m), ∑ κ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign (θ⁻¹ * κ) : ℤ) : 𝕜) *
            tensorInner (permTensor θ (outerProd u)) (permTensor κ (outerProd v)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp only [tensorInner_def, permTensor_apply, Finset.mul_sum, zsmul_eq_mul, map_mul,
      Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  have hinner (θ : Equiv.Perm (Fin m)) :
      (∑ κ : Equiv.Perm (Fin m), ((Equiv.Perm.sign (θ⁻¹ * κ) : ℤ) : 𝕜) *
        tensorInner (permTensor θ (outerProd u)) (permTensor κ (outerProd v))) =
      (gramMatrix u v).det := by
    simp_rw [tensorInner_permTensor_left, ← permTensor_mul]
    let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      (Equiv.inv (Equiv.Perm (Fin m))).trans (Equiv.mulLeft θ)
    refine Equiv.sum_comp e
      (fun κ ↦ ((Equiv.Perm.sign (θ⁻¹ * κ) : ℤ) : 𝕜) *
        tensorInner (outerProd u) (permTensor (θ.symm * κ) (outerProd v))) |>.symm.trans ?_
    rw [← Matrix.det_transpose, Matrix.det_apply]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    change ((Equiv.Perm.sign (θ⁻¹ * (θ * δ⁻¹)) : ℤ) : 𝕜) *
      tensorInner (outerProd u) (permTensor (θ⁻¹ * (θ * δ⁻¹)) (outerProd v)) =
      (Equiv.Perm.sign δ : ℤ) • ∏ i : Fin m, (gramMatrix u v)ᵀ (δ i) i
    rw [← mul_assoc, inv_mul_cancel, one_mul, Equiv.Perm.sign_inv, permTensor_outerProd,
      tensorInner_outerProd,
      show (∏ i : Fin m, gramMatrix u (fun k ↦ v ((Equiv.symm δ⁻¹) k)) i i) =
        ∏ i : Fin m, (gramMatrix u v)ᵀ (δ i) i from Finset.prod_congr rfl fun i _ ↦ by
          simp only [gramMatrix_apply, Matrix.transpose_apply]; rfl,
      zsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, star_sqrt_inv_mul_factorial, one_mul]

theorem tensorInner_extWedge_real (u v : Fin m → Fin n → ℝ) :
    tensorInner (extWedge u) (extWedge v) = (Matrix.of fun i j ↦ u i ⬝ᵥ v j).det := by
  rw [tensorInner_extWedge]; rfl

/-- Inner product of symmetric wedge products equals the Gram permanent. -/
theorem tensorInner_symmWedge (u v : Fin m → Fin n → 𝕜) :
    tensorInner (symmWedge u) (symmWedge v) = (gramMatrix u v).permanent := by
  rw [symmWedge_def, symmWedge_def, tensorInner_def]
  simp only [symmOp_apply, star_mul, star_sum]
  have hswap : (∑ idx : Fin m → Fin n,
      (∑ θ : Equiv.Perm (Fin m), star (outerProd u (idx ∘ θ))) *
        star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) *
      (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ *
        ∑ κ : Equiv.Perm (Fin m), outerProd v (idx ∘ κ))) =
      star (algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹) *
        algebraMap ℝ 𝕜 (Real.sqrt m.factorial)⁻¹ *
        ∑ θ : Equiv.Perm (Fin m), ∑ κ : Equiv.Perm (Fin m),
          tensorInner (permTensor θ (outerProd u)) (permTensor κ (outerProd v)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp only [tensorInner_def, permTensor_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  have hinner (θ : Equiv.Perm (Fin m)) :
      (∑ κ : Equiv.Perm (Fin m),
        tensorInner (permTensor θ (outerProd u)) (permTensor κ (outerProd v))) =
      (gramMatrix u v).permanent := by
    simp_rw [tensorInner_permTensor_left, ← permTensor_mul]
    let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      (Equiv.inv (Equiv.Perm (Fin m))).trans (Equiv.mulLeft θ)
    refine Equiv.sum_comp e
      (fun κ ↦ tensorInner (outerProd u) (permTensor (θ.symm * κ) (outerProd v))) |>.symm.trans ?_
    rw [← Matrix.permanent_transpose, Matrix.permanent]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    change tensorInner (outerProd u) (permTensor (θ⁻¹ * (θ * δ⁻¹)) (outerProd v)) = _
    rw [← mul_assoc, inv_mul_cancel, one_mul, permTensor_outerProd, tensorInner_outerProd]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [gramMatrix_apply, Matrix.transpose_apply]; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, star_sqrt_inv_mul_factorial, one_mul]

theorem tensorInner_symmWedge_real (u v : Fin m → Fin n → ℝ) :
    tensorInner (symmWedge u) (symmWedge v) = (Matrix.of fun i j ↦ u i ⬝ᵥ v j).permanent := by
  rw [tensorInner_symmWedge]; rfl

/-- Frobenius norm of the exterior wedge product of the columns of `U : Matrix (Fin n) (Fin m) 𝕜`
equals the product of the first `m` singular values of `U.toEuclideanLin`. -/
theorem frobNorm_extWedge_cols_rcLike (U : Matrix (Fin n) (Fin m) 𝕜) :
    frobNorm (extWedge (fun j i ↦ U i j)) = ∏ i : Fin m, (U.toEuclideanLin).singularValues i := by
  let u : Fin m → Fin n → 𝕜 := fun j i ↦ U i j
  have hgram : gramMatrix u u = Uᴴ * U :=
    Matrix.ext fun _ _ ↦ by simp [gramMatrix_apply, u, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let T : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := U.toEuclideanLin
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = m := finrank_euclideanSpace_fin
  have hdet_mat : (Uᴴ * U).det = (LinearMap.adjoint T ∘ₗ T).det := by
    let bm := (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis
    let bn := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    rw [← LinearMap.det_toLin bm (Uᴴ * U), Matrix.toLin_mul bm bn bm,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hdet_eig : (LinearMap.adjoint T ∘ₗ T).det =
      ∏ i : Fin m, algebraMap ℝ 𝕜 (T.singularValues i ^ 2) := by
    rw [T.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues hfin]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← T.sq_singularValues_fin hfin i]
  have hself : algebraMap ℝ 𝕜 (∑ idx : Fin m → Fin n, ‖extWedge u idx‖ ^ 2) =
      algebraMap ℝ 𝕜 ((∏ i : Fin m, T.singularValues i) ^ 2) := by
    rw [← tensorInner_self_eq_sum_norm_sq, tensorInner_extWedge, hgram, hdet_mat, hdet_eig,
      ← map_prod, ← Finset.prod_pow]
  rw [frobNorm_def, (RingHom.injective (algebraMap ℝ 𝕜)) hself]
  exact Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ T.singularValues_nonneg i)

theorem frobNorm_extWedge_cols (U : Matrix (Fin n) (Fin m) ℂ) :
    frobNorm (extWedge (fun j i ↦ U i j)) = ∏ i : Fin m, (U.toEuclideanLin).singularValues i :=
  frobNorm_extWedge_cols_rcLike U

/-- `extWedge u = 0` if and only if the vectors `u : Fin m → Fin n → 𝕜` are linearly dependent. -/
theorem extWedge_eq_zero_iff_not_linearIndependent (u : Fin m → Fin n → 𝕜) :
    extWedge u = 0 ↔ ¬ LinearIndependent 𝕜 u := by
  let U : Matrix (Fin n) (Fin m) 𝕜 := Matrix.of fun i j ↦ u j i
  have hgram : gramMatrix u u = Uᴴ * U :=
    Matrix.ext fun _ _ ↦ by simp [gramMatrix_apply, U, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hzero : extWedge u = 0 ↔ (Uᴴ * U).det = 0 := by
    rw [← frobNorm_eq_zero_iff, frobNorm_def,
      Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← (RingHom.injective (algebraMap ℝ 𝕜)).eq_iff, map_zero,
      ← tensorInner_self_eq_sum_norm_sq, tensorInner_extWedge, hgram]
  have hker (v : Fin m → 𝕜) : (Uᴴ * U) *ᵥ v = 0 ↔ U *ᵥ v = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
    have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, dotProduct_zero]
    have hnorm : algebraMap ℝ 𝕜 (∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2) = 0 := by
      rw [map_sum, ← hdot, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_pow]
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp <|
      (RingHom.injective (algebraMap ℝ 𝕜)) (hnorm.trans (map_zero _).symm)
    ext i; simpa using hsum0 i (Finset.mem_univ i)
  rw [hzero, ← Matrix.exists_mulVec_eq_zero_iff, show u = U.col from rfl,
    ← Matrix.mulVec_injective_iff, show Function.Injective U.mulVec ↔ ∀ v, U *ᵥ v = 0 → v = 0 by
      change Function.Injective U.mulVecLin ↔ _
      rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff], not_forall]
  exact ⟨fun ⟨v, hv, hmul⟩ ↦ ⟨v, fun h ↦ hv (h ((hker v).mp hmul))⟩,
    fun ⟨v, hv⟩ ↦ by rw [not_imp] at hv; exact ⟨v, hv.2, (hker v).mpr hv.1⟩⟩

theorem extWedge_update_add (v : Fin m → Fin n → 𝕜) (j : Fin m) (u w : Fin n → 𝕜) :
    extWedge (Function.update v j (u + w)) =
      extWedge (Function.update v j u) + extWedge (Function.update v j w) := by
  rw [extWedge_def, outerProd_update_add, antiSymmOp_add, ← extWedge_def, ← extWedge_def]

theorem extWedge_update_smul (v : Fin m → Fin n → 𝕜) (j : Fin m) (c : 𝕜) (u : Fin n → 𝕜) :
    extWedge (Function.update v j (c • u)) = c • extWedge (Function.update v j u) := by
  rw [extWedge_def, outerProd_update_smul, antiSymmOp_smul, ← extWedge_def]

/-- `extWedge` bundled as a `𝕜`-multilinear map on `m` vectors in `Fin n → 𝕜`. -/
noncomputable def extWedgeMultilinear :
    MultilinearMap (RingHom.id 𝕜) (fun _ : Fin m ↦ Fin n → 𝕜) (CubicTensor m n 𝕜) where
  toFun := extWedge
  map_update_add' {dec} v j u w := by
    rw [Subsingleton.elim dec (instDecidableEqFin m)]; exact extWedge_update_add v j u w
  map_update_smul' {dec} v j c u := by
    rw [Subsingleton.elim dec (instDecidableEqFin m)]; exact extWedge_update_smul v j c u
@[simp] theorem extWedgeMultilinear_apply (v : Fin m → Fin n → 𝕜) :
    extWedgeMultilinear v = extWedge v := by simp [extWedgeMultilinear]

theorem extWedge_eq_zero_of_eq {v : Fin m → Fin n → 𝕜} {i j : Fin m} (hij : i ≠ j)
    (heq : v i = v j) : extWedge v = 0 :=
  funext fun idx ↦ by
    rw [extWedge_apply_eq_det, Pi.zero_apply,
      Matrix.det_zero_of_row_eq hij (funext fun _ ↦ by simp [heq]), mul_zero]

theorem isAntiSymmetric_extWedge_rcLike (v : Fin m → Fin n → 𝕜) :
    IsAntiSymmetric (extWedge v) := isAntiSymmetric_antiSymmOp (outerProd v)
theorem isAntiSymmetric_extWedge (v : Fin m → Fin n → ℝ) :
    IsAntiSymmetric (extWedge v) := isAntiSymmetric_extWedge_rcLike v
theorem isSymmetric_symmWedge (v : Fin m → Fin n → 𝕜) :
    (symmWedge v).IsSymmetric := isSymmetric_symmOp (outerProd v)

end InnerGramWedge

/-! ### Section 5: Mode-insertion product, bowtie product, and recursive wedge identities -/

section BowtieProduct
variable {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Extensive mode-insertion S-product `A ⊠_j u` inserting vector `u` at mode `j : Fin (p + 1)`. -/
def modeInsertProd (A : CubicTensor p n 𝕜) (j : Fin (p + 1)) (u : Fin n → 𝕜) :
    CubicTensor (p + 1) n 𝕜 := fun idx ↦ A (j.removeNth idx) * u (idx j)
theorem modeInsertProd_def (A : CubicTensor p n 𝕜) (j : Fin (p + 1)) (u : Fin n → 𝕜) :
    modeInsertProd A j u = fun idx ↦ A (j.removeNth idx) * u (idx j) := by rfl
@[simp, grind =] theorem modeInsertProd_apply (A : CubicTensor p n 𝕜) (j : Fin (p + 1))
    (u : Fin n → 𝕜) (idx : Fin (p + 1) → Fin n) :
    modeInsertProd A j u idx = A (j.removeNth idx) * u (idx j) := by rfl

/-- Literal unsigned bowtie product `A ⋈ u = (p + 1)⁻¹ ∑_{j = 0}^p A ⊠_j u`. -/
noncomputable def bowtieProd (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) : CubicTensor (p + 1) n 𝕜 :=
  fun idx ↦ algebraMap ℝ 𝕜 (p + 1 : ℝ)⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx
theorem bowtieProd_def (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) : bowtieProd A u =
    fun idx ↦ algebraMap ℝ 𝕜 (p + 1 : ℝ)⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx := by rfl
@[simp, grind =] theorem bowtieProd_apply (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜)
    (idx : Fin (p + 1) → Fin n) : bowtieProd A u idx =
      algebraMap ℝ 𝕜 (p + 1 : ℝ)⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx := by rfl

/-- Counterexample to the literal unsigned bowtie recurrence on `p = 2, n = 3`. -/
theorem bowtieProd_extWedge_ne_witness :
    let v₁ : Fin 3 → ℝ := Pi.single 0 1
    let v₂ : Fin 3 → ℝ := Pi.single 1 1
    let v₃ : Fin 3 → ℝ := Pi.single 2 1
    bowtieProd (extWedge ![v₁, v₂]) v₃ ≠ extWedge ![v₁, v₂, v₃] ∧
      ¬ IsAntiSymmetric (bowtieProd (extWedge ![v₁, v₂]) v₃) := by
  dsimp only
  let v₁ : Fin 3 → ℝ := Pi.single 0 1; let v₂ : Fin 3 → ℝ := Pi.single 1 1
  let v₃ : Fin 3 → ℝ := Pi.single 2 1
  have hdet12 (a b : Fin 3) : extWedge ![v₁, v₂] ![a, b] =
      (Real.sqrt 2)⁻¹ * ((if a = 0 then 1 else 0) * (if b = 1 then 1 else 0) -
        (if b = 0 then 1 else 0) * (if a = 1 then 1 else 0)) := by
    rw [extWedge_apply_eq_det, Nat.factorial_two, Nat.cast_ofNat, Matrix.det_fin_two]
    fin_cases a <;> fin_cases b <;> simp [v₁, v₂, Pi.single_apply]
  have hr (idx : Fin 3 → Fin 3) : Fin.removeNth 0 idx = ![idx 1, idx 2] ∧
      Fin.removeNth 1 idx = ![idx 0, idx 2] ∧ Fin.removeNth 2 idx = ![idx 0, idx 1] :=
    ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl⟩
  have h021 : bowtieProd (extWedge ![v₁, v₂]) v₃ ![0, 2, 1] = (3 * Real.sqrt 2)⁻¹ := by
    obtain ⟨hr0, hr1, hr2⟩ := hr ![0, 2, 1]
    rw [bowtieProd_apply, Fin.sum_univ_three]
    simp only [RCLike.ofReal_real_eq_id, id_eq, modeInsertProd_apply, hr0, hr1, hr2, hdet12, v₃,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.single_apply]
    norm_num; ring
  have h012 : bowtieProd (extWedge ![v₁, v₂]) v₃ ![0, 1, 2] = (3 * Real.sqrt 2)⁻¹ := by
    obtain ⟨hr0, hr1, hr2⟩ := hr ![0, 1, 2]
    rw [bowtieProd_apply, Fin.sum_univ_three]
    simp only [RCLike.ofReal_real_eq_id, id_eq, modeInsertProd_apply, hr0, hr1, hr2, hdet12, v₃,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.single_apply]
    norm_num; ring
  have hpos : (0 : ℝ) < (3 * Real.sqrt 2)⁻¹ := by positivity
  have hnot_anti : ¬ IsAntiSymmetric (bowtieProd (extWedge ![v₁, v₂]) v₃) := fun hanti ↦ by
    have hswap := congrFun (isAntiSymmetric_iff _ |>.mp hanti (Equiv.swap (1 : Fin 3) 2)) ![0, 1, 2]
    rw [permTensor_apply, show (![0, 1, 2] : Fin 3 → Fin 3) ∘ Equiv.swap (1 : Fin 3) 2 = ![0, 2, 1]
      by ext k; fin_cases k <;> rfl, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at hswap
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply, h021, h012] at hswap
    linarith
  exact ⟨fun heq ↦ hnot_anti (heq ▸ isAntiSymmetric_extWedge ![v₁, v₂, v₃]), hnot_anti⟩

/-- Repaired signed exterior bowtie product
`A ⋈_∧ u = (p + 1)^{-1/2} ∑_{j = 0}^p (-1)^{p - j} A ⊠_j u`. -/
noncomputable def signedBowtieProd (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) :
    CubicTensor (p + 1) n 𝕜 := fun idx ↦ algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ *
    ∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) * modeInsertProd A j u idx
theorem signedBowtieProd_def (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) :
    signedBowtieProd A u = fun idx ↦ algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ *
      ∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) * modeInsertProd A j u idx := by rfl
@[simp, grind =] theorem signedBowtieProd_apply (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜)
    (idx : Fin (p + 1) → Fin n) : signedBowtieProd A u idx = algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ *
      ∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) * modeInsertProd A j u idx := by rfl

/-- Repaired symmetric bowtie product `A ⋈_∨ u = (p + 1)^{-1/2} ∑_{j = 0}^p A ⊠_j u`. -/
noncomputable def symmBowtieProd (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) :
    CubicTensor (p + 1) n 𝕜 :=
  fun idx ↦ algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx
theorem symmBowtieProd_def (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜) : symmBowtieProd A u = fun idx ↦
    algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx := by rfl
@[simp, grind =] theorem symmBowtieProd_apply (A : CubicTensor p n 𝕜) (u : Fin n → 𝕜)
    (idx : Fin (p + 1) → Fin n) : symmBowtieProd A u idx =
      algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ * ∑ j : Fin (p + 1), modeInsertProd A j u idx := by rfl

/-- Recursive exterior wedge identity:
`signedBowtieProd (extWedge v) u = extWedge (Fin.snoc v u)`. -/
theorem signedBowtieProd_extWedge (v : Fin p → Fin n → 𝕜) (u : Fin n → 𝕜) :
    signedBowtieProd (extWedge v) u = extWedge (Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v u) := by
  funext idx; rw [signedBowtieProd_apply, extWedge_apply_eq_det]
  have hsqrt : algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ * algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ =
      algebraMap ℝ 𝕜 (Real.sqrt (p + 1).factorial)⁻¹ := by
    rw [← map_mul, ← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ p + 1),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) 𝕜 :=
    Matrix.of fun k j ↦ Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v u k (idx j)
  change algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ *
      (∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) * (extWedge v (j.removeNth idx) * u (idx j))) =
    algebraMap ℝ 𝕜 (Real.sqrt (p + 1).factorial)⁻¹ * M.det
  simp_rw [extWedge_apply_eq_det]
  rw [show (∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) *
      ((algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ *
        (Matrix.of fun k l ↦ v k (j.removeNth idx l)).det) * u (idx j))) =
      algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ *
        ∑ j : Fin (p + 1), ((-1 : 𝕜) ^ (p - j.val)) * u (idx j) *
          (Matrix.of fun k l ↦ v k (j.removeNth idx l)).det by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_assoc, hsqrt]
  congr 1; rw [Matrix.det_succ_row M (Fin.last p)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (-1 : 𝕜) ^ (p - j.val) = (-1 : 𝕜) ^ ((Fin.last p : ℕ) + (j : ℕ)) by
        rw [Fin.val_last, show p + j.val = (p - j.val) + 2 * j.val by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one],
      show M (Fin.last p) j = u (idx j) by simp [M, Fin.snoc_last],
      show M.submatrix (Fin.last p).succAbove j.succAbove =
        Matrix.of fun k l ↦ v k (j.removeNth idx l) by
        ext k l; simp [M, Fin.succAbove_last, Fin.snoc_castSucc, Fin.removeNth]]

private lemma permanent_succ_column_zero {R : Type*} [CommSemiring R] {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) R) :
    M.permanent = ∑ i : Fin (q + 1), M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.coe_refl, id_eq,
      Fin.succAbove_zero, Matrix.permanent, Finset.mul_sum, Matrix.submatrix_apply]
  · rw [← Matrix.permanent_permute_cols i.cycleRange (M.submatrix i.succ.succAbove Fin.succ),
      Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_cycleRange,
      Matrix.submatrix_apply, id_eq]

private lemma permanent_succ_row_last {R : Type*} [CommSemiring R] {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) R) : M.permanent = ∑ j : Fin (q + 1),
      M (Fin.last q) j * (M.submatrix (Fin.last q).succAbove j.succAbove).permanent := by
  let cyc : Equiv.Perm (Fin (q + 1)) := (Fin.last q).cycleRange
  rw [← Matrix.permanent_transpose M, ← Matrix.permanent_permute_rows cyc.symm Mᵀ,
    permanent_succ_column_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj0 : (Mᵀ.submatrix id cyc.symm) j 0 = M (Fin.last q) j := by
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    have hval := Fin.coe_cycleRange_of_le (le_refl (Fin.last q))
    simp only [↓reduceIte] at hval; rw [(Equiv.symm_apply_eq cyc).mpr (Fin.ext hval).symm]
  rw [hj0]; congr 1
  rw [← Matrix.permanent_transpose ((Mᵀ.submatrix id cyc.symm).submatrix j.succAbove Fin.succ)]
  congr 1; ext k l
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.succAbove_last]
  have hlt : k.castSucc < Fin.last q := Fin.castSucc_lt_last k
  have hval := Fin.coe_cycleRange_of_le hlt.le
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne] at hval
  rw [(Equiv.symm_apply_eq cyc).mpr (Fin.ext hval).symm]

/-- Recursive symmetric wedge identity:
`symmBowtieProd (symmWedge v) u = symmWedge (Fin.snoc v u)`. -/
theorem symmBowtieProd_symmWedge (v : Fin p → Fin n → 𝕜) (u : Fin n → 𝕜) :
    symmBowtieProd (symmWedge v) u = symmWedge (Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v u) := by
  funext idx; rw [symmBowtieProd_apply, symmWedge_apply_eq_permanent]
  have hsqrt : algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ * algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ =
      algebraMap ℝ 𝕜 (Real.sqrt (p + 1).factorial)⁻¹ := by
    rw [← map_mul, ← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ p + 1),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) 𝕜 :=
    Matrix.of fun k j ↦ Fin.snoc (α := fun _ ↦ Fin n → 𝕜) v u k (idx j)
  change algebraMap ℝ 𝕜 (Real.sqrt (p + 1))⁻¹ *
      (∑ j : Fin (p + 1), symmWedge v (j.removeNth idx) * u (idx j)) =
    algebraMap ℝ 𝕜 (Real.sqrt (p + 1).factorial)⁻¹ * M.permanent
  simp_rw [symmWedge_apply_eq_permanent]
  rw [show (∑ j : Fin (p + 1),
      (algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ *
        (Matrix.of fun k l ↦ v k (j.removeNth idx l)).permanent) * u (idx j)) =
      algebraMap ℝ 𝕜 (Real.sqrt p.factorial)⁻¹ *
        ∑ j : Fin (p + 1), u (idx j) * (Matrix.of fun k l ↦ v k (j.removeNth idx l)).permanent by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_assoc, hsqrt]
  congr 1; rw [permanent_succ_row_last M]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M (Fin.last p) j = u (idx j) by simp [M, Fin.snoc_last],
      show M.submatrix (Fin.last p).succAbove j.succAbove =
        Matrix.of fun k l ↦ v k (j.removeNth idx l) by
        ext k l; simp [M, Fin.succAbove_last, Fin.snoc_castSucc, Fin.removeNth]]

end BowtieProduct

/-! ### Section 6: Order-2 skew-symmetric separability and order-4 symmetry subspaces -/

section Examples37And38

/-- Order-2 skew-symmetric rank-2 matrix `(1 / 2) • (u vᵀ - v uᵀ)`. -/
noncomputable def example37Matrix {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ)⁻¹ • (Matrix.vecMulVec u v - Matrix.vecMulVec v u)
theorem example37Matrix_def {n : ℕ} (u v : Fin n → ℝ) :
    example37Matrix u v = (2 : ℝ)⁻¹ • (Matrix.vecMulVec u v - Matrix.vecMulVec v u) := by rfl

theorem toMatrix_extWedge_two {n : ℕ} (u v : Fin n → ℝ) :
    (extWedge ![u, v]).toMatrix =
      (Real.sqrt 2)⁻¹ • (Matrix.vecMulVec u v - Matrix.vecMulVec v u) := by
  ext i j
  rw [CubicTensor.toMatrix_apply, extWedge_apply_eq_det, Nat.factorial_two, Nat.cast_ofNat,
    Matrix.det_fin_two]; simp [Matrix.vecMulVec_apply, sub_eq_add_neg, mul_comm]

private lemma vecMulVec_mulVec {n : ℕ} (a b x : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rank_example37Matrix_of_linearIndependent {n : ℕ} {u v : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![u, v]) : (example37Matrix u v).rank = 2 := by
  let A := example37Matrix u v
  have hspan : LinearMap.range A.mulVecLin = Submodule.span ℝ (Set.range ![u, v]) := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_le_iff_comap, Submodule.eq_top_iff']; intro x
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, A, example37Matrix_def,
        Matrix.smul_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      let M : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![u, v]
      have hli_row : LinearIndependent ℝ M.row := by
        rwa [show M.row = ![u, v] by ext r i; fin_cases r <;> rfl]
      fin_cases k
      · obtain ⟨x, hx⟩ := hli_row.mulVec_surjective ![0, 2]
        have hux : u ⬝ᵥ x = 0 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hx 0
        have hvx : v ⬝ᵥ x = 2 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hx 1
        exact ⟨x, by simp [A, example37Matrix_def, vecMulVec_mulVec, hux, hvx]⟩
      · obtain ⟨y, hy⟩ := hli_row.mulVec_surjective ![-2, 0]
        have huy : u ⬝ᵥ y = -2 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hy 0
        have hvy : v ⬝ᵥ y = 0 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hy 1
        exact ⟨y, by simp [A, example37Matrix_def, vecMulVec_mulVec, huy, hvy]⟩
  rw [Matrix.rank, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- For `3 ≤ n` and linearly independent `u, v : Fin n → ℝ`,
`A = (1 / 2) • (u vᵀ - v uᵀ)` satisfies `Aᵀ = -A`, `A.rank = 2`, and `¬ IsUnit A`. -/
theorem example37Matrix_skew_rank_two {n : ℕ} (hn : 3 ≤ n) {u v : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![u, v]) :
    (example37Matrix u v)ᵀ = -example37Matrix u v ∧
      (example37Matrix u v).rank = 2 ∧ ¬ IsUnit (example37Matrix u v) := by
  have hskew : (example37Matrix u v)ᵀ = -example37Matrix u v := by
    ext i j; simp [example37Matrix_def, Matrix.transpose_apply, Matrix.vecMulVec_apply]; ring
  have hrk := rank_example37Matrix_of_linearIndependent hli
  refine ⟨hskew, hrk, fun hu ↦ ?_⟩
  have hfull := Matrix.rank_of_isUnit _ hu; rw [Fintype.card_fin, hrk] at hfull; omega

/-- A nonzero skew-symmetric real matrix `M : Matrix (Fin n) (Fin n) ℝ` (`Mᵀ = -M`, `M ≠ 0`) is
separable anti-symmetric (as an order-2 tensor) if and only if `M.rank = 2`. -/
theorem isSeparableAntiSymm_ofMatrix_iff_rank_eq_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hskew : Mᵀ = -M) (hM : M ≠ 0) :
    IsSeparableAntiSymm (CubicTensor.ofMatrix M) ↔ M.rank = 2 := by
  constructor
  · rintro ⟨v, hv⟩
    have hv_eq : ![v 0, v 1] = v := by ext k i; fin_cases k <;> rfl
    have hne : extWedge v ≠ 0 := fun h0 ↦ hM (by
      rw [← CubicTensor.toMatrix_ofMatrix M, hv, h0]; ext i j; rfl)
    have hli : LinearIndependent ℝ ![v 0, v 1] := by
      rw [hv_eq]; exact not_not.mp ((extWedge_eq_zero_iff_not_linearIndependent v).not.mp hne)
    have hmat : M = (2 * (Real.sqrt 2)⁻¹) • example37Matrix (v 0) (v 1) := by
      rw [← CubicTensor.toMatrix_ofMatrix M, hv, ← hv_eq, toMatrix_extWedge_two,
        example37Matrix_def, smul_smul]; ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hmat, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by positivity))]
    exact rank_example37Matrix_of_linearIndependent hli
  · intro hrk
    let W := LinearMap.range M.mulVecLin
    let b : Module.Basis (Fin 2) ℝ W :=
      (Module.finBasis ℝ W).reindex (finCongr (by rw [← Matrix.rank, hrk]))
    let w₀ : Fin n → ℝ := b 0; let w₁ : Fin n → ℝ := b 1
    have hcol (l : Fin n) : M.col l ∈ W := by
      change M.col l ∈ LinearMap.range M.mulVecLin
      rw [Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨l, rfl⟩
    let c₀ : Fin n → ℝ := fun l ↦ b.repr ⟨M.col l, hcol l⟩ 0
    let c₁ : Fin n → ℝ := fun l ↦ b.repr ⟨M.col l, hcol l⟩ 1
    have hM_decomp : M = Matrix.vecMulVec w₀ c₀ + Matrix.vecMulVec w₁ c₁ := by
      ext i l
      have hd := congrFun (congrArg Subtype.val (b.sum_repr ⟨M.col l, hcol l⟩)) i
      simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hd
      simpa [Matrix.vecMulVec_apply, w₀, w₁, c₀, c₁, mul_comm] using hd.symm
    obtain ⟨x₀, hx₀⟩ := (b 0).2; obtain ⟨x₁, hx₁⟩ := (b 1).2
    have hskew_dot (x y : Fin n → ℝ) : x ⬝ᵥ (M *ᵥ y) = -(y ⬝ᵥ (M *ᵥ x)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    have hMT_apply (x : Fin n → ℝ) : Mᵀ *ᵥ x = (w₀ ⬝ᵥ x) • c₀ + (w₁ ⬝ᵥ x) • c₁ := by
      have hvt (a d : Fin n → ℝ) : (Matrix.vecMulVec a d)ᵀ = Matrix.vecMulVec d a := by
        ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [hM_decomp, Matrix.transpose_add, hvt, hvt, Matrix.add_mulVec, vecMulVec_mulVec,
        vecMulVec_mulVec]
    let α : ℝ := x₀ ⬝ᵥ w₁
    have hw0_x0 : w₀ ⬝ᵥ x₀ = 0 := by
      have h : x₀ ⬝ᵥ (M *ᵥ x₀) = 0 := by linarith [hskew_dot x₀ x₀]
      rwa [← Matrix.mulVecLin_apply, hx₀, dotProduct_comm] at h
    have hw1_x1 : w₁ ⬝ᵥ x₁ = 0 := by
      have h : x₁ ⬝ᵥ (M *ᵥ x₁) = 0 := by linarith [hskew_dot x₁ x₁]
      rwa [← Matrix.mulVecLin_apply, hx₁, dotProduct_comm] at h
    have hw0_x1 : w₀ ⬝ᵥ x₁ = -α := by
      have h := hskew_dot x₁ x₀
      rw [← Matrix.mulVecLin_apply M x₀, hx₀, ← Matrix.mulVecLin_apply M x₁, hx₁] at h
      simpa [α, dotProduct_comm] using h
    have hc₁_eq : α • c₁ = -w₀ := by
      have h := congrArg (· *ᵥ x₀) hskew; simp only [Matrix.neg_mulVec] at h
      rwa [hMT_apply, ← Matrix.mulVecLin_apply M x₀, hx₀, hw0_x0, zero_smul, zero_add,
        show w₁ ⬝ᵥ x₀ = α from dotProduct_comm w₁ x₀] at h
    have hc₀_eq : (-α) • c₀ = -w₁ := by
      have h := congrArg (· *ᵥ x₁) hskew; simp only [Matrix.neg_mulVec] at h
      rwa [hMT_apply, ← Matrix.mulVecLin_apply M x₁, hx₁, hw1_x1, zero_smul, add_zero,
        hw0_x1] at h
    have hα_ne : α ≠ 0 := fun h0 ↦ b.ne_zero 0 <| Subtype.ext <| funext fun i ↦ by
      have hi := congrFun (h0 ▸ hc₁_eq) i
      simp only [zero_smul, Pi.zero_apply, Pi.neg_apply, w₀] at hi
      change (b 0 : Fin n → ℝ) i = 0; linarith
    have hc₁_val : c₁ = (-α⁻¹) • w₀ := by rw [← inv_smul_smul₀ hα_ne c₁, hc₁_eq]; ext; simp
    have hc₀_val : c₀ = α⁻¹ • w₁ := by
      rw [← inv_smul_smul₀ (neg_ne_zero.mpr hα_ne) c₀, hc₀_eq]; ext; simp
    refine ⟨![Real.sqrt 2 • w₀, α⁻¹ • w₁], ?_⟩
    rw [← CubicTensor.ofMatrix_toMatrix (extWedge ![Real.sqrt 2 • w₀, α⁻¹ • w₁])]; congr 1
    rw [toMatrix_extWedge_two]; ext i l
    simp only [hM_decomp, hc₀_val, hc₁_val, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsq2 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
    calc w₀ i * (α⁻¹ * w₁ l) + w₁ i * (-α⁻¹ * w₀ l)
      _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * (α⁻¹ * (w₀ i * w₁ l - w₁ i * w₀ l)) := by
          rw [hsq2]; ring
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * w₀ i * (α⁻¹ * w₁ l) -
            α⁻¹ * w₁ i * (Real.sqrt 2 * w₀ l)) := by ring

/-- Submodule of `σ`-symmetric tensors `{A | permTensor σ A = A}`. -/
def sigmaSymmSubspace {m n : ℕ} (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin m)) :
    Submodule R (CubicTensor m n R) where
  carrier := {A | IsSigmaSymm σ A}
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq, isSigmaSymm_iff, permTensor_add, hA, hB]
  zero_mem' := by simp
  smul_mem' _ {_} hA := by rw [Set.mem_ofPred_eq, isSigmaSymm_iff, permTensor_smul, hA]

/-- Submodule of `σ`-sign-symmetric tensors `{A | permTensor σ A = sign(σ) • A}`. -/
def sigmaSignSymmSubspace {m n : ℕ} (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin m)) :
    Submodule R (CubicTensor m n R) where
  carrier := {A | IsSigmaSignSymm σ A}
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, isSigmaSignSymm_iff, permTensor_add, hA, hB, smul_add]
  zero_mem' := by simp
  smul_mem' _ {A} hA := by
    have hA' : permTensor σ A = (Equiv.Perm.sign σ : ℤ) • A := hA
    rw [Set.mem_ofPred_eq, isSigmaSignSymm_iff, permTensor_smul, hA', smul_comm]

private lemma finrank_sigmaSymm_of_sq_eq_one {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ2 : ∀ k : Fin m, σ (σ k) = k) :
    let Uplus : Submodule ℝ (CubicTensor m n ℝ) := sigmaSymmSubspace ℝ σ
    let Uminus : Submodule ℝ (CubicTensor m n ℝ) :=
      { carrier := {A | permTensor σ A = -A}
        add_mem' := fun {A B} hA hB ↦ by rw [Set.mem_ofPred_eq, permTensor_add, hA, hB, neg_add]
        zero_mem' := by simp
        smul_mem' := fun _ {A} hA ↦ by
          rw [Set.mem_ofPred_eq, permTensor_smul, Set.mem_ofPred_eq.mp hA, smul_neg] }
    let Sfix : Finset (Fin m → Fin n) := Finset.univ.filter fun idx ↦ idx ∘ σ = idx
    2 * Module.finrank ℝ Uplus = n ^ m + Sfix.card ∧
      2 * Module.finrank ℝ Uminus = n ^ m - Sfix.card := by
  intro Uplus Uminus Sfix
  let P : CubicTensor m n ℝ →ₗ[ℝ] CubicTensor m n ℝ :=
    ⟨⟨permTensor σ, permTensor_add σ⟩, permTensor_smul σ⟩
  let Q : CubicTensor m n ℝ →ₗ[ℝ] CubicTensor m n ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + P)
  have hP2 (A : CubicTensor m n ℝ) : P (P A) = A :=
    funext fun idx ↦ by change A ((idx ∘ σ) ∘ σ) = A idx; simp [Function.comp_def, hσ2]
  have hPQ (A : CubicTensor m n ℝ) : P (Q A) = Q A := by
    change P ((2 : ℝ)⁻¹ • (A + P A)) = (2 : ℝ)⁻¹ • (A + P A); rw [map_smul, map_add, hP2, add_comm]
  have hidem : IsIdempotentElem Q := LinearMap.ext fun A ↦ funext fun idx ↦ by
    change (2 : ℝ)⁻¹ * (Q A idx + P (Q A) idx) = Q A idx; rw [hPQ]; ring
  have hrange : LinearMap.range Q = Uplus := by
    ext A; refine ⟨fun ⟨B, hB⟩ ↦ hB ▸ hPQ B, fun hA ↦ ⟨A, ?_⟩⟩
    have hPA : P A = A := hA
    ext idx; simp only [Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hPA,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hker : LinearMap.ker Q = Uminus := by
    ext A; simp only [LinearMap.mem_ker, Q, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply]
    refine ⟨fun h ↦ funext fun idx ↦ ?_, fun h ↦ funext fun idx ↦ ?_⟩
    · have hi := congrFun h idx
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hi
      change P A idx = -A idx; linarith
    · have hi : P A idx = -A idx := congrFun h idx
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, hi]; ring
  have htr : LinearMap.trace ℝ (CubicTensor m n ℝ) Q = (2 : ℝ)⁻¹ * (n ^ m + Sfix.card) := by
    let b : Module.Basis (Fin m → Fin n) ℝ ((Fin m → Fin n) → ℝ) := Pi.basisFun ℝ (Fin m → Fin n)
    rw [LinearMap.trace_eq_matrix_trace ℝ b Q, Matrix.trace]
    have hdiag (i : Fin m → Fin n) :
        LinearMap.toMatrix b b Q i i = (2 : ℝ)⁻¹ * (1 + if i ∘ σ = i then 1 else 0) := by
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      let ei : (Fin m → Fin n) → ℝ := Pi.single i 1
      change (2 : ℝ)⁻¹ * (ei i + ei (i ∘ σ)) = _; simp [ei, Pi.single_apply, eq_comm]
    simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      nsmul_eq_mul, mul_one]; rfl
  have htr_proj := (LinearMap.IsIdempotentElem.isProj_range Q hidem).trace
  rw [hrange, htr] at htr_proj
  have hp : 2 * Module.finrank ℝ Uplus = n ^ m + Sfix.card := by
    exact_mod_cast (by linarith : (2 * (Module.finrank ℝ Uplus : ℝ)) = (n ^ m + Sfix.card : ℝ))
  have hrn := LinearMap.finrank_range_add_finrank_ker Q
  rw [hrange, hker, show Module.finrank ℝ (CubicTensor m n ℝ) = n ^ m by
    change Module.finrank ℝ ((Fin m → Fin n) → ℝ) = n ^ m
    rw [Module.finrank_fintype_fun_eq_card]; simp] at hrn
  exact ⟨hp, by omega⟩

/-- The cyclic 4-cycle permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` on `Fin 4`. -/
def example38Sigma : Equiv.Perm (Fin 4) := finRotate 4

/-- The transposition `0 ↔ 1` on `Fin 4`. -/
def example38Beta : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- The `\sigma`-invariant subspace in `\mathcal{T}_{4;2}` for the 4-cycle `example38Sigma` has
dimension `6`. -/
theorem finrank_sigmaSymmSubspace_example38 : Module.finrank ℝ
    (sigmaSymmSubspace ℝ example38Sigma : Submodule ℝ (CubicTensor 4 2 ℝ)) = 6 := by
  let σ := example38Sigma
  let P : CubicTensor 4 2 ℝ →ₗ[ℝ] CubicTensor 4 2 ℝ :=
    ⟨⟨permTensor σ, permTensor_add σ⟩, permTensor_smul σ⟩
  let Q : CubicTensor 4 2 ℝ →ₗ[ℝ] CubicTensor 4 2 ℝ :=
    (4 : ℝ)⁻¹ • (LinearMap.id + P + P ∘ₗ P + P ∘ₗ P ∘ₗ P)
  have hP4 (A : CubicTensor 4 2 ℝ) : P (P (P (P A))) = A := funext fun idx ↦ by
    change A ((((idx ∘ σ) ∘ σ) ∘ σ) ∘ σ) = A idx
    have h4 (k : Fin 4) : σ (σ (σ (σ k))) = k := by fin_cases k <;> rfl
    simp [Function.comp_def, h4]
  have hPQ (A : CubicTensor 4 2 ℝ) : P (Q A) = Q A := by
    change P ((4 : ℝ)⁻¹ • (A + P A + P (P A) + P (P (P A)))) =
      (4 : ℝ)⁻¹ • (A + P A + P (P A) + P (P (P A)))
    simp only [map_smul, map_add, hP4]; ext idx; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hidem : IsIdempotentElem Q := LinearMap.ext fun A ↦ funext fun idx ↦ by
    change (4 : ℝ)⁻¹ * (Q A idx + P (Q A) idx + P (P (Q A)) idx + P (P (P (Q A))) idx) = Q A idx
    rw [hPQ, hPQ, hPQ]; ring
  have hrange : LinearMap.range Q = sigmaSymmSubspace ℝ σ := by
    ext A; refine ⟨fun ⟨B, hB⟩ ↦ hB ▸ hPQ B, fun hA ↦ ⟨A, ?_⟩⟩
    have hPA : P A = A := hA; ext idx
    change (4 : ℝ)⁻¹ * (A idx + P A idx + P (P A) idx + P (P (P A)) idx) = A idx
    rw [hPA, hPA, hPA]; ring
  have htr : LinearMap.trace ℝ (CubicTensor 4 2 ℝ) Q = 6 := by
    let b : Module.Basis (Fin 4 → Fin 2) ℝ ((Fin 4 → Fin 2) → ℝ) := Pi.basisFun ℝ (Fin 4 → Fin 2)
    rw [LinearMap.trace_eq_matrix_trace ℝ b Q, Matrix.trace]
    have hdiag (i : Fin 4 → Fin 2) : LinearMap.toMatrix b b Q i i = (4 : ℝ)⁻¹ *
        (1 + (if i ∘ σ = i then 1 else 0) + (if (i ∘ σ) ∘ σ = i then 1 else 0) +
          (if ((i ∘ σ) ∘ σ) ∘ σ = i then 1 else 0)) := by
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      let ei : (Fin 4 → Fin 2) → ℝ := Pi.single i 1
      change (4 : ℝ)⁻¹ * (ei i + ei (i ∘ σ) + ei ((i ∘ σ) ∘ σ) + ei (((i ∘ σ) ∘ σ) ∘ σ)) = _
      simp [ei, Pi.single_apply, eq_comm]
    simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      nsmul_eq_mul, mul_one]
    rw [show (Finset.univ.filter fun i : Fin 4 → Fin 2 ↦ i ∘ σ = i).card = 2 by decide,
      show (Finset.univ.filter fun i : Fin 4 → Fin 2 ↦ (i ∘ σ) ∘ σ = i).card = 4 by decide,
      show (Finset.univ.filter fun i : Fin 4 → Fin 2 ↦ ((i ∘ σ) ∘ σ) ∘ σ = i).card = 2 by decide]
    norm_num
  have htr_proj := (LinearMap.IsIdempotentElem.isProj_range Q hidem).trace
  rw [hrange, htr] at htr_proj; exact_mod_cast htr_proj.symm

/-- For `\beta = (12)` on `\mathcal{T}_{4;2}`, the `\beta`-sign-symmetric subspace has dimension
`4`. -/
theorem finrank_betaSignSymmSubspace_example38 : Module.finrank ℝ
    (sigmaSignSymmSubspace ℝ example38Beta : Submodule ℝ (CubicTensor 4 2 ℝ)) = 4 := by
  obtain ⟨_, hminus⟩ := finrank_sigmaSymm_of_sq_eq_one (n := 2) example38Beta fun k ↦ by
    fin_cases k <;> rfl
  have hsign : Equiv.Perm.sign example38Beta = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)
  rw [show (sigmaSignSymmSubspace ℝ example38Beta : Submodule ℝ (CubicTensor 4 2 ℝ)) =
      { carrier := {A | permTensor example38Beta A = -A}
        add_mem' := fun {A B} hA hB ↦ by rw [Set.mem_ofPred_eq, permTensor_add, hA, hB, neg_add]
        zero_mem' := by simp
        smul_mem' := fun _ {A} hA ↦ by
          rw [Set.mem_ofPred_eq, permTensor_smul, Set.mem_ofPred_eq.mp hA, smul_neg] } by
    ext A; simp [sigmaSignSymmSubspace, isSigmaSignSymm_iff, hsign]]
  rw [show (Finset.univ.filter fun idx : Fin 4 → Fin 2 ↦ idx ∘ example38Beta = idx).card = 8 by
    decide] at hminus; omega

/-- For `\beta = (12)` on `\mathcal{T}_{4;2}`, the `\beta`-symmetric subspace has dimension `12`. -/
theorem finrank_betaSymmSubspace_example38 : Module.finrank ℝ
    (sigmaSymmSubspace ℝ example38Beta : Submodule ℝ (CubicTensor 4 2 ℝ)) = 12 := by
  obtain ⟨hplus, _⟩ := finrank_sigmaSymm_of_sq_eq_one (n := 2) example38Beta fun k ↦ by
    fin_cases k <;> rfl
  rw [show (Finset.univ.filter fun idx : Fin 4 → Fin 2 ↦ idx ∘ example38Beta = idx).card = 8 by
    decide] at hplus; omega

end Examples37And38
end Papers.arxiv_2202_12792
