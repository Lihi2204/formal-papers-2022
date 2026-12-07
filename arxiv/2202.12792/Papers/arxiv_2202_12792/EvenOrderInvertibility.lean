module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, "Separable symmetric tensors
   and separable anti-symmetric tensors", arXiv:2202.12792 (v3),
   https://arxiv.org/abs/2202.12792. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.LinearAlgebra.StructuredTensor.MaxEigenvalue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Even-Order Tensor Invertibility, Tensor Products, and Normal Square Unfolding

Formalizes Sections 1 and 2 of Changqing Xu, *Separable symmetric tensors and separable
anti-symmetric tensors* (`arXiv:2202.12792v3`), building on `CubicTensor m n R` in Lean with
standard axioms.

## Main declarations

* `polarization_homogForm`, `eq_zero_of_odd_isPosSemidef`: finite-difference polarization of
  `CubicTensor.multiVecProd` and vanishing of every odd-order symmetric positive semidefinite
  real cubic tensor.
* `xuModeMatrixProd`: mode-`k` matrix product contracting along the row index of `M`, with
  transpose bridge to `CubicTensor.modeMatrixProd`, identity law, and order-2 matrix identities.
* `tProd`: Kilmer–Martin third-order circular convolution `t`-product with bilinearity and
  associativity.
* `fstAddIdx`, `sndAddIdx`, `joinAddIdx`, `splitAddIdx`, `sContractProd`: mode-splitting
  equivalences on `Fin (p + q) → Fin n` and the general Einstein `S`-product unifying outer
  products (`r = 0`), mode-subset contractions (`q = 0`), inner products (`p = q = 0`), and
  general contractions (`r > 0`), with associativity.
* `fstEvenIdx`, `sndEvenIdx`, `joinEvenIdx`, `evenProd`, `evenIdentity`, `evenVecAct`,
  `halfContract`: half-mode index splitting on `Fin (2 * k) → Fin n`, even-order Einstein
  multiplication, identity tensor `ℐ` (with Kronecker-delta product identity), half-order
  contractive action, and monoid/module laws.
* `lexVal`, `lexEquiv`, `nsUnfold`, `nsFold`, `nsUnfoldEquiv`, `nsUnfoldLinearEquiv`: exact
  mixed-radix lexicographic bijection `(Fin k → Fin n) ≃ Fin (n ^ k)` and Normal Square (NS)
  matricization isomorphism carrying `evenIdentity` to `1` and `evenProd` to matrix
  multiplication.
* `IsEvenInverse`, `IsEvenInvertible`, `evenInv`: even-order tensor invertibility and inverse
  operator, NS-matrix unit and determinant criteria, equivalence with one-sided invertibility,
  and uniqueness of the inverse.
* `IsComplexEigenpair`, `IsComplexEigenvalue`, `IsRealEigenpair`, `IsRealEigenvalue`: complex
  and real Qi–Lim eigenpairs `A u^{m-1} = λ u^{[m-1]}`, real-to-complex embedding, order-2
  matrix eigenpair bridge, and identification with `CubicTensor.IsHEigenpair`.
* `nonIdEvenInvWitness`: explicit non-identity invertible order-4 dimension-2 real tensor
  witnessing `IsEvenInvertible`, `(nsUnfold A).det ≠ 0`, and `evenInv`.

## Source correspondence

* `main.tex` (`arXiv:2202.12792v3`), Sections 1–2:
  - `\label{def: asspolyn}`, `\label{def: psd-t}` and odd-order vanishing remark ->
    `eq_zero_of_odd_isPosSemidef`
  - `\label{eq:defidentensor}` -> `evenIdentity`, `evenIdentity_eq_prod_delta`
  - `\label{eq: nmodeproduct}` -> `xuModeMatrixProd`,
    `xuModeMatrixProd_eq_modeMatrixProd_transpose`, `ofMatrix_xuModeMatrixProd_zero`,
    `ofMatrix_xuModeMatrixProd_one`
  - `\label{tprod}` -> `tProd`, `tProd_assoc`
  - `\label{eq: S-product}` -> `splitAddIdx`, `sContractProd`, `sContractProd_assoc`
  - `\label{le:le01}`, `\label{eq: identt01}` -> `evenIdentity_evenProd`, `evenProd_evenIdentity`,
    `evenProd_assoc`
  - `\label{eq: invt}` -> `IsEvenInverse`, `IsEvenInvertible`, `evenInv`
  - `\label{eq: t2m}` -> `lexVal`, `lexEquiv`, `nsUnfold`, `nsUnfold_apply_lexEquiv`, `nsFold`,
    `nsUnfoldEquiv`
  - `\label{th:th02}` -> `isEvenInvertible_iff_isUnit_nsUnfold`,
    `isEvenInverse_iff_nsUnfold_mul_eq_one`, `IsEvenInvertible.evenInv_evenProd`,
    `IsEvenInvertible.evenProd_evenInv`, `isEvenInverse_iff_eq_evenInv`,
    `eq_evenInv_iff_nsUnfold_eq_inv`
  - `\label{co:co03}` -> `isEvenInvertible_iff_isUnit_det_nsUnfold`,
    `isEvenInvertible_iff_det_nsUnfold_ne_zero`
  - `\label{co:co04}` -> `isEvenInvertible_iff_exists_right_inv`,
    `isEvenInvertible_iff_exists_left_inv`, `IsEvenInverse.unique`
  - `\label{eq: defeigvalue}` -> `IsComplexEigenpair`, `IsComplexEigenvalue`, `IsRealEigenpair`,
    `IsRealEigenvalue`, `isRealEigenpair_iff_isHEigenpair`,
    `isRealEigenvalue_iff_isHEigenvalue`, `isRealEigenpair_ofMatrix_iff`

## Formalization notes

* Formalization note on Section 1 mode-2 matrix product remark: following
  `\label{eq: nmodeproduct}` (`(A ×_k M)_{i_1 … i_m} = ∑_j A_{i_1 … j … i_m} m_{j, i_k}`), for
  order-2 matrices `A, B` one has `A ×_1 B = Bᵀ A` and `A ×_2 B = A B`
  (`ofMatrix_xuModeMatrixProd_zero`, `ofMatrix_xuModeMatrixProd_one`), whereas the passing prose
  remark immediately after `\label{eq: nmodeproduct}` writes `A Bᵀ` (the Kolda–Bader convention
  `CubicTensor.modeMatrixProd`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_12792

/-! ### Section 1.1: Odd-order symmetric positive semidefinite tensors vanish -/

section OddPsdVanish

private lemma alternating_sum_subset_eq {m : ℕ} {R : Type*} [CommRing R] (f : Fin m → Fin m) :
    (∑ s : Finset (Fin m), (if ∀ k : Fin m, f k ∈ s then (-1 : R) ^ (m - s.card) else 0)) =
      if Function.Surjective f then 1 else 0 := by
  classical
  let img : Finset (Fin m) := Finset.univ.image f
  have himg_le : img.card ≤ m := (img.card_le_univ).trans_eq (Fintype.card_fin m)
  simp_rw [show ∀ s : Finset (Fin m), (∀ k : Fin m, f k ∈ s) ↔ img ⊆ s from
    fun s ↦ by simp [img, Finset.subset_iff]]
  by_cases hsurj : Function.Surjective f
  · have himg_univ : img = Finset.univ := by
      ext x; simp only [img, Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurj x
    simp only [hsurj, ↓reduceIte]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [himg_univ]
    · intro s _ hs_ne; rw [himg_univ]
      exact ite_eq_right_iff.mpr fun hsub ↦
        absurd (Finset.Subset.antisymm (Finset.subset_univ s) hsub) hs_ne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hsurj, ↓reduceIte]
    have hlt : img.card < m := lt_of_le_of_ne himg_le fun heq ↦ hsurj fun y ↦ by
      have hy : y ∈ img := by
        rw [Finset.eq_univ_of_card img (heq.trans (Fintype.card_fin m).symm)]
        exact Finset.mem_univ y
      simpa [img] using hy
    let complSet : Finset (Fin m) := imgᶜ
    have hcompl_card : complSet.card = m - img.card := by simp [complSet, Finset.card_compl]
    have hcompl_pos : 0 < complSet.card := by omega
    have hbij : (∑ s : Finset (Fin m), if img ⊆ s then (-1 : R) ^ (m - s.card) else 0) =
        ∑ t ∈ complSet.powerset, (-1 : R) ^ (complSet.card - t.card) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ s \ img)
        (fun s _ ↦ Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs₂).2, heq])
        (fun t ht ↦ ⟨t ∪ img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right <| Finset.disjoint_left.mpr fun x hxt hxi ↦
            (Finset.mem_compl.mp (Finset.mem_powerset.mp ht hxt)) hxi⟩)
        (fun s hs ↦ by
          have hsub : img ⊆ s := (Finset.mem_filter.mp hs).2
          have hle_s : s.card ≤ m := (s.card_le_univ).trans_eq (Fintype.card_fin m)
          have hle_img : img.card ≤ s.card := Finset.card_le_card hsub
          rw [hcompl_card, Finset.card_sdiff_of_subset hsub,
            show m - img.card - (s.card - img.card) = m - s.card by omega])
    rw [hbij, Finset.sum_powerset]
    have hpow : ∑ k ∈ Finset.range (complSet.card + 1),
        ∑ t ∈ Finset.powersetCard k complSet, (-1 : R) ^ (complSet.card - t.card) =
        ((1 : R) + (-1 : R)) ^ complSet.card := by
      rw [add_pow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst : ∑ t ∈ Finset.powersetCard k complSet, (-1 : R) ^ (complSet.card - t.card) =
          ∑ _t ∈ Finset.powersetCard k complSet, (-1 : R) ^ (complSet.card - k) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
    rw [hpow, add_neg_cancel, zero_pow hcompl_pos.ne']

/-- Finite-difference polarization identity for symmetric cubic tensors: alternating subset sums
of `A.homogForm` recover `m! * A.multiVecProd v`. -/
theorem polarization_homogForm {m n : ℕ} {R : Type*} [CommRing R] {A : CubicTensor m n R}
    (hSym : A.IsSymmetric) (v : Fin m → Fin n → R) :
    (∑ s : Finset (Fin m), (-1 : R) ^ (m - s.card) * A.homogForm (∑ k ∈ s, v k)) =
      (m.factorial : R) * A.multiVecProd v := by
  classical
  have hexpand (s : Finset (Fin m)) :
      A.homogForm (∑ k ∈ s, v k) =
        ∑ f : Fin m → Fin m, if ∀ k : Fin m, f k ∈ s then
          ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k) else 0 := by
    rw [CubicTensor.homogForm_def]
    have hterm (idx : Fin m → Fin n) : (∏ k : Fin m, (∑ r ∈ s, v r) (idx k)) =
        ∑ f : Fin m → Fin m, if ∀ k : Fin m, f k ∈ s then ∏ k : Fin m, v (f k) (idx k) else 0 := by
      simp only [Finset.sum_apply]
      rw [show (∏ k : Fin m, ∑ r ∈ s, v r (idx k)) =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ s), ∏ k : Fin m, v (f k) (idx k) by
        simpa using Finset.prod_univ_sum (t := fun _ : Fin m ↦ s)
          (f := fun (k : Fin m) (r : Fin m) ↦ v r (idx k)), ← Finset.sum_filter]
      congr 1; ext f; simp [Fintype.mem_piFinset]
    simp_rw [hterm, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : ∀ k : Fin m, f k ∈ s <;> simp [hf]
  simp_rw [hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum_f : (∑ f : Fin m → Fin m, ∑ s : Finset (Fin m), (-1 : R) ^ (m - s.card) *
        (if ∀ k : Fin m, f k ∈ s then
          ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k) else 0)) =
      ∑ f : Fin m → Fin m, if Function.Surjective f then
        (∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k)) else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [show (if Function.Surjective f then
        (∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k)) else 0) =
        (if Function.Surjective f then (1 : R) else 0) *
          (∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k)) by split_ifs <;> ring,
      ← alternating_sum_subset_eq (R := R) f, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  rw [hsum_f, ← Finset.sum_filter]
  have hperm_bij :
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Surjective f),
        ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (f k) (idx k)) =
      ∑ π : Equiv.Perm (Fin m), ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (π k) (idx k) :=
    (Finset.sum_bij (fun (π : Equiv.Perm (Fin m)) _ ↦ (π : Fin m → Fin m))
      (fun π _ ↦ by simp [π.surjective]) (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
      (fun f hf ↦ by
        have hs := (Finset.mem_filter.mp hf).2
        exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
          Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hperm_bij]
  have hconst_perm (π : Equiv.Perm (Fin m)) :
      (∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, v (π k) (idx k)) = A.multiVecProd v := by
    rw [CubicTensor.multiVecProd_def]
    let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
      ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [show A (e idx) = A idx from hSym π idx]
    exact congrArg (A idx * ·) (Equiv.prod_comp π (fun r ↦ v r (idx r)))
  simp_rw [hconst_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma multiVecProd_single {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor m n R) (idx : Fin m → Fin n) :
    A.multiVecProd (fun k ↦ Pi.single (idx k) (1 : R)) = A idx := by
  rw [CubicTensor.multiVecProd_def, Finset.sum_eq_single idx]
  · simp
  · intro jdx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, jdx k ≠ idx k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Every symmetric real cubic tensor whose homogeneous polynomial vanishes identically is the
zero tensor. -/
theorem eq_zero_of_homogForm_eq_zero {m n : ℕ} {A : CubicTensor m n ℝ}
    (hSym : A.IsSymmetric) (hZero : ∀ x : Fin n → ℝ, A.homogForm x = 0) : A = 0 := by
  funext idx
  have hpol := polarization_homogForm hSym (fun k ↦ Pi.single (idx k) (1 : ℝ))
  simp only [hZero, mul_zero, Finset.sum_const_zero, multiVecProd_single] at hpol
  exact (mul_eq_zero.mp hpol.symm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Every odd-order symmetric positive semidefinite real cubic tensor is the zero tensor. -/
theorem eq_zero_of_odd_isPosSemidef {m n : ℕ} (hm : Odd m) {A : CubicTensor m n ℝ}
    (hSym : A.IsSymmetric) (hPsd : A.IsPosSemidef) : A = 0 :=
  eq_zero_of_homogForm_eq_zero hSym (hPsd.homogForm_eq_zero_of_odd hm)

end OddPsdVanish

/-! ### Section 1.2: Mode-`k` matrix product, Kilmer–Martin `t`-product, and `S`-product -/

section TensorProducts

/-- Mode-`k` matrix product `(A ×_k M)_{i_1 … i_m} = ∑_j A_{i_1 … j … i_m} M_{j, i_k}`,
contracting mode `k` of `A` against the row index of `M`. -/
def xuModeMatrixProd {m n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor m n R) (k : Fin m) (M : Matrix (Fin n) (Fin n) R) : CubicTensor m n R :=
  fun idx ↦ ∑ j : Fin n, A (Function.update idx k j) * M j (idx k)

theorem xuModeMatrixProd_def {m n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor m n R) (k : Fin m) (M : Matrix (Fin n) (Fin n) R) :
    xuModeMatrixProd A k M =
      fun idx ↦ ∑ j : Fin n, A (Function.update idx k j) * M j (idx k) := rfl

@[simp, grind =] theorem xuModeMatrixProd_apply {m n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor m n R) (k : Fin m) (M : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    xuModeMatrixProd A k M idx = ∑ j : Fin n, A (Function.update idx k j) * M j (idx k) := rfl

/-- `xuModeMatrixProd` differs from `CubicTensor.modeMatrixProd` by matrix transposition. -/
theorem xuModeMatrixProd_eq_modeMatrixProd_transpose {m n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor m n R) (k : Fin m) (M : Matrix (Fin n) (Fin n) R) :
    xuModeMatrixProd A k M = A.modeMatrixProd k Mᵀ := rfl

@[simp, grind =] theorem xuModeMatrixProd_one {m n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor m n R) (k : Fin m) : xuModeMatrixProd A k 1 = A := by
  rw [xuModeMatrixProd_eq_modeMatrixProd_transpose, Matrix.transpose_one,
    CubicTensor.modeMatrixProd_one]

/-- Order-2 mode-`0` matrix product identity: `(ofMatrix A) ×_0 B = ofMatrix (Bᵀ * A)`. -/
theorem ofMatrix_xuModeMatrixProd_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    xuModeMatrixProd (CubicTensor.ofMatrix A) 0 B = CubicTensor.ofMatrix (Bᵀ * A) := by
  funext idx
  simp only [xuModeMatrixProd_apply, CubicTensor.ofMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.update_self 0 j idx,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) j idx, mul_comm]

/-- Order-2 mode-`1` matrix product identity: `(ofMatrix A) ×_1 B = ofMatrix (A * B)`. -/
theorem ofMatrix_xuModeMatrixProd_one {n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    xuModeMatrixProd (CubicTensor.ofMatrix A) 1 B = CubicTensor.ofMatrix (A * B) := by
  funext idx
  simp only [xuModeMatrixProd_apply, CubicTensor.ofMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) j idx, Function.update_self 1 j idx]

/-- Kilmer–Martin third-order `t`-product `A * B` via matrix multiplication along mode 2 and
circular convolution along frontal slices (`Fin n₃`). -/
def tProd {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A : Fin n₁ → Fin n₂ → Fin n₃ → R) (B : Fin n₂ → Fin n → Fin n₃ → R) :
    Fin n₁ → Fin n → Fin n₃ → R :=
  fun i₁ i₂ i₃ ↦ ∑ j₁ : Fin n₂, ∑ j₂ : Fin n₃,
    A i₁ j₁ j₂ * B j₁ i₂ ⟨(i₃.val + n₃ - j₂.val) % n₃, Nat.mod_lt _ (NeZero.pos n₃)⟩

theorem tProd_def {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A : Fin n₁ → Fin n₂ → Fin n₃ → R) (B : Fin n₂ → Fin n → Fin n₃ → R) :
    tProd A B = fun i₁ i₂ i₃ ↦ ∑ j₁ : Fin n₂, ∑ j₂ : Fin n₃,
      A i₁ j₁ j₂ * B j₁ i₂ ⟨(i₃.val + n₃ - j₂.val) % n₃, Nat.mod_lt _ (NeZero.pos n₃)⟩ := rfl

@[simp, grind =] theorem tProd_apply {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A : Fin n₁ → Fin n₂ → Fin n₃ → R) (B : Fin n₂ → Fin n → Fin n₃ → R)
    (i₁ : Fin n₁) (i₂ : Fin n) (i₃ : Fin n₃) :
    tProd A B i₁ i₂ i₃ = ∑ j₁ : Fin n₂, ∑ j₂ : Fin n₃,
      A i₁ j₁ j₂ * B j₁ i₂ ⟨(i₃.val + n₃ - j₂.val) % n₃, Nat.mod_lt _ (NeZero.pos n₃)⟩ := rfl

@[simp, grind =] theorem tProd_zero_left {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (B : Fin n₂ → Fin n → Fin n₃ → R) : tProd (0 : Fin n₁ → Fin n₂ → Fin n₃ → R) B = 0 := by
  ext i₁ i₂ i₃; simp [tProd]

@[simp, grind =] theorem tProd_zero_right {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A : Fin n₁ → Fin n₂ → Fin n₃ → R) : tProd A (0 : Fin n₂ → Fin n → Fin n₃ → R) = 0 := by
  ext i₁ i₂ i₃; simp [tProd]

theorem tProd_add_left {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A₁ A₂ : Fin n₁ → Fin n₂ → Fin n₃ → R) (B : Fin n₂ → Fin n → Fin n₃ → R) :
    tProd (A₁ + A₂) B = tProd A₁ B + tProd A₂ B := by
  ext i₁ i₂ i₃; simp only [tProd_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tProd_add_right {n₁ n₂ n₃ n : ℕ} {R : Type*} [Semiring R] [NeZero n₃]
    (A : Fin n₁ → Fin n₂ → Fin n₃ → R) (B₁ B₂ : Fin n₂ → Fin n → Fin n₃ → R) :
    tProd A (B₁ + B₂) = tProd A B₁ + tProd A B₂ := by
  ext i₁ i₂ i₃; simp only [tProd_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma circSub_index_eq {n₃ : ℕ} (i₃ j₂ u : Fin n₃) :
    (((i₃.val + n₃ - j₂.val) % n₃ + n₃ - u.val) % n₃) =
      ((i₃.val + n₃ + n₃ - (j₂.val + u.val)) % n₃) := by
  have hj₂ : j₂.val < n₃ := j₂.isLt
  have hu : u.val < n₃ := u.isLt
  let q := (i₃.val + n₃ - j₂.val) / n₃
  let r := (i₃.val + n₃ - j₂.val) % n₃
  have hdiv : n₃ * q + r = i₃.val + n₃ - j₂.val := Nat.div_add_mod (i₃.val + n₃ - j₂.val) n₃
  have hlhs : r + n₃ - u.val + n₃ * q = i₃.val + n₃ + n₃ - (j₂.val + u.val) := by omega
  rw [← Nat.add_mul_mod_self_left (r + n₃ - u.val) n₃ q, hlhs]

/-- Associativity of the Kilmer–Martin `t`-product `(A * B) * C = A * (B * C)`. -/
theorem tProd_assoc {n₁ n₂ n₃ n₄ m : ℕ} {R : Type*} [Semiring R] [NeZero m]
    (A : Fin n₁ → Fin n₂ → Fin m → R) (B : Fin n₂ → Fin n₃ → Fin m → R)
    (C : Fin n₃ → Fin n₄ → Fin m → R) :
    tProd (tProd A B) C = tProd A (tProd B C) := by
  have hm : 0 < m := NeZero.pos m
  ext i₁ i₄ i₃; simp only [tProd_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext k₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j₁ _
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext k₁; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j₂ _
  apply Finset.sum_congr rfl; intro k₁ _
  let shiftEquiv : Fin m ≃ Fin m :=
    { toFun := fun k₂ ↦ ⟨(k₂.val + m - j₂.val) % m, Nat.mod_lt _ hm⟩
      invFun := fun u ↦ ⟨(u.val + j₂.val) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k₂ ↦ by
        ext; simp only
        have hj : j₂.val < m := j₂.isLt; have hk : k₂.val < m := k₂.isLt
        let q := (k₂.val + m - j₂.val) / m; let r := (k₂.val + m - j₂.val) % m
        have hdiv : m * q + r = k₂.val + m - j₂.val := Nat.div_add_mod _ _
        have hsum : r + j₂.val + m * q = k₂.val + m := by omega
        rw [← Nat.add_mul_mod_self_left (r + j₂.val) m q, hsum,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      right_inv := fun u ↦ by
        ext; simp only
        have hj : j₂.val < m := j₂.isLt; have hu : u.val < m := u.isLt
        by_cases hlt : u.val + j₂.val < m
        · have hr : (u.val + j₂.val) % m = u.val + j₂.val := Nat.mod_eq_of_lt hlt
          rw [show (u.val + j₂.val) % m + m - j₂.val = u.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        · have hr : (u.val + j₂.val) % m = u.val + j₂.val - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [show (u.val + j₂.val) % m + m - j₂.val = u.val by omega, Nat.mod_eq_of_lt hu] }
  rw [← Equiv.sum_comp shiftEquiv.symm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hj₂ : j₂.val < m := j₂.isLt; have hu : u.val < m := u.isLt
  rw [show (⟨((shiftEquiv.symm u).val + m - j₂.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = u from
    shiftEquiv.apply_symm_apply u]
  congr 3; ext; simp only [shiftEquiv, Equiv.coe_fn_symm_mk]
  rw [circSub_index_eq i₃ j₂ u]
  by_cases hlt : u.val + j₂.val < m
  · rw [Nat.mod_eq_of_lt hlt,
      show i₃.val + m + m - (j₂.val + u.val) = (i₃.val + m - (u.val + j₂.val)) + m by omega,
      Nat.add_mod_right]
  · have hmod : (u.val + j₂.val) % m = u.val + j₂.val - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i₃.val + m + m - (j₂.val + u.val) = i₃.val + m - (u.val + j₂.val - m) by omega]

/-- First `p` coordinates of a multi-index `idx : Fin (p + q) → Fin n`. -/
def fstAddIdx {p q n : ℕ} (idx : Fin (p + q) → Fin n) : Fin p → Fin n :=
  fun r ↦ idx ⟨r.val, by omega⟩

/-- Last `q` coordinates of a multi-index `idx : Fin (p + q) → Fin n`. -/
def sndAddIdx {p q n : ℕ} (idx : Fin (p + q) → Fin n) : Fin q → Fin n :=
  fun r ↦ idx ⟨p + r.val, by omega⟩

/-- Concatenation of `u : Fin p → Fin n` and `v : Fin q → Fin n` into `Fin (p + q) → Fin n`. -/
def joinAddIdx {p q n : ℕ} (u : Fin p → Fin n) (v : Fin q → Fin n) : Fin (p + q) → Fin n :=
  fun i ↦ if h : i.val < p then u ⟨i.val, h⟩ else v ⟨i.val - p, by omega⟩

theorem fstAddIdx_def {p q n : ℕ} (idx : Fin (p + q) → Fin n) :
    fstAddIdx idx = fun r ↦ idx ⟨r.val, by omega⟩ := rfl
theorem sndAddIdx_def {p q n : ℕ} (idx : Fin (p + q) → Fin n) :
    sndAddIdx idx = fun r ↦ idx ⟨p + r.val, by omega⟩ := rfl
theorem joinAddIdx_def {p q n : ℕ} (u : Fin p → Fin n) (v : Fin q → Fin n) :
    joinAddIdx u v = fun i ↦ if h : i.val < p then u ⟨i.val, h⟩ else v ⟨i.val - p, by omega⟩ := rfl

@[simp, grind =] theorem fstAddIdx_joinAddIdx {p q n : ℕ}
    (u : Fin p → Fin n) (v : Fin q → Fin n) : fstAddIdx (joinAddIdx u v) = u := by
  funext r; simp [fstAddIdx, joinAddIdx, r.isLt]

@[simp, grind =] theorem sndAddIdx_joinAddIdx {p q n : ℕ}
    (u : Fin p → Fin n) (v : Fin q → Fin n) : sndAddIdx (joinAddIdx u v) = v := by
  funext r; have hnot : ¬ (p + r.val < p) := by omega
  simp [sndAddIdx, joinAddIdx, hnot]

@[simp, grind =] theorem joinAddIdx_fst_snd {p q n : ℕ} (idx : Fin (p + q) → Fin n) :
    joinAddIdx (fstAddIdx idx) (sndAddIdx idx) = idx := by
  funext i
  by_cases h : i.val < p
  · simp [joinAddIdx, fstAddIdx, h]
  · have heq : p + (i.val - p) = i.val := by omega
    simp only [joinAddIdx, sndAddIdx, h, ↓reduceDIte]
    exact congrArg idx (Fin.ext heq)

/-- Mode-splitting equivalence `(Fin (p + q) → Fin n) ≃ (Fin p → Fin n) × (Fin q → Fin n)`. -/
def splitAddIdx (p q n : ℕ) : (Fin (p + q) → Fin n) ≃ (Fin p → Fin n) × (Fin q → Fin n) where
  toFun idx := (fstAddIdx idx, sndAddIdx idx)
  invFun uv := joinAddIdx uv.1 uv.2
  left_inv := joinAddIdx_fst_snd
  right_inv uv := Prod.ext (fstAddIdx_joinAddIdx uv.1 uv.2) (sndAddIdx_joinAddIdx uv.1 uv.2)

@[simp] theorem splitAddIdx_apply {p q n : ℕ} (idx : Fin (p + q) → Fin n) :
    splitAddIdx p q n idx = (fstAddIdx idx, sndAddIdx idx) := rfl
@[simp] theorem splitAddIdx_symm_apply {p q n : ℕ} (uv : (Fin p → Fin n) × (Fin q → Fin n)) :
    (splitAddIdx p q n).symm uv = joinAddIdx uv.1 uv.2 := rfl

/-- General Einstein `S`-product contracting the last `r` modes of `A : CubicTensor (p + r) n R`
against the first `r` modes of `B : CubicTensor (r + q) n R` to produce an order-`(p + q)` tensor.
Covers outer products (`r = 0`), mode-subset contractions (`q = 0`), inner products
(`p = q = 0`), and general contractions (`r > 0`). -/
def sContractProd {p r q n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (p + r) n R) (B : CubicTensor (r + q) n R) : CubicTensor (p + q) n R :=
  fun idx ↦ ∑ mid : Fin r → Fin n,
    A (joinAddIdx (fstAddIdx idx) mid) * B (joinAddIdx mid (sndAddIdx idx))

theorem sContractProd_def {p r q n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (p + r) n R) (B : CubicTensor (r + q) n R) :
    sContractProd A B = fun idx ↦ ∑ mid : Fin r → Fin n,
      A (joinAddIdx (fstAddIdx idx) mid) * B (joinAddIdx mid (sndAddIdx idx)) := rfl

@[simp, grind =] theorem sContractProd_apply {p r q n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (p + r) n R) (B : CubicTensor (r + q) n R) (idx : Fin (p + q) → Fin n) :
    sContractProd A B idx = ∑ mid : Fin r → Fin n,
      A (joinAddIdx (fstAddIdx idx) mid) * B (joinAddIdx mid (sndAddIdx idx)) := rfl

/-- When `r = 0`, `sContractProd` is the extensive outer product of an order-`p` tensor and an
order-`q` tensor. -/
theorem sContractProd_zero_mid {p q n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (p + 0) n R) (B : CubicTensor (0 + q) n R) (idx : Fin (p + q) → Fin n) :
    sContractProd A B idx =
      A (joinAddIdx (fstAddIdx idx) Fin.elim0) * B (joinAddIdx Fin.elim0 (sndAddIdx idx)) := by
  rw [sContractProd_apply, Finset.sum_eq_single Fin.elim0]
  · intro mid _ hne; exact absurd (Subsingleton.elim mid Fin.elim0) hne
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- When `p = 0` and `q = 0`, `sContractProd` evaluates at the unique empty index to the Frobenius
inner product `∑ mid, A mid * B mid`. -/
theorem sContractProd_inner {r n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (0 + r) n R) (B : CubicTensor (r + 0) n R) (idx : Fin (0 + 0) → Fin n) :
    sContractProd A B idx =
      ∑ mid : Fin r → Fin n, A (joinAddIdx Fin.elim0 mid) * B (joinAddIdx mid Fin.elim0) := by
  rw [sContractProd_apply]
  refine Finset.sum_congr rfl fun mid _ ↦ ?_
  rw [Subsingleton.elim (fstAddIdx idx) Fin.elim0, Subsingleton.elim (sndAddIdx idx) Fin.elim0]

/-- Associativity of the general contractive `S`-product across compatible mode decompositions. -/
theorem sContractProd_assoc {p r s q n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (p + r) n R) (B : CubicTensor (r + s) n R) (C : CubicTensor (s + q) n R) :
    sContractProd (p := p) (r := s) (q := q)
      (sContractProd (p := p) (r := r) (q := s) A B) C =
    sContractProd (p := p) (r := r) (q := q)
      A (sContractProd (p := r) (r := s) (q := q) B C) := by
  funext idx
  simp only [sContractProd_apply, fstAddIdx_joinAddIdx, sndAddIdx_joinAddIdx]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]

end TensorProducts

/-! ### Section 2.1: Even-order index splitting, Einstein product, and identity tensor -/

section EvenOrderAlgebra

/-- First half `(i_1, …, i_k)` of an even-order multi-index `idx : Fin (2 * k) → Fin n`. -/
def fstEvenIdx {k n : ℕ} (idx : Fin (2 * k) → Fin n) : Fin k → Fin n :=
  fun r ↦ idx ⟨r.val, by omega⟩

/-- Second half `(i_{k+1}, …, i_{2k})` of an even-order multi-index `idx : Fin (2 * k) → Fin n`. -/
def sndEvenIdx {k n : ℕ} (idx : Fin (2 * k) → Fin n) : Fin k → Fin n :=
  fun r ↦ idx ⟨k + r.val, by omega⟩

/-- Join two half-length multi-indices `u, v : Fin k → Fin n` into `Fin (2 * k) → Fin n`. -/
def joinEvenIdx {k n : ℕ} (u v : Fin k → Fin n) : Fin (2 * k) → Fin n :=
  fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

theorem fstEvenIdx_def {k n : ℕ} (idx : Fin (2 * k) → Fin n) :
    fstEvenIdx idx = fun r ↦ idx ⟨r.val, by omega⟩ := rfl
theorem sndEvenIdx_def {k n : ℕ} (idx : Fin (2 * k) → Fin n) :
    sndEvenIdx idx = fun r ↦ idx ⟨k + r.val, by omega⟩ := rfl
theorem joinEvenIdx_def {k n : ℕ} (u v : Fin k → Fin n) :
    joinEvenIdx u v =
      fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩ := rfl

@[simp, grind =] theorem fstEvenIdx_joinEvenIdx {k n : ℕ} (u v : Fin k → Fin n) :
    fstEvenIdx (joinEvenIdx u v) = u := by
  funext r; simp [fstEvenIdx, joinEvenIdx, r.isLt]

@[simp, grind =] theorem sndEvenIdx_joinEvenIdx {k n : ℕ} (u v : Fin k → Fin n) :
    sndEvenIdx (joinEvenIdx u v) = v := by
  funext r; have hnot : ¬ (k + r.val < k) := by omega
  simp [sndEvenIdx, joinEvenIdx, hnot]

@[simp, grind =] theorem joinEvenIdx_fst_snd {k n : ℕ} (idx : Fin (2 * k) → Fin n) :
    joinEvenIdx (fstEvenIdx idx) (sndEvenIdx idx) = idx := by
  funext i
  by_cases h : i.val < k
  · simp [joinEvenIdx, fstEvenIdx, h]
  · have heq : k + (i.val - k) = i.val := by omega
    simp only [joinEvenIdx, sndEvenIdx, h, ↓reduceDIte]
    exact congrArg idx (Fin.ext heq)

/-- Even-order Einstein product `A B` contracting the last `k` modes of `A` against the first `k`
modes of `B`. -/
def evenProd {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) : CubicTensor (2 * k) n R :=
  fun idx ↦ ∑ mid : Fin k → Fin n,
    A (joinEvenIdx (fstEvenIdx idx) mid) * B (joinEvenIdx mid (sndEvenIdx idx))

theorem evenProd_def {k n : ℕ} {R : Type*} [Semiring R] (A B : CubicTensor (2 * k) n R) :
    evenProd A B = fun idx ↦ ∑ mid : Fin k → Fin n,
      A (joinEvenIdx (fstEvenIdx idx) mid) * B (joinEvenIdx mid (sndEvenIdx idx)) := rfl

@[simp, grind =] theorem evenProd_apply {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) (idx : Fin (2 * k) → Fin n) :
    evenProd A B idx = ∑ mid : Fin k → Fin n,
      A (joinEvenIdx (fstEvenIdx idx) mid) * B (joinEvenIdx mid (sndEvenIdx idx)) := rfl

/-- The even-order identity tensor `ℐ ∈ T_{2k; n}`, taking value `1` when the first `k` indices
match the last `k` indices and `0` otherwise. -/
def evenIdentity (k n : ℕ) {R : Type*} [Semiring R] : CubicTensor (2 * k) n R :=
  fun idx ↦ if fstEvenIdx idx = sndEvenIdx idx then 1 else 0

theorem evenIdentity_def (k n : ℕ) {R : Type*} [Semiring R] :
    (evenIdentity k n : CubicTensor (2 * k) n R) =
      fun idx ↦ if fstEvenIdx idx = sndEvenIdx idx then 1 else 0 := rfl

@[simp, grind =] theorem evenIdentity_apply {k n : ℕ} {R : Type*} [Semiring R]
    (idx : Fin (2 * k) → Fin n) :
    (evenIdentity k n : CubicTensor (2 * k) n R) idx =
      if fstEvenIdx idx = sndEvenIdx idx then 1 else 0 := rfl

/-- Kronecker-delta product representation of `evenIdentity`:
`ℐ_{i_1 … i_k j_1 … j_k} = ∏_{r=1}^k δ_{i_r, j_r}`. -/
theorem evenIdentity_eq_prod_delta {k n : ℕ} {R : Type*} [CommSemiring R]
    (idx : Fin (2 * k) → Fin n) :
    (evenIdentity k n : CubicTensor (2 * k) n R) idx =
      ∏ r : Fin k, if idx ⟨r.val, by omega⟩ = idx ⟨k + r.val, by omega⟩ then 1 else 0 := by
  rw [evenIdentity_apply]; split_ifs with h
  · refine (Finset.prod_eq_one fun r _ ↦ ?_).symm
    have hr := congrFun h r; simp only [fstEvenIdx, sndEvenIdx] at hr; simp [hr]
  · have ⟨r, hr⟩ : ∃ r : Fin k, idx ⟨r.val, by omega⟩ ≠ idx ⟨k + r.val, by omega⟩ := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm

/-- Left identity law `ℐ A = A` for even-order tensor multiplication. -/
@[simp, grind =] theorem evenIdentity_evenProd {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : evenProd (evenIdentity k n) A = A := by
  funext idx; rw [evenProd_apply, Finset.sum_eq_single (fstEvenIdx idx)]
  · simp
  · intro mid _ hne; simp [evenIdentity_apply, hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right identity law `A ℐ = A` for even-order tensor multiplication. -/
@[simp, grind =] theorem evenProd_evenIdentity {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : evenProd A (evenIdentity k n) = A := by
  funext idx; rw [evenProd_apply, Finset.sum_eq_single (sndEvenIdx idx)]
  · simp
  · intro mid _ hne; simp [evenIdentity_apply, hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Associativity of even-order tensor multiplication: `(A B) C = A (B C)`. -/
theorem evenProd_assoc {k n : ℕ} {R : Type*} [Semiring R]
    (A B C : CubicTensor (2 * k) n R) : evenProd (evenProd A B) C = evenProd A (evenProd B C) := by
  funext idx; simp only [evenProd_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]

@[simp, grind =] theorem evenProd_zero_left {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : evenProd 0 A = 0 := by funext idx; simp [evenProd]
@[simp, grind =] theorem evenProd_zero_right {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : evenProd A 0 = 0 := by funext idx; simp [evenProd]

theorem evenProd_add_left {k n : ℕ} {R : Type*} [Semiring R]
    (A₁ A₂ B : CubicTensor (2 * k) n R) :
    evenProd (A₁ + A₂) B = evenProd A₁ B + evenProd A₂ B := by
  funext idx; simp [evenProd, add_mul, Finset.sum_add_distrib]

theorem evenProd_add_right {k n : ℕ} {R : Type*} [Semiring R]
    (A B₁ B₂ : CubicTensor (2 * k) n R) :
    evenProd A (B₁ + B₂) = evenProd A B₁ + evenProd A B₂ := by
  funext idx; simp [evenProd, mul_add, Finset.sum_add_distrib]

theorem evenProd_smul_left {k n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A B : CubicTensor (2 * k) n R) : evenProd (c • A) B = c • evenProd A B := by
  funext idx; simp [evenProd, mul_assoc, Finset.mul_sum]

theorem evenProd_smul_right {k n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A B : CubicTensor (2 * k) n R) : evenProd A (c • B) = c • evenProd A B := by
  funext idx; simp only [evenProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contractive linear action of an even-order tensor `A : CubicTensor (2 * k) n R` on a half-order
tensor `X : CubicTensor k n R`. -/
def evenVecAct {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) : CubicTensor k n R :=
  fun u ↦ ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * X v

theorem evenVecAct_def {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    evenVecAct A X = fun u ↦ ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * X v := rfl

@[simp, grind =] theorem evenVecAct_apply {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) (u : Fin k → Fin n) :
    evenVecAct A X u = ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * X v := rfl

@[simp, grind =] theorem evenVecAct_evenProd {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    evenVecAct (evenProd A B) X = evenVecAct A (evenVecAct B X) := by
  funext u; simp only [evenVecAct_apply, evenProd_apply, fstEvenIdx_joinEvenIdx,
    sndEvenIdx_joinEvenIdx]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]

@[simp, grind =] theorem evenVecAct_evenIdentity {k n : ℕ} {R : Type*} [Semiring R]
    (X : CubicTensor k n R) : evenVecAct (evenIdentity k n) X = X := by
  funext u; rw [evenVecAct_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ hne; simp [evenIdentity_apply, hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp, grind =] theorem evenVecAct_zero_left {k n : ℕ} {R : Type*} [Semiring R]
    (X : CubicTensor k n R) : evenVecAct (0 : CubicTensor (2 * k) n R) X = 0 := by
  funext u; simp [evenVecAct]
@[simp, grind =] theorem evenVecAct_zero_right {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : evenVecAct A 0 = 0 := by funext u; simp [evenVecAct]

theorem evenVecAct_add_left {k n : ℕ} {R : Type*} [Semiring R]
    (A₁ A₂ : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    evenVecAct (A₁ + A₂) X = evenVecAct A₁ X + evenVecAct A₂ X := by
  funext u; simp [evenVecAct, add_mul, Finset.sum_add_distrib]

theorem evenVecAct_add_right {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X₁ X₂ : CubicTensor k n R) :
    evenVecAct A (X₁ + X₂) = evenVecAct A X₁ + evenVecAct A X₂ := by
  funext u; simp [evenVecAct, mul_add, Finset.sum_add_distrib]

theorem evenVecAct_smul_left {k n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    evenVecAct (c • A) X = c • evenVecAct A X := by
  funext u; simp [evenVecAct, mul_assoc, Finset.mul_sum]

theorem evenVecAct_smul_right {k n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    evenVecAct A (c • X) = c • evenVecAct A X := by
  funext u; simp only [evenVecAct_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Half-mode vector power contraction `A x^k : CubicTensor k n R`, contracting the last `k` modes
of `A` against `x^{⊗ k}`. -/
def halfContract {k n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor (2 * k) n R) (x : Fin n → R) : CubicTensor k n R :=
  fun u ↦ ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * ∏ r : Fin k, x (v r)

theorem halfContract_def {k n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor (2 * k) n R) (x : Fin n → R) :
    halfContract A x =
      fun u ↦ ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * ∏ r : Fin k, x (v r) := rfl

@[simp, grind =] theorem halfContract_apply {k n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor (2 * k) n R) (x : Fin n → R) (u : Fin k → Fin n) :
    halfContract A x u = ∑ v : Fin k → Fin n, A (joinEvenIdx u v) * ∏ r : Fin k, x (v r) := rfl

/-- `halfContract A x` is `evenVecAct A` applied to the rank-1 power tensor `v ↦ ∏ r, x (v r)`. -/
theorem halfContract_eq_evenVecAct {k n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor (2 * k) n R) (x : Fin n → R) :
    halfContract A x = evenVecAct A (fun v ↦ ∏ r : Fin k, x (v r)) := rfl

@[simp, grind =] theorem halfContract_evenIdentity {k n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) : halfContract (evenIdentity k n) x = fun u ↦ ∏ r : Fin k, x (u r) :=
  evenVecAct_evenIdentity _

/-- Further contracting the remaining `k - 1` modes of `halfContract A x` yields `A.vecContract x`
when `0 < k`. -/
theorem vecContract_eq_from_halfContract {k n : ℕ} {R : Type*} [CommSemiring R] (hk : 0 < k)
    (A : CubicTensor (2 * k) n R) (x : Fin n → R) (i : Fin n) :
    A.vecContract x i =
      ∑ u : Fin k → Fin n,
        if u ⟨0, hk⟩ = i then halfContract A x u * ∏ r ∈ Finset.univ.erase ⟨0, hk⟩, x (u r)
        else 0 := by
  have hm : 0 < 2 * k := by omega
  rw [CubicTensor.vecContract_apply_of_pos hm]
  let splitEquiv : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n) × (Fin k → Fin n) :=
    ⟨fun idx ↦ (fstEvenIdx idx, sndEvenIdx idx), fun uv ↦ joinEvenIdx uv.1 uv.2,
      joinEvenIdx_fst_snd, fun uv ↦ Prod.ext (fstEvenIdx_joinEvenIdx uv.1 uv.2)
        (sndEvenIdx_joinEvenIdx uv.1 uv.2)⟩
  rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hi : u ⟨0, hk⟩ = i
  · simp only [hi, ↓reduceIte, halfContract_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv0 : splitEquiv.symm (u, v) ⟨0, hm⟩ = i := by simp [splitEquiv, joinEvenIdx, hk, hi]
    simp only [hv0, ↓reduceIte, splitEquiv, Equiv.coe_fn_symm_mk]; rw [mul_assoc]; congr 1
    let fL : Fin k → Fin (2 * k) := fun r ↦ ⟨r.val, by omega⟩
    let fR : Fin k → Fin (2 * k) := fun r ↦ ⟨k + r.val, by omega⟩
    let sL : Finset (Fin (2 * k)) := (Finset.univ.erase (⟨0, hk⟩ : Fin k)).image fL
    let sR : Finset (Fin (2 * k)) := Finset.univ.image fR
    have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun j hjL hjR ↦ by
      rcases Finset.mem_image.mp hjL with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hjR with ⟨r₂, _, heq⟩
      have hv : k + r₂.val = r₁.val := congrArg Fin.val heq
      have hr₁ := r₁.isLt; omega
    have hunion : Finset.univ.erase (⟨0, hm⟩ : Fin (2 * k)) = sL ∪ sR := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        sL, sR, Finset.mem_image]
      refine ⟨fun hj0 ↦ ?_, ?_⟩
      · by_cases hlt : j.val < k
        · exact Or.inl ⟨⟨j.val, hlt⟩,
            fun h ↦ hj0 (Fin.ext (by have hv : j.val = 0 := congrArg Fin.val h; exact hv)),
            Fin.ext rfl⟩
        · exact Or.inr ⟨⟨j.val - k, by omega⟩, trivial, Fin.ext (by dsimp [fR]; omega)⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, _, rfl⟩)
        · exact fun h ↦ hr (Fin.ext (by have hv : r.val = 0 := congrArg Fin.val h; exact hv))
        · intro h; have hv : k + r.val = 0 := congrArg Fin.val h; omega
    rw [hunion, Finset.prod_union hdisj, mul_comm (∏ r : Fin k, x (v r))]; congr 1
    · refine (Finset.prod_bij (fun r _ ↦ fL r) (fun r hr ↦ Finset.mem_image_of_mem fL hr)
        (fun a _ b _ h ↦ Fin.ext (by
          dsimp [fL] at h; have hv := congrArg Fin.val h; dsimp at hv; exact hv))
        (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩)
        (fun r _ ↦ ?_)).symm
      dsimp [fL, joinEvenIdx]; have hlt : r.val < k := r.isLt; simp only [hlt, ↓reduceDIte]
    · refine (Finset.prod_bij (fun r _ ↦ fR r) (fun r hr ↦ Finset.mem_image_of_mem fR hr)
        (fun a _ b _ h ↦ Fin.ext (by
          dsimp [fR] at h; have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩)
        (fun r _ ↦ ?_)).symm
      have hnot : ¬ (k + r.val < k) := by omega
      dsimp [fR, joinEvenIdx]; simp only [hnot, ↓reduceDIte]; congr 2; ext; simp
  · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv0 : splitEquiv.symm (u, v) ⟨0, hm⟩ ≠ i := by simpa [splitEquiv, joinEvenIdx, hk] using hi
    simp [hv0]

end EvenOrderAlgebra

/-! ### Section 2.2: Lexicographic mixed-radix bijection and Normal Square (NS) unfolding -/

section NormalSquareUnfolding

/-- Mixed-radix lexicographic value `∑_{r=0}^{k-1} u_r n^{k - 1 - r}`, matching the 0-based form
of `1 + ∑_{r=1}^k (i_r - 1) n^{k - r}`. -/
def lexVal {k n : ℕ} (u : Fin k → Fin n) : ℕ :=
  ∑ r : Fin k, (u r).val * n ^ (k - 1 - r.val)

theorem lexVal_def {k n : ℕ} (u : Fin k → Fin n) :
    lexVal u = ∑ r : Fin k, (u r).val * n ^ (k - 1 - r.val) := rfl

@[simp] theorem lexVal_zero {n : ℕ} (u : Fin 0 → Fin n) : lexVal u = 0 := by simp [lexVal]

/-- Head-tail recursion for `lexVal` on `Fin (k + 1) → Fin n`. -/
theorem lexVal_succ {k n : ℕ} (u : Fin (k + 1) → Fin n) :
    lexVal u = (u 0).val * n ^ k + lexVal (fun r : Fin k ↦ u r.succ) := by
  rw [lexVal_def, Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1; rw [lexVal_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.val_succ]; congr 2; omega

/-- Strict upper bound `lexVal u < n ^ k` for every `u : Fin k → Fin n` (valid for all `k, n : ℕ`).
-/
theorem lexVal_lt_pow {k n : ℕ} (u : Fin k → Fin n) : lexVal u < n ^ k := by
  induction k with
  | zero => simp [lexVal]
  | succ k ih =>
    rw [lexVal_succ, pow_succ']
    calc (u 0).val * n ^ k + lexVal (fun r : Fin k ↦ u r.succ)
        < (u 0).val * n ^ k + n ^ k := Nat.add_lt_add_left (ih _) _
      _ = ((u 0).val + 1) * n ^ k := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right (n ^ k) (u 0).isLt

/-- Inverse mixed-radix digit extraction decoding `m : Fin (n ^ k)` into `Fin k → Fin n`. -/
def lexDecode : ∀ (k n : ℕ), Fin (n ^ k) → (Fin k → Fin n)
  | 0, _, _ => Fin.elim0
  | k + 1, n, m =>
    have hn_pos : 0 < n := by
      by_contra hn0; have h0 : n = 0 := by omega
      subst h0; exact Nat.not_lt_zero m.val (by simpa [zero_pow (Nat.succ_ne_zero k)] using m.isLt)
    have hpow_pos : 0 < n ^ k := pow_pos hn_pos k
    have hquot : m.val / n ^ k < n :=
      (Nat.div_lt_iff_lt_mul hpow_pos).mpr (by simpa [pow_succ'] using m.isLt)
    Fin.cons ⟨m.val / n ^ k, hquot⟩ (lexDecode k n ⟨m.val % n ^ k, Nat.mod_lt _ hpow_pos⟩)

private lemma lexDecode_lexVal {k n : ℕ} (u : Fin k → Fin n) :
    lexDecode k n ⟨lexVal u, lexVal_lt_pow u⟩ = u := by
  induction k with
  | zero => funext r; exact Fin.elim0 r
  | succ k ih =>
    have hpow_pos : 0 < n ^ k := pow_pos (lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt) k
    have htail_lt : lexVal (fun r : Fin k ↦ u r.succ) < n ^ k := lexVal_lt_pow _
    have hdiv : (lexVal u) / n ^ k = (u 0).val := by
      rw [lexVal_succ, mul_comm ((u 0).val) (n ^ k), Nat.mul_add_div hpow_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr htail_lt), add_zero]
    have hmod : (lexVal u) % n ^ k = lexVal (fun r : Fin k ↦ u r.succ) := by
      rw [lexVal_succ, mul_comm ((u 0).val) (n ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt htail_lt]
    funext r; refine Fin.cases (Fin.ext hdiv) (fun i ↦ ?_) r
    simp only [lexDecode, Fin.cons_succ]
    rw [show (⟨(lexVal u) % n ^ k, Nat.mod_lt _ hpow_pos⟩ : Fin (n ^ k)) =
      ⟨lexVal (fun r : Fin k ↦ u r.succ), htail_lt⟩ from Fin.ext hmod, ih]

private lemma lexVal_lexDecode (k n : ℕ) (m : Fin (n ^ k)) :
    lexVal (lexDecode k n m) = m.val := by
  induction k with
  | zero => have hm : m.val < 1 := by simpa using m.isLt
            simp [lexVal]; omega
  | succ k ih =>
    have hn_pos : 0 < n := by
      by_contra hn0; have h0 : n = 0 := by omega
      subst h0; exact Nat.not_lt_zero m.val (by simpa [zero_pow (Nat.succ_ne_zero k)] using m.isLt)
    have hpow_pos : 0 < n ^ k := pow_pos hn_pos k
    rw [lexVal_succ]; simp only [lexDecode, Fin.cons_zero, Fin.cons_succ]
    rw [ih ⟨m.val % n ^ k, Nat.mod_lt _ hpow_pos⟩, mul_comm]
    exact Nat.div_add_mod m.val (n ^ k)

/-- Explicit mixed-radix lexicographic equivalence `(Fin k → Fin n) ≃ Fin (n ^ k)`. -/
def lexEquiv (k n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) where
  toFun u := ⟨lexVal u, lexVal_lt_pow u⟩
  invFun m := lexDecode k n m
  left_inv := by intro u; exact lexDecode_lexVal u
  right_inv := by intro m; exact Fin.ext (lexVal_lexDecode k n m)

@[simp, grind =] theorem lexEquiv_val {k n : ℕ} (u : Fin k → Fin n) :
    (lexEquiv k n u).val = lexVal u := rfl

/-- Exact correspondence with 1-based `\label{eq: t2m}`:
`1 + (lexEquiv k n u).val = 1 + ∑_{r=0}^{k-1} u_r n^{k - 1 - r}`. -/
theorem one_add_lexEquiv_val {k n : ℕ} (u : Fin k → Fin n) :
    1 + (lexEquiv k n u).val = 1 + ∑ r : Fin k, (u r).val * n ^ (k - 1 - r.val) := rfl

/-- Normal Square (NS) matrix unfolding `nsUnfold A : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R` of an
even-order cubic tensor `A : CubicTensor (2 * k) n R`. -/
def nsUnfold {k n : ℕ} {R : Type*} (A : CubicTensor (2 * k) n R) :
    Matrix (Fin (n ^ k)) (Fin (n ^ k)) R :=
  Matrix.of fun i j ↦ A (joinEvenIdx ((lexEquiv k n).symm i) ((lexEquiv k n).symm j))

theorem nsUnfold_def {k n : ℕ} {R : Type*} (A : CubicTensor (2 * k) n R) :
    nsUnfold A = Matrix.of fun i j ↦
      A (joinEvenIdx ((lexEquiv k n).symm i) ((lexEquiv k n).symm j)) := rfl

@[simp, grind =] theorem nsUnfold_apply {k n : ℕ} {R : Type*}
    (A : CubicTensor (2 * k) n R) (i j : Fin (n ^ k)) :
    nsUnfold A i j = A (joinEvenIdx ((lexEquiv k n).symm i) ((lexEquiv k n).symm j)) := rfl

/-- Evaluation of `nsUnfold A` on mixed-radix indices `(lexEquiv k n u, lexEquiv k n v)`. -/
theorem nsUnfold_apply_lexEquiv {k n : ℕ} {R : Type*}
    (A : CubicTensor (2 * k) n R) (u v : Fin k → Fin n) :
    nsUnfold A (lexEquiv k n u) (lexEquiv k n v) = A (joinEvenIdx u v) := by simp [nsUnfold_apply]

/-- Inverse folding `nsFold M : CubicTensor (2 * k) n R` of an `n^k × n^k` matrix into an
even-order cubic tensor. -/
def nsFold {k n : ℕ} {R : Type*}
    (M : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) : CubicTensor (2 * k) n R :=
  fun idx ↦ M (lexEquiv k n (fstEvenIdx idx)) (lexEquiv k n (sndEvenIdx idx))

theorem nsFold_def {k n : ℕ} {R : Type*} (M : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) :
    nsFold M = fun idx ↦ M (lexEquiv k n (fstEvenIdx idx)) (lexEquiv k n (sndEvenIdx idx)) := rfl

@[simp, grind =] theorem nsFold_apply {k n : ℕ} {R : Type*}
    (M : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) (idx : Fin (2 * k) → Fin n) :
    nsFold M idx = M (lexEquiv k n (fstEvenIdx idx)) (lexEquiv k n (sndEvenIdx idx)) := rfl

@[simp, grind =] theorem nsFold_nsUnfold {k n : ℕ} {R : Type*} (A : CubicTensor (2 * k) n R) :
    nsFold (nsUnfold A) = A := by funext idx; simp

@[simp, grind =] theorem nsUnfold_nsFold {k n : ℕ} {R : Type*}
    (M : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) : nsUnfold (nsFold M) = M := by ext i j; simp

/-- Equivalence between `CubicTensor (2 * k) n R` and `n^k × n^k` matrices via NS unfolding. -/
def nsUnfoldEquiv (k n : ℕ) (R : Type*) :
    CubicTensor (2 * k) n R ≃ Matrix (Fin (n ^ k)) (Fin (n ^ k)) R where
  toFun := nsUnfold
  invFun := nsFold
  left_inv := nsFold_nsUnfold
  right_inv := nsUnfold_nsFold

@[simp] theorem nsUnfoldEquiv_apply {k n : ℕ} {R : Type*} (A : CubicTensor (2 * k) n R) :
    nsUnfoldEquiv k n R A = nsUnfold A := rfl
@[simp] theorem nsUnfoldEquiv_symm_apply {k n : ℕ} {R : Type*}
    (M : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) :
    (nsUnfoldEquiv k n R).symm M = nsFold M := rfl

/-- Normal Square unfolding is injective. -/
theorem nsUnfold_injective {k n : ℕ} {R : Type*} :
    Function.Injective
      (nsUnfold : CubicTensor (2 * k) n R → Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) :=
  (nsUnfoldEquiv k n R).injective

/-- Linear equivalence between `CubicTensor (2 * k) n R` and `Matrix (Fin (n ^ k)) (Fin (n ^ k)) R`
given by Normal Square unfolding. -/
def nsUnfoldLinearEquiv (k n : ℕ) (R : Type*) [Semiring R] :
    CubicTensor (2 * k) n R ≃ₗ[R] Matrix (Fin (n ^ k)) (Fin (n ^ k)) R where
  toEquiv := nsUnfoldEquiv k n R
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

@[simp] theorem nsUnfold_zero {k n : ℕ} {R : Type*} [Zero R] :
    nsUnfold (0 : CubicTensor (2 * k) n R) = 0 := by ext i j; rfl
@[simp] theorem nsUnfold_add {k n : ℕ} {R : Type*} [Add R] (A B : CubicTensor (2 * k) n R) :
    nsUnfold (A + B) = nsUnfold A + nsUnfold B := by ext i j; rfl
@[simp] theorem nsUnfold_smul {k n : ℕ} {R : Type*} [SMul R R] (c : R)
    (A : CubicTensor (2 * k) n R) : nsUnfold (c • A) = c • nsUnfold A := by ext i j; rfl

/-- NS unfolding carries `evenIdentity k n` to the `n^k × n^k` identity matrix `1`. -/
@[simp, grind =] theorem nsUnfold_evenIdentity {k n : ℕ} {R : Type*} [Semiring R] :
    nsUnfold (evenIdentity k n : CubicTensor (2 * k) n R) = 1 := by
  ext i j
  simp only [nsUnfold_apply, evenIdentity_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- NS unfolding is multiplicative: `nsUnfold (evenProd A B) = nsUnfold A * nsUnfold B`. -/
@[simp, grind =] theorem nsUnfold_evenProd {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) : nsUnfold (evenProd A B) = nsUnfold A * nsUnfold B := by
  ext i j
  simp only [nsUnfold_apply, evenProd_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx,
    Matrix.mul_apply]
  rw [← Equiv.sum_comp (lexEquiv k n)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- NS unfolding intertwines `evenVecAct A X` with matrix-vector multiplication `mulVec`. -/
@[simp, grind =] theorem nsUnfold_evenVecAct {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) :
    (evenVecAct A X) ∘ (lexEquiv k n).symm = (nsUnfold A) *ᵥ (X ∘ (lexEquiv k n).symm) := by
  funext i
  simp only [Function.comp_apply, evenVecAct_apply, Matrix.mulVec, dotProduct, nsUnfold_apply]
  rw [← Equiv.sum_comp (lexEquiv k n)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Entrywise bridge from `evenVecAct` to `mulVec` via `lexEquiv`. -/
theorem evenVecAct_eq_mulVec_nsUnfold {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) (X : CubicTensor k n R) (u : Fin k → Fin n) :
    evenVecAct A X u = ((nsUnfold A) *ᵥ (X ∘ (lexEquiv k n).symm)) (lexEquiv k n u) := by
  simpa using congrFun (nsUnfold_evenVecAct A X) (lexEquiv k n u)

end NormalSquareUnfolding

/-! ### Section 2.3: Even-order tensor invertibility, NS criteria, and uniqueness -/

section EvenInvertibility

/-- `B` is a two-sided even-order inverse of `A` if `B A = ℐ` and `A B = ℐ`. -/
def IsEvenInverse {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) : Prop :=
  evenProd B A = evenIdentity k n ∧ evenProd A B = evenIdentity k n

theorem isEvenInverse_def {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) :
    IsEvenInverse A B = (evenProd B A = evenIdentity k n ∧ evenProd A B = evenIdentity k n) := rfl

@[simp, grind =] theorem isEvenInverse_iff {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) :
    IsEvenInverse A B ↔ evenProd B A = evenIdentity k n ∧ evenProd A B = evenIdentity k n := Iff.rfl

theorem IsEvenInverse.symm {k n : ℕ} {R : Type*} [Semiring R]
    {A B : CubicTensor (2 * k) n R} (h : IsEvenInverse A B) : IsEvenInverse B A := ⟨h.2, h.1⟩

/-- An even-order cubic tensor `A` is invertible if it admits a two-sided even-order inverse `B`.
-/
def IsEvenInvertible {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : Prop :=
  ∃ B : CubicTensor (2 * k) n R, IsEvenInverse A B

theorem isEvenInvertible_def {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) :
    IsEvenInvertible A = ∃ B : CubicTensor (2 * k) n R, IsEvenInverse A B := rfl

@[simp, grind =] theorem isEvenInvertible_iff {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) :
    IsEvenInvertible A ↔ ∃ B : CubicTensor (2 * k) n R, IsEvenInverse A B := Iff.rfl

/-- The identity tensor `evenIdentity k n` is invertible with itself as inverse. -/
theorem isEvenInverse_evenIdentity (k n : ℕ) {R : Type*} [Semiring R] :
    IsEvenInverse (evenIdentity k n : CubicTensor (2 * k) n R) (evenIdentity k n) :=
  ⟨evenIdentity_evenProd _, evenIdentity_evenProd _⟩

theorem isEvenInvertible_evenIdentity (k n : ℕ) {R : Type*} [Semiring R] :
    IsEvenInvertible (evenIdentity k n : CubicTensor (2 * k) n R) :=
  ⟨evenIdentity k n, isEvenInverse_evenIdentity k n⟩

/-- Uniqueness of the even-order inverse over any semiring. -/
theorem IsEvenInverse.unique {k n : ℕ} {R : Type*} [Semiring R]
    {A B₁ B₂ : CubicTensor (2 * k) n R}
    (h₁ : IsEvenInverse A B₁) (h₂ : IsEvenInverse A B₂) : B₁ = B₂ := by
  rw [← evenProd_evenIdentity B₁, ← h₂.2, ← evenProd_assoc, h₁.1, evenIdentity_evenProd]

/-- Relational NS-matrix characterization of `IsEvenInverse` (valid unconditionally without any
junk-value assumptions). -/
theorem isEvenInverse_iff_nsUnfold_mul_eq_one {k n : ℕ} {R : Type*} [Semiring R]
    (A B : CubicTensor (2 * k) n R) :
    IsEvenInverse A B ↔ nsUnfold B * nsUnfold A = 1 ∧ nsUnfold A * nsUnfold B = 1 := by
  rw [isEvenInverse_iff, ← nsUnfold_injective.eq_iff, ← nsUnfold_injective.eq_iff,
    nsUnfold_evenProd, nsUnfold_evenProd, nsUnfold_evenIdentity]

/-- NS-matrix invertibility theorem: an even-order tensor `A` is invertible iff its Normal Square
matrix `nsUnfold A` is a unit in `Matrix (Fin (n ^ k)) (Fin (n ^ k)) R`. -/
theorem isEvenInvertible_iff_isUnit_nsUnfold {k n : ℕ} {R : Type*} [Semiring R]
    (A : CubicTensor (2 * k) n R) : IsEvenInvertible A ↔ IsUnit (nsUnfold A) := by
  constructor
  · rintro ⟨B, hB⟩
    rcases (isEvenInverse_iff_nsUnfold_mul_eq_one A B).mp hB with ⟨hBA, hAB⟩
    exact ⟨⟨nsUnfold A, nsUnfold B, hAB, hBA⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨nsFold (↑u⁻¹ : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R), ?_⟩
    rw [isEvenInverse_iff_nsUnfold_mul_eq_one, nsUnfold_nsFold, ← hu]
    exact ⟨u.inv_mul, u.mul_inv⟩

/-- Even-order tensor inverse operator `evenInv A := nsFold (nsUnfold A)⁻¹` over a commutative
ring. -/
noncomputable def evenInv {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) : CubicTensor (2 * k) n R :=
  nsFold (nsUnfold A)⁻¹

theorem evenInv_def {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) : evenInv A = nsFold (nsUnfold A)⁻¹ := rfl

@[simp, grind =] theorem nsUnfold_evenInv {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) : nsUnfold (evenInv A) = (nsUnfold A)⁻¹ := by simp [evenInv]

/-- When `A` is invertible, `evenInv A` is the two-sided even-order inverse of `A`. -/
theorem IsEvenInvertible.isEvenInverse_evenInv {k n : ℕ} {R : Type*} [CommRing R]
    {A : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A) : IsEvenInverse A (evenInv A) := by
  have hdet : IsUnit (nsUnfold A).det :=
    (Matrix.isUnit_iff_isUnit_det (nsUnfold A)).mp ((isEvenInvertible_iff_isUnit_nsUnfold A).mp hA)
  rw [isEvenInverse_iff_nsUnfold_mul_eq_one, nsUnfold_evenInv]
  exact ⟨Matrix.nonsing_inv_mul (nsUnfold A) hdet, Matrix.mul_nonsing_inv (nsUnfold A) hdet⟩

/-- Left inverse identity `(evenInv A) A = ℐ` for an invertible even-order tensor `A`. -/
theorem IsEvenInvertible.evenInv_evenProd {k n : ℕ} {R : Type*} [CommRing R]
    {A : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A) :
    evenProd (evenInv A) A = evenIdentity k n := hA.isEvenInverse_evenInv.1

/-- Right inverse identity `A (evenInv A) = ℐ` for an invertible even-order tensor `A`. -/
theorem IsEvenInvertible.evenProd_evenInv {k n : ℕ} {R : Type*} [CommRing R]
    {A : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A) :
    evenProd A (evenInv A) = evenIdentity k n := hA.isEvenInverse_evenInv.2

/-- Under `IsEvenInvertible A`, `B` is an inverse of `A` iff `B = evenInv A`. -/
theorem isEvenInverse_iff_eq_evenInv {k n : ℕ} {R : Type*} [CommRing R]
    {A B : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A) :
    IsEvenInverse A B ↔ B = evenInv A :=
  ⟨fun hB ↦ hB.unique hA.isEvenInverse_evenInv, fun h ↦ h ▸ hA.isEvenInverse_evenInv⟩

/-- Inverse operator correspondence `B = evenInv A ↔ nsUnfold B = (nsUnfold A)⁻¹` (guarded by
`IsEvenInvertible A` so `(nsUnfold A)⁻¹` is the genuine matrix inverse). -/
theorem eq_evenInv_iff_nsUnfold_eq_inv {k n : ℕ} {R : Type*} [CommRing R]
    {A B : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A) :
    B = evenInv A ↔ nsUnfold B = (nsUnfold A)⁻¹ := by
  rw [← isEvenInverse_iff_eq_evenInv hA, isEvenInverse_iff_nsUnfold_mul_eq_one]
  have hdet : IsUnit (nsUnfold A).det :=
    (Matrix.isUnit_iff_isUnit_det (nsUnfold A)).mp ((isEvenInvertible_iff_isUnit_nsUnfold A).mp hA)
  refine ⟨fun h ↦ (Matrix.inv_eq_left_inv h.1).symm, fun h ↦ ?_⟩
  rw [h]; exact ⟨Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩

/-- Determinant unit criterion for even-order tensor invertibility over a commutative ring. -/
theorem isEvenInvertible_iff_isUnit_det_nsUnfold {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) : IsEvenInvertible A ↔ IsUnit (nsUnfold A).det :=
  (isEvenInvertible_iff_isUnit_nsUnfold A).trans (Matrix.isUnit_iff_isUnit_det (nsUnfold A))

/-- Determinant nonvanishing criterion for even-order tensor invertibility over a field:
`IsEvenInvertible A ↔ (nsUnfold A).det ≠ 0`. -/
theorem isEvenInvertible_iff_det_nsUnfold_ne_zero {k n : ℕ} {F : Type*} [Field F]
    (A : CubicTensor (2 * k) n F) : IsEvenInvertible A ↔ (nsUnfold A).det ≠ 0 :=
  (isEvenInvertible_iff_isUnit_det_nsUnfold A).trans isUnit_iff_ne_zero

/-- Right-inverse characterization of even-order tensor invertibility over a commutative ring:
`IsEvenInvertible A ↔ ∃ B, evenProd A B = evenIdentity k n`. -/
theorem isEvenInvertible_iff_exists_right_inv {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) :
    IsEvenInvertible A ↔ ∃ B : CubicTensor (2 * k) n R, evenProd A B = evenIdentity k n :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨B, hB.2⟩, fun ⟨_, hAB⟩ ↦ (isEvenInvertible_iff_isUnit_det_nsUnfold A).mpr
    (Matrix.isUnit_det_of_right_inverse (by simpa using congrArg nsUnfold hAB))⟩

/-- Left-inverse characterization of even-order tensor invertibility over a commutative ring:
`IsEvenInvertible A ↔ ∃ B, evenProd B A = evenIdentity k n`. -/
theorem isEvenInvertible_iff_exists_left_inv {k n : ℕ} {R : Type*} [CommRing R]
    (A : CubicTensor (2 * k) n R) :
    IsEvenInvertible A ↔ ∃ B : CubicTensor (2 * k) n R, evenProd B A = evenIdentity k n :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨B, hB.1⟩, fun ⟨_, hBA⟩ ↦ (isEvenInvertible_iff_isUnit_det_nsUnfold A).mpr
    (Matrix.isUnit_det_of_left_inverse (by simpa using congrArg nsUnfold hBA))⟩

end EvenInvertibility

/-! ### Section 2.4: Complex and real Qi–Lim eigenpairs -/

section Eigenpairs

/-- `(lam, u) ∈ ℂ × (Fin n → ℂ)` is a complex Qi–Lim eigenpair of `A : CubicTensor m n ℝ` if
`u ≠ 0` and `A u^{m-1} = lam • u^{[m-1]}`. -/
def IsComplexEigenpair {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℂ) (u : Fin n → ℂ) : Prop :=
  u ≠ 0 ∧ A.toComplex.vecContract u = lam • CubicTensor.powVec (m - 1) u

theorem isComplexEigenpair_def {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℂ) (u : Fin n → ℂ) :
    IsComplexEigenpair A lam u =
      (u ≠ 0 ∧ A.toComplex.vecContract u = lam • CubicTensor.powVec (m - 1) u) := rfl

@[simp, grind =] theorem isComplexEigenpair_iff {m n : ℕ}
    (A : CubicTensor m n ℝ) (lam : ℂ) (u : Fin n → ℂ) :
    IsComplexEigenpair A lam u ↔
      u ≠ 0 ∧ A.toComplex.vecContract u = lam • CubicTensor.powVec (m - 1) u := Iff.rfl

/-- `lam : ℂ` is a complex eigenvalue of `A : CubicTensor m n ℝ` if it admits a complex
eigenvector `u : Fin n → ℂ`. -/
def IsComplexEigenvalue {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℂ) : Prop :=
  ∃ u : Fin n → ℂ, IsComplexEigenpair A lam u

theorem isComplexEigenvalue_def {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℂ) :
    IsComplexEigenvalue A lam = ∃ u : Fin n → ℂ, IsComplexEigenpair A lam u := rfl

@[simp, grind =] theorem isComplexEigenvalue_iff {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℂ) :
    IsComplexEigenvalue A lam ↔ ∃ u : Fin n → ℂ, IsComplexEigenpair A lam u := Iff.rfl

/-- `(lam, u) ∈ ℝ × (Fin n → ℝ)` is a real eigenpair (H-eigenpair) of `A : CubicTensor m n ℝ` if
`u ≠ 0` and `A u^{m-1} = lam • u^{[m-1]}`. -/
def IsRealEigenpair {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℝ) (u : Fin n → ℝ) : Prop :=
  u ≠ 0 ∧ A.vecContract u = lam • CubicTensor.powVec (m - 1) u

theorem isRealEigenpair_def {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℝ) (u : Fin n → ℝ) :
    IsRealEigenpair A lam u =
      (u ≠ 0 ∧ A.vecContract u = lam • CubicTensor.powVec (m - 1) u) := rfl

@[simp, grind =] theorem isRealEigenpair_iff {m n : ℕ}
    (A : CubicTensor m n ℝ) (lam : ℝ) (u : Fin n → ℝ) :
    IsRealEigenpair A lam u ↔
      u ≠ 0 ∧ A.vecContract u = lam • CubicTensor.powVec (m - 1) u := Iff.rfl

/-- `lam : ℝ` is a real eigenvalue (H-eigenvalue) of `A : CubicTensor m n ℝ` if it admits a real
eigenvector `u : Fin n → ℝ`. -/
def IsRealEigenvalue {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℝ) : Prop :=
  ∃ u : Fin n → ℝ, IsRealEigenpair A lam u

theorem isRealEigenvalue_def {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℝ) :
    IsRealEigenvalue A lam = ∃ u : Fin n → ℝ, IsRealEigenpair A lam u := rfl

@[simp, grind =] theorem isRealEigenvalue_iff {m n : ℕ} (A : CubicTensor m n ℝ) (lam : ℝ) :
    IsRealEigenvalue A lam ↔ ∃ u : Fin n → ℝ, IsRealEigenpair A lam u := Iff.rfl

/-- Identification of `IsRealEigenpair` with `CubicTensor.IsHEigenpair` for all `m, n`. -/
theorem isRealEigenpair_iff_isHEigenpair {m n : ℕ}
    (A : CubicTensor m n ℝ) (lam : ℝ) (u : Fin n → ℝ) :
    IsRealEigenpair A lam u ↔ A.IsHEigenpair lam u := Iff.rfl

/-- Identification of `IsRealEigenvalue` with `CubicTensor.IsHEigenvalue` for all `m, n`. -/
theorem isRealEigenvalue_iff_isHEigenvalue {m n : ℕ}
    (A : CubicTensor m n ℝ) (lam : ℝ) :
    IsRealEigenvalue A lam ↔ A.IsHEigenvalue lam := Iff.rfl

private lemma vecContract_toComplex_ofReal {m n : ℕ} (A : CubicTensor m n ℝ) (u : Fin n → ℝ) :
    A.toComplex.vecContract (fun i ↦ (u i : ℂ)) =
      fun i ↦ ((A.vecContract u i : ℝ) : ℂ) := by
  funext i
  by_cases hm : 0 < m
  · rw [CubicTensor.vecContract_apply_of_pos hm, CubicTensor.vecContract_apply_of_pos hm]
    change _ = Complex.ofRealHom (∑ idx : Fin m → Fin n, _)
    rw [map_sum]; apply Finset.sum_congr rfl; intro idx _
    split_ifs
    · change (A idx : ℂ) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (u (idx k) : ℂ) =
        Complex.ofRealHom (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, u (idx k))
      rw [map_mul, map_prod]; rfl
    · simp
  · simp [CubicTensor.vecContract_apply, hm]

/-- For a real vector `u : Fin n → ℝ` and complex scalar `lam : ℂ`, if `(lam, u)` is
a complex eigenpair of a real tensor `A`, then `lam` is real (`lam.im = 0`). -/
theorem im_eq_zero_of_isComplexEigenpair_ofReal {m n : ℕ} {A : CubicTensor m n ℝ}
    {lam : ℂ} {u : Fin n → ℝ}
    (h : IsComplexEigenpair A lam (fun i ↦ (u i : ℂ))) : lam.im = 0 := by
  have hu : u ≠ 0 := fun h0 ↦ h.1 (funext fun i ↦ by simp [h0])
  have ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have heq := congrFun h.2 i
  rw [vecContract_toComplex_ofReal, Pi.smul_apply, smul_eq_mul, CubicTensor.powVec_apply] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.ofReal_im, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
    mul_zero, zero_add] at him
  exact (mul_eq_zero.mp him.symm).resolve_right (pow_ne_zero (m - 1) hi)

/-- Exact embedding equivalence between `IsRealEigenpair` and `IsComplexEigenpair` under `ℝ → ℂ`.
-/
theorem isComplexEigenpair_ofReal_iff {m n : ℕ} (A : CubicTensor m n ℝ)
    (lam : ℝ) (u : Fin n → ℝ) :
    IsComplexEigenpair A (lam : ℂ) (fun i ↦ (u i : ℂ)) ↔ IsRealEigenpair A lam u := by
  rw [isComplexEigenpair_iff, isRealEigenpair_iff, vecContract_toComplex_ofReal]
  refine ⟨fun ⟨hne, hv⟩ ↦ ⟨fun h0 ↦ hne (funext fun i ↦ by simp [h0]), funext fun i ↦ ?_⟩,
    fun ⟨hne, hv⟩ ↦ ⟨fun h0 ↦ hne (funext fun i ↦
      Complex.ofReal_injective (by simpa using congrFun h0 i)), funext fun i ↦ ?_⟩⟩
  · exact Complex.ofReal_injective
      (by simpa [Pi.smul_apply, smul_eq_mul, CubicTensor.powVec_apply] using congrFun hv i)
  · have hi := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, CubicTensor.powVec_apply] at hi ⊢
    exact_mod_cast hi

/-- Every real eigenpair of `A` embeds as a complex eigenpair of `A`. -/
theorem IsRealEigenpair.isComplexEigenpair {m n : ℕ} {A : CubicTensor m n ℝ} {lam : ℝ}
    {u : Fin n → ℝ} (h : IsRealEigenpair A lam u) :
    IsComplexEigenpair A (lam : ℂ) (fun i ↦ (u i : ℂ)) :=
  (isComplexEigenpair_ofReal_iff A lam u).mpr h

/-- Every real eigenvalue of `A` embeds as a complex eigenvalue of `A`. -/
theorem IsRealEigenvalue.isComplexEigenvalue {m n : ℕ} {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : IsRealEigenvalue A lam) : IsComplexEigenvalue A (lam : ℂ) :=
  let ⟨u, hu⟩ := h; ⟨fun i ↦ (u i : ℂ), hu.isComplexEigenpair⟩

/-- Order-2 matrix eigenpair bridge: `(lam, u)` is a real eigenpair of `CubicTensor.ofMatrix M`
iff `u ≠ 0` and `M *ᵥ u = lam • u`. -/
theorem isRealEigenpair_ofMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (u : Fin n → ℝ) :
    IsRealEigenpair (CubicTensor.ofMatrix M) lam u ↔ u ≠ 0 ∧ M *ᵥ u = lam • u := by
  rw [isRealEigenpair_iff, CubicTensor.vecContract_two_eq_mulVec, CubicTensor.toMatrix_ofMatrix]
  simp [CubicTensor.powVec_one_exp]

/-- Qi's spectral characterization of positive semidefiniteness for even-order symmetric real
cubic tensors (`m ≥ 2`, `n ≥ 1`): `A` is positive semidefinite iff all its real H-eigenvalues
are nonnegative. -/
theorem isPosSemidef_iff_forall_isRealEigenvalue_nonneg {m n : ℕ}
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ} (hSym : A.IsSymmetric) :
    A.IsPosSemidef ↔ ∀ lam : ℝ, IsRealEigenvalue A lam → 0 ≤ lam := by
  rw [CubicTensor.isPosSemidef_iff,
    CubicTensor.forall_homogForm_nonneg_iff_minHEigenvalue_nonneg hm_even hm hn hSym]
  exact ⟨fun hmin _ hlam ↦
      hmin.trans (CubicTensor.minHEigenvalue_le_of_isHEigenvalue hm_even (by omega) hlam),
    fun hall ↦ hall A.minHEigenvalue
      (CubicTensor.minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hSym)⟩

end Eigenpairs

/-! ### Section 2.5: Non-degenerate `k = 2, n = 2` (`m = 4`) invertibility witness -/

section Witness

/-- Upper-triangular shear `4 × 4` matrix with determinant `1`, distinct from `1`. -/
def nonIdShearMat4 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
  1 + Matrix.single 0 1 1

/-- Explicit non-identity invertible order-4 dimension-2 real cubic tensor (`k = 2, n = 2`),
defined by folding `nonIdShearMat4`. -/
def nonIdEvenInvWitness : CubicTensor (2 * 2) 2 ℝ :=
  nsFold nonIdShearMat4

@[simp] theorem nsUnfold_nonIdEvenInvWitness :
    nsUnfold nonIdEvenInvWitness = nonIdShearMat4 :=
  nsUnfold_nsFold nonIdShearMat4

/-- `nonIdEvenInvWitness` is strictly distinct from the order-4 identity tensor `evenIdentity 2 2`.
-/
theorem nonIdEvenInvWitness_ne_evenIdentity :
    nonIdEvenInvWitness ≠ evenIdentity 2 2 := by
  intro heq
  have hmat := congrArg (fun T ↦ nsUnfold T 0 1) heq
  rw [nsUnfold_nonIdEvenInvWitness, nsUnfold_evenIdentity] at hmat
  have h1 : nonIdShearMat4 0 1 = 1 := by simp [nonIdShearMat4]
  have h0 : (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ) 0 1 = 0 :=
    Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1)
  linarith

/-- The Normal Square matrix of `nonIdEvenInvWitness` has determinant `1 ≠ 0`. -/
theorem det_nsUnfold_nonIdEvenInvWitness :
    (nsUnfold nonIdEvenInvWitness).det = 1 := by
  rw [nsUnfold_nonIdEvenInvWitness]
  refine (Matrix.det_of_isUpperTriangular ?_).trans ?_
  · intro i j hij
    have hne : ¬ ((0 : Fin 4) = i ∧ (1 : Fin 4) = j) := by
      rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
    have hij_ne : i ≠ j := ne_of_gt hij
    simp [nonIdShearMat4, hij_ne, hne]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    have hne : ¬ ((0 : Fin 4) = i ∧ (1 : Fin 4) = i) := by
      rintro ⟨rfl, h⟩; exact absurd h (by decide)
    simp [nonIdShearMat4, hne]

/-- The determinant of `nsUnfold nonIdEvenInvWitness` is nonzero. -/
theorem det_nsUnfold_nonIdEvenInvWitness_ne_zero :
    (nsUnfold nonIdEvenInvWitness).det ≠ 0 := by
  rw [det_nsUnfold_nonIdEvenInvWitness]; exact one_ne_zero

/-- `nonIdEvenInvWitness` is an invertible order-4, dimension-2 real cubic tensor. -/
theorem isEvenInvertible_nonIdEvenInvWitness :
    IsEvenInvertible nonIdEvenInvWitness :=
  (isEvenInvertible_iff_det_nsUnfold_ne_zero nonIdEvenInvWitness).mpr
    det_nsUnfold_nonIdEvenInvWitness_ne_zero

/-- Explicit two-sided inverse verification on `nonIdEvenInvWitness` via `evenInv`. -/
theorem isEvenInverse_nonIdEvenInvWitness :
    IsEvenInverse nonIdEvenInvWitness (evenInv nonIdEvenInvWitness) :=
  isEvenInvertible_nonIdEvenInvWitness.isEvenInverse_evenInv

end Witness

end Papers.arxiv_2202_12792
