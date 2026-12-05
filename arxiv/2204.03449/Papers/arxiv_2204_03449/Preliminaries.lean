module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "Column
   competent tensors and tensor complementarity problem", arXiv:2204.03449,
   https://arxiv.org/abs/2204.03449. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ColumnCompetent

/-!
# Section 2 Preliminaries for `arxiv-2204.03449`

This module formalizes Section 2 of A. Dutta, R. Deb, and A. K. Das, *"Column competent tensors
and tensor complementarity problem"* (`arXiv:2204.03449v1`), connecting the paper's notation and
preliminary results to canonical `CubicTensor`, `Matrix`, and `Complementarity` definitions.

## Main declarations

- **Cones, componentwise powers, and row subtensors**: `nonnegCone`, `posCone`, `absVec`,
  `entryPow`, `rowSubtensor`, `isRowDiagonal_iff_forall_rowSubtensor_diagonal`.
- **Shao's (2013) general tensor product**: `shaoProd`, `matrixToCubicTensor`,
  `shaoProd_matrixToCubicTensor_eq_rightMatrixMul`,
  `matrixToCubicTensor_shaoProd_eq_leftMatrixMul`.
- **Principal subtensors and kernel example**: `principalSubtensorByFinset`, `sec2KernelTensor`,
  `vecContract_sec2KernelTensor`, `mem_kerVecContract_sec2KernelTensor_iff`.
- **TCP feasibility, structured tensor classes, and cited Section 2 theorems**:
  `IsStrictlyTCPFeasible`, `IsTCPSolvable`, `thm_2_1_rowDiagonal_iff_eq_leftMatrixMul_identity`,
  `thm_2_2_xu_matrix_tfae`.

## Source correspondence

- `Competent-1.tex`, Section 2 (*Preliminaries*):
  - Cones `ℝ₊ⁿ`, `ℝ₊₊ⁿ`, `|x|`, `x^{[m]}`, `R_i(𝒜)`: `nonnegCone`, `posCone`, `absVec`,
    `entryPow`, `rowSubtensor`.
  - Shao's general product `𝒜 · ℬ`: `shaoProd`,
    `shaoProd_matrixToCubicTensor_eq_rightMatrixMul`,
    `matrixToCubicTensor_shaoProd_eq_leftMatrixMul`.
  - Definition 2.1 (Song–Qi 2015 principal subtensor): `principalSubtensorByFinset`.
  - Section 2 kernel example (`ker 𝒜 = { (x₁, x₂) : |x₁| = |x₂| }`): `sec2KernelTensor`,
    `vecContract_sec2KernelTensor`, `mem_kerVecContract_sec2KernelTensor_iff`.
  - Definitions 2.2–2.12 (`FEA(q, 𝒜)`, `SOL(q, 𝒜)`, positive definite/semidefinite, `P`/`P₀`, `Z`,
    `R`/`R₀`, column adequate, row diagonal, majorization matrix, nondegenerate, column competent
    matrix): `IsStrictlyTCPFeasible`, `IsTCPSolvable`, `CubicTensor.*`, `Matrix.IsColumnCompetent`.
  - Theorem 2.1 (Shao–You 2016): `thm_2_1_rowDiagonal_iff_eq_leftMatrixMul_identity`.
  - Theorem 2.2 (Xu 1999): `thm_2_2_xu_matrix_tfae`.

## Formalization Notes

None (discrepancies in Section 3 are documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2204_03449

open Matrix

/-! ### Cones, componentwise operations, and row subtensors -/

/-- The nonnegative orthant `ℝ₊ⁿ = { x ∈ ℝⁿ : x ≥ 0 }`. -/
def nonnegCone (n : ℕ) : Set (Fin n → ℝ) :=
  { x | ∀ i, 0 ≤ x i }

theorem nonnegCone_def (n : ℕ) : nonnegCone n = { x : Fin n → ℝ | ∀ i, 0 ≤ x i } :=
  rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegCone n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The positive orthant `ℝ₊₊ⁿ = { x ∈ ℝⁿ : x > 0 }`. -/
def posCone (n : ℕ) : Set (Fin n → ℝ) :=
  { x | ∀ i, 0 < x i }

theorem posCone_def (n : ℕ) : posCone n = { x : Fin n → ℝ | ∀ i, 0 < x i } :=
  rfl

@[simp, grind =]
theorem mem_posCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posCone n ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- Componentwise absolute value `|x| = (|x₁|, …, |xₙ|)ᵀ`. -/
def absVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ |x i|

theorem absVec_def {n : ℕ} (x : Fin n → ℝ) : absVec x = fun i ↦ |x i| :=
  rfl

@[simp, grind =]
theorem absVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : absVec x i = |x i| :=
  rfl

/-- Componentwise power `x^{[m]} = (x₁ᵐ, …, xₙᵐ)ᵀ`. -/
def entryPow {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  fun i ↦ x i ^ m

theorem entryPow_def {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : entryPow x m = fun i ↦ x i ^ m :=
  rfl

@[simp, grind =]
theorem entryPow_apply {n : ℕ} (x : Fin n → ℝ) (m : ℕ) (i : Fin n) : entryPow x m i = x i ^ m :=
  rfl

/-- The `i`-th row subtensor `R_i(𝒜) ∈ T_{m-1, n}` of `𝒜 ∈ T_{m, n}` (`0 < m`). -/
def rowSubtensor {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    CubicTensor (m - 1) n ℝ :=
  fun tail ↦ A (fun k : Fin m ↦ if h : (k : ℕ) = 0 then i else tail ⟨k.1 - 1, by omega⟩)

theorem rowSubtensor_def {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    rowSubtensor hm A i =
      fun tail ↦ A (fun k : Fin m ↦ if h : (k : ℕ) = 0 then i else tail ⟨k.1 - 1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem rowSubtensor_apply {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n)
    (tail : Fin (m - 1) → Fin n) :
    rowSubtensor hm A i tail =
      A (fun k : Fin m ↦ if h : (k : ℕ) = 0 then i else tail ⟨k.1 - 1, by omega⟩) :=
  rfl

/-- Equivalence between `A.IsRowDiagonal` and every row subtensor `R_i(A)` being diagonal. -/
theorem isRowDiagonal_iff_forall_rowSubtensor_diagonal {m n : ℕ} (hm : 0 < m)
    (A : CubicTensor m n ℝ) :
    A.IsRowDiagonal ↔
      ∀ (i : Fin n) (tail : Fin (m - 1) → Fin n),
        (∃ a b : Fin (m - 1), tail a ≠ tail b) → rowSubtensor hm A i tail = 0 := by
  rw [CubicTensor.isRowDiagonal_iff]
  constructor
  · intro hrow i tail ⟨a, b, hab⟩
    rw [rowSubtensor_apply]
    refine hrow _ ⟨⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩, Nat.succ_ne_zero a.1,
      Nat.succ_ne_zero b.1, ?_⟩
    simpa [Nat.succ_ne_zero] using hab
  · intro hsub idx ⟨j, k, hj, hk, hjk⟩
    let i : Fin n := idx ⟨0, hm⟩
    let tail : Fin (m - 1) → Fin n := fun s ↦ idx ⟨s.1 + 1, by omega⟩
    have hidx : idx = fun s : Fin m ↦ if h : (s : ℕ) = 0 then i else tail ⟨s.1 - 1, by omega⟩ := by
      ext s
      by_cases hs : (s : ℕ) = 0
      · have hs0 : s = ⟨0, hm⟩ := Fin.ext hs
        subst hs0; simp [i]
      · have hs0 : 0 < s.1 := Nat.pos_of_ne_zero hs
        have hs' : (⟨s.1 - 1 + 1, by omega⟩ : Fin m) = s := Fin.ext (Nat.sub_add_cancel hs0)
        simp [hs, tail, hs']
    rw [hidx, ← rowSubtensor_apply hm A i tail]
    refine hsub i tail ⟨⟨j.1 - 1, by omega⟩, ⟨k.1 - 1, by omega⟩, ?_⟩
    have hj0 : 0 < j.1 := Nat.pos_of_ne_zero hj
    have hk0 : 0 < k.1 := Nat.pos_of_ne_zero hk
    have hj' : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (Nat.sub_add_cancel hj0)
    have hk' : (⟨k.1 - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (Nat.sub_add_cancel hk0)
    simpa [tail, hj', hk'] using hjk

/-! ### Shao's general product of tensors -/

/-- View an `n × n` real matrix as an order-2 cubic tensor `M ∈ T_{2, n}`. -/
def matrixToCubicTensor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : CubicTensor 2 n ℝ :=
  fun idx ↦ M (idx 0) (idx 1)

theorem matrixToCubicTensor_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCubicTensor M = fun idx ↦ M (idx 0) (idx 1) :=
  rfl

@[simp, grind =]
theorem matrixToCubicTensor_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (idx : Fin 2 → Fin n) :
    matrixToCubicTensor M idx = M (idx 0) (idx 1) :=
  rfl

/-- **Shao's (2013) general product of tensors** `𝒜 · ℬ`: for `𝒜 ∈ T_{m, n}` (`2 ≤ m`) and
`ℬ ∈ T_{k, n}` (`1 ≤ k`), `shaoProd hm hk 𝒜 ℬ` wraps `Hypermatrix.generalMulTensor` to produce a
tensor of order `(m - 1)(k - 1) + 1` and dimension `n`. -/
def shaoProd {m k n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (A : CubicTensor m n ℝ) (B : CubicTensor k n ℝ) :
    CubicTensor ((m - 1) * (k - 1) + 1) n ℝ :=
  Hypermatrix.generalMulTensor
    (Hypermatrix.castOrder (by omega : m = m - 1 + 1) A)
    (Hypermatrix.castOrder (by omega : k = k - 1 + 1) B)

theorem shaoProd_def {m k n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (A : CubicTensor m n ℝ) (B : CubicTensor k n ℝ) :
    shaoProd hm hk A B = Hypermatrix.generalMulTensor
      (Hypermatrix.castOrder (by omega : m = m - 1 + 1) A)
      (Hypermatrix.castOrder (by omega : k = k - 1 + 1) B) :=
  rfl

private lemma fin_cons_cast_apply {d m n : ℕ} (h : m = d + 1) (i : Fin n) (j : Fin d → Fin n)
    (p : Fin m) :
    Fin.cons (α := fun _ ↦ Fin n) i j (Fin.cast h p) =
      if hp : (p : ℕ) = 0 then i else j ⟨p.1 - 1, by omega⟩ := by
  by_cases hp : (p : ℕ) = 0
  · have hp0 : Fin.cast h p = 0 := Fin.ext hp
    simp [hp, hp0]
  · have hp' : Fin.cast h p = Fin.succ ⟨p.1 - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega)
    rw [hp', Fin.cons_succ]
    simp [hp]

@[simp, grind =]
theorem shaoProd_apply {m k n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (A : CubicTensor m n ℝ) (B : CubicTensor k n ℝ)
    (idx : Fin ((m - 1) * (k - 1) + 1) → Fin n) :
    shaoProd hm hk A B idx =
      ∑ j : Fin (m - 1) → Fin n,
        A (fun p : Fin m ↦ if (p : ℕ) = 0 then idx ⟨0, Nat.succ_pos _⟩ else
          j ⟨p.1 - 1, by omega⟩) *
          ∏ s : Fin (m - 1),
            B (fun q : Fin k ↦ if h : (q : ℕ) = 0 then j s else
              idx ⟨1 + s.1 * (k - 1) + (q.1 - 1), by
                have hs : s.1 + 1 ≤ m - 1 := s.isLt
                have hq : q.1 - 1 < k - 1 := by omega
                nlinarith⟩) := by
  rw [shaoProd_def, Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : Hypermatrix.castOrder (by omega : m = m - 1 + 1) A (Fin.cons (idx 0) j) =
      A (fun p : Fin m ↦ if (p : ℕ) = 0 then idx ⟨0, Nat.succ_pos _⟩ else
        j ⟨p.1 - 1, by omega⟩) := by
    rw [Hypermatrix.castOrder_apply]
    refine congrArg A (funext fun p ↦ ?_)
    rw [Function.comp_apply, fin_cons_cast_apply (by omega)]
    split_ifs <;> rfl
  rw [hA]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun s _ ↦ ?_)
  rw [Hypermatrix.castOrder_apply]
  refine congrArg B (funext fun q ↦ ?_)
  rw [Function.comp_apply, fin_cons_cast_apply (by omega)]
  by_cases hq : (q : ℕ) = 0
  · simp [hq]
  · simp only [hq, ↓reduceDIte]
    congr 1
    ext
    simp only [Fin.val_succ]
    dsimp [finProdFinEquiv]
    ring

private lemma cubicTensor_cast_eq_iff {d₁ d₂ n : ℕ} (h : d₁ = d₂)
    (A : CubicTensor d₁ n ℝ) (B : CubicTensor d₂ n ℝ) :
    cast (by rw [h]) A = B ↔ ∀ idx : Fin d₂ → Fin n, A (fun s ↦ idx (Fin.cast h s)) = B idx := by
  subst h
  exact ⟨fun h' idx ↦ by rw [← h']; rfl, fun h' ↦ funext h'⟩

/-- Specialization `k = 2` of Shao's general product recovers right matrix-tensor multiplication
`𝒜 · Q`. -/
theorem shaoProd_matrixToCubicTensor_eq_rightMatrixMul {m n : ℕ} (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    shaoProd hm (by omega : 1 ≤ 2) A (matrixToCubicTensor Q) =
      cast (by rw [show (m - 1) * (2 - 1) + 1 = m by omega])
        (CubicTensor.rightMatrixMul A Q) := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have hord : m = (m - 1) * (2 - 1) + 1 := by omega
  refine ((cubicTensor_cast_eq_iff hord (CubicTensor.rightMatrixMul A Q)
    (shaoProd hm (by omega : 1 ≤ 2) A (matrixToCubicTensor Q))).mpr ?_).symm
  intro idx
  simp only [shaoProd_apply, matrixToCubicTensor_apply, CubicTensor.rightMatrixMul_apply_of_pos hm0]
  have h0val : ((⟨0, hm0⟩ : Fin m).cast hord : Fin ((m - 1) * (2 - 1) + 1)) =
      ⟨0, Nat.succ_pos _⟩ := Fin.ext rfl
  rw [h0val, ← Finset.sum_filter]
  refine (Finset.sum_bij
    (fun (j : Fin (m - 1) → Fin n) _ (p : Fin m) ↦
      if h : (p : ℕ) = 0 then idx ⟨0, Nat.succ_pos _⟩ else j ⟨p.1 - 1, by omega⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun j₁ _ j₂ _ h ↦ funext fun s ↦ by
      have hs : (⟨s.1 + 1 - 1, by omega⟩ : Fin (m - 1)) = s := Fin.ext rfl
      simpa [Nat.succ_ne_zero, hs] using congrFun h ⟨s.1 + 1, by omega⟩)
    (fun jdx hjdx ↦ ⟨fun s ↦ jdx ⟨s.1 + 1, by omega⟩, Finset.mem_univ _, funext fun p ↦ by
      by_cases hp : (p : ℕ) = 0
      · have hp0 : p = ⟨0, hm0⟩ := Fin.ext hp
        subst hp0; exact (Finset.mem_filter.mp hjdx).2.symm
      · have hp' : (⟨p.1 - 1 + 1, by omega⟩ : Fin m) = p :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))
        simp [hp, hp']⟩)
    fun j _ ↦ ?_).symm
  refine congrArg (_ * ·) ?_
  refine (Finset.prod_bij (M := ℝ)
    (fun (s : Fin (m - 1)) _ ↦ (⟨s.1 + 1, by omega⟩ : Fin m))
    (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero s.1), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun k hk ↦ ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _,
      Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hk).1 (Fin.ext h : k = ⟨0, hm0⟩)))⟩)
    fun s _ ↦ ?_)
  have hs1 : (⟨1 + s.1 * (2 - 1) + (1 - 1), by omega⟩ : Fin ((m - 1) * (2 - 1) + 1)) =
      (⟨s.1 + 1, by omega⟩ : Fin m).cast hord := Fin.ext (by simp only [Fin.val_cast]; omega)
  have hs2 : (⟨s.1 + 1 - 1, by omega⟩ : Fin (m - 1)) = s := Fin.ext rfl
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_one, Nat.succ_ne_zero, hs1, hs2]

/-- Specialization `m = 2` of Shao's general product recovers left matrix-tensor multiplication
`P · 𝒜`. -/
theorem matrixToCubicTensor_shaoProd_eq_leftMatrixMul {k n : ℕ} (hk : 1 ≤ k)
    (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor k n ℝ) :
    shaoProd (by omega : 2 ≤ 2) hk (matrixToCubicTensor P) A =
      cast (by rw [show (2 - 1) * (k - 1) + 1 = k by omega])
        (CubicTensor.leftMatrixMul P A) := by
  have hk0 : 0 < k := Nat.zero_lt_one.trans_le hk
  have hord : k = (2 - 1) * (k - 1) + 1 := by omega
  refine ((cubicTensor_cast_eq_iff hord (CubicTensor.leftMatrixMul P A)
    (shaoProd (by omega : 2 ≤ 2) hk (matrixToCubicTensor P) A)).mpr ?_).symm
  intro idx
  simp only [shaoProd_apply, matrixToCubicTensor_apply, CubicTensor.leftMatrixMul_apply_of_pos hk0]
  let equivJ : (Fin (2 - 1) → Fin n) ≃ Fin n :=
    { toFun := fun j ↦ j ⟨0, by omega⟩
      invFun := fun l _ ↦ l
      left_inv := fun j ↦ funext fun s ↦ by
        have hs : s = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hs; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp equivJ.symm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [equivJ, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin (2 - 1))]
  · have hP : P (idx (Fin.cast hord ⟨0, hk0⟩)) l =
        P (if h : (0 : Fin 2).1 = 0 then idx ⟨0, Nat.succ_pos _⟩ else l)
          (if h : (1 : Fin 2).1 = 0 then idx ⟨0, Nat.succ_pos _⟩ else l) := by
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero]
      rfl
    rw [hP]
    refine congrArg (_ * A ·) (funext fun q ↦ ?_)
    by_cases hq : (q : ℕ) = 0
    · have hq0 : q = ⟨0, hk0⟩ := Fin.ext hq
      subst hq0; simp [Function.update_self]
    · have hqne : q ≠ ⟨0, hk0⟩ := fun h ↦ hq (by simp [h])
      have hqpos : 0 < q.1 := Nat.pos_of_ne_zero hq
      have hqidx : (⟨1 + 0 + (q.1 - 1), by omega⟩ : Fin ((2 - 1) * (k - 1) + 1)) =
          q.cast hord := Fin.ext (by simp only [Fin.val_cast]; omega)
      simp only [hq, ↓reduceDIte, Function.update_of_ne hqne, zero_mul, hqidx]
  · intro s _ hs
    exact absurd (Fin.ext (by omega)) hs
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### Principal subtensors, Section 2 kernel example, and Section 2 definitions/theorems -/

/-- **Definition 2.1 (Song–Qi 2015)**: the principal subtensor `𝒜_r^J` determined by a subset
`J ⊆ Fin n` of cardinality `|J| = r`. -/
def principalSubtensorByFinset {m n r : ℕ} (A : CubicTensor m n ℝ)
    (J : Finset (Fin n)) (hJ : J.card = r) : CubicTensor m r ℝ :=
  A.principalSubtensor (J.orderEmbOfFin hJ)

theorem principalSubtensorByFinset_def {m n r : ℕ} (A : CubicTensor m n ℝ)
    (J : Finset (Fin n)) (hJ : J.card = r) :
    principalSubtensorByFinset A J hJ = A.principalSubtensor (J.orderEmbOfFin hJ) :=
  rfl

@[simp, grind =]
theorem principalSubtensorByFinset_apply {m n r : ℕ} (A : CubicTensor m n ℝ)
    (J : Finset (Fin n)) (hJ : J.card = r) (idx : Fin m → Fin r) :
    principalSubtensorByFinset A J hJ idx = A (fun k ↦ J.orderEmbOfFin hJ (idx k)) :=
  rfl

/-- Every `principalSubtensorByFinset` is a `CubicTensor.IsPrincipalSubtensor`. -/
theorem isPrincipalSubtensor_principalSubtensorByFinset {m n r : ℕ} (A : CubicTensor m n ℝ)
    (J : Finset (Fin n)) (hJ : J.card = r) :
    (principalSubtensorByFinset A J hJ).IsPrincipalSubtensor A :=
  ⟨(J.orderEmbOfFin hJ).toEmbedding, rfl⟩

/-- The `3`-order `2`-dimensional tensor from Section 2 illustrating `ker 𝒜`:
`a_{111} = 1`, `a_{122} = -1`, `a_{211} = -1`, `a_{222} = 1`, and `0` elsewhere. -/
def sec2KernelTensor : CubicTensor 3 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1
    else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 then -1
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 then -1
    else if idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 1 then 1
    else 0

/-- Contraction formula `𝒜 x² = (x₁² - x₂², -x₁² + x₂²)ᵀ` for `sec2KernelTensor`. -/
theorem vecContract_sec2KernelTensor (x : Fin 2 → ℝ) :
    sec2KernelTensor.vecContract x = ![x 0 ^ 2 - x 1 ^ 2, - x 0 ^ 2 + x 1 ^ 2] := by
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun idx ↦ (idx 0, idx 1, idx 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have herase : (Finset.univ.erase (⟨0, by omega⟩ : Fin 3)) = {1, 2} := by decide
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), ← Equiv.sum_comp e.symm]
  simp_rw [Fintype.sum_prod_type, herase]
  fin_cases i <;>
  · simp [e, sec2KernelTensor, Fin.sum_univ_two]
    ring

/-- Kernel characterization `ker 𝒜 = { (x₁, x₂) ∈ ℝ² : |x₁| = |x₂| }` for `sec2KernelTensor`. -/
theorem mem_kerVecContract_sec2KernelTensor_iff (x : Fin 2 → ℝ) :
    x ∈ sec2KernelTensor.kerVecContract ↔ |x 0| = |x 1| := by
  rw [CubicTensor.mem_kerVecContract_iff, vecContract_sec2KernelTensor]
  constructor
  · intro h
    have h0 : x 0 ^ 2 - x 1 ^ 2 = 0 := congrFun h 0
    have hsq : |x 0| ^ 2 = |x 1| ^ 2 := by simpa [sq_abs] using sub_eq_zero.mp h0
    exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
  · intro habs
    have h0 : |x 0| ^ 2 = |x 1| ^ 2 := congrArg (· ^ 2) habs
    have hsq : x 0 ^ 2 = x 1 ^ 2 := by simpa [sq_abs] using h0
    ext i
    fin_cases i <;> simp [hsq]

/-- The solution set `SOL(q, M)` of `LCP(q, M)`. -/
def lcpSolutionSet {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  { z | Complementarity.IsLCPSolution M q z }

theorem lcpSolutionSet_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolutionSet M q = { z | Complementarity.IsLCPSolution M q z } :=
  rfl

@[simp, grind =]
theorem mem_lcpSolutionSet_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {q z : ι → ℝ} :
    z ∈ lcpSolutionSet M q ↔ Complementarity.IsLCPSolution M q z :=
  Iff.rfl

/-- **Definition 2.2 (Song–Yu 2016)**: `x` is a strictly feasible solution of `TCP(q, 𝒜)` if
`0 < x` and `0 < 𝒜 x^{m-1} + q`. -/
def IsStrictlyTCPFeasible {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, 0 < A.vecContract x i + q i)

theorem isStrictlyTCPFeasible_def {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    IsStrictlyTCPFeasible A q x ↔ (∀ i, 0 < x i) ∧ (∀ i, 0 < A.vecContract x i + q i) :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyTCPFeasible_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsStrictlyTCPFeasible A q x ↔ (∀ i, 0 < x i) ∧ (∀ i, 0 < A.vecContract x i + q i) :=
  Iff.rfl

/-- Strictly feasible points are feasible (`FEA(q, 𝒜)`). -/
theorem IsStrictlyTCPFeasible.mem_tcpFeasibleSet {m n : ℕ} {A : CubicTensor m n ℝ}
    {q x : Fin n → ℝ} (hx : IsStrictlyTCPFeasible A q x) :
    x ∈ A.tcpFeasibleSet q :=
  ⟨fun i ↦ (hx.1 i).le, fun i ↦ (hx.2 i).le⟩

/-- **Definition 2.3 (Song–Yu 2016)**: `TCP(q, 𝒜)` is solvable if `SOL(q, 𝒜)` is nonempty. -/
def IsTCPSolvable {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Prop :=
  (A.tcpSolutionSet q).Nonempty

theorem isTCPSolvable_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    IsTCPSolvable A q ↔ (A.tcpSolutionSet q).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem isTCPSolvable_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    IsTCPSolvable A q ↔ ∃ x : Fin n → ℝ, A.IsTCPSolution q x :=
  Iff.rfl

/-- **Theorem 2.1 (Shao–You 2016)**: for `2 ≤ m`, a tensor `𝒜 ∈ T_{m, n}` is row diagonal if and
only if `𝒜 = M(𝒜) · ℐ_m`. -/
theorem thm_2_1_rowDiagonal_iff_eq_leftMatrixMul_identity {m n : ℕ} (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) :
    A.IsRowDiagonal ↔ A = CubicTensor.leftMatrixMul A.majorizationMatrix
      (CubicTensor.identity m n) :=
  CubicTensor.isRowDiagonal_iff_eq_leftMatrixMul_identity hm A

/-- **Theorem 2.2 (Xu 1999)**: for `M ∈ ℝ^{n × n}`, the following are equivalent:
(a) `M` is a column competent matrix;
(b) for every `q ∈ ℝⁿ`, `LCP(q, M)` has finitely many `w`-solutions;
(c) for every `q ∈ ℝⁿ`, every `w`-solution of `LCP(q, M)` is locally `w`-unique. -/
theorem thm_2_2_xu_matrix_tfae {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    List.TFAE [
      M.IsColumnCompetent,
      ∀ q : Fin n → ℝ, (Complementarity.wSolutionSet M q).Finite,
      ∀ (q w : Fin n → ℝ), Complementarity.IsWSolution M q w →
        Complementarity.IsLocallyWUnique M q w
    ] :=
  Matrix.isColumnCompetent_tfae M

end Papers.arxiv_2204_03449
