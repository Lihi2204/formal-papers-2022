module

public import Papers.arxiv_2206_02330.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Explicit Block-Size-Two Linear MSRD Codes

This module formalizes Section 2 of Hao Chen, *Linear MSRD Codes with Various Matrix Sizes and
Unrestricted Lengths* (`arXiv:2206.02330v3`), explicitly constructing $\mathbb{F}_q$-linear MSRD
codes with block size $t = 2$ and matrix sizes $n_1 \times n_1, n_2 \times n_2$ satisfying
$n_1 \ge n_2^2$ over an arbitrary finite field $\mathbb{F}_q$ for every given minimum sum-rank
distance $1 \le d_{sr} \le n_1 + n_2$.

Following the two-case proof in Section 2 (lines 61--70):
1. **First case ($1 \le d_{sr} \le n_1$, including the boundary $d_{sr} = n_1$)**:
   - When $d_{sr} = 1$, the Singleton dimension bound is $n_1^2 + n_2^2$ and the full ambient space
     `⊤` is MSRD.
   - When $2 \le d_{sr} \le n_1$, we combine a first part of dimension $n_1(n_1 - d_{sr} + 1)$
     consisting of $(a_0 x + \cdots + a_{n_1 - d_{sr}} x^{q^{n_1 - d_{sr}}}, 0)$ with a second
     part of dimension $n_2^2$ decomposing $\mathbb{F}_{q^{n_1}} \cdot x^{q^{n_1 - d_{sr} + 1}}$
     into $n_2$ subspaces $V_i \cong \mathbb{F}_{q^{n_2}}$ coupled to $b_i x^{q^i}$
     ($0 \le i \le n_2 - 1$).
2. **Second case ($d_{sr} = n_1 + d_1$ with $1 \le d_1 \le n_2$, i.e. $d_{sr} = n_1 + \delta + 1$
   with $0 \le \delta \le n_2 - 1$)**:
   - Decomposes $\mathbb{F}_{q^{n_1}} \cdot x^{q^0}$ into $n_2 - d_1 + 1 \le n_2$ subspaces
     $V_r \cong \mathbb{F}_{q^{n_2}}$ coupled to $b_r x^{q^r}$ ($0 \le r \le n_2 - d_1$) in
     block $1$, achieving dimension $n_2(n_2 - d_1 + 1)$ and exact minimum sum-rank distance
     $n_1 + d_1$.

## Main declarations

* `Papers.arxiv_2206_02330.blockTwoSize`: the two-block size profile `Fin 2 → ℕ` sending
  `0 ↦ n₁` and `1 ↦ n₂`.
* `Papers.arxiv_2206_02330.blockTwoCaseOneMap`,
  `Papers.arxiv_2206_02330.blockTwoCaseOneMap_injective`,
  `Papers.arxiv_2206_02330.le_sumRankWeight_blockTwoCaseOneMap`: Case 1 encoding map,
  injectivity, and minimum weight bound.
* `Papers.arxiv_2206_02330.blockTwoCaseTwoMap`,
  `Papers.arxiv_2206_02330.blockTwoCaseTwoMap_injective`,
  `Papers.arxiv_2206_02330.le_sumRankWeight_blockTwoCaseTwoMap`: Case 2 encoding map,
  injectivity, and minimum weight bound.
* `Papers.arxiv_2206_02330.blockTwoCode`, `Papers.arxiv_2206_02330.finrank_blockTwoCode`,
  `Papers.arxiv_2206_02330.minSumRankDist_blockTwoCode`,
  `Papers.arxiv_2206_02330.isMSRD_blockTwoCode`: Theorem 2.1 proving exact dimension, exact
  minimum sum-rank distance $d_{sr}$, and the `SumRankMetric.IsMSRD` property.

## Source correspondence

* `main.tex`: Section 2, Theorem 2.1 (lines 61--70). Theorem 2.1 holds verbatim as stated; in the
  proof text, line 65 writes $i = 1, \ldots, n_2$ for the $0$-indexed exponents
  $0 \le i \le n_2 - 1$ used in line 68's $b_j x^{q^{j-1}}$, and line 68 writes
  $0 \le d \le n_2 - 1$ in $d_{sr} = n_1 + d$ where $1 \le d \le n_2$ corresponds to
  $d = \delta + 1$ in Section 1 line 44 while $d_{sr} = n_1$ is covered by Case 1.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2206_02330

/-- Block-size-two dimension profile `Fin.cases n₁ (fun _ ↦ n₂)` on `Fin 2`. -/
@[expose] def blockTwoSize (n₁ n₂ : ℕ) : Fin 2 → ℕ :=
  Fin.cases n₁ (fun _ ↦ n₂)

@[simp]
theorem blockTwoSize_zero (n₁ n₂ : ℕ) : blockTwoSize n₁ n₂ 0 = n₁ := rfl

@[simp]
theorem blockTwoSize_one (n₁ n₂ : ℕ) : blockTwoSize n₁ n₂ 1 = n₂ := rfl

/-- Sum of block sizes `∑ i : Fin 2, blockTwoSize n₁ n₂ i = n₁ + n₂`. -/
theorem sum_blockTwoSize (n₁ n₂ : ℕ) :
    ∑ i : Fin 2, blockTwoSize n₁ n₂ i = n₁ + n₂ := by
  rw [Fin.sum_univ_two, blockTwoSize_zero, blockTwoSize_one]

/-- Constructs a two-block matrix tuple in
`∀ i : Fin 2, Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) R` from a pair of
`n₁ × n₁` and `n₂ × n₂` matrices. -/
@[expose] def mkBlockTwo {R : Type*} (n₁ n₂ : ℕ)
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    ∀ i : Fin 2, Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) R :=
  Fin.cases A (fun _ ↦ B)

@[simp]
theorem mkBlockTwo_zero {R : Type*} (n₁ n₂ : ℕ)
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    mkBlockTwo n₁ n₂ A B 0 = A := rfl

@[simp]
theorem mkBlockTwo_one {R : Type*} (n₁ n₂ : ℕ)
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    mkBlockTwo n₁ n₂ A B 1 = B := rfl

/-- Bundled $F$-linear equivalence between
`Matrix (Fin n₁) (Fin n₁) F × Matrix (Fin n₂) (Fin n₂) F` and the `Fin 2` sum-rank ambient space. -/
def mkBlockTwoLinearEquiv (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    (Matrix (Fin n₁) (Fin n₁) F × Matrix (Fin n₂) (Fin n₂) F) ≃ₗ[F]
      (∀ i : Fin 2, Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) F) where
  toFun p := mkBlockTwo n₁ n₂ p.1 p.2
  invFun x := (x 0, x 1)
  left_inv p := by cases p; rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' c p := by
    funext i
    fin_cases i <;> rfl

@[simp]
theorem mkBlockTwoLinearEquiv_apply (F : Type*) [Semiring F] (n₁ n₂ : ℕ)
    (p : Matrix (Fin n₁) (Fin n₁) F × Matrix (Fin n₂) (Fin n₂) F) :
    mkBlockTwoLinearEquiv F n₁ n₂ p = mkBlockTwo n₁ n₂ p.1 p.2 := by rfl

@[simp]
theorem sumRankWeight_mkBlockTwo {R : Type*} [CommSemiring R] (n₁ n₂ : ℕ)
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    SumRankMetric.sumRankWeight (mkBlockTwo n₁ n₂ A B) = A.rank + B.rank := by
  rw [SumRankMetric.sumRankWeight_def, Fin.sum_univ_two]
  rfl

section CaseOne

/-- Coefficient map for block `0` in Case 1 of Theorem 2.1 (`2 ≤ d ≤ n₁`): places `a` on
`x^{q^0}, ..., x^{q^{n₁ - d}}` and embeds `b : Fin n₂ → extField F n₂` into the `x^{q^{n₁ - d + 1}}`
coefficient via `subspaceSliceMap`. -/
noncomputable def blockTwoCaseOneCoeff (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁) :
    ((Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂)) →ₗ[F]
      (Fin n₁ → extField F n₁) :=
  let hsum : ∑ _s : Fin n₂, n₂ ≤ n₁ := by
    simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq] using hn
  let slice := subspaceSliceMap F n₁ (fun _ : Fin n₂ ↦ n₂) hsum
  { toFun := fun p r ↦
      if hr : r.1 < n₁ - d + 1 then p.1 ⟨r.1, hr⟩
      else if r.1 = n₁ - d + 1 then slice p.2
      else 0
    map_add' := fun p q ↦ by
      ext r
      dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      split_ifs with hr heq
      · rfl
      · exact map_add slice p.2 q.2
      · simp
    map_smul' := fun c p ↦ by
      ext r
      dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      split_ifs with hr heq
      · rfl
      · exact map_smul slice c p.2
      · simp }

@[simp]
theorem blockTwoCaseOneCoeff_apply_lt (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (p : (Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂))
    {r : Fin n₁} (hr : r.1 < n₁ - d + 1) :
    blockTwoCaseOneCoeff F hn p r = p.1 ⟨r.1, hr⟩ := by
  unfold blockTwoCaseOneCoeff
  exact dite_eq_left hr

@[simp]
theorem blockTwoCaseOneCoeff_apply_eq (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (p : (Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂))
    {r : Fin n₁} (heq : r.1 = n₁ - d + 1) :
    blockTwoCaseOneCoeff F hn p r =
      subspaceSliceMap F n₁ (fun _ : Fin n₂ ↦ n₂)
        (by simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq] using hn) p.2 := by
  unfold blockTwoCaseOneCoeff
  have hnot : ¬ r.1 < n₁ - d + 1 := by omega
  change (if hr : r.1 < n₁ - d + 1 then p.1 ⟨r.1, hr⟩
    else if r.1 = n₁ - d + 1 then _ else 0) = _
  rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_left heq]

@[simp]
theorem blockTwoCaseOneCoeff_apply_gt (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (p : (Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂))
    {r : Fin n₁} (hgt : n₁ - d + 2 ≤ r.1) :
    blockTwoCaseOneCoeff F hn p r = 0 := by
  unfold blockTwoCaseOneCoeff
  have hnot : ¬ r.1 < n₁ - d + 1 := by omega
  have hne : r.1 ≠ n₁ - d + 1 := by omega
  change (if hr : r.1 < n₁ - d + 1 then p.1 ⟨r.1, hr⟩
    else if r.1 = n₁ - d + 1 then _ else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_right hne]

/-- Encoding map for Case 1 of Theorem 2.1 (`2 ≤ d ≤ n₁`): maps `(a, b)` to
`mkBlockTwo n₁ n₂ (qPolyMatrix F n₁ (blockTwoCaseOneCoeff F hn (a, b))) (qPolyMatrix F n₂ b)`. -/
noncomputable def blockTwoCaseOneMap (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁) :
    ((Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂)) →ₗ[F]
      (∀ i : Fin 2, Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) F) :=
  (mkBlockTwoLinearEquiv F n₁ n₂).toLinearMap.comp
    (((qPolyMatrixLinearMap F n₁).comp (blockTwoCaseOneCoeff F (d := d) hn)).prod
      ((qPolyMatrixLinearMap F n₂).comp (LinearMap.snd F _ _)))

@[simp]
theorem blockTwoCaseOneMap_apply (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (p : (Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂)) :
    blockTwoCaseOneMap F (d := d) hn p =
      mkBlockTwo n₁ n₂
        (qPolyMatrix F n₁ (blockTwoCaseOneCoeff F hn p))
        (qPolyMatrix F n₂ p.2) := by
  simp [blockTwoCaseOneMap]

/-- Injectivity of `blockTwoCaseOneMap` for `2 ≤ d ≤ n₁`. -/
theorem blockTwoCaseOneMap_injective (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁) (hd2 : 2 ≤ d) (hdn : d ≤ n₁) :
    Function.Injective (blockTwoCaseOneMap F (d := d) hn) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have h0 := congr_fun hab 0
  rw [blockTwoCaseOneMap_apply, mkBlockTwo_zero] at h0
  have hf0 : blockTwoCaseOneCoeff F (d := d) hn (a, b) = 0 :=
    (qPolyMatrix_eq_zero_iff F n₁).mp h0
  have h1 := congr_fun hab 1
  rw [blockTwoCaseOneMap_apply, mkBlockTwo_one] at h1
  have hb0 : b = 0 := (qPolyMatrix_eq_zero_iff F n₂).mp h1
  have ha0 : a = 0 := by
    ext r
    have hr_lt : r.1 < n₁ := by omega
    have hval := congr_fun hf0 ⟨r.1, hr_lt⟩
    rw [blockTwoCaseOneCoeff_apply_lt F hn (a, b) (r := ⟨r.1, hr_lt⟩) r.2] at hval
    exact hval
  exact Prod.ext ha0 hb0

/-- Nonzero codewords in the image of `blockTwoCaseOneMap` (`2 ≤ d ≤ n₁`) have sum-rank weight at
least `d`. -/
theorem le_sumRankWeight_blockTwoCaseOneMap (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁) (hd2 : 2 ≤ d) (hdn : d ≤ n₁)
    {p : (Fin (n₁ - d + 1) → extField F n₁) × (Fin n₂ → extField F n₂)} (hp : p ≠ 0) :
    d ≤ SumRankMetric.sumRankWeight (blockTwoCaseOneMap F (d := d) hn p) := by
  rcases p with ⟨a, b⟩
  rw [blockTwoCaseOneMap_apply, sumRankWeight_mkBlockTwo]
  by_cases hb : b = 0
  · have ha_ne : a ≠ 0 := fun ha ↦ hp (Prod.ext ha hb)
    have hf0_ne : blockTwoCaseOneCoeff F (d := d) hn (a, b) ≠ 0 := by
      obtain ⟨r, hr⟩ := Function.ne_iff.mp ha_ne
      intro h0
      apply hr
      have hr_lt : r.1 < n₁ := by omega
      have hval := congr_fun h0 ⟨r.1, hr_lt⟩
      rw [blockTwoCaseOneCoeff_apply_lt F hn (a, b) (r := ⟨r.1, hr_lt⟩) r.2] at hval
      exact hval
    have hsupp : ∀ r : Fin n₁, n₁ - d + 1 ≤ r.1 →
        blockTwoCaseOneCoeff F (d := d) hn (a, b) r = 0 := by
      intro r hr
      by_cases heq : r.1 = n₁ - d + 1
      · rw [blockTwoCaseOneCoeff_apply_eq F hn (a, b) heq]
        simp [hb]
      · exact blockTwoCaseOneCoeff_apply_gt F hn (a, b) (by omega)
    have hrankA := le_rank_qPolyMatrix_of_support_subset
      (κ := n₁ - d + 1) (by omega) (by omega) hf0_ne hsupp
    have harith : d ≤ n₁ - (n₁ - d + 1) + 1 := by omega
    exact harith.trans (hrankA.trans (Nat.le_add_right _ _))
  · have hsum : ∑ _s : Fin n₂, n₂ ≤ n₁ := by
      simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq] using hn
    have hslice_ne : subspaceSliceMap F n₁ (fun _ : Fin n₂ ↦ n₂) hsum b ≠ 0 :=
      (subspaceSliceMap_eq_zero_iff F n₁ (fun _ : Fin n₂ ↦ n₂) hsum).not.mpr hb
    have hf0_ne : blockTwoCaseOneCoeff F (d := d) hn (a, b) ≠ 0 := by
      intro h0
      apply hslice_ne
      have hv_lt : n₁ - d + 1 < n₁ := by omega
      have hval := congr_fun h0 ⟨n₁ - d + 1, hv_lt⟩
      rw [blockTwoCaseOneCoeff_apply_eq F hn (a, b) (r := ⟨n₁ - d + 1, hv_lt⟩) rfl] at hval
      exact hval
    have hsupp : ∀ r : Fin n₁, n₁ - d + 2 ≤ r.1 →
        blockTwoCaseOneCoeff F (d := d) hn (a, b) r = 0 :=
      fun r hr ↦ blockTwoCaseOneCoeff_apply_gt F hn (a, b) hr
    have hrankA := le_rank_qPolyMatrix_of_support_subset
      (κ := n₁ - d + 2) (by omega) (by omega) hf0_ne hsupp
    have hB_ne : qPolyMatrix F n₂ b ≠ 0 := (qPolyMatrix_eq_zero_iff F n₂).not.mpr hb
    have hrankB : 1 ≤ (qPolyMatrix F n₂ b).rank := by
      have h0 : (qPolyMatrix F n₂ b).rank ≠ 0 := by
        intro hr0
        have hwt : SumRankMetric.sumRankWeight
            (fun _ : Fin 1 ↦ qPolyMatrix F n₂ b) = 0 := by
          simp [SumRankMetric.sumRankWeight_def, hr0]
        have hzero := (SumRankMetric.sumRankWeight_eq_zero_iff _).mp hwt
        exact hB_ne (congr_fun hzero 0)
      omega
    have harith : d ≤ (n₁ - (n₁ - d + 2) + 1) + 1 := by omega
    exact harith.trans (Nat.add_le_add hrankA hrankB)

end CaseOne

section CaseTwo

/-- Truncated degree-`< (n₂ - d₁ + 1)` coefficient embedding for block `1` in Case 2 of
Theorem 2.1. -/
noncomputable def blockTwoCaseTwoCoeff1 (F : Type*) [Field F] [Fintype F]
    (n₂ d₁ : ℕ) [NeZero n₂] :
    (Fin (n₂ - d₁ + 1) → extField F n₂) →ₗ[F] (Fin n₂ → extField F n₂) where
  toFun b r := if hr : r.1 < n₂ - d₁ + 1 then b ⟨r.1, hr⟩ else 0
  map_add' u v := by
    ext r
    dsimp only [Pi.add_apply]
    split_ifs with hr
    · rfl
    · simp
  map_smul' c u := by
    ext r
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hr
    · rfl
    · simp

@[simp]
theorem blockTwoCaseTwoCoeff1_apply_lt (F : Type*) [Field F] [Fintype F] (n₂ d₁ : ℕ) [NeZero n₂]
    (b : Fin (n₂ - d₁ + 1) → extField F n₂) {r : Fin n₂} (hr : r.1 < n₂ - d₁ + 1) :
    blockTwoCaseTwoCoeff1 F n₂ d₁ b r = b ⟨r.1, hr⟩ :=
  dite_eq_left hr

@[simp]
theorem blockTwoCaseTwoCoeff1_apply_ge (F : Type*) [Field F] [Fintype F] (n₂ d₁ : ℕ) [NeZero n₂]
    (b : Fin (n₂ - d₁ + 1) → extField F n₂) {r : Fin n₂} (hr : n₂ - d₁ + 1 ≤ r.1) :
    blockTwoCaseTwoCoeff1 F n₂ d₁ b r = 0 := by
  have hnot : ¬ r.1 < n₂ - d₁ + 1 := by omega
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Encoding map for Case 2 of Theorem 2.1 when `d = n₁ + d₁` with `1 ≤ d₁ ≤ n₂`. -/
noncomputable def blockTwoCaseTwoMap (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d₁ : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n₂) :
    (Fin (n₂ - d₁ + 1) → extField F n₂) →ₗ[F]
      (∀ i : Fin 2, Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) F) :=
  let hsum : ∑ _s : Fin (n₂ - d₁ + 1), n₂ ≤ n₁ := by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hmul : (n₂ - d₁ + 1) * n₂ ≤ n₂ * n₂ := Nat.mul_le_mul_right n₂ (by omega)
    nlinarith
  let slice := subspaceSliceMap F n₁ (fun _ : Fin (n₂ - d₁ + 1) ↦ n₂) hsum
  let coeff0 : (Fin (n₂ - d₁ + 1) → extField F n₂) →ₗ[F] (Fin n₁ → extField F n₁) :=
    (LinearMap.single (R := F) (φ := fun _ : Fin n₁ ↦ extField F n₁)
      (⟨0, NeZero.pos n₁⟩ : Fin n₁)).comp slice
  (mkBlockTwoLinearEquiv F n₁ n₂).toLinearMap.comp
    (((qPolyMatrixLinearMap F n₁).comp coeff0).prod
      ((qPolyMatrixLinearMap F n₂).comp (blockTwoCaseTwoCoeff1 F n₂ d₁)))

@[simp]
theorem blockTwoCaseTwoMap_apply (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d₁ : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n₂) (b : Fin (n₂ - d₁ + 1) → extField F n₂) :
    blockTwoCaseTwoMap F hn hd₁1 hd₁n b =
      mkBlockTwo n₁ n₂
        (qPolyMatrix F n₁ (Pi.single ⟨0, NeZero.pos n₁⟩
          (subspaceSliceMap F n₁ (fun _ : Fin (n₂ - d₁ + 1) ↦ n₂)
            (by
              simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
              have : (n₂ - d₁ + 1) * n₂ ≤ n₂ * n₂ := Nat.mul_le_mul_right n₂ (by omega)
              nlinarith) b)))
        (qPolyMatrix F n₂ (blockTwoCaseTwoCoeff1 F n₂ d₁ b)) := by
  simp [blockTwoCaseTwoMap]

/-- Injectivity of `blockTwoCaseTwoMap`. -/
theorem blockTwoCaseTwoMap_injective (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d₁ : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n₂) :
    Function.Injective (blockTwoCaseTwoMap F hn hd₁1 hd₁n) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have h1 := congr_fun hb 1
  rw [blockTwoCaseTwoMap_apply, mkBlockTwo_one] at h1
  have hf1 := (qPolyMatrix_eq_zero_iff F n₂).mp h1
  ext r
  have hr_lt : r.1 < n₂ := by omega
  have hval := congr_fun hf1 ⟨r.1, hr_lt⟩
  rw [blockTwoCaseTwoCoeff1_apply_lt F n₂ d₁ b (r := ⟨r.1, hr_lt⟩) r.2] at hval
  exact hval

/-- Every nonzero codeword in the image of `blockTwoCaseTwoMap` has sum-rank weight at least
`n₁ + d₁`. -/
theorem le_sumRankWeight_blockTwoCaseTwoMap (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d₁ : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd₁1 : 1 ≤ d₁) (hd₁n : d₁ ≤ n₂)
    {b : Fin (n₂ - d₁ + 1) → extField F n₂} (hb : b ≠ 0) :
    n₁ + d₁ ≤ SumRankMetric.sumRankWeight (blockTwoCaseTwoMap F hn hd₁1 hd₁n b) := by
  rw [blockTwoCaseTwoMap_apply, sumRankWeight_mkBlockTwo]
  have hsum : ∑ _s : Fin (n₂ - d₁ + 1), n₂ ≤ n₁ := by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have : (n₂ - d₁ + 1) * n₂ ≤ n₂ * n₂ := Nat.mul_le_mul_right n₂ (by omega)
    nlinarith
  have ha0 : subspaceSliceMap F n₁ (fun _ : Fin (n₂ - d₁ + 1) ↦ n₂) hsum b ≠ 0 :=
    (subspaceSliceMap_eq_zero_iff F n₁ (fun _ : Fin (n₂ - d₁ + 1) ↦ n₂) hsum).not.mpr hb
  have hrankA :
      (qPolyMatrix F n₁ (Pi.single (⟨0, NeZero.pos n₁⟩ : Fin n₁)
        (subspaceSliceMap F n₁ (fun _ : Fin (n₂ - d₁ + 1) ↦ n₂) hsum b))).rank = n₁ :=
    rank_qPolyMatrix_single_ne_zero ⟨0, NeZero.pos n₁⟩ ha0
  have hf1_ne : blockTwoCaseTwoCoeff1 F n₂ d₁ b ≠ 0 := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hb
    intro h0
    apply hr
    have hr_lt : r.1 < n₂ := by omega
    have hval := congr_fun h0 ⟨r.1, hr_lt⟩
    rw [blockTwoCaseTwoCoeff1_apply_lt F n₂ d₁ b (r := ⟨r.1, hr_lt⟩) r.2] at hval
    exact hval
  have hsupp1 : ∀ r : Fin n₂, n₂ - d₁ + 1 ≤ r.1 → blockTwoCaseTwoCoeff1 F n₂ d₁ b r = 0 :=
    fun r hr ↦ blockTwoCaseTwoCoeff1_apply_ge F n₂ d₁ b hr
  have hrankB := le_rank_qPolyMatrix_of_support_subset
    (κ := n₂ - d₁ + 1) (by omega) (by omega) hf1_ne hsupp1
  rw [hrankA]
  have harith : d₁ ≤ n₂ - (n₂ - d₁ + 1) + 1 := by omega
  exact Nat.add_le_add_left (harith.trans hrankB) n₁

end CaseTwo

section UnifiedTheorem21

/-- **Explicit block-size-two MSRD code** (`blockTwoCode F hn hdn`): for any finite field $F$,
positive integers $n_1 \ge n_2^2$, and prescribed minimum sum-rank distance
$1 \le d \le n_1 + n_2$, constructs the explicit $F$-linear MSRD code in
$\prod_{i < 2} M_{n_i \times n_i}(F)$ of Theorem 2.1. -/
noncomputable def blockTwoCode (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hdn : d ≤ n₁ + n₂) :
    Submodule F (∀ i : Fin 2,
      Matrix (Fin (blockTwoSize n₁ n₂ i)) (Fin (blockTwoSize n₁ n₂ i)) F) :=
  if d ≤ 1 then
    ⊤
  else if hle : d ≤ n₁ then
    LinearMap.range (blockTwoCaseOneMap F (d := d) hn)
  else
    LinearMap.range (blockTwoCaseTwoMap F hn (d₁ := d - n₁) (by omega) (by omega))

/-- Exact $F$-dimension of `blockTwoCode`. -/
theorem finrank_blockTwoCode (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd1 : 1 ≤ d) (hdn : d ≤ n₁ + n₂) :
    Module.finrank F (blockTwoCode F hn hdn) =
      if d ≤ n₁ then (n₁ - d + 1) * n₁ + n₂ * n₂
      else (n₂ - (d - n₁) + 1) * n₂ := by
  unfold blockTwoCode
  by_cases hd_le1 : d ≤ 1
  · have hd_eq1 : d = 1 := by omega
    subst hd_eq1
    have h1 : 1 ≤ n₁ := NeZero.pos n₁
    rw [ite_eq_left le_rfl, ite_eq_left h1, finrank_top, Module.finrank_pi_fintype,
      Fin.sum_univ_two, blockTwoSize_zero, blockTwoSize_one, Module.finrank_matrix,
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
      mul_one, mul_one]
    have hsub : n₁ - 1 + 1 = n₁ := by omega
    rw [hsub]
  · rw [ite_eq_right hd_le1]
    by_cases hle : d ≤ n₁
    · rw [dite_eq_left hle, ite_eq_left hle,
        LinearMap.finrank_range_of_inj (blockTwoCaseOneMap_injective F hn (by omega) hle),
        Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      simp [Finset.sum_const, smul_eq_mul]
    · rw [dite_eq_right_of_eq_false (eq_false hle), ite_eq_right hle,
        LinearMap.finrank_range_of_inj
          (blockTwoCaseTwoMap_injective F hn (d₁ := d - n₁) (by omega) (by omega)),
        Module.finrank_pi_fintype]
      simp [Finset.sum_const, smul_eq_mul]

/-- Exact cardinality of `blockTwoCode` over a finite field `F`. -/
theorem card_blockTwoCode (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd1 : 1 ≤ d) (hdn : d ≤ n₁ + n₂) :
    Nat.card (blockTwoCode F hn hdn) =
      Fintype.card F ^
        (if d ≤ n₁ then (n₁ - d + 1) * n₁ + n₂ * n₂ else (n₂ - (d - n₁) + 1) * n₂) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_blockTwoCode F hn hd1 hdn]

/-- `blockTwoCode` is always a nonzero $F$-linear code. -/
theorem blockTwoCode_ne_bot (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd1 : 1 ≤ d) (hdn : d ≤ n₁ + n₂) :
    blockTwoCode F hn hdn ≠ ⊥ := by
  have hn₂_pos : 0 < n₂ := NeZero.pos n₂
  intro hbot
  have hdim := finrank_blockTwoCode F hn hd1 hdn
  rw [hbot, finrank_bot] at hdim
  split_ifs at hdim with hle
  · have : 0 < n₂ * n₂ := Nat.mul_pos hn₂_pos hn₂_pos
    omega
  · have : 0 < (n₂ - (d - n₁) + 1) * n₂ := Nat.mul_pos (by omega) hn₂_pos
    omega

/-- **Exact minimum sum-rank distance of `blockTwoCode`** (Theorem 2.1): for every
$1 \le d \le n_1 + n_2$, `blockTwoCode F hn hdn` has minimum sum-rank distance equal to `d`. -/
theorem minSumRankDist_blockTwoCode (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd1 : 1 ≤ d) (hdn : d ≤ n₁ + n₂) :
    SumRankMetric.minSumRankDist
      (SetLike.coe (blockTwoCode F hn hdn)) = d := by
  have hne := blockTwoCode_ne_bot F hn hd1 hdn
  have hn₁_pos : 0 < n₁ := NeZero.pos n₁
  have hn₂_pos : 0 < n₂ := NeZero.pos n₂
  have hge : d ≤ SumRankMetric.minSumRankDist (SetLike.coe (blockTwoCode F hn hdn)) := by
    rw [SumRankMetric.le_minSumRankDist_iff_forall_ne_zero hne]
    intro x hx hx0
    unfold blockTwoCode at hx
    split_ifs at hx with hd_le1 hle
    · have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      have h0 : SumRankMetric.sumRankWeight x ≠ 0 := by
        rwa [ne_eq, SumRankMetric.sumRankWeight_eq_zero_iff]
      omega
    · rcases hx with ⟨p, rfl⟩
      have hp0 : p ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
      exact le_sumRankWeight_blockTwoCaseOneMap F hn (by omega) hle hp0
    · rcases hx with ⟨b, rfl⟩
      have hb0 : b ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
      have hwt := le_sumRankWeight_blockTwoCaseTwoMap F hn (d₁ := d - n₁) (by omega) (by omega) hb0
      omega
  apply le_antisymm _ hge
  by_contra hlt
  push Not at hlt
  by_cases hle : d ≤ n₁
  · by_cases hd_lt : d < n₁
    · have hsing := SumRankMetric.finrank_le_sumRankSingletonDim
        (blockTwoCode F hn hdn) (j := (0 : Fin 2)) (δ := d)
        (by rw [blockTwoSize_zero]; exact hd_lt)
        (by
          have hIio : (Finset.Iio (0 : Fin 2)) = ∅ := by ext i; simp
          rw [hIio, Finset.sum_empty, zero_add]
          omega)
      have hsingleton_val : SumRankMetric.sumRankSingletonDim
          (blockTwoSize n₁ n₂) (blockTwoSize n₁ n₂) 0 d = (n₁ - d) * n₁ + n₂ * n₂ := by
        rw [SumRankMetric.sumRankSingletonDim_eq_add _ _ 0 (by rw [blockTwoSize_zero]; omega)]
        have hIoi : (Finset.Ioi (0 : Fin 2)) = {1} := by ext i; fin_cases i <;> simp
        rw [hIoi, Finset.sum_singleton, blockTwoSize_zero, blockTwoSize_one]
      have hdim_code := finrank_blockTwoCode F hn hd1 hdn
      rw [ite_eq_left hle] at hdim_code
      rw [hsingleton_val, hdim_code] at hsing
      have : (n₁ - d + 1) * n₁ = (n₁ - d) * n₁ + n₁ := Nat.succ_mul (n₁ - d) n₁
      omega
    · have hd_eq : n₁ = d := by omega
      subst hd_eq
      have hsing := SumRankMetric.finrank_le_sumRankSingletonDim
        (blockTwoCode F hn hdn) (j := (1 : Fin 2)) (δ := 0)
        (by rw [blockTwoSize_one]; exact hn₂_pos)
        (by
          have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
          rw [hIio, Finset.sum_singleton, blockTwoSize_zero]
          omega)
      have hsingleton_val : SumRankMetric.sumRankSingletonDim
          (blockTwoSize n₁ n₂) (blockTwoSize n₁ n₂) 1 0 = n₂ * n₂ := by
        rw [SumRankMetric.sumRankSingletonDim_eq_add _ _ 1 (Nat.zero_le _)]
        have hIoi : (Finset.Ioi (1 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
        rw [hIoi, Finset.sum_empty, blockTwoSize_one, Nat.sub_zero, add_zero]
      have hdim_code := finrank_blockTwoCode F hn hd1 hdn
      rw [ite_eq_left le_rfl, Nat.sub_self, zero_add, one_mul] at hdim_code
      rw [hsingleton_val, hdim_code] at hsing
      omega
  · by_cases hd_top : d = n₁ + n₂
    · have hmax := SumRankMetric.minSumRankDist_le_sum_min_card hne
      have hsum_eq : ∑ i : Fin 2,
          min (Fintype.card (Fin (blockTwoSize n₁ n₂ i)))
            (Fintype.card (Fin (blockTwoSize n₁ n₂ i))) = n₁ + n₂ := by
        rw [Fin.sum_univ_two, blockTwoSize_zero, blockTwoSize_one]
        simp
      omega
    · have hδ_lt : d - n₁ < n₂ := by omega
      have hsing := SumRankMetric.finrank_le_sumRankSingletonDim
        (blockTwoCode F hn hdn) (j := (1 : Fin 2)) (δ := d - n₁)
        (by rw [blockTwoSize_one]; exact hδ_lt)
        (by
          have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
          rw [hIio, Finset.sum_singleton, blockTwoSize_zero]
          omega)
      have hsingleton_val : SumRankMetric.sumRankSingletonDim
          (blockTwoSize n₁ n₂) (blockTwoSize n₁ n₂) 1 (d - n₁) = (n₂ - (d - n₁)) * n₂ := by
        rw [SumRankMetric.sumRankSingletonDim_eq_add _ _ 1 (by rw [blockTwoSize_one]; omega)]
        have hIoi : (Finset.Ioi (1 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
        rw [hIoi, Finset.sum_empty, blockTwoSize_one, add_zero]
      have hdim_code := finrank_blockTwoCode F hn hd1 hdn
      rw [ite_eq_right hle] at hdim_code
      rw [hsingleton_val, hdim_code] at hsing
      have : (n₂ - (d - n₁) + 1) * n₂ = (n₂ - (d - n₁)) * n₂ + n₂ :=
        Nat.succ_mul (n₂ - (d - n₁)) n₂
      omega

/-- **Theorem 2.1 (Block-size-two explicit linear MSRD codes)**: for any finite field $F$,
positive integers $n_1, n_2$ satisfying $n_1 \ge n_2^2$, and any given minimum sum-rank distance
$1 \le d \le n_1 + n_2$, the explicitly constructed $F$-linear code
`blockTwoCode F hn hdn` is an MSRD code (`SumRankMetric.IsMSRD`) with minimum sum-rank
distance `d`. -/
theorem isMSRD_blockTwoCode (F : Type*) [Field F] [Fintype F]
    {n₁ n₂ d : ℕ} [NeZero n₁] [NeZero n₂] (hn : n₂ ^ 2 ≤ n₁)
    (hd1 : 1 ≤ d) (hdn : d ≤ n₁ + n₂) :
    SumRankMetric.IsMSRD (blockTwoSize n₁ n₂) (blockTwoSize n₁ n₂)
      (blockTwoCode F hn hdn) := by
  have hne := blockTwoCode_ne_bot F hn hd1 hdn
  have hdist := minSumRankDist_blockTwoCode F hn hd1 hdn
  have hdim_code := finrank_blockTwoCode F hn hd1 hdn
  by_cases hle : d ≤ n₁
  · refine SumRankMetric.isMSRD_of_decomp hne (j := 0) (δ := d - 1)
      (by rw [blockTwoSize_zero]; omega)
      (by
        have hIio : (Finset.Iio (0 : Fin 2)) = ∅ := by ext i; simp
        rw [hdist, hIio, Finset.sum_empty, zero_add]
        omega) ?_
    rw [ite_eq_left hle] at hdim_code
    rw [hdim_code,
      SumRankMetric.sumRankSingletonDim_eq_add _ _ 0 (by rw [blockTwoSize_zero]; omega)]
    have hIoi : (Finset.Ioi (0 : Fin 2)) = {1} := by ext i; fin_cases i <;> simp
    rw [hIoi, Finset.sum_singleton, blockTwoSize_zero, blockTwoSize_one]
    have hsub : n₁ - (d - 1) = n₁ - d + 1 := by omega
    rw [hsub]
  · refine SumRankMetric.isMSRD_of_decomp hne (j := 1) (δ := d - n₁ - 1)
      (by rw [blockTwoSize_one]; omega)
      (by
        have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
        rw [hdist, hIio, Finset.sum_singleton, blockTwoSize_zero]
        omega) ?_
    rw [ite_eq_right hle] at hdim_code
    rw [hdim_code,
      SumRankMetric.sumRankSingletonDim_eq_add _ _ 1 (by rw [blockTwoSize_one]; omega)]
    have hIoi : (Finset.Ioi (1 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
    rw [hIoi, Finset.sum_empty, blockTwoSize_one, add_zero]
    have hsub : n₂ - (d - n₁ - 1) = n₂ - (d - n₁) + 1 := by omega
    rw [hsub]

end UnifiedTheorem21

end Papers.arxiv_2206_02330

end
