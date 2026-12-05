module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.QuadSystems
public import PaperLib.RingTheory.DifferenceRing.PseudoConjugacy

/-!
# Recursion Operators and Formal Series Inverses for Quad Systems

This module formalizes the recursion-operator framework of Section 3 of Louis Brady and Pavlos
Xenitidis, *"Systems of difference equations, symmetries and integrability conditions"*
(`arXiv:2209.00524v1`):

- **Linearized operators and recursion operator theorem**: defines the linearized operators
  $\mathcal{A} = \mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S}$ and
  $\mathcal{B} = \mathrm{Q}_{(0,1)} + \mathrm{Q}_{(1,1)}\mathcal{S}$ in both `LaurentDiffOp` and
  `TaylorDiffOp`, proves that any pseudo-difference operator $\mathfrak{R}$ satisfying
  $\mathcal{T}(\mathfrak{R}) = \mathcal{B}^{-1} \circ \mathcal{A} \circ \mathfrak{R} \circ
  \mathcal{A}^{-1} \circ \mathcal{B}$ maps solutions of the linearized determining equation
  $\mathcal{A}(\boldsymbol{F}) + \mathcal{B}(\mathcal{T}(\boldsymbol{F})) = \boldsymbol{0}$
  to solutions (Theorem 1), and proves preservation of the conjugacy relation under integer
  powers $\mathfrak{R}^\ell$ (Remark 2).
- **Formal Laurent and Taylor inverses**: instantiates the bilateral inverses of
  $\mathcal{S} - \mathrm{I}$, $\mathcal{A}$, and $\mathcal{B}$, as well as the leading product
  coefficients $\mathrm{B}_0, \mathrm{B}_1, \mathrm{A}_0, \mathrm{A}_1$ and
  $\mathrm{G}_0, \mathrm{G}_1, \mathrm{F}_0, \mathrm{F}_1$ used in
  `IntegrabilityConditions.lean`.

## Main declarations

- `quadJacobianMat`, `quadOpALaurent`, `quadOpBLaurent`, `quadOpATaylor`, `quadOpBTaylor`
- `evalLinearOp`, `linearized_determining_eq_iff_evalLinearOp`
- `evalLaurent`, `evalTaylor`, `recursion_op_maps_symmetries_laurent`,
  `recursion_op_maps_symmetries_taylor`, `recursion_op_pow_conjugacy_laurent`,
  `recursion_op_pow_conjugacy_taylor`
- `laurent_shift_sub_one_inv`, `taylor_shift_sub_one_inv`,
  `quadOpALaurent_inv_coeffs`, `quadOpATaylor_inv_coeffs`,
  `laurent_invA_mul_B_coeffs`, `laurent_invB_mul_A_coeffs`,
  `taylor_invA_mul_B_coeffs`, `taylor_invB_mul_A_coeffs`

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 3, Theorem 1 and Remark 2
  - Formal inverse expansions and leading product
    coefficients (`\mathrm{B}_0, \mathrm{B}_1, \mathrm{A}_0, \mathrm{A}_1, \mathrm{G}_0,
    \mathrm{G}_1, \mathrm{F}_0, \mathrm{F}_1`) used in Section 3.1

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

open DifferenceRing

section LinearizedQuadOperators

/-- Matrix of `(p, q)`-Jacobian entries of `Q` evaluated along a lattice field `u`, viewed as a
`k × k` matrix over `ℤ × ℤ → ℝ`. -/
noncomputable def quadJacobianMat {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (u : ℤ × ℤ → Fin k → ℝ) (p q : Fin 2) :
    Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ quadJacobian Q (quadSlice u nm.1 nm.2) p q a b

@[simp, grind =]
theorem quadJacobianMat_apply {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (u : ℤ × ℤ → Fin k → ℝ) (p q : Fin 2) (a b : Fin k) (n m : ℤ) :
    quadJacobianMat Q u p q a b (n, m) = quadJacobian Q (quadSlice u n m) p q a b := rfl

/-- Linearized horizontal operator $\mathcal{A} = \mathrm{Q}_{(0,0)} +
\mathrm{Q}_{(1,0)}\mathcal{S}$ in `LaurentDiffOp`. -/
noncomputable def quadOpALaurent {k : ℕ}
    (Q00 Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  LaurentDiffOp.C Q00 + LaurentDiffOp.C Q10 * LaurentDiffOp.shift

theorem quadOpALaurent_def {k : ℕ}
    (Q00 Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    quadOpALaurent Q00 Q10 = LaurentDiffOp.C Q00 + LaurentDiffOp.C Q10 * LaurentDiffOp.shift := rfl

/-- Linearized vertical-coupled operator $\mathcal{B} = \mathrm{Q}_{(0,1)} +
\mathrm{Q}_{(1,1)}\mathcal{S}$ in `LaurentDiffOp`. -/
noncomputable def quadOpBLaurent {k : ℕ}
    (Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  LaurentDiffOp.C Q01 + LaurentDiffOp.C Q11 * LaurentDiffOp.shift

theorem quadOpBLaurent_def {k : ℕ}
    (Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    quadOpBLaurent Q01 Q11 = LaurentDiffOp.C Q01 + LaurentDiffOp.C Q11 * LaurentDiffOp.shift := rfl

/-- Linearized operator $\mathcal{A} = \mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S}$
(defaulting to `LaurentDiffOp`). -/
noncomputable abbrev quadOpA {k : ℕ}
    (Q00 Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  quadOpALaurent Q00 Q10

/-- Linearized operator $\mathcal{B} = \mathrm{Q}_{(0,1)} + \mathrm{Q}_{(1,1)}\mathcal{S}$
(defaulting to `LaurentDiffOp`). -/
noncomputable abbrev quadOpB {k : ℕ}
    (Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  quadOpBLaurent Q01 Q11

/-- Linearized horizontal operator $\mathcal{A} = \mathrm{Q}_{(0,0)} +
\mathrm{Q}_{(1,0)}\mathcal{S}$ in `TaylorDiffOp`. -/
noncomputable def quadOpATaylor {k : ℕ}
    (Q00 Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  TaylorDiffOp.C Q00 + TaylorDiffOp.C Q10 * TaylorDiffOp.shift

theorem quadOpATaylor_def {k : ℕ}
    (Q00 Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    quadOpATaylor Q00 Q10 = TaylorDiffOp.C Q00 + TaylorDiffOp.C Q10 * TaylorDiffOp.shift := rfl

/-- Linearized vertical-coupled operator $\mathcal{B} = \mathrm{Q}_{(0,1)} +
\mathrm{Q}_{(1,1)}\mathcal{S}$ in `TaylorDiffOp`. -/
noncomputable def quadOpBTaylor {k : ℕ}
    (Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k) :=
  TaylorDiffOp.C Q01 + TaylorDiffOp.C Q11 * TaylorDiffOp.shift

theorem quadOpBTaylor_def {k : ℕ}
    (Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    quadOpBTaylor Q01 Q11 = TaylorDiffOp.C Q01 + TaylorDiffOp.C Q11 * TaylorDiffOp.shift := rfl

/-- A lattice vector field `F : ℤ × ℤ → Fin k → ℝ` is left-bounded in `n` if `F (n, m) = 0` for
all sufficiently negative `n`. -/
def IsLeftBoundedInN {k : ℕ} (F : ℤ × ℤ → Fin k → ℝ) : Prop :=
  ∃ n₀ : ℤ, ∀ n < n₀, ∀ m : ℤ, F (n, m) = 0

/-- A lattice vector field `F : ℤ × ℤ → Fin k → ℝ` is right-bounded in `n` if `F (n, m) = 0` for
all sufficiently positive `n`. -/
def IsRightBoundedInN {k : ℕ} (F : ℤ × ℤ → Fin k → ℝ) : Prop :=
  ∃ n₀ : ℤ, ∀ n > n₀, ∀ m : ℤ, F (n, m) = 0

lemma IsLeftBoundedInN.vecShiftT {k : ℕ} {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    IsLeftBoundedInN (vecShift 0 1 F) := by
  rcases hF with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn m ↦ by rw [vecShift_apply, add_zero]; exact hn₀ n hn (m + 1)⟩

lemma IsRightBoundedInN.vecShiftT {k : ℕ} {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    IsRightBoundedInN (vecShift 0 1 F) := by
  rcases hF with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn m ↦ by rw [vecShift_apply, add_zero]; exact hn₀ n hn (m + 1)⟩

/-- Pointwise evaluation of a `k × k` matrix of lattice functions at `(n, m)`. -/
def evalMatAt {k : ℕ} (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (nm : ℤ × ℤ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ M a b nm

@[simp]
private lemma evalMatAt_zero {k : ℕ} (nm : ℤ × ℤ) :
    evalMatAt (0 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) nm = 0 := by ext a b; rfl

@[simp]
private lemma evalMatAt_one {k : ℕ} (nm : ℤ × ℤ) :
    evalMatAt (1 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) nm = 1 := by
  ext a b; by_cases h : a = b <;> simp [evalMatAt, Matrix.one_apply, h]

private lemma evalMatAt_mul {k : ℕ} (M N : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (nm : ℤ × ℤ) :
    evalMatAt (M * N) nm = evalMatAt M nm * evalMatAt N nm := by
  ext a b; simp [evalMatAt, Matrix.mul_apply]

private lemma evalMatAt_matShiftS_zpow {k : ℕ} (i : ℤ)
    (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (n m : ℤ) :
    evalMatAt (((matShiftS k) ^ i) M) (n, m) = evalMatAt M (n + i, m) := by
  ext a b
  have hpow : ∀ r : ℕ, ∀ A : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ), ∀ x y : ℤ,
      ((matShiftS k) ^ r) A a b (x, y) = A a b (x + r, y) := by
    intro r; induction r with
    | zero => intro A x y; simp
    | succ r ih =>
      intro A x y; rw [pow_succ']
      change matShiftS k (((matShiftS k) ^ r) A) a b (x, y) = _
      rw [matShiftS_apply, ih]; simp only [Nat.cast_add, Nat.cast_one]; congr 2; ring
  have hsymm : ∀ r : ℕ, ∀ A : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ), ∀ x y : ℤ,
      ((matShiftS k).symm ^ r) A a b (x, y) = A a b (x - r, y) := by
    intro r; induction r with
    | zero => intro A x y; simp
    | succ r ih =>
      intro A x y; rw [pow_succ']
      change (matShiftS k).symm (((matShiftS k).symm ^ r) A) a b (x, y) = _
      rw [matShiftS_symm_apply, ih]; simp only [Nat.cast_add, Nat.cast_one]; congr 2; ring
  cases i with
  | ofNat r => simpa [evalMatAt] using hpow r M n m
  | negSucc r =>
    rw [zpow_negSucc, ← inv_pow]
    change ((matShiftS k).symm ^ (r + 1)) M a b (n, m) = _
    rw [hsymm]
    simp only [evalMatAt, Matrix.of_apply, Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    rw [sub_eq_add_neg]

/-- Direct evaluation of a local linear difference operator $M_0 + M_1 \mathcal{S}$ on an
arbitrary lattice vector field `F`. -/
def evalLinearOp {k : ℕ}
    (M0 M1 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (F : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) : Fin k → ℝ :=
  (evalMatAt M0 nm).mulVec (F nm) + (evalMatAt M1 nm).mulVec (F (nm.1 + 1, nm.2))

/-- Equivalence of $\mathcal{A}(\boldsymbol{F}) + \mathcal{B}(\mathcal{T}(\boldsymbol{F})) = 0$
with the four-term linearized determining equation along a field `u`. -/
theorem linearized_determining_eq_iff_evalLinearOp {k : ℕ}
    (Q : QuadJet k → Fin k → ℝ) (u F : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    evalLinearOp (quadJacobianMat Q u 0 0) (quadJacobianMat Q u 1 0) F (n, m) +
        evalLinearOp (quadJacobianMat Q u 0 1) (quadJacobianMat Q u 1 1)
          (vecShift 0 1 F) (n, m) = 0 ↔
      (quadJacobian Q (quadSlice u n m) 0 0).mulVec (F (n, m)) +
        (quadJacobian Q (quadSlice u n m) 1 0).mulVec (F (n + 1, m)) +
        (quadJacobian Q (quadSlice u n m) 0 1).mulVec (F (n, m + 1)) +
        (quadJacobian Q (quadSlice u n m) 1 1).mulVec (F (n + 1, m + 1)) = 0 := by
  have h00 : evalMatAt (quadJacobianMat Q u 0 0) (n, m) = quadJacobian Q (quadSlice u n m) 0 0 :=
    rfl
  have h10 : evalMatAt (quadJacobianMat Q u 1 0) (n, m) = quadJacobian Q (quadSlice u n m) 1 0 :=
    rfl
  have h01 : evalMatAt (quadJacobianMat Q u 0 1) (n, m) = quadJacobian Q (quadSlice u n m) 0 1 :=
    rfl
  have h11 : evalMatAt (quadJacobianMat Q u 1 1) (n, m) = quadJacobian Q (quadSlice u n m) 1 1 :=
    rfl
  simp only [evalLinearOp, h00, h10, h01, h11, vecShift_apply, add_zero]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> simp at hi ⊢ <;> linarith

private lemma sum_Icc_mulVec_congr {k : ℕ}
    (c : ℤ → Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (F : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) {lo₁ hi₁ lo₂ hi₂ : ℤ}
    (hlo₁ : ∀ j < lo₁, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0)
    (hhi₁ : ∀ j > hi₁, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0)
    (hlo₂ : ∀ j < lo₂, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0)
    (hhi₂ : ∀ j > hi₂, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0) :
    ∑ j ∈ Finset.Icc lo₁ hi₁, (evalMatAt (c j) nm).mulVec (F (nm.1 + j, nm.2)) =
      ∑ j ∈ Finset.Icc lo₂ hi₂, (evalMatAt (c j) nm).mulVec (F (nm.1 + j, nm.2)) := by
  have hsub : ∀ lo hi : ℤ, min lo₁ lo₂ ≤ lo → hi ≤ max hi₁ hi₂ →
      (∀ j < lo, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0) →
      (∀ j > hi, c j = 0 ∨ ∀ m, F (nm.1 + j, m) = 0) →
      ∑ j ∈ Finset.Icc lo hi, (evalMatAt (c j) nm).mulVec (F (nm.1 + j, nm.2)) =
        ∑ j ∈ Finset.Icc (min lo₁ lo₂) (max hi₁ hi₂),
          (evalMatAt (c j) nm).mulVec (F (nm.1 + j, nm.2)) := by
    intro lo hi hlo_le hhi_le hlo hhi
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hnot
      by_cases hlt : j < lo
      · rcases hlo j hlt with hc0 | hF0
        · simp [hc0]
        · simp [hF0]
      · rcases hhi j (by omega) with hc0 | hF0
        · simp [hc0]
        · simp [hF0]
  exact (hsub lo₁ hi₁ (min_le_left _ _) (le_max_left _ _) hlo₁ hhi₁).trans
    (hsub lo₂ hi₂ (min_le_right _ _) (le_max_right _ _) hlo₂ hhi₂).symm

private lemma sum_Icc_mulVec_conv {k : ℕ}
    (cP cQ cPQ : ℤ → Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) {loP hiP loQ hiQ : ℤ}
    (F : ℤ × ℤ → Fin k → ℝ) (n m : ℤ)
    (hconv : ∀ r ∈ Finset.Icc (loP + loQ) (hiP + hiQ),
      cPQ r = ∑ i ∈ Finset.Icc (max loP (r - hiQ)) (min hiP (r - loQ)),
        cP i * ((matShiftS k) ^ i) (cQ (r - i)) ∨
      ∀ y, F (n + r, y) = 0) :
    ∑ r ∈ Finset.Icc (loP + loQ) (hiP + hiQ),
        (evalMatAt (cPQ r) (n, m)).mulVec (F (n + r, m)) =
      ∑ i ∈ Finset.Icc loP hiP,
        (evalMatAt (cP i) (n, m)).mulVec
          (∑ j ∈ Finset.Icc loQ hiQ,
            (evalMatAt (cQ j) (n + i, m)).mulVec (F (n + i + j, m))) := by
  have hL :
      ∑ r ∈ Finset.Icc (loP + loQ) (hiP + hiQ),
        (evalMatAt (cPQ r) (n, m)).mulVec (F (n + r, m)) =
      ∑ r ∈ Finset.Icc (loP + loQ) (hiP + hiQ),
        ∑ i ∈ Finset.Icc (max loP (r - hiQ)) (min hiP (r - loQ)),
          (evalMatAt (cP i) (n, m)).mulVec
            ((evalMatAt (cQ (r - i)) (n + i, m)).mulVec (F (n + r, m))) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases hconv r hr with hcr | hF0
    · rw [hcr]
      have hsum : evalMatAt (∑ i ∈ Finset.Icc (max loP (r - hiQ)) (min hiP (r - loQ)),
          cP i * ((matShiftS k) ^ i) (cQ (r - i))) (n, m) =
          ∑ i ∈ Finset.Icc (max loP (r - hiQ)) (min hiP (r - loQ)),
            evalMatAt (cP i * ((matShiftS k) ^ i) (cQ (r - i))) (n, m) := by
        ext u v; simp [evalMatAt, Matrix.sum_apply]
      rw [hsum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalMatAt_mul, evalMatAt_matShiftS_zpow, Matrix.mulVec_mulVec]
    · simp [hF0 m]
  have hR :
      ∑ i ∈ Finset.Icc loP hiP,
        (evalMatAt (cP i) (n, m)).mulVec
          (∑ j ∈ Finset.Icc loQ hiQ,
            (evalMatAt (cQ j) (n + i, m)).mulVec (F (n + i + j, m))) =
      ∑ i ∈ Finset.Icc loP hiP,
        ∑ j ∈ Finset.Icc loQ hiQ,
          (evalMatAt (cP i) (n, m)).mulVec
            ((evalMatAt (cQ j) (n + i, m)).mulVec (F (n + i + j, m))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_sum]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℤ, ℤ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℤ, ℤ))
    (fun q : Σ _ : ℤ, ℤ ↦ (⟨q.1 + q.2, q.1⟩ : Σ _ : ℤ, ℤ))
    (fun ⟨r, i⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨i, j⟩ hq ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
    (fun ⟨r, i⟩ _ ↦ Sigma.ext (add_sub_cancel i r) (heq_of_eq rfl))
    (fun ⟨i, j⟩ _ ↦ Sigma.ext rfl (heq_of_eq (add_sub_cancel_left i j)))
    fun ⟨r, i⟩ _ ↦ by
      have hri : n + i + (r - i) = n + r := by omega
      dsimp only; rw [hri]

/-- Action of a formal Laurent matrix pseudo-difference operator on a left-bounded lattice vector
field `F`. -/
noncomputable def evalLaurent {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (F : ℤ × ℤ → Fin k → ℝ) (hF : IsLeftBoundedInN F) (nm : ℤ × ℤ) : Fin k → ℝ :=
  ∑ j ∈ Finset.Icc (Classical.choose hF - nm.1) (Classical.choose P.bddAbove_support'),
    (evalMatAt (P.coeff j) nm).mulVec (F (nm.1 + j, nm.2))

private lemma evalLaurent_congr_field {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F G : ℤ × ℤ → Fin k → ℝ} (hFG : F = G)
    (hF : IsLeftBoundedInN F) (hG : IsLeftBoundedInN G) :
    evalLaurent P F hF = evalLaurent P G hG := by subst hFG; rfl

theorem evalLaurent_eq_sum_Icc {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {a n₀ : ℤ} (hP : ∀ j > a, P.coeff j = 0)
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F)
    (hn₀ : ∀ n < n₀, ∀ m : ℤ, F (n, m) = 0) (n m : ℤ) :
    evalLaurent P F hF (n, m) =
      ∑ j ∈ Finset.Icc (n₀ - n) a, (evalMatAt (P.coeff j) (n, m)).mulVec (F (n + j, m)) := by
  have ha₀ : ∀ j > Classical.choose P.bddAbove_support', P.coeff j = 0 := fun j hj ↦ by
    by_contra hne; exact (not_le_of_gt hj) ((Classical.choose_spec P.bddAbove_support') hne)
  exact sum_Icc_mulVec_congr P.coeff F (n, m)
    (fun j hj ↦ Or.inr fun y ↦ (Classical.choose_spec hF) (n + j) (by omega) y)
    (fun j hj ↦ Or.inl (ha₀ j hj))
    (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + j) (by omega) y) (fun j hj ↦ Or.inl (hP j hj))

@[simp]
theorem evalLaurent_one {k : ℕ} {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    evalLaurent (1 : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
      F hF = F := by
  funext nm; rcases nm with ⟨n, m⟩; rcases hF with ⟨n₀, hn₀⟩
  rw [evalLaurent_eq_sum_Icc 1 (a := 0)
    (fun j hj ↦ by rw [LaurentDiffOp.coeff_one]; exact ite_eq_right_iff.mpr (by omega))
    ⟨n₀, hn₀⟩ hn₀ n m]
  by_cases h0 : n₀ - n ≤ 0
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; rw [LaurentDiffOp.coeff_one, ite_eq_right_iff.mpr (by omega)]; simp
    · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact (hn₀ n (by omega) m).symm

theorem evalLaurent_neg {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    evalLaurent (-P) F hF = -evalLaurent P F hF := by
  funext nm; rcases nm with ⟨n, m⟩
  rcases P.bddAbove_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ j > a, P.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne)
  rw [Pi.neg_apply, evalLaurent_eq_sum_Icc (-P) (a := a) (fun j hj ↦ by simp [hP0 j hj])
    ⟨n₀, hn₀⟩ hn₀ n m, evalLaurent_eq_sum_Icc P hP0 ⟨n₀, hn₀⟩ hn₀ n m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext u; simp [evalMatAt, Matrix.mulVec, dotProduct]

theorem evalLaurent_isLeftBoundedInN {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    IsLeftBoundedInN (evalLaurent P F hF) := by
  rcases P.bddAbove_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  refine ⟨n₀ - a, fun n hn m ↦ ?_⟩
  rw [evalLaurent_eq_sum_Icc P (fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne))
    ⟨n₀, hn₀⟩ hn₀ n m, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem evalLaurent_mul {k : ℕ}
    (P Q : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    evalLaurent (P * Q) F hF =
      evalLaurent P (evalLaurent Q F hF) (evalLaurent_isLeftBoundedInN Q hF) := by
  rcases P.bddAbove_support' with ⟨a, ha⟩; rcases Q.bddAbove_support' with ⟨b, hb⟩
  rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ i > a, P.coeff i = 0 := fun i hi ↦ by by_contra hne; exact (not_le_of_gt hi) (ha hne)
  have hQ0 : ∀ j > b, Q.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (hb hne)
  have hPQ0 : ∀ r > a + b, (P * Q).coeff r = 0 := fun r hr ↦ by
    rw [LaurentDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have hQF0 : ∀ n < n₀ - b, ∀ m : ℤ, evalLaurent Q F ⟨n₀, hn₀⟩ (n, m) = 0 := fun n hn m ↦ by
    rw [evalLaurent_eq_sum_Icc Q hQ0 ⟨n₀, hn₀⟩ hn₀ n m, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  funext nm; rcases nm with ⟨n, m⟩
  rw [evalLaurent_eq_sum_Icc (P * Q) hPQ0 ⟨n₀, hn₀⟩ hn₀ n m,
    evalLaurent_eq_sum_Icc P hP0 (evalLaurent_isLeftBoundedInN Q ⟨n₀, hn₀⟩) hQF0 n m]
  let loP := n₀ - b - n; let loQ := n₀ - (n + a)
  have hconv : ∀ r ∈ Finset.Icc (loP + loQ) (a + b),
      (P * Q).coeff r = ∑ i ∈ Finset.Icc (max loP (r - b)) (min a (r - loQ)),
        P.coeff i * ((matShiftS k) ^ i) (Q.coeff (r - i)) ∨
      ∀ y, F (n + r, y) = 0 := by
    intro r _
    by_cases hrn : n + r < n₀
    · exact Or.inr fun y ↦ hn₀ (n + r) hrn y
    · left
      rw [LaurentDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r]
      refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)).symm
      · simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hi ⊢; omega
      · simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hi hnot
        by_cases hilt : i < loP
        · rw [hQ0 (r - i) (by omega), map_zero, mul_zero]
        · rw [hP0 i (by omega), zero_mul]
  have hPQ_lo : ∀ r < loP + loQ, (P * Q).coeff r = 0 ∨ ∀ y, F (n + r, y) = 0 := by
    intro r hr
    by_cases hrn : n + r < n₀
    · exact Or.inr fun y ↦ hn₀ (n + r) hrn y
    · left
      rw [LaurentDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [hQ0 (r - i) (by omega), map_zero, mul_zero]
  rw [sum_Icc_mulVec_congr (P * Q).coeff F (n, m)
      (lo₁ := n₀ - n) (hi₁ := a + b) (lo₂ := loP + loQ) (hi₂ := a + b)
      (fun r hr ↦ Or.inr fun y ↦ hn₀ (n + r) (by omega) y) (fun r hr ↦ Or.inl (hPQ0 r hr))
      hPQ_lo (fun r hr ↦ Or.inl (hPQ0 r hr)),
    sum_Icc_mulVec_conv P.coeff Q.coeff (P * Q).coeff F n m hconv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := (Finset.mem_Icc.mp hi).2
  congr 1
  rw [evalLaurent_eq_sum_Icc Q hQ0 ⟨n₀, hn₀⟩ hn₀ (n + i) m]
  exact sum_Icc_mulVec_congr Q.coeff F (n + i, m)
    (lo₁ := loQ) (hi₁ := b) (lo₂ := n₀ - (n + i)) (hi₂ := b)
    (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + i + j) (by omega) y) (fun j hj ↦ Or.inl (hQ0 j hj))
    (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + i + j) (by omega) y) (fun j hj ↦ Or.inl (hQ0 j hj))

theorem evalLaurent_vecShiftT {k : ℕ}
    (P : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F) :
    vecShift 0 1 (evalLaurent P F hF) =
      evalLaurent (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) P)
        (vecShift 0 1 F) hF.vecShiftT := by
  funext nm; rcases nm with ⟨n, m⟩
  rcases P.bddAbove_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ j > a, P.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne)
  rw [vecShift_apply, add_zero, evalLaurent_eq_sum_Icc P hP0 ⟨n₀, hn₀⟩ hn₀ n (m + 1),
    evalLaurent_eq_sum_Icc _ (fun j hj ↦ by simp [hP0 j hj]) (IsLeftBoundedInN.vecShiftT ⟨n₀, hn₀⟩)
      (fun x hx y ↦ by rw [vecShift_apply, add_zero]; exact hn₀ x hx (y + 1)) n m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext u
  simp [evalMatAt, Matrix.mulVec, dotProduct, LaurentDiffOp.coeff_mapRingHom, matShiftT_apply]

/-- Action of a formal Taylor matrix pseudo-difference operator on a right-bounded lattice vector
field `F`. -/
noncomputable def evalTaylor {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (F : ℤ × ℤ → Fin k → ℝ) (hF : IsRightBoundedInN F) (nm : ℤ × ℤ) : Fin k → ℝ :=
  ∑ j ∈ Finset.Icc (Classical.choose P.bddBelow_support') (Classical.choose hF - nm.1),
    (evalMatAt (P.coeff j) nm).mulVec (F (nm.1 + j, nm.2))

private lemma evalTaylor_congr_field {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F G : ℤ × ℤ → Fin k → ℝ} (hFG : F = G)
    (hF : IsRightBoundedInN F) (hG : IsRightBoundedInN G) :
    evalTaylor P F hF = evalTaylor P G hG := by subst hFG; rfl

theorem evalTaylor_eq_sum_Icc {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {a n₀ : ℤ} (hP : ∀ j < a, P.coeff j = 0)
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F)
    (hn₀ : ∀ n > n₀, ∀ m : ℤ, F (n, m) = 0) (n m : ℤ) :
    evalTaylor P F hF (n, m) =
      ∑ j ∈ Finset.Icc a (n₀ - n), (evalMatAt (P.coeff j) (n, m)).mulVec (F (n + j, m)) := by
  have ha₀ : ∀ j < Classical.choose P.bddBelow_support', P.coeff j = 0 := fun j hj ↦ by
    by_contra hne; exact (not_le_of_gt hj) ((Classical.choose_spec P.bddBelow_support') hne)
  exact sum_Icc_mulVec_congr P.coeff F (n, m)
    (fun j hj ↦ Or.inl (ha₀ j hj))
    (fun j hj ↦ Or.inr fun y ↦ (Classical.choose_spec hF) (n + j) (by omega) y)
    (fun j hj ↦ Or.inl (hP j hj)) (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + j) (by omega) y)

@[simp]
theorem evalTaylor_one {k : ℕ} {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    evalTaylor (1 : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
      F hF = F := by
  funext nm; rcases nm with ⟨n, m⟩; rcases hF with ⟨n₀, hn₀⟩
  rw [evalTaylor_eq_sum_Icc 1 (a := 0)
    (fun j hj ↦ by rw [TaylorDiffOp.coeff_one]; exact ite_eq_right_iff.mpr (by omega))
    ⟨n₀, hn₀⟩ hn₀ n m]
  by_cases h0 : 0 ≤ n₀ - n
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; rw [TaylorDiffOp.coeff_one, ite_eq_right_iff.mpr (by omega)]; simp
    · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact (hn₀ n (by omega) m).symm

theorem evalTaylor_neg {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    evalTaylor (-P) F hF = -evalTaylor P F hF := by
  funext nm; rcases nm with ⟨n, m⟩
  rcases P.bddBelow_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ j < a, P.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne)
  rw [Pi.neg_apply, evalTaylor_eq_sum_Icc (-P) (a := a) (fun j hj ↦ by simp [hP0 j hj])
    ⟨n₀, hn₀⟩ hn₀ n m, evalTaylor_eq_sum_Icc P hP0 ⟨n₀, hn₀⟩ hn₀ n m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext u; simp [evalMatAt, Matrix.mulVec, dotProduct]

theorem evalTaylor_isRightBoundedInN {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    IsRightBoundedInN (evalTaylor P F hF) := by
  rcases P.bddBelow_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  refine ⟨n₀ - a, fun n hn m ↦ ?_⟩
  rw [evalTaylor_eq_sum_Icc P (fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne))
    ⟨n₀, hn₀⟩ hn₀ n m, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem evalTaylor_mul {k : ℕ}
    (P Q : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    evalTaylor (P * Q) F hF =
      evalTaylor P (evalTaylor Q F hF) (evalTaylor_isRightBoundedInN Q hF) := by
  rcases P.bddBelow_support' with ⟨a, ha⟩; rcases Q.bddBelow_support' with ⟨b, hb⟩
  rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ i < a, P.coeff i = 0 := fun i hi ↦ by by_contra hne; exact (not_le_of_gt hi) (ha hne)
  have hQ0 : ∀ j < b, Q.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (hb hne)
  have hPQ0 : ∀ r < a + b, (P * Q).coeff r = 0 := fun r hr ↦ by
    rw [TaylorDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have hQF0 : ∀ n > n₀ - b, ∀ m : ℤ, evalTaylor Q F ⟨n₀, hn₀⟩ (n, m) = 0 := fun n hn m ↦ by
    rw [evalTaylor_eq_sum_Icc Q hQ0 ⟨n₀, hn₀⟩ hn₀ n m, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  funext nm; rcases nm with ⟨n, m⟩
  rw [evalTaylor_eq_sum_Icc (P * Q) hPQ0 ⟨n₀, hn₀⟩ hn₀ n m,
    evalTaylor_eq_sum_Icc P hP0 (evalTaylor_isRightBoundedInN Q ⟨n₀, hn₀⟩) hQF0 n m]
  let hiP := n₀ - b - n; let hiQ := n₀ - (n + a)
  have hconv : ∀ r ∈ Finset.Icc (a + b) (hiP + hiQ),
      (P * Q).coeff r = ∑ i ∈ Finset.Icc (max a (r - hiQ)) (min hiP (r - b)),
        P.coeff i * ((matShiftS k) ^ i) (Q.coeff (r - i)) ∨
      ∀ y, F (n + r, y) = 0 := by
    intro r _
    by_cases hrn : n₀ < n + r
    · exact Or.inr fun y ↦ hn₀ (n + r) hrn y
    · left
      rw [TaylorDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r]
      refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)).symm
      · simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hi ⊢; omega
      · simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hi hnot
        by_cases hilt : i < r - hiQ
        · rw [hP0 i (by omega), zero_mul]
        · rw [hQ0 (r - i) (by omega), map_zero, mul_zero]
  have hPQ_hi : ∀ r > hiP + hiQ, (P * Q).coeff r = 0 ∨ ∀ y, F (n + r, y) = 0 := by
    intro r hr
    by_cases hrn : n₀ < n + r
    · exact Or.inr fun y ↦ hn₀ (n + r) hrn y
    · left
      rw [TaylorDiffOp.coeff_mul_eq_sum_Icc P Q hP0 hQ0 r]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [hQ0 (r - i) (by omega), map_zero, mul_zero]
  rw [sum_Icc_mulVec_congr (P * Q).coeff F (n, m)
      (lo₁ := a + b) (hi₁ := n₀ - n) (lo₂ := a + b) (hi₂ := hiP + hiQ)
      (fun r hr ↦ Or.inl (hPQ0 r hr)) (fun r hr ↦ Or.inr fun y ↦ hn₀ (n + r) (by omega) y)
      (fun r hr ↦ Or.inl (hPQ0 r hr)) hPQ_hi,
    sum_Icc_mulVec_conv P.coeff Q.coeff (P * Q).coeff F n m hconv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : a ≤ i := (Finset.mem_Icc.mp hi).1
  congr 1
  rw [evalTaylor_eq_sum_Icc Q hQ0 ⟨n₀, hn₀⟩ hn₀ (n + i) m]
  exact sum_Icc_mulVec_congr Q.coeff F (n + i, m)
    (lo₁ := b) (hi₁ := hiQ) (lo₂ := b) (hi₂ := n₀ - (n + i))
    (fun j hj ↦ Or.inl (hQ0 j hj)) (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + i + j) (by omega) y)
    (fun j hj ↦ Or.inl (hQ0 j hj)) (fun j hj ↦ Or.inr fun y ↦ hn₀ (n + i + j) (by omega) y)

theorem evalTaylor_vecShiftT {k : ℕ}
    (P : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F) :
    vecShift 0 1 (evalTaylor P F hF) =
      evalTaylor (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) P)
        (vecShift 0 1 F) hF.vecShiftT := by
  funext nm; rcases nm with ⟨n, m⟩
  rcases P.bddBelow_support' with ⟨a, ha⟩; rcases hF with ⟨n₀, hn₀⟩
  have hP0 : ∀ j < a, P.coeff j = 0 := fun j hj ↦ by by_contra hne; exact (not_le_of_gt hj) (ha hne)
  rw [vecShift_apply, add_zero, evalTaylor_eq_sum_Icc P hP0 ⟨n₀, hn₀⟩ hn₀ n (m + 1),
    evalTaylor_eq_sum_Icc _ (fun j hj ↦ by simp [hP0 j hj]) (IsRightBoundedInN.vecShiftT ⟨n₀, hn₀⟩)
      (fun x hx y ↦ by rw [vecShift_apply, add_zero]; exact hn₀ x hx (y + 1)) n m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext u
  simp [evalMatAt, Matrix.mulVec, dotProduct, TaylorDiffOp.coeff_mapRingHom, matShiftT_apply]

/-- **Theorem 1** (Laurent recursion operator invariance): if
$\mathcal{T}(\mathfrak{R}) = \mathcal{B}^{-1} \mathcal{A} \mathfrak{R} \mathcal{A}^{-1}
\mathcal{B}$ in `LaurentDiffOp`, then whenever a left-bounded lattice vector field `F` satisfies
$\mathcal{A}(\boldsymbol{F}) + \mathcal{B}(\mathcal{T}(\boldsymbol{F})) = \boldsymbol{0}$,
the transformed field $\mathfrak{R}(\boldsymbol{F})$ also satisfies
$\mathcal{A}(\mathfrak{R}(\boldsymbol{F})) +
\mathcal{B}(\mathcal{T}(\mathfrak{R}(\boldsymbol{F}))) = \boldsymbol{0}$. -/
theorem recursion_op_maps_symmetries_laurent {k : ℕ}
    (A B Ainv Binv Rop :
      LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hA_left : Ainv * A = 1) (hB_right : B * Binv = 1)
    (hconj : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      Binv * A * Rop * Ainv * B)
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsLeftBoundedInN F)
    (hdet : evalLaurent A F hF + evalLaurent B (vecShift 0 1 F) hF.vecShiftT = 0) :
    evalLaurent A (evalLaurent Rop F hF) (evalLaurent_isLeftBoundedInN Rop hF) +
      evalLaurent B (vecShift 0 1 (evalLaurent Rop F hF))
        (evalLaurent_isLeftBoundedInN Rop hF).vecShiftT = 0 := by
  have hrel : evalLaurent B (vecShift 0 1 F) hF.vecShiftT = evalLaurent (-A) F hF :=
    (eq_neg_of_add_eq_zero_right hdet).trans (evalLaurent_neg A hF).symm
  have hstep1 : evalLaurent Ainv (evalLaurent B (vecShift 0 1 F) hF.vecShiftT)
      (evalLaurent_isLeftBoundedInN B hF.vecShiftT) = evalLaurent (-1) F hF := by
    calc evalLaurent Ainv (evalLaurent B (vecShift 0 1 F) hF.vecShiftT)
          (evalLaurent_isLeftBoundedInN B hF.vecShiftT)
        = evalLaurent Ainv (evalLaurent (-A) F hF) (evalLaurent_isLeftBoundedInN (-A) hF) :=
          evalLaurent_congr_field Ainv hrel _ _
      _ = evalLaurent (Ainv * (-A)) F hF := (evalLaurent_mul Ainv (-A) hF).symm
      _ = evalLaurent (-1) F hF := by rw [mul_neg, hA_left]
  have hop : B * (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop) =
      A * Rop * Ainv * B := by
    rw [hconj]; calc
      B * (Binv * A * Rop * Ainv * B) = (B * Binv) * A * Rop * Ainv * B := by simp only [mul_assoc]
      _ = A * Rop * Ainv * B := by rw [hB_right, one_mul]
  have hBterm : evalLaurent B (vecShift 0 1 (evalLaurent Rop F hF))
      (evalLaurent_isLeftBoundedInN Rop hF).vecShiftT =
      -evalLaurent A (evalLaurent Rop F hF) (evalLaurent_isLeftBoundedInN Rop hF) := by
    calc evalLaurent B (vecShift 0 1 (evalLaurent Rop F hF))
          (evalLaurent_isLeftBoundedInN Rop hF).vecShiftT
        = evalLaurent B
            (evalLaurent (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop)
              (vecShift 0 1 F) hF.vecShiftT)
            (evalLaurent_isLeftBoundedInN _ hF.vecShiftT) :=
          evalLaurent_congr_field B (evalLaurent_vecShiftT Rop hF) _ _
      _ = evalLaurent (B * LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop)
            (vecShift 0 1 F) hF.vecShiftT := (evalLaurent_mul B _ hF.vecShiftT).symm
      _ = evalLaurent (A * Rop * Ainv) (evalLaurent B (vecShift 0 1 F) hF.vecShiftT)
            (evalLaurent_isLeftBoundedInN B hF.vecShiftT) := by
          rw [hop]; exact evalLaurent_mul (A * Rop * Ainv) B hF.vecShiftT
      _ = evalLaurent (A * Rop)
            (evalLaurent Ainv (evalLaurent B (vecShift 0 1 F) hF.vecShiftT)
              (evalLaurent_isLeftBoundedInN B hF.vecShiftT))
            (evalLaurent_isLeftBoundedInN Ainv (evalLaurent_isLeftBoundedInN B hF.vecShiftT)) :=
          evalLaurent_mul (A * Rop) Ainv _
      _ = evalLaurent (A * Rop) (evalLaurent (-1) F hF)
            (evalLaurent_isLeftBoundedInN (-1) hF) :=
          evalLaurent_congr_field (A * Rop) hstep1 _ _
      _ = evalLaurent ((A * Rop) * (-1)) F hF := (evalLaurent_mul (A * Rop) (-1) hF).symm
      _ = -evalLaurent A (evalLaurent Rop F hF) (evalLaurent_isLeftBoundedInN Rop hF) := by
          rw [mul_neg, mul_one, evalLaurent_neg, evalLaurent_mul A Rop hF]
  rw [hBterm, add_neg_cancel]

/-- **Theorem 1** (Taylor recursion operator invariance): if
$\mathcal{T}(\mathfrak{R}) = \mathcal{B}^{-1} \mathcal{A} \mathfrak{R} \mathcal{A}^{-1}
\mathcal{B}$ in `TaylorDiffOp`, then whenever a right-bounded lattice vector field `F` satisfies
$\mathcal{A}(\boldsymbol{F}) + \mathcal{B}(\mathcal{T}(\boldsymbol{F})) = \boldsymbol{0}$,
the transformed field $\mathfrak{R}(\boldsymbol{F})$ also satisfies
$\mathcal{A}(\mathfrak{R}(\boldsymbol{F})) +
\mathcal{B}(\mathcal{T}(\mathfrak{R}(\boldsymbol{F}))) = \boldsymbol{0}$. -/
theorem recursion_op_maps_symmetries_taylor {k : ℕ}
    (A B Ainv Binv Rop :
      TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hA_left : Ainv * A = 1) (hB_right : B * Binv = 1)
    (hconj : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      Binv * A * Rop * Ainv * B)
    {F : ℤ × ℤ → Fin k → ℝ} (hF : IsRightBoundedInN F)
    (hdet : evalTaylor A F hF + evalTaylor B (vecShift 0 1 F) hF.vecShiftT = 0) :
    evalTaylor A (evalTaylor Rop F hF) (evalTaylor_isRightBoundedInN Rop hF) +
      evalTaylor B (vecShift 0 1 (evalTaylor Rop F hF))
        (evalTaylor_isRightBoundedInN Rop hF).vecShiftT = 0 := by
  have hrel : evalTaylor B (vecShift 0 1 F) hF.vecShiftT = evalTaylor (-A) F hF :=
    (eq_neg_of_add_eq_zero_right hdet).trans (evalTaylor_neg A hF).symm
  have hstep1 : evalTaylor Ainv (evalTaylor B (vecShift 0 1 F) hF.vecShiftT)
      (evalTaylor_isRightBoundedInN B hF.vecShiftT) = evalTaylor (-1) F hF := by
    calc evalTaylor Ainv (evalTaylor B (vecShift 0 1 F) hF.vecShiftT)
          (evalTaylor_isRightBoundedInN B hF.vecShiftT)
        = evalTaylor Ainv (evalTaylor (-A) F hF) (evalTaylor_isRightBoundedInN (-A) hF) :=
          evalTaylor_congr_field Ainv hrel _ _
      _ = evalTaylor (Ainv * (-A)) F hF := (evalTaylor_mul Ainv (-A) hF).symm
      _ = evalTaylor (-1) F hF := by rw [mul_neg, hA_left]
  have hop : B * (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop) =
      A * Rop * Ainv * B := by
    rw [hconj]; calc
      B * (Binv * A * Rop * Ainv * B) = (B * Binv) * A * Rop * Ainv * B := by simp only [mul_assoc]
      _ = A * Rop * Ainv * B := by rw [hB_right, one_mul]
  have hBterm : evalTaylor B (vecShift 0 1 (evalTaylor Rop F hF))
      (evalTaylor_isRightBoundedInN Rop hF).vecShiftT =
      -evalTaylor A (evalTaylor Rop F hF) (evalTaylor_isRightBoundedInN Rop hF) := by
    calc evalTaylor B (vecShift 0 1 (evalTaylor Rop F hF))
          (evalTaylor_isRightBoundedInN Rop hF).vecShiftT
        = evalTaylor B
            (evalTaylor (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop)
              (vecShift 0 1 F) hF.vecShiftT)
            (evalTaylor_isRightBoundedInN _ hF.vecShiftT) :=
          evalTaylor_congr_field B (evalTaylor_vecShiftT Rop hF) _ _
      _ = evalTaylor (B * TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop)
            (vecShift 0 1 F) hF.vecShiftT := (evalTaylor_mul B _ hF.vecShiftT).symm
      _ = evalTaylor (A * Rop * Ainv) (evalTaylor B (vecShift 0 1 F) hF.vecShiftT)
            (evalTaylor_isRightBoundedInN B hF.vecShiftT) := by
          rw [hop]; exact evalTaylor_mul (A * Rop * Ainv) B hF.vecShiftT
      _ = evalTaylor (A * Rop)
            (evalTaylor Ainv (evalTaylor B (vecShift 0 1 F) hF.vecShiftT)
              (evalTaylor_isRightBoundedInN B hF.vecShiftT))
            (evalTaylor_isRightBoundedInN Ainv (evalTaylor_isRightBoundedInN B hF.vecShiftT)) :=
          evalTaylor_mul (A * Rop) Ainv _
      _ = evalTaylor (A * Rop) (evalTaylor (-1) F hF)
            (evalTaylor_isRightBoundedInN (-1) hF) :=
          evalTaylor_congr_field (A * Rop) hstep1 _ _
      _ = evalTaylor ((A * Rop) * (-1)) F hF := (evalTaylor_mul (A * Rop) (-1) hF).symm
      _ = -evalTaylor A (evalTaylor Rop F hF) (evalTaylor_isRightBoundedInN Rop hF) := by
          rw [mul_neg, mul_one, evalTaylor_neg, evalTaylor_mul A Rop hF]
  rw [hBterm, add_neg_cancel]

/-- **Remark 2** (Laurent power conjugacy): if $\mathcal{T}(\mathfrak{R}) = \mathcal{G}^{-1}
\mathfrak{R} \mathcal{G}$, then $\mathcal{T}(\mathfrak{R}^\ell) = \mathcal{G}^{-1}
\mathfrak{R}^\ell \mathcal{G}$ for every $\ell \in \mathbb{N}$. -/
theorem recursion_op_pow_conjugacy_laurent {k : ℕ}
    (G Ginv Rop :
      LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hGGinv : G * Ginv = 1) (hGinvG : Ginv * G = 1)
    (hconj : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      Ginv * Rop * G) (ℓ : ℕ) :
    LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) (Rop ^ ℓ) =
      Ginv * (Rop ^ ℓ) * G := by
  induction ℓ with
  | zero => simp only [pow_zero, map_one, mul_one, hGinvG]
  | succ ℓ ih =>
    rw [pow_succ, map_mul, ih, hconj]
    calc
      Ginv * Rop ^ ℓ * G * (Ginv * Rop * G)
          = Ginv * Rop ^ ℓ * (G * Ginv) * Rop * G := by simp only [mul_assoc]
      _ = Ginv * (Rop ^ ℓ * Rop) * G := by rw [hGGinv, mul_one]; simp only [mul_assoc]

/-- **Remark 2** (Taylor power conjugacy): if $\mathcal{T}(\mathfrak{R}) = \mathcal{G}^{-1}
\mathfrak{R} \mathcal{G}$, then $\mathcal{T}(\mathfrak{R}^\ell) = \mathcal{G}^{-1}
\mathfrak{R}^\ell \mathcal{G}$ for every $\ell \in \mathbb{N}$. -/
theorem recursion_op_pow_conjugacy_taylor {k : ℕ}
    (G Ginv Rop :
      TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hGGinv : G * Ginv = 1) (hGinvG : Ginv * G = 1)
    (hconj : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      Ginv * Rop * G) (ℓ : ℕ) :
    TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) (Rop ^ ℓ) =
      Ginv * (Rop ^ ℓ) * G := by
  induction ℓ with
  | zero => simp only [pow_zero, map_one, mul_one, hGinvG]
  | succ ℓ ih =>
    rw [pow_succ, map_mul, ih, hconj]
    calc
      Ginv * Rop ^ ℓ * G * (Ginv * Rop * G)
          = Ginv * Rop ^ ℓ * (G * Ginv) * Rop * G := by simp only [mul_assoc]
      _ = Ginv * (Rop ^ ℓ * Rop) * G := by
          rw [hGGinv, mul_one]; simp only [mul_assoc]

end LinearizedQuadOperators

section FormalSeriesInverses

/-- Formal Laurent expansion $(\mathcal{S} - \mathrm{I})^{-1}_L = \sum_{j=1}^\infty
\mathcal{S}^{-j}$ in `LaurentDiffOp R σ`. -/
theorem laurent_shift_sub_one_inv {R : Type*} [Ring R] (σ : R ≃+* R) :
    let invS := LaurentDiffOp.firstOrderInv σ (-1 : R) (1 : Rˣ)
    (LaurentDiffOp.shift - 1) * invS = 1 ∧
      invS * (LaurentDiffOp.shift - 1) = 1 ∧
      (∀ n ≥ (0 : ℤ), invS.coeff n = 0) ∧
      (∀ j : ℕ, invS.coeff (-((j + 1 : ℕ) : ℤ)) = 1) := by
  intro invS
  have hop : (LaurentDiffOp.shift : LaurentDiffOp R σ) - 1 =
      LaurentDiffOp.C (-1 : R) + LaurentDiffOp.C (1 : Rˣ).val * LaurentDiffOp.shift := by
    simp only [Units.val_one, map_neg, map_one, one_mul, sub_eq_add_neg, add_comm]
  have hmul : (LaurentDiffOp.shift - 1) * invS = 1 := by
    rw [hop]; exact LaurentDiffOp.mul_firstOrderInv (-1 : R) (1 : Rˣ)
  have hshift_coeff : ∀ n : ℤ, ((LaurentDiffOp.shift - 1) * invS).coeff n =
      σ (invS.coeff (n - 1)) - invS.coeff n := by
    intro n
    rw [sub_mul, one_mul, LaurentDiffOp.coeff_sub]
    congr 1
    have hS0 : ∀ i > (1 : ℤ), (LaurentDiffOp.shift : LaurentDiffOp R σ).coeff i = 0 :=
      fun i hi ↦ by rw [LaurentDiffOp.coeff_shift]; exact ite_eq_right_iff.mpr (by omega)
    have hI0 : ∀ k > (0 : ℤ), invS.coeff k = 0 :=
      fun k hk ↦ LaurentDiffOp.coeff_firstOrderInv_nonneg (by omega)
    rw [LaurentDiffOp.coeff_mul_eq_sum_Icc _ _ hS0 hI0, Finset.sum_eq_single (1 : ℤ)]
    · simp [LaurentDiffOp.coeff_shift]
    · intro i _ hi
      rw [LaurentDiffOp.coeff_shift, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_mul]
    · intro hnot
      simp only [Finset.mem_Icc] at hnot
      rw [hI0 (n - 1) (by omega), map_zero, mul_zero]
  have hstep : ∀ j : ℕ, invS.coeff (-((j + 1 : ℕ) : ℤ)) = 1 := by
    intro j
    induction j with
    | zero =>
      have hc0 := congrArg (fun P : LaurentDiffOp R σ ↦ P.coeff 0) hmul
      rw [hshift_coeff, LaurentDiffOp.coeff_one,
        LaurentDiffOp.coeff_firstOrderInv_nonneg (le_refl (0 : ℤ))] at hc0
      simp only [↓reduceIte, zero_sub, sub_zero] at hc0
      exact σ.injective (hc0.trans (map_one σ).symm)
    | succ j ih =>
      have hcj := congrArg (fun P : LaurentDiffOp R σ ↦ P.coeff (-((j + 1 : ℕ) : ℤ))) hmul
      rw [hshift_coeff, LaurentDiffOp.coeff_one, ite_eq_right_iff.mpr (by omega),
        sub_eq_zero] at hcj
      have hsub : -((j + 1 : ℕ) : ℤ) - 1 = -((j + 1 + 1 : ℕ) : ℤ) := by omega
      rw [hsub] at hcj
      exact σ.injective (hcj.trans (by rw [ih, map_one]))
  refine ⟨hmul, ?_, fun _ hn ↦ LaurentDiffOp.coeff_firstOrderInv_nonneg hn, hstep⟩
  rw [hop]; exact LaurentDiffOp.firstOrderInv_mul (-1 : R) (1 : Rˣ)

/-- Formal Taylor expansion $(\mathcal{S} - \mathrm{I})^{-1}_T = -\sum_{j=0}^\infty \mathcal{S}^j$
in `TaylorDiffOp R σ`. -/
theorem taylor_shift_sub_one_inv {R : Type*} [Ring R] (σ : R ≃+* R) :
    let invS := TaylorDiffOp.firstOrderInv σ (-1 : Rˣ) (1 : R)
    (TaylorDiffOp.shift - 1) * invS = 1 ∧
      invS * (TaylorDiffOp.shift - 1) = 1 ∧
      (∀ n < (0 : ℤ), invS.coeff n = 0) ∧
      (∀ j : ℕ, invS.coeff j = -1) := by
  intro invS
  have hop : (TaylorDiffOp.shift : TaylorDiffOp R σ) - 1 =
      TaylorDiffOp.C (-1 : Rˣ).val + TaylorDiffOp.C (1 : R) * TaylorDiffOp.shift := by
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, one_mul, sub_eq_add_neg, add_comm]
  have hmul : (TaylorDiffOp.shift - 1) * invS = 1 := by
    rw [hop]; exact TaylorDiffOp.mul_firstOrderInv (-1 : Rˣ) (1 : R)
  have hshift_coeff_val : ∀ i : ℤ, (TaylorDiffOp.shift : TaylorDiffOp R σ).coeff i =
      if i = 1 then 1 else 0 := fun i ↦ TaylorDiffOp.coeff_single 1 i 1
  have hshift_coeff : ∀ n : ℤ, ((TaylorDiffOp.shift - 1) * invS).coeff n =
      σ (invS.coeff (n - 1)) - invS.coeff n := by
    intro n
    rw [sub_mul, one_mul, TaylorDiffOp.coeff_sub]
    congr 1
    have hS0 : ∀ i < (1 : ℤ), (TaylorDiffOp.shift : TaylorDiffOp R σ).coeff i = 0 :=
      fun i hi ↦ by rw [hshift_coeff_val]; exact ite_eq_right_iff.mpr (by omega)
    have hI0 : ∀ k < (0 : ℤ), invS.coeff k = 0 :=
      fun k hk ↦ TaylorDiffOp.coeff_firstOrderInv_neg_of_lt hk
    rw [TaylorDiffOp.coeff_mul_eq_sum_Icc _ _ hS0 hI0, Finset.sum_eq_single (1 : ℤ)]
    · rw [hshift_coeff_val]; simp
    · intro i _ hi
      rw [hshift_coeff_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_mul]
    · intro hnot
      simp only [Finset.mem_Icc] at hnot
      rw [hI0 (n - 1) (by omega), map_zero, mul_zero]
  have hstep : ∀ j : ℕ, invS.coeff j = -1 := by
    intro j
    induction j with
    | zero =>
      have h0 : invS.coeff 0 = (-1 : Rˣ).inv := TaylorDiffOp.coeff_firstOrderInv_zero (-1 : Rˣ) 1
      simpa using h0
    | succ j ih =>
      have hcj := congrArg (fun P : TaylorDiffOp R σ ↦ P.coeff ((j + 1 : ℕ) : ℤ)) hmul
      rw [hshift_coeff, TaylorDiffOp.coeff_one, ite_eq_right_iff.mpr (by omega), sub_eq_zero] at hcj
      have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      rw [hsub, ih, map_neg, map_one] at hcj
      exact hcj.symm
  refine ⟨hmul, ?_, fun _ hn ↦ TaylorDiffOp.coeff_firstOrderInv_neg_of_lt hn, hstep⟩
  rw [hop]; exact TaylorDiffOp.firstOrderInv_mul (-1 : Rˣ) (1 : R)

/-- Leading $\mathcal{S}^{-1}$ and $\mathcal{S}^{-2}$ coefficients of the formal Laurent inverse
$\mathcal{A}^{-1}_L = (\mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S})^{-1}_L$. -/
theorem quadOpALaurent_inv_coeffs {k : ℕ}
    (Q00 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ) :
    let Ainv := LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10
    quadOpALaurent Q00 Q10.val * Ainv = 1 ∧
      Ainv * quadOpALaurent Q00 Q10.val = 1 ∧
      Ainv.coeff (-1) = (matShiftS k).symm Q10.inv ∧
      Ainv.coeff (-2) =
        -((matShiftS k).symm Q10.inv * (matShiftS k).symm (Q00 * (matShiftS k).symm Q10.inv)) :=
  ⟨LaurentDiffOp.mul_firstOrderInv Q00 Q10, LaurentDiffOp.firstOrderInv_mul Q00 Q10,
    LaurentDiffOp.coeff_firstOrderInv_neg_one Q00 Q10,
    LaurentDiffOp.coeff_firstOrderInv_neg_two Q00 Q10⟩

/-- Leading $\mathcal{S}^0$ and $\mathcal{S}^1$ coefficients of the formal Taylor inverse
$\mathcal{A}^{-1}_T = (\mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S})^{-1}_T$. -/
theorem quadOpATaylor_inv_coeffs {k : ℕ}
    (Q00 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    let Ainv := TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10
    quadOpATaylor Q00.val Q10 * Ainv = 1 ∧
      Ainv * quadOpATaylor Q00.val Q10 = 1 ∧
      Ainv.coeff 0 = Q00.inv ∧
      Ainv.coeff 1 = -(Q00.inv * Q10 * matShiftS k Q00.inv) :=
  ⟨TaylorDiffOp.mul_firstOrderInv Q00 Q10, TaylorDiffOp.firstOrderInv_mul Q00 Q10,
    TaylorDiffOp.coeff_firstOrderInv_zero Q00 Q10,
    TaylorDiffOp.coeff_firstOrderInv_one Q00 Q10⟩

/-- Leading coefficients $\mathrm{B}_0$ and $\mathrm{B}_1$ of
$\mathcal{A}^{-1}_L \circ \mathcal{B} = \mathrm{B}_0 + \mathrm{B}_1 \mathcal{S}^{-1} + \cdots$. -/
theorem laurent_invA_mul_B_coeffs {k : ℕ}
    (Q00 Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ) :
    let BL := LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11
    (∀ n > (0 : ℤ), BL.coeff n = 0) ∧
      BL.coeff 0 = (matShiftS k).symm (Q10.inv * Q11) ∧
      BL.coeff (-1) =
        (matShiftS k).symm (Q10.inv * (Q01 - Q00 * (matShiftS k).symm (Q10.inv * Q11))) :=
  LaurentDiffOp.firstOrderInv_mul_linear_coeffs Q00 Q10 Q01 Q11

/-- Leading coefficients $\mathrm{A}_0$ and $\mathrm{A}_1$ of
$\mathcal{B}^{-1}_L \circ \mathcal{A} = \mathrm{A}_0 + \mathrm{A}_1 \mathcal{S}^{-1} + \cdots$,
with $\mathrm{A}_0 = \mathrm{B}_0^{-1}$ and
$\mathrm{A}_1 = -\mathrm{B}_0^{-1}\mathrm{B}_1\mathcal{S}^{-1}(\mathrm{B}_0^{-1})$. -/
theorem laurent_invB_mul_A_coeffs {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ) :
    let AL := LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val
    let B0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ :=
      Units.map ((matShiftS k).symm.toMonoidHom) (Q10⁻¹ * Q11)
    let B1 := (matShiftS k).symm (Q10.inv * (Q01 - Q00 * B0.val))
    (∀ n > (0 : ℤ), AL.coeff n = 0) ∧
      AL.coeff 0 = B0.inv ∧
      AL.coeff (-1) = -(B0.inv * B1 * (matShiftS k).symm B0.inv) := by
  intro AL B0 B1
  rcases LaurentDiffOp.firstOrderInv_mul_linear_coeffs Q01 Q11 Q00 Q10.val with ⟨hhi, hc0, hcm1⟩
  have hB0val : B0.val = (matShiftS k).symm (Q10.inv * Q11.val) := rfl
  have hB0inv : B0.inv = (matShiftS k).symm (Q11.inv * Q10.val) := by
    change (matShiftS k).symm ((Q10⁻¹ * Q11)⁻¹.val) = _; simp
  refine ⟨hhi, hc0.trans hB0inv.symm, ?_⟩
  dsimp only [AL, B1, quadOpALaurent]
  rw [hcm1, hB0inv, hB0val]
  let σ := (matShiftS k).symm
  change σ (Q11.inv * (Q00 - Q01 * σ (Q11.inv * Q10.val))) =
    -(σ (Q11.inv * Q10.val) * σ (Q10.inv * (Q01 - Q00 * σ (Q10.inv * Q11.val))) *
      σ (σ (Q11.inv * Q10.val)))
  have h1 : σ (Q11.inv * (Q00 - Q01 * σ (Q11.inv * Q10.val))) =
      σ (Q11.inv * Q00) - σ (Q11.inv * Q01) * σ (σ (Q11.inv * Q10.val)) := by
    rw [mul_sub, map_sub]; simp only [map_mul, mul_assoc]
  have hprod : Q11.inv * Q10.val * (Q10.inv * (Q01 - Q00 * σ (Q10.inv * Q11.val))) =
      Q11.inv * Q01 - Q11.inv * Q00 * σ (Q10.inv * Q11.val) := by
    calc Q11.inv * Q10.val * (Q10.inv * (Q01 - Q00 * σ (Q10.inv * Q11.val)))
        = Q11.inv * (Q10.val * Q10.inv) * (Q01 - Q00 * σ (Q10.inv * Q11.val)) := by
          simp only [mul_assoc]
      _ = Q11.inv * (Q01 - Q00 * σ (Q10.inv * Q11.val)) := by rw [Q10.val_inv, mul_one]
      _ = Q11.inv * Q01 - Q11.inv * Q00 * σ (Q10.inv * Q11.val) := by rw [mul_sub, mul_assoc]
  have hsimp1 : σ (Q11.inv * Q10.val) * σ (Q10.inv * (Q01 - Q00 * σ (Q10.inv * Q11.val))) =
      σ (Q11.inv * Q01) - σ (Q11.inv * Q00) * σ (σ (Q10.inv * Q11.val)) := by
    rw [← map_mul, hprod, map_sub]; simp only [map_mul]
  have hunit : Q10.inv * Q11.val * (Q11.inv * Q10.val) = 1 := by
    calc Q10.inv * Q11.val * (Q11.inv * Q10.val)
        = Q10.inv * (Q11.val * Q11.inv) * Q10.val := by simp only [mul_assoc]
      _ = 1 := by rw [Q11.val_inv, mul_one, Q10.inv_val]
  have hsimp2 : σ (σ (Q10.inv * Q11.val)) * σ (σ (Q11.inv * Q10.val)) = 1 := by
    rw [← map_mul, ← map_mul, hunit, map_one, map_one]
  rw [h1, hsimp1, sub_mul, mul_assoc (σ (Q11.inv * Q00)), hsimp2, mul_one, neg_sub]

/-- Leading coefficients $\mathrm{G}_0$ and $\mathrm{G}_1$ of
$\mathcal{A}^{-1}_T \circ \mathcal{B} = \mathrm{G}_0 + \mathrm{G}_1 \mathcal{S} + \cdots$. -/
theorem taylor_invA_mul_B_coeffs {k : ℕ}
    (Q00 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    let GT := TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01 Q11
    (∀ n < (0 : ℤ), GT.coeff n = 0) ∧
      GT.coeff 0 = Q00.inv * Q01 ∧
      GT.coeff 1 = Q00.inv * (Q11 - Q10 * matShiftS k (Q00.inv * Q01)) :=
  TaylorDiffOp.firstOrderInv_mul_linear_coeffs Q00 Q10 Q01 Q11

/-- Leading coefficients $\mathrm{F}_0$ and $\mathrm{F}_1$ of
$\mathcal{B}^{-1}_T \circ \mathcal{A} = \mathrm{F}_0 + \mathrm{F}_1 \mathcal{S} + \cdots$,
with $\mathrm{F}_0 = \mathrm{G}_0^{-1}$ and
$\mathrm{F}_1 = -\mathrm{G}_0^{-1}\mathrm{G}_1\mathcal{S}(\mathrm{G}_0^{-1})$. -/
theorem taylor_invB_mul_A_coeffs {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) :
    let FT := TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10
    let G0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
    let G1 := Q00.inv * (Q11 - Q10 * matShiftS k G0.val)
    (∀ n < (0 : ℤ), FT.coeff n = 0) ∧
      FT.coeff 0 = G0.inv ∧
      FT.coeff 1 = -(G0.inv * G1 * matShiftS k G0.inv) := by
  intro FT G0 G1
  rcases TaylorDiffOp.firstOrderInv_mul_linear_coeffs Q01 Q11 Q00.val Q10 with ⟨hlo, hc0, hc1⟩
  have hG0val : G0.val = Q00.inv * Q01.val := rfl
  have hG0inv : G0.inv = Q01.inv * Q00.val := by simp [G0]
  refine ⟨hlo, hc0.trans hG0inv.symm, ?_⟩
  dsimp only [FT, G1, quadOpATaylor]
  rw [hc1, hG0inv, hG0val]
  let σ := matShiftS k
  change Q01.inv * (Q10 - Q11 * σ (Q01.inv * Q00.val)) =
    -(Q01.inv * Q00.val * (Q00.inv * (Q11 - Q10 * σ (Q00.inv * Q01.val))) *
      σ (Q01.inv * Q00.val))
  have h1 : Q01.inv * (Q10 - Q11 * σ (Q01.inv * Q00.val)) =
      Q01.inv * Q10 - Q01.inv * Q11 * σ (Q01.inv * Q00.val) := by rw [mul_sub, ← mul_assoc]
  have hsimp1 : Q01.inv * Q00.val * (Q00.inv * (Q11 - Q10 * σ (Q00.inv * Q01.val))) =
      Q01.inv * Q11 - Q01.inv * Q10 * σ (Q00.inv * Q01.val) := by
    calc Q01.inv * Q00.val * (Q00.inv * (Q11 - Q10 * σ (Q00.inv * Q01.val)))
        = Q01.inv * (Q00.val * Q00.inv) * (Q11 - Q10 * σ (Q00.inv * Q01.val)) := by
          simp only [mul_assoc]
      _ = Q01.inv * (Q11 - Q10 * σ (Q00.inv * Q01.val)) := by rw [Q00.val_inv, mul_one]
      _ = Q01.inv * Q11 - Q01.inv * Q10 * σ (Q00.inv * Q01.val) := by rw [mul_sub, ← mul_assoc]
  have hunit : Q00.inv * Q01.val * (Q01.inv * Q00.val) = 1 := by
    calc Q00.inv * Q01.val * (Q01.inv * Q00.val)
        = Q00.inv * (Q01.val * Q01.inv) * Q00.val := by simp only [mul_assoc]
      _ = 1 := by rw [Q01.val_inv, mul_one, Q00.inv_val]
  have hsimp2 : σ (Q00.inv * Q01.val) * σ (Q01.inv * Q00.val) = 1 := by
    rw [← map_mul, hunit, map_one]
  rw [h1, hsimp1, sub_mul, mul_assoc (Q01.inv * Q10), hsimp2, mul_one, neg_sub]

end FormalSeriesInverses

end Papers.arxiv_2209_00524
