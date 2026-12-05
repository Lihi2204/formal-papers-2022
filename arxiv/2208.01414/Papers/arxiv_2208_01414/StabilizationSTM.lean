module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.NormalizedSTM

/-!
# State Transition Matrix Criteria for Finite-Time Stabilization

State transition matrix (STM) and recursive second-moment characterizations of finite-time stability
and non-fragile finite-time stabilizability for linear discrete mean-field stochastic (LDMFS)
systems from Section 3 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time
Stabilization for Discrete Mean-field Stochastic Systems* (`ss.tex`,
`arXiv:2208.01414v1`).

## Main declarations

- `Papers.arxiv_2208_01414.projE₁`, `projE₁_def`, `projE₁_mulVec`,
  `projE₁_transpose_mul_projE₁`, `projE₁_transpose_mul_Rbar_mul_projE₁`, `sqrtRbar_mul_projE₁`
- `Papers.arxiv_2208_01414.forall_dotProduct_mulVec_le_iff`
- `Papers.arxiv_2208_01414.stepPhiOp`, `stepPhiOp_def`, `stepPhiOp_eOuter_apply`,
  `phiBlock_succ_eq_stepPhiOp`
- `Papers.arxiv_2208_01414.isLinearStochFiniteTimeStable_aug_iff_phiBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_phiBarBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_psiBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_psiBarBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_covSeq`, `tfae_fullSpace_stm`,
  `isFiniteTimeStable_of_phiBlock`, `isFiniteTimeStable_of_phiBarBlock`,
  `isFiniteTimeStable_of_psiBlock`, `isFiniteTimeStable_of_psiBarBlock`,
  `isFiniteTimeStable_of_covSeq`, `isFiniteTimeStabilizable_of_fullSpace_stm`
- `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_proj_phiBlock`,
  `isFiniteTimeStable_iff_proj_phiBarBlock`, `isFiniteTimeStable_iff_proj_psiBlock`,
  `isFiniteTimeStable_iff_proj_psiBarBlock`, `isFiniteTimeStable_iff_proj_covSeq`,
  `tfae_projected_stm`, `isFiniteTimeStable_unforced_iff_proj_phiBlock`,
  `tfae_unforced_projected_stm`, `isFiniteTimeStabilizable_iff_proj_phiBlock`,
  `isFiniteTimeStabilizable_iff_proj_phiBarBlock`, `isFiniteTimeStabilizable_iff_proj_psiBlock`,
  `isFiniteTimeStabilizable_iff_proj_psiBarBlock`, `isFiniteTimeStabilizable_iff_proj_covSeq`
- `Papers.arxiv_2208_01414.exists_finiteTimeStable_not_stm_fullSpace`,
  `exists_finiteTimeStabilizable_not_fullSpace_stm`

## Source correspondence

- `\label{2019finite-th1}` (`\label{2019finite-as1}`–`\label{2019finite-as5}`):
  `isLinearStochFiniteTimeStable_aug_iff_phiBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_phiBarBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_psiBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_psiBarBlock`,
  `isLinearStochFiniteTimeStable_aug_iff_covSeq`, `tfae_fullSpace_stm`,
  `isFiniteTimeStable_of_phiBlock`, `isFiniteTimeStable_of_phiBarBlock`,
  `isFiniteTimeStable_of_psiBlock`, `isFiniteTimeStable_of_psiBarBlock`,
  `isFiniteTimeStable_of_covSeq`, `isFiniteTimeStabilizable_of_fullSpace_stm`,
  `isFiniteTimeStable_iff_proj_phiBlock`, `isFiniteTimeStable_iff_proj_phiBarBlock`,
  `isFiniteTimeStable_iff_proj_psiBlock`, `isFiniteTimeStable_iff_proj_psiBarBlock`,
  `isFiniteTimeStable_iff_proj_covSeq`, `tfae_projected_stm`,
  `isFiniteTimeStabilizable_iff_proj_phiBlock`, `isFiniteTimeStabilizable_iff_proj_phiBarBlock`,
  `isFiniteTimeStabilizable_iff_proj_psiBlock`, `isFiniteTimeStabilizable_iff_proj_psiBarBlock`,
  `isFiniteTimeStabilizable_iff_proj_covSeq`.
- Remark 3.2 (`ss.tex:650–674`, unforced case `u_k^F = 0`):
  `isFiniteTimeStable_unforced_iff_proj_phiBlock`, `tfae_unforced_projected_stm`.

## Formalization Notes

- In `\label{2019finite-th1}` of `ss.tex` (`arXiv:2208.01414v1`),
  items `(b)`–`(f)` impose `2n × 2n` full-space matrix bounds on `\tilde{x}_0 \in \mathbb{R}^{2n}`,
  whereas the LDMFS system in `(a)` starts at `\tilde{x}_0 = [\xi', 0]' = E_1 \xi` with
  `\hat{x}_0 = 0`. Thus `(b)`–`(f)` are sufficient for `(a)` and characterize full-space stability
  of the augmented system (`tfae_fullSpace_stm`), while `(a) ⇒ (b)` fails on the LDMFS system
  (`exists_finiteTimeStable_not_stm_fullSpace`,
  `exists_finiteTimeStabilizable_not_fullSpace_stm`). Projecting initial states by `E_1 = [I_n; 0]`
  (`projE₁`) gives the exact necessary and sufficient conditions `(b')`–`(f')`
  (`tfae_projected_stm`).
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder ENNReal Kronecker

/-! ### 1. Canonical `E₁` injection `projE₁` -/

/-- Canonical block-column injection `E₁ = [I_n; 0] : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ` embedding
deterministic initial states `ξ` into augmented initial states `[ξ; 0]`. -/
def projE₁ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := fromRows 1 0

/-- Definitional equation for `projE₁`. -/
theorem projE₁_def (n : ℕ) : projE₁ n = fromRows 1 0 := rfl

/-- Action of `projE₁ n` on a state vector `ξ`: `projE₁ n *ᵥ ξ = Sum.elim ξ 0`. -/
@[simp, grind =]
theorem projE₁_mulVec {n : ℕ} (ξ : Fin n → ℝ) : projE₁ n *ᵥ ξ = Sum.elim ξ 0 := by
  rw [projE₁_def, fromRows_mulVec, one_mulVec, zero_mulVec]

/-- Orthonormality `(projE₁ n)ᵀ * projE₁ n = 1`. -/
@[simp, grind =]
theorem projE₁_transpose_mul_projE₁ (n : ℕ) : (projE₁ n)ᵀ * projE₁ n = 1 := by
  rw [projE₁_def, transpose_fromRows, transpose_one, transpose_zero, fromCols_mul_fromRows,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- Block restriction `(projE₁ n)ᵀ * Rbar R k * projE₁ n = R k`. -/
@[simp, grind =]
theorem projE₁_transpose_mul_Rbar_mul_projE₁ {n T : ℕ}
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (k : Fin (T + 1)) :
    (projE₁ n)ᵀ * Rbar R k * projE₁ n = R k := by
  rw [Matrix.mul_assoc, projE₁_def, Rbar_def, transpose_fromRows, transpose_one, transpose_zero,
    fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- Intertwining `sqrtRbar R k * projE₁ n = projE₁ n * CFC.sqrt (R k)` when `(R k).PosSemidef`. -/
theorem sqrtRbar_mul_projE₁ {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosSemidef) :
    sqrtRbar R k * projE₁ n = projE₁ n * CFC.sqrt (R k) := by
  rw [sqrtRbar_eq_fromBlocks hRk, projE₁_def, fromBlocks_mul_fromRows, fromRows_mul]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero]

/-! ### 2. Ellipsoid-to-Loewner quadratic characterization -/

/-- **Ellipsoid-to-Loewner characterization**: for positive definite `R₀ : Matrix ι ι ℝ`, symmetric
`M : Matrix ι ι ℝ`, and scalars `0 < ε₁`, `0 ≤ ε₂`, `(∀ ξ, ξ ⬝ᵥ (R₀ *ᵥ ξ) ≤ ε₁ →
ξ ⬝ᵥ (M *ᵥ ξ) ≤ ε₂) ↔ M ≤ (ε₂ / ε₁) • R₀`. -/
theorem forall_dotProduct_mulVec_le_iff {ι : Type*} [Fintype ι] {R₀ M : Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hM : M.IsSymm) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂) :
    (∀ ξ : ι → ℝ, ξ ⬝ᵥ (R₀ *ᵥ ξ) ≤ ε₁ → ξ ⬝ᵥ (M *ᵥ ξ) ≤ ε₂) ↔ M ≤ (ε₂ / ε₁) • R₀ := by
  have hsymm_diff : ((ε₂ / ε₁) • R₀ - M).IsHermitian :=
    isHermitian_iff_isSymm.mpr (((isHermitian_iff_isSymm.mp hR₀.isHermitian).smul _).sub hM)
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hall ↦ ⟨hsymm_diff, fun ξ ↦ ?_⟩, fun ⟨_, hnonneg⟩ ξ hξ ↦ ?_⟩
  · simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have hqpos : 0 < ξ ⬝ᵥ (R₀ *ᵥ ξ) := by
        simpa only [star_trivial] using hR₀.dotProduct_mulVec_pos hξ0
      let c : ℝ := Real.sqrt (ε₁ / (ξ ⬝ᵥ (R₀ *ᵥ ξ)))
      have hc_sq : c * c = ε₁ / (ξ ⬝ᵥ (R₀ *ᵥ ξ)) := Real.mul_self_sqrt (div_nonneg hε₁.le hqpos.le)
      have hscale_R₀ : (c • ξ) ⬝ᵥ (R₀ *ᵥ (c • ξ)) ≤ ε₁ := by
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          hc_sq, div_mul_cancel₀ _ hqpos.ne']
      have hscale_M : (c • ξ) ⬝ᵥ (M *ᵥ (c • ξ)) ≤ ε₂ := hall (c • ξ) hscale_R₀
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        at hscale_M
      have hdiv := (le_div_iff₀' (hc_sq ▸ div_pos hε₁ hqpos)).mpr hscale_M
      rw [hc_sq, div_div_eq_mul_div, mul_div_right_comm] at hdiv; linarith
  · have hq := hnonneg ξ
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      at hq
    have hmul := mul_le_mul_of_nonneg_left hξ (div_nonneg hε₂ hε₁.le)
    rw [div_mul_cancel₀ _ hε₁.ne'] at hmul; linarith

/-! ### 3. Stacked one-step STM operator `stepPhiOp` -/

/-- Stacked one-step forward state transition operator at step `k`, assembling `1 ⊗ₖ B k b`
(`b : Fin 4`) along `eOuter k` into a `(Fin (4 ^ (k + 1)) × ι) × (Fin (4 ^ k) × ι)` matrix. -/
def stepPhiOp {ι : Type*} (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin (4 ^ (k + 1)) × ι) (Fin (4 ^ k) × ι) ℝ :=
  reindex ((eOuter k).prodCongr (Equiv.refl ι)) (Equiv.refl (Fin (4 ^ k) × ι))
    (of fun ((b, q), i) (q', j) ↦
      ((1 : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ) ⊗ₖ B k b) (q, i) (q', j))

/-- Definitional equation for `stepPhiOp`. -/
theorem stepPhiOp_def {ι : Type*} (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    stepPhiOp B k = reindex ((eOuter k).prodCongr (Equiv.refl ι)) (Equiv.refl (Fin (4 ^ k) × ι))
      (of fun ((b, q), i) (q', j) ↦
        ((1 : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ) ⊗ₖ B k b) (q, i) (q', j)) := rfl

/-- Block entry formula for `stepPhiOp` along `eOuter k`. -/
@[simp, grind =]
theorem stepPhiOp_eOuter_apply {ι : Type*} (B : ℕ → Fin 4 → Matrix ι ι ℝ)
    (k : ℕ) (b : Fin 4) (q q' : Fin (4 ^ k)) (i j : ι) :
    stepPhiOp B k (eOuter k (b, q), i) (q', j) =
      ((1 : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ) ⊗ₖ B k b) (q, i) (q', j) := by
  rw [stepPhiOp_def, reindex_apply, submatrix_apply]; simp

/-- Forward one-step matrix factorization `phiBlock B 0 (k + 1) = stepPhiOp B k * phiBlock B 0 k`.
-/
theorem phiBlock_succ_eq_stepPhiOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    phiBlock B 0 (k + 1) = stepPhiOp B k * phiBlock B 0 k := by
  ext ⟨p, i⟩ j; obtain ⟨⟨b, q⟩, rfl⟩ := (eOuter k).surjective p
  rw [phiBlock_succ_eOuter, zero_add, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [stepPhiOp_eOuter_apply, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

/-! ### 4. Shared STM / covariance helpers and Full-space characterizations -/

private lemma isSymm_transpose_mul_mul {α β : Type*} [Fintype α] (X : Matrix α β ℝ)
    {Q : Matrix α α ℝ} (hQ : Q.IsSymm) : (Xᵀ * Q * X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hQ.eq,
    Matrix.mul_assoc]

private lemma isSymm_mul_mul_transpose {α β : Type*} [Fintype β] (X : Matrix α β ℝ)
    {Q : Matrix β β ℝ} (hQ : Q.IsSymm) : (X * Q * Xᵀ).IsSymm := by
  simpa only [transpose_transpose] using isSymm_transpose_mul_mul Xᵀ hQ

private lemma isSymm_one_kronecker_Rbar {n T : ℕ} {r : Type*} [DecidableEq r]
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    ((1 : Matrix r r ℝ) ⊗ₖ Rbar R k).IsSymm :=
  isSymm_one.kronecker (isHermitian_iff_isSymm.mp (posDef_Rbar (hR k)).isHermitian)

private lemma phiBlock_zero_mul_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) (S : Matrix ι ι ℝ) :
    phiBlock B k 0 * S * (phiBlock B k 0)ᵀ = (1 : Matrix (Fin (4 ^ 0)) (Fin (4 ^ 0)) ℝ) ⊗ₖ S := by
  ext ⟨p, i⟩ ⟨q, j⟩
  obtain rfl : p = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
  obtain rfl : q = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp q.isLt)
  rw [phiBlock_zero]
  simp only [Matrix.mul_apply, transpose_apply, kronecker_apply, Matrix.one_apply_eq, one_mul]
  simp_rw [psiBlock_zero_apply]; simp [Matrix.one_apply]

private lemma exists_covSeq_iff_cogram_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (B : ℕ → Fin 4 → Matrix ι ι ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.IsSymm)
    (U : (k : Fin (T + 1)) → Matrix (Fin (4 ^ k.val) × ι) (Fin (4 ^ k.val) × ι) ℝ) :
    (∃ P : (k : Fin (T + 1)) → Matrix (Fin (4 ^ k.val) × ι) (Fin (4 ^ k.val) × ι) ℝ,
      (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
        (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ S₀ ∧
      (∀ k : Fin T, P k.succ = stepPhiOp B k.val * P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
        (stepPhiOp B k.val)ᵀ) ∧ ∀ k, P k ≤ U k) ↔
    ∀ k : Fin (T + 1), phiBlock B 0 k.val * S₀ * (phiBlock B 0 k.val)ᵀ ≤ U k := by
  constructor
  · rintro ⟨P, -, hP₀, hP_step, hP_le⟩ k
    have hEq : ∀ j : Fin (T + 1), P j = phiBlock B 0 j.val * S₀ * (phiBlock B 0 j.val)ᵀ := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        have h0 : (⟨0, hj⟩ : Fin (T + 1)) = 0 := rfl
        rw [h0, hP₀]; exact (phiBlock_zero_mul_mul_transpose B 0 S₀).symm
      | succ j ih =>
        have hjT : j < T := Nat.lt_of_succ_lt_succ hj
        have hsucc : (⟨j + 1, hj⟩ : Fin (T + 1)) = (⟨j, hjT⟩ : Fin T).succ := rfl
        rw [hsucc, hP_step ⟨j, hjT⟩, ih (Nat.lt_succ_of_lt hjT)]
        change stepPhiOp B j * (phiBlock B 0 j * S₀ * (phiBlock B 0 j)ᵀ) * (stepPhiOp B j)ᵀ =
          phiBlock B 0 (j + 1) * S₀ * (phiBlock B 0 (j + 1))ᵀ
        rw [phiBlock_succ_eq_stepPhiOp, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    exact hEq k ▸ hP_le k
  · refine fun hbound ↦ ⟨fun k ↦ phiBlock B 0 k.val * S₀ * (phiBlock B 0 k.val)ᵀ,
      fun k ↦ isSymm_mul_mul_transpose (phiBlock B 0 k.val) hS₀,
      phiBlock_zero_mul_mul_transpose B 0 S₀, fun k ↦ ?_, hbound⟩
    change phiBlock B 0 (k.val + 1) * S₀ * (phiBlock B 0 (k.val + 1))ᵀ =
      stepPhiOp B k.val * (phiBlock B 0 k.val * S₀ * (phiBlock B 0 k.val)ᵀ) * (stepPhiOp B k.val)ᵀ
    rw [phiBlock_succ_eq_stepPhiOp, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma forall_imp_forall_iff {α β : Type*} {p : α → Prop} {q : α → β → Prop} :
    (∀ a, p a → ∀ b, q a b) ↔ ∀ b a, p a → q a b :=
  ⟨fun h b a hp ↦ h a hp b, fun h a hp b ↦ h b a hp⟩

private lemma integral_augLinearState_eq_dotProduct_phiBlock {n m p q T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q)
    (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin n ⊕ Fin n → ℝ) (k : Fin (T + 1)) :
    ∫ ω, augLinearState (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise z₀ k ω ⬝ᵥ
      (Rbar R k *ᵥ augLinearState (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise z₀ k ω) ∂P =
      z₀ ⬝ᵥ (((phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val) *ᵥ z₀) := by
  have hkT : 0 + k.val ≤ T := (zero_add k.val).le.trans (Nat.le_of_lt_succ k.isLt)
  have hB : augLinearStepBlocks (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
      (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar =
      augStepBlocks plant ctrl F noise.αBar :=
    funext fun j ↦ (augStepBlocks_def plant ctrl F noise.αBar j).symm
  have htrans := integral_dotProduct_augLinearState_add_eq_phiBlock
    (augA₁ plant ctrl F noise.αBar) (augA₂ plant F) (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F)
    noise z₀ hkT (Rbar R k)
  dsimp only at htrans; rw [zero_add, hB] at htrans; rw [htrans]
  simp only [augLinearState_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  symm; rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

private lemma phiBlock_le_iff_phiBarBlock_le {n m p q T : ℕ} (plant : Plant n m p q)
    (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (c : ℝ) (k : Fin (T + 1)) :
    (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val ≤ c • Rbar R 0 ↔
    (phiBarBlock plant ctrl F αBar hR 0 k.val)ᵀ *
        phiBarBlock plant ctrl F αBar hR 0 k.val ≤ c • 1 := by
  have hkT : 0 + k.val ≤ T := (zero_add k.val).le.trans (Nat.le_of_lt_succ k.isLt)
  have hcong := phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock plant ctrl F αBar hR hkT
  have hk_eq : (⟨0 + k.val, Nat.lt_succ_of_le hkT⟩ : Fin (T + 1)) = k := Fin.ext (zero_add k.val)
  have h0_eq : (⟨0, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right 0 k.val) hkT)⟩ :
      Fin (T + 1)) = 0 := rfl
  rw [hk_eq, h0_eq] at hcong
  have hR₀_eq : c • Rbar R 0 = (sqrtRbar R 0)ᵀ * (c • 1) * sqrtRbar R 0 := by
    rw [sqrtRbar_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      sqrtRbar_mul_sqrtRbar (hR 0).posSemidef]
  have hL_eq : sqrtRbar R 0 * (phiBarBlock plant ctrl F αBar hR 0 k.val)ᵀ *
      phiBarBlock plant ctrl F αBar hR 0 k.val * sqrtRbar R 0 =
      (sqrtRbar R 0)ᵀ * ((phiBarBlock plant ctrl F αBar hR 0 k.val)ᵀ *
        phiBarBlock plant ctrl F αBar hR 0 k.val) * sqrtRbar R 0 := by
    rw [sqrtRbar_transpose]; simp only [Matrix.mul_assoc]
  rw [hcong, hL_eq, hR₀_eq]
  exact Matrix.transpose_mul_mul_le_iff_of_isUnit (isUnit_sqrtRbar (hR 0))

private lemma normStep_phi_eq_psi {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : ℕ) :
    (phiBarBlock plant ctrl F αBar hR 0 k)ᵀ * phiBarBlock plant ctrl F αBar hR 0 k =
      (psiBarBlock plant ctrl F αBar hR 0 k)ᵀ * psiBarBlock plant ctrl F αBar hR 0 k := by
  have h1 := phiBlock_transpose_mul_one_kronecker_mul (normStepBlocks plant ctrl F αBar hR) 0 k
    (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h1
  rw [phiBarBlock_def, psiBarBlock_def, h1]

section FullSpace

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Full-space equivalence between `IsLinearStochFiniteTimeStable` on the augmented system
and the forward-STM inequality. -/
theorem isLinearStochFiniteTimeStable_aug_iff_phiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∀ k : Fin (T + 1), (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0 := by
  rw [isLinearStochFiniteTimeStable_iff]
  simp_rw [integral_augLinearState_eq_dotProduct_phiBlock, forall_imp_forall_iff]
  exact forall_congr' fun k ↦ forall_dotProduct_mulVec_le_iff (posDef_Rbar (hR 0))
    (isSymm_transpose_mul_mul _ (isSymm_one_kronecker_Rbar hR k)) hε₁ hε₂

/-- Full-space equivalence between `IsLinearStochFiniteTimeStable` on the augmented system
and the normalized forward-STM inequality. -/
theorem isLinearStochFiniteTimeStable_aug_iff_phiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∀ k : Fin (T + 1), (phiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
        phiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1 := by
  rw [isLinearStochFiniteTimeStable_aug_iff_phiBlock P plant ctrl F noise hε₁ hε₂ hR]
  exact forall_congr' fun k ↦
    phiBlock_le_iff_phiBarBlock_le plant ctrl F noise.αBar hR (ε₂ / ε₁) k

/-- Full-space equivalence between `IsLinearStochFiniteTimeStable` on the augmented system
and the backward-STM inequality. -/
theorem isLinearStochFiniteTimeStable_aug_iff_psiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∀ k : Fin (T + 1), (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0 := by
  rw [isLinearStochFiniteTimeStable_aug_iff_phiBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ?_; rw [phiBlock_transpose_mul_one_kronecker_mul]

/-- Full-space equivalence between `IsLinearStochFiniteTimeStable` on the augmented system
and the normalized backward-STM inequality. -/
theorem isLinearStochFiniteTimeStable_aug_iff_psiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∀ k : Fin (T + 1), (psiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
        psiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1 := by
  rw [isLinearStochFiniteTimeStable_aug_iff_phiBarBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ?_; rw [normStep_phi_eq_psi]

/-- Full-space equivalence between `IsLinearStochFiniteTimeStable` on the augmented system
and existence of a recursive symmetric covariance sequence starting at `1 ⊗ₖ (Rbar R 0)⁻¹` and
bounded by `(ε₂ / ε₁) • (1 ⊗ₖ (Rbar R k)⁻¹)`. -/
theorem isLinearStochFiniteTimeStable_aug_iff_covSeq (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω Pv T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable Pv (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∃ P : (k : Fin (T + 1)) →
          Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
        (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
          (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (Rbar R 0)⁻¹ ∧
        (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
          P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
        ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
          (Rbar R k)⁻¹) := by
  rw [isLinearStochFiniteTimeStable_aug_iff_phiBlock Pv plant ctrl F noise hε₁ hε₂.le hR,
    exists_covSeq_iff_cogram_bound _
      (isHermitian_iff_isSymm.mp (posDef_Rbar (hR 0)).inv.isHermitian)]
  refine forall_congr' fun k ↦ ?_
  rw [Matrix.transpose_mul_mul_le_smul_iff (posDef_Rbar (hR 0))
    ((posDef_Rbar (hR k)).one_kronecker (m := Fin (4 ^ k.val)))
    (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val) (div_pos hε₂ hε₁),
    Matrix.inv_one_kronecker]

/-- Six-way `List.TFAE` equivalence among full-space finite-time stability of the augmented
system, the four unprojected STM bounds, and the recursive covariance bound. -/
theorem tfae_fullSpace_stm (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω Pv T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    List.TFAE
      [IsLinearStochFiniteTimeStable Pv (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
          (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R),
       ∀ k : Fin (T + 1), (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
         ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
         phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0,
       ∀ k : Fin (T + 1), (phiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
         phiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1,
       ∀ k : Fin (T + 1), (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
         ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
         psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0,
       ∀ k : Fin (T + 1), (psiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
         psiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1,
       ∃ P : (k : Fin (T + 1)) →
           Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
         (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
           (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (Rbar R 0)⁻¹ ∧
         (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
           P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
           (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
         ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
           (Rbar R k)⁻¹)] := by
  tfae_have 1 ↔ 2 :=
    isLinearStochFiniteTimeStable_aug_iff_phiBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 3 :=
    isLinearStochFiniteTimeStable_aug_iff_phiBarBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 4 :=
    isLinearStochFiniteTimeStable_aug_iff_psiBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 5 :=
    isLinearStochFiniteTimeStable_aug_iff_psiBarBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 6 := isLinearStochFiniteTimeStable_aug_iff_covSeq Pv plant ctrl F noise hε₁ hε₂ hR
  tfae_finish

/-- Sufficiency of the full-space `phiBlock` STM bound for closed-loop `IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_of_phiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hb : ∀ k : Fin (T + 1), (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
      ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
      phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_augLinear P plant ctrl F noise ε₁ ε₂ R
    ((isLinearStochFiniteTimeStable_aug_iff_phiBlock P plant ctrl F noise hε₁ hε₂ hR).mpr hb)

/-- Sufficiency of the full-space `phiBarBlock` STM bound for closed-loop
`IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_of_phiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hc : ∀ k : Fin (T + 1), (phiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
      phiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_augLinear P plant ctrl F noise ε₁ ε₂ R
    ((isLinearStochFiniteTimeStable_aug_iff_phiBarBlock P plant ctrl F noise hε₁ hε₂ hR).mpr hc)

/-- Sufficiency of the full-space `psiBlock` STM bound for closed-loop `IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_of_psiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hd : ∀ k : Fin (T + 1), (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
      ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
      psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_augLinear P plant ctrl F noise ε₁ ε₂ R
    ((isLinearStochFiniteTimeStable_aug_iff_psiBlock P plant ctrl F noise hε₁ hε₂ hR).mpr hd)

/-- Sufficiency of the full-space `psiBarBlock` STM bound for closed-loop
`IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_of_psiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (he : ∀ k : Fin (T + 1), (psiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
      psiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ (ε₂ / ε₁) • 1) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_augLinear P plant ctrl F noise ε₁ ε₂ R
    ((isLinearStochFiniteTimeStable_aug_iff_psiBarBlock P plant ctrl F noise hε₁ hε₂ hR).mpr he)

/-- Sufficiency of the full-space recursive covariance bound for closed-loop
`IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_of_covSeq (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω Pv T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hf : ∃ P : (k : Fin (T + 1)) →
        Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
      (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
        (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (Rbar R 0)⁻¹ ∧
      (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
        P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
        (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
      ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
        (Rbar R k)⁻¹)) :
    IsFiniteTimeStable Pv plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_augLinear Pv plant ctrl F noise ε₁ ε₂ R
    ((isLinearStochFiniteTimeStable_aug_iff_covSeq Pv plant ctrl F noise hε₁ hε₂ hR).mpr hf)

/-- **Stabilizability sufficiency**: if a controller satisfies the full-space `phiBlock` STM bound
across all admissible uncertainties, then the LDMFS plant is finite-time stabilizable. -/
theorem isFiniteTimeStabilizable_of_fullSpace_stm (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hctrl : ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
      IsAdmissibleUncertainty F → ∀ k : Fin (T + 1),
        (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
          ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
          phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ (ε₂ / ε₁) • Rbar R 0) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R :=
  let ⟨ctrl, hF⟩ := hctrl
  ⟨ctrl, fun F hadm ↦ isFiniteTimeStable_of_phiBlock P plant ctrl F noise hε₁ hε₂ hR (hF F hadm)⟩

end FullSpace

/-! ### 5. Repaired `E₁`-projected characterizations (exact necessity and sufficiency) -/

private lemma integral_state_eq_dotProduct_proj_phiBlock {n m p q T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q)
    (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (k : Fin (T + 1)) :
    ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (R k *ᵥ state plant ctrl F noise ξ k ω) ∂P =
      ξ ⬝ᵥ (((phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)) *ᵥ ξ) := by
  rw [integral_dotProduct_state_eq_augState plant ctrl F noise ξ (R k) k]
  simp only [augState_eq_augLinearState]
  have hRbar : fromBlocks (R k) 0 0 (R k) = Rbar R k := rfl
  rw [hRbar, integral_augLinearState_eq_dotProduct_phiBlock plant ctrl F noise R (Sum.elim ξ 0) k,
    ← projE₁_mulVec]
  symm; rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [Matrix.mul_assoc, mulVec_mulVec]

private lemma proj_phiBlock_le_iff_proj_phiBarBlock_le {n m p q T : ℕ} (plant : Plant n m p q)
    (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (c : ℝ) (k : Fin (T + 1)) :
    (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n) ≤ c • R 0 ↔
    (phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n)ᵀ *
        (phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n) ≤ c • 1 := by
  have hkT : 0 + k.val ≤ T := (zero_add k.val).le.trans (Nat.le_of_lt_succ k.isLt)
  have hcong := phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock plant ctrl F αBar hR hkT
  have hk_eq : (⟨0 + k.val, Nat.lt_succ_of_le hkT⟩ : Fin (T + 1)) = k := Fin.ext (zero_add k.val)
  have h0_eq : (⟨0, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right 0 k.val) hkT)⟩ :
      Fin (T + 1)) = 0 := rfl
  rw [hk_eq, h0_eq] at hcong
  let S₀ := CFC.sqrt (R 0)
  have hS₀_psd : S₀.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (R 0))
  have hS₀_transpose : S₀ᵀ = S₀ :=
    (conjTranspose_eq_transpose_of_trivial S₀) ▸ hS₀_psd.isHermitian.eq
  have hS₀_pos : S₀.PosDef :=
    hS₀_psd.posDef_iff_isUnit.mpr ((hR 0).isStrictlyPositive.isUnit_cfcSqrt (R 0))
  have hL : (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n)ᵀ *
      ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
      (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n) =
      S₀ᵀ * ((phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n)ᵀ *
        (phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n)) * S₀ := by
    calc (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n)ᵀ *
          ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
          (phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val * projE₁ n)
        = (projE₁ n)ᵀ * ((phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val)ᵀ *
            ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
            phiBlock (augStepBlocks plant ctrl F αBar) 0 k.val) * projE₁ n := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (projE₁ n)ᵀ * (sqrtRbar R 0 * (phiBarBlock plant ctrl F αBar hR 0 k.val)ᵀ *
            phiBarBlock plant ctrl F αBar hR 0 k.val * sqrtRbar R 0) * projE₁ n := by rw [hcong]
      _ = (sqrtRbar R 0 * projE₁ n)ᵀ * (phiBarBlock plant ctrl F αBar hR 0 k.val)ᵀ *
            phiBarBlock plant ctrl F αBar hR 0 k.val * (sqrtRbar R 0 * projE₁ n) := by
          rw [Matrix.transpose_mul, sqrtRbar_transpose]; simp only [Matrix.mul_assoc]
      _ = S₀ᵀ * ((phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n)ᵀ *
            (phiBarBlock plant ctrl F αBar hR 0 k.val * projE₁ n)) * S₀ := by
          rw [sqrtRbar_mul_projE₁ (hR 0).posSemidef, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc, S₀]
  have hR₀ : c • R 0 = S₀ᵀ * (c • 1) * S₀ := by
    rw [hS₀_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact congrArg (c • ·) (CFC.sqrt_mul_sqrt_self (R 0) (hR 0).posSemidef.nonneg).symm
  rw [hL, hR₀]; exact Matrix.transpose_mul_mul_le_iff_of_isUnit hS₀_pos.isUnit

section Projected

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Exact equivalence between closed-loop `IsFiniteTimeStable` and the `E₁`-projected
forward-STM inequality. -/
theorem isFiniteTimeStable_iff_proj_phiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤
          (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStable_iff]
  simp_rw [integral_state_eq_dotProduct_proj_phiBlock, forall_imp_forall_iff]
  exact forall_congr' fun k ↦ forall_dotProduct_mulVec_le_iff (hR 0)
    (isSymm_transpose_mul_mul _ (isSymm_one_kronecker_Rbar hR k)) hε₁ hε₂

/-- Exact equivalence between closed-loop `IsFiniteTimeStable` and the `E₁`-projected
normalized forward-STM inequality. -/
theorem isFiniteTimeStable_iff_proj_phiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
        (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1 := by
  rw [isFiniteTimeStable_iff_proj_phiBlock P plant ctrl F noise hε₁ hε₂ hR]
  exact forall_congr' fun k ↦
    proj_phiBlock_le_iff_proj_phiBarBlock_le plant ctrl F noise.αBar hR (ε₂ / ε₁) k

/-- Exact equivalence between closed-loop `IsFiniteTimeStable` and the `E₁`-projected
backward-STM inequality. -/
theorem isFiniteTimeStable_iff_proj_psiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
        ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤
          (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStable_iff_proj_phiBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ?_
  have hswap : ∀ M : Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ,
      (M * projE₁ n)ᵀ * ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
        (M * projE₁ n) =
      (projE₁ n)ᵀ * (Mᵀ * ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) * M) *
        projE₁ n := fun M ↦ by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hswap, hswap, phiBlock_transpose_mul_one_kronecker_mul]

/-- Exact equivalence between closed-loop `IsFiniteTimeStable` and the `E₁`-projected
normalized backward-STM inequality. -/
theorem isFiniteTimeStable_iff_proj_psiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
        (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1 := by
  rw [isFiniteTimeStable_iff_proj_phiBarBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ?_
  have hswap : ∀ M : Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ,
      (M * projE₁ n)ᵀ * (M * projE₁ n) = (projE₁ n)ᵀ * (Mᵀ * M) * projE₁ n := fun M ↦ by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hswap, hswap, normStep_phi_eq_psi]

/-- Exact equivalence between closed-loop `IsFiniteTimeStable` (for `0 < ε₁`, `0 < ε₂`) and
the recursive symmetric covariance sequence starting from
`1 ⊗ₖ (projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ)` and bounded by `(ε₂ / ε₁) • (1 ⊗ₖ (Rbar R k)⁻¹)`. -/
theorem isFiniteTimeStable_iff_proj_covSeq (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω Pv T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable Pv plant ctrl F noise ε₁ ε₂ R ↔
      ∃ P : (k : Fin (T + 1)) →
          Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
        (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
          (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ) ∧
        (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
          P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
        ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
          (Rbar R k)⁻¹) := by
  let S₀ := projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ
  have hS₀_symm : S₀.IsSymm :=
    isSymm_mul_mul_transpose (projE₁ n) (isHermitian_iff_isSymm.mp (hR 0).inv.isHermitian)
  rw [isFiniteTimeStable_iff_proj_phiBlock Pv plant ctrl F noise hε₁ hε₂.le hR,
    exists_covSeq_iff_cogram_bound _ hS₀_symm]
  refine forall_congr' fun k ↦ ?_
  have hprod :
      (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) * (R 0)⁻¹ *
        (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ =
      phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * S₀ *
        (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc, S₀]
  rw [Matrix.transpose_mul_mul_le_smul_iff (hR 0)
    ((posDef_Rbar (hR k)).one_kronecker (m := Fin (4 ^ k.val)))
    (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) (div_pos hε₂ hε₁),
    Matrix.inv_one_kronecker, hprod]

/-- Six-way `List.TFAE` equivalence among closed-loop `IsFiniteTimeStable`, the four
`E₁`-projected STM bounds, and the `E₁`-projected recursive covariance bound. -/
theorem tfae_projected_stm (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω Pv T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    List.TFAE
      [IsFiniteTimeStable Pv plant ctrl F noise ε₁ ε₂ R,
       ∀ k : Fin (T + 1), (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
         ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
         (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • R 0,
       ∀ k : Fin (T + 1), (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
         (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1,
       ∀ k : Fin (T + 1), (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
         ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
         (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • R 0,
       ∀ k : Fin (T + 1), (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
         (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1,
       ∃ P : (k : Fin (T + 1)) →
           Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
         (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
           (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ) ∧
         (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
           P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
           (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
         ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
           (Rbar R k)⁻¹)] := by
  tfae_have 1 ↔ 2 := isFiniteTimeStable_iff_proj_phiBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 3 := isFiniteTimeStable_iff_proj_phiBarBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 4 := isFiniteTimeStable_iff_proj_psiBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 5 := isFiniteTimeStable_iff_proj_psiBarBlock Pv plant ctrl F noise hε₁ hε₂.le hR
  tfae_have 1 ↔ 6 := isFiniteTimeStable_iff_proj_covSeq Pv plant ctrl F noise hε₁ hε₂ hR
  tfae_finish

private lemma stabilizable_congr {P : Measure Ω} {plant : Plant n m p q}
    {noise : BernoulliWhiteNoise Ω P T} {ε₁ ε₂ : ℝ}
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Controller m n → (Fin T → Matrix (Fin p) (Fin q) ℝ) → Prop}
    (h : ∀ ctrl F, IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔ Q ctrl F) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → Q ctrl F := by
  rw [isFiniteTimeStabilizable_iff]
  exact exists_congr fun ctrl ↦ forall_congr' fun F ↦ imp_congr_right fun _ ↦ h ctrl F

/-- Exact characterization of `IsFiniteTimeStabilizable` via the `E₁`-projected `phiBlock`
bound across admissible uncertainties. -/
theorem isFiniteTimeStabilizable_iff_proj_phiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → ∀ k : Fin (T + 1),
          (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
            ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
            (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤
            (ε₂ / ε₁) • R 0 :=
  stabilizable_congr fun ctrl F ↦
    isFiniteTimeStable_iff_proj_phiBlock P plant ctrl F noise hε₁ hε₂ hR

/-- Exact characterization of `IsFiniteTimeStabilizable` via the `E₁`-projected
`phiBarBlock` bound across admissible uncertainties. -/
theorem isFiniteTimeStabilizable_iff_proj_phiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → ∀ k : Fin (T + 1),
          (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
            (phiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1 :=
  stabilizable_congr fun ctrl F ↦
    isFiniteTimeStable_iff_proj_phiBarBlock P plant ctrl F noise hε₁ hε₂ hR

/-- Exact characterization of `IsFiniteTimeStabilizable` via the `E₁`-projected `psiBlock`
bound across admissible uncertainties. -/
theorem isFiniteTimeStabilizable_iff_proj_psiBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → ∀ k : Fin (T + 1),
          (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n)ᵀ *
            ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
            (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val * projE₁ n) ≤
            (ε₂ / ε₁) • R 0 :=
  stabilizable_congr fun ctrl F ↦
    isFiniteTimeStable_iff_proj_psiBlock P plant ctrl F noise hε₁ hε₂ hR

/-- Exact characterization of `IsFiniteTimeStabilizable` via the `E₁`-projected
`psiBarBlock` bound across admissible uncertainties. -/
theorem isFiniteTimeStabilizable_iff_proj_psiBarBlock (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → ∀ k : Fin (T + 1),
          (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n)ᵀ *
            (psiBarBlock plant ctrl F noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1 :=
  stabilizable_congr fun ctrl F ↦
    isFiniteTimeStable_iff_proj_psiBarBlock P plant ctrl F noise hε₁ hε₂ hR

/-- Exact characterization of `IsFiniteTimeStabilizable` via the `E₁`-projected recursive
covariance bound across admissible uncertainties. -/
theorem isFiniteTimeStabilizable_iff_proj_covSeq (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω Pv T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable Pv plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F →
        ∃ P : (k : Fin (T + 1)) →
            Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
          (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
            (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ) ∧
          (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
            P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
            (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
          ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
            (Rbar R k)⁻¹) :=
  stabilizable_congr fun ctrl F ↦
    isFiniteTimeStable_iff_proj_covSeq Pv plant ctrl F noise hε₁ hε₂ hR

/-- Unforced `E₁`-projected forward-STM characterization: with zero controller `⟨0, 0⟩` and zero
uncertainty `0`, finite-time stability of the unforced LDMFS system is equivalent to the
`E₁`-projected forward-STM inequality. -/
theorem isFiniteTimeStable_unforced_iff_proj_phiBlock (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω Pv T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    let F₀ : Fin T → Matrix (Fin p) (Fin q) ℝ := 0
    IsFiniteTimeStable Pv plant ⟨0, 0⟩ F₀ noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1),
        (phiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n)ᵀ *
          ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
          (phiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n) ≤
            (ε₂ / ε₁) • R 0 :=
  isFiniteTimeStable_iff_proj_phiBlock Pv plant ⟨0, 0⟩ 0 noise hε₁ hε₂ hR

/-- Unforced `E₁`-projected STM equivalence (`List.TFAE` summary): exact equivalence of all six
`E₁`-projected STM and covariance conditions for the unforced LDMFS system (`ctrl = ⟨0, 0⟩`,
`F = 0`). -/
theorem tfae_unforced_projected_stm (Pv : Measure Ω) [IsProbabilityMeasure Pv]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω Pv T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    let F₀ : Fin T → Matrix (Fin p) (Fin q) ℝ := 0
    List.TFAE
      [IsFiniteTimeStable Pv plant ⟨0, 0⟩ F₀ noise ε₁ ε₂ R,
       ∀ k : Fin (T + 1),
         (phiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n)ᵀ *
           ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
           (phiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n) ≤
             (ε₂ / ε₁) • R 0,
       ∀ k : Fin (T + 1),
         (phiBarBlock plant ⟨0, 0⟩ F₀ noise.αBar hR 0 k.val * projE₁ n)ᵀ *
           (phiBarBlock plant ⟨0, 0⟩ F₀ noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1,
       ∀ k : Fin (T + 1),
         (psiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n)ᵀ *
           ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
           (psiBlock (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) 0 k.val * projE₁ n) ≤
             (ε₂ / ε₁) • R 0,
       ∀ k : Fin (T + 1),
         (psiBarBlock plant ⟨0, 0⟩ F₀ noise.αBar hR 0 k.val * projE₁ n)ᵀ *
           (psiBarBlock plant ⟨0, 0⟩ F₀ noise.αBar hR 0 k.val * projE₁ n) ≤ (ε₂ / ε₁) • 1,
       ∃ P : (k : Fin (T + 1)) →
           Matrix (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) (Fin (4 ^ k.val) × (Fin n ⊕ Fin n)) ℝ,
         (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin (T + 1)).val))
           (Fin (4 ^ (0 : Fin (T + 1)).val)) ℝ) ⊗ₖ (projE₁ n * (R 0)⁻¹ * (projE₁ n)ᵀ) ∧
         (∀ k : Fin T, P k.succ = stepPhiOp (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) k.val *
           P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
           (stepPhiOp (augStepBlocks plant ⟨0, 0⟩ F₀ noise.αBar) k.val)ᵀ) ∧
         ∀ k, P k ≤ (ε₂ / ε₁) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
           (Rbar R k)⁻¹)] :=
  tfae_projected_stm Pv plant ⟨0, 0⟩ 0 noise hε₁ hε₂ hR

end Projected

/-! ### 6. Counterexample to `(a) ⇒ (b)` on full augmented space -/

private def counterexamplePlant : Plant 1 1 1 1 := ⟨(2 : ℝ) • 1, (-2 : ℝ) • 1, 0, 0, 0, 0, 0, 0, 0⟩

private lemma counterexample_state_one (ctrl : Controller 1 1)
    (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 1 → ℝ) (ω : ProductNoiseOmega 1) :
    state counterexamplePlant ctrl F (productNoise 1 (1 / 2) (by norm_num) (by norm_num)) ξ 1 ω =
      0 := by
  rw [state_succ_of_lt counterexamplePlant ctrl F _ ξ Nat.zero_lt_one ω, meanState_zero]
  ext i; simp [counterexamplePlant, smul_mulVec, neg_mulVec]

private lemma counterexample_finiteTimeStable (ctrl : Controller 1 1)
    (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) :
    IsFiniteTimeStable (productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num))
      counterexamplePlant ctrl F (productNoise 1 (1 / 2) (by norm_num) (by norm_num)) 1 1
      (fun _ ↦ 1) := by
  rw [isFiniteTimeStable_iff]; intro ξ hξ k; fin_cases k
  · simpa [one_mulVec, probReal_univ] using hξ
  · change ∫ ω, state counterexamplePlant ctrl F
        (productNoise 1 (1 / 2) (by norm_num) (by norm_num)) ξ 1 ω ⬝ᵥ
      (1 *ᵥ state counterexamplePlant ctrl F
        (productNoise 1 (1 / 2) (by norm_num) (by norm_num)) ξ 1 ω)
      ∂productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num) ≤ 1
    simp_rw [counterexample_state_one ctrl F ξ, zero_dotProduct]
    rw [integral_const, smul_zero]; exact zero_le_one

private lemma counterexample_not_augLinearStable (ctrl : Controller 1 1)
    (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) :
    let P := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
    ¬ IsLinearStochFiniteTimeStable P
      (augA₁ counterexamplePlant ctrl F noise.αBar) (augA₂ counterexamplePlant F)
      (fun _ ↦ augC₁ counterexamplePlant ctrl) (augC₂ counterexamplePlant F)
      noise 1 1 (Rbar (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  dsimp only; set P := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  set noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
  rw [isLinearStochFiniteTimeStable_iff]; intro hstab
  let z₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ 1)
  have hz₀ : z₀ ⬝ᵥ (Rbar (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 *ᵥ z₀) ≤ 1 := by
    simp [z₀, Rbar_def, dotProduct]
  have hstep1 : ∀ ω,
      augLinearState (augA₁ counterexamplePlant ctrl F noise.αBar) (augA₂ counterexamplePlant F)
        (fun _ ↦ augC₁ counterexamplePlant ctrl) (augC₂ counterexamplePlant F) noise z₀ 1 ω =
      Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ 2) := fun ω ↦ by
    rw [augLinearState_succ_of_lt _ _ _ _ noise z₀ Nat.zero_lt_one ω, augLinearStep_def,
      augLinearState_zero]
    ext (i | i) <;> simp [z₀, augA₁_def, augA₂_def, augC₁_def, augC₂_def, counterexamplePlant,
      fromBlocks_mulVec, smul_mulVec]
  have hquad1 : ∀ ω,
      augLinearState (augA₁ counterexamplePlant ctrl F noise.αBar) (augA₂ counterexamplePlant F)
          (fun _ ↦ augC₁ counterexamplePlant ctrl) (augC₂ counterexamplePlant F) noise z₀
          ((1 : Fin 2) : ℕ) ω ⬝ᵥ
        (Rbar (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 *ᵥ
          augLinearState (augA₁ counterexamplePlant ctrl F noise.αBar) (augA₂ counterexamplePlant F)
            (fun _ ↦ augC₁ counterexamplePlant ctrl) (augC₂ counterexamplePlant F) noise z₀
            ((1 : Fin 2) : ℕ) ω) = 4 := fun ω ↦ by
    change augLinearState _ _ _ _ noise z₀ 1 ω ⬝ᵥ
      (Rbar (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 *ᵥ
        augLinearState _ _ _ _ noise z₀ 1 ω) = 4
    rw [hstep1 ω]; simp [Rbar_def, dotProduct]; norm_num
  have hbound := hstab z₀ hz₀ 1; simp_rw [hquad1] at hbound
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbound; linarith

/-- Counterexample refuting necessity of unprojected `2n × 2n` STM and covariance bounds for
mean-field `IsFiniteTimeStable`: on `T = 1`, `n = m = p = q = 1`, `ε₁ = ε₂ = 1`, `αBar = 1 / 2`,
and `R = 1`, `plant : Plant 1 1 1 1` (`A₁ = 2`, `A₂ = -2`) satisfies `IsFiniteTimeStable` for
every `ctrl` and `F` while all five full-space bounds fail. -/
theorem exists_finiteTimeStable_not_stm_fullSpace :
    let Pv := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∃ (plant : Plant 1 1 1 1) (hR : ∀ k, (R k).PosDef),
      (∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
        IsFiniteTimeStable Pv plant ctrl F noise 1 1 R) ∧
      ∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
        ¬ (∀ k : Fin 2, (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
            ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
            phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ ((1 : ℝ) / 1) • Rbar R 0) ∧
        ¬ (∀ k : Fin 2, (phiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
            phiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ ((1 : ℝ) / 1) • 1) ∧
        ¬ (∀ k : Fin 2, (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
            ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
            psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ ((1 : ℝ) / 1) • Rbar R 0) ∧
        ¬ (∀ k : Fin 2, (psiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
            psiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ ((1 : ℝ) / 1) • 1) ∧
        ¬ (∃ P : (k : Fin 2) →
              Matrix (Fin (4 ^ k.val) × (Fin 1 ⊕ Fin 1)) (Fin (4 ^ k.val) × (Fin 1 ⊕ Fin 1)) ℝ,
            (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin 2).val))
              (Fin (4 ^ (0 : Fin 2).val)) ℝ) ⊗ₖ (Rbar R 0)⁻¹ ∧
            (∀ k : Fin 1, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
              P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
              (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
            ∀ k, P k ≤ ((1 : ℝ) / 1) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
              (Rbar R k)⁻¹)) := by
  dsimp only
  let Pv := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
  have hR : ∀ k : Fin 2, ((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k).PosDef :=
    fun _ ↦ PosDef.one
  refine ⟨counterexamplePlant, hR, counterexample_finiteTimeStable, fun ctrl F ↦ ?_⟩
  have hnot := counterexample_not_augLinearStable ctrl F
  exact ⟨fun hb ↦ hnot ((isLinearStochFiniteTimeStable_aug_iff_phiBlock Pv counterexamplePlant
      ctrl F noise zero_lt_one zero_le_one hR).mpr hb),
    fun hc ↦ hnot ((isLinearStochFiniteTimeStable_aug_iff_phiBarBlock Pv counterexamplePlant
      ctrl F noise zero_lt_one zero_le_one hR).mpr hc),
    fun hd ↦ hnot ((isLinearStochFiniteTimeStable_aug_iff_psiBlock Pv counterexamplePlant
      ctrl F noise zero_lt_one zero_le_one hR).mpr hd),
    fun he ↦ hnot ((isLinearStochFiniteTimeStable_aug_iff_psiBarBlock Pv counterexamplePlant
      ctrl F noise zero_lt_one zero_le_one hR).mpr he),
    fun hf ↦ hnot ((isLinearStochFiniteTimeStable_aug_iff_covSeq Pv counterexamplePlant
      ctrl F noise zero_lt_one zero_lt_one hR).mpr hf)⟩

/-- Stabilizability-level counterexample refuting necessity of unprojected `2n × 2n` STM and
covariance bounds: a concrete `Plant 1 1 1 1` is `IsFiniteTimeStabilizable` with respect to
`(ε₁ = 1, ε₂ = 1, T = 1, R = 1)` on `productNoise 1 (1 / 2)`, yet no controller satisfies any of
the five unprojected bounds across admissible uncertainties. -/
theorem exists_finiteTimeStabilizable_not_fullSpace_stm :
    let Pv := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∃ (plant : Plant 1 1 1 1) (hR : ∀ k, (R k).PosDef),
      IsFiniteTimeStabilizable Pv plant noise 1 1 R ∧
      ¬ (∃ ctrl : Controller 1 1, ∀ F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
          IsAdmissibleUncertainty F → ∀ k : Fin 2,
            (phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
              ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
              phiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ ((1 : ℝ) / 1) • Rbar R 0) ∧
      ¬ (∃ ctrl : Controller 1 1, ∀ F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
          IsAdmissibleUncertainty F → ∀ k : Fin 2,
            (phiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
              phiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ ((1 : ℝ) / 1) • 1) ∧
      ¬ (∃ ctrl : Controller 1 1, ∀ F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
          IsAdmissibleUncertainty F → ∀ k : Fin 2,
            (psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val)ᵀ *
              ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ Rbar R k) *
              psiBlock (augStepBlocks plant ctrl F noise.αBar) 0 k.val ≤ ((1 : ℝ) / 1) • Rbar R 0) ∧
      ¬ (∃ ctrl : Controller 1 1, ∀ F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
          IsAdmissibleUncertainty F → ∀ k : Fin 2,
            (psiBarBlock plant ctrl F noise.αBar hR 0 k.val)ᵀ *
              psiBarBlock plant ctrl F noise.αBar hR 0 k.val ≤ ((1 : ℝ) / 1) • 1) ∧
      ¬ (∃ ctrl : Controller 1 1, ∀ F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
          IsAdmissibleUncertainty F →
          ∃ P : (k : Fin 2) →
              Matrix (Fin (4 ^ k.val) × (Fin 1 ⊕ Fin 1)) (Fin (4 ^ k.val) × (Fin 1 ⊕ Fin 1)) ℝ,
            (∀ k, (P k).IsSymm) ∧ P 0 = (1 : Matrix (Fin (4 ^ (0 : Fin 2).val))
              (Fin (4 ^ (0 : Fin 2).val)) ℝ) ⊗ₖ (Rbar R 0)⁻¹ ∧
            (∀ k : Fin 1, P k.succ = stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val *
              P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
              (stepPhiOp (augStepBlocks plant ctrl F noise.αBar) k.val)ᵀ) ∧
            ∀ k, P k ≤ ((1 : ℝ) / 1) • ((1 : Matrix (Fin (4 ^ k.val)) (Fin (4 ^ k.val)) ℝ) ⊗ₖ
              (Rbar R k)⁻¹)) := by
  dsimp only; obtain ⟨plant, hR, hstab, hfail⟩ := exists_finiteTimeStable_not_stm_fullSpace
  have hadm0 : IsAdmissibleUncertainty (0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isAdmissibleUncertainty_iff]; intro _; simp
  exact ⟨plant, hR, ⟨⟨0, 0⟩, fun F _ ↦ hstab ⟨0, 0⟩ F⟩, fun ⟨c, h⟩ ↦ (hfail c 0).1 (h 0 hadm0),
    fun ⟨c, h⟩ ↦ (hfail c 0).2.1 (h 0 hadm0), fun ⟨c, h⟩ ↦ (hfail c 0).2.2.1 (h 0 hadm0),
    fun ⟨c, h⟩ ↦ (hfail c 0).2.2.2.1 (h 0 hadm0), fun ⟨c, h⟩ ↦ (hfail c 0).2.2.2.2 (h 0 hadm0)⟩

end Papers.arxiv_2208_01414
