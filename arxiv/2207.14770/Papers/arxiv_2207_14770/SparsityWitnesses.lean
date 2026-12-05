module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_14770.Sparsity

/-!
# Non-Vacuity Witnesses for Structured and Block-Diagonal Stabilization

Constructs concrete non-degenerate `Fin 2` non-vacuity witnesses for Section 4 of Eising and
Cortés (`arXiv:2207.14770v1`, 2022-07-29):

1. `exists_cor_rows_witness_fin_two`: an unstable `2 × 2` system (`k = 2, ℓ = 1`, `p = (1, 1)`,
   `q = (2)`) stabilized by a feedback gain `K` with row 0 strictly zero.
2. `exists_cor_blckdiag_witness_fin_two`: an unstable `2 × 2` system (`k = 2, ℓ = 2`,
   `p = q = (1, 1)`) stabilized by a decoupled diagonal feedback gain `K` and diagonal Lyapunov
   matrix `P`.

## Main declarations

- `Papers.arxiv_2207_14770.exists_cor_rows_witness_fin_two`
- `Papers.arxiv_2207_14770.exists_cor_blckdiag_witness_fin_two`

## Source correspondence

Witnesses Corollary  and Corollary  in Section 4 of `arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

None.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14770

private lemma posSemidef_fromBlocks_sum_sq {n : Type*} [Fintype n] [DecidableEq n]
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (M : Matrix n n ℝ) :
    (fromBlocks (c • (1 : Matrix n n ℝ) + d • (M * Mᵀ))
      ((-d) • M) ((-d) • Mᵀ) (d • (1 : Matrix n n ℝ))).PosSemidef := by
  have hSymm :
      (fromBlocks (c • (1 : Matrix n n ℝ) + d • (M * Mᵀ))
        ((-d) • M) ((-d) • Mᵀ) (d • (1 : Matrix n n ℝ))).IsSymm := by
    rw [IsSymm, fromBlocks_transpose]
    simp only [transpose_add, transpose_smul, transpose_one, transpose_mul, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  rw [star_trivial]
  let v1 := v ∘ Sum.inl
  let v2 := v ∘ Sum.inr
  have hv : v = v1 ⊕ᵥ v2 := by ext (a | b) <;> rfl
  conv_rhs => arg 1; rw [hv]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have hexp :
      v1 ⬝ᵥ ((c • (1 : Matrix n n ℝ) + d • (M * Mᵀ)) *ᵥ v1 + ((-d) • M) *ᵥ v2) +
          v2 ⬝ᵥ (((-d) • Mᵀ) *ᵥ v1 + (d • (1 : Matrix n n ℝ)) *ᵥ v2) =
        c * (v1 ⬝ᵥ v1) + d * ((Mᵀ *ᵥ v1 - v2) ⬝ᵥ (Mᵀ *ᵥ v1 - v2)) := by
    have h1 : v1 ⬝ᵥ (M * Mᵀ) *ᵥ v1 = (Mᵀ *ᵥ v1) ⬝ᵥ (Mᵀ *ᵥ v1) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have h2 : v1 ⬝ᵥ M *ᵥ v2 = (Mᵀ *ᵥ v1) ⬝ᵥ v2 := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      h1, h2, sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm v2 (Mᵀ *ᵥ v1)]
    ring
  change 0 ≤ v1 ⬝ᵥ _ + v2 ⬝ᵥ _
  rw [hexp]
  have hv1 : 0 ≤ v1 ⬝ᵥ v1 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : 0 ≤ (Mᵀ *ᵥ v1 - v2) ⬝ᵥ (Mᵀ *ᵥ v1 - v2) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith

/-- **Non-vacuity witness for **: on `k = 2, ℓ = 1` with `p = (1, 1)` and
`q = (2)`, the unstable matrix `A_s = [[0, 0], [1, 2]]` with `B = 1` and exact data `(X_minus = 1,
U_minus = 0)` under noise bound `W * Wᵀ ≤ (1 / 10000) • 1` admits a quadratically stabilizing
controller with row 0 strictly zero (`σ = [[false], [true]]`), certified via `stabLMI` with
`P = 2 • 1`, `L = [[0, 0], [-2, -4]]`, `α = 4`, and `β = 1` (giving `K = L * P⁻¹ = [[0, 0],
[-1, -2]]` and `A_s + B * K = 0`). -/
theorem exists_cor_rows_witness_fin_two :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 1 → ℕ := fun _ ↦ 2
    let σ : Matrix (Fin 2) (Fin 1) Bool := Matrix.of fun i _ ↦ decide (i = 1)
    let nIdx := (j : Fin 1) × Fin (q j)
    let mIdx := (i : Fin 2) × Fin (p i)
    let As : Matrix nIdx nIdx ℝ :=
      Matrix.of fun r c ↦ if r.2 = 0 then 0 else if c.2 = 0 then 1 else 2
    let B : Matrix nIdx mIdx ℝ :=
      Matrix.of fun r c ↦ if r.2.1 = c.1.1 then 1 else 0
    let Φ : Matrix (nIdx ⊕ nIdx) (nIdx ⊕ nIdx) ℝ :=
      noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) 0 (-1)
    let Xp : Matrix nIdx nIdx ℝ := As
    let Xm : Matrix nIdx nIdx ℝ := 1
    let Um : Matrix mIdx nIdx ℝ := 0
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      As ∈ consistentMatrices Φ B Xp Xm Um ∧ ¬ As.IsSchurStable ∧
      IsInformativeForStructQuadStab p q σ Φ B Xp Xm Um ∧
      ∃ P L α β, 0 ≤ α ∧ 0 < β ∧ P.PosDef ∧ L ∈ blockSparseSubmodule p q σ ∧
        (stabLMI (dataInfoMatrix Φ B Xp Xm Um) B P L α β).PosSemidef := by
  dsimp only
  let p : Fin 2 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 2
  let σ : Matrix (Fin 2) (Fin 1) Bool := Matrix.of fun i _ ↦ decide (i = 1)
  let nIdx := (j : Fin 1) × Fin (q j)
  let mIdx := (i : Fin 2) × Fin (p i)
  let As : Matrix nIdx nIdx ℝ :=
    Matrix.of fun r c ↦ if r.2 = 0 then 0 else if c.2 = 0 then 1 else 2
  let B : Matrix nIdx mIdx ℝ :=
    Matrix.of fun r c ↦ if r.2.1 = c.1.1 then 1 else 0
  let Φ : Matrix (nIdx ⊕ nIdx) (nIdx ⊕ nIdx) ℝ :=
    noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) 0 (-1)
  let Xp : Matrix nIdx nIdx ℝ := As
  let Xm : Matrix nIdx nIdx ℝ := 1
  let Um : Matrix mIdx nIdx ℝ := 0
  have hΦ : Φ.IsSymm := (noiseMatrix_isSymm_iff).mpr ⟨isSymm_one.smul _, isSymm_one.neg⟩
  have hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix nIdx nIdx ℝ)).PosDef
    rw [neg_neg]
    exact PosDef.one
  have hmem : As ∈ consistentMatrices Φ B Xp Xm Um := by
    rw [mem_consistentMatrices_iff, ← satisfiesNoiseModel_energyBound_iff]
    have hW : Xp - As * Xm - B * Um = 0 := by
      simp [Xp, Xm, Um]
    rw [hW, Matrix.zero_mul, Matrix.le_iff, sub_zero]
    exact PosSemidef.one.smul (by norm_num)
  have hUnstab : ¬ As.IsSchurStable := by
    intro hstab
    have hlim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hstab) ⟨0, 1⟩)
      ⟨0, 1⟩
    have hpow : ∀ t : ℕ, (As ^ (t + 1)) ⟨0, 1⟩ ⟨0, 1⟩ = 2 ^ (t + 1) := by
      intro t
      induction t with
      | zero => simp [As]
      | succ t ih =>
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two]
        have hAs01 : As ⟨0, 0⟩ ⟨0, 1⟩ = 0 := by simp [As]
        have hAs11 : As ⟨0, 1⟩ ⟨0, 1⟩ = 2 := by simp [As]
        rw [hAs01, hAs11, ih]
        ring
    have hge : ∀ t : ℕ, (1 : ℝ) ≤ (As ^ (t + 1)) ⟨0, 1⟩ ⟨0, 1⟩ := fun t ↦ by
      rw [hpow t]
      exact one_le_pow₀ (by norm_num)
    have hlim' : Filter.Tendsto (fun t : ℕ ↦ (As ^ (t + 1)) ⟨0, 1⟩ ⟨0, 1⟩)
        Filter.atTop (nhds 0) := hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h1le0 := ge_of_tendsto hlim' (Filter.Eventually.of_forall hge)
    norm_num at h1le0
  let P : Matrix nIdx nIdx ℝ := (2 : ℝ) • 1
  let L : Matrix mIdx nIdx ℝ :=
    Matrix.of fun r c ↦ if r.1 = 0 then 0 else if c.2 = 0 then -2 else -4
  have hP : P.PosDef := PosDef.one.smul (by norm_num)
  have hL : L ∈ blockSparseSubmodule p q σ := by
    rw [mem_blockSparseSubmodule_iff_apply]
    intro i j a b hσ
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · simp [σ] at hσ
    subst hi
    simp [L]
  have hLMI : (stabLMI (dataInfoMatrix Φ B Xp Xm Um) B P L 4 1).PosSemidef := by
    rw [stabLMI_posSemidef_iff_schur B hP L 4 1]
    have hPinv : P⁻¹ = (1 / 2 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp [P]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hK : L * P⁻¹ = (1 / 2 : ℝ) • L := by
      rw [hPinv, Matrix.mul_smul, Matrix.mul_one]
    have hBK_eq : B * (L * P⁻¹) = -As := by
      rw [hK, Matrix.mul_smul]
      ext ⟨i1, r⟩ ⟨j1, c⟩
      have hi1 : i1 = 0 := Subsingleton.elim i1 0
      have hj1 : j1 = 0 := Subsingleton.elim j1 0
      subst hi1 hj1
      rw [Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_sigma]
      dsimp [p]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one]
      fin_cases r <;> fin_cases c <;> simp [B, L, As] <;> norm_num
    have hXpU : Xp - B * Um = As := by simp [Xp, Um]
    have hN_eq : dataInfoMatrix Φ B Xp Xm Um =
        fromBlocks ((1 / 10000 : ℝ) • (1 : Matrix nIdx nIdx ℝ) - As * Asᵀ) As Asᵀ (-1) := by
      rw [dataInfoMatrix_def, hXpU]
      dsimp [Φ, Xm]
      rw [noiseMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_one]
      congr 1
    have hSchur_eq :
        fromBlocks (P - (1 : ℝ) • 1 - B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
            (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) -
          (4 : ℝ) • dataInfoMatrix Φ B Xp Xm Um =
          fromBlocks
            ((1 - 1 / 2500 : ℝ) • (1 : Matrix nIdx nIdx ℝ) + (2 : ℝ) • (As * Asᵀ))
            ((-2 : ℝ) • As) ((-2 : ℝ) • Asᵀ) ((2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) := by
      rw [hN_eq]
      have hBKP : B * (L * P⁻¹) * P = (-2 : ℝ) • As := by
        rw [hBK_eq]; dsimp [P]; rw [Matrix.mul_smul, Matrix.mul_one, neg_smul]; norm_num
      have hPKTBT : P * (L * P⁻¹)ᵀ * Bᵀ = (-2 : ℝ) • Asᵀ := by
        rw [Matrix.mul_assoc P, ← transpose_mul, hBK_eq, transpose_neg]
        dsimp [P]; rw [Matrix.smul_mul, Matrix.one_mul, neg_smul]; norm_num
      have hQuad : B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ = (2 : ℝ) • (As * Asᵀ) := by
        calc B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ
            = (B * (L * P⁻¹)) * P * (B * (L * P⁻¹))ᵀ := by
              simp only [Matrix.mul_assoc, transpose_mul]
          _ = (-As) * ((2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) * (-As)ᵀ := by rw [hBK_eq]
          _ = (2 : ℝ) • (As * Asᵀ) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, transpose_neg,
                Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [hQuad, hBKP, hPKTBT]
      ext (i | i) (j | j) <;> simp [P, sub_eq_add_neg] <;> ring
    rw [hSchur_eq]
    exact posSemidef_fromBlocks_sum_sq (by norm_num) (by norm_num) As
  have hInf : IsInformativeForStructQuadStab p q σ Φ B Xp Xm Um :=
    isInformativeForStructQuadStab_of_stabLMI_of_col_one hP hL (by norm_num) zero_lt_one hLMI
  exact ⟨hΦ, hΦ₂₂, hmem, hUnstab, hInf, P, L, 4, 1, by norm_num, zero_lt_one, hP, hL, hLMI⟩

/-- **Non-vacuity witness for **: for `k = 2, ℓ = 2` with `p = q = (1, 1)`,
`σ = I₂` (decentralized diagonal feedback), `A_s = diag(2, 2)`, `B = 1`, `X_minus = 1`,
`U_minus = 0`, and `W * Wᵀ ≤ (1 / 10000) • 1`,
`P = 2 • 1 ∈ blockSparseSubmodule q q (blockDiagPattern 2)` and
`L = -4 • 1 ∈ blockSparseSubmodule p q σ` satisfy `\eqref{eq:lmi stab}` with `α = 4, β = 1`. -/
theorem exists_cor_blckdiag_witness_fin_two :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    let σ : Matrix (Fin 2) (Fin 2) Bool := blockDiagPattern 2
    let nIdx := (j : Fin 2) × Fin (q j)
    let mIdx := (i : Fin 2) × Fin (p i)
    let As : Matrix nIdx nIdx ℝ := (2 : ℝ) • 1
    let B : Matrix nIdx mIdx ℝ := 1
    let Φ : Matrix (nIdx ⊕ nIdx) (nIdx ⊕ nIdx) ℝ :=
      noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) 0 (-1)
    let Xp : Matrix nIdx nIdx ℝ := As
    let Xm : Matrix nIdx nIdx ℝ := 1
    let Um : Matrix mIdx nIdx ℝ := 0
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      As ∈ consistentMatrices Φ B Xp Xm Um ∧ ¬ As.IsSchurStable ∧
      IsInformativeForBlockDiagQuadStab p q σ Φ B Xp Xm Um ∧
      ∃ P L α β, 0 ≤ α ∧ 0 < β ∧ P.PosDef ∧
        P ∈ blockSparseSubmodule q q (blockDiagPattern 2) ∧
        L ∈ blockSparseSubmodule p q σ ∧
        (stabLMI (dataInfoMatrix Φ B Xp Xm Um) B P L α β).PosSemidef := by
  dsimp only
  let p : Fin 2 → ℕ := fun _ ↦ 1
  let q : Fin 2 → ℕ := fun _ ↦ 1
  let σ : Matrix (Fin 2) (Fin 2) Bool := blockDiagPattern 2
  let nIdx := (j : Fin 2) × Fin (q j)
  let mIdx := (i : Fin 2) × Fin (p i)
  let As : Matrix nIdx nIdx ℝ := (2 : ℝ) • 1
  let B : Matrix nIdx mIdx ℝ := 1
  let Φ : Matrix (nIdx ⊕ nIdx) (nIdx ⊕ nIdx) ℝ :=
    noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) 0 (-1)
  let Xp : Matrix nIdx nIdx ℝ := As
  let Xm : Matrix nIdx nIdx ℝ := 1
  let Um : Matrix mIdx nIdx ℝ := 0
  have hΦ : Φ.IsSymm := (noiseMatrix_isSymm_iff).mpr ⟨isSymm_one.smul _, isSymm_one.neg⟩
  have hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix nIdx nIdx ℝ)).PosDef
    rw [neg_neg]
    exact PosDef.one
  have hmem : As ∈ consistentMatrices Φ B Xp Xm Um := by
    rw [mem_consistentMatrices_iff, ← satisfiesNoiseModel_energyBound_iff]
    have hW : Xp - As * Xm - B * Um = 0 := by simp [Xp, Xm, Um]
    rw [hW, Matrix.zero_mul, Matrix.le_iff, sub_zero]
    exact PosSemidef.one.smul (by norm_num)
  have hUnstab : ¬ As.IsSchurStable := by
    intro hstab
    have hlim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hstab) ⟨0, 0⟩)
      ⟨0, 0⟩
    have hpow : ∀ t : ℕ, (As ^ t) ⟨0, 0⟩ ⟨0, 0⟩ = 2 ^ t := fun t ↦ by
      dsimp [As]
      rw [smul_pow, one_pow]
      simp
    have hge : ∀ t : ℕ, (1 : ℝ) ≤ (As ^ t) ⟨0, 0⟩ ⟨0, 0⟩ := fun t ↦ by
      rw [hpow t]; exact one_le_pow₀ (by norm_num)
    have h1le0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
    norm_num at h1le0
  let P : Matrix nIdx nIdx ℝ := (2 : ℝ) • 1
  let L : Matrix mIdx nIdx ℝ := (-4 : ℝ) • 1
  have hP : P.PosDef := PosDef.one.smul (by norm_num)
  have hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern 2) := by
    rw [mem_blockSparseSubmodule_iff_apply]
    intro i j a b hfalse
    have hij : i ≠ j := by
      intro heq; subst heq; simp at hfalse
    have hne : (⟨i, a⟩ : nIdx) ≠ ⟨j, b⟩ := fun heq ↦ hij (congrArg Sigma.fst heq)
    simp [P, Matrix.one_apply_ne hne]
  have hL : L ∈ blockSparseSubmodule p q σ := by
    rw [mem_blockSparseSubmodule_iff_apply]
    intro i j a b hfalse
    have hij : i ≠ j := by
      intro heq; subst heq; simp [σ] at hfalse
    have hne : (⟨i, a⟩ : mIdx) ≠ ⟨j, b⟩ := fun heq ↦ hij (congrArg Sigma.fst heq)
    simp [L, Matrix.one_apply_ne hne]
  have hLMI : (stabLMI (dataInfoMatrix Φ B Xp Xm Um) B P L 4 1).PosSemidef := by
    rw [stabLMI_posSemidef_iff_schur B hP L 4 1]
    have hPinv : P⁻¹ = (1 / 2 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp [P]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hK : L * P⁻¹ = (-2 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
      dsimp [L]; rw [hPinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
    have hN_eq : dataInfoMatrix Φ B Xp Xm Um =
        fromBlocks ((1 / 10000 - 4 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) As As (-1) := by
      rw [dataInfoMatrix_def]
      have hXpU : Xp - B * Um = As := by simp [Xp, Um]
      have hXm : Xm = 1 := rfl
      have hAsT : Asᵀ = As := by simp [As]
      rw [hXpU, hXm]
      dsimp [Φ]
      rw [noiseMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_one, hAsT]
      congr 1
      dsimp [As]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← neg_smul, ← add_smul]
      congr 1
      norm_num
    have hSchur_eq :
        fromBlocks (P - (1 : ℝ) • 1 - B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
            (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) -
          (4 : ℝ) • dataInfoMatrix Φ B Xp Xm Um =
          fromBlocks ((9 - 1 / 2500 : ℝ) • (1 : Matrix nIdx nIdx ℝ))
            ((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) ((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ))
            ((2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) := by
      rw [hN_eq, hK]
      have h1 : B * ((-2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) * P =
          (-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
        simp only [B, P, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      have h2 : P * ((-2 : ℝ) • (1 : Matrix nIdx nIdx ℝ))ᵀ * Bᵀ =
          (-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
        simp only [B, P, transpose_smul, transpose_one, Matrix.mul_one,
          Matrix.mul_smul, smul_smul]
        norm_num
      have h3 : B * ((-2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) * P *
          ((-2 : ℝ) • (1 : Matrix nIdx nIdx ℝ))ᵀ * Bᵀ =
          (8 : ℝ) • (1 : Matrix nIdx nIdx ℝ) := by
        rw [h1]
        simp only [B, transpose_smul, transpose_one, Matrix.mul_one,
          Matrix.mul_smul, smul_smul]
        norm_num
      rw [h3, h1, h2]
      ext (i | i) (j | j) <;> simp [P, As, sub_eq_add_neg] <;> ring
    rw [hSchur_eq]
    have hSymm :
        (fromBlocks ((9 - 1 / 2500 : ℝ) • (1 : Matrix nIdx nIdx ℝ))
          ((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) ((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ))
          ((2 : ℝ) • (1 : Matrix nIdx nIdx ℝ))).IsSymm := by
      rw [IsSymm, fromBlocks_transpose]
      simp only [transpose_smul, transpose_one]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
    rw [star_trivial]
    let v1 := v ∘ Sum.inl
    let v2 := v ∘ Sum.inr
    have hv : v = v1 ⊕ᵥ v2 := by ext (a | b) <;> rfl
    conv_rhs => arg 1; rw [hv]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    have hexp :
        v1 ⬝ᵥ (((9 - 1 / 2500 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) *ᵥ v1 +
              ((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) *ᵥ v2) +
            v2 ⬝ᵥ (((-4 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) *ᵥ v1 +
              ((2 : ℝ) • (1 : Matrix nIdx nIdx ℝ)) *ᵥ v2) =
          (1 - 1 / 2500 : ℝ) * (v1 ⬝ᵥ v1) +
            2 * (((2 : ℝ) • v1 - v2) ⬝ᵥ ((2 : ℝ) • v1 - v2)) := by
      simp only [smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, sub_dotProduct, dotProduct_sub]
      rw [dotProduct_comm v2 v1]
      ring
    change 0 ≤ v1 ⬝ᵥ _ + v2 ⬝ᵥ _
    rw [hexp]
    have hv1 : 0 ≤ v1 ⬝ᵥ v1 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsq : 0 ≤ ((2 : ℝ) • v1 - v2) ⬝ᵥ ((2 : ℝ) • v1 - v2) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith
  have hInf : IsInformativeForBlockDiagQuadStab p q σ Φ B Xp Xm Um :=
    isInformativeForBlockDiagQuadStab_of_stabLMI hP hPdiag hL (by norm_num) zero_lt_one hLMI
  exact ⟨hΦ, hΦ₂₂, hmem, hUnstab, hInf, P, L, 4, 1, by norm_num, zero_lt_one, hP, hPdiag, hL,
    hLMI⟩

end Papers.arxiv_2207_14770
