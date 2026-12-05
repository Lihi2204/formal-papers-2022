module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.EACQCode

/-!
# Information-theoretic one-shot converse bound for EACQ codes (Section 4)

This module proves **Theorem 5** (`thm:converse`, `main.tex:509-606`), the one-shot triple-tradeoff
converse bound for general catalytic EACQ codes over an arbitrary finite-dimensional quantum channel
`𝓝`, together with its zero-error specialization `thm_converse_zero_error` placing `(C, Q, E)` in
the one-shot weak converse rate region `𝓡^{(1)}(𝓝)` (`eq:rate-region-general`, `main.tex:612-617`).

## Main results

* `thm_converse`: **Theorem 5** (`thm:converse`, `main.tex:509-606`), one-shot converse bounds
  with exact Alicki–Fannes–Winter error terms and pure equal-dimension ensemble `φ_u^{AA'}`.
* `thm_converse_zero_error`: for `ε = 0`, `(code.netC, code.netQ, code.netE) ∈ oneShotRateRegion N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

section ConverseHelpers

private theorem traceDistance_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ σ : Matrix α α ℂ) :
    traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = traceDistance ρ σ := by
  let U : Matrix β α ℂ := Matrix.of fun b a => if e.symm b = a then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e a₁)]
    · by_cases h : a₁ = a₂
      · subst h; simp [U, conjTranspose_apply]
      · simp [U, conjTranspose_apply, h]
    · intro b _ hb
      have hne : e.symm b ≠ a₁ := fun h => hb (by rw [← h, e.apply_symm_apply])
      simp [U, conjTranspose_apply, hne]
    · simp
  have hre (A : Matrix α α ℂ) : Matrix.reindex e e A = U * A * Uᴴ := by
    ext b₁ b₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Finset.sum_eq_single (e.symm b₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₁)]
      · simp [U, conjTranspose_apply]
      · intro a _ ha; simp [U, Ne.symm ha]
      · simp
    · intro a _ ha; simp [U, conjTranspose_apply, Ne.symm ha]
    · simp
  have hle1 : traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) ≤ traceDistance ρ σ := by
    rw [hre ρ, hre σ]
    have hK : ∑ _ : Unit, Uᴴ * U = 1 := by simpa using hU
    simpa using traceDistance_kraus_le (Finset.univ : Finset Unit) (fun _ => U) hK ρ σ
  have hle2 : traceDistance ρ σ ≤ traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) := by
    let U' : Matrix α β ℂ := Uᴴ
    have hU' : U'ᴴ * U' = 1 := by
      ext b₁ b₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm b₁)]
      · by_cases h : b₁ = b₂
        · subst h; simp [U', U, conjTranspose_apply]
        · have hne : e.symm b₂ ≠ e.symm b₁ := fun heq => h (e.symm.injective heq).symm
          simp [U', U, conjTranspose_apply, h, hne]
      · intro a _ ha; simp [U', U, conjTranspose_apply, Ne.symm ha]
      · simp
    have hinv (A : Matrix α α ℂ) : U' * Matrix.reindex e e A * U'ᴴ = A := by
      rw [hre A]
      calc
        Uᴴ * (U * A * Uᴴ) * Uᴴᴴ = (Uᴴ * U) * A * (Uᴴ * U) := by
          simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = A := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hK' : ∑ _ : Unit, U'ᴴ * U' = 1 := by simpa using hU'
    calc
      traceDistance ρ σ =
          traceDistance (U' * Matrix.reindex e e ρ * U'ᴴ) (U' * Matrix.reindex e e σ * U'ᴴ) := by
        rw [hinv ρ, hinv σ]
      _ ≤ traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) := by
        simpa using traceDistance_kraus_le (Finset.univ : Finset Unit) (fun _ => U') hK'
          (Matrix.reindex e e ρ) (Matrix.reindex e e σ)
  exact le_antisymm hle1 hle2

private theorem mutualInfo_reindex_prod {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {ρ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} (hρ : IsDensityMatrix ρ) :
    mutualInfo (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) ρ) = mutualInfo ρ := by
  have hS := vonNeumannEntropy_reindex (e₁.prodCongr e₂) hρ.posSemidef.isHermitian
  have hR : Cslib.Quantum.partialTraceRight (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) ρ) =
      Matrix.reindex e₁ e₁ (Cslib.Quantum.partialTraceRight ρ) := by
    ext a₁ a₂
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    exact e₂.symm.sum_comp fun b => ρ (e₁.symm a₁, b) (e₁.symm a₂, b)
  have hL : Cslib.Quantum.partialTraceLeft (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) ρ) =
      Matrix.reindex e₂ e₂ (Cslib.Quantum.partialTraceLeft ρ) := by
    ext b₁ b₂
    simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    exact e₁.symm.sum_comp fun a => ρ (a, e₂.symm b₁) (a, e₂.symm b₂)
  rw [mutualInfo_eq, mutualInfo_eq, hS, hR, hL,
    vonNeumannEntropy_reindex e₁ hρ.partialTraceRight.posSemidef.isHermitian,
    vonNeumannEntropy_reindex e₂ hρ.partialTraceLeft.posSemidef.isHermitian]

private theorem coherentInfo_reindex_prod {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {ρ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} (hρ : IsDensityMatrix ρ) :
    coherentInfo (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) ρ) = coherentInfo ρ := by
  have hS := vonNeumannEntropy_reindex (e₁.prodCongr e₂) hρ.posSemidef.isHermitian
  have hL : Cslib.Quantum.partialTraceLeft (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) ρ) =
      Matrix.reindex e₂ e₂ (Cslib.Quantum.partialTraceLeft ρ) := by
    ext b₁ b₂
    simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    exact e₁.symm.sum_comp fun a => ρ (a, e₂.symm b₁) (a, e₂.symm b₂)
  rw [coherentInfo_eq_sub, coherentInfo_eq_sub, hS, hL,
    vonNeumannEntropy_reindex e₂ hρ.partialTraceLeft.posSemidef.isHermitian]

private theorem mutualInfo_partialTraceLeft_le {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : IsDensityMatrix ρ) :
    let e : ((α × β) × γ) ≃ ((α × γ) × β) :=
      { toFun := fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩
        invFun := fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    mutualInfo (Cslib.Quantum.partialTraceRight (Matrix.reindex e e ρ)) ≤ mutualInfo ρ := by
  intro e
  let eComm : ((α × β) × γ) ≃ (γ × (α × β)) := Equiv.prodComm (α × β) γ
  have hd : IsDensityMatrix (Matrix.reindex eComm eComm ρ) := isDensityMatrix_reindex eComm hρ
  have hle := mutualInfo_partialTraceRight_le hd.posSemidef
  have hLHS : Cslib.Quantum.partialTraceRight
      (Matrix.reindex (Equiv.prodAssoc γ α β).symm (Equiv.prodAssoc γ α β).symm
        (Matrix.reindex eComm eComm ρ)) =
      Matrix.reindex (Equiv.prodComm α γ) (Equiv.prodComm α γ)
        (Cslib.Quantum.partialTraceRight (Matrix.reindex e e ρ)) := by
    ext ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
    simp [Cslib.Quantum.partialTraceRight_apply, e, eComm]
  rw [hLHS,
    mutualInfo_comm ((isDensityMatrix_reindex e hρ).partialTraceRight.posSemidef.isHermitian),
    mutualInfo_comm hρ.posSemidef.isHermitian] at hle
  exact hle

private theorem vonNeumannEntropy_le_add_marginals {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    Cslib.Quantum.vonNeumannEntropy ρ ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
  have hmi := mutualInfo_nonneg hρ
  rw [mutualInfo_eq] at hmi
  linarith

private theorem mutualInfo_sub_le_of_same_left_marginal {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ σ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hmarg : Cslib.Quantum.partialTraceRight ρ = Cslib.Quantum.partialTraceRight σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    mutualInfo σ - mutualInfo ρ ≤ 2 * ε * Real.logb 2 (Fintype.card α) + afwFunc ε := by
  have haf := lemma_alicki_fannes hρ hσ hε
  rw [abs_le] at haf
  rw [mutualInfo_eq, mutualInfo_eq, hmarg]
  rw [condEntropy_eq_sub, condEntropy_eq_sub] at haf
  linarith

private theorem coherentInfo_sub_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ σ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    coherentInfo σ - coherentInfo ρ ≤ 2 * ε * Real.logb 2 (Fintype.card α) + afwFunc ε := by
  have haf := lemma_alicki_fannes hρ hσ hε
  rw [← abs_coherentInfo_sub_eq_abs_condEntropy_sub, abs_le] at haf
  linarith

private theorem condEntropy_nonneg_of_blockDiag {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ)
    (hdiag : ∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → ρ (a₁, b₁) (a₂, b₂) = 0) :
    0 ≤ condEntropy ρ := by
  let B (a : α) : Matrix β β ℂ := matrixBlock ρ a a
  have hB_psd (a : α) : (B a).PosSemidef := by
    have hEq : B a = ρ.submatrix (fun b : β => (a, b)) (fun b : β => (a, b)) := by
      ext i j; simp [B, matrixBlock_apply]
    rw [hEq]
    exact hρ.posSemidef.submatrix (fun b : β => (a, b))
  let p (a : α) : ℝ := ((B a).trace).re
  have hp0 (a : α) : 0 ≤ p a := (Complex.nonneg_iff.mp (hB_psd a).trace_nonneg).1
  let σ (a : α) : Matrix β β ℂ := if 0 < p a then (p a)⁻¹ • B a else maximallyMixed β
  have hσ (a : α) : IsDensityMatrix (σ a) := by
    dsimp only [σ]
    split_ifs with hpos
    · refine ⟨(hB_psd a).smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [Matrix.trace_smul, Complex.real_smul]
      have him : ((B a).trace).im = 0 := (Complex.nonneg_iff.mp (hB_psd a).trace_nonneg).2.symm
      have htr : (B a).trace = (p a : ℂ) := Complex.ext rfl (by simp [him])
      rw [htr, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    · exact isDensityMatrix_maximallyMixed β
  have hρ_eq : ρ = blockDiagState p σ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [blockDiagState_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [ite_true]
      have hsmul : p a₁ • σ a₁ = B a₁ := by
        dsimp only [σ]
        split_ifs with hpos
        · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        · have h0 : p a₁ = 0 := le_antisymm (not_lt.mp hpos) (hp0 a₁)
          have htr0 : (B a₁).trace = 0 :=
            Complex.ext (by simpa [p] using h0)
              (Complex.nonneg_iff.mp (hB_psd a₁).trace_nonneg).2.symm
          rw [h0, zero_smul, posSemidef_eq_zero_of_trace_eq_zero (hB_psd a₁) htr0]
      have := congrFun (congrFun hsmul b₁) b₂
      simpa [Matrix.smul_apply, Complex.real_smul, B, matrixBlock_apply] using this.symm
    · simp only [ha, ite_false]
      exact hdiag a₁ a₂ b₁ b₂ ha
  rw [hρ_eq]
  exact condEntropy_blockDiagState_nonneg hp0 hσ

/-- Isometric entropy preservation for copying a classical register `V` from `(M × V) × γ` to
`(M × V) × (V × γ)`. -/
private theorem vonNeumannEntropy_copy_classical {M V γ : Type*}
    [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix ((M × V) × γ) ((M × V) × γ) ℂ} (hρ : ρ.IsHermitian)
    (ρCopy : Matrix ((M × V) × (V × γ)) ((M × V) × (V × γ)) ℂ)
    (hcopy : ∀ m₁ m₂ v₁ v₂ vHat1 vHat2 x₁ x₂,
      ρCopy ((m₁, v₁), (vHat1, x₁)) ((m₂, v₂), (vHat2, x₂)) =
        if vHat1 = v₁ ∧ vHat2 = v₂ then ρ ((m₁, v₁), x₁) ((m₂, v₂), x₂) else 0) :
    Cslib.Quantum.vonNeumannEntropy ρCopy = Cslib.Quantum.vonNeumannEntropy ρ := by
  let W : Matrix ((M × V) × (V × γ)) ((M × V) × γ) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (q₁.1, (q₁.1.2, q₁.2))]
    · by_cases hq : q₁ = q₂
      · subst hq; simp [W, conjTranspose_apply]
      · simp only [hq, ite_false, W, conjTranspose_apply, Matrix.of_apply, and_self, ite_true,
          star_one, one_mul]
        have hnot : ¬ (q₁.1 = q₂.1 ∧ q₁.1.2 = q₂.1.2 ∧ q₁.2 = q₂.2) := fun ⟨h1, _, h2⟩ =>
          hq (Prod.ext h1 h2)
        simp [hnot]
    · intro p _ hp
      have hnot : ¬ (p.1 = q₁.1 ∧ p.2.1 = q₁.1.2 ∧ p.2.2 = q₁.2) := fun ⟨h1, h2, h3⟩ =>
        hp (Prod.ext h1 (Prod.ext h2 h3))
      simp [W, conjTranspose_apply, hnot]
    · simp
  have hEq : ρCopy = W * ρ * Wᴴ := by
    ext ⟨⟨m₁, v₁⟩, ⟨vHat1, x₁⟩⟩ ⟨⟨m₂, v₂⟩, ⟨vHat2, x₂⟩⟩
    rw [hcopy]
    simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply]
    by_cases h : vHat1 = v₁ ∧ vHat2 = v₂
    · obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single ((m₂, vHat2), x₂)]
      · rw [Finset.sum_eq_single ((m₁, vHat1), x₁)]
        · simp
        · intro q _ hq
          have hnot : ¬ ((m₁, vHat1) = q.1 ∧ vHat1 = q.1.2 ∧ x₁ = q.2) := fun ⟨ha, _, hb⟩ =>
            hq (Prod.ext ha.symm hb.symm)
          simp [hnot]
        · simp
      · intro q _ hq
        have hnot : ¬ ((m₂, vHat2) = q.1 ∧ vHat2 = q.1.2 ∧ x₂ = q.2) := fun ⟨ha, _, hb⟩ =>
          hq (Prod.ext ha.symm hb.symm)
        simp [hnot]
      · simp
    · simp only [h, ite_false]
      have hdisj : vHat1 ≠ v₁ ∨ vHat2 ≠ v₂ := by by_contra hn; push Not at hn; exact h hn
      symm
      refine Finset.sum_eq_zero fun q₂ _ => ?_
      rcases hdisj with h1 | h2
      · suffices h0 : ∑ q₁, (if (m₁, v₁) = q₁.1 ∧ vHat1 = q₁.1.2 ∧ x₁ = q₁.2 then (1 : ℂ) else 0) *
            ρ q₁ q₂ = 0 by rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun q₁ _ => ?_
        have hnot : ¬ ((m₁, v₁) = q₁.1 ∧ vHat1 = q₁.1.2 ∧ x₁ = q₁.2) := fun ⟨ha, hb, _⟩ =>
          h1 (hb.trans (congrArg Prod.snd ha.symm))
        simp [hnot]
      · have hnot : ¬ ((m₂, v₂) = q₂.1 ∧ vHat2 = q₂.1.2 ∧ x₂ = q₂.2) := fun ⟨ha, hb, _⟩ =>
          h2 (hb.trans (congrArg Prod.snd ha.symm))
        simp [hnot]
  rw [hEq, vonNeumannEntropy_conj_isometry hW hρ]

end ConverseHelpers

/-! ### Theorem 5: Capacity region one-shot converse bound (`thm:converse`) -/

section ConverseProof

variable {ιA ιB M X TA TB TA' TB' V W : Type*}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype M] [DecidableEq M] [Nonempty M]
  [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype TA] [DecidableEq TA] [Nonempty TA]
  [Fintype TB] [DecidableEq TB] [Nonempty TB]
  [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
  [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
  [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype W] [DecidableEq W] [Nonempty W]
  {N : QuantumChannel ιA ιB}

/-- Common helper: `S(T_B)_{Ω̄} = code.E1`. -/
private theorem OmegaBar_entropy_TB
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    let e : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
        ((M × V × X × TA' × W × ιB) × TB) :=
      { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨m, v, r, ta', w, b⟩, tb⟩
        invFun := fun ⟨⟨m, v, r, ta', w, b⟩, tb⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _, _, _⟩, _⟩ => rfl }
    Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceLeft (Matrix.reindex e e code.OmegaBar)) = code.E1 := by
  intro e
  have hmrtb := code.OmegaBar_marginal_MRTB
  have hL := congrArg Cslib.Quantum.partialTraceLeft hmrtb
  rw [EACQCode.partialTraceLeft_kronecker
    (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed M)
      (isDensityMatrix_maximallyMixed X))] at hL
  have hEq : Cslib.Quantum.partialTraceLeft (Matrix.reindex e e code.OmegaBar) =
      Cslib.Quantum.partialTraceLeft (pureState code.phiInit) := by
    rw [← hL]
    ext tb₁ tb₂
    simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk]
    let eSum : (M × V × X × TA' × W × ιB) ≃ ((M × X) × (V × TA' × W × ιB)) :=
      { toFun := fun ⟨m, v, r, ta', w, b⟩ => ⟨⟨m, r⟩, ⟨v, ta', w, b⟩⟩
        invFun := fun ⟨⟨m, r⟩, ⟨v, ta', w, b⟩⟩ => ⟨m, v, r, ta', w, b⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    have hE := Fintype.sum_equiv eSum
      (fun p : M × V × X × TA' × W × ιB =>
        code.OmegaBar (((p.1, p.2.1), (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, tb₁)), p.2.2.2.2.2)
          (((p.1, p.2.1), (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, tb₂)), p.2.2.2.2.2))
      (fun q : (M × X) × (V × TA' × W × ιB) =>
        code.OmegaBar (((q.1.1, q.2.1), (q.1.2, q.2.2.1, q.2.2.2.1, tb₁)), q.2.2.2.2)
          (((q.1.1, q.2.1), (q.1.2, q.2.2.1, q.2.2.2.1, tb₂)), q.2.2.2.2))
      (fun ⟨_, _, _, _, _, _⟩ => rfl)
    simpa [Fintype.sum_prod_type] using hE
  rw [hEq, ← vonNeumannEntropy_partialTrace_pureState_eq code.phiInit, EACQCode.E1_eq_entropy]

/-- **Chain 1 (`eq:converse:C+2Q`)** on `code.OmegaBar`:
`C + 2Q ≤ I(MV R T_A' W T_B : B)_{Ω̄} + 2ε(C₂ + Q₂) + g(ε)`. -/
private theorem converse_chain1_omegaBar
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    code.netC + 2 * code.netQ ≤
      mutualInfo code.OmegaBar + 2 * ε * (code.C2 + code.Q2) + afwFunc ε := by
  -- Step 1a: `Γ̄_ideal` and `Γ̄` grouped as `(M × R) × ((M̂ × X̂) × (T_A' × T_B'))`.
  let eG : ((M × M) × ((X × X) × (TA' × TB'))) ≃ ((M × X) × ((M × X) × (TA' × TB'))) :=
    { toFun := fun ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m, r⟩, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩
      invFun := fun ⟨⟨m, r⟩, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
  let eMR_MX : ((M × M) × ((X × X) × (TA' × TB'))) ≃ (((M × X) × (M × X)) × (TA' × TB')) :=
    eG.trans (Equiv.prodAssoc (M × X) (M × X) (TA' × TB')).symm
  let ρMR := Cslib.Quantum.partialTraceRight (Matrix.reindex eMR_MX eMR_MX code.GammaBar)
  let σMR := Cslib.Quantum.partialTraceRight (Matrix.reindex eMR_MX eMR_MX code.GammaBarIdeal)
  have hρMR : IsDensityMatrix ρMR :=
    (isDensityMatrix_reindex eMR_MX code.isDensityMatrix_GammaBar).partialTraceRight
  have hσMR : IsDensityMatrix σMR :=
    (isDensityMatrix_reindex eMR_MX code.isDensityMatrix_GammaBarIdeal).partialTraceRight
  -- Evaluate `I(MR : M̂ X̂)_{Γ̄_ideal} = C₂ + 2 Q₂`.
  have hσMR_eq : σMR = Matrix.reindex
      ({ toFun := fun ⟨⟨m, m'⟩, ⟨r, x'⟩⟩ => ⟨⟨m, r⟩, ⟨m', x'⟩⟩
         invFun := fun ⟨⟨m, r⟩, ⟨m', x'⟩⟩ => ⟨⟨m, m'⟩, ⟨r, x'⟩⟩
         left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
         right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl } : ((M × M) × (X × X)) ≃ ((M × X) × (M × X)))
      ({ toFun := fun ⟨⟨m, m'⟩, ⟨r, x'⟩⟩ => ⟨⟨m, r⟩, ⟨m', x'⟩⟩
         invFun := fun ⟨⟨m, r⟩, ⟨m', x'⟩⟩ => ⟨⟨m, m'⟩, ⟨r, x'⟩⟩
         left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
         right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl } : ((M × M) × (X × X)) ≃ ((M × X) × (M × X)))
      (classicalCorrState M ⊗ₖ maxEntangledState X) := by
    ext ⟨⟨m₁, r₁⟩, ⟨m'₁, x'₁⟩⟩ ⟨⟨m₂, r₂⟩, ⟨m'₂, x'₂⟩⟩
    simp only [σMR, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eMR_MX, eG, EACQCode.GammaBarIdeal_eq_kronecker, kroneckerMap_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.coe_fn_symm_mk]
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have htr : ∑ x : TA' × TB', pureState code.phiFinal x x = 1 := by
      simpa [Matrix.trace, diag_apply] using
        (isDensityMatrix_pureState code.phiFinal_norm).trace_eq_one
    rw [htr, mul_one]
  have hIdeal1 : mutualInfo σMR = code.C2 + 2 * code.Q2 := by
    have hS : Cslib.Quantum.vonNeumannEntropy σMR = code.C2 := by
      rw [hσMR_eq, vonNeumannEntropy_reindex _
        (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_classicalCorrState (ι := M))
          (isDensityMatrix_maxEntangledState (ι := X))).posSemidef.isHermitian,
        vonNeumannEntropy_kronecker (isDensityMatrix_classicalCorrState (ι := M))
          (isDensityMatrix_maxEntangledState (ι := X)),
        vonNeumannEntropy_classicalCorrState, vonNeumannEntropy_maxEntangledState, add_zero,
        EACQCode.C2_eq_logb]
    have hR : Cslib.Quantum.partialTraceRight σMR = maximallyMixed M ⊗ₖ maximallyMixed X := by
      ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
      rw [hσMR_eq, Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.coe_fn_symm_mk]
      have hM := congrFun (congrFun (partialTraceRight_classicalCorrState (ι := M)) m₁) m₂
      have hX := congrFun (congrFun (partialTraceRight_maxEntangledState (ι := X)) r₁) r₂
      rw [Cslib.Quantum.partialTraceRight_apply] at hM hX
      simp_rw [← Finset.mul_sum, hX, ← Finset.sum_mul, hM]
    have hL : Cslib.Quantum.partialTraceLeft σMR = maximallyMixed M ⊗ₖ maximallyMixed X := by
      ext ⟨m'₁, x'₁⟩ ⟨m'₂, x'₂⟩
      rw [hσMR_eq, Cslib.Quantum.partialTraceLeft_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.coe_fn_symm_mk]
      have hM := congrFun (congrFun (partialTraceLeft_classicalCorrState (ι := M)) m'₁) m'₂
      have hX := congrFun (congrFun (partialTraceLeft_maxEntangledState (ι := X)) x'₁) x'₂
      rw [Cslib.Quantum.partialTraceLeft_apply] at hM hX
      simp_rw [← Finset.mul_sum, hX, ← Finset.sum_mul, hM]
    rw [mutualInfo_eq, hR, hL, hS,
      vonNeumannEntropy_kronecker (isDensityMatrix_maximallyMixed M)
        (isDensityMatrix_maximallyMixed X),
      vonNeumannEntropy_maximallyMixed, vonNeumannEntropy_maximallyMixed,
      EACQCode.C2_eq_logb, EACQCode.Q2_eq_logb]
    ring
  -- Step 1b: AFW continuity bound using `GammaBar_marginal_MR`.
  have hdist1 : traceDistance ρMR σMR ≤ ε := by
    have h1 := traceDistance_partialTraceRight_le (Matrix.reindex eMR_MX eMR_MX code.GammaBar)
      (Matrix.reindex eMR_MX eMR_MX code.GammaBarIdeal)
    rw [traceDistance_reindex eMR_MX] at h1
    exact h1.trans hε
  have hmarg1 : Cslib.Quantum.partialTraceRight ρMR = Cslib.Quantum.partialTraceRight σMR := by
    have hR_σ : Cslib.Quantum.partialTraceRight σMR = maximallyMixed M ⊗ₖ maximallyMixed X := by
      ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
      rw [hσMR_eq, Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.coe_fn_symm_mk]
      have hM := congrFun (congrFun (partialTraceRight_classicalCorrState (ι := M)) m₁) m₂
      have hX := congrFun (congrFun (partialTraceRight_maxEntangledState (ι := X)) r₁) r₂
      rw [Cslib.Quantum.partialTraceRight_apply] at hM hX
      simp_rw [← Finset.mul_sum, hX, ← Finset.sum_mul, hM]
    rw [hR_σ, ← code.GammaBar_marginal_MR]
    ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
    simp [ρMR, Cslib.Quantum.partialTraceRight_apply, eMR_MX, eG, Fintype.sum_prod_type]
  have hAFW1 : code.C2 + 2 * code.Q2 ≤
      mutualInfo ρMR + 2 * ε * (code.C2 + code.Q2) + afwFunc ε := by
    have h := mutualInfo_sub_le_of_same_left_marginal hρMR hσMR hmarg1 hdist1
    have hlog : Real.logb 2 (Fintype.card (M × X)) = code.C2 + code.Q2 := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        EACQCode.C2_eq_logb, EACQCode.Q2_eq_logb]
    rw [hIdeal1, hlog] at h
    linarith
  -- Step 1c: `I(MR : M̂ X̂)_{Γ̄} ≤ I(MR : M̂ X̂ T_B')_{Γ̄}`.
  let eG_dec : ((M × M) × ((X × X) × (TA' × TB'))) ≃ (((M × X) × (M × (X × TB'))) × TA') :=
    { toFun := fun ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨⟨m, r⟩, ⟨m', ⟨x', tb'⟩⟩⟩, ta'⟩
      invFun := fun ⟨⟨⟨m, r⟩, ⟨m', ⟨x', tb'⟩⟩⟩, ta'⟩ => ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩, _⟩ => rfl }
  let ρMR_dec := Cslib.Quantum.partialTraceRight (Matrix.reindex eG_dec eG_dec code.GammaBar)
  have hρMR_dec : IsDensityMatrix ρMR_dec :=
    (isDensityMatrix_reindex eG_dec code.isDensityMatrix_GammaBar).partialTraceRight
  have hStep1c : mutualInfo ρMR ≤ mutualInfo ρMR_dec := by
    let eReg : ((M × X) × (M × (X × TB'))) ≃ ((M × X) × ((M × X) × TB')) :=
      (Equiv.refl (M × X)).prodCongr (Equiv.prodAssoc M X TB').symm
    have hd : IsDensityMatrix (Matrix.reindex eReg eReg ρMR_dec) :=
      isDensityMatrix_reindex eReg hρMR_dec
    have hle := mutualInfo_partialTraceRight_le hd.posSemidef
    have hL : Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
          (Matrix.reindex eReg eReg ρMR_dec)) = ρMR := by
      ext ⟨⟨m₁, r₁⟩, ⟨m'₁, x'₁⟩⟩ ⟨⟨m₂, r₂⟩, ⟨m'₂, x'₂⟩⟩
      simp only [ρMR, ρMR_dec, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, eMR_MX, eG, eG_dec, eReg, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hR : mutualInfo (Matrix.reindex eReg eReg ρMR_dec) = mutualInfo ρMR_dec :=
      mutualInfo_reindex_prod (Equiv.refl (M × X)) (Equiv.prodAssoc M X TB').symm hρMR_dec
    rw [hL, hR] at hle
    exact hle
  -- Step 1d–1e: DPI for `decodeChannel` gives `I(MR : M̂ X̂ T_B')_{Γ̄} ≤ I(MR : V B W T_B)_{Ω̄}`.
  let eOm_MR : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
      (((M × X) × (V × (ιB × (W × TB)))) × TA') :=
    { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨⟨m, r⟩, ⟨v, ⟨b, ⟨w, tb⟩⟩⟩⟩, ta'⟩
      invFun := fun ⟨⟨⟨m, r⟩, ⟨v, ⟨b, ⟨w, tb⟩⟩⟩⟩, ta'⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩, _⟩ => rfl }
  let ωMR_V := Cslib.Quantum.partialTraceRight (Matrix.reindex eOm_MR eOm_MR code.OmegaBar)
  have hωMR_V : IsDensityMatrix ωMR_V :=
    (isDensityMatrix_reindex eOm_MR code.isDensityMatrix_OmegaBar).partialTraceRight
  have hDec_eq : ρMR_dec = code.decodeChannel.tensorIdLeft (M × X) ωMR_V := by
    ext ⟨⟨m₁, r₁⟩, y₁⟩ ⟨⟨m₂, r₂⟩, y₂⟩
    rw [QuantumChannel.tensorIdLeft_apply]
    have hblk : matrixBlock ωMR_V (m₁, r₁) (m₂, r₂) =
        ∑ v : V, ∑ ta' : TA',
          matrixBlock code.OmegaBarCopy ((m₁, v), (r₁, ta')) ((m₂, v), (r₂, ta')) := by
      ext ⟨vHat1, ⟨b₁, ⟨w₁, tb₁⟩⟩⟩ ⟨vHat2, ⟨b₂, ⟨w₂, tb₂⟩⟩⟩
      simp only [ωMR_V, matrixBlock_apply, Cslib.Quantum.partialTraceRight_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, eOm_MR, Equiv.coe_fn_symm_mk,
        Matrix.sum_apply, EACQCode.OmegaBarCopy_apply]
      by_cases hv : vHat1 = vHat2
      · subst hv
        rw [Finset.sum_eq_single vHat1]
        · simp
        · intro v _ hv'
          exact Finset.sum_eq_zero fun ta' _ => by simp [Ne.symm hv']
        · simp
      · have hL0 : ∀ ta' : TA',
            code.OmegaBar (((m₁, vHat1), (r₁, ta', w₁, tb₁)), b₁)
              (((m₂, vHat2), (r₂, ta', w₂, tb₂)), b₂) = 0 := fun ta' =>
          code.OmegaBar_apply_ne_mv (fun h => hv (congrArg Prod.snd h)) _ _ _ _
        simp_rw [hL0, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun ta' _ => ?_
        have hnot : ¬ (vHat1 = v ∧ vHat2 = v) := fun ⟨h1, h2⟩ => hv (h1.trans h2.symm)
        simp [hnot]
    rw [hblk, code.decodeChannel.map_sum]
    simp_rw [code.decodeChannel.map_sum, Matrix.sum_apply]
    rcases y₁ with ⟨m'₁, ⟨x'₁, tb'₁⟩⟩
    rcases y₂ with ⟨m'₂, ⟨x'₂, tb'₂⟩⟩
    simp only [ρMR_dec, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eG_dec, Equiv.coe_fn_symm_mk,
      EACQCode.GammaBar_eq_partialTraceLeft_GammaBarFull,
      Cslib.Quantum.partialTraceLeft_apply, EACQCode.GammaBarFull_apply,
      QuantumChannel.tensorIdLeft_apply]
    exact Finset.sum_comm
  have hStep1de : mutualInfo ρMR_dec ≤ mutualInfo ωMR_V := by
    rw [hDec_eq]
    exact QuantumChannel.mutualInfo_dataProcessing code.decodeChannel hωMR_V
  -- Step 1f: From `OmegaBar_marginal_MRTB`, `I(MR : V B W T_B)_{Ω̄} ≤ I(MR T_B : V B W)_{Ω̄}`.
  let eOm_MRTB : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
      ((((M × X) × TB) × (V × (ιB × W))) × TA') :=
    { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨⟨⟨m, r⟩, tb⟩, ⟨v, ⟨b, w⟩⟩⟩, ta'⟩
      invFun := fun ⟨⟨⟨⟨m, r⟩, tb⟩, ⟨v, ⟨b, w⟩⟩⟩, ta'⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨_, _⟩⟩⟩, _⟩ => rfl }
  let ωMRTB_VBW := Cslib.Quantum.partialTraceRight (Matrix.reindex eOm_MRTB eOm_MRTB code.OmegaBar)
  have hωMRTB_VBW : IsDensityMatrix ωMRTB_VBW :=
    (isDensityMatrix_reindex eOm_MRTB code.isDensityMatrix_OmegaBar).partialTraceRight
  have hStep1f : mutualInfo ωMR_V ≤ mutualInfo ωMRTB_VBW := by
    let eSame : ((M × X) × (V × (ιB × (W × TB)))) ≃ (((M × X) × TB) × (V × (ιB × W))) :=
      { toFun := fun ⟨⟨m, r⟩, ⟨v, ⟨b, ⟨w, tb⟩⟩⟩⟩ => ⟨⟨⟨m, r⟩, tb⟩, ⟨v, ⟨b, w⟩⟩⟩
        invFun := fun ⟨⟨⟨m, r⟩, tb⟩, ⟨v, ⟨b, w⟩⟩⟩ => ⟨⟨m, r⟩, ⟨v, ⟨b, ⟨w, tb⟩⟩⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    have hJoint : Matrix.reindex eSame eSame ωMR_V = ωMRTB_VBW := by
      ext ⟨⟨⟨m₁, r₁⟩, tb₁⟩, ⟨v₁, ⟨b₁, w₁⟩⟩⟩ ⟨⟨⟨m₂, r₂⟩, tb₂⟩, ⟨v₂, ⟨b₂, w₂⟩⟩⟩
      simp [ωMR_V, ωMRTB_VBW, Cslib.Quantum.partialTraceRight_apply, eOm_MR, eOm_MRTB, eSame]
    have hS_joint : Cslib.Quantum.vonNeumannEntropy ωMR_V =
        Cslib.Quantum.vonNeumannEntropy ωMRTB_VBW := by
      rw [← hJoint, vonNeumannEntropy_reindex eSame hωMR_V.posSemidef.isHermitian]
    have hMRTB_eq : Cslib.Quantum.partialTraceRight ωMRTB_VBW =
        (maximallyMixed M ⊗ₖ maximallyMixed X) ⊗ₖ
          Cslib.Quantum.partialTraceLeft (pureState code.phiInit) := by
      rw [← code.OmegaBar_marginal_MRTB]
      ext ⟨⟨m₁, r₁⟩, tb₁⟩ ⟨⟨m₂, r₂⟩, tb₂⟩
      simp only [ωMRTB_VBW, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, eOm_MRTB, Equiv.coe_fn_symm_mk]
      let eSum : ((V × (ιB × W)) × TA') ≃ (V × TA' × W × ιB) :=
        { toFun := fun ⟨⟨v, ⟨b, w⟩⟩, ta'⟩ => ⟨v, ta', w, b⟩
          invFun := fun ⟨v, ta', w, b⟩ => ⟨⟨v, ⟨b, w⟩⟩, ta'⟩
          left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : (V × (ιB × W)) × TA' =>
          code.OmegaBar (((m₁, p.1.1), (r₁, p.2, p.1.2.2, tb₁)), p.1.2.1)
            (((m₂, p.1.1), (r₂, p.2, p.1.2.2, tb₂)), p.1.2.1))
        (fun q : V × TA' × W × ιB =>
          code.OmegaBar (((m₁, q.1), (r₁, q.2.1, q.2.2.1, tb₁)), q.2.2.2)
            (((m₂, q.1), (r₂, q.2.1, q.2.2.1, tb₂)), q.2.2.2))
        (fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    have hMR_eq : Cslib.Quantum.partialTraceRight ωMR_V =
        maximallyMixed M ⊗ₖ maximallyMixed X := by
      have h1 := congrArg Cslib.Quantum.partialTraceRight hMRTB_eq
      rw [EACQCode.partialTraceRight_kronecker
        (isDensityMatrix_pureState code.phiInit_norm).partialTraceLeft] at h1
      rw [← h1]
      ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
      simp only [ωMR_V, ωMRTB_VBW, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, eOm_MR, eOm_MRTB, Equiv.coe_fn_symm_mk]
      let eSub0 : (V × (ιB × (W × TB))) ≃ (TB × (V × (ιB × W))) :=
        { toFun := fun ⟨v, ⟨b, ⟨w, tb⟩⟩⟩ => ⟨tb, ⟨v, ⟨b, w⟩⟩⟩
          invFun := fun ⟨tb, ⟨v, ⟨b, w⟩⟩⟩ => ⟨v, ⟨b, ⟨w, tb⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
      let eSum : ((V × (ιB × (W × TB))) × TA') ≃ ((TB × (V × (ιB × W))) × TA') :=
        eSub0.prodCongr (Equiv.refl TA')
      have hE := Fintype.sum_equiv eSum
        (fun p : (V × (ιB × (W × TB))) × TA' =>
          code.OmegaBar (((m₁, p.1.1), (r₁, p.2, p.1.2.2.1, p.1.2.2.2)), p.1.2.1)
            (((m₂, p.1.1), (r₂, p.2, p.1.2.2.1, p.1.2.2.2)), p.1.2.1))
        (fun q : (TB × (V × (ιB × W))) × TA' =>
          code.OmegaBar (((m₁, q.1.2.1), (r₁, q.2, q.1.2.2.2, q.1.1)), q.1.2.2.1)
            (((m₂, q.1.2.1), (r₂, q.2, q.1.2.2.2, q.1.1)), q.1.2.2.1))
        (fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    have hS_MRTB : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ωMRTB_VBW) =
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ωMR_V) +
          Cslib.Quantum.vonNeumannEntropy
            (Cslib.Quantum.partialTraceLeft (pureState code.phiInit)) := by
      rw [hMRTB_eq, hMR_eq,
        vonNeumannEntropy_kronecker
          (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed M)
            (isDensityMatrix_maximallyMixed X))
          (isDensityMatrix_pureState code.phiInit_norm).partialTraceLeft]
    -- Subadditivity on `ωMR_V`'s right marginal `(V × (B × W)) × T_B`.
    let eSub : (V × (ιB × (W × TB))) ≃ (TB × (V × (ιB × W))) :=
      { toFun := fun ⟨v, ⟨b, ⟨w, tb⟩⟩⟩ => ⟨tb, ⟨v, ⟨b, w⟩⟩⟩
        invFun := fun ⟨tb, ⟨v, ⟨b, w⟩⟩⟩ => ⟨v, ⟨b, ⟨w, tb⟩⟩⟩
        left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    have hsub := vonNeumannEntropy_le_add_marginals
      (isDensityMatrix_reindex eSub hωMR_V.partialTraceLeft)
    rw [vonNeumannEntropy_reindex eSub hωMR_V.partialTraceLeft.posSemidef.isHermitian] at hsub
    have hTB_eq : Cslib.Quantum.partialTraceRight
        (Matrix.reindex eSub eSub (Cslib.Quantum.partialTraceLeft ωMR_V)) =
        Cslib.Quantum.partialTraceLeft (pureState code.phiInit) := by
      have h1 := congrArg Cslib.Quantum.partialTraceLeft hMRTB_eq
      rw [EACQCode.partialTraceLeft_kronecker
        (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed M)
          (isDensityMatrix_maximallyMixed X))] at h1
      rw [← h1]
      ext tb₁ tb₂
      simp only [ωMR_V, ωMRTB_VBW, Cslib.Quantum.partialTraceLeft_apply,
        Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        eSub, eOm_MR, eOm_MRTB, Equiv.coe_fn_symm_mk]
      let eSum : ((V × (ιB × W)) × ((M × X) × TA')) ≃ ((M × X) × ((V × (ιB × W)) × TA')) :=
        { toFun := fun ⟨x, ⟨mr, ta'⟩⟩ => ⟨mr, ⟨x, ta'⟩⟩
          invFun := fun ⟨mr, ⟨x, ta'⟩⟩ => ⟨x, ⟨mr, ta'⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : (V × (ιB × W)) × ((M × X) × TA') =>
          code.OmegaBar (((p.2.1.1, p.1.1), (p.2.1.2, p.2.2, p.1.2.2, tb₁)), p.1.2.1)
            (((p.2.1.1, p.1.1), (p.2.1.2, p.2.2, p.1.2.2, tb₂)), p.1.2.1))
        (fun q : (M × X) × ((V × (ιB × W)) × TA') =>
          code.OmegaBar (((q.1.1, q.2.1.1), (q.1.2, q.2.2, q.2.1.2.2, tb₁)), q.2.1.2.1)
            (((q.1.1, q.2.1.1), (q.1.2, q.2.2, q.2.1.2.2, tb₂)), q.2.1.2.1))
        (fun ⟨_, ⟨_, _⟩⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    have hVBW_eq : Cslib.Quantum.partialTraceLeft
        (Matrix.reindex eSub eSub (Cslib.Quantum.partialTraceLeft ωMR_V)) =
        Cslib.Quantum.partialTraceLeft ωMRTB_VBW := by
      ext ⟨v₁, ⟨b₁, w₁⟩⟩ ⟨v₂, ⟨b₂, w₂⟩⟩
      simp only [ωMR_V, ωMRTB_VBW, Cslib.Quantum.partialTraceLeft_apply,
        Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        eSub, eOm_MR, eOm_MRTB, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hTB_eq, hVBW_eq] at hsub
    rw [mutualInfo_eq, mutualInfo_eq, hS_joint, hS_MRTB]
    linarith
  -- Step 1g: `I(MR T_B : V B W)_{Ω̄} ≤ I(MR T_A' T_B : V B W)_{Ω̄}`.
  let Z := (M × X) × TB
  let eZ_full : (((M × V) × (X × TA' × W × TB)) × ιB) ≃ ((Z × TA') × (V × (ιB × W))) :=
    { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨⟨⟨m, r⟩, tb⟩, ta'⟩, ⟨v, ⟨b, w⟩⟩⟩
      invFun := fun ⟨⟨⟨⟨m, r⟩, tb⟩, ta'⟩, ⟨v, ⟨b, w⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
  let ωZTA_VBW := Matrix.reindex eZ_full eZ_full code.OmegaBar
  have hωZTA_VBW : IsDensityMatrix ωZTA_VBW :=
    isDensityMatrix_reindex eZ_full code.isDensityMatrix_OmegaBar
  have hStep1g : mutualInfo ωMRTB_VBW ≤ mutualInfo ωZTA_VBW := by
    have hle := mutualInfo_partialTraceLeft_le hωZTA_VBW
    dsimp only at hle
    refine le_trans (le_of_eq ?_) hle
    congr 1
  -- Step 1h: 4-term identity `I(Z' : V B W) - I(Z' V W : B) = -S(V|Z') - S(W|Z'V) + S(VW|B)`.
  let Z' := Z × TA'
  -- Group `Ω̄` as `((Z' × V) × W) × B`, whose mutual information equals `mutualInfo code.OmegaBar`.
  let eZ'V : (Z' × (V × (ιB × W))) ≃ ((V × Z') × (ιB × W)) :=
    { toFun := fun ⟨z, ⟨v, ⟨b, w⟩⟩⟩ => ⟨⟨v, z⟩, ⟨b, w⟩⟩
      invFun := fun ⟨⟨v, z⟩, ⟨b, w⟩⟩ => ⟨z, ⟨v, ⟨b, w⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let τVZ' := Cslib.Quantum.partialTraceRight (Matrix.reindex eZ'V eZ'V ωZTA_VBW)
  have hτVZ' : IsDensityMatrix τVZ' :=
    (isDensityMatrix_reindex eZ'V hωZTA_VBW).partialTraceRight
  have hVZ'_nonneg : 0 ≤ condEntropy τVZ' := by
    refine condEntropy_nonneg_of_blockDiag hτVZ' fun v₁ v₂ z₁ z₂ hv => ?_
    simp only [τVZ', ωZTA_VBW, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eZ'V, eZ_full, Equiv.coe_fn_symm_mk]
    refine Finset.sum_eq_zero fun ⟨b, w⟩ _ => ?_
    exact code.OmegaBar_apply_ne_mv (fun h => hv (congrArg Prod.snd h)) _ _ _ _
  have hZ'_eq : Cslib.Quantum.partialTraceLeft τVZ' = Cslib.Quantum.partialTraceRight ωZTA_VBW := by
    ext z₁ z₂
    simp only [τVZ', Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, eZ'V, Equiv.coe_fn_symm_mk,
      Fintype.sum_prod_type]
  -- Next: `W × (V × Z')` marginal for Araki–Lieb `-S(W | Z' V) ≤ S(W)`.
  let eW_VZ' : (Z' × (V × (ιB × W))) ≃ ((W × (V × Z')) × ιB) :=
    { toFun := fun ⟨z, ⟨v, ⟨b, w⟩⟩⟩ => ⟨⟨w, ⟨v, z⟩⟩, b⟩
      invFun := fun ⟨⟨w, ⟨v, z⟩⟩, b⟩ => ⟨z, ⟨v, ⟨b, w⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl }
  let τWVZ' := Cslib.Quantum.partialTraceRight (Matrix.reindex eW_VZ' eW_VZ' ωZTA_VBW)
  have hτWVZ' : IsDensityMatrix τWVZ' :=
    (isDensityMatrix_reindex eW_VZ' hωZTA_VBW).partialTraceRight
  have hAL := neg_entropy_le_condEntropy hτWVZ'
  have hAL_left : Cslib.Quantum.partialTraceLeft τWVZ' = τVZ' := by
    ext ⟨v₁, z₁⟩ ⟨v₂, z₂⟩
    simp only [τWVZ', τVZ', Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      eW_VZ', eZ'V, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hSW_le : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight τWVZ') ≤
      code.Q1 :=
    Cslib.Quantum.vonNeumannEntropy_le_logb_card hτWVZ'.partialTraceRight
  -- Next: `S(V W | B) ≤ S(V) + S(W) ≤ C₁ + Q₁`.
  let eVW_B : (V × (ιB × W)) ≃ ((V × W) × ιB) :=
    { toFun := fun ⟨v, ⟨b, w⟩⟩ => ⟨⟨v, w⟩, b⟩
      invFun := fun ⟨⟨v, w⟩, b⟩ => ⟨v, ⟨b, w⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let τVWB := Matrix.reindex eVW_B eVW_B (Cslib.Quantum.partialTraceLeft ωZTA_VBW)
  have hτVWB : IsDensityMatrix τVWB := isDensityMatrix_reindex eVW_B hωZTA_VBW.partialTraceLeft
  have hSVWB_le : condEntropy τVWB ≤ code.C1 + code.Q1 := by
    have h1 := condEntropy_le_left hτVWB
    have h2 := vonNeumannEntropy_le_add_marginals hτVWB.partialTraceRight
    have hV_le : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceRight τVWB)) ≤ code.C1 :=
      Cslib.Quantum.vonNeumannEntropy_le_logb_card hτVWB.partialTraceRight.partialTraceRight
    have hW_le : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight τVWB)) ≤ code.Q1 :=
      Cslib.Quantum.vonNeumannEntropy_le_logb_card hτVWB.partialTraceRight.partialTraceLeft
    linarith
  -- Relate `τWVZ'` and `Cslib.Quantum.partialTraceLeft τVWB` to `code.OmegaBar`!
  let eToOm : (W × (V × Z')) ≃ ((M × V) × (X × TA' × W × TB)) :=
    { toFun := fun ⟨w, ⟨v, ⟨⟨⟨m, r⟩, tb⟩, ta'⟩⟩⟩ => ⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩
      invFun := fun ⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩ => ⟨w, ⟨v, ⟨⟨⟨m, r⟩, tb⟩, ta'⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  have hRe_Om : Matrix.reindex (eToOm.prodCongr (Equiv.refl ιB)) (eToOm.prodCongr (Equiv.refl ιB))
      (Matrix.reindex eW_VZ' eW_VZ' ωZTA_VBW) = code.OmegaBar := by
    ext ⟨⟨⟨m₁, v₁⟩, ⟨r₁, ta'₁, w₁, tb₁⟩⟩, b₁⟩ ⟨⟨⟨m₂, v₂⟩, ⟨r₂, ta'₂, w₂, tb₂⟩⟩, b₂⟩
    rfl
  have hS_Om : Cslib.Quantum.vonNeumannEntropy ωZTA_VBW =
      @Cslib.Quantum.vonNeumannEntropy _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance) code.OmegaBar := by
    rw [← hRe_Om,
      @vonNeumannEntropy_reindex _ _ _ (@instDecidableEqProd _ _ inferInstance inferInstance) _
        (@instDecidableEqProd _ _ inferInstance inferInstance)
        (eToOm.prodCongr (Equiv.refl ιB)) _
        (isDensityMatrix_reindex eW_VZ' hωZTA_VBW).posSemidef.isHermitian,
      @vonNeumannEntropy_reindex _ _ _ inferInstance _
        (@instDecidableEqProd _ _ inferInstance inferInstance)
        eW_VZ' _ hωZTA_VBW.posSemidef.isHermitian]
  have hSR_Om : Cslib.Quantum.vonNeumannEntropy τWVZ' =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight code.OmegaBar) := by
    have hEq : Matrix.reindex eToOm eToOm τWVZ' =
        Cslib.Quantum.partialTraceRight code.OmegaBar := by
      ext ⟨⟨m₁, v₁⟩, ⟨r₁, ta'₁, w₁, tb₁⟩⟩ ⟨⟨m₂, v₂⟩, ⟨r₂, ta'₂, w₂, tb₂⟩⟩
      simp [τWVZ', ωZTA_VBW, Cslib.Quantum.partialTraceRight_apply, eToOm, eW_VZ', eZ_full]
    rw [← hEq, vonNeumannEntropy_reindex eToOm hτWVZ'.posSemidef.isHermitian]
  have hSB_Om : Cslib.Quantum.partialTraceLeft τVWB =
      Cslib.Quantum.partialTraceLeft code.OmegaBar := by
    ext b₁ b₂
    simp only [τVWB, ωZTA_VBW, Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eVW_B, eZ_full, Equiv.coe_fn_symm_mk]
    let eSum : ((V × W) × Z') ≃ ((M × V) × (X × TA' × W × TB)) :=
      { toFun := fun ⟨⟨v, w⟩, ⟨⟨⟨m, r⟩, tb⟩, ta'⟩⟩ => ⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩
        invFun := fun ⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩ => ⟨⟨v, w⟩, ⟨⟨⟨m, r⟩, tb⟩, ta'⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    have hE := Fintype.sum_equiv eSum
      (fun p : (V × W) × Z' =>
        code.OmegaBar (((p.2.1.1.1, p.1.1), (p.2.1.1.2, p.2.2, p.1.2, p.2.1.2)), b₁)
          (((p.2.1.1.1, p.1.1), (p.2.1.1.2, p.2.2, p.1.2, p.2.1.2)), b₂))
      (fun q : (M × V) × (X × TA' × W × TB) => code.OmegaBar (q, b₁) (q, b₂))
      (fun ⟨⟨_, _⟩, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ => rfl)
    rw [Fintype.sum_prod_type] at hE
    exact hE
  have hS_VWB : Cslib.Quantum.vonNeumannEntropy τVWB =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ωZTA_VBW) :=
    vonNeumannEntropy_reindex eVW_B hωZTA_VBW.partialTraceLeft.posSemidef.isHermitian
  -- Combine the 4-term identity!
  have hStep1h : mutualInfo ωZTA_VBW ≤ mutualInfo code.OmegaBar + code.C1 + 2 * code.Q1 := by
    rw [condEntropy_eq_sub, hZ'_eq] at hVZ'_nonneg
    rw [condEntropy_eq_sub, hAL_left] at hAL
    rw [condEntropy_eq_sub, hS_VWB, hSB_Om] at hSVWB_le
    rw [mutualInfo_eq, mutualInfo_eq, hS_Om, ← hSR_Om]
    linarith
  rw [EACQCode.netC_eq_sub, EACQCode.netQ_eq_sub]
  linarith

/-- Shared intermediate bound for Chains 2 and 3:
`Q₂ + E₂ ≤ S(M V B W T_B)_{Ω̄} - S(Ω̄) + 2ε(Q₂ + log₂ |T_A'|) + g(ε)`. -/
private theorem converse_chain2_intermediate
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    let eOm_MV : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
        ((X × TA') × ((M × V) × (ιB × (W × TB)))) :=
      { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩
        invFun := fun ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }
    code.Q2 + code.E2 ≤
      Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft (Matrix.reindex eOm_MV eOm_MV code.OmegaBar)) -
        @Cslib.Quantum.vonNeumannEntropy _ _
          (@instDecidableEqProd _ _ inferInstance inferInstance) code.OmegaBar +
        2 * ε * (code.Q2 + Real.logb 2 (Fintype.card TA')) + afwFunc ε := by
  intro eOm_MV
  -- Step 2a: `I(R T_A' ⟩ X̂ T_B' M M̂)_{Γ̄_ideal} = Q₂ + E₂`.
  let eG2 : ((M × M) × ((X × X) × (TA' × TB'))) ≃ ((X × TA') × (M × (M × (X × TB')))) :=
    { toFun := fun ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨r, ta'⟩, ⟨m, ⟨m', ⟨x', tb'⟩⟩⟩⟩
      invFun := fun ⟨⟨r, ta'⟩, ⟨m, ⟨m', ⟨x', tb'⟩⟩⟩⟩ => ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }
  let ρ2 := Matrix.reindex eG2 eG2 code.GammaBar
  let σ2 := Matrix.reindex eG2 eG2 code.GammaBarIdeal
  have hρ2 : IsDensityMatrix ρ2 := isDensityMatrix_reindex eG2 code.isDensityMatrix_GammaBar
  have hσ2 : IsDensityMatrix σ2 := isDensityMatrix_reindex eG2 code.isDensityMatrix_GammaBarIdeal
  have hIdeal2 : coherentInfo σ2 = code.Q2 + code.E2 := by
    have hS : Cslib.Quantum.vonNeumannEntropy σ2 = code.C2 := by
      rw [vonNeumannEntropy_reindex eG2 code.isDensityMatrix_GammaBarIdeal.posSemidef.isHermitian,
        EACQCode.GammaBarIdeal_eq_kronecker,
        vonNeumannEntropy_kronecker (isDensityMatrix_classicalCorrState (ι := M))
          (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maxEntangledState (ι := X))
            (isDensityMatrix_pureState code.phiFinal_norm)),
        vonNeumannEntropy_kronecker (isDensityMatrix_maxEntangledState (ι := X))
          (isDensityMatrix_pureState code.phiFinal_norm),
        vonNeumannEntropy_classicalCorrState, vonNeumannEntropy_maxEntangledState,
        vonNeumannEntropy_pureState code.phiFinal_norm, EACQCode.C2_eq_logb]
      ring
    let eR2 : (M × (M × (X × TB'))) ≃ ((M × M) × (X × TB')) :=
      (Equiv.prodAssoc M M (X × TB')).symm
    have hL_eq : Matrix.reindex eR2 eR2 (Cslib.Quantum.partialTraceLeft σ2) =
        classicalCorrState M ⊗ₖ
          (maximallyMixed X ⊗ₖ Cslib.Quantum.partialTraceLeft (pureState code.phiFinal)) := by
      ext ⟨⟨m₁, m'₁⟩, ⟨x'₁, tb'₁⟩⟩ ⟨⟨m₂, m'₂⟩, ⟨x'₂, tb'₂⟩⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Cslib.Quantum.partialTraceLeft_apply,
        σ2, eR2, eG2, EACQCode.GammaBarIdeal_eq_kronecker, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.coe_fn_symm_mk]
      have hX := congrFun (congrFun (partialTraceLeft_maxEntangledState (ι := X)) x'₁) x'₂
      rw [Cslib.Quantum.partialTraceLeft_apply] at hX
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hX]
    have hSL : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ2) =
        code.C2 + code.Q2 + code.E2 := by
      rw [← vonNeumannEntropy_reindex eR2 hσ2.partialTraceLeft.posSemidef.isHermitian, hL_eq,
        vonNeumannEntropy_kronecker (isDensityMatrix_classicalCorrState (ι := M))
          (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed X)
            (isDensityMatrix_pureState code.phiFinal_norm).partialTraceLeft),
        vonNeumannEntropy_kronecker (isDensityMatrix_maximallyMixed X)
          (isDensityMatrix_pureState code.phiFinal_norm).partialTraceLeft,
        vonNeumannEntropy_classicalCorrState, vonNeumannEntropy_maximallyMixed,
        ← vonNeumannEntropy_partialTrace_pureState_eq code.phiFinal,
        EACQCode.C2_eq_logb, EACQCode.Q2_eq_logb, EACQCode.E2_eq_entropy]
      ring
    rw [coherentInfo_eq_sub, hSL, hS]; ring
  -- Step 2b: AFW continuity bound on `coherentInfo`.
  have hStep2b : code.Q2 + code.E2 ≤
      coherentInfo ρ2 + 2 * ε * (code.Q2 + Real.logb 2 (Fintype.card TA')) + afwFunc ε := by
    have hdist2 : traceDistance ρ2 σ2 ≤ ε := by
      rw [traceDistance_reindex eG2]; exact hε
    have h := coherentInfo_sub_le hρ2 hσ2 hdist2
    have hlog : Real.logb 2 (Fintype.card (X × TA')) =
        code.Q2 + Real.logb 2 (Fintype.card TA') := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        EACQCode.Q2_eq_logb]
    rw [hIdeal2, hlog] at h
    linarith
  -- Step 2c: `I(R T_A' ⟩ X̂ T_B' M M̂)_{Γ̄} ≤ I(R T_A' ⟩ X̂ T_B' M M̂ V)_{Γ̄_full}`.
  let eGF2 : (V × ((M × M) × ((X × X) × (TA' × TB')))) ≃
      ((X × TA') × ((M × (M × (X × TB'))) × V)) :=
    { toFun := fun ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩ => ⟨⟨r, ta'⟩, ⟨⟨m, ⟨m', ⟨x', tb'⟩⟩⟩, v⟩⟩
      invFun := fun ⟨⟨r, ta'⟩, ⟨⟨m, ⟨m', ⟨x', tb'⟩⟩⟩, v⟩⟩ => ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _⟩⟩ => rfl }
  let ρ2Full := Matrix.reindex eGF2 eGF2 code.GammaBarFull
  have hρ2Full : IsDensityMatrix ρ2Full :=
    isDensityMatrix_reindex eGF2 code.isDensityMatrix_GammaBarFull
  have hStep2c : coherentInfo ρ2 ≤ coherentInfo ρ2Full := by
    have hle := coherentInfo_partialTraceRight_le hρ2Full.posSemidef
    have hEq : Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm ρ2Full) = ρ2 := by
      ext ⟨⟨r₁, ta'₁⟩, ⟨m₁, ⟨m'₁, ⟨x'₁, tb'₁⟩⟩⟩⟩ ⟨⟨r₂, ta'₂⟩, ⟨m₂, ⟨m'₂, ⟨x'₂, tb'₂⟩⟩⟩⟩
      simp [ρ2, ρ2Full, EACQCode.GammaBar_eq_partialTraceLeft_GammaBarFull,
        Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply, eG2, eGF2]
    rw [hEq] at hle
    exact hle
  -- Step 2d: DPI for `code.decodeChannel.tensorIdLeft (M × V)`!
  let eReg2 : ((M × (M × (X × TB'))) × V) ≃ ((M × V) × (M × (X × TB'))) :=
    { toFun := fun ⟨⟨m, y⟩, v⟩ => ⟨⟨m, v⟩, y⟩
      invFun := fun ⟨⟨m, v⟩, y⟩ => ⟨⟨m, y⟩, v⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eCopy2 : (((M × V) × (X × TA')) × (V × (ιB × (W × TB)))) ≃
      ((X × TA') × ((M × V) × (V × (ιB × (W × TB))))) :=
    { toFun := fun ⟨⟨mv, rt⟩, y⟩ => ⟨rt, ⟨mv, y⟩⟩
      invFun := fun ⟨rt, ⟨mv, y⟩⟩ => ⟨⟨mv, rt⟩, y⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let ωCopy2 := Matrix.reindex eCopy2 eCopy2 code.OmegaBarCopy
  have hωCopy2 : IsDensityMatrix ωCopy2 :=
    isDensityMatrix_reindex eCopy2 code.isDensityMatrix_OmegaBarCopy
  have hDec2 : Matrix.reindex ((Equiv.refl (X × TA')).prodCongr eReg2)
      ((Equiv.refl (X × TA')).prodCongr eReg2) ρ2Full =
      (code.decodeChannel.tensorIdLeft (M × V)).tensorIdLeft (X × TA') ωCopy2 := by
    ext ⟨⟨r₁, ta'₁⟩, ⟨⟨m₁, v₁⟩, ⟨m'₁, ⟨x'₁, tb'₁⟩⟩⟩⟩ ⟨⟨r₂, ta'₂⟩, ⟨⟨m₂, v₂⟩, ⟨m'₂, ⟨x'₂, tb'₂⟩⟩⟩⟩
    rw [QuantumChannel.tensorIdLeft_apply, QuantumChannel.tensorIdLeft_apply]
    have hblk : matrixBlock (matrixBlock ωCopy2 (r₁, ta'₁) (r₂, ta'₂)) (m₁, v₁) (m₂, v₂) =
        matrixBlock code.OmegaBarCopy ((m₁, v₁), (r₁, ta'₁)) ((m₂, v₂), (r₂, ta'₂)) := by
      ext y₁ y₂
      simp [matrixBlock_apply, ωCopy2, eCopy2]
    rw [hblk]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ρ2Full, eReg2, eGF2,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.coe_fn_symm_mk, EACQCode.GammaBarFull_apply,
      QuantumChannel.tensorIdLeft_apply]
  have hStep2d : coherentInfo ρ2Full ≤ coherentInfo ωCopy2 := by
    rw [← coherentInfo_reindex_prod (Equiv.refl (X × TA')) eReg2 hρ2Full, hDec2]
    exact QuantumChannel.coherentInfo_dataProcessing (code.decodeChannel.tensorIdLeft (M × V))
      hωCopy2
  -- Step 2e: Copy isometry invariance `coherentInfo ωCopy2 = S(M V B W T_B)_{Ω̄} - S(Ω̄)`.
  have hS_copy : @Cslib.Quantum.vonNeumannEntropy _ _
        (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ inferInstance inferInstance)) ωCopy2 =
      @Cslib.Quantum.vonNeumannEntropy _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance) code.OmegaBar := by
    rw [@vonNeumannEntropy_reindex _ _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance) _
        (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ inferInstance inferInstance))
        eCopy2 _ code.isDensityMatrix_OmegaBarCopy.posSemidef.isHermitian]
    let eTmp : (((M × V) × (X × TA')) × (V × (ιB × (W × TB)))) ≃
        ((M × V) × (V × ((X × TA') × (ιB × (W × TB))))) :=
      { toFun := fun ⟨⟨mv, rt⟩, ⟨vHat, x⟩⟩ => ⟨mv, ⟨vHat, ⟨rt, x⟩⟩⟩
        invFun := fun ⟨mv, ⟨vHat, ⟨rt, x⟩⟩⟩ => ⟨⟨mv, rt⟩, ⟨vHat, x⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    let eBase : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
        ((M × V) × ((X × TA') × (ιB × (W × TB)))) :=
      { toFun := fun ⟨⟨mv, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨mv, ⟨⟨r, ta'⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩
        invFun := fun ⟨mv, ⟨⟨r, ta'⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩ => ⟨⟨mv, ⟨r, ta', w, tb⟩⟩, b⟩
        left_inv := fun ⟨⟨_, ⟨_, _, _, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }
    rw [← @vonNeumannEntropy_reindex _ _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance) _
        (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ inferInstance
            (@instDecidableEqProd _ _ inferInstance inferInstance)))
        eTmp _ code.isDensityMatrix_OmegaBarCopy.posSemidef.isHermitian,
      ← @vonNeumannEntropy_reindex _ _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance) _
        (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ inferInstance inferInstance))
        eBase _ code.isDensityMatrix_OmegaBar.posSemidef.isHermitian]
    refine @vonNeumannEntropy_copy_classical M V ((X × TA') × (ιB × (W × TB)))
      _ _ _ _ _ (@instDecidableEqProd _ _ inferInstance inferInstance) _
      (isDensityMatrix_reindex eBase code.isDensityMatrix_OmegaBar).posSemidef.isHermitian _ ?_
    intro m₁ m₂ v₁ v₂ vHat1 vHat2 ⟨⟨r₁, ta'₁⟩, ⟨b₁, ⟨w₁, tb₁⟩⟩⟩ ⟨⟨r₂, ta'₂⟩, ⟨b₂, ⟨w₂, tb₂⟩⟩⟩
    simp [eTmp, eBase, EACQCode.OmegaBarCopy_apply]
  have hSL_copy : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ωCopy2) =
      Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Matrix.reindex eOm_MV eOm_MV code.OmegaBar)) := by
    refine vonNeumannEntropy_copy_classical
      ((isDensityMatrix_reindex eOm_MV
        code.isDensityMatrix_OmegaBar).partialTraceLeft.posSemidef.isHermitian) _ ?_
    intro m₁ m₂ v₁ v₂ vHat1 vHat2 ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
    simp only [ωCopy2, Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eCopy2, eOm_MV, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [EACQCode.OmegaBarCopy_apply]
    by_cases h : vHat1 = v₁ ∧ vHat2 = v₂ <;> simp [h]
  conv_rhs at hStep2d => rw [coherentInfo_eq_sub, hSL_copy, hS_copy]
  linarith

/-- **Chain 2 (`eq:converse:Q-E`)** on `code.OmegaBar`:
`Q - E ≤ I(A ⟩ B U)_{Ω̄} + 2ε(Q₂ + log₂ |T_A'|) + g(ε)`. -/
private theorem converse_chain2_omegaBar
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    code.netQ - code.netE ≤
      cqCoherentInfo code.OmegaBar +
        2 * ε * (code.Q2 + Real.logb 2 (Fintype.card TA')) + afwFunc ε := by
  have hmid := converse_chain2_intermediate code hε
  dsimp only at hmid
  let eOm_MV : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
      ((X × TA') × ((M × V) × (ιB × (W × TB)))) :=
    { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩
      invFun := fun ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }
  let τMV := Cslib.Quantum.partialTraceLeft (Matrix.reindex eOm_MV eOm_MV code.OmegaBar)
  have hτMV : IsDensityMatrix τMV :=
    (isDensityMatrix_reindex eOm_MV code.isDensityMatrix_OmegaBar).partialTraceLeft
  -- Regroup `τMV` as `(W × T_B) × ((M × V) × B)` to bound `S(W T_B | M V B) ≤ Q₁ + E₁`.
  let eWT : ((M × V) × (ιB × (W × TB))) ≃ ((W × TB) × ((M × V) × ιB)) :=
    { toFun := fun ⟨mv, ⟨b, wt⟩⟩ => ⟨wt, ⟨mv, b⟩⟩
      invFun := fun ⟨wt, ⟨mv, b⟩⟩ => ⟨mv, ⟨b, wt⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let τWT := Matrix.reindex eWT eWT τMV
  have hτWT : IsDensityMatrix τWT := isDensityMatrix_reindex eWT hτMV
  have hS_τWT : Cslib.Quantum.vonNeumannEntropy τWT = Cslib.Quantum.vonNeumannEntropy τMV :=
    vonNeumannEntropy_reindex eWT hτMV.posSemidef.isHermitian
  have hL_τWT : Cslib.Quantum.partialTraceLeft τWT = cqMarginalUB code.OmegaBar := by
    ext ⟨mv₁, b₁⟩ ⟨mv₂, b₂⟩
    simp only [τWT, τMV, cqMarginalUB_apply, Cslib.Quantum.partialTraceLeft_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, eWT, eOm_MV, Equiv.coe_fn_symm_mk]
    let eSum : ((W × TB) × (X × TA')) ≃ (X × TA' × W × TB) :=
      { toFun := fun ⟨⟨w, tb⟩, ⟨r, ta'⟩⟩ => ⟨r, ta', w, tb⟩
        invFun := fun ⟨r, ta', w, tb⟩ => ⟨⟨w, tb⟩, ⟨r, ta'⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hE := Fintype.sum_equiv eSum
      (fun p : (W × TB) × (X × TA') =>
        code.OmegaBar ((mv₁, (p.2.1, p.2.2, p.1.1, p.1.2)), b₁)
          ((mv₂, (p.2.1, p.2.2, p.1.1, p.1.2)), b₂))
      (fun q : X × TA' × W × TB => code.OmegaBar ((mv₁, q), b₁) ((mv₂, q), b₂))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
    simpa [Fintype.sum_prod_type] using hE
  have hcond_le : condEntropy τWT ≤ code.Q1 + code.E1 := by
    have h1 := condEntropy_le_left hτWT
    have h2 := vonNeumannEntropy_le_add_marginals hτWT.partialTraceRight
    have hW_le : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceRight τWT)) ≤ code.Q1 :=
      Cslib.Quantum.vonNeumannEntropy_le_logb_card hτWT.partialTraceRight.partialTraceRight
    have hTB_eq : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight τWT)) = code.E1 := by
      rw [← OmegaBar_entropy_TB code]
      congr 1
      ext tb₁ tb₂
      simp only [τWT, τMV, Cslib.Quantum.partialTraceLeft_apply,
        Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        eWT, eOm_MV, Equiv.coe_fn_symm_mk]
      let eSum : (W × (((M × V) × ιB) × (X × TA'))) ≃ (M × V × X × TA' × W × ιB) :=
        { toFun := fun ⟨w, ⟨⟨⟨m, v⟩, b⟩, ⟨r, ta'⟩⟩⟩ => ⟨m, v, r, ta', w, b⟩
          invFun := fun ⟨m, v, r, ta', w, b⟩ => ⟨w, ⟨⟨⟨m, v⟩, b⟩, ⟨r, ta'⟩⟩⟩
          left_inv := fun ⟨_, ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : W × (((M × V) × ιB) × (X × TA')) =>
          code.OmegaBar (((p.2.1.1.1, p.2.1.1.2), (p.2.2.1, p.2.2.2, p.1, tb₁)), p.2.1.2)
            (((p.2.1.1.1, p.2.1.1.2), (p.2.2.1, p.2.2.2, p.1, tb₂)), p.2.1.2))
        (fun q : M × V × X × TA' × W × ιB =>
          code.OmegaBar (((q.1, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, tb₁)), q.2.2.2.2.2)
            (((q.1, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, tb₂)), q.2.2.2.2.2))
        (fun ⟨_, ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    linarith
  rw [condEntropy_eq_sub, hS_τWT, hL_τWT] at hcond_le
  rw [cqCoherentInfo_eq_sub code.isDensityMatrix_OmegaBar,
    EACQCode.netQ_eq_sub, EACQCode.netE_eq_sub]
  linarith

/-- **Chain 3 (`eq:converse:C+Q-E`)** on `code.OmegaBar`:
`C + Q - E ≤ I(U : B)_{Ω̄} + I(A ⟩ B U)_{Ω̄} + 2ε(C₂ + Q₂ + log₂ |T_A'|) + 2g(ε)`. -/
private theorem converse_chain3_omegaBar
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    code.netC + code.netQ - code.netE ≤
      mutualInfo (cqMarginalUB code.OmegaBar) + cqCoherentInfo code.OmegaBar +
        2 * ε * (code.C2 + code.Q2 + Real.logb 2 (Fintype.card TA')) + 2 * afwFunc ε := by
  -- Step 3a: `I(M : M̂ X̂ T_B')_{Γ̄_ideal} = C₂`.
  let eG3 : ((M × M) × ((X × X) × (TA' × TB'))) ≃ ((M × (M × (X × TB'))) × (X × TA')) :=
    { toFun := fun ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m, ⟨m', ⟨x', tb'⟩⟩⟩, ⟨r, ta'⟩⟩
      invFun := fun ⟨⟨m, ⟨m', ⟨x', tb'⟩⟩⟩, ⟨r, ta'⟩⟩ => ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, _⟩⟩ => rfl }
  let ρ3 := Cslib.Quantum.partialTraceRight (Matrix.reindex eG3 eG3 code.GammaBar)
  let σ3 := Cslib.Quantum.partialTraceRight (Matrix.reindex eG3 eG3 code.GammaBarIdeal)
  have hρ3 : IsDensityMatrix ρ3 :=
    (isDensityMatrix_reindex eG3 code.isDensityMatrix_GammaBar).partialTraceRight
  have hσ3 : IsDensityMatrix σ3 :=
    (isDensityMatrix_reindex eG3 code.isDensityMatrix_GammaBarIdeal).partialTraceRight
  have hσ3_eq : σ3 = Matrix.reindex (Equiv.prodAssoc M M (X × TB')) (Equiv.prodAssoc M M (X × TB'))
      (classicalCorrState M ⊗ₖ
        (maximallyMixed X ⊗ₖ Cslib.Quantum.partialTraceLeft (pureState code.phiFinal))) := by
    ext ⟨m₁, ⟨m'₁, ⟨x'₁, tb'₁⟩⟩⟩ ⟨m₂, ⟨m'₂, ⟨x'₂, tb'₂⟩⟩⟩
    simp only [σ3, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eG3, EACQCode.GammaBarIdeal_eq_kronecker, kroneckerMap_apply,
      Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Equiv.coe_fn_symm_mk]
    have hX := congrFun (congrFun (partialTraceLeft_maxEntangledState (ι := X)) x'₁) x'₂
    rw [Cslib.Quantum.partialTraceLeft_apply] at hX
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hX, Cslib.Quantum.partialTraceLeft_apply]
  have hIdeal3 : mutualInfo σ3 = code.C2 := by
    let τX := maximallyMixed X ⊗ₖ Cslib.Quantum.partialTraceLeft (pureState code.phiFinal)
    have hτX : IsDensityMatrix τX :=
      EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed X)
        (isDensityMatrix_pureState code.phiFinal_norm).partialTraceLeft
    have hS : Cslib.Quantum.vonNeumannEntropy σ3 =
        code.C2 + Cslib.Quantum.vonNeumannEntropy τX := by
      rw [hσ3_eq, vonNeumannEntropy_reindex _
        (EACQCode.isDensityMatrix_kronecker (isDensityMatrix_classicalCorrState (ι := M))
          hτX).posSemidef.isHermitian,
        vonNeumannEntropy_kronecker (isDensityMatrix_classicalCorrState (ι := M)) hτX,
        vonNeumannEntropy_classicalCorrState, EACQCode.C2_eq_logb]
    have hR : Cslib.Quantum.partialTraceRight σ3 = maximallyMixed M := by
      ext m₁ m₂
      rw [hσ3_eq, Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply]
      have htr : ∑ x : X, ∑ tb' : TB',
          maximallyMixed X x x * Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' =
            1 := by
        simpa [Matrix.trace, diag_apply, Fintype.sum_prod_type, τX, kroneckerMap_apply] using
          hτX.trace_eq_one
      have hinner (m' : M) :
          ∑ x : X, ∑ tb' : TB', classicalCorrState M (m₁, m') (m₂, m') *
            (maximallyMixed X x x *
              Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb') =
            classicalCorrState M (m₁, m') (m₂, m') := by
        calc
          ∑ x : X, ∑ tb' : TB', classicalCorrState M (m₁, m') (m₂, m') *
              (maximallyMixed X x x *
                Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb')
              = ∑ x : X, classicalCorrState M (m₁, m') (m₂, m') *
                  ∑ tb' : TB', maximallyMixed X x x *
                    Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' :=
                sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = classicalCorrState M (m₁, m') (m₂, m') *
                ∑ x : X, ∑ tb' : TB', maximallyMixed X x x *
                  Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' :=
                (Finset.mul_sum _ _ _).symm
          _ = classicalCorrState M (m₁, m') (m₂, m') := by rw [htr, mul_one]
      simp_rw [hinner]
      have hM := congrFun (congrFun (partialTraceRight_classicalCorrState (ι := M)) m₁) m₂
      simpa [Cslib.Quantum.partialTraceRight_apply] using hM
    have hL : Cslib.Quantum.partialTraceLeft σ3 = maximallyMixed M ⊗ₖ τX := by
      ext ⟨m'₁, y₁⟩ ⟨m'₂, y₂⟩
      rw [hσ3_eq, Cslib.Quantum.partialTraceLeft_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Equiv.prodAssoc_symm_apply]
      rw [← Finset.sum_mul]
      have hM := congrFun (congrFun (partialTraceLeft_classicalCorrState (ι := M)) m'₁) m'₂
      rw [Cslib.Quantum.partialTraceLeft_apply] at hM
      rw [hM]; rfl
    rw [mutualInfo_eq, hS, hR, hL,
      vonNeumannEntropy_kronecker (isDensityMatrix_maximallyMixed M) hτX,
      vonNeumannEntropy_maximallyMixed, EACQCode.C2_eq_logb]
    ring
  -- Step 3b: AFW continuity bound on `I(M : M̂ X̂ T_B')`.
  have hdist3 : traceDistance ρ3 σ3 ≤ ε := by
    have h1 := traceDistance_partialTraceRight_le (Matrix.reindex eG3 eG3 code.GammaBar)
      (Matrix.reindex eG3 eG3 code.GammaBarIdeal)
    rw [traceDistance_reindex eG3] at h1
    exact h1.trans hε
  have hmarg3 : Cslib.Quantum.partialTraceRight ρ3 = Cslib.Quantum.partialTraceRight σ3 := by
    have hR_σ : Cslib.Quantum.partialTraceRight σ3 = maximallyMixed M := by
      ext m₁ m₂
      rw [hσ3_eq, Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply]
      have hτX : IsDensityMatrix
          (maximallyMixed X ⊗ₖ Cslib.Quantum.partialTraceLeft (pureState code.phiFinal)) :=
        EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed X)
          (isDensityMatrix_pureState code.phiFinal_norm).partialTraceLeft
      have htr : ∑ x : X, ∑ tb' : TB',
          maximallyMixed X x x * Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' =
            1 := by
        simpa [Matrix.trace, diag_apply, Fintype.sum_prod_type, kroneckerMap_apply] using
          hτX.trace_eq_one
      have hinner (m' : M) :
          ∑ x : X, ∑ tb' : TB', classicalCorrState M (m₁, m') (m₂, m') *
            (maximallyMixed X x x *
              Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb') =
            classicalCorrState M (m₁, m') (m₂, m') := by
        calc
          ∑ x : X, ∑ tb' : TB', classicalCorrState M (m₁, m') (m₂, m') *
              (maximallyMixed X x x *
                Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb')
              = ∑ x : X, classicalCorrState M (m₁, m') (m₂, m') *
                  ∑ tb' : TB', maximallyMixed X x x *
                    Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' :=
                sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = classicalCorrState M (m₁, m') (m₂, m') *
                ∑ x : X, ∑ tb' : TB', maximallyMixed X x x *
                  Cslib.Quantum.partialTraceLeft (pureState code.phiFinal) tb' tb' :=
                (Finset.mul_sum _ _ _).symm
          _ = classicalCorrState M (m₁, m') (m₂, m') := by rw [htr, mul_one]
      simp_rw [hinner]
      have hM := congrFun (congrFun (partialTraceRight_classicalCorrState (ι := M)) m₁) m₂
      simpa [Cslib.Quantum.partialTraceRight_apply] using hM
    have hR_ρ : Cslib.Quantum.partialTraceRight ρ3 = maximallyMixed M := by
      have hMR := congrArg Cslib.Quantum.partialTraceRight code.GammaBar_marginal_MR
      rw [EACQCode.partialTraceRight_kronecker (isDensityMatrix_maximallyMixed X)] at hMR
      rw [← hMR]
      ext m₁ m₂
      simp only [ρ3, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, eG3, Equiv.coe_fn_symm_mk]
      let eSum : ((M × (X × TB')) × (X × TA')) ≃ (X × ((M × X) × (TA' × TB'))) :=
        { toFun := fun ⟨⟨m', ⟨x', tb'⟩⟩, ⟨r, ta'⟩⟩ => ⟨r, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩
          invFun := fun ⟨r, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m', ⟨x', tb'⟩⟩, ⟨r, ta'⟩⟩
          left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : (M × (X × TB')) × (X × TA') =>
          code.GammaBar ((m₁, p.1.1), ((p.2.1, p.1.2.1), (p.2.2, p.1.2.2)))
            ((m₂, p.1.1), ((p.2.1, p.1.2.1), (p.2.2, p.1.2.2))))
        (fun q : X × ((M × X) × (TA' × TB')) =>
          code.GammaBar ((m₁, q.2.1.1), ((q.1, q.2.1.2), (q.2.2.1, q.2.2.2)))
            ((m₂, q.2.1.1), ((q.1, q.2.1.2), (q.2.2.1, q.2.2.2))))
        (fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    rw [hR_ρ, hR_σ]
  have hStep3b : code.C2 ≤ mutualInfo ρ3 + 2 * ε * code.C2 + afwFunc ε := by
    have h := mutualInfo_sub_le_of_same_left_marginal hρ3 hσ3 hmarg3 hdist3
    rw [hIdeal3] at h
    rw [EACQCode.C2_eq_logb] at h ⊢
    linarith
  -- Step 3c: `I(M : M̂ X̂ T_B')_{Γ̄} ≤ I(M V : M̂ X̂ T_B')_{Γ̄_full}`.
  let eGF3 : (V × ((M × M) × ((X × X) × (TA' × TB')))) ≃
      (((M × V) × (M × (X × TB'))) × (X × TA')) :=
    { toFun := fun ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨m', ⟨x', tb'⟩⟩⟩, ⟨r, ta'⟩⟩
      invFun := fun ⟨⟨⟨m, v⟩, ⟨m', ⟨x', tb'⟩⟩⟩, ⟨r, ta'⟩⟩ => ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, _⟩⟩ => rfl }
  let ρ3Full := Cslib.Quantum.partialTraceRight (Matrix.reindex eGF3 eGF3 code.GammaBarFull)
  have hρ3Full : IsDensityMatrix ρ3Full :=
    (isDensityMatrix_reindex eGF3 code.isDensityMatrix_GammaBarFull).partialTraceRight
  have hStep3c : mutualInfo ρ3 ≤ mutualInfo ρ3Full := by
    have hle := mutualInfo_partialTraceLeft_le hρ3Full
    dsimp only at hle
    refine le_trans (le_of_eq ?_) hle
    congr 1
    ext ⟨m₁, ⟨m'₁, ⟨x'₁, tb'₁⟩⟩⟩ ⟨m₂, ⟨m'₂, ⟨x'₂, tb'₂⟩⟩⟩
    simp only [ρ3, ρ3Full, EACQCode.GammaBar_eq_partialTraceLeft_GammaBarFull,
      Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, eG3, eGF3, Equiv.coe_fn_symm_mk]
    exact Finset.sum_comm
  -- Step 3d: DPI for `decodeChannel`: `I(M V : M̂ X̂ T_B')_{Γ̄_full} ≤ I(M V : V̂ B W T_B)`.
  let eCopy3 : (((M × V) × (X × TA')) × (V × (ιB × (W × TB)))) ≃
      (((M × V) × (V × (ιB × (W × TB)))) × (X × TA')) :=
    { toFun := fun ⟨⟨mv, rt⟩, y⟩ => ⟨⟨mv, y⟩, rt⟩
      invFun := fun ⟨⟨mv, y⟩, rt⟩ => ⟨⟨mv, rt⟩, y⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let ωCopy3 := Cslib.Quantum.partialTraceRight (Matrix.reindex eCopy3 eCopy3 code.OmegaBarCopy)
  have hωCopy3 : IsDensityMatrix ωCopy3 :=
    (isDensityMatrix_reindex eCopy3 code.isDensityMatrix_OmegaBarCopy).partialTraceRight
  have hDec3 : ρ3Full = code.decodeChannel.tensorIdLeft (M × V) ωCopy3 := by
    ext ⟨⟨m₁, v₁⟩, ⟨m'₁, ⟨x'₁, tb'₁⟩⟩⟩ ⟨⟨m₂, v₂⟩, ⟨m'₂, ⟨x'₂, tb'₂⟩⟩⟩
    rw [QuantumChannel.tensorIdLeft_apply]
    have hblk : matrixBlock ωCopy3 (m₁, v₁) (m₂, v₂) =
        ∑ rt : X × TA', matrixBlock code.OmegaBarCopy ((m₁, v₁), rt) ((m₂, v₂), rt) := by
      ext y₁ y₂
      simp [ωCopy3, matrixBlock_apply, Cslib.Quantum.partialTraceRight_apply, eCopy3,
        Matrix.sum_apply]
    rw [hblk, code.decodeChannel.map_sum, Matrix.sum_apply]
    simp only [ρ3Full, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eGF3, Equiv.coe_fn_symm_mk, EACQCode.GammaBarFull_apply,
      QuantumChannel.tensorIdLeft_apply]
  have hStep3d : mutualInfo ρ3Full ≤ mutualInfo ωCopy3 := by
    rw [hDec3]
    exact QuantumChannel.mutualInfo_dataProcessing code.decodeChannel hωCopy3
  -- Step 3e: Relate `I(M V : V̂ B W T_B)_{Ω̄_copy}` to `S(M V) + S(B W T_B) - S(M V B W T_B) + C₁`.
  let eOm_MV : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
      ((X × TA') × ((M × V) × (ιB × (W × TB)))) :=
    { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩
      invFun := fun ⟨⟨r, ta'⟩, ⟨⟨m, v⟩, ⟨b, ⟨w, tb⟩⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }
  let τMV := Cslib.Quantum.partialTraceLeft (Matrix.reindex eOm_MV eOm_MV code.OmegaBar)
  have hτMV : IsDensityMatrix τMV :=
    (isDensityMatrix_reindex eOm_MV code.isDensityMatrix_OmegaBar).partialTraceLeft
  have hS_copy3 : Cslib.Quantum.vonNeumannEntropy ωCopy3 = Cslib.Quantum.vonNeumannEntropy τMV := by
    refine vonNeumannEntropy_copy_classical hτMV.posSemidef.isHermitian ωCopy3 ?_
    intro m₁ m₂ v₁ v₂ vHat1 vHat2 ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
    simp only [ωCopy3, τMV, Cslib.Quantum.partialTraceRight_apply,
      Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      eCopy3, eOm_MV, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [EACQCode.OmegaBarCopy_apply]
    by_cases h : vHat1 = v₁ ∧ vHat2 = v₂ <;> simp [h]
  have hR_copy3 : Cslib.Quantum.partialTraceRight ωCopy3 =
      Cslib.Quantum.partialTraceRight (cqMarginalUB code.OmegaBar) := by
    ext ⟨m₁, v₁⟩ ⟨m₂, v₂⟩
    simp only [ωCopy3, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eCopy3, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [cqMarginalUB_apply]
    by_cases hv : v₁ = v₂
    · subst hv
      rw [Finset.sum_eq_single v₁]
      · simp_rw [EACQCode.OmegaBarCopy_apply, and_self, ite_true]
        let eSum : ((ιB × (W × TB)) × (X × TA')) ≃ (ιB × (X × TA' × W × TB)) :=
          { toFun := fun ⟨⟨b, ⟨w, tb⟩⟩, ⟨r, ta'⟩⟩ => ⟨b, ⟨r, ta', w, tb⟩⟩
            invFun := fun ⟨b, ⟨r, ta', w, tb⟩⟩ => ⟨⟨b, ⟨w, tb⟩⟩, ⟨r, ta'⟩⟩
            left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
        have hE := Fintype.sum_equiv eSum
          (fun p : (ιB × (W × TB)) × (X × TA') =>
            code.OmegaBar (((m₁, v₁), (p.2.1, p.2.2, p.1.2.1, p.1.2.2)), p.1.1)
              (((m₂, v₁), (p.2.1, p.2.2, p.1.2.1, p.1.2.2)), p.1.1))
          (fun q : ιB × (X × TA' × W × TB) =>
            code.OmegaBar (((m₁, v₁), q.2), q.1) (((m₂, v₁), q.2), q.1))
          (fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl)
        simpa [Fintype.sum_prod_type] using hE
      · intro vHat _ hvHat
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ?_
        simp [EACQCode.OmegaBarCopy_apply, hvHat]
      · simp
    · have hL0 : ∑ vHat : V, ∑ b : ιB, ∑ w : W, ∑ tb : TB, ∑ r : X, ∑ ta' : TA',
          code.OmegaBarCopy (((m₁, v₁), (r, ta')), (vHat, (b, (w, tb))))
            (((m₂, v₂), (r, ta')), (vHat, (b, (w, tb)))) = 0 :=
        Finset.sum_eq_zero fun vHat _ => Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun tb _ =>
            Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ta' _ => by
              rw [EACQCode.OmegaBarCopy_apply]
              have hnot : ¬ (vHat = v₁ ∧ vHat = v₂) := fun ⟨h1, h2⟩ => hv (h1.symm.trans h2)
              simp [hnot]
      have hR0 : ∑ b : ιB, ∑ a : X × TA' × W × TB,
          code.OmegaBar (((m₁, v₁), a), b) (((m₂, v₂), a), b) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ =>
          code.OmegaBar_apply_ne_mv (fun h => hv (congrArg Prod.snd h)) _ _ _ _
      rw [hL0, hR0]
  have hL_sub : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ωCopy3) ≤
      code.C1 + Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft τMV) := by
    have hsub := vonNeumannEntropy_le_add_marginals hωCopy3.partialTraceLeft
    have hV_le : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceLeft ωCopy3)) ≤ code.C1 :=
      Cslib.Quantum.vonNeumannEntropy_le_logb_card hωCopy3.partialTraceLeft.partialTraceRight
    have hBWT_eq : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceLeft ωCopy3) =
        Cslib.Quantum.partialTraceLeft τMV := by
      ext ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
      simp only [ωCopy3, τMV, Cslib.Quantum.partialTraceLeft_apply,
        Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        eCopy3, eOm_MV, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single v]
      · simp_rw [EACQCode.OmegaBarCopy_apply, and_self, ite_true]
      · intro vHat _ hvHat
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ta' _ => ?_
        simp [EACQCode.OmegaBarCopy_apply, hvHat]
      · simp
    rw [hBWT_eq] at hsub
    linarith
  have hStep3e : mutualInfo ωCopy3 ≤
      Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceRight (cqMarginalUB code.OmegaBar)) +
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft τMV) -
        Cslib.Quantum.vonNeumannEntropy τMV + code.C1 := by
    rw [mutualInfo_eq, hR_copy3, hS_copy3]
    linarith
  -- Step 3f: Bound `S(B W T_B) - S(B) = S(W T_B | B) ≤ Q₁ + E₁`.
  let τBWT := Matrix.reindex (Equiv.prodComm ιB (W × TB)) (Equiv.prodComm ιB (W × TB))
    (Cslib.Quantum.partialTraceLeft τMV)
  have hτBWT : IsDensityMatrix τBWT :=
    isDensityMatrix_reindex (Equiv.prodComm ιB (W × TB)) hτMV.partialTraceLeft
  have hBWT_cond : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft τMV) -
      Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (cqMarginalUB code.OmegaBar)) ≤ code.Q1 + code.E1 := by
    have h1 := condEntropy_le_left hτBWT
    have h2 := vonNeumannEntropy_le_add_marginals hτBWT.partialTraceRight
    have hW_le : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceRight τBWT)) ≤ code.Q1 :=
      Cslib.Quantum.vonNeumannEntropy_le_logb_card hτBWT.partialTraceRight.partialTraceRight
    have hTB_eq : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight τBWT)) = code.E1 := by
      rw [← OmegaBar_entropy_TB code]
      congr 1
      ext tb₁ tb₂
      simp only [τBWT, τMV, Cslib.Quantum.partialTraceLeft_apply,
        Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, eOm_MV, Equiv.coe_fn_symm_mk]
      let eSum : (W × (ιB × ((M × V) × (X × TA')))) ≃ (M × V × X × TA' × W × ιB) :=
        { toFun := fun ⟨w, ⟨b, ⟨⟨m, v⟩, ⟨r, ta'⟩⟩⟩⟩ => ⟨m, v, r, ta', w, b⟩
          invFun := fun ⟨m, v, r, ta', w, b⟩ => ⟨w, ⟨b, ⟨⟨m, v⟩, ⟨r, ta'⟩⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : W × (ιB × ((M × V) × (X × TA'))) =>
          code.OmegaBar (((p.2.2.1.1, p.2.2.1.2), (p.2.2.2.1, p.2.2.2.2, p.1, tb₁)), p.2.1)
            (((p.2.2.1.1, p.2.2.1.2), (p.2.2.2.1, p.2.2.2.2, p.1, tb₂)), p.2.1))
        (fun q : M × V × X × TA' × W × ιB =>
          code.OmegaBar (((q.1, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, tb₁)), q.2.2.2.2.2)
            (((q.1, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, tb₂)), q.2.2.2.2.2))
        (fun ⟨_, ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    have hB_eq : Cslib.Quantum.partialTraceLeft τBWT =
        Cslib.Quantum.partialTraceLeft (cqMarginalUB code.OmegaBar) := by
      ext b₁ b₂
      simp only [τBWT, τMV, Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, eOm_MV,
        Equiv.coe_fn_symm_mk]
      simp_rw [cqMarginalUB_apply]
      let eSum : ((W × TB) × ((M × V) × (X × TA'))) ≃ ((M × V) × (X × TA' × W × TB)) :=
        { toFun := fun ⟨⟨w, tb⟩, ⟨mv, ⟨r, ta'⟩⟩⟩ => ⟨mv, ⟨r, ta', w, tb⟩⟩
          invFun := fun ⟨mv, ⟨r, ta', w, tb⟩⟩ => ⟨⟨w, tb⟩, ⟨mv, ⟨r, ta'⟩⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
      have hE := Fintype.sum_equiv eSum
        (fun p : (W × TB) × ((M × V) × (X × TA')) =>
          code.OmegaBar ((p.2.1, (p.2.2.1, p.2.2.2, p.1.1, p.1.2)), b₁)
            ((p.2.1, (p.2.2.1, p.2.2.2, p.1.1, p.1.2)), b₂))
        (fun q : (M × V) × (X × TA' × W × TB) =>
          code.OmegaBar (q, b₁) (q, b₂))
        (fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl)
      simpa [Fintype.sum_prod_type] using hE
    rw [condEntropy_eq_sub,
      vonNeumannEntropy_reindex (Equiv.prodComm ιB (W × TB))
        hτMV.partialTraceLeft.posSemidef.isHermitian,
      hB_eq] at h1
    linarith
  -- Combine Chain 3 with `converse_chain2_intermediate`: `S(τMV)` cancels identically!
  have hmid := converse_chain2_intermediate code hε
  dsimp only at hmid
  rw [mutualInfo_eq, cqCoherentInfo_eq_sub code.isDensityMatrix_OmegaBar,
    EACQCode.netC_eq_sub, EACQCode.netQ_eq_sub, EACQCode.netE_eq_sub]
  linarith

/-- **Theorem 5** (`thm:converse`, `main.tex:509-606`):
**Capacity region one-shot converse bound**.
For any catalytic EACQ code with error `ε` over a quantum channel `N`, there exists a finite
classical–quantum ensemble `{(p(u), φ_u^{AA'})}` of pure states with `|A| = |A'|` such that the
output state `σ^{UAB} = cqChannelOutput N p φ` satisfies
- `C + 2 Q ≤ I(U A : B)_σ + 2 ε (C₂ + Q₂) + g(ε)`,
- `Q - E ≤ I(A ⟩ B U)_σ + 2 ε (Q₂ + log₂ |T_A'|) + g(ε)`,
- `C + Q - E ≤ I(U : B)_σ + I(A ⟩ B U)_σ + 2 ε (C₂ + Q₂ + log₂ |T_A'|) + 2 g(ε)`. -/
theorem thm_converse
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (φ : Fin k → EuclideanSpace ℂ (ιA × ιA)),
      (∀ u, 0 ≤ p u) ∧ (∑ u, p u = 1) ∧ (∀ u, ‖φ u‖ = 1) ∧
      let σ := cqChannelOutput N p φ
      code.netC + 2 * code.netQ ≤
          mutualInfo σ + 2 * ε * (code.C2 + code.Q2) + afwFunc ε ∧
      code.netQ - code.netE ≤
          cqCoherentInfo σ + 2 * ε * (code.Q2 + Real.logb 2 (Fintype.card TA')) + afwFunc ε ∧
      code.netC + code.netQ - code.netE ≤
          mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ +
            2 * ε * (code.C2 + code.Q2 + Real.logb 2 (Fintype.card TA')) + 2 * afwFunc ε := by
  have hc1 := converse_chain1_omegaBar code hε
  have hc2 := converse_chain2_omegaBar code hε
  have hc3 := converse_chain3_omegaBar code hε
  obtain ⟨k, p, φ, hp0, hp1, hφ, hmi, hcoh, hsum⟩ :=
    exists_pure_ensemble_improvement N code.mvProb_nonneg code.sum_mvProb
      (fun mv => code.isDensityMatrix_encState mv.1 mv.2)
  rw [← code.OmegaBar_eq_blockDiag] at hmi hcoh hsum
  exact ⟨k, p, φ, hp0, hp1, hφ, by linarith, by linarith, by linarith⟩

/-- Zero-error specialization of Theorem 5 (`main.tex:609-617`): any zero-error EACQ code (`ε = 0`)
over `N` has net rate triple `(C, Q, E) ∈ oneShotRateRegion N`. -/
theorem thm_converse_zero_error
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (h0 : code.HasError 0) :
    (code.netC, code.netQ, code.netE) ∈ oneShotRateRegion N := by
  obtain ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩ := thm_converse code h0
  simp only [mul_zero, zero_mul, add_zero, afwFunc_zero] at h1 h2 h3
  exact ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩

end ConverseProof

end Papers.arxiv_2202_02184
