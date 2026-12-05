module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.PetzContinuity

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

/-!
# Multipartite Quantum Markov Chain Petz Continuity

Formalizes the multipartite Petz-chain telescoping continuity estimate from Section 4.2
(`main.tex` L1069–1094) of Li Gao and Nengkun Yu, *Sample optimal tomography of quantum Markov
chains* (`arXiv:2209.02240`), together with `normalizeSubState` (for converting potentially
sub-normalized Petz reconstructions from singular estimated marginals into valid density matrices
without losing fidelity or doubling trace error):

* `normalizeSubState`, `isDensityMatrix_normalizeSubState`,
  `re_trace_le_rootFidelity_normalizeSubState`, and `traceNorm_sub_normalizeSubState_le`.
* Consistent-marginal identities for `multipartitePairMarginal` and `multipartiteSiteMarginal`.
* Recursive Petz-chain factor `multipartitePetzFactor` and its unconditional singular-marginal
  3D Minkowski telescoping bound (`multipartite_petz_factor_telescoping`).
* **Multipartite Petz Fidelity Continuity** (`multipartite_petz_fidelity` and
  `multipartite_petz_fidelity_normalized`): for any `(m + 2)`-partite quantum Markov chain `ρ`
  and estimated adjacent bipartite marginals `σPairs` with `F(ρ_{i,i+1}, σ_{i,i+1}) ≥ 1 - δ_i`,
  `F(ρ, σ̂) ≥ 1 - 8 (∑_i √δ_i)²`, holding unconditionally even for singular marginals.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder

namespace Papers.arxiv_2209_02240

/-! ### Sub-state normalization preserving fidelity and trace distance -/

section SubStateNormalization

/-- Convert a positive semidefinite sub-state `ρ` (`Tr(ρ) ≤ 1`) into a density matrix by adding
`(1 - Tr(ρ)) • (I / d)`. If `Tr(ρ) > 1`, falls back to `maximallyMixed ι`. -/
@[expose] noncomputable def normalizeSubState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if ρ.trace.re ≤ 1 then
    ρ + ((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι
  else
    maximallyMixed ι

/-- For any positive semidefinite matrix `ρ`, `normalizeSubState ρ` is a density matrix. -/
theorem isDensityMatrix_normalizeSubState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    IsDensityMatrix (normalizeSubState ρ) := by
  unfold normalizeSubState
  split_ifs with hle
  · have hnn : (0 : ℝ) ≤ 1 - ρ.trace.re := sub_nonneg.mpr hle
    have hmm := isDensityMatrix_maximallyMixed ι
    have hadd_psd : (ρ + ((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι).PosSemidef := by
      have hsmul : (((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι).PosSemidef := by
        have heq : (((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι) =
            (1 - ρ.trace.re) • maximallyMixed ι := by
          ext i j; simp [Complex.real_smul]
        rw [heq]
        exact hmm.posSemidef.smul hnn
      exact hρ.add hsmul
    refine ⟨hadd_psd, ?_⟩
    have htr_im : ρ.trace.im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
    have htr_eq : ρ.trace = (ρ.trace.re : ℂ) := Complex.ext rfl (by simp [htr_im])
    rw [trace_add, trace_smul, smul_eq_mul, hmm.trace_eq_one, mul_one, htr_eq,
      Complex.ofReal_re, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · exact isDensityMatrix_maximallyMixed ι

/-- Adding a PSD remainder to `Y * Yᴴ` can only increase fidelity: for `X * Xᴴ = τ`, `Y * Yᴴ = ρ`,
and `ρ.trace.re ≤ 1`, `Re Tr(Xᴴ Y) ≤ F(τ, normalizeSubState ρ)`. -/
theorem re_trace_le_rootFidelity_normalizeSubState {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [Nonempty ι]
    {X Y : Matrix ι κ ℂ} (htr : (Y * Yᴴ).trace.re ≤ 1) :
    (Xᴴ * Y).trace.re ≤ rootFidelity (X * Xᴴ) (normalizeSubState (Y * Yᴴ)) := by
  let C : Matrix ι ι ℂ := ((1 - (Y * Yᴴ).trace.re : ℝ) : ℂ) • maximallyMixed ι
  have hC : C.PosSemidef := by
    have hnn : (0 : ℝ) ≤ 1 - (Y * Yᴴ).trace.re := sub_nonneg.mpr htr
    have heq : C = (1 - (Y * Yᴴ).trace.re) • maximallyMixed ι := by
      ext i j; simp [C, Complex.real_smul]
    rw [heq]
    exact (isDensityMatrix_maximallyMixed ι).posSemidef.smul hnn
  have hnorm : normalizeSubState (Y * Yᴴ) = Y * Yᴴ + C := by
    simp only [normalizeSubState, htr, ↓reduceIte, C]
  let X' : Matrix ι (κ ⊕ ι) ℂ := Matrix.of fun i s => Sum.elim (X i) (fun _ => 0) s
  let W : Matrix ι (κ ⊕ ι) ℂ := Matrix.of fun i s => Sum.elim (Y i) (CFC.sqrt C i) s
  have hXX : X' * X'ᴴ = X * Xᴴ := by
    ext i j
    simp [X', Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type]
  have hWW : W * Wᴴ = Y * Yᴴ + C := by
    have hCs : (CFC.sqrt C)ᴴ = CFC.sqrt C :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
    have hCsq : CFC.sqrt C * (CFC.sqrt C)ᴴ = C := by
      rw [hCs, CFC.sqrt_mul_sqrt_self C hC.nonneg]
    ext i j
    have hpt := congrFun (congrFun hCsq i) j
    simp only [W, Matrix.mul_apply, Matrix.add_apply, conjTranspose_apply, of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simpa [Matrix.mul_apply, conjTranspose_apply] using
      congrArg ((∑ x : κ, Y i x * star (Y j x)) + ·) hpt
  have htr_eq : (X'ᴴ * W).trace = (Xᴴ * Y).trace := by
    simp [X', W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Fintype.sum_sum_type]
  have hfid := re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose X' W
  rw [hXX, hWW, ← hnorm, htr_eq] at hfid
  exact hfid

/-- For any density matrix `τ` and sub-normalized matrix `ρ` (`Tr(ρ).re ≤ 1`),
`‖τ - normalizeSubState ρ‖₁ ≤ 2 ‖τ - ρ‖₁`. -/
theorem traceNorm_sub_normalizeSubState_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {τ ρ : Matrix ι ι ℂ} (hτ : IsDensityMatrix τ) (htr : ρ.trace.re ≤ 1) :
    (τ - normalizeSubState ρ).traceNorm ≤ 2 * (τ - ρ).traceNorm := by
  have hnorm : normalizeSubState ρ = ρ + ((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι := by
    simp [normalizeSubState, htr]
  have hnn : (0 : ℝ) ≤ 1 - ρ.trace.re := sub_nonneg.mpr htr
  have hsplit : τ - normalizeSubState ρ =
      (τ - ρ) + (-(((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι)) := by
    rw [hnorm]; abel
  have htri : (τ - normalizeSubState ρ).traceNorm ≤
      (τ - ρ).traceNorm + (-(((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι)).traceNorm := by
    rw [hsplit, ← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm,
      ← schattenNorm_one_eq_traceNorm]
    exact schattenNorm_add_le 1 _ _
  have hneg_smul : (-(((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι)).traceNorm =
      1 - ρ.trace.re := by
    rw [← neg_smul, ← schattenNorm_one_eq_traceNorm]
    have hsm : schattenNorm 1 (-((1 - ρ.trace.re : ℝ) : ℂ) • maximallyMixed ι) =
        ‖-((1 - ρ.trace.re : ℝ) : ℂ)‖ * schattenNorm 1 (maximallyMixed ι) := by
      rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten, map_smul, map_smul_eq_mul]
    rw [hsm, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn, schattenNorm_one_eq_traceNorm]
    have hmm := isDensityMatrix_maximallyMixed ι
    unfold Matrix.traceNorm
    rw [hmm.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hmm.posSemidef.nonneg,
      hmm.trace_eq_one, Complex.one_re, mul_one]
  have h1_le : 1 - ρ.trace.re ≤ (τ - ρ).traceNorm := by
    have h1 : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by simp
    obtain ⟨_, _, hmax, hge⟩ := Matrix.traceNorm_eq_max_re_trace (τ - ρ)
    have hle := hge 1 h1
    rw [conjTranspose_one, Matrix.one_mul, trace_sub, hτ.trace_eq_one, Complex.sub_re,
      Complex.one_re, hmax] at hle
    exact hle
  linarith

end SubStateNormalization

/-! ### Support absorption and consistent multipartite marginals -/

section MultipartiteMarginals

/-- If `ρBC ≥ 0` and `ρB = Tr_C(ρBC)`, then `ρBC^{1/2} (P_{ρB} ⊗ I_C) = ρBC^{1/2}`
(even when `ρB` is singular). -/
theorem sqrt_mul_supportProj_kronecker_one {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]
    {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hρBC : ρBC.PosSemidef) (hρB_eq : ρB = partialTraceRight ρBC) :
    CFC.sqrt ρBC * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) = CFC.sqrt ρBC := by
  have hρB : ρB.PosSemidef := hρB_eq ▸ posSemidef_partialTraceRight hρBC
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  let Q : Matrix (B × C) (B × C) ℂ := (1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)
  have hQh : Qᴴ = Q := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_sub, conjTranspose_one,
      (posSemidef_supportProj ρB).isHermitian.eq]
  have hQid : Q * Q = Q := by
    have h1P2 : (1 - supportProj ρB) * (1 - supportProj ρB) = 1 - supportProj ρB := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        supportProj_mul_supportProj hρB.isHermitian]
      abel
    rw [← mul_kronecker_mul, h1P2, Matrix.mul_one]
  have hhs0 : hilbertSchmidtNorm (CFC.sqrt ρBC * Q) ^ 2 = 0 := by
    rw [hilbertSchmidtNorm_sq]
    have htr : ((CFC.sqrt ρBC * Q)ᴴ * (CFC.sqrt ρBC * Q)).trace = 0 := by
      calc ((CFC.sqrt ρBC * Q)ᴴ * (CFC.sqrt ρBC * Q)).trace
          = (Q * (CFC.sqrt ρBC * CFC.sqrt ρBC) * Q).trace := by
            rw [conjTranspose_mul, hQh, hBCs]; simp only [Matrix.mul_assoc]
        _ = (Q * ρBC * Q).trace := by rw [CFC.sqrt_mul_sqrt_self ρBC hρBC.nonneg]
        _ = ((Q * Q) * ρBC).trace := by rw [trace_mul_comm (Q * ρBC) Q, Matrix.mul_assoc]
        _ = (Q * ρBC).trace := by rw [hQid]
        _ = ((1 - supportProj ρB) * ρB).trace := by rw [trace_kronecker_one_mul, ← hρB_eq]
        _ = (ρB - supportProj ρB * ρB).trace := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = 0 := by rw [supportProj_mul_self_eq hρB, sub_self, trace_zero]
    rw [htr, Complex.zero_re]
  have hzero : CFC.sqrt ρBC * Q = 0 := by
    have h0 : hilbertSchmidtNorm (CFC.sqrt ρBC * Q) = 0 := by
      nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt ρBC * Q)]
    exact (hilbertSchmidtNorm_eq_zero_iff _).mp h0
  have hQeq : Q = (1 : Matrix (B × C) (B × C) ℂ) - (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;> simp [Q, kroneckerMap_apply, hb, hc]
  rw [hQeq, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  exact hzero.symm

/-- When `ρ_B = Tr_A(ρ_{AB}) = Tr_C(ρ_{BC})`, tracing out `A` from `petzTripartiteState` recovers
`ρ_{BC}` exactly (even for singular `ρ_B`). -/
theorem partialTraceA_petzTripartiteState {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hρAB : ρAB.PosSemidef) (hρBC : ρBC.PosSemidef)
    (hρB_left : ρB = partialTraceLeft ρAB) (hρB_right : ρB = partialTraceRight ρBC) :
    partialTraceA (petzTripartiteState ρAB ρBC ρB) = ρBC := by
  have hρB : ρB.PosSemidef := hρB_left ▸ posSemidef_partialTraceLeft hρAB
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hpt : partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
      ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) =
      matrixInvSqrt ρB * ρB * matrixInvSqrt ρB := by
    set Z := matrixInvSqrt ρB
    conv_rhs => rw [hρB_left]
    ext b₁ b₂
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    calc ∑ a : A, ∑ a₁ : A, ∑ b' : B,
            (∑ a₂ : A, ∑ b'' : B,
              (if a = a₂ then 1 else 0) * Z b₁ b'' * ρAB (a₂, b'') (a₁, b')) *
            ((if a₁ = a then 1 else 0) * Z b' b₂)
        = ∑ a : A, ∑ b' : B,
            (∑ b'' : B, Z b₁ b'' * ρAB (a, b'') (a, b')) * Z b' b₂ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [ite_true, one_mul]
            refine Finset.sum_congr rfl fun b' _ => ?_
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b'' _ => by simp [Ne.symm ha₂]
            · simp
          · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun b' _ => by simp [ha₁]
          · simp
      _ = ∑ b' : B, (∑ b'' : B, Z b₁ b'' * ∑ a : A, ρAB (a, b'') (a, b')) * Z b' b₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b'' _ => (Finset.mul_sum ..).symm
  have hmid : liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) ρAB *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) =
      liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
        ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) := by
    rw [liftB_eq_liftAB (C := C), ← liftAB_mul, ← liftAB_mul]
  rw [petzTripartiteState_eq]
  have hreassoc : liftBC (A := A) (CFC.sqrt ρBC) * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
      liftAB (C := C) ρAB * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
      liftBC (A := A) (CFC.sqrt ρBC) =
      liftBC (A := A) (CFC.sqrt ρBC) *
        (liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) ρAB *
          liftB (A := A) (C := C) (matrixInvSqrt ρB)) *
        liftBC (A := A) (CFC.sqrt ρBC) := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc, hmid, partialTraceA_mul_liftBC, partialTraceA_liftBC_mul, partialTraceA_liftAB,
    hpt, matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB,
    sqrt_mul_supportProj_kronecker_one hρBC hρB_right, CFC.sqrt_mul_sqrt_self ρBC hρBC.nonneg]

/-- Reindexing an `(m + 2)`-partite index function to pull out the adjacent pair `(i, i + 1)`
and the complementary coordinates. -/
private def pairSplitEquiv {m : ℕ} (ι : Fin (m + 2) → Type*) (i : Fin (m + 1)) :
    ((j : Fin (m + 2)) → ι j) ≃
      (ι i.castSucc × ι i.succ) ×
        ((j : {j : Fin (m + 2) // j ≠ i.castSucc ∧ j ≠ i.succ}) → ι j.1) where
  toFun f := ((f i.castSucc, f i.succ), fun j => f j.1)
  invFun p j :=
    if h1 : j = i.castSucc then h1 ▸ p.1.1
    else if h2 : j = i.succ then h2 ▸ p.1.2
    else p.2 ⟨j, h1, h2⟩
  left_inv f := by
    funext j
    by_cases h1 : j = i.castSucc
    · subst h1; simp
    · by_cases h2 : j = i.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    have hne : i.succ ≠ i.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    ext
    · simp
    · simp [hne]
    · rename_i j
      simp [j.2.1, j.2.2]

/-- Reindexing commutes with `M * Mᴴ`. -/
private theorem reindex_mul_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) :
    Matrix.reindex e e M * (Matrix.reindex e e M)ᴴ = Matrix.reindex e e (M * Mᴴ) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply]
  exact e.symm.sum_comp fun z => M (e.symm x) z * star (M (e.symm y) z)

/-- Reindexing commutes with `Mᴴ * N`. -/
private theorem reindex_conjTranspose_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M N : Matrix α α ℂ) :
    (Matrix.reindex e e M)ᴴ * Matrix.reindex e e N = Matrix.reindex e e (Mᴴ * N) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply]
  exact e.symm.sum_comp fun z => star (M z (e.symm x)) * N z (e.symm y)

/-- Reindexing preserves density matrices. -/
private theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [e.symm.sum_comp (fun x => ρ x x)]
  exact hρ.trace_eq_one

/-- `multipartitePairMarginal ρ i` is a density matrix whenever `ρ` is a density matrix. -/
theorem isDensityMatrix_multipartitePairMarginal {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ}
    (hρ : IsDensityMatrix ρ) (i : Fin (m + 1)) :
    IsDensityMatrix (multipartitePairMarginal ρ i) := by
  let e := pairSplitEquiv ι i
  have hne : i.succ ≠ i.castSucc := by
    intro h; have := congrArg Fin.val h; simp at this
  have hne' : i.castSucc ≠ i.succ := Ne.symm hne
  have heq : multipartitePairMarginal ρ i = partialTraceRight (Matrix.reindex e e ρ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [multipartitePairMarginal_apply, partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a₁, b₁)]
    · refine Finset.sum_congr rfl fun rest _ => ?_
      have h1 : e.symm ((a₁, b₁), rest) i.castSucc = a₁ := by simp [e, pairSplitEquiv]
      have h2 : e.symm ((a₁, b₁), rest) i.succ = b₁ := by simp [e, pairSplitEquiv, hne]
      simp only [h1, h2, and_self, ↓reduceIte]
      congr 1
      funext j
      by_cases hj1 : j = i.castSucc
      · subst hj1
        simp [e, pairSplitEquiv, hne']
      · by_cases hj2 : j = i.succ
        · subst hj2
          simp [e, pairSplitEquiv, hne]
        · simp [e, pairSplitEquiv, hj1, hj2]
    · intro ab _ hab
      refine Finset.sum_eq_zero fun rest _ => ?_
      have h1 : e.symm (ab, rest) i.castSucc = ab.1 := by simp [e, pairSplitEquiv]
      have h2 : e.symm (ab, rest) i.succ = ab.2 := by simp [e, pairSplitEquiv, hne]
      have hnot : ¬(ab.1 = a₁ ∧ ab.2 = b₁) := fun ⟨ha, hb⟩ => hab (Prod.ext ha hb)
      simp [h1, h2, hnot]
    · simp
  rw [heq]
  exact (isDensityMatrix_reindex e hρ).partialTraceRight

/-- Left partial trace of `multipartitePairMarginal ρ k.castSucc` equals
`multipartiteSiteMarginal ρ k.castSucc.succ`. -/
theorem partialTraceLeft_multipartitePairMarginal {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) (k : Fin m) :
    partialTraceLeft (multipartitePairMarginal ρ k.castSucc) =
      multipartiteSiteMarginal ρ k.castSucc.succ := by
  have hne : k.castSucc.castSucc ≠ k.castSucc.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  ext b₁ b₂
  simp only [partialTraceLeft_apply, multipartitePairMarginal_apply, multipartiteSiteMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hb : f k.castSucc.succ = b₁
  · rw [Finset.sum_eq_single (f k.castSucc.castSucc)]
    · simp only [hb, and_self, ↓reduceIte]
      congr 1
      funext j
      by_cases h1 : j = k.castSucc.succ
      · subst h1; simp
      · by_cases h2 : j = k.castSucc.castSucc
        · subst h2; simp [h1]
        · simp [h1]
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · simp [hb]

/-- Right partial trace of `multipartitePairMarginal ρ k.succ` equals
`multipartiteSiteMarginal ρ k.castSucc.succ`. -/
theorem partialTraceRight_multipartitePairMarginal {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) (k : Fin m) :
    partialTraceRight (multipartitePairMarginal ρ k.succ) =
      multipartiteSiteMarginal ρ k.castSucc.succ := by
  have hne : k.succ.succ ≠ k.castSucc.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  ext b₁ b₂
  simp only [partialTraceRight_apply, multipartitePairMarginal_apply,
    multipartiteSiteMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hb : f k.castSucc.succ = b₁
  · have hb' : f k.succ.castSucc = b₁ := hb
    rw [Finset.sum_eq_single (f k.succ.succ)]
    · simp only [hb, hb', and_true, ↓reduceIte]
      congr 1
      funext j
      by_cases h1 : j = k.succ.succ
      · subst h1; simp [hne]
      · by_cases h2 : j = k.castSucc.succ
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · simp [hb]

end MultipartiteMarginals

/-! ### Recursive multipartite Petz factor and 3D Minkowski telescoping bound -/

section MultipartiteTelescoping

/-- Elementary 3D Minkowski inequality used in the inductive step of multipartite Petz
continuity: if `d ≤ t₁ + t₂ + t₃` and `q ≤ b₂ + b₃` with all quantities nonnegative, then
`√(d² + q² + m²) ≤ t₁ + √(t₂² + b₂²) + √(t₃² + b₃² + m²)`. -/
private theorem sqrt_add_sq_add_le_three
    {d q m t₁ t₂ t₃ b₂ b₃ : ℝ}
    (hd0 : 0 ≤ d) (hq0 : 0 ≤ q)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd : d ≤ t₁ + t₂ + t₃) (hq : q ≤ b₂ + b₃) :
    Real.sqrt (d ^ 2 + q ^ 2 + m ^ 2) ≤
      t₁ + Real.sqrt (t₂ ^ 2 + b₂ ^ 2) + Real.sqrt (t₃ ^ 2 + b₃ ^ 2 + m ^ 2) := by
  set r₂ := Real.sqrt (t₂ ^ 2 + b₂ ^ 2)
  set r₃ := Real.sqrt (t₃ ^ 2 + b₃ ^ 2 + m ^ 2)
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₃ : 0 ≤ r₃ := Real.sqrt_nonneg _
  have hr₂_sq : r₂ ^ 2 = t₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₃_sq : r₃ ^ 2 = t₃ ^ 2 + b₃ ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have ht₂_le : t₂ ≤ r₂ := by nlinarith [sq_nonneg b₂]
  have ht₃_le : t₃ ≤ r₃ := by nlinarith [sq_nonneg b₃, sq_nonneg m]
  have h23 : t₂ * t₃ + b₂ * b₃ ≤ r₂ * r₃ := by
    have hsq : (t₂ * t₃ + b₂ * b₃) ^ 2 ≤ (r₂ * r₃) ^ 2 := by
      have hdiff : (r₂ * r₃) ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2 =
          (t₂ * b₃ - b₂ * t₃) ^ 2 + (t₂ ^ 2 + b₂ ^ 2) * m ^ 2 := by
        calc (r₂ * r₃) ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2
            = r₂ ^ 2 * r₃ ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2 := by ring
          _ = (t₂ ^ 2 + b₂ ^ 2) * (t₃ ^ 2 + b₃ ^ 2 + m ^ 2) - (t₂ * t₃ + b₂ * b₃) ^ 2 := by
              rw [hr₂_sq, hr₃_sq]
          _ = (t₂ * b₃ - b₂ * t₃) ^ 2 + (t₂ ^ 2 + b₂ ^ 2) * m ^ 2 := by ring
      nlinarith [sq_nonneg (t₂ * b₃ - b₂ * t₃),
        mul_nonneg (add_nonneg (sq_nonneg t₂) (sq_nonneg b₂)) (sq_nonneg m)]
    nlinarith [mul_nonneg hr₂ hr₃]
  have hsq_le : d ^ 2 + q ^ 2 + m ^ 2 ≤ (t₁ + r₂ + r₃) ^ 2 := by
    have hd_sq : d ^ 2 ≤ (t₁ + t₂ + t₃) ^ 2 := by nlinarith
    have hq_sq : q ^ 2 ≤ (b₂ + b₃) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht₂_le ht₁, mul_le_mul_of_nonneg_left ht₃_le ht₁]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq_le⟩

/-- Reindexing preserves Hilbert–Schmidt norm. -/
private theorem hilbertSchmidtNorm_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) :
    hilbertSchmidtNorm (Matrix.reindex e e M) = hilbertSchmidtNorm M := by
  have hsq : hilbertSchmidtNorm (Matrix.reindex e e M) ^ 2 = hilbertSchmidtNorm M ^ 2 := by
    simp only [hilbertSchmidtNorm_sq_eq_sum, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp fun i => ∑ j : β, ‖M i (e.symm j)‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ => e.symm.sum_comp fun j => ‖M i j‖ ^ 2
  nlinarith [hilbertSchmidtNorm_nonneg (Matrix.reindex e e M), hilbertSchmidtNorm_nonneg M]

/-- Recursive factor `X_k` for the multipartite Petz chain on the first `k + 2` subsystems,
satisfying `X_k * X_kᴴ = multipartitePetzStep ρPairs ρSites k`. -/
noncomputable def multipartitePetzFactor {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ) :
    (k : Fin (m + 1)) → Matrix (PrefixIdx ι k.succ) (PrefixIdx ι k.succ) ℂ
  | ⟨0, _⟩ =>
    let e0 : PrefixIdx ι ⟨1, by omega⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ × ι ⟨1, by omega⟩ :=
      (prefixSplitEquiv ι ⟨0, Nat.zero_lt_succ _⟩).trans
        (Equiv.prodCongr (prefixZeroEquiv ι) (Equiv.refl _))
    Matrix.reindex e0.symm e0.symm (CFC.sqrt (ρPairs ⟨0, Nat.zero_lt_succ _⟩))
  | ⟨k + 1, hk⟩ =>
    let prev := multipartitePetzFactor ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩
    let kFin : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let prevAB :
        Matrix (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ)
          (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ) ℂ :=
      Matrix.reindex (prefixSplitEquiv ι kFin.castSucc) (prefixSplitEquiv ι kFin.castSucc) prev
    let pairBC :
        Matrix (ι kFin.castSucc.succ × ι kFin.succ.succ)
          (ι kFin.castSucc.succ × ι kFin.succ.succ) ℂ :=
      ρPairs kFin.succ
    let recF :=
      liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt pairBC) *
        liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
          (matrixInvSqrt (ρSites kFin.castSucc.succ)) *
        liftAB (C := ι kFin.succ.succ) prevAB
    Matrix.reindex (prefixTripleEquiv ι kFin).symm (prefixTripleEquiv ι kFin).symm recF

/-- `X_k * X_kᴴ = multipartitePetzStep ρPairs ρSites k` for every `k : Fin (m + 1)`. -/
theorem multipartitePetzFactor_mul_conjTranspose {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ}
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ)
    (hρPairs : ∀ i, (ρPairs i).PosSemidef) (k : Fin (m + 1)) :
    multipartitePetzFactor ρPairs ρSites k * (multipartitePetzFactor ρPairs ρSites k)ᴴ =
      multipartitePetzStep ρPairs ρSites k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    let e0 : PrefixIdx ι ⟨1, by omega⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ × ι ⟨1, by omega⟩ :=
      (prefixSplitEquiv ι ⟨0, Nat.zero_lt_succ _⟩).trans
        (Equiv.prodCongr (prefixZeroEquiv ι) (Equiv.refl _))
    simp only [multipartitePetzFactor, multipartitePetzStep_zero]
    have h0s : (CFC.sqrt (ρPairs ⟨0, Nat.zero_lt_succ _⟩))ᴴ =
        CFC.sqrt (ρPairs ⟨0, Nat.zero_lt_succ _⟩) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    rw [reindex_mul_conjTranspose, h0s,
      CFC.sqrt_mul_sqrt_self _ (hρPairs ⟨0, Nat.zero_lt_succ _⟩).nonneg]
  | succ k ih =>
    let kFin : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hprev := ih (Nat.lt_of_succ_lt hk)
    simp only [multipartitePetzFactor, multipartitePetzStep_succ]
    rw [reindex_mul_conjTranspose]
    congr 1
    set prev := multipartitePetzFactor ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩
    set prevAB := Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
      (prefixSplitEquiv ι kFin.castSucc) prev
    have hprevAB_sq : prevAB * prevABᴴ = Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
        (prefixSplitEquiv ι kFin.castSucc)
        (multipartitePetzStep ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      rw [← hprev]
      exact reindex_mul_conjTranspose _ prev
    have hBCs : (CFC.sqrt (ρPairs kFin.succ))ᴴ = CFC.sqrt (ρPairs kFin.succ) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hBi : (matrixInvSqrt (ρSites kFin.castSucc.succ))ᴴ =
        matrixInvSqrt (ρSites kFin.castSucc.succ) :=
      (isHermitian_matrixInvSqrt _).eq
    rw [petzTripartiteState_eq, conjTranspose_mul, conjTranspose_mul,
      liftAB_conjTranspose, liftB_conjTranspose, liftBC_conjTranspose, hBCs, hBi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftAB (C := ι kFin.succ.succ) prevAB)
        (liftAB (C := ι kFin.succ.succ) prevABᴴ),
      ← liftAB_mul, hprevAB_sq]

/-- Helper: general Term 1 Pythagorean identity for arbitrary `XAB` with `ρ_B = Tr_A(XAB XABᴴ)`. -/
private theorem petz_step_term1_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {XAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hρB_eq : ρB = partialTraceLeft (XAB * XABᴴ)) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) XAB) ≤
      hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) := by
  have hXAB_psd : (XAB * XABᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self XABᴴ
  have hρB : ρB.PosSemidef := hρB_eq ▸ posSemidef_partialTraceLeft hXAB_psd
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  let D := CFC.sqrt ρBC - CFC.sqrt σBC
  have hDh : Dᴴ = D := by rw [conjTranspose_sub, hBCs, hσBCs]
  let P : Matrix (B × C) (B × C) ℂ := supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)
  have hPh : Pᴴ = P := by
    rw [conjTranspose_kronecker, conjTranspose_one, (posSemidef_supportProj ρB).isHermitian.eq]
  have hPid : P * P = P := by
    rw [← mul_kronecker_mul, supportProj_mul_supportProj hρB.isHermitian, Matrix.mul_one]
  have hsq : hilbertSchmidtNorm (liftBC (A := A) D *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) XAB) ^ 2 =
      hilbertSchmidtNorm (D * P) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    let LBC := liftBC (A := A) D
    let LB := liftB (A := A) (C := C) (matrixInvSqrt ρB)
    let LAB := liftAB (C := C) XAB
    have hLBC : LBCᴴ = LBC := by simp [LBC, hDh]
    have hLB : LBᴴ = LB := by simp [LB, hBi]
    have hpt : partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * (XAB * XABᴴ) *
        ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) = matrixInvSqrt ρB * ρB * matrixInvSqrt ρB := by
      set Z := matrixInvSqrt ρB
      conv_rhs => rw [hρB_eq]
      set R := XAB * XABᴴ
      ext b₁ b₂
      simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply]
      calc ∑ a : A, ∑ a₁ : A, ∑ b' : B,
              (∑ a₂ : A, ∑ b'' : B,
                (if a = a₂ then 1 else 0) * Z b₁ b'' * R (a₂, b'') (a₁, b')) *
              ((if a₁ = a then 1 else 0) * Z b' b₂)
          = ∑ a : A, ∑ b' : B,
              (∑ b'' : B, Z b₁ b'' * R (a, b'') (a, b')) * Z b' b₂ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp only [ite_true, one_mul]
              refine Finset.sum_congr rfl fun b' _ => ?_
              congr 1
              rw [Finset.sum_eq_single a]
              · simp
              · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b'' _ => by simp [Ne.symm ha₂]
              · simp
            · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun b' _ => by simp [ha₁]
            · simp
        _ = ∑ b' : B, (∑ b'' : B, Z b₁ b'' * ∑ a : A, R (a, b'') (a, b')) * Z b' b₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b'' _ => (Finset.mul_sum ..).symm
    calc ((LBC * LB * LAB)ᴴ * (LBC * LB * LAB)).trace
        = ((LBC * LB * LAB) * (LBC * LB * LAB)ᴴ).trace := trace_mul_comm _ _
      _ = (LBC * (LB * (LAB * LABᴴ) * LB) * LBC).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hLBC, hLB]
          simp only [Matrix.mul_assoc]
      _ = ((LBC * LBC) * (LB * liftAB (C := C) (XAB * XABᴴ) * LB)).trace := by
          rw [trace_mul_comm (LBC * (LB * (LAB * LABᴴ) * LB)) LBC, ← Matrix.mul_assoc,
            show LAB * LABᴴ = liftAB (C := C) (XAB * XABᴴ) by
              simp only [LAB, liftAB_conjTranspose, ← liftAB_mul]]
      _ = (liftBC (A := A) (D * D) * liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) *
            (XAB * XABᴴ) * ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB))).trace := by
          rw [show LBC * LBC = liftBC (A := A) (D * D) by simp only [LBC, ← liftBC_mul],
            show LB * liftAB (C := C) (XAB * XABᴴ) * LB =
              liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * (XAB * XABᴴ) *
                ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) by
              simp only [LB, liftB_eq_liftAB (C := C), ← liftAB_mul]]
      _ = (partialTraceRight (D * D) * supportProj ρB).trace := by
          rw [trace_liftBC_mul_liftAB, hpt, matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB]
      _ = (P * (D * D)).trace := by rw [trace_mul_comm, trace_kronecker_one_mul]
      _ = ((D * P)ᴴ * (D * P)).trace := by
          calc (P * (D * D)).trace
              = ((P * P) * (D * D)).trace := by rw [hPid]
            _ = ((P * (D * D)) * P).trace := by rw [Matrix.mul_assoc, trace_mul_comm P _]
            _ = ((D * P)ᴴ * (D * P)).trace := by
                rw [conjTranspose_mul, hPh, hDh]; simp only [Matrix.mul_assoc]
  have hpyth := hilbertSchmidtNorm_sq_mul_proj_add D hPh hPid
  nlinarith [hilbertSchmidtNorm_nonneg (liftBC (A := A) D *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) XAB),
    hilbertSchmidtNorm_nonneg D, sq_nonneg (hilbertSchmidtNorm (D * (1 - P)))]

/-- Helper: general Term 2 Pythagorean identity for arbitrary `XAB` with `XAB * XABᴴ` a density
matrix and `ρ_B = Tr_A(XAB * XABᴴ)`. -/
private theorem petz_step_term2_pythagorean {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {XAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ} {ρB σB : Matrix B B ℂ}
    (hXAB : IsDensityMatrix (XAB * XABᴴ)) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft (XAB * XABᴴ)) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) * liftAB (C := C) XAB) ^ 2 +
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * XAB) ^ 2 ≤
      hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ^ 2 := by
  have hbase := petz_factor_term2_pythagorean hXAB hσBC hρB_eq hσB_eq
  have hρABs : (CFC.sqrt (XAB * XABᴴ))ᴴ = CFC.sqrt (XAB * XABᴴ) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hKh : (matrixInvSqrt ρB - matrixInvSqrt σB)ᴴ = matrixInvSqrt ρB - matrixInvSqrt σB := by
    rw [conjTranspose_sub, (isHermitian_matrixInvSqrt ρB).eq, (isHermitian_matrixInvSqrt σB).eq]
  have ht2_eq : hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) * liftAB (C := C) XAB) ^ 2 =
      hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
        liftAB (C := C) (CFC.sqrt (XAB * XABᴴ))) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    set L := liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB)
    calc ((L * liftAB (C := C) XAB)ᴴ * (L * liftAB (C := C) XAB)).trace
        = ((L * liftAB (C := C) XAB) * (L * liftAB (C := C) XAB)ᴴ).trace := trace_mul_comm _ _
      _ = (L * (liftAB (C := C) XAB * liftAB (C := C) XABᴴ) * Lᴴ).trace := by
          rw [conjTranspose_mul, liftAB_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = (L * (liftAB (C := C) (CFC.sqrt (XAB * XABᴴ)) *
            (liftAB (C := C) (CFC.sqrt (XAB * XABᴴ)))ᴴ) * Lᴴ).trace := by
          rw [liftAB_conjTranspose, hρABs, ← liftAB_mul, ← liftAB_mul,
            CFC.sqrt_mul_sqrt_self _ hXAB.posSemidef.nonneg]
      _ = ((L * liftAB (C := C) (CFC.sqrt (XAB * XABᴴ))) *
            (L * liftAB (C := C) (CFC.sqrt (XAB * XABᴴ)))ᴴ).trace := by
          conv_rhs => rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          simp only [Matrix.mul_assoc]
      _ = ((L * liftAB (C := C) (CFC.sqrt (XAB * XABᴴ)))ᴴ *
            (L * liftAB (C := C) (CFC.sqrt (XAB * XABᴴ)))).trace := trace_mul_comm _ _
  have hb2_eq : hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * XAB) ^ 2 =
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
        CFC.sqrt (XAB * XABᴴ)) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    set Q := (1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)
    calc ((Q * XAB)ᴴ * (Q * XAB)).trace
        = ((Q * XAB) * (Q * XAB)ᴴ).trace := trace_mul_comm _ _
      _ = (Q * (XAB * XABᴴ) * Qᴴ).trace := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (Q * (CFC.sqrt (XAB * XABᴴ) * (CFC.sqrt (XAB * XABᴴ))ᴴ) * Qᴴ).trace := by
          rw [hρABs, CFC.sqrt_mul_sqrt_self _ hXAB.posSemidef.nonneg]
      _ = ((Q * CFC.sqrt (XAB * XABᴴ)) * (Q * CFC.sqrt (XAB * XABᴴ))ᴴ).trace := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((Q * CFC.sqrt (XAB * XABᴴ))ᴴ * (Q * CFC.sqrt (XAB * XABᴴ))).trace := trace_mul_comm _ _
  rw [ht2_eq, hb2_eq]
  nlinarith [sq_nonneg (hilbertSchmidtNorm (CFC.sqrt σBC *
    ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))))]

/-- Helper: general Term 3 Pythagorean identity for arbitrary `D : Matrix (A × B) (A × B) ℂ`
(not necessarily Hermitian!):
`‖σ_{BC}^{1/2} σ_B^{-1/2} (D ⊗ I_C)‖₂² + ‖(I_A ⊗ (1 - P_{σ_B})) D‖₂² = ‖D‖₂²`. -/
private theorem petz_step_term3_pythagorean {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : Matrix (A × B) (A × B) ℂ) {σBC : Matrix (B × C) (B × C) ℂ} {σB : Matrix B B ℂ}
    (hσBC : σBC.PosSemidef) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt σB) * liftAB (C := C) D) ^ 2 +
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * D) ^ 2 =
      hilbertSchmidtNorm D ^ 2 := by
  have hσB : σB.PosSemidef := hσB_eq ▸ posSemidef_partialTraceRight hσBC
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hBi : (matrixInvSqrt σB)ᴴ = matrixInvSqrt σB := (isHermitian_matrixInvSqrt σB).eq
  let P : Matrix (A × B) (A × B) ℂ := (1 : Matrix A A ℂ) ⊗ₖ supportProj σB
  have hPh : Pᴴ = P := by
    rw [conjTranspose_kronecker, conjTranspose_one, (posSemidef_supportProj σB).isHermitian.eq]
  have hPid : P * P = P := by
    rw [← mul_kronecker_mul, Matrix.mul_one, supportProj_mul_supportProj hσB.isHermitian]
  have h1P : (1 : Matrix (A × B) (A × B) ℂ) - P =
      (1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [P, kroneckerMap_apply, ha, hb]
  have hterm : hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt σB) * liftAB (C := C) D) ^ 2 =
      hilbertSchmidtNorm (P * D) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    let LBC := liftBC (A := A) (CFC.sqrt σBC)
    let LB := liftB (A := A) (C := C) (matrixInvSqrt σB)
    let LAB := liftAB (C := C) D
    have hLBC : LBCᴴ = LBC := by simp [LBC, hσBCs]
    have hLB : LBᴴ = LB := by simp [LB, hBi]
    calc ((LBC * LB * LAB)ᴴ * (LBC * LB * LAB)).trace
        = (LABᴴ * (LB * (LBC * LBC) * LB) * LAB).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hLBC, hLB]; simp only [Matrix.mul_assoc]
      _ = ((LB * liftBC (A := A) σBC * LB) * (LAB * LABᴴ)).trace := by
          have hL2 : LBC * LBC = liftBC (A := A) σBC := by
            simp only [LBC, ← liftBC_mul, CFC.sqrt_mul_sqrt_self σBC hσBC.nonneg]
          rw [hL2]
          calc (LABᴴ * (LB * liftBC (A := A) σBC * LB) * LAB).trace
              = (LAB * (LABᴴ * (LB * liftBC (A := A) σBC * LB))).trace := trace_mul_comm _ LAB
            _ = ((LAB * LABᴴ) * (LB * liftBC (A := A) σBC * LB)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((LB * liftBC (A := A) σBC * LB) * (LAB * LABᴴ)).trace := trace_mul_comm _ _
      _ = (liftBC (A := A) ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
            (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) * liftAB (C := C) (D * Dᴴ)).trace := by
          rw [show LB * liftBC (A := A) σBC * LB =
              liftBC (A := A) ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
                (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) by
              simp only [LB, liftB_eq_liftBC (A := A), ← liftBC_mul],
            show LAB * LABᴴ = liftAB (C := C) (D * Dᴴ) by
              simp only [LAB, liftAB_conjTranspose, ← liftAB_mul]]
      _ = (supportProj σB * partialTraceLeft (D * Dᴴ)).trace := by
          rw [trace_liftBC_mul_liftAB, partialTraceRight_mul_kronecker_one,
            partialTraceRight_kronecker_one_mul, ← hσB_eq,
            matrixInvSqrt_mul_self_mul_matrixInvSqrt hσB]
      _ = (P * (D * Dᴴ)).trace := by
          set M := D * Dᴴ
          simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply]
          symm
          calc ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
                  (if a = a' then 1 else 0) * supportProj σB b b' * M (a', b') (a, b)
              = ∑ a : A, ∑ b : B, ∑ b' : B, supportProj σB b b' * M (a, b') (a, b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_eq_single a]
                · simp
                · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
                · simp
            _ = ∑ b : B, ∑ b' : B, supportProj σB b b' * ∑ a : A, M (a, b') (a, b) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b' _ => (Finset.mul_sum ..).symm
      _ = ((P * D)ᴴ * (P * D)).trace := by
          calc (P * (D * Dᴴ)).trace
              = ((P * P) * (D * Dᴴ)).trace := by rw [hPid]
            _ = (P * (D * Dᴴ) * P).trace := by
                rw [Matrix.mul_assoc P P (D * Dᴴ), trace_mul_comm P _]
            _ = ((P * D) * (P * D)ᴴ).trace := by
                rw [conjTranspose_mul, hPh]; simp only [Matrix.mul_assoc]
            _ = ((P * D)ᴴ * (P * D)).trace := trace_mul_comm _ _
  rw [hterm, ← h1P]
  exact hilbertSchmidtNorm_sq_proj_mul_add D hPh hPid

/-- **Multipartite Petz Factor Telescoping Bound** (`main.tex` L1071–1085):
For consistent density marginals `(ρPairs, ρSites)` and estimated density marginals
`(σPairs, σSites)` (with `σSites k = Tr_{k+1}(σPairs k)` only!), at every step `k : Fin (m + 1)`
the joint Hilbert–Schmidt and dropped-mass error of `X_k = multipartitePetzFactor ρPairs ρSites k`
and `Y_k = multipartitePetzFactor σPairs σSites k` satisfies:
* `‖X_k‖₂² = 1`, `‖Y_k‖₂² ≤ 1`,
* `Tr_{0..k-1}(X_k X_kᴴ) = Tr_{k}(ρ_{k, k+1})`,
* `√(‖X_k - Y_k‖₂² + (1 - ‖Y_k‖₂²)) ≤ ∑_{i ≤ k} ‖ρ_{i,i+1}^{1/2} - σ_{i,i+1}^{1/2}‖₂ +`
  `∑_{1 ≤ i ≤ k} ‖ρ_i^{1/2} - σ_i^{1/2}‖₂`. -/
theorem multipartite_petz_factor_telescoping {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {ρPairs σPairs : (i : Fin (m + 1)) →
      Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ}
    {ρSites σSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ}
    (hρPairs : ∀ i, IsDensityMatrix (ρPairs i))
    (hσPairs : ∀ i, IsDensityMatrix (σPairs i))
    (hρLeft : ∀ k : Fin m, ρSites k.castSucc.succ = partialTraceLeft (ρPairs k.castSucc))
    (hρRight : ∀ k : Fin m, ρSites k.castSucc.succ = partialTraceRight (ρPairs k.succ))
    (hσRight : ∀ k : Fin m, σSites k.castSucc.succ = partialTraceRight (σPairs k.succ))
    (k : Fin (m + 1)) :
    let X := multipartitePetzFactor ρPairs ρSites k
    let Y := multipartitePetzFactor σPairs σSites k
    IsDensityMatrix (X * Xᴴ) ∧
      partialTraceLeft (Matrix.reindex (prefixSplitEquiv ι k) (prefixSplitEquiv ι k) (X * Xᴴ)) =
        partialTraceLeft (ρPairs k) ∧
      hilbertSchmidtNorm Y ^ 2 ≤ 1 ∧
      Real.sqrt (hilbertSchmidtNorm (X - Y) ^ 2 + (1 - hilbertSchmidtNorm Y ^ 2)) ≤
        (∑ i : Fin (k.1 + 1),
          hilbertSchmidtNorm (CFC.sqrt (ρPairs ⟨i.1, by omega⟩) -
            CFC.sqrt (σPairs ⟨i.1, by omega⟩))) +
        (∑ i : Fin k.1,
          hilbertSchmidtNorm (CFC.sqrt (ρSites ⟨i.1 + 1, by omega⟩) -
            CFC.sqrt (σSites ⟨i.1 + 1, by omega⟩))) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    let e0 : PrefixIdx ι ⟨1, by omega⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ × ι ⟨1, by omega⟩ :=
      (prefixSplitEquiv ι ⟨0, Nat.zero_lt_succ _⟩).trans
        (Equiv.prodCongr (prefixZeroEquiv ι) (Equiv.refl _))
    have hXsq : multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩ *
        (multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩)ᴴ =
        Matrix.reindex e0.symm e0.symm (ρPairs ⟨0, Nat.zero_lt_succ _⟩) := by
      rw [multipartitePetzFactor_mul_conjTranspose ρSites (fun i => (hρPairs i).posSemidef)]
      simp only [multipartitePetzStep_zero, e0]
    have hXdens : IsDensityMatrix (multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩ *
        (multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩)ᴴ) := by
      rw [hXsq]
      exact isDensityMatrix_reindex e0.symm (hρPairs ⟨0, Nat.zero_lt_succ _⟩)
    have hXpt : partialTraceLeft (Matrix.reindex (prefixSplitEquiv ι ⟨0, hk⟩)
        (prefixSplitEquiv ι ⟨0, hk⟩) (multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩ *
          (multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩)ᴴ)) =
        partialTraceLeft (ρPairs ⟨0, hk⟩) := by
      rw [hXsq]
      ext b₁ b₂
      simp only [partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e0]
      exact (prefixZeroEquiv ι).sum_comp fun a => ρPairs ⟨0, hk⟩ (a, b₁) (a, b₂)
    have hYsq : hilbertSchmidtNorm (multipartitePetzFactor σPairs σSites ⟨0, hk⟩) ^ 2 = 1 := by
      rw [hilbertSchmidtNorm_sq, trace_mul_comm,
        multipartitePetzFactor_mul_conjTranspose σSites (fun i => (hσPairs i).posSemidef)]
      have hYd : IsDensityMatrix (multipartitePetzStep σPairs σSites ⟨0, hk⟩) := by
        simp only [multipartitePetzStep_zero]
        exact isDensityMatrix_reindex e0.symm (hσPairs ⟨0, Nat.zero_lt_succ _⟩)
      rw [hYd.trace_eq_one, Complex.one_re]
    refine ⟨hXdens, hXpt, hYsq.le, ?_⟩
    rw [hYsq, sub_self, add_zero, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _),
      Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero, Fin.sum_univ_one]
    have hsub : multipartitePetzFactor ρPairs ρSites ⟨0, hk⟩ -
        multipartitePetzFactor σPairs σSites ⟨0, hk⟩ =
        Matrix.reindex e0.symm e0.symm
          (CFC.sqrt (ρPairs ⟨0, Nat.zero_lt_succ _⟩) -
            CFC.sqrt (σPairs ⟨0, Nat.zero_lt_succ _⟩)) := by
      ext x y
      simp only [Matrix.sub_apply, multipartitePetzFactor, Matrix.reindex_apply,
        Matrix.submatrix_apply, e0]
    rw [hsub, hilbertSchmidtNorm_reindex]
    exact le_rfl
  | succ k ih =>
    obtain ⟨hXprev_d, hXprev_pt, hYprev_le, hMprev⟩ := ih (Nat.lt_of_succ_lt hk)
    let kFin : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    set Xprev := multipartitePetzFactor ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩
    set Yprev := multipartitePetzFactor σPairs σSites ⟨k, Nat.lt_of_succ_lt hk⟩
    set XAB := Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
      (prefixSplitEquiv ι kFin.castSucc) Xprev
    set YAB := Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
      (prefixSplitEquiv ι kFin.castSucc) Yprev
    set ρBC : Matrix (ι kFin.castSucc.succ × ι kFin.succ.succ)
      (ι kFin.castSucc.succ × ι kFin.succ.succ) ℂ := ρPairs kFin.succ
    set σBC : Matrix (ι kFin.castSucc.succ × ι kFin.succ.succ)
      (ι kFin.castSucc.succ × ι kFin.succ.succ) ℂ := σPairs kFin.succ
    set ρB := ρSites kFin.castSucc.succ
    set σB := σSites kFin.castSucc.succ
    have hXAB_sq : XAB * XABᴴ = Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
        (prefixSplitEquiv ι kFin.castSucc) (Xprev * Xprevᴴ) :=
      reindex_mul_conjTranspose _ Xprev
    have hXAB_d : IsDensityMatrix (XAB * XABᴴ) := by
      rw [hXAB_sq]; exact isDensityMatrix_reindex _ hXprev_d
    have hρB_eq : ρB = partialTraceLeft (XAB * XABᴴ) := by
      rw [hXAB_sq]
      exact (hρLeft kFin).trans hXprev_pt.symm
    have hσB_eq : σB = partialTraceRight σBC := hσRight kFin
    let eT := prefixTripleEquiv ι kFin
    set Xrec := liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt ρBC) *
      liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
        (matrixInvSqrt ρB) *
      liftAB (C := ι kFin.succ.succ) XAB
    set Yrec := liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt σBC) *
      liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
        (matrixInvSqrt σB) *
      liftAB (C := ι kFin.succ.succ) YAB
    have hX_def : multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩ =
        Matrix.reindex eT.symm eT.symm Xrec := by
      simp only [multipartitePetzFactor, Xrec, XAB, Xprev, ρBC, ρB, kFin, eT]
    have hY_def : multipartitePetzFactor σPairs σSites ⟨k + 1, hk⟩ =
        Matrix.reindex eT.symm eT.symm Yrec := by
      simp only [multipartitePetzFactor, Yrec, YAB, Yprev, σBC, σB, kFin, eT]
    have hXrec_sq : Xrec * Xrecᴴ = petzTripartiteState (XAB * XABᴴ) ρBC ρB := by
      have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
      have hBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
      rw [petzTripartiteState_eq]
      simp only [Xrec, conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose,
        liftBC_conjTranspose, hBCs, hBi, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (liftAB (C := ι kFin.succ.succ) XAB)
          (liftAB (C := ι kFin.succ.succ) XABᴴ), ← liftAB_mul]
    have hptA_Xrec : partialTraceA (Xrec * Xrecᴴ) = ρBC := by
      rw [hXrec_sq]
      exact partialTraceA_petzTripartiteState hXAB_d.posSemidef (hρPairs kFin.succ).posSemidef
        hρB_eq (hρRight kFin)
    have hX_d : IsDensityMatrix (multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩ *
        (multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩)ᴴ) := by
      rw [hX_def, reindex_mul_conjTranspose]
      refine isDensityMatrix_reindex eT.symm ⟨?_, ?_⟩
      · simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Xrecᴴ
      · have htr : (Xrec * Xrecᴴ).trace = (partialTraceA (Xrec * Xrecᴴ)).trace := by
          simpa [partialTraceA_eq] using (trace_partialTraceLeft (Xrec * Xrecᴴ)).symm
        rw [htr, hptA_Xrec, (hρPairs kFin.succ).trace_eq_one]
    have hX_pt : partialTraceLeft (Matrix.reindex (prefixSplitEquiv ι ⟨k + 1, hk⟩)
        (prefixSplitEquiv ι ⟨k + 1, hk⟩)
        (multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩ *
          (multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩)ᴴ)) =
        partialTraceLeft ρBC := by
      rw [hX_def, reindex_mul_conjTranspose]
      ext c₁ c₂
      have hpt_step : partialTraceLeft (Xrec * Xrecᴴ) = ρBC := hptA_Xrec
      have h1 := congrFun (congrFun (congrArg partialTraceLeft hpt_step) c₁) c₂
      simp only [partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm] at h1 ⊢
      rw [← h1]
      let eSplit := prefixSplitEquiv ι kFin.castSucc
      refine (eSplit.symm.sum_comp fun p =>
        (Xrec * Xrecᴴ) (eT ((prefixSplitEquiv ι ⟨k + 1, hk⟩).symm (p, c₁)))
          (eT ((prefixSplitEquiv ι ⟨k + 1, hk⟩).symm (p, c₂)))).symm.trans ?_
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have heq (c : ι kFin.succ.succ) :
          eT ((prefixSplitEquiv ι ⟨k + 1, hk⟩).symm (eSplit.symm (a, b), c)) = (a, b, c) := by
        change ((eSplit ((prefixSplitEquiv ι kFin.succ
            ((prefixSplitEquiv ι kFin.succ).symm (eSplit.symm (a, b), c))).1)).1,
          (eSplit ((prefixSplitEquiv ι kFin.succ
            ((prefixSplitEquiv ι kFin.succ).symm (eSplit.symm (a, b), c))).1)).2,
          (prefixSplitEquiv ι kFin.succ
            ((prefixSplitEquiv ι kFin.succ).symm (eSplit.symm (a, b), c))).2) = (a, b, c)
        simp
      rw [heq c₁, heq c₂]
    -- Dropped-mass identity for Yrec: ‖Yrec‖₂² + ‖(1 ⊗ (1 - P_{σB})) YAB‖₂² = ‖YAB‖₂² = ‖Yprev‖₂²
    have hY_pyth := petz_step_term3_pythagorean YAB (hσPairs kFin.succ).posSemidef hσB_eq
    have hYAB_norm : hilbertSchmidtNorm YAB = hilbertSchmidtNorm Yprev :=
      hilbertSchmidtNorm_reindex _ Yprev
    have hY_norm : hilbertSchmidtNorm (multipartitePetzFactor σPairs σSites ⟨k + 1, hk⟩) =
        hilbertSchmidtNorm Yrec := by
      rw [hY_def]; exact hilbertSchmidtNorm_reindex _ Yrec
    have hY_le : hilbertSchmidtNorm (multipartitePetzFactor σPairs σSites ⟨k + 1, hk⟩) ^ 2 ≤ 1 := by
      rw [hY_norm]
      have : hilbertSchmidtNorm Yrec ^ 2 ≤ hilbertSchmidtNorm YAB ^ 2 := by
        nlinarith [sq_nonneg
          (hilbertSchmidtNorm (((1 : Matrix _ _ ℂ) ⊗ₖ (1 - supportProj σB)) * YAB))]
      rw [hYAB_norm] at this
      exact this.trans hYprev_le
    refine ⟨hX_d, hX_pt, hY_le, ?_⟩
    -- 3-term splitting of Xrec - Yrec
    set T₁ := liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt ρBC - CFC.sqrt σBC) *
      liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
        (matrixInvSqrt ρB) * liftAB (C := ι kFin.succ.succ) XAB
    set T₂ := liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt σBC) *
      liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
        (matrixInvSqrt ρB - matrixInvSqrt σB) * liftAB (C := ι kFin.succ.succ) XAB
    set T₃ := liftBC (A := PrefixIdx ι kFin.castSucc.castSucc) (CFC.sqrt σBC) *
      liftB (A := PrefixIdx ι kFin.castSucc.castSucc) (C := ι kFin.succ.succ)
        (matrixInvSqrt σB) * liftAB (C := ι kFin.succ.succ) (XAB - YAB)
    have hsplit : Xrec - Yrec = T₁ + T₂ + T₃ := by
      simp only [Xrec, Yrec, T₁, T₂, T₃, liftBC_sub, liftB_sub, liftAB_sub,
        Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hXY_norm : hilbertSchmidtNorm (multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩ -
        multipartitePetzFactor σPairs σSites ⟨k + 1, hk⟩) = hilbertSchmidtNorm (Xrec - Yrec) := by
      have hsub : multipartitePetzFactor ρPairs ρSites ⟨k + 1, hk⟩ -
          multipartitePetzFactor σPairs σSites ⟨k + 1, hk⟩ =
          Matrix.reindex eT.symm eT.symm (Xrec - Yrec) := by
        ext x y; simp [hX_def, hY_def]
      rw [hsub, hilbertSchmidtNorm_reindex]
    have hd_tri : hilbertSchmidtNorm (Xrec - Yrec) ≤
        hilbertSchmidtNorm T₁ + hilbertSchmidtNorm T₂ + hilbertSchmidtNorm T₃ := by
      rw [hsplit]
      linarith [hilbertSchmidtNorm_add_le (T₁ + T₂) T₃, hilbertSchmidtNorm_add_le T₁ T₂]
    set Q := (1 : Matrix (PrefixIdx ι kFin.castSucc.castSucc)
      (PrefixIdx ι kFin.castSucc.castSucc) ℂ) ⊗ₖ (1 - supportProj σB)
    have hq_tri : hilbertSchmidtNorm (Q * YAB) ≤
        hilbertSchmidtNorm (Q * XAB) + hilbertSchmidtNorm (Q * (XAB - YAB)) := by
      have heq : Q * YAB = Q * XAB + -(Q * (XAB - YAB)) := by
        rw [Matrix.mul_sub]; abel
      rw [heq]
      have h := hilbertSchmidtNorm_add_le (Q * XAB) (-(Q * (XAB - YAB)))
      rwa [hilbertSchmidtNorm_neg] at h
    have ht1_le := petz_step_term1_le (ρBC := ρBC) (σBC := σBC) hρB_eq
    have ht2_pyth := petz_step_term2_pythagorean hXAB_d (hσPairs kFin.succ) hρB_eq hσB_eq
    have ht3_pyth := petz_step_term3_pythagorean (XAB - YAB) (hσPairs kFin.succ).posSemidef hσB_eq
    have hXAB_YAB : hilbertSchmidtNorm (XAB - YAB) = hilbertSchmidtNorm (Xprev - Yprev) := by
      have hsub : XAB - YAB = Matrix.reindex (prefixSplitEquiv ι kFin.castSucc)
          (prefixSplitEquiv ι kFin.castSucc) (Xprev - Yprev) := by
        ext x y; simp [XAB, YAB]
      rw [hsub, hilbertSchmidtNorm_reindex]
    have hdrop_eq : 1 - hilbertSchmidtNorm Yrec ^ 2 =
        hilbertSchmidtNorm (Q * YAB) ^ 2 + (1 - hilbertSchmidtNorm Yprev ^ 2) := by
      rw [← hYAB_norm]
      linarith [hY_pyth]
    have hmink := sqrt_add_sq_add_le_three
      (m := Real.sqrt (1 - hilbertSchmidtNorm Yprev ^ 2))
      (hilbertSchmidtNorm_nonneg (Xrec - Yrec)) (hilbertSchmidtNorm_nonneg (Q * YAB))
      (hilbertSchmidtNorm_nonneg T₁) (hilbertSchmidtNorm_nonneg T₂) (hilbertSchmidtNorm_nonneg T₃)
      (hilbertSchmidtNorm_nonneg (Q * XAB)) (hilbertSchmidtNorm_nonneg (Q * (XAB - YAB)))
      hd_tri hq_tri
    rw [Real.sq_sqrt (sub_nonneg.mpr hYprev_le)] at hmink
    have hr2_le : Real.sqrt (hilbertSchmidtNorm T₂ ^ 2 + hilbertSchmidtNorm (Q * XAB) ^ 2) ≤
        hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
      rw [Real.sqrt_le_iff]
      exact ⟨hilbertSchmidtNorm_nonneg _, ht2_pyth⟩
    have hr3_eq : hilbertSchmidtNorm T₃ ^ 2 + hilbertSchmidtNorm (Q * (XAB - YAB)) ^ 2 +
        (1 - hilbertSchmidtNorm Yprev ^ 2) =
        hilbertSchmidtNorm (Xprev - Yprev) ^ 2 + (1 - hilbertSchmidtNorm Yprev ^ 2) := by
      rw [ht3_pyth, hXAB_YAB]
    rw [hXY_norm, hY_norm, hdrop_eq, ← add_assoc]
    rw [hr3_eq] at hmink
    have hsum1 : ∑ i : Fin (k + 1 + 1),
        hilbertSchmidtNorm (CFC.sqrt (ρPairs ⟨i.1, by omega⟩) -
          CFC.sqrt (σPairs ⟨i.1, _⟩)) =
        (∑ i : Fin (k + 1),
          hilbertSchmidtNorm (CFC.sqrt (ρPairs ⟨i.1, by omega⟩) -
            CFC.sqrt (σPairs ⟨i.1, _⟩))) +
        hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsum2 : ∑ i : Fin (k + 1),
        hilbertSchmidtNorm (CFC.sqrt (ρSites ⟨i.1 + 1, by omega⟩) -
          CFC.sqrt (σSites ⟨i.1 + 1, _⟩)) =
        (∑ i : Fin k,
          hilbertSchmidtNorm (CFC.sqrt (ρSites ⟨i.1 + 1, by omega⟩) -
            CFC.sqrt (σSites ⟨i.1 + 1, _⟩))) +
        hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum1, hsum2]
    linarith

/-- **Multipartite Petz Fidelity Continuity** (`main.tex` L1069–1094):
For an `(m + 2)`-partite quantum Markov chain `ρ` and estimated adjacent pair density matrices
`σPairs` with `σSites k.castSucc.succ = partialTraceRight (σPairs k.succ)` and
`F(ρ_{i,i+1}, σ_{i,i+1}) ≥ 1 - δ_i`, the Petz reconstruction `σ̂` satisfies
`F(ρ, σ̂) ≥ 1 - 8 (∑_i √δ_i)²`, unconditionally even for singular marginals. -/
theorem multipartite_petz_fidelity {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ}
    {σPairs : (i : Fin (m + 1)) →
      Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ}
    {σSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ}
    {δ : Fin (m + 1) → ℝ}
    (hρ : IsMultipartiteQMC ρ)
    (hσPairs : ∀ i, IsDensityMatrix (σPairs i))
    (hσRight : ∀ k : Fin m, σSites k.castSucc.succ = partialTraceRight (σPairs k.succ))
    (hF : ∀ i, 1 - δ i ≤ rootFidelity (multipartitePairMarginal ρ i) (σPairs i)) :
    1 - 8 * (∑ i : Fin (m + 1), Real.sqrt (δ i)) ^ 2 ≤
      rootFidelity ρ (multipartitePetzReconstruction σPairs σSites) := by
  have hρPairs : ∀ i, IsDensityMatrix (multipartitePairMarginal ρ i) :=
    fun i => isDensityMatrix_multipartitePairMarginal hρ.isDensity i
  have htel := multipartite_petz_factor_telescoping hρPairs hσPairs
    (fun k => (partialTraceLeft_multipartitePairMarginal ρ k).symm)
    (fun k => (partialTraceRight_multipartitePairMarginal ρ k).symm) hσRight ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨hXd, _, hYle, hM⟩ := htel
  let eTop : PrefixIdx ι ⟨m + 1, Nat.lt_succ_self _⟩ ≃ ((j : Fin (m + 2)) → ι j) :=
    { toFun := fun f j => f j
      invFun := fun f j => f j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  set X0 := multipartitePetzFactor (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ)
    ⟨m, Nat.lt_succ_self m⟩
  set Y0 := multipartitePetzFactor σPairs σSites ⟨m, Nat.lt_succ_self m⟩
  set X := Matrix.reindex eTop eTop X0
  set Y := Matrix.reindex eTop eTop Y0
  have hXX : X * Xᴴ = ρ := by
    rw [hρ.eq_petzChain, multipartitePetzReconstruction_eq,
      ← multipartitePetzFactor_mul_conjTranspose (multipartiteSiteMarginal ρ)
        (fun i => (hρPairs i).posSemidef) ⟨m, Nat.lt_succ_self m⟩]
    exact reindex_mul_conjTranspose eTop X0
  have hYY : Y * Yᴴ = multipartitePetzReconstruction σPairs σSites := by
    rw [multipartitePetzReconstruction_eq,
      ← multipartitePetzFactor_mul_conjTranspose σSites (fun i => (hσPairs i).posSemidef)
        ⟨m, Nat.lt_succ_self m⟩]
    exact reindex_mul_conjTranspose eTop Y0
  have hX1 : hilbertSchmidtNorm X0 ^ 2 = 1 := by
    rw [hilbertSchmidtNorm_sq, trace_mul_comm, hXd.trace_eq_one, Complex.one_re]
  have hre : 2 * (X0ᴴ * Y0).trace.re =
      2 - (hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2)) := by
    have hexp := hilbertSchmidtNorm_sub_sq X0 Y0
    linarith
  have hsum_le : (∑ i : Fin (m + 1),
      hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i))) +
      (∑ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ))) ≤
      4 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
    have h1 : ∀ i : Fin (m + 1),
        hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i)) ≤
          2 * Real.sqrt (δ i) := fun i => by
      refine (lemma_3_2_fidelity_sqrt_equiv (hρPairs i) (hσPairs i)).2.trans ?_
      gcongr
      linarith [hF i]
    have h2 : ∀ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ)) ≤ 2 * Real.sqrt (δ i.succ) := fun i => by
      have hρi : IsDensityMatrix (multipartiteSiteMarginal ρ i.castSucc.succ) := by
        rw [← partialTraceRight_multipartitePairMarginal ρ i]
        exact (hρPairs i.succ).partialTraceRight
      have hσi : IsDensityMatrix (σSites i.castSucc.succ) := by
        rw [hσRight i]
        exact (hσPairs i.succ).partialTraceRight
      have hFi : 1 - δ i.succ ≤
          rootFidelity (multipartiteSiteMarginal ρ i.castSucc.succ) (σSites i.castSucc.succ) := by
        rw [← partialTraceRight_multipartitePairMarginal ρ i, hσRight i]
        exact (hF i.succ).trans (rootFidelity_le_partialTraceRight (hρPairs i.succ).posSemidef
          (hσPairs i.succ).posSemidef)
      refine (lemma_3_2_fidelity_sqrt_equiv hρi hσi).2.trans ?_
      gcongr
      linarith
    have hsum_m : ∑ i : Fin m, Real.sqrt (δ i.succ) ≤ ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      rw [Fin.sum_univ_succ]
      linarith [Real.sqrt_nonneg (δ 0)]
    have hA : ∑ i : Fin (m + 1),
        hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i)) ≤
        2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h1 i
    have hB : ∑ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ)) ≤
        2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      calc ∑ i : Fin m,
            hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
              CFC.sqrt (σSites i.castSucc.succ))
          ≤ ∑ i : Fin m, 2 * Real.sqrt (δ i.succ) := Finset.sum_le_sum fun i _ => h2 i
        _ = 2 * ∑ i : Fin m, Real.sqrt (δ i.succ) := (Finset.mul_sum ..).symm
        _ ≤ 2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by linarith
    linarith
  have hM_le : Real.sqrt (hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2)) ≤
      4 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := hM.trans hsum_le
  have hsq_le : hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2) ≤
      16 * (∑ i : Fin (m + 1), Real.sqrt (δ i)) ^ 2 := by
    have hnn : 0 ≤ hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2) :=
      add_nonneg (sq_nonneg _) (sub_nonneg.mpr hYle)
    have h := (Real.sqrt_le_iff.mp hM_le).2
    linarith
  have htr_eq : (Xᴴ * Y).trace = (X0ᴴ * Y0).trace := by
    rw [show Xᴴ * Y = Matrix.reindex eTop eTop (X0ᴴ * Y0) from reindex_conjTranspose_mul eTop X0 Y0]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact eTop.symm.sum_comp fun x => (X0ᴴ * Y0) x x
  have hfid := re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose X Y
  rw [hXX, hYY, htr_eq] at hfid
  linarith

/-- Normalized density-matrix version of `multipartite_petz_fidelity`: applying `normalizeSubState`
yields a valid density matrix with the same `1 - 8 (∑ √δ_i)²` fidelity lower bound. -/
theorem multipartite_petz_fidelity_normalized {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ}
    {σPairs : (i : Fin (m + 1)) →
      Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ}
    {σSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ}
    {δ : Fin (m + 1) → ℝ}
    (hρ : IsMultipartiteQMC ρ)
    (hσPairs : ∀ i, IsDensityMatrix (σPairs i))
    (hσRight : ∀ k : Fin m, σSites k.castSucc.succ = partialTraceRight (σPairs k.succ))
    (hF : ∀ i, 1 - δ i ≤ rootFidelity (multipartitePairMarginal ρ i) (σPairs i)) :
    IsDensityMatrix (normalizeSubState (multipartitePetzReconstruction σPairs σSites)) ∧
      1 - 8 * (∑ i : Fin (m + 1), Real.sqrt (δ i)) ^ 2 ≤
        rootFidelity ρ (normalizeSubState (multipartitePetzReconstruction σPairs σSites)) := by
  have hρPairs : ∀ i, IsDensityMatrix (multipartitePairMarginal ρ i) :=
    fun i => isDensityMatrix_multipartitePairMarginal hρ.isDensity i
  have htel := multipartite_petz_factor_telescoping hρPairs hσPairs
    (fun k => (partialTraceLeft_multipartitePairMarginal ρ k).symm)
    (fun k => (partialTraceRight_multipartitePairMarginal ρ k).symm) hσRight ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨hXd, _, hYle, hM⟩ := htel
  let eTop : PrefixIdx ι ⟨m + 1, Nat.lt_succ_self _⟩ ≃ ((j : Fin (m + 2)) → ι j) :=
    { toFun := fun f j => f j
      invFun := fun f j => f j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  set X0 := multipartitePetzFactor (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ)
    ⟨m, Nat.lt_succ_self m⟩
  set Y0 := multipartitePetzFactor σPairs σSites ⟨m, Nat.lt_succ_self m⟩
  set X := Matrix.reindex eTop eTop X0
  set Y := Matrix.reindex eTop eTop Y0
  have hXX : X * Xᴴ = ρ := by
    rw [hρ.eq_petzChain, multipartitePetzReconstruction_eq,
      ← multipartitePetzFactor_mul_conjTranspose (multipartiteSiteMarginal ρ)
        (fun i => (hρPairs i).posSemidef) ⟨m, Nat.lt_succ_self m⟩]
    exact reindex_mul_conjTranspose eTop X0
  have hYY : Y * Yᴴ = multipartitePetzReconstruction σPairs σSites := by
    rw [multipartitePetzReconstruction_eq,
      ← multipartitePetzFactor_mul_conjTranspose σSites (fun i => (hσPairs i).posSemidef)
        ⟨m, Nat.lt_succ_self m⟩]
    exact reindex_mul_conjTranspose eTop Y0
  have hYY_psd : (Y * Yᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Yᴴ
  have hYY_tr : (Y * Yᴴ).trace.re ≤ 1 := by
    have htr : (Y * Yᴴ).trace = (Y0ᴴ * Y0).trace := by
      rw [trace_mul_comm,
        show Yᴴ * Y = Matrix.reindex eTop eTop (Y0ᴴ * Y0) from reindex_conjTranspose_mul eTop Y0 Y0]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact eTop.symm.sum_comp fun x => (Y0ᴴ * Y0) x x
    rw [htr, ← hilbertSchmidtNorm_sq]
    exact hYle
  refine ⟨by rw [← hYY]; exact isDensityMatrix_normalizeSubState hYY_psd, ?_⟩
  have hX1 : hilbertSchmidtNorm X0 ^ 2 = 1 := by
    rw [hilbertSchmidtNorm_sq, trace_mul_comm, hXd.trace_eq_one, Complex.one_re]
  have hre : 2 * (X0ᴴ * Y0).trace.re =
      2 - (hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2)) := by
    have hexp := hilbertSchmidtNorm_sub_sq X0 Y0
    linarith
  have hsum_le : (∑ i : Fin (m + 1),
      hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i))) +
      (∑ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ))) ≤
      4 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
    have h1 : ∀ i : Fin (m + 1),
        hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i)) ≤
          2 * Real.sqrt (δ i) := fun i => by
      refine (lemma_3_2_fidelity_sqrt_equiv (hρPairs i) (hσPairs i)).2.trans ?_
      gcongr
      linarith [hF i]
    have h2 : ∀ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ)) ≤ 2 * Real.sqrt (δ i.succ) := fun i => by
      have hρi : IsDensityMatrix (multipartiteSiteMarginal ρ i.castSucc.succ) := by
        rw [← partialTraceRight_multipartitePairMarginal ρ i]
        exact (hρPairs i.succ).partialTraceRight
      have hσi : IsDensityMatrix (σSites i.castSucc.succ) := by
        rw [hσRight i]
        exact (hσPairs i.succ).partialTraceRight
      have hFi : 1 - δ i.succ ≤
          rootFidelity (multipartiteSiteMarginal ρ i.castSucc.succ) (σSites i.castSucc.succ) := by
        rw [← partialTraceRight_multipartitePairMarginal ρ i, hσRight i]
        exact (hF i.succ).trans (rootFidelity_le_partialTraceRight (hρPairs i.succ).posSemidef
          (hσPairs i.succ).posSemidef)
      refine (lemma_3_2_fidelity_sqrt_equiv hρi hσi).2.trans ?_
      gcongr
      linarith
    have hsum_m : ∑ i : Fin m, Real.sqrt (δ i.succ) ≤ ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      rw [Fin.sum_univ_succ]
      linarith [Real.sqrt_nonneg (δ 0)]
    have hA : ∑ i : Fin (m + 1),
        hilbertSchmidtNorm (CFC.sqrt (multipartitePairMarginal ρ i) - CFC.sqrt (σPairs i)) ≤
        2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h1 i
    have hB : ∑ i : Fin m,
        hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
          CFC.sqrt (σSites i.castSucc.succ)) ≤
        2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by
      calc ∑ i : Fin m,
            hilbertSchmidtNorm (CFC.sqrt (multipartiteSiteMarginal ρ i.castSucc.succ) -
              CFC.sqrt (σSites i.castSucc.succ))
          ≤ ∑ i : Fin m, 2 * Real.sqrt (δ i.succ) := Finset.sum_le_sum fun i _ => h2 i
        _ = 2 * ∑ i : Fin m, Real.sqrt (δ i.succ) := (Finset.mul_sum ..).symm
        _ ≤ 2 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := by linarith
    linarith
  have hM_le : Real.sqrt (hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2)) ≤
      4 * ∑ i : Fin (m + 1), Real.sqrt (δ i) := hM.trans hsum_le
  have hsq_le : hilbertSchmidtNorm (X0 - Y0) ^ 2 + (1 - hilbertSchmidtNorm Y0 ^ 2) ≤
      16 * (∑ i : Fin (m + 1), Real.sqrt (δ i)) ^ 2 := by
    have h := (Real.sqrt_le_iff.mp hM_le).2
    linarith
  have htr_eq : (Xᴴ * Y).trace = (X0ᴴ * Y0).trace := by
    rw [show Xᴴ * Y = Matrix.reindex eTop eTop (X0ᴴ * Y0) from reindex_conjTranspose_mul eTop X0 Y0]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact eTop.symm.sum_comp fun x => (X0ᴴ * Y0) x x
  have hfid := re_trace_le_rootFidelity_normalizeSubState (X := X) (Y := Y) hYY_tr
  rw [hXX, hYY, htr_eq] at hfid
  linarith

end MultipartiteTelescoping

end Papers.arxiv_2209_02240
