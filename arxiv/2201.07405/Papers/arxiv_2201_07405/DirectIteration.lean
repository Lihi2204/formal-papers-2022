module

public import Papers.arxiv_2201_07405.Iteration
public import Papers.arxiv_2201_07405.LimitPeriodic

/-!
# Direct Nash-Moser Iteration (Section 6)

Direct Nash-Moser inductive step (`nashMoser_step_direct`), graded-algebra direct iteration
(`nashMoser_iteration_direct_graded`), and fixed-algebra direct iteration
(`nashMoser_iteration_direct`) for `H = T + D` under perturbative distality stability.

## Main declarations

- **Direct inductive step**: `Papers.arxiv_2201_07405.nashMoser_step_direct`.
- **Graded and fixed-algebra direct iteration**:
  `Papers.arxiv_2201_07405.nashMoser_iteration_direct_graded`,
  `Papers.arxiv_2201_07405.nashMoser_iteration_direct`.

## Source correspondence

- `main.tex`, Section 6, Proof of Theorem 2.2 (`\label{mthm2}`,
  `\eqref{hme3}`, lines 2028–2063).
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

section DirectHelpers

variable {d : ℕ}

private lemma memToeplitz_of_algHom {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (ι : B₁ →ₐ[ℂ] B₂)
    (hι_seq : ∀ a : B₁, ∀ i : Fin d → ℤ,
      TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i)
    {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hM : MemToeplitz B₁ M) :
    MemToeplitz B₂ M :=
  fun k ↦ ⟨ι (diagElem B₁ M k), fun i ↦ by rw [hι_seq, toSeq_diagElem_apply hM k i]⟩

private lemma diagElem_of_algHom {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (ι : B₁ →ₐ[ℂ] B₂)
    (hι_seq : ∀ a : B₁, ∀ i : Fin d → ℤ,
      TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i)
    {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hM : MemToeplitz B₁ M) (k : Fin d → ℤ) :
    diagElem B₂ M k = ι (diagElem B₁ M k) :=
  diagElem_eq_of_toSeq fun i ↦ by rw [hι_seq, toSeq_diagElem_apply hM k i]

private lemma memSobolev_of_algHom {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (ι : B₁ →ₐ[ℂ] B₂)
    (hι_seq : ∀ a : B₁, ∀ i : Fin d → ℤ,
      TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ a : B₁, ‖ι a‖ ≤ ‖a‖) {s : ℝ}
    {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hM : MemSobolev B₁ s M) :
    MemSobolev B₂ s M := by
  refine ⟨hM.nonneg, memToeplitz_of_algHom ι hι_seq hM.memToeplitz, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    (fun k ↦ ?_) hM.summable
  rw [diagElem_of_algHom ι hι_seq hM.memToeplitz k]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hι_norm _) 2)
    (Real.rpow_nonneg (japaneseBracket_nonneg k) _)

private lemma sobolevNorm_le_of_algHom {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (ι : B₁ →ₐ[ℂ] B₂)
    (hι_seq : ∀ a : B₁, ∀ i : Fin d → ℤ,
      TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ a : B₁, ‖ι a‖ ≤ ‖a‖) {s : ℝ}
    {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hM : MemSobolev B₁ s M) :
    sobolevNorm B₂ s M ≤ sobolevNorm B₁ s M := by
  have hM2 := memSobolev_of_algHom ι hι_seq hι_norm hM
  rw [sobolevNorm_def, sobolevNorm_def]
  refine Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun k ↦ ?_) hM2.summable hM.summable)
  rw [diagElem_of_algHom ι hι_seq hM.memToeplitz k]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hι_norm _) 2)
    (Real.rpow_nonneg (japaneseBracket_nonneg k) _)

private lemma memDiagInf_of_algHom {B₁ B₂ : Type*}
    [NormedCommRing B₁] [NormedAlgebra ℂ B₁] [CompleteSpace B₁] [NormOneClass B₁]
    [TransInvSeqBanachAlgebra d B₁]
    [NormedCommRing B₂] [NormedAlgebra ℂ B₂] [CompleteSpace B₂] [NormOneClass B₂]
    [TransInvSeqBanachAlgebra d B₂]
    (ι : B₁ →ₐ[ℂ] B₂)
    (hι_seq : ∀ a : B₁, ∀ i : Fin d → ℤ,
      TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ a : B₁, ‖ι a‖ ≤ ‖a‖)
    {D : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hD : MemDiagInf B₁ D) :
    MemDiagInf B₂ D :=
  ⟨fun s hs ↦ memSobolev_of_algHom ι hι_seq hι_norm (hD.1 s hs), hD.2⟩

private lemma diagMatrix_add_diag {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (p : (Fin d → ℤ) → ℂ) {D : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hD : MemDiagInf B D) :
    diagMatrix (fun i ↦ p i + D i i) = diagMatrix p + D := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagMatrix_apply]
  · have h0 : D i j = 0 := by
      have := congrFun (congrFun hD.2 i) j; simpa [mainDiag_apply, hij] using this.symm
    simp [diagMatrix_apply, hij, h0]

private lemma mulMatrix_conj_diag_eq_direct {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {P Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hP : MemSobolev B α₀ P) (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q))
    (hQiQ : mulMatrix Qinv Q = idMatrix d) :
    mulMatrix Qinv (mulMatrix (P + diagMatrix p) Q) =
      (mulMatrix (mulMatrix Qinv P) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q)) +
        diagMatrix p ∧
    mulMatrix (mulMatrix Qinv (P + diagMatrix p)) Q =
      (mulMatrix (mulMatrix Qinv P) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q)) +
        diagMatrix p := by
  have hQiP := memSobolev_mulMatrix hα₀ le_rfl hQi hP
  have hPQ := memSobolev_mulMatrix hα₀ le_rfl hP hQ
  have h_mid : ∀ m j : Fin d → ℤ,
      mulMatrix (P + diagMatrix p) Q m j =
        mulMatrix P Q m j + commMatrix (diagMatrix p) Q m j + Q m j * p j := by
    intro m j
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ (P + diagMatrix p) m r * Q r j) =
        fun r ↦ P m r * Q r j + diagMatrix p m r * Q r j := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hP hQ m j
    have hs2 : Summable fun r ↦ diagMatrix p m r * Q r j := by
      refine summable_of_ne_finset_zero (s := {m}) fun r hr ↦ ?_
      have hne : m ≠ r := Ne.symm (Finset.mem_singleton.not.mp hr)
      rw [diagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    have hts2 : (∑' r, diagMatrix p m r * Q r j) = p m * Q m j := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr.symm]),
        diagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hsplit, hs1.tsum_add hs2, hts2, commMatrix_diagMatrix_left, mulMatrix_apply]
    ring
  have h_left : ∀ i m : Fin d → ℤ,
      mulMatrix Qinv (P + diagMatrix p) i m = mulMatrix Qinv P i m + Qinv i m * p m := by
    intro i m
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ Qinv i r * (P + diagMatrix p) r m) =
        fun r ↦ Qinv i r * P r m + Qinv i r * diagMatrix p r m := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hQi hP i m
    have hs2 : Summable fun r ↦ Qinv i r * diagMatrix p r m := by
      refine summable_of_ne_finset_zero (s := {m}) fun r hr ↦ ?_
      have hne : r ≠ m := Finset.mem_singleton.not.mp hr
      rw [diagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    have hts2 : (∑' r, Qinv i r * diagMatrix p r m) = Qinv i m * p m := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr]),
        diagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hsplit, hs1.tsum_add hs2, hts2, mulMatrix_apply]
  have hQiQ_ij : ∀ i j, (∑' m, Qinv i m * Q m j) * p j = diagMatrix p i j := fun i j ↦ by
    have h := congrFun (congrFun hQiQ i) j
    rw [mulMatrix_apply] at h
    rw [h]; by_cases hij : i = j <;> simp [hij]
  have hassoc_PQ := mulMatrix_assoc hα₀ hQi hP hQ
  constructor <;>
  · ext i j
    have hsA := summable_mulMatrix_entry hα₀ hQi hPQ i j
    have hsA' := summable_mulMatrix_entry hα₀ hQiP hQ i j
    have hsB := summable_mulMatrix_entry hα₀ hQi hDQ i j
    have hsC := (summable_mulMatrix_entry hα₀ hQi hQ i j).mul_right (p j)
    rw [mulMatrix_apply]
    have hpt1 : (fun m ↦ Qinv i m * mulMatrix (P + diagMatrix p) Q m j) =
        fun m ↦ Qinv i m * mulMatrix P Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_mid m j]; ring
    have hpt2 : (fun m ↦ mulMatrix Qinv (P + diagMatrix p) i m * Q m j) =
        fun m ↦ mulMatrix Qinv P i m * Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_left i m, commMatrix_diagMatrix_left]; ring
    first
    | rw [hpt1, hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply, ← hassoc_PQ]
    | rw [hpt2, hsA'.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply]
    simp only [Pi.add_apply]; ring

private lemma mulMatrix_inv_step_direct {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {A B₁ C D₁ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : MemSobolev B α₀ A) (hB : MemSobolev B α₀ B₁)
    (hC : MemSobolev B α₀ C) (hD : MemSobolev B α₀ D₁)
    (hBA : mulMatrix B₁ A = idMatrix d) (hDC : mulMatrix D₁ C = idMatrix d) :
    mulMatrix (mulMatrix D₁ B₁) (mulMatrix A C) = idMatrix d := by
  rw [mulMatrix_assoc hα₀ hD hB (memSobolev_mulMatrix hα₀ le_rfl hA hC),
    ← mulMatrix_assoc hα₀ hB hA hC, hBA, mulMatrix_idMatrix_left, hDC]

private lemma step_conj_alg_id_direct {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {Q Qinv V1inv W1 Pk Tk Rk S : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hV : MemSobolev B α₀ V1inv) (hW : MemSobolev B α₀ W1)
    (hPk : MemSobolev B α₀ Pk) (hTk : MemSobolev B α₀ Tk) (hRk : MemSobolev B α₀ Rk)
    (hS : MemSobolev B α₀ S) (hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q))
    (hQiQ : mulMatrix Qinv Q = idMatrix d)
    (hcomm : commMatrix (diagMatrix p) W1 + S = 0)
    (hRk_eq : mulMatrix (mulMatrix Qinv Pk) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q) = Rk) :
    let Q1 := mulMatrix Q (idMatrix d + W1)
    let Q1inv := mulMatrix V1inv Qinv
    let G := mulMatrix (mulMatrix Qinv Tk) Q + Rk
    let R1_sub := mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1) +
      mulMatrix (mulMatrix (V1inv - idMatrix d) Rk) W1 +
      mulMatrix (V1inv - idMatrix d) Rk + mulMatrix Rk W1
    let R2_sub := mulMatrix (mulMatrix (V1inv - idMatrix d) (mulMatrix (mulMatrix Qinv Tk) Q)) W1 +
      mulMatrix (V1inv - idMatrix d) (mulMatrix (mulMatrix Qinv Tk) Q) +
      mulMatrix (mulMatrix (mulMatrix Qinv Tk) Q) W1
    mulMatrix (mulMatrix Q1inv (Pk + Tk)) Q1 +
        mulMatrix Q1inv (commMatrix (diagMatrix p) Q1) =
      (G - S) + (R1_sub + R2_sub) := by
  intro Q1 Q1inv G R1_sub R2_sub
  have hI := memSobolev_idMatrix (B := B) (lt_of_le_of_lt (by positivity) hα₀).le
  have hIW : MemSobolev B α₀ (idMatrix d + W1) := hI.add hW
  have hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W1) := by
    rw [eq_neg_of_add_eq_zero_left hcomm]; exact hS.neg
  have hDIW : commMatrix (diagMatrix p) (idMatrix d + W1) = commMatrix (diagMatrix p) W1 := by
    ext i j; simp only [commMatrix_diagMatrix_left, Pi.add_apply, idMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hDQ1 : commMatrix (diagMatrix p) Q1 =
      mulMatrix (commMatrix (diagMatrix p) Q) (idMatrix d + W1) +
      mulMatrix Q (commMatrix (diagMatrix p) W1) := by
    dsimp only [Q1]
    rw [commMatrix_diagMatrix_mulMatrix hα₀ hQ hIW hDQ (by rwa [hDIW]), hDIW]
  have hQTQ := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQi hTk) hQ
  have hQiPkQ := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQi hPk) hQ
  have hQiDQ := memSobolev_mulMatrix hα₀ le_rfl hQi hDQ
  have h1 : mulMatrix (mulMatrix Q1inv (Pk + Tk)) Q1 =
      mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
        mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) := by
    dsimp only [Q1, Q1inv]
    rw [mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hPk hTk,
      mulMatrix_add_left hα₀
        (memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hPk)
        (memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hTk)
        (memSobolev_mulMatrix hα₀ le_rfl hQ hIW),
      mulMatrix_add_right hα₀ hV hQiPkQ hQTQ,
      mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQiPkQ)
        (memSobolev_mulMatrix hα₀ le_rfl hV hQTQ) hIW]
    congr 1
    · have hQiPk := memSobolev_mulMatrix hα₀ le_rfl hQi hPk
      have hQIW := memSobolev_mulMatrix hα₀ le_rfl hQ hIW
      rw [mulMatrix_assoc hα₀ hV hQi hPk, mulMatrix_assoc hα₀ hV hQiPk hQIW,
        ← mulMatrix_assoc hα₀ hQiPk hQ hIW, ← mulMatrix_assoc hα₀ hV hQiPkQ hIW]
    · have hQiT := memSobolev_mulMatrix hα₀ le_rfl hQi hTk
      have hQIW := memSobolev_mulMatrix hα₀ le_rfl hQ hIW
      rw [mulMatrix_assoc hα₀ hV hQi hTk, mulMatrix_assoc hα₀ hV hQiT hQIW,
        ← mulMatrix_assoc hα₀ hQiT hQ hIW, ← mulMatrix_assoc hα₀ hV hQTQ hIW]
  have h2 : mulMatrix Q1inv (commMatrix (diagMatrix p) Q1) =
      mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q))) (idMatrix d + W1) +
        (commMatrix (diagMatrix p) W1 +
          mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by
    dsimp only [Q1inv]
    rw [hDQ1, mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQi)
      (memSobolev_mulMatrix hα₀ le_rfl hDQ hIW) (memSobolev_mulMatrix hα₀ le_rfl hQ hDW)]
    congr 1
    · rw [mulMatrix_assoc hα₀ hV hQi (memSobolev_mulMatrix hα₀ le_rfl hDQ hIW),
        ← mulMatrix_assoc hα₀ hQi hDQ hIW, mulMatrix_assoc hα₀ hV hQiDQ hIW]
    · rw [mulMatrix_assoc hα₀ hV hQi (memSobolev_mulMatrix hα₀ le_rfl hQ hDW),
        ← mulMatrix_assoc hα₀ hQi hQ hDW, hQiQ, mulMatrix_idMatrix_left]
      have hVi_eq : V1inv = idMatrix d + (V1inv - idMatrix d) := by abel
      conv_lhs =>
        rw [hVi_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hDW, mulMatrix_idMatrix_left]
  have hV_conj : ∀ Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ, MemSobolev B α₀ Z →
      mulMatrix (mulMatrix V1inv Z) (idMatrix d + W1) =
        Z + mulMatrix (mulMatrix (V1inv - idMatrix d) Z) W1 +
          mulMatrix (V1inv - idMatrix d) Z + mulMatrix Z W1 := by
    intro Z hZ
    have hV_eq : V1inv = idMatrix d + (V1inv - idMatrix d) := by abel
    rw [mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hZ) hI hW,
      mulMatrix_idMatrix_right]
    conv_lhs =>
      arg 1; rw [hV_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hZ, mulMatrix_idMatrix_left]
    conv_lhs =>
      arg 2
      rw [hV_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hZ, mulMatrix_idMatrix_left,
        mulMatrix_add_left hα₀ hZ (memSobolev_mulMatrix hα₀ le_rfl (hV.sub hI) hZ) hW]
    abel
  have hsum : mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
        mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) +
      mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q))) (idMatrix d + W1) =
      mulMatrix (mulMatrix V1inv Rk) (idMatrix d + W1) +
        mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) := by
    rw [← mulMatrix_add_left hα₀
      (memSobolev_mulMatrix hα₀ le_rfl hV (hQiPkQ.add hQTQ))
      (memSobolev_mulMatrix hα₀ le_rfl hV hQiDQ) hIW,
      ← mulMatrix_add_right hα₀ hV (hQiPkQ.add hQTQ) hQiDQ,
      show (mulMatrix (mulMatrix Qinv Pk) Q + mulMatrix (mulMatrix Qinv Tk) Q) +
          mulMatrix Qinv (commMatrix (diagMatrix p) Q) =
        Rk + mulMatrix (mulMatrix Qinv Tk) Q by rw [← hRk_eq]; abel,
      mulMatrix_add_right hα₀ hV hRk hQTQ,
      mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hRk)
        (memSobolev_mulMatrix hα₀ le_rfl hV hQTQ) hIW]
  rw [h1, h2]
  calc mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
            mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) +
          (mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q)))
            (idMatrix d + W1) +
            (commMatrix (diagMatrix p) W1 +
              mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)))
      = (mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
              mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) +
            mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q)))
              (idMatrix d + W1)) +
          (commMatrix (diagMatrix p) W1 +
            mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by abel
    _ = mulMatrix (mulMatrix V1inv Rk) (idMatrix d + W1) +
          mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Tk) Q)) (idMatrix d + W1) +
          (-S + mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by
        rw [hsum, eq_neg_of_add_eq_zero_left hcomm]
    _ = (G - S) + (R1_sub + R2_sub) := by
        rw [hV_conj Rk hRk, hV_conj (mulMatrix (mulMatrix Qinv Tk) Q) hQTQ]
        dsimp only [G, R1_sub, R2_sub]; abel

private lemma smoothOp_sub_mainDiag_eq {θ : ℝ} (hθ : 0 ≤ θ)
    (G : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    smoothOp θ (G - mainDiag G) = smoothOp θ G - mainDiag G := by
  ext i j
  simp only [smoothOp_apply, Pi.sub_apply, mainDiag_apply]
  by_cases hij : i = j
  · subst hij; simp [hθ]
  · simp [hij]

private lemma sobolevNorm_smoothPiece_zero_le {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ α δ s θ₀ Θ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_α : α₀ < α) (hδ : 0 < δ) (hα₀_s : α₀ ≤ s)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemSobolev B (α + 4 * δ) T) (hT_le : sobolevNorm B (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α)) :
    sobolevNorm B s (smoothPiece T θ₀ Θ 0) ≤ scaleTheta θ₀ Θ 0 ^ (s - α) := by
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  rw [scaleTheta_zero]
  by_cases hle : α + 4 * δ ≤ s
  · have h1 := sobolevNorm_smoothPiece_le_of_le hθ₀ hΘ hle hT 0
    rw [scaleTheta_zero, show s - (α + 4 * δ) = s - α - 4 * δ by ring] at h1
    have h2 := mul_le_mul_of_nonneg_left hT_le (Real.rpow_nonneg hθ₀_pos.le (s - α - 4 * δ))
    rw [← Real.rpow_add hθ₀_pos] at h2
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hθ₀ (by linarith))
  · push Not at hle
    have hTs : MemSobolev B s T := hT.mono (hα₀_pos.le.trans hα₀_s) hle.le
    have hsm : sobolevNorm B s (smoothPiece T θ₀ Θ 0) ≤ sobolevNorm B s T := by
      simpa only [smoothPiece_zero, sub_self, Real.rpow_zero, one_mul] using
        sobolevNorm_smoothOp_le hθ₀ le_rfl hTs
    exact ((hsm.trans (sobolevNorm_mono hle.le hT)).trans hT_le).trans
      (Real.rpow_le_rpow_of_exponent_le hθ₀ (by linarith))

private lemma two_pow_le_theta_rpow_delta_pow {δ Θ : ℝ} (hΘ_δ : 10 ≤ Θ ^ δ) (k : ℕ) :
    (2 : ℝ) ^ k ≤ (Θ ^ δ) ^ k :=
  pow_le_pow_left₀ zero_le_two ((by norm_num : (2 : ℝ) ≤ 10).trans hΘ_δ) k

end DirectHelpers

/-! ### 1. Direct Nash-Moser inductive step (`\eqref{hme3}`) -/

section DirectStep

variable {d : ℕ}

/-- Direct Nash-Moser inductive step: for `k ≥ 0`, given `Q_k, Q_k^{-1}, R_k` in `B_k` conjugating
`(∑_{i < k} T_i) + diag(p)` to `diag(p) + ΣD_k + R_k` and distality of `p + diag(ΣD_k)` in `B_{k+1}`
at `γ / (C_dist * 2^k)`, constructs `D_k, W_{k+1}, V_{k+1}^{-1}, Q_{k+1}, Q_{k+1}^{-1}, R_{k+1}`. -/
theorem nashMoser_step_direct {α₀ α₁ α τ γ δ Θ C_dist : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁)
    (hC_dist : 1 ≤ C_dist)
    (hΘ1 : 1 < Θ) (hΘ_c0 : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2))
    (hΘ_α₀ : 10 ≤ Θ ^ α₀) (hΘ_δ : 10 ≤ Θ ^ δ) :
    ∃ C > 0, ∀ {B_prev B_next : Type*}
      [NormedCommRing B_prev] [NormedAlgebra ℂ B_prev] [CompleteSpace B_prev] [NormOneClass B_prev]
      [TransInvSeqBanachAlgebra d B_prev]
      [NormedCommRing B_next] [NormedAlgebra ℂ B_next] [CompleteSpace B_next] [NormOneClass B_next]
      [TransInvSeqBanachAlgebra d B_next]
      (ι : B_prev →ₐ[ℂ] B_next),
      (∀ a : B_prev, ∀ i : Fin d → ℤ,
        TransInvSeqBanachAlgebra.toSeq (ι a) i = TransInvSeqBanachAlgebra.toSeq a i) →
      (∀ a : B_prev, ‖ι a‖ ≤ ‖a‖) →
      ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
        {k : ℕ} {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
        {Pk SumDk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        MemSobolev B_next (α + 4 * δ) T →
        sobolevNorm B_next (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α) →
        Q 0 = idMatrix d → Qinv 0 = idMatrix d →
        (k = 0 → R 0 = 0) →
        (∀ l, 1 ≤ l → l ≤ k →
          Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
          Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B_next s (W l) ∧
            sobolevNorm B_next s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B_next s (Vinv l) ∧
            sobolevNorm B_next s (Vinv l - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B_prev s (R k) ∧ sobolevNorm B_prev s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
        MemSobolev B_prev α₀ (Q k) →
        MemSobolev B_prev α₀ (Qinv k) →
        mulMatrix (Qinv k) (Q k) = idMatrix d →
        mulMatrix (Q k) (Qinv k) = idMatrix d →
        MemSobolev B_prev α₀ (commMatrix (diagMatrix p) (Q k)) →
        MemSobolev B_next α₀ Pk →
        MemDiagInf B_prev SumDk →
        IsDistalSeq B_next τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + SumDk i i) →
        mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) =
          diagMatrix p + SumDk + R k →
        ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
          Q1inv = mulMatrix V1inv (Qinv k) ∧
          V1inv = neumannInv d W1 ∧
          mulMatrix Q1inv Q1 = idMatrix d ∧
          mulMatrix Q1 Q1inv = idMatrix d ∧
          MemDiagInf B_next Dk ∧
          sobolevNorm B_next 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
          (k = 0 → Dk = mainDiag (smoothPiece T θ₀ Θ 0)) ∧
          MemSobolevInf B_next W1 ∧ mainDiag W1 = 0 ∧
          MemSobolev B_next α₀ (commMatrix (diagMatrix p) Q1) ∧
          mulMatrix Q1inv
            (mulMatrix ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p) Q1) =
            diagMatrix p + (SumDk + Dk) + R1 ∧
          mulMatrix (mulMatrix Q1inv ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p)) Q1 =
            diagMatrix p + (SumDk + Dk) + R1 ∧
          (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
            IsRealMatrix SumDk → (∀ i, (p i).im = 0) → IsRealMatrix T →
            IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
              IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B_next s W1 ∧
            sobolevNorm B_next s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B_next s V1inv ∧
            sobolevNorm B_next s (V1inv - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B_next s R1 ∧
            sobolevNorm B_next s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_α : α₀ < α := by linarith
  have hα₀_α₁ : α₀ ≤ α₁ := by linarith
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₀_α₁
  have hΘ0 : 0 ≤ Θ := (zero_lt_one.trans hΘ1).le
  have hκ₁ : α₀ - α + τ + 7 * δ < 0 := by linarith
  have hα5 : α₀ + τ + 5 * δ < α := by linarith
  obtain ⟨C_ql, hC_ql_pos, hQl_thm⟩ :=
    nashMoser_Ql_bounds (d := d) hα₀ hδ hα5 hα₀_α₁ hΘ_c0 hΘ0
  obtain ⟨C_qdt, hC_qdt_pos, hQDT_thm⟩ :=
    nashMoser_QDT_bounds (d := d) hα₀ hδ hκ₁ hα₀_α₁ hΘ1
  obtain ⟨C_rk2, hC_rk2_pos, hRk2_thm⟩ :=
    nashMoser_Rk1_double_prime_bounds (d := d) hα₀ hδ hκ₁ hα₀_α₁ hΘ1.le
  let C : ℝ := max 2 (max (max C_ql C_qdt) (max C_rk2
    (max (Θ ^ ((α + 4 * δ - α₀) / δ))
      (max ((3 * C_dist * γ⁻¹ * Θ ^ τ) ^ (1 / δ))
        ((8 * tameC0 d α₀ ^ 2) ^ (1 / (3 * δ)))))))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro B_prev B_next _ _ _ _ _ _ _ _ _ _ ι hι_seq hι_norm θ₀ hθ₀_ge p T k W R Q Qinv Vinv Pk SumDk
    hT hT_le hQ0 hQinv0 hR0_eq hstep hRk_prev hQk_prev hQik_prev hQiQ hQQi hDQk_prev hPk hSumDk
    hp_k hHk_conj
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hC_ql : C_ql ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hC_qdt : C_qdt ≤ θ₀ :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hC_rk2 : C_rk2 ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hθ₀_scale : Θ ^ (α + 4 * δ - α₀) ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ Θ ^ (α + 4 * δ - α₀) := Real.rpow_nonneg hΘ0 _
    have h1 : Θ ^ ((α + 4 * δ - α₀) / δ) ≤ θ₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hΘ0 _) h1 hδ.le
    rwa [← Real.rpow_mul hΘ0, div_mul_cancel₀ _ hδ.ne'] at hpow
  have hθ₀_step_base : 3 * C_dist * γ⁻¹ * Θ ^ τ ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ 3 * C_dist * γ⁻¹ * Θ ^ τ := by positivity
    have h1 : (3 * C_dist * γ⁻¹ * Θ ^ τ) ^ (1 / δ) ≤ θ₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hθ₀_neu : 8 * tameC0 d α₀ ^ 2 ≤ θ₀ ^ (3 * δ) := by
    have hpos : 0 ≤ 8 * tameC0 d α₀ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h1 : (8 * tameC0 d α₀ ^ 2) ^ (1 / (3 * δ)) ≤ θ₀ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 (by positivity : 0 ≤ 3 * δ)
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
  have hT_le1 : sobolevNorm B_next (α + 4 * δ) T ≤ 1 :=
    hT_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hθ₀.le (by linarith))
  have hRk : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s (R k) ∧ sobolevNorm B_next s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α) :=
    fun s hs ↦ ⟨memSobolev_of_algHom ι hι_seq hι_norm (hRk_prev s hs).1,
      (sobolevNorm_le_of_algHom ι hι_seq hι_norm (hRk_prev s hs).1).trans (hRk_prev s hs).2⟩
  have hQkα : MemSobolev B_next α₀ (Q k) := memSobolev_of_algHom ι hι_seq hι_norm hQk_prev
  have hQikα : MemSobolev B_next α₀ (Qinv k) := memSobolev_of_algHom ι hι_seq hι_norm hQik_prev
  have hDQk : MemSobolev B_next α₀ (commMatrix (diagMatrix p) (Q k)) :=
    memSobolev_of_algHom ι hι_seq hι_norm hDQk_prev
  have hSumDk_next : MemDiagInf B_next SumDk := memDiagInf_of_algHom ι hι_seq hι_norm hSumDk
  have hQTQ_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)) ∧
      sobolevNorm B_next s (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)) ≤
        scaleTheta θ₀ Θ k ^ (s - α) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · intro s hs
      have hTs := memSobolev_smoothPiece (B := B_next) θ₀ Θ hT.memToeplitz
        (hα₀_pos.le.trans hs.1) 0
      have heq : mulMatrix (mulMatrix (Qinv 0) (smoothPiece T θ₀ Θ 0)) (Q 0) =
          smoothPiece T θ₀ Θ 0 := by
        rw [hQ0, hQinv0, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
      rw [heq]
      exact ⟨hTs, sobolevNorm_smoothPiece_zero_le hα₀_pos hα₀_α hδ hs.1 hθ₀.le hΘ1.le hT hT_le⟩
    · have hQl_bds := hQl_thm hC_ql hQ0 hQinv0 hstep
      have hQl_short : ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B_next s (Q l) ∧ MemSobolev B_next s (Qinv l) ∧
          sobolevNorm B_next s (Qinv l) ≤
            scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B_next s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) :=
        fun l hl1 hlk s hs ↦
          ⟨(hQl_bds l hl1 hlk s hs).1, (hQl_bds l hl1 hlk s hs).2.1,
           (hQl_bds l hl1 hlk s hs).2.2.1, (hQl_bds l hl1 hlk s hs).2.2.2.1⟩
      have h0_diag : MemDiagInf B_next 0 :=
        ⟨MemSobolevInf.zero, by ext i j; by_cases hij : i = j <;> simp [hij]⟩
      have h0_bd : sobolevNorm B_next 0 0 ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
        rw [sobolevNorm_zero]
        exact mul_nonneg (by norm_num)
          (Real.rpow_nonneg (scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) k).le _)
      have hQDT := hQDT_thm hC_qdt hθ₀_scale hk1 hT hT_le1 h0_diag h0_bd hRk hQl_short
      exact fun s hs ↦ ⟨(hQDT s hs).1, (hQDT s hs).2.2.1⟩
  let A := mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)
  let G := A + R k
  let Dk := mainDiag G
  let G' := G - Dk
  let pk : (Fin d → ℤ) → ℂ := fun i ↦ p i + SumDk i i
  let W1 := solveCommDiag d pk (smoothOp (scaleTheta θ₀ Θ (k + 1)) G')
  let V1inv := neumannInv d W1
  let Q1 := mulMatrix (Q k) (idMatrix d + W1)
  let Q1inv := mulMatrix V1inv (Qinv k)
  let R1_p := (A + 0 + R k) - smoothOp (scaleTheta θ₀ Θ (k + 1)) (A + 0 + R k)
  let R1_s := mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix pk) W1) +
    mulMatrix (mulMatrix (V1inv - idMatrix d) (R k)) W1 +
    mulMatrix (V1inv - idMatrix d) (R k) + mulMatrix (R k) W1
  let R2_s := mulMatrix (mulMatrix (V1inv - idMatrix d) A) W1 +
    mulMatrix (V1inv - idMatrix d) A + mulMatrix A W1
  let R1 := R1_p + (R1_s + R2_s)
  have hθk_ge1 := one_le_scaleTheta hθ₀.le hΘ1.le k
  have hθk_pos : 0 < scaleTheta θ₀ Θ k := zero_lt_one.trans_le hθk_ge1
  have hG_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s G ∧ sobolevNorm B_next s G ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α) := by
    intro s hs
    obtain ⟨hAm, hAb⟩ := hQTQ_bd s hs
    obtain ⟨hRm, hRb⟩ := hRk s hs
    refine ⟨hAm.add hRm, (sobolevNorm_add_le hAm hRm).trans ?_⟩
    linarith
  have hDk_diag : MemDiagInf B_next Dk :=
    ⟨memSobolevInf_mainDiag (hG_bd α₀ hα₀_mem).1.memToeplitz, by
      ext i j; by_cases hij : i = j <;> simp [Dk, mainDiag_apply, hij]⟩
  have hDk_bd : sobolevNorm B_next 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
    rw [← sobolevNorm_eq_of_memDiagInf hDk_diag α₀]
    have hle := (sobolevNorm_mainDiag_le (hG_bd α₀ hα₀_mem).1).trans (hG_bd α₀ hα₀_mem).2
    have hnn : 0 ≤ scaleTheta θ₀ Θ k ^ (α₀ - α) := Real.rpow_nonneg hθk_pos.le _
    linarith
  have hDk_0 : k = 0 → Dk = mainDiag (smoothPiece T θ₀ Θ 0) := by
    intro hk0; subst hk0
    have hA0 : A = smoothPiece T θ₀ Θ 0 := by
      dsimp only [A]; rw [hQ0, hQinv0, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
    simp [Dk, G, hA0, hR0_eq rfl]
  have hG'0 : mainDiag G' = 0 := by
    ext i j; by_cases hij : i = j <;> simp [G', Dk, hij]
  have hG'_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s G' ∧ sobolevNorm B_next s G' ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
    fun s hs ↦ ⟨(hG_bd s hs).1.sub (hDk_diag.1 s (hα₀_pos.le.trans hs.1)),
      ((sobolevNorm_sub_mainDiag_le (hG_bd s hs).1).trans (hG_bd s hs).2).trans
        (by
          have hup : scaleTheta θ₀ Θ k ^ (s - α) ≤ scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
            Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)
          have hnn : 0 ≤ scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := Real.rpow_nonneg hθk_pos.le _
          linarith)⟩
  have hγk_pos : 0 < γ / (C_dist * (2 : ℝ) ^ k) := by positivity
  have hθk_step : 3 * (γ / (C_dist * (2 : ℝ) ^ k))⁻¹ * Θ ^ τ ≤ scaleTheta θ₀ Θ k ^ δ := by
    have hinv : (γ / (C_dist * (2 : ℝ) ^ k))⁻¹ = C_dist * γ⁻¹ * (2 : ℝ) ^ k := by
      rw [inv_div]; ring
    rw [hinv, scaleTheta_def, Real.mul_rpow hθ₀_pos.le (pow_nonneg hΘ0 k),
      ← Real.rpow_natCast Θ k, ← Real.rpow_mul hΘ0, mul_comm (k : ℝ) δ,
      Real.rpow_mul hΘ0, Real.rpow_natCast]
    calc 3 * (C_dist * γ⁻¹ * (2 : ℝ) ^ k) * Θ ^ τ
        = (3 * C_dist * γ⁻¹ * Θ ^ τ) * (2 : ℝ) ^ k := by ring
      _ ≤ θ₀ ^ δ * (Θ ^ δ) ^ k :=
          mul_le_mul hθ₀_step_base (two_pow_le_theta_rpow_delta_pow hΘ_δ k) (by positivity)
            (Real.rpow_nonneg hθ₀_pos.le δ)
  obtain ⟨hW1_inf, hW1_diag, hW1_comm, hV_r, hV_l, hW1_V1⟩ :=
    nashMoser_Wk1_Vk1_bounds (B := B_next) hα₀ hτ hδ hα₀_α₁ hκ₁ hθ₀.le hΘ1.le k
      hθk_step hθ₀_neu hp_k hG'0 hG'_bd
  have hRk1_p := nashMoser_Rk1_prime_bounds (B := B_next) hα₀ hτ hδ hα hα₁ hθ₀.le hΘ1.le
    hΘ_α₀ hΘ_δ k hQTQ_bd
    (fun s hs ↦ ⟨MemSobolev.zero (hα₀_pos.le.trans hs.1),
      fun _ ↦ by rw [sobolevNorm_zero]; exact Real.rpow_nonneg hθk_pos.le _,
      fun _ ↦ by rw [sobolevNorm_zero]; exact Real.rpow_nonneg hθk_pos.le _⟩) hRk
  have hA_3d : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s A ∧ sobolevNorm B_next s A ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
    fun s hs ↦ ⟨(hQTQ_bd s hs).1, (hQTQ_bd s hs).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hθk_pos.le _) (by norm_num)))⟩
  have hRk_3d : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B_next s (R k) ∧
        sobolevNorm B_next s (R k) ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
    fun s hs ↦ ⟨(hRk s hs).1, (hRk s hs).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hθk_pos.le _) (by norm_num)))⟩
  have hRk1_s := hRk2_thm hC_rk2 k hW1_comm
    (fun s hs ↦ ⟨(hW1_V1 s hs).1, (hW1_V1 s hs).2.1⟩)
    (fun s hs ↦ ⟨(hW1_V1 s hs).2.2.1, (hW1_V1 s hs).2.2.2.2⟩)
    hG'_bd hRk_3d hA_3d
  have hW1α := (hW1_V1 α₀ hα₀_mem).1
  have hV1α := (hW1_V1 α₀ hα₀_mem).2.2.1
  have hIα := memSobolev_idMatrix (B := B_next) hα₀_pos.le
  have hIWα := hIα.add hW1α
  have hQ1_inv_l : mulMatrix Q1inv Q1 = idMatrix d :=
    mulMatrix_inv_step_direct hα₀ hQkα hQikα hIWα hV1α hQiQ hV_l
  have hQ1_inv_r : mulMatrix Q1 Q1inv = idMatrix d :=
    mulMatrix_inv_step_direct hα₀ hV1α hIWα hQikα hQkα hV_r hQQi
  have hθk1_nn : 0 ≤ scaleTheta θ₀ Θ (k + 1) :=
    (scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (k + 1)).le
  have hS'_α : MemSobolev B_next α₀ (smoothOp (scaleTheta θ₀ Θ (k + 1)) G') :=
    (memSobolevInf_smoothOp (scaleTheta θ₀ Θ (k + 1)) (hG'_bd α₀ hα₀_mem).1.memToeplitz)
      α₀ hα₀_pos.le
  have hDW1α : MemSobolev B_next α₀ (commMatrix (diagMatrix pk) W1) := by
    rw [eq_neg_of_add_eq_zero_left hW1_comm]; exact hS'_α.neg
  have hDIWα : commMatrix (diagMatrix pk) (idMatrix d + W1) = commMatrix (diagMatrix pk) W1 := by
    ext i j; simp only [commMatrix_diagMatrix_left, Pi.add_apply, idMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hSumDk_α : MemSobolev B_next α₀ SumDk := hSumDk_next.1 α₀ hα₀_pos.le
  have hpk_eq : diagMatrix pk = diagMatrix p + SumDk := diagMatrix_add_diag p hSumDk_next
  have hcomm_diff : ∀ M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      commMatrix (diagMatrix pk) M = commMatrix (diagMatrix p) M +
        (mulMatrix SumDk M - mulMatrix M SumDk) := by
    intro M
    ext i j
    have h1 := congrFun (congrFun hpk_eq i) i
    have h2 := congrFun (congrFun hpk_eq j) j
    simp only [diagMatrix_apply, ↓reduceIte, Pi.add_apply] at h1 h2
    have hL : mulMatrix SumDk M i j = SumDk i i * M i j := by
      rw [mulMatrix_apply, tsum_eq_single i (fun r hr ↦ by
        have h0 : SumDk i r = 0 := by
          have := congrFun (congrFun hSumDk_next.2 i) r
          simpa [mainDiag_apply, hr.symm] using this.symm
        rw [h0, zero_mul])]
    have hR : mulMatrix M SumDk i j = M i j * SumDk j j := by
      rw [mulMatrix_apply, tsum_eq_single j (fun r hr ↦ by
        have h0 : SumDk r j = 0 := by
          have := congrFun (congrFun hSumDk_next.2 r) j
          simpa [mainDiag_apply, hr] using this.symm
        rw [h0, mul_zero])]
    simp only [commMatrix_diagMatrix_left, Pi.add_apply, Pi.sub_apply, hL, hR, h1, h2]
    ring
  have hDQk_pk : MemSobolev B_next α₀ (commMatrix (diagMatrix pk) (Q k)) := by
    rw [hcomm_diff (Q k)]
    exact hDQk.add ((memSobolev_mulMatrix hα₀ le_rfl hSumDk_α hQkα).sub
      (memSobolev_mulMatrix hα₀ le_rfl hQkα hSumDk_α))
  have hDQ1_pk : MemSobolev B_next α₀ (commMatrix (diagMatrix pk) Q1) := by
    dsimp only [Q1]
    rw [commMatrix_diagMatrix_mulMatrix hα₀ hQkα hIWα hDQk_pk (by rwa [hDIWα]), hDIWα]
    exact (memSobolev_mulMatrix hα₀ le_rfl hDQk_pk hIWα).add
      (memSobolev_mulMatrix hα₀ le_rfl hQkα hDW1α)
  have hQ1α : MemSobolev B_next α₀ Q1 := memSobolev_mulMatrix hα₀ le_rfl hQkα hIWα
  have hQ1iα : MemSobolev B_next α₀ Q1inv := memSobolev_mulMatrix hα₀ le_rfl hV1α hQikα
  have hDQ1α : MemSobolev B_next α₀ (commMatrix (diagMatrix p) Q1) := by
    have heq : commMatrix (diagMatrix p) Q1 =
        commMatrix (diagMatrix pk) Q1 - (mulMatrix SumDk Q1 - mulMatrix Q1 SumDk) := by
      rw [hcomm_diff Q1]; abel
    rw [heq]
    exact hDQ1_pk.sub ((memSobolev_mulMatrix hα₀ le_rfl hSumDk_α hQ1α).sub
      (memSobolev_mulMatrix hα₀ le_rfl hQ1α hSumDk_α))
  let Pk_eff := Pk - SumDk
  have hPk_eff_α : MemSobolev B_next α₀ Pk_eff := hPk.sub hSumDk_α
  have hTk_α : MemSobolev B_next α₀ (smoothPiece T θ₀ Θ k) :=
    memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k
  have hPk_shift : Pk + diagMatrix p = Pk_eff + diagMatrix pk := by
    dsimp only [Pk_eff]; rw [hpk_eq]; abel
  have hRk_eq : mulMatrix (mulMatrix (Qinv k) Pk_eff) (Q k) +
      mulMatrix (Qinv k) (commMatrix (diagMatrix pk) (Q k)) = R k := by
    have hleft := (mulMatrix_conj_diag_eq_direct hα₀ hPk_eff_α hQkα hQikα hDQk_pk hQiQ).1
    have hpk_lhs : diagMatrix p + SumDk + R k = diagMatrix pk + R k := by rw [hpk_eq]
    rw [← hPk_shift, hHk_conj, hpk_lhs] at hleft
    have hsub := congrArg (· - diagMatrix pk) hleft
    rw [add_sub_cancel_left, add_sub_cancel_right] at hsub
    exact hsub.symm
  have hstep_alg := step_conj_alg_id_direct hα₀ hQkα hQikα hV1α hW1α hPk_eff_α hTk_α
    (hRk α₀ hα₀_mem).1 hS'_α hDQk_pk hQiQ hW1_comm hRk_eq
  have hconj_both := mulMatrix_conj_diag_eq_direct hα₀ (hPk_eff_α.add hTk_α)
    hQ1α hQ1iα hDQ1_pk hQ1_inv_l
  have hA0R_eq : A + 0 + R k = G := by dsimp only [G]; abel
  have hS'_eq : smoothOp (scaleTheta θ₀ Θ (k + 1)) G' =
      smoothOp (scaleTheta θ₀ Θ (k + 1)) G - Dk := smoothOp_sub_mainDiag_eq hθk1_nn G
  have hR1_alg :
      (G - smoothOp (scaleTheta θ₀ Θ (k + 1)) G') + (R1_s + R2_s) + diagMatrix pk =
        diagMatrix p + (SumDk + Dk) + R1 := by
    rw [hS'_eq, hpk_eq]
    dsimp only [R1, R1_p]
    rw [hA0R_eq]
    abel
  have hPk1_shift : (Pk + smoothPiece T θ₀ Θ k) + diagMatrix p =
      (Pk_eff + smoothPiece T θ₀ Θ k) + diagMatrix pk := by
    dsimp only [Pk_eff]; rw [hpk_eq]; abel
  have hconj1 : mulMatrix Q1inv
      (mulMatrix ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p) Q1) =
      diagMatrix p + (SumDk + Dk) + R1 := by
    rw [hPk1_shift, hconj_both.1, hstep_alg, hR1_alg]
  have hconj2 : mulMatrix (mulMatrix Q1inv ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p)) Q1 =
      diagMatrix p + (SumDk + Dk) + R1 := by
    rw [hPk1_shift, hconj_both.2, hstep_alg, hR1_alg]
  refine ⟨Dk, W1, V1inv, Q1, Q1inv, R1, rfl, rfl, rfl, hQ1_inv_l, hQ1_inv_r, hDk_diag, hDk_bd,
    hDk_0, hW1_inf, hW1_diag, hDQ1α, hconj1, hconj2, ?_, fun s hs ↦ ?_⟩
  · intro hQkr hQikr hRkr hSumDkr hpr hTr
    have hTk_r := hTr.smoothPiece θ₀ Θ k
    have hAr : IsRealMatrix A :=
      (hQikr.mulMatrix hα₀ hQikα hTk_α hTk_r).mulMatrix hα₀
        (memSobolev_mulMatrix hα₀ le_rfl hQikα hTk_α) hQkα hQkr
    have hGr : IsRealMatrix G := hAr.add hRkr
    have hDkr : IsRealMatrix Dk := hGr.mainDiag
    have hG'r : IsRealMatrix G' := hGr.sub hDkr
    have hpkr : ∀ i, (pk i).im = 0 := fun i ↦ by
      simp only [pk, Complex.add_im, hpr i, hSumDkr i i, add_zero]
    have hW1r : IsRealMatrix W1 :=
      isRealMatrix_solveCommDiag hpkr (hG'r.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have hθk_neu : 8 * tameC0 d α₀ ^ 2 ≤ scaleTheta θ₀ Θ k ^ (3 * δ) :=
      hθ₀_neu.trans (Real.rpow_le_rpow hθ₀_pos.le (theta0_le_scaleTheta hθ₀_pos.le hΘ1.le k)
        (by positivity))
    have h8_neg : 8 * tameC0 d α₀ ^ 2 * scaleTheta θ₀ Θ k ^ (-(3 * δ)) ≤ 1 :=
      rpow_cancel_le hθk_pos hθk_neu
    have hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B_next α₀ W1 ≤ 1 / 2 := by
      have hθ_neg : scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤
          scaleTheta θ₀ Θ k ^ (-(3 * δ)) :=
        Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)
      have h4C0 : 4 * tameC0 d α₀ ^ 2 * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hθ_neg (by positivity : 0 ≤ 4 * tameC0 d α₀ ^ 2)
        linarith
      exact (mul_le_mul_of_nonneg_left (hW1_V1 α₀ hα₀_mem).2.1 (by positivity)).trans h4C0
    have hV1r : IsRealMatrix V1inv := isRealMatrix_neumannInv hα₀ hW1α hsmall hW1r
    have hQ1r : IsRealMatrix Q1 :=
      hQkr.mulMatrix hα₀ hQkα hIWα (isRealMatrix_idMatrix.add hW1r)
    have hQ1ir : IsRealMatrix Q1inv := hV1r.mulMatrix hα₀ hV1α hQikα hQikr
    have hV1i_r : IsRealMatrix (V1inv - idMatrix d) := hV1r.sub isRealMatrix_idMatrix
    have hDWr : IsRealMatrix (commMatrix (diagMatrix pk) W1) := by
      rw [eq_neg_of_add_eq_zero_left hW1_comm]
      exact isRealMatrix_neg_iff.mpr (hG'r.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have hV1iα := hV1α.sub hIα
    have hRkr_α := (hRk α₀ hα₀_mem).1
    have hA_α := (hQTQ_bd α₀ hα₀_mem).1
    have hR1pr : IsRealMatrix R1_p := by
      dsimp only [R1_p]; rw [hA0R_eq]; exact hGr.sub (hGr.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have hR1sr : IsRealMatrix R1_s :=
      (((hV1i_r.mulMatrix hα₀ hV1iα hDW1α hDWr).add
        ((hV1i_r.mulMatrix hα₀ hV1iα hRkr_α hRkr).mulMatrix hα₀
          (memSobolev_mulMatrix hα₀ le_rfl hV1iα hRkr_α) hW1α hW1r)).add
        (hV1i_r.mulMatrix hα₀ hV1iα hRkr_α hRkr)).add
        (hRkr.mulMatrix hα₀ hRkr_α hW1α hW1r)
    have hR2sr : IsRealMatrix R2_s :=
      (((hV1i_r.mulMatrix hα₀ hV1iα hA_α hAr).mulMatrix hα₀
          (memSobolev_mulMatrix hα₀ le_rfl hV1iα hA_α) hW1α hW1r).add
        (hV1i_r.mulMatrix hα₀ hV1iα hA_α hAr)).add
        (hAr.mulMatrix hα₀ hA_α hW1α hW1r)
    exact ⟨hDkr, hW1r, hV1r, hQ1r, hQ1ir, hR1pr.add (hR1sr.add hR2sr)⟩
  · obtain ⟨hW1m, hW1b, hV1m, _, hV1ib⟩ := hW1_V1 s hs
    obtain ⟨hRp_m, hRp_b⟩ := hRk1_p s hs
    obtain ⟨hRs_m, hRs_b⟩ := hRk1_s s hs
    have hR1_m : MemSobolev B_next s R1 := hRp_m.add hRs_m
    have hR1_b : sobolevNorm B_next s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
      (sobolevNorm_add_le hRp_m hRs_m).trans (by linarith)
    exact ⟨hW1m, hW1b, hV1m, hV1ib, hR1_m, hR1_b⟩

end DirectStep

/-! ### 2. Graded and fixed-algebra direct Nash-Moser iteration -/

section DirectIteration

private structure DirectStepData (d : ℕ) (B : ℕ → Type*)
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    (α₀ α₁ α τ δ θ₀ Θ : ℝ) (p : (Fin d → ℤ) → ℂ) (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (n : ℕ) where
  (W R Q Qinv Vinv Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
  hQ0 : Q 0 = idMatrix d
  hQi0 : Qinv 0 = idMatrix d
  hR0 : R 0 = 0
  hQn_mem : MemSobolev (B n) α₀ (Q n)
  hQin_mem : MemSobolev (B n) α₀ (Qinv n)
  hRn_bd : ∀ s ∈ Set.Icc α₀ α₁,
    MemSobolev (B n) s (R n) ∧ sobolevNorm (B n) s (R n) ≤ scaleTheta θ₀ Θ n ^ (s - α)
  hQn_inv_l : mulMatrix (Qinv n) (Q n) = idMatrix d
  hQn_inv_r : mulMatrix (Q n) (Qinv n) = idMatrix d
  hDQn_mem : MemSobolev (B n) α₀ (commMatrix (diagMatrix p) (Q n))
  hSumDn_mem : MemDiagInf (B n) (∑ i ∈ Finset.range n, Dstep i)
  hconj_n :
    mulMatrix (Qinv n) (mulMatrix ((∑ i ∈ Finset.range n, smoothPiece T θ₀ Θ i) + diagMatrix p)
      (Q n)) = diagMatrix p + (∑ i ∈ Finset.range n, Dstep i) + R n
  hstep : ∀ l, 1 ≤ l → l ≤ n →
    Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
    Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
    Vinv l = neumannInv d (W l) ∧
    mulMatrix (Qinv l) (Q l) = idMatrix d ∧
    mulMatrix (Q l) (Qinv l) = idMatrix d ∧
    MemDiagInf (B l) (Dstep (l - 1)) ∧
    sobolevNorm (B l) 0 (Dstep (l - 1)) ≤ 3 * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α) ∧
    (l = 1 → Dstep 0 = mainDiag (smoothPiece T θ₀ Θ 0)) ∧
    MemSobolevInf (B l) (W l) ∧ mainDiag (W l) = 0 ∧
    MemSobolev (B l) α₀ (commMatrix (diagMatrix p) (Q l)) ∧
    mulMatrix (Qinv l)
      (mulMatrix ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p) (Q l)) =
      diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
    mulMatrix (mulMatrix (Qinv l)
      ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p)) (Q l) =
      diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
    ((∀ i, (p i).im = 0) → IsRealMatrix T →
      IsRealMatrix (Dstep (l - 1)) ∧ IsRealMatrix (W l) ∧ IsRealMatrix (Vinv l) ∧
      IsRealMatrix (Q l) ∧ IsRealMatrix (Qinv l) ∧ IsRealMatrix (R l)) ∧
    ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev (B l) s (W l) ∧
      sobolevNorm (B l) s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
      MemSobolev (B l) s (Vinv l) ∧
      sobolevNorm (B l) s (Vinv l - idMatrix d) ≤
        2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
      MemSobolev (B l) s (R l) ∧
      sobolevNorm (B l) s (R l) ≤ scaleTheta θ₀ Θ l ^ (s - α)

private lemma memSobolev_and_norm_le_of_le {d : ℕ} {B : ℕ → Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    {ι : ∀ k, B k →ₐ[ℂ] B (k + 1)}
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    {a b : ℕ} (hab : a ≤ b) {s : ℝ} {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hM : MemSobolev (B a) s M) :
    MemSobolev (B b) s M ∧ sobolevNorm (B b) s M ≤ sobolevNorm (B a) s M := by
  induction hab with
  | refl => exact ⟨hM, le_rfl⟩
  | @step m ham ih =>
    exact ⟨memSobolev_of_algHom (ι m) (hι_seq m) (hι_norm m) ih.1,
      (sobolevNorm_le_of_algHom (ι m) (hι_seq m) (hι_norm m) ih.1).trans ih.2⟩

private lemma memDiagInf_zero {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B] :
    MemDiagInf B (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :=
  ⟨MemSobolevInf.zero, by ext i j; by_cases hij : i = j <;> simp [hij]⟩

private lemma memDiagInf_add {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : MemDiagInf B A) (hC : MemDiagInf B C) : MemDiagInf B (A + C) := by
  refine ⟨fun s hs ↦ (hA.1 s hs).add (hC.1 s hs), ?_⟩
  ext i j
  have hAi := congrFun (congrFun hA.2 i) j
  have hCi := congrFun (congrFun hC.2 i) j
  by_cases hij : i = j
  · subst hij; simp
  · simp only [mainDiag_apply, hij, ↓reduceIte, Pi.add_apply] at hAi hCi ⊢
    rw [← hAi, ← hCi, add_zero]

private lemma isRealMatrix_finset_sum {d : ℕ} {ι : Type*} (I : Finset ι)
    (F : ι → (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (hF : ∀ i ∈ I, IsRealMatrix (F i)) : IsRealMatrix (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [isRealMatrix_zero]
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private def DirectStepFn {d : ℕ} (B : ℕ → Type*)
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    (α₀ α₁ α τ γ δ θ₀ Θ C_dist : ℝ)
    (p : (Fin d → ℤ) → ℂ) (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  ∀ (k : ℕ) {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {Pk SumDk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
    MemSobolev (B (k + 1)) (α + 4 * δ) T →
    sobolevNorm (B (k + 1)) (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α) →
    Q 0 = idMatrix d → Qinv 0 = idMatrix d →
    (k = 0 → R 0 = 0) →
    (∀ l, 1 ≤ l → l ≤ k →
      Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
      Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
      ∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev (B (k + 1)) s (W l) ∧
        sobolevNorm (B (k + 1)) s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
        MemSobolev (B (k + 1)) s (Vinv l) ∧
        sobolevNorm (B (k + 1)) s (Vinv l - idMatrix d) ≤
          2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
    (∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev (B k) s (R k) ∧ sobolevNorm (B k) s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
    MemSobolev (B k) α₀ (Q k) →
    MemSobolev (B k) α₀ (Qinv k) →
    mulMatrix (Qinv k) (Q k) = idMatrix d →
    mulMatrix (Q k) (Qinv k) = idMatrix d →
    MemSobolev (B k) α₀ (commMatrix (diagMatrix p) (Q k)) →
    MemSobolev (B (k + 1)) α₀ Pk →
    MemDiagInf (B k) SumDk →
    IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + SumDk i i) →
    mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) =
      diagMatrix p + SumDk + R k →
    ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
      Q1inv = mulMatrix V1inv (Qinv k) ∧
      V1inv = neumannInv d W1 ∧
      mulMatrix Q1inv Q1 = idMatrix d ∧
      mulMatrix Q1 Q1inv = idMatrix d ∧
      MemDiagInf (B (k + 1)) Dk ∧
      sobolevNorm (B (k + 1)) 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
      (k = 0 → Dk = mainDiag (smoothPiece T θ₀ Θ 0)) ∧
      MemSobolevInf (B (k + 1)) W1 ∧ mainDiag W1 = 0 ∧
      MemSobolev (B (k + 1)) α₀ (commMatrix (diagMatrix p) Q1) ∧
      mulMatrix Q1inv
        (mulMatrix ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p) Q1) =
        diagMatrix p + (SumDk + Dk) + R1 ∧
      mulMatrix (mulMatrix Q1inv ((Pk + smoothPiece T θ₀ Θ k) + diagMatrix p)) Q1 =
        diagMatrix p + (SumDk + Dk) + R1 ∧
      (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
        IsRealMatrix SumDk → (∀ i, (p i).im = 0) → IsRealMatrix T →
        IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
          IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
      ∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev (B (k + 1)) s W1 ∧
        sobolevNorm (B (k + 1)) s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
        MemSobolev (B (k + 1)) s V1inv ∧
        sobolevNorm (B (k + 1)) s (V1inv - idMatrix d) ≤
          2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
        MemSobolev (B (k + 1)) s R1 ∧
        sobolevNorm (B (k + 1)) s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α)

private noncomputable def directExtend {d : ℕ} {B : ℕ → Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    {ι : ∀ k, B k →ₐ[ℂ] B (k + 1)}
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    {α₀ α₁ α τ γ δ η θ₀ Θ C_dist : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hα₀_α : α₀ < α) (hα₀_α₁ : α₀ ≤ α₁)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ)
    (hη_sum : 3 * θ₀ ^ (α₀ - α) * (1 - Θ ^ (α₀ - α))⁻¹ ≤ η)
    {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hp_pert : ∀ k, ∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf (B k) D' → sobolevNorm (B k) 0 D' ≤ η →
      IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + D' i i))
    (hT : ∀ k, MemSobolev (B k) (α + 4 * δ) T)
    (hT_le : ∀ k, sobolevNorm (B k) (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α))
    (hstep_fn : DirectStepFn B α₀ α₁ α τ γ δ θ₀ Θ C_dist p T)
    (n : ℕ) (st : DirectStepData d B α₀ α₁ α τ δ θ₀ Θ p T n) :
    DirectStepData d B α₀ α₁ α τ δ θ₀ Θ p T (n + 1) := by
  classical
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₀_α₁
  have hP_m : MemSobolev (B (n + 1)) α₀
      (∑ i ∈ Finset.range n, smoothPiece T θ₀ Θ i) :=
    (memSobolev_finset_sum (Finset.range n) hα₀_pos.le _ fun i _ ↦
      memSobolev_smoothPiece θ₀ Θ (hT (n + 1)).memToeplitz hα₀_pos.le i).1
  have hSumD_bd : sobolevNorm (B n) 0 (∑ i ∈ Finset.range n, st.Dstep i) ≤ η := by
    have hmem_i : ∀ i ∈ Finset.range n, MemSobolev (B n) 0 (st.Dstep i) := fun i hi ↦ by
      have hil : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      have hsi := st.hstep (i + 1) (by omega) hil
      simp only [Nat.add_sub_cancel] at hsi
      exact (memSobolev_and_norm_le_of_le hι_seq hι_norm hil (hsi.2.2.2.2.2.1.1 0 le_rfl)).1
    have htri := (memSobolev_finset_sum (Finset.range n) le_rfl _ hmem_i).2
    have hterm : ∀ i ∈ Finset.range n,
        sobolevNorm (B n) 0 (st.Dstep i) ≤
          3 * θ₀ ^ (α₀ - α) * (Θ ^ (α₀ - α)) ^ i := fun i hi ↦ by
      have hil : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      have hsi := st.hstep (i + 1) (by omega) hil
      simp only [Nat.add_sub_cancel] at hsi
      have h1 := (memSobolev_and_norm_le_of_le hι_seq hι_norm hil
        (hsi.2.2.2.2.2.1.1 0 le_rfl)).2.trans hsi.2.2.2.2.2.2.1
      rw [scaleTheta_def,
        Real.mul_rpow (zero_le_one.trans hθ₀) (pow_nonneg (zero_le_one.trans hΘ.le) _),
        ← Real.rpow_natCast Θ i, ← Real.rpow_mul (zero_le_one.trans hΘ.le), mul_comm (i : ℝ),
        Real.rpow_mul (zero_le_one.trans hΘ.le), Real.rpow_natCast] at h1
      calc sobolevNorm (B n) 0 (st.Dstep i)
          ≤ 3 * (θ₀ ^ (α₀ - α) * (Θ ^ (α₀ - α)) ^ i) := h1
        _ = 3 * θ₀ ^ (α₀ - α) * (Θ ^ (α₀ - α)) ^ i := by ring
    have hα_neg : α₀ - α < 0 := sub_neg.mpr hα₀_α
    have hΘ_lt1 : Θ ^ (α₀ - α) < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ hα_neg
    calc sobolevNorm (B n) 0 (∑ i ∈ Finset.range n, st.Dstep i)
        ≤ ∑ i ∈ Finset.range n, sobolevNorm (B n) 0 (st.Dstep i) := htri
      _ ≤ ∑ i ∈ Finset.range n, (3 * θ₀ ^ (α₀ - α) * (Θ ^ (α₀ - α)) ^ i) :=
          Finset.sum_le_sum hterm
      _ = 3 * θ₀ ^ (α₀ - α) * ∑ i ∈ Finset.range n, (Θ ^ (α₀ - α)) ^ i := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * θ₀ ^ (α₀ - α) * (1 - Θ ^ (α₀ - α))⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub
            (Real.rpow_nonneg (zero_le_one.trans hΘ.le) _) hΘ_lt1 n) (by positivity)
      _ ≤ η := hη_sum
  have hp_n := hp_pert n (∑ i ∈ Finset.range n, st.Dstep i) st.hSumDn_mem hSumD_bd
  have hex := hstep_fn n (hT (n + 1)) (hT_le (n + 1)) st.hQ0 st.hQi0 (fun _ ↦ st.hR0)
    (fun l hl1 hln ↦ by
      have hsl := st.hstep l hl1 hln
      refine ⟨hsl.1, hsl.2.1, fun s hs ↦ ?_⟩
      have hbs := hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs
      have hln1 : l ≤ n + 1 := Nat.le_succ_of_le hln
      have hWm := memSobolev_and_norm_le_of_le hι_seq hι_norm hln1 hbs.1
      have hVm := memSobolev_and_norm_le_of_le hι_seq hι_norm hln1
        (hbs.2.2.1.sub (memSobolev_idMatrix (hα₀_pos.le.trans hs.1)))
      exact ⟨hWm.1, hWm.2.trans hbs.2.1,
        (memSobolev_and_norm_le_of_le hι_seq hι_norm hln1 hbs.2.2.1).1,
        hVm.2.trans hbs.2.2.2.1⟩)
    st.hRn_bd st.hQn_mem st.hQin_mem st.hQn_inv_l st.hQn_inv_r st.hDQn_mem hP_m
    st.hSumDn_mem hp_n st.hconj_n
  let Dk := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let W1 := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let V1inv := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let Q1 := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let Q1inv := Classical.choose h4
  let h5 := Classical.choose_spec h4
  let R1 := Classical.choose h5
  have hspec := Classical.choose_spec h5
  have hQ1_α : MemSobolev (B (n + 1)) α₀ Q1 := by
    dsimp only [Q1]; rw [hspec.1]
    exact memSobolev_mulMatrix hα₀ le_rfl
      (memSobolev_and_norm_le_of_le hι_seq hι_norm (Nat.le_succ n) st.hQn_mem).1
      ((memSobolev_idMatrix hα₀_pos.le).add
        (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 α₀ hα₀_mem).1)
  have hQ1i_α : MemSobolev (B (n + 1)) α₀ Q1inv := by
    dsimp only [Q1inv]; rw [hspec.2.1]
    exact memSobolev_mulMatrix hα₀ le_rfl
      (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 α₀ hα₀_mem).2.2.1
      (memSobolev_and_norm_le_of_le hι_seq hι_norm (Nat.le_succ n) st.hQin_mem).1
  refine
    { W := fun l ↦ if l ≤ n then st.W l else W1
      R := fun l ↦ if l ≤ n then st.R l else R1
      Q := fun l ↦ if l ≤ n then st.Q l else Q1
      Qinv := fun l ↦ if l ≤ n then st.Qinv l else Q1inv
      Vinv := fun l ↦ if l ≤ n then st.Vinv l else V1inv
      Dstep := fun l ↦ if l + 1 ≤ n then st.Dstep l else Dk
      hQ0 := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le n) h, st.hQ0]
      hQi0 := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le n) h, st.hQi0]
      hR0 := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le n) h, st.hR0]
      hQn_mem := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact hQ1_α
      hQin_mem := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact hQ1i_α
      hRn_bd := fun s hs ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact ⟨(hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.1,
          (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.2⟩
      hQn_inv_l := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact hspec.2.2.2.1
      hQn_inv_r := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact hspec.2.2.2.2.1
      hDQn_mem := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact hspec.2.2.2.2.2.2.2.2.2.2.1
      hSumDn_mem := by
        rw [Finset.sum_range_succ]
        have hpre : ∑ i ∈ Finset.range n, (if i + 1 ≤ n then st.Dstep i else Dk) =
            ∑ i ∈ Finset.range n, st.Dstep i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
        rw [hpre, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact memDiagInf_add (memDiagInf_of_algHom (ι n) (hι_seq n) (hι_norm n) st.hSumDn_mem)
          hspec.2.2.2.2.2.1
      hconj_n := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hpre : ∑ i ∈ Finset.range n, (if i + 1 ≤ n then st.Dstep i else Dk) =
            ∑ i ∈ Finset.range n, st.Dstep i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
        rw [hpre, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          show (∑ i ∈ Finset.range n, smoothPiece T θ₀ Θ i) + smoothPiece T θ₀ Θ n + diagMatrix p =
            ((∑ i ∈ Finset.range n, smoothPiece T θ₀ Θ i) + smoothPiece T θ₀ Θ n) + diagMatrix p
            by abel]
        exact hspec.2.2.2.2.2.2.2.2.2.2.2.1
      hstep := fun l hl1 hln1 ↦ ?_ }
  by_cases hle : l ≤ n
  · have hln : l - 1 ≤ n := by omega
    have hsl := st.hstep l hl1 hle
    have hsum_eq : ∑ i ∈ Finset.range l, (if i + 1 ≤ n then st.Dstep i else Dk) =
        ∑ i ∈ Finset.range l, st.Dstep i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
    have hd_prev : (if l - 1 + 1 ≤ n then st.Dstep (l - 1) else Dk) = st.Dstep (l - 1) :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    have hd0 : (if 0 + 1 ≤ n then st.Dstep 0 else Dk) = st.Dstep 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    simp only [hle, hln, ↓reduceIte, hsum_eq, hd_prev, hd0]
    exact hsl
  · have hl_eq : l = n + 1 := by omega
    subst hl_eq
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), (if i + 1 ≤ n then st.Dstep i else Dk) =
        (∑ i ∈ Finset.range n, st.Dstep i) + Dk := by
      rw [Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range n, (if i + 1 ≤ n then st.Dstep i else Dk) =
          ∑ i ∈ Finset.range n, st.Dstep i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
        exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
      rw [hpre, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hn1 : ¬ (n + 1 ≤ n) := by omega
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hD0_eq : (if 0 + 1 ≤ n then st.Dstep 0 else Dk) = mainDiag (smoothPiece T θ₀ Θ 0) := by
      by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        exact hspec.2.2.2.2.2.2.2.1 rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact (st.hstep 1 le_rfl (by omega)).2.2.2.2.2.2.2.1 rfl
    simp only [hn1, ↓reduceIte, hsub, le_rfl, hsum_eq]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
      fun _ ↦ hD0_eq,
      hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1,
      (by rw [Finset.sum_range_succ, add_assoc, ← add_assoc (∑ i ∈ Finset.range n, _)]
          exact hspec.2.2.2.2.2.2.2.2.2.2.2.1),
      (by rw [Finset.sum_range_succ, add_assoc, ← add_assoc (∑ i ∈ Finset.range n, _)]
          exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.1),
      ?_, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro hpr hTr
    have hSumDr : IsRealMatrix (∑ i ∈ Finset.range n, st.Dstep i) :=
      isRealMatrix_finset_sum (Finset.range n) st.Dstep fun i hi ↦ by
        have hil : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
        have hsi := (st.hstep (i + 1) (by omega) hil).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr
        simpa only [Nat.add_sub_cancel] using hsi.1
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [st.hQ0]; exact isRealMatrix_idMatrix)
        (by rw [st.hQi0]; exact isRealMatrix_idMatrix) (by rw [st.hR0]; exact isRealMatrix_zero)
        hSumDr hpr hTr
    · have hsn := (st.hstep n hn_pos le_rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr
      exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsn.2.2.2.1 hsn.2.2.2.2.1 hsn.2.2.2.2.2
        hSumDr hpr hTr

private lemma directExtend_agree {d : ℕ} {B : ℕ → Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    {ι : ∀ k, B k →ₐ[ℂ] B (k + 1)}
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    {α₀ α₁ α τ γ δ η θ₀ Θ C_dist : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hα₀_α : α₀ < α) (hα₀_α₁ : α₀ ≤ α₁)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ)
    (hη_sum : 3 * θ₀ ^ (α₀ - α) * (1 - Θ ^ (α₀ - α))⁻¹ ≤ η)
    {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hp_pert : ∀ k, ∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf (B k) D' → sobolevNorm (B k) 0 D' ≤ η →
      IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + D' i i))
    (hT : ∀ k, MemSobolev (B k) (α + 4 * δ) T)
    (hT_le : ∀ k, sobolevNorm (B k) (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α))
    (hstep_fn : DirectStepFn B α₀ α₁ α τ γ δ θ₀ Θ C_dist p T)
    (n : ℕ) (st : DirectStepData d B α₀ α₁ α τ δ θ₀ Θ p T n) :
    (∀ l ≤ n,
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).W l = st.W l ∧
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).R l = st.R l ∧
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).Q l = st.Q l ∧
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).Qinv l = st.Qinv l ∧
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).Vinv l = st.Vinv l) ∧
    (∀ l, l + 1 ≤ n →
      (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀ hΘ hη_sum hp_pert hT hT_le
        hstep_fn n st).Dstep l = st.Dstep l) := by
  refine ⟨fun l hl ↦
    ⟨by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]⟩,
    fun l hl ↦ by dsimp only [directExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]⟩

attribute [local irreducible] directExtend

/-- Graded-algebra direct Nash-Moser iteration across a contractive chain `B_0 → B_1 → ⋯` with
shrinking distality parameters `γ / (C_dist * 2^k)`. -/
theorem nashMoser_iteration_direct_graded {d : ℕ} {B : ℕ → Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    (ι : ∀ k, B k →ₐ[ℂ] B (k + 1))
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    {α₀ α₁ α τ γ δ η C_dist : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁)
    (hη : 0 < η) (hC_dist : 1 ≤ C_dist) :
    let Θ := nashMoserTheta d α₀ δ
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        (∀ k : ℕ, ∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf (B k) D' → sobolevNorm (B k) 0 D' ≤ η →
          IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + D' i i)) →
        (∀ k : ℕ, MemSobolev (B k) (α + 4 * δ) T) →
        (∀ k : ℕ, sobolevNorm (B k) (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α)) →
        ∃ W R Q Qinv Vinv Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          Q 0 = idMatrix d ∧ Qinv 0 = idMatrix d ∧ R 0 = 0 ∧
          Dstep 0 = mainDiag (smoothPiece T θ₀ Θ 0) ∧
          (∀ l, 1 ≤ l →
            Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
            Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
            Vinv l = neumannInv d (W l) ∧
            mulMatrix (Qinv l) (Q l) = idMatrix d ∧
            mulMatrix (Q l) (Qinv l) = idMatrix d ∧
            MemDiagInf (B l) (Dstep (l - 1)) ∧
            sobolevNorm (B l) 0 (Dstep (l - 1)) ≤ 3 * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α) ∧
            MemSobolevInf (B l) (W l) ∧ mainDiag (W l) = 0 ∧
            MemSobolev (B l) α₀ (commMatrix (diagMatrix p) (Q l)) ∧
            mulMatrix (Qinv l)
              (mulMatrix ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p) (Q l)) =
              diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
            mulMatrix (mulMatrix (Qinv l)
              ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p)) (Q l) =
              diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
            ((∀ i, (p i).im = 0) → IsRealMatrix T →
              IsRealMatrix (Dstep (l - 1)) ∧ IsRealMatrix (W l) ∧ IsRealMatrix (Vinv l) ∧
              IsRealMatrix (Q l) ∧ IsRealMatrix (Qinv l) ∧ IsRealMatrix (R l)) ∧
            ∀ s ∈ Set.Icc α₀ α₁,
              MemSobolev (B l) s (W l) ∧
              sobolevNorm (B l) s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev (B l) s (Vinv l) ∧
              sobolevNorm (B l) s (Vinv l - idMatrix d) ≤
                2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev (B l) s (R l) ∧
              sobolevNorm (B l) s (R l) ≤ scaleTheta θ₀ Θ l ^ (s - α) ∧
              MemSobolev (B l) s (Q l) ∧ MemSobolev (B l) s (Qinv l) ∧
              sobolevNorm (B l) s (Qinv l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm (B l) s (Q l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm (B l) s (Qinv l - Qinv (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
              sobolevNorm (B l) s (Q l - Q (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) := by
  intro Θ
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_α : α₀ < α := by linarith
  have hα₀_α₁ : α₀ ≤ α₁ := by linarith
  have hΘ1 : 1 < Θ := one_lt_nashMoserTheta α₀ hδ
  have hΘ0 : 0 ≤ Θ := (zero_lt_one.trans hΘ1).le
  have hΘ_c0 : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2) := eight_mul_tameC0_sq_le_rpow hα₀ hδ le_rfl
  have hΘ_α₀ : 10 ≤ Θ ^ α₀ := ten_le_theta_rpow_alpha0 hα₀_pos le_rfl
  have hΘ_δ : 10 ≤ Θ ^ δ := ten_le_theta_rpow_delta hδ le_rfl
  have hα5 : α₀ + τ + 5 * δ < α := by linarith
  obtain ⟨C_step, _, hstep_thm⟩ :=
    nashMoser_step_direct (d := d) hα₀ hτ hγ hδ hα hα₁ hC_dist hΘ1 hΘ_c0 hΘ_α₀ hΘ_δ
  obtain ⟨C_ql, _, hQl_thm⟩ :=
    nashMoser_Ql_bounds (d := d) hα₀ hδ hα5 hα₀_α₁ hΘ_c0 hΘ0
  have hα_neg : α₀ - α < 0 := by linarith
  have hΘ_lt1 : Θ ^ (α₀ - α) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ1 hα_neg
  have h1sub_pos : 0 < 1 - Θ ^ (α₀ - α) := sub_pos.mpr hΘ_lt1
  let A_η : ℝ := 3 / (η * (1 - Θ ^ (α₀ - α)))
  have hAη_pos : 0 < A_η := by positivity
  refine ⟨max 1 (max C_step (max C_ql (A_η ^ (1 / (α - α₀))))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro θ₀ hθ₀_ge p T hp_pert hT hT_le
  have hθ₀_ge1 : 1 ≤ θ₀ := (le_max_left _ _).trans hθ₀_ge
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀_ge1
  have hθ₀_Cs : C_step ≤ θ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge
  have hθ₀_Cql : C_ql ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hθ₀_Aη : A_η ^ (1 / (α - α₀)) ≤ θ₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hη_sum : 3 * θ₀ ^ (α₀ - α) * (1 - Θ ^ (α₀ - α))⁻¹ ≤ η := by
    have hα_sub : 0 < α - α₀ := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hAη_pos.le _) hθ₀_Aη hα_sub.le
    rw [← Real.rpow_mul hAη_pos.le, one_div_mul_cancel hα_sub.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hθ₀_pos.le (α₀ - α))
    rw [← Real.rpow_add hθ₀_pos, show α - α₀ + (α₀ - α) = 0 by ring, Real.rpow_zero] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (mul_nonneg hη.le h1sub_pos.le : 0 ≤ η * (1 - Θ ^ (α₀ - α)))
    have hsimp : η * (1 - Θ ^ (α₀ - α)) * (A_η * θ₀ ^ (α₀ - α)) =
        3 * θ₀ ^ (α₀ - α) := by
      dsimp only [A_η]; field_simp [hη.ne', h1sub_pos.ne']
    rw [hsimp, mul_one] at hmul2
    have hmul3 := mul_le_mul_of_nonneg_right hmul2 (inv_nonneg.mpr h1sub_pos.le)
    rwa [mul_assoc η, mul_inv_cancel₀ h1sub_pos.ne', mul_one] at hmul3
  let base : DirectStepData d B α₀ α₁ α τ δ θ₀ Θ p T 0 :=
    { W := fun _ ↦ 0
      R := fun _ ↦ 0
      Q := fun _ ↦ idMatrix d
      Qinv := fun _ ↦ idMatrix d
      Vinv := fun _ ↦ idMatrix d
      Dstep := fun _ ↦ 0
      hQ0 := rfl
      hQi0 := rfl
      hR0 := rfl
      hQn_mem := memSobolev_idMatrix hα₀_pos.le
      hQin_mem := memSobolev_idMatrix hα₀_pos.le
      hRn_bd := fun s hs ↦ ⟨MemSobolev.zero (hα₀_pos.le.trans hs.1), by
        rw [sobolevNorm_zero]
        exact Real.rpow_nonneg (scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) 0).le _⟩
      hQn_inv_l := mulMatrix_idMatrix_left _
      hQn_inv_r := mulMatrix_idMatrix_left _
      hDQn_mem := by
        have h0 : commMatrix (diagMatrix p) (idMatrix d) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [commMatrix_diagMatrix_left, hij]
        rw [h0]; exact MemSobolev.zero hα₀_pos.le
      hSumDn_mem := by simp only [Finset.range_zero, Finset.sum_empty]; exact memDiagInf_zero
      hconj_n := by
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero,
          mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
      hstep := fun l hl1 hl0 ↦ by omega }
  have hstep_fn : DirectStepFn B α₀ α₁ α τ γ δ θ₀ Θ C_dist p T :=
    fun k ↦ hstep_thm (ι k) (hι_seq k) (hι_norm k) hθ₀_Cs
  obtain ⟨seq, hseq0, hseq_succ⟩ :
      ∃ seq : ∀ n : ℕ, DirectStepData d B α₀ α₁ α τ δ θ₀ Θ p T n,
        seq 0 = base ∧
        ∀ n, seq (n + 1) =
          directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀_ge1 hΘ1 hη_sum hp_pert hT hT_le
            hstep_fn n (seq n) :=
    ⟨Nat.rec base (directExtend hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀_ge1 hΘ1 hη_sum hp_pert hT
      hT_le hstep_fn), rfl, fun _ ↦ rfl⟩
  have hagree : ∀ m n, m ≤ n →
      (∀ l ≤ m, (seq n).W l = (seq m).W l ∧ (seq n).R l = (seq m).R l ∧
        (seq n).Q l = (seq m).Q l ∧ (seq n).Qinv l = (seq m).Qinv l ∧
        (seq n).Vinv l = (seq m).Vinv l) ∧
      (∀ l, l + 1 ≤ m → (seq n).Dstep l = (seq m).Dstep l) := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨fun l _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun l _ ↦ rfl⟩
    | @step k hmk ih =>
      have hk := directExtend_agree hι_seq hι_norm hα₀ hα₀_α hα₀_α₁ hθ₀_ge1 hΘ1 hη_sum
        hp_pert hT hT_le hstep_fn k (seq k)
      rw [← hseq_succ k] at hk
      exact ⟨fun l hl ↦ by
          have ha := hk.1 l (hl.trans hmk)
          have hb := ih.1 l hl
          exact ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.1.trans hb.2.2.1,
            ha.2.2.2.1.trans hb.2.2.2.1, ha.2.2.2.2.trans hb.2.2.2.2⟩,
        fun l hl ↦ (hk.2 l (Nat.le_trans hl hmk)).trans (ih.2 l hl)⟩
  let W : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).W l
  let R : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).R l
  let Q : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Q l
  let Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Qinv l
  let Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Vinv l
  let Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq (l + 1)).Dstep l
  have hQ0_seq : Q 0 = idMatrix d := by dsimp only [Q]; rw [hseq0]
  have hQi0_seq : Qinv 0 = idMatrix d := by dsimp only [Qinv]; rw [hseq0]
  have hR0_seq : R 0 = 0 := by dsimp only [R]; rw [hseq0]
  have hD0_seq : Dstep 0 = mainDiag (smoothPiece T θ₀ Θ 0) :=
    ((seq 1).hstep 1 le_rfl le_rfl).2.2.2.2.2.2.2.1 rfl
  refine ⟨W, R, Q, Qinv, Vinv, Dstep, hQ0_seq, hQi0_seq, hR0_seq, hD0_seq, fun l hl1 ↦ ?_⟩
  have hstep_l := (seq l).hstep l hl1 le_rfl
  have hQ_prev : (seq l).Q (l - 1) = Q (l - 1) :=
    ((hagree (l - 1) l (Nat.sub_le l 1)).1 (l - 1) le_rfl).2.2.1
  have hQi_prev : (seq l).Qinv (l - 1) = Qinv (l - 1) :=
    ((hagree (l - 1) l (Nat.sub_le l 1)).1 (l - 1) le_rfl).2.2.2.1
  have hD_prev : (seq l).Dstep (l - 1) = Dstep (l - 1) :=
    (hagree ((l - 1) + 1) l (Nat.sub_add_cancel hl1).le).2 (l - 1) le_rfl
  have hsum_eq : ∑ i ∈ Finset.range l, (seq l).Dstep i = ∑ i ∈ Finset.range l, Dstep i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i + 1 ≤ l := by have := Finset.mem_range.mp hi; omega
    exact (hagree (i + 1) l hil).2 i le_rfl
  have hQl_bds := hQl_thm (B := B l) hθ₀_Cql (k := l) (W := W) (Vinv := Vinv) (Q := Q)
    (Qinv := Qinv) hQ0_seq hQi0_seq (fun m hm1 hml ↦ by
    have hm_step := (seq l).hstep m hm1 hml
    have hQm : (seq l).Q m = Q m := ((hagree m l hml).1 m le_rfl).2.2.1
    have hQim : (seq l).Qinv m = Qinv m := ((hagree m l hml).1 m le_rfl).2.2.2.1
    have hWm : (seq l).W m = W m := ((hagree m l hml).1 m le_rfl).1
    have hVim : (seq l).Vinv m = Vinv m := ((hagree m l hml).1 m le_rfl).2.2.2.2
    have hm_sub : m - 1 ≤ l := (Nat.sub_le m 1).trans hml
    have hQmp : (seq l).Q (m - 1) = Q (m - 1) :=
      ((hagree (m - 1) l hm_sub).1 (m - 1) le_rfl).2.2.1
    have hQimp : (seq l).Qinv (m - 1) = Qinv (m - 1) :=
      ((hagree (m - 1) l hm_sub).1 (m - 1) le_rfl).2.2.2.1
    refine ⟨by rw [← hQm, ← hQmp, ← hWm]; exact hm_step.1,
      by rw [← hQim, ← hQimp, ← hVim]; exact hm_step.2.1, fun s hs ↦ ?_⟩
    have hbs := hm_step.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs
    have hml_tr := memSobolev_and_norm_le_of_le hι_seq hι_norm hml hbs.1
    have hml_v := memSobolev_and_norm_le_of_le hι_seq hι_norm hml hbs.2.2.1
    have hml_vi := memSobolev_and_norm_le_of_le hι_seq hι_norm hml
      (hbs.2.2.1.sub (memSobolev_idMatrix (hα₀_pos.le.trans hs.1)))
    exact ⟨by rw [← hWm]; exact hml_tr.1, by rw [← hWm]; exact hml_tr.2.trans hbs.2.1,
      by rw [← hVim]; exact hml_v.1, by rw [← hVim]; exact hml_vi.2.trans hbs.2.2.2.1⟩)
    l hl1 le_rfl
  rw [hQ_prev, hQi_prev, hD_prev, hsum_eq] at hstep_l
  refine ⟨hstep_l.1, hstep_l.2.1, hstep_l.2.2.1, hstep_l.2.2.2.1, hstep_l.2.2.2.2.1,
    hstep_l.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.1,
    hstep_l.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.1,
    hstep_l.2.2.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.2.2.1,
    hstep_l.2.2.2.2.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun s hs ↦ ?_⟩
  have hbs := hstep_l.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs
  have hq := hQl_bds s hs
  exact ⟨hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1, hbs.2.2.2.2.1, hbs.2.2.2.2.2,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩

/-- Fixed-algebra direct Nash-Moser iteration on a Banach algebra `B` under perturbative distality
stability `p + diag(D') ∈ DC_B(τ, γ)` for `‖D'‖_0 ≤ η`. -/
theorem nashMoser_iteration_direct {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ α₁ α τ γ δ η : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁)
    (hη : 0 < η) :
    let Θ := nashMoserTheta d α₀ δ
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        (∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf B D' → sobolevNorm B 0 D' ≤ η →
          IsDistalSeq B τ γ (fun i ↦ p i + D' i i)) →
        MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α) →
        ∃ W R Q Qinv Vinv Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          Q 0 = idMatrix d ∧ Qinv 0 = idMatrix d ∧ R 0 = 0 ∧
          Dstep 0 = mainDiag (smoothPiece T θ₀ Θ 0) ∧
          (∀ l, 1 ≤ l →
            Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
            Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
            Vinv l = neumannInv d (W l) ∧
            mulMatrix (Qinv l) (Q l) = idMatrix d ∧
            mulMatrix (Q l) (Qinv l) = idMatrix d ∧
            MemDiagInf B (Dstep (l - 1)) ∧
            sobolevNorm B 0 (Dstep (l - 1)) ≤ 3 * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α) ∧
            MemSobolevInf B (W l) ∧ mainDiag (W l) = 0 ∧
            MemSobolev B α₀ (commMatrix (diagMatrix p) (Q l)) ∧
            mulMatrix (Qinv l)
              (mulMatrix ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p) (Q l)) =
              diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
            mulMatrix (mulMatrix (Qinv l)
              ((∑ i ∈ Finset.range l, smoothPiece T θ₀ Θ i) + diagMatrix p)) (Q l) =
              diagMatrix p + (∑ i ∈ Finset.range l, Dstep i) + R l ∧
            ((∀ i, (p i).im = 0) → IsRealMatrix T →
              IsRealMatrix (Dstep (l - 1)) ∧ IsRealMatrix (W l) ∧ IsRealMatrix (Vinv l) ∧
              IsRealMatrix (Q l) ∧ IsRealMatrix (Qinv l) ∧ IsRealMatrix (R l)) ∧
            ∀ s ∈ Set.Icc α₀ α₁,
              MemSobolev B s (W l) ∧
              sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev B s (Vinv l) ∧
              sobolevNorm B s (Vinv l - idMatrix d) ≤
                2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev B s (R l) ∧
              sobolevNorm B s (R l) ≤ scaleTheta θ₀ Θ l ^ (s - α) ∧
              MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
              sobolevNorm B s (Qinv l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm B s (Q l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm B s (Qinv l - Qinv (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
              sobolevNorm B s (Q l - Q (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) := by
  intro Θ
  obtain ⟨C, hC_pos, hgr⟩ := nashMoser_iteration_direct_graded (d := d) (B := fun _ ↦ B)
    (fun _ ↦ AlgHom.id ℂ B) (fun _ _ _ ↦ rfl) (fun _ _ ↦ le_rfl)
    hα₀ hτ hγ hδ hα hα₁ hη le_rfl
  refine ⟨C, hC_pos, fun {θ₀} hθ₀_ge {p T} hp_pert hT hT_le ↦ ?_⟩
  exact hgr hθ₀_ge (fun k D' hD' hD'_bd ↦
    (hp_pert D' hD' hD'_bd).mono_params le_rfl (by positivity)
      (by rw [one_mul]; exact div_le_self hγ.le (one_le_pow₀ one_le_two)))
    (fun _ ↦ hT) (fun _ ↦ hT_le)

end DirectIteration

end Papers.arxiv_2201_07405
end
