module

public import Papers.arxiv_2201_07405.IterationScales

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence and Algebra-Transfer Helpers for Nash–Moser Reducibility

Shared convergence, contractive algebra-homomorphism transfer, telescoping matrix series,
diagonal series, and limit-intertwining extraction lemmas used in the proofs of
Theorem 2.1 (`\label{mthm1}`, `MainInverse.lean`) and Theorem 2.2 (`\label{mthm2}`,
`MainTheorems.lean`).

## Main declarations

- Algebra-homomorphism transfer: `Papers.«arxiv-2201.07405».memToeplitz_of_algHom`,
  `Papers.«arxiv-2201.07405».diagElem_of_algHom`, `Papers.«arxiv-2201.07405».memSobolev_of_algHom`,
  `Papers.«arxiv-2201.07405».sobolevNorm_le_of_algHom`,
  `Papers.«arxiv-2201.07405».memDiagInf_of_algHom`,
  `Papers.«arxiv-2201.07405».memSobolev_and_norm_le_chain`.
- Sobolev convergence and intertwining extraction:
  `Papers.«arxiv-2201.07405».memDiagInf_zero`,
  `Papers.«arxiv-2201.07405».eq_zero_of_sobolevNorm_eq_zero`,
  `Papers.«arxiv-2201.07405».isRealMatrix_matrixSeries`,
  `Papers.«arxiv-2201.07405».tendsto_entry_of_tendsto_sobolevNorm`,
  `Papers.«arxiv-2201.07405».tendsto_sobolevNorm_mulMatrix`,
  `Papers.«arxiv-2201.07405».extract_intertwine_of_conj`,
  `Papers.«arxiv-2201.07405».converge_telescoping_matrix`,
  `Papers.«arxiv-2201.07405».converge_diag_series`,
  `Papers.«arxiv-2201.07405».tendsto_smoothPiece_sum_sub`,
  `Papers.«arxiv-2201.07405».tendsto_scaleTheta_rpow_neg`.

## Source correspondence

- `main.tex`, Section 6 (lines 1811–2063): convergence of the
  iterated conjugacies `Q_l, Q_l^{-1}`, diagonal corrections `∑ D_l`, smoothed perturbations
  `∑ T_l`, and passage to the limiting intertwining identity.

## Formalization notes

None.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

section AlgHomTransfer

variable {d : ℕ}

/-- A `ℂ`-algebra homomorphism preserving evaluation into sequences preserves `MemToeplitz`. -/
theorem memToeplitz_of_algHom {B₁ B₂ : Type*}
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

/-- Diagonal elements transform functorially along a sequence-preserving algebra homomorphism. -/
theorem diagElem_of_algHom {B₁ B₂ : Type*}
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

/-- A contractive sequence-preserving algebra homomorphism preserves `MemSobolev`. -/
theorem memSobolev_of_algHom {B₁ B₂ : Type*}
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

/-- A contractive sequence-preserving algebra homomorphism contracts the Sobolev norm. -/
theorem sobolevNorm_le_of_algHom {B₁ B₂ : Type*}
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

/-- A contractive sequence-preserving algebra homomorphism preserves `MemDiagInf`. -/
theorem memDiagInf_of_algHom {B₁ B₂ : Type*}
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

/-- Membership and Sobolev-norm contraction along a chain of contractive algebra homomorphisms. -/
theorem memSobolev_and_norm_le_chain {B : ℕ → Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    (ι : ∀ k, B k →ₐ[ℂ] B (k + 1))
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    {s : ℝ} {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hM : MemSobolev (B 0) s M) (k : ℕ) :
    MemSobolev (B k) s M ∧ sobolevNorm (B k) s M ≤ sobolevNorm (B 0) s M := by
  induction k with
  | zero => exact ⟨hM, le_rfl⟩
  | succ k ih =>
    exact ⟨memSobolev_of_algHom (ι k) (hι_seq k) (hι_norm k) ih.1,
      (sobolevNorm_le_of_algHom (ι k) (hι_seq k) (hι_norm k) ih.1).trans ih.2⟩

end AlgHomTransfer

section SingleAlgebra

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- The zero matrix belongs to `MemDiagInf B`. -/
theorem memDiagInf_zero : MemDiagInf B (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :=
  ⟨fun _ hr ↦ MemSobolev.zero hr, by ext i j; simp⟩

/-- A Sobolev matrix with zero Sobolev norm vanishes identically. -/
theorem eq_zero_of_sobolevNorm_eq_zero {s : ℝ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemSobolev B s T) (h0 : sobolevNorm B s T = 0) : T = 0 := by
  ext i j
  have h := norm_entry_le_sobolevNorm hT i j
  rw [h0, zero_mul] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- A convergent series of real matrices has a real sum. -/
theorem isRealMatrix_matrixSeries {s : ℝ} {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n ↦ sobolevNorm B s (F n))
    (hreal : ∀ n, IsRealMatrix (F n)) : IsRealMatrix (matrixSeries F) := by
  intro i j
  have hsum_ij : Summable fun n ↦ F n i j := by
    refine Summable.of_norm_bounded (g := fun n ↦ sobolevNorm B s (F n) *
        japaneseBracket (i - j) ^ (-s)) (hsum.mul_right _) fun n ↦
      norm_entry_le_sobolevNorm (hF n) i j
  rw [matrixSeries_apply]
  have him : Complex.imCLM (∑' n, F n i j) = ∑' n, Complex.imCLM (F n i j) :=
    Complex.imCLM.map_tsum hsum_ij
  change Complex.imCLM (∑' n, F n i j) = 0
  rw [him]
  have h0 : ∀ n, Complex.imCLM (F n i j) = 0 := fun n ↦ hreal n i j
  simp [h0]

/-- Convergence in Sobolev norm implies entrywise convergence. -/
theorem tendsto_entry_of_tendsto_sobolevNorm {s : ℝ}
    {A : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {L : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hmem : ∀ n, MemSobolev B s (A n - L))
    (htend : Tendsto (fun n ↦ sobolevNorm B s (A n - L)) atTop (𝓝 0)) (i j : Fin d → ℤ) :
    Tendsto (fun n ↦ A n i j) atTop (𝓝 (L i j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [zero_mul] using htend.mul_const (japaneseBracket (i - j) ^ (-s)))
  simpa only [Pi.sub_apply] using norm_entry_le_sobolevNorm (hmem n) i j

/-- Matrix multiplication is jointly continuous in Sobolev norm for `s > d / 2`. -/
theorem tendsto_sobolevNorm_mulMatrix {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {A A' : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {L L' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : ∀ n, MemSobolev B s (A n)) (hA' : ∀ n, MemSobolev B s (A' n))
    (hL : MemSobolev B s L) (hL' : MemSobolev B s L')
    (htA : Tendsto (fun n ↦ sobolevNorm B s (A n - L)) atTop (𝓝 0))
    (htA' : Tendsto (fun n ↦ sobolevNorm B s (A' n - L')) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sobolevNorm B s (mulMatrix (A n) (A' n) - mulMatrix L L')) atTop (𝓝 0) := by
  have hC0 : 0 < tameC0 d s := tameC0_pos hs
  have hbound : ∀ n, sobolevNorm B s (mulMatrix (A n) (A' n) - mulMatrix L L') ≤
      tameC0 d s * sobolevNorm B s (A n - L) *
        (sobolevNorm B s (A' n - L') + sobolevNorm B s L') +
      tameC0 d s * sobolevNorm B s L * sobolevNorm B s (A' n - L') := fun n ↦ by
    have hdecomp : mulMatrix (A n) (A' n) - mulMatrix L L' =
        mulMatrix (A n - L) (A' n) + mulMatrix L (A' n - L') := by
      rw [mulMatrix_sub_left hs (hA n) hL (hA' n), mulMatrix_sub_right hs hL (hA' n) hL']
      abel
    rw [hdecomp]
    have hm1 := memSobolev_mulMatrix hs le_rfl ((hA n).sub hL) (hA' n)
    have hm2 := memSobolev_mulMatrix hs le_rfl hL ((hA' n).sub hL')
    have htri := sobolevNorm_add_le hm1 hm2
    have hb1 := sobolevNorm_mulMatrix_base_le hs ((hA n).sub hL) (hA' n)
    have hb2 := sobolevNorm_mulMatrix_base_le hs hL ((hA' n).sub hL')
    have hA'le : sobolevNorm B s (A' n) ≤ sobolevNorm B s (A' n - L') + sobolevNorm B s L' := by
      have heq : A' n = (A' n - L') + L' := by abel
      conv_lhs => rw [heq]
      exact sobolevNorm_add_le ((hA' n).sub hL') hL'
    have h1 : tameC0 d s * sobolevNorm B s (A n - L) * sobolevNorm B s (A' n) ≤
        tameC0 d s * sobolevNorm B s (A n - L) *
          (sobolevNorm B s (A' n - L') + sobolevNorm B s L') :=
      mul_le_mul_of_nonneg_left hA'le (mul_nonneg hC0.le (sobolevNorm_nonneg _ _))
    linarith
  have hlim : Tendsto (fun n ↦
      tameC0 d s * sobolevNorm B s (A n - L) *
        (sobolevNorm B s (A' n - L') + sobolevNorm B s L') +
      tameC0 d s * sobolevNorm B s L * sobolevNorm B s (A' n - L')) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ tameC0 d s * sobolevNorm B s (A n - L) *
        (sobolevNorm B s (A' n - L') + sobolevNorm B s L')) atTop
        (𝓝 (tameC0 d s * 0 * (0 + sobolevNorm B s L'))) :=
      ((tendsto_const_nhds.mul htA).mul (htA'.add tendsto_const_nhds))
    have h2 : Tendsto (fun n ↦ tameC0 d s * sobolevNorm B s L * sobolevNorm B s (A' n - L'))
        atTop (𝓝 (tameC0 d s * sobolevNorm B s L * 0)) :=
      tendsto_const_nhds.mul htA'
    simpa only [mul_zero, zero_mul, add_zero] using h1.add h2
  exact squeeze_zero (fun n ↦ sobolevNorm_nonneg _ _) hbound hlim

/-- Extracting the intertwining identity `P Q + [D, Q] = Q E` from the conjugation identity
`Q^{-1} ((P + D) Q) = D + E` without boundedness assumptions on `D`. -/
theorem extract_intertwine_of_conj {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {P Q Qinv E : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hP : MemSobolev B α₀ P) (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q))
    (hQiQ : mulMatrix Qinv Q = idMatrix d) (hQQi : mulMatrix Q Qinv = idMatrix d)
    (hconj : mulMatrix Qinv (mulMatrix (P + diagMatrix p) Q) = diagMatrix p + E) :
    mulMatrix P Q + commMatrix (diagMatrix p) Q = mulMatrix Q E := by
  have hPQ := memSobolev_mulMatrix hα₀ le_rfl hP hQ
  have hQiQ_ij : ∀ i j, (∑' m, Qinv i m * Q m j) * p j = diagMatrix p i j := fun i j ↦ by
    have h := congrFun (congrFun hQiQ i) j
    rw [mulMatrix_apply] at h; rw [h]; by_cases hij : i = j <;> simp [hij]
  have h_mid : ∀ m j, mulMatrix (P + diagMatrix p) Q m j =
      mulMatrix P Q m j + commMatrix (diagMatrix p) Q m j + Q m j * p j := fun m j ↦ by
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ (P + diagMatrix p) m r * Q r j) =
        fun r ↦ P m r * Q r j + diagMatrix p m r * Q r j := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hP hQ m j
    have hs2 : Summable fun r ↦ diagMatrix p m r * Q r j :=
      summable_of_ne_finset_zero (s := {m}) fun r hr ↦ by
        simp [diagMatrix_apply, Ne.symm (Finset.mem_singleton.not.mp hr)]
    have hts2 : (∑' r, diagMatrix p m r * Q r j) = p m * Q m j := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr.symm]),
        diagMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hsplit, hs1.tsum_add hs2, hts2, commMatrix_diagMatrix_left, mulMatrix_apply]
    ring
  have hQi_eq : mulMatrix Qinv (mulMatrix P Q + commMatrix (diagMatrix p) Q) = E := by
    ext i j
    have hsA := summable_mulMatrix_entry hα₀ hQi hPQ i j
    have hsB := summable_mulMatrix_entry hα₀ hQi hDQ i j
    have hsC := (summable_mulMatrix_entry hα₀ hQi hQ i j).mul_right (p j)
    have h1 := congrFun (congrFun hconj i) j
    rw [mulMatrix_apply] at h1
    have hpt : (fun m ↦ Qinv i m * mulMatrix (P + diagMatrix p) Q m j) =
        fun m ↦ Qinv i m * mulMatrix P Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_mid m j]; ring
    rw [hpt, hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
      ← mulMatrix_apply, ← mulMatrix_apply] at h1
    rw [mulMatrix_add_right hα₀ hQi hPQ hDQ]
    simp only [Pi.add_apply] at h1 ⊢
    linear_combination h1
  calc mulMatrix P Q + commMatrix (diagMatrix p) Q
      = mulMatrix (idMatrix d) (mulMatrix P Q + commMatrix (diagMatrix p) Q) :=
        (mulMatrix_idMatrix_left _).symm
    _ = mulMatrix (mulMatrix Q Qinv) (mulMatrix P Q + commMatrix (diagMatrix p) Q) := by rw [hQQi]
    _ = mulMatrix Q (mulMatrix Qinv (mulMatrix P Q + commMatrix (diagMatrix p) Q)) :=
        mulMatrix_assoc hα₀ hQ hQi (hPQ.add hDQ)
    _ = mulMatrix Q E := by rw [hQi_eq]

/-- Convergence of a telescoping matrix sequence `F_k` with geometric step bounds
`‖F_l - F_{l-1}‖_s ≤ θ_{l-1}^{-δ}`. -/
theorem converge_telescoping_matrix {s δ θ₀ Θ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ) {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF0 : F 0 = idMatrix d)
    (hFm : ∀ l, 1 ≤ l → MemSobolev B s (F l))
    (hFdiff : ∀ l, 1 ≤ l → sobolevNorm B s (F l - F (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (-δ)) :
    let L := idMatrix d + matrixSeries fun n : ℕ ↦ F (n + 1) - F n
    MemSobolev B s L ∧
      sobolevNorm B s (L - idMatrix d) ≤ (1 - Θ ^ (-δ))⁻¹ * θ₀ ^ (-δ) ∧
      Tendsto (fun k ↦ sobolevNorm B s (F k - L)) atTop (𝓝 0) ∧
      ((∀ l, 1 ≤ l → IsRealMatrix (F l)) → IsRealMatrix L) := by
  intro L
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hΘ_pos : 0 < Θ := zero_lt_one.trans hΘ
  have hΘ_lt1 : Θ ^ (-δ) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ (neg_lt_zero.mpr hδ)
  have hI : MemSobolev B s (idMatrix d) := memSobolev_idMatrix hs
  have hdiff_mem : ∀ n : ℕ, MemSobolev B s (F (n + 1) - F n) := fun n ↦ by
    rcases n with _ | n
    · rw [hF0]; exact (hFm 1 le_rfl).sub hI
    · exact (hFm (n + 2) (by omega)).sub (hFm (n + 1) (by omega))
  have hterm_bd : ∀ n : ℕ,
      sobolevNorm B s (F (n + 1) - F n) ≤ θ₀ ^ (-δ) * (Θ ^ (-δ)) ^ n := fun n ↦ by
    have h1 := hFdiff (n + 1) (by omega)
    rw [Nat.add_sub_cancel, scaleTheta_def,
      Real.mul_rpow hθ₀_pos.le (pow_nonneg hΘ_pos.le _),
      ← Real.rpow_natCast Θ n, ← Real.rpow_mul hΘ_pos.le, mul_comm (n : ℝ),
      Real.rpow_mul hΘ_pos.le, Real.rpow_natCast] at h1
    exact h1
  have hgeom : Summable fun n : ℕ ↦ θ₀ ^ (-δ) * (Θ ^ (-δ)) ^ n :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1).mul_left _
  have hsum_norm : Summable fun n : ℕ ↦ sobolevNorm B s (F (n + 1) - F n) :=
    Summable.of_nonneg_of_le (fun _ ↦ sobolevNorm_nonneg _ _) hterm_bd hgeom
  have hS_mem : MemSobolev B s (matrixSeries fun n : ℕ ↦ F (n + 1) - F n) :=
    memSobolev_matrixSeries hdiff_mem hsum_norm
  have hL_mem : MemSobolev B s L := hI.add hS_mem
  have hL_sub : L - idMatrix d = matrixSeries fun n : ℕ ↦ F (n + 1) - F n := by
    dsimp only [L]; abel
  have hL_norm : sobolevNorm B s (L - idMatrix d) ≤ (1 - Θ ^ (-δ))⁻¹ * θ₀ ^ (-δ) := by
    rw [hL_sub]
    calc sobolevNorm B s (matrixSeries fun n : ℕ ↦ F (n + 1) - F n)
        ≤ ∑' n : ℕ, sobolevNorm B s (F (n + 1) - F n) :=
          sobolevNorm_matrixSeries_le hdiff_mem hsum_norm
      _ ≤ ∑' n : ℕ, θ₀ ^ (-δ) * (Θ ^ (-δ)) ^ n :=
          Summable.tsum_le_tsum hterm_bd hsum_norm hgeom
      _ = θ₀ ^ (-δ) * (1 - Θ ^ (-δ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1]
      _ = (1 - Θ ^ (-δ))⁻¹ * θ₀ ^ (-δ) := mul_comm _ _
  have htend : Tendsto (fun k ↦ sobolevNorm B s (F k - L)) atTop (𝓝 0) := by
    have ht := tendsto_sobolevNorm_matrixSeries_sub_sum_range hdiff_mem hsum_norm
    refine ht.congr fun k ↦ ?_
    have htele : ∑ i ∈ Finset.range k, (F (i + 1) - F i) = F k - idMatrix d := by
      simpa [hF0] using Finset.sum_range_sub (fun i ↦ F i) k
    have heq : (matrixSeries fun n : ℕ ↦ F (n + 1) - F n) -
        ∑ i ∈ Finset.range k, (F (i + 1) - F i) = -(F k - L) := by
      rw [htele]; dsimp only [L]; abel
    rw [heq, sobolevNorm_neg]
  have hreal : (∀ l, 1 ≤ l → IsRealMatrix (F l)) → IsRealMatrix L := fun hr ↦ by
    refine isRealMatrix_idMatrix.add (isRealMatrix_matrixSeries hdiff_mem hsum_norm fun n ↦ ?_)
    rcases n with _ | n
    · rw [hF0]; exact (hr 1 le_rfl).sub isRealMatrix_idMatrix
    · exact (hr (n + 2) (by omega)).sub (hr (n + 1) (by omega))
  exact ⟨hL_mem, hL_norm, htend, hreal⟩

/-- Convergence of the diagonal counterterm series `∑ D_l` in `MemDiagInf B` and all Sobolev
norms. -/
theorem converge_diag_series {α₀ α θ₀ Θ : ℝ} (hα₀_α : α₀ < α) (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ)
    {Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hDmem : ∀ l, MemDiagInf B (Dstep l))
    (hDbd : ∀ l, sobolevNorm B 0 (Dstep l) ≤ 3 * scaleTheta θ₀ Θ l ^ (α₀ - α)) :
    let Dp := matrixSeries Dstep
    MemDiagInf B Dp ∧
      sobolevNorm B 0 Dp ≤ 3 * (1 - Θ ^ (α₀ - α))⁻¹ * θ₀ ^ (α₀ - α) ∧
      (∀ s : ℝ, 0 ≤ s →
        Tendsto (fun k ↦ sobolevNorm B s ((∑ i ∈ Finset.range k, Dstep i) - Dp)) atTop (𝓝 0)) ∧
      ((∀ l, IsRealMatrix (Dstep l)) → IsRealMatrix Dp) := by
  intro Dp
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hΘ_pos : 0 < Θ := zero_lt_one.trans hΘ
  have hα_neg : α₀ - α < 0 := by linarith
  have hΘ_lt1 : Θ ^ (α₀ - α) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ hα_neg
  have hterm_bd : ∀ l : ℕ,
      sobolevNorm B 0 (Dstep l) ≤ (3 * θ₀ ^ (α₀ - α)) * (Θ ^ (α₀ - α)) ^ l := fun l ↦ by
    have h1 := hDbd l
    rw [scaleTheta_def, Real.mul_rpow hθ₀_pos.le (pow_nonneg hΘ_pos.le _),
      ← Real.rpow_natCast Θ l, ← Real.rpow_mul hΘ_pos.le, mul_comm (l : ℝ),
      Real.rpow_mul hΘ_pos.le, Real.rpow_natCast] at h1
    linarith
  have hgeom : Summable fun l : ℕ ↦ (3 * θ₀ ^ (α₀ - α)) * (Θ ^ (α₀ - α)) ^ l :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1).mul_left _
  have hsum_s : ∀ s : ℝ, Summable fun l : ℕ ↦ sobolevNorm B s (Dstep l) := fun s ↦ by
    have heq : (fun l : ℕ ↦ sobolevNorm B s (Dstep l)) = fun l ↦ sobolevNorm B 0 (Dstep l) :=
      funext fun l ↦ sobolevNorm_eq_of_memDiagInf (hDmem l) s
    rw [heq]
    exact Summable.of_nonneg_of_le (fun _ ↦ sobolevNorm_nonneg _ _) hterm_bd hgeom
  have hDp_inf : MemSobolevInf B Dp := fun s hs ↦
    memSobolev_matrixSeries (fun l ↦ (hDmem l).1 s hs) (hsum_s s)
  have hDp_diag : mainDiag Dp = Dp := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp only [mainDiag_apply, hij, ↓reduceIte, Dp, matrixSeries_apply]
      symm
      have h0 : ∀ l, Dstep l i j = 0 := fun l ↦ by
        have h := congrFun (congrFun (hDmem l).2 i) j
        simpa [mainDiag_apply, hij] using h.symm
      simp [h0]
  have hDp_norm : sobolevNorm B 0 Dp ≤ 3 * (1 - Θ ^ (α₀ - α))⁻¹ * θ₀ ^ (α₀ - α) := by
    calc sobolevNorm B 0 Dp
        ≤ ∑' l : ℕ, sobolevNorm B 0 (Dstep l) :=
          sobolevNorm_matrixSeries_le (fun l ↦ (hDmem l).1 0 le_rfl) (hsum_s 0)
      _ ≤ ∑' l : ℕ, (3 * θ₀ ^ (α₀ - α)) * (Θ ^ (α₀ - α)) ^ l :=
          Summable.tsum_le_tsum hterm_bd (hsum_s 0) hgeom
      _ = (3 * θ₀ ^ (α₀ - α)) * (1 - Θ ^ (α₀ - α))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1]
      _ = 3 * (1 - Θ ^ (α₀ - α))⁻¹ * θ₀ ^ (α₀ - α) := by ring
  have htend : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun k ↦ sobolevNorm B s ((∑ i ∈ Finset.range k, Dstep i) - Dp)) atTop (𝓝 0) :=
    fun s hs ↦ by
      have ht := tendsto_sobolevNorm_matrixSeries_sub_sum_range
        (fun l ↦ (hDmem l).1 s hs) (hsum_s s)
      refine ht.congr fun k ↦ ?_
      rw [show Dp - ∑ i ∈ Finset.range k, Dstep i = -((∑ i ∈ Finset.range k, Dstep i) - Dp) by abel,
        sobolevNorm_neg]
  have hreal : (∀ l, IsRealMatrix (Dstep l)) → IsRealMatrix Dp := fun hr ↦
    isRealMatrix_matrixSeries (fun l ↦ (hDmem l).1 0 le_rfl) (hsum_s 0) hr
  exact ⟨⟨hDp_inf, hDp_diag⟩, hDp_norm, htend, hreal⟩

/-- Partial sums of smoothing pieces converge to `T` in the `(α - τ - 7δ)`-Sobolev norm. -/
theorem tendsto_smoothPiece_sum_sub {α₀ α τ δ θ₀ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ)
    {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hT : MemSobolev B (α + 4 * δ) T) :
    Tendsto (fun k : ℕ ↦ sobolevNorm B (α - τ - 7 * δ)
      ((∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i) - T)) atTop (𝓝 0) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hΘ_pos : 0 < Θ := zero_lt_one.trans hΘ
  have hT_α : MemSobolev B α T := hT.mono (by linarith) (by linarith)
  have hle_bd : ∀ k : ℕ, sobolevNorm B (α - τ - 7 * δ)
      ((∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i) - T) ≤
      (θ₀ ^ (-(τ + 7 * δ)) * sobolevNorm B α T) * (Θ ^ (-(τ + 7 * δ))) ^ k := fun k ↦ by
    rw [sum_range_smoothPiece,
      show smoothOp (scaleTheta θ₀ Θ k) T - T = -(T - smoothOp (scaleTheta θ₀ Θ k) T) by abel,
      sobolevNorm_neg]
    have h1 := sobolevNorm_sub_smoothOp_le (scaleTheta_pos hθ₀_pos hΘ_pos k)
      (by linarith : α - τ - 7 * δ ≤ α) hT_α
    have hpow : scaleTheta θ₀ Θ k ^ (α - τ - 7 * δ - α) =
        θ₀ ^ (-(τ + 7 * δ)) * (Θ ^ (-(τ + 7 * δ))) ^ k := by
      rw [show α - τ - 7 * δ - α = -(τ + 7 * δ) by ring, scaleTheta_def,
        Real.mul_rpow hθ₀_pos.le (pow_nonneg hΘ_pos.le _),
        ← Real.rpow_natCast Θ k, ← Real.rpow_mul hΘ_pos.le, mul_comm (k : ℝ),
        Real.rpow_mul hΘ_pos.le, Real.rpow_natCast]
    rw [hpow] at h1
    linarith
  have hΘ_lt1 : Θ ^ (-(τ + 7 * δ)) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hΘ (by linarith : -(τ + 7 * δ) < 0)
  have hlim : Tendsto (fun k : ℕ ↦
      (θ₀ ^ (-(τ + 7 * δ)) * sobolevNorm B α T) * (Θ ^ (-(τ + 7 * δ))) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1).const_mul _
  exact squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _) hle_bd hlim

/-- Negative powers of the geometric Nash–Moser scale `θ_k = θ₀ Θ^k` tend to zero. -/
theorem tendsto_scaleTheta_rpow_neg {θ₀ Θ r : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 < Θ) (hr : r < 0) :
    Tendsto (fun k : ℕ ↦ scaleTheta θ₀ Θ k ^ r) atTop (𝓝 0) := by
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hΘ_pos : 0 < Θ := zero_lt_one.trans hΘ
  have hΘ_lt1 : Θ ^ r < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ hr
  have heq : (fun k : ℕ ↦ scaleTheta θ₀ Θ k ^ r) = fun k ↦ θ₀ ^ r * (Θ ^ r) ^ k := funext fun k ↦ by
    rw [scaleTheta_def, Real.mul_rpow hθ₀_pos.le (pow_nonneg hΘ_pos.le _),
      ← Real.rpow_natCast Θ k, ← Real.rpow_mul hΘ_pos.le, mul_comm (k : ℝ),
      Real.rpow_mul hΘ_pos.le, Real.rpow_natCast]
  rw [heq]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hΘ_pos.le _) hΘ_lt1).const_mul _

end SingleAlgebra

end Papers.arxiv_2201_07405
end
