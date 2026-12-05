module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2206_03730.FrobeniusNorm
public import Papers.arxiv_2206_03730.LanczosProcess
public import Papers.arxiv_2206_03730.MatchingMoment
public import Papers.arxiv_2206_03730.TimeOrderedDiscretization

/-!
# Breakdowns, Condition Monitoring, Polarization, and Error Measures

Formalization of Sec. 3.2 (line 357), Sec. 3.4 (lines 478–485), Sec. 4 (lines 492–524), and
Secs. 5.1–5.2 (lines 587–641) of `arXiv:2206.03730v1`, under standard Lean axioms.

## Main declarations

* Sec. 3.2: `lanczosWHat_one_starHyperVecInner_lanczosV_zero`, `step2_normalization_discrepancy`.
* Sec. 3.4: `jacobiTensor_tridiag_card`, `jacobiTensor_nonzero_block_card_*`,
  `matrix_mul_of_isLowerTriangular`, `lowerTriangular_mul_scalar_count`.
* Sec. 4: `lanczos{V,W}Hat_eq_zero_iff_*`, `lanczos_full_dim_*`, `lanczos_steps_le_dim`,
  `luckyCrit{V,W}`, `IsSeriousBreakdown`, `serious_breakdown_witness`,
  `lanczosBeta_l2CondNumber_*`, `allOnesVec`, `timeOrderedBilinearForm_basis_polarization`.
* Secs. 5.1–5.2: `orthoRelError`, `recurrenceRelError{V,W}`, `momentRelError`, `solRelError`,
  `sampledKernelMatrix`, `coeffRelError`, positivity and vanishing theorems.

## Formalization Notes

* Sec. 3.2 (line 357): writes `β_1 = Ŵ_2^D * V̂_2 = Ŵ_2^D * V_1`; in fact `Ŵ_2^D * V_1 = 0`,
  whereas `Ŵ_2^D * V̂_2 = Ŵ_2^D * (𝒜 * V_1)` and step 2 uses `β_2` (`lanczosBeta ... 1`) rather
  than `β_1 = 0` (`lanczosBeta ... 0`; `step2_normalization_discrepancy`).
* Sec. 3.4 (line 484): states `3n - 1` nonzero blocks in `𝒯_n` (`n ≥ 1`), whereas block
  tridiagonality allows at most `3n - 2 < 3n - 1` (`jacobiTensor_nonzero_block_card_lt_claimed`),
  and at `n = 1` the total block count `1 < 3 * 1 - 1 = 2`.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### 1. Section 3.2 Step-2 Normalization Check and Witness -/

section Step2Check

/-- Under `star w ⬝ᵥ v = 1`, `Ŵ_1^D` is `⋆`-orthogonal to `V_0`. -/
theorem lanczosWHat_one_starHyperVecInner_lanczosV_zero {R : Type*} [CommRing R] [Star R]
    {N M : ℕ} (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (γ : ℕ → Matrix (Fin M) (Fin M) R)
    (hwv : star w ⬝ᵥ v = 1) : lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosV 𝒜 v w γ 0 = 0 :=
  lanczosWHat_starHyperVecInner_lanczosV_eq_zero ((isBreakdownFreeLanczos_def 𝒜 v w γ 1).mpr
    ⟨hwv, fun _ hk1 hk ↦ absurd hk1 (not_le_of_gt hk)⟩) le_rfl Nat.zero_lt_one

/-- Under `star w ⬝ᵥ v = 1`, `Ŵ_1^D ⋆ₕ V̂_1 = Ŵ_1^D ⋆ₕ (𝒜 ⋆ᵥ V_0)` (not `Ŵ_1^D ⋆ₕ V_0`). -/
theorem lanczosWHat_starHyperVecInner_lanczosVHat_one {R : Type*} [CommRing R] [Star R]
    {N M : ℕ} (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (γ : ℕ → Matrix (Fin M) (Fin M) R)
    (hwv : star w ⬝ᵥ v = 1) :
    lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosVHat 𝒜 v w γ 1 =
      lanczosWHat 𝒜 v w γ 1 ⋆ₕ (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ 0) := by
  rw [lanczosVHat_succ]
  simp only [↓reduceIte, sub_zero, starHyperVecInner_sub, starHyperVecInner_hyperVecMatRight,
    lanczosWHat_one_starHyperVecInner_lanczosV_zero 𝒜 v w γ hwv, zero_mul]

/-- Concrete breakdown-free `Fin 3 × Fin 2` witness over `ℂ` exhibiting `Ŵ_1^D ⋆ₕ V_0 = 0`,
`Ŵ_1^D ⋆ₕ V̂_1 = 1 ≠ 0`, and `β_0 = 0 ≠ β_1`. -/
theorem step2_normalization_discrepancy :
    ∃ (𝒜 : Tensor4 ℂ 3 3 2) (v w : Fin 3 → ℂ) (γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      IsBreakdownFreeLanczos 𝒜 v w γ 2 ∧ lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosV 𝒜 v w γ 0 = 0 ∧
      lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosVHat 𝒜 v w γ 1 = 1 ∧
      lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosVHat 𝒜 v w γ 1 ≠ 0 ∧
      lanczosBeta 𝒜 v w γ 0 = 0 ∧ lanczosBeta 𝒜 v w γ 0 ≠ lanczosBeta 𝒜 v w γ 1 := by
  let 𝒜 : Tensor4 ℂ 3 3 2 :=
    Matrix.of fun i₁ i₂ ↦ if i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1 then 1 else 0
  let v : Fin 3 → ℂ := ![1, 0, 0]; let u : Fin 3 → ℂ := ![0, 1, 0]
  let γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  have hwv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hW0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) = v ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [v]
  have hAV0 : 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = u ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, u, Fin.sum_univ_three]
  have hWA0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) ᵥ⋆ 𝒜 = u ⊗ᵢ 1 := by
    rw [hW0]; ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, u, Fin.sum_univ_three]
  have hα0 : lanczosAlpha 𝒜 v v γ 0 = 0 := by
    rw [lanczosAlpha_def, lanczosW_zero, lanczosV_zero, hW0, hAV0,
      starHyperVecInner_vecToHyperVec_vecToHyperVec]; simp [v, u, dotProduct, Fin.sum_univ_three]
  have hinner : lanczosWHat 𝒜 v v γ 1 ⋆ₕ lanczosVHat 𝒜 v v γ 1 = 1 := by
    rw [lanczosWHat_succ, lanczosVHat_succ, lanczosW_zero, lanczosV_zero, hWA0, hAV0, hα0]
    simp [starHyperVecInner_vecToHyperVec_vecToHyperVec, u, dotProduct, Fin.sum_univ_three]
  have hβ1 : lanczosBeta 𝒜 v v γ 1 = 1 := by rw [lanczosBeta_succ, hinner]; simp [γ]
  refine ⟨𝒜, v, v, γ, (isBreakdownFreeLanczos_def 𝒜 v v γ 2).mpr ⟨hwv, fun k hk1 hk2 ↦ ?_⟩,
    lanczosWHat_one_starHyperVecInner_lanczosV_zero 𝒜 v v γ hwv, hinner, hinner ▸ one_ne_zero,
    lanczosBeta_zero 𝒜 v v γ, by rw [lanczosBeta_zero, hβ1]; exact zero_ne_one⟩
  obtain rfl : k = 1 := by omega
  exact ⟨isUnit_one, hβ1 ▸ isUnit_one⟩

end Step2Check

/-! ### 2. Section 3.4 Tridiagonal Block and Lower-Triangular Operation Counts -/

section OperationCounts

private lemma finset_card_diag_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = p.2.1).card = n :=
  (Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (fun i _ ↦ (i, i))
    (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) fun p hp ↦
      ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext (Finset.mem_filter.mp hp).2)⟩).symm.trans
    (Fintype.card_fin n)
private lemma finset_card_superdiag_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.1 = p.1.1 + 1).card = n - 1 :=
  (Finset.card_bij (s := (Finset.univ : Finset (Fin (n - 1))))
    (fun k _ ↦ ((⟨k.1, by omega⟩ : Fin n), (⟨k.1 + 1, by omega⟩ : Fin n))) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext <| by simpa using congrArg (fun p : Fin n × Fin n ↦ p.1.1) h)
    fun p hp ↦ ⟨⟨p.1.1, by have := (Finset.mem_filter.mp hp).2; omega⟩, Finset.mem_univ _,
      Prod.ext (Fin.ext rfl) (Fin.ext (Finset.mem_filter.mp hp).2.symm)⟩).symm.trans
    (Fintype.card_fin (n - 1))
private lemma finset_card_subdiag_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = p.2.1 + 1).card = n - 1 :=
  (Finset.card_bij (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.1 = p.1.1 + 1)
    (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩).symm.trans (finset_card_superdiag_pairs n)

/-- For `1 ≤ n`, the tridiagonal index set in `Fin n × Fin n` has cardinality `3 * n - 2`. -/
theorem jacobiTensor_tridiag_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.1 = p.2.1 ∨ p.2.1 = p.1.1 + 1 ∨ p.1.1 = p.2.1 + 1).card = 3 * n - 2 := by
  have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1.1 = p.2.1 ∨ p.2.1 = p.1.1 + 1 ∨ p.1.1 = p.2.1 + 1) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = p.2.1) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.1 = p.1.1 + 1) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = p.2.1 + 1)) := by ext p; simp
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
     Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
    finset_card_diag_pairs, finset_card_superdiag_pairs, finset_card_subdiag_pairs]; omega

/-- Every `n × n` Jacobi tensor (`1 ≤ n`) has at most `3 * n - 2` nonzero blocks. -/
theorem jacobiTensor_nonzero_block_card_le {R : Type*} [Zero R] [DecidableEq R] {n M : ℕ}
    (hn : 1 ≤ n) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ jacobiTensor n α β γ p.1 p.2 ≠ 0).card ≤
      3 * n - 2 := by
  refine (Finset.card_le_card fun p hp ↦ ?_).trans_eq (jacobiTensor_tridiag_card hn)
  rw [Finset.mem_filter] at hp ⊢; refine ⟨Finset.mem_univ p, ?_⟩
  by_contra hnot; exact hp.2 (jacobiTensor_eq_zero_of_dist_gt_one α β γ (by omega))

/-- For `1 ≤ n`, the tridiagonal nonzero block bound `3 * n - 2` is strictly smaller than
`3 * n - 1`, and at `n = 1` total blocks satisfy `1 < 3 * 1 - 1`. -/
theorem jacobiTensor_nonzero_block_card_lt_claimed {R : Type*} [Zero R] [DecidableEq R] {n M : ℕ}
    (hn : 1 ≤ n) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ jacobiTensor n α β γ p.1 p.2 ≠ 0).card ≤
        3 * n - 2 ∧ 3 * n - 2 < 3 * n - 1 ∧
      (Finset.univ.filter fun p : Fin n × Fin n ↦ jacobiTensor n α β γ p.1 p.2 ≠ 0).card <
        3 * n - 1 ∧ Fintype.card (Fin 1 × Fin 1) < 3 * 1 - 1 :=
  ⟨jacobiTensor_nonzero_block_card_le hn α β γ, by omega,
    lt_of_le_of_lt (jacobiTensor_nonzero_block_card_le hn α β γ) (by omega), by simp⟩

/-- Left multiplication by a lower-triangular `M × M` matrix `L` restricts the sum to `k ≤ i`. -/
theorem matrix_mul_of_isLowerTriangular {R : Type*} [Semiring R] {M : ℕ}
    {L B : Matrix (Fin M) (Fin M) R} (hL : ∀ i k : Fin M, i < k → L i k = 0) (i j : Fin M) :
    (L * B) i j = ∑ k : Fin M, if k ≤ i then L i k * B k j else 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k ≤ i; · simp [hki]
  · simp [hki, hL i k (lt_of_not_ge hki)]

private lemma lowerTriangular_row_sum (M : ℕ) :
    (∑ i : Fin M, ∑ k : Fin M, if k ≤ i then (1 : ℕ) else 0) = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hlast : (∑ k : Fin (M + 1), if k ≤ Fin.last M then (1 : ℕ) else 0) = M + 1 := by
      simp [Fin.le_last]
    have hcast : (∑ i : Fin M, ∑ k : Fin (M + 1), if k ≤ Fin.castSucc i then (1 : ℕ) else 0) =
        ∑ i : Fin M, ∑ k : Fin M, if k ≤ i then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_castSucc]
        have hnot : ¬ Fin.last M ≤ Fin.castSucc i := fun h ↦ by
          have := Fin.val_le_of_le h; simp only [Fin.val_last, Fin.val_castSucc] at this; omega
        simp [hnot, Fin.castSucc_le_castSucc_iff]
    rw [Fin.sum_univ_castSucc, hcast, ih, hlast,
      show (M + 1) * (M + 1 + 1) = M * (M + 1) + 2 * (M + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Exact scalar multiplication count `M * (M * (M + 1) / 2)` for lower-triangular `M × M`
matrix multiplication. -/
theorem lowerTriangular_mul_scalar_count (M : ℕ) :
    (∑ _j : Fin M, ∑ i : Fin M, ∑ k : Fin M, if k ≤ i then (1 : ℕ) else 0) =
      M * (M * (M + 1) / 2) := by
  simp_rw [lowerTriangular_row_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul]

end OperationCounts

/-! ### 3. Section 4 Lucky Breakdowns and Full-Dimension Termination -/

section LuckyBreakdown

variable {R : Type*} [CommRing R] [StarRing R] {N M : ℕ}
  {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {γ : ℕ → Matrix (Fin M) (Fin M) R}

/-- Exact equivalence between primal lucky breakdown `V̂_n = 0` and `𝒜`-invariance of
`𝒦_n(𝒜, v ⊗ᵢ 1)`. -/
theorem lanczosVHat_eq_zero_iff_krylovInvariant {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) :
    lanczosVHat 𝒜 v w γ n = 0 ↔
      ∀ x ∈ krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) n,
        𝒜 ⋆ᵥ x ∈ krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hspan := lanczos_rightSpan_eq_krylovSubspace hbf
  have hbio := (isStarBiorthonormal_iff).mp (lanczos_isStarBiorthonormal hbf)
  have hbf_prop := ((isBreakdownFreeLanczos_def 𝒜 v w γ (k + 1)).mp hbf).2
  have memR : ∀ j ≤ k, ∀ A, lanczosV 𝒜 v w γ j ×ᵥ A ∈
      rightHyperVecSpan (fun i : Fin (k + 1) ↦ lanczosV 𝒜 v w γ i.1) := fun j hj A ↦
    hyperVecMatRight_mem_rightHyperVecSpan (mem_rightHyperVecSpan_self _ ⟨j, by omega⟩) A
  constructor
  · intro hzero x hx
    rw [← hspan, mem_rightHyperVecSpan_iff] at hx; rcases hx with ⟨η, rfl⟩
    rw [← hspan, starTensorHyperVec_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [starTensorHyperVec_hyperVecMatRight]
    refine hyperVecMatRight_mem_rightHyperVecSpan ?_ (η i)
    by_cases hik : i.1 < k
    · rw [lanczos_step_recurrence_V (hbf_prop (i.1 + 1) (by omega) (by omega)).2]
      exact Submodule.add_mem _ (Submodule.add_mem _ (memR _ (by omega) _) (by
        split_ifs; exacts [Submodule.zero_mem _, memR _ (by omega) _])) (memR _ (by omega) _)
    · have hAVk := hzero; rw [lanczosVHat_succ, sub_sub, sub_eq_zero] at hAVk
      rw [show i.1 = k by omega, hAVk]
      exact Submodule.add_mem _ (memR k le_rfl _) (by
        split_ifs; exacts [Submodule.zero_mem _, memR (k - 1) (by omega) _])
  · intro hinv
    have hVhat_mem : lanczosVHat 𝒜 v w γ (k + 1) ∈
        rightHyperVecSpan (fun i : Fin (k + 1) ↦ lanczosV 𝒜 v w γ i.1) := by
      rw [hspan, lanczosVHat_succ]
      refine Submodule.sub_mem _ (Submodule.sub_mem _
        (hinv _ (lanczosV_mem_krylovSubspace 𝒜 v w γ k)) (by rw [← hspan]; exact memR k le_rfl _))
        (by split_ifs; exacts [Submodule.zero_mem _, by rw [← hspan]; exact memR _ (by omega) _])
    rcases mem_rightHyperVecSpan_iff.mp hVhat_mem with ⟨η, hη⟩
    have hη_zero : ∀ i : Fin (k + 1), η i = 0 := fun i ↦ by
      simpa [hη, starHyperVecInner_sum, starHyperVecInner_hyperVecMatRight, hbio i] using
        lanczosW_starHyperVecInner_lanczosVHat_eq_zero hbf (by omega) i.2
    rw [hη]; simp [hη_zero]

/-- Exact equivalence between dual lucky breakdown `Ŵ_n^D = 0` and `𝒜`-invariance of
`𝒦_n^D(W^D, 𝒜)`. -/
theorem lanczosWHat_eq_zero_iff_dualKrylovInvariant {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) :
    lanczosWHat 𝒜 v w γ n = 0 ↔
      ∀ x ∈ dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 n,
        x ᵥ⋆ 𝒜 ∈ dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hspan := lanczos_leftSpan_eq_dualKrylovSubspace hbf
  have hbio := (isStarBiorthonormal_iff).mp (lanczos_isStarBiorthonormal hbf)
  have hbf_prop := ((isBreakdownFreeLanczos_def 𝒜 v w γ (k + 1)).mp hbf).2
  have memL : ∀ j ≤ k, ∀ A, A ᵥ× lanczosW 𝒜 v w γ j ∈
      leftHyperVecSpan (fun i : Fin (k + 1) ↦ lanczosW 𝒜 v w γ i.1) := fun j hj A ↦
    hyperVecMatLeft_mem_leftHyperVecSpan (mem_leftHyperVecSpan_self _ ⟨j, by omega⟩) A
  constructor
  · intro hzero x hx
    rw [← hspan, mem_leftHyperVecSpan_iff] at hx; rcases hx with ⟨η, rfl⟩
    rw [← hspan, sum_starHyperVecTensor]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hyperVecMatLeft_starHyperVecTensor]; refine hyperVecMatLeft_mem_leftHyperVecSpan ?_ (η i)
    by_cases hik : i.1 < k
    · rw [lanczos_step_recurrence_W (hbf_prop (i.1 + 1) (by omega) (by omega)).1]
      exact Submodule.add_mem _ (Submodule.add_mem _ (memL _ (by omega) _) (by
        split_ifs; exacts [Submodule.zero_mem _, memL _ (by omega) _])) (memL _ (by omega) _)
    · have hWkA := hzero; rw [lanczosWHat_succ, sub_sub, sub_eq_zero] at hWkA
      rw [show i.1 = k by omega, hWkA]
      exact Submodule.add_mem _ (memL k le_rfl _) (by
        split_ifs; exacts [Submodule.zero_mem _, memL (k - 1) (by omega) _])
  · intro hinv
    have hWhat_mem : lanczosWHat 𝒜 v w γ (k + 1) ∈
        leftHyperVecSpan (fun i : Fin (k + 1) ↦ lanczosW 𝒜 v w γ i.1) := by
      rw [hspan, lanczosWHat_succ]
      refine Submodule.sub_mem _ (Submodule.sub_mem _
        (hinv _ (lanczosW_mem_dualKrylovSubspace 𝒜 v w γ k))
        (by rw [← hspan]; exact memL k le_rfl _))
        (by split_ifs; exacts [Submodule.zero_mem _, by rw [← hspan]; exact memL _ (by omega) _])
    rcases mem_leftHyperVecSpan_iff.mp hWhat_mem with ⟨η, hη⟩
    have hη_zero : ∀ j : Fin (k + 1), η j = 0 := fun j ↦ by
      simpa [hη, sum_starHyperVecInner, hyperVecMatLeft_starHyperVecInner, fun i ↦ hbio i j] using
        lanczosWHat_starHyperVecInner_lanczosV_eq_zero hbf (by omega) j.2
    rw [hη]; simp [hη_zero]

/-- If `V̂_{k+1} = 0`, then `β_{k+1} = 0`. -/
theorem lanczosBeta_eq_zero_of_lanczosVHat_eq_zero {k : ℕ}
    (hV : lanczosVHat 𝒜 v w γ (k + 1) = 0) : lanczosBeta 𝒜 v w γ (k + 1) = 0 := by
  rw [lanczosBeta_succ, hV, starHyperVecInner_zero, mul_zero]
/-- If `Ŵ_{k+1}^D = 0`, then `β_{k+1} = 0`. -/
theorem lanczosBeta_eq_zero_of_lanczosWHat_eq_zero {k : ℕ}
    (hW : lanczosWHat 𝒜 v w γ (k + 1) = 0) : lanczosBeta 𝒜 v w γ (k + 1) = 0 := by
  rw [lanczosBeta_succ, hW, zero_starHyperVecInner, mul_zero]
/-- Over `[Nontrivial R]` with `1 ≤ M`, `V̂_{k+1} = 0` implies `β_{k+1}` is singular. -/
theorem not_isUnit_lanczosBeta_of_lanczosVHat_eq_zero [Nontrivial R] (hM : 1 ≤ M) {k : ℕ}
    (hV : lanczosVHat 𝒜 v w γ (k + 1) = 0) : ¬ IsUnit (lanczosBeta 𝒜 v w γ (k + 1)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [lanczosBeta_eq_zero_of_lanczosVHat_eq_zero hV]; exact not_isUnit_zero
/-- Over `[Nontrivial R]` with `1 ≤ M`, `Ŵ_{k+1}^D = 0` implies `β_{k+1}` is singular. -/
theorem not_isUnit_lanczosBeta_of_lanczosWHat_eq_zero [Nontrivial R] (hM : 1 ≤ M) {k : ℕ}
    (hW : lanczosWHat 𝒜 v w γ (k + 1) = 0) : ¬ IsUnit (lanczosBeta 𝒜 v w γ (k + 1)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [lanczosBeta_eq_zero_of_lanczosWHat_eq_zero hW]; exact not_isUnit_zero

/-- At full outer dimension `N`, breakdown-free Lanczos spans both full spaces (`= ⊤`) over any
`[CommRing R] [StarRing R]`. -/
theorem lanczos_full_dim_krylovSubspace_eq_top (hbf : IsBreakdownFreeLanczos 𝒜 v w γ N) :
    krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) N = ⊤ ∧
      dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 N = ⊤ := by
  let V : Fin N → HyperVec R N M := fun k ↦ lanczosV 𝒜 v w γ k.1
  let W : Fin N → HyperVec R N M := fun k ↦ lanczosW 𝒜 v w γ k.1
  have hWV : basisTensorW W ⋆ₜ basisTensorV V = starTensorId N M :=
    (isStarBiorthonormal_def V W).mp (lanczos_isStarBiorthonormal hbf)
  have hVW : basisTensorV V ⋆ₜ basisTensorW W = starTensorId N M :=
    blockMatrixRingEquiv.injective <| by
      rw [blockMatrixRingEquiv_apply, blockMatrixRingEquiv_apply, blockMatrixEquiv_starTensorMul,
        blockMatrixEquiv_starTensorId]
      exact mul_eq_one_comm.mp
        (by rw [← blockMatrixEquiv_starTensorMul, hWV, blockMatrixEquiv_starTensorId])
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rw [← lanczos_rightSpan_eq_krylovSubspace hbf, mem_rightHyperVecSpan_iff]
    refine ⟨basisTensorW W ⋆ᵥ x, ?_⟩
    rw [← show basisTensorV V ⋆ᵥ (basisTensorW W ⋆ᵥ x) =
        ∑ k : Fin N, V k ×ᵥ (basisTensorW W ⋆ᵥ x) k by
      ext i j₁ j₂; simp [starTensorHyperVec_apply, basisTensorV_apply, hyperVecMatRight_apply],
      ← starTensorHyperVec_assoc, hVW, starTensorId_starTensorHyperVec]
  · rw [← lanczos_leftSpan_eq_dualKrylovSubspace hbf, mem_leftHyperVecSpan_iff]
    refine ⟨x ᵥ⋆ basisTensorV V, ?_⟩
    rw [← show (x ᵥ⋆ basisTensorV V) ᵥ⋆ basisTensorW W =
        ∑ k : Fin N, (x ᵥ⋆ basisTensorV V) k ᵥ× W k by
      ext i j₁ j₂; simp [starHyperVecTensor_apply, basisTensorW_apply, hyperVecMatLeft_apply],
      ← starHyperVecTensor_assoc, hVW, starHyperVecTensor_starTensorId]

/-- Full-dimension lucky breakdown: over `[CommRing R] [StarRing R]`, `1 ≤ N` and
`IsBreakdownFreeLanczos 𝒜 v w γ N` force `V̂_N = 0 ∧ Ŵ_N = 0`. -/
theorem lanczos_full_dim_lucky_breakdown (hN : 1 ≤ N) (hbf : IsBreakdownFreeLanczos 𝒜 v w γ N) :
    lanczosVHat 𝒜 v w γ N = 0 ∧ lanczosWHat 𝒜 v w γ N = 0 := by
  obtain ⟨hK, hKD⟩ := lanczos_full_dim_krylovSubspace_eq_top hbf
  exact ⟨(lanczosVHat_eq_zero_iff_krylovInvariant hbf hN).mpr (fun _ _ ↦ hK ▸ Submodule.mem_top),
    (lanczosWHat_eq_zero_iff_dualKrylovInvariant hbf hN).mpr (fun _ _ ↦ hKD ▸ Submodule.mem_top)⟩

/-- Over `[CommRing R] [StarRing R] [Nontrivial R]` with `1 ≤ M`,
`IsBreakdownFreeLanczos 𝒜 v w γ n` implies `n ≤ N`. -/
theorem lanczos_steps_le_dim [Nontrivial R] (hM : 1 ≤ M) {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) : n ≤ N := by
  by_cases hN0 : N = 0
  · subst hN0; have hwv := ((isBreakdownFreeLanczos_def 𝒜 v w γ n).mp hbf).1
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at hwv
    exact False.elim (zero_ne_one hwv)
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    by_contra hgt; have hlt : N < n := Nat.lt_of_not_ge hgt
    refine not_isUnit_lanczosBeta_of_lanczosVHat_eq_zero
      (𝒜 := 𝒜) (v := v) (w := w) (γ := γ) hM (k := N - 1) ?_ ?_
    · rw [Nat.sub_add_cancel hN1]
      exact (lanczos_full_dim_lucky_breakdown hN1 (hbf.mono hlt.le)).1
    · rw [Nat.sub_add_cancel hN1]
      exact (((isBreakdownFreeLanczos_def 𝒜 v w γ n).mp hbf).2 N hN1 hlt).2

end LuckyBreakdown

/-! ### 4. Section 4 Numerical Lucky-Breakdown Criteria -/

section NumericalLuckyCrit

open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
  (𝒜 : Tensor4 𝕜 N N M) (v w : Fin N → 𝕜) (γ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (k : ℕ)

/-- Numerical lucky-breakdown ratio `‖V̂_{k+1}‖_F / ‖V_k‖_F`. -/
noncomputable def luckyCritV : ℝ :=
  hyperVecFrobNorm (lanczosVHat 𝒜 v w γ (k + 1)) / hyperVecFrobNorm (lanczosV 𝒜 v w γ k)
theorem luckyCritV_def : luckyCritV 𝒜 v w γ k =
    hyperVecFrobNorm (lanczosVHat 𝒜 v w γ (k + 1)) /
      hyperVecFrobNorm (lanczosV 𝒜 v w γ k) := by rfl
/-- Numerical lucky-breakdown ratio `‖Ŵ_{k+1}^D‖_F / ‖W_k^D‖_F`. -/
noncomputable def luckyCritW : ℝ :=
  hyperVecFrobNorm (lanczosWHat 𝒜 v w γ (k + 1)) / hyperVecFrobNorm (lanczosW 𝒜 v w γ k)
theorem luckyCritW_def : luckyCritW 𝒜 v w γ k =
    hyperVecFrobNorm (lanczosWHat 𝒜 v w γ (k + 1)) /
      hyperVecFrobNorm (lanczosW 𝒜 v w γ k) := by rfl
theorem luckyCritV_nonneg : 0 ≤ luckyCritV 𝒜 v w γ k :=
  div_nonneg (hyperVecFrobNorm_nonneg _) (hyperVecFrobNorm_nonneg _)
theorem luckyCritW_nonneg : 0 ≤ luckyCritW 𝒜 v w γ k :=
  div_nonneg (hyperVecFrobNorm_nonneg _) (hyperVecFrobNorm_nonneg _)

variable {𝒜 v w γ k}

/-- Under `IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)` and `1 ≤ M`, `‖V_k‖_F > 0`. -/
theorem hyperVecFrobNorm_lanczosV_pos
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) :
    0 < hyperVecFrobNorm (lanczosV 𝒜 v w γ k) := hyperVecFrobNorm_pos_iff.mpr fun h0 ↦ by
  have hbio := (isStarBiorthonormal_iff).mp (lanczos_isStarBiorthonormal hbf)
    ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩
  rw [h0, starHyperVecInner_zero] at hbio; simp only [↓reduceIte] at hbio
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; exact zero_ne_one hbio

/-- Under `IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)` and `1 ≤ M`, `‖W_k^D‖_F > 0`. -/
theorem hyperVecFrobNorm_lanczosW_pos
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) :
    0 < hyperVecFrobNorm (lanczosW 𝒜 v w γ k) := hyperVecFrobNorm_pos_iff.mpr fun h0 ↦ by
  have hbio := (isStarBiorthonormal_iff).mp (lanczos_isStarBiorthonormal hbf)
    ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩
  rw [h0, zero_starHyperVecInner] at hbio; simp only [↓reduceIte] at hbio
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; exact zero_ne_one hbio

theorem luckyCritV_eq_zero_iff (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) :
    luckyCritV 𝒜 v w γ k = 0 ↔ lanczosVHat 𝒜 v w γ (k + 1) = 0 := by
  rw [luckyCritV_def, div_eq_zero_iff, hyperVecFrobNorm_eq_zero,
    or_iff_left (hyperVecFrobNorm_lanczosV_pos hbf hM).ne']
theorem luckyCritW_eq_zero_iff (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) :
    luckyCritW 𝒜 v w γ k = 0 ↔ lanczosWHat 𝒜 v w γ (k + 1) = 0 := by
  rw [luckyCritW_def, div_eq_zero_iff, hyperVecFrobNorm_eq_zero,
    or_iff_left (hyperVecFrobNorm_lanczosW_pos hbf hM).ne']
theorem luckyCritV_lt_iff (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) (ε : ℝ) :
    luckyCritV 𝒜 v w γ k < ε ↔ hyperVecFrobNorm (lanczosVHat 𝒜 v w γ (k + 1)) <
      ε * hyperVecFrobNorm (lanczosV 𝒜 v w γ k) := by
  rw [luckyCritV_def, div_lt_iff₀ (hyperVecFrobNorm_lanczosV_pos hbf hM)]
theorem luckyCritW_lt_iff (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M) (ε : ℝ) :
    luckyCritW 𝒜 v w γ k < ε ↔ hyperVecFrobNorm (lanczosWHat 𝒜 v w γ (k + 1)) <
      ε * hyperVecFrobNorm (lanczosW 𝒜 v w γ k) := by
  rw [luckyCritW_def, div_lt_iff₀ (hyperVecFrobNorm_lanczosW_pos hbf hM)]
theorem luckyCritV_lt_of_eq_zero (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M)
    (hzero : lanczosVHat 𝒜 v w γ (k + 1) = 0) {ε : ℝ} (hε : 0 < ε) :
    luckyCritV 𝒜 v w γ k < ε := by rwa [(luckyCritV_eq_zero_iff hbf hM).mpr hzero]
theorem luckyCritW_lt_of_eq_zero (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (k + 1)) (hM : 1 ≤ M)
    (hzero : lanczosWHat 𝒜 v w γ (k + 1) = 0) {ε : ℝ} (hε : 0 < ε) :
    luckyCritW 𝒜 v w γ k < ε := by rwa [(luckyCritW_eq_zero_iff hbf hM).mpr hzero]

end NumericalLuckyCrit

/-! ### 5. Section 4 Serious Breakdown and Concrete `ℂ` Witness -/

section SeriousBreakdown

/-- Serious breakdown at step `k + 1`: steps `0..k` are breakdown-free and `γ_{k+1}` is
invertible, both `V̂_{k+1} ≠ 0` and `Ŵ_{k+1}^D ≠ 0`, yet `β_{k+1}` is singular. -/
def IsSeriousBreakdown {R : Type*} [CommRing R] [Star R] {N M : ℕ} (𝒜 : Tensor4 R N N M)
    (v w : Fin N → R) (γ : ℕ → Matrix (Fin M) (Fin M) R) (k : ℕ) : Prop :=
  IsBreakdownFreeLanczos 𝒜 v w γ (k + 1) ∧ IsUnit (γ (k + 1)) ∧
    lanczosVHat 𝒜 v w γ (k + 1) ≠ 0 ∧ lanczosWHat 𝒜 v w γ (k + 1) ≠ 0 ∧
    ¬ IsUnit (lanczosBeta 𝒜 v w γ (k + 1))
theorem isSeriousBreakdown_def {R : Type*} [CommRing R] [Star R] {N M : ℕ}
    (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (γ : ℕ → Matrix (Fin M) (Fin M) R) (k : ℕ) :
    IsSeriousBreakdown 𝒜 v w γ k ↔
      IsBreakdownFreeLanczos 𝒜 v w γ (k + 1) ∧ IsUnit (γ (k + 1)) ∧
        lanczosVHat 𝒜 v w γ (k + 1) ≠ 0 ∧ lanczosWHat 𝒜 v w γ (k + 1) ≠ 0 ∧
        ¬ IsUnit (lanczosBeta 𝒜 v w γ (k + 1)) := by rfl

/-- Concrete `Fin 2 × Fin 2` serious breakdown witness over `ℂ` with
`IsBreakdownFreeLanczos 𝒜 v w γ 1`, nonzero `Ŵ_1^D ⋆ₕ V̂_1`, nonzero singular `β_1`, and
`IsSeriousBreakdown 𝒜 v w γ 0`. -/
theorem serious_breakdown_witness :
    ∃ (𝒜 : Tensor4 ℂ 2 2 2) (v w : Fin 2 → ℂ) (γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      IsBreakdownFreeLanczos 𝒜 v w γ 1 ∧ lanczosWHat 𝒜 v w γ 1 ⋆ₕ lanczosVHat 𝒜 v w γ 1 ≠ 0 ∧
      lanczosBeta 𝒜 v w γ 1 ≠ 0 ∧ IsSeriousBreakdown 𝒜 v w γ 0 := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
  let 𝒜 : Tensor4 ℂ 2 2 2 := Matrix.of fun i₁ i₂ ↦ if i₁ = i₂ then 0 else E
  let v : Fin 2 → ℂ := ![1, 0]; let γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let B : HyperVec ℂ 2 2 := fun i ↦ if i = 1 then E else 0
  have hwv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_two]
  have hbf1 : IsBreakdownFreeLanczos 𝒜 v v γ 1 := (isBreakdownFreeLanczos_def 𝒜 v v γ 1).mpr
    ⟨hwv, fun _ hk1 hk ↦ absurd hk1 (not_le_of_gt hk)⟩
  have hW0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) = v ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [v]
  have hAV0 : 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = B := by
    ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, B, Fin.sum_univ_two]
  have hWA0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) ᵥ⋆ 𝒜 = B := by
    rw [hW0]; ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, B, Fin.sum_univ_two]
  have hα0 : lanczosAlpha 𝒜 v v γ 0 = 0 := by
    rw [lanczosAlpha_def, lanczosW_zero, lanczosV_zero, hW0, hAV0, starHyperVecInner_eq_sum]
    simp [v, B]
  have hVH1 : lanczosVHat 𝒜 v v γ 1 = B := by simp [lanczosVHat_succ, hAV0, hα0]
  have hWH1 : lanczosWHat 𝒜 v v γ 1 = B := by simp [lanczosWHat_succ, hWA0, hα0]
  have hinner : lanczosWHat 𝒜 v v γ 1 ⋆ₕ lanczosVHat 𝒜 v v γ 1 = E := by
    rw [hWH1, hVH1]; ext i j; simp only [starHyperVecInner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, E]
  have hβ1 : lanczosBeta 𝒜 v v γ 1 = E := by rw [lanczosBeta_succ, hinner]; simp [γ]
  have hE_ne : E ≠ 0 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [E] at h00
  refine ⟨𝒜, v, v, γ, hbf1, hinner ▸ hE_ne, hβ1 ▸ hE_ne, ⟨hbf1, isUnit_one,
    fun h ↦ hE_ne <| by simpa [hVH1, B] using congr_fun h 1,
    fun h ↦ hE_ne <| by simpa [hWH1, B] using congr_fun h 1, by
      rw [hβ1, Matrix.isUnit_iff_isUnit_det, show E.det = 0 by simp [E, Matrix.det_fin_two]]
      exact not_isUnit_zero⟩⟩

end SeriousBreakdown

/-! ### 6. Section 4 Condition-Number Monitoring and Rescaling (`L2Operator` Scope) -/

section ConditionMonitoring

open scoped Matrix.Norms.L2Operator

/-- Spectral condition number of invertible `β_{k+1}` equals `σ_0(β_{k+1}) / σ_{M-1}(β_{k+1})`. -/
theorem lanczosBeta_l2CondNumber_eq_div_singularValues {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    [NeZero M] {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜} {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜}
    {k : ℕ} (hβ : IsUnit (lanczosBeta 𝒜 v w γ (k + 1))) :
    (lanczosBeta 𝒜 v w γ (k + 1)).l2CondNumber =
      (Matrix.toEuclideanLin (lanczosBeta 𝒜 v w γ (k + 1))).singularValues 0 /
        (Matrix.toEuclideanLin (lanczosBeta 𝒜 v w γ (k + 1))).singularValues (M - 1) :=
  Matrix.l2CondNumber_eq_div_singularValues hβ

/-- Threshold exceedance equivalence `(β_{k+1}).l2CondNumber > ε_s ↔ σ_0 / σ_{M-1} > ε_s`. -/
theorem lanczosBeta_l2CondNumber_gt_iff_singularValues_ratio {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    [NeZero M] {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜} {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜}
    {k : ℕ} (hβ : IsUnit (lanczosBeta 𝒜 v w γ (k + 1))) (ε_s : ℝ) :
    ε_s < (lanczosBeta 𝒜 v w γ (k + 1)).l2CondNumber ↔
      ε_s < (Matrix.toEuclideanLin (lanczosBeta 𝒜 v w γ (k + 1))).singularValues 0 /
        (Matrix.toEuclideanLin (lanczosBeta 𝒜 v w γ (k + 1))).singularValues (M - 1) := by
  rw [Matrix.l2CondNumber_eq_div_singularValues hβ]

private lemma lanczos_eq_of_agree_le {R : Type*} [CommRing R] [Star R] {N M : ℕ}
    (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (γ γ' : ℕ → Matrix (Fin M) (Fin M) R) :
    ∀ m, (∀ j ≤ m, γ' j = γ j) →
      lanczosV 𝒜 v w γ' m = lanczosV 𝒜 v w γ m ∧ lanczosW 𝒜 v w γ' m = lanczosW 𝒜 v w γ m ∧
      lanczosBeta 𝒜 v w γ' m = lanczosBeta 𝒜 v w γ m ∧
      lanczosVHat 𝒜 v w γ' (m + 1) = lanczosVHat 𝒜 v w γ (m + 1) ∧
      lanczosWHat 𝒜 v w γ' (m + 1) = lanczosWHat 𝒜 v w γ (m + 1)
  | 0, _ => by simp [lanczosVHat_succ, lanczosWHat_succ, lanczosAlpha_def]
  | m + 1, hagree => by
    obtain ⟨hVm, hWm, _, hVH1, hWH1⟩ :=
      lanczos_eq_of_agree_le 𝒜 v w γ γ' m fun j hj ↦ hagree j (Nat.le_succ_of_le hj)
    have hβ1 : lanczosBeta 𝒜 v w γ' (m + 1) = lanczosBeta 𝒜 v w γ (m + 1) := by
      rw [lanczosBeta_succ, lanczosBeta_succ, hagree (m + 1) le_rfl, hWH1, hVH1]
    have hV1 : lanczosV 𝒜 v w γ' (m + 1) = lanczosV 𝒜 v w γ (m + 1) := by
      rw [lanczosV_succ, lanczosV_succ, hVH1, hβ1]
    have hW1 : lanczosW 𝒜 v w γ' (m + 1) = lanczosW 𝒜 v w γ (m + 1) := by
      rw [lanczosW_succ, lanczosW_succ, hagree (m + 1) le_rfl, hWH1]
    refine ⟨hV1, hW1, hβ1, ?_, ?_⟩
    · rw [lanczosVHat_succ, lanczosVHat_succ, lanczosAlpha_def, lanczosAlpha_def]
      simp [hV1, hW1, hVm, hagree (m + 1) le_rfl]
    · rw [lanczosWHat_succ, lanczosWHat_succ, lanczosAlpha_def, lanczosAlpha_def]
      simp [hW1, hV1, hWm, hβ1]

/-- Optimal rescaling `γ' (k + 1) := H := Ŵ_{k+1}^D ⋆ₕ V̂_{k+1}` (when `IsUnit H`, `[NeZero M]`)
leaves `V̂_{k+1}` and `Ŵ_{k+1}^D` unchanged and yields `IsUnit β'_{k+1}` with
`(β'_{k+1}).l2CondNumber = 1`. -/
theorem lanczosBeta_l2CondNumber_optimal_rescaling {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} [NeZero M]
    (𝒜 : Tensor4 𝕜 N N M) (v w : Fin N → 𝕜) (γ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (k : ℕ)
    (hH : IsUnit (lanczosWHat 𝒜 v w γ (k + 1) ⋆ₕ lanczosVHat 𝒜 v w γ (k + 1))) :
    let H := lanczosWHat 𝒜 v w γ (k + 1) ⋆ₕ lanczosVHat 𝒜 v w γ (k + 1)
    let γ' := Function.update γ (k + 1) H
    lanczosVHat 𝒜 v w γ' (k + 1) = lanczosVHat 𝒜 v w γ (k + 1) ∧
      lanczosWHat 𝒜 v w γ' (k + 1) = lanczosWHat 𝒜 v w γ (k + 1) ∧
      IsUnit (lanczosBeta 𝒜 v w γ' (k + 1)) ∧
      (lanczosBeta 𝒜 v w γ' (k + 1)).l2CondNumber = 1 := by
  intro H γ'; obtain ⟨_, _, _, hV, hW⟩ := lanczos_eq_of_agree_le 𝒜 v w γ γ' k
    fun m hm ↦ Function.update_of_ne (by omega : m ≠ k + 1) H γ
  have hβ' : lanczosBeta 𝒜 v w γ' (k + 1) = 1 := by
    rw [lanczosBeta_succ, hV, hW, show γ' (k + 1) = H from Function.update_self (k + 1) H γ]
    exact Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  exact ⟨hV, hW, hβ' ▸ isUnit_one, by rw [hβ', Matrix.l2CondNumber_one]⟩

/-- Two-sided `l2CondNumber` submultiplicative bounds for `β'_{k+1} = (γ'_{k+1})⁻¹ * H` and
unitary invariance when `γ'_{k+1}` is unitary. -/
theorem lanczosBeta_l2CondNumber_rescaling_bounds {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} [NeZero M]
    (𝒜 : Tensor4 𝕜 N N M) (v w : Fin N → 𝕜) (γ γ' : ℕ → Matrix (Fin M) (Fin M) 𝕜) (k : ℕ)
    (hagree : ∀ m ≤ k, γ' m = γ m) (hγ' : IsUnit (γ' (k + 1))) :
    let H := lanczosWHat 𝒜 v w γ (k + 1) ⋆ₕ lanczosVHat 𝒜 v w γ (k + 1)
    let β' := lanczosBeta 𝒜 v w γ' (k + 1)
    H.l2CondNumber / (γ' (k + 1)).l2CondNumber ≤ β'.l2CondNumber ∧
      β'.l2CondNumber ≤ (γ' (k + 1)).l2CondNumber * H.l2CondNumber ∧
      (γ' (k + 1) ∈ Matrix.unitaryGroup (Fin M) 𝕜 → β'.l2CondNumber = H.l2CondNumber) := by
  intro H β'; obtain ⟨_, _, _, hV, hW⟩ := lanczos_eq_of_agree_le 𝒜 v w γ γ' k hagree
  have hβ' : β' = (γ' (k + 1))⁻¹ * H := by dsimp only [β']; rw [lanczosBeta_succ, hV, hW]
  refine ⟨(div_le_iff₀ (zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hγ'))).mpr ?_, ?_,
    fun hU ↦ ?_⟩
  · have hlow := (Matrix.l2CondNumber_mul_le (γ' (k + 1)) β').trans_eq (mul_comm _ _)
    rwa [show γ' (k + 1) * β' = H by rw [hβ', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hγ'), Matrix.one_mul]] at hlow
  · rw [hβ']; exact (Matrix.l2CondNumber_mul_le _ _).trans_eq (by rw [Matrix.l2CondNumber_inv])
  · rw [hβ', Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU),
      ← Matrix.mul_one (star (γ' (k + 1)) * H)]
    exact Matrix.l2CondNumber_unitary_mul_mul H (Unitary.star_mem hU) (one_mem _)

end ConditionMonitoring

/-! ### 7. Section 4 Polarization Mitigation -/

section Polarization

/-- All-ones vector `e = (1, ..., 1) : Fin N → R`. -/
def allOnesVec (N : ℕ) {R : Type*} [One R] : Fin N → R := fun _ ↦ 1
theorem allOnesVec_def (N : ℕ) {R : Type*} [One R] :
    (allOnesVec N : Fin N → R) = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem allOnesVec_apply (N : ℕ) {R : Type*} [One R] (i : Fin N) :
    (allOnesVec N : Fin N → R) i = 1 := by rfl

/-- Polarization identity `e_iᴴ U(t) e_j = (e + e_i)ᴴ U(t) e_j - eᴴ U(t) e_j`. -/
theorem timeOrderedBilinearForm_basis_polarization {N : ℕ}
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a t : ℝ) (i j : Fin N) :
    timeOrderedBilinearForm (Pi.single i (1 : ℂ)) A (Pi.single j (1 : ℂ)) a t =
      timeOrderedBilinearForm (allOnesVec N + Pi.single i (1 : ℂ)) A (Pi.single j (1 : ℂ)) a t -
        timeOrderedBilinearForm (allOnesVec N) A (Pi.single j (1 : ℂ)) a t := by
  simp only [timeOrderedBilinearForm_def, star_add, add_dotProduct]; ring

/-- Inner product `star e ⬝ᵥ e_j = 1`. -/
theorem allOnesVec_dot_single {R : Type*} [Semiring R] [StarRing R] {N : ℕ} (j : Fin N) :
    star (allOnesVec N : Fin N → R) ⬝ᵥ Pi.single j (1 : R) = 1 := by
  rw [dotProduct, Finset.sum_eq_single j]
  exacts [by simp, fun k _ hk ↦ by simp [hk], by simp]

/-- For `i ≠ j`, `star (e + e_i) ⬝ᵥ e_j = 1` whereas `star e_i ⬝ᵥ e_j = 0`. -/
theorem allOnesVec_add_single_dot_single {R : Type*} [Semiring R] [StarRing R] {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) :
    star (allOnesVec N + Pi.single i (1 : R)) ⬝ᵥ Pi.single j (1 : R) = 1 ∧
      star (Pi.single i (1 : R)) ⬝ᵥ Pi.single j (1 : R) = 0 := by
  have hsingle : star (Pi.single i (1 : R)) ⬝ᵥ Pi.single j (1 : R) = 0 := by
    rw [dotProduct, Finset.sum_eq_single j]
    exacts [by simp [hij.symm], fun k _ hk ↦ by simp [hk], by simp]
  exact ⟨by rw [star_add, add_dotProduct, allOnesVec_dot_single, hsingle, add_zero], hsingle⟩

end Polarization

/-! ### 8. Sections 5.1 and 5.2 Relative Error Measures -/

section FrobeniusAndSolErrorMeasures

open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜] {n N M : ℕ}

/-- Biorthonormality relative error `‖𝒲_n ⋆ₜ 𝒱_n - ℐ_*‖_F / max(‖𝒱_n‖_F, ‖𝒲_n‖_F)` (`err_o`). -/
noncomputable def orthoRelError (𝒱 : Tensor4 𝕜 N n M) (𝒲 : Tensor4 𝕜 n N M) : ℝ :=
  tensor4FrobNorm (𝒲 ⋆ₜ 𝒱 - starTensorId n M) / max (tensor4FrobNorm 𝒱) (tensor4FrobNorm 𝒲)
theorem orthoRelError_def (𝒱 : Tensor4 𝕜 N n M) (𝒲 : Tensor4 𝕜 n N M) :
    orthoRelError 𝒱 𝒲 = tensor4FrobNorm (𝒲 ⋆ₜ 𝒱 - starTensorId n M) /
      max (tensor4FrobNorm 𝒱) (tensor4FrobNorm 𝒲) := by rfl
/-- Primal recurrence relative error (`err_V`). -/
noncomputable def recurrenceRelErrorV (𝒜 : Tensor4 𝕜 N N M) (𝒱 : Tensor4 𝕜 N n M)
    (𝒯 : Tensor4 𝕜 n n M) (Vres : Tensor4 𝕜 N n M) : ℝ :=
  tensor4FrobNorm (𝒜 ⋆ₜ 𝒱 - 𝒱 ⋆ₜ 𝒯 - Vres) /
    max (tensor4FrobNorm (𝒜 ⋆ₜ 𝒱)) (tensor4FrobNorm (𝒱 ⋆ₜ 𝒯 + Vres))
theorem recurrenceRelErrorV_def (𝒜 : Tensor4 𝕜 N N M) (𝒱 : Tensor4 𝕜 N n M)
    (𝒯 : Tensor4 𝕜 n n M) (Vres : Tensor4 𝕜 N n M) :
    recurrenceRelErrorV 𝒜 𝒱 𝒯 Vres = tensor4FrobNorm (𝒜 ⋆ₜ 𝒱 - 𝒱 ⋆ₜ 𝒯 - Vres) /
      max (tensor4FrobNorm (𝒜 ⋆ₜ 𝒱)) (tensor4FrobNorm (𝒱 ⋆ₜ 𝒯 + Vres)) := by rfl
/-- Dual recurrence relative error (`err_W`). -/
noncomputable def recurrenceRelErrorW (𝒜 : Tensor4 𝕜 N N M) (𝒲 : Tensor4 𝕜 n N M)
    (𝒯 : Tensor4 𝕜 n n M) (Wres : Tensor4 𝕜 n N M) : ℝ :=
  tensor4FrobNorm (𝒲 ⋆ₜ 𝒜 - 𝒯 ⋆ₜ 𝒲 - Wres) /
    max (tensor4FrobNorm (𝒲 ⋆ₜ 𝒜)) (tensor4FrobNorm (𝒯 ⋆ₜ 𝒲 + Wres))
theorem recurrenceRelErrorW_def (𝒜 : Tensor4 𝕜 N N M) (𝒲 : Tensor4 𝕜 n N M)
    (𝒯 : Tensor4 𝕜 n n M) (Wres : Tensor4 𝕜 n N M) :
    recurrenceRelErrorW 𝒜 𝒲 𝒯 Wres = tensor4FrobNorm (𝒲 ⋆ₜ 𝒜 - 𝒯 ⋆ₜ 𝒲 - Wres) /
      max (tensor4FrobNorm (𝒲 ⋆ₜ 𝒜)) (tensor4FrobNorm (𝒯 ⋆ₜ 𝒲 + Wres)) := by rfl
/-- Matching moment relative error (`err_M(k)`). -/
noncomputable def momentRelError (hn : 1 ≤ n) (𝒜 : Tensor4 𝕜 N N M) (V W : HyperVec 𝕜 N M)
    (𝒯 : Tensor4 𝕜 n n M) (k : ℕ) : ℝ :=
  let lhs := W ⋆ₕ (starTensorPow 𝒜 k ⋆ᵥ V)
  let rhs := unitHyperVec n M ⟨0, hn⟩ ⋆ₕ (starTensorPow 𝒯 k ⋆ᵥ unitHyperVec n M ⟨0, hn⟩)
  ‖lhs - rhs‖ / max ‖lhs‖ ‖rhs‖
theorem momentRelError_def (hn : 1 ≤ n) (𝒜 : Tensor4 𝕜 N N M) (V W : HyperVec 𝕜 N M)
    (𝒯 : Tensor4 𝕜 n n M) (k : ℕ) :
    momentRelError hn 𝒜 V W 𝒯 k =
      let lhs := W ⋆ₕ (starTensorPow 𝒜 k ⋆ᵥ V)
      let rhs := unitHyperVec n M ⟨0, hn⟩ ⋆ₕ (starTensorPow 𝒯 k ⋆ᵥ unitHyperVec n M ⟨0, hn⟩)
      ‖lhs - rhs‖ / max ‖lhs‖ ‖rhs‖ := by rfl
/-- Sampled solution relative Euclidean error `‖ŝ - s_n‖₂ / ‖ŝ‖₂` (`err_sol`). -/
noncomputable def solRelError (sExact sApprox : Fin M → 𝕜) : ℝ :=
  ‖WithLp.toLp 2 (sExact - sApprox)‖ / ‖WithLp.toLp 2 sExact‖
theorem solRelError_def (sExact sApprox : Fin M → 𝕜) :
    solRelError sExact sApprox =
      ‖WithLp.toLp 2 (sExact - sApprox)‖ / ‖WithLp.toLp 2 sExact‖ := by rfl

theorem orthoRelError_nonneg (𝒱 : Tensor4 𝕜 N n M) (𝒲 : Tensor4 𝕜 n N M) :
    0 ≤ orthoRelError 𝒱 𝒲 :=
  div_nonneg (tensor4FrobNorm_nonneg _) (le_max_of_le_left (tensor4FrobNorm_nonneg _))
theorem recurrenceRelErrorV_nonneg (𝒜 : Tensor4 𝕜 N N M) (𝒱 : Tensor4 𝕜 N n M)
    (𝒯 : Tensor4 𝕜 n n M) (Vres : Tensor4 𝕜 N n M) : 0 ≤ recurrenceRelErrorV 𝒜 𝒱 𝒯 Vres :=
  div_nonneg (tensor4FrobNorm_nonneg _) (le_max_of_le_left (tensor4FrobNorm_nonneg _))
theorem recurrenceRelErrorW_nonneg (𝒜 : Tensor4 𝕜 N N M) (𝒲 : Tensor4 𝕜 n N M)
    (𝒯 : Tensor4 𝕜 n n M) (Wres : Tensor4 𝕜 n N M) : 0 ≤ recurrenceRelErrorW 𝒜 𝒲 𝒯 Wres :=
  div_nonneg (tensor4FrobNorm_nonneg _) (le_max_of_le_left (tensor4FrobNorm_nonneg _))
theorem momentRelError_nonneg (hn : 1 ≤ n) (𝒜 : Tensor4 𝕜 N N M) (V W : HyperVec 𝕜 N M)
    (𝒯 : Tensor4 𝕜 n n M) (k : ℕ) : 0 ≤ momentRelError hn 𝒜 V W 𝒯 k :=
  div_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
theorem solRelError_nonneg (sExact sApprox : Fin M → 𝕜) : 0 ≤ solRelError sExact sApprox :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For `1 ≤ M` and `star w ⬝ᵥ v ≠ 0`, `‖exactSampledSolution w A v a b M‖₂ > 0`. -/
theorem solRelError_exactSampledSolution_pos_denom (hM : 1 ≤ M) (w : Fin N → ℂ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (a b : ℝ) (hwv : star w ⬝ᵥ v ≠ 0) :
    0 < ‖WithLp.toLp 2 (exactSampledSolution w A v a b M)‖ := norm_pos_iff.mpr fun h0 ↦ hwv <| by
  simpa [equispacedMesh_zero a b hM] using congr_fun (congrArg WithLp.ofLp h0) ⟨0, hM⟩
/-- For `1 ≤ n`, `1 ≤ M`, and `star w ⬝ᵥ v ≠ 0`, `momentRelError` at `k = 0` has positive
denominator. -/
theorem momentRelError_lanczos_pos_denom_zero (hn : 1 ≤ n) (hM : 1 ≤ M) (𝒜 : Tensor4 𝕜 N N M)
    (v w : Fin N → 𝕜) (𝒯 : Tensor4 𝕜 n n M) (hwv : star w ⬝ᵥ v ≠ 0) :
    0 < max ‖dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) 𝕜) ⋆ₕ
        (starTensorPow 𝒜 0 ⋆ᵥ (v ⊗ᵢ 1))‖
      ‖unitHyperVec n M ⟨0, hn⟩ ⋆ₕ (starTensorPow 𝒯 0 ⋆ᵥ unitHyperVec n M ⟨0, hn⟩)‖ :=
  lt_max_of_lt_left (norm_pos_iff.mpr fun h0 ↦ hwv <| by
    rw [starTensorPow_zero, starTensorId_starTensorHyperVec,
      starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one] at h0
    simpa using congr_fun (congr_fun h0 ⟨0, hM⟩) ⟨0, hM⟩)
/-- For `1 ≤ n`, `1 ≤ M`, and `star w ⬝ᵥ v ≠ 0`, `orthoRelError` has positive denominator. -/
theorem orthoRelError_lanczos_pos_denom (hn : 1 ≤ n) (hM : 1 ≤ M) (𝒜 : Tensor4 𝕜 N N M)
    (v w : Fin N → 𝕜) (γ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (hwv : star w ⬝ᵥ v ≠ 0) :
    0 < max (tensor4FrobNorm (basisTensorV fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1))
      (tensor4FrobNorm (basisTensorW fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1)) :=
  lt_max_of_lt_left (tensor4FrobNorm_pos_iff.mpr fun h0 ↦ hwv <| by
    have hV0 : lanczosV 𝒜 v w γ 0 = 0 := by
      funext i; simpa [basisTensorV_apply] using congr_fun (congr_fun h0 i) ⟨0, hn⟩
    have h := congrArg (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) 𝕜) ⋆ₕ ·) hV0
    rw [lanczosV_zero, starHyperVecInner_zero,
      starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one] at h
    simpa using congr_fun (congr_fun h ⟨0, hM⟩) ⟨0, hM⟩)
/-- For `1 ≤ n` and `𝒜 ⋆ᵥ (v ⊗ᵢ 1) ≠ 0`, `recurrenceRelErrorV` has positive denominator. -/
theorem recurrenceRelErrorV_lanczos_pos_denom (hn : 1 ≤ n) (𝒜 : Tensor4 𝕜 N N M)
    (v w : Fin N → 𝕜) (γ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (𝒯 : Tensor4 𝕜 n n M)
    (Vres : Tensor4 𝕜 N n M) (hAV : 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) 𝕜)) ≠ 0) :
    0 < max (tensor4FrobNorm (𝒜 ⋆ₜ basisTensorV fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1))
      (tensor4FrobNorm ((basisTensorV fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) ⋆ₜ 𝒯 + Vres)) :=
  lt_max_of_lt_left (tensor4FrobNorm_pos_iff.mpr fun h0 ↦ hAV <| by
    funext i; have hi := congr_fun (congr_fun h0 i) ⟨0, hn⟩
    rwa [starTensorMul_basisTensorV_apply, lanczosV_zero] at hi)
/-- For `1 ≤ n` and `dualVecToHyperVec w 1 ᵥ⋆ 𝒜 ≠ 0`, `recurrenceRelErrorW` has positive
denominator. -/
theorem recurrenceRelErrorW_lanczos_pos_denom (hn : 1 ≤ n) (𝒜 : Tensor4 𝕜 N N M)
    (v w : Fin N → 𝕜) (γ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (𝒯 : Tensor4 𝕜 n n M)
    (Wres : Tensor4 𝕜 n N M) (hWA : dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) 𝕜) ᵥ⋆ 𝒜 ≠ 0) :
    0 < max (tensor4FrobNorm ((basisTensorW fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) ⋆ₜ 𝒜))
      (tensor4FrobNorm (𝒯 ⋆ₜ (basisTensorW fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) + Wres)) :=
  lt_max_of_lt_left (tensor4FrobNorm_pos_iff.mpr fun h0 ↦ hWA <| by
    funext i; have hi := congr_fun (congr_fun h0 ⟨0, hn⟩) i
    rwa [basisTensorW_starTensorMul_apply, lanczosW_zero] at hi)

/-- Exact-arithmetic vanishing of `orthoRelError` under `IsBreakdownFreeLanczos`. -/
theorem orthoRelError_lanczos_eq_zero {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜}
    {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    orthoRelError (basisTensorV fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1)
      (basisTensorW fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) = 0 := by
  rw [orthoRelError_def, (isStarBiorthonormal_def _ _).mp (lanczos_isStarBiorthonormal hbf),
    sub_self, tensor4FrobNorm_zero, zero_div]
/-- Exact-arithmetic vanishing of `recurrenceRelErrorV` under `IsBreakdownFreeLanczos`. -/
theorem recurrenceRelErrorV_lanczos_eq_zero {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜}
    {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    recurrenceRelErrorV 𝒜 (basisTensorV fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1)
      (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ)
      (residualTensorV n (lanczosVHat 𝒜 v w γ n)) = 0 := by
  rw [recurrenceRelErrorV_def, lanczos_three_term_recurrence_V hbf]; simp [tensor4FrobNorm_zero]
/-- Exact-arithmetic vanishing of `recurrenceRelErrorW` under `IsBreakdownFreeLanczos`. -/
theorem recurrenceRelErrorW_lanczos_eq_zero {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜}
    {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    recurrenceRelErrorW 𝒜 (basisTensorW fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1)
      (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ)
      (residualTensorW n (lanczosWHat 𝒜 v w γ n)) = 0 := by
  rw [recurrenceRelErrorW_def, lanczos_three_term_recurrence_W hbf]; simp [tensor4FrobNorm_zero]
/-- Exact-arithmetic vanishing of `momentRelError` for `0 ≤ k < 2 * n`. -/
theorem momentRelError_lanczos_eq_zero (hn : 1 ≤ n) {𝒜 : Tensor4 𝕜 N N M} {v w : Fin N → 𝕜}
    {γ : ℕ → Matrix (Fin M) (Fin M) 𝕜} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) {k : ℕ}
    (hk : k < 2 * n) :
    momentRelError hn 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)
      (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ) k = 0 := by
  rw [momentRelError_def]; dsimp only; rw [lanczos_matching_moment hbf hn hk]; simp
theorem solRelError_self (sExact : Fin M → 𝕜) : solRelError sExact sExact = 0 := by
  rw [solRelError_def, sub_self]; simp

end FrobeniusAndSolErrorMeasures

/-- Matrix `f̂ = [f(τ_i, τ_j)]_{i,j=1}^M` sampled on `equispacedMesh a b M`. -/
noncomputable def sampledKernelMatrix {𝕜 : Type*} (f : ℝ → ℝ → 𝕜) (a b : ℝ) (M : ℕ) :
    Matrix (Fin M) (Fin M) 𝕜 :=
  Matrix.of fun i j ↦ f (equispacedMesh a b M i) (equispacedMesh a b M j)
theorem sampledKernelMatrix_def {𝕜 : Type*} (f : ℝ → ℝ → 𝕜) (a b : ℝ) (M : ℕ) :
    sampledKernelMatrix f a b M =
      Matrix.of fun i j ↦ f (equispacedMesh a b M i) (equispacedMesh a b M j) := by rfl
@[simp, grind =] theorem sampledKernelMatrix_apply {𝕜 : Type*} (f : ℝ → ℝ → 𝕜) (a b : ℝ) (M : ℕ)
    (i j : Fin M) : sampledKernelMatrix f a b M i j =
      f (equispacedMesh a b M i) (equispacedMesh a b M j) := by rfl

section L2CoeffError

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}

/-- Spectral relative coefficient error `‖exactMat - approxMat‖₂ / ‖exactMat‖₂`. -/
noncomputable def coeffRelError (exactMat approxMat : Matrix (Fin M) (Fin M) 𝕜) : ℝ :=
  ‖exactMat - approxMat‖ / ‖exactMat‖
theorem coeffRelError_def (exactMat approxMat : Matrix (Fin M) (Fin M) 𝕜) :
    coeffRelError exactMat approxMat = ‖exactMat - approxMat‖ / ‖exactMat‖ := by rfl
theorem coeffRelError_nonneg (exactMat approxMat : Matrix (Fin M) (Fin M) 𝕜) :
    0 ≤ coeffRelError exactMat approxMat := div_nonneg (norm_nonneg _) (norm_nonneg _)
theorem coeffRelError_pos_denom {exactMat : Matrix (Fin M) (Fin M) 𝕜} (hexact : exactMat ≠ 0) :
    0 < ‖exactMat‖ := norm_pos_iff.mpr hexact
theorem coeffRelError_self (exactMat : Matrix (Fin M) (Fin M) 𝕜) :
    coeffRelError exactMat exactMat = 0 := by rw [coeffRelError_def, sub_self]; simp

end L2CoeffError

end Papers.arxiv_2206_03730
