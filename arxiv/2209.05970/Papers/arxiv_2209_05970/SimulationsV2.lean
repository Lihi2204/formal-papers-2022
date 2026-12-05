module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2209_05970.Simulations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section IV v2 Analytical Benchmarks and Perturbation Bounds

Analytical benchmarks, heterogeneous symmetric all-to-all inter-area coupling synchronization, and
order-parameter perturbation bounds for Section IV (`\label{sec:simulations}`) of Tung T. Nguyen,
Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, and Lyle E. Muller,
*Broadcasting solutions on networked systems of phase oscillators* (`arXiv:2209.05970v2`). All
declarations reside in `namespace Papers.«arxiv-2209.05970»`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- **Three-layer v2 phase synchronization and perturbation bounds (Section IV.A)**:
  `three_layer_synchronization_of_symm_allToAll`, `broadcastFinMul_three_layer_orderParam`,
  `exists_three_layer_v2_synchronization_witness`,
  `abs_kuramotoOrderParam_broadcastFinMul_add_sub_le`, `exists_large_perturbation_orderParam_ne`.
- **Unstable $p = 1$ twisted state v2 benchmark (Section IV.B)**:
  `unstable_twistedState_three_layer_v2_benchmark`,
  `exists_three_layer_v2_unstable_twistedState_witness`.
- **Fifty-layer v2 synchronization benchmarks (Section IV.C)**:
  `fifty_layer_synchronization_of_symm`, `exists_fifty_layer_allToAllAdj_synchronization_witness`,
  `exists_fifty_layer_v2_heterogeneous_witness`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`, lines
536–597, all declarations in `Papers.«arxiv-2209.05970»`):
- Section IV.A (lines 536–553, `\label{fig:3_layers_random_ic}`):
  `three_layer_synchronization_of_symm_allToAll`, `broadcastFinMul_three_layer_orderParam`,
  `exists_three_layer_v2_synchronization_witness`,
  `abs_kuramotoOrderParam_broadcastFinMul_add_sub_le`, `exists_large_perturbation_orderParam_ne`.
- Section IV.B (lines 555–576, `\label{eq:twisted_states}`, `\label{fig:3_layers_twisted_state}`):
  `unstable_twistedState_three_layer_v2_benchmark`,
  `exists_three_layer_v2_unstable_twistedState_witness`.
- Section IV.C (lines 577–597, `\label{fig:50_layers}`):
  `fifty_layer_synchronization_of_symm`, `exists_fifty_layer_allToAllAdj_synchronization_witness`,
  `exists_fifty_layer_v2_heterogeneous_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Matrix
open Matrix Dynamics

private lemma isUndirectedConnectedWeighted_of_isSymm_pos
    {V : Type*} [Nonempty V] {ε : Matrix V V ℝ}
    (hε_symm : ε.IsSymm) (hε_pos : ∀ l k : V, l ≠ k → 0 < ε l k) :
    IsUndirectedConnectedWeighted ε := by
  rw [isUndirectedConnectedWeighted_iff]
  refine ⟨hε_symm, fun l k hlk ↦ (hε_pos l k hlk).le, ⟨fun l k ↦ ?_⟩⟩
  by_cases hlk : l = k
  · subst hlk; exact SimpleGraph.Reachable.refl l
  · exact SimpleGraph.Adj.reachable (by
      simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hlk, hε_pos l k hlk])

/-! ### 1. Section IV.A: Three-Layer Synchronization and Perturbation Bounds -/

/-- Three-layer 100-node synchronization theorem for arbitrary undirected connected intra-layer
topologies `A_intra` and any symmetric inter-layer coupling matrix `ε` with strictly positive
off-diagonal weights: `ε` is undirected connected and every synchronized phase state `fun _ ↦ c`
and its 300-node broadcasts on `Fin 3 × Fin 100` and `Fin (3 * 100)` are linearly stable
zero-frequency Kuramoto equilibria with order parameter `1`. -/
theorem three_layer_synchronization_of_symm_allToAll
    {A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ}
    (hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε_symm : ε.IsSymm)
    (hε_pos : ∀ l k : Fin 3, l ≠ k → 0 < ε l k) (c : ℝ) :
    IsUndirectedConnectedWeighted ε ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 3 ↦ c) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 3 ↦ c)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ c)) ∧
      kuramotoOrderParam 3 (fun _ : Fin 3 ↦ c) = 1 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ c)) = 1 := by
  have hε_conn : IsUndirectedConnectedWeighted ε :=
    isUndirectedConnectedWeighted_of_isSymm_pos hε_symm hε_pos
  exact ⟨hε_conn, isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer
    (by omega) (by omega) hA hε_conn c⟩

/-- Trajectory broadcasting and order-parameter invariance for arbitrary 3-layer 100-node
intra-layer topologies `A_intra` and inter-layer coupling matrix `ε`. -/
theorem broadcastFinMul_three_layer_orderParam
    (A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ) {θbar : ℝ → Fin 3 → ℝ}
    (hsol : IsHomKuramotoSol ω (reducedMeanFieldMatrix 100 ε) θbar) :
    IsHomKuramotoSol ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 100) (θbar t)) ∧
      ∀ t : ℝ, kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (θbar t)) =
        kuramotoOrderParam 3 (θbar t) :=
  hsol.broadcastFinMul_meanFieldMultilayerMatrix_orderParam (by omega) A_intra

/-- Concrete non-vacuity witness for Section IV.A (`arXiv:2209.05970v2`): three pairwise distinct
loopless `0/1` connected 100-node intra-layer graphs (`circulantRingAdj 100` with radii `1, 5, 10`)
and a heterogeneous symmetric loopless inter-layer coupling matrix `ε` whose off-diagonal weights
all lie in `[1/200, 1/100] = [0.005, 0.01]`, witnessing linear stability and order parameter `1`
at the synchronized equilibrium `fun _ ↦ 0`. -/
theorem exists_three_layer_v2_synchronization_witness :
    ∃ (A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ),
      A_intra 0 ≠ A_intra 1 ∧ A_intra 1 ≠ A_intra 2 ∧ A_intra 0 ≠ A_intra 2 ∧
      (∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) ∧
      (∀ l : Fin 3, (∀ i : Fin 100, A_intra l i i = 0) ∧
        ∀ i j : Fin 100, A_intra l i j = 0 ∨ A_intra l i j = 1) ∧
      ε.IsSymm ∧
      (∀ l : Fin 3, ε l l = 0) ∧
      (∀ l k : Fin 3, l ≠ k → ε l k ∈ Set.Icc (1 / 200 : ℝ) (1 / 100)) ∧
      ε 0 1 ≠ ε 0 2 ∧
      IsUndirectedConnectedWeighted ε ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 3 ↦ 0) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 3 ↦ 0)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ 0)) ∧
      kuramotoOrderParam 3 (fun _ : Fin 3 ↦ 0) = 1 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ 0)) = 1 := by
  let A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ :=
    ![circulantRingAdj 100 1, circulantRingAdj 100 5, circulantRingAdj 100 10]
  let ε : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1 / 200, 3 / 400], ![1 / 200, 0, 1 / 100], ![3 / 400, 1 / 100, 0]]
  have hdiff : ∀ (K₁ K₂ : ℕ), 1 ≤ K₁ → K₁ < K₂ → K₂ ≤ 50 →
      circulantRingAdj 100 K₁ ≠ circulantRingAdj 100 K₂ := by
    intro K₁ K₂ hK₁ hlt hK₂ heq
    let j : Fin 100 := ⟨K₂, by omega⟩
    have h0j : (0 : Fin 100) ≠ j := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [j] at hval
      omega
    have hdist : cycleDist (0 : Fin 100) j = K₂ := by
      rw [cycleDist_def, Fin.val_zero]
      have hjv : j.1 = K₂ := rfl
      rw [hjv, show Nat.dist 0 K₂ = K₂ by rw [Nat.dist]; omega]
      omega
    have he := congrFun (congrFun heq 0) j
    have h1 : circulantRingAdj 100 K₁ 0 j = 0 := by
      rw [circulantRingAdj_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
    have h2 : circulantRingAdj 100 K₂ 0 j = 1 := by
      rw [circulantRingAdj_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0j, by omega⟩ h]
    rw [h1, h2] at he
    norm_num at he
  have hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l) := by
    intro l
    fin_cases l <;>
      simpa [A_intra] using isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  have h01 : ∀ K : ℕ, (∀ i : Fin 100, circulantRingAdj 100 K i i = 0) ∧
      ∀ i j : Fin 100, circulantRingAdj 100 K i j = 0 ∨ circulantRingAdj 100 K i j = 1 := by
    intro K
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp [circulantRingAdj_apply]
    · simp only [circulantRingAdj_apply]; split_ifs <;> simp
  have hε_symm : ε.IsSymm := by
    ext l k
    fin_cases l <;> fin_cases k <;> simp [ε]
  have hε_diag : ∀ l : Fin 3, ε l l = 0 := by
    intro l
    fin_cases l <;> simp [ε]
  have hε_icc : ∀ l k : Fin 3, l ≠ k → ε l k ∈ Set.Icc (1 / 200 : ℝ) (1 / 100) := by
    intro l k hlk
    fin_cases l <;> fin_cases k <;> simp_all [ε] <;> norm_num
  have hε_pos : ∀ l k : Fin 3, l ≠ k → 0 < ε l k := fun l k hlk ↦
    lt_of_lt_of_le (by norm_num) (hε_icc l k hlk).1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    three_layer_synchronization_of_symm_allToAll hA hε_symm hε_pos 0
  refine ⟨A_intra, ε, hdiff 1 5 (by omega) (by omega) (by omega),
    hdiff 5 10 (by omega) (by omega) (by omega),
    hdiff 1 10 (by omega) (by omega) (by omega), hA, ?_, hε_symm, hε_diag, hε_icc, ?_,
    h1, h2, h3, h4, h5, h6⟩
  · intro l
    fin_cases l
    · simpa [A_intra] using h01 1
    · simpa [A_intra] using h01 5
    · simpa [A_intra] using h01 10
  · simp [ε]; norm_num

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq (x := x / 2)
    have hnorm :
        ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_comm Complex.I (x : ℂ),
        Complex.exp_mul_I]
      have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have h := Real.cos_two_mul (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h
        nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
      nlinarith [Real.sin_sq_add_cos_sq x, hcos]
    rw [hnorm, sq_abs]
    linarith
  exact le_of_sq_le_sq hsq (abs_nonneg x)

/-- Order-parameter perturbation bound for broadcast solutions (`arXiv:2209.05970v2`, Fig. 2e):
for $0 < M$ and $0 < N$, if each oscillator's phase perturbation `δ k` from the broadcasted
reduced state `broadcastFinMul θbar` satisfies `|δ k| ≤ η`, then the multilayer Kuramoto order
parameter differs from the reduced Kuramoto order parameter by at most `η`. -/
theorem abs_kuramotoOrderParam_broadcastFinMul_add_sub_le
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (θbar : Fin M → ℝ) (δ : Fin (M * N) → ℝ)
    {η : ℝ} (hδ : ∀ k : Fin (M * N), |δ k| ≤ η) :
    |kuramotoOrderParam (M * N) (broadcastFinMul (N := N) θbar + δ) -
        kuramotoOrderParam M θbar| ≤ η := by
  have hMN_pos : 0 < M * N := Nat.mul_pos hM hN
  have hMN_ne : ((M * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMN_pos.ne'
  rw [← kuramotoOrderParam_broadcastFinMul hN θbar, kuramotoOrderParam_def, kuramotoOrderParam_def]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [kuramotoMeanField_def, kuramotoMeanField_def, ← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
  have hcoeff : ‖(((M * N : ℕ) : ℝ)⁻¹ : ℂ)‖ = ((M * N : ℕ) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_natCast]
  have hterm : ∀ k : Fin (M * N),
      ‖Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ))‖ ≤ η := by
    intro k
    have hexp :
        Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ)) =
          Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ)) *
            (Complex.exp (Complex.I * (δ k : ℂ)) - 1) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_sub, mul_one]
    rw [hexp, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_exp_I_mul_sub_one_le (δ k)).trans (hδ k)
  have hsum_le :
      ‖∑ k : Fin (M * N),
          (Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ)))‖ ≤
        ((M * N : ℕ) : ℝ) * η := by
    calc
      ‖∑ k : Fin (M * N),
          (Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ)))‖
          ≤ ∑ k : Fin (M * N),
              ‖Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
                Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k : Fin (M * N), η := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((M * N : ℕ) : ℝ) * η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcoeff]
  calc
    ((M * N : ℕ) : ℝ)⁻¹ *
        ‖∑ k : Fin (M * N),
            (Complex.exp (Complex.I * ((broadcastFinMul (N := N) θbar k + δ k : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ)))‖
        ≤ ((M * N : ℕ) : ℝ)⁻¹ * (((M * N : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = η := by rw [← mul_assoc, inv_mul_cancel₀ hMN_ne, one_mul]

/-- Sharpness for large perturbations (`arXiv:2209.05970v2`, Fig. 2e): at the synchronized reduced
state `fun _ ↦ 0` (`R = 1`), an alternating perturbation of amplitude `π` collapses the 300-node
multilayer Kuramoto order parameter to `0`. -/
theorem exists_large_perturbation_orderParam_ne :
    ∃ (θbar : Fin 3 → ℝ) (δ : Fin (3 * 100) → ℝ),
      (∀ k : Fin (3 * 100), |δ k| ≤ Real.pi) ∧
      kuramotoOrderParam 3 θbar = 1 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) θbar + δ) = 0 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) θbar + δ) ≠
        kuramotoOrderParam 3 θbar := by
  let θbar : Fin 3 → ℝ := fun _ ↦ 0
  let δ : Fin (3 * 100) → ℝ := fun k ↦ if k.1 % 2 = 0 then 0 else Real.pi
  have hδ : ∀ k : Fin (3 * 100), |δ k| ≤ Real.pi := by
    intro k
    dsimp only [δ]
    split_ifs
    · simpa using Real.pi_pos.le
    · rw [abs_of_pos Real.pi_pos]
  have hsum_even : ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 * n), (if k % 2 = 0 then (1 : ℂ) else -1)) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (2 * n) % 2 = 0 := by omega
      simp [h1]
  have hexp_sum :
      (∑ k : Fin (3 * 100),
          Complex.exp (Complex.I * ((broadcastFinMul (N := 100) θbar + δ) k : ℂ))) = 0 := by
    have hterm : ∀ k : Fin (3 * 100),
        Complex.exp (Complex.I * ((broadcastFinMul (N := 100) θbar + δ) k : ℂ)) =
          if k.1 % 2 = 0 then (1 : ℂ) else -1 := by
      intro k
      have hb : broadcastFinMul (N := 100) θbar k = 0 := by rw [broadcastFinMul_apply]
      rw [Pi.add_apply, hb, zero_add]
      dsimp only [δ]
      split_ifs
      · simp
      · rw [mul_comm, Complex.exp_pi_mul_I]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
      Fin.sum_univ_eq_sum_range (fun m ↦ if m % 2 = 0 then (1 : ℂ) else -1)]
    simpa [show (3 * 100 : ℕ) = 2 * 150 by norm_num] using hsum_even 150
  have hord0 : kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) θbar + δ) = 0 := by
    rw [kuramotoOrderParam_def, kuramotoMeanField_def, hexp_sum, mul_zero, norm_zero]
  have hord1 : kuramotoOrderParam 3 θbar = 1 := kuramotoOrderParam_const (by omega) 0
  refine ⟨θbar, δ, hδ, hord1, hord0, ?_⟩
  rw [hord0, hord1]
  norm_num

/-! ### 2. Section IV.B: Unstable `p = 1` Twisted State Benchmark (`M = 3, N = 100`) -/

/-- Three-layer 100-node unstable $p = 1$ twisted-state benchmark (`arXiv:2209.05970v2`, Section
IV.B) for arbitrary undirected connected intra-layer topologies `A_intra` and uniform all-to-all
inter-layer coupling `ε = (1 / 100) • allToAllAdj 3`: the reduced and broadcasted twisted states
are zero-order-parameter Kuramoto equilibria with exact positive Jacobian eigenvalue `3 / 2` and
are linearly unstable on the reduced, `Fin 3 × Fin 100`, and `Fin (3 * 100)` networks. -/
theorem unstable_twistedState_three_layer_v2_benchmark
    {A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ}
    (hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) :
    let ε : Matrix (Fin 3) (Fin 3) ℝ := (1 / 100 : ℝ) • allToAllAdj 3
    let J_red := kuramotoJacobian (reducedMeanFieldMatrix 100 ε) (twistedState 3 1)
    let J_mult := kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
      (broadcastProd (twistedState 3 1))
    IsKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
      IsKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
      IsKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 3 1)) ∧
      kuramotoOrderParam 3 (twistedState 3 1) = 0 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (twistedState 3 1)) = 0 ∧
      ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_red ∧
      ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_mult ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 3 1)) := by
  intro ε J_red J_mult
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    unstable_twistedState_threeLayer_allToAll_meanFieldMultilayer
      (N := 100) (ε_val := 1 / 100) (by omega) (by norm_num) hA
  have heig :
      ((3 / 2 : ℝ) : ℂ) * (((100 : ℕ) : ℝ) : ℂ) * ((1 / 100 : ℝ) : ℂ) =
        ((3 / 2 : ℝ) : ℂ) := by
    norm_num
  have h6' : ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_red := by convert h6 using 1; exact heig.symm
  have h7' : ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_mult := by convert h7 using 1; exact heig.symm
  exact ⟨h1, h2, h3, h4, h5, h6', h7', h8, h9, h10⟩

/-- Concrete non-vacuity witness for the Section IV.B unstable twisted-state benchmark using
`circulantRingAdj 100 10` as the connected intra-layer graph in every layer. -/
theorem exists_three_layer_v2_unstable_twistedState_witness :
    ∃ (A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ),
      (∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) ∧
      let ε : Matrix (Fin 3) (Fin 3) ℝ := (1 / 100 : ℝ) • allToAllAdj 3
      let J_red := kuramotoJacobian (reducedMeanFieldMatrix 100 ε) (twistedState 3 1)
      let J_mult := kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd (twistedState 3 1))
      IsKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
        IsKuramotoEquilibrium 0
          (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
        IsKuramotoEquilibrium 0
          ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
          (broadcastFinMul (N := 100) (twistedState 3 1)) ∧
        kuramotoOrderParam 3 (twistedState 3 1) = 0 ∧
        kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (twistedState 3 1)) = 0 ∧
        ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_red ∧
        ((3 / 2 : ℝ) : ℂ) ∈ complexSpectrum J_mult ∧
        ¬ IsLinearlyStableKuramotoEquilibrium 0
          (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
        ¬ IsLinearlyStableKuramotoEquilibrium 0
          (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
        ¬ IsLinearlyStableKuramotoEquilibrium 0
          ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
          (broadcastFinMul (N := 100) (twistedState 3 1)) := by
  let A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ circulantRingAdj 100 10
  have hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  exact ⟨A_intra, hA, unstable_twistedState_three_layer_v2_benchmark hA⟩

/-! ### 3. Section IV.C: Fifty-Layer Synchronization Benchmarks (`M = 50, N = 100`) -/

/-- Fifty-layer 100-node synchronization theorem (`arXiv:2209.05970v2`, Section IV.C) for
arbitrary undirected connected intra-layer topologies `A_intra` and any symmetric inter-layer
coupling matrix `ε` with strictly positive off-diagonal weights: `ε` is undirected connected and
every synchronized equilibrium `fun _ ↦ c` and its 5000-node broadcasts are linearly stable
zero-frequency Kuramoto equilibria with order parameter `1`. -/
theorem fifty_layer_synchronization_of_symm
    {A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ}
    (hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix (Fin 50) (Fin 50) ℝ} (hε_symm : ε.IsSymm)
    (hε_pos : ∀ l k : Fin 50, l ≠ k → 0 < ε l k) (c : ℝ) :
    IsUndirectedConnectedWeighted ε ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 50 ↦ c) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 50 ↦ c)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ c)) ∧
      kuramotoOrderParam 50 (fun _ : Fin 50 ↦ c) = 1 ∧
      kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ c)) = 1 := by
  have hε_conn : IsUndirectedConnectedWeighted ε :=
    isUndirectedConnectedWeighted_of_isSymm_pos hε_symm hε_pos
  exact ⟨hε_conn, isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer
    (by omega) (by omega) hA hε_conn c⟩

/-- Concrete non-vacuity witness for `fifty_layer_allToAllAdj_synchronization` with
`ε_val = 3 / 1000 ∈ [1 / 1000, 5 / 1000]` and `circulantRingAdj 100 10` intra-layer topologies. -/
theorem exists_fifty_layer_allToAllAdj_synchronization_witness :
    ∃ (A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ) (ε_val : ℝ),
      ε_val ∈ Set.Icc (1 / 1000 : ℝ) (5 / 1000) ∧
      0 < ε_val ∧
      (∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l)) ∧
      let ε : Matrix (Fin 50) (Fin 50) ℝ := ε_val • allToAllAdj 50
      IsRowRegularWith (allToAllAdj 50) 49 ∧
        IsLinearlyStableKuramotoEquilibrium 0
          (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 50 ↦ 0) ∧
        IsLinearlyStableKuramotoEquilibrium 0
          (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 50 ↦ 0)) ∧
        IsLinearlyStableKuramotoEquilibrium 0
          ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
          (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ 0)) ∧
        kuramotoOrderParam 50 (fun _ : Fin 50 ↦ 0) = 1 ∧
        kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ 0)) = 1 := by
  let A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ circulantRingAdj 100 10
  have hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  have hε_icc : (3 / 1000 : ℝ) ∈ Set.Icc (1 / 1000 : ℝ) (5 / 1000) := by norm_num
  have hε_pos : (0 : ℝ) < 3 / 1000 := by norm_num
  exact ⟨A_intra, 3 / 1000, hε_icc, hε_pos, hA,
    fifty_layer_allToAllAdj_synchronization hε_pos hA 0⟩

/-- Concrete heterogeneous witness for Section IV.C (`arXiv:2209.05970v2`): 50 connected
100-node intra-layer graphs together with an explicit non-scalar symmetric loopless inter-layer
coupling matrix `ε` whose off-diagonal entries vary in `[1 / 1000, 5 / 1000]`, witnessing linear
stability and order parameter `1` at `fun _ ↦ 0`. -/
theorem exists_fifty_layer_v2_heterogeneous_witness :
    ∃ (A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ) (ε : Matrix (Fin 50) (Fin 50) ℝ),
      (∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l)) ∧
      ε.IsSymm ∧
      (∀ l : Fin 50, ε l l = 0) ∧
      (∀ l k : Fin 50, l ≠ k → ε l k ∈ Set.Icc (1 / 1000 : ℝ) (5 / 1000)) ∧
      ε 0 1 ≠ ε 0 2 ∧
      IsUndirectedConnectedWeighted ε ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 50 ↦ 0) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 50 ↦ 0)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ 0)) ∧
      kuramotoOrderParam 50 (fun _ : Fin 50 ↦ 0) = 1 ∧
      kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ 0)) = 1 := by
  let A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ :=
    fun l ↦ circulantRingAdj 100 (l.1 % 10 + 1)
  let ε : Matrix (Fin 50) (Fin 50) ℝ := Matrix.of fun l k ↦
    if l = k then 0 else if (l.1 + k.1) % 2 = 0 then 1 / 500 else 3 / 1000
  have hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  have hε_symm : ε.IsSymm := by
    ext l k
    simp only [ε, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := k), add_comm k.1 l.1]
  have hε_diag : ∀ l : Fin 50, ε l l = 0 := fun l ↦ by simp [ε]
  have hε_icc : ∀ l k : Fin 50, l ≠ k → ε l k ∈ Set.Icc (1 / 1000 : ℝ) (5 / 1000) := by
    intro l k hlk
    simp only [ε, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlk]
    split_ifs <;> norm_num
  have hε_pos : ∀ l k : Fin 50, l ≠ k → 0 < ε l k := fun l k hlk ↦
    lt_of_lt_of_le (by norm_num) (hε_icc l k hlk).1
  have hε_het : ε 0 1 ≠ ε 0 2 := by
    have h01 : (0 : Fin 50) ≠ 1 := by decide
    have h02 : (0 : Fin 50) ≠ 2 := by decide
    simp only [ε, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h01,
      ite_eq_right_iff.mpr fun h ↦ absurd h h02, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    fifty_layer_synchronization_of_symm hA hε_symm hε_pos 0
  exact ⟨A_intra, ε, hA, hε_symm, hε_diag, hε_icc, hε_het, h1, h2, h3, h4, h5, h6⟩

end Papers.arxiv_2209_05970
