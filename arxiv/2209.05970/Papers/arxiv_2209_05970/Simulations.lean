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

public import Papers.arxiv_2209_05970.Networks
public import Papers.arxiv_2209_05970.Stability

/-!
# Analytical Examples, Multilayer Phase Synchronization, Twisted States, and Directed Counterexample

Analytical theory of the multilayer Kuramoto benchmarks in Section IV (`\label{sec:simulations}`)
of Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, and
Lyle E. Muller, *Broadcasting solutions on networked systems of phase oscillators*
(`arXiv:2209.05970v2`), together with the zero-frequency unweighted-intra-layer `Fin 5 × Fin 2`
directed counterexample connecting `Networks.lean` and `Stability.lean`. All declarations reside in
`namespace Papers.«arxiv-2209.05970»`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- **Mean-field reduction scaling, connectivity, and trajectory broadcasting**:
  `two_mem_complexSpectrum_outLaplacian_cycleGraphAdj_two`, `reducedMeanFieldMatrix_smul`,
  `reducedMeanFieldMatrix_smul_of_diag_eq_zero`, `reducedMeanFieldMatrix_smul_allToAllAdj`,
  `reducedMeanFieldMatrix_smul_cycleGraphAdj`,
  `IsUndirectedConnectedWeighted.reducedMeanFieldMatrix`,
  `IsHomKuramotoSol.broadcastProd_meanFieldMultilayerMatrix`,
  `IsHomKuramotoSol.broadcastFinMul_meanFieldMultilayerMatrix`,
  `IsHomKuramotoSol.broadcastFinMul_meanFieldMultilayerMatrix_orderParam`.
- **Zero-frequency unweighted-intra-layer `Fin 5 × Fin 2` counterexample**:
  `reducedMeanFieldMatrix_two_directedWitnessInterCoupling`,
  `kuramotoJacobian_directedWitnessReducedAdj`, `kuramotoLambda_directedWitnessReducedAdj_zero`,
  `isLinearlyStableKuramotoEquilibrium_directedWitnessPhase`,
  `mem_complexSpectrum_directedWitness_broadcastProd`,
  `not_isLinearlyStableKuramotoEquilibrium_broadcast_directedWitnessPhase`,
  `exists_zero_freq_directed_positive_broadcast_not_stable`.
- **Phase synchronization on multilayer networks**:
  `kuramotoJacobian_const`, `isLinearlyStableKuramotoEquilibrium_const_of_connected`,
  `isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer`,
  `three_layer_circulantRingAdj_synchronization`,
  `broadcastFinMul_three_layer_circulantRingAdj_orderParam`.
- **Unstable $p = 1$ twisted state on 3-layer all-to-all networks**:
  `kuramotoJacobian_twistedState_smul_cycleGraphAdj`,
  `kuramotoJacobian_twistedState_three_one_allToAllAdj`,
  `unstable_twistedState_threeLayer_allToAll_meanFieldMultilayer`,
  `unstable_twistedState_three_layer_circulantRingAdj`.
- **Higher layer counts, coupling time-rescaling, and stable ring twisted states**:
  `coupling_time_scale_allToAll_meanFieldMultilayer`, `fifty_layer_allToAllAdj_synchronization`,
  `coupling_time_scale_fifty_layer_allToAllAdj`,
  `isLinearlyStableKuramotoEquilibrium_twistedState_ring_meanFieldMultilayer`,
  `stable_twistedState_fifty_layer_cycleGraphAdj`,
  `broadcastFinMul_fifty_layer_cycleGraphAdj_orderParam`,
  `exists_fifty_layer_cycleGraphAdj_stable_twistedState_witness`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`,
all names in `Papers.«arxiv-2209.05970»`):
- Section `\label{sec:stability_analysis}` (lines 510–523, zero-frequency unweighted $K_2$-layer
  counterexample): `two_mem_complexSpectrum_outLaplacian_cycleGraphAdj_two`,
  `reducedMeanFieldMatrix_two_directedWitnessInterCoupling`,
  `kuramotoJacobian_directedWitnessReducedAdj`, `kuramotoLambda_directedWitnessReducedAdj_zero`,
  `isLinearlyStableKuramotoEquilibrium_directedWitnessPhase`,
  `exists_zero_freq_directed_positive_broadcast_not_stable`.
- Section `\label{sec:simulations}`, lines 536–553 (`\label{fig:3_layers_random_ic}`):
  `kuramotoJacobian_const`, `isLinearlyStableKuramotoEquilibrium_const_of_connected`,
  `isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer`,
  `three_layer_circulantRingAdj_synchronization`,
  `broadcastFinMul_three_layer_circulantRingAdj_orderParam`.
- Section `\label{sec:simulations}`, lines 555–576 (`\label{eq:twisted_states}`,
  `\label{fig:3_layers_twisted_state}`):
  `kuramotoJacobian_twistedState_smul_cycleGraphAdj`,
  `kuramotoJacobian_twistedState_three_one_allToAllAdj`,
  `unstable_twistedState_threeLayer_allToAll_meanFieldMultilayer`,
  `unstable_twistedState_three_layer_circulantRingAdj`.
- Section `\label{sec:simulations}`, lines 577–597 (`\label{prop:coupling_scale}`,
  `\label{prop:order_parameter}`, `\label{fig:50_layers}`):
  `coupling_time_scale_allToAll_meanFieldMultilayer`, `fifty_layer_allToAllAdj_synchronization`,
  `coupling_time_scale_fifty_layer_allToAllAdj`,
  `isLinearlyStableKuramotoEquilibrium_twistedState_ring_meanFieldMultilayer`,
  `stable_twistedState_fifty_layer_cycleGraphAdj`,
  `broadcastFinMul_fifty_layer_cycleGraphAdj_orderParam`,
  `exists_fifty_layer_cycleGraphAdj_stable_twistedState_witness`.

## Formalization notes

In `arXiv:2209.05970v2`, Section III (`\label{sec:stability_analysis}`, lines 510–523), the forward
direction of the unlabelled linear-stability equivalence proposition requires symmetry of the
inter-layer coupling matrix $\varepsilon$ (or $0 < z.\mathrm{re} + \lambda_l$ across nonzero
intra-layer Laplacian eigenvalues $z$).
`exists_zero_freq_directed_positive_broadcast_not_stable` provides a zero-frequency ($\omega = 0$),
unweighted $0/1$ intra-layer ($K_2$ per layer) counterexample on $M = 5$ layers of $N = 2$
oscillators with strictly positive off-diagonal inter-layer couplings and phases in $[-\pi, \pi]$,
where the reduced equilibrium is linearly stable while its multilayer broadcast has exact positive
Jacobian eigenvalue $5027$ and is linearly unstable.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Matrix
open Matrix Dynamics

/-! ### 1. Mean-Field Matrix Scaling, Connectivity, and Trajectory Broadcasting -/

/-- On `Fin 2`, `(2 : ℂ)` belongs to `complexSpectrum (cycleGraphAdj 2).outLaplacian`,
witnessed by the antiphase eigenvector `![1, -1]`. -/
theorem two_mem_complexSpectrum_outLaplacian_cycleGraphAdj_two :
    (2 : ℂ) ∈ complexSpectrum (cycleGraphAdj 2).outLaplacian := by
  rw [mem_complexSpectrum_iff_exists_eigenvector]
  refine ⟨![(1 : ℂ), -1], fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp only [map_apply, RCLike.algebraMap_eq_ofReal, outLaplacian_apply, outWeight_def,
      Fin.sum_univ_two, cycleGraphAdj_apply, cycleDist_def, Nat.dist, Fin.isValue,
      Fin.val_zero, Fin.val_one, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
    norm_num

/-- `reducedMeanFieldMatrix` is homogeneous with respect to scalar multiplication on the
inter-layer coupling matrix. -/
theorem reducedMeanFieldMatrix_smul {M : Type*} [DecidableEq M] (N : ℕ) (c : ℝ)
    (B : Matrix M M ℝ) :
    reducedMeanFieldMatrix N (c • B) = c • reducedMeanFieldMatrix N B := by
  ext l k
  by_cases hlk : l = k
  · subst hlk; simp
  · simp only [reducedMeanFieldMatrix_apply_ne _ _ hlk, Matrix.smul_apply, smul_eq_mul]; ring

/-- For a loopless inter-layer matrix `B` (`∀ l, B l l = 0`),
`reducedMeanFieldMatrix N (r • B)` equals `((N : ℝ) * r) • B`. -/
theorem reducedMeanFieldMatrix_smul_of_diag_eq_zero {M : Type*} [DecidableEq M] (N : ℕ) (r : ℝ)
    {B : Matrix M M ℝ} (hB : ∀ l : M, B l l = 0) :
    reducedMeanFieldMatrix N (r • B) = ((N : ℝ) * r) • B := by
  ext l k
  by_cases hlk : l = k
  · subst hlk; simp [hB l]
  · simp only [reducedMeanFieldMatrix_apply_ne _ _ hlk, Matrix.smul_apply, smul_eq_mul]; ring

/-- Reduced mean-field matrix of a scaled all-to-all inter-layer coupling `r • allToAllAdj M`. -/
theorem reducedMeanFieldMatrix_smul_allToAllAdj (N M : ℕ) (r : ℝ) :
    reducedMeanFieldMatrix N (r • allToAllAdj M) = ((N : ℝ) * r) • allToAllAdj M :=
  reducedMeanFieldMatrix_smul_of_diag_eq_zero N r fun _ ↦ by simp

/-- Reduced mean-field matrix of a scaled nearest-neighbor cycle inter-layer coupling
`r • cycleGraphAdj M`. -/
theorem reducedMeanFieldMatrix_smul_cycleGraphAdj (N M : ℕ) (r : ℝ) :
    reducedMeanFieldMatrix N (r • cycleGraphAdj M) = ((N : ℝ) * r) • cycleGraphAdj M :=
  reducedMeanFieldMatrix_smul_of_diag_eq_zero N r fun _ ↦ by simp

/-- When $1 \le N$, `reducedMeanFieldMatrix N ε` preserves
`IsUndirectedConnectedWeighted`. -/
theorem IsUndirectedConnectedWeighted.reducedMeanFieldMatrix
    {M : Type*} [DecidableEq M] {N : ℕ} (hN : 1 ≤ N) {ε : Matrix M M ℝ}
    (hε : IsUndirectedConnectedWeighted ε) :
    IsUndirectedConnectedWeighted (Papers.arxiv_2209_05970.reducedMeanFieldMatrix N ε) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos (α := ℝ).mpr (by omega)
  rw [isUndirectedConnectedWeighted_iff]
  have hgraph :
      (Papers.arxiv_2209_05970.reducedMeanFieldMatrix N ε).supportDigraph.toSimpleGraphInclusive =
        ε.supportDigraph.toSimpleGraphInclusive := by
    ext l k
    by_cases hlk : l = k
    · subst hlk; simp [Digraph.toSimpleGraphInclusive]
    · simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hlk, Ne.symm hlk,
        mul_pos_iff_of_pos_left hN_pos]
  refine ⟨(isSymm_reducedMeanFieldMatrix_iff hN ε).mpr hε.isSymm, fun l k hlk ↦ ?_,
    by rw [hgraph]; exact hε.connected⟩
  rw [reducedMeanFieldMatrix_apply_ne N ε hlk]
  exact mul_nonneg hN_pos.le (hε.offDiag_nonneg hlk)

/-- Broadcasting a reduced trajectory solving `reducedMeanFieldMatrix N ε` yields a trajectory
solving `meanFieldMultilayerMatrix A_intra ε` for arbitrary intra-layer matrices `A_intra`. -/
theorem IsHomKuramotoSol.broadcastProd_meanFieldMultilayerMatrix
    {M : Type*} [Fintype M] [DecidableEq M] {N : ℕ} {ω : ℝ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) {ε : Matrix M M ℝ} {θbar : ℝ → M → ℝ}
    (hsol : IsHomKuramotoSol ω (reducedMeanFieldMatrix N ε) θbar) :
    IsHomKuramotoSol ω (meanFieldMultilayerMatrix A_intra ε)
      (fun t ↦ Papers.arxiv_2209_05970.broadcastProd (θbar t)) := by
  rw [meanFieldMultilayerMatrix_def]
  refine hsol.broadcastProd fun l k hlk ↦ ?_
  simp [hlk]

/-- Broadcasting a reduced trajectory solving `reducedMeanFieldMatrix N ε` yields a trajectory
solving the flattened `Fin (M * N)` mean-field multilayer Kuramoto ODE for arbitrary intra-layer
matrices `A_intra`. -/
theorem IsHomKuramotoSol.broadcastFinMul_meanFieldMultilayerMatrix
    {M N : ℕ} {ω : ℝ} (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ)
    {ε : Matrix (Fin M) (Fin M) ℝ} {θbar : ℝ → Fin M → ℝ}
    (hsol : IsHomKuramotoSol ω (reducedMeanFieldMatrix N ε) θbar) :
    IsHomKuramotoSol ω
      ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
      (fun t ↦ Papers.arxiv_2209_05970.broadcastFinMul (θbar t)) := by
  have hb : (fun t ↦ Papers.arxiv_2209_05970.broadcastFinMul (N := N) (θbar t)) =
      fun t ↦ Papers.arxiv_2209_05970.broadcastProd (N := Fin N) (θbar t) ∘
        finProdFinEquiv.symm := by
    ext t x; simp
  rw [hb]
  exact (isHomKuramotoSol_reindex_iff finProdFinEquiv ω (meanFieldMultilayerMatrix A_intra ε)
    (fun t ↦ Papers.arxiv_2209_05970.broadcastProd (N := Fin N) (θbar t))).mpr
    (hsol.broadcastProd_meanFieldMultilayerMatrix _)

/-- When $1 \le N$, broadcasting a reduced trajectory solving `reducedMeanFieldMatrix N ε` yields
a flattened `Fin (M * N)` multilayer solution with identical Kuramoto order parameter at all
times. -/
theorem IsHomKuramotoSol.broadcastFinMul_meanFieldMultilayerMatrix_orderParam
    {M N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ)
    {ε : Matrix (Fin M) (Fin M) ℝ} {θbar : ℝ → Fin M → ℝ}
    (hsol : IsHomKuramotoSol ω (reducedMeanFieldMatrix N ε) θbar) :
    IsHomKuramotoSol ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ Papers.arxiv_2209_05970.broadcastFinMul (N := N) (θbar t)) ∧
      ∀ t : ℝ,
        kuramotoOrderParam (M * N)
            (Papers.arxiv_2209_05970.broadcastFinMul (N := N) (θbar t)) =
          kuramotoOrderParam M (θbar t) :=
  ⟨hsol.broadcastFinMul_meanFieldMultilayerMatrix A_intra,
    fun t ↦ kuramotoOrderParam_broadcastFinMul (by omega) (θbar t)⟩

/-! ### 2. Zero-Frequency Unweighted-Intra-Layer `Fin 5 × Fin 2` Counterexample -/

/-- For $N = 2$ nodes per layer, `reducedMeanFieldMatrix 2 directedWitnessInterCoupling` recovers
`directedWitnessReducedAdj`. -/
theorem reducedMeanFieldMatrix_two_directedWitnessInterCoupling :
    reducedMeanFieldMatrix 2 directedWitnessInterCoupling = directedWitnessReducedAdj := by
  ext l k
  by_cases hlk : l = k
  · subst hlk; fin_cases l <;> simp
  · simp only [reducedMeanFieldMatrix_apply_ne _ _ hlk, directedWitnessInterCoupling_apply]
    ring

/-- The genuine Fréchet-derivative Kuramoto Jacobian `kuramotoJacobian` of
`directedWitnessReducedAdj` at `directedWitnessPhase` equals `directedWitnessJacobian`. -/
theorem kuramotoJacobian_directedWitnessReducedAdj :
    kuramotoJacobian directedWitnessReducedAdj directedWitnessPhase = directedWitnessJacobian := by
  ext l k
  rw [kuramotoJacobian_apply, kuramotoLambda_apply, directedWitnessJacobian_eq_kuramoto_formula]

/-- On layer `0`, `kuramotoLambda` of `directedWitnessReducedAdj` at `directedWitnessPhase` equals
`-5029`. -/
theorem kuramotoLambda_directedWitnessReducedAdj_zero :
    kuramotoLambda directedWitnessReducedAdj directedWitnessPhase 0 = -5029 := by
  rw [kuramotoLambda_apply, sum_erase_zero_directedWitnessReducedAdj_mul_cos]

/-- `directedWitnessPhase` is a linearly stable zero-frequency Kuramoto equilibrium of the reduced
5-layer network `reducedMeanFieldMatrix 2 directedWitnessInterCoupling`. -/
theorem isLinearlyStableKuramotoEquilibrium_directedWitnessPhase :
    IsLinearlyStableKuramotoEquilibrium 0
      (reducedMeanFieldMatrix 2 directedWitnessInterCoupling) directedWitnessPhase := by
  rw [reducedMeanFieldMatrix_two_directedWitnessInterCoupling,
    isLinearlyStableKuramotoEquilibrium_iff, kuramotoJacobian_directedWitnessReducedAdj]
  exact ⟨isKuramotoEquilibrium_directedWitnessPhase, isTransverselyStable_directedWitnessJacobian⟩

/-- With unweighted $K_2$ intra-layer graphs (`cycleGraphAdj 2`), the multilayer Kuramoto Jacobian
at `broadcastProd directedWitnessPhase` has the strictly positive eigenvalue
`5027 = -2 - (-5029)`. -/
theorem mem_complexSpectrum_directedWitness_broadcastProd :
    (5027 : ℂ) ∈ complexSpectrum (kuramotoJacobian
      (meanFieldMultilayerMatrix (fun _ : Fin 5 ↦ cycleGraphAdj 2) directedWitnessInterCoupling)
      (broadcastProd directedWitnessPhase)) := by
  have hA : ∀ l : Fin 5, IsUndirectedConnectedWeighted (cycleGraphAdj 2) :=
    fun _ ↦ isUndirectedConnectedWeighted_cycleGraphAdj (by omega)
  rw [complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd
    (N := 2) (by omega) hA]
  refine Or.inl (Set.mem_iUnion.mpr ⟨0, (2 : ℂ),
    ⟨two_mem_complexSpectrum_outLaplacian_cycleGraphAdj_two, by norm_num⟩, ?_⟩)
  rw [reducedMeanFieldMatrix_two_directedWitnessInterCoupling,
    kuramotoLambda_directedWitnessReducedAdj_zero]
  norm_num

/-- Although `directedWitnessPhase` is linearly stable on the 5-layer reduced network, its
broadcast to 5 unweighted $K_2$ layers (`cycleGraphAdj 2`) is linearly unstable on both
`Fin 5 × Fin 2` and `Fin (5 * 2)`. -/
theorem not_isLinearlyStableKuramotoEquilibrium_broadcast_directedWitnessPhase :
    ¬ IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix (fun _ : Fin 5 ↦ cycleGraphAdj 2) directedWitnessInterCoupling)
        (broadcastProd directedWitnessPhase) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix (fun _ : Fin 5 ↦ cycleGraphAdj 2)
          directedWitnessInterCoupling).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul directedWitnessPhase) := by
  have hnot_prod : ¬ IsLinearlyStableKuramotoEquilibrium 0
      (meanFieldMultilayerMatrix (fun _ : Fin 5 ↦ cycleGraphAdj 2) directedWitnessInterCoupling)
      (broadcastProd directedWitnessPhase) := fun h ↦
    not_isTransverselyStable_of_nonneg_re
      mem_complexSpectrum_directedWitness_broadcastProd
      (by norm_num) (by norm_num) h.isTransverselyStable
  have hb : broadcastFinMul (N := 2) directedWitnessPhase =
      broadcastProd directedWitnessPhase ∘ finProdFinEquiv.symm := by ext; simp
  refine ⟨hnot_prod, ?_⟩
  rw [hb, isLinearlyStableKuramotoEquilibrium_reindex_iff]
  exact hnot_prod

/-- Zero-frequency unweighted-intra-layer counterexample on `Fin 5 × Fin 2` and `Fin (5 * 2)`:
there exist unweighted `0/1` undirected connected $K_2$ intra-layer matrices `A_intra`, a loopless
directed inter-layer coupling matrix `ε` with strictly positive off-diagonal weights, and a reduced
phase vector `θbar` in $[-\pi, \pi]$ that is a linearly stable zero-frequency reduced Kuramoto
equilibrium, yet whose broadcasted multilayer equilibrium has exact positive Jacobian eigenvalue
`5027` and fails to be linearly stable on both `Fin 5 × Fin 2` and `Fin (5 * 2)`. -/
theorem exists_zero_freq_directed_positive_broadcast_not_stable :
    ∃ (A_intra : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ)
      (ε : Matrix (Fin 5) (Fin 5) ℝ) (θbar : Fin 5 → ℝ),
      (∀ l : Fin 5, IsUndirectedConnectedWeighted (A_intra l) ∧
        (∀ i : Fin 2, A_intra l i i = 0) ∧ ∀ i j : Fin 2, i ≠ j → A_intra l i j = 1) ∧
      (∀ l : Fin 5, ε l l = 0) ∧
      (∀ l k : Fin 5, l ≠ k → 0 < ε l k) ∧
      (∀ l : Fin 5, θbar l ∈ Set.Icc (-Real.pi) Real.pi) ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 2 ε) θbar ∧
      IsKuramotoEquilibrium 0 (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) ∧
      (5027 : ℂ) ∈ complexSpectrum (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd θbar)) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) := by
  refine ⟨fun _ ↦ cycleGraphAdj 2, directedWitnessInterCoupling, directedWitnessPhase,
    ?_, directedWitnessInterCoupling_diag, fun _ _ hlk ↦ directedWitnessInterCoupling_pos_of_ne hlk,
    directedWitnessPhase_mem_Icc, isLinearlyStableKuramotoEquilibrium_directedWitnessPhase,
    isLinearlyStableKuramotoEquilibrium_directedWitnessPhase.isKuramotoEquilibrium
      |>.broadcastProd_meanFieldMultilayerMatrix _,
    mem_complexSpectrum_directedWitness_broadcastProd,
    not_isLinearlyStableKuramotoEquilibrium_broadcast_directedWitnessPhase.1,
    not_isLinearlyStableKuramotoEquilibrium_broadcast_directedWitnessPhase.2⟩
  intro _
  refine ⟨isUndirectedConnectedWeighted_cycleGraphAdj (by omega), fun i ↦ by simp,
    fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [cycleDist_def, Nat.dist]

/-! ### 3. Phase Synchronization on Multilayer Networks -/

/-- At any synchronized phase configuration `fun _ ↦ c`, the Kuramoto Jacobian of `A` equals
`-A.outLaplacian`. -/
theorem kuramotoJacobian_const {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (c : ℝ) :
    kuramotoJacobian A (fun _ ↦ c) = -A.outLaplacian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [kuramotoJacobian_apply_same, kuramotoLambda_apply, Matrix.neg_apply,
      outLaplacian_diag, outWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, Real.cos_zero, mul_one]; ring
  · rw [kuramotoJacobian_apply_ne _ _ hij, Matrix.neg_apply, outLaplacian_apply_of_ne _ hij]
    simp

/-- On any undirected connected weighted graph `A`, every synchronized phase configuration
`fun _ ↦ c` is a linearly stable zero-frequency Kuramoto equilibrium. -/
theorem isLinearlyStableKuramotoEquilibrium_const_of_connected
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedWeighted A) (c : ℝ) :
    IsLinearlyStableKuramotoEquilibrium 0 A (fun _ ↦ c) := by
  rw [isLinearlyStableKuramotoEquilibrium_iff, kuramotoJacobian_const]
  refine ⟨isKuramotoEquilibrium_const A c, ?_⟩
  simpa using hA.isTransverselyStable_neg_smul_outLaplacian one_pos

/-- For $1 \le M$, $1 \le N$, undirected connected intra-layer matrices `A_intra`, and an undirected
connected inter-layer coupling matrix `ε`, every synchronized configuration `fun _ ↦ c` and its
multilayer broadcasts on `Fin M × Fin N` and `Fin (M * N)` are linearly stable zero-frequency
Kuramoto equilibria with Kuramoto order parameter `1`. -/
theorem isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix (Fin M) (Fin M) ℝ} (hε : IsUndirectedConnectedWeighted ε) (c : ℝ) :
    IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix N ε) (fun _ : Fin M ↦ c) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin M ↦ c)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := N) (fun _ : Fin M ↦ c)) ∧
      kuramotoOrderParam M (fun _ : Fin M ↦ c) = 1 ∧
      kuramotoOrderParam (M * N) (broadcastFinMul (N := N) (fun _ : Fin M ↦ c)) = 1 := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : NeZero M := ⟨by omega⟩
  have hred := isLinearlyStableKuramotoEquilibrium_const_of_connected
    (hε.reducedMeanFieldMatrix hN) c
  have hR_red : kuramotoOrderParam M (fun _ : Fin M ↦ c) = 1 :=
    kuramotoOrderParam_const (by omega) c
  refine ⟨hred,
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
      hN hA hε.isSymm 0 _).mpr hred,
    (isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_isSymm
      hN hA hε.isSymm 0 _).mpr hred,
    hR_red, by rw [kuramotoOrderParam_broadcastFinMul (by omega), hR_red]⟩

/-- Three-layer 100-node circulant-ring phase-synchronization benchmark ($M = 3, N = 100, K = 10$)
with positive all-to-all inter-layer coupling `ε_val > 0`: each intra-layer circulant ring is
20-regular and undirected connected, and every synchronized phase state `fun _ ↦ c` together with
its 300-node broadcasts on `Fin 3 × Fin 100` and `Fin (3 * 100)` is a linearly stable zero-frequency
Kuramoto equilibrium with Kuramoto order parameter `1`. -/
theorem three_layer_circulantRingAdj_synchronization {ε_val : ℝ} (hε : 0 < ε_val) (c : ℝ) :
    let A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ circulantRingAdj 100 10
    let ε : Matrix (Fin 3) (Fin 3) ℝ := ε_val • allToAllAdj 3
    IsRowRegularWith (circulantRingAdj 100 10) 20 ∧
      (∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 3 ↦ c) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 3 ↦ c)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ c)) ∧
      kuramotoOrderParam 3 (fun _ : Fin 3 ↦ c) = 1 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 3 ↦ c)) = 1 := by
  intro A_intra ε
  have hreg : IsRowRegularWith (circulantRingAdj 100 10) 20 := by
    convert isRowRegularWith_circulantRingAdj (N := 100) (K := 10) (by omega) using 1
    norm_num
  have hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  have hε_conn : IsUndirectedConnectedWeighted ε :=
    (isUndirectedConnectedWeighted_allToAllAdj (by omega)).smul hε
  obtain ⟨h1, h2, h3, h4, h5⟩ := isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer
    (by omega) (by omega) hA hε_conn c
  exact ⟨hreg, hA, h1, h2, h3, h4, h5⟩

/-- Trajectory broadcasting and order-parameter invariance on the 3-layer 100-node circulant-ring
all-to-all multilayer network ($M = 3, N = 100, K = 10$). -/
theorem broadcastFinMul_three_layer_circulantRingAdj_orderParam
    (ε_val ω : ℝ) {θbar : ℝ → Fin 3 → ℝ}
    (hsol : IsHomKuramotoSol ω
      (reducedMeanFieldMatrix 100 (ε_val • allToAllAdj 3)) θbar) :
    IsHomKuramotoSol ω
        ((meanFieldMultilayerMatrix
          (fun _ : Fin 3 ↦ circulantRingAdj 100 10)
          (ε_val • allToAllAdj 3)).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 100) (θbar t)) ∧
      ∀ t : ℝ, kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (θbar t)) =
        kuramotoOrderParam 3 (θbar t) :=
  hsol.broadcastFinMul_meanFieldMultilayerMatrix_orderParam (by omega) _

/-! ### 4. Unstable `p = 1` Twisted State on 3-Layer All-to-All Networks -/

/-- On a scaled nearest-neighbor cycle `r • cycleGraphAdj M` ($3 \le M$), `kuramotoJacobian` at
`twistedState M p` equals `-(r * cos(2π p / M)) • (cycleGraphAdj M).outLaplacian`. -/
theorem kuramotoJacobian_twistedState_smul_cycleGraphAdj {M : ℕ} (hM : 3 ≤ M) (p : ℤ) (r : ℝ) :
    kuramotoJacobian (r • cycleGraphAdj M) (twistedState M p) =
      -(r * Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ))) • (cycleGraphAdj M).outLaplacian := by
  rw [← jacobian_twistedState_smul_cycleGraphAdj hM p r]
  ext i j
  simp [kuramotoJacobian_apply, kuramotoLambda_apply]

/-- On 3-layer all-to-all inter-layer coupling `ε_val • allToAllAdj 3`, the reduced Kuramoto
Jacobian at `twistedState 3 1` equals
`(((N : ℝ) * ε_val) / 2) • (allToAllAdj 3).outLaplacian`. -/
theorem kuramotoJacobian_twistedState_three_one_allToAllAdj (N : ℕ) (ε_val : ℝ) :
    kuramotoJacobian (reducedMeanFieldMatrix N (ε_val • allToAllAdj 3)) (twistedState 3 1) =
      (((N : ℝ) * ε_val) / 2) • (allToAllAdj 3).outLaplacian := by
  rw [reducedMeanFieldMatrix_smul_allToAllAdj, ← cycleGraphAdj_three_eq_allToAllAdj,
    kuramotoJacobian_twistedState_smul_cycleGraphAdj (by omega) 1 ((N : ℝ) * ε_val),
    Int.cast_one, Nat.cast_ofNat, cos_two_pi_mul_one_div_three,
    cycleGraphAdj_three_eq_allToAllAdj]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- On any 3-layer mean-field network with $1 \le N$, positive all-to-all inter-layer coupling
`ε_val > 0`, and undirected connected intra-layer topologies `A_intra`, the $p = 1$ twisted state
`twistedState 3 1` and its multilayer broadcasts are zero-order-parameter Kuramoto equilibria that
possess the strictly positive Jacobian eigenvalue $\frac{3}{2} N \varepsilon_{\mathrm{val}}$ and are
therefore linearly unstable on the reduced network, on `Fin 3 × Fin N`, and on `Fin (3 * N)`. -/
theorem unstable_twistedState_threeLayer_allToAll_meanFieldMultilayer
    {N : ℕ} (hN : 1 ≤ N) {ε_val : ℝ} (hε : 0 < ε_val)
    {A_intra : Fin 3 → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) :
    let ε : Matrix (Fin 3) (Fin 3) ℝ := ε_val • allToAllAdj 3
    IsKuramotoEquilibrium 0 (reducedMeanFieldMatrix N ε) (twistedState 3 1) ∧
      IsKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
      IsKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := N) (twistedState 3 1)) ∧
      kuramotoOrderParam 3 (twistedState 3 1) = 0 ∧
      kuramotoOrderParam (3 * N) (broadcastFinMul (N := N) (twistedState 3 1)) = 0 ∧
      ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ) ∈
        complexSpectrum (kuramotoJacobian (reducedMeanFieldMatrix N ε) (twistedState 3 1)) ∧
      ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ) ∈
        complexSpectrum (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
          (broadcastProd (twistedState 3 1))) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix N ε) (twistedState 3 1) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := N) (twistedState 3 1)) := by
  intro ε
  have heq_red :
      IsKuramotoEquilibrium 0 (reducedMeanFieldMatrix N ε) (twistedState 3 1) := by
    rw [reducedMeanFieldMatrix_smul_allToAllAdj, ← cycleGraphAdj_three_eq_allToAllAdj]
    exact isKuramotoEquilibrium_twistedState_smul_cycleGraphAdj (by omega) 1 ((N : ℝ) * ε_val)
  have heig_red : ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ) ∈
      complexSpectrum (kuramotoJacobian (reducedMeanFieldMatrix N ε) (twistedState 3 1)) := by
    rw [kuramotoJacobian_twistedState_three_one_allToAllAdj]
    convert three_mul_div_two_mem_complexSpectrum_allToAllAdj_three ((N : ℝ) * ε_val) using 1
    push_cast; ring
  have heig_prod : ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ) ∈
      complexSpectrum (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd (twistedState 3 1))) := by
    rw [complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd hN hA]
    exact Or.inr heig_red
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hval_pos : (0 : ℝ) < (3 / 2 : ℝ) * (N : ℝ) * ε_val := by positivity
  have hne_zero : ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ) ≠ 0 := by exact_mod_cast hval_pos.ne'
  have hre_nonneg : 0 ≤ ((3 / 2 : ℝ) * (N : ℝ) * ε_val : ℂ).re := by simpa using hval_pos.le
  have hnot_red : ¬ IsLinearlyStableKuramotoEquilibrium 0
      (reducedMeanFieldMatrix N ε) (twistedState 3 1) :=
    fun h ↦ not_isTransverselyStable_of_nonneg_re heig_red hne_zero hre_nonneg
      h.isTransverselyStable
  have hnot_prod : ¬ IsLinearlyStableKuramotoEquilibrium 0
      (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) :=
    fun h ↦ not_isTransverselyStable_of_nonneg_re heig_prod hne_zero hre_nonneg
      h.isTransverselyStable
  exact ⟨heq_red, heq_red.broadcastProd_meanFieldMultilayerMatrix A_intra,
    heq_red.broadcastFinMul_meanFieldMultilayerMatrix A_intra,
    kuramotoOrderParam_twistedState_of_not_dvd (by omega),
    kuramotoOrderParam_broadcastFinMul_twistedState_of_not_dvd (by omega) (by omega),
    heig_red, heig_prod, hnot_red, hnot_prod,
    fun h ↦ hnot_red (h.of_broadcastFinMul_meanField hN hA)⟩

/-- Three-layer 100-node circulant-ring benchmark ($M = 3, N = 100, K = 10$) for the unstable
$p = 1$ twisted state under positive all-to-all inter-layer coupling `ε_val > 0`. -/
theorem unstable_twistedState_three_layer_circulantRingAdj {ε_val : ℝ} (hε : 0 < ε_val) :
    let A_intra : Fin 3 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ circulantRingAdj 100 10
    let ε : Matrix (Fin 3) (Fin 3) ℝ := ε_val • allToAllAdj 3
    let J_red := kuramotoJacobian (reducedMeanFieldMatrix 100 ε) (twistedState 3 1)
    let J_mult := kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε)
      (broadcastProd (twistedState 3 1))
    IsKuramotoEquilibrium 0 (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
      IsKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 3 1)) ∧
      kuramotoOrderParam 3 (twistedState 3 1) = 0 ∧
      kuramotoOrderParam (3 * 100) (broadcastFinMul (N := 100) (twistedState 3 1)) = 0 ∧
      ((3 / 2 : ℝ) * (100 : ℝ) * ε_val : ℂ) ∈ complexSpectrum J_red ∧
      ((3 / 2 : ℝ) * (100 : ℝ) * ε_val : ℂ) ∈ complexSpectrum J_mult ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 ε) (twistedState 3 1) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 3 1)) ∧
      ¬ IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 3 1)) := by
  intro A_intra ε J_red J_mult
  have hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    unstable_twistedState_threeLayer_allToAll_meanFieldMultilayer (N := 100) (by omega) hε hA
  exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ### 5. Higher Number of Layers: Coupling Time-Rescaling and Stable Ring Twisted States -/

/-- All-to-all inter-layer coupling time-rescaling on $M$ layers of $N \ge 1$ oscillators with
arbitrary intra-layer matrices `A_intra`: if `θbar` solves the zero-frequency reduced Kuramoto ODE
at nonzero coupling `ε₁ ≠ 0` with `θbar 0 = θ₀`, then `ψ(t) = θbar((ε₂ / ε₁) t)` solves the reduced
ODE at coupling `ε₂` with `ψ 0 = θ₀`, and its broadcasts solve both `Fin M × Fin N` and flattened
`Fin (M * N)` multilayer ODEs with identical Kuramoto order parameter at all times. -/
theorem coupling_time_scale_allToAll_meanFieldMultilayer
    {M N : ℕ} (hN : 1 ≤ N) (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ)
    {ε₁ : ℝ} (hε₁ : ε₁ ≠ 0) (ε₂ : ℝ) {θbar : ℝ → Fin M → ℝ} {θ₀ : Fin M → ℝ}
    (hsol : IsHomKuramotoSol 0
      (reducedMeanFieldMatrix N (ε₁ • allToAllAdj M)) θbar)
    (hinit : θbar 0 = θ₀) :
    let ψ : ℝ → Fin M → ℝ := fun t ↦ θbar ((ε₂ / ε₁) * t)
    IsHomKuramotoSol 0 (reducedMeanFieldMatrix N (ε₂ • allToAllAdj M)) ψ ∧
      ψ 0 = θ₀ ∧
      IsHomKuramotoSol 0
        (meanFieldMultilayerMatrix A_intra (ε₂ • allToAllAdj M))
        (fun t ↦ broadcastProd (ψ t)) ∧
      IsHomKuramotoSol 0
        ((meanFieldMultilayerMatrix A_intra (ε₂ • allToAllAdj M)).reindex
          finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := N) (ψ t)) ∧
      (fun t ↦ broadcastFinMul (N := N) (ψ t)) 0 = broadcastFinMul (N := N) θ₀ ∧
      ∀ t : ℝ, kuramotoOrderParam (M * N) (broadcastFinMul (N := N) (ψ t)) =
        kuramotoOrderParam M (ψ t) := by
  intro ψ
  rw [reducedMeanFieldMatrix_smul] at hsol
  obtain ⟨hψ_smul, hψ0⟩ := hsol.coupling_time_scale hε₁ ε₂ hinit
  have hψ_red : IsHomKuramotoSol 0
      (reducedMeanFieldMatrix N (ε₂ • allToAllAdj M)) ψ := by
    rwa [reducedMeanFieldMatrix_smul]
  obtain ⟨hψ_fin, hψ_ord⟩ :=
    hψ_red.broadcastFinMul_meanFieldMultilayerMatrix_orderParam hN A_intra
  exact ⟨hψ_red, hψ0, hψ_red.broadcastProd_meanFieldMultilayerMatrix A_intra, hψ_fin,
    congrArg (broadcastFinMul (N := N)) hψ0, hψ_ord⟩

/-- Fifty-layer 100-node all-to-all synchronization benchmark ($M = 50, N = 100$): the reduced
complete graph is 49-regular, and for any `ε_val > 0`, any undirected connected 100-node
intra-layer family `A_intra`, and any phase `c`, the synchronized equilibrium `fun _ ↦ c` and its
5000-node broadcasts on `Fin 50 × Fin 100` and `Fin (50 * 100)` are linearly stable zero-frequency
Kuramoto equilibria with Kuramoto order parameter `1`. -/
theorem fifty_layer_allToAllAdj_synchronization {ε_val : ℝ} (hε : 0 < ε_val)
    {A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ}
    (hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l)) (c : ℝ) :
    let ε : Matrix (Fin 50) (Fin 50) ℝ := ε_val • allToAllAdj 50
    IsRowRegularWith (allToAllAdj 50) 49 ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 ε) (fun _ : Fin 50 ↦ c) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (fun _ : Fin 50 ↦ c)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ c)) ∧
      kuramotoOrderParam 50 (fun _ : Fin 50 ↦ c) = 1 ∧
      kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (fun _ : Fin 50 ↦ c)) = 1 := by
  intro ε
  have hreg : IsRowRegularWith (allToAllAdj 50) 49 := by
    convert isRowRegularWith_allToAllAdj (M := 50) (by omega) using 1
    norm_num
  have hε_conn : IsUndirectedConnectedWeighted ε :=
    (isUndirectedConnectedWeighted_allToAllAdj (by omega)).smul hε
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    isLinearlyStableKuramotoEquilibrium_const_meanFieldMultilayer
      (by omega) (by omega) hA hε_conn c
  exact ⟨hreg, h1, h2, h3, h4, h5⟩

/-- Fifty-layer 100-node all-to-all coupling time-rescaling benchmark ($M = 50, N = 100$): for any
intra-layer family `A_intra`, rescaling nonzero inter-layer coupling `ε₁ ≠ 0` to `ε₂` rescales
reduced and 5000-node broadcasted trajectories by `ε₂ / ε₁` while preserving initial conditions and
Kuramoto order-parameter equality at all times. -/
theorem coupling_time_scale_fifty_layer_allToAllAdj
    (A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ)
    {ε₁ : ℝ} (hε₁ : ε₁ ≠ 0) (ε₂ : ℝ) {θbar : ℝ → Fin 50 → ℝ} {θ₀ : Fin 50 → ℝ}
    (hsol : IsHomKuramotoSol 0
      (reducedMeanFieldMatrix 100 (ε₁ • allToAllAdj 50)) θbar)
    (hinit : θbar 0 = θ₀) :
    let ψ : ℝ → Fin 50 → ℝ := fun t ↦ θbar ((ε₂ / ε₁) * t)
    IsHomKuramotoSol 0 (reducedMeanFieldMatrix 100 (ε₂ • allToAllAdj 50)) ψ ∧
      ψ 0 = θ₀ ∧
      IsHomKuramotoSol 0
        ((meanFieldMultilayerMatrix A_intra
          (ε₂ • allToAllAdj 50)).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 100) (ψ t)) ∧
      (fun t ↦ broadcastFinMul (N := 100) (ψ t)) 0 = broadcastFinMul (N := 100) θ₀ ∧
      ∀ t : ℝ, kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (ψ t)) =
        kuramotoOrderParam 50 (ψ t) := by
  intro ψ
  obtain ⟨h1, h2, _, h4, h5, h6⟩ :=
    coupling_time_scale_allToAll_meanFieldMultilayer (by omega) A_intra hε₁ ε₂ hsol hinit
  exact ⟨h1, h2, h4, h5, h6⟩

/-- On any $M$-layer nearest-neighbor ring multilayer network with $5 \le M$, $1 \le N$, positive
inter-layer coupling `ε_val > 0`, and arbitrary undirected connected intra-layer topologies
`A_intra`, the inter-layer cycle graph is 2-regular and the $p = 1$ twisted state `twistedState M 1`
and its broadcasts on `Fin M × Fin N` and `Fin (M * N)` are linearly stable zero-frequency Kuramoto
equilibria with Kuramoto order parameter `0`. -/
theorem isLinearlyStableKuramotoEquilibrium_twistedState_ring_meanFieldMultilayer
    {M N : ℕ} (hM : 5 ≤ M) (hN : 1 ≤ N) {ε_val : ℝ} (hε : 0 < ε_val)
    {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l)) :
    let ε : Matrix (Fin M) (Fin M) ℝ := ε_val • cycleGraphAdj M
    IsRowRegularWith (cycleGraphAdj M) 2 ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix N ε) (twistedState M 1) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState M 1)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := N) (twistedState M 1)) ∧
      kuramotoOrderParam M (twistedState M 1) = 0 ∧
      kuramotoOrderParam (M * N) (broadcastFinMul (N := N) (twistedState M 1)) = 0 := by
  intro ε
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have : NeZero M := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hred : IsLinearlyStableKuramotoEquilibrium 0
      (reducedMeanFieldMatrix N ε) (twistedState M 1) := by
    rw [isLinearlyStableKuramotoEquilibrium_iff, reducedMeanFieldMatrix_smul_cycleGraphAdj]
    refine ⟨isKuramotoEquilibrium_twistedState_smul_cycleGraphAdj (by omega) 1 ((N : ℝ) * ε_val),
      ?_⟩
    rw [kuramotoJacobian_twistedState_smul_cycleGraphAdj (by omega) 1 ((N : ℝ) * ε_val),
      Int.cast_one]
    exact isTransverselyStable_neg_mul_cos_smul_outLaplacian_cycleGraphAdj hM (mul_pos hN_pos hε)
  have hε_symm : ε.IsSymm := (isSymm_cycleGraphAdj M).smul ε_val
  have hnot_dvd : ¬ ((M : ℤ) ∣ 1) := fun hdvd ↦ by
    have := Int.le_of_dvd zero_lt_one hdvd; omega
  exact ⟨isRowRegularWith_cycleGraphAdj (by omega), hred,
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
      hN hA hε_symm 0 _).mpr hred,
    (isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_isSymm
      hN hA hε_symm 0 _).mpr hred,
    kuramotoOrderParam_twistedState_of_not_dvd hnot_dvd,
    kuramotoOrderParam_broadcastFinMul_twistedState_of_not_dvd (by omega) hnot_dvd⟩

/-- Fifty-layer 100-node nearest-neighbor ring benchmark ($M = 50, N = 100$): for any `ε_val > 0`
and any undirected connected 100-node intra-layer family `A_intra`, the reduced ring graph is
2-regular and the $p = 1$ twisted state `twistedState 50 1` together with its 5000-node broadcasts
on `Fin 50 × Fin 100` and `Fin (50 * 100)` are linearly stable zero-frequency Kuramoto equilibria
with Kuramoto order parameter `0`. -/
theorem stable_twistedState_fifty_layer_cycleGraphAdj {ε_val : ℝ} (hε : 0 < ε_val)
    {A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ}
    (hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l)) :
    let ε : Matrix (Fin 50) (Fin 50) ℝ := ε_val • cycleGraphAdj 50
    IsRowRegularWith (cycleGraphAdj 50) 2 ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 ε) (twistedState 50 1) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd (twistedState 50 1)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 50 1)) ∧
      kuramotoOrderParam 50 (twistedState 50 1) = 0 ∧
      kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (twistedState 50 1)) = 0 :=
  isLinearlyStableKuramotoEquilibrium_twistedState_ring_meanFieldMultilayer
    (M := 50) (N := 100) (by omega) (by omega) hε hA

/-- Trajectory broadcasting and order-parameter invariance on the 50-layer 100-node nearest-neighbor
ring multilayer network ($M = 50, N = 100$) for arbitrary intra-layer matrices `A_intra`. -/
theorem broadcastFinMul_fifty_layer_cycleGraphAdj_orderParam
    (A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ) (ε_val ω : ℝ)
    {θbar : ℝ → Fin 50 → ℝ}
    (hsol : IsHomKuramotoSol ω
      (reducedMeanFieldMatrix 100 (ε_val • cycleGraphAdj 50)) θbar) :
    IsHomKuramotoSol ω
        ((meanFieldMultilayerMatrix A_intra
          (ε_val • cycleGraphAdj 50)).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 100) (θbar t)) ∧
      ∀ t : ℝ, kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (θbar t)) =
        kuramotoOrderParam 50 (θbar t) :=
  hsol.broadcastFinMul_meanFieldMultilayerMatrix_orderParam (by omega) A_intra

/-- Concrete non-vacuity inhabitation witness on $M = 50$ layers of $N = 100$ oscillators
(`A_intra := fun _ ↦ circulantRingAdj 100 10`, `ε_val := 1`) verifying joint satisfiability of
all hypotheses and conclusions of `stable_twistedState_fifty_layer_cycleGraphAdj`. -/
theorem exists_fifty_layer_cycleGraphAdj_stable_twistedState_witness :
    ∃ (A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ) (ε_val : ℝ),
      0 < ε_val ∧
      (∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l)) ∧
      IsRowRegularWith (cycleGraphAdj 50) 2 ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (reducedMeanFieldMatrix 100 (ε_val • cycleGraphAdj 50))
        (twistedState 50 1) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra (ε_val • cycleGraphAdj 50))
        (broadcastProd (twistedState 50 1)) ∧
      IsLinearlyStableKuramotoEquilibrium 0
        ((meanFieldMultilayerMatrix A_intra (ε_val • cycleGraphAdj 50)).reindex
          finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul (N := 100) (twistedState 50 1)) ∧
      kuramotoOrderParam 50 (twistedState 50 1) = 0 ∧
      kuramotoOrderParam (50 * 100) (broadcastFinMul (N := 100) (twistedState 50 1)) = 0 := by
  let A_intra : Fin 50 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ circulantRingAdj 100 10
  have hA : ∀ l : Fin 50, IsUndirectedConnectedWeighted (A_intra l) :=
    fun _ ↦ isUndirectedConnectedWeighted_circulantRingAdj (by omega) (by omega)
  obtain ⟨hreg, hred, hprod, hfin, hR1, hR2⟩ :=
    stable_twistedState_fifty_layer_cycleGraphAdj (ε_val := 1) one_pos hA
  exact ⟨A_intra, 1, one_pos, hA, hreg, hred, hprod, hfin, hR1, hR2⟩

end Papers.arxiv_2209_05970
