module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Papers.arxiv_2208_09995.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2208_09995.DigraphLaplacian
import Papers.arxiv_2208_09995.FreqSubspace
import Papers.arxiv_2208_09995.KuramotoFlow
import Papers.arxiv_2208_09995.LimitSets

/-!
# Necessary and Sufficient Conditions for High-Dimensional Kuramoto Phase Synchronization

Main necessary and sufficient synchronization theorems, planar and classical Kuramoto corollaries,
compact trapping-set invariance, left-eigenvector Lyapunov analysis, and open-semisphere basin
characterization for high-dimensional nonidentical Kuramoto oscillators on strongly connected
weighted digraphs from Section 3 of Yushi Shi, Ting Li, and Jiandong Zhu, *A Necessary and
Sufficient Condition for Complete phase synchronization of high-dimensional nonidentical Kuramoto
oscillators* (`arXiv:2208.09995v1`), formalized under standard Lean axioms.

## Main declarations

* Necessary conditions:
  `Papers.arxiv_2208_09995.mem_freqSyncSubspace_of_sync_isODESolution`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_ne_bot_of_hasCompletePhaseSync`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_pos_of_hasCompletePhaseSync`,
  `Papers.arxiv_2208_09995.rank_pos_and_ne_bot_of_hasCompletePhaseSync`,
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot`,
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_of_exists_det_sub_ne_zero`,
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_fin_two_of_ne`,
  `Papers.arxiv_2208_09995.eq_of_isClassicalKuramotoSolution_of_circlePhaseVec_sync`,
  `Papers.arxiv_2208_09995.eq_of_isClassicalKuramotoSolution_of_hasCompletePhaseSync`.
* Trapping set and Lyapunov–LaSalle:
  `Papers.arxiv_2208_09995.kuramotoTrappingSet`,
  `Papers.arxiv_2208_09995.isCompact_kuramotoTrappingSet`,
  `Papers.arxiv_2208_09995.hasDerivAt_inner_kuramotoAugmented`,
  `Papers.arxiv_2208_09995.isPosInvariantSet_kuramotoTrappingSet`,
  `Papers.arxiv_2208_09995.kuramotoLyapunov`,
  `Papers.arxiv_2208_09995.contDiff_kuramotoLyapunov`,
  `Papers.arxiv_2208_09995.fderiv_kuramotoLyapunov_eq`,
  `Papers.arxiv_2208_09995.fderiv_kuramotoLyapunov_nonpos`,
  `Papers.arxiv_2208_09995.fderiv_kuramotoLyapunov_eq_zero_iff`,
  `Papers.arxiv_2208_09995.eq_and_mem_freqSyncSubspace_of_mem_largestInvariantSetIn`.
* Sufficient conditions and semisphere criterion:
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_pos_of_exists_inner_pos`,
  `Papers.arxiv_2208_09995.hasCompletePhaseSync_and_approaches_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.existsUnique_hasCompletePhaseSync_of_exists_inner_pos`,
  `Papers.arxiv_2208_09995.exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos`.

## Source correspondence

* Section 3 (`Shi_Zhu_820.tex`, lines 246–294, 320–323):
  `\label{thm1}` (`mem_freqSyncSubspace_of_sync_isODESolution`,
  `freqSyncSubspace_ne_bot_of_hasCompletePhaseSync`,
  `rank_freqSyncSubspace_pos_of_hasCompletePhaseSync`,
  `rank_pos_and_ne_bot_of_hasCompletePhaseSync`), `\label{cor1}`
  (`not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot`), `\label{cor2}`
  (`not_exists_hasCompletePhaseSync_of_exists_det_sub_ne_zero`), `\label{cor3}`
  (`not_exists_hasCompletePhaseSync_fin_two_of_ne`), `\label{rek1}`
  (`eq_of_isClassicalKuramotoSolution_of_circlePhaseVec_sync`,
  `eq_of_isClassicalKuramotoSolution_of_hasCompletePhaseSync`).
* Section 3 (lines 334–422): line 348 (`kuramotoTrappingSet`, `isCompact_kuramotoTrappingSet`),
  Eq. `\label{eqn010}` and lines 359–377 (`hasDerivAt_inner_kuramotoAugmented`,
  `isPosInvariantSet_kuramotoTrappingSet`), Eqs. `\label{eqna3}`–`\label{eqna6}` and lines 379–412
  (`kuramotoLyapunov`, `contDiff_kuramotoLyapunov`, `fderiv_kuramotoLyapunov_eq`,
  `fderiv_kuramotoLyapunov_nonpos`, `fderiv_kuramotoLyapunov_eq_zero_iff`,
  `eq_and_mem_freqSyncSubspace_of_mem_largestInvariantSetIn`), `\label{thm2}`
  (`rank_freqSyncSubspace_pos_of_exists_inner_pos`,
  `hasCompletePhaseSync_and_approaches_freqSyncSubspace`,
  `existsUnique_hasCompletePhaseSync_of_exists_inner_pos`), `\label{cor4}`
  (`exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology

/-! ### 1. Necessary Conditions for Complete Phase Synchronization -/

section NecessaryConditions

/-- Along any global unit-sphere trajectory `z` of `kuramotoSphereField Ω k A` whose oscillator
states coincide at every instant (`z t i = z t j` for all `t` and `i, j`), every state `z t i`
belongs to `freqSyncSubspace Ω`. -/
theorem mem_freqSyncSubspace_of_sync_isODESolution {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {z : ℝ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hz : IsODESolution univ (kuramotoSphereField Ω k A) z)
    (hnorm : ∀ t : ℝ, ∀ i : Fin m, ‖z t i‖ = 1) (hsync : ∀ t : ℝ, ∀ i j : Fin m, z t i = z t j)
    (t : ℝ) (i : Fin m) : z t i ∈ freqSyncSubspace Ω := by
  let η : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ z s i
  have hη_deriv : ∀ (j : Fin m) (s : ℝ), HasDerivAt η ((Ω j).toEuclideanLin (η s)) s := fun j s ↦ by
    have hdj := hasDerivAt_pi.mp (isODESolution_iff.mp hz s).2 j
    rw [show (fun u ↦ z u j) = η from funext fun u ↦ hsync u j i] at hdj
    refine hdj.congr_deriv ?_; rw [kuramotoSphereField_apply, hsync s j i]
    have hsum : ∑ a, A j a • (z s a - inner ℝ (η s) (z s a) • η s) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [hsync s a i, real_inner_self_eq_norm_sq, hnorm s i, one_pow, one_smul, sub_self,
          smul_zero]
    rw [hsum, smul_zero, add_zero]
  have hpow : ∀ (l : ℕ) (i₁ i₂ : Fin m) (s : ℝ),
      (Ω i₁ ^ l).toEuclideanLin (η s) = (Ω i₂ ^ l).toEuclideanLin (η s) := fun l ↦ by
    induction l with
    | zero => intro _ _ _; simp
    | succ d ih =>
      intro i₁ i₂ s
      have hstep : ∀ j : Fin m, HasDerivAt (fun u ↦ (Ω j ^ d).toEuclideanLin (η u))
          ((Ω j ^ (d + 1)).toEuclideanLin (η s)) s := fun j ↦
        ((Ω j ^ d).toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (hη_deriv j s)).congr_deriv
          (by rw [pow_succ, Matrix.toLpLin_mul_same, LinearMap.comp_apply]; rfl)
      have hd₁ := hstep i₁
      rw [show (fun u ↦ (Ω i₁ ^ d).toEuclideanLin (η u)) =
        fun u ↦ (Ω i₂ ^ d).toEuclideanLin (η u) from funext (ih i₁ i₂)] at hd₁
      exact hd₁.unique (hstep i₂)
  exact mem_freqSyncSubspace_iff.mpr fun l _ i₁ i₂ ↦ hpow l i₁ i₂ t

/-- **Necessary condition for complete phase synchronization (nontriviality form)**: if a nonempty
ensemble (`[NeZero m]`) of high-dimensional Kuramoto oscillators on the unit sphere admits a
solution exhibiting complete phase synchronization, then `freqSyncSubspace Ω ≠ ⊥`. -/
theorem freqSyncSubspace_ne_bot_of_hasCompletePhaseSync {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hr : IsKuramotoSphereSolution Ω k A r)
    (hsync : HasCompletePhaseSync r) : freqSyncSubspace Ω ≠ ⊥ := by
  have hx : IsForwardODESolution univ (kuramotoSphereField Ω k A) r :=
    isForwardODESolution_iff.mpr fun t ht ↦
      ⟨mem_univ _, (isKuramotoSphereSolution_iff.mp hr t ht).2⟩
  have hbdd : Bornology.IsBounded (r '' Ici 0) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, by
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
        ((isKuramotoSphereSolution_iff.mp hr t ht).1 i).le⟩
  obtain ⟨⟨η₀, hη₀⟩, _, hL_inv, _⟩ :=
    positiveLimitSet_compact_invariant_univ (locallyLipschitz_kuramotoSphereField Ω k A) hx hbdd
  have hL_prop : ∀ η ∈ positiveLimitSet r, (∀ i, ‖η i‖ = 1) ∧ (∀ i j, η i = η j) := fun η hη ↦ by
    obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_positiveLimitSet_iff.mp hη
    have hcoord : ∀ i, Tendsto (fun l ↦ r (τ l) i) atTop (𝓝 (η i)) :=
      fun i ↦ (tendsto_pi_nhds.mp hτ_lim) i
    refine ⟨fun i ↦ tendsto_nhds_unique (hcoord i).norm (tendsto_const_nhds.congr' <|
      (hτ_top.eventually_ge_atTop 0).mono fun l hl ↦
        ((isKuramotoSphereSolution_iff.mp hr (τ l) hl).1 i).symm), fun i j ↦ ?_⟩
    exact sub_eq_zero.mp <| tendsto_nhds_unique ((hcoord i).sub (hcoord j))
      ((hasCompletePhaseSync_iff.mp hsync i j).comp hτ_top)
  obtain ⟨z, _, hz⟩ := hL_inv.exists_solution hη₀
  have hz_mem : ∀ t : ℝ, z t ∈ positiveLimitSet r := fun t ↦ (isODESolution_iff.mp hz t).1
  have hz00_W : z 0 0 ∈ freqSyncSubspace Ω :=
    mem_freqSyncSubspace_of_sync_isODESolution (hz.mono (subset_univ _))
      (fun t i ↦ (hL_prop (z t) (hz_mem t)).1 i) (fun t i j ↦ (hL_prop (z t) (hz_mem t)).2 i j) 0 0
  have hz00_norm : ‖z 0 0‖ = 1 := (hL_prop (z 0) (hz_mem 0)).1 0
  have hz00_ne : z 0 0 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hz00_norm; exact zero_ne_one hz00_norm
  exact fun hbot ↦ hz00_ne ((Submodule.eq_bot_iff _).mp hbot _ hz00_W)

/-- **Necessary condition for complete phase synchronization (positive-rank form)**: if a nonempty
ensemble (`[NeZero m]`) of high-dimensional Kuramoto oscillators on the unit sphere admits a
solution achieving complete phase synchronization, then `0 < Module.rank ℝ (freqSyncSubspace Ω)`. -/
theorem rank_freqSyncSubspace_pos_of_hasCompletePhaseSync {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hr : IsKuramotoSphereSolution Ω k A r)
    (hsync : HasCompletePhaseSync r) : 0 < Module.rank ℝ (freqSyncSubspace Ω) :=
  (rank_freqSyncSubspace_pos_iff_ne_bot Ω).mpr
    (freqSyncSubspace_ne_bot_of_hasCompletePhaseSync hr hsync)

/-- **Necessary condition for complete phase synchronization**: if `[NeZero m]` and a unit-sphere
Kuramoto solution achieves complete phase synchronization, then
`0 < Module.rank ℝ (freqSyncSubspace Ω)` and `freqSyncSubspace Ω ≠ ⊥`. -/
theorem rank_pos_and_ne_bot_of_hasCompletePhaseSync {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hr : IsKuramotoSphereSolution Ω k A r)
    (hsync : HasCompletePhaseSync r) :
    0 < Module.rank ℝ (freqSyncSubspace Ω) ∧ freqSyncSubspace Ω ≠ ⊥ :=
  ⟨rank_freqSyncSubspace_pos_of_hasCompletePhaseSync hr hsync,
    freqSyncSubspace_ne_bot_of_hasCompletePhaseSync hr hsync⟩

/-- If `freqSyncSubspace Ω = ⊥` (`[NeZero m]`), no unit-sphere Kuramoto solution synchronizes. -/
theorem not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hW : freqSyncSubspace Ω = ⊥) :
    ¬ ∃ r, IsKuramotoSphereSolution Ω k A r ∧ HasCompletePhaseSync r :=
  fun ⟨_, hr, hsync⟩ ↦ freqSyncSubspace_ne_bot_of_hasCompletePhaseSync hr hsync hW

/-- If `det (Ω i - Ω j) ≠ 0` for some `i, j`, no unit-sphere Kuramoto solution synchronizes. -/
theorem not_exists_hasCompletePhaseSync_of_exists_det_sub_ne_zero {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hdet : ∃ i j : Fin m, (Ω i - Ω j).det ≠ 0) :
    ¬ ∃ r, IsKuramotoSphereSolution Ω k A r ∧ HasCompletePhaseSync r := by
  obtain ⟨i, j, hij⟩ := hdet; have : NeZero m := ⟨i.pos.ne'⟩
  refine not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot (Submodule.eq_bot_iff _ |>.mpr
    fun ξ hξ ↦ ?_)
  by_contra hξ_ne; have heq := toEuclideanLin_eq_of_mem_freqSyncSubspace hξ i j
  have hmul : (Ω i - Ω j) *ᵥ ξ.ofLp = 0 := by
    have hsub : ((Ω i - Ω j).toEuclideanLin ξ).ofLp = 0 := by
      rw [map_sub, LinearMap.sub_apply, heq, sub_self, WithLp.ofLp_zero]
    rw [Matrix.sub_mulVec]; simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using hsub
  exact hij (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨ξ.ofLp, fun h0 ↦ hξ_ne (WithLp.ofLp_injective 2 h0), hmul⟩)

/-- In dimension `n = 2`, if every `Ω i` is skew-symmetric and `∃ i j, Ω i ≠ Ω j`, no unit-sphere
Kuramoto solution can achieve complete phase synchronization. -/
theorem not_exists_hasCompletePhaseSync_fin_two_of_ne {m : ℕ}
    {Ω : Fin m → Matrix (Fin 2) (Fin 2) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hne : ∃ i j : Fin m, Ω i ≠ Ω j) :
    ¬ ∃ r, IsKuramotoSphereSolution Ω k A r ∧ HasCompletePhaseSync r := by
  obtain ⟨i, j, hij⟩ := hne; let M : Matrix (Fin 2) (Fin 2) ℝ := Ω i - Ω j
  have hM_eq : M = planarSkewMatrix (M 1 0) := eq_planarSkewMatrix_of_skewSymm
    (by dsimp [M]; rw [Matrix.transpose_sub, hΩ i, hΩ j, neg_sub_neg, neg_sub])
  have h0_eq : (0 : Matrix (Fin 2) (Fin 2) ℝ) = planarSkewMatrix 0 := by
    simpa using eq_planarSkewMatrix_of_skewSymm (by simp : (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -0)
  have hM10_ne : M 1 0 ≠ 0 := fun h0 ↦ hij <| sub_eq_zero.mp <| by
    change M = 0; rw [hM_eq, h0, ← h0_eq]
  exact not_exists_hasCompletePhaseSync_of_exists_det_sub_ne_zero
    ⟨i, j, by change M.det ≠ 0; rw [hM_eq, det_planarSkewMatrix]; exact pow_ne_zero 2 hM10_ne⟩

/-- If a classical Kuramoto phase trajectory `θ` achieves complete phase synchronization on the unit
circle (`HasCompletePhaseSync (fun t i ↦ circlePhaseVec (θ t i))`), then `∀ i j, ω i = ω j`. -/
theorem eq_of_isClassicalKuramotoSolution_of_circlePhaseVec_sync {m : ℕ}
    {ω : Fin m → ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ → Fin m → ℝ}
    (hθ : IsClassicalKuramotoSolution ω k A θ)
    (hsync : HasCompletePhaseSync (fun t i ↦ circlePhaseVec (θ t i))) :
    ∀ i j : Fin m, ω i = ω j := by
  have hr := (isClassicalKuramotoSolution_iff_isKuramotoSphereSolution
    fun t ht ↦ (isClassicalKuramotoSolution_iff.mp hθ t ht).differentiableWithinAt).mp hθ
  intro i j; by_contra hω_ne
  have hmat_ne : planarSkewMatrix (ω i) ≠ planarSkewMatrix (ω j) := fun hmat ↦ hω_ne <| by
    have h10 := congr_fun (congr_fun hmat 1) 0
    rw [planarSkewMatrix_def, planarSkewMatrix_def] at h10; simpa using h10
  exact not_exists_hasCompletePhaseSync_fin_two_of_ne
    (fun a ↦ transpose_planarSkewMatrix (ω a)) ⟨i, j, hmat_ne⟩ ⟨_, hr, hsync⟩

/-- If a classical Kuramoto phase trajectory `θ` achieves complete phase synchronization
(`HasCompletePhaseSync θ`), then all natural frequencies coincide (`∀ i j, ω i = ω j`). -/
theorem eq_of_isClassicalKuramotoSolution_of_hasCompletePhaseSync {m : ℕ}
    {ω : Fin m → ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ → Fin m → ℝ}
    (hθ : IsClassicalKuramotoSolution ω k A θ) (hsync : HasCompletePhaseSync θ) :
    ∀ i j : Fin m, ω i = ω j := by
  refine eq_of_isClassicalKuramotoSolution_of_circlePhaseVec_sync hθ
    (hasCompletePhaseSync_iff.mpr fun i j ↦ ?_)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_eq : ∀ t : ℝ, ‖circlePhaseVec (θ t i) - circlePhaseVec (θ t j)‖ =
      Real.sqrt (2 - 2 * Real.cos (θ t i - θ t j)) := fun t ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, circlePhaseVec_def, circlePhaseVec_def]; congr 1
    simp only [PiLp.sub_apply, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]; dsimp
    rw [Real.cos_sub]; linarith [Real.cos_sq_add_sin_sq (θ t i), Real.cos_sq_add_sin_sq (θ t j)]
  simp_rw [hnorm_eq]
  have hcos : Tendsto (fun t ↦ 2 - 2 * Real.cos (θ t i - θ t j)) atTop (𝓝 0) := by
    have h1 := Real.continuous_cos.continuousAt.tendsto.comp (hasCompletePhaseSync_iff.mp hsync i j)
    rw [Real.cos_zero] at h1
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (h1.const_mul (2 : ℝ))
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hcos

end NecessaryConditions

/-! ### 2. Compact Trapping Set, Left-Eigenvector Lyapunov Function, and LaSalle Invariance -/

section TrappingAndLyapunov

private lemma inner_toEuclideanLin_add_eq_zero_of_skewSymm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (M.toEuclideanLin v) + inner ℝ (M.toEuclideanLin u) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.toLin'_apply]
  have h1 : u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = (Mᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hM, Matrix.neg_mulVec, neg_dotProduct] at h1
  rw [dotProduct_comm (M *ᵥ v.ofLp) u.ofLp, dotProduct_comm v.ofLp (M *ᵥ u.ofLp)]; linarith

private lemma inner_kuramotoAugmented_eq {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i)
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hqW : q.2 ∈ freqSyncSubspace Ω) (i : Fin m) :
    inner ℝ q.2 ((kuramotoAugmentedField Ω k A q).1 i) +
      inner ℝ (kuramotoAugmentedField Ω k A q).2 (q.1 i) =
      k * ∑ j, A i j * (inner ℝ q.2 (q.1 j) - inner ℝ (q.1 i) (q.1 j) * inner ℝ q.2 (q.1 i)) := by
  rw [kuramotoAugmentedField_fst, kuramotoAugmentedField_snd, kuramotoSphereField_apply,
    toEuclideanLin_eq_of_mem_freqSyncSubspace hqW 0 i, inner_add_right]
  have hskew := inner_toEuclideanLin_add_eq_zero_of_skewSymm (hΩ i) q.2 (q.1 i)
  have hsum : inner ℝ q.2 (k • ∑ j, A i j • (q.1 j - inner ℝ (q.1 i) (q.1 j) • q.1 i)) =
      k * ∑ j, A i j * (inner ℝ q.2 (q.1 j) - inner ℝ (q.1 i) (q.1 j) * inner ℝ q.2 (q.1 i)) := by
    rw [inner_smul_right, inner_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, inner_sub_right, inner_smul_right]
  linarith

/-- Compact positively invariant trapping set `C_ε` for the augmented Kuramoto system: pairs
`(r, η)` with `‖r i‖ = 1`, `‖η‖ = 1`, `η ∈ freqSyncSubspace Ω`, and `ε ≤ ⟪η, r i⟫` for all `i`. -/
def kuramotoTrappingSet {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Set ((Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
  {q | (∀ i, ‖q.1 i‖ = 1) ∧ ‖q.2‖ = 1 ∧ q.2 ∈ freqSyncSubspace Ω ∧ ∀ i, ε ≤ inner ℝ q.2 (q.1 i)}
/-- Defining formula for `Papers.arxiv_2208_09995.kuramotoTrappingSet`. -/
theorem kuramotoTrappingSet_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    kuramotoTrappingSet Ω ε = {q | (∀ i, ‖q.1 i‖ = 1) ∧ ‖q.2‖ = 1 ∧ q.2 ∈ freqSyncSubspace Ω ∧
      ∀ i, ε ≤ inner ℝ q.2 (q.1 i)} := by rfl
@[simp, grind =]
theorem mem_kuramotoTrappingSet_iff {m n : ℕ} {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)} :
    q ∈ kuramotoTrappingSet Ω ε ↔ (∀ i, ‖q.1 i‖ = 1) ∧ ‖q.2‖ = 1 ∧ q.2 ∈ freqSyncSubspace Ω ∧
      ∀ i, ε ≤ inner ℝ q.2 (q.1 i) := by rfl

/-- For every `Ω` and `ε : ℝ`, `kuramotoTrappingSet Ω ε` is compact. -/
theorem isCompact_kuramotoTrappingSet {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    IsCompact (kuramotoTrappingSet Ω ε) := by
  let K : Set ((Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    (Set.pi univ fun _ : Fin m ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hW : IsClosed (Prod.snd ⁻¹' (freqSyncSubspace Ω : Set (EuclideanSpace ℝ (Fin n))) :
      Set ((Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))) :=
    (Submodule.isClosed_of_finiteDimensional (freqSyncSubspace Ω)).preimage continuous_snd
  have hI : IsClosed (⋂ i : Fin m,
      {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
        ε ≤ inner ℝ q.2 (q.1 i)}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_snd.inner ((continuous_apply i).comp continuous_fst))
  have heq : kuramotoTrappingSet Ω ε =
      K ∩ ((Prod.snd ⁻¹' (freqSyncSubspace Ω : Set (EuclideanSpace ℝ (Fin n)))) ∩
        ⋂ i : Fin m, {q | ε ≤ inner ℝ q.2 (q.1 i)}) := by
    ext q; simp only [mem_kuramotoTrappingSet_iff, K, mem_inter_iff, mem_prod, mem_univ_pi,
      Metric.mem_sphere, dist_zero_right, mem_preimage, SetLike.mem_coe, mem_iInter,
      Set.mem_ofPred_eq]; tauto
  refine hK.of_isClosed_subset (heq ▸ hK.isClosed.inter (hW.inter hI)) fun q hq ↦ ?_
  obtain ⟨hr, hη, _, _⟩ := mem_kuramotoTrappingSet_iff.mp hq
  exact ⟨fun i _ ↦ by simpa using hr i, by simpa using hη⟩

/-- Time derivative of `t ↦ ⟪η(t), r_i(t)⟫` along any global solution `p = (r, η)` of
`kuramotoAugmentedField Ω k A` with `(p t).2 ∈ freqSyncSubspace Ω` and skew-symmetric `Ω`. -/
theorem hasDerivAt_inner_kuramotoAugmented {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : ℝ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hp : IsODESolution univ (kuramotoAugmentedField Ω k A) p)
    (hqW : ∀ t : ℝ, (p t).2 ∈ freqSyncSubspace Ω) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s ↦ inner ℝ (p s).2 ((p s).1 i)) (k * ∑ j, A i j *
      (inner ℝ (p t).2 ((p t).1 j) - inner ℝ ((p t).1 i) ((p t).1 j) * inner ℝ (p t).2 ((p t).1 i)))
      t := by
  have hpt := (isODESolution_iff.mp hp t).2
  have hη : HasDerivAt (fun s ↦ (p s).2) (kuramotoAugmentedField Ω k A (p t)).2 t := hpt.snd
  exact (hη.inner ℝ (hasDerivAt_pi.mp hpt.fst i)).congr_deriv <| by
    rw [← inner_kuramotoAugmented_eq hΩ (hqW t) i, add_comm]

/-- **Positive invariance of `kuramotoTrappingSet Ω ε`**: for `[NeZero m]`, `0 ≤ k`, skew-symmetric
`Ω i`, nonnegative `A`, and `0 < ε`, `kuramotoTrappingSet Ω ε` is positively invariant. -/
theorem isPosInvariantSet_kuramotoTrappingSet {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hk : 0 ≤ k) (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix) (hε : 0 < ε) :
    IsPosInvariantSet univ (kuramotoAugmentedField Ω k A) (kuramotoTrappingSet Ω ε) := by
  rw [isPosInvariantSet_iff_exists_of_locallyLipschitzOn
    (locallyLipschitz_kuramotoAugmentedField Ω k A).locallyLipschitzOn]
  refine ⟨subset_univ _, fun q₀ hq₀ ↦ ?_⟩
  obtain ⟨hr₀, hη₀_norm, hη₀_W, hε₀⟩ := mem_kuramotoTrappingSet_iff.mp hq₀
  obtain ⟨p, hp0, hp_sol, hp_inv, _, _⟩ :=
    existsUnique_isODESolution_kuramotoAugmentedField k A hΩ hr₀ hη₀_norm hη₀_W
  let g : Fin m → ℝ → ℝ := fun i s ↦ inner ℝ (p s).2 ((p s).1 i)
  let g' : Fin m → ℝ → ℝ := fun i s ↦
    k * ∑ j, A i j * (g j s - inner ℝ ((p s).1 i) ((p s).1 j) * g i s)
  let gmin : ℝ → ℝ := fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ g i s)
  have hg_deriv : ∀ (i : Fin m) (s : ℝ), HasDerivAt (g i) (g' i s) s :=
    fun i s ↦ hasDerivAt_inner_kuramotoAugmented hΩ hp_sol (fun u ↦ (hp_inv u).2.2) i s
  have hg_cont : ∀ i : Fin m, Continuous (g i) :=
    fun i ↦ Differentiable.continuous fun s ↦ (hg_deriv i s).differentiableAt
  have hgmin_cont : Continuous gmin := by
    suffices ∀ (S : Finset (Fin m)) (hne : S.Nonempty),
        Continuous (fun s ↦ S.inf' hne fun i ↦ g i s) from this Finset.univ Finset.univ_nonempty
    intro S hne; induction hne using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hg_cont a
    | cons a T ha hT ih =>
      rw [show (fun s ↦ (Finset.cons a T ha).inf' (Finset.cons_nonempty ha) fun i ↦ g i s) =
        fun s ↦ min (g a s) (T.inf' hT fun i ↦ g i s) from funext fun s ↦ Finset.inf'_cons hT _]
      exact (hg_cont a).min ih
  have hact_nonneg : ∀ (s : ℝ) (i : Fin m), 0 ≤ gmin s → g i s = gmin s → 0 ≤ g' i s :=
    fun s i hs_nn hi_eq ↦ mul_nonneg hk <| Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hA.apply_nonneg i j) <| by
        have hcs : inner ℝ ((p s).1 i) ((p s).1 j) ≤ 1 :=
          (real_inner_le_norm _ _).trans_eq (by rw [(hp_inv s).1 i, (hp_inv s).1 j, mul_one])
        have hhi_nn : 0 ≤ g i s := hi_eq ▸ hs_nn
        have hgj_ge : g i s ≤ g j s := hi_eq ▸ Finset.inf'_le (fun a ↦ g a s) (Finset.mem_univ j)
        nlinarith
  have hgmin0 : ε ≤ gmin 0 :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by simpa only [g, hp0] using hε₀ i
  have hgmin_pos : ∀ t ≥ 0, 0 < gmin t := fun t₁ ht₁ ↦ by
    by_contra hnot_pos; push Not at hnot_pos
    obtain ⟨tstar, ⟨⟨htstar0, htstar1⟩, htstar_le⟩, htstar_min⟩ :=
      (isCompact_Icc.inter_right (isClosed_le hgmin_cont continuous_const)).exists_isLeast
        ⟨t₁, ⟨ht₁, le_rfl⟩, hnot_pos⟩
    have htstar_le' : gmin tstar ≤ 0 := htstar_le
    have hmono_star : MonotoneOn gmin (Icc 0 tstar) :=
      monotoneOn_finset_inf'_Icc_of_active_deriv_nonneg Finset.univ_nonempty
        (fun i _ ↦ (hg_cont i).continuousOn) (fun s _ i _ ↦ (hg_deriv i s).hasDerivWithinAt)
        fun s hs i _ hi_eq ↦ hact_nonneg s i (by
          by_contra hs_lt; push Not at hs_lt
          exact hs.2.not_ge (htstar_min ⟨⟨hs.1, hs.2.le.trans htstar1⟩, hs_lt.le⟩)) hi_eq
    linarith [hmono_star ⟨le_rfl, htstar0⟩ ⟨htstar0, le_rfl⟩ htstar0]
  have hmono : MonotoneOn gmin (Ici 0) :=
    monotoneOn_finset_inf'_of_active_deriv_nonneg Finset.univ_nonempty
      (fun i _ ↦ (hg_cont i).continuousOn) (fun s _ i _ ↦ (hg_deriv i s).hasDerivWithinAt)
      fun s (hs : 0 ≤ s) i _ hi_eq ↦ hact_nonneg s i (hgmin_pos s hs).le hi_eq
  refine ⟨p, hp0, isForwardODESolution_iff.mpr fun t ht ↦ ⟨mem_kuramotoTrappingSet_iff.mpr
    ⟨(hp_inv t).1, (hp_inv t).2.1, (hp_inv t).2.2, fun i ↦
      (hgmin0.trans (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)).trans
        (Finset.inf'_le (fun a ↦ g a t) (Finset.mem_univ i))⟩,
    (isODESolution_iff.mp hp_sol t).2.hasDerivWithinAt⟩⟩

/-- Linear-inner-product Lyapunov function `V(r, η) = -∑_i β_i ⟪η, r_i⟫` weighted by `β`. -/
noncomputable def kuramotoLyapunov {m n : ℕ} (β : Fin m → ℝ)
    (q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i, β i * inner ℝ q.2 (q.1 i)
/-- Defining formula for `Papers.arxiv_2208_09995.kuramotoLyapunov`. -/
theorem kuramotoLyapunov_def {m n : ℕ} (β : Fin m → ℝ)
    (q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    kuramotoLyapunov β q = -∑ i, β i * inner ℝ q.2 (q.1 i) := by rfl
@[simp, grind =]
theorem kuramotoLyapunov_apply {m n : ℕ} (β : Fin m → ℝ)
    (q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    kuramotoLyapunov β q = -∑ i, β i * inner ℝ q.2 (q.1 i) := by rfl

/-- `kuramotoLyapunov β` is smooth (`ContDiff ℝ ⊤`) on the augmented state space. -/
theorem contDiff_kuramotoLyapunov {m : ℕ} (n : ℕ) (β : Fin m → ℝ) :
    ContDiff ℝ ⊤ (kuramotoLyapunov (n := n) β) := by
  rw [show kuramotoLyapunov (n := n) β = _ from funext (kuramotoLyapunov_def β)]
  exact (ContDiff.sum fun i _ ↦ contDiff_const.mul
    (contDiff_snd.inner ℝ ((contDiff_apply ℝ _ i).comp contDiff_fst))).neg

private lemma fderiv_kuramotoLyapunov_apply {m n : ℕ} (β : Fin m → ℝ)
    (q v : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (kuramotoLyapunov β) q v =
      -∑ i, β i * (inner ℝ q.2 (v.1 i) + inner ℝ v.2 (q.1 i)) := by
  let γ : ℝ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) := fun s ↦ q + s • v
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hdf :=
    (((contDiff_kuramotoLyapunov n β).differentiable (by simp)).differentiableAt).hasFDerivAt
      (x := γ 0)
  have hd1 : HasDerivAt (fun s ↦ kuramotoLyapunov β (γ s)) (fderiv ℝ (kuramotoLyapunov β) q v) 0 :=
    by simpa [Function.comp_def, hγ0] using hdf.comp_hasDerivAt 0 hγ_deriv
  have hd2 : HasDerivAt (fun s ↦ kuramotoLyapunov β (γ s))
      (-∑ i, β i * (inner ℝ q.2 (v.1 i) + inner ℝ v.2 (q.1 i))) 0 := by
    rw [show (fun s ↦ kuramotoLyapunov β (γ s)) = fun s ↦ -∑ i, β i * inner ℝ (γ s).2 ((γ s).1 i)
      from funext fun s ↦ kuramotoLyapunov_apply β _]
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).neg
    have h2 : HasDerivAt (fun s ↦ (γ s).2) v.2 0 := hγ_deriv.snd
    simpa only [hγ0, add_comm (inner ℝ q.2 (v.1 i))] using
      (h2.inner ℝ (hasDerivAt_pi.mp hγ_deriv.fst i)).const_mul (β i)
  exact hd1.unique hd2

/-- **Orbital derivative identity for `kuramotoLyapunov`**: for skew-symmetric `Ω i`,
`β ᵥ* A.outLaplacian = 0`, and `q.2 ∈ freqSyncSubspace Ω`, the orbital derivative of
`kuramotoLyapunov β` equals `-k * ∑ i, ∑ j, A i j * β i * (1 - ⟪q.1 i, q.1 j⟫) * ⟪q.2, q.1 i⟫`. -/
theorem fderiv_kuramotoLyapunov_eq {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {β : Fin m → ℝ} (hβL : β ᵥ* A.outLaplacian = 0)
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hqW : q.2 ∈ freqSyncSubspace Ω) :
    fderiv ℝ (kuramotoLyapunov β) q (kuramotoAugmentedField Ω k A q) =
      -k * ∑ i, ∑ j, A i j * β i * (1 - inner ℝ (q.1 i) (q.1 j)) * inner ℝ q.2 (q.1 i) := by
  let hvec : Fin m → ℝ := fun j ↦ inner ℝ q.2 (q.1 j); rw [fderiv_kuramotoLyapunov_apply]
  have hterm : ∀ i : Fin m,
      β i * (inner ℝ q.2 ((kuramotoAugmentedField Ω k A q).1 i) +
        inner ℝ (kuramotoAugmentedField Ω k A q).2 (q.1 i)) =
      k * (β i * (-(A.outLaplacian *ᵥ hvec)) i) +
        k * ∑ j, A i j * β i * (1 - inner ℝ (q.1 i) (q.1 j)) * hvec i := fun i ↦ by
    rw [inner_kuramotoAugmented_eq hΩ hqW i, neg_outLaplacian_mulVec_apply]
    have h1 : β i * (k * ∑ j, A i j * (hvec j - inner ℝ (q.1 i) (q.1 j) * hvec i)) =
        ∑ j, (k * (β i * (A i j * (hvec j - hvec i))) +
          k * (A i j * β i * (1 - inner ℝ (q.1 i) (q.1 j)) * hvec i)) := by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    change β i * (k * ∑ j, A i j * (hvec j - inner ℝ (q.1 i) (q.1 j) * hvec i)) = _
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlap0 : ∑ i, β i * (-(A.outLaplacian *ᵥ hvec)) i = 0 := by
    rw [show ∑ i, β i * (-(A.outLaplacian *ᵥ hvec)) i = -(β ⬝ᵥ (A.outLaplacian *ᵥ hvec)) by
      simp [dotProduct], Matrix.dotProduct_mulVec, hβL, zero_dotProduct, neg_zero]
  rw [hlap0, mul_zero, zero_add]; dsimp [hvec]; ring

/-- **Nonpositivity of the Lyapunov derivative on `kuramotoTrappingSet Ω ε`**: for `0 ≤ k`,
skew-symmetric `Ω i`, nonnegative `A`, positive left Laplacian eigenvector `β`, and `0 ≤ ε`,
`fderiv ℝ (kuramotoLyapunov β) q (kuramotoAugmentedField Ω k A q) ≤ 0` on `kuramotoTrappingSet Ω ε`.
-/
theorem fderiv_kuramotoLyapunov_nonpos {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hk : 0 ≤ k) (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix)
    {β : Fin m → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβL : β ᵥ* A.outLaplacian = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ kuramotoTrappingSet Ω ε) :
    fderiv ℝ (kuramotoLyapunov β) q (kuramotoAugmentedField Ω k A q) ≤ 0 := by
  obtain ⟨hr_norm, _, hqW, hinner_ge⟩ := mem_kuramotoTrappingSet_iff.mp hq
  rw [fderiv_kuramotoLyapunov_eq hΩ hβL hqW, neg_mul]
  refine neg_nonpos.mpr (mul_nonneg hk (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
  have hcs := (real_inner_le_norm (q.1 i) (q.1 j)).trans_eq (by rw [hr_norm i, hr_norm j, mul_one])
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (hA.apply_nonneg i j) (hβ_pos i).le) (sub_nonneg.mpr hcs))
    (hε.trans (hinner_ge i))

/-- **Characterization of the zero-dissipation locus `E ⊆ kuramotoTrappingSet Ω ε`**: under `0 < k`,
skew-symmetric `Ω i`, nonnegative strongly connected `A`, positive left Laplacian eigenvector `β`,
and `0 < ε`, a state `q ∈ kuramotoTrappingSet Ω ε` has zero Lyapunov orbital derivative if and only
if `∀ i j, q.1 i = q.1 j`. -/
theorem fderiv_kuramotoLyapunov_eq_zero_iff {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} (hk : 0 < k)
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {β : Fin m → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβL : β ᵥ* A.outLaplacian = 0) {ε : ℝ} (hε : 0 < ε)
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ kuramotoTrappingSet Ω ε) :
    fderiv ℝ (kuramotoLyapunov β) q (kuramotoAugmentedField Ω k A q) = 0 ↔
      ∀ i j : Fin m, q.1 i = q.1 j := by
  obtain ⟨hr_norm, _, hqW, hinner_ge⟩ := mem_kuramotoTrappingSet_iff.mp hq
  rw [fderiv_kuramotoLyapunov_eq hΩ hβL hqW]
  have hunit_id : ∀ i j : Fin m,
      1 - inner ℝ (q.1 i) (q.1 j) = (2 : ℝ)⁻¹ * ‖q.1 i - q.1 j‖ ^ 2 := fun i j ↦ by
    have hsq := norm_sub_sq_real (q.1 i) (q.1 j); rw [hr_norm i, hr_norm j] at hsq; linarith
  refine ⟨fun h0 ↦ ?_, fun hall ↦ ?_⟩
  · have hsum0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hk.ne')
    have hterm_nn : ∀ i j : Fin m,
        0 ≤ A i j * β i * (1 - inner ℝ (q.1 i) (q.1 j)) * inner ℝ q.2 (q.1 i) := fun i j ↦ by
      rw [hunit_id i j]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hA.apply_nonneg i j) (hβ_pos i).le)
        (mul_nonneg (by positivity) (sq_nonneg _))) (hε.le.trans (hinner_ge i))
    have hall_term0 : ∀ i j : Fin m,
        A i j * β i * (1 - inner ℝ (q.1 i) (q.1 j)) * inner ℝ q.2 (q.1 i) = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn i b).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum0 i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    refine (Matrix.sum_mul_norm_sub_sq_eq_zero_iff hA.apply_nonneg hconn q.1).mp <|
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have ht := hall_term0 i j; rw [hunit_id i j] at ht
    have hpos_fac : 0 < (2 : ℝ)⁻¹ * β i * inner ℝ q.2 (q.1 i) :=
      mul_pos (mul_pos (by positivity) (hβ_pos i)) (hε.trans_le (hinner_ge i))
    exact (mul_eq_zero.mp (show ((2 : ℝ)⁻¹ * β i * inner ℝ q.2 (q.1 i)) *
      (A i j * ‖q.1 i - q.1 j‖ ^ 2) = 0 by linarith)).resolve_left hpos_fac.ne'
  · rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hunit_id i j, hall i j, sub_self, norm_zero]; ring, mul_zero]

/-- **Characterization of the largest invariant set `M` inside the zero-dissipation locus `E`**:
every point `q` in the largest invariant subset of the zero-derivative subset of
`kuramotoTrappingSet Ω ε` has all oscillator states equal and contained in `freqSyncSubspace Ω`. -/
theorem eq_and_mem_freqSyncSubspace_of_mem_largestInvariantSetIn {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} (hk : 0 < k)
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {β : Fin m → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβL : β ᵥ* A.outLaplacian = 0) {ε : ℝ} (hε : 0 < ε)
    {q : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ largestInvariantSetIn univ (kuramotoAugmentedField Ω k A)
      {y ∈ kuramotoTrappingSet Ω ε |
        fderiv ℝ (kuramotoLyapunov β) y (kuramotoAugmentedField Ω k A y) = 0}) :
    (∀ i j : Fin m, q.1 i = q.1 j) ∧ (∀ i : Fin m, q.1 i ∈ freqSyncSubspace Ω) := by
  let E_set := {y ∈ kuramotoTrappingSet Ω ε |
    fderiv ℝ (kuramotoLyapunov β) y (kuramotoAugmentedField Ω k A y) = 0}
  obtain ⟨p, hp0, hp⟩ := (isInvariantSet_largestInvariantSetIn univ (kuramotoAugmentedField Ω k A)
    E_set).exists_solution hq
  have hp_E : ∀ t : ℝ, p t ∈ E_set := fun t ↦
    largestInvariantSetIn_subset univ (kuramotoAugmentedField Ω k A) E_set
      (isODESolution_iff.mp hp t).1
  have hz_ode : IsODESolution univ (kuramotoSphereField Ω k A) (fun t ↦ (p t).1) :=
    isODESolution_iff.mpr fun t ↦ ⟨mem_univ _,
      HasDerivAt.congr_deriv (isODESolution_iff.mp hp t).2.fst (kuramotoAugmentedField_fst _ _ _ _)⟩
  have hz_norm : ∀ (t : ℝ) (i : Fin m), ‖(p t).1 i‖ = 1 :=
    fun t i ↦ (mem_kuramotoTrappingSet_iff.mp (hp_E t).1).1 i
  have hz_sync : ∀ (t : ℝ) (i j : Fin m), (p t).1 i = (p t).1 j := fun t ↦
    (fderiv_kuramotoLyapunov_eq_zero_iff hk hΩ hA hconn hβ_pos hβL hε (hp_E t).1).mp (hp_E t).2
  exact ⟨fun i j ↦ by simpa only [hp0] using hz_sync 0 i j, fun i ↦ by
    simpa only [hp0] using mem_freqSyncSubspace_of_sync_isODESolution hz_ode hz_norm hz_sync 0 i⟩

end TrappingAndLyapunov

/-! ### 3. Sufficient Conditions and Necessary-and-Sufficient Semisphere Criterion -/

section SufficientAndCriterion

/-- If some `p ∈ freqSyncSubspace Ω` satisfies `∀ i, 0 < ⟪p, r₀ i⟫` (`[NeZero m]`), then
`0 < Module.rank ℝ (freqSyncSubspace Ω)`. -/
theorem rank_freqSyncSubspace_pos_of_exists_inner_pos {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hp : ∃ p ∈ freqSyncSubspace Ω, ∀ i : Fin m, 0 < inner ℝ p (r₀ i)) :
    0 < Module.rank ℝ (freqSyncSubspace Ω) := by
  obtain ⟨p, hpW, hpos⟩ := hp
  have hp_ne : p ≠ 0 := fun h0 ↦ by have h := hpos 0; rw [h0, inner_zero_left] at h; exact h.false
  exact (rank_freqSyncSubspace_pos_iff_ne_bot Ω).mpr fun hbot ↦
    hp_ne ((Submodule.eq_bot_iff _).mp hbot p hpW)

/-- **Sufficient condition and attracting subspace for complete phase synchronization**: for
`[NeZero m]`, `0 < k`, skew-symmetric `Ω i`, and nonnegative strongly connected `A`, every
unit-sphere Kuramoto solution `r` with `∃ p ∈ freqSyncSubspace Ω, ∀ i, 0 < ⟪p, r 0 i⟫` achieves
complete phase synchronization, and each `t ↦ r t i` approaches `freqSyncSubspace Ω`. -/
theorem hasCompletePhaseSync_and_approaches_freqSyncSubspace {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hk : 0 < k) (hΩ : ∀ i, (Ω i)ᵀ = -Ω i)
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    (hr : IsKuramotoSphereSolution Ω k A r)
    (hp : ∃ p ∈ freqSyncSubspace Ω, ∀ i, 0 < inner ℝ p (r 0 i)) :
    HasCompletePhaseSync r ∧ ∀ i : Fin m,
      ApproachesSet (fun t ↦ r t i) (freqSyncSubspace Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨p, hpW, hpos⟩ := hp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h := hpos 0; rw [h0, inner_zero_left] at h; exact h.false
  let η₀ : EuclideanSpace ℝ (Fin n) := (‖p‖)⁻¹ • p
  have hη₀_norm : ‖η₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
  have hη₀_W : η₀ ∈ freqSyncSubspace Ω := Submodule.smul_mem _ _ hpW
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ inner ℝ η₀ (r 0 i))
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
    rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hp_pos) (hpos i)
  have hr0_norm : ∀ i, ‖r 0 i‖ = 1 := (isKuramotoSphereSolution_iff.mp hr 0 le_rfl).1
  have hq0_mem : (r 0, η₀) ∈ kuramotoTrappingSet Ω ε := mem_kuramotoTrappingSet_iff.mpr
    ⟨hr0_norm, hη₀_norm, hη₀_W, fun i ↦ Finset.inf'_le (fun a ↦ inner ℝ η₀ (r 0 a))
      (Finset.mem_univ i)⟩
  obtain ⟨q, hq0, hq_sol, _, hq_fst, _⟩ :=
    existsUnique_isODESolution_kuramotoAugmentedField k A hΩ hr0_norm hη₀_norm hη₀_W
  have hqr_eq : ∀ t ≥ 0, (q t).1 = r t := hq_fst r hr rfl
  obtain ⟨β, hβ_pos, hβL⟩ := exists_pos_vecMul_outLaplacian_eq_zero hA hconn
  have h_app := approachesSet_largestInvariantSetIn_of_lasalle isOpen_univ
    (locallyLipschitz_kuramotoAugmentedField Ω k A).locallyLipschitzOn
    (isCompact_kuramotoTrappingSet Ω ε) (isPosInvariantSet_kuramotoTrappingSet hk.le hΩ hA hε_pos)
    ((contDiff_kuramotoLyapunov n β).of_le le_top).contDiffOn
    (fun y hy ↦ fderiv_kuramotoLyapunov_nonpos hk.le hΩ hA hβ_pos hβL hε_pos.le hy)
    hq_sol.isForwardODESolution (hq0 ▸ hq0_mem)
  have hcoord_dist : ∀ (a b : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))
      (i : Fin m), dist (a.1 i) (b.1 i) ≤ dist a b :=
    fun a b i ↦ (dist_le_pi_dist a.1 b.1 i).trans (le_max_left _ _)
  refine ⟨hasCompletePhaseSync_iff.mpr fun i j ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_,
    fun i ↦ approachesSet_iff.mpr fun δ hδ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      approachesSet_iff.mp h_app (δ / 2) (half_pos hδ)] with t ht ⟨y, hyM, hdist⟩
    obtain ⟨hy_sync, _⟩ :=
      eq_and_mem_freqSyncSubspace_of_mem_largestInvariantSetIn hk hΩ hA hconn hβ_pos hβL hε_pos hyM
    have hdi : ‖r t i - y.1 i‖ < δ / 2 := by
      rw [← dist_eq_norm, ← hqr_eq t ht]; exact (hcoord_dist (q t) y i).trans_lt hdist
    have hdj : ‖r t j - y.1 j‖ < δ / 2 := by
      rw [← dist_eq_norm, ← hqr_eq t ht]; exact (hcoord_dist (q t) y j).trans_lt hdist
    rw [dist_zero_right, show r t i - r t j = (r t i - y.1 i) - (r t j - y.1 j) by
      rw [hy_sync i j]; abel]
    linarith [norm_sub_le (r t i - y.1 i) (r t j - y.1 j)]
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      approachesSet_iff.mp h_app δ hδ] with t ht ⟨y, hyM, hdist⟩
    obtain ⟨_, hy_W⟩ :=
      eq_and_mem_freqSyncSubspace_of_mem_largestInvariantSetIn hk hΩ hA hconn hβ_pos hβL hε_pos hyM
    exact ⟨y.1 i, hy_W i, hqr_eq t ht ▸ (hcoord_dist (q t) y i).trans_lt hdist⟩

/-- **Global existence, uniqueness, complete phase synchronization, and subspace convergence from
hemisphere initial data**: for `[NeZero m]`, `0 < k`, skew-symmetric `Ω i`, nonnegative strongly
connected `A`, and unit-sphere `r₀` with `∃ p ∈ freqSyncSubspace Ω, ∀ i, 0 < ⟪p, r₀ i⟫`, there
exists a unique global solution `r` with `r 0 = r₀`, achieving complete phase synchronization and
approaching `freqSyncSubspace Ω`. -/
theorem existsUnique_hasCompletePhaseSync_of_exists_inner_pos {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hk : 0 < k) (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) {r₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hr₀ : ∀ i, ‖r₀ i‖ = 1)
    (hp : ∃ p ∈ freqSyncSubspace Ω, ∀ i, 0 < inner ℝ p (r₀ i)) :
    ∃ r : ℝ → Fin m → EuclideanSpace ℝ (Fin n), r 0 = r₀ ∧
      IsODESolution univ (kuramotoSphereField Ω k A) r ∧ IsKuramotoSphereSolution Ω k A r ∧
      HasCompletePhaseSync r ∧ (∀ i : Fin m, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ r' : ℝ → Fin m → EuclideanSpace ℝ (Fin n),
        r' 0 = r₀ → IsODESolution univ (kuramotoSphereField Ω k A) r' → r' = r := by
  obtain ⟨r, hr0, hr_ode, _, hr_sphere, hr_uniq⟩ :=
    existsUnique_isODESolution_kuramotoSphereField k A hΩ hr₀
  obtain ⟨hsync, happ⟩ :=
    hasCompletePhaseSync_and_approaches_freqSyncSubspace hk hΩ hA hconn hr_sphere (hr0.symm ▸ hp)
  exact ⟨r, hr0, hr_ode, hr_sphere, hsync, happ, hr_uniq⟩

/-- **Necessary and sufficient open-semisphere synchronization criterion**: for `[NeZero m]`,
`0 < k`, skew-symmetric `Ω i`, and nonnegative strongly connected `A`, there exists an open unit
semisphere `S` from which every unit-sphere solution achieves complete phase synchronization if and
only if `0 < Module.rank ℝ (freqSyncSubspace Ω)`. -/
theorem exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hk : 0 < k) (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hA : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) :
    (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsUnitSemisphere S ∧
      ∀ r, IsKuramotoSphereSolution Ω k A r → (∀ i, r 0 i ∈ S) → HasCompletePhaseSync r) ↔
      0 < Module.rank ℝ (freqSyncSubspace Ω) := by
  refine ⟨fun ⟨S, hS, hall⟩ ↦ ?_, fun hrank ↦ ?_⟩
  · obtain ⟨p, hp_norm, rfl⟩ := isUnitSemisphere_iff.mp hS
    obtain ⟨r, hr0, _, _, hr_sphere, _⟩ :=
      existsUnique_isODESolution_kuramotoSphereField k A hΩ (r₀ := fun _ ↦ p) (fun _ ↦ hp_norm)
    exact rank_freqSyncSubspace_pos_of_hasCompletePhaseSync hr_sphere
      (hall r hr_sphere fun i ↦ by rw [hr0]; exact self_mem_unitSemisphere hp_norm)
  · have hne_bot : freqSyncSubspace Ω ≠ ⊥ := (rank_freqSyncSubspace_pos_iff_ne_bot Ω).mp hrank
    have hex : ∃ v ∈ freqSyncSubspace Ω, v ≠ 0 := by
      contrapose! hne_bot; exact (Submodule.eq_bot_iff _).mpr hne_bot
    obtain ⟨v, hv_W, hv_ne⟩ := hex; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let p : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
    have hp_norm : ‖p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    refine ⟨unitSemisphere p, isUnitSemisphere_iff.mpr ⟨p, hp_norm, rfl⟩,
      fun r hr hr0 ↦ (hasCompletePhaseSync_and_approaches_freqSyncSubspace hk hΩ hA hconn hr
        ⟨p, Submodule.smul_mem _ _ hv_W, fun i ↦ (mem_unitSemisphere_iff.mp (hr0 i)).2⟩).1⟩

end SufficientAndCriterion

end Papers.arxiv_2208_09995
