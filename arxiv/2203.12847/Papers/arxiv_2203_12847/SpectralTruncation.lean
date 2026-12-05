module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12847.BlockSemigroups
public import Papers.arxiv_2203_12847.BoundaryControlSystem
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow

import PaperLib.Analysis.ODE.Observability
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Finite-Dimensional Spectral Truncation and Stabilization of the Unstable Heat Equation

This module formalizes Section 2, Lemma 2.2 of Yusen Meng and Hongyinping
Feng, *"Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation"*
(`unstable_heat.tex`, `arXiv:2203.12847`):

1. **Controllability of the unstable modal pair $(\Lambda_N, F_N)$**:
   Proves that for any $\theta \notin \sigma(A)$, the block-diagonal pair $(\Lambda_N, F_N)$
   satisfies the Popov–Belevitch–Hautus rank test by combining Appendix Lemma 6.1
   (`eigenspace_boundaryGram_det_ne_zero`) and Appendix Lemma 6.2
   (`isControllable_of_blockDiagonal_det_ne_zero`).
2. **Hurwitz feedback gain existence**:
   Constructs $L_N \in \mathbb{R}^{N \times N}$ making $\Lambda_N + F_N L_N$ Hurwitz-stable.
3. **Closed-loop exponential stabilization**:
   Constructs the finite-rank feedback functionals $K_i$ and proves that the
   closed-loop operator $A + \mu I + \sum_{i=0}^{N-1} (P_{\phi_i}\theta) K_i$ generates an
   exponentially stable $C_0$-semigroup on $H = L^2(\Omega)$.

## Main declarations

- `MixedLaplacianControlSystem.unstableLambdaMatrix`,
  `MixedLaplacianControlSystem.unstableInputMatrix`.
- `MixedLaplacianControlSystem.unstable_pair_isControllable`,
  `MixedLaplacianControlSystem.exists_hurwitz_feedback_matrix`,
  `MixedLaplacianControlSystem.closedLoopHeatSemigroup_exp_stable` (Lemma 2.2, ).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_12847

namespace MixedLaplacianControlSystem

section SpectralTruncation

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- The diagonal unstable matrix $\Lambda_N = \mathrm{diag}(\lambda_0 + \mu, \dots,
\lambda_{N-1} + \mu)$. -/
def unstableLambdaMatrix (μ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k : Fin N ↦ sys.eigval k.1 + μ

@[simp]
lemma unstableLambdaMatrix_apply (μ : ℝ) (N : ℕ) (i j : Fin N) :
    sys.unstableLambdaMatrix μ N i j = Matrix.diagonal (fun k : Fin N ↦ sys.eigval k.1 + μ) i j :=
  rfl

/-- The $N \times N$ input matrix $F_N = (f_{ki})_{0 \le k, i < N}$ with entries
$f_{ki} = \langle P_{\phi_i}\theta, \phi_k \rangle_{L^2(\Omega)}$. -/
def unstableInputMatrix {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k i : Fin N ↦ ⟪sys.P_phi hθ i.1, sys.φ k.1⟫_ℝ

@[simp]
lemma unstableInputMatrix_apply {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (N : ℕ) (k i : Fin N) :
    sys.unstableInputMatrix hθ N k i = ⟪sys.P_phi hθ i.1, sys.φ k.1⟫_ℝ := rfl

/-- **Lemma 2.2, Part 1 (, controllability of $(\Lambda_N, F_N)$)**:
For any $\mu \in \mathbb{R}$, $N \in \mathbb{N}$, and $\theta \notin \sigma(A)$,
the truncated pair $(\Lambda_N, F_N)$ is controllable. -/
theorem unstable_pair_isControllable (μ : ℝ) (N : ℕ) {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) :
    (sys.unstableLambdaMatrix μ N).IsControllable (sys.unstableInputMatrix hθ N) := by
  refine isControllable_of_blockDiagonal_det_ne_zero
    (fun k : Fin N ↦ sys.eigval k.1 + μ) id Function.injective_id
    (sys.unstableInputMatrix hθ N) fun lam ↦ ?_
  let J := {k : Fin N // sys.eigval k.1 + μ = lam}
  have hsub : blockDiagSubmatrix (fun k : Fin N ↦ sys.eigval k.1 + μ)
      (sys.unstableInputMatrix hθ N) lam =
      (1 / (θ - (lam - μ))) •
        gramMatrix (fun r : J ↦ sys.boundaryTrace (sys.eigenEnergy r.1.1)) := by
    ext r s
    simp only [blockDiagSubmatrix_apply, unstableInputMatrix_apply,
      Matrix.smul_apply, gramMatrix_apply, sys.boundaryTracePhi_def, smul_eq_mul,
      sys.inner_P_phi_eigenfunction hθ s.1.1 r.1.1]
    have hlam_r : sys.eigval r.1.1 = lam - μ := eq_sub_of_add_eq r.2
    rw [hlam_r, real_inner_comm]
  rw [hsub, Matrix.det_smul]
  refine mul_ne_zero ?_ ?_
  · by_cases hJ : Nonempty J
    · obtain ⟨r⟩ := hJ
      have hne : θ - (lam - μ) ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hθ r.1.1 (heq.trans (eq_sub_of_add_eq r.2).symm)
      exact pow_ne_zero _ (one_div_ne_zero hne)
    · rw [not_nonempty_iff] at hJ
      simp [Fintype.card_eq_zero]
  · refine sys.eigenspace_boundaryGram_det_ne_zero (lam - μ)
      (fun r : J ↦ sys.eigenEnergy r.1.1)
      (fun r k hkl ↦ by
        have hne : k ≠ r.1.1 := fun _h ↦ hkl (_h ▸ eq_sub_of_add_eq r.2)
        classical
        simp only [sys.val_eigenEnergy, sys.φ.repr_self, lp.single_apply,
          Pi.single_eq_of_ne hne]) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord := congrArg (fun x : H ↦ sys.φ.repr x i.1.1) hc
    classical
    simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, sys.val_eigenEnergy, sys.φ.repr_self, lp.single_apply] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro j _ hji
      have hne : j.1.1 ≠ i.1.1 := fun _h ↦ hji (Subtype.ext (Fin.ext _h))
      rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not

/-- **Lemma 2.2, Part 2 (, Hurwitz gain existence)**:
There exists a matrix $L_N \in \mathbb{R}^{N \times N}$ such that $\Lambda_N + F_N L_N$ is
Hurwitz-stable. -/
theorem exists_hurwitz_feedback_matrix (μ : ℝ) (N : ℕ) {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) :
    ∃ L_N : Matrix (Fin N) (Fin N) ℝ,
      (sys.unstableLambdaMatrix μ N + sys.unstableInputMatrix hθ N * L_N).IsHurwitzStable :=
  exists_isHurwitzStable_add_mul_of_isControllable _ _ (sys.unstable_pair_isControllable μ N hθ)

/-- The finite-rank feedback functional $K_i \in \mathcal{L}(H, \mathbb{R})$
given by $K_i g = \sum_{k=0}^{N-1} L_N(i, k) \langle g, \phi_k \rangle_{L^2(\Omega)}$. -/
def feedbackFunctional {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : H →L[ℝ] ℝ :=
  ∑ k : Fin N, L_N i k • (innerSL ℝ (sys.φ k.1))

@[simp]
lemma feedbackFunctional_apply {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (g : H) :
    sys.feedbackFunctional L_N i g = ∑ k : Fin N, L_N i k * ⟪sys.φ k.1, g⟫_ℝ := by
  simp [feedbackFunctional]

/-- Finite-dimensional modal projection $P_N : H \toL[\mathbb{R}] \mathbb{R}^N$,
$(P_N g)_k = \langle g, \phi_k \rangle_H$. -/
def modalProj (N : ℕ) : H →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin N ↦ innerSL ℝ (sys.φ k.1)

@[simp]
lemma modalProj_apply (N : ℕ) (g : H) (k : Fin N) :
    sys.modalProj N g k = sys.φ.repr g k.1 := by
  simp [modalProj, sys.φ.repr_apply_apply]

/-- Finite-dimensional modal embedding $E_N : \mathbb{R}^N \toL[\mathbb{R}] H$,
$E_N c = \sum_{k=0}^{N-1} c_k \phi_k$. -/
def modalEmbed (N : ℕ) : (Fin N → ℝ) →L[ℝ] H :=
  ∑ k : Fin N, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).smulRight (sys.φ k.1)

@[simp]
lemma modalEmbed_apply (N : ℕ) (c : Fin N → ℝ) :
    sys.modalEmbed N c = ∑ k : Fin N, c k • sys.φ k.1 := by
  simp [modalEmbed]

lemma modalProj_modalEmbed (N : ℕ) (c : Fin N → ℝ) :
    sys.modalProj N (sys.modalEmbed N c) = c := by
  ext k
  classical
  simp only [modalProj_apply, modalEmbed_apply, map_sum, map_smul, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sys.φ.repr_self, lp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : j.1 ≠ k.1 := fun _h ↦ hjk (Fin.ext _h)
    rw [Pi.single_eq_of_ne hne.symm, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Orthogonal tail projection $Q_N = I_H - E_N P_N : H \toL[\mathbb{R}] H$. -/
def tailProj (N : ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (sys.modalEmbed N).comp (sys.modalProj N)

@[simp]
lemma tailProj_apply (N : ℕ) (g : H) :
    sys.tailProj N g = g - sys.modalEmbed N (sys.modalProj N g) := rfl

lemma repr_tailProj_apply (N : ℕ) (g : H) (k : ℕ) :
    sys.φ.repr (sys.tailProj N g) k = if k < N then 0 else sys.φ.repr g k := by
  classical
  simp only [tailProj_apply, modalEmbed_apply, map_sub, map_sum, map_smul, lp.coeFn_sub,
    lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    modalProj_apply, sys.φ.repr_self, lp.single_apply]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk
      have hne : j.1 ≠ k := fun _h ↦ hjk (Fin.ext _h)
      rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Finset.sum_eq_zero]
    · simp
    · intro j _
      have hne : j.1 ≠ k := fun _h ↦ hk (_h ▸ j.2)
      rw [Pi.single_eq_of_ne hne.symm, mul_zero]

/-- Shifted diagonal rate `σ_eff(k)`: equals `-1` on `k < N` and `λ_k + μ ≤ λ_N + μ < 0` on `k ≥ N`.
-/
def shiftedTailRate (μ : ℝ) (N k : ℕ) : ℝ :=
  if k < N then -1 else sys.eigval k + μ

lemma shiftedTailRate_def (μ : ℝ) (N k : ℕ) :
    sys.shiftedTailRate μ N k = if k < N then -1 else sys.eigval k + μ := rfl

lemma shiftedTailRate_le_neg_gap {μ : ℝ} {N : ℕ} (hass : UnstableModesAssumption sys μ N) (k : ℕ) :
    sys.shiftedTailRate μ N k ≤ -min 1 (-(sys.eigval N + μ)) := by
  dsimp [shiftedTailRate]
  split_ifs with hk
  · linarith [min_le_left 1 (-(sys.eigval N + μ))]
  · push Not at hk
    linarith [hass.stable_le hk, min_le_right 1 (-(sys.eigval N + μ))]

/-- Exponentially stable diagonal semigroup on $H$ agreeing with $e^{t(A + \mu I)}$ on the
orthogonal tail $\overline{\mathrm{span}}\{\phi_k : k \ge N\}$. -/
def shiftedTailSemigroup {μ : ℝ} {N : ℕ} (hass : UnstableModesAssumption sys μ N) :
    StronglyContinuousSemigroup H :=
  ((StronglyContinuousSemigroup.ofLpMultiplication (p := 2) ENNReal.ofNat_ne_top
      (fun k : ℕ ↦ -sys.shiftedTailRate μ N k) (min 1 (-(sys.eigval N + μ)))
      fun k ↦ by linarith [sys.shiftedTailRate_le_neg_gap hass k]).similar
    sys.φ.repr.symm.toContinuousLinearEquiv)

lemma shiftedTailSemigroup_def {μ : ℝ} {N : ℕ} (hass : UnstableModesAssumption sys μ N) :
    sys.shiftedTailSemigroup hass =
      ((StronglyContinuousSemigroup.ofLpMultiplication (p := 2) ENNReal.ofNat_ne_top
          (fun k : ℕ ↦ -sys.shiftedTailRate μ N k) (min 1 (-(sys.eigval N + μ)))
          fun k ↦ by linarith [sys.shiftedTailRate_le_neg_gap hass k]).similar
        sys.φ.repr.symm.toContinuousLinearEquiv) := rfl

@[simp]
lemma repr_shiftedTailSemigroup_realOperator {μ : ℝ} {N : ℕ}
    (hass : UnstableModesAssumption sys μ N) {t : ℝ} (ht : 0 ≤ t) (g : H) (k : ℕ) :
    sys.φ.repr ((sys.shiftedTailSemigroup hass).realOperator t g) k =
      Real.exp (t * sys.shiftedTailRate μ N k) * sys.φ.repr g k := by
  rw [StronglyContinuousSemigroup.realOperator_def, shiftedTailSemigroup,
    StronglyContinuousSemigroup.similar_apply_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply,
    StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply, Real.coe_toNNReal t ht]
  congr 2
  ring

lemma shiftedTailSemigroup_hasGrowthBound {μ : ℝ} {N : ℕ}
    (hass : UnstableModesAssumption sys μ N) :
    (sys.shiftedTailSemigroup hass).HasGrowthBound (-min 1 (-(sys.eigval N + μ))) 1 := by
  have hbase := StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (p := 2)
    ENNReal.ofNat_ne_top (fun k : ℕ ↦ -sys.shiftedTailRate μ N k) (min 1 (-(sys.eigval N + μ)))
    (fun k ↦ by linarith [sys.shiftedTailRate_le_neg_gap hass k])
  have hsim := hbase.similar sys.φ.repr.symm.toContinuousLinearEquiv
  have hnorm_e : ‖(sys.φ.repr.symm.toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact (sys.φ.repr.symm.norm_map x).le
  have hnorm_symm : ‖(sys.φ.repr.symm.toContinuousLinearEquiv.symm :
      H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (sys.φ.repr.norm_map y).le
  have hM_le : max 1 (‖(sys.φ.repr.symm.toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] H)‖ *
      ‖(sys.φ.repr.symm.toContinuousLinearEquiv.symm :
      H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * 1) = 1 := by
    refine max_eq_left ?_
    nlinarith [norm_nonneg (sys.φ.repr.symm.toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] H),
      norm_nonneg (sys.φ.repr.symm.toContinuousLinearEquiv.symm :
      H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)]
  simpa only [shiftedTailSemigroup, hM_le] using hsim

/-- The finite-rank closed-loop feedback operator
$g \mapsto \sum_{i=0}^{N-1} (K_i g) P_{\phi_i}\theta$. -/
def stateFeedbackPerturbation {N : ℕ} {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k)
    (L_N : Matrix (Fin N) (Fin N) ℝ) : H →L[ℝ] H :=
  ∑ i : Fin N, (sys.feedbackFunctional L_N i).smulRight (sys.P_phi hθ i.1)

@[simp]
lemma stateFeedbackPerturbation_apply {N : ℕ} {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k)
    (L_N : Matrix (Fin N) (Fin N) ℝ) (g : H) :
    sys.stateFeedbackPerturbation hθ L_N g =
      ∑ i : Fin N, sys.feedbackFunctional L_N i g • sys.P_phi hθ i.1 := by
  simp [stateFeedbackPerturbation]

private lemma tendsto_one_div_smul_integral_duhamel {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) :
    Tendsto (fun t : ℝ ↦ (1 / t) • ∫ s in Ioc 0 t, S.realOperator (t - s) (f s))
      (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  let CS : ℝ := MS * Real.exp (max ωS 0) + 1
  have hCS_pos : 0 < CS := by have := hbS.one_le; positivity
  have hS_bnd : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖S.realOperator r‖ ≤ CS := fun r hr0 hr1 ↦ by
    have h1 := hbS.bound r hr0
    have hexp : Real.exp (ωS * r) ≤ Real.exp (max ωS 0) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left ωS 0) hr0).trans
        ((mul_le_mul_of_nonneg_left hr1 (le_max_right ωS 0)).trans_eq (mul_one _)))
    have hM_nn : 0 ≤ MS := zero_le_one.trans hbS.one_le
    calc ‖S.realOperator r‖ ≤ MS * Real.exp (ωS * r) := h1
      _ ≤ MS * Real.exp (max ωS 0) := mul_le_mul_of_nonneg_left hexp hM_nn
      _ ≤ CS := by dsimp [CS]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf 0 (le_refl 0))
    (ε / (3 * CS)) (div_pos hε (mul_pos (by norm_num) hCS_pos))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp (S.continuousAt_zero (f 0))
    (ε / 3) (by linarith)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), fun t ht0 htdist ↦ ?_⟩
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht0
  have ht_lt : t < min 1 (min δ₁ δ₂) := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using htdist
  have ht_le1 : t ≤ 1 := (ht_lt.trans_le (min_le_left _ _)).le
  have ht_lt1 : t < δ₁ := ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_lt2 : t < δ₂ := ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hconst : (1 / t) • ∫ _ in Ioc (0 : ℝ) t, f 0 = f 0 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht_pos.le, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul]
  have hcont_conv : ContinuousOn (fun s ↦ S.realOperator (t - s) (f s)) (Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hf.mono Icc_subset_Ici_self)
  have hint1 : IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) :=
    (hcont_conv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun _ : ℝ ↦ f 0) (Ioc 0 t) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub_eq : (1 / t) • (∫ s in Ioc 0 t, S.realOperator (t - s) (f s)) - f 0 =
      (1 / t) • ∫ s in Ioc 0 t, (S.realOperator (t - s) (f s) - f 0) := by
    conv_lhs => rw [← hconst, ← smul_sub, ← integral_sub hint1 hint2]
  rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le)]
  have hint_norm : ‖∫ s in Ioc 0 t, (S.realOperator (t - s) (f s) - f 0)‖ ≤
      (ε / 3 + ε / 3) * t := by
    refine (norm_setIntegral_le_of_norm_le_const_ae (C := ε / 3 + ε / 3)
      measure_Ioc_lt_top ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hst : s ≤ t := hs.2
      have hrs0 : 0 ≤ t - s := sub_nonneg.mpr hst
      have hrs1 : t - s ≤ 1 := (sub_le_self t hs0).trans ht_le1
      have hfs : dist (f s) (f 0) < ε / (3 * CS) :=
        hδ₁ hs0 (by simpa [Real.dist_eq, abs_of_nonneg hs0] using hst.trans_lt ht_lt1)
      have hSr : dist (S (t - s).toNNReal (f 0)) (f 0) < ε / 3 := by
        have hSr0 := hδ₂ (x := (t - s).toNNReal) (by
          have hdist_nn : dist (t - s).toNNReal (0 : ℝ≥0) = t - s := by
            simp [NNReal.dist_eq, Real.coe_toNNReal _ hrs0, abs_of_nonneg hrs0]
          rw [hdist_nn]
          exact (sub_le_self t hs0).trans_lt ht_lt2)
        simpa only [S.map_zero, ContinuousLinearMap.id_apply] using hSr0
      calc ‖S.realOperator (t - s) (f s) - f 0‖
          ≤ ‖S.realOperator (t - s) (f s - f 0)‖ + ‖S.realOperator (t - s) (f 0) - f 0‖ := by
              rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖S.realOperator (t - s)‖ * ‖f s - f 0‖ + ‖S (t - s).toNNReal (f 0) - f 0‖ := by
              refine add_le_add ((S.realOperator (t - s)).le_opNorm _) ?_
              rw [StronglyContinuousSemigroup.realOperator_def]
        _ ≤ CS * (ε / (3 * CS)) + ε / 3 := by
              refine add_le_add ?_ (by simpa [dist_eq_norm] using hSr.le)
              exact mul_le_mul (hS_bnd (t - s) hrs0 hrs1) (by simpa [dist_eq_norm] using hfs.le)
                (norm_nonneg _) hCS_pos.le
        _ = ε / 3 + ε / 3 := by field_simp [hCS_pos.ne']
    · simp [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le]
  calc (1 / t) * ‖∫ s in Ioc 0 t, (S.realOperator (t - s) (f s) - f 0)‖
      ≤ (1 / t) * ((ε / 3 + ε / 3) * t) :=
        mul_le_mul_of_nonneg_left hint_norm (one_div_nonneg.mpr ht_pos.le)
    _ = ε / 3 + ε / 3 := by field_simp [ht_pos.ne']
    _ < ε := by linarith

private lemma mulVecLin_toContinuousLinearMap_aeval {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (p : Polynomial ℝ) :
    Polynomial.aeval (LinearMap.toContinuousLinearMap M.mulVecLin) p =
      LinearMap.toContinuousLinearMap (Polynomial.aeval M p).mulVecLin := by
  let φ : Matrix (Fin N) (Fin N) ℝ →ₐ[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :=
    (Module.End.toContinuousLinearMap (Fin N → ℝ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : ∀ B : Matrix (Fin N) (Fin N) ℝ, φ B = LinearMap.toContinuousLinearMap B.mulVecLin :=
    fun _ ↦ rfl
  rw [← hφ M, ← hφ (Polynomial.aeval M p), Polynomial.aeval_algHom_apply]

private lemma hasGrowthBound_ofBounded_matrix {N : ℕ} (M_cl : Matrix (Fin N) (Fin N) ℝ)
    (hhurw : M_cl.IsHurwitzStable) :
    ∃ ω M_const : ℝ, 0 < ω ∧ 1 ≤ M_const ∧
      (StronglyContinuousSemigroup.ofBounded
        (LinearMap.toContinuousLinearMap M_cl.mulVecLin)).HasGrowthBound (-ω) M_const := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap M_cl.mulVecLin
  have hchar : Polynomial.aeval L M_cl.charpoly = 0 := by
    rw [mulVecLin_toContinuousLinearMap_aeval, Matrix.aeval_self_charpoly,
      Matrix.mulVecLin_zero, map_zero]
  obtain ⟨K_fin, ω_fin, _, hω_fin, hbound_fin⟩ :=
    L.exists_norm_exp_smul_le_of_aeval_eq_zero hchar (Matrix.isHurwitzStable_iff.mp hhurw)
  refine ⟨ω_fin, max 1 K_fin, hω_fin, le_max_left _ _,
    StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_left _ _) fun t ht ↦ ?_⟩
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg L ht]
  exact (hbound_fin t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- **Lemma 2.2, Part 3 (, exponential stability of closed-loop operator)**:
Given Assumption 1.1, $\theta \notin \sigma(A)$, and a
Hurwitz matrix $L_N$ such that $\Lambda_N + F_N L_N$ is Hurwitz-stable, the closed-loop operator
$A_{\mathrm{cl}} = A + \mu I + \sum_{i=0}^{N-1} (P_{\phi_i}\theta) K_i$ generates an
exponentially stable $C_0$-semigroup on $H = L^2(\Omega)$. -/
theorem closedLoopHeatSemigroup_exp_stable {μ : ℝ} {N : ℕ}
    (hass : UnstableModesAssumption sys μ N) {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k)
    (L_N : Matrix (Fin N) (Fin N) ℝ)
    (hhurw : (sys.unstableLambdaMatrix μ N + sys.unstableInputMatrix hθ N * L_N).IsHurwitzStable) :
    ∃ (T_cl : StronglyContinuousSemigroup H) (ω M : ℝ),
      0 < ω ∧ 1 ≤ M ∧ T_cl.HasGrowthBound (-ω) M ∧
      (∀ (u : sys.DomainSpace),
        ∃ hdom : u.val ∈ T_cl.generator.domain,
          T_cl.generator ⟨u.val, hdom⟩ =
            sys.opA u + μ • u.val + sys.stateFeedbackPerturbation hθ L_N u.val) := by
  let M_cl : Matrix (Fin N) (Fin N) ℝ :=
    sys.unstableLambdaMatrix μ N + sys.unstableInputMatrix hθ N * L_N
  let L_fin : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap M_cl.mulVecLin
  let T_fin : StronglyContinuousSemigroup (Fin N → ℝ) := StronglyContinuousSemigroup.ofBounded L_fin
  let C_tail : (Fin N → ℝ) →L[ℝ] H :=
    (sys.tailProj N).comp ((sys.stateFeedbackPerturbation hθ L_N).comp (sys.modalEmbed N))
  let T_tail : StronglyContinuousSemigroup H := sys.shiftedTailSemigroup hass
  have hQ_tail : ∀ (s : ℝ) (hs : 0 ≤ s) (c : Fin N → ℝ),
      sys.tailProj N (T_tail.realOperator s (C_tail c)) = T_tail.realOperator s (C_tail c) := by
    intro s hs c
    apply sys.φ.repr.injective
    ext k
    rw [sys.repr_tailProj_apply, sys.repr_shiftedTailSemigroup_realOperator hass hs]
    by_cases hk : k < N
    · have h0 : sys.φ.repr (C_tail c) k = 0 := by
        have hC : C_tail c =
            sys.tailProj N (sys.stateFeedbackPerturbation hθ L_N (sys.modalEmbed N c)) := rfl
        rw [hC, sys.repr_tailProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      simp only [hk, ↓reduceIte, h0, mul_zero]
    · simp only [hk, ↓reduceIte]
  have hP_tail : ∀ (s : ℝ) (hs : 0 ≤ s) (c : Fin N → ℝ),
      sys.modalProj N (T_tail.realOperator s (C_tail c)) = 0 := by
    intro s hs c
    ext k
    rw [sys.modalProj_apply, sys.repr_shiftedTailSemigroup_realOperator hass hs]
    have h0 : sys.φ.repr (C_tail c) k.1 = 0 := by
      have hC : C_tail c =
          sys.tailProj N (sys.stateFeedbackPerturbation hθ L_N (sys.modalEmbed N c)) := rfl
      rw [hC, sys.repr_tailProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd k.2 h]
    rw [h0, mul_zero]
    rfl
  have hP_modal : ∀ c : Fin N → ℝ, sys.modalProj N (sys.modalEmbed N c) = c :=
    sys.modalProj_modalEmbed N
  have hQ_modal : ∀ c : Fin N → ℝ, sys.tailProj N (sys.modalEmbed N c) = 0 := fun c ↦ by
    rw [tailProj_apply, modalProj_modalEmbed, sub_self]
  have hP_Q : ∀ g : H, sys.modalProj N (sys.tailProj N g) = 0 := fun g ↦ by
    ext k
    rw [sys.modalProj_apply, sys.repr_tailProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd k.2 h]
    rfl
  have hQ_T_tail : ∀ (s : ℝ) (hs : 0 ≤ s) (g : H),
      sys.tailProj N (T_tail.realOperator s g) = T_tail.realOperator s (sys.tailProj N g) := by
    intro s hs g
    apply sys.φ.repr.injective
    ext k
    rw [sys.repr_tailProj_apply, sys.repr_shiftedTailSemigroup_realOperator hass hs,
      sys.repr_shiftedTailSemigroup_realOperator hass hs, sys.repr_tailProj_apply]
    split_ifs <;> ring
  have hP_duhamel : ∀ (c : Fin N → ℝ) (y : H) (t : ℝ), 0 ≤ t →
      sys.modalProj N (T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s c)) y t) =
        sys.modalProj N (T_tail.realOperator t y) := by
    intro c y t ht
    have hcont : ContinuousOn (fun s ↦ C_tail (T_fin.realOperator s c)) (Ici 0) :=
      C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici c)
    have hconv : ContinuousOn
        (fun s ↦ T_tail.realOperator (t - s) (C_tail (T_fin.realOperator s c))) (Icc 0 t) :=
      T_tail.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hcont.mono Icc_subset_Ici_self)
    have hint : IntegrableOn (fun s ↦ T_tail.realOperator (t - s) (C_tail (T_fin.realOperator s c)))
        (Ioc 0 t) :=
      (hconv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [T_tail.duhamel_apply, map_add, ← (sys.modalProj N).integral_comp_comm hint]
    have hzero : (∫ s in Ioc 0 t,
        sys.modalProj N (T_tail.realOperator (t - s) (C_tail (T_fin.realOperator s c)))) = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]
      intro s hs
      exact hP_tail (t - s) (sub_nonneg.mpr hs.2) _
    rw [hzero, add_zero]
  have hQ_duhamel : ∀ (c : Fin N → ℝ) (y : H) (t : ℝ), 0 ≤ t →
      sys.tailProj N (T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s c)) y t) =
        T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s c)) (sys.tailProj N y) t := by
    intro c y t ht
    have hcont : ContinuousOn (fun s ↦ C_tail (T_fin.realOperator s c)) (Ici 0) :=
      C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici c)
    have hconv : ContinuousOn
        (fun s ↦ T_tail.realOperator (t - s) (C_tail (T_fin.realOperator s c))) (Icc 0 t) :=
      T_tail.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hcont.mono Icc_subset_Ici_self)
    have hint : IntegrableOn (fun s ↦ T_tail.realOperator (t - s) (C_tail (T_fin.realOperator s c)))
        (Ioc 0 t) :=
      (hconv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [T_tail.duhamel_apply, T_tail.duhamel_apply, map_add, hQ_T_tail t ht y,
      ← (sys.tailProj N).integral_comp_comm hint]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact hQ_tail (t - s) (sub_nonneg.mpr hs.2) _
  let F_op : ℝ≥0 → H →L[ℝ] H := fun t ↦
    (sys.modalEmbed N).comp ((T_fin t).comp (sys.modalProj N)) +
      LinearMap.mkContinuous
        { toFun := fun g ↦
            T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
              (sys.tailProj N g) (t : ℝ)
          map_add' := fun g₁ g₂ ↦ by
            have h1 : ContinuousOn
                (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g₁))) (Ici 0) :=
              C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
            have h2 : ContinuousOn
                (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g₂))) (Ici 0) :=
              C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
            have hsum : (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N (g₁ + g₂)))) =
                fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g₁)) +
                  C_tail (T_fin.realOperator s (sys.modalProj N g₂)) := by
              ext s; simp
            rw [hsum, map_add]
            exact T_tail.duhamel_add h1 h2 _ _ (t : ℝ)
          map_smul' := fun r g ↦ by
            have hsmul : (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N (r • g)))) =
                fun s ↦ r • C_tail (T_fin.realOperator s (sys.modalProj N g)) := by
              ext s; simp
            rw [hsmul, map_smul, RingHom.id_apply]
            exact T_tail.duhamel_smul r _ _ (t : ℝ) }
        (‖sys.tailProj N‖ +
          ‖C_tail‖ * ‖sys.modalProj N‖ * Real.exp (‖L_fin‖ * (t : ℝ)) * (t : ℝ) + 1)
        fun g ↦ by
          have hb_tail := sys.shiftedTailSemigroup_hasGrowthBound hass
          have hcont : ContinuousOn
              (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g))) (Ici 0) :=
            C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
          have hdu := T_tail.norm_duhamel_le hb_tail hcont (sys.tailProj N g) t.2
          have hexp0 : Real.exp (-min 1 (-(sys.eigval N + μ)) * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (le_min zero_le_one (neg_nonneg.mpr hass.stable_threshold.le))) t.2)
          have hfirst : Real.exp (-min 1 (-(sys.eigval N + μ)) * (t : ℝ)) *
              ‖sys.tailProj N g‖ ≤ ‖sys.tailProj N‖ * ‖g‖ := by
            calc Real.exp (-min 1 (-(sys.eigval N + μ)) * (t : ℝ)) * ‖sys.tailProj N g‖
                ≤ 1 * (‖sys.tailProj N‖ * ‖g‖) :=
                  mul_le_mul hexp0 ((sys.tailProj N).le_opNorm g) (norm_nonneg _) zero_le_one
              _ = ‖sys.tailProj N‖ * ‖g‖ := one_mul _
          have hint_cont : ContinuousOn
              (fun s ↦ Real.exp (-min 1 (-(sys.eigval N + μ)) * ((t : ℝ) - s)) *
                ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖) (Icc 0 (t : ℝ)) :=
            ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
              (hcont.mono Icc_subset_Ici_self).norm
          have hint_le : (∫ s in Ioc (0 : ℝ) (t : ℝ),
              Real.exp (-min 1 (-(sys.eigval N + μ)) * ((t : ℝ) - s)) *
                ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖) ≤
              (‖C_tail‖ * ‖sys.modalProj N‖ * Real.exp (‖L_fin‖ * (t : ℝ)) * ‖g‖) * (t : ℝ) := by
            refine setIntegral_Ioc_mono_bound t.2 (by positivity)
              (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
            have hexp1 : Real.exp (-min 1 (-(sys.eigval N + μ)) * ((t : ℝ) - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (le_min zero_le_one (neg_nonneg.mpr hass.stable_threshold.le)))
                (sub_nonneg.mpr hs.2))
            have hb_fin := StronglyContinuousSemigroup.ofBounded_hasGrowthBound L_fin
            have hfin_s : ‖T_fin.realOperator s‖ ≤ Real.exp (‖L_fin‖ * (t : ℝ)) := by
              calc ‖T_fin.realOperator s‖ ≤ 1 * Real.exp (‖L_fin‖ * s) := hb_fin.bound s hs.1.le
                _ = Real.exp (‖L_fin‖ * s) := one_mul _
                _ ≤ Real.exp (‖L_fin‖ * (t : ℝ)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _))
            calc Real.exp (-min 1 (-(sys.eigval N + μ)) * ((t : ℝ) - s)) *
                    ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖
                ≤ 1 * (‖C_tail‖ * (‖T_fin.realOperator s‖ * ‖sys.modalProj N g‖)) :=
                  mul_le_mul hexp1 ((C_tail.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left
                      ((T_fin.realOperator s).le_opNorm _) (norm_nonneg _)))
                    (norm_nonneg _) zero_le_one
              _ ≤ 1 * (‖C_tail‖ * (Real.exp (‖L_fin‖ * (t : ℝ)) * (‖sys.modalProj N‖ * ‖g‖))) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
                    zero_le_one
                  exact mul_le_mul hfin_s ((sys.modalProj N).le_opNorm g) (norm_nonneg _)
                    (Real.exp_nonneg _)
              _ = ‖C_tail‖ * ‖sys.modalProj N‖ * Real.exp (‖L_fin‖ * (t : ℝ)) * ‖g‖ := by ring
          calc ‖T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
                  (sys.tailProj N g) (t : ℝ)‖
              ≤ 1 * Real.exp (-min 1 (-(sys.eigval N + μ)) * (t : ℝ)) * ‖sys.tailProj N g‖ +
                1 * ∫ s in Ioc (0 : ℝ) (t : ℝ),
                  Real.exp (-min 1 (-(sys.eigval N + μ)) * ((t : ℝ) - s)) *
                    ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖ := hdu
            _ ≤ ‖sys.tailProj N‖ * ‖g‖ +
                (‖C_tail‖ * ‖sys.modalProj N‖ * Real.exp (‖L_fin‖ * (t : ℝ)) * ‖g‖) * (t : ℝ) := by
                rw [one_mul, one_mul]; exact add_le_add hfirst hint_le
            _ ≤ (‖sys.tailProj N‖ + ‖C_tail‖ * ‖sys.modalProj N‖ *
                  Real.exp (‖L_fin‖ * (t : ℝ)) * (t : ℝ) + 1) * ‖g‖ := by
                have := norm_nonneg g; nlinarith
  have hF_apply : ∀ (t : ℝ≥0) (g : H), F_op t g =
      sys.modalEmbed N (T_fin t (sys.modalProj N g)) +
        T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
          (sys.tailProj N g) (t : ℝ) := fun _ _ ↦ rfl
  have hP_F : ∀ (t : ℝ≥0) (g : H), sys.modalProj N (F_op t g) = T_fin t (sys.modalProj N g) := by
    intro t g
    rw [hF_apply, map_add, hP_modal,
      hP_duhamel (sys.modalProj N g) (sys.tailProj N g) (t : ℝ) t.2]
    have h0 : sys.modalProj N (T_tail.realOperator (t : ℝ) (sys.tailProj N g)) = 0 := by
      rw [← hQ_T_tail (t : ℝ) t.2 g, hP_Q]
    rw [h0, add_zero]
  have hQ_F : ∀ (t : ℝ≥0) (g : H), sys.tailProj N (F_op t g) =
      T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
        (sys.tailProj N g) (t : ℝ) := by
    intro t g
    rw [hF_apply, map_add, hQ_modal, zero_add,
      hQ_duhamel (sys.modalProj N g) (sys.tailProj N g) (t : ℝ) t.2]
    have hQQ : sys.tailProj N (sys.tailProj N g) = sys.tailProj N g := by
      apply sys.φ.repr.injective
      ext k
      rw [sys.repr_tailProj_apply, sys.repr_tailProj_apply]
      by_cases hk : k < N <;> simp [hk]
    rw [hQQ]
  let T_cl : StronglyContinuousSemigroup H :=
    { toFun := F_op
      map_zero' := by
        ext g
        simp only [hF_apply, T_fin.map_zero, NNReal.coe_zero, T_tail.duhamel_zero_right,
          ContinuousLinearMap.id_apply, tailProj_apply]
        abel
      map_add' := fun s t ↦ by
        ext g
        have hcont : ContinuousOn
            (fun r ↦ C_tail (T_fin.realOperator r (sys.modalProj N g))) (Ici 0) :=
          C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
        rw [hF_apply (s + t), ContinuousLinearMap.comp_apply, hF_apply s, hP_F t g, hQ_F t g,
          T_fin.map_add, ContinuousLinearMap.comp_apply, NNReal.coe_add, add_comm (s : ℝ) (t : ℝ)]
        congr 1
        refine (T_tail.duhamel_add_eq_duhamel_shift hcont (sys.tailProj N g) t.2 s.2).trans ?_
        simp only [T_tail.duhamel_apply]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        have hT_fin_coe : ∀ q : ℝ≥0, T_fin.realOperator (NNReal.toReal q) = T_fin q := fun q ↦ by
          rw [StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]
        rw [add_comm _ r, T_fin.realOperator_add_apply r _ hr.1.le t.2]
        congr 4
        exact hT_fin_coe t
      continuousAt_zero' := fun g ↦ by
        have h1 : ContinuousAt (fun t : ℝ≥0 ↦ sys.modalEmbed N (T_fin t (sys.modalProj N g))) 0 :=
          (sys.modalEmbed N).continuous.continuousAt.comp (T_fin.continuousAt_zero _)
        have hcont : ContinuousOn
            (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g))) (Ici 0) :=
          C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
        have h0 : ContinuousWithinAt
            (T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
              (sys.tailProj N g)) (Ici 0) 0 :=
          T_tail.continuousOn_duhamel hcont (sys.tailProj N g) 0 le_rfl
        have ht0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 0) (𝓝[Ici 0] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            NNReal.continuous_coe.continuousAt (Eventually.of_forall fun t ↦ t.2)
        have h2 : ContinuousAt (fun t : ℝ≥0 ↦
            T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
              (sys.tailProj N g) (t : ℝ)) 0 := h0.tendsto.comp ht0
        have hsum_cont : ContinuousAt (fun t : ℝ≥0 ↦
            sys.modalEmbed N (T_fin t (sys.modalProj N g)) +
              T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
                (sys.tailProj N g) (t : ℝ)) 0 := ContinuousAt.add h1 h2
        simpa [hF_apply, T_fin.map_zero] using hsum_cont }
  obtain ⟨ω_fin, M_fin, hω_fin, hM_fin_ge1, hb_fin⟩ := hasGrowthBound_ofBounded_matrix M_cl hhurw
  let δ_tail : ℝ := min 1 (-(sys.eigval N + μ))
  have hδ_tail : 0 < δ_tail := lt_min zero_lt_one (neg_pos.mpr hass.stable_threshold)
  have hb_tail : T_tail.HasGrowthBound (-δ_tail) 1 := sys.shiftedTailSemigroup_hasGrowthBound hass
  let δ : ℝ := min ω_fin δ_tail
  have hδ : 0 < δ := lt_min hω_fin hδ_tail
  let ω : ℝ := δ / 2
  have hω : 0 < ω := half_pos hδ
  let M : ℝ := ‖sys.modalEmbed N‖ * M_fin * ‖sys.modalProj N‖ + ‖sys.tailProj N‖ +
    ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * (2 / δ) + 1
  have hM : 1 ≤ M := by
    have hM_fin_nn : 0 ≤ M_fin := zero_le_one.trans hM_fin_ge1
    have : 0 ≤ ‖sys.modalEmbed N‖ * M_fin * ‖sys.modalProj N‖ + ‖sys.tailProj N‖ +
        ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * (2 / δ) := by positivity
    dsimp [M]; linarith
  refine ⟨T_cl, ω, M, hω, hM, StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ ?_,
    fun u ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _)) fun g ↦ ?_
    have hT_cl_apply : ∀ (q : ℝ≥0) (y : H), T_cl q y = F_op q y := fun _ _ ↦ rfl
    rw [StronglyContinuousSemigroup.realOperator_def, hT_cl_apply, hF_apply, Real.coe_toNNReal t ht]
    have hM_fin_nn : 0 ≤ M_fin := zero_le_one.trans hM_fin_ge1
    have h1 : ‖sys.modalEmbed N (T_fin t.toNNReal (sys.modalProj N g))‖ ≤
        (‖sys.modalEmbed N‖ * M_fin * ‖sys.modalProj N‖) * Real.exp (-ω * t) * ‖g‖ := by
      have hfin_t : ‖T_fin.realOperator t‖ ≤ M_fin * Real.exp (-ω * t) :=
        (hb_fin.bound t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right
            (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_left ω_fin δ_tail))) ht)) hM_fin_nn)
      calc ‖sys.modalEmbed N (T_fin t.toNNReal (sys.modalProj N g))‖
          ≤ ‖sys.modalEmbed N‖ * (‖T_fin.realOperator t‖ * ‖sys.modalProj N g‖) := by
              rw [← StronglyContinuousSemigroup.realOperator_def]
              exact ((sys.modalEmbed N).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((T_fin.realOperator t).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖sys.modalEmbed N‖ * ((M_fin * Real.exp (-ω * t)) * (‖sys.modalProj N‖ * ‖g‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hfin_t ((sys.modalProj N).le_opNorm g) (norm_nonneg _)
                  (mul_nonneg hM_fin_nn (Real.exp_nonneg _))) (norm_nonneg _)
        _ = (‖sys.modalEmbed N‖ * M_fin * ‖sys.modalProj N‖) * Real.exp (-ω * t) * ‖g‖ := by ring
    have hcont : ContinuousOn (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g))) (Ici 0) :=
      C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
    have hdu := T_tail.norm_duhamel_le hb_tail hcont (sys.tailProj N g) ht
    have hint_cont : ContinuousOn
        (fun s ↦ Real.exp (-δ_tail * (t - s)) *
          ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖) (Icc 0 t) :=
      ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
        (hcont.mono Icc_subset_Ici_self).norm
    have hint_le : (∫ s in Ioc (0 : ℝ) t,
        Real.exp (-δ_tail * (t - s)) * ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖) ≤
        (‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ * Real.exp (-δ * t)) * t := by
      refine setIntegral_Ioc_mono_bound ht (by positivity)
        (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
      have hea : Real.exp (-δ_tail * (t - s)) ≤ Real.exp (-δ * (t - s)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_right ω_fin δ_tail)) (sub_nonneg.mpr hs.2))
      have hCs : ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖ ≤
          ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * Real.exp (-δ * s) * ‖g‖ := by
        have hfin_s : ‖T_fin.realOperator s‖ ≤ M_fin * Real.exp (-δ * s) :=
          (hb_fin.bound s hs.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ω_fin δ_tail)) hs.1.le))
            hM_fin_nn)
        calc ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖
            ≤ ‖C_tail‖ * (‖T_fin.realOperator s‖ * ‖sys.modalProj N g‖) :=
              (C_tail.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((T_fin.realOperator s).le_opNorm _) (norm_nonneg _))
          _ ≤ ‖C_tail‖ * ((M_fin * Real.exp (-δ * s)) * (‖sys.modalProj N‖ * ‖g‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hfin_s ((sys.modalProj N).le_opNorm g) (norm_nonneg _)
                  (mul_nonneg hM_fin_nn (Real.exp_nonneg _))) (norm_nonneg _)
          _ = ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * Real.exp (-δ * s) * ‖g‖ := by ring
      calc Real.exp (-δ_tail * (t - s)) * ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖
          ≤ Real.exp (-δ * (t - s)) *
              (‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * Real.exp (-δ * s) * ‖g‖) :=
            mul_le_mul hea hCs (norm_nonneg _) (Real.exp_nonneg _)
        _ = ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ *
              (Real.exp (-δ * (t - s)) * Real.exp (-δ * s)) := by ring
        _ = ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ * Real.exp (-δ * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have h2 : ‖T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
            (sys.tailProj N g) t‖ ≤
        (‖sys.tailProj N‖ + ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * (2 / δ)) *
          Real.exp (-ω * t) * ‖g‖ := by
      have hea_t : Real.exp (-δ_tail * t) ≤ Real.exp (-ω * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_right ω_fin δ_tail))) ht)
      have htime := time_mul_exp_neg_le hδ ht
      calc ‖T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
              (sys.tailProj N g) t‖
          ≤ 1 * Real.exp (-δ_tail * t) * ‖sys.tailProj N g‖ +
            1 * ∫ s in Ioc (0 : ℝ) t,
              Real.exp (-δ_tail * (t - s)) *
                ‖C_tail (T_fin.realOperator s (sys.modalProj N g))‖ := hdu
        _ ≤ ‖sys.tailProj N‖ * Real.exp (-ω * t) * ‖g‖ +
            (‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ * Real.exp (-δ * t)) * t := by
            rw [one_mul, one_mul]
            refine add_le_add ?_ hint_le
            calc Real.exp (-δ_tail * t) * ‖sys.tailProj N g‖
                ≤ Real.exp (-ω * t) * (‖sys.tailProj N‖ * ‖g‖) :=
                  mul_le_mul hea_t ((sys.tailProj N).le_opNorm g) (norm_nonneg _)
                    (Real.exp_nonneg _)
              _ = ‖sys.tailProj N‖ * Real.exp (-ω * t) * ‖g‖ := by ring
        _ = ‖sys.tailProj N‖ * Real.exp (-ω * t) * ‖g‖ +
            ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ * (t * Real.exp (-δ * t)) := by ring
        _ ≤ ‖sys.tailProj N‖ * Real.exp (-ω * t) * ‖g‖ +
            ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * ‖g‖ * ((2 / δ) * Real.exp (-ω * t)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left htime (by positivity))
        _ = (‖sys.tailProj N‖ + ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * (2 / δ)) *
              Real.exp (-ω * t) * ‖g‖ := by ring
    calc ‖sys.modalEmbed N (T_fin t.toNNReal (sys.modalProj N g)) +
            T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
              (sys.tailProj N g) t‖
        ≤ ‖sys.modalEmbed N (T_fin t.toNNReal (sys.modalProj N g))‖ +
          ‖T_tail.duhamel (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N g)))
            (sys.tailProj N g) t‖ := norm_add_le _ _
      _ ≤ (‖sys.modalEmbed N‖ * M_fin * ‖sys.modalProj N‖) * Real.exp (-ω * t) * ‖g‖ +
          (‖sys.tailProj N‖ + ‖C_tail‖ * M_fin * ‖sys.modalProj N‖ * (2 / δ)) *
            Real.exp (-ω * t) * ‖g‖ := add_le_add h1 h2
      _ ≤ M * Real.exp (-ω * t) * ‖g‖ := by
          have : 0 ≤ Real.exp (-ω * t) * ‖g‖ := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
          dsimp [M]; nlinarith
  · let rhs : H := sys.opA u + μ • u.val + sys.stateFeedbackPerturbation hθ L_N u.val
    let S_lp := StronglyContinuousSemigroup.ofLpMultiplication (p := 2) ENNReal.ofNat_ne_top
      (fun k : ℕ ↦ -sys.shiftedTailRate μ N k) δ_tail
      (fun k ↦ by linarith [sys.shiftedTailRate_le_neg_gap hass k])
    have hu_dom : Summable fun k : ℕ ↦ (sys.φ.repr (sys.opA u + μ • u.val) k) ^ 2 := by
      have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
        (sys.φ.repr (sys.opA u + μ • u.val)).mem
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
    have htail_mem_lp : sys.φ.repr (sys.tailProj N u.val) ∈ S_lp.domain := by
      rw [StronglyContinuousSemigroup.ofLpMultiplication_mem_domain_iff,
        memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hshift : Summable fun k : ℕ ↦ (sys.φ.repr (sys.opA u + μ • u.val) (k + N)) ^ 2 :=
        hu_dom.comp_injective (add_left_injective N)
      rw [← summable_nat_add_iff N]
      refine hshift.congr fun k ↦ ?_
      have hk : ¬(k + N < N) := by omega
      rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sys.repr_opA_apply, sys.repr_tailProj_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, shiftedTailRate,
        hk, ↓reduceIte]
      ring
    have htail_dom : sys.tailProj N u.val ∈
        (S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv).domain :=
      (S_lp.mem_similar_domain_iff sys.φ.repr.symm.toContinuousLinearEquiv _).mpr htail_mem_lp
    have htail_gen_eq : (S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv).generator
        ⟨sys.tailProj N u.val,
          ((S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv).generator_domain ▸ htail_dom)⟩ =
        sys.tailProj N (sys.opA u + μ • u.val) := by
      refine (S_lp.similar_generator_apply
        sys.φ.repr.symm.toContinuousLinearEquiv htail_dom).trans ?_
      apply sys.φ.repr.injective
      ext k
      have hlp_gen := StronglyContinuousSemigroup.ofLpMultiplication_generator_apply_apply
        (p := 2) ENNReal.ofNat_ne_top (fun k : ℕ ↦ -sys.shiftedTailRate μ N k) δ_tail
        (fun k ↦ by linarith [sys.shiftedTailRate_le_neg_gap hass k])
        ⟨sys.φ.repr (sys.tailProj N u.val),
          by rw [StronglyContinuousSemigroup.generator_domain]; exact htail_mem_lp⟩ k
      have hsymm : sys.φ.repr.symm.toContinuousLinearEquiv.symm (sys.tailProj N u.val) =
          sys.φ.repr (sys.tailProj N u.val) := rfl
      have hcoe : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2,
          sys.φ.repr (sys.φ.repr.symm.toContinuousLinearEquiv y) = y := fun y ↦
        sys.φ.repr.apply_symm_apply y
      rw [hcoe]
      have harg : (⟨sys.φ.repr.symm.toContinuousLinearEquiv.symm (sys.tailProj N u.val),
          by rw [StronglyContinuousSemigroup.generator_domain]
             exact (S_lp.mem_similar_domain_iff sys.φ.repr.symm.toContinuousLinearEquiv _).mp
               htail_dom⟩ : S_lp.generator.domain) =
          ⟨sys.φ.repr (sys.tailProj N u.val),
            by rw [StronglyContinuousSemigroup.generator_domain]; exact htail_mem_lp⟩ :=
        Subtype.ext hsymm
      rw [harg, hlp_gen, sys.repr_tailProj_apply, sys.repr_tailProj_apply, shiftedTailRate]
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte, mul_zero]
      · rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, sys.repr_opA_apply]
        simp only [hk, ↓reduceIte, neg_neg, add_mul]
    have htail_tendsto : Tendsto
        (fun t : ℝ ↦ (1 / t) •
          ((S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv).realOperator t
            (sys.tailProj N u.val) - sys.tailProj N u.val))
        (𝓝[>] (0 : ℝ)) (𝓝 (sys.tailProj N (sys.opA u + μ • u.val))) :=
      htail_gen_eq ▸ (S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv).generator_tendsto
        ⟨sys.tailProj N u.val, htail_dom⟩
    have hfin_slope : Tendsto
        (fun t : ℝ ↦ (1 / t) •
          (sys.modalEmbed N (T_fin.realOperator t (sys.modalProj N u.val)) -
            sys.modalEmbed N (sys.modalProj N u.val)))
        (𝓝[>] (0 : ℝ)) (𝓝 (sys.modalEmbed N (L_fin (sys.modalProj N u.val)))) := by
      dsimp only [T_fin]
      have hs0 := (StronglyContinuousSemigroup.ofBounded L_fin).generator_tendsto
        ⟨sys.modalProj N u.val, StronglyContinuousSemigroup.mem_ofBounded_domain L_fin _⟩
      have hgen_pt : ∀ hx : (sys.modalProj N) u.val ∈
          (StronglyContinuousSemigroup.ofBounded L_fin).generator.domain,
          (StronglyContinuousSemigroup.ofBounded L_fin).generator
            ⟨(sys.modalProj N) u.val, hx⟩ = L_fin ((sys.modalProj N) u.val) := by
        rw [StronglyContinuousSemigroup.ofBounded_generator]
        intro _
        rfl
      rw [hgen_pt] at hs0
      refine ((sys.modalEmbed N).continuous.tendsto _ |>.comp hs0).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [Function.comp_apply]
      rw [← map_sub, ← map_smul]
    have htail_slope2 : Tendsto
        (fun t : ℝ ↦ (1 / t) •
          ∫ s in Ioc 0 t, T_tail.realOperator (t - s)
            (C_tail (T_fin.realOperator s (sys.modalProj N u.val))))
        (𝓝[>] (0 : ℝ)) (𝓝 (C_tail (sys.modalProj N u.val))) := by
      have hcont : ContinuousOn
          (fun s ↦ C_tail (T_fin.realOperator s (sys.modalProj N u.val))) (Ici 0) :=
        C_tail.continuous.comp_continuousOn (T_fin.realOperator_continuousOn_Ici _)
      simpa [T_fin.realOperator_zero_apply] using tendsto_one_div_smul_integral_duhamel T_tail hcont
    have hrhs_eq : sys.modalEmbed N (L_fin (sys.modalProj N u.val)) +
        sys.tailProj N (sys.opA u + μ • u.val) +
        C_tail (sys.modalProj N u.val) = rhs := by
      have hfb_modal :
          sys.stateFeedbackPerturbation hθ L_N (sys.modalEmbed N (sys.modalProj N u.val)) =
            sys.stateFeedbackPerturbation hθ L_N u.val := by
        simp only [stateFeedbackPerturbation_apply, feedbackFunctional_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [← sys.φ.repr_apply_apply, ← sys.φ.repr_apply_apply,
          ← sys.modalProj_apply N, ← sys.modalProj_apply N, sys.modalProj_modalEmbed]
      apply sys.φ.repr.injective
      ext k
      simp only [rhs, C_tail, ContinuousLinearMap.comp_apply, hfb_modal, tailProj_apply,
        map_add, map_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
      by_cases hk : k < N
      · have hmod_k : sys.φ.repr (sys.modalEmbed N (L_fin (sys.modalProj N u.val))) k =
            L_fin (sys.modalProj N u.val) ⟨k, hk⟩ := by
          classical
          simp only [modalEmbed_apply, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sys.φ.repr_self, lp.single_apply]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hjk
            have hne : j.1 ≠ k := fun _h ↦ hjk (Fin.ext _h)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hmod_proj : ∀ g : H,
            sys.φ.repr (sys.modalEmbed N (sys.modalProj N g)) k = sys.φ.repr g k := fun g ↦ by
          classical
          simp only [modalEmbed_apply, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sys.φ.repr_self, lp.single_apply,
            modalProj_apply]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hjk
            have hne : j.1 ≠ k := fun _h ↦ hjk (Fin.ext _h)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp only [hmod_k, hmod_proj]
        have hL_entry : L_fin (sys.modalProj N u.val) ⟨k, hk⟩ =
            sys.φ.repr (sys.opA u) k + sys.φ.repr (μ • u.val) k +
              sys.φ.repr (sys.stateFeedbackPerturbation hθ L_N u.val) k := by
          change (M_cl.mulVec (sys.modalProj N u.val)) ⟨k, hk⟩ = _
          simp only [M_cl, Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul,
            Finset.sum_add_distrib]
          have hdiag : (∑ j : Fin N,
              sys.unstableLambdaMatrix μ N ⟨k, hk⟩ j * sys.modalProj N u.val j) =
              sys.φ.repr (sys.opA u) k + sys.φ.repr (μ • u.val) k := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp [unstableLambdaMatrix_apply, modalProj_apply, sys.repr_opA_apply]
              ring
            · intro j _ hjk
              simp [unstableLambdaMatrix_apply, hjk.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hoff : (∑ j : Fin N,
              (sys.unstableInputMatrix hθ N * L_N) ⟨k, hk⟩ j * sys.modalProj N u.val j) =
              sys.φ.repr (sys.stateFeedbackPerturbation hθ L_N u.val) k := by
            simp only [unstableInputMatrix_apply, Matrix.mul_apply, modalProj_apply,
              stateFeedbackPerturbation_apply, feedbackFunctional_apply, map_sum, map_smul,
              lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sys.φ.repr_apply_apply (sys.P_phi hθ i) k,
              sys.φ.repr_apply_apply u.val j,
              real_inner_comm (sys.P_phi hθ i) (sys.φ k)]
            ring
          rw [hdiag, hoff]
        linarith
      · have hmod_zero : ∀ w : Fin N → ℝ, sys.φ.repr (sys.modalEmbed N w) k = 0 := fun w ↦ by
          classical
          simp only [modalEmbed_apply, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sys.φ.repr_self, lp.single_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ k := fun _h ↦ hk (_h ▸ j.2)
          simp [hne]
        simp only [hmod_zero]
        ring
    have htotal_slope : Tendsto
        (fun t : ℝ ↦ (1 / t) • (T_cl.realOperator t u.val - u.val))
        (𝓝[>] (0 : ℝ)) (𝓝 rhs) := by
      rw [← hrhs_eq]
      refine ((hfin_slope.add htail_tendsto).add htail_slope2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_nn : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have hT_cl_apply : ∀ (q : ℝ≥0) (y : H), T_cl q y = F_op q y := fun _ _ ↦ rfl
      have hT_tail_eq :
          (S_lp.similar sys.φ.repr.symm.toContinuousLinearEquiv) = T_tail := rfl
      simp only [hT_tail_eq, StronglyContinuousSemigroup.realOperator_def, hT_cl_apply, hF_apply,
        Real.coe_toNNReal t ht_nn, T_tail.duhamel_apply]
      have hu_split : u.val = sys.modalEmbed N (sys.modalProj N u.val) + sys.tailProj N u.val := by
        simp [tailProj_apply]
      rw [← smul_add, ← smul_add]
      congr 1
      conv_rhs => rhs; rw [hu_split]
      abel
    have hdom_cl : u.val ∈ T_cl.domain :=
      (T_cl.mem_domain_iff_tendsto u.val).mpr ⟨rhs, htotal_slope⟩
    have hdom_gen : u.val ∈ T_cl.generator.domain := by
      rw [T_cl.generator_domain]; exact hdom_cl
    exact ⟨hdom_gen, T_cl.generator_eq_of_tendsto hdom_cl htotal_slope⟩

end SpectralTruncation

end MixedLaplacianControlSystem

end Papers.arxiv_2203_12847
