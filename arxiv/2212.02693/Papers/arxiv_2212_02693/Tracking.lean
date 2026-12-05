module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02693.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Online Conceptual Primal-Dual Equilibrium Tracking

Formalization of the conceptual online primal-dual tracking algorithm and its convergence theory
from *Online Saddle Point Tracking with Decision-Dependent Data* (`arXiv:2212.02693`), Section 3.1
(`preprint.tex`; no separate version metadata file is present in
`arXiv:2212.02693`):

* **Algorithmic map and trajectory (`Papers.arxiv_2212_02693.primalDualMap`,
  `Papers.arxiv_2212_02693.primalDualSeq`)**: the projected forward-backward update
  $\mathcal{G}_t(z) = \Pi_{\mathcal{Z}_t}(z - \eta G_t(z))$ and generated trajectory
  $z_{t+1} = \mathcal{G}_t(z_t)$.
* **Assumption 5 (`Papers.arxiv_2212_02693.BoundedDrift`)**: uniform bound
  $\|\bar{z}_{t+1} - \bar{z}_t\| \le \Delta$ ($\Delta > 0$) on the equilibrium trajectory drift.
* **Proposition 3.1 (`Papers.arxiv_2212_02693.isEquilibriumPoint_iff_eq_primalDualMap`)**:
  fixed-point characterization $\bar{z}_t = \mathcal{G}_t(\bar{z}_t)$ of equilibrium points.
* **Shared one-step perturbed contraction
  (`Papers.arxiv_2212_02693.norm_hilbertProjection_sub_le_of_step`)**: perturbation-aware
  contraction bound
  $\|\Pi_{\mathcal{Z}_t}(z - \eta v) - \bar{z}_t\| \le \alpha \|z - \bar{z}_t\| +
  \eta \|v - G_t(z)\|$ reused for both exact and stochastic primal-dual tracking.
* **Theorem 3.2 (`Papers.arxiv_2212_02693.norm_primalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.limsup_norm_primalDualSeq_sub_le`)**: finite-time geometric
  contraction plus asymptotic tracking radius $(1 - \alpha)^{-1} \Delta$.

## Main declarations

* `Papers.arxiv_2212_02693.primalDualMap`, `Papers.arxiv_2212_02693.primalDualMap_def`,
  `Papers.arxiv_2212_02693.primalDualMap_mem`.
* `Papers.arxiv_2212_02693.primalDualSeq`, `Papers.arxiv_2212_02693.primalDualSeq_zero`,
  `Papers.arxiv_2212_02693.primalDualSeq_succ`.
* `Papers.arxiv_2212_02693.BoundedDrift`, `Papers.arxiv_2212_02693.boundedDrift_def`,
  `Papers.arxiv_2212_02693.boundedDrift_iff`, `Papers.arxiv_2212_02693.BoundedDrift.pos`,
  `Papers.arxiv_2212_02693.BoundedDrift.norm_sub_le`.
* `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_eq_primalDualMap`: Proposition 3.1.
* `Papers.arxiv_2212_02693.contraction_factor_props`,
  `Papers.arxiv_2212_02693.norm_hilbertProjection_sub_le_of_step`.
* `Papers.arxiv_2212_02693.norm_primalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.limsup_norm_primalDualSeq_sub_le`: Theorem 3.2.

## Source correspondence

* Section 2.1, Assumption 5:
  `Papers.arxiv_2212_02693.BoundedDrift`.
* Section 3.1 (`\eqref{eqn:primal_dual_map}`): `Papers.arxiv_2212_02693.primalDualMap`,
  `Papers.arxiv_2212_02693.primalDualSeq`.
* Section 3.1, Proposition 3.1:
  `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_eq_primalDualMap`.
* Section 3.1, Theorem 3.2:
  `Papers.arxiv_2212_02693.norm_primalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.limsup_norm_primalDualSeq_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Assumption 5 and algorithmic maps -/

section BoundedDriftDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Assumption 5 (Bounded Drift)**: there exists `Δ > 0` such that the equilibrium sequence drift
`‖zBar (t + 1) - zBar t‖ ≤ Δ` for all `t : ℕ`. -/
def BoundedDrift (zBar : ℕ → WithLp 2 (E × F)) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ t : ℕ, ‖zBar (t + 1) - zBar t‖ ≤ Δ

/-- Definitional unfolding of `Papers.arxiv_2212_02693.BoundedDrift`. -/
theorem boundedDrift_def (zBar : ℕ → WithLp 2 (E × F)) (Δ : ℝ) :
    BoundedDrift zBar Δ = (0 < Δ ∧ ∀ t : ℕ, ‖zBar (t + 1) - zBar t‖ ≤ Δ) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2212_02693.BoundedDrift`. -/
@[simp, grind =]
theorem boundedDrift_iff {zBar : ℕ → WithLp 2 (E × F)} {Δ : ℝ} :
    BoundedDrift zBar Δ ↔ 0 < Δ ∧ ∀ t : ℕ, ‖zBar (t + 1) - zBar t‖ ≤ Δ :=
  Iff.rfl

/-- Strict positivity of the drift bound `Δ` in `Papers.arxiv_2212_02693.BoundedDrift`. -/
theorem BoundedDrift.pos {zBar : ℕ → WithLp 2 (E × F)} {Δ : ℝ} (h : BoundedDrift zBar Δ) :
    0 < Δ :=
  h.1

/-- Stepwise equilibrium drift bound extracted from `Papers.arxiv_2212_02693.BoundedDrift`. -/
theorem BoundedDrift.norm_sub_le {zBar : ℕ → WithLp 2 (E × F)} {Δ : ℝ}
    (h : BoundedDrift zBar Δ) (t : ℕ) :
    ‖zBar (t + 1) - zBar t‖ ≤ Δ :=
  h.2 t

end BoundedDriftDefs

section PrimalDualDefs

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace M]

/-- The conceptual primal-dual algorithmic map
$\mathcal{G}_t(z) = \Pi_{\mathcal{Z}_t}(z - \eta G_t(z))$. -/
noncomputable def primalDualMap (X : Set E) (Y : Set F) (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  GameTheory.hilbertProjection (saddleProdSet X Y)
    (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
    (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
    (convex_saddleProdSet hX_conv hY_conv)
    (z - η • gradMap f D z)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.primalDualMap`. -/
theorem primalDualMap_def (X : Set E) (Y : Set F) (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (z : WithLp 2 (E × F)) :
    primalDualMap X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z =
      GameTheory.hilbertProjection (saddleProdSet X Y)
        (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
        (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
        (convex_saddleProdSet hX_conv hY_conv)
        (z - η • gradMap f D z) :=
  rfl

/-- Every iterate of `Papers.arxiv_2212_02693.primalDualMap` belongs to `saddleProdSet X Y`. -/
theorem primalDualMap_mem (X : Set E) (Y : Set F) (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (z : WithLp 2 (E × F)) :
    primalDualMap X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z ∈
      saddleProdSet X Y :=
  GameTheory.hilbertProjection_mem (saddleProdSet X Y) _ _ _ _

/-- Trajectory generated by the conceptual online primal-dual iteration `z_{t+1} = 𝒢_t(z_t)`. -/
noncomputable def primalDualSeq (X : ℕ → Set E) (Y : ℕ → Set F) (f : ℕ → E → F → M → ℝ)
    (D : ℕ → WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) : ℕ → WithLp 2 (E × F)
  | 0 => z₀
  | t + 1 => primalDualMap (X t) (Y t) (f t) (D t) η
      (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
      (primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t)

/-- Initial iterate of `Papers.arxiv_2212_02693.primalDualSeq`. -/
@[simp, grind =]
theorem primalDualSeq_zero (X : ℕ → Set E) (Y : ℕ → Set F) (f : ℕ → E → F → M → ℝ)
    (D : ℕ → WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) :
    primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 0 = z₀ :=
  rfl

/-- Successor recurrence for `Papers.arxiv_2212_02693.primalDualSeq`. -/
@[simp, grind =]
theorem primalDualSeq_succ (X : ℕ → Set E) (Y : ℕ → Set F) (f : ℕ → E → F → M → ℝ)
    (D : ℕ → WithLp 2 (E × F) → Measure M) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) (t : ℕ) :
    primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ (t + 1) =
      primalDualMap (X t) (Y t) (f t) (D t) η
        (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
        (primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t) :=
  rfl

end PrimalDualDefs

/-! ### Proposition 3.1, perturbed contraction lemma, and Theorem 3.2 -/

section TrackingTheorems

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]

/-- **Proposition 3.1 (Fixed Point Characterization)**: under Assumptions 1–4, `ε * L < γ`, and
step size `0 < η`, a point `zBar` is an equilibrium point if and only if it is a fixed point of
the conceptual primal-dual map `primalDualMap`. -/
theorem isEquilibriumPoint_iff_eq_primalDualMap {γ L ε η : ℝ} {X : Set E} {Y : Set F}
    {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    (hD : Performative.IsEpsilonSensitive D ε)
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hintf : ∀ (z' : WithLp 2 (E × F)) (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z'))
    (hlt : ε * L < γ) (hη : 0 < η) {zBar : WithLp 2 (E × F)} :
    IsEquilibriumPoint X Y f D zBar ↔
      zBar = primalDualMap X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv zBar := by
  have hγ : 0 ≤ γ := (mul_nonneg hD.nonneg hf₂.1).trans hlt.le
  rw [isEquilibriumPoint_iff_isVariationalInequalitySol hX_ne hX_comp hX_conv hY_ne hY_comp
    hY_conv hf₁ hf₂ hγ hprob hD_mom hintf]
  rw [GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
    (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
    (convex_saddleProdSet hX_conv hY_conv) hη]
  exact eq_comm

/-- Step-size consequences under `ε * L < γ`, `0 ≤ L`, and
`0 < η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2))`:
yields `0 < L`, `0 < γ - ε * L`, `0 < Real.sqrt (1 - η * (γ - ε * L)) < 1`, and
`η ≤ (γ - ε * L) / ((1 + ε) * L) ^ 2`. -/
theorem contraction_factor_props {γ L ε η : ℝ} (hL0 : 0 ≤ L)
    (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2))) :
    let α := Real.sqrt (1 - η * (γ - ε * L))
    0 < L ∧ 0 < γ - ε * L ∧ 0 < α ∧ α < 1 ∧
      η ≤ (γ - ε * L) / ((1 + ε) * L) ^ 2 := by
  have hγ_hat : 0 < γ - ε * L := sub_pos.mpr hlt
  have hη₁ : η < 1 / (γ - ε * L) := hη_lt.trans_le (min_le_left _ _)
  have hη₂ : η < (γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2) := hη_lt.trans_le (min_le_right _ _)
  have hL_ne : L ≠ 0 := by
    rintro rfl
    simp only [zero_pow two_ne_zero, mul_zero, div_zero] at hη₂
    linarith
  have hL_pos : 0 < L := lt_of_le_of_ne hL0 hL_ne.symm
  have hmul_lt : η * (γ - ε * L) < 1 := (lt_div_iff₀ hγ_hat).mp (by simpa only [one_div] using hη₁)
  have hmul_pos : 0 < η * (γ - ε * L) := mul_pos hη_pos hγ_hat
  have hrad_pos : 0 < 1 - η * (γ - ε * L) := sub_pos.mpr hmul_lt
  have hrad_lt : 1 - η * (γ - ε * L) < 1 := by linarith
  have hα_pos : 0 < Real.sqrt (1 - η * (γ - ε * L)) := Real.sqrt_pos.mpr hrad_pos
  have hα_lt : Real.sqrt (1 - η * (γ - ε * L)) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hrad_lt)
  have hL_hat_sq : ((1 + ε) * L) ^ 2 = (1 + ε) ^ 2 * L ^ 2 := by ring
  refine ⟨hL_pos, hγ_hat, hα_pos, hα_lt, ?_⟩
  rw [hL_hat_sq]
  exact hη₂.le

/-- **One-step perturbed primal-dual contraction**: for any vector `v`, projecting `z - η • v` onto
`saddleProdSet X Y` contracts toward the equilibrium point `zBar` with factor
`α = Real.sqrt (1 - η * (γ - ε * L))` plus the step-scaled gradient perturbation
`η * ‖v - gradMap f D z‖`. -/
theorem norm_hilbertProjection_sub_le_of_step {γ L ε η : ℝ} {X : Set E} {Y : Set F}
    {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    (hD : Performative.IsEpsilonSensitive D ε)
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hintf : ∀ (z' : WithLp 2 (E × F)) (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z'))
    (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    {zBar : WithLp 2 (E × F)} (hzBar : IsEquilibriumPoint X Y f D zBar)
    (z v : WithLp 2 (E × F)) :
    ‖GameTheory.hilbertProjection (saddleProdSet X Y)
        (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
        (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
        (convex_saddleProdSet hX_conv hY_conv) (z - η • v) - zBar‖ ≤
      Real.sqrt (1 - η * (γ - ε * L)) * ‖z - zBar‖ + η * ‖v - gradMap f D z‖ := by
  obtain ⟨hL_pos, hγ_hat, hα_pos, _, hη_step⟩ :=
    contraction_factor_props hf₂.1 hlt hη_pos hη_lt
  set L_hat : ℝ := (1 + ε) * L
  have hL_hat_pos : 0 < L_hat := mul_pos (by linarith [hD.nonneg]) hL_pos
  have hfix : zBar = primalDualMap X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv zBar :=
    (isEquilibriumPoint_iff_eq_primalDualMap hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
      hf₁ hf₂ hD hprob hD_mom hintf hlt hη_pos).mp hzBar
  have hproj_lip :
      ‖GameTheory.hilbertProjection (saddleProdSet X Y)
          (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
          (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
          (convex_saddleProdSet hX_conv hY_conv) (z - η • v) - zBar‖ ≤
        ‖(z - η • v) - (zBar - η • gradMap f D zBar)‖ := by
    conv_lhs => rw [hfix, primalDualMap_def]
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection (saddleProdSet X Y)
      (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
      (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
      (convex_saddleProdSet hX_conv hY_conv)).dist_le_mul
        (z - η • v) (zBar - η • gradMap f D zBar)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h1
  have htri : ‖(z - η • v) - (zBar - η • gradMap f D zBar)‖ ≤
      ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ + η * ‖v - gradMap f D z‖ := by
    have hrew : (z - η • v) - (zBar - η • gradMap f D zBar) =
        ((z - zBar) - η • (gradMap f D z - gradMap f D zBar)) -
          η • (v - gradMap f D z) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hrew]
    calc ‖((z - zBar) - η • (gradMap f D z - gradMap f D zBar)) - η • (v - gradMap f D z)‖
        ≤ ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ +
            ‖η • (v - gradMap f D z)‖ := norm_sub_le _ _
      _ = ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ +
            η * ‖v - gradMap f D z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
  have hmono : (γ - ε * L) * ‖z - zBar‖ ^ 2 ≤
      ⟪gradMap f D z - gradMap f D zBar, z - zBar⟫_ℝ :=
    isStronglyMonotoneOperatorOn_gradMap hf₁ hf₂ hD hD_mom hprob z (mem_univ z) zBar (mem_univ zBar)
  have hlip : ‖gradMap f D z - gradMap f D zBar‖ ≤ L_hat * ‖z - zBar‖ := by
    have h := gradMap_lipschitz hf₂ hD hD_mom hprob z zBar
    rwa [show L + ε * L = L_hat by dsimp only [L_hat]; ring] at h
  have hG_sq : ‖gradMap f D z - gradMap f D zBar‖ ^ 2 ≤ L_hat ^ 2 * ‖z - zBar‖ ^ 2 := by
    have h0 := norm_nonneg (gradMap f D z - gradMap f D zBar)
    nlinarith
  have hcoco :
      ((γ - ε * L) / 2) * ‖z - zBar‖ ^ 2 +
          ((γ - ε * L) / (2 * L_hat ^ 2)) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 ≤
        ⟪gradMap f D z - gradMap f D zBar, z - zBar⟫_ℝ := by
    have hL_hat_sq_pos : 0 < L_hat ^ 2 := sq_pos_of_pos hL_hat_pos
    have hhalf : ((γ - ε * L) / (2 * L_hat ^ 2)) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 ≤
        ((γ - ε * L) / 2) * ‖z - zBar‖ ^ 2 := by
      calc ((γ - ε * L) / (2 * L_hat ^ 2)) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2
          ≤ ((γ - ε * L) / (2 * L_hat ^ 2)) * (L_hat ^ 2 * ‖z - zBar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hG_sq (by positivity)
        _ = ((γ - ε * L) / 2) * ‖z - zBar‖ ^ 2 := by field_simp [hL_hat_pos.ne']
    linarith
  have hsq : ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ ^ 2 ≤
      (1 - η * (γ - ε * L)) * ‖z - zBar‖ ^ 2 := by
    have hexp : ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ ^ 2 =
        ‖z - zBar‖ ^ 2 - 2 * η * ⟪gradMap f D z - gradMap f D zBar, z - zBar⟫_ℝ +
          η ^ 2 * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z - zBar), norm_smul,
        Real.norm_of_nonneg hη_pos.le, mul_pow]
      ring
    have hcoef_le : η * (η - (γ - ε * L) / L_hat ^ 2) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 ≤
        0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη_pos.le (sub_nonpos.mpr hη_step)) (sq_nonneg _)
    have halg : ‖z - zBar‖ ^ 2 - 2 * η * (((γ - ε * L) / 2) * ‖z - zBar‖ ^ 2 +
          ((γ - ε * L) / (2 * L_hat ^ 2)) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2) +
          η ^ 2 * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 =
        (1 - η * (γ - ε * L)) * ‖z - zBar‖ ^ 2 +
          η * (η - (γ - ε * L) / L_hat ^ 2) * ‖gradMap f D z - gradMap f D zBar‖ ^ 2 := by
      field_simp [hL_hat_pos.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_left hcoco (by linarith : 0 ≤ 2 * η)]
  have hη₁ : η < 1 / (γ - ε * L) := hη_lt.trans_le (min_le_left _ _)
  have hrad_nonneg : 0 ≤ 1 - η * (γ - ε * L) := by
    have hmul : η * (γ - ε * L) < 1 := (lt_div_iff₀ hγ_hat).mp (by simpa only [one_div] using hη₁)
    linarith
  have hcontract : ‖(z - zBar) - η • (gradMap f D z - gradMap f D zBar)‖ ≤
      Real.sqrt (1 - η * (γ - ε * L)) * ‖z - zBar‖ := by
    have hrhs_sq : (Real.sqrt (1 - η * (γ - ε * L)) * ‖z - zBar‖) ^ 2 =
        (1 - η * (γ - ε * L)) * ‖z - zBar‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    nlinarith [norm_nonneg ((z - zBar) - η • (gradMap f D z - gradMap f D zBar)),
      mul_nonneg hα_pos.le (norm_nonneg (z - zBar))]
  exact hproj_lip.trans (htri.trans (add_le_add hcontract le_rfl))

/-- **Theorem 3.2 (Primal-Dual Tracking, finite-time bound)**: under Assumptions 1–5,
`ε * L < γ`, and step size `0 < η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2))`,
the conceptual primal-dual sequence satisfies
`‖z_t - zBar_t‖ ≤ α ^ t * ‖z₀ - zBar_0‖ + (1 - α)⁻¹ * Δ` for all `t : ℕ`, where
`α = Real.sqrt (1 - η * (γ - ε * L))`. -/
theorem norm_primalDualSeq_sub_le {γ L ε η Δ : ℝ} {X : ℕ → Set E} {Y : ℕ → Set F}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F)) (t : ℕ) :
    let α := Real.sqrt (1 - η * (γ - ε * L))
    ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t - zBar t‖ ≤
      α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ := by
  set α := Real.sqrt (1 - η * (γ - ε * L))
  obtain ⟨_, _, hα_pos, hα_lt, _⟩ :=
    contraction_factor_props (hf₂ 0).1 hlt hη_pos hη_lt
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  induction t with
  | zero =>
      simp only [primalDualSeq_zero, pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr h1α_pos.le) hdrift.pos.le)
  | succ t ih =>
      have hstep := norm_hilbertProjection_sub_le_of_step
        (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
        (hf₁ t) (hf₂ t) (hD t) (hprob t) (hD_mom t) (hintf t) hlt hη_pos hη_lt (hzBar t)
        (primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t)
        (gradMap (f t) (D t)
          (primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t))
      simp only [sub_self, norm_zero, mul_zero, add_zero] at hstep
      have htri : ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ (t + 1) -
            zBar (t + 1)‖ ≤
          ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ (t + 1) -
            zBar t‖ + ‖zBar t - zBar (t + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hdrift_t : ‖zBar t - zBar (t + 1)‖ ≤ Δ := by
        rw [norm_sub_rev]
        exact hdrift.norm_sub_le t
      have hrec : ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ (t + 1) -
            zBar (t + 1)‖ ≤
          α * ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t -
            zBar t‖ + Δ :=
        htri.trans (add_le_add hstep hdrift_t)
      have hid : α * (α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ) + Δ =
          α ^ (t + 1) * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ := by
        have hinv : α * (1 - α)⁻¹ + 1 = (1 - α)⁻¹ := by
          field_simp [h1α_pos.ne']
          ring
        calc α * (α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ) + Δ
            = (α * α ^ t) * ‖z₀ - zBar 0‖ + (α * (1 - α)⁻¹ + 1) * Δ := by ring
          _ = α ^ (t + 1) * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ := by rw [← pow_succ', hinv]
      exact hrec.trans
        ((add_le_add (mul_le_mul_of_nonneg_left ih hα_pos.le) le_rfl).trans_eq hid)

/-- **Theorem 3.2 (Asymptotic Primal-Dual Tracking)**: under the hypotheses of
`Papers.arxiv_2212_02693.norm_primalDualSeq_sub_le`,
`Filter.limsup (fun t ↦ ‖z_t - zBar_t‖) Filter.atTop ≤ (1 - α)⁻¹ * Δ`. -/
theorem limsup_norm_primalDualSeq_sub_le {γ L ε η Δ : ℝ} {X : ℕ → Set E} {Y : ℕ → Set F}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F)) :
    let α := Real.sqrt (1 - η * (γ - ε * L))
    Filter.limsup (fun t : ℕ ↦
        ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t - zBar t‖)
      Filter.atTop ≤ (1 - α)⁻¹ * Δ := by
  set α := Real.sqrt (1 - η * (γ - ε * L))
  obtain ⟨_, _, hα_pos, hα_lt, _⟩ :=
    contraction_factor_props (hf₂ 0).1 hlt hη_pos hη_lt
  have hbound : ∀ t : ℕ,
      ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t - zBar t‖ ≤
        α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ :=
    norm_primalDualSeq_sub_le hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
      hf₁ hf₂ hD hprob hD_mom hintf hzBar hdrift hlt hη_pos hη_lt z₀
  have hpow : Tendsto (fun t : ℕ ↦ α ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt
  have hlim : Tendsto (fun t : ℕ ↦ α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ) atTop
      (𝓝 ((1 - α)⁻¹ * Δ)) := by
    simpa only [zero_mul, zero_add] using (hpow.mul_const ‖z₀ - zBar 0‖).add_const ((1 - α)⁻¹ * Δ)
  have hnn : ∀ᶠ y in Filter.map (fun t : ℕ ↦
      ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t - zBar t‖)
      atTop, 0 ≤ y :=
    Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t : ℕ ↦
      ‖primalDualSeq X Y f D η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t - zBar t‖) :=
    ⟨0, fun _ ha ↦ let ⟨_, hy0, hyb⟩ := (hnn.and ha).exists; hy0.trans hyb⟩
  exact (Filter.limsup_le_limsup (Eventually.of_forall hbound) hcobdd
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

end TrackingTheorems

end Papers.arxiv_2212_02693
