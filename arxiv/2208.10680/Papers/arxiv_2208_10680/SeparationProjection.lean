module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Generic Linear Separation-Projection Method and Graph Subspace Projections

Continuous affine functionals and their Riesz gradients, the generic linear separation-projection
method for finding a point in a nonempty closed convex subset of a real Hilbert space, and
closed-form orthogonal projections onto the graph subspace and orthogonal complement of a bounded
linear operator under standard Lean axioms:

1. **Continuous affine functionals and Riesz gradients**: `affineGrad`, `affineOfInnerAddConst`,
   representation $\varphi(z) = \langle \nabla \varphi, z \rangle + \varphi(0)$, difference
   identity $\varphi(p) - \varphi(q) = \langle \nabla \varphi, p - q \rangle$, and strict
   positivity $\|\nabla \varphi\|^2 > 0$ whenever $\varphi(s) \le 0 < \varphi(p)$.
2. **Generic linear separation-projection method**: single-step update `sepProjStep`, quantitative
   Fejér squared-distance decrease `norm_sepProjStep_sub_sq_le`, execution trace `SepProjTrace`,
   weak sequential cluster point predicate `IsWeakSeqClusterPt`, iterate boundedness, weak
   convergence to a unique point of $S$ under weak sequential or filter cluster-point hypotheses,
   and $\limsup_{k \to \infty} \varphi_k(p^k) \le 0$ under uniformly bounded affine gradients.
3. **Graph subspace orthogonal projections**: graph submodule `graphSubmodule G`, orthogonal
   complement characterization $(w, z)$ with $z = -G^* w$, continuous linear equivalences
   `idAddAdjointCompEquiv` for $I + G^* G$ and `idAddCompAdjointEquiv` for $I + G G^*$, and
   closed-form formulas for the orthogonal projections onto $\mathrm{gra}(G)$ and
   $\mathrm{gra}(G)^\perp$.

## Main declarations

* **Continuous affine functionals and Riesz gradients**:
  `affineGrad`, `affineGrad_def`, `inner_affineGrad_left`, `inner_affineGrad_right`,
  `apply_eq_inner_affineGrad_add`, `sub_apply_eq_inner_affineGrad`, `affineOfInnerAddConst`,
  `affineOfInnerAddConst_def`, `affineOfInnerAddConst_apply`, `affineOfInnerAddConst_contLinear`,
  `affineGrad_affineOfInnerAddConst`, `affineGrad_ne_zero_of_pos`,
  `norm_affineGrad_sq_pos_of_pos`.
* **Linear separation-projection method and weak convergence**:
  `sepProjStep`, `sepProjStep_def`, `sepProjStep_of_pos`, `sepProjStep_of_nonpos`,
  `norm_sepProjStep_sub_sq_le`, `dist_sepProjStep_le`, `SepProjTrace`, `IsWeakSeqClusterPt`,
  `isWeakSeqClusterPt_def`, `isWeakSeqClusterPt_iff`, `IsWeakSeqClusterPt.mapClusterPt`,
  `SepProjTrace.isFejerMonotone`, `SepProjTrace.isBounded_range`,
  `SepProjTrace.existsUnique_tendsto_toWeakSpace`,
  `SepProjTrace.existsUnique_tendsto_toWeakSpace_of_mapClusterPt`,
  `SepProjTrace.summable_max_phi_sq`, `SepProjTrace.tendsto_max_phi_zero`,
  `SepProjTrace.eventually_phi_lt`, `SepProjTrace.limsup_ereal_phi_le_zero`,
  `realHalflineSepProjTraceExample`.
* **Graph subspace orthogonal projections**:
  `graphSubmodule`, `mem_graphSubmodule_iff`, `toLp_mem_graphSubmodule`,
  `isClosed_graphSubmodule`, `instHasOrthogonalProjectionGraphSubmodule`,
  `mem_graphSubmodule_orthogonal_iff`, `toLp_neg_adjoint_mem_graphSubmodule_orthogonal`,
  `isMetricOperator_id_add_adjoint_comp`, `isMetricOperator_id_add_comp_adjoint`,
  `idAddAdjointCompEquiv`, `idAddCompAdjointEquiv`,
  `idAddAdjointCompEquiv_toContinuousLinearMap`, `idAddCompAdjointEquiv_toContinuousLinearMap`,
  `idAddAdjointCompEquiv_apply`, `idAddCompAdjointEquiv_apply`,
  `apply_idAddAdjointCompEquiv_symm`, `idAddAdjointCompEquiv_symm_apply_add`,
  `apply_idAddCompAdjointEquiv_symm`, `idAddCompAdjointEquiv_symm_apply_add`,
  `starProjection_graphSubmodule_apply`, `starProjection_graphSubmodule_orthogonal_apply`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 2):
* Affine functional gradient conventions (lines 619–621): `affineGrad`,
  `apply_eq_inner_affineGrad_add`, `sub_apply_eq_inner_affineGrad`, `affineOfInnerAddConst`.
* : `sepProjStep`, `SepProjTrace`.
* : `SepProjTrace.isFejerMonotone`, `SepProjTrace.isBounded_range`,
  `SepProjTrace.existsUnique_tendsto_toWeakSpace`,
  `SepProjTrace.existsUnique_tendsto_toWeakSpace_of_mapClusterPt`,
  `SepProjTrace.summable_max_phi_sq`, `SepProjTrace.tendsto_max_phi_zero`,
  `SepProjTrace.eventually_phi_lt`, `SepProjTrace.limsup_ereal_phi_le_zero`.
* : `graphSubmodule`, `mem_graphSubmodule_orthogonal_iff`,
  `idAddAdjointCompEquiv`, `idAddCompAdjointEquiv`, `starProjection_graphSubmodule_apply`,
  `starProjection_graphSubmodule_orthogonal_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Continuous Affine Functionals and Riesz Gradients -/

section AffineGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Riesz gradient $\nabla \varphi \in H$ of a continuous real-valued affine functional
$\varphi : H \to \mathbb{R}$ on a real Hilbert space, characterized by
$\langle \nabla \varphi, z \rangle = \varphi_{\mathrm{lin}}(z)$ for all $z \in H$. -/
noncomputable def affineGrad [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm φ.contLinear

/-- Definitional unfolding of `affineGrad` via the Riesz Fréchet representation map. -/
theorem affineGrad_def [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) :
    affineGrad φ = (InnerProductSpace.toDual ℝ H).symm φ.contLinear := by
  rfl

/-- Left inner product with `affineGrad φ` recovers the continuous linear part of $\varphi$. -/
@[simp]
theorem inner_affineGrad_left [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) (z : H) :
    ⟪affineGrad φ, z⟫_ℝ = φ.contLinear z := by
  rw [affineGrad_def, InnerProductSpace.toDual_symm_apply]

/-- Right inner product with `affineGrad φ` recovers the continuous linear part of $\varphi$. -/
@[simp]
theorem inner_affineGrad_right [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) (z : H) :
    ⟪z, affineGrad φ⟫_ℝ = φ.contLinear z := by
  rw [real_inner_comm, inner_affineGrad_left]

/-- Every continuous real-valued affine functional $\varphi : H \to \mathbb{R}$ on a real Hilbert
space decomposes as $\varphi(z) = \langle \nabla \varphi, z \rangle + \varphi(0)$. -/
theorem apply_eq_inner_affineGrad_add [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) (z : H) :
    φ z = ⟪affineGrad φ, z⟫_ℝ + φ 0 := by
  have h := φ.contLinear_apply_vsub z 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [inner_affineGrad_left, h, sub_add_cancel]

/-- Difference of values of a continuous affine functional in terms of its Riesz gradient:
$\varphi(p) - \varphi(q) = \langle \nabla \varphi, p - q \rangle$. -/
theorem sub_apply_eq_inner_affineGrad [CompleteSpace H] (φ : H →ᴬ[ℝ] ℝ) (p q : H) :
    φ p - φ q = ⟪affineGrad φ, p - q⟫_ℝ := by
  have h := φ.contLinear_apply_vsub p q
  simp only [vsub_eq_sub] at h
  rw [inner_affineGrad_left, h]

/-- Continuous affine functional $z \mapsto \langle g, z \rangle + c$ on a real inner product space
constructed from a Riesz vector $g \in H$ and scalar offset $c \in \mathbb{R}$. -/
noncomputable def affineOfInnerAddConst (g : H) (c : ℝ) : H →ᴬ[ℝ] ℝ :=
  (innerSL ℝ g).toContinuousAffineMap + ContinuousAffineMap.const ℝ H c

/-- Definitional unfolding of `affineOfInnerAddConst`. -/
theorem affineOfInnerAddConst_def (g : H) (c : ℝ) :
    affineOfInnerAddConst g c =
      (innerSL ℝ g).toContinuousAffineMap + ContinuousAffineMap.const ℝ H c := by
  rfl

/-- Evaluation of `affineOfInnerAddConst g c` at $z \in H$ equals $\langle g, z \rangle + c$. -/
@[simp]
theorem affineOfInnerAddConst_apply (g : H) (c : ℝ) (z : H) :
    affineOfInnerAddConst g c z = ⟪g, z⟫_ℝ + c := by
  simp [affineOfInnerAddConst_def]

/-- Continuous linear part of `affineOfInnerAddConst g c` is `innerSL ℝ g`. -/
@[simp]
theorem affineOfInnerAddConst_contLinear (g : H) (c : ℝ) :
    (affineOfInnerAddConst g c).contLinear = innerSL ℝ g := by
  ext z
  have h := (affineOfInnerAddConst g c).contLinear_apply_vsub z 0
  simp only [vsub_eq_sub, sub_zero, affineOfInnerAddConst_apply, inner_zero_right, zero_add,
    add_sub_cancel_right] at h
  simpa using h

/-- The Riesz gradient of $z \mapsto \langle g, z \rangle + c$ on a real Hilbert space is $g$. -/
@[simp]
theorem affineGrad_affineOfInnerAddConst [CompleteSpace H] (g : H) (c : ℝ) :
    affineGrad (affineOfInnerAddConst g c) = g := by
  apply ext_inner_right ℝ
  intro z
  simp

/-- If a continuous affine functional satisfies $\varphi(s) \le 0$ and $\varphi(p) > 0$, then its
Riesz gradient $\nabla \varphi$ is nonzero. -/
theorem affineGrad_ne_zero_of_pos [CompleteSpace H] {φ : H →ᴬ[ℝ] ℝ} {p s : H}
    (hs : φ s ≤ 0) (hp : 0 < φ p) : affineGrad φ ≠ 0 := by
  intro hzero
  have hdiff : φ p - φ s = 0 := by
    rw [sub_apply_eq_inner_affineGrad, hzero, inner_zero_left]
  linarith

/-- If a continuous affine functional satisfies $\varphi(s) \le 0$ and $\varphi(p) > 0$, then
$\|\nabla \varphi\|^2 > 0$, guarding division by $\|\nabla \varphi\|^2$ in halfspace projection
steps. -/
theorem norm_affineGrad_sq_pos_of_pos [CompleteSpace H] {φ : H →ᴬ[ℝ] ℝ} {p s : H}
    (hs : φ s ≤ 0) (hp : 0 < φ p) : 0 < ‖affineGrad φ‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr (affineGrad_ne_zero_of_pos hs hp)) 2

end AffineGrad

/-! ### 2. Generic Linear Separation-Projection Method and Weak Convergence -/

section SeparationProjection

/-- Weak sequential cluster point predicate: $z \in E$ is a weak sequential cluster point of
$(x_k)_{k \in \mathbb{N}}$ if some strictly increasing subsequence
$(x_{\psi(j)})_{j \in \mathbb{N}}$ converges to $z$ in `WeakSpace ℝ E`. -/
def IsWeakSeqClusterPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (z : E) : Prop :=
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    Tendsto (fun j ↦ toWeakSpace ℝ E (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ E z))

/-- Definitional unfolding of `IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (z : E) :
    IsWeakSeqClusterPt x z ↔
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ E (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  rfl

/-- Equivalence characterization of `IsWeakSeqClusterPt`. -/
@[simp, grind =]
theorem isWeakSeqClusterPt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {z : E} :
    IsWeakSeqClusterPt x z ↔
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ E (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  rfl

/-- Every weak sequential cluster point of $(x_k)_{k \in \mathbb{N}}$ is a filter `MapClusterPt`
in `WeakSpace ℝ E` along `atTop`. -/
theorem IsWeakSeqClusterPt.mapClusterPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {z : E} (hz : IsWeakSeqClusterPt x z) :
    MapClusterPt (toWeakSpace ℝ E z) atTop (fun k ↦ toWeakSpace ℝ E (x k)) := by
  rcases hz with ⟨ψ, hψ, hlim⟩
  have hcomp : MapClusterPt (toWeakSpace ℝ E z) (Filter.map ψ atTop)
      (fun k ↦ toWeakSpace ℝ E (x k)) :=
    mapClusterPt_comp.mp hlim.mapClusterPt
  exact mapClusterPt_def.mpr ((mapClusterPt_def.mp hcomp).mono (Filter.map_mono hψ.tendsto_atTop))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single step of the relaxed linear separation-projection method with continuous affine
separator $\varphi : H \to \mathbb{R}$ and relaxation factor $\tau \in \mathbb{R}$, projecting
onto $\{z \mid \varphi(z) \le 0\}$ when $\varphi(p) > 0$ and leaving $p$ fixed otherwise. -/
noncomputable def sepProjStep (φ : H →ᴬ[ℝ] ℝ) (τ : ℝ) (p : H) : H :=
  if 0 < φ p then p - (τ * (φ p / ‖affineGrad φ‖ ^ 2)) • affineGrad φ else p

/-- Definitional unfolding of `sepProjStep`. -/
theorem sepProjStep_def (φ : H →ᴬ[ℝ] ℝ) (τ : ℝ) (p : H) :
    sepProjStep φ τ p =
      if 0 < φ p then p - (τ * (φ p / ‖affineGrad φ‖ ^ 2)) • affineGrad φ else p := by
  rfl

/-- Active branch of `sepProjStep` when $\varphi(p) > 0$. -/
theorem sepProjStep_of_pos {φ : H →ᴬ[ℝ] ℝ} (τ : ℝ) {p : H} (hp : 0 < φ p) :
    sepProjStep φ τ p = p - (τ * (φ p / ‖affineGrad φ‖ ^ 2)) • affineGrad φ := by
  rw [sepProjStep_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Stationary branch of `sepProjStep` when $\varphi(p) \le 0$. -/
theorem sepProjStep_of_nonpos {φ : H →ᴬ[ℝ] ℝ} (τ : ℝ) {p : H} (hp : φ p ≤ 0) :
    sepProjStep φ τ p = p := by
  rw [sepProjStep_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)

/-- Quantitative one-step squared-norm Fejér decrease of `sepProjStep` toward any point $s \in H$
satisfying $\varphi(s) \le 0$ for nonnegative relaxation $\tau \ge 0$. -/
theorem norm_sepProjStep_sub_sq_le {φ : H →ᴬ[ℝ] ℝ} {τ : ℝ} {p s : H}
    (hs : φ s ≤ 0) (hτ0 : 0 ≤ τ) :
    ‖sepProjStep φ τ p - s‖ ^ 2 ≤
      ‖p - s‖ ^ 2 - τ * (2 - τ) * ((max (φ p) 0) ^ 2 / ‖affineGrad φ‖ ^ 2) := by
  by_cases hp : 0 < φ p
  · rw [sepProjStep_of_pos τ hp, max_eq_left hp.le]
    set g := affineGrad φ
    set α := τ * (φ p / ‖g‖ ^ 2)
    have hg_sq : 0 < ‖g‖ ^ 2 := norm_affineGrad_sq_pos_of_pos hs hp
    have hα_nonneg : 0 ≤ α :=
      mul_nonneg hτ0 (div_nonneg hp.le hg_sq.le)
    have hsub : p - α • g - s = (p - s) - α • g := sub_right_comm p (α • g) s
    rw [hsub, norm_sub_sq_real]
    have hinner : ⟪p - s, α • g⟫_ℝ = α * (φ p - φ s) := by
      rw [inner_smul_right, real_inner_comm, ← sub_apply_eq_inner_affineGrad]
    have hnorm_smul : ‖α • g‖ ^ 2 = α ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hineq_inner : α * φ p ≤ ⟪p - s, α • g⟫_ℝ := by
      rw [hinner]
      exact mul_le_mul_of_nonneg_left (by linarith) hα_nonneg
    have halg : 2 * (α * φ p) - α ^ 2 * ‖g‖ ^ 2 =
        τ * (2 - τ) * (φ p ^ 2 / ‖g‖ ^ 2) := by
      have hg_ne : ‖g‖ ^ 2 ≠ 0 := hg_sq.ne'
      dsimp only [α]
      field_simp [hg_ne]
    linarith
  · have hp_le : φ p ≤ 0 := not_lt.mp hp
    rw [sepProjStep_of_nonpos τ hp_le, max_eq_right hp_le]
    simp

/-- For $\varphi(s) \le 0$ and $\tau \in [0, 2]$, `sepProjStep φ τ` does not increase distance
to $s$. -/
theorem dist_sepProjStep_le {φ : H →ᴬ[ℝ] ℝ} {τ : ℝ} {p s : H}
    (hs : φ s ≤ 0) (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) :
    dist (sepProjStep φ τ p) s ≤ dist p s := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdec := norm_sepProjStep_sub_sq_le (p := p) hs hτ0
  have hterm : 0 ≤ τ * (2 - τ) * ((max (φ p) 0) ^ 2 / ‖affineGrad φ‖ ^ 2) :=
    mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hτ2))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq : ‖sepProjStep φ τ p - s‖ ^ 2 ≤ ‖p - s‖ ^ 2 := by linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Execution trace of the generic linear separation-projection method for finding a point in a
nonempty closed convex subset $S \subseteq H$ with relaxation bounds
$0 < \tau_{\mathrm{low}} < \tau_{\mathrm{high}} < 2$. -/
structure SepProjTrace (S : Set H) (τLow τHigh : ℝ) where
  /-- Iterate sequence $(p^k)_{k \in \mathbb{N}}$ in $H$. -/
  p : ℕ → H
  /-- Sequence of continuous affine separating functionals $(\varphi_k)_{k \in \mathbb{N}}$. -/
  φ : ℕ → (H →ᴬ[ℝ] ℝ)
  /-- Sequence of relaxation factors $(\tau_k)_{k \in \mathbb{N}}$. -/
  τ : ℕ → ℝ
  /-- The target set $S$ is nonempty. -/
  S_nonempty : S.Nonempty
  /-- The target set $S$ is closed. -/
  S_closed : IsClosed S
  /-- The target set $S$ is convex. -/
  S_convex : Convex ℝ S
  /-- Strict positivity $0 < \tau_{\mathrm{low}}$ of the lower relaxation bound. -/
  τLow_pos : 0 < τLow
  /-- Strict ordering $\tau_{\mathrm{low}} < \tau_{\mathrm{high}}$ of relaxation bounds. -/
  τLow_lt_high : τLow < τHigh
  /-- Strict upper bound $\tau_{\mathrm{high}} < 2$ on relaxation factors. -/
  τHigh_lt_two : τHigh < 2
  /-- Every $\varphi_k$ is nonpositive on the target set $S$. -/
  sep_le_zero : ∀ k, ∀ s ∈ S, φ k s ≤ 0
  /-- Every relaxation factor $\tau_k$ lies in $[\tau_{\mathrm{low}}, \tau_{\mathrm{high}}]$. -/
  τ_mem : ∀ k, τLow ≤ τ k ∧ τ k ≤ τHigh
  /-- Step recurrence $p^{k+1} = \mathrm{sepProjStep}(\varphi_k, \tau_k, p^k)$. -/
  p_succ : ∀ k, p (k + 1) = sepProjStep (φ k) (τ k) (p k)

namespace SepProjTrace

variable {S : Set H} {τLow τHigh : ℝ}

/-- Every iterate sequence of `SepProjTrace` is Fejér monotone with respect to $S$. -/
theorem isFejerMonotone (tr : SepProjTrace S τLow τHigh) :
    Metric.IsFejerMonotone S tr.p := by
  rw [Metric.isFejerMonotone_iff]
  intro s hs k
  rw [tr.p_succ k]
  exact dist_sepProjStep_le (tr.sep_le_zero k s hs)
    (tr.τLow_pos.le.trans (tr.τ_mem k).1)
    ((tr.τ_mem k).2.trans tr.τHigh_lt_two.le)

/-- Every iterate sequence generated by `SepProjTrace` is bounded in $H$. -/
theorem isBounded_range (tr : SepProjTrace S τLow τHigh) :
    Bornology.IsBounded (Set.range tr.p) :=
  tr.isFejerMonotone.isBounded_range tr.S_nonempty

/-- If every weak sequential cluster point of $(p^k)_{k \in \mathbb{N}}$ belongs to $S$, then
$(p^k)_{k \in \mathbb{N}}$ converges weakly in $H$ to a unique point $p^* \in S$. -/
theorem existsUnique_tendsto_toWeakSpace (tr : SepProjTrace S τLow τHigh)
    (hcluster : ∀ z : H, IsWeakSeqClusterPt tr.p z → z ∈ S) :
    ∃! pStar : H, pStar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (tr.p k)) atTop (𝓝 (toWeakSpace ℝ H pStar)) :=
  tr.isFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace tr.S_nonempty
    fun ψ hψ z hlim ↦ hcluster z ⟨ψ, hψ, hlim⟩

/-- Filter cluster-point variant: if every weak filter `MapClusterPt` of $(p^k)_{k \in \mathbb{N}}$
along `atTop` belongs to $S$, then $(p^k)_{k \in \mathbb{N}}$ converges weakly in $H$ to a unique
point $p^* \in S$. -/
theorem existsUnique_tendsto_toWeakSpace_of_mapClusterPt (tr : SepProjTrace S τLow τHigh)
    (hcluster : ∀ z : H,
      MapClusterPt (toWeakSpace ℝ H z) atTop (fun k ↦ toWeakSpace ℝ H (tr.p k)) → z ∈ S) :
    ∃! pStar : H, pStar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (tr.p k)) atTop (𝓝 (toWeakSpace ℝ H pStar)) :=
  tr.existsUnique_tendsto_toWeakSpace fun z hz ↦ hcluster z hz.mapClusterPt

/-- Under a uniform upper bound $\|\nabla \varphi_k\| \le \xi$ ($\xi > 0$), the positive-part
squares $(\max(\varphi_k(p^k), 0))^2$ are summable. -/
theorem summable_max_phi_sq (tr : SepProjTrace S τLow τHigh) {ξ : ℝ} (hξ : 0 < ξ)
    (hgrad : ∀ k, ‖affineGrad (tr.φ k)‖ ≤ ξ) :
    Summable (fun k ↦ (max (tr.φ k (tr.p k)) 0) ^ 2) := by
  rcases tr.S_nonempty with ⟨s, hs⟩
  have hξ_sq : 0 < ξ ^ 2 := pow_pos hξ 2
  have hc_pos : 0 < τLow * (2 - τHigh) / ξ ^ 2 :=
    div_pos (mul_pos tr.τLow_pos (sub_pos.mpr tr.τHigh_lt_two)) hξ_sq
  set c := τLow * (2 - τHigh) / ξ ^ 2
  have hrec : ∀ k, ‖tr.p (k + 1) - s‖ ^ 2 ≤
      ‖tr.p k - s‖ ^ 2 - c * (max (tr.φ k (tr.p k)) 0) ^ 2 + 0 := by
    intro k
    rw [add_zero, tr.p_succ k]
    have hτ_low : τLow ≤ tr.τ k := (tr.τ_mem k).1
    have hτ_high : tr.τ k ≤ τHigh := (tr.τ_mem k).2
    have hτ0 : 0 ≤ tr.τ k := tr.τLow_pos.le.trans hτ_low
    have hstep := norm_sepProjStep_sub_sq_le (p := tr.p k) (tr.sep_le_zero k s hs) hτ0
    have hτ_prod : τLow * (2 - τHigh) ≤ tr.τ k * (2 - tr.τ k) :=
      mul_le_mul hτ_low (sub_le_sub_left hτ_high 2)
        (sub_nonneg.mpr tr.τHigh_lt_two.le) hτ0
    have hdiv : (max (tr.φ k (tr.p k)) 0) ^ 2 / ξ ^ 2 ≤
        (max (tr.φ k (tr.p k)) 0) ^ 2 / ‖affineGrad (tr.φ k)‖ ^ 2 := by
      by_cases hp : 0 < tr.φ k (tr.p k)
      · have hg_sq : 0 < ‖affineGrad (tr.φ k)‖ ^ 2 :=
          norm_affineGrad_sq_pos_of_pos (tr.sep_le_zero k s hs) hp
        have hg_le_ξ : ‖affineGrad (tr.φ k)‖ ^ 2 ≤ ξ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgrad k) 2
        exact div_le_div_of_nonneg_left (sq_nonneg _) hg_sq hg_le_ξ
      · rw [max_eq_right (not_lt.mp hp)]
        simp
    have hmul : c * (max (tr.φ k (tr.p k)) 0) ^ 2 ≤
        tr.τ k * (2 - tr.τ k) *
          ((max (tr.φ k (tr.p k)) 0) ^ 2 / ‖affineGrad (tr.φ k)‖ ^ 2) := by
      have hc_eq : c * (max (tr.φ k (tr.p k)) 0) ^ 2 =
          (τLow * (2 - τHigh)) * ((max (tr.φ k (tr.p k)) 0) ^ 2 / ξ ^ 2) := by
        dsimp only [c]
        ring
      rw [hc_eq]
      exact mul_le_mul hτ_prod hdiv (div_nonneg (sq_nonneg _) hξ_sq.le)
        (mul_nonneg hτ0 (sub_nonneg.mpr (hτ_high.trans tr.τHigh_lt_two.le)))
    linarith
  have hsum_c : Summable (fun k ↦ c * (max (tr.φ k (tr.p k)) 0) ^ 2) :=
    (quasi_fejer_additive (u := fun k ↦ ‖tr.p k - s‖ ^ 2) (fun k ↦ sq_nonneg _)
      (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _))
      (fun _ ↦ le_rfl) hrec summable_zero).1
  simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹

/-- Under a uniform upper bound $\|\nabla \varphi_k\| \le \xi$ ($\xi > 0$), the positive parts
$\max(\varphi_k(p^k), 0)$ converge to $0$ as $k \to \infty$. -/
theorem tendsto_max_phi_zero (tr : SepProjTrace S τLow τHigh) {ξ : ℝ} (hξ : 0 < ξ)
    (hgrad : ∀ k, ‖affineGrad (tr.φ k)‖ ≤ ξ) :
    Tendsto (fun k ↦ max (tr.φ k (tr.p k)) 0) atTop (𝓝 0) := by
  have hsq := (tr.summable_max_phi_sq hξ hgrad).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq (le_max_right _ _)

/-- Under a uniform upper bound $\|\nabla \varphi_k\| \le \xi$ ($\xi > 0$), for every
$\varepsilon > 0$ eventually $\varphi_k(p^k) < \varepsilon$. -/
theorem eventually_phi_lt (tr : SepProjTrace S τLow τHigh) {ξ : ℝ} (hξ : 0 < ξ)
    (hgrad : ∀ k, ‖affineGrad (tr.φ k)‖ ≤ ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, tr.φ k (tr.p k) < ε := by
  filter_upwards [(tr.tendsto_max_phi_zero hξ hgrad).eventually (gt_mem_nhds hε)] with k hk
  exact (le_max_left _ _).trans_lt hk

/-- Under a uniform upper bound $\|\nabla \varphi_k\| \le \xi$ ($\xi > 0$), the extended-real
limit superior satisfies $\limsup_{k \to \infty} \varphi_k(p^k) \le 0$ in `EReal`. -/
theorem limsup_ereal_phi_le_zero (tr : SepProjTrace S τLow τHigh) {ξ : ℝ} (hξ : 0 < ξ)
    (hgrad : ∀ k, ‖affineGrad (tr.φ k)‖ ≤ ξ) :
    Filter.limsup (fun k ↦ ((tr.φ k (tr.p k) : ℝ) : EReal)) atTop ≤ 0 := by
  rw [Filter.limsup_le_iff]
  intro b hb
  obtain ⟨ε, h0ε, hεb⟩ := EReal.exists_between_coe_real hb
  rw [EReal.coe_pos] at h0ε
  filter_upwards [tr.eventually_phi_lt hξ hgrad h0ε] with k hk
  exact (EReal.coe_lt_coe_iff.mpr hk).trans hεb

end SepProjTrace

/-- Non-stationary concrete execution trace of `SepProjTrace` on $H = \mathbb{R}$ for the closed
convex halfline $S = (-\infty, 0]$ starting at $p^0 = 1 \notin S$ with unit-gradient separator
$\varphi_k(z) = z$ and $\tau_k = 1 \in [1/2, 3/2]$, projecting onto $p^k = 0 \in S$ for
$k \ge 1$. -/
noncomputable def realHalflineSepProjTraceExample :
    SepProjTrace (Set.Iic (0 : ℝ)) (1 / 2) (3 / 2) where
  p
    | 0 => 1
    | _ + 1 => 0
  φ _ := affineOfInnerAddConst (1 : ℝ) 0
  τ _ := 1
  S_nonempty := ⟨0, Set.mem_Iic.mpr le_rfl⟩
  S_closed := isClosed_Iic
  S_convex := convex_Iic 0
  τLow_pos := by norm_num
  τLow_lt_high := by norm_num
  τHigh_lt_two := by norm_num
  sep_le_zero _ s hs := by
    simpa using hs
  τ_mem _ := by constructor <;> norm_num
  p_succ
    | 0 => by
      have hp : 0 < affineOfInnerAddConst (1 : ℝ) 0 (1 : ℝ) := by simp
      rw [sepProjStep_of_pos 1 hp]
      simp
    | _ + 1 => by
      have hp : affineOfInnerAddConst (1 : ℝ) 0 (0 : ℝ) ≤ 0 := by simp
      rw [sepProjStep_of_nonpos 1 hp]

end SeparationProjection

/-! ### 3. Graph Subspace Orthogonal Projections -/

section GraphPreHilbert

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Graph submodule $\mathrm{gra}(G) = \{(z, G z) \mid z \in H\} \subseteq H \times_2 K$ of a
continuous linear operator $G : H \to K$ inside the $\ell^2$-product space `WithLp 2 (H × K)`. -/
def graphSubmodule (G : H →L[ℝ] K) : Submodule ℝ (WithLp 2 (H × K)) where
  carrier := {p | p.ofLp.2 = G p.ofLp.1}
  add_mem' {p q} hp hq := by
    change p.ofLp.2 = G p.ofLp.1 at hp
    change q.ofLp.2 = G q.ofLp.1 at hq
    change p.ofLp.2 + q.ofLp.2 = G (p.ofLp.1 + q.ofLp.1)
    rw [hp, hq, map_add]
  zero_mem' := by
    change (0 : K) = G 0
    exact (map_zero G).symm
  smul_mem' c {p} hp := by
    change p.ofLp.2 = G p.ofLp.1 at hp
    change c • p.ofLp.2 = G (c • p.ofLp.1)
    rw [hp, map_smul]

/-- Membership in `graphSubmodule G` holds if and only if $p_2 = G(p_1)$. -/
@[simp, grind =]
theorem mem_graphSubmodule_iff {G : H →L[ℝ] K} {p : WithLp 2 (H × K)} :
    p ∈ graphSubmodule G ↔ p.ofLp.2 = G p.ofLp.1 := by
  rfl

/-- Every graph pair $(z, G z)$ belongs to `graphSubmodule G`. -/
theorem toLp_mem_graphSubmodule (G : H →L[ℝ] K) (z : H) :
    WithLp.toLp 2 (z, G z) ∈ graphSubmodule G := by
  simp

/-- The graph submodule `graphSubmodule G` of a continuous linear operator $G : H \to K$ is closed
in `WithLp 2 (H × K)`. -/
theorem isClosed_graphSubmodule (G : H →L[ℝ] K) :
    IsClosed (graphSubmodule G : Set (WithLp 2 (H × K))) := by
  have h1 : Continuous (fun p : WithLp 2 (H × K) ↦ p.ofLp.2) :=
    (WithLp.sndL 2 ℝ H K).continuous
  have h2 : Continuous (fun p : WithLp 2 (H × K) ↦ G p.ofLp.1) :=
    G.continuous.comp (WithLp.fstL 2 ℝ H K).continuous
  exact isClosed_eq h1 h2

end GraphPreHilbert

section GraphHilbert

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- On complete real Hilbert spaces $H$ and $K$, `graphSubmodule G` is complete and therefore
admits an orthogonal projection. -/
instance instHasOrthogonalProjectionGraphSubmodule (G : H →L[ℝ] K) :
    (graphSubmodule G).HasOrthogonalProjection := by
  have hcomp : CompleteSpace (graphSubmodule G) :=
    completeSpace_coe_iff_isComplete.mpr (isClosed_graphSubmodule G).isComplete
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (graphSubmodule G)

/-- Membership in the orthogonal complement `(graphSubmodule G)ᗮ` holds if and only if
$p_1 = -G^*(p_2)$. -/
@[simp, grind =]
theorem mem_graphSubmodule_orthogonal_iff {G : H →L[ℝ] K} {p : WithLp 2 (H × K)} :
    p ∈ (graphSubmodule G)ᗮ ↔ p.ofLp.1 = -G.adjoint p.ofLp.2 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro horth
    have hz : ∀ z : H, ⟪z, p.ofLp.1 + G.adjoint p.ofLp.2⟫_ℝ = 0 := by
      intro z
      have hmem : WithLp.toLp 2 (z, G z) ∈ graphSubmodule G := toLp_mem_graphSubmodule G z
      have h0 := horth (WithLp.toLp 2 (z, G z)) hmem
      rw [WithLp.prod_inner_apply] at h0
      change ⟪z, p.ofLp.1⟫_ℝ + ⟪G z, p.ofLp.2⟫_ℝ = 0 at h0
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
      exact h0
    have hsum : p.ofLp.1 + G.adjoint p.ofLp.2 = 0 := by
      apply ext_inner_left ℝ
      intro z
      simpa using hz z
    exact eq_neg_of_add_eq_zero_left hsum
  · intro hp q hq
    rw [mem_graphSubmodule_iff] at hq
    rw [WithLp.prod_inner_apply, hq, hp, inner_neg_right,
      ← ContinuousLinearMap.adjoint_inner_right, neg_add_cancel]

/-- Every pair $(-G^* w, w)$ belongs to `(graphSubmodule G)ᗮ`. -/
theorem toLp_neg_adjoint_mem_graphSubmodule_orthogonal (G : H →L[ℝ] K) (w : K) :
    WithLp.toLp 2 (-G.adjoint w, w) ∈ (graphSubmodule G)ᗮ := by
  simp

/-- The normal operator $I_H + G^* G$ is a symmetric coercive bounded linear metric operator on
$H$ with spectral bounds $1$ and $1 + \|G\|^2$. -/
theorem isMetricOperator_id_add_adjoint_comp (G : H →L[ℝ] K) :
    MonotoneOperator.IsMetricOperator
      (ContinuousLinearMap.id ℝ H + G.adjoint.comp G) 1 (1 + ‖G‖ ^ 2) := by
  refine ⟨?_, zero_lt_one, ?_, ?_⟩
  · intro x y
    change ⟪x + G.adjoint (G x), y⟫_ℝ = ⟪x, y + G.adjoint (G y)⟫_ℝ
    rw [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  · intro x
    change 1 * ‖x‖ ^ 2 ≤ ⟪x, x + G.adjoint (G x)⟫_ℝ
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, one_mul]
    linarith [sq_nonneg ‖G x‖]
  · intro x
    change ⟪x, x + G.adjoint (G x)⟫_ℝ ≤ (1 + ‖G‖ ^ 2) * ‖x‖ ^ 2
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hGx : ‖G x‖ ^ 2 ≤ ‖G‖ ^ 2 * ‖x‖ ^ 2 := by
      have hle : ‖G x‖ ≤ ‖G‖ * ‖x‖ := G.le_opNorm x
      calc
        ‖G x‖ ^ 2 ≤ (‖G‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖G‖ ^ 2 * ‖x‖ ^ 2 := mul_pow ‖G‖ ‖x‖ 2
    linarith

/-- The dual normal operator $I_K + G G^*$ is a symmetric coercive bounded linear metric operator
on $K$ with spectral bounds $1$ and $1 + \|G\|^2$. -/
theorem isMetricOperator_id_add_comp_adjoint (G : H →L[ℝ] K) :
    MonotoneOperator.IsMetricOperator
      (ContinuousLinearMap.id ℝ K + G.comp G.adjoint) 1 (1 + ‖G‖ ^ 2) := by
  have h := isMetricOperator_id_add_adjoint_comp G.adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint.norm_map] at h

/-- Continuous linear equivalence $I_H + G^* G : H \simeq_L H$ on a real Hilbert space. -/
noncomputable def idAddAdjointCompEquiv (G : H →L[ℝ] K) : H ≃L[ℝ] H :=
  (isMetricOperator_id_add_adjoint_comp G).toContinuousLinearEquiv

/-- Continuous linear equivalence $I_K + G G^* : K \simeq_L K$ on a real Hilbert space. -/
noncomputable def idAddCompAdjointEquiv (G : H →L[ℝ] K) : K ≃L[ℝ] K :=
  (isMetricOperator_id_add_comp_adjoint G).toContinuousLinearEquiv

/-- Underlying continuous linear map of `idAddAdjointCompEquiv G`. -/
theorem idAddAdjointCompEquiv_toContinuousLinearMap (G : H →L[ℝ] K) :
    (idAddAdjointCompEquiv G).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ H + G.adjoint.comp G :=
  (isMetricOperator_id_add_adjoint_comp G).toContinuousLinearEquiv_toContinuousLinearMap

/-- Underlying continuous linear map of `idAddCompAdjointEquiv G`. -/
theorem idAddCompAdjointEquiv_toContinuousLinearMap (G : H →L[ℝ] K) :
    (idAddCompAdjointEquiv G).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ K + G.comp G.adjoint :=
  (isMetricOperator_id_add_comp_adjoint G).toContinuousLinearEquiv_toContinuousLinearMap

/-- Forward evaluation of `idAddAdjointCompEquiv G` at $z \in H$ equals $z + G^*(G z)$. -/
@[simp]
theorem idAddAdjointCompEquiv_apply (G : H →L[ℝ] K) (z : H) :
    idAddAdjointCompEquiv G z = z + G.adjoint (G z) := by
  change (idAddAdjointCompEquiv G).toContinuousLinearMap z = z + G.adjoint (G z)
  rw [idAddAdjointCompEquiv_toContinuousLinearMap]
  rfl

/-- Forward evaluation of `idAddCompAdjointEquiv G` at $w \in K$ equals $w + G(G^* w)$. -/
@[simp]
theorem idAddCompAdjointEquiv_apply (G : H →L[ℝ] K) (w : K) :
    idAddCompAdjointEquiv G w = w + G (G.adjoint w) := by
  change (idAddCompAdjointEquiv G).toContinuousLinearMap w = w + G (G.adjoint w)
  rw [idAddCompAdjointEquiv_toContinuousLinearMap]
  rfl

/-- Right-inverse identity $(I + G^* G)^{-1} z + G^*(G((I + G^* G)^{-1} z)) = z$. -/
theorem apply_idAddAdjointCompEquiv_symm (G : H →L[ℝ] K) (z : H) :
    (idAddAdjointCompEquiv G).symm z + G.adjoint (G ((idAddAdjointCompEquiv G).symm z)) = z := by
  rw [← idAddAdjointCompEquiv_apply]
  exact (idAddAdjointCompEquiv G).apply_symm_apply z

/-- Left-inverse identity $(I + G^* G)^{-1} (z + G^*(G z)) = z$. -/
theorem idAddAdjointCompEquiv_symm_apply_add (G : H →L[ℝ] K) (z : H) :
    (idAddAdjointCompEquiv G).symm (z + G.adjoint (G z)) = z := by
  rw [← idAddAdjointCompEquiv_apply]
  exact (idAddAdjointCompEquiv G).symm_apply_apply z

/-- Right-inverse identity $(I + G G^*)^{-1} w + G(G^*((I + G G^*)^{-1} w)) = w$. -/
theorem apply_idAddCompAdjointEquiv_symm (G : H →L[ℝ] K) (w : K) :
    (idAddCompAdjointEquiv G).symm w + G (G.adjoint ((idAddCompAdjointEquiv G).symm w)) = w := by
  rw [← idAddCompAdjointEquiv_apply]
  exact (idAddCompAdjointEquiv G).apply_symm_apply w

/-- Left-inverse identity $(I + G G^*)^{-1} (w + G(G^* w)) = w$. -/
theorem idAddCompAdjointEquiv_symm_apply_add (G : H →L[ℝ] K) (w : K) :
    (idAddCompAdjointEquiv G).symm (w + G (G.adjoint w)) = w := by
  rw [← idAddCompAdjointEquiv_apply]
  exact (idAddCompAdjointEquiv G).symm_apply_apply w

/-- Orthogonal decomposition helper splitting $(z, w) \in H \times_2 K$ into its graph and
orthogonal-complement components. -/
private theorem graphSubmodule_decomp_eq (G : H →L[ℝ] K) (z : H) (w : K) :
    let u := (idAddAdjointCompEquiv G).symm (z + G.adjoint w)
    let v := (idAddCompAdjointEquiv G).symm (G z - w)
    WithLp.toLp 2 (z, w) = WithLp.toLp 2 (u, G u) + WithLp.toLp 2 (G.adjoint v, -v) := by
  intro u v
  have hv : v + G (G.adjoint v) = G z - w := apply_idAddCompAdjointEquiv_symm G (G z - w)
  have hu_eq : u = z - G.adjoint v := by
    apply (idAddAdjointCompEquiv G).injective
    have h1 : idAddAdjointCompEquiv G u = z + G.adjoint w :=
      (idAddAdjointCompEquiv G).apply_symm_apply (z + G.adjoint w)
    rw [h1, idAddAdjointCompEquiv_apply, map_sub, map_sub]
    have h2 : G.adjoint (v + G (G.adjoint v)) = G.adjoint (G z - w) :=
      congrArg G.adjoint hv
    rw [map_add, map_sub] at h2
    calc
      z + G.adjoint w = z + G.adjoint (G z) - (G.adjoint (G z) - G.adjoint w) := by abel
      _ = z + G.adjoint (G z) - (G.adjoint v + G.adjoint (G (G.adjoint v))) := by rw [← h2]
      _ = z - G.adjoint v + (G.adjoint (G z) - G.adjoint (G (G.adjoint v))) := by abel
  have hw_eq : G u - v = w := by
    rw [hu_eq, map_sub]
    calc
      G z - G (G.adjoint v) - v = G z - (v + G (G.adjoint v)) := by abel
      _ = G z - (G z - w) := by rw [hv]
      _ = w := by abel
  apply WithLp.ofLp_injective
  ext
  · change z = u + G.adjoint v
    rw [hu_eq, sub_add_cancel]
  · change w = G u + -v
    rw [← sub_eq_add_neg, hw_eq]

/-- Closed-form orthogonal projection onto the graph subspace $\mathrm{gra}(G)$:
$P_{\mathrm{gra}(G)}(z, w) = ((I + G^* G)^{-1}(z + G^* w), G(I + G^* G)^{-1}(z + G^* w))$. -/
theorem starProjection_graphSubmodule_apply (G : H →L[ℝ] K) (z : H) (w : K) :
    (graphSubmodule G).starProjection (WithLp.toLp 2 (z, w)) =
      WithLp.toLp 2 ((idAddAdjointCompEquiv G).symm (z + G.adjoint w),
        G ((idAddAdjointCompEquiv G).symm (z + G.adjoint w))) := by
  set u := (idAddAdjointCompEquiv G).symm (z + G.adjoint w)
  set v := (idAddCompAdjointEquiv G).symm (G z - w)
  have hmem₁ : WithLp.toLp 2 (u, G u) ∈ graphSubmodule G := toLp_mem_graphSubmodule G u
  have hmem₂ : WithLp.toLp 2 (G.adjoint v, -v) ∈ (graphSubmodule G)ᗮ := by simp
  exact Submodule.eq_starProjection_of_mem_orthogonal' hmem₁ hmem₂
    (graphSubmodule_decomp_eq G z w)

/-- Closed-form orthogonal projection onto the orthogonal complement $\mathrm{gra}(G)^\perp$:
$P_{\mathrm{gra}(G)^\perp}(z, w) = (G^*(I + G G^*)^{-1}(G z - w), -(I + G G^*)^{-1}(G z - w))$. -/
theorem starProjection_graphSubmodule_orthogonal_apply (G : H →L[ℝ] K) (z : H) (w : K) :
    (graphSubmodule G)ᗮ.starProjection (WithLp.toLp 2 (z, w)) =
      WithLp.toLp 2 (G.adjoint ((idAddCompAdjointEquiv G).symm (G z - w)),
        -((idAddCompAdjointEquiv G).symm (G z - w))) := by
  set u := (idAddAdjointCompEquiv G).symm (z + G.adjoint w)
  set v := (idAddCompAdjointEquiv G).symm (G z - w)
  have hmem₁ : WithLp.toLp 2 (G.adjoint v, -v) ∈ (graphSubmodule G)ᗮ := by simp
  have hmem₂ : WithLp.toLp 2 (u, G u) ∈ (graphSubmodule G)ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal (graphSubmodule G) (toLp_mem_graphSubmodule G u)
  have hsum : WithLp.toLp 2 (z, w) =
      WithLp.toLp 2 (G.adjoint v, -v) + WithLp.toLp 2 (u, G u) := by
    rw [add_comm]
    exact graphSubmodule_decomp_eq G z w
  exact Submodule.eq_starProjection_of_mem_orthogonal' hmem₁ hmem₂ hsum

end GraphHilbert

end Papers.arxiv_2208_10680
