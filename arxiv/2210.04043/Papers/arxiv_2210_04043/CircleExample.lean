module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Ahmad,
   "Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators",
   arXiv:2210.04043 (v1), https://arxiv.org/abs/2210.04043. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2210_04043.Defs

import PaperLib.Topology.MetricSpace.IsometryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Non-Compactness and Incompleteness Benchmarks on the Circle and Rational Interval

This module constructs two concrete, non-degenerate perception-pair and GENEO benchmarks
illustrating why completeness and compactness fail to propagate automatically from signal spaces to
domains, equivariance groups, and operator subspaces:

1. **Rational rotations on the Euclidean unit circle $S^1 \subseteq \mathbb{R}^2$**:
   Equipping $S^1$ with $\Phi = \mathrm{Lip}_1(S^1, [0, 1])$ yields a compact signal space $\Phi$
   and a compact, complete metric domain $(S^1, D_{S^1})$ homeomorphic to $S^1$ with
   $D_{S^1}(x, y) = \min(\|x - y\|_2, 1)$, while the rational-angle rotation group
   $G = \{\rho_{2\pi q} \mid q \in \mathbb{Q}\} \le \mathrm{Aut}_\Phi(S^1)$ is neither complete nor
   compact under $D_{\mathrm{Aut}}$.
2. **Reflections and affine-reflection GENEOs on $\mathbb{Q} \cap [0, 1]$**:
   Equipping $\mathbb{Q} \cap [0, 1]$ with $\Phi = \mathrm{Lip}_1(\mathbb{Q} \cap [0, 1], [0, 1])$
   and reflection $q \mapsto 1 - q$ yields a totally bounded metric-inducing perception pair whose
   domain is incomplete, together with an infinite, non-compact, collectionwise-surjective family
   of GENEOs isometric to $\mathbb{Q} \cap [0, 1]$.

## Main declarations

- **Unit circle rational-rotation benchmark**:
  - `PerceptionPair.isCompact_lipOne_Icc_bcf`, `PerceptionPair.UnitCircle`,
    `PerceptionPair.circleBasepoint`, `PerceptionPair.circleLipSignals`,
    `PerceptionPair.isCompact_circleLipSignals`.
  - `PerceptionPair.signalDist_circleLipSignals_eq`,
    `PerceptionPair.instIsSignalMetricCircleLipSignals`,
    `PerceptionPair.homeomorphCircleSignalDomain`,
    `PerceptionPair.instCompactSpaceCircleSignalDomain`,
    `PerceptionPair.instCompleteSpaceCircleSignalDomain`.
  - `PerceptionPair.circleRot`, `PerceptionPair.circleRot_zero`, `PerceptionPair.circleRot_add`,
    `PerceptionPair.circleRot_neg`, `PerceptionPair.dist_circleRot_apply_le`,
    `PerceptionPair.circleRot_mem_signalAut`.
  - `PerceptionPair.circleRatRotSubgroup`, `PerceptionPair.circleRatRotPair`,
    `PerceptionPair.instCompactSpaceCircleRatRotSignals`,
    `PerceptionPair.not_completeSpace_circleRatRotGroup`,
    `PerceptionPair.not_compactSpace_circleRatRotGroup`.
- **Rational unit-interval perception pair and non-compact GENEO family**:
  - `PerceptionPair.RatUnitInterval`, `PerceptionPair.ratIntervalLipSignals`,
    `PerceptionPair.totallyBounded_ratIntervalLipSignals`,
    `PerceptionPair.signalDist_ratIntervalLipSignals_eq`,
    `PerceptionPair.instIsSignalMetricRatIntervalLipSignals`,
    `PerceptionPair.not_completeSpace_ratIntervalDomain`.
  - `PerceptionPair.ratIntervalFlip`, `PerceptionPair.ratIntervalGroup`,
    `PerceptionPair.ratIntervalPair`, `PerceptionPair.instNontrivialRatIntervalGroup`.
  - `PerceptionPair.ratAffineGENEO`, `PerceptionPair.ratAffineGENEOSpace`,
    `PerceptionPair.ratAffineGENEOSpace_covers`, `PerceptionPair.dist_ratAffineGENEO`,
    `PerceptionPair.isometry_ratAffineGENEO`, `PerceptionPair.instInfiniteRatAffineGENEOSpace`,
    `PerceptionPair.not_isCompact_ratAffineGENEOSpace`,
    `PerceptionPair.not_compactSpace_ratAffineGENEOSpace`.

## Source correspondence

Corresponds to `CompConjec01.tex` (`arXiv:2210.04043v1`):

- Remark 4 (, `lines 630–633`): `PerceptionPair.circleLipSignals`,
  `PerceptionPair.isCompact_circleLipSignals`, `PerceptionPair.circleRatRotPair`,
  `PerceptionPair.instCompactSpaceCircleSignalDomain`,
  `PerceptionPair.not_completeSpace_circleRatRotGroup`,
  `PerceptionPair.not_compactSpace_circleRatRotGroup`.
- Section 4 standing assumptions and motivation (, `lines 361–376`):
  `PerceptionPair.ratIntervalPair`, `PerceptionPair.totallyBounded_ratIntervalLipSignals`,
  `PerceptionPair.not_completeSpace_ratIntervalDomain`, `PerceptionPair.ratAffineGENEOSpace`,
  `PerceptionPair.ratAffineGENEOSpace_covers`,
  `PerceptionPair.not_isCompact_ratAffineGENEOSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal lp

namespace PerceptionPair

/-! ### Shared Arzelà–Ascoli compactness helper for $1$-Lipschitz $[0, 1]$-valued maps -/

/-- By Arzelà–Ascoli, the set of $1$-Lipschitz $[0, 1]$-valued bounded continuous functions on any
compact pseudometric space $K$ is compact. -/
theorem isCompact_lipOne_Icc_bcf {K : Type*} [PseudoMetricSpace K] [CompactSpace K] :
    _root_.IsCompact { f : K →ᵇ ℝ | LipschitzWith 1 (fun x : K ↦ f x) ∧
      ∀ x : K, f x ∈ Set.Icc (0 : ℝ) 1 } := by
  let A : Set (K →ᵇ ℝ) :=
    { f : K →ᵇ ℝ | LipschitzWith 1 (fun x : K ↦ f x) ∧ ∀ x : K, f x ∈ Set.Icc (0 : ℝ) 1 }
  have hA_eq : A =
      (⋂ (x : K) (y : K), { f : K →ᵇ ℝ | dist (f x) (f y) ≤ (1 : ℝ≥0) * dist x y }) ∩
        ⋂ x : K, { f : K →ᵇ ℝ | 0 ≤ f x } ∩ { f : K →ᵇ ℝ | f x ≤ 1 } := by
    ext f
    simp [A, lipschitzWith_iff_dist_le_mul, Set.mem_Icc, forall_and]
  have hclosed : IsClosed A := by
    have heval_cont : ∀ z : K, Continuous (fun f : K →ᵇ ℝ ↦ f z) := fun z ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        simpa only [NNReal.coe_one, one_mul] using
          BoundedContinuousFunction.dist_coe_le_dist z).continuous
    rw [hA_eq]
    refine (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le ((heval_cont x).dist (heval_cont y)) continuous_const).inter
      (isClosed_iInter fun x ↦
        (isClosed_le continuous_const (heval_cont x)).inter
          (isClosed_le (heval_cont x) continuous_const))
  have hequi : Equicontinuous ((↑) : A → K → ℝ) :=
    (LipschitzWith.uniformEquicontinuous (fun (f : A) (x : K) ↦ f.1 x) 1
      (fun f ↦ f.2.1)).equicontinuous
  exact BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (0 : ℝ) 1) isCompact_Icc A hclosed
    (fun f x hf ↦ hf.2 x) hequi

private def bcfToLp {K : Type*} [TopologicalSpace K] (f : K →ᵇ ℝ) : ℓ^∞(K, ℝ) :=
  ⟨fun x ↦ f x, memℓp_infty <| by
    obtain ⟨C, hC⟩ := f.isBounded_range.subset_closedBall 0
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : f x ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, rfl⟩
    simpa [Real.dist_eq] using hx⟩

private lemma isometry_bcfToLp (K : Type*) [TopologicalSpace K] :
    Isometry (bcfToLp (K := K)) := fun f g ↦ by
  rw [edist_signal_eq_iSup, BoundedContinuousFunction.edist_eq_iSup]
  rfl

/-! ### Part 1: Incomplete rational rotation group on $S^1 \subseteq \mathbb{R}^2$ -/

section CircleExample

/-- The Euclidean unit circle $S^1 = \{x \in \mathbb{R}^2 \mid \|x\|_2 = 1\}$. -/
abbrev UnitCircle : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Basepoint $(1, 0) \in S^1$. -/
def circleBasepoint : UnitCircle :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0), by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred_eq, Fin.sum_univ_two]
    simp⟩

@[simp, grind =]
lemma circleBasepoint_zero : circleBasepoint.1 0 = 1 := rfl

@[simp, grind =]
lemma circleBasepoint_one : circleBasepoint.1 1 = 0 := rfl

/-- Nonemptiness of `UnitCircle` witnessed by $(1, 0)$. -/
scoped instance instNonemptyUnitCircle : Nonempty UnitCircle :=
  ⟨circleBasepoint⟩

/-- Compactness of `UnitCircle` as a sphere in Euclidean $2$-space. -/
theorem compactSpace_unitCircle : CompactSpace UnitCircle := inferInstance

/-- The signal set $\Phi = \mathrm{Lip}_1(S^1, [0, 1]) \subseteq \ell^\infty(S^1, \mathbb{R})$ of
all $1$-Lipschitz $[0, 1]$-valued functions on `UnitCircle`. -/
def circleLipSignals : Set ℓ^∞(UnitCircle, ℝ) :=
  { φ : ℓ^∞(UnitCircle, ℝ) | LipschitzWith 1 (fun x : UnitCircle ↦ φ x) ∧
    ∀ x : UnitCircle, φ x ∈ Set.Icc (0 : ℝ) 1 }

/-- Compactness of `circleLipSignals` in $\ell^\infty(S^1, \mathbb{R})$ via Arzelà–Ascoli. -/
theorem isCompact_circleLipSignals : _root_.IsCompact circleLipSignals := by
  let A : Set (UnitCircle →ᵇ ℝ) :=
    { f : UnitCircle →ᵇ ℝ | LipschitzWith 1 (fun x : UnitCircle ↦ f x) ∧
      ∀ x : UnitCircle, f x ∈ Set.Icc (0 : ℝ) 1 }
  have himg : bcfToLp '' A = circleLipSignals := by
    ext φ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf.1, hf.2⟩
    · rintro ⟨hlip, hIcc⟩
      let f : UnitCircle →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ φ x, hlip.continuous⟩
      refine ⟨f, ⟨hlip, hIcc⟩, ?_⟩
      ext x
      rfl
  rw [← himg]
  exact isCompact_lipOne_Icc_bcf.image (isometry_bcfToLp UnitCircle).continuous

/-- Truncated distance signal $z \mapsto \min(d(z, y), 1)$ on `UnitCircle` centered at $y$. -/
def circleDistCutSignal (y : UnitCircle) : ℓ^∞(UnitCircle, ℝ) :=
  ⟨fun z ↦ min (dist z y) 1, memℓp_infty ⟨1, by
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
    exact min_le_right _ _⟩⟩

/-- For every $y \in S^1$, `circleDistCutSignal y` belongs to `circleLipSignals`. -/
lemma circleDistCutSignal_mem (y : UnitCircle) :
    circleDistCutSignal y ∈ circleLipSignals := by
  refine ⟨LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · simp only [circleDistCutSignal, Real.dist_eq, NNReal.coe_one, one_mul]
    have hsub : |min (dist z₁ y) 1 - min (dist z₂ y) 1| ≤ |dist z₁ y - dist z₂ y| := by
      have hab := le_abs_self (dist z₁ y - dist z₂ y)
      have hba := neg_abs_le (dist z₁ y - dist z₂ y)
      rcases le_total (dist z₁ y) 1 with h1 | h1 <;> rcases le_total (dist z₂ y) 1 with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_le]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right h1, min_eq_left h2, abs_le]; exact ⟨by linarith, by linarith⟩
      · simp [min_eq_right h1, min_eq_right h2]
    exact hsub.trans (abs_dist_sub_le z₁ z₂ y)
  · exact ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩

/-- The induced signal distance on `UnitCircle` from `circleLipSignals` is
$D_{S^1}(x, y) = \min(\|x - y\|_2, 1)$. -/
theorem signalDist_circleLipSignals_eq (x y : UnitCircle) :
    signalDist circleLipSignals x y = min (dist x y) 1 := by
  have hfin := signalEDist_ne_top_of_isBounded isCompact_circleLipSignals.isBounded
  have hne : circleLipSignals.Nonempty := ⟨circleDistCutSignal y, circleDistCutSignal_mem y⟩
  refine le_antisymm ?_ ?_
  · rw [signalDist_eq_ciSup hne hfin]
    have : Nonempty circleLipSignals := hne.to_subtype
    refine ciSup_le fun φ ↦ le_min ?_ ?_
    · have h := φ.2.1.dist_le_mul x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
    · rw [abs_le]
      exact ⟨by linarith [(φ.2.2 x).1, (φ.2.2 y).2], by linarith [(φ.2.2 x).2, (φ.2.2 y).1]⟩
  · have h := abs_sub_le_signalDist hfin (circleDistCutSignal_mem y) x y
    have h0 : circleDistCutSignal y y = 0 := by simp [circleDistCutSignal]
    have hx : 0 ≤ circleDistCutSignal y x := le_min dist_nonneg zero_le_one
    rw [h0, sub_zero, abs_of_nonneg hx] at h
    exact h

/-- `circleLipSignals` endows `UnitCircle` with a genuine metric structure. -/
instance instIsSignalMetricCircleLipSignals : IsSignalMetric circleLipSignals := by
  rw [isSignalMetric_of_isBounded_iff isCompact_circleLipSignals.isBounded]
  intro x y h
  have hd : min (dist x y) 1 = 0 := by
    have hy := h (circleDistCutSignal y) (circleDistCutSignal_mem y)
    simpa [circleDistCutSignal] using hy
  rcases min_eq_iff.mp hd with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact dist_eq_zero.mp h0
  · norm_num at h1

/-- Canonical homeomorphism between `SignalDomain circleLipSignals` and `UnitCircle`. -/
def homeomorphCircleSignalDomain : SignalDomain circleLipSignals ≃ₜ UnitCircle where
  toEquiv := (toSignalDomain circleLipSignals).symm
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun a hab ↦ ?_⟩
    have hsd : min (dist ((toSignalDomain circleLipSignals).symm a)
        ((toSignalDomain circleLipSignals).symm b)) 1 < min ε (1 / 2) := by
      rwa [← signalDist_circleLipSignals_eq, ← dist_signalDomain_eq]
    have hlt1 : min (dist ((toSignalDomain circleLipSignals).symm a)
        ((toSignalDomain circleLipSignals).symm b)) 1 < 1 :=
      hsd.trans_le ((min_le_right _ _).trans (by norm_num))
    have hmin_eq : min (dist ((toSignalDomain circleLipSignals).symm a)
        ((toSignalDomain circleLipSignals).symm b)) 1 =
        dist ((toSignalDomain circleLipSignals).symm a)
          ((toSignalDomain circleLipSignals).symm b) := by
      by_contra hne
      have hge : 1 ≤ dist ((toSignalDomain circleLipSignals).symm a)
          ((toSignalDomain circleLipSignals).symm b) :=
        not_lt.mp fun hlt ↦ hne (min_eq_left hlt.le)
      rw [min_eq_right hge] at hlt1
      exact lt_irrefl 1 hlt1
    rw [hmin_eq] at hsd
    exact hsd.trans_le (min_le_left _ _)
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    change dist (toSignalDomain circleLipSignals x) (toSignalDomain circleLipSignals y) ≤
      (1 : ℝ≥0) * dist x y
    rw [dist_toSignalDomain, signalDist_circleLipSignals_eq, NNReal.coe_one, one_mul]
    exact min_le_left _ _

@[simp, grind =]
lemma homeomorphCircleSignalDomain_toSignalDomain (x : UnitCircle) :
    homeomorphCircleSignalDomain (toSignalDomain circleLipSignals x) = x := rfl

/-- `SignalDomain circleLipSignals` is compact. -/
instance instCompactSpaceCircleSignalDomain : CompactSpace (SignalDomain circleLipSignals) :=
  homeomorphCircleSignalDomain.symm.compactSpace

/-- `SignalDomain circleLipSignals` is complete. -/
instance instCompleteSpaceCircleSignalDomain : CompleteSpace (SignalDomain circleLipSignals) :=
  inferInstance

/-- Planar rotation on $\mathbb{R}^2$ by angle $\theta \in \mathbb{R}$. -/
def euclidRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then v 0 * Real.cos θ - v 1 * Real.sin θ else v 0 * Real.sin θ + v 1 * Real.cos θ

@[simp, grind =]
lemma euclidRot_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    euclidRot θ v 0 = v 0 * Real.cos θ - v 1 * Real.sin θ := rfl

@[simp, grind =]
lemma euclidRot_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    euclidRot θ v 1 = v 0 * Real.sin θ + v 1 * Real.cos θ := rfl

private lemma euclidRot_zero (v : EuclideanSpace ℝ (Fin 2)) : euclidRot 0 v = v := by
  ext i; fin_cases i <;> simp

private lemma euclidRot_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    euclidRot (θ₁ + θ₂) v = euclidRot θ₁ (euclidRot θ₂ v) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

private lemma euclidRot_sub (θ : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    euclidRot θ (v - w) = euclidRot θ v - euclidRot θ w := by
  ext i; fin_cases i <;> simp <;> ring

private lemma norm_sq_euclidRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖euclidRot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, euclidRot_apply_zero, euclidRot_apply_one]
  calc (v 0 * Real.cos θ - v 1 * Real.sin θ) ^ 2 + (v 0 * Real.sin θ + v 1 * Real.cos θ) ^ 2
    _ = (v 0 ^ 2 + v 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `euclidRot θ` preserves the Euclidean unit circle $S^1$. -/
lemma euclidRot_mem_unitCircle (θ : ℝ) (x : UnitCircle) :
    euclidRot θ x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclidRot,
    mem_sphere_zero_iff_norm.mp x.2]

/-- Planar rotation $\rho_\theta : S^1 \simeq_{\mathrm{iso}} S^1$ by angle $\theta \in \mathbb{R}$,
mapping $(x_0, x_1) \mapsto (x_0 \cos\theta - x_1 \sin\theta,\, x_0 \sin\theta + x_1 \cos\theta)$.
-/
def circleRot (θ : ℝ) : UnitCircle ≃ᵢ UnitCircle where
  toFun x := ⟨euclidRot θ x.1, euclidRot_mem_unitCircle θ x⟩
  invFun x := ⟨euclidRot (-θ) x.1, euclidRot_mem_unitCircle (-θ) x⟩
  left_inv x := Subtype.ext (by dsimp only; rw [← euclidRot_add, neg_add_cancel, euclidRot_zero])
  right_inv x := Subtype.ext (by dsimp only; rw [← euclidRot_add, add_neg_cancel, euclidRot_zero])
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (euclidRot θ x.1) (euclidRot θ y.1) = dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, ← euclidRot_sub,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclidRot]

@[simp, grind =]
lemma circleRot_apply_zero (θ : ℝ) (x : UnitCircle) :
    (circleRot θ x).1 0 = x.1 0 * Real.cos θ - x.1 1 * Real.sin θ := rfl

@[simp, grind =]
lemma circleRot_apply_one (θ : ℝ) (x : UnitCircle) :
    (circleRot θ x).1 1 = x.1 0 * Real.sin θ + x.1 1 * Real.cos θ := rfl

@[simp, grind =]
theorem circleRot_zero : circleRot 0 = 1 := by
  ext x i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (euclidRot_zero x.1)

/-- Group homomorphism law $\rho_{\theta_1 + \theta_2} = \rho_{\theta_1} \rho_{\theta_2}$ on
`UnitCircle ≃ᵢ UnitCircle`. -/
theorem circleRot_add (θ₁ θ₂ : ℝ) : circleRot (θ₁ + θ₂) = circleRot θ₁ * circleRot θ₂ := by
  ext x i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (euclidRot_add θ₁ θ₂ x.1)

@[simp, grind =]
theorem circleRot_neg (θ : ℝ) : circleRot (-θ) = (circleRot θ)⁻¹ := by ext; rfl

/-- Chord-arc bound $\|\rho_\theta(x) - \rho_\varphi(x)\|_2 \le |\theta - \varphi|$ for all
$\theta, \varphi \in \mathbb{R}$ and $x \in S^1$. -/
theorem dist_circleRot_apply_le (θ φ : ℝ) (x : UnitCircle) :
    dist (circleRot θ x) (circleRot φ x) ≤ |θ - φ| := by
  rw [← sq_le_sq₀ dist_nonneg (abs_nonneg _), Subtype.dist_eq, dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
    have h := (EuclideanSpace.sphere_zero_eq 1 zero_le_one).subset x.2
    simpa [Fin.sum_univ_two] using h
  have hcos : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
    have h2 : θ - φ = 2 * ((θ - φ) / 2) := by ring
    have hsc := Real.sin_sq_add_cos_sq ((θ - φ) / 2)
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith
  have hsin_sq : Real.sin ((θ - φ) / 2) ^ 2 ≤ ((θ - φ) / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  simp only [PiLp.sub_apply, circleRot_apply_zero, circleRot_apply_one]
  calc (x.1 0 * Real.cos θ - x.1 1 * Real.sin θ - (x.1 0 * Real.cos φ - x.1 1 * Real.sin φ)) ^ 2 +
        (x.1 0 * Real.sin θ + x.1 1 * Real.cos θ - (x.1 0 * Real.sin φ + x.1 1 * Real.cos φ)) ^ 2
    _ = (x.1 0 ^ 2 + x.1 1 ^ 2) *
          ((Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2) := by ring
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + (Real.sin φ ^ 2 + Real.cos φ ^ 2) -
          2 * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by rw [hx]; ring
    _ = 2 - 2 * Real.cos (θ - φ) := by
          rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, Real.cos_sub]
          ring
    _ = 4 * Real.sin ((θ - φ) / 2) ^ 2 := by rw [hcos]; ring
    _ ≤ 4 * ((θ - φ) / 2) ^ 2 := by gcongr
    _ = (θ - φ) ^ 2 := by ring

private lemma isSignalOperation_circleRot (θ : ℝ) :
    IsSignalOperation circleLipSignals (circleRot θ) := by
  rintro φ ⟨hlip, hIcc⟩
  refine ⟨?_, fun x ↦ hIcc (circleRot θ x)⟩
  have h := hlip.comp (circleRot θ).isometry.lipschitzWith
  rwa [mul_one] at h

/-- Every planar rotation $\rho_\theta$ defines an invertible `circleLipSignals`-operation. -/
theorem circleRot_mem_signalAut (θ : ℝ) :
    (circleRot θ).toEquiv ∈ signalAut circleLipSignals :=
  ⟨isSignalOperation_circleRot θ, isSignalOperation_circleRot (-θ)⟩

/-- Group homomorphism $\mathbb{Q} \to \mathrm{Perm}(S^1)$ sending $q \mapsto \rho_{2\pi q}$. -/
def circleRatRotHom : Multiplicative ℚ →* Equiv.Perm UnitCircle where
  toFun q := (circleRot (2 * Real.pi * ((Multiplicative.toAdd q : ℚ) : ℝ))).toEquiv
  map_one' := by simp only [toAdd_one, Rat.cast_zero, mul_zero, circleRot_zero]; rfl
  map_mul' q₁ q₂ := by simp only [toAdd_mul, Rat.cast_add, mul_add, circleRot_add]; rfl

/-- Subgroup $G = \{\rho_{2\pi q} \mid q \in \mathbb{Q}\} \le \mathrm{Perm}(S^1)$ of rational-angle
rotations. -/
def circleRatRotSubgroup : Subgroup (Equiv.Perm UnitCircle) := circleRatRotHom.range

/-- The unit-circle rational-rotation perception pair $(\mathrm{Lip}_1(S^1, [0, 1]),
\{\rho_{2\pi q} \mid q \in \mathbb{Q}\})$. -/
def circleRatRotPair : PerceptionPair UnitCircle where
  signals := circleLipSignals
  group := circleRatRotSubgroup
  group_le_aut := by rintro _ ⟨q, rfl⟩; exact circleRot_mem_signalAut _

/-- `circleRatRotPair.signals` induces a genuine metric on `UnitCircle`. -/
instance instIsSignalMetricCircleRatRotSignals : IsSignalMetric circleRatRotPair.signals :=
  instIsSignalMetricCircleLipSignals

/-- The signal space `circleRatRotPair.Signals` is compact. -/
instance instCompactSpaceCircleRatRotSignals : CompactSpace circleRatRotPair.Signals :=
  isCompact_iff_compactSpace.mp isCompact_circleLipSignals

/-- The domain `circleRatRotPair.Domain` is compact. -/
instance instCompactSpaceCircleRatRotDomain : CompactSpace circleRatRotPair.Domain :=
  instCompactSpaceCircleSignalDomain

private lemma autDist_circleRot_le (θ₁ θ₂ : ℝ) :
    autDist circleLipSignals (circleRot θ₁) (circleRot θ₂) ≤ |θ₁ - θ₂| := by
  rw [autDist_eq_uniformDist, uniformDist_def]
  refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (iSup_le fun x ↦ ?_)
  have hfin := signalEDist_ne_top_of_isBounded isCompact_circleLipSignals.isBounded
    (circleRot θ₁ x) (circleRot θ₂ x)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  calc signalDist circleLipSignals (circleRot θ₁ x) (circleRot θ₂ x)
    _ = min (dist (circleRot θ₁ x) (circleRot θ₂ x)) 1 := signalDist_circleLipSignals_eq _ _
    _ ≤ dist (circleRot θ₁ x) (circleRot θ₂ x) := min_le_left _ _
    _ ≤ |θ₁ - θ₂| := dist_circleRot_apply_le θ₁ θ₂ x

/-- Despite `circleRatRotPair.Signals` and `circleRatRotPair.Domain` both being compact metric
spaces, the rational rotation group `circleRatRotPair.GroupSpace` is not complete. -/
theorem not_completeSpace_circleRatRotGroup : ¬ CompleteSpace circleRatRotPair.GroupSpace := by
  intro hcomp
  have hex : ∀ n : ℕ, ∃ q : ℚ, dist (Real.sqrt 2) (q : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
    Rat.denseRange_cast.exists_dist_lt (Real.sqrt 2) (by positivity)
  choose q hq using hex
  have hq_tendsto : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hq n).le
  let gSeq : ℕ → circleRatRotPair.GroupSpace := fun n ↦
    ⟨(toPerm circleLipSignals).symm (circleRatRotHom (Multiplicative.ofAdd (q n))),
      ⟨Multiplicative.ofAdd (q n), rfl⟩⟩
  have hθ_cauchy : CauchySeq (fun n ↦ 2 * Real.pi * (q n : ℝ)) :=
    ((continuous_const.mul continuous_id).tendsto _ |>.comp hq_tendsto).cauchySeq
  have hg_cauchy : CauchySeq gSeq := by
    rw [Metric.cauchySeq_iff] at hθ_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hθ_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    have hd : dist (gSeq m) (gSeq n) =
        autDist circleLipSignals (circleRot (2 * Real.pi * (q m : ℝ)))
          (circleRot (2 * Real.pi * (q n : ℝ))) := rfl
    rw [hd, Real.dist_eq]
    exact autDist_circleRot_le _ _
  obtain ⟨gLim, hg_lim⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  obtain ⟨r_mul, hr⟩ : circleRatRotPair.groupPerm gLim ∈ circleRatRotSubgroup := gLim.2
  let r : ℚ := Multiplicative.toAdd r_mul
  have heval_sd : Tendsto (fun n ↦
      signalDist circleLipSignals (circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint)
        (circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ signalDist_nonneg _ _ _) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hg_lim)
    have hfin : autEDist circleLipSignals (circleRatRotPair.groupPerm (gSeq n))
        (circleRatRotPair.groupPerm gLim) ≠ ⊤ :=
      autEDist_ne_top_of_boundedSpace _ _
    have hle : signalEDist circleLipSignals (circleRatRotPair.groupPerm (gSeq n) circleBasepoint)
        (circleRatRotPair.groupPerm gLim circleBasepoint) ≤
        autEDist circleLipSignals (circleRatRotPair.groupPerm (gSeq n))
          (circleRatRotPair.groupPerm gLim) := by
      rw [autEDist_eq_uniformEDist]
      exact le_iSup (fun x ↦ signalEDist circleLipSignals _ _) circleBasepoint
    have hperm : circleRatRotPair.groupPerm gLim circleBasepoint =
        circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint := by
      rw [← hr]
      rfl
    rw [← hperm]
    exact ENNReal.toReal_mono hfin hle
  have hpt : Tendsto (fun n ↦ toSignalDomain circleLipSignals
      (circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint)) atTop
      (𝓝 (toSignalDomain circleLipSignals
        (circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_toSignalDomain] using heval_sd
  have hpt_circle : Tendsto (fun n ↦ circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint) atTop
      (𝓝 (circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint)) := by
    have hcomp_pt := (homeomorphCircleSignalDomain.continuous.tendsto
      (toSignalDomain circleLipSignals
        (circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint))).comp hpt
    simpa only [Function.comp_def, homeomorphCircleSignalDomain_toSignalDomain] using hcomp_pt
  have hshift : Tendsto (fun n ↦ circleRot (-(2 * Real.pi * (r : ℝ)))
      (circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint)) atTop (𝓝 circleBasepoint) := by
    have h1 := ((circleRot (-(2 * Real.pi * (r : ℝ)))).continuous.tendsto _).comp hpt_circle
    have hbase : circleRot (-(2 * Real.pi * (r : ℝ)))
        (circleRot (2 * Real.pi * (r : ℝ)) circleBasepoint) = circleBasepoint :=
      (circleRot (2 * Real.pi * (r : ℝ))).left_inv circleBasepoint
    rwa [hbase] at h1
  have hcoord_cont : Continuous (fun x : UnitCircle ↦ x.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
  have hcos_one : Tendsto (fun n ↦ Real.cos (2 * Real.pi * ((q n : ℝ) - (r : ℝ)))) atTop (𝓝 1) := by
    have h1 := (hcoord_cont.tendsto circleBasepoint).comp hshift
    have hcongr : (fun x ↦ x.1 0) ∘ (fun n ↦ circleRot (-(2 * Real.pi * (r : ℝ)))
        (circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint)) =
        fun n ↦ Real.cos (2 * Real.pi * ((q n : ℝ) - (r : ℝ))) := by
      ext n
      have hmul : circleRot (-(2 * Real.pi * (r : ℝ)))
          (circleRot (2 * Real.pi * (q n : ℝ)) circleBasepoint) =
          circleRot (2 * Real.pi * ((q n : ℝ) - (r : ℝ))) circleBasepoint := by
        have hang : 2 * Real.pi * ((q n : ℝ) - (r : ℝ)) =
            -(2 * Real.pi * (r : ℝ)) + 2 * Real.pi * (q n : ℝ) := by ring
        rw [hang, circleRot_add]
        rfl
      simp only [Function.comp_apply, hmul, circleRot_apply_zero, circleBasepoint_zero,
        circleBasepoint_one, one_mul, zero_mul, sub_zero]
    rw [hcongr] at h1
    rwa [circleBasepoint_zero] at h1
  have hcos_lim : Tendsto (fun n ↦ Real.cos (2 * Real.pi * ((q n : ℝ) - (r : ℝ)))) atTop
      (𝓝 (Real.cos (2 * Real.pi * (Real.sqrt 2 - (r : ℝ))))) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * (t - (r : ℝ)))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
    exact (hcont.tendsto (Real.sqrt 2)).comp hq_tendsto
  have hcos_eq : Real.cos (2 * Real.pi * (Real.sqrt 2 - (r : ℝ))) = 1 :=
    tendsto_nhds_unique hcos_lim hcos_one
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_eq
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsub_eq : Real.sqrt 2 - (r : ℝ) = (k : ℝ) :=
    mul_left_cancel₀ h2pi (by linarith)
  refine irrational_sqrt_two ⟨k + r, ?_⟩
  push_cast
  linarith

/-- The rational rotation group `circleRatRotPair.GroupSpace` is not compact. -/
theorem not_compactSpace_circleRatRotGroup : ¬ CompactSpace circleRatRotPair.GroupSpace := by
  intro h
  exact not_completeSpace_circleRatRotGroup inferInstance

end CircleExample

/-! ### Part 2: Rational unit-interval perception pair and non-compact GENEO space -/

section RatIntervalExample

/-- The rational unit interval $\mathbb{Q} \cap [0, 1]$, equipped with its Euclidean subspace
metric from $\mathbb{Q}$. -/
abbrev RatUnitInterval : Type := { q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 }

/-- Nonemptiness of `RatUnitInterval` witnessed by $0$. -/
scoped instance instNonemptyRatUnitInterval : Nonempty RatUnitInterval :=
  ⟨⟨0, by simp⟩⟩

private def ratToRealIcc (q : RatUnitInterval) : Set.Icc (0 : ℝ) 1 :=
  ⟨(q.1 : ℝ), q.2⟩

private lemma isometry_ratToRealIcc : Isometry ratToRealIcc :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma denseRange_ratToRealIcc : DenseRange ratToRealIcc := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
  · refine ⟨⟨0, by simp⟩, ?_⟩
    simp [ratToRealIcc, Subtype.dist_eq, ← hx0, hε]
  · let a : ℝ := max 0 (x.1 - ε / 2)
    have ha_lt : a < x.1 := max_lt hx_pos (by linarith)
    obtain ⟨q, hqa, hqx⟩ := exists_rat_btwn ha_lt
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := (le_max_left 0 _).trans hqa.le
    have hq1 : (q : ℝ) ≤ 1 := hqx.le.trans x.2.2
    refine ⟨⟨q, hq0, hq1⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [ratToRealIcc]
    rw [abs_of_pos (sub_pos.mpr hqx)]
    have hsub : x.1 - ε / 2 < (q : ℝ) := (le_max_right 0 _).trans_lt hqa
    linarith

/-- The set $\Phi = \mathrm{Lip}_1(\mathbb{Q} \cap [0, 1], [0, 1]) \subseteq
\ell^\infty(\mathbb{Q} \cap [0, 1], \mathbb{R})$ of $1$-Lipschitz $[0, 1]$-valued signals on
`RatUnitInterval`. -/
def ratIntervalLipSignals : Set ℓ^∞(RatUnitInterval, ℝ) :=
  { φ : ℓ^∞(RatUnitInterval, ℝ) | LipschitzWith 1 (fun q : RatUnitInterval ↦ φ q) ∧
    ∀ q : RatUnitInterval, φ q ∈ Set.Icc (0 : ℝ) 1 }

/-- `ratIntervalLipSignals` is totally bounded in $\ell^\infty(\mathbb{Q} \cap [0, 1], \mathbb{R})$,
proved by isometric dense extension into the Arzelà–Ascoli compact subset of `C([0, 1], ℝ)`. -/
theorem totallyBounded_ratIntervalLipSignals : TotallyBounded ratIntervalLipSignals := by
  let di := isometry_ratToRealIcc.isUniformInducing.isDenseInducing denseRange_ratToRealIcc
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) :=
    { f : Set.Icc (0 : ℝ) 1 →ᵇ ℝ |
      LipschitzWith 1 (fun x : Set.Icc (0 : ℝ) 1 ↦ f x) ∧
      ∀ x : Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1 }
  have hext : ∀ φ : ratIntervalLipSignals,
      Continuous (di.extend (fun q : RatUnitInterval ↦ φ.1 q)) ∧
      LipschitzWith 1 (di.extend (fun q : RatUnitInterval ↦ φ.1 q)) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        di.extend (fun q : RatUnitInterval ↦ φ.1 q) x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ q : RatUnitInterval,
        di.extend (fun q : RatUnitInterval ↦ φ.1 q) (ratToRealIcc q) = φ.1 q) := by
    intro φ
    let g := di.extend (fun q : RatUnitInterval ↦ φ.1 q)
    have hcont : Continuous g :=
      (uniformContinuous_uniformly_extend isometry_ratToRealIcc.isUniformInducing
        denseRange_ratToRealIcc φ.2.1.uniformContinuous).continuous
    have heq_on : ∀ q : RatUnitInterval, g (ratToRealIcc q) = φ.1 q :=
      uniformly_extend_of_ind isometry_ratToRealIcc.isUniformInducing
        denseRange_ratToRealIcc φ.2.1.uniformContinuous
    have hlip : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hd : DenseRange (Prod.map ratToRealIcc ratToRealIcc) :=
        denseRange_ratToRealIcc.prodMap denseRange_ratToRealIcc
      have hcl : IsClosed { p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
          dist (g p.1) (g p.2) ≤ (1 : ℝ≥0) * dist p.1 p.2 } :=
        isClosed_le ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd))
          (continuous_const.mul (continuous_fst.dist continuous_snd))
      refine hcl.closure_subset_iff.mpr ?_ (hd (x, y))
      rintro _ ⟨⟨p, q⟩, rfl⟩
      change dist (g (ratToRealIcc p)) (g (ratToRealIcc q)) ≤
        (1 : ℝ≥0) * dist (ratToRealIcc p) (ratToRealIcc q)
      rw [heq_on p, heq_on q, isometry_ratToRealIcc.dist_eq]
      exact φ.2.1.dist_le_mul p q
    have hIcc : ∀ x : Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      have hcl : IsClosed { z : Set.Icc (0 : ℝ) 1 | g z ∈ Set.Icc (0 : ℝ) 1 } :=
        isClosed_Icc.preimage hcont
      refine hcl.closure_subset_iff.mpr ?_ (denseRange_ratToRealIcc x)
      rintro _ ⟨q, rfl⟩
      change g (ratToRealIcc q) ∈ Set.Icc (0 : ℝ) 1
      rw [heq_on q]
      exact φ.2.2 q
    exact ⟨hcont, hlip, hIcc, heq_on⟩
  let E : ratIntervalLipSignals → (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) := fun φ ↦
    BoundedContinuousFunction.mkOfCompact ⟨_, (hext φ).1⟩
  have hE_mem : ∀ φ : ratIntervalLipSignals, E φ ∈ A := fun φ ↦ ⟨(hext φ).2.1, (hext φ).2.2.1⟩
  have hE_iso : Isometry E := by
    refine Isometry.of_dist_eq fun φ₁ φ₂ ↦ ?_
    have hcont_diff : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ |E φ₁ x - E φ₂ x|) :=
      ((E φ₁).continuous.sub (E φ₂).continuous).abs
    have hd : Dense (Set.range ratToRealIcc) := denseRange_ratToRealIcc
    rw [BoundedContinuousFunction.dist_eq_iSup]
    simp only [Real.dist_eq]
    rw [hd.ciSup_eq_ciSup_subtype hcont_diff, Subtype.dist_eq, dist_signal_eq_ciSup]
    apply le_antisymm
    · refine ciSup_le fun z ↦ ?_
      obtain ⟨q, hq⟩ := z.2
      have hval : |E φ₁ z.1 - E φ₂ z.1| = |φ₁.1 q - φ₂.1 q| := by
        rw [← hq]
        change |di.extend _ (ratToRealIcc q) - di.extend _ (ratToRealIcc q)| = _
        rw [(hext φ₁).2.2.2 q, (hext φ₂).2.2.2 q]
      rw [hval]
      exact le_ciSup (by
        simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
          (lp.memℓp (φ₁.1 - φ₂.1)).bddAbove) q
    · refine ciSup_le fun q ↦ ?_
      let zq : Set.range ratToRealIcc := ⟨ratToRealIcc q, mem_range_self q⟩
      have hval : |φ₁.1 q - φ₂.1 q| = |E φ₁ zq.1 - E φ₂ zq.1| := by
        change _ = |di.extend _ (ratToRealIcc q) - di.extend _ (ratToRealIcc q)|
        rw [(hext φ₁).2.2.2 q, (hext φ₂).2.2.2 q]
      rw [hval]
      exact le_ciSup ((isCompact_range hcont_diff).bddAbove.mono
        (by rintro _ ⟨z, rfl⟩; exact ⟨z.1, rfl⟩)) zq
  have htb_sub : TotallyBounded (Set.univ : Set ratIntervalLipSignals) := by
    have hcompA : _root_.IsCompact A := isCompact_lipOne_Icc_bcf
    have htbA : TotallyBounded (E '' Set.univ) :=
      hcompA.totallyBounded.subset (by rintro _ ⟨φ, -, rfl⟩; exact hE_mem φ)
    simpa only [preimage_univ] using
      (totallyBounded_preimage hE_iso.isUniformInducing htbA).subset (subset_preimage_image E univ)
  simpa using htb_sub.image uniformContinuous_subtype_val

/-- Coordinate signal $q \mapsto q$ on `RatUnitInterval`. -/
def ratIntervalIdSignal : ℓ^∞(RatUnitInterval, ℝ) :=
  ⟨fun q ↦ (q.1 : ℝ), memℓp_infty ⟨1, by
    rintro _ ⟨q, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg q.2.1]
    exact q.2.2⟩⟩

/-- `ratIntervalIdSignal` belongs to `ratIntervalLipSignals`. -/
lemma ratIntervalIdSignal_mem : ratIntervalIdSignal ∈ ratIntervalLipSignals := by
  refine ⟨LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun q ↦ q.2⟩
  simp [ratIntervalIdSignal, Subtype.dist_eq, Rat.dist_eq]

/-- Constant zero signal $q \mapsto 0$ in `ratIntervalLipSignals`. -/
lemma zero_mem_ratIntervalLipSignals : (0 : ℓ^∞(RatUnitInterval, ℝ)) ∈ ratIntervalLipSignals :=
  ⟨LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The induced signal distance on `RatUnitInterval` is the Euclidean distance $|p - q|$. -/
theorem signalDist_ratIntervalLipSignals_eq (p q : RatUnitInterval) :
    signalDist ratIntervalLipSignals p q = |(p.1 : ℝ) - (q.1 : ℝ)| := by
  have hfin := signalEDist_ne_top_of_isBounded totallyBounded_ratIntervalLipSignals.isBounded
  have hne : ratIntervalLipSignals.Nonempty := ⟨ratIntervalIdSignal, ratIntervalIdSignal_mem⟩
  refine le_antisymm ?_ ?_
  · rw [signalDist_eq_ciSup hne hfin]
    have : Nonempty ratIntervalLipSignals := hne.to_subtype
    refine ciSup_le fun φ ↦ ?_
    have h := φ.2.1.dist_le_mul p q
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq, Rat.dist_eq] using h
  · exact abs_sub_le_signalDist hfin ratIntervalIdSignal_mem p q

/-- `ratIntervalLipSignals` endows `RatUnitInterval` with a genuine metric structure. -/
instance instIsSignalMetricRatIntervalLipSignals : IsSignalMetric ratIntervalLipSignals := by
  rw [isSignalMetric_of_isBounded_iff totallyBounded_ratIntervalLipSignals.isBounded]
  intro p q h
  exact Subtype.ext (Rat.cast_injective (h ratIntervalIdSignal ratIntervalIdSignal_mem))

/-- `toSignalDomain ratIntervalLipSignals` is an isometry between `RatUnitInterval` and
`SignalDomain ratIntervalLipSignals`. -/
theorem isometry_toSignalDomain_ratInterval :
    Isometry (toSignalDomain ratIntervalLipSignals) :=
  Isometry.of_dist_eq fun p q ↦ by
    rw [dist_toSignalDomain, signalDist_ratIntervalLipSignals_eq, Subtype.dist_eq, Rat.dist_eq]

/-- `SignalDomain ratIntervalLipSignals` is not a complete metric space, witnessed by rational
approximations in $[0, 1]$ to $\sqrt{2}/2$. -/
theorem not_completeSpace_ratIntervalDomain :
    ¬ CompleteSpace (SignalDomain ratIntervalLipSignals) := by
  intro hcomp
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  let α : Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt 2 / 2, ⟨by linarith, by linarith⟩⟩
  have hex : ∀ n : ℕ, ∃ p : RatUnitInterval, dist α (ratToRealIcc p) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ denseRange_ratToRealIcc.exists_dist_lt α (by positivity)
  choose p hp using hex
  have hp_tendsto : Tendsto (fun n ↦ ((p n).1 : ℝ)) atTop (𝓝 (Real.sqrt 2 / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hp n).le
  let xSeq : ℕ → SignalDomain ratIntervalLipSignals := fun n ↦
    toSignalDomain ratIntervalLipSignals (p n)
  have hx_cauchy : CauchySeq xSeq := by
    have hr_cauchy := hp_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hr_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hr_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [xSeq, dist_toSignalDomain, signalDist_ratIntervalLipSignals_eq, Real.dist_eq]
      using hN m hm n hn
  obtain ⟨xLim, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  let r : RatUnitInterval := (toSignalDomain ratIntervalLipSignals).symm xLim
  have hr_lim : Tendsto (fun n ↦ ((p n).1 : ℝ)) atTop (𝓝 (r.1 : ℝ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 := tendsto_iff_dist_tendsto_zero.mp hx_lim
    have hx_eq : xLim = toSignalDomain ratIntervalLipSignals r :=
      (toSignalDomain_apply_symm_apply _ xLim).symm
    rw [hx_eq] at h1
    simpa only [xSeq, dist_toSignalDomain, signalDist_ratIntervalLipSignals_eq, Real.dist_eq]
      using h1
  have heq : Real.sqrt 2 / 2 = (r.1 : ℝ) := tendsto_nhds_unique hp_tendsto hr_lim
  refine irrational_sqrt_two ⟨2 * r.1, ?_⟩
  push_cast
  linarith

/-- Order-reversing reflection $q \mapsto 1 - q$ on `RatUnitInterval`. -/
def ratIntervalFlip : Equiv.Perm RatUnitInterval where
  toFun q := ⟨1 - q.1, by push_cast; exact ⟨sub_nonneg.mpr q.2.2, sub_le_self 1 q.2.1⟩⟩
  invFun q := ⟨1 - q.1, by push_cast; exact ⟨sub_nonneg.mpr q.2.2, sub_le_self 1 q.2.1⟩⟩
  left_inv q := Subtype.ext (by ring)
  right_inv q := Subtype.ext (by ring)

private lemma isSignalOperation_ratIntervalFlip :
    IsSignalOperation ratIntervalLipSignals ratIntervalFlip := by
  rintro φ ⟨hlip, hIcc⟩
  refine ⟨LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun q ↦ hIcc (ratIntervalFlip q)⟩
  have h := hlip.dist_le_mul (ratIntervalFlip p) (ratIntervalFlip q)
  have hdist : dist (ratIntervalFlip p) (ratIntervalFlip q) = dist p q := by
    simp only [ratIntervalFlip, Equiv.coe_fn_mk, Subtype.dist_eq, Rat.dist_eq, Rat.cast_sub,
      Rat.cast_one]
    rw [show 1 - (p.1 : ℝ) - (1 - (q.1 : ℝ)) = -((p.1 : ℝ) - (q.1 : ℝ)) by ring, abs_neg]
  rwa [hdist] at h

/-- `ratIntervalFlip` belongs to `signalAut ratIntervalLipSignals`. -/
theorem ratIntervalFlip_mem_signalAut :
    ratIntervalFlip ∈ signalAut ratIntervalLipSignals :=
  ⟨isSignalOperation_ratIntervalFlip, isSignalOperation_ratIntervalFlip⟩

/-- Reflection subgroup $\langle q \mapsto 1 - q \rangle \le \mathrm{Perm}(\mathbb{Q} \cap [0, 1])$.
-/
def ratIntervalGroup : Subgroup (Equiv.Perm RatUnitInterval) :=
  Subgroup.closure {ratIntervalFlip}

/-- Concrete perception pair on $\mathbb{Q} \cap [0, 1]$ with totally bounded $1$-Lipschitz signals
and reflection group $\langle q \mapsto 1 - q \rangle$. -/
def ratIntervalPair : PerceptionPair RatUnitInterval where
  signals := ratIntervalLipSignals
  group := ratIntervalGroup
  group_le_aut := (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
    ratIntervalFlip_mem_signalAut)

/-- `ratIntervalPair.signals` induces a genuine metric on `RatUnitInterval`. -/
instance instIsSignalMetricRatIntervalPairSignals : IsSignalMetric ratIntervalPair.signals :=
  instIsSignalMetricRatIntervalLipSignals

/-- Boundedness of `ratIntervalPair.Signals` inherited from `[0, 1]`-valuedness of
`ratIntervalLipSignals`. -/
instance instBoundedSpaceRatIntervalSignals : BoundedSpace ratIntervalPair.Signals := by
  refine Metric.boundedSpace_iff.mpr ⟨1, fun φ₁ φ₂ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  refine lp.norm_le_of_forall_le zero_le_one fun q ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(φ₁.2.2 q).1, (φ₂.2.2 q).2], by linarith [(φ₁.2.2 q).2, (φ₂.2.2 q).1]⟩

/-- Non-triviality of `ratIntervalPair.GroupSpace`, witnessed by `ratIntervalFlip ≠ 1`. -/
instance instNontrivialRatIntervalGroup : Nontrivial ratIntervalPair.GroupSpace := by
  refine ⟨⟨1, ⟨(toPerm ratIntervalLipSignals).symm ratIntervalFlip,
    Subgroup.subset_closure (Set.mem_singleton _)⟩, ?_⟩⟩
  intro h
  have hval := congr_arg (fun g : ratIntervalPair.GroupSpace ↦
    ((ratIntervalPair.groupPerm g ⟨0, by simp⟩).1 : ℚ)) h
  rw [groupPerm_one, groupPerm_def] at hval
  change (0 : ℚ) = ((toPerm ratIntervalLipSignals
    ((toPerm ratIntervalLipSignals).symm ratIntervalFlip)) ⟨0, by simp⟩).1 at hval
  rw [toPerm_apply_symm_apply] at hval
  simp [ratIntervalFlip] at hval

/-- Affine combination $x \mapsto t\,\varphi(x) + (1 - t)(1 - \varphi(x))$ on
$\ell^\infty(\mathbb{Q} \cap [0, 1], \mathbb{R})$ for $t \in \mathbb{Q} \cap [0, 1]$. -/
def ratAffineSignal (t : RatUnitInterval) (φ : ℓ^∞(RatUnitInterval, ℝ)) :
    ℓ^∞(RatUnitInterval, ℝ) :=
  ⟨fun x ↦ (t.1 : ℝ) * φ x + (1 - (t.1 : ℝ)) * (1 - φ x), memℓp_infty <| by
    obtain ⟨C, hC⟩ := (lp.memℓp φ).bddAbove
    refine ⟨|(t.1 : ℝ)| * max C 0 + |1 - (t.1 : ℝ)| * (1 + max C 0), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hx : |φ x| ≤ max C 0 := (hC ⟨x, rfl⟩).trans (le_max_left C 0)
    calc ‖(t.1 : ℝ) * φ x + (1 - (t.1 : ℝ)) * (1 - φ x)‖
      _ ≤ ‖(t.1 : ℝ) * φ x‖ + ‖(1 - (t.1 : ℝ)) * (1 - φ x)‖ := norm_add_le _ _
      _ = |(t.1 : ℝ)| * |φ x| + |1 - (t.1 : ℝ)| * |1 - φ x| := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ |(t.1 : ℝ)| * max C 0 + |1 - (t.1 : ℝ)| * (1 + max C 0) := by
          gcongr
          calc |1 - φ x| ≤ |1| + |φ x| := abs_sub _ _
            _ ≤ 1 + max C 0 := by simp [hx]⟩

/-- `ratAffineSignal t` preserves `ratIntervalLipSignals`. -/
lemma ratAffineSignal_mem (t : RatUnitInterval) {φ : ℓ^∞(RatUnitInterval, ℝ)}
    (hφ : φ ∈ ratIntervalLipSignals) :
    ratAffineSignal t φ ∈ ratIntervalLipSignals := by
  have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := t.2.1
  have ht1 : (t.1 : ℝ) ≤ 1 := t.2.2
  have h2t : |2 * (t.1 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun q ↦ ?_⟩
  · simp only [ratAffineSignal, Real.dist_eq, NNReal.coe_one, one_mul]
    calc |(t.1 : ℝ) * φ p + (1 - (t.1 : ℝ)) * (1 - φ p) -
            ((t.1 : ℝ) * φ q + (1 - (t.1 : ℝ)) * (1 - φ q))|
      _ = |(2 * (t.1 : ℝ) - 1) * (φ p - φ q)| := by ring_nf
      _ = |2 * (t.1 : ℝ) - 1| * |φ p - φ q| := abs_mul _ _
      _ ≤ 1 * |φ p - φ q| := by gcongr
      _ ≤ dist p q := by
          rw [one_mul]
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hφ.1.dist_le_mul p q
  · have hq0 : 0 ≤ φ q := (hφ.2 q).1
    have hq1 : φ q ≤ 1 := (hφ.2 q).2
    dsimp only [ratAffineSignal]
    exact ⟨by nlinarith, by nlinarith⟩

/-- For each $t \in \mathbb{Q} \cap [0, 1]$, the affine-reflection operator
$F_t(\varphi)(x) = t\,\varphi(x) + (1 - t)(1 - \varphi(x))$ as a bundled GENEO on
`ratIntervalPair` with respect to the identity homomorphism. -/
def ratAffineGENEO (t : RatUnitInterval) :
    GENEO ratIntervalPair ratIntervalPair (MonoidHom.id ratIntervalPair.GroupSpace) where
  toFun φ := ⟨ratAffineSignal t φ.1, ratAffineSignal_mem t φ.2⟩
  equivariant _ _ := by ext x; rfl
  lipschitz := by
    rw [lipschitzWith_one_signals_iff]
    intro φ₁ φ₂
    have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := t.2.1
    have ht1 : (t.1 : ℝ) ≤ 1 := t.2.2
    have h2t : |2 * (t.1 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun q ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, ratAffineSignal, Real.norm_eq_abs]
    calc |(t.1 : ℝ) * φ₁.1 q + (1 - (t.1 : ℝ)) * (1 - φ₁.1 q) -
            ((t.1 : ℝ) * φ₂.1 q + (1 - (t.1 : ℝ)) * (1 - φ₂.1 q))|
      _ = |2 * (t.1 : ℝ) - 1| * |φ₁.1 q - φ₂.1 q| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 1 * ‖φ₁.1 - φ₂.1‖ := by
          gcongr
          simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
            lp.norm_apply_le_norm ENNReal.top_ne_zero (φ₁.1 - φ₂.1) q
      _ = ‖φ₁.1 - φ₂.1‖ := one_mul _

@[simp, grind =]
lemma ratAffineGENEO_apply_coe (t : RatUnitInterval) (φ : ratIntervalPair.Signals)
    (q : RatUnitInterval) :
    (ratAffineGENEO t φ).1 q = (t.1 : ℝ) * φ.1 q + (1 - (t.1 : ℝ)) * (1 - φ.1 q) := rfl

/-- The subspace $\mathcal{F} = \{F_t \mid t \in \mathbb{Q} \cap [0, 1]\}$ of GENEOs on
`ratIntervalPair`. -/
def ratAffineGENEOSpace :
    Set (GENEO ratIntervalPair ratIntervalPair (MonoidHom.id ratIntervalPair.GroupSpace)) :=
  Set.range ratAffineGENEO

/-- Collectionwise surjectivity of `ratAffineGENEOSpace`: the images $\{F(\Phi) \mid F \in
\mathcal{F}\}$ cover `ratIntervalPair.Signals` (witnessed at $t = 1$, where $F_1 = \mathrm{id}$). -/
theorem ratAffineGENEOSpace_covers :
    ∀ ψ : ratIntervalPair.Signals,
      ∃ F ∈ ratAffineGENEOSpace, ∃ φ : ratIntervalPair.Signals, F φ = ψ := by
  intro ψ
  refine ⟨ratAffineGENEO ⟨1, by simp⟩, ⟨⟨1, by simp⟩, rfl⟩, ψ, ?_⟩
  ext q
  simp only [ratAffineGENEO_apply_coe, Rat.cast_one]
  ring

/-- The uniform GENEO distance between `ratAffineGENEO s` and `ratAffineGENEO t` equals
$|(s : \mathbb{R}) - (t : \mathbb{R})|$. -/
theorem dist_ratAffineGENEO (s t : RatUnitInterval) :
    dist (ratAffineGENEO s) (ratAffineGENEO t) = |(s.1 : ℝ) - (t.1 : ℝ)| := by
  have : Nonempty ratIntervalPair.Signals := ⟨⟨0, zero_mem_ratIntervalLipSignals⟩⟩
  refine le_antisymm ?_ ?_
  · rw [GENEO.dist_eq_ciSup]
    refine ciSup_le fun φ ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    refine lp.norm_le_of_forall_le (abs_nonneg _) fun q ↦ ?_
    have hq0 : 0 ≤ φ.1 q := (φ.2.2 q).1
    have hq1 : φ.1 q ≤ 1 := (φ.2.2 q).2
    have h2φ : |2 * φ.1 q - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, ratAffineGENEO_apply_coe]
    calc |(s.1 : ℝ) * φ.1 q + (1 - (s.1 : ℝ)) * (1 - φ.1 q) -
            ((t.1 : ℝ) * φ.1 q + (1 - (t.1 : ℝ)) * (1 - φ.1 q))|
      _ = |(s.1 : ℝ) - (t.1 : ℝ)| * |2 * φ.1 q - 1| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |(s.1 : ℝ) - (t.1 : ℝ)| * 1 := by gcongr
      _ = |(s.1 : ℝ) - (t.1 : ℝ)| := mul_one _
  · let φ₀ : ratIntervalPair.Signals := ⟨0, zero_mem_ratIntervalLipSignals⟩
    refine le_trans ?_ (GENEO.dist_apply_le_dist (ratAffineGENEO s) (ratAffineGENEO t) φ₀)
    rw [Subtype.dist_eq, dist_eq_norm]
    have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((ratAffineGENEO s φ₀).1 - (ratAffineGENEO t φ₀).1) ⟨0, by simp⟩
    have heval : ‖((ratAffineGENEO s φ₀).1 - (ratAffineGENEO t φ₀).1) ⟨0, by simp⟩‖ =
        |(s.1 : ℝ) - (t.1 : ℝ)| := by
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, ratAffineGENEO_apply_coe, φ₀,
        lp.coeFn_zero, Pi.zero_apply]
      rw [show (s.1 : ℝ) * 0 + (1 - (s.1 : ℝ)) * (1 - 0) -
        ((t.1 : ℝ) * 0 + (1 - (t.1 : ℝ)) * (1 - 0)) = -((s.1 : ℝ) - (t.1 : ℝ)) by ring, abs_neg]
    rwa [heval] at h0

/-- `ratAffineGENEO` is an isometric embedding of `RatUnitInterval` into `GENEO`. -/
theorem isometry_ratAffineGENEO : Isometry ratAffineGENEO :=
  Isometry.of_dist_eq fun s t ↦ by rw [dist_ratAffineGENEO, Subtype.dist_eq, Rat.dist_eq]

/-- `ratAffineGENEOSpace` is infinite. -/
instance instInfiniteRatAffineGENEOSpace : Infinite ratAffineGENEOSpace := by
  let seq : ℕ → ratAffineGENEOSpace := fun n ↦
    ⟨ratAffineGENEO ⟨1 / ((n : ℚ) + 1), by
      push_cast; refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩,
      ⟨_, rfl⟩⟩
  refine Infinite.of_injective seq fun m n hmn ↦ ?_
  have ht := isometry_ratAffineGENEO.injective (Subtype.ext_iff.mp hmn)
  have hq : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
    simpa using congr_arg (fun x : RatUnitInterval ↦ (x.1 : ℝ)) ht
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp at hq
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

/-- `ratAffineGENEOSpace` is not compact in the uniform operator metric $D_{\mathrm{GENEO}}$. -/
theorem not_isCompact_ratAffineGENEOSpace : ¬ _root_.IsCompact ratAffineGENEOSpace := by
  intro hcomp
  have huniv : _root_.IsCompact (Set.univ : Set RatUnitInterval) := by
    rwa [isometry_ratAffineGENEO.isEmbedding.isCompact_iff, image_univ]
  have : CompactSpace RatUnitInterval := isCompact_univ_iff.mp huniv
  let e : RatUnitInterval ≃ᵢ SignalDomain ratIntervalLipSignals :=
    { toEquiv := toSignalDomain ratIntervalLipSignals
      isometry_toFun := isometry_toSignalDomain_ratInterval }
  have : CompactSpace (SignalDomain ratIntervalLipSignals) := e.toHomeomorph.compactSpace
  exact not_completeSpace_ratIntervalDomain inferInstance

/-- Subtype form of `not_isCompact_ratAffineGENEOSpace`: `↥ratAffineGENEOSpace` is not a compact
space. -/
theorem not_compactSpace_ratAffineGENEOSpace : ¬ CompactSpace ratAffineGENEOSpace :=
  fun h ↦ not_isCompact_ratAffineGENEOSpace (isCompact_iff_compactSpace.mpr h)

end RatIntervalExample

end PerceptionPair

end

end Papers.arxiv_2210_04043
