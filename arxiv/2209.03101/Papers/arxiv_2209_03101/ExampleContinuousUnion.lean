module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2209_03101.ExampleCircleSurface
public import Papers.arxiv_2209_03101.LinearSubspaces
public import Papers.arxiv_2209_03101.MetricSubspaces

/-!
# Continuous Function and Circle-Union-Line Examples (`arXiv:2209.03101v1`)

This module formalizes Examples 4.2 and 4.5 from Section 4 (`\label{sec3}`) of Jitender Singh and
T. D. Narang, *"Round and sleek subspaces of linear metric spaces and metric spaces"*
(`arXiv:2209.03101v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous functions $\mathscr{C}[0, 1]$ with the supremum norm (Example 4.2, lines
   396--416)**:
   - Establishes `norm_continuousMap_unitInterval_eq_sSup` ($\|f\| = \sup_{t \in [0, 1]} |f(t)|$) on
     `C(Set.Icc (0 : ℝ) 1, ℝ)`.
   - Defines the evaluation-at-zero affine hyperplane `evalZeroSlice c`
     ($M_c = \{f \mid f(0) = c\}$, for any $c \in \mathbb{R}$, covering $c \in [0, 1]$), proves
     affine closure
     $(1 - t) f + t g \in M_c$, roundness, and sleekness (`isRoundMetricSpace_evalZeroSlice`,
     `isSleekMetricSpace_evalZeroSlice`), and refutes strict convexity of $\mathscr{C}[0, 1]$
     (`not_isStrictlyConvexLinearMetric_continuousMap_unitInterval`).
   - Defines the closed unit ball `continuousMapUnitBall` ($D = \{f \mid \sup_{t \in [0, 1]} |f(t)|
     \le 1\}$), identifies it with `Metric.closedBall 0 1`, and proves roundness.
2. **Circle union vertical line (Example 4.5, lines 451--453)**:
   - Defines $X = \mathbb{S}^1 \cup (\{2\} \times \mathbb{R}) \subseteq \mathbb{R}^2$
     (`circleUnionVerticalLine`), proves `circleInUnion` is proper, nonempty, open, and not sleek,
     shows `circleUnionVerticalLine` has no isolated points, and deduces topological and
     compatible-metric non-sleekness (`not_isSleekSpace_circleUnionVerticalLine`).

## Main declarations

- `Papers.«arxiv-2209.03101».bddAbove_abs_image_unitInterval`,
  `Papers.«arxiv-2209.03101».norm_continuousMap_unitInterval_eq_sSup`,
  `Papers.«arxiv-2209.03101».evalZeroSlice`,
  `Papers.«arxiv-2209.03101».nonempty_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».affineCombo_mem_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».convex_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».isRoundSpace_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».isSleekSpace_evalZeroSlice`,
  `Papers.«arxiv-2209.03101».not_isStrictlyConvexLinearMetric_continuousMap_unitInterval`,
  `Papers.«arxiv-2209.03101».continuousMapUnitBall`,
  `Papers.«arxiv-2209.03101».continuousMapUnitBall_eq_closedBall`,
  `Papers.«arxiv-2209.03101».convex_continuousMapUnitBall`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_continuousMapUnitBall`,
  `Papers.«arxiv-2209.03101».isRoundSpace_continuousMapUnitBall`.
- `Papers.«arxiv-2209.03101».circleUnionVerticalLine`,
  `Papers.«arxiv-2209.03101».circleInUnion`,
  `Papers.«arxiv-2209.03101».isOpen_circleInUnion`,
  `Papers.«arxiv-2209.03101».nonempty_circleInUnion`,
  `Papers.«arxiv-2209.03101».circleInUnion_ne_univ`,
  `Papers.«arxiv-2209.03101».not_isOpen_singleton_circleUnionVerticalLine`,
  `Papers.«arxiv-2209.03101».circleInUnionHomeomorphUnitCircle`,
  `Papers.«arxiv-2209.03101».not_isSleekSpace_circleInUnion`,
  `Papers.«arxiv-2209.03101».not_isSleekSpace_circleUnionVerticalLine`,
  `Papers.«arxiv-2209.03101».not_isSleekMetricSpace_circleUnionVerticalLine_of_compatible`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 4
  (`\label{sec3}`): Example 4.2 (lines 396--416) and Example 4.5 (lines 451--453). See
  `README.md#formalization-notes` for notes on the proof cross-reference on line 409.
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2209_03101

/-! ### 1. Example 4.2: Continuous Functions $\mathscr{C}[0, 1]$ with the Supremum Norm -/

/-- For every $f \in \mathscr{C}[0, 1]$, the set $\{|f(t)| \mid t \in [0, 1]\}$ is bounded above. -/
theorem bddAbove_abs_image_unitInterval (f : C(Icc (0 : ℝ) 1, ℝ)) :
    BddAbove ((fun t : Icc (0 : ℝ) 1 ↦ |f t|) '' univ) :=
  (isCompact_univ.image (continuous_abs.comp f.continuous)).bddAbove

/-- On $\mathscr{C}[0, 1]$, the Banach-space norm satisfies
$\|f\| = \sup_{t \in [0, 1]} |f(t)|$. -/
theorem norm_continuousMap_unitInterval_eq_sSup (f : C(Icc (0 : ℝ) 1, ℝ)) :
    ‖f‖ = sSup ((fun t : Icc (0 : ℝ) 1 ↦ |f t|) '' univ) := by
  rw [ContinuousMap.norm_eq_iSup_norm, image_univ, sSup_range]
  simp only [Real.norm_eq_abs]

/-- The evaluation-at-zero affine hyperplane
$M_c = \{f \in \mathscr{C}[0, 1] \mid f(0) = c\}$. -/
def evalZeroSlice (c : ℝ) : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c}

theorem evalZeroSlice_def (c : ℝ) :
    evalZeroSlice c = {f | f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c} := rfl

@[simp, grind =]
theorem mem_evalZeroSlice_iff {c : ℝ} {f : C(Icc (0 : ℝ) 1, ℝ)} :
    f ∈ evalZeroSlice c ↔ f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c := Iff.rfl

/-- Every evaluation-at-zero slice `evalZeroSlice c` is nonempty, witnessed by the constant
function $t \mapsto c$. -/
theorem nonempty_evalZeroSlice (c : ℝ) : (evalZeroSlice c).Nonempty :=
  ⟨ContinuousMap.const _ c, rfl⟩

/-- Affine line closure of `evalZeroSlice c`: if $f, g \in M_c$, then
$(1 - t) f + t g \in M_c$ for every $t \in \mathbb{R}$. -/
theorem affineCombo_mem_evalZeroSlice {c : ℝ} {f g : C(Icc (0 : ℝ) 1, ℝ)}
    (hf : f ∈ evalZeroSlice c) (hg : g ∈ evalZeroSlice c) (t : ℝ) :
    (1 - t) • f + t • g ∈ evalZeroSlice c := by
  rw [mem_evalZeroSlice_iff] at hf hg ⊢
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hf, hg]
  ring

/-- For every $c \in \mathbb{R}$, `evalZeroSlice c` is a convex subset of $\mathscr{C}[0, 1]$. -/
theorem convex_evalZeroSlice (c : ℝ) : Convex ℝ (evalZeroSlice c) := by
  intro f hf g hg a b _ _ hab
  rw [show a = 1 - b by linarith]
  exact affineCombo_mem_evalZeroSlice hf hg b

/-- For every $c \in \mathbb{R}$, `evalZeroSlice c` satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_evalZeroSlice (c : ℝ) :
    HasAffineExtrapolation (evalZeroSlice c) := by
  let A : AffineSubspace ℝ C(Icc (0 : ℝ) 1, ℝ) :=
    { carrier := evalZeroSlice c
      smul_vsub_vadd_mem' := fun r {f₁ f₂ f₃} hf₁ hf₂ hf₃ ↦ by
        rw [mem_evalZeroSlice_iff] at hf₁ hf₂ hf₃ ⊢
        change (r • (f₁ - f₂) + f₃) ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          smul_eq_mul, hf₁, hf₂, hf₃]
        ring }
  exact hasAffineExtrapolation_affineSubspace A

/-- For every $c \in \mathbb{R}$ (and in particular $c \in [0, 1]$), `evalZeroSlice c` is round in
the induced metric from $\mathscr{C}[0, 1]$. -/
theorem isRoundMetricSpace_evalZeroSlice (c : ℝ) :
    Metric.IsRoundMetricSpace (evalZeroSlice c) :=
  (isRound_convex_normed (convex_evalZeroSlice c)).1

/-- For every $c \in \mathbb{R}$ (and in particular $c \in [0, 1]$), `evalZeroSlice c` is a round
topological space in the subspace topology of $\mathscr{C}[0, 1]$. -/
theorem isRoundSpace_evalZeroSlice (c : ℝ) :
    TopologicalSpace.IsRoundSpace (evalZeroSlice c) :=
  (isRound_convex_normed (convex_evalZeroSlice c)).2

/-- For every $c \in \mathbb{R}$ (and in particular $c \in [0, 1]$), `evalZeroSlice c` is sleek in
the induced metric from $\mathscr{C}[0, 1]$. -/
theorem isSleekMetricSpace_evalZeroSlice (c : ℝ) :
    Metric.IsSleekMetricSpace (evalZeroSlice c) := by
  refine isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation
    (fun v _ hv s hs t ht hst ↦ ?_)
    (fun _ hx _ hy hxy ↦ (hasAffineExtrapolation_evalZeroSlice c) hx hy hxy)
  simp only [dist_zero_left, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
  exact mul_lt_mul_of_pos_right hst (norm_pos_iff.mpr hv)

/-- For every $c \in \mathbb{R}$ (and in particular $c \in [0, 1]$), `evalZeroSlice c` is a sleek
topological space in the subspace topology of $\mathscr{C}[0, 1]$. -/
theorem isSleekSpace_evalZeroSlice (c : ℝ) :
    TopologicalSpace.IsSleekSpace (evalZeroSlice c) := by
  have _ := isSleekMetricSpace_evalZeroSlice c
  infer_instance

/-- The Banach space $\mathscr{C}[0, 1]$ with the supremum norm is not a strictly convex linear
metric space, witnessed by $f(t) = 1$ and $g(t) = t$ in the closed unit ball whose midpoint has
norm $1$ at $t = 1$. -/
theorem not_isStrictlyConvexLinearMetric_continuousMap_unitInterval :
    ¬ Metric.IsStrictlyConvexLinearMetric C(Icc (0 : ℝ) 1, ℝ) := by
  intro hsc
  let f : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf_cb : f ∈ Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp [f]
  have hg_cb : g ∈ Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) 1 := by
    rw [mem_closedBall_zero_iff]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    change ‖(t : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2
  have hfg : f ≠ g := fun h ↦ by
    have h0 := congrArg (fun u : C(Icc (0 : ℝ) 1, ℝ) ↦ u ⟨0, left_mem_Icc.mpr zero_le_one⟩) h
    norm_num [f, g] at h0
  have hmid := (Metric.isStrictlyConvexLinearMetric_iff.mp hsc) zero_lt_one hf_cb hg_cb hfg
  rw [mem_ball_zero_iff] at hmid
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hval : ‖((2⁻¹ : ℝ) • (f + g)) t₁‖ = 1 := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, f, g, t₁,
      ContinuousMap.const_apply]
    norm_num
  linarith [ContinuousMap.norm_coe_le_norm ((2⁻¹ : ℝ) • (f + g)) t₁]

/-- The closed unit ball
$D = \{f \in \mathscr{C}[0, 1] \mid \sup_{t \in [0, 1]} |f(t)| \le 1\}$ in $\mathscr{C}[0, 1]$. -/
def continuousMapUnitBall : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | sSup ((fun t : Icc (0 : ℝ) 1 ↦ |f t|) '' univ) ≤ 1}

theorem continuousMapUnitBall_def :
    continuousMapUnitBall = {f | sSup ((fun t : Icc (0 : ℝ) 1 ↦ |f t|) '' univ) ≤ 1} := rfl

@[simp, grind =]
theorem mem_continuousMapUnitBall_iff {f : C(Icc (0 : ℝ) 1, ℝ)} :
    f ∈ continuousMapUnitBall ↔ sSup ((fun t : Icc (0 : ℝ) 1 ↦ |f t|) '' univ) ≤ 1 := Iff.rfl

/-- Identification of `continuousMapUnitBall` with `Metric.closedBall 0 1` in
$\mathscr{C}[0, 1]$. -/
theorem continuousMapUnitBall_eq_closedBall :
    continuousMapUnitBall = Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) 1 := by
  ext f
  rw [mem_continuousMapUnitBall_iff, ← norm_continuousMap_unitInterval_eq_sSup,
    mem_closedBall_zero_iff]

/-- The subset `continuousMapUnitBall` is convex in $\mathscr{C}[0, 1]$. -/
theorem convex_continuousMapUnitBall : Convex ℝ continuousMapUnitBall := by
  rw [continuousMapUnitBall_eq_closedBall]
  exact convex_closedBall 0 1

/-- The closed unit ball `continuousMapUnitBall` is round in the induced metric from
$\mathscr{C}[0, 1]$. -/
theorem isRoundMetricSpace_continuousMapUnitBall :
    Metric.IsRoundMetricSpace continuousMapUnitBall :=
  (isRound_convex_normed convex_continuousMapUnitBall).1

/-- The closed unit ball `continuousMapUnitBall` is a round topological space in the subspace
topology of $\mathscr{C}[0, 1]$. -/
theorem isRoundSpace_continuousMapUnitBall :
    TopologicalSpace.IsRoundSpace continuousMapUnitBall :=
  (isRound_convex_normed convex_continuousMapUnitBall).2

/-! ### 2. Example 4.5: $\mathbb{S}^1 \cup (\{2\} \times \mathbb{R}) \subseteq \mathbb{R}^2$ -/

/-- The planar subspace $X = \mathbb{S}^1 \cup (\{2\} \times \mathbb{R}) \subseteq \mathbb{R}^2$. -/
noncomputable def circleUnionVerticalLine : Set (EuclideanSpace ℝ (Fin 2)) :=
  UnitCirclePlane ∪ {p | p 0 = 2}

theorem circleUnionVerticalLine_def :
    circleUnionVerticalLine = UnitCirclePlane ∪ {p | p 0 = 2} := rfl

@[simp, grind =]
theorem mem_circleUnionVerticalLine_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ circleUnionVerticalLine ↔ p ∈ UnitCirclePlane ∨ p 0 = 2 := Iff.rfl

/-- The embedded unit circle $\mathbb{S}^1$ viewed as a subset of `circleUnionVerticalLine`. -/
noncomputable def circleInUnion : Set circleUnionVerticalLine :=
  {x : circleUnionVerticalLine | (x : EuclideanSpace ℝ (Fin 2)) ∈ UnitCirclePlane}

theorem circleInUnion_def :
    circleInUnion =
      {x : circleUnionVerticalLine | (x : EuclideanSpace ℝ (Fin 2)) ∈ UnitCirclePlane} := rfl

@[simp, grind =]
theorem mem_circleInUnion_iff {x : circleUnionVerticalLine} :
    x ∈ circleInUnion ↔ (x : EuclideanSpace ℝ (Fin 2)) ∈ UnitCirclePlane := Iff.rfl

private lemma apply_zero_le_one_of_mem_unitCirclePlane {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ UnitCirclePlane) : p 0 ≤ 1 := by
  have hnorm : ‖p‖ = 1 := mem_unitCirclePlane_iff.mp hp
  have h0 : |p 0| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hnorm]
    exact PiLp.norm_apply_le p 0
  exact (le_abs_self _).trans h0

/-- The embedded circle `circleInUnion` is open in `circleUnionVerticalLine`. -/
theorem isOpen_circleInUnion : IsOpen circleInUnion := by
  have heq : circleInUnion =
      (Subtype.val : circleUnionVerticalLine → EuclideanSpace ℝ (Fin 2)) ⁻¹' {p | p 0 < 2} := by
    ext x
    simp only [mem_circleInUnion_iff, mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ (apply_zero_le_one_of_mem_unitCirclePlane hx).trans_lt one_lt_two,
      fun hlt ↦ ?_⟩
    rcases mem_circleUnionVerticalLine_iff.mp x.2 with hx | hx
    · exact hx
    · linarith
  rw [heq]
  exact (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).preimage continuous_subtype_val

/-- The open subset `circleInUnion` of `circleUnionVerticalLine` is nonempty. -/
theorem nonempty_circleInUnion : circleInUnion.Nonempty :=
  ⟨⟨unitCircleParam 0, mem_circleUnionVerticalLine_iff.mpr (Or.inl (unitCircleParam_mem 0))⟩,
    unitCircleParam_mem 0⟩

/-- The open subset `circleInUnion` is a proper subset of `circleUnionVerticalLine`. -/
theorem circleInUnion_ne_univ : circleInUnion ≠ univ := by
  intro hall
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
  have hq_mem : q ∈ circleUnionVerticalLine := mem_circleUnionVerticalLine_iff.mpr (Or.inr rfl)
  have hq_in : (⟨q, hq_mem⟩ : circleUnionVerticalLine) ∈ circleInUnion :=
    hall ▸ mem_univ _
  have hle := apply_zero_le_one_of_mem_unitCirclePlane (mem_circleInUnion_iff.mp hq_in)
  have hq0 : q 0 = 2 := rfl
  linarith

/-- Homeomorphism between `circleInUnion` and `UnitCirclePlane`. -/
noncomputable def circleInUnionHomeomorphUnitCircle : circleInUnion ≃ₜ UnitCirclePlane where
  toFun u := ⟨u.1.1, mem_circleInUnion_iff.mp u.2⟩
  invFun y := ⟨⟨y.1, mem_circleUnionVerticalLine_iff.mpr (Or.inl y.2)⟩,
    mem_circleInUnion_iff.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- The subspace `circleUnionVerticalLine` has no isolated points. -/
theorem not_isOpen_singleton_circleUnionVerticalLine (x : circleUnionVerticalLine) :
    ¬ IsOpen ({x} : Set circleUnionVerticalLine) := by
  intro hx_open
  rcases mem_circleUnionVerticalLine_iff.mp x.2 with hx_circ | hx_line
  · let ι : UnitCirclePlane → circleUnionVerticalLine :=
      fun y ↦ ⟨y.1, mem_circleUnionVerticalLine_iff.mpr (Or.inl y.2)⟩
    have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
    let x₀ : UnitCirclePlane := ⟨x.1, hx_circ⟩
    have hpre : ι ⁻¹' ({x} : Set circleUnionVerticalLine) = {x₀} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, ι, x₀]
    have hx₀_open : IsOpen ({x₀} : Set UnitCirclePlane) := hpre ▸ hx_open.preimage hι_cont
    have _ : Nontrivial UnitCirclePlane := nontrivial_unitCirclePlane
    exact TopologicalSpace.not_isRoundSpace_of_isOpen_singleton hx₀_open
      isRoundSpace_unitCirclePlane
  · obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hx_open
    have hxW : x.1 ∈ W := by
      have hx_mem : x ∈ (Subtype.val : circleUnionVerticalLine → _) ⁻¹' W := by
        rw [hW_eq]
        exact mem_singleton x
      exact hx_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open x.1 hxW
    let y_val : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), x.1 1 + ε / 2]
    have hy_mem : y_val ∈ circleUnionVerticalLine :=
      mem_circleUnionVerticalLine_iff.mpr (Or.inr rfl)
    have hdiff : y_val - x.1 = !₂[(0 : ℝ), ε / 2] := by
      ext i
      fin_cases i
      · simp [y_val, hx_line]
      · simp [y_val]
    have hy_ball : y_val ∈ Metric.ball x.1 ε := by
      rw [Metric.mem_ball, dist_eq_norm, hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, sq_abs, Real.sqrt_sq (half_pos hε).le]
      exact half_lt_self hε
    have hy_pre : (⟨y_val, hy_mem⟩ : circleUnionVerticalLine) ∈
        (Subtype.val : circleUnionVerticalLine → _) ⁻¹' W := hball hy_ball
    rw [hW_eq, mem_singleton_iff] at hy_pre
    have hy1 := congrArg (fun z : circleUnionVerticalLine ↦ z.1 1) hy_pre
    have hy_eq : x.1 1 + ε / 2 = x.1 1 := hy1
    linarith

/-- The open subset `circleInUnion` of `circleUnionVerticalLine` is not a sleek topological
space. -/
theorem not_isSleekSpace_circleInUnion : ¬ TopologicalSpace.IsSleekSpace circleInUnion := by
  rw [TopologicalSpace.isSleekSpace_iff_of_homeomorph circleInUnionHomeomorphUnitCircle]
  exact not_isSleekSpace_unitCirclePlane

/-- No metric inducing the subspace topology on
$X = \mathbb{S}^1 \cup (\{2\} \times \mathbb{R}) \subseteq \mathbb{R}^2$ is sleek. -/
theorem not_isSleekSpace_circleUnionVerticalLine :
    ¬ TopologicalSpace.IsSleekSpace circleUnionVerticalLine :=
  not_isSleekSpace_of_isOpen_not_isSleekSpace
    isOpen_circleInUnion not_isSleekSpace_circleInUnion

/-- Compatible-metric form of `not_isSleekSpace_circleUnionVerticalLine`: no metric inducing the
subspace topology on `circleUnionVerticalLine` is sleek. -/
theorem not_isSleekMetricSpace_circleUnionVerticalLine_of_compatible
    (m : MetricSpace circleUnionVerticalLine)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ¬ @Metric.IsSleekMetricSpace circleUnionVerticalLine m.toPseudoMetricSpace :=
  fun hsleek ↦ not_isSleekSpace_circleUnionVerticalLine ⟨⟨m, hm, hsleek⟩⟩

end Papers.arxiv_2209_03101
