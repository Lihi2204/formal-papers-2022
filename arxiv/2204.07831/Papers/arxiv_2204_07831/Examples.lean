module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Deep, Rakesh Batra, "Common best
   proximity point theorems under proximal $F$-weak dominance in complete metric spaces",
   arXiv:2204.07831, https://arxiv.org/abs/2204.07831. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07831.MainResults
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Complex.Basic

/-!
# Examples and Counterexamples for Proximal $F$-Weak Dominance

This module formalizes Examples 2–5 of Aman Deep and Rakesh Batra, *"Common best proximity point
theorems under proximal $F$-weak dominance in complete metric spaces"* (`arXiv:2204.07831`),
together with the supporting $\ell^2$-product and concentric-circle proximity calculations using
`Metric.setInfDist`, `Metric.proximalSubset`, and `IsCommonBestProximityPt`.

## Main declarations

- `withLp2_prod_dist_eq`, `cartesianLeft`, `cartesianRight`, `cartesianLiftLeft`,
  `isClosed_cartesianLeft`, `isClosed_cartesianRight`, `cartesian_setInfDist_eq`,
  `cartesian_dist_eq_two_iff`, `cartesian_proximalSubset_left_eq`,
  `cartesian_proximalSubset_right_eq`, `cartesian_proximallyCommuting_iff`: $\ell^2$-product metric
  on $\mathbb{R} \times M$, vertical slices at $-1$ and $1$, and the equivalence between proximal
  commutativity of lifted maps and ordinary commutativity on $M$.
- `circleInner`, `circleOuter`, `circleNearMap_norm`, `circleNearMap`, `circleFarMap`,
  `dist_circleNearMap`, `dist_circleFarMap`, `circle_diameter_intersections`,
  `circle_setInfDist_eq`, `circle_dist_eq_setInfDist_iff`, `circle_proximallyCommuting`:
  concentric-circle proximity geometry in $\mathbb{C}$, diameter intersection characterization,
  and proximal commutativity of the near and far diameter maps.
- `circle_proximalSubset_left_eq`, `circle_proximalSubset_right_eq`,
  `circle_proximalSubset_left_nonempty`, `circle_proximalSubset_left_isClosed`,
  `circle_imageOn_subset_right`, `circle_imageOn_subset_imageOn`,
  `not_circle_proximallyFWeaklyDominates`, `not_circle_sequence_lemma_conclusion`: verification of
  all non-dominance hypotheses and necessity of proximal $F$-weak dominance in the proximal
  sequence lemma.
- `ex5Phi`, `ex5Psi`, `ex5_commute`, `ex5_proximallyCommuting`, `ex5_coincidence_zero`,
  `ex5_coincidence_in_proximalSubset`, `ex5_imageOn_subset_right`, `ex5_no_common_fixedPt`,
  `ex5_no_common_bestProximityPt`, `ex5_not_fWeaklyDominates`,
  `ex5_not_proximallyFWeaklyDominates`: necessity of the $F$-weak dominance hypothesis in the
  coincidence lemma.

## Source correspondence

- Specification file: `main.tex`
- `\label{cartesian-example}` (Example 2): `withLp2_prod_dist_eq`, `cartesianLeft`,
  `cartesianRight`, `cartesianLiftLeft`, `isClosed_cartesianLeft`, `isClosed_cartesianRight`,
  `cartesian_setInfDist_eq`, `cartesian_dist_eq_two_iff`, `cartesian_proximalSubset_left_eq`,
  `cartesian_proximalSubset_right_eq`, `cartesian_proximallyCommuting_iff`.
- `\label{circle-example}`, `\label{circ}` (Example 3, Figure 1): `circleInner`, `circleOuter`,
  `circleNearMap_norm`, `circleNearMap`, `circleFarMap`, `dist_circleNearMap`,
  `dist_circleFarMap`, `circle_diameter_intersections`, `circle_setInfDist_eq`,
  `circle_dist_eq_setInfDist_iff`, `circle_proximallyCommuting`.
- `\label{ex}` (Example 4): `circle_proximalSubset_left_eq`, `circle_proximalSubset_right_eq`,
  `circle_proximalSubset_left_nonempty`, `circle_proximalSubset_left_isClosed`,
  `circle_imageOn_subset_right`, `circle_imageOn_subset_imageOn`,
  `not_circle_proximallyFWeaklyDominates`, `not_circle_sequence_lemma_conclusion`.
- Section 3 (Example 5): `ex5Phi`, `ex5Psi`, `ex5_commute`, `ex5_proximallyCommuting`,
  `ex5_coincidence_zero`, `ex5_coincidence_in_proximalSubset`, `ex5_imageOn_subset_right`,
  `ex5_no_common_fixedPt`, `ex5_no_common_bestProximityPt`, `ex5_not_fWeaklyDominates`,
  `ex5_not_proximallyFWeaklyDominates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07831

section CartesianExample

/-- On the $\ell^2$-product space `WithLp 2 (ℝ × M)` of $\mathbb{R}$ and a pseudometric space
$M$, the distance between $p$ and $q$ is $\sqrt{(p_1 - q_1)^2 + d(p_2, q_2)^2}$. -/
theorem withLp2_prod_dist_eq {M : Type*} [PseudoMetricSpace M] (p q : WithLp 2 (ℝ × M)) :
    dist p q = Real.sqrt ((p.fst - q.fst) ^ 2 + dist p.snd q.snd ^ 2) := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [WithLp.prod_dist_eq_add hpos p q]
  have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
  rw [htoReal, Real.rpow_two, Real.rpow_two, Real.dist_eq, sq_abs, ← Real.sqrt_eq_rpow]

/-- Left slice $S_1 = \{(-1, x) : x \in M\}$ inside `WithLp 2 (ℝ × M)`. -/
def cartesianLeft (M : Type*) : Set (WithLp 2 (ℝ × M)) :=
  {p | p.fst = -1}

/-- Definitional unfolding of `cartesianLeft`. -/
lemma cartesianLeft_def (M : Type*) :
    cartesianLeft M = {p : WithLp 2 (ℝ × M) | p.fst = -1} := by rfl

/-- Membership characterization for `cartesianLeft`. -/
@[simp, grind =]
lemma mem_cartesianLeft_iff {M : Type*} {p : WithLp 2 (ℝ × M)} :
    p ∈ cartesianLeft M ↔ p.fst = -1 :=
  Iff.rfl

/-- Right slice $S_2 = \{(1, x) : x \in M\}$ inside `WithLp 2 (ℝ × M)`. -/
def cartesianRight (M : Type*) : Set (WithLp 2 (ℝ × M)) :=
  {p | p.fst = 1}

/-- Definitional unfolding of `cartesianRight`. -/
lemma cartesianRight_def (M : Type*) :
    cartesianRight M = {p : WithLp 2 (ℝ × M) | p.fst = 1} := by rfl

/-- Membership characterization for `cartesianRight`. -/
@[simp, grind =]
lemma mem_cartesianRight_iff {M : Type*} {p : WithLp 2 (ℝ × M)} :
    p ∈ cartesianRight M ↔ p.fst = 1 :=
  Iff.rfl

/-- Lift of a self-map $\varphi' : M \to M$ to a map $S_1 \to S_2$ sending $(-1, x)$ to
$(1, \varphi' x)$. -/
def cartesianLiftLeft {M : Type*} (φ' : M → M) : cartesianLeft M → cartesianRight M :=
  fun p ↦ ⟨WithLp.toLp 2 (1, φ' p.1.snd), mem_cartesianRight_iff.mpr rfl⟩

/-- Definitional unfolding of `cartesianLiftLeft`. -/
lemma cartesianLiftLeft_def {M : Type*} (φ' : M → M) :
    cartesianLiftLeft φ' = fun p : cartesianLeft M ↦
      ⟨WithLp.toLp 2 (1, φ' p.1.snd), mem_cartesianRight_iff.mpr rfl⟩ := by rfl

/-- Evaluation formula for `cartesianLiftLeft` in `WithLp 2 (ℝ × M)`. -/
@[simp, grind =]
lemma cartesianLiftLeft_apply {M : Type*} (φ' : M → M) (p : cartesianLeft M) :
    (cartesianLiftLeft φ' p : WithLp 2 (ℝ × M)) = WithLp.toLp 2 (1, φ' p.1.snd) := by rfl

/-- `cartesianLeft M` is closed in `WithLp 2 (ℝ × M)`. -/
theorem isClosed_cartesianLeft (M : Type*) [TopologicalSpace M] :
    IsClosed (cartesianLeft M) := by
  rw [cartesianLeft_def]
  exact isClosed_singleton.preimage (WithLp.continuous_fst 2 ℝ M)

/-- `cartesianRight M` is closed in `WithLp 2 (ℝ × M)`. -/
theorem isClosed_cartesianRight (M : Type*) [TopologicalSpace M] :
    IsClosed (cartesianRight M) := by
  rw [cartesianRight_def]
  exact isClosed_singleton.preimage (WithLp.continuous_fst 2 ℝ M)

/-- In `WithLp 2 (ℝ × M)` with $M$ nonempty, the set distance between `cartesianLeft M` and
`cartesianRight M` equals $2$. -/
theorem cartesian_setInfDist_eq (M : Type*) [MetricSpace M] [Nonempty M] :
    Metric.setInfDist (cartesianLeft M) (cartesianRight M) = 2 := by
  obtain ⟨m⟩ := ‹Nonempty M›
  let p₀ : WithLp 2 (ℝ × M) := WithLp.toLp 2 (-1, m)
  let q₀ : WithLp 2 (ℝ × M) := WithLp.toLp 2 (1, m)
  have hp₀ : p₀ ∈ cartesianLeft M := mem_cartesianLeft_iff.mpr rfl
  have hq₀ : q₀ ∈ cartesianRight M := mem_cartesianRight_iff.mpr rfl
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine le_antisymm ?_ ?_
  · calc
      Metric.setInfDist (cartesianLeft M) (cartesianRight M) ≤ dist p₀ q₀ :=
        Metric.setInfDist_le_dist hp₀ hq₀
      _ = 2 := by
        rw [withLp2_prod_dist_eq]
        simp only [p₀, q₀, WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
        rw [show (-1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 4 by norm_num, hfour]
  · refine (Metric.le_setInfDist_iff ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩).mpr fun a ha b hb ↦ ?_
    rw [mem_cartesianLeft_iff] at ha
    rw [mem_cartesianRight_iff] at hb
    rw [withLp2_prod_dist_eq, ha, hb]
    have hsq : (4 : ℝ) ≤ (-1 - 1 : ℝ) ^ 2 + dist a.snd b.snd ^ 2 := by
      nlinarith [sq_nonneg (dist a.snd b.snd)]
    have hsqrt : Real.sqrt 4 ≤ Real.sqrt ((-1 - 1 : ℝ) ^ 2 + dist a.snd b.snd ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rw [hfour] at hsqrt
    exact hsqrt

/-- For $a \in \text{cartesianLeft } M$ and $b \in \text{cartesianRight } M$, $d(a, b) = 2$ if
and only if $a$ and $b$ have equal second coordinates. -/
theorem cartesian_dist_eq_two_iff {M : Type*} [MetricSpace M]
    (a : cartesianLeft M) (b : cartesianRight M) :
    dist (a : WithLp 2 (ℝ × M)) (b : WithLp 2 (ℝ × M)) = 2 ↔ a.1.snd = b.1.snd := by
  have ha : a.1.fst = -1 := mem_cartesianLeft_iff.mp a.2
  have hb : b.1.fst = 1 := mem_cartesianRight_iff.mp b.2
  rw [withLp2_prod_dist_eq, ha, hb]
  constructor
  · intro hdist
    have hsq : (-1 - 1 : ℝ) ^ 2 + dist a.1.snd b.1.snd ^ 2 = 2 ^ 2 := by
      have hpos : 0 ≤ (-1 - 1 : ℝ) ^ 2 + dist a.1.snd b.1.snd ^ 2 := by positivity
      calc
        (-1 - 1 : ℝ) ^ 2 + dist a.1.snd b.1.snd ^ 2
            = (Real.sqrt ((-1 - 1 : ℝ) ^ 2 + dist a.1.snd b.1.snd ^ 2)) ^ 2 :=
          (Real.sq_sqrt hpos).symm
        _ = 2 ^ 2 := by rw [hdist]
    have hzero : dist a.1.snd b.1.snd ^ 2 = 0 := by linarith
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro heq
    rw [heq, dist_self, show (-1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- For any nonempty metric space $M$, the left proximal subset of `cartesianLeft M` with respect
to `cartesianRight M` is `cartesianLeft M`. -/
theorem cartesian_proximalSubset_left_eq (M : Type*) [MetricSpace M] [Nonempty M] :
    Metric.proximalSubset (cartesianLeft M) (cartesianRight M) = cartesianLeft M := by
  refine Set.Subset.antisymm (Metric.proximalSubset_subset _ _) fun p hp ↦ ?_
  refine Metric.mem_proximalSubset_iff.mpr
    ⟨hp, WithLp.toLp 2 (1, p.snd), mem_cartesianRight_iff.mpr rfl, ?_⟩
  rw [cartesian_setInfDist_eq]
  exact (cartesian_dist_eq_two_iff ⟨p, hp⟩
    ⟨WithLp.toLp 2 (1, p.snd), mem_cartesianRight_iff.mpr rfl⟩).mpr rfl

/-- For any nonempty metric space $M$, the right proximal subset of `cartesianRight M` with respect
to `cartesianLeft M` is `cartesianRight M`. -/
theorem cartesian_proximalSubset_right_eq (M : Type*) [MetricSpace M] [Nonempty M] :
    Metric.proximalSubset (cartesianRight M) (cartesianLeft M) = cartesianRight M := by
  refine Set.Subset.antisymm (Metric.proximalSubset_subset _ _) fun q hq ↦ ?_
  refine Metric.mem_proximalSubset_symm_iff.mpr
    ⟨hq, WithLp.toLp 2 (-1, q.snd), mem_cartesianLeft_iff.mpr rfl, ?_⟩
  rw [cartesian_setInfDist_eq]
  exact (cartesian_dist_eq_two_iff
    ⟨WithLp.toLp 2 (-1, q.snd), mem_cartesianLeft_iff.mpr rfl⟩ ⟨q, hq⟩).mpr rfl

/-- Lifted maps `cartesianLiftLeft φ'` and `cartesianLiftLeft ψ'` commute proximally if and only if
`φ'` and `ψ'` commute on $M$. -/
theorem cartesian_proximallyCommuting_iff {M : Type*} [MetricSpace M] (φ' ψ' : M → M) :
    ProximallyCommuting (cartesianLiftLeft φ') (cartesianLiftLeft ψ') ↔
      Function.Commute φ' ψ' := by
  rcases isEmpty_or_nonempty M with hEmpty | hNe
  · constructor
    · intro _ x
      exact hEmpty.elim x
    · intro _
      rw [proximallyCommuting_iff]
      intro a
      exact hEmpty.elim a.1.snd
  · rw [proximallyCommuting_iff, cartesian_setInfDist_eq]
    constructor
    · intro hcomm m
      let x : cartesianLeft M := ⟨WithLp.toLp 2 (-1, m), mem_cartesianLeft_iff.mpr rfl⟩
      let a : cartesianLeft M := ⟨WithLp.toLp 2 (-1, φ' m), mem_cartesianLeft_iff.mpr rfl⟩
      let b : cartesianLeft M := ⟨WithLp.toLp 2 (-1, ψ' m), mem_cartesianLeft_iff.mpr rfl⟩
      have ha : dist (a : WithLp 2 (ℝ × M)) (cartesianLiftLeft φ' x) = 2 :=
        (cartesian_dist_eq_two_iff a (cartesianLiftLeft φ' x)).mpr rfl
      have hb : dist (b : WithLp 2 (ℝ × M)) (cartesianLiftLeft ψ' x) = 2 :=
        (cartesian_dist_eq_two_iff b (cartesianLiftLeft ψ' x)).mpr rfl
      have heq := congrArg (fun q : cartesianRight M ↦ q.1.snd) (hcomm a b x ha hb)
      simpa only [cartesianLiftLeft_apply, WithLp.toLp_snd, a, b] using heq
    · intro hcomm a b x ha hb
      have ha' : a.1.snd = φ' x.1.snd :=
        (cartesian_dist_eq_two_iff a (cartesianLiftLeft φ' x)).mp ha
      have hb' : b.1.snd = ψ' x.1.snd :=
        (cartesian_dist_eq_two_iff b (cartesianLiftLeft ψ' x)).mp hb
      apply Subtype.ext
      rw [WithLp.ext_iff]
      ext
      · rfl
      · simp only [cartesianLiftLeft_apply, ha', hb']
        exact hcomm x.1.snd

end CartesianExample

section CircleExample

/-- Inner circle $S_1 = \{z \in \mathbb{C} : |z| = a\}$. -/
noncomputable def circleInner (a : ℝ) : Set ℂ :=
  Metric.sphere (0 : ℂ) a

/-- Definitional unfolding of `circleInner`. -/
lemma circleInner_def (a : ℝ) : circleInner a = Metric.sphere (0 : ℂ) a := by rfl

/-- Membership characterization for `circleInner`. -/
@[simp, grind =]
lemma mem_circleInner_iff {a : ℝ} {z : ℂ} : z ∈ circleInner a ↔ ‖z‖ = a := by
  simp only [circleInner_def, Metric.mem_sphere, dist_zero_right]

/-- Outer circle $S_2 = \{z \in \mathbb{C} : |z| = b\}$. -/
noncomputable def circleOuter (b : ℝ) : Set ℂ :=
  Metric.sphere (0 : ℂ) b

/-- Definitional unfolding of `circleOuter`. -/
lemma circleOuter_def (b : ℝ) : circleOuter b = Metric.sphere (0 : ℂ) b := by rfl

/-- Membership characterization for `circleOuter`. -/
@[simp, grind =]
lemma mem_circleOuter_iff {b : ℝ} {z : ℂ} : z ∈ circleOuter b ↔ ‖z‖ = b := by
  simp only [circleOuter_def, Metric.mem_sphere, dist_zero_right]

/-- Norm identity for the radial scaling `(b / a : ℂ) * z.1` sending `circleInner a` to
`circleOuter b`. -/
lemma circleNearMap_norm (a b : ℝ) (ha : 0 < a) (hab : a < b) (z : circleInner a) :
    ‖((b / a : ℝ) : ℂ) * z.1‖ = b := by
  have hz : ‖z.1‖ = a := mem_circleInner_iff.mp z.2
  have hb : 0 < b := ha.trans hab
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hb ha).le, hz,
    div_mul_cancel₀ b ha.ne']

/-- The near radial diameter map $\varphi : S_1 \to S_2$ sending $z$ to $(b / a) z$. -/
noncomputable def circleNearMap (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    circleInner a → circleOuter b :=
  fun z ↦ ⟨((b / a : ℝ) : ℂ) * z.1, mem_circleOuter_iff.mpr (circleNearMap_norm a b ha hab z)⟩

/-- Definitional unfolding of `circleNearMap`. -/
lemma circleNearMap_def (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    circleNearMap a b ha hab = fun z ↦
      ⟨((b / a : ℝ) : ℂ) * z.1, mem_circleOuter_iff.mpr (circleNearMap_norm a b ha hab z)⟩ := by
  rfl

/-- Evaluation formula for `circleNearMap` in $\mathbb{C}$. -/
@[simp, grind =]
lemma circleNearMap_apply (a b : ℝ) (ha : 0 < a) (hab : a < b) (z : circleInner a) :
    (circleNearMap a b ha hab z : ℂ) = ((b / a : ℝ) : ℂ) * z.1 := by rfl

/-- The far radial diameter map $\psi : S_1 \to S_2$ sending $z$ to $-(b / a) z$. -/
noncomputable def circleFarMap (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    circleInner a → circleOuter b :=
  fun z ↦ ⟨-(((b / a : ℝ) : ℂ) * z.1),
    mem_circleOuter_iff.mpr (by rw [norm_neg]; exact circleNearMap_norm a b ha hab z)⟩

/-- Definitional unfolding of `circleFarMap`. -/
lemma circleFarMap_def (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    circleFarMap a b ha hab = fun z ↦
      ⟨-(((b / a : ℝ) : ℂ) * z.1),
        mem_circleOuter_iff.mpr (by rw [norm_neg]; exact circleNearMap_norm a b ha hab z)⟩ := by
  rfl

/-- Evaluation formula for `circleFarMap` in $\mathbb{C}$. -/
@[simp, grind =]
lemma circleFarMap_apply (a b : ℝ) (ha : 0 < a) (hab : a < b) (z : circleInner a) :
    (circleFarMap a b ha hab z : ℂ) = -(((b / a : ℝ) : ℂ) * z.1) := by rfl

/-- Distance from $z \in S_1$ to its near diameter point $\varphi z \in S_2$ equals $b - a$. -/
lemma dist_circleNearMap (a b : ℝ) (ha : 0 < a) (hab : a < b) (z : circleInner a) :
    dist z.1 (circleNearMap a b ha hab z).1 = b - a := by
  have hz : ‖z.1‖ = a := mem_circleInner_iff.mp z.2
  rw [circleNearMap_apply, dist_eq_norm,
    show z.1 - ((b / a : ℝ) : ℂ) * z.1 = ((1 - b / a : ℝ) : ℂ) * z.1 by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, hz]
  have hlt : 1 < b / a := (one_lt_div ha).mpr hab
  rw [abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub, sub_mul, div_mul_cancel₀ b ha.ne', one_mul]

/-- Distance from $z \in S_1$ to its far diameter point $\psi z \in S_2$ equals $b + a$. -/
lemma dist_circleFarMap (a b : ℝ) (ha : 0 < a) (hab : a < b) (z : circleInner a) :
    dist z.1 (circleFarMap a b ha hab z).1 = b + a := by
  have hz : ‖z.1‖ = a := mem_circleInner_iff.mp z.2
  have hb : 0 < b := ha.trans hab
  rw [circleFarMap_apply, dist_eq_norm,
    show z.1 - -(((b / a : ℝ) : ℂ) * z.1) = ((1 + b / a : ℝ) : ℂ) * z.1 by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hz, add_mul, one_mul,
    div_mul_cancel₀ b ha.ne']
  ring

/-- Geometric diameter characterization: a point $w \in S_2$ lies on the real diameter line through
$z \in S_1$ if and only if $w = \varphi z$ or $w = \psi z$, and the distance to $\varphi z$ is
$b - a < b + a$, the distance to $\psi z$. -/
theorem circle_diameter_intersections (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (z : circleInner a) (w : circleOuter b) :
    ((∃ t : ℝ, (t : ℂ) * z.1 = w.1) ↔
      w = circleNearMap a b ha hab z ∨ w = circleFarMap a b ha hab z) ∧
      dist z.1 (circleNearMap a b ha hab z).1 = b - a ∧
      dist z.1 (circleFarMap a b ha hab z).1 = b + a ∧
      dist z.1 (circleNearMap a b ha hab z).1 < dist z.1 (circleFarMap a b ha hab z).1 := by
  have hnear : dist z.1 (circleNearMap a b ha hab z).1 = b - a :=
    dist_circleNearMap a b ha hab z
  have hfar : dist z.1 (circleFarMap a b ha hab z).1 = b + a :=
    dist_circleFarMap a b ha hab z
  refine ⟨?_, hnear, hfar, by linarith⟩
  constructor
  · rintro ⟨t, ht⟩
    have hz : ‖z.1‖ = a := mem_circleInner_iff.mp z.2
    have hw : ‖w.1‖ = b := mem_circleOuter_iff.mp w.2
    have hnorm : |t| * a = b := by
      rw [← hz, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, ht, hw]
    have habs : |t| = b / a := (eq_div_iff ha.ne').mpr hnorm
    rcases abs_eq (div_nonneg (ha.trans hab).le ha.le) |>.mp habs with rfl | rfl
    · exact Or.inl (Subtype.ext ht.symm)
    · exact Or.inr (Subtype.ext (by
        rw [circleFarMap_apply, ← ht]
        push_cast
        ring))
  · rintro (rfl | rfl)
    · exact ⟨b / a, rfl⟩
    · exact ⟨-(b / a), by simp only [circleFarMap_apply, Complex.ofReal_neg]; ring⟩

/-- Set-to-set distance between the concentric circles `circleInner a` and `circleOuter b` is
$b - a$. -/
theorem circle_setInfDist_eq (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Metric.setInfDist (circleInner a) (circleOuter b) = b - a := by
  let z₀ : ℂ := (a : ℂ)
  have hz₀ : z₀ ∈ circleInner a := by
    rw [mem_circleInner_iff, Complex.norm_real, Real.norm_of_nonneg ha.le]
  let w₀ : circleOuter b := circleNearMap a b ha hab ⟨z₀, hz₀⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.setInfDist (circleInner a) (circleOuter b) ≤ dist z₀ w₀.1 :=
        Metric.setInfDist_le_dist hz₀ w₀.2
      _ = b - a := dist_circleNearMap a b ha hab ⟨z₀, hz₀⟩
  · refine (Metric.le_setInfDist_iff ⟨z₀, hz₀⟩ ⟨w₀.1, w₀.2⟩).mpr fun z hz w hw ↦ ?_
    rw [mem_circleInner_iff] at hz
    rw [mem_circleOuter_iff] at hw
    have hrev : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [hw, hz, ← dist_eq_norm, dist_comm] at hrev
    exact hrev

/-- A pair $(u, w) \in S_1 \times S_2$ attains the set distance $d(S_1, S_2)$ if and only if
$w = \varphi u$. -/
theorem circle_dist_eq_setInfDist_iff (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (u : circleInner a) (w : circleOuter b) :
    dist (u : ℂ) (w : ℂ) = Metric.setInfDist (circleInner a) (circleOuter b) ↔
      w = circleNearMap a b ha hab u := by
  rw [circle_setInfDist_eq a b ha hab]
  constructor
  · intro hdist
    have hnorm_u : u.1.re ^ 2 + u.1.im ^ 2 = a ^ 2 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) (mem_circleInner_iff.mp u.2)
      rwa [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)] at h
    have hnorm_w : w.1.re ^ 2 + w.1.im ^ 2 = b ^ 2 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) (mem_circleOuter_iff.mp w.2)
      rwa [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)] at h
    have hnorm_diff : (u.1.re - w.1.re) ^ 2 + (u.1.im - w.1.im) ^ 2 = (b - a) ^ 2 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) hdist
      rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)] at h
      simpa only [Complex.sub_re, Complex.sub_im] using h
    have hdot : u.1.re * w.1.re + u.1.im * w.1.im = a * b := by linarith
    have hcollin : (a * w.1.re - b * u.1.re) ^ 2 + (a * w.1.im - b * u.1.im) ^ 2 = 0 := by
      calc
        (a * w.1.re - b * u.1.re) ^ 2 + (a * w.1.im - b * u.1.im) ^ 2
            = a ^ 2 * (w.1.re ^ 2 + w.1.im ^ 2) + b ^ 2 * (u.1.re ^ 2 + u.1.im ^ 2) -
                2 * a * b * (u.1.re * w.1.re + u.1.im * w.1.im) := by ring
        _ = 0 := by rw [hnorm_w, hnorm_u, hdot]; ring
    have hre : a * w.1.re - b * u.1.re = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (a * w.1.im - b * u.1.im)]) (sq_nonneg _))
    have him : a * w.1.im - b * u.1.im = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (a * w.1.re - b * u.1.re)]) (sq_nonneg _))
    apply Subtype.ext
    rw [circleNearMap_apply]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have : a * w.1.re = b * u.1.re := sub_eq_zero.mp hre
      field_simp [ha.ne']; linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have : a * w.1.im = b * u.1.im := sub_eq_zero.mp him
      field_simp [ha.ne']; linarith
  · rintro rfl
    exact dist_circleNearMap a b ha hab u

/-- The near and far diameter maps $\varphi, \psi : S_1 \to S_2$ on concentric circles commute
proximally. -/
theorem circle_proximallyCommuting (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ProximallyCommuting (circleNearMap a b ha hab) (circleFarMap a b ha hab) := by
  rw [proximallyCommuting_iff]
  intro u v x hu hv
  have hu1 := (circle_dist_eq_setInfDist_iff a b ha hab u _).mp hu
  have hv1 := (circle_dist_eq_setInfDist_iff a b ha hab v _).mp hv
  have hba : ((b / a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (ha.trans hab) ha).ne'
  have hu' : ((b / a : ℝ) : ℂ) * x.1 = ((b / a : ℝ) : ℂ) * u.1 := congrArg Subtype.val hu1
  have hxu : x.1 = u.1 := mul_left_cancel₀ hba hu'
  have hv' : -(((b / a : ℝ) : ℂ) * x.1) = ((b / a : ℝ) : ℂ) * v.1 := congrArg Subtype.val hv1
  have hxv : v.1 = -x.1 := mul_left_cancel₀ hba (by rw [mul_neg, ← hv'])
  apply Subtype.ext
  simp only [circleNearMap_apply, circleFarMap_apply, hxv, hxu, mul_neg]

end CircleExample

section CircleCounterexample

/-- For concentric circles $0 < a < b$, every point of `circleInner a` lies in the left proximal
subset $S_1^0$. -/
theorem circle_proximalSubset_left_eq (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Metric.proximalSubset (circleInner a) (circleOuter b) = circleInner a := by
  refine Set.Subset.antisymm (Metric.proximalSubset_subset _ _) fun z hz ↦ ?_
  let w : circleOuter b := circleNearMap a b ha hab ⟨z, hz⟩
  refine Metric.mem_proximalSubset_iff.mpr ⟨hz, w.1, w.2, ?_⟩
  exact (circle_dist_eq_setInfDist_iff a b ha hab ⟨z, hz⟩ w).mpr rfl

/-- For concentric circles $0 < a < b$, every point of `circleOuter b` lies in the right proximal
subset $S_2^0$. -/
theorem circle_proximalSubset_right_eq (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Metric.proximalSubset (circleOuter b) (circleInner a) = circleOuter b := by
  refine Set.Subset.antisymm (Metric.proximalSubset_subset _ _) fun w hw ↦ ?_
  have hb : 0 < b := ha.trans hab
  let zVal : ℂ := ((a / b : ℝ) : ℂ) * w
  have hz_norm : ‖zVal‖ = a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos ha hb).le,
      mem_circleOuter_iff.mp hw, div_mul_cancel₀ a hb.ne']
  have hz : zVal ∈ circleInner a := mem_circleInner_iff.mpr hz_norm
  refine Metric.mem_proximalSubset_symm_iff.mpr ⟨hw, zVal, hz, ?_⟩
  refine (circle_dist_eq_setInfDist_iff a b ha hab ⟨zVal, hz⟩ ⟨w, hw⟩).mpr ?_
  apply Subtype.ext
  rw [circleNearMap_apply]
  dsimp only [zVal]
  rw [← mul_assoc, ← Complex.ofReal_mul, show b / a * (a / b) = 1 by field_simp [ha.ne', hb.ne'],
    Complex.ofReal_one, one_mul]

/-- For concentric circles $0 < a < b$, the left proximal subset $S_1^0$ is nonempty. -/
theorem circle_proximalSubset_left_nonempty (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (Metric.proximalSubset (circleInner a) (circleOuter b)).Nonempty := by
  rw [circle_proximalSubset_left_eq a b ha hab]
  exact ⟨(a : ℂ), mem_circleInner_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg ha.le])⟩

/-- For concentric circles $0 < a < b$, the left proximal subset $S_1^0$ is closed in
$\mathbb{C}$. -/
theorem circle_proximalSubset_left_isClosed (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    IsClosed (Metric.proximalSubset (circleInner a) (circleOuter b)) := by
  rw [circle_proximalSubset_left_eq a b ha hab, circleInner_def]
  exact Metric.isClosed_sphere

/-- The image of $S_1^0$ under `circleNearMap` is contained in $S_2^0$. -/
theorem circle_imageOn_subset_right (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    imageOn (circleNearMap a b ha hab)
        (Metric.proximalSubset (circleInner a) (circleOuter b))
        (Metric.proximalSubset_subset _ _) ⊆
      Metric.proximalSubset (circleOuter b) (circleInner a) := by
  intro w hw
  obtain ⟨z, hz⟩ := (mem_imageOn_iff _ _ _ _).mp hw
  rw [circle_proximalSubset_right_eq a b ha hab, ← hz]
  exact (circleNearMap a b ha hab ⟨z.1, (Metric.proximalSubset_subset _ _) z.2⟩).2

/-- The image of $S_1^0$ under `circleNearMap` is contained in the image of $S_1^0$ under
`circleFarMap`. -/
theorem circle_imageOn_subset_imageOn (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    imageOn (circleNearMap a b ha hab)
        (Metric.proximalSubset (circleInner a) (circleOuter b))
        (Metric.proximalSubset_subset _ _) ⊆
      imageOn (circleFarMap a b ha hab)
        (Metric.proximalSubset (circleInner a) (circleOuter b))
        (Metric.proximalSubset_subset _ _) := by
  intro w hw
  obtain ⟨z, hz⟩ := (mem_imageOn_iff _ _ _ _).mp hw
  have hneg_in : -z.1 ∈ circleInner a := by
    rw [mem_circleInner_iff, norm_neg]
    exact mem_circleInner_iff.mp ((Metric.proximalSubset_subset _ _) z.2)
  have hneg_left : -z.1 ∈ Metric.proximalSubset (circleInner a) (circleOuter b) :=
    (Set.ext_iff.mp (circle_proximalSubset_left_eq a b ha hab) (-z.1)).mpr hneg_in
  refine (mem_imageOn_iff _ _ _ _).mpr ⟨⟨-z.1, hneg_left⟩, ?_⟩
  rw [← hz]
  simp only [circleFarMap_apply, circleNearMap_apply, mul_neg, neg_neg]

/-- On concentric circles $0 < a < b$, `circleFarMap` does not $F$-weakly dominate `circleNearMap`
proximally for any $F : \mathbb{R} \to \mathbb{R}$. -/
theorem not_circle_proximallyFWeaklyDominates (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (F : ℝ → ℝ) :
    ¬ ProximallyFWeaklyDominates F (circleFarMap a b ha hab) (circleNearMap a b ha hab) := by
  intro hdom
  rw [proximallyFWeaklyDominates_iff] at hdom
  rcases hdom with ⟨-, τ, hτ, hbound⟩
  let z₁ : circleInner a :=
    ⟨(a : ℂ), mem_circleInner_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg ha.le])⟩
  let z₂ : circleInner a :=
    ⟨-(a : ℂ), mem_circleInner_iff.mpr
      (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le])⟩
  have ha₁ : dist (z₁ : ℂ) (circleNearMap a b ha hab z₁) =
      Metric.setInfDist (circleInner a) (circleOuter b) :=
    (circle_dist_eq_setInfDist_iff a b ha hab z₁ _).mpr rfl
  have ha₂ : dist (z₂ : ℂ) (circleNearMap a b ha hab z₂) =
      Metric.setInfDist (circleInner a) (circleOuter b) :=
    (circle_dist_eq_setInfDist_iff a b ha hab z₂ _).mpr rfl
  have hb₁ : dist (z₂ : ℂ) (circleFarMap a b ha hab z₁) =
      Metric.setInfDist (circleInner a) (circleOuter b) := by
    refine (circle_dist_eq_setInfDist_iff a b ha hab z₂ _).mpr ?_
    apply Subtype.ext; simp only [circleFarMap_apply, circleNearMap_apply, z₁, z₂, mul_neg]
  have hb₂ : dist (z₁ : ℂ) (circleFarMap a b ha hab z₂) =
      Metric.setInfDist (circleInner a) (circleOuter b) := by
    refine (circle_dist_eq_setInfDist_iff a b ha hab z₁ _).mpr ?_
    apply Subtype.ext; simp only [circleFarMap_apply, circleNearMap_apply, z₁, z₂, mul_neg, neg_neg]
  have hne : z₁ ≠ z₂ := fun heq ↦ by
    have hre := congrArg (fun z : circleInner a ↦ z.1.re) heq
    dsimp only [z₁, z₂, Complex.neg_re, Complex.ofReal_re] at hre; linarith
  obtain ⟨-, hle⟩ := hbound z₁ z₂ z₂ z₁ z₁ z₂ ha₁ ha₂ hb₁ hb₂ hne
  have hquad : ciricQuadMax (z₁ : ℂ) z₂ z₂ z₁ = dist (z₁ : ℂ) z₂ := by
    rw [ciricQuadMax_apply, dist_self, dist_self, dist_comm (z₂ : ℂ) (z₁ : ℂ), zero_add,
      zero_div]
    have hnonneg : 0 ≤ dist (z₁ : ℂ) z₂ := dist_nonneg
    simp [hnonneg]
  rw [hquad] at hle
  linarith

/-- The conclusion of the proximal sequence lemma fails for the concentric-circle maps
`circleNearMap` and `circleFarMap`. -/
theorem not_circle_sequence_lemma_conclusion (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ¬ ∃ seq : ℕ → Metric.proximalSubset (circleInner a) (circleOuter b),
      (∀ i : ℕ,
        circleNearMap a b ha hab ⟨(seq i).1, Metric.proximalSubset_subset _ _ (seq i).2⟩ =
          circleFarMap a b ha hab
            ⟨(seq (i + 1)).1, Metric.proximalSubset_subset _ _ (seq (i + 1)).2⟩) ∧
      ((∀ i : ℕ, seq i ≠ seq (i + 1)) →
        ∃ aLim : Metric.proximalSubset (circleInner a) (circleOuter b),
          Filter.Tendsto seq Filter.atTop (nhds aLim)) := by
  rintro ⟨seq, hstep, hlim⟩
  have hba : ((b / a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (ha.trans hab) ha).ne'
  have hneg : ∀ i : ℕ, (seq (i + 1)).1 = -(seq i).1 := fun i ↦ by
    have heq := congrArg Subtype.val (hstep i)
    simp only [circleNearMap_apply, circleFarMap_apply] at heq
    apply mul_left_cancel₀ hba
    rw [mul_neg, (neg_eq_iff_eq_neg.mpr heq).symm]
  have hne : ∀ i : ℕ, seq i ≠ seq (i + 1) := by
    intro i hi
    have heq : (seq (i + 1)).1 = (seq i).1 := congrArg Subtype.val hi.symm
    rw [hneg i] at heq
    have hzero : (seq i).1 = 0 := by
      have : (2 : ℂ) * (seq i).1 = 0 := by
        calc
          (2 : ℂ) * (seq i).1 = (seq i).1 + (seq i).1 := two_mul _
          _ = -(seq i).1 + (seq i).1 := by nth_rw 1 [← heq]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hnorm : ‖(seq i).1‖ = a :=
      mem_circleInner_iff.mp (Metric.proximalSubset_subset _ _ (seq i).2)
    rw [hzero, norm_zero] at hnorm
    linarith
  obtain ⟨aLim, haLim⟩ := hlim hne
  have hcoe : Filter.Tendsto (fun i : ℕ ↦ (seq i).1) Filter.atTop (nhds aLim.1) :=
    (continuous_subtype_val.tendsto aLim).comp haLim
  have hshift : Filter.Tendsto (fun i : ℕ ↦ (seq (i + 1)).1) Filter.atTop (nhds aLim.1) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hcoe
  have hneg_tend : Filter.Tendsto (fun i : ℕ ↦ (seq (i + 1)).1) Filter.atTop (nhds (-aLim.1)) :=
    hcoe.neg.congr fun i ↦ (hneg i).symm
  have heq_lim : aLim.1 = -aLim.1 := tendsto_nhds_unique hshift hneg_tend
  have hzero : aLim.1 = 0 := by
    have : (2 : ℂ) * aLim.1 = 0 := by
      calc
        (2 : ℂ) * aLim.1 = aLim.1 + aLim.1 := two_mul _
        _ = -aLim.1 + aLim.1 := by nth_rw 1 [heq_lim]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hnorm : ‖aLim.1‖ = a :=
    mem_circleInner_iff.mp (Metric.proximalSubset_subset _ _ aLim.2)
  rw [hzero, norm_zero] at hnorm
  linarith

end CircleCounterexample

section Example5

/-- The map $\varphi : \mathbb{R} \to \mathbb{R}$ sending $0 \mapsto 1$ and
$x \mapsto -x^{-1}$ for $x \neq 0$. -/
noncomputable def ex5Phi (x : ℝ) : ℝ := if x = 0 then 1 else -x⁻¹

/-- Definitional unfolding of `ex5Phi`. -/
lemma ex5Phi_def : ex5Phi = fun x : ℝ ↦ if x = 0 then 1 else -x⁻¹ := by rfl

/-- Evaluation formula for `ex5Phi x`. -/
@[simp, grind =]
lemma ex5Phi_apply (x : ℝ) : ex5Phi x = if x = 0 then 1 else -x⁻¹ := by rfl

/-- The map $\psi : \mathbb{R} \to \mathbb{R}$ sending $0 \mapsto 1$ and
$x \mapsto -(x^3)^{-1}$ for $x \neq 0$. -/
noncomputable def ex5Psi (x : ℝ) : ℝ := if x = 0 then 1 else -(x ^ 3)⁻¹

/-- Definitional unfolding of `ex5Psi`. -/
lemma ex5Psi_def : ex5Psi = fun x : ℝ ↦ if x = 0 then 1 else -(x ^ 3)⁻¹ := by rfl

/-- Evaluation formula for `ex5Psi x`. -/
@[simp, grind =]
lemma ex5Psi_apply (x : ℝ) : ex5Psi x = if x = 0 then 1 else -(x ^ 3)⁻¹ := by rfl

/-- The maps `ex5Phi` and `ex5Psi` commute on $\mathbb{R}$. -/
theorem ex5_commute : Function.Commute ex5Phi ex5Psi := by
  intro x
  by_cases hx : x = 0
  · subst hx
    simp only [ex5Phi_apply, ex5Psi_apply, ↓reduceIte, one_ne_zero, one_pow, inv_one]
  · have h1 : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
    have h3 : -(x ^ 3)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 hx))
    simp only [ex5Phi_apply, ex5Psi_apply, hx, ↓reduceIte, h1, h3]
    ring_nf

/-- The restrictions of `ex5Phi` and `ex5Psi` to `Set.univ` commute proximally. -/
theorem ex5_proximallyCommuting :
    ProximallyCommuting
      (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Phi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
      (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Psi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ))) :=
  proximallyCommuting_univ_iff.mpr ex5_commute

/-- Zero is a coincidence point of `ex5Phi` and `ex5Psi`. -/
theorem ex5_coincidence_zero : ex5Phi 0 = ex5Psi 0 := by
  simp only [ex5Phi_apply, ex5Psi_apply, ↓reduceIte]

/-- The restrictions of `ex5Phi` and `ex5Psi` to `Set.univ` admit a coincidence point in
`Metric.proximalSubset Set.univ Set.univ`, matching hypothesis `(c)` of the coincidence lemma. -/
theorem ex5_coincidence_in_proximalSubset :
    ∃ x : Metric.proximalSubset (Set.univ : Set ℝ) Set.univ,
      (fun y : (Set.univ : Set ℝ) ↦ (⟨ex5Phi y.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
          ⟨x.1, Metric.proximalSubset_subset _ _ x.2⟩ =
        (fun y : (Set.univ : Set ℝ) ↦ (⟨ex5Psi y.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
          ⟨x.1, Metric.proximalSubset_subset _ _ x.2⟩ :=
  ⟨⟨0, by rw [Metric.proximalSubset_self]; exact Set.mem_univ 0⟩,
    Subtype.ext ex5_coincidence_zero⟩

/-- The image condition $\varphi(S_1^0) \subseteq S_2^0$ holds for `ex5Phi` on `Set.univ`. -/
theorem ex5_imageOn_subset_right :
    imageOn (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Phi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
        (Metric.proximalSubset (Set.univ : Set ℝ) Set.univ) (Metric.proximalSubset_subset _ _) ⊆
      Metric.proximalSubset (Set.univ : Set ℝ) Set.univ := by
  intro y _
  rw [Metric.proximalSubset_self]
  exact Set.mem_univ y

/-- The maps `ex5Phi` and `ex5Psi` have no common fixed point in $\mathbb{R}$. -/
theorem ex5_no_common_fixedPt : ¬ ∃ x : ℝ, ex5Phi x = x ∧ ex5Psi x = x := by
  rintro ⟨x, hphi, -⟩
  by_cases hx : x = 0
  · subst hx; simp only [ex5Phi_apply, ↓reduceIte, one_ne_zero] at hphi
  · simp only [ex5Phi_apply, hx, ↓reduceIte] at hphi
    have hsq : x ^ 2 = -1 := by
      calc x ^ 2 = x * x := sq x
        _ = (-x⁻¹) * x := by rw [hphi]
        _ = -1 := by rw [neg_mul, inv_mul_cancel₀ hx]
    linarith [sq_nonneg x]

/-- The restrictions of `ex5Phi` and `ex5Psi` to `Set.univ` admit no common best proximity point,
refuting the conclusion of the coincidence lemma. -/
theorem ex5_no_common_bestProximityPt :
    ¬ ∃ x : (Set.univ : Set ℝ),
      IsCommonBestProximityPt
        (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Phi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
        (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Psi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
        x := by
  rintro ⟨x, hx⟩
  rw [isCommonBestProximityPt_self_iff] at hx
  exact ex5_no_common_fixedPt ⟨x.1, congrArg Subtype.val hx.1, congrArg Subtype.val hx.2⟩

/-- Neither `ex5Psi` $F$-weakly dominates `ex5Phi` for any $F : \mathbb{R} \to \mathbb{R}$. -/
theorem ex5_not_fWeaklyDominates (F : ℝ → ℝ) : ¬ FWeaklyDominates F ex5Psi ex5Phi := by
  intro hdom
  rw [fWeaklyDominates_iff] at hdom
  rcases hdom with ⟨-, τ, hτ, hbound⟩
  have hne : ex5Phi 0 ≠ ex5Phi 1 := by
    simp only [ex5Phi_apply, ↓reduceIte, one_ne_zero, inv_one]; norm_num
  obtain ⟨-, hle⟩ := hbound 0 1 hne
  have hphi0 : ex5Phi 0 = 1 := by simp only [ex5Phi_apply, ↓reduceIte]
  have hphi1 : ex5Phi 1 = -1 := by simp only [ex5Phi_apply, one_ne_zero, ↓reduceIte, inv_one]
  have hpsi0 : ex5Psi 0 = 1 := by simp only [ex5Psi_apply, ↓reduceIte]
  have hpsi1 : ex5Psi 1 = -1 := by
    simp only [ex5Psi_apply, one_ne_zero, ↓reduceIte, one_pow, inv_one]
  rw [hphi0, hphi1, hpsi0, hpsi1, ciricQuadMax_self_pairs] at hle
  linarith

/-- Proximal $F$-weak dominance on `Set.univ` also fails for `ex5Psi` and `ex5Phi` for every
$F : \mathbb{R} \to \mathbb{R}$. -/
theorem ex5_not_proximallyFWeaklyDominates (F : ℝ → ℝ) :
    ¬ ProximallyFWeaklyDominates F
        (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Psi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)))
        (fun x : (Set.univ : Set ℝ) ↦ (⟨ex5Phi x.1, Set.mem_univ _⟩ : (Set.univ : Set ℝ))) := by
  rw [← fWeaklyDominates_iff_proximallyFWeaklyDominates]
  exact ex5_not_fWeaklyDominates F

end Example5

end Papers.arxiv_2204_07831
