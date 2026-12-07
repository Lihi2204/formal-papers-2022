module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2203_00910.Defs

/-!
# Universal Local Structure and Localization Properties of $\mathrm{Bar}_C$

This module formalizes the universal metric and normed-space consequences of the active/constant
decomposition from Section 3 of `arXiv:2203.00910v1`: far-point lower bounds and pruning criteria
(Lemmas 7 and 8), convex-hull localization `(conv)` and its transfer to $\mathrm{Bar}_C$ (Lemma 10)
together with concrete realizations on inner-product spaces, $\mathbb{R}$, and squared Euclidean
distances, ball localization `(B)` (Lemma 11), existence and attainment of the smallest
localization ball radius $r_0$ (Definition 12), and equality $\mathcal{Z}^* = \mathcal{Z}_C^*$
whenever $2 r_0 \le C^{1/q}$ (Theorem 13).

## Main declarations

* `Papers.arxiv_2203_00910.farPts`, `farPts_subset_constPts`,
  `mul_card_farPts_le_cutoffObj`: Lemma 7.
* `Papers.arxiv_2203_00910.not_mem_activePts_of_cutoffObj_lt_mul_card_farPts`,
  `no_candidateBall_optSol_of_cutoffObj_lt_mul_card_farPts`: Lemma 8.
* `Papers.arxiv_2203_00910.ConvexHullLocalization`,
  `cutoffOptSol_inter_convexHull_nonempty`: condition `(conv)` and Lemma 10, instantiated via
  `convexHullLocalization_innerProduct`,
  `convexHullLocalization_real`, and `centroid_mem_optSol_sq_and_convexHull`.
* `Papers.arxiv_2203_00910.BallLocalization`,
  `coe_subset_closedBall_of_ballLocalization`: condition `(B)` and Lemma 11.
* `Papers.arxiv_2203_00910.smallestBallRadius`,
  `exists_ballLocalization_smallestBallRadius`: Definition 12.
* `Papers.arxiv_2203_00910.optVal_eq_cutoffOptVal_of_two_mul_smallestBallRadius_le`:
  Theorem 13.
-/

public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2203_00910

/-! ### 1. Far-Point Lower Bounds and Pruning -/

section FarPoints

variable {X : Type*} [MetricSpace X]

/-- Far-point set $A' = \{a' \in \mathcal{A} : d(a, a')^q > 2^q C\}$ from Lemma 7. -/
noncomputable def farPts (q C : ℝ) (A : Finset X) (a : X) : Finset X :=
  by classical exact A.filter (fun a' ↦ 2 ^ q * C < dist a a' ^ q)

@[simp]
lemma mem_farPts_iff {q C : ℝ} {A : Finset X} {a a' : X} :
    a' ∈ farPts q C A a ↔ a' ∈ A ∧ 2 ^ q * C < dist a a' ^ q := by
  classical
  simp [farPts]

lemma farPts_subset (q C : ℝ) (A : Finset X) (a : X) :
    farPts q C A a ⊆ A := by
  intro a' ha'
  exact (mem_farPts_iff.mp ha').1

/-- Lemma 7(i): if $d(x, a)^q \le C$ ($q > 0$, $C \ge 0$), then
$\{a' \in \mathcal{A} : d(a, a')^q > 2^q C\} \subseteq \mathrm{const}_C(x)$. -/
theorem farPts_subset_constPts {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X}
    {a x : X} (hxa : dist x a ^ q ≤ C) :
    farPts q C A a ⊆ constPts q C A x := by
  intro a' ha'
  rcases mem_farPts_iff.mp ha' with ⟨ha'A, hfar⟩
  rw [mem_constPts_iff]
  refine ⟨ha'A, ?_⟩
  by_contra hle
  push Not at hle
  have h1 : dist x a ≤ C ^ (1 / q) := (dist_rpow_le_iff hq hC x a).mp hxa
  have h2 : dist x a' ≤ C ^ (1 / q) := (dist_rpow_le_iff hq hC x a').mp hle
  have htri : dist a a' ≤ 2 * C ^ (1 / q) := by
    calc
      dist a a' ≤ dist a x + dist x a' := dist_triangle a x a'
      _ = dist x a + dist x a' := by rw [dist_comm a x]
      _ ≤ C ^ (1 / q) + C ^ (1 / q) := add_le_add h1 h2
      _ = 2 * C ^ (1 / q) := by ring
  have hpow : dist a a' ^ q ≤ 2 ^ q * C := by
    calc
      dist a a' ^ q ≤ (2 * C ^ (1 / q)) ^ q := Real.rpow_le_rpow dist_nonneg htri hq.le
      _ = 2 ^ q * (C ^ (1 / q)) ^ q :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC _)
      _ = 2 ^ q * C := by
        rw [← Real.rpow_mul hC, one_div_mul_cancel hq.ne', Real.rpow_one]
  linarith

/-- Lemma 7(ii): if $d(x, a)^q \le C$ ($q > 0$, $C \ge 0$), then
$C \cdot |A'| \le f_C(x, \mathcal{A})$. -/
theorem mul_card_farPts_le_cutoffObj {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X}
    {a x : X} (hxa : dist x a ^ q ≤ C) :
    C * (farPts q C A a).card ≤ cutoffObj q C A x := by
  have hsub := farPts_subset_constPts hq hC (A := A) hxa
  have hcard : ((farPts q C A a).card : ℝ) ≤ (constPts q C A x).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact (mul_le_mul_of_nonneg_left hcard hC).trans (mul_card_constPts_le_cutoffObj q C A x)

/-- Lemma 8, active-point exclusion: if $f_C(x, \mathcal{A}) < C \cdot |A'|$
for some $x \in X$, then $a \notin \mathrm{active}_C(\xi^*)$ for every optimal solution
$\xi^* \in \mathcal{X}_C^*(\mathcal{A})$. -/
theorem not_mem_activePts_of_cutoffObj_lt_mul_card_farPts {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    {A : Finset X} {a x ξ : X} (hξ : ξ ∈ cutoffOptSol q C A)
    (hlt : cutoffObj q C A x < C * (farPts q C A a).card) :
    a ∉ activePts q C A ξ := by
  intro ha
  have hle := mul_card_farPts_le_cutoffObj hq hC (A := A) (mem_activePts_iff.mp ha).2
  have hopt := (mem_cutoffOptSol_iff ..).mp hξ x
  linarith

/-- Lemma 8, candidate-ball pruning: if $f_C(x, \mathcal{A}) < C \cdot |A'|$
for some $x \in X$, then for every ball center $c \in X$ whose active set
$S = \mathrm{active}_C(c)$ contains $a$ and every subset $T \subseteq S$, no optimal solution
$\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ satisfies $\mathrm{active}_C(\xi^*) = T$. -/
theorem no_candidateBall_optSol_of_cutoffObj_lt_mul_card_farPts {q C : ℝ} (hq : 0 < q)
    (hC : 0 ≤ C) {A T : Finset X} {a x c : X}
    (haS : a ∈ activePts q C A c) (hTS : T ⊆ activePts q C A c)
    (hlt : cutoffObj q C A x < C * (farPts q C A a).card) :
    ¬ ∃ ξ ∈ cutoffOptSol q C A, activePts q C A ξ = T := by
  classical
  rintro ⟨ξ, hξ, hT⟩
  have hfar_c : farPts q C A a ⊆ constPts q C A c :=
    farPts_subset_constPts hq hC (mem_activePts_iff.mp haS).2
  have hconst_sub : constPts q C A c ⊆ constPts q C A ξ := by
    intro b hb
    rcases mem_constPts_iff.mp hb with ⟨hbA, hbc⟩
    rw [mem_constPts_iff]
    refine ⟨hbA, ?_⟩
    by_contra hb_le
    push Not at hb_le
    have hb_act_ξ : b ∈ activePts q C A ξ := mem_activePts_iff.mpr ⟨hbA, hb_le⟩
    rw [hT] at hb_act_ξ
    have hb_act_c : b ∈ activePts q C A c := hTS hb_act_ξ
    exact not_lt_of_ge (mem_activePts_iff.mp hb_act_c).2 hbc
  have hcard : ((farPts q C A a).card : ℝ) ≤ (constPts q C A ξ).card := by
    exact_mod_cast Finset.card_le_card (hfar_c.trans hconst_sub)
  have hlb : C * (farPts q C A a).card ≤ cutoffObj q C A ξ :=
    (mul_le_mul_of_nonneg_left hcard hC).trans (mul_card_constPts_le_cutoffObj q C A ξ)
  have hopt := (mem_cutoffOptSol_iff ..).mp hξ x
  linarith

end FarPoints

/-! ### 2. Convex-Hull Localization `(conv)` and Lemma 10 -/

section ConvexHull

/-- Condition `(conv)`: for every nonempty subset
$B \subseteq \mathcal{A}$, the classical problem $\mathrm{Bar}(B)$ admits at least one optimal
solution inside $\mathrm{conv}(B)$. -/
def ConvexHullLocalization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (A : Finset E) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (optSol q B ∩ convexHull ℝ (B : Set E)).Nonempty

/-- Lemma 10: if `(conv)` holds for $\mathcal{A}$ on a nonempty proper
normed space (including $\mathbb{R}^k$ under any norm), $q > 0$, $C > 0$, and
$\mathcal{A}$ is nonempty, then
$\mathcal{X}_C^*(\mathcal{A}) \cap \mathrm{conv}(\mathcal{A}) \ne \emptyset$. -/
theorem cutoffOptSol_inter_convexHull_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E}
    (hA : A.Nonempty) (hconv : ConvexHullLocalization q A) :
    (cutoffOptSol q C A ∩ convexHull ℝ (A : Set E)).Nonempty := by
  obtain ⟨ξ, hξ⟩ := cutoffOptSol_nonempty hq hC A
  have hact_sub : activePts q C A ξ ⊆ A := activePts_subset q C A ξ
  have hact_ne : (activePts q C A ξ).Nonempty :=
    activePts_nonempty_of_mem_cutoffOptSol hq hC hA hξ
  obtain ⟨η, hη_opt, hη_hull⟩ := hconv (activePts q C A ξ) hact_sub hact_ne
  refine ⟨η, optSol_activePts_subset_cutoffOptSol hξ hη_opt, ?_⟩
  exact convexHull_mono (by exact_mod_cast hact_sub) hη_hull

/-- Nearest-point contraction onto a nonempty compact convex set in a real inner-product space:
for every $x \in E$, there exists $p \in K$ with $\|p - b\| \le \|x - b\|$ for all $b \in K$. -/
lemma exists_mem_convex_dist_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (x : E) :
    ∃ p ∈ K, ∀ b ∈ K, dist p b ≤ dist x b := by
  obtain ⟨p, hpK, hp_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨p, hpK, fun b hbK ↦ ?_⟩
  have hinner : ⟪x - p, b - p⟫ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hu_ne : b - p ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hu_sq : 0 < ‖b - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let t : ℝ := min 1 (⟪x - p, b - p⟫ / ‖b - p‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hu_sq)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ⟪x - p, b - p⟫ / ‖b - p‖ ^ 2 := min_le_right _ _
    let qt : E := (1 - t) • p + t • b
    have hqt_mem : qt ∈ K := hK_conv hpK hbK (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
    have hmin_qt : dist x p ≤ dist x qt := hp_min hqt_mem
    have hsq_le : ‖x - p‖ ^ 2 ≤ ‖x - qt‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      nlinarith [dist_nonneg (x := x) (y := p)]
    have hsub_eq : x - qt = (x - p) - t • (b - p) := by
      dsimp [qt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hexpand :
        ‖x - qt‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * t * ⟪x - p, b - p⟫ + t ^ 2 * ‖b - p‖ ^ 2 := by
      rw [hsub_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      ring
    have hmul : t * ‖b - p‖ ^ 2 ≤ ⟪x - p, b - p⟫ := (le_div_iff₀ hu_sq).mp ht_le_div
    have hstrict : t * ⟪x - p, b - p⟫ > 0 := mul_pos ht_pos hpos
    nlinarith
  have hnorm_sq : ‖p - b‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
    have hdecomp : x - b = (x - p) - (b - p) := by abel
    have hexp : ‖x - b‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, b - p⟫ + ‖b - p‖ ^ 2 := by
      rw [hdecomp, norm_sub_sq_real]
    have hsym : ‖p - b‖ ^ 2 = ‖b - p‖ ^ 2 := by rw [norm_sub_rev]
    have hxp_nn : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (p - b), norm_nonneg (x - b)]

/-- Concrete instantiation of `(conv)`: every finite-dimensional real
inner-product space (including $\mathbb{R}^k$ with the Euclidean norm $\ell_2$ for all $k \ge 1$)
satisfies `ConvexHullLocalization q A` for all $q > 0$. -/
theorem convexHullLocalization_innerProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {q : ℝ} (hq : 0 < q) (A : Finset E) :
    ConvexHullLocalization q A := by
  intro B _ hB
  obtain ⟨ξ, hξ⟩ := optSol_nonempty hq B
  let K : Set E := convexHull ℝ (B : Set E)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (B : Set E)
  have hK_comp : IsCompact K := B.finite_toSet.isCompact_convexHull ℝ
  have hK_ne : K.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB
    exact ⟨b₀, subset_convexHull ℝ (B : Set E) hb₀⟩
  obtain ⟨p, hpK, hp_dist⟩ := exists_mem_convex_dist_le_of_isCompact hK_conv hK_comp hK_ne ξ
  refine ⟨p, ?_, hpK⟩
  rw [mem_optSol_iff]
  intro y
  have hp_le_ξ : barycenterObj q B p ≤ barycenterObj q B ξ := by
    rw [barycenterObj_def, barycenterObj_def]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    exact Real.rpow_le_rpow dist_nonneg (hp_dist b (subset_convexHull ℝ _ hb)) hq.le
  exact hp_le_ξ.trans ((mem_optSol_iff ..).mp hξ y)

/-- Concrete instantiation of `(conv)` on $\mathbb{R}$ for all $q > 0$. -/
theorem convexHullLocalization_real {q : ℝ} (hq : 0 < q) (A : Finset ℝ) :
    ConvexHullLocalization q A :=
  convexHullLocalization_innerProduct hq A

/-- Section 3 instantiation for $d = \ell_2^2$ ($q = 2$ on a real inner-product space): for any
nonempty finite set $B$, the coordinate-wise mean / centroid
$\bar{b} = \frac{1}{|B|} \sum_{b \in B} b$ is the unique optimal solution of $\mathrm{Bar}(B)$
and belongs to $\mathrm{conv}(B)$. -/
theorem centroid_mem_optSol_sq_and_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Finset E} (hB : B.Nonempty) :
    let μ : E := (B.card : ℝ)⁻¹ • ∑ b ∈ B, b
    optSol 2 B = {μ} ∧ μ ∈ convexHull ℝ (B : Set E) := by
  intro μ
  have hcard_pos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsum_sub : ∑ b ∈ B, (μ - b) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [μ]
    rw [smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
  have hpar : ∀ y : E,
      barycenterObj 2 B y = (B.card : ℝ) * ‖y - μ‖ ^ 2 + barycenterObj 2 B μ := by
    intro y
    have hterm : ∀ b : E,
        dist y b ^ (2 : ℝ) =
          ‖y - μ‖ ^ 2 + 2 * ⟪y - μ, μ - b⟫ + dist μ b ^ (2 : ℝ) := by
      intro b
      rw [Real.rpow_two, Real.rpow_two, dist_eq_norm, dist_eq_norm]
      have hsplit : y - b = (y - μ) + (μ - b) := by abel
      rw [hsplit, norm_add_sq_real]
    rw [barycenterObj_def, barycenterObj_def]
    calc
      ∑ b ∈ B, dist y b ^ (2 : ℝ) =
          ∑ b ∈ B, (‖y - μ‖ ^ 2 + 2 * ⟪y - μ, μ - b⟫ + dist μ b ^ (2 : ℝ)) :=
        Finset.sum_congr rfl fun b _ ↦ hterm b
      _ = (∑ _b ∈ B, ‖y - μ‖ ^ 2) +
            2 * (∑ b ∈ B, ⟪y - μ, μ - b⟫) + ∑ b ∈ B, dist μ b ^ (2 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (B.card : ℝ) * ‖y - μ‖ ^ 2 + ∑ b ∈ B, dist μ b ^ (2 : ℝ) := by
        rw [← inner_sum, hsum_sub, inner_zero_right]
        simp
  refine ⟨?_, ?_⟩
  · ext y
    simp only [mem_optSol_iff, mem_singleton_iff]
    constructor
    · intro hy
      have hle := hy μ
      rw [hpar y] at hle
      have hsq0 : ‖y - μ‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖y - μ‖]
      have hnorm0 : ‖y - μ‖ = 0 := by
        nlinarith [norm_nonneg (y - μ)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · rintro rfl z
      rw [hpar z]
      nlinarith [sq_nonneg ‖z - μ‖, hcard_pos.le]
  · have hcm : B.centerMass (fun _ ↦ (1 : ℝ)) id = μ := by
      simp [Finset.centerMass, μ]
    rw [← hcm]
    exact B.centerMass_mem_convexHull (fun _ _ ↦ zero_le_one) (by simp [hcard_pos])
      fun b hb ↦ hb

end ConvexHull

/-! ### 3. Ball Localization `(B)`, Smallest Radius $r_0$, and Theorem 13 -/

section BallLocalization

variable {X : Type*} [MetricSpace X]

/-- Condition `(B)`: closed ball $B(x, r) = \{y \in X : d(y, x) \le r\}$
with $r \ge 0$ intersecting $\mathcal{X}^*(B)$ for every subset $B \subseteq \mathcal{A}$. -/
def BallLocalization (q : ℝ) (A : Finset X) (x : X) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ B ⊆ A, (optSol q B ∩ closedBall x r).Nonempty

/-- Lemma 11 (`MSS_Location_problems.tex:L617`): condition `(B)` implies
$\mathcal{A} \subseteq B(x, r)$ whenever $q > 0$. -/
theorem coe_subset_closedBall_of_ballLocalization {q r : ℝ} (hq : 0 < q) {A : Finset X}
    {x : X} (hB : BallLocalization q A x r) :
    (A : Set X) ⊆ closedBall x r := by
  intro a ha
  have hsub : ({a} : Finset X) ⊆ A := Finset.singleton_subset_iff.mpr ha
  obtain ⟨ξ, hξ_opt, hξ_ball⟩ := hB.2 {a} hsub
  rw [optSol_singleton hq a, mem_singleton_iff] at hξ_opt
  rwa [← hξ_opt]

/-- On any nonempty proper metric space and $q > 0$, a closed ball satisfying condition `(B)`
exists. -/
lemma exists_ballLocalization [ProperSpace X] [Nonempty X] {q : ℝ} (hq : 0 < q)
    (A : Finset X) :
    ∃ r : ℝ, ∃ x : X, BallLocalization q A x r := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let pick : Finset X → X := fun B ↦ (optSol_nonempty hq B).choose
  have hpick : ∀ B : Finset X, pick B ∈ optSol q B :=
    fun B ↦ (optSol_nonempty hq B).choose_spec
  let R : ℝ := A.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset A)⟩
    (fun B ↦ dist (pick B) x₀)
  have hR_nn : 0 ≤ R := by
    have h0 : dist (pick ∅) x₀ ≤ R :=
      Finset.le_sup' (f := fun B ↦ dist (pick B) x₀)
        (Finset.mem_powerset.mpr (Finset.empty_subset A))
    exact dist_nonneg.trans h0
  refine ⟨R, x₀, hR_nn, fun B hBA ↦ ⟨pick B, hpick B, ?_⟩⟩
  rw [mem_closedBall]
  exact Finset.le_sup' (f := fun C ↦ dist (pick C) x₀) (Finset.mem_powerset.mpr hBA)

/-- Definition 12 (`MSS_Location_problems.tex:L627`): smallest radius $r_0$ of a closed ball
$B_0 = B(x_0, r_0)$ satisfying condition `(B)`. -/
noncomputable def smallestBallRadius (q : ℝ) (A : Finset X) : ℝ :=
  sInf {r : ℝ | ∃ x : X, BallLocalization q A x r}

lemma smallestBallRadius_nonneg [ProperSpace X] [Nonempty X] {q : ℝ} (hq : 0 < q)
    (A : Finset X) :
    0 ≤ smallestBallRadius q A := by
  obtain ⟨r, x, hx⟩ := exists_ballLocalization hq A
  exact le_csInf ⟨r, x, hx⟩ fun _ ⟨_, h⟩ ↦ h.1

lemma smallestBallRadius_le_of_ballLocalization {q r : ℝ} {A : Finset X} {x : X}
    (hB : BallLocalization q A x r) :
    smallestBallRadius q A ≤ r :=
  csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h.1⟩ ⟨x, hB⟩

/-- Definition 12 attainment (`MSS_Location_problems.tex:L627`): on any nonempty proper metric
space and $q > 0$, there exists a center $x_0 \in X$ such that the closed ball
$B_0 = B(x_0, r_0)$ of minimum radius $r_0 = \text{`smallestBallRadius q A`}$ satisfies `(B)`. -/
theorem exists_ballLocalization_smallestBallRadius [ProperSpace X] [Nonempty X] {q : ℝ}
    (hq : 0 < q) (A : Finset X) :
    ∃ x₀ : X, BallLocalization q A x₀ (smallestBallRadius q A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have h0 : BallLocalization q (∅ : Finset X) x₀ 0 := by
      refine ⟨le_rfl, fun B hB ↦ ?_⟩
      rw [Finset.subset_empty.mp hB]
      exact ⟨x₀, (mem_optSol_iff ..).mpr fun _ ↦ by simp, mem_closedBall_self le_rfl⟩
    have hr₀ : smallestBallRadius q (∅ : Finset X) = 0 :=
      le_antisymm (smallestBallRadius_le_of_ballLocalization h0)
        (smallestBallRadius_nonneg hq ∅)
    rw [hr₀]
    exact ⟨x₀, h0⟩
  · set S : Set ℝ := {r : ℝ | ∃ x : X, BallLocalization q A x r}
    set r₀ : ℝ := smallestBallRadius q A
    have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, h⟩ ↦ h.1⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨r, x, hx⟩ := exists_ballLocalization hq A
      exact ⟨r, x, hx⟩
    have hr₀_nn : 0 ≤ r₀ := smallestBallRadius_nonneg hq A
    have hseq : ∀ n : ℕ, ∃ r ∈ S, r ≤ r₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : r₀ < r₀ + 1 / ((n : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨r, hrS, hr_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
      exact ⟨r, hrS, hr_lt.le⟩
    choose rn hrn_mem hrn_ub using hseq
    choose xn hxn using hrn_mem
    have hrn_lb : ∀ n : ℕ, r₀ ≤ rn n :=
      fun n ↦ smallestBallRadius_le_of_ballLocalization (hxn n)
    have hrn_tendsto : Tendsto rn atTop (𝓝 r₀) := by
      have h_upper : Tendsto (fun n : ℕ ↦ r₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 r₀) := by
        have h0 := (tendsto_const_nhds (x := r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper hrn_lb hrn_ub
    let P := {B // B ∈ A.powerset}
    let ξn : ℕ → P → X := fun n B ↦
      ((hxn n).2 B.1 (Finset.mem_powerset.mp B.2)).choose
    have hξn_spec : ∀ (n : ℕ) (B : P),
        ξn n B ∈ optSol q B.1 ∧ ξn n B ∈ closedBall (xn n) (rn n) :=
      fun n B ↦ ((hxn n).2 B.1 (Finset.mem_powerset.mp B.2)).choose_spec
    let Kx : Set X := closedBall a₀ (r₀ + 1)
    let Kξ : Set (P → X) := Set.pi univ (fun _ : P ↦ closedBall a₀ (2 * (r₀ + 1)))
    have hK_comp : IsCompact (Kx ×ˢ Kξ) :=
      (isCompact_closedBall a₀ (r₀ + 1)).prod
        (isCompact_univ_pi fun _ ↦ isCompact_closedBall a₀ (2 * (r₀ + 1)))
    have hmem_K : ∀ n : ℕ, (xn n, ξn n) ∈ Kx ×ˢ Kξ := by
      intro n
      have hrn_le1 : rn n ≤ r₀ + 1 := by
        have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        linarith [hrn_ub n]
      have ha₀_in : a₀ ∈ closedBall (xn n) (rn n) :=
        coe_subset_closedBall_of_ballLocalization hq (hxn n) ha₀
      have hdist_xn : dist (xn n) a₀ ≤ r₀ + 1 := by
        rw [dist_comm]
        exact (mem_closedBall.mp ha₀_in).trans hrn_le1
      refine ⟨mem_closedBall.mpr hdist_xn, fun B _ ↦ mem_closedBall.mpr ?_⟩
      calc
        dist (ξn n B) a₀ ≤ dist (ξn n B) (xn n) + dist (xn n) a₀ := dist_triangle _ _ _
        _ ≤ rn n + (r₀ + 1) := add_le_add (mem_closedBall.mp (hξn_spec n B).2) hdist_xn
        _ ≤ 2 * (r₀ + 1) := by linarith
    obtain ⟨⟨x₀, ξ₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem_K
    have hxn_lim : Tendsto (xn ∘ φ) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hφ_lim
    have hξn_lim : ∀ B : P, Tendsto (fun k ↦ ξn (φ k) B) atTop (𝓝 (ξ₀ B)) := by
      intro B
      exact ((continuous_apply B).comp continuous_snd).tendsto (x₀, ξ₀) |>.comp hφ_lim
    have hrn_sub : Tendsto (rn ∘ φ) atTop (𝓝 r₀) := hrn_tendsto.comp hφ_mono.tendsto_atTop
    refine ⟨x₀, hr₀_nn, fun B hBA ↦ ?_⟩
    let Bp : P := ⟨B, Finset.mem_powerset.mpr hBA⟩
    refine ⟨ξ₀ Bp, ?_, ?_⟩
    · rw [mem_optSol_iff]
      intro y
      have hcont : Continuous (barycenterObj q B) := continuous_barycenterObj hq B
      have hlim_lhs :
          Tendsto (fun k ↦ barycenterObj q B (ξn (φ k) Bp)) atTop
            (𝓝 (barycenterObj q B (ξ₀ Bp))) :=
        (hcont.tendsto _).comp (hξn_lim Bp)
      exact le_of_tendsto hlim_lhs
        (Eventually.of_forall fun k ↦ (mem_optSol_iff ..).mp (hξn_spec (φ k) Bp).1 y)
    · rw [mem_closedBall]
      have hdist_lim :
          Tendsto (fun k ↦ dist (ξn (φ k) Bp) (xn (φ k))) atTop (𝓝 (dist (ξ₀ Bp) x₀)) :=
        (hξn_lim Bp).dist hxn_lim
      exact le_of_tendsto_of_tendsto hdist_lim hrn_sub
        (Eventually.of_forall fun k ↦ mem_closedBall.mp (hξn_spec (φ k) Bp).2)

/-- Theorem 13: on any nonempty proper metric space (including $\mathbb{R}^k$
under any norm), if $q > 0$, $C > 0$, and $2 r_0 \le C^{1/q}$, then
$\mathcal{Z}^*(\mathcal{A}) = \mathcal{Z}_C^*(\mathcal{A})$. -/
theorem optVal_eq_cutoffOptVal_of_two_mul_smallestBallRadius_le [ProperSpace X] [Nonempty X]
    {q C : ℝ} (hq : 0 < q) (hC : 0 < C) (A : Finset X)
    (hr₀ : 2 * smallestBallRadius q A ≤ C ^ (1 / q)) :
    optVal q A = cutoffOptVal q C A := by
  obtain ⟨x₀, hx₀⟩ := exists_ballLocalization_smallestBallRadius hq A
  obtain ⟨ξ₀, hξ₀⟩ := cutoffOptSol_nonempty hq hC A
  have hact_sub : activePts q C A ξ₀ ⊆ A := activePts_subset q C A ξ₀
  obtain ⟨ξ, hξ_act, hξ_ball⟩ := hx₀.2 (activePts q C A ξ₀) hact_sub
  have hξ_cut : ξ ∈ cutoffOptSol q C A := optSol_activePts_subset_cutoffOptSol hξ₀ hξ_act
  have hA_ball : (A : Set X) ⊆ closedBall x₀ (smallestBallRadius q A) :=
    coe_subset_closedBall_of_ballLocalization hq hx₀
  have h_all_le : ∀ a ∈ A, dist ξ a ^ q ≤ C := by
    intro a ha
    rw [dist_rpow_le_iff hq hC.le]
    calc
      dist ξ a ≤ dist ξ x₀ + dist x₀ a := dist_triangle ξ x₀ a
      _ = dist ξ x₀ + dist a x₀ := by rw [dist_comm x₀ a]
      _ ≤ smallestBallRadius q A + smallestBallRadius q A :=
        add_le_add (mem_closedBall.mp hξ_ball) (mem_closedBall.mp (hA_ball ha))
      _ = 2 * smallestBallRadius q A := by ring
      _ ≤ C ^ (1 / q) := hr₀
  have h_eq_obj : cutoffObj q C A ξ = barycenterObj q A ξ := by
    rw [cutoffObj_def, barycenterObj_def]
    exact Finset.sum_congr rfl fun a ha ↦ min_eq_left (h_all_le a ha)
  have hξ_val : cutoffObj q C A ξ = cutoffOptVal q C A :=
    (mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A ξ).mp hξ_cut
  refine le_antisymm ?_ (cutoffOptVal_le_optVal hC.le q A)
  calc
    optVal q A ≤ barycenterObj q A ξ := optVal_le_barycenterObj q A ξ
    _ = cutoffObj q C A ξ := h_eq_obj.symm
    _ = cutoffOptVal q C A := hξ_val

end BallLocalization

end Papers.arxiv_2203_00910
