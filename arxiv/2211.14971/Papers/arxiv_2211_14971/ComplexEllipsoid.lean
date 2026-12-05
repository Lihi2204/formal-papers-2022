module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.BalancedComparison
public import Papers.arxiv_2211_14971.HolomorphicInverse
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Squeezing Function of the Unit Ball Relative to Limit Complex Ellipsoids

Definitions and results from Section 4
(`\section{generalized squeezing function for complex ellipsoid}`)
of Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its generalizations*
(`arXiv:2211.14971`):

* Complex ellipsoids $E(m)$, generalized complex ellipsoids $E(p, m)$, and the limit
  product-of-balls ellipsoid
  $E(p, \infty) = \mathbb{B}^{p_1} \times \dots \times \mathbb{B}^{p_k}$
  (`complexEllipsoid`, `generalizedComplexEllipsoid`, `limitComplexEllipsoid`), together with
  openness, boundedness, balancedness, convexity, and homogeneity of $E(p, \infty)$ via
  blockwise Möbius automorphisms (`blockUnitBallMobius`, `isHomogeneous_limitComplexEllipsoid`).
* Exact Minkowski functional, sublevel characterization, inner boundary radius $\alpha = 1$, and
  half-diameter $R = \sqrt{k}$ for $\Omega = E(p, \infty)$.
* **Lemma 4.1**: upper bound $r \le \frac{1}{\sqrt{k}}$ for any
  $f \in \mathcal{O}_u(\mathbb{B}^n, E(p, \infty))$ with $f(0) = 0$ and
  $E(p, \infty)(r) \subseteq f(\mathbb{B}^n)$, together with sharpness
  (`lem_ellipsoid_radius_sharp`).
* **Example 4.2**: exact evaluation
  $S_{\mathbb{B}^n}^{E(p, \infty)}(z) = \frac{1}{\sqrt{k}}$ for every $z \in \mathbb{B}^n$, and
  direct polydisc specializations $S_{\mathbb{B}^n}^{\mathbb{D}^n}(z) = \frac{1}{\sqrt{n}}$
  (`generalizedSqueezingFunction_ball_polydisc`,
  `generalizedSqueezingFunction_ball_complexEllipsoid_top`,
  `generalizedSqueezingFunction_ball_unitPolydisc`).

## Main declarations

* `Papers.arxiv_2211_14971.complexEllipsoid`,
  `Papers.arxiv_2211_14971.generalizedComplexEllipsoid`,
  `Papers.arxiv_2211_14971.limitComplexEllipsoid`: complex ellipsoids $E(m)$, $E(p, m)$, and
  $E(p, \infty)$ with openness, boundedness, balancedness, convexity, and specializations.
* `Papers.arxiv_2211_14971.blockUnitBallMobius`,
  `Papers.arxiv_2211_14971.isHomogeneous_limitComplexEllipsoid`: blockwise Möbius
  automorphisms and homogeneity of $E(p, \infty)$.
* `Papers.arxiv_2211_14971.innerBoundaryDist_limitComplexEllipsoid`,
  `Papers.arxiv_2211_14971.halfDiam_limitComplexEllipsoid`: $\alpha(E(p, \infty)) = 1$ and
  $R(E(p, \infty)) = \sqrt{k}$.
* `Papers.arxiv_2211_14971.lem_ellipsoid_radius_le`,
  `Papers.arxiv_2211_14971.lem_ellipsoid_radius_sharp`: Lemma 4.1 and sharpness.
* `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ball_limitComplexEllipsoid`,
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ball_polydisc`,
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ball_complexEllipsoid_top`,
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ball_unitPolydisc`: Example 4.2.

## Source correspondence

In `main.tex`, Section 4
(`\section{generalized squeezing function for complex ellipsoid}`, lines 459–524):

* $E(m)$ (lines 460–464): `complexEllipsoid`, `complexEllipsoid_one_eq_ball`,
  `complexEllipsoid_top_eq_polydisc`, `convex_complexEllipsoid`.
* $E(p, m)$ and $E(p, \infty)$ (lines 466–488): `generalizedComplexEllipsoid`,
  `limitComplexEllipsoid`, `isHomogeneous_limitComplexEllipsoid`,
  `innerBoundaryDist_limitComplexEllipsoid`, `halfDiam_limitComplexEllipsoid`.
* Lemma 4.1 (, lines 491–507): `lem_ellipsoid_radius_le`,
  `lem_ellipsoid_radius_sharp`.
* Example 4.2 (lines 509–523): `generalizedSqueezingFunction_ball_limitComplexEllipsoid`,
  `generalizedSqueezingFunction_ball_polydisc`,
  `generalizedSqueezingFunction_ball_complexEllipsoid_top`,
  `generalizedSqueezingFunction_ball_unitPolydisc`.

## Formalization notes

See `Papers/arxiv_2211_14971/README.md#formalization-notes` for a note on the `\ge` vs `\le`
display typo in the final line of Example 4.2 (`main.tex` line 521).
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section EllipsoidDefinitions

variable {k n : ℕ}

private lemma convex_lt_one_comb {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < 1) (hy : y < 1) : a * x + b * y < 1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    rwa [hab, one_mul]
  · have h1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
      (mul_le_mul_of_nonneg_left hy.le hb)
    linarith

private lemma norm_real_convexComb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E) :
    ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
  (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- A complex ellipsoid $E(m) = \{ z \in \mathbb{C}^n : \sum_{j \in I_1} |z_j|^{2 m_j} < 1,\,
|z_k| < 1 \; \forall k \in I_2 \}$ for $m : \mathrm{Fin}\, n \to \mathbb{R}_{\ge 0}^\infty$. -/
def complexEllipsoid {n : ℕ} (m : Fin n → ℝ≥0∞) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
          ‖z j‖ ^ (2 * (m j).toReal)) < 1 ∧
        ∀ k : Fin n, m k = ⊤ → ‖z k‖ < 1}

/-- Definitional unfolding of `complexEllipsoid`. -/
lemma complexEllipsoid_def {n : ℕ} (m : Fin n → ℝ≥0∞) :
    complexEllipsoid m =
      {z : EuclideanSpace ℂ (Fin n) |
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
          ‖z j‖ ^ (2 * (m j).toReal)) < 1 ∧
        ∀ k : Fin n, m k = ⊤ → ‖z k‖ < 1} :=
  rfl

/-- Membership characterization for `complexEllipsoid`. -/
@[simp, grind =]
lemma mem_complexEllipsoid_iff {n : ℕ} (m : Fin n → ℝ≥0∞) {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexEllipsoid m ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
        ‖z j‖ ^ (2 * (m j).toReal)) < 1 ∧
      ∀ k : Fin n, m k = ⊤ → ‖z k‖ < 1 :=
  Iff.rfl

/-- When $m = (1, \dots, 1)$, $E(m)$ equals the open Euclidean unit ball $\mathbb{B}^n$. -/
theorem complexEllipsoid_one_eq_ball (n : ℕ) :
    complexEllipsoid (fun _ : Fin n ↦ (1 : ℝ≥0∞)) =
      ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  ext z
  simp only [complexEllipsoid, mem_ofPred_eq, ENNReal.one_ne_top, ne_eq, not_false_eq_true,
    Finset.filter_true, ENNReal.toReal_one, mul_one, Real.rpow_two, IsEmpty.forall_iff,
    mem_ball_zero_iff]
  rw [← sq_lt_one_iff₀ (norm_nonneg z), EuclideanSpace.norm_sq_eq]
  simp

/-- When $m = (\infty, \dots, \infty)$, $E(m)$ equals the open unit polydisc $\mathbb{D}^n$. -/
theorem complexEllipsoid_top_eq_polydisc (n : ℕ) :
    complexEllipsoid (fun _ : Fin n ↦ (⊤ : ℝ≥0∞)) =
      {z : EuclideanSpace ℂ (Fin n) | ∀ k : Fin n, ‖z k‖ < 1} := by
  ext z
  simp [complexEllipsoid]

/-- The origin belongs to `complexEllipsoid m` whenever $m_j > 0$ for all $j$. -/
theorem zero_mem_complexEllipsoid {n : ℕ} {m : Fin n → ℝ≥0∞} (hm : ∀ j : Fin n, 0 < m j) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ complexEllipsoid m := by
  rw [mem_complexEllipsoid_iff]
  refine ⟨?_, fun k _ ↦ by simp⟩
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
      ‖(0 : EuclideanSpace ℂ (Fin n)) j‖ ^ (2 * (m j).toReal) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hm_pos : 0 < (m j).toReal := ENNReal.toReal_pos (hm j).ne' hj.2
    simp [Real.zero_rpow (by positivity : 2 * (m j).toReal ≠ 0)]
  rw [hzero]
  exact zero_lt_one

/-- `complexEllipsoid m` is nonempty whenever $m_j > 0$ for all $j$. -/
theorem nonempty_complexEllipsoid {n : ℕ} {m : Fin n → ℝ≥0∞} (hm : ∀ j : Fin n, 0 < m j) :
    (complexEllipsoid m).Nonempty :=
  ⟨0, zero_mem_complexEllipsoid hm⟩

/-- `complexEllipsoid m` is open for every exponent profile `m`. -/
theorem isOpen_complexEllipsoid {n : ℕ} (m : Fin n → ℝ≥0∞) :
    IsOpen (complexEllipsoid m) := by
  have heq : complexEllipsoid m =
      {z : EuclideanSpace ℂ (Fin n) |
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
          ‖z j‖ ^ (2 * (m j).toReal)) < 1} ∩
      ⋂ k ∈ Finset.univ.filter (fun k : Fin n ↦ m k = ⊤),
        {z : EuclideanSpace ℂ (Fin n) | ‖z k‖ < 1} := by
    ext z
    simp [mem_complexEllipsoid_iff]
  rw [heq]
  refine IsOpen.inter ?_ (isOpen_biInter_finset fun k _ ↦
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.norm continuous_const)
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
        ‖z j‖ ^ (2 * (m j).toReal)) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
        Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z j‖ ^ (2 * (m j).toReal)) := by
      intro j _
      exact (Real.continuous_rpow_const (by positivity)).comp
        (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.norm
    fun_prop
  exact isOpen_lt hcont continuous_const

/-- `complexEllipsoid m` is bounded for every exponent profile `m`. -/
theorem isBounded_complexEllipsoid {n : ℕ} (m : Fin n → ℝ≥0∞) :
    Bornology.IsBounded (complexEllipsoid m) := by
  rw [Metric.isBounded_iff_subset_ball 0]
  refine ⟨Real.sqrt (n : ℝ) + 1, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff]
  rw [mem_complexEllipsoid_iff] at hz
  have hcoord : ∀ j : Fin n, ‖z j‖ < 1 := by
    intro j
    by_cases htop : m j = ⊤
    · exact hz.2 j htop
    · have hj_mem : j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, htop⟩
      have hterm_lt : ‖z j‖ ^ (2 * (m j).toReal) < 1 :=
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun i : Fin n ↦ ‖z i‖ ^ (2 * (m i).toReal))
            (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hj_mem) hz.1
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ ‖z j‖ ^ (2 * (m j).toReal) := Real.one_le_rpow hge (by positivity)
      linarith
  have hsq : ‖z‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖z j‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hcoord j, norm_nonneg (z j)]
      _ = (n : ℝ) := by simp
  have hle : ‖z‖ ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- `complexEllipsoid m` is `ℂ`-balanced for every exponent profile `m`. -/
theorem balanced_complexEllipsoid {n : ℕ} (m : Fin n → ℝ≥0∞) :
    Balanced ℂ (complexEllipsoid m) := by
  rintro c hc _ ⟨z, hz, rfl⟩
  dsimp only
  rw [mem_complexEllipsoid_iff] at hz ⊢
  refine ⟨?_, fun k hk ↦ ?_⟩
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hz.1
    rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (z j))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg (z j)) _)
      (Real.rpow_le_one (norm_nonneg c) hc (by positivity))
  · rw [PiLp.smul_apply, smul_eq_mul, norm_mul]
    calc ‖c‖ * ‖z k‖ ≤ 1 * ‖z k‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by simpa using hz.2 k hk

/-- `complexEllipsoid m` is convex whenever $m_j \ge 1/2$ for all $j$ (in particular when
$1 \le m_j \le \infty$). -/
theorem convex_complexEllipsoid {n : ℕ} {m : Fin n → ℝ≥0∞}
    (hm : ∀ j : Fin n, (1 / 2 : ℝ≥0∞) ≤ m j) :
    Convex ℝ (complexEllipsoid m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_complexEllipsoid_iff] at hx hy ⊢
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
        ‖(a • x + b • y) j‖ ^ (2 * (m j).toReal) ≤
          a * ‖x j‖ ^ (2 * (m j).toReal) + b * ‖y j‖ ^ (2 * (m j).toReal) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hm_half : (1 / 2 : ℝ) ≤ (m j).toReal := by
        have h := ENNReal.toReal_mono hj.2 (hm j)
        rwa [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
      have hq : 1 ≤ 2 * (m j).toReal := by linarith
      have hnorm : ‖(a • x + b • y) j‖ ≤ a * ‖x j‖ + b * ‖y j‖ := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        exact norm_real_convexComb_le ha hb (x j) (y j)
      have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hnorm
        (by positivity : 0 ≤ 2 * (m j).toReal)
      have hconv := (convexOn_rpow hq).2 (mem_Ici.mpr (norm_nonneg (x j)))
        (mem_Ici.mpr (norm_nonneg (y j))) ha hb hab
      simpa only [smul_eq_mul] using hpow_le.trans hconv
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
            ‖(a • x + b • y) j‖ ^ (2 * (m j).toReal)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
            (a * ‖x j‖ ^ (2 * (m j).toReal) + b * ‖y j‖ ^ (2 * (m j).toReal)) :=
          Finset.sum_le_sum hterm
      _ = a * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
              ‖x j‖ ^ (2 * (m j).toReal)) +
            b * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m j ≠ ⊤),
              ‖y j‖ ^ (2 * (m j).toReal)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < 1 := convex_lt_one_comb ha hb hab hx.1 hy.1
  · have hnorm : ‖(a • x + b • y) k‖ ≤ a * ‖x k‖ + b * ‖y k‖ := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      exact norm_real_convexComb_le ha hb (x k) (y k)
    exact hnorm.trans_lt (convex_lt_one_comb ha hb hab (hx.2 k hk) (hy.2 k hk))

/-- Projection onto the $j$-th block $\mathbb{C}^{p_j}$ of
$\mathbb{C}^{\sum_{i=1}^k p_i}$. -/
noncomputable def blockProj {k : ℕ} (p : Fin k → ℕ) (j : Fin k) :
    EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) →L[ℂ] EuclideanSpace ℂ (Fin (p j)) :=
  (((WithLp.linearEquiv 2 ℂ (Fin (p j) → ℂ)).symm.toContinuousLinearEquiv :
    (Fin (p j) → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin (p j))).toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin (p j) ↦
      EuclideanSpace.proj (𝕜 := ℂ) (finSigmaFinEquiv ⟨j, i⟩))

/-- Coordinate evaluation of `blockProj`. -/
@[simp, grind =]
lemma blockProj_apply {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) (i : Fin (p j)) :
    blockProj p j z i = z (finSigmaFinEquiv ⟨j, i⟩) :=
  rfl

/-- Inclusion of the $j$-th block $\mathbb{C}^{p_j}$ into
$\mathbb{C}^{\sum_{i=1}^k p_i}$. -/
noncomputable def blockInject {k : ℕ} (p : Fin k → ℕ) (j : Fin k) :
    EuclideanSpace ℂ (Fin (p j)) →L[ℂ] EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) :=
  ∑ i : Fin (p j),
    (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight
      (EuclideanSpace.single (finSigmaFinEquiv ⟨j, i⟩) (1 : ℂ))

/-- Coordinate evaluation of `blockInject` at an index in block `j`. -/
@[simp]
lemma blockInject_apply_self {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (u : EuclideanSpace ℂ (Fin (p j))) (i : Fin (p j)) :
    blockInject p j u (finSigmaFinEquiv ⟨j, i⟩) = u i := by
  simp only [blockInject, sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    have hne' : finSigmaFinEquiv ⟨j, i⟩ ≠ finSigmaFinEquiv ⟨j, i'⟩ := by
      intro h
      obtain ⟨_, h2⟩ := Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective h)
      exact hne (eq_of_heq h2).symm
    rw [ite_eq_right hne', mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinate evaluation of `blockInject` outside block `j`. -/
lemma blockInject_apply_ne {k : ℕ} (p : Fin k → ℕ) {j m : Fin k} (hjm : j ≠ m)
    (u : EuclideanSpace ℂ (Fin (p m))) (i : Fin (p j)) :
    blockInject p m u (finSigmaFinEquiv ⟨j, i⟩) = 0 := by
  simp only [blockInject, sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i' _ ↦ ?_
  have hne' : finSigmaFinEquiv ⟨j, i⟩ ≠ finSigmaFinEquiv ⟨m, i'⟩ := by
    intro h
    exact hjm (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective h)).1
  rw [ite_eq_right hne', mul_zero]

/-- `blockProj p j` is a left inverse to `blockInject p j`. -/
@[simp]
lemma blockProj_blockInject_self {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (u : EuclideanSpace ℂ (Fin (p j))) :
    blockProj p j (blockInject p j u) = u := by
  ext i
  simp

/-- `blockProj p j` annihilates `blockInject p m` for `j ≠ m`. -/
@[simp]
lemma blockProj_blockInject_ne {k : ℕ} (p : Fin k → ℕ) {j m : Fin k} (hjm : j ≠ m)
    (u : EuclideanSpace ℂ (Fin (p m))) :
    blockProj p j (blockInject p m u) = 0 := by
  ext i
  simp [blockInject_apply_ne p hjm]

/-- Every vector in $\mathbb{C}^{\sum_{i=1}^k p_i}$ is the sum of its injected block
projections. -/
theorem sum_blockInject_blockProj {k : ℕ} (p : Fin k → ℕ)
    (z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    ∑ j : Fin k, blockInject p j (blockProj p j z) = z := by
  ext idx
  obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro m _ hmj
    exact blockInject_apply_ne p hmj.symm (blockProj p m z) i₀
  · intro hj₀
    exact absurd (Finset.mem_univ j₀) hj₀

/-- Extensionality of block vectors in $\mathbb{C}^{\sum_{i=1}^k p_i}$ via `blockProj`. -/
theorem eq_of_blockProj_eq {k : ℕ} (p : Fin k → ℕ)
    {x y : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))}
    (h : ∀ j : Fin k, blockProj p j x = blockProj p j y) : x = y := by
  rw [← sum_blockInject_blockProj p x, ← sum_blockInject_blockProj p y]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Pythagorean decomposition of squared Euclidean norm across blocks. -/
theorem norm_sq_eq_sum_norm_blockProj_sq {k : ℕ} (p : Fin k → ℕ)
    (z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    ‖z‖ ^ 2 = ∑ j : Fin k, ‖blockProj p j z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.norm_sq_eq, blockProj_apply]
  rw [← Fintype.sum_equiv finSigmaFinEquiv (fun s ↦ ‖z (finSigmaFinEquiv s)‖ ^ 2)
    (fun idx ↦ ‖z idx‖ ^ 2) (fun _ ↦ rfl)]
  exact Fintype.sum_sigma (fun s ↦ ‖z (finSigmaFinEquiv s)‖ ^ 2)

/-- Each block projection has operator norm at most `1`. -/
theorem norm_blockProj_le {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    ‖blockProj p j z‖ ≤ ‖z‖ := by
  have hsq : ‖blockProj p j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_blockProj_sq p z]
    exact Finset.single_le_sum (f := fun i : Fin k ↦ ‖blockProj p i z‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h1 : 0 ≤ ‖blockProj p j z‖ := norm_nonneg _
  have h2 : 0 ≤ ‖z‖ := norm_nonneg _
  nlinarith

/-- `blockInject p j` is an isometry: `‖blockInject p j u‖ = ‖u‖`. -/
@[simp]
theorem norm_blockInject {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (u : EuclideanSpace ℂ (Fin (p j))) :
    ‖blockInject p j u‖ = ‖u‖ := by
  have hsq : ‖blockInject p j u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_blockProj_sq p (blockInject p j u),
      Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      rw [blockProj_blockInject_ne p hmj, norm_zero, sq, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h1 : 0 ≤ ‖blockInject p j u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

/-- A generalized complex ellipsoid $E(p, m) = \{ z \in \mathbb{C}^{p_1} \times \dots \times
\mathbb{C}^{p_k} : \sum_{j \in I_1} \|z_j\|^{2 m_j} < 1,\,
\|z_j\| < 1 \; \forall j \in I_2 \}$. -/
def generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞) :
    Set (EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :=
  {z | (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
          ‖blockProj p j z‖ ^ (2 * (m j).toReal)) < 1 ∧
        ∀ j : Fin k, m j = ⊤ → ‖blockProj p j z‖ < 1}

/-- Definitional unfolding of `generalizedComplexEllipsoid`. -/
lemma generalizedComplexEllipsoid_def {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞) :
    generalizedComplexEllipsoid p m =
      {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) |
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
          ‖blockProj p j z‖ ^ (2 * (m j).toReal)) < 1 ∧
        ∀ j : Fin k, m j = ⊤ → ‖blockProj p j z‖ < 1} :=
  rfl

/-- Membership characterization for `generalizedComplexEllipsoid`. -/
@[simp, grind =]
lemma mem_generalizedComplexEllipsoid_iff {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞)
    {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} :
    z ∈ generalizedComplexEllipsoid p m ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
        ‖blockProj p j z‖ ^ (2 * (m j).toReal)) < 1 ∧
      ∀ j : Fin k, m j = ⊤ → ‖blockProj p j z‖ < 1 :=
  Iff.rfl

/-- The origin belongs to `generalizedComplexEllipsoid p m` whenever $m_j > 0$ for all $j$. -/
theorem zero_mem_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) {m : Fin k → ℝ≥0∞}
    (hm : ∀ j : Fin k, 0 < m j) :
    (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) ∈ generalizedComplexEllipsoid p m := by
  rw [mem_generalizedComplexEllipsoid_iff]
  refine ⟨?_, fun j _ ↦ by simp⟩
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
      ‖blockProj p j 0‖ ^ (2 * (m j).toReal) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hm_pos : 0 < (m j).toReal := ENNReal.toReal_pos (hm j).ne' hj.2
    simp [Real.zero_rpow (by positivity : 2 * (m j).toReal ≠ 0)]
  rw [hzero]
  exact zero_lt_one

/-- `generalizedComplexEllipsoid p m` is nonempty whenever $m_j > 0$ for all $j$. -/
theorem nonempty_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) {m : Fin k → ℝ≥0∞}
    (hm : ∀ j : Fin k, 0 < m j) :
    (generalizedComplexEllipsoid p m).Nonempty :=
  ⟨0, zero_mem_generalizedComplexEllipsoid p hm⟩

/-- `generalizedComplexEllipsoid p m` is open for every block profile `p` and exponent `m`. -/
theorem isOpen_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞) :
    IsOpen (generalizedComplexEllipsoid p m) := by
  have heq : generalizedComplexEllipsoid p m =
      {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) |
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
          ‖blockProj p j z‖ ^ (2 * (m j).toReal)) < 1} ∩
      ⋂ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j = ⊤),
        {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) | ‖blockProj p j z‖ < 1} := by
    ext z
    simp [mem_generalizedComplexEllipsoid_iff]
  rw [heq]
  refine IsOpen.inter ?_ (isOpen_biInter_finset fun j _ ↦
    isOpen_lt (blockProj p j).continuous.norm continuous_const)
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
        ‖blockProj p j z‖ ^ (2 * (m j).toReal)) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
        Continuous (fun z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) ↦
          ‖blockProj p j z‖ ^ (2 * (m j).toReal)) := fun j _ ↦
      (Real.continuous_rpow_const (by positivity)).comp (blockProj p j).continuous.norm
    fun_prop
  exact isOpen_lt hcont continuous_const

/-- `generalizedComplexEllipsoid p m` is bounded for every block profile `p` and exponent `m`. -/
theorem isBounded_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞) :
    Bornology.IsBounded (generalizedComplexEllipsoid p m) := by
  rw [Metric.isBounded_iff_subset_ball 0]
  refine ⟨Real.sqrt (k : ℝ) + 1, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff]
  rw [mem_generalizedComplexEllipsoid_iff] at hz
  have hcoord : ∀ j : Fin k, ‖blockProj p j z‖ < 1 := by
    intro j
    by_cases htop : m j = ⊤
    · exact hz.2 j htop
    · have hj_mem : j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, htop⟩
      have hterm_lt : ‖blockProj p j z‖ ^ (2 * (m j).toReal) < 1 :=
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun i : Fin k ↦ ‖blockProj p i z‖ ^ (2 * (m i).toReal))
            (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hj_mem) hz.1
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ ‖blockProj p j z‖ ^ (2 * (m j).toReal) :=
        Real.one_le_rpow hge (by positivity)
      linarith
  have hsq : ‖z‖ ^ 2 ≤ (k : ℝ) := by
    rw [norm_sq_eq_sum_norm_blockProj_sq p z]
    calc ∑ j : Fin k, ‖blockProj p j z‖ ^ 2
        ≤ ∑ _j : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hcoord j, norm_nonneg (blockProj p j z)]
      _ = (k : ℝ) := by simp
  have hle : ‖z‖ ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- `generalizedComplexEllipsoid p m` is `ℂ`-balanced. -/
theorem balanced_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) (m : Fin k → ℝ≥0∞) :
    Balanced ℂ (generalizedComplexEllipsoid p m) := by
  rintro c hc _ ⟨z, hz, rfl⟩
  dsimp only
  rw [mem_generalizedComplexEllipsoid_iff] at hz ⊢
  refine ⟨?_, fun j hj ↦ ?_⟩
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hz.1
    rw [map_smul, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_one (norm_nonneg c) hc (by positivity))
  · rw [map_smul, norm_smul]
    calc ‖c‖ * ‖blockProj p j z‖ ≤ 1 * ‖blockProj p j z‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by simpa using hz.2 j hj

/-- `generalizedComplexEllipsoid p m` is convex whenever $m_j \ge 1/2$ for all $j$ (in particular
when $1 \le m_j \le \infty$). -/
theorem convex_generalizedComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) {m : Fin k → ℝ≥0∞}
    (hm : ∀ j : Fin k, (1 / 2 : ℝ≥0∞) ≤ m j) :
    Convex ℝ (generalizedComplexEllipsoid p m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_generalizedComplexEllipsoid_iff] at hx hy ⊢
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
        ‖blockProj p j (a • x + b • y)‖ ^ (2 * (m j).toReal) ≤
          a * ‖blockProj p j x‖ ^ (2 * (m j).toReal) +
            b * ‖blockProj p j y‖ ^ (2 * (m j).toReal) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hm_half : (1 / 2 : ℝ) ≤ (m j).toReal := by
        have h := ENNReal.toReal_mono hj.2 (hm j)
        rwa [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
      have hq : 1 ≤ 2 * (m j).toReal := by linarith
      have hnorm : ‖blockProj p j (a • x + b • y)‖ ≤
          a * ‖blockProj p j x‖ + b * ‖blockProj p j y‖ := by
        rw [map_add, (blockProj p j).map_smul_of_tower, (blockProj p j).map_smul_of_tower]
        exact norm_real_convexComb_le ha hb (blockProj p j x) (blockProj p j y)
      have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hnorm
        (by positivity : 0 ≤ 2 * (m j).toReal)
      have hconv := (convexOn_rpow hq).2 (mem_Ici.mpr (norm_nonneg (blockProj p j x)))
        (mem_Ici.mpr (norm_nonneg (blockProj p j y))) ha hb hab
      simpa only [smul_eq_mul] using hpow_le.trans hconv
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
            ‖blockProj p j (a • x + b • y)‖ ^ (2 * (m j).toReal)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
            (a * ‖blockProj p j x‖ ^ (2 * (m j).toReal) +
              b * ‖blockProj p j y‖ ^ (2 * (m j).toReal)) :=
          Finset.sum_le_sum hterm
      _ = a * (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
              ‖blockProj p j x‖ ^ (2 * (m j).toReal)) +
            b * (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ ⊤),
              ‖blockProj p j y‖ ^ (2 * (m j).toReal)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < 1 := convex_lt_one_comb ha hb hab hx.1 hy.1
  · have hnorm : ‖blockProj p j (a • x + b • y)‖ ≤
        a * ‖blockProj p j x‖ + b * ‖blockProj p j y‖ := by
      rw [map_add, (blockProj p j).map_smul_of_tower, (blockProj p j).map_smul_of_tower]
      exact norm_real_convexComb_le ha hb (blockProj p j x) (blockProj p j y)
    exact hnorm.trans_lt (convex_lt_one_comb ha hb hab (hx.2 j hj) (hy.2 j hj))

/-- When $m = (1, \dots, 1)$, `generalizedComplexEllipsoid p m` equals the unit ball
$\mathbb{B}^{\sum p_i}$. -/
theorem generalizedComplexEllipsoid_one_eq_ball {k : ℕ} (p : Fin k → ℕ) :
    generalizedComplexEllipsoid p (fun _ : Fin k ↦ (1 : ℝ≥0∞)) =
      ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1 := by
  ext z
  simp only [mem_generalizedComplexEllipsoid_iff, ENNReal.one_ne_top, ne_eq, not_false_eq_true,
    Finset.filter_true, ENNReal.toReal_one, mul_one, Real.rpow_two, IsEmpty.forall_iff,
    mem_ball_zero_iff]
  rw [← sq_lt_one_iff₀ (norm_nonneg z), norm_sq_eq_sum_norm_blockProj_sq p z]
  simp

/-- The limit generalized complex ellipsoid $E(p, \infty) = \mathbb{B}^{p_1} \times \dots \times
\mathbb{B}^{p_k}$. -/
def limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    Set (EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :=
  generalizedComplexEllipsoid p (fun _ ↦ ⊤)

/-- Definitional unfolding of `limitComplexEllipsoid`. -/
lemma limitComplexEllipsoid_def {k : ℕ} (p : Fin k → ℕ) :
    limitComplexEllipsoid p = generalizedComplexEllipsoid p (fun _ ↦ ⊤) :=
  rfl

/-- Membership characterization for `limitComplexEllipsoid`. -/
@[simp, grind =]
lemma mem_limitComplexEllipsoid_iff {k : ℕ} (p : Fin k → ℕ)
    {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} :
    z ∈ limitComplexEllipsoid p ↔ ∀ j : Fin k, ‖blockProj p j z‖ < 1 := by
  simp [limitComplexEllipsoid, generalizedComplexEllipsoid]

end EllipsoidDefinitions

/-! ### Geometry, Radii, and Minkowski Sublevels of $E(p, \infty)$ -/

section LimitEllipsoidGeometry

variable {k n : ℕ}

/-- The limit complex ellipsoid $E(p, \infty)$ is open. -/
theorem isOpen_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    IsOpen (limitComplexEllipsoid p) := by
  have heq : limitComplexEllipsoid p =
      ⋂ j : Fin k, {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) | ‖blockProj p j z‖ < 1} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt ((blockProj p j).continuous.norm) continuous_const

/-- The origin belongs to $E(p, \infty)$. -/
theorem zero_mem_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) ∈ limitComplexEllipsoid p := by
  simp

/-- The limit complex ellipsoid $E(p, \infty)$ is nonempty. -/
theorem nonempty_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    (limitComplexEllipsoid p).Nonempty :=
  ⟨0, zero_mem_limitComplexEllipsoid p⟩

/-- The limit complex ellipsoid $E(p, \infty)$ is bounded. -/
theorem isBounded_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    Bornology.IsBounded (limitComplexEllipsoid p) :=
  isBounded_generalizedComplexEllipsoid p (fun _ ↦ ⊤)

/-- The limit complex ellipsoid $E(p, \infty)$ is convex. -/
theorem convex_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    Convex ℝ (limitComplexEllipsoid p) :=
  convex_generalizedComplexEllipsoid p (fun _ ↦ le_top)

/-- The limit complex ellipsoid $E(p, \infty)$ is `ℂ`-balanced. -/
theorem balanced_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    Balanced ℂ (limitComplexEllipsoid p) :=
  balanced_generalizedComplexEllipsoid p (fun _ ↦ ⊤)

/-- Blockwise Möbius automorphism of $E(p, \infty) = \mathbb{B}^{p_1} \times \dots \times
\mathbb{B}^{p_k}$, applying `Complex.unitBallMobius` on each block $\mathbb{B}^{p_j}$. -/
noncomputable def blockUnitBallMobius {k : ℕ} (p : Fin k → ℕ)
    (a z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) :=
  ∑ j : Fin k, blockInject p j (Complex.unitBallMobius (blockProj p j a) (blockProj p j z))

/-- Definitional unfolding of `blockUnitBallMobius`. -/
lemma blockUnitBallMobius_def {k : ℕ} (p : Fin k → ℕ)
    (a z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    blockUnitBallMobius p a z =
      ∑ j : Fin k, blockInject p j (Complex.unitBallMobius (blockProj p j a) (blockProj p j z)) :=
  rfl

/-- Projection of `blockUnitBallMobius p a z` onto the `j`-th block. -/
@[simp]
lemma blockProj_blockUnitBallMobius {k : ℕ} (p : Fin k → ℕ) (j : Fin k)
    (a z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    blockProj p j (blockUnitBallMobius p a z) =
      Complex.unitBallMobius (blockProj p j a) (blockProj p j z) := by
  simp only [blockUnitBallMobius, map_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    exact blockProj_blockInject_ne p hmj.symm _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `blockUnitBallMobius p a` sends `0` to `a`. -/
@[simp]
theorem blockUnitBallMobius_zero_right {k : ℕ} (p : Fin k → ℕ)
    (a : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    blockUnitBallMobius p a 0 = a :=
  eq_of_blockProj_eq p fun j ↦ by simp

/-- `blockUnitBallMobius p a` sends `a` to `0`. -/
@[simp]
theorem blockUnitBallMobius_self {k : ℕ} (p : Fin k → ℕ)
    (a : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    blockUnitBallMobius p a a = 0 :=
  eq_of_blockProj_eq p fun j ↦ by simp

/-- `blockUnitBallMobius p a` maps `limitComplexEllipsoid p` into itself for
`a ∈ limitComplexEllipsoid p`. -/
theorem mapsTo_blockUnitBallMobius {k : ℕ} {p : Fin k → ℕ}
    {a : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} (ha : a ∈ limitComplexEllipsoid p) :
    MapsTo (blockUnitBallMobius p a) (limitComplexEllipsoid p) (limitComplexEllipsoid p) := by
  intro z hz
  rw [mem_limitComplexEllipsoid_iff] at ha hz ⊢
  intro j
  rw [blockProj_blockUnitBallMobius]
  exact mem_ball_zero_iff.mp (Complex.mapsTo_unitBallMobius (mem_ball_zero_iff.mpr (ha j))
    (mem_ball_zero_iff.mpr (hz j)))

/-- `blockUnitBallMobius p a` is complex-differentiable on `limitComplexEllipsoid p`. -/
theorem differentiableOn_blockUnitBallMobius {k : ℕ} {p : Fin k → ℕ}
    {a : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} (ha : a ∈ limitComplexEllipsoid p) :
    DifferentiableOn ℂ (blockUnitBallMobius p a) (limitComplexEllipsoid p) := by
  rw [mem_limitComplexEllipsoid_iff] at ha
  refine DifferentiableOn.fun_sum fun j _ ↦ ?_
  have hterm : DifferentiableOn ℂ
      (fun z ↦ Complex.unitBallMobius (blockProj p j a) (blockProj p j z))
      (limitComplexEllipsoid p) :=
    (Complex.differentiableOn_unitBallMobius (mem_ball_zero_iff.mpr (ha j))).comp
      (blockProj p j).differentiable.differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr ((mem_limitComplexEllipsoid_iff p).mp hz j)
  exact (blockInject p j).differentiable.differentiableOn.comp hterm (mapsTo_univ _ _)

/-- `blockUnitBallMobius p a` is an involution on `limitComplexEllipsoid p`. -/
theorem blockUnitBallMobius_involutive {k : ℕ} {p : Fin k → ℕ}
    {a z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))}
    (ha : a ∈ limitComplexEllipsoid p) (hz : z ∈ limitComplexEllipsoid p) :
    blockUnitBallMobius p a (blockUnitBallMobius p a z) = z := by
  rw [mem_limitComplexEllipsoid_iff] at ha hz
  apply eq_of_blockProj_eq p
  intro j
  simp only [blockProj_blockUnitBallMobius]
  exact Complex.unitBallMobius_unitBallMobius (mem_ball_zero_iff.mpr (ha j))
    (mem_ball_zero_iff.mpr (hz j))

/-- `blockUnitBallMobius p a` is a biholomorphic automorphism of `limitComplexEllipsoid p`. -/
theorem isBiholomorphicOn_blockUnitBallMobius {k : ℕ} {p : Fin k → ℕ}
    {a : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} (ha : a ∈ limitComplexEllipsoid p) :
    Complex.IsBiholomorphicOn (blockUnitBallMobius p a)
      (limitComplexEllipsoid p) (limitComplexEllipsoid p) :=
  Complex.IsBiholomorphicOn.of_inv (differentiableOn_blockUnitBallMobius ha)
    (differentiableOn_blockUnitBallMobius ha) (mapsTo_blockUnitBallMobius ha)
    (mapsTo_blockUnitBallMobius ha) (fun _ hz ↦ blockUnitBallMobius_involutive ha hz)
    (fun _ hz ↦ blockUnitBallMobius_involutive ha hz)

/-- Homogeneity of $E(p, \infty)$: for every $a, b \in E(p, \infty)$ there is a biholomorphic
automorphism $f$ of $E(p, \infty)$ with $f(a) = b$. -/
theorem isHomogeneous_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ)
    {a b : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))}
    (ha : a ∈ limitComplexEllipsoid p) (hb : b ∈ limitComplexEllipsoid p) :
    ∃ f : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) →
        EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)),
      Complex.IsBiholomorphicOn f (limitComplexEllipsoid p) (limitComplexEllipsoid p) ∧
        f a = b :=
  ⟨blockUnitBallMobius p b ∘ blockUnitBallMobius p a,
    (isBiholomorphicOn_blockUnitBallMobius hb).comp (isBiholomorphicOn_blockUnitBallMobius ha),
    by simp⟩

/-- Exact Minkowski functional of $E(p, \infty)$ ($k \ge 1$):
$h_{E(p, \infty)}(z) = \max_{1 \le j \le k} \|z_j\|$. -/
theorem minkowskiFunction_limitComplexEllipsoid [NeZero k] (p : Fin k → ℕ)
    (z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) :
    minkowskiFunction (limitComplexEllipsoid p) z =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ ‖blockProj p j z‖) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ ‖blockProj p j z‖)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun j : Fin k ↦ ‖blockProj p j z‖) (Finset.mem_univ (0 : Fin k)))
  rw [minkowskiFunction_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t : ℝ := M + ε / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_mem : ((t : ℂ)⁻¹ • z) ∈ limitComplexEllipsoid p := by
      rw [mem_limitComplexEllipsoid_iff]
      intro j
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        inv_mul_lt_iff₀ ht_pos, mul_one]
      have hj_le : ‖blockProj p j z‖ ≤ M :=
        Finset.le_sup' (fun j : Fin k ↦ ‖blockProj p j z‖) (Finset.mem_univ j)
      dsimp [t]
      linarith
    have hle : sInf {s : ℝ | 0 < s ∧ ((s : ℂ)⁻¹ • z) ∈ limitComplexEllipsoid p} ≤ t :=
      csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht_pos, ht_mem⟩
    dsimp [t] at hle
    linarith
  · have hne : {s : ℝ | 0 < s ∧ ((s : ℂ)⁻¹ • z) ∈ limitComplexEllipsoid p}.Nonempty :=
      ⟨M + 1, by positivity, by
        rw [mem_limitComplexEllipsoid_iff]
        intro j
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ (by positivity), mul_one]
        have hj_le : ‖blockProj p j z‖ ≤ M :=
          Finset.le_sup' (fun j : Fin k ↦ ‖blockProj p j z‖) (Finset.mem_univ j)
        linarith⟩
    refine le_csInf hne ?_
    rintro s ⟨hs_pos, hsm⟩
    rw [mem_limitComplexEllipsoid_iff] at hsm
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hj := hsm j
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      inv_mul_lt_iff₀ hs_pos, mul_one] at hj
    exact hj.le

/-- Sublevel characterization of $E(p, \infty)(r)$:
$z \in E(p, \infty)(r) \iff \forall j, \|z_j\| < r$. -/
theorem mem_minkowskiSublevel_limitComplexEllipsoid_iff [NeZero k] (p : Fin k → ℕ)
    {r : ℝ} {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))} :
    z ∈ minkowskiSublevel (limitComplexEllipsoid p) r ↔
      ∀ j : Fin k, ‖blockProj p j z‖ < r := by
  rw [mem_minkowskiSublevel_iff, minkowskiFunction_limitComplexEllipsoid]
  simp

/-- For weight $d = (1, \dots, 1)$, `dMinkowskiFunction` coincides with `minkowskiFunction`. -/
theorem dMinkowskiFunction_one_eq_minkowskiFunction (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    dMinkowskiFunction (fun _ ↦ 1) Ω z = minkowskiFunction Ω z := by
  rw [dMinkowskiFunction_def, minkowskiFunction_def]
  congr 1 with t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hdil : dBalancedDilate (fun _ : Fin n ↦ 1) ((t : ℂ)⁻¹) z = ((t : ℂ)⁻¹) • z := by
    ext i; simp
  rw [hdil]

/-- For weight $d = (1, \dots, 1)$, `dMinkowskiSublevel` coincides with `minkowskiSublevel`. -/
theorem dMinkowskiSublevel_one_eq_minkowskiSublevel (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (r : ℝ) :
    dMinkowskiSublevel (fun _ ↦ 1) Ω r = minkowskiSublevel Ω r := by
  ext z
  simp only [mem_dMinkowskiSublevel_iff, mem_minkowskiSublevel_iff,
    dMinkowskiFunction_one_eq_minkowskiFunction]

/-- Every Minkowski sublevel set $\Omega(r)$ of an open, nonempty, balanced set is open. -/
theorem isOpen_minkowskiSublevel {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) (r : ℝ) :
    IsOpen (minkowskiSublevel Ω r) := by
  rw [← dMinkowskiSublevel_one_eq_minkowskiSublevel]
  exact isOpen_dMinkowskiSublevel (fun _ ↦ le_rfl) hopen hne
    ((isDBalanced_one_iff_balanced Ω).mpr hbal) r

/-- Inradius of $E(p, \infty)$: $\alpha = \mathrm{dist}(0, \partial E(p, \infty)) = 1$
when $k \ge 1$ and $p_j \ge 1$ for all $j$. -/
theorem innerBoundaryDist_limitComplexEllipsoid [NeZero k] {p : Fin k → ℕ}
    (hp : ∀ j : Fin k, 0 < p j) :
    innerBoundaryDist (limitComplexEllipsoid p) = 1 := by
  let Ω := limitComplexEllipsoid p
  have hn_pos : 0 < ∑ i : Fin k, p i :=
    Finset.sum_pos (fun j _ ↦ hp j) Finset.univ_nonempty
  have : NeZero (∑ i : Fin k, p i) := ⟨hn_pos.ne'⟩
  have hopen : IsOpen Ω := isOpen_limitComplexEllipsoid p
  have h0 : (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) ∈ Ω :=
    zero_mem_limitComplexEllipsoid p
  have hball_sub : ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1 ⊆ Ω := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_limitComplexEllipsoid_iff]
    intro j
    exact (norm_blockProj_le p j z).trans_lt hz
  have hge1 : 1 ≤ innerBoundaryDist Ω := by
    have hfront_ne :=
      frontier_nonempty_of_isOpen_isBounded hopen (isBounded_limitComplexEllipsoid p) h0
    rw [innerBoundaryDist_def]
    refine (Metric.le_infDist hfront_ne).mpr fun w hw ↦ ?_
    rw [dist_zero_left]
    by_contra hlt
    push Not at hlt
    have hw_int : w ∈ interior Ω := by
      rw [hopen.interior_eq]
      exact hball_sub (mem_ball_zero_iff.mpr hlt)
    exact hw.2 hw_int
  have hle1 : innerBoundaryDist Ω ≤ 1 := by
    let u₀ : EuclideanSpace ℂ (Fin (p 0)) := EuclideanSpace.single ⟨0, hp 0⟩ (1 : ℂ)
    let w₀ : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) := blockInject p 0 u₀
    have hw₀_norm : ‖w₀‖ = 1 := by
      simp [w₀, u₀]
    have hw₀_front : w₀ ∈ frontier Ω := by
      refine ⟨?_, ?_⟩
      · rw [mem_closure_iff_seq_limit]
        refine ⟨fun m : ℕ ↦ ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) • w₀, fun m ↦ ?_, ?_⟩
        · rw [mem_limitComplexEllipsoid_iff]
          intro j
          have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
          have hsub_nn : 0 ≤ 1 - 1 / ((m : ℝ) + 2) := by
            have : 1 / ((m : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
          have hbj : ‖blockProj p j w₀‖ ≤ 1 := (norm_blockProj_le p j w₀).trans_eq hw₀_norm
          calc (1 - 1 / ((m : ℝ) + 2)) * ‖blockProj p j w₀‖
              ≤ (1 - 1 / ((m : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hbj hsub_nn
            _ < 1 := by linarith
        · have hlim : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
              have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              have heq : ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ fun m : ℕ ↦ m + 1) =
                  fun m : ℕ ↦ 1 / ((m : ℝ) + 2) := by
                ext m; simp [Function.comp_apply]; ring
              rwa [heq] at h1
            simpa using tendsto_const_nhds.sub hinv
          have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • w₀) :=
            Complex.continuous_ofReal.smul continuous_const
          simpa only [Function.comp_def, Complex.ofReal_one, one_smul] using
            (hcont.tendsto 1).comp hlim
      · rw [hopen.interior_eq]
        intro hw_mem
        rw [mem_limitComplexEllipsoid_iff] at hw_mem
        have h0' := hw_mem 0
        simp [w₀, u₀] at h0'
    have hinf :=
      Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))))
      hw₀_front
    rw [dist_zero_left, hw₀_norm] at hinf
    exact hinf
  exact le_antisymm hle1 hge1

/-- Half-diameter of $E(p, \infty)$: $R = \frac{1}{2}\mathrm{diam}(E(p, \infty)) = \sqrt{k}$
when $k \ge 1$ and $p_j \ge 1$ for all $j$. -/
theorem halfDiam_limitComplexEllipsoid [NeZero k] {p : Fin k → ℕ}
    (hp : ∀ j : Fin k, 0 < p j) :
    halfDiam (limitComplexEllipsoid p) = Real.sqrt (k : ℝ) := by
  let Ω := limitComplexEllipsoid p
  rw [halfDiam_def]
  have hle : Metric.diam Ω ≤ 2 * Real.sqrt (k : ℝ) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hnorm_le : ∀ z ∈ Ω, ‖z‖ ≤ Real.sqrt (k : ℝ) := fun z hz ↦ by
      rw [mem_limitComplexEllipsoid_iff] at hz
      have hsq : ‖z‖ ^ 2 ≤ (k : ℝ) := by
        rw [norm_sq_eq_sum_norm_blockProj_sq p z]
        calc ∑ j : Fin k, ‖blockProj p j z‖ ^ 2
            ≤ ∑ _j : Fin k, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by nlinarith [hz j, norm_nonneg (blockProj p j z)]
          _ = (k : ℝ) := by simp
      rw [← Real.sqrt_sq (norm_nonneg z)]
      exact Real.sqrt_le_sqrt hsq
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) := add_le_add (hnorm_le x hx) (hnorm_le y hy)
      _ = 2 * Real.sqrt (k : ℝ) := by ring
  have hge : 2 * Real.sqrt (k : ℝ) ≤ Metric.diam Ω := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    let t : ℝ := max (1 / 2) (1 - ε / (4 * Real.sqrt (k : ℝ)))
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt1 : t < 1 := max_lt (by norm_num) (by
      have : 0 < ε / (4 * Real.sqrt (k : ℝ)) := by positivity
      linarith)
    let w : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) :=
      ∑ j : Fin k, ((t : ℂ) • blockInject p j (EuclideanSpace.single ⟨0, hp j⟩ (1 : ℂ)))
    have hw_block : ∀ j : Fin k,
        blockProj p j w = ((t : ℂ) • EuclideanSpace.single ⟨0, hp j⟩ (1 : ℂ)) := by
      intro j
      simp only [w, map_sum, map_smul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj
        rw [blockProj_blockInject_ne p hmj.symm, smul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hw_mem : w ∈ Ω := by
      rw [mem_limitComplexEllipsoid_iff]
      intro j
      rw [hw_block j, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        PiLp.norm_single, norm_one, mul_one]
      exact ht_lt1
    have hnw_mem : -w ∈ Ω := by
      have h1 := balanced_limitComplexEllipsoid p (a := (-1 : ℂ)) (by simp)
        (mem_image_of_mem _ hw_mem)
      rwa [neg_one_smul] at h1
    have hwnorm_sq : ‖w‖ ^ 2 = (k : ℝ) * t ^ 2 := by
      rw [norm_sq_eq_sum_norm_blockProj_sq p w]
      simp only [hw_block, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        PiLp.norm_single, norm_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hwnorm : ‖w‖ = Real.sqrt (k : ℝ) * t := by
      rw [← Real.sqrt_sq (norm_nonneg w), hwnorm_sq, Real.sqrt_mul hk_pos.le,
        Real.sqrt_sq ht_pos.le]
    have hdiam := Metric.dist_le_diam_of_mem (isBounded_limitComplexEllipsoid p) hw_mem hnw_mem
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul,
      Real.norm_of_nonneg (by norm_num), hwnorm] at hdiam
    have ht_ge : 1 - ε / (4 * Real.sqrt (k : ℝ)) ≤ t := le_max_right _ _
    have hcalc : 2 * Real.sqrt (k : ℝ) - ε < 2 * (Real.sqrt (k : ℝ) * t) := by
      have hmul : 2 * Real.sqrt (k : ℝ) * (1 - ε / (4 * Real.sqrt (k : ℝ))) =
          2 * Real.sqrt (k : ℝ) - ε / 2 := by
        field_simp [hsqrt_pos.ne']
        ring
      nlinarith
    linarith
  have hdiam_eq : Metric.diam Ω = 2 * Real.sqrt (k : ℝ) := le_antisymm hle hge
  rw [hdiam_eq]
  ring

end LimitEllipsoidGeometry

/-! ### Lemma 4.1 and Example 4.2 -/

section EllipsoidSqueezing

variable {k n : ℕ}

private def boolSign (b : Bool) : ℂ := if b then 1 else -1

private lemma norm_boolSign (b : Bool) : ‖boolSign b‖ = 1 := by
  cases b <;> simp [boolSign]

private lemma rademacher_sum_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∀ (k : ℕ) (v : Fin k → E),
      ∑ ε : Fin k → Bool, ‖∑ j : Fin k, boolSign (ε j) • v j‖ ^ 2 =
        (2 ^ k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2
  | 0, v => by simp
  | k + 1, v => by
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ε ↦ (ε 0, Fin.tail ε)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ε ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; rfl
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e (fun ε ↦ ‖∑ j : Fin (k + 1), boolSign (ε j) • v j‖ ^ 2)
      (fun p ↦ ‖boolSign p.1 • v 0 +
        ∑ j : Fin k, boolSign (p.2 j) • v j.succ‖ ^ 2) fun ε ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ]; rfl]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hbt : boolSign true = 1 := rfl
    have hbf : boolSign false = -1 := rfl
    simp only [hbt, hbf, one_smul, neg_one_smul]
    have hpar : ∀ w : E, ‖v 0 + w‖ ^ 2 + ‖-v 0 + w‖ ^ 2 = 2 * ‖v 0‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      intro w
      have h1 := parallelogram_law_with_norm ℂ (v 0) w
      have heq : -v 0 + w = -(v 0 - w) := by abel
      rw [heq, norm_neg]
      linarith
    rw [← Finset.sum_add_distrib]
    simp_rw [hpar]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum,
      rademacher_sum_norm_sq k (fun j ↦ v j.succ), Fin.sum_univ_succ]
    push_cast
    ring

/-- Alexander-type radius upper bound: for $D = \mathbb{B}^n$ and
$\Omega = E(p, \infty) = \mathbb{B}^{p_1} \times \dots \times \mathbb{B}^{p_k}$ ($k \ge 1$,
$p_j \ge 1$, $n = \sum_{j=1}^k p_j$), any $f \in \mathcal{O}_u(D, \Omega)$ with $f(0) = 0$
and $r > 0$ such that $\Omega(r) \subseteq f(D)$ satisfies $r \le \frac{1}{\sqrt{k}}$. -/
theorem lem_ellipsoid_radius_le [NeZero k] {p : Fin k → ℕ} (hp : ∀ j : Fin k, 0 < p j)
    {f : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) →
      EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))}
    (hf : f ∈ univalentHolomorphicMaps
      (ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) (limitComplexEllipsoid p))
    (hf0 : f 0 = 0) {r : ℝ} (hr_pos : 0 < r)
    (hsub : minkowskiSublevel (limitComplexEllipsoid p) r ⊆
      f '' ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) :
    r ≤ 1 / Real.sqrt (k : ℝ) := by
  let D := ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1
  let Ω := limitComplexEllipsoid p
  have hopen_sub : IsOpen (minkowskiSublevel Ω r) :=
    isOpen_minkowskiSublevel (isOpen_limitComplexEllipsoid p)
      (nonempty_limitComplexEllipsoid p) (balanced_limitComplexEllipsoid p) r
  obtain ⟨-, hbih⟩ := isBiholomorphicOn_image_of_differentiableOn_injOn isOpen_ball hf.1 hf.2.2
  rw [Complex.isBiholomorphicOn_def] at hbih
  obtain ⟨_, _, g, hg_diff, hg_left, hg_right⟩ := hbih
  have h0_sub : (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) ∈ minkowskiSublevel Ω r := by
    rw [mem_minkowskiSublevel_limitComplexEllipsoid_iff p]
    intro j
    simpa using hr_pos
  have hg0 : g 0 = 0 := by
    have h1 := hg_left (mem_ball_self zero_lt_one)
    rwa [hf0] at h1
  let S := fderiv ℂ f 0
  let T := fderiv ℂ g 0
  have hTS : T.comp S = ContinuousLinearMap.id ℂ _ := by
    have hev : (g ∘ f) =ᶠ[𝓝 (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)))] id :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun x hx ↦ hg_left hx
    have hf_at : HasFDerivAt f S 0 :=
      (hf.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFDerivAt
    have hg_at : HasFDerivAt g T (f 0) := by
      rw [hf0]
      exact (hg_diff.differentiableAt
        (Filter.mem_of_superset (hopen_sub.mem_nhds h0_sub) hsub)).hasFDerivAt
    have hcomp := (hg_at.comp 0 hf_at).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm
  -- Choose a unit vector `v j` in each block `j : Fin k`.
  let v : Fin k → EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) := fun j ↦
    blockInject p j (EuclideanSpace.single ⟨0, hp j⟩ (1 : ℂ))
  have hv_norm : ∀ j, ‖v j‖ = 1 := fun j ↦ by simp [v]
  -- Step 1: For every `ε : Fin k → Bool`, `r * ∑ j, boolSign (ε j) • T (v j)` has norm `≤ 1`.
  have hrad_bound : ∀ ε : Fin k → Bool,
      ‖∑ j : Fin k, boolSign (ε j) • T (v j)‖ ≤ 1 / r := by
    intro ε
    let uε : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) :=
      ((r : ℂ) • ∑ j : Fin k, boolSign (ε j) • v j)
    have hmem_sub : ∀ ζ ∈ ball (0 : ℂ) 1, ζ • uε ∈ minkowskiSublevel Ω r := by
      intro ζ hζ
      rw [mem_minkowskiSublevel_limitComplexEllipsoid_iff p]
      intro j
      have hproj_uε : blockProj p j uε = ((r : ℂ) * boolSign (ε j)) •
          EuclideanSpace.single ⟨0, hp j⟩ (1 : ℂ) := by
        simp only [uε, v, map_smul, map_sum]
        rw [Finset.sum_eq_single j]
        · simp [smul_smul]
        · intro m _ hmj
          rw [blockProj_blockInject_ne p hmj.symm, smul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [map_smul, hproj_uε, smul_smul, norm_smul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_boolSign, mul_one,
        PiLp.norm_single, norm_one, mul_one]
      have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      nlinarith
    let φ : ℂ → EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) := fun ζ ↦ g (ζ • uε)
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) D := by
      intro ζ hζ
      obtain ⟨x, hxD, hfx⟩ := hsub (hmem_sub ζ hζ)
      dsimp [φ]
      rw [← hfx, hg_left hxD]
      exact hxD
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
      hg_diff.comp (differentiable_id.smul_const uε).differentiableOn
        fun ζ hζ ↦ hsub (hmem_sub ζ hζ)
    have hφ_cl : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
      have h0' : φ 0 = 0 := by simp [φ, hg0]
      rw [h0']
      exact fun ζ hζ ↦ ball_subset_closedBall (hφ_maps hζ)
    have hcauchy := Complex.norm_fderiv_le_one_of_mapsTo_ball hφ_diff hφ_cl zero_lt_one
    have hg0_at : HasFDerivAt g T ((0 : ℂ) • uε) := by
      simpa using (hg_diff.differentiableAt
        (Filter.mem_of_superset (hopen_sub.mem_nhds h0_sub) hsub)).hasFDerivAt
    have hline_at : HasFDerivAt (fun ζ : ℂ ↦ ζ • uε)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight uε) 0 :=
      (hasFDerivAt_id (0 : ℂ)).smul_const uε
    have hφ_at : HasFDerivAt φ (T.comp ((ContinuousLinearMap.id ℂ ℂ).smulRight uε)) 0 :=
      hg0_at.comp 0 hline_at
    have hcomp_deriv : fderiv ℂ φ 0 1 = T uε := by
      rw [hφ_at.fderiv]
      simp
    have h1 : ‖T uε‖ ≤ 1 := by
      rw [← hcomp_deriv]
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℂ φ 0) (1 : ℂ) |>.trans
        (by simpa using hcauchy)
    have hTu : T uε = (r : ℂ) • ∑ j : Fin k, boolSign (ε j) • T (v j) := by
      simp [uε, map_smul, map_sum]
    rw [hTu, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
    rwa [le_div_iff₀' hr_pos]
  -- Average `‖∑ j, boolSign (ε j) • T (v j)‖ ^ 2 ≤ (1 / r) ^ 2` over `ε : Fin k → Bool`.
  have hsum_T_sq : ∑ j : Fin k, ‖T (v j)‖ ^ 2 ≤ (1 / r) ^ 2 := by
    have havg : (2 ^ k : ℝ) * ∑ j : Fin k, ‖T (v j)‖ ^ 2 ≤ (2 ^ k : ℝ) * (1 / r) ^ 2 := by
      rw [← rademacher_sum_norm_sq k (fun j ↦ T (v j))]
      calc ∑ ε : Fin k → Bool, ‖∑ j : Fin k, boolSign (ε j) • T (v j)‖ ^ 2
          ≤ ∑ _ε : Fin k → Bool, (1 / r) ^ 2 :=
            Finset.sum_le_sum fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrad_bound ε) 2
        _ = (2 ^ k : ℝ) * (1 / r) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin, Fintype.card_bool]
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  -- Step 2: For each `j : Fin k`, `1 ≤ ‖T (v j)‖` via Cauchy's bound on `blockProj p j ∘ f`.
  have hST : S.comp T = ContinuousLinearMap.id ℂ _ := by
    have hev : (f ∘ g) =ᶠ[𝓝 (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)))] id :=
      eventuallyEq_of_mem (hopen_sub.mem_nhds h0_sub) fun y hy ↦ hg_right (hsub hy)
    have hg_at : HasFDerivAt g T 0 :=
      (hg_diff.differentiableAt
        (Filter.mem_of_superset (hopen_sub.mem_nhds h0_sub) hsub)).hasFDerivAt
    have hf_at : HasFDerivAt f S (g 0) := by
      rw [hg0]
      exact (hf.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFDerivAt
    have hcomp := (hf_at.comp 0 hg_at).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm
  have hT_ge_one : ∀ j : Fin k, 1 ≤ ‖T (v j)‖ := by
    intro j
    have hSTv : S (T (v j)) = v j := DFunLike.congr_fun hST (v j)
    have hTv_ne : T (v j) ≠ 0 := by
      intro h0'
      rw [h0', map_zero] at hSTv
      have hv1 := hv_norm j
      rw [← hSTv, norm_zero] at hv1
      norm_num at hv1
    have hTv_pos : 0 < ‖T (v j)‖ := norm_pos_iff.mpr hTv_ne
    let u : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) :=
      ((‖T (v j)‖ : ℂ)⁻¹) • T (v j)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
        inv_mul_cancel₀ hTv_pos.ne']
    let ψ : ℂ → EuclideanSpace ℂ (Fin (p j)) := fun ζ ↦ blockProj p j (f (ζ • u))
    have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1)
        (ball (0 : EuclideanSpace ℂ (Fin (p j))) 1) := by
      intro ζ hζ
      have hζu : ζ • u ∈ D := by
        rw [mem_ball_zero_iff, norm_smul, hu_norm, mul_one]
        exact mem_ball_zero_iff.mp hζ
      have hfζu : f (ζ • u) ∈ Ω := hf.2.1 hζu
      rw [mem_limitComplexEllipsoid_iff] at hfζu
      exact mem_ball_zero_iff.mpr (hfζu j)
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
      have hline : Differentiable ℂ (fun ζ : ℂ ↦ ζ • u) := differentiable_id.smul_const u
      refine (blockProj p j).differentiable.differentiableOn.comp
        (hf.1.comp hline.differentiableOn fun ζ hζ ↦ ?_) (mapsTo_univ _ _)
      rw [mem_ball_zero_iff, norm_smul, hu_norm, mul_one]
      exact mem_ball_zero_iff.mp hζ
    have hψ_cl : MapsTo ψ (ball (0 : ℂ) 1) (closedBall (ψ 0) 1) := by
      have h0' : ψ 0 = 0 := by simp [ψ, hf0]
      rw [h0']
      exact fun ζ hζ ↦ ball_subset_closedBall (hψ_maps hζ)
    have hcauchy := Complex.norm_fderiv_le_one_of_mapsTo_ball hψ_diff hψ_cl zero_lt_one
    have hf0_at : HasFDerivAt f S ((0 : ℂ) • u) := by
      simpa using (hf.1.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFDerivAt
    have hline_at : HasFDerivAt (fun ζ : ℂ ↦ ζ • u)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight u) 0 :=
      (hasFDerivAt_id (0 : ℂ)).smul_const u
    have hcomp_at : HasFDerivAt ψ ((blockProj p j).comp (S.comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight u))) 0 :=
      (blockProj p j).hasFDerivAt.comp 0 (hf0_at.comp 0 hline_at)
    have hderiv1 : fderiv ℂ ψ 0 1 = blockProj p j (S u) := by
      rw [hcomp_at.fderiv]
      simp
    have hbound1 : ‖blockProj p j (S u)‖ ≤ 1 := by
      rw [← hderiv1]
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℂ ψ 0) (1 : ℂ) |>.trans
        (by simpa using hcauchy)
    have hSu_eq : blockProj p j (S u) =
        ((‖T (v j)‖ : ℂ)⁻¹) • blockProj p j (v j) := by
      dsimp [u]
      rw [map_smul, map_smul, hSTv]
    have hproj_vj : ‖blockProj p j (v j)‖ = 1 := by
      simp [v]
    rw [hSu_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      hproj_vj, mul_one, inv_le_one₀ hTv_pos] at hbound1
    exact hbound1
  have hk_le : (k : ℝ) ≤ (1 / r) ^ 2 := by
    have hsum_ge : (k : ℝ) ≤ ∑ j : Fin k, ‖T (v j)‖ ^ 2 := by
      calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin k, ‖T (v j)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hT_ge_one j]
    exact hsum_ge.trans hsum_T_sq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hr_sq : r ^ 2 ≤ (1 / Real.sqrt (k : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]
    have h1 : (k : ℝ) * r ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, le_div_iff₀ (pow_pos hr_pos 2)] at hk_le
      linarith
    rw [le_div_iff₀ hk_pos]
    linarith
  exact (sq_le_sq₀ hr_pos.le (by positivity)).mp hr_sq

/-- The identity map belongs to
`univalentHolomorphicMaps (ball 0 1) (limitComplexEllipsoid p)`. -/
theorem id_mem_univalentHolomorphicMaps_ball_limitComplexEllipsoid {k : ℕ} (p : Fin k → ℕ) :
    id ∈ univalentHolomorphicMaps
      (ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) (limitComplexEllipsoid p) :=
  ⟨differentiableOn_id, fun z hz ↦ (mem_limitComplexEllipsoid_iff p).mpr fun j ↦
    (norm_blockProj_le p j z).trans_lt (mem_ball_zero_iff.mp hz), injOn_id _⟩

/-- For $k \ge 1$, the sublevel $E(p, \infty)(1 / \sqrt{k})$ is contained in $\mathbb{B}^n$. -/
theorem minkowskiSublevel_limitComplexEllipsoid_inv_sqrt_subset_ball [NeZero k] (p : Fin k → ℕ) :
    minkowskiSublevel (limitComplexEllipsoid p) (1 / Real.sqrt (k : ℝ)) ⊆
      ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1 := by
  intro z hz
  rw [mem_minkowskiSublevel_limitComplexEllipsoid_iff p] at hz
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), norm_sq_eq_sum_norm_blockProj_sq p z]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  calc ∑ j : Fin k, ‖blockProj p j z‖ ^ 2
      < ∑ _j : Fin k, (1 / Real.sqrt (k : ℝ)) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          pow_lt_pow_left₀ (hz j) (norm_nonneg _) two_ne_zero
    _ = (k : ℝ) * (1 / Real.sqrt (k : ℝ)) ^ 2 := by simp
    _ = 1 := by rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']

/-- Non-vacuity and sharpness of `lem_ellipsoid_radius_le`: `id` attains
$r = \frac{1}{\sqrt{k}}$ for $k \ge 1$. -/
theorem lem_ellipsoid_radius_sharp [NeZero k] (p : Fin k → ℕ) :
    ∃ (f : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i)) →
          EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) (r : ℝ),
      f ∈ univalentHolomorphicMaps
        (ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) (limitComplexEllipsoid p) ∧
      f 0 = 0 ∧ 0 < r ∧
      minkowskiSublevel (limitComplexEllipsoid p) r ⊆
        f '' ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1 ∧
      r = 1 / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine ⟨id, 1 / Real.sqrt (k : ℝ),
    id_mem_univalentHolomorphicMaps_ball_limitComplexEllipsoid p, rfl, by positivity, ?_, rfl⟩
  simpa using minkowskiSublevel_limitComplexEllipsoid_inv_sqrt_subset_ball p

/-- For $D = \mathbb{B}^n$ and $\Omega = E(p, \infty) =
\mathbb{B}^{p_1} \times \dots \times \mathbb{B}^{p_k}$ ($k \ge 1$, $p_j \ge 1$,
$n = \sum_{j=1}^k p_j$), the generalized squeezing function of $D$ relative to $\Omega$
equals $\frac{1}{\sqrt{k}}$ at every $z \in \mathbb{B}^n$:
$S_{\mathbb{B}^n}^{E(p, \infty)}(z) = \frac{1}{\sqrt{k}}$. -/
theorem generalizedSqueezingFunction_ball_limitComplexEllipsoid [NeZero k]
    {p : Fin k → ℕ} (hp : ∀ j : Fin k, 0 < p j)
    {z : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) :
    generalizedSqueezingFunction (limitComplexEllipsoid p)
      (ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1) z =
      1 / Real.sqrt (k : ℝ) := by
  let D := ball (0 : EuclideanSpace ℂ (Fin (∑ i : Fin k, p i))) 1
  let Ω := limitComplexEllipsoid p
  have hn_pos : 0 < ∑ i : Fin k, p i :=
    Finset.sum_pos (fun j _ ↦ hp j) Finset.univ_nonempty
  have : NeZero (∑ i : Fin k, p i) := ⟨hn_pos.ne'⟩
  have hΩ_open : IsOpen Ω := isOpen_limitComplexEllipsoid p
  have hΩ_ne : Ω.Nonempty := nonempty_limitComplexEllipsoid p
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_limitComplexEllipsoid p
  have hΩ_bal : Balanced ℂ Ω := balanced_limitComplexEllipsoid p
  have hΩ_conv : Convex ℝ Ω := convex_limitComplexEllipsoid p
  have hlow : 1 / Real.sqrt (k : ℝ) ≤ generalizedSqueezingFunction Ω D z := by
    have hprop := generalizedSqueezingFunction_ge_of_squeezingFunction (D := D)
      hΩ_open hΩ_ne hΩ_bdd hΩ_bal hΩ_conv z
    rw [innerBoundaryDist_limitComplexEllipsoid hp, halfDiam_limitComplexEllipsoid hp,
      squeezingFunction_ball_eq_one hz, mul_one] at hprop
    exact hprop
  have hupp : generalizedSqueezingFunction Ω D z ≤ 1 / Real.sqrt (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    rw [generalizedSqueezingFunction_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨hr_pos, f, hf, hfz, hsub⟩
    let φ := Complex.unitBallMobius z
    have hφ_mem : φ ∈ univalentHolomorphicMaps D D :=
      unitBallMobius_mem_univalentHolomorphicMaps hz
    have hfφ_mem : f ∘ φ ∈ univalentHolomorphicMaps D Ω :=
      univalentHolomorphicMaps_comp hφ_mem hf
    have hfφ0 : (f ∘ φ) 0 = 0 := by
      simp [φ, Complex.unitBallMobius_zero_right, hfz]
    have hsub' : minkowskiSublevel Ω r ⊆ (f ∘ φ) '' D := by
      rw [Set.image_comp, image_unitBallMobius_ball hz]
      exact hsub
    exact lem_ellipsoid_radius_le hp hfφ_mem hfφ0 hr_pos hsub'
  exact le_antisymm hupp hlow

/-- Specialization of the limit-ellipsoid formula to $p = (1, \dots, 1)$
($E(p, \infty) = \mathbb{D}^n$): $S_{\mathbb{B}^n}^{\mathbb{D}^n}(z) = \frac{1}{\sqrt{n}}$
for all $z \in \mathbb{B}^n$ ($n \ge 1$). -/
theorem generalizedSqueezingFunction_ball_polydisc [NeZero n]
    {z : EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ)))}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ)))) 1) :
    generalizedSqueezingFunction (limitComplexEllipsoid (fun _ : Fin n ↦ 1))
      (ball (0 : EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ)))) 1) z =
      1 / Real.sqrt (n : ℝ) :=
  generalizedSqueezingFunction_ball_limitComplexEllipsoid (fun _ ↦ zero_lt_one) hz

/-- Invariance of `minkowskiFunction` under a `ℂ`-linear equivalence. -/
theorem minkowskiFunction_image_continuousLinearEquiv {n m : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    minkowskiFunction (L '' Ω) (L z) = minkowskiFunction Ω z := by
  rw [minkowskiFunction_def, minkowskiFunction_def]
  congr 1 with t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [← L.map_smul, L.injective.mem_set_image]

/-- Invariance of `minkowskiSublevel` under a `ℂ`-linear equivalence. -/
theorem minkowskiSublevel_image_continuousLinearEquiv {n m : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    minkowskiSublevel (L '' Ω) r = L '' minkowskiSublevel Ω r := by
  ext w
  obtain ⟨z, rfl⟩ := L.surjective w
  simp [L.injective.mem_set_image, minkowskiFunction_image_continuousLinearEquiv]

private lemma mem_admissible_image_continuousLinearEquiv {n m : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    {Ω D : Set (EuclideanSpace ℂ (Fin n))} {z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : ∃ f ∈ univalentHolomorphicMaps D Ω, f z = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D) :
    ∃ g ∈ univalentHolomorphicMaps (L '' D) (L '' Ω),
      g (L z) = 0 ∧ minkowskiSublevel (L '' Ω) r ⊆ g '' (L '' D) := by
  rcases hr with ⟨f, hf, hfz, hsub⟩
  refine ⟨L ∘ f ∘ L.symm, ⟨?_, ?_, ?_⟩, by simp [Function.comp_apply, hfz], ?_⟩
  · refine L.differentiable.differentiableOn.comp
      (hf.1.comp L.symm.differentiable.differentiableOn ?_) (mapsTo_univ _ _)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf.2.1 hx, by simp [Function.comp_apply]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [Function.comp_apply, L.symm_apply_apply] at hxy
    rw [hf.2.2 hx hy (L.injective hxy)]
  · intro w hw
    rw [minkowskiSublevel_image_continuousLinearEquiv] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨x, hx, hfx⟩ := hsub hu
    exact ⟨L x, mem_image_of_mem L hx, by simp [Function.comp_apply, hfx]⟩

/-- Invariance of `generalizedSqueezingFunction` under a `ℂ`-linear equivalence. -/
theorem generalizedSqueezingFunction_image_continuousLinearEquiv {n m : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    (Ω D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    generalizedSqueezingFunction (L '' Ω) (L '' D) (L z) =
      generalizedSqueezingFunction Ω D z := by
  rw [generalizedSqueezingFunction_def, generalizedSqueezingFunction_def]
  congr 1 with r
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, mem_admissible_image_continuousLinearEquiv L⟩
  simpa [L.symm_image_image] using mem_admissible_image_continuousLinearEquiv L.symm h

private def sigmaFinOneEquiv (n : ℕ) : Fin n ≃ Σ _ : Fin n, Fin 1 where
  toFun i := ⟨i, 0⟩
  invFun s := s.1
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨i, j⟩
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rfl

/-- Direct polydisc specialization on `EuclideanSpace ℂ (Fin n)` with
$E(\infty, \dots, \infty) = \mathbb{D}^n$:
$S_{\mathbb{B}^n}^{E(\infty, \dots, \infty)}(z) = \frac{1}{\sqrt{n}}$
for all $z \in \mathbb{B}^n$ ($n \ge 1$). -/
theorem generalizedSqueezingFunction_ball_complexEllipsoid_top [NeZero n]
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    generalizedSqueezingFunction (complexEllipsoid (fun _ : Fin n ↦ (⊤ : ℝ≥0∞)))
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) z = 1 / Real.sqrt (n : ℝ) := by
  let e : Fin n ≃ Fin (∑ _i : Fin n, (1 : ℕ)) :=
    (sigmaFinOneEquiv n).trans (finSigmaFinEquiv (n := fun _ : Fin n ↦ (1 : ℕ)))
  let L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have he_symm : ∀ (j : Fin n) (i : Fin 1),
      e.symm (finSigmaFinEquiv (n := fun _ : Fin n ↦ (1 : ℕ)) ⟨j, i⟩) = j := by
    intro j i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact e.symm_apply_apply j
  have hnorm_block : ∀ (x : EuclideanSpace ℂ (Fin n)) (j : Fin n),
      ‖blockProj (fun _ : Fin n ↦ 1) j (L x)‖ = ‖x j‖ := by
    intro x j
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      blockProj_apply]
    have hcoord : (L x) (finSigmaFinEquiv (n := fun _ : Fin n ↦ (1 : ℕ)) ⟨j, 0⟩) = x j := by
      change ((L x).ofLp (finSigmaFinEquiv (n := fun _ : Fin n ↦ (1 : ℕ)) ⟨j, 0⟩)) = x j
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, he_symm j 0]
    rw [hcoord]
  have himg_ell :
      L.toContinuousLinearEquiv '' complexEllipsoid (fun _ : Fin n ↦ (⊤ : ℝ≥0∞)) =
        limitComplexEllipsoid (fun _ : Fin n ↦ 1) := by
    ext w
    obtain ⟨x, rfl⟩ := L.toContinuousLinearEquiv.surjective w
    rw [L.toContinuousLinearEquiv.injective.mem_set_image, complexEllipsoid_top_eq_polydisc,
      mem_limitComplexEllipsoid_iff]
    simp only [mem_ofPred_eq, LinearIsometryEquiv.coe_toContinuousLinearEquiv, hnorm_block]
  have himg_ball :
      L.toContinuousLinearEquiv '' ball (0 : EuclideanSpace ℂ (Fin n)) 1 =
        ball (0 : EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ)))) 1 := by
    ext w
    obtain ⟨x, rfl⟩ := L.toContinuousLinearEquiv.surjective w
    rw [L.toContinuousLinearEquiv.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, L.norm_map]
  have hLz : L z ∈ ball (0 : EuclideanSpace ℂ (Fin (∑ _i : Fin n, (1 : ℕ)))) 1 := by
    rw [mem_ball_zero_iff, L.norm_map]
    exact mem_ball_zero_iff.mp hz
  rw [← generalizedSqueezingFunction_image_continuousLinearEquiv L.toContinuousLinearEquiv
    (complexEllipsoid (fun _ : Fin n ↦ (⊤ : ℝ≥0∞))) (ball 0 1) z, himg_ell, himg_ball]
  exact generalizedSqueezingFunction_ball_polydisc hLz

/-- Direct polydisc specialization on `EuclideanSpace ℂ (Fin n)` with
$\mathbb{D}^n = \{ w \in \mathbb{C}^n : \forall k, |w_k| < 1 \}$:
$S_{\mathbb{B}^n}^{\mathbb{D}^n}(z) = \frac{1}{\sqrt{n}}$
for all $z \in \mathbb{B}^n$ ($n \ge 1$). -/
theorem generalizedSqueezingFunction_ball_unitPolydisc [NeZero n]
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    generalizedSqueezingFunction {w : EuclideanSpace ℂ (Fin n) | ∀ k : Fin n, ‖w k‖ < 1}
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) z = 1 / Real.sqrt (n : ℝ) := by
  rw [← complexEllipsoid_top_eq_polydisc n]
  exact generalizedSqueezingFunction_ball_complexEllipsoid_top hz

end EllipsoidSqueezing

end Papers.arxiv_2211_14971
