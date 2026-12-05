module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.QuotientGroup

import Mathlib.Topology.Algebra.Monoid

/-!
# Transversality Lemma 1, Closure Map, and Simplex Quotient Group

This module formalizes the second half of the topological-algebraic setup in Section 2 of Birtea
and Gavra (`arXiv:2206.03774`):

1. **Transversal intersection characterization (Lemma 1)**: `HasSameSign a` holds if and only
   if every coset $x H_a$ intersects $\Delta_\iota^0$ in a unique point
   (`lemma1_unique_coset_intersection_iff`).
2. **Closure map and neutral element**: `implicitTime`, `closureMap`, and `neutralElem`, together
   with fiber equivalence (`closureMap_eq_iff`, `closureMap_eq_iff_proj`) and multiplicativity.
3. **Simplex quotient group and section bijection**: `SimplexQuotient ha` (`⊕_{C_a}`),
   `closureHom`, `quotientSection`, and the commutative diagram `quotientSection_comp_proj`
   ($s_a \circ \pi_a = \mathcal{C}_a$).

## Main declarations

- `HasSameSign`, `rayCurve`, `raySum`, `existsUnique_rayCurve_mem_openSimplex`,
  `lemma1_unique_coset_intersection_iff`.
- `implicitTime`, `closureMap`, `neutralElem`, `simplexMul`, `simplexInv`,
  `SimplexQuotient`, `closureHom`, `quotientSection`, `quotientSection_comp_proj`.

## Source correspondence

Read against `BG_QuotientMetrics.tex` (Section 2, lines 156–209):
- Lemma 1 (lines 160–180): `lemma1_unique_coset_intersection_iff`.
- Diagram at lines 187–189 (`s_a \circ \pi_a = \mathcal{C}_a`): `quotientSection`,
  `quotientSection_comp_proj`.
- Implicit equation \eqref{implicit eq} and closure map \eqref{def fa}: `implicitTime`,
  `closureMap`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Filter
open scoped Topology Manifold ContDiff

namespace Papers.arxiv_2206_03774

/-! ### 1. Lemma 1: Unique Coset Intersection Characterization -/

section LemmaOne

variable {ι : Type*}

/-- All coordinates of `a : ι → ℝ` share the same strict sign (`> 0` everywhere or `< 0`
everywhere). -/
def HasSameSign (a : ι → ℝ) : Prop :=
  (∀ i, 0 < a i) ∨ (∀ i, a i < 0)

lemma hasSameSign_def (a : ι → ℝ) :
    HasSameSign a ↔ (∀ i, 0 < a i) ∨ (∀ i, a i < 0) :=
  Iff.rfl

/-- Smooth coset parameterization $h_{x, a}(t) = x \oplus \mathrm{Exp}(ta)$. -/
noncomputable def rayCurve (x : PositiveOrthant ι) (a : ι → ℝ) (t : ℝ) : PositiveOrthant ι :=
  x * orthantExp (t • a)

@[simp]
lemma rayCurve_val (x : PositiveOrthant ι) (a : ι → ℝ) (t : ℝ) (i : ι) :
    (rayCurve x a t).1 i = x.1 i * Real.exp (t * a i) := by
  rw [rayCurve, PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply, smul_eq_mul]

@[simp]
lemma rayCurve_zero (x : PositiveOrthant ι) (a : ι → ℝ) :
    rayCurve x a 0 = x := by
  simp [rayCurve]

lemma rayCurve_injective (x : PositiveOrthant ι) {a : ι → ℝ} (ha : a ≠ 0) :
    Function.Injective (rayCurve x a) := by
  intro t₁ t₂ h
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hall
    exact ha (funext hall)
  have hcoord := congrArg (fun y : PositiveOrthant ι ↦ y.1 i) h
  simp only [rayCurve_val] at hcoord
  have hexp : Real.exp (t₁ * a i) = Real.exp (t₂ * a i) :=
    mul_left_cancel₀ (x.2 i).ne' hcoord
  exact mul_right_cancel₀ hi (Real.exp_injective hexp)

variable [Fintype ι]

/-- Sum along a coset ray: `t ↦ ∑ i, x_i * exp(t * a_i)`. -/
noncomputable def raySum (x : PositiveOrthant ι) (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, x.1 i * Real.exp (t * a i)

lemma raySum_def (x : PositiveOrthant ι) (a : ι → ℝ) (t : ℝ) :
    raySum x a t = ∑ i, x.1 i * Real.exp (t * a i) :=
  rfl

lemma raySum_continuous (x : PositiveOrthant ι) (a : ι → ℝ) :
    Continuous (raySum x a) := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))

lemma raySum_strictMono (x : PositiveOrthant ι) {a : ι → ℝ} [Nonempty ι]
    (hpos : ∀ i, 0 < a i) : StrictMono (raySum x a) := by
  intro t₁ t₂ ht
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ht (hpos i))) (x.2 i)

lemma raySum_strictAnti (x : PositiveOrthant ι) {a : ι → ℝ} [Nonempty ι]
    (hneg : ∀ i, a i < 0) : StrictAnti (raySum x a) := by
  intro t₁ t₂ ht
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right ht (hneg i))) (x.2 i)

private lemma raySum_tendsto_zero_atBot (x : PositiveOrthant ι) {a : ι → ℝ}
    (hpos : ∀ i, 0 < a i) : Tendsto (raySum x a) atBot (𝓝 0) := by
  have heq : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  rw [heq]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  simpa using tendsto_const_nhds.mul
    (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (hpos i)))

private lemma raySum_tendsto_atTop_atTop (x : PositiveOrthant ι) {a : ι → ℝ} [Nonempty ι]
    (hpos : ∀ i, 0 < a i) : Tendsto (raySum x a) atTop atTop := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀ : Tendsto (fun t ↦ x.1 i₀ * Real.exp (t * a i₀)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (hpos i₀))).const_mul_atTop (x.2 i₀)
  refine tendsto_atTop_mono (fun t ↦ Finset.single_le_sum (fun j _ ↦
    (mul_pos (x.2 j) (Real.exp_pos _)).le) (Finset.mem_univ i₀)) hi₀

private lemma raySum_tendsto_atTop_atBot (x : PositiveOrthant ι) {a : ι → ℝ} [Nonempty ι]
    (hneg : ∀ i, a i < 0) : Tendsto (raySum x a) atBot atTop := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmul : Tendsto (fun t : ℝ ↦ t * a i₀) atBot atTop :=
    tendsto_id.atBot_mul_const_of_neg (hneg i₀)
  have hi₀ : Tendsto (fun t ↦ x.1 i₀ * Real.exp (t * a i₀)) atBot atTop :=
    (Real.tendsto_exp_atTop.comp hmul).const_mul_atTop (x.2 i₀)
  refine tendsto_atTop_mono (fun t ↦ Finset.single_le_sum (fun j _ ↦
    (mul_pos (x.2 j) (Real.exp_pos _)).le) (Finset.mem_univ i₀)) hi₀

private lemma raySum_tendsto_zero_atTop (x : PositiveOrthant ι) {a : ι → ℝ}
    (hneg : ∀ i, a i < 0) : Tendsto (raySum x a) atTop (𝓝 0) := by
  have heq : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  rw [heq]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  simpa using tendsto_const_nhds.mul
    (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (hneg i)))

/-- Existence and uniqueness of the parameter `t : ℝ` such that `rayCurve x a t ∈ Δ_\iota^0`
whenever `HasSameSign a` and `[Nonempty ι]`. -/
theorem existsUnique_rayCurve_mem_openSimplex [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)
    (x : PositiveOrthant ι) :
    ∃! t : ℝ, (rayCurve x a t).1 ∈ Convexity.openSimplex ι := by
  have hcont := raySum_continuous x a
  have hex : ∃ t : ℝ, raySum x a t = 1 := by
    rcases ha with hpos | hneg
    · obtain ⟨t₁, ht₁⟩ := ((raySum_tendsto_zero_atBot x hpos).eventually
        (eventually_lt_nhds zero_lt_one)).exists
      obtain ⟨t₂, ht₂⟩ := ((raySum_tendsto_atTop_atTop x hpos).eventually
        (eventually_gt_atTop 1)).exists
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · obtain ⟨t, _, ht⟩ := (intermediate_value_Icc hlt.le hcont.continuousOn) ⟨ht₁.le, ht₂.le⟩
        exact ⟨t, ht⟩
      · linarith
      · have hle := (raySum_strictMono x hpos).monotone hgt.le
        linarith
    · obtain ⟨t₁, ht₁⟩ := ((raySum_tendsto_atTop_atBot x hneg).eventually
        (eventually_gt_atTop 1)).exists
      obtain ⟨t₂, ht₂⟩ := ((raySum_tendsto_zero_atTop x hneg).eventually
        (eventually_lt_nhds zero_lt_one)).exists
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · obtain ⟨t, _, ht⟩ := (intermediate_value_Icc' hlt.le hcont.continuousOn) ⟨ht₂.le, ht₁.le⟩
        exact ⟨t, ht⟩
      · linarith
      · have hge := (raySum_strictAnti x hneg).antitone hgt.le
        linarith
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ⟨fun i ↦ (rayCurve x a t).2 i, ht⟩, fun s hs ↦ ?_⟩
  have hsum_eq : raySum x a s = raySum x a t := by
    have hs' := (Convexity.mem_openSimplex_iff.mp hs).2
    simpa [raySum, rayCurve_val] using hs'.trans ht.symm
  rcases ha with hpos | hneg
  · exact (raySum_strictMono x hpos).injective hsum_eq
  · exact (raySum_strictAnti x hneg).injective hsum_eq

/-- **Lemma 1** (`BG_QuotientMetrics.tex`, lines 160–180): every coset $x H_a$ meets the open
simplex $\Delta_\iota^0$ in a unique point if and only if all coordinates of $a$ have the same
strict sign. -/
theorem lemma1_unique_coset_intersection_iff [Nonempty ι] (a : ι → ℝ) :
    (∀ x : PositiveOrthant ι,
        ∃! π : OpenSimplexCarrier ι, π.toPositiveOrthant / x ∈ subgroupH a) ↔
      HasSameSign a := by
  classical
  constructor
  · intro hall
    by_contra hnot
    have hnot' : ¬(∀ i, 0 < a i) ∧ ¬(∀ i, a i < 0) := by
      simpa [HasSameSign, not_or] using hnot
    by_cases hzero : ∃ j, a j = 0
    · obtain ⟨j, hj⟩ := hzero
      let x₀ : PositiveOrthant ι := ⟨fun _ ↦ 2, fun _ ↦ by norm_num⟩
      obtain ⟨π, hπmem, _⟩ := hall x₀
      obtain ⟨t, ht⟩ := (mem_subgroupH_iff a (π.toPositiveOrthant / x₀)).mp hπmem
      have hcoord : ∀ i, π.1 i = 2 * Real.exp (t * a i) := fun i ↦ by
        have hi := congrArg (fun y : PositiveOrthant ι ↦ y.1 i) ht
        rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
          OpenSimplexCarrier.toPositiveOrthant_val] at hi
        exact ((div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hi.symm).trans (by ring)
      have hjval : π.1 j = 2 := by
        rw [hcoord j, hj, mul_zero, Real.exp_zero, mul_one]
      have hle : π.1 j ≤ 1 := Convexity.apply_le_one_of_mem_openSimplex π.2 j
      linarith
    · have hpos_ex : ∃ j, 0 < a j := by
        by_contra! hle
        exact hnot'.2 fun i ↦ lt_of_le_of_ne (hle i) fun heq ↦ hzero ⟨i, heq⟩
      have hneg_ex : ∃ i, a i < 0 := by
        by_contra! hge
        exact hnot'.1 fun i ↦ lt_of_le_of_ne (hge i) fun heq ↦ hzero ⟨i, heq.symm⟩
      obtain ⟨i, hi⟩ := hneg_ex
      obtain ⟨j, hj⟩ := hpos_ex
      have hij : i ≠ j := by rintro rfl; linarith
      obtain ⟨π, hπmem, _⟩ := hall (1 : PositiveOrthant ι)
      obtain ⟨t, ht⟩ := (mem_subgroupH_iff a (π.toPositiveOrthant / 1)).mp hπmem
      have hcoord : ∀ k, π.1 k = Real.exp (t * a k) := fun k ↦ by
        have hk := congrArg (fun y : PositiveOrthant ι ↦ y.1 k) ht
        rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
          PositiveOrthant.one_val, div_one, OpenSimplexCarrier.toPositiveOrthant_val] at hk
        exact hk.symm
      have hsum : ∑ k : ι, π.1 k = 1 := (Convexity.mem_openSimplex_iff.mp π.2).2
      have hij_le : π.1 i + π.1 j ≤ ∑ k : ι, π.1 k := by
        have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
          ((Convexity.mem_openSimplex_iff.mp π.2).1 k).le
        simpa [Finset.sum_pair hij] using hs
      have hgt : 1 < π.1 i + π.1 j := by
        rw [hcoord i, hcoord j]
        rcases le_or_gt 0 t with ht0 | ht0
        · have hj1 : 1 ≤ Real.exp (t * a j) := Real.one_le_exp (mul_nonneg ht0 hj.le)
          have hi0 : 0 < Real.exp (t * a i) := Real.exp_pos _
          linarith
        · have hi1 : 1 < Real.exp (t * a i) :=
            Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg ht0 hi)
          have hj0 : 0 < Real.exp (t * a j) := Real.exp_pos _
          linarith
      linarith
  · intro ha x
    obtain ⟨t, ht, htuniq⟩ := existsUnique_rayCurve_mem_openSimplex ha x
    refine ⟨⟨(rayCurve x a t).1, ht⟩, ?_, ?_⟩
    · change OpenSimplexCarrier.toPositiveOrthant ⟨(rayCurve x a t).1, ht⟩ / x ∈ subgroupH a
      rw [mem_subgroupH_iff]
      refine ⟨t, ?_⟩
      ext i
      simp only [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
        OpenSimplexCarrier.toPositiveOrthant_val, rayCurve_val, mul_div_cancel_left₀ _ (x.2 i).ne']
    · rintro π hπ
      obtain ⟨s, hs⟩ := (mem_subgroupH_iff a (π.toPositiveOrthant / x)).mp hπ
      have hs_eq : π.toPositiveOrthant = rayCurve x a s := by
        ext i
        have hi := congrArg (fun y : PositiveOrthant ι ↦ y.1 i) hs
        rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val] at hi
        rw [rayCurve_val, hi, mul_div_cancel₀ _ (x.2 i).ne']
      have hs_mem : (rayCurve x a s).1 ∈ Convexity.openSimplex ι := by
        rw [← hs_eq]
        exact π.2
      have hst : s = t := htuniq s hs_mem
      ext i
      have hcoord := congrArg (fun y : PositiveOrthant ι ↦ y.1 i) hs_eq
      simpa [rayCurve_val, hst] using hcoord

end LemmaOne

/-! ### 2. Analytic Closure Map, Section Isomorphism, and Quotient Group Law -/

section ClosureAndQuotientGroup

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Implicit parameter $t_a(x) \in \mathbb{R}$ uniquely solving
$\sum_i x_i e^{a_i t} = 1$. -/
noncomputable def implicitTime (x : PositiveOrthant ι) : ℝ :=
  (existsUnique_rayCurve_mem_openSimplex ha x).choose

theorem implicitTime_spec (x : PositiveOrthant ι) :
    (rayCurve x a (implicitTime ha x)).1 ∈ Convexity.openSimplex ι :=
  (existsUnique_rayCurve_mem_openSimplex ha x).choose_spec.1

theorem implicitTime_eq_of_mem_openSimplex {x : PositiveOrthant ι} {t : ℝ}
    (ht : (rayCurve x a t).1 ∈ Convexity.openSimplex ι) :
    t = implicitTime ha x :=
  (existsUnique_rayCurve_mem_openSimplex ha x).choose_spec.2 t ht

/-- The unique intersection map $\mathcal{C}_a : \mathbb{R}^\iota_{>0} \to \Delta_\iota^0$,
$\mathcal{C}_a(x) = h_{x,a}(t_a(x))$. -/
noncomputable def closureMap (x : PositiveOrthant ι) : OpenSimplexCarrier ι :=
  ⟨(rayCurve x a (implicitTime ha x)).1, implicitTime_spec ha x⟩

@[simp]
lemma closureMap_val (x : PositiveOrthant ι) (i : ι) :
    (closureMap ha x).1 i = x.1 i * Real.exp (implicitTime ha x * a i) :=
  rfl

lemma closureMap_toPositiveOrthant (x : PositiveOrthant ι) :
    (closureMap ha x).toPositiveOrthant = rayCurve x a (implicitTime ha x) :=
  Subtype.ext rfl

@[simp]
lemma closureMap_of_mem_openSimplex (π : OpenSimplexCarrier ι) :
    closureMap ha π.toPositiveOrthant = π := by
  have h0 : (rayCurve π.toPositiveOrthant a 0).1 ∈ Convexity.openSimplex ι := by
    simp
  have ht : 0 = implicitTime ha π.toPositiveOrthant :=
    implicitTime_eq_of_mem_openSimplex ha h0
  ext i
  simp [← ht]

/-- Neutral element $e_a = \mathcal{C}_a(1)$ of $(\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def neutralElem : OpenSimplexCarrier ι :=
  closureMap ha 1

lemma neutralElem_def : neutralElem ha = closureMap ha 1 :=
  rfl

lemma neutralElem_val (i : ι) :
    (neutralElem ha).1 i = Real.exp (a i * implicitTime ha 1) := by
  simp [neutralElem_def, mul_comm]

theorem closureMap_eq_iff (x y : PositiveOrthant ι) :
    closureMap ha x = closureMap ha y ↔ x / y ∈ subgroupH a := by
  constructor
  · intro h
    rw [mem_subgroupH_iff]
    refine ⟨implicitTime ha y - implicitTime ha x, ?_⟩
    ext i
    have hi := congrArg (fun π : OpenSimplexCarrier ι ↦ π.1 i) h
    simp only [closureMap_val] at hi
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, sub_mul, Real.exp_sub,
      PositiveOrthant.div_val]
    have hexp_ne : Real.exp (implicitTime ha x * a i) ≠ 0 := (Real.exp_pos _).ne'
    have hy_ne : y.1 i ≠ 0 := (y.2 i).ne'
    field_simp [hexp_ne, hy_ne]
    rw [mul_comm (Real.exp (implicitTime ha y * a i)) (y.1 i), ← hi]
    ring
  · intro h
    obtain ⟨s, hs⟩ := (mem_subgroupH_iff a (x / y)).mp h
    have hx_eq : x = y * orthantExp (s • a) := by
      ext i
      have hi := congrArg (fun z : PositiveOrthant ι ↦ z.1 i) hs
      rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val] at hi
      rw [PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply, smul_eq_mul, hi,
        mul_div_cancel₀ _ (y.2 i).ne']
    have hcurve : rayCurve y a (s + implicitTime ha x) = rayCurve x a (implicitTime ha x) := by
      ext i
      simp only [rayCurve_val, hx_eq, PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply,
        smul_eq_mul, add_mul, Real.exp_add]
      ring
    have hmem : (rayCurve y a (s + implicitTime ha x)).1 ∈ Convexity.openSimplex ι := by
      rw [hcurve]
      exact implicitTime_spec ha x
    have htime : s + implicitTime ha x = implicitTime ha y :=
      implicitTime_eq_of_mem_openSimplex ha hmem
    ext i
    have hi := congrArg (fun z : PositiveOrthant ι ↦ z.1 i) hcurve
    simp only [rayCurve_val] at hi
    rw [closureMap_val, closureMap_val, ← htime]
    exact hi.symm

theorem closureMap_eq_iff_proj (x y : PositiveOrthant ι) :
    closureMap ha x = closureMap ha y ↔ quotientProj a x = quotientProj a y := by
  rw [closureMap_eq_iff, quotientProj_apply, quotientProj_apply, QuotientGroup.eq_iff_div_mem]

@[simp]
lemma closureMap_mul_closureMap_left (x y : PositiveOrthant ι) :
    closureMap ha ((closureMap ha x).toPositiveOrthant * y) = closureMap ha (x * y) := by
  rw [closureMap_eq_iff, mem_subgroupH_iff]
  refine ⟨implicitTime ha x, ?_⟩
  ext i
  simp only [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
    PositiveOrthant.mul_val, OpenSimplexCarrier.toPositiveOrthant_val, closureMap_val]
  have hx_ne : x.1 i ≠ 0 := (x.2 i).ne'
  have hy_ne : y.1 i ≠ 0 := (y.2 i).ne'
  field_simp [hx_ne, hy_ne]

@[simp]
lemma closureMap_mul_closureMap_right (x y : PositiveOrthant ι) :
    closureMap ha (x * (closureMap ha y).toPositiveOrthant) = closureMap ha (x * y) := by
  rw [mul_comm x _, mul_comm x y, closureMap_mul_closureMap_left]

@[simp]
lemma closureMap_inv_closureMap (x : PositiveOrthant ι) :
    closureMap ha ((closureMap ha x).toPositiveOrthant⁻¹) = closureMap ha (x⁻¹) := by
  rw [closureMap_eq_iff, mem_subgroupH_iff]
  refine ⟨-implicitTime ha x, ?_⟩
  ext i
  simp only [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
    PositiveOrthant.inv_val, OpenSimplexCarrier.toPositiveOrthant_val, closureMap_val,
    neg_mul, Real.exp_neg]
  have hx_ne : x.1 i ≠ 0 := (x.2 i).ne'
  have hexp_ne : Real.exp (implicitTime ha x * a i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hx_ne, hexp_ne]

/-- Quotient group operation $\lambda_1 \oplus_{\mathcal{C}_a} \lambda_2 =
\mathcal{C}_a(\lambda_1 \oplus \lambda_2)$ on `OpenSimplexCarrier ι`. -/
noncomputable def simplexMul (π₁ π₂ : OpenSimplexCarrier ι) : OpenSimplexCarrier ι :=
  closureMap ha (π₁.toPositiveOrthant * π₂.toPositiveOrthant)

/-- Quotient group inverse $\ominus_{\mathcal{C}_a} \lambda = \mathcal{C}_a(\lambda^{-1})$
on `OpenSimplexCarrier ι`. -/
noncomputable def simplexInv (π : OpenSimplexCarrier ι) : OpenSimplexCarrier ι :=
  closureMap ha (π.toPositiveOrthant⁻¹)

theorem closureMap_mul_hom (x y : PositiveOrthant ι) :
    closureMap ha (x * y) = simplexMul ha (closureMap ha x) (closureMap ha y) := by
  rw [simplexMul, closureMap_mul_closureMap_left, closureMap_mul_closureMap_right]

end ClosureAndQuotientGroup

/-- The open simplex equipped with the parametric Lie group structure induced by $H_a$. -/
@[ext]
structure SimplexQuotient {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : HasSameSign a) : Type _ where
  /-- Underlying point in the open probability simplex. -/
  toSimplex : OpenSimplexCarrier ι

section SimplexQuotientGroup

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

noncomputable instance instCommGroupSimplexQuotient : CommGroup (SimplexQuotient ha) where
  mul π₁ π₂ := ⟨simplexMul ha π₁.toSimplex π₂.toSimplex⟩
  mul_assoc π₁ π₂ π₃ := by
    ext i
    have h :
        simplexMul ha (simplexMul ha π₁.toSimplex π₂.toSimplex) π₃.toSimplex =
          simplexMul ha π₁.toSimplex (simplexMul ha π₂.toSimplex π₃.toSimplex) := by
      simp only [simplexMul, closureMap_mul_closureMap_left, closureMap_mul_closureMap_right,
        mul_assoc]
    exact congrArg (fun π : OpenSimplexCarrier ι ↦ π.1 i) h
  one := ⟨neutralElem ha⟩
  one_mul π := by
    ext i
    have h : simplexMul ha (neutralElem ha) π.toSimplex = π.toSimplex := by
      simp [simplexMul, neutralElem]
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) h
  mul_one π := by
    ext i
    have h : simplexMul ha π.toSimplex (neutralElem ha) = π.toSimplex := by
      simp [simplexMul, neutralElem]
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) h
  inv π := ⟨simplexInv ha π.toSimplex⟩
  inv_mul_cancel π := by
    ext i
    have h : simplexMul ha (simplexInv ha π.toSimplex) π.toSimplex = neutralElem ha := by
      simp [simplexMul, simplexInv, neutralElem]
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) h
  mul_comm π₁ π₂ := by
    ext i
    have h : simplexMul ha π₁.toSimplex π₂.toSimplex = simplexMul ha π₂.toSimplex π₁.toSimplex := by
      simp [simplexMul, mul_comm]
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) h

@[simp]
lemma SimplexQuotient.mul_toSimplex (π₁ π₂ : SimplexQuotient ha) :
    (π₁ * π₂).toSimplex = simplexMul ha π₁.toSimplex π₂.toSimplex :=
  rfl

@[simp]
lemma SimplexQuotient.one_toSimplex :
    (1 : SimplexQuotient ha).toSimplex = neutralElem ha :=
  rfl

@[simp]
lemma SimplexQuotient.inv_toSimplex (π : SimplexQuotient ha) :
    (π⁻¹).toSimplex = simplexInv ha π.toSimplex :=
  rfl

/-- Group homomorphism
$\mathcal{C}_a : \mathbb{R}^\iota_{>0} \to (\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def closureHom : PositiveOrthant ι →* SimplexQuotient ha where
  toFun x := ⟨closureMap ha x⟩
  map_one' := rfl
  map_mul' x y := by
    ext i
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) (closureMap_mul_hom ha x y)

/-- Group isomorphism $s_a : \mathbb{R}^\iota_{>0}/H_a \xrightarrow{\sim}
(\Delta_\iota^0, \oplus_{\mathcal{C}_a})$ (Diagram, lines 187–189). -/
noncomputable def quotientSection : AmbientQuotient ι a ≃* SimplexQuotient ha where
  toFun := QuotientGroup.lift (subgroupH a) (closureHom ha) fun x hx ↦ by
    ext i
    have heq : closureMap ha x = neutralElem ha := by
      rw [neutralElem, closureMap_eq_iff, div_one]
      exact hx
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i) heq
  invFun π := quotientProj a π.toSimplex.toPositiveOrthant
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      change quotientProj a (closureMap ha x).toPositiveOrthant = quotientProj a x
      exact (closureMap_eq_iff_proj ha _ x).mp (closureMap_of_mem_openSimplex ha _)
  right_inv π := by
    ext i
    exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i)
      (closureMap_of_mem_openSimplex ha π.toSimplex)
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with
    | H x =>
      induction q₂ using QuotientGroup.induction_on with
      | H y =>
        change closureHom ha (x * y) = closureHom ha x * closureHom ha y
        exact map_mul (closureHom ha) x y

/-- Commutative diagram (lines 187–189): $s_a \circ \pi_a = \mathcal{C}_a$. -/
theorem quotientSection_comp_proj (x : PositiveOrthant ι) :
    quotientSection ha (quotientProj a x) = closureHom ha x :=
  rfl

end SimplexQuotientGroup

end Papers.arxiv_2206_03774
