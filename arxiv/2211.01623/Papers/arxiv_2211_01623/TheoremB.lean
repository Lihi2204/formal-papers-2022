module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, I. Akbarbaglu, M. Asadipour,
   "Convex-Cyclic Weighted Translations On Locally Compact Groups", arXiv:2211.01623,
   https://arxiv.org/abs/2211.01623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Papers.arxiv_2211_01623.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2211_01623.Criteria

/-!
# Theorem B and the Unit-Weight Obstruction for Weighted Translations

This module formalizes Theorem B and its unit-weight remark from M. R. Azimi, I. Akbarbaglu,
and M. Asadipour, *Convex-Cyclic Weighted Translations On Locally Compact Groups*
(`arXiv:2211.01623`), in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2211_01623.theoremB_unguarded_empty_trivial`,
  `Papers.arxiv_2211_01623.theoremB_unguarded_empty_trivial_one`: explicit guard showing that
  without `0 < ϑ (E n)` and `ϑ (K \ E n) → 0`, setting `E _ := ∅` makes
  `(eLpNorm ((∅ : Set G).indicator _) ∞ ϑ).toReal⁻¹ = 0` unconditionally by totalized
  division by zero.
- `Papers.arxiv_2211_01623.theoremB`,
  `Papers.arxiv_2211_01623.theoremB_inv_tendsto_zero`: Theorem B, showing that if
  $g \in \mathfrak{AP}(G)$, $w \in \Psi(G)$, $T_{g, w}$ is convex-cyclic on
  $L^p(G, \vartheta)$ ($1 \le p < \infty$), and $\sigma_p(T_{g, w}^*) = \emptyset$, then for
  every compact $K \subseteq G$ with $\vartheta(K) > 0$, there exist a positive integer
  $N_0 \ge 1$, measurable sets $E_n \subseteq K$ with $\vartheta(E_n) > 0$ and
  $\vartheta(K \setminus E_n) \to 0$, and coefficients $a_n \in [0, 1]$ with
  $\sum_{n=0}^\infty a_n = 1$ such that the $L^\infty$ norm of the restricted forward cocycle sum
  diverges to $\infty$ (and its reciprocal converges to $0$).
- `Papers.arxiv_2211_01623.not_isConvexCyclic_translation`,
  `Papers.arxiv_2211_01623.not_isConvexCyclic_translation_of_exists_measure`: the unweighted
  translation operator $T_{g, 1}$ is never convex-cyclic on any nontrivial $L^p(G, \vartheta)$.
- `Papers.arxiv_2211_01623.one_mem_dualPointSpectrum_translation_L1`,
  `Papers.arxiv_2211_01623.not_empty_dualPointSpectrum_translation_L1`: at $p = 1$ and $w = 1$,
  the Haar integral functional witnesses $1 \in \sigma_p(T_{g, 1}^*)$.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 446--556):

- Theorem 2.3 (Theorem B, `main.tex:446-461`): `theoremB`, `theoremB_inv_tendsto_zero` (with
  unguarded totalized-zero diagnostic `theoremB_unguarded_empty_trivial`).
- Remark 2.4 following Theorem 2.3 ($w = 1$, `main.tex:552-556`): `not_isConvexCyclic_translation`,
  `not_isConvexCyclic_translation_of_exists_measure`,
  `one_mem_dualPointSpectrum_translation_L1`, `not_empty_dualPointSpectrum_translation_L1`.

## Formalization Notes

- **Non-degeneracy guards and reciprocal formulation (`main.tex:446-461`)**: `theoremB` and
  `theoremB_inv_tendsto_zero` explicitly include `1 ≤ N₀` (matching `main.tex:465`),
  `0 < ϑ (E n)`, and `ϑ (K \ E n) → 0` in the existential conclusion, avoiding Lean's totalized
  `(0 : ℝ)⁻¹ = 0` vacuity when $E_n = \emptyset$ (`theoremB_unguarded_empty_trivial`), and prove
  both `liminf = ∞` and `toReal⁻¹ → 0` via $E_n = K$ and a sparse geometric series.
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Unguarded Totalized-Zero Diagnostic -/

section UnguardedEmptyTriviality

/-- Without guarding `0 < ϑ (E n)` (or `ϑ (K \ E n) → 0`), choosing `E _ := ∅` makes
`eLpNorm ((∅ : Set G).indicator _) ∞ ϑ = 0` and `(eLpNorm ...).toReal⁻¹ = 0` unconditionally
for every group element `g`, weight `w`, shift `N₀`, and coefficient sequence `a`. -/
theorem theoremB_unguarded_empty_trivial {G : Type*} [Group G] [MeasurableSpace G]
    (ϑ : Measure G) (g : G) (w : PsiWeight G ϑ) (N₀ : ℕ) (a : ℕ → ℝ) :
    (∀ n : ℕ, eLpNorm ((∅ : Set G).indicator
      (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x)) ∞ ϑ =
        0) ∧
    (∀ n : ℕ, (eLpNorm ((∅ : Set G).indicator
      (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x))
        ∞ ϑ).toReal⁻¹ = 0) ∧
    Tendsto (fun n : ℕ ↦ (eLpNorm ((∅ : Set G).indicator
      (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x))
        ∞ ϑ).toReal⁻¹) atTop (nhds 0) := by
  have heq : ∀ n : ℕ, eLpNorm ((∅ : Set G).indicator
      (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x)) ∞ ϑ =
        0 := by
    intro n
    rw [Set.indicator_empty]
    exact eLpNorm_zero
  refine ⟨heq, fun n ↦ by simp, ?_⟩
  simp_rw [heq, ENNReal.toReal_zero, inv_zero]
  exact tendsto_const_nhds

/-- Specialization of `theoremB_unguarded_empty_trivial` to the unit weight `w = 1`. -/
theorem theoremB_unguarded_empty_trivial_one {G : Type*} [Group G] [MeasurableSpace G]
    (ϑ : Measure G) (g : G) (N₀ : ℕ) (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (eLpNorm ((∅ : Set G).indicator
      (fun x : G ↦ ∑ j ∈ Finset.range (n + 1),
        a j * forwardProduct g (PsiWeight.one G ϑ) (N₀ + j) x)) ∞ ϑ).toReal⁻¹)
      atTop (nhds 0) :=
  (theoremB_unguarded_empty_trivial ϑ g (PsiWeight.one G ϑ) N₀ a).2.2

end UnguardedEmptyTriviality

/-! ### 2. Helpers for Theorem B -/

section ForwardProductGrowth

private lemma coeFn_sum_Lp {G : Type*} [MeasurableSpace G] (ϑ : Measure G)
    (p : ℝ≥0∞) (s : Finset ℕ) (u : ℕ → Lp ℂ p ϑ) :
    ((∑ j ∈ s, u j : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ] fun x ↦ ∑ j ∈ s, (u j : G → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℂ p ϑ).trans (Eventually.of_forall fun _ ↦ rfl)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma ae_eq_sum_finset {G : Type*} [MeasurableSpace G] (ϑ : Measure G)
    (s : Finset ℕ) {v w : ℕ → G → ℂ} (hvw : ∀ j ∈ s, v j =ᵐ[ϑ] w j) :
    (fun x ↦ ∑ j ∈ s, v j x) =ᵐ[ϑ] fun x ↦ ∑ j ∈ s, w j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall fun _ ↦ rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' := hvw a (Finset.mem_insert_self a s)
    have ih' := ih fun j hj ↦ hvw j (Finset.mem_insert_of_mem hj)
    filter_upwards [ha', ih'] with x hax hsx
    rw [hax, hsx]

private lemma evalRealPoly_X_pow_mul_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) (N₀' : ℕ) (Q : ℝ[X]) (h : X) :
    Dynamics.evalRealPoly (Polynomial.X ^ N₀' * Q) T h =
      ∑ j ∈ Q.support, (Q.coeff j : ℂ) • (T ^ (N₀' + j)) h := by
  rw [Dynamics.evalRealPoly_mul]
  change (Dynamics.evalRealPoly (Polynomial.X ^ N₀') T) (Dynamics.evalRealPoly Q T h) = _
  rw [Dynamics.evalRealPoly_X_pow, Dynamics.evalRealPoly_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Complex.coe_algebraMap, pow_add]
  rfl

private lemma exists_forwardProduct_eLpNorm_gt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : G} (w : PsiWeight G ϑ)
    (hcc : Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w))
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ p ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ p g w) :
          StrongDual ℂ (Lp ℂ p ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ p ϑ))))
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < ϑ K)
    {N₀ : ℕ} (hdisj : ∀ m : ℕ, N₀ ≤ m → Disjoint K ((fun x : G ↦ x * (g ^ m)⁻¹) '' K))
    (M : ℝ) {N₀' : ℕ} (hN₀' : N₀ ≤ N₀') :
    ∃ m : ℕ, N₀' ≤ m ∧ ENNReal.ofReal M < eLpNorm (K.indicator (forwardProduct g w m)) ∞ ϑ := by
  by_contra! hle
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hle' : ∀ m : ℕ, N₀' ≤ m →
      eLpNorm (K.indicator (forwardProduct g w m)) ∞ ϑ ≤ ENNReal.ofReal M' := fun m hm ↦
    (hle m hm).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
  let T := weightedTranslation ϑ p g w
  let χ_K : Lp ℂ p ϑ :=
    indicatorConstLp p hK.isClosed.measurableSet hK.measure_lt_top.ne (1 : ℂ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < 1 / p.toReal := one_div_pos.mpr (ENNReal.toReal_pos hp0 hp)
  have hχ_norm : ‖χ_K‖ = ϑ.real K ^ (1 / p.toReal) := by
    dsimp [χ_K]
    rw [norm_indicatorConstLp hp0 hp, norm_one, one_mul]
  have hχ_pos : 0 < ‖χ_K‖ := by
    rw [hχ_norm]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hK_pos.ne' hK.measure_lt_top.ne) _
  let δ : ℝ := ‖χ_K‖ / (M' + 2)
  have hδ_pos : 0 < δ := by positivity
  have hdense := dense_convexCyclicVectors_of_empty_dual_pointSpectrum hcc hspec
  obtain ⟨h, hh_ball, hh_cc⟩ := hdense.inter_open_nonempty (Metric.ball χ_K δ)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ_pos)
  have hh_dist : ‖h - χ_K‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hh_ball
  obtain ⟨Q, hQ_conv, hQ_dist⟩ :=
    exists_convexPolynomial_shifted_norm_sub_lt hh_cc N₀' χ_K hδ_pos
  let f : Lp ℂ p ϑ := Dynamics.evalRealPoly (Polynomial.X ^ N₀' * Q) T h
  have hf_exp : f = ∑ j ∈ Q.support, (Q.coeff j : ℂ) • (T ^ (N₀' + j)) h :=
    evalRealPoly_X_pow_mul_apply T N₀' Q h
  have hf_ae : (f : G → ℂ) =ᵐ[ϑ] fun x ↦ ∑ j ∈ Q.support, (Q.coeff j : ℂ) *
      ((forwardProduct g w (N₀' + j) x : ℂ) *
        diracConv (h : G → ℂ) (g ^ (N₀' + j)) x) := by
    rw [hf_exp]
    refine (coeFn_sum_Lp ϑ p Q.support fun j ↦ (Q.coeff j : ℂ) • (T ^ (N₀' + j)) h).trans ?_
    refine ae_eq_sum_finset ϑ Q.support fun j _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (Q.coeff j : ℂ) ((T ^ (N₀' + j)) h),
      weightedTranslation_pow_ae_eq ϑ p g w (N₀' + j) h] with x hsmul hpow
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    change (Q.coeff j : ℂ) * (((T ^ (N₀' + j)) h : Lp ℂ p ϑ) : G → ℂ) x = _
    rw [hpow]
  have hf_ind_ae : K.indicator (f : G → ℂ) =ᵐ[ϑ] fun x ↦ ∑ j ∈ Q.support,
      K.indicator (fun y ↦ (Q.coeff j : ℂ) *
        ((forwardProduct g w (N₀' + j) y : ℂ) *
          diracConv (h : G → ℂ) (g ^ (N₀' + j)) y)) x := by
    filter_upwards [hf_ae] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK, hx]
    · simp [hxK]
  have hterm_lt : ∀ j ∈ Q.support,
      eLpNorm (K.indicator (fun x ↦ (h : G → ℂ) (x * (g ^ (N₀' + j))⁻¹))) p ϑ <
        ENNReal.ofReal δ := by
    intro j _
    let m := N₀' + j
    have hm_ge : N₀ ≤ m := hN₀'.trans (Nat.le_add_right N₀' j)
    let mp := MeasureTheory.measurePreserving_mul_right ϑ (g ^ m)⁻¹
    have hcomp_sub : (fun x : G ↦ ((h - χ_K : Lp ℂ p ϑ) : G → ℂ) (x * (g ^ m)⁻¹)) =ᵐ[ϑ]
        fun x ↦ (h : G → ℂ) (x * (g ^ m)⁻¹) - (χ_K : G → ℂ) (x * (g ^ m)⁻¹) := by
      have := mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub h χ_K)
      filter_upwards [this] with x hx
      simpa [Function.comp_apply, Pi.sub_apply] using hx
    have hcomp_chi : (fun x : G ↦ (χ_K : G → ℂ) (x * (g ^ m)⁻¹)) =ᵐ[ϑ]
        fun x ↦ K.indicator (fun _ : G ↦ (1 : ℂ)) (x * (g ^ m)⁻¹) := by
      have := mp.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := p)
        (hs := hK.isClosed.measurableSet) (hμs := hK.measure_lt_top.ne) (c := (1 : ℂ)))
      filter_upwards [this] with x hx
      simpa [Function.comp_apply, χ_K] using hx
    have hind_eq : K.indicator (fun x ↦ (h : G → ℂ) (x * (g ^ m)⁻¹)) =ᵐ[ϑ]
        K.indicator (fun x ↦ ((h - χ_K : Lp ℂ p ϑ) : G → ℂ) (x * (g ^ m)⁻¹)) := by
      filter_upwards [hcomp_sub, hcomp_chi] with x hsub hchi
      by_cases hxK : x ∈ K
      · have hx_not : x * (g ^ m)⁻¹ ∉ K :=
          Set.disjoint_right.mp (hdisj m hm_ge) ⟨x, hxK, rfl⟩
        rw [Set.indicator_of_mem hxK, Set.indicator_of_mem hxK, hsub, hchi,
          Set.indicator_of_notMem hx_not, sub_zero]
      · simp [hxK]
    have hm_aesm : AEStronglyMeasurable
        (K.indicator (fun x ↦ (h : G → ℂ) (x * (g ^ m)⁻¹))) ϑ :=
      ((Lp.aestronglyMeasurable h).comp_measurePreserving mp).indicator
        hK.isClosed.measurableSet
    have hle_v : eLpNorm (K.indicator (fun x ↦ (h : G → ℂ) (x * (g ^ m)⁻¹))) p ϑ ≤
        eLpNorm (fun x ↦ ((h - χ_K : Lp ℂ p ϑ) : G → ℂ) (x * (g ^ m)⁻¹)) p ϑ := by
      refine eLpNorm_mono_ae hm_aesm ?_
      filter_upwards [hind_eq] with x hx
      rw [hx]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_notMem hxK, norm_zero]
        exact norm_nonneg _
    have hcomp_norm : eLpNorm (fun x ↦ ((h - χ_K : Lp ℂ p ϑ) : G → ℂ) (x * (g ^ m)⁻¹)) p ϑ =
        ENNReal.ofReal ‖h - χ_K‖ := by
      change eLpNorm (((h - χ_K : Lp ℂ p ϑ) : G → ℂ) ∘ (fun x : G ↦ x * (g ^ m)⁻¹)) p ϑ = _
      rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (h - χ_K)) mp, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp (h - χ_K)).eLpNorm_ne_top]
    exact hle_v.trans_lt (hcomp_norm.symm ▸ (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hh_dist)
  have hf_ind_le : eLpNorm (K.indicator (f : G → ℂ)) p ϑ ≤ ENNReal.ofReal (M' * δ) := by
    rw [eLpNorm_congr_ae hf_ind_ae]
    have hsum_le : eLpNorm (fun x ↦ ∑ j ∈ Q.support, K.indicator (fun y ↦ (Q.coeff j : ℂ) *
          ((forwardProduct g w (N₀' + j) y : ℂ) *
            diracConv (h : G → ℂ) (g ^ (N₀' + j)) y)) x) p ϑ ≤
        ∑ j ∈ Q.support, eLpNorm (K.indicator (fun y ↦ (Q.coeff j : ℂ) *
          ((forwardProduct g w (N₀' + j) y : ℂ) *
            diracConv (h : G → ℂ) (g ^ (N₀' + j)) y))) p ϑ := by
      let F : ℕ → G → ℂ := fun j y ↦ K.indicator (fun z ↦ (Q.coeff j : ℂ) *
        ((forwardProduct g w (N₀' + j) z : ℂ) *
          diracConv (h : G → ℂ) (g ^ (N₀' + j)) z)) y
      have hfn_sum : (fun x ↦ ∑ j ∈ Q.support, F j x) = ∑ j ∈ Q.support, F j := by
        ext x
        simp [Finset.sum_apply]
      change eLpNorm (fun x ↦ ∑ j ∈ Q.support, F j x) p ϑ ≤
        ∑ j ∈ Q.support, eLpNorm (F j) p ϑ
      rw [hfn_sum]
      exact eLpNorm_sum_le (Fact.out : 1 ≤ p)
    have hterm_le : ∀ j ∈ Q.support,
        eLpNorm (K.indicator (fun y ↦ (Q.coeff j : ℂ) *
          ((forwardProduct g w (N₀' + j) y : ℂ) *
            diracConv (h : G → ℂ) (g ^ (N₀' + j)) y))) p ϑ ≤
          ENNReal.ofReal (Q.coeff j) * ENNReal.ofReal (M' * δ) := by
      intro j hj
      have hfn_eq : K.indicator (fun y ↦ (Q.coeff j : ℂ) *
            ((forwardProduct g w (N₀' + j) y : ℂ) *
              diracConv (h : G → ℂ) (g ^ (N₀' + j)) y)) =
          (Q.coeff j : ℝ) • (K.indicator (forwardProduct g w (N₀' + j)) •
            K.indicator (fun y ↦ (h : G → ℂ) (y * (g ^ (N₀' + j))⁻¹))) := by
        ext y
        by_cases hyK : y ∈ K
        · simp [hyK, diracConv_apply, Complex.real_smul]
        · simp [hyK]
      rw [hfn_eq, eLpNorm_const_smul]
      have hcw_nn : 0 ≤ Q.coeff j := hQ_conv.coeff_nonneg j
      have hcw_enorm : ‖Q.coeff j‖ₑ = ENNReal.ofReal (Q.coeff j) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hcw_nn]
      have hprod_le : eLpNorm (K.indicator (forwardProduct g w (N₀' + j)) •
            K.indicator (fun y ↦ (h : G → ℂ) (y * (g ^ (N₀' + j))⁻¹))) p ϑ ≤
          ENNReal.ofReal M' * ENNReal.ofReal δ := by
        have hsmul := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p
          ((aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable (N₀' + j)).indicator
            hK.isClosed.measurableSet)
          (f := K.indicator (fun y ↦ (h : G → ℂ) (y * (g ^ (N₀' + j))⁻¹)))
        refine hsmul.trans (mul_le_mul' (hle' (N₀' + j) (Nat.le_add_right N₀' j)) ?_)
        exact (hterm_lt j hj).le
      rw [hcw_enorm, ENNReal.ofReal_mul hM'_nn]
      exact mul_le_mul_of_nonneg_left hprod_le bot_le
    refine hsum_le.trans ((Finset.sum_le_sum hterm_le).trans ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hQ_conv.coeff_nonneg j)]
    have hsum_coeff : ∑ j ∈ Q.support, Q.coeff j = 1 := by
      have h1 := hQ_conv.eval_one
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at h1
      simpa only [one_pow, mul_one] using h1
    rw [hsum_coeff, ENNReal.ofReal_one, one_mul]
  have hχ_ind_ae : (χ_K : G → ℂ) =ᵐ[ϑ] K.indicator (χ_K : G → ℂ) := by
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hK.isClosed.measurableSet)
      (hμs := hK.measure_lt_top.ne) (c := (1 : ℂ))] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx, Set.indicator_of_notMem hxK]
  have hχ_split : K.indicator (χ_K : G → ℂ) =ᵐ[ϑ]
      K.indicator (f : G → ℂ) + K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ) := by
    filter_upwards [Lp.coeFn_sub χ_K f] with x hsub
    by_cases hxK : x ∈ K
    · rw [Pi.add_apply, Set.indicator_of_mem hxK, Set.indicator_of_mem hxK,
        Set.indicator_of_mem hxK, hsub, Pi.sub_apply, add_sub_cancel]
    · simp [hxK]
  have hχ_eLp : eLpNorm (K.indicator (χ_K : G → ℂ)) p ϑ = ENNReal.ofReal ‖χ_K‖ := by
    rw [← eLpNorm_congr_ae hχ_ind_ae, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp χ_K).eLpNorm_ne_top]
  have hsub_lt : eLpNorm (K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) p ϑ < ENNReal.ofReal δ := by
    have hm_ind : AEStronglyMeasurable (K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) ϑ :=
      (Lp.aestronglyMeasurable (χ_K - f)).indicator hK.isClosed.measurableSet
    have hle_sub : eLpNorm (K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) p ϑ ≤
        ENNReal.ofReal ‖f - χ_K‖ := by
      have hmono : eLpNorm (K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) p ϑ ≤
          eLpNorm ((χ_K - f : Lp ℂ p ϑ) : G → ℂ) p ϑ :=
        eLpNorm_mono_ae hm_ind (Eventually.of_forall fun x ↦ by
          by_cases hxK : x ∈ K
          · rw [Set.indicator_of_mem hxK]
          · rw [Set.indicator_of_notMem hxK, norm_zero]
            exact norm_nonneg _)
      refine hmono.trans ?_
      rw [← ENNReal.ofReal_toReal (Lp.memLp (χ_K - f)).eLpNorm_ne_top, ← Lp.norm_def,
        norm_sub_rev]
    exact hle_sub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hQ_dist)
  have hcontr : ENNReal.ofReal ‖χ_K‖ < ENNReal.ofReal ((M' + 1) * δ) := by
    calc
      ENNReal.ofReal ‖χ_K‖ = eLpNorm (K.indicator (χ_K : G → ℂ)) p ϑ := hχ_eLp.symm
      _ = eLpNorm (K.indicator (f : G → ℂ) + K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) p ϑ :=
        eLpNorm_congr_ae hχ_split
      _ ≤ eLpNorm (K.indicator (f : G → ℂ)) p ϑ +
            eLpNorm (K.indicator ((χ_K - f : Lp ℂ p ϑ) : G → ℂ)) p ϑ :=
        eLpNorm_add_le Fact.out
      _ < ENNReal.ofReal (M' * δ) + ENNReal.ofReal δ :=
        ENNReal.add_lt_add_of_le_of_lt (hf_ind_le.trans_lt ENNReal.ofReal_lt_top).ne
          hf_ind_le hsub_lt
      _ = ENNReal.ofReal ((M' + 1) * δ) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hM'_nn hδ_pos.le) hδ_pos.le, add_mul, one_mul]
  have hreal_lt : ‖χ_K‖ < (M' + 1) * δ :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hcontr
  have hbound : (M' + 1) * δ < ‖χ_K‖ := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma exists_strictMono_forwardProduct_growth {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : G} (w : PsiWeight G ϑ)
    (hcc : Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w))
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ p ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ p g w) :
          StrongDual ℂ (Lp ℂ p ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ p ϑ))))
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < ϑ K)
    {N₀ : ℕ} (hdisj : ∀ m : ℕ, N₀ ≤ m → Disjoint K ((fun x : G ↦ x * (g ^ m)⁻¹) '' K)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ N₀ ≤ m 0 ∧
      ∀ k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) <
        eLpNorm (K.indicator (forwardProduct g w (m k))) ∞ ϑ := by
  classical
  have hstep : ∀ (k N₀' : ℕ), N₀ ≤ N₀' →
      ∃ m : ℕ, N₀' ≤ m ∧ ENNReal.ofReal ((4 : ℝ) ^ k) <
        eLpNorm (K.indicator (forwardProduct g w m)) ∞ ϑ := fun k N₀' hN₀' ↦
    exists_forwardProduct_eLpNorm_gt ϑ p hp w hcc hspec hK hK_pos hdisj ((4 : ℝ) ^ k) hN₀'
  let seq : ℕ → {m : ℕ // N₀ ≤ m} :=
    Nat.rec
      (let m₀ := Classical.choose (hstep 0 N₀ le_rfl)
      ⟨m₀, (Classical.choose_spec (hstep 0 N₀ le_rfl)).1⟩)
      (fun k prev ↦
        let hk := hstep (k + 1) (prev.1 + 1) (prev.2.trans (Nat.le_succ prev.1))
        ⟨Classical.choose hk,
          prev.2.trans ((Nat.le_succ prev.1).trans (Classical.choose_spec hk).1)⟩)
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  refine ⟨m, strictMono_nat_of_lt_succ fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hspec_k := Classical.choose_spec
      (hstep (k + 1) ((seq k).1 + 1) ((seq k).2.trans (Nat.le_succ (seq k).1)))
    exact Nat.lt_of_succ_le hspec_k.1
  · exact (seq 0).2
  · cases k with
    | zero => exact (Classical.choose_spec (hstep 0 N₀ le_rfl)).2
    | succ k =>
      exact (Classical.choose_spec
        (hstep (k + 1) ((seq k).1 + 1) ((seq k).2.trans (Nat.le_succ (seq k).1)))).2

private lemma hasSum_sparseGeom {f : ℕ → ℕ} (hf_mono : StrictMono f) (a : ℕ → ℝ)
    (ha_val : ∀ k : ℕ, a (f k) = (1 / 2 : ℝ) ^ (k + 1))
    (ha_zero : ∀ j : ℕ, (¬ ∃ k : ℕ, f k = j) → a j = 0) :
    (∀ j : ℕ, a j ∈ Set.Icc (0 : ℝ) 1) ∧ HasSum a 1 := by
  have ha_mem : ∀ j : ℕ, a j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hj : ∃ k : ℕ, f k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [ha_val k]
      exact ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
    · rw [ha_zero j hj]
      exact ⟨le_rfl, zero_le_one⟩
  have ha_sum : HasSum a 1 := by
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
      have h0 := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (1 / 2 : ℝ)
      have hsum : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
      rw [hsum] at h0
      refine h0.congr_fun fun k ↦ ?_
      rw [pow_succ']
    have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a j) atTop (nhds 1) := by
      have hgeom_t := (hasSum_iff_tendsto_nat_of_nonneg
        (fun k ↦ by positivity) 1).mp hgeom
      rw [Metric.tendsto_atTop] at hgeom_t ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hgeom_t (ε / 2) (half_pos hε)
      refine ⟨max K (f K + 1), fun N hN ↦ ?_⟩
      have hNK : K ≤ N := (le_max_left K (f K + 1)).trans hN
      have hNf : f K + 1 ≤ N := (le_max_right K (f K + 1)).trans hN
      have hlow : ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (k + 1) ≤
          ∑ j ∈ Finset.range N, a j := by
        have hsub : (Finset.range (K + 1)).image f ⊆ Finset.range N := by
          intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          rw [Finset.mem_range] at hk ⊢
          have hle : f k ≤ f K := hf_mono.monotone (Nat.lt_succ_iff.mp hk)
          omega
        have hsum_eq : ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (k + 1) =
            ∑ j ∈ (Finset.range (K + 1)).image f, a j := by
          rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf_mono.injective h)]
          exact Finset.sum_congr rfl fun k _ ↦ (ha_val k).symm
        rw [hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (ha_mem j).1
      have hup : ∑ j ∈ Finset.range N, a j ≤
          ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
        classical
        let S : Finset ℕ := (Finset.range N).filter (fun j ↦ ∃ k : ℕ, f k = j)
        have hS_sub : S ⊆ (Finset.range N).image f := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjN, k, hfk⟩ := hj
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_range.mpr ?_, hfk⟩
          have hk_le : k ≤ f k := hf_mono.id_le k
          omega
        have ha_zero' : ∀ j ∈ Finset.range N, j ∉ S → a j = 0 := by
          intro j hj hjS
          rw [Finset.mem_filter, not_and] at hjS
          exact ha_zero j (hjS hj)
        calc
          ∑ j ∈ Finset.range N, a j = ∑ j ∈ S, a j :=
            (Finset.sum_subset (Finset.filter_subset _ _) ha_zero').symm
          _ ≤ ∑ j ∈ (Finset.range N).image f, a j :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦ (ha_mem j).1
          _ = ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf_mono.injective h)]
            exact Finset.sum_congr rfl fun k _ ↦ ha_val k
      have h1 := hK K le_rfl
      have h2 := hK N hNK
      rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
      have hle_sum : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) ≤
          ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun k _ _ ↦ by positivity
      constructor <;> linarith
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (ha_mem j).1) 1).mpr hsum_tendsto
  exact ⟨ha_mem, ha_sum⟩

end ForwardProductGrowth

/-! ### 3. Theorem B -/

section TheoremBMain

private lemma theoremB_core {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : G} (hg : g ∈ aperiodicElements G) (w : PsiWeight G ϑ)
    (hcc : Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w))
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ p ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ p g w) :
          StrongDual ℂ (Lp ℂ p ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ p ϑ))))
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < ϑ K) :
    ∃ (N₀ : ℕ) (E : ℕ → Set G) (a : ℕ → ℝ),
      1 ≤ N₀ ∧
      (∀ n : ℕ, E n ⊆ K ∧ MeasurableSet (E n) ∧ 0 < ϑ (E n)) ∧
      Tendsto (fun n : ℕ ↦ ϑ (K \ E n)) atTop (nhds 0) ∧
      (∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) ∧
      HasSum a 1 ∧
      Filter.liminf (fun n : ℕ ↦ eLpNorm ((E n).indicator
        (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x)) ∞ ϑ)
        Filter.atTop = ∞ ∧
      Tendsto (fun n : ℕ ↦ (eLpNorm ((E n).indicator
        (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x))
          ∞ ϑ).toReal⁻¹) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨N₁, hN₁⟩ := aperiodic_compact_disjoint_pow (mem_aperiodicElements_iff.mp hg) hK
  let N₀ : ℕ := N₁ + 1
  have hdisj : ∀ m : ℕ, N₀ ≤ m → Disjoint K ((fun x : G ↦ x * (g ^ m)⁻¹) '' K) :=
    fun m hm ↦ (hN₁ m (Nat.succ_le_iff.mp hm)).2
  obtain ⟨m, hm_mono, hm0, hm_grow⟩ :=
    exists_strictMono_forwardProduct_growth ϑ p hp w hcc hspec hK hK_pos hdisj
  let f : ℕ → ℕ := fun k ↦ m k - N₀
  have hf_mono : StrictMono f := by
    intro k₁ k₂ hk
    have h1 : N₀ ≤ m k₁ := hm0.trans (hm_mono.monotone (Nat.zero_le k₁))
    have h2 : m k₁ < m k₂ := hm_mono hk
    dsimp [f]
    omega
  let a : ℕ → ℝ := fun j ↦
    if hj : ∃ k : ℕ, f k = j then (1 / 2 : ℝ) ^ (Nat.find hj + 1) else 0
  have ha_val : ∀ k : ℕ, a (f k) = (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    dsimp [a]
    split_ifs with hk
    · rw [hf_mono.injective (Nat.find_spec hk)]
    · exact absurd ⟨k, rfl⟩ hk
  have ha_zero : ∀ j : ℕ, (¬ ∃ k : ℕ, f k = j) → a j = 0 := by
    intro j hj
    dsimp [a]
    split_ifs
    rfl
  obtain ⟨ha_mem, ha_sum⟩ := hasSum_sparseGeom hf_mono a ha_val ha_zero
  let E : ℕ → Set G := fun _ ↦ K
  let u : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm ((E n).indicator
    (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x)) ∞ ϑ
  have hu_tendsto : Tendsto u atTop (nhds ∞) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (M : ℝ) < (1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k := by
      have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) atTop atTop := by
        have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ k) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num)
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
        refine h2.congr fun k ↦ ?_
        have h4 : (1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * 4) ^ k := by
          rw [pow_succ', mul_assoc, ← mul_pow]
        have h2eq : (1 / 2 : ℝ) * 4 = 2 := by norm_num
        rw [h4, h2eq]
      exact (hlim.eventually (eventually_gt_atTop (M : ℝ))).exists
    rw [eventually_atTop]
    refine ⟨m k - N₀, fun n hn ↦ ?_⟩
    have hj₀ : m k - N₀ ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hm_k_eq : N₀ + (m k - N₀) = m k :=
      Nat.add_sub_of_le (hm0.trans (hm_mono.monotone (Nat.zero_le k)))
    have hsm_aesm : AEStronglyMeasurable
        (K.indicator (fun x : G ↦ a (m k - N₀) * forwardProduct g w (m k) x)) ϑ :=
      ((aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable (m k)).const_mul
        _).indicator hK.isClosed.measurableSet
    have hpt : ∀ x : G,
        ‖K.indicator (fun x : G ↦ a (m k - N₀) * forwardProduct g w (m k) x) x‖ ≤
        ‖K.indicator (fun x : G ↦ ∑ j ∈ Finset.range (n + 1),
          a j * forwardProduct g w (N₀ + j) x) x‖ := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK, Set.indicator_of_mem hxK, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have hterm_nn : ∀ j : ℕ, 0 ≤ a j * forwardProduct g w (N₀ + j) x := fun j ↦
          mul_nonneg (ha_mem j).1 (forwardProduct_pos g w.pos (N₀ + j) x).le
        have hsingle : a (m k - N₀) * forwardProduct g w (m k) x ≤
            ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x := by
          simpa only [hm_k_eq] using Finset.single_le_sum (fun j _ ↦ hterm_nn j) hj₀
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x :=
          Finset.sum_nonneg fun j _ ↦ hterm_nn j
        rw [abs_of_nonneg (by simpa only [hm_k_eq] using hterm_nn (m k - N₀)),
          abs_of_nonneg hsum_nn]
        exact hsingle
      · simp [hxK]
    have hmono : eLpNorm (K.indicator (fun x : G ↦ a (m k - N₀) * forwardProduct g w (m k) x))
          ∞ ϑ ≤ u n :=
      eLpNorm_mono_ae hsm_aesm (Eventually.of_forall hpt)
    have hsmul_eq : K.indicator (fun x : G ↦ a (m k - N₀) * forwardProduct g w (m k) x) =
        ((1 / 2 : ℝ) ^ (k + 1)) • K.indicator (forwardProduct g w (m k)) := by
      ext x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK, Pi.smul_apply, Set.indicator_of_mem hxK, smul_eq_mul]
        exact congrArg (· * forwardProduct g w (m k) x) (ha_val k)
      · simp [hxK]
    have hM_lt : (M : ℝ≥0∞) < eLpNorm
        (K.indicator (fun x : G ↦ a (m k - N₀) * forwardProduct g w (m k) x)) ∞ ϑ := by
      rw [hsmul_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (by positivity)]
      have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hlt_prod : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) *
            eLpNorm (K.indicator (forwardProduct g w (m k))) ∞ ϑ := by
        rw [ENNReal.ofReal_mul hc_pos.le]
        exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne'
          ENNReal.ofReal_ne_top (hm_grow k)
      have hM_eq : (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      have hM_lt_en : (M : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) := by
        rw [hM_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hk
      exact hM_lt_en.trans hlt_prod
    exact hM_lt.trans_le hmono
  have hu_liminf : Filter.liminf u Filter.atTop = ∞ :=
    (ennreal_liminf_eq_top_iff_tendsto_nhds_top u).mpr hu_tendsto
  have hu_ne_top : ∀ n : ℕ, u n ≠ ∞ := by
    intro n
    have hsum_ne_top : eLpNorm (fun x : G ↦ ∑ j ∈ Finset.range (n + 1),
        a j * forwardProduct g w (N₀ + j) x) ∞ ϑ ≠ ∞ := by
      have hle : eLpNorm (fun x : G ↦ ∑ j ∈ Finset.range (n + 1),
            a j * forwardProduct g w (N₀ + j) x) ∞ ϑ ≤
          ∑ j ∈ Finset.range (n + 1),
            eLpNorm (fun x : G ↦ a j * forwardProduct g w (N₀ + j) x) ∞ ϑ := by
        let F : ℕ → G → ℝ := fun j x ↦ a j * forwardProduct g w (N₀ + j) x
        have hfn_sum : (fun x ↦ ∑ j ∈ Finset.range (n + 1), F j x) =
            ∑ j ∈ Finset.range (n + 1), F j := by
          ext x
          simp [Finset.sum_apply]
        change eLpNorm (fun x ↦ ∑ j ∈ Finset.range (n + 1), F j x) ∞ ϑ ≤
          ∑ j ∈ Finset.range (n + 1), eLpNorm (F j) ∞ ϑ
        rw [hfn_sum]
        exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ ∞)
      have hfin : ∑ j ∈ Finset.range (n + 1),
          eLpNorm (fun x : G ↦ a j * forwardProduct g w (N₀ + j) x) ∞ ϑ < ∞ := by
        refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
        have hfn : (fun x : G ↦ a j * forwardProduct g w (N₀ + j) x) =
            (a j) • forwardProduct g w (N₀ + j) := rfl
        rw [hfn, eLpNorm_const_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top
          (eLpNorm_top_forwardProduct_ne_top ϑ g w.aestronglyMeasurable
            w.eLpNorm_top_ne_top (N₀ + j)).lt_top
      exact (hle.trans_lt hfin).ne
    have hle_ind : u n ≤ eLpNorm (fun x : G ↦ ∑ j ∈ Finset.range (n + 1),
        a j * forwardProduct g w (N₀ + j) x) ∞ ϑ :=
      eLpNorm_indicator_le _ hK.isClosed.measurableSet.nullMeasurableSet
    exact (hle_ind.trans_lt hsum_ne_top.lt_top).ne
  have hu_inv : Tendsto (fun n : ℕ ↦ (u n).toReal⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_nhds_top_ennreal_iff_toReal hu_ne_top).mp hu_tendsto)
  refine ⟨N₀, E, a, Nat.succ_pos N₁, fun _ ↦ ⟨Set.Subset.rfl, hK.isClosed.measurableSet, hK_pos⟩,
    ?_, ha_mem, ha_sum, hu_liminf, hu_inv⟩
  simpa only [E, sdiff_self, Set.bot_eq_empty, measure_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0))

/-- **Theorem B (Azimi--Akbarbaglu--Asadipour)**: let $g \in \mathfrak{AP}(G)$, $w \in \Psi(G)$,
and suppose $T_{g, w}$ on $L^p(G, \vartheta)$ ($1 \le p < \infty$) is convex-cyclic with
$\sigma_p(T_{g, w}^*) = \emptyset$. Then for every compact $K \subseteq G$ with
$\vartheta(K) > 0$, there exist a positive integer $N_0 \ge 1$, measurable sets $E_n \subseteq K$
with $\vartheta(E_n) > 0$ and $\vartheta(K \setminus E_n) \to 0$, and coefficients
$a_n \in [0, 1]$ with $\sum_{n = 0}^\infty a_n = 1$ such that
$$\liminf_{n \to \infty} \Big\Vert \Big(\sum_{j=0}^{n} a_j \prod_{i=0}^{N_0+j-1} w * \delta_{g^i}
\Big)\Big|_{E_n} \Big\Vert_\infty = \infty.$$ -/
theorem theoremB {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : G} (hg : g ∈ aperiodicElements G) (w : PsiWeight G ϑ)
    (hcc : Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w))
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ p ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ p g w) :
          StrongDual ℂ (Lp ℂ p ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ p ϑ))))
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < ϑ K) :
    ∃ (N₀ : ℕ) (E : ℕ → Set G) (a : ℕ → ℝ),
      1 ≤ N₀ ∧
      (∀ n : ℕ, E n ⊆ K ∧ MeasurableSet (E n) ∧ 0 < ϑ (E n)) ∧
      Tendsto (fun n : ℕ ↦ ϑ (K \ E n)) atTop (nhds 0) ∧
      (∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) ∧
      HasSum a 1 ∧
      Filter.liminf (fun n : ℕ ↦ eLpNorm ((E n).indicator
        (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x)) ∞ ϑ)
        Filter.atTop = ∞ := by
  obtain ⟨N₀, E, a, hN₀, hE, hE_lim, ha_mem, ha_sum, hliminf, _⟩ :=
    theoremB_core ϑ p hp hg w hcc hspec hK hK_pos
  exact ⟨N₀, E, a, hN₀, hE, hE_lim, ha_mem, ha_sum, hliminf⟩

/-- Reciprocal form of `theoremB`: under the same hypotheses, there exist a positive integer
$N_0 \ge 1$, measurable sets $E_n \subseteq K$ with $0 < \vartheta(E_n)$ and
$\vartheta(K \setminus E_n) \to 0$, and coefficients $a_n \in [0, 1]$ with
$\sum_{n = 0}^\infty a_n = 1$ such that
$$\Big\Vert \Big(\sum_{j=0}^{n} a_j \prod_{i=0}^{N_0+j-1} w * \delta_{g^i} \Big)\Big|_{E_n}
\Big\Vert_\infty^{-1} \to 0$$
as $n \to \infty$. -/
theorem theoremB_inv_tendsto_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : G} (hg : g ∈ aperiodicElements G) (w : PsiWeight G ϑ)
    (hcc : Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w))
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ p ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ p g w) :
          StrongDual ℂ (Lp ℂ p ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ p ϑ))))
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < ϑ K) :
    ∃ (N₀ : ℕ) (E : ℕ → Set G) (a : ℕ → ℝ),
      1 ≤ N₀ ∧
      (∀ n : ℕ, E n ⊆ K ∧ MeasurableSet (E n) ∧ 0 < ϑ (E n)) ∧
      Tendsto (fun n : ℕ ↦ ϑ (K \ E n)) atTop (nhds 0) ∧
      (∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) ∧
      HasSum a 1 ∧
      Tendsto (fun n : ℕ ↦ (eLpNorm ((E n).indicator
        (fun x : G ↦ ∑ j ∈ Finset.range (n + 1), a j * forwardProduct g w (N₀ + j) x))
          ∞ ϑ).toReal⁻¹) Filter.atTop (nhds 0) := by
  obtain ⟨N₀, E, a, hN₀, hE, hE_lim, ha_mem, ha_sum, _, hinv⟩ :=
    theoremB_core ϑ p hp hg w hcc hspec hK hK_pos
  exact ⟨N₀, E, a, hN₀, hE, hE_lim, ha_mem, ha_sum, hinv⟩

end TheoremBMain

/-! ### 4. Unit-Weight Remark and Dual Eigenvalue Obstruction at $p = 1$ -/

section UnitWeightRemark

/-- **Remark ($w = 1$ obstruction)**: on any nontrivial $L^p(G, \vartheta)$ ($1 \le p$), the
unweighted translation operator $T_{g, 1}$ is never convex-cyclic. -/
theorem not_isConvexCyclic_translation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [Nontrivial (Lp ℂ p ϑ)] (g : G) :
    ¬ Dynamics.IsConvexCyclic (weightedTranslation ϑ p g (PsiWeight.one G ϑ)) := by
  refine Dynamics.not_isConvexCyclic_of_norm_le fun f ↦ ?_
  have hnorm_w : eLpNorm (PsiWeight.one G ϑ : G → ℝ) ∞ ϑ ≤ 1 := by
    rw [PsiWeight.one_def, eLpNorm_exponent_top aestronglyMeasurable_const]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun _ ↦ ?_)
    simp
  have hnorm_op : ‖weightedTranslation ϑ p g (PsiWeight.one G ϑ)‖ ≤ 1 := by
    refine (norm_weightedTranslation_le ϑ p g (PsiWeight.one G ϑ)).trans ?_
    exact (ENNReal.toReal_le_toReal (PsiWeight.one G ϑ).eLpNorm_top_ne_top
      ENNReal.one_ne_top).mpr hnorm_w |>.trans_eq ENNReal.toReal_one
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) hnorm_op)

/-- Unweighted translation $T_{g, 1}$ is not convex-cyclic whenever $\vartheta$ admits a
measurable set of positive finite measure. -/
theorem not_isConvexCyclic_translation_of_exists_measure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hϑ : ∃ S : Set G, MeasurableSet S ∧ 0 < ϑ S ∧ ϑ S < ∞) (g : G) :
    ¬ Dynamics.IsConvexCyclic (weightedTranslation ϑ p g (PsiWeight.one G ϑ)) := by
  obtain ⟨S, hS_meas, hS_pos, hS_top⟩ := hϑ
  let f₀ : Lp ℂ p ϑ := indicatorConstLp p hS_meas hS_top.ne (1 : ℂ)
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hae : (f₀ : G → ℂ) =ᵐ[ϑ] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ p ϑ
    have hind : S.indicator (fun _ : G ↦ (1 : ℂ)) =ᵐ[ϑ] 0 :=
      (indicatorConstLp_coeFn (p := p) (hs := hS_meas) (hμs := hS_top.ne)
        (c := (1 : ℂ))).symm.trans hae
    have hnot : ∀ᵐ x ∂ϑ, x ∉ S := by
      filter_upwards [hind] with x hx hxS
      rw [Set.indicator_of_mem hxS] at hx
      exact one_ne_zero hx
    exact hS_pos.ne' (measure_eq_zero_iff_ae_notMem.mpr hnot)
  let instNT : Nontrivial (Lp ℂ p ϑ) := ⟨⟨f₀, 0, hf₀_ne⟩⟩
  exact @not_isConvexCyclic_translation G _ _ _ _ _ ϑ _ p _ instNT g

private noncomputable def haarIntegralFunctional {G : Type*} [MeasurableSpace G]
    (ϑ : Measure G) : StrongDual ℂ (Lp ℂ 1 ϑ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : G, (f : G → ℂ) x ∂ϑ
      map_add' := fun f₁ f₂ ↦ by
        rw [integral_congr_ae (Lp.coeFn_add f₁ f₂)]
        exact integral_add (L1.integrable_coeFn f₁) (L1.integrable_coeFn f₂)
      map_smul' := fun c f ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c f), RingHom.id_apply]
        exact integral_smul c (f : G → ℂ) }
    1
    fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_integral_norm (f : G → ℂ)

/-- **Dual eigenvalue obstruction at $p = 1$**: if $\vartheta$ admits a measurable set of
positive finite measure, then the Haar integral functional is a nonzero eigenvector of
$T_{g, 1}^*$ with eigenvalue $1$, so $\sigma_p(T_{g, 1}^*) \neq \emptyset$. -/
theorem one_mem_dualPointSpectrum_translation_L1 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant]
    (hϑ : ∃ S : Set G, MeasurableSet S ∧ 0 < ϑ S ∧ ϑ S < ∞) (g : G) :
    ∃ Λ : StrongDual ℂ (Lp ℂ 1 ϑ), Λ ≠ 0 ∧
      ((1 : ℂ) • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ 1 ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ 1 g (PsiWeight.one G ϑ)) :
          StrongDual ℂ (Lp ℂ 1 ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ 1 ϑ))) Λ = 0 := by
  obtain ⟨S, hS_meas, hS_pos, hS_top⟩ := hϑ
  let Λ : StrongDual ℂ (Lp ℂ 1 ϑ) := haarIntegralFunctional ϑ
  refine ⟨Λ, ?_, ?_⟩
  · intro h0
    let f₀ : Lp ℂ 1 ϑ := indicatorConstLp 1 hS_meas hS_top.ne (1 : ℂ)
    have hΛf₀ : Λ f₀ = (ϑ.real S : ℂ) := by
      change ∫ x : G, (f₀ : G → ℂ) x ∂ϑ = (ϑ.real S : ℂ)
      rw [integral_congr_ae (indicatorConstLp_coeFn (p := 1) (hs := hS_meas)
        (hμs := hS_top.ne) (c := (1 : ℂ))), integral_indicator_const (1 : ℂ) hS_meas,
        Complex.real_smul, mul_one]
    have hreal_pos : 0 < ϑ.real S := ENNReal.toReal_pos hS_pos.ne' hS_top.ne
    have hzero : Λ f₀ = 0 := by
      rw [h0]
      simp
    rw [hΛf₀, Complex.ofReal_eq_zero] at hzero
    exact hreal_pos.ne' hzero
  · ext f
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.precomp_apply,
      zero_apply, one_smul, sub_eq_zero]
    change ∫ x : G, (f : G → ℂ) x ∂ϑ =
      ∫ x : G, ((weightedTranslation ϑ 1 g (PsiWeight.one G ϑ) f : Lp ℂ 1 ϑ) : G → ℂ) x ∂ϑ
    have hae : ((weightedTranslation ϑ 1 g (PsiWeight.one G ϑ) f : Lp ℂ 1 ϑ) : G → ℂ) =ᵐ[ϑ]
        fun x : G ↦ (f : G → ℂ) (x * g⁻¹) := by
      filter_upwards [weightedTranslation_ae_eq ϑ 1 g (PsiWeight.one G ϑ) f] with x hx
      simpa [PsiWeight.one_apply, diracConv_apply] using hx
    rw [integral_congr_ae hae, integral_mul_right_eq_self (f : G → ℂ) g⁻¹]

/-- Consequently, at $p = 1$ and $w = 1$, Theorem B's empty dual point spectrum hypothesis
$\sigma_p(T_{g, 1}^*) = \emptyset$ fails whenever $\vartheta$ admits a measurable set of
positive finite measure. -/
theorem not_empty_dualPointSpectrum_translation_L1 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant]
    (hϑ : ∃ S : Set G, MeasurableSet S ∧ 0 < ϑ S ∧ ϑ S < ∞) (g : G) :
    ¬ ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (Lp ℂ 1 ϑ)) -
        (ContinuousLinearMap.precomp ℂ (weightedTranslation ϑ 1 g (PsiWeight.one G ϑ)) :
          StrongDual ℂ (Lp ℂ 1 ϑ) →L[ℂ] StrongDual ℂ (Lp ℂ 1 ϑ))) := by
  intro hspec
  obtain ⟨Λ, hΛ_ne, hΛ_ker⟩ := one_mem_dualPointSpectrum_translation_L1 ϑ hϑ g
  exact hΛ_ne ((hspec 1) (by simpa only [map_zero] using hΛ_ker))

end UnitWeightRemark

end Papers.arxiv_2211_01623
