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
public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Definitions, Weight Class, and Analytic Preliminaries for Convex-Cyclic Weighted Translations

This module establishes the foundational notation, weight class $\Psi(G)$, weighted translation
operators $T_{g, w}$, forward and backward cocycle weight products, iterated operator identities,
and totalized-default-free `liminf` / subsequence characterizations used throughout the
formalization of M. R. Azimi, I. Akbarbaglu, and M. Asadipour,
*Convex-Cyclic Weighted Translations On Locally Compact Groups* (`arXiv:2211.01623`), formalized
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2211_01623.convexPolynomials`: the set $\mathfrak{Cp} \subseteq \mathbb{R}[X]$
  of convex polynomials.
- `Papers.arxiv_2211_01623.aperiodicElements`,
  `Papers.arxiv_2211_01623.isCompactElement_iff_isOfFinOrder_of_discrete`,
  `Papers.arxiv_2211_01623.notMem_aperiodicElements_iff_isOfFinOrder_of_discrete`: the set
  $\mathfrak{AP}(G) \subseteq G$ of aperiodic elements in a topological group $G$, and the
  equivalence between periodic (compact) and torsion (finite-order) elements in discrete groups.
- `Papers.arxiv_2211_01623.IsPsiWeight`, `Papers.arxiv_2211_01623.PsiWeight`: predicate and
  bundled structure for bounded positive measurable weights $w \in \Psi(G)$ on $(G, \vartheta)$,
  together with `PsiWeight.smul_pos` and `PsiWeight.one`.
- `Papers.arxiv_2211_01623.diracConv`, `Papers.arxiv_2211_01623.weightedTranslation`:
  pointwise right convolution $f * \delta_g$ and the bounded weighted translation operator
  $T_{g, w} : L^p(G, \vartheta) \to_L[\mathbb{C}] L^p(G, \vartheta)$.
- `Papers.arxiv_2211_01623.forwardProduct`, `Papers.arxiv_2211_01623.backwardProduct`,
  `Papers.arxiv_2211_01623.weightedTranslation_pow_ae_eq`: cocycle weight products
  $\prod_{i = 0}^{n - 1} w * \delta_{g^i}$ and $\prod_{i = 1}^{n} w * \delta_{g^{-i}}$, their
  translation and $L^\infty$ norm relations, and the iterated operator representation for
  $T_{g, w}^n$.
- `Papers.arxiv_2211_01623.tendsto_subseq_zero_iff_ennreal_liminf_eq_zero`,
  `Papers.arxiv_2211_01623.tendsto_subseq_zero_iff_isCobounded_liminf_eq_zero`,
  `Papers.arxiv_2211_01623.tendsto_atTop_ennreal_iff_toReal`: totalized-default-free `liminf`
  and subsequence convergence characterizations on $\mathbb{R}_{\ge 0}^\infty$ and $\mathbb{R}$.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Section 2):

- Set of convex polynomials $\mathfrak{Cp}$: `convexPolynomials`.
- Set of aperiodic elements $\mathfrak{AP}(G)$ and discrete periodic-equals-torsion equivalence:
  `aperiodicElements`, `isCompactElement_iff_isOfFinOrder_of_discrete`,
  `notMem_aperiodicElements_iff_isOfFinOrder_of_discrete`.
- Weight class $\Psi(G)$ of bounded positive functions: `IsPsiWeight`, `PsiWeight`.
- Convolution with Dirac point mass $f * \delta_g$: `diracConv`.
- Weighted translation operator $T_{g, w}(f) = w \cdot (f * \delta_g)$: `weightedTranslation`.
- Forward and backward weight products and iterated power formula $T_{g, w}^n(f)$:
  `forwardProduct`, `backwardProduct`, `weightedTranslation_pow_ae_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Convex Polynomials and Aperiodic Elements -/

section ConvexPolynomialsAndAperiodic

/-- The set $\mathfrak{Cp} \subseteq \mathbb{R}[X]$ of convex polynomials, consisting of all real
polynomials with nonnegative coefficients and value $1$ at $X = 1$. -/
@[expose, nolint defsWithUnderscore] def convexPolynomials : Set ℝ[X] :=
  {P : ℝ[X] | Dynamics.IsConvexPolynomial P}

/-- Definitional equality for `convexPolynomials`. -/
lemma convexPolynomials_def :
    convexPolynomials = {P : ℝ[X] | Dynamics.IsConvexPolynomial P} :=
  rfl

/-- Membership characterization for `convexPolynomials`. -/
@[simp, grind =]
lemma mem_convexPolynomials_iff {P : ℝ[X]} :
    P ∈ convexPolynomials ↔ Dynamics.IsConvexPolynomial P :=
  Iff.rfl

/-- The constant polynomial $1$ belongs to `convexPolynomials`. -/
lemma one_mem_convexPolynomials : (1 : ℝ[X]) ∈ convexPolynomials :=
  Dynamics.isConvexPolynomial_one

/-- Every monomial $X^n$ belongs to `convexPolynomials`. -/
lemma X_pow_mem_convexPolynomials (n : ℕ) : Polynomial.X ^ n ∈ convexPolynomials :=
  Dynamics.isConvexPolynomial_X_pow n

/-- Every geometric convex polynomial belongs to `convexPolynomials` for $\beta > 1$ and
$k \ge 1$. -/
lemma geomConvexPoly_mem_convexPolynomials {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.geomConvexPoly β k ∈ convexPolynomials :=
  Dynamics.isConvexPolynomial_geomConvexPoly hβ hk

/-- Every Cesàro convex polynomial belongs to `convexPolynomials` for $k \ge 1$. -/
lemma cesaroConvexPoly_mem_convexPolynomials {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.cesaroConvexPoly k ∈ convexPolynomials :=
  Dynamics.isConvexPolynomial_cesaroConvexPoly hk

/-- The set $\mathfrak{AP}(G)$ of aperiodic elements of a topological group $G$, consisting of all
elements $g \in G$ whose generated closed cyclic subgroup is not compact. -/
@[expose, nolint defsWithUnderscore]
def aperiodicElements (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  {g : G | MeasureTheory.IsAperiodicElement G g}

/-- Definitional equality for `aperiodicElements`. -/
lemma aperiodicElements_def (G : Type*) [Group G] [TopologicalSpace G] :
    aperiodicElements G = {g : G | MeasureTheory.IsAperiodicElement G g} :=
  rfl

/-- Membership characterization for `aperiodicElements`. -/
@[simp, grind =]
lemma mem_aperiodicElements_iff {G : Type*} [Group G] [TopologicalSpace G] {g : G} :
    g ∈ aperiodicElements G ↔ MeasureTheory.IsAperiodicElement G g :=
  Iff.rfl

/-- The identity element $1 \in G$ is never aperiodic in a topological group. -/
lemma one_notMem_aperiodicElements (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    (1 : G) ∉ aperiodicElements G :=
  MeasureTheory.not_isAperiodicElement_one G

/-- Inversion preserves membership in `aperiodicElements`. -/
lemma inv_mem_aperiodicElements_iff (G : Type*) [Group G] [TopologicalSpace G] (g : G) :
    g⁻¹ ∈ aperiodicElements G ↔ g ∈ aperiodicElements G :=
  MeasureTheory.isAperiodicElement_inv_iff G g

/-- Nonzero natural powers preserve membership in `aperiodicElements`. -/
lemma pow_mem_aperiodicElements_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {g : G} {n : ℕ} (hn : n ≠ 0) :
    g ^ n ∈ aperiodicElements G ↔ g ∈ aperiodicElements G :=
  MeasureTheory.isAperiodicElement_pow_iff hn

/-- In a discrete topological group, an element is periodic (compact) if and only if it is a
torsion element (has finite order). -/
theorem isCompactElement_iff_isOfFinOrder_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) :
    MeasureTheory.IsCompactElement G g ↔ IsOfFinOrder g := by
  rw [MeasureTheory.isCompactElement_iff, (isClosed_discrete _).closure_eq, isCompact_iff_finite,
    isOfFinOrder_iff_pow_eq_one]
  constructor
  · intro hfin
    have : Finite (Subgroup.zpowers g) := hfin.to_subtype
    have hmem : ∀ n : ℕ, g ^ n ∈ (Subgroup.zpowers g : Set G) := fun n ↦
      Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), zpow_natCast g n⟩
    obtain ⟨i, j, hij, hEq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨g ^ n, hmem n⟩ : Subgroup.zpowers g))
    have hEq' : g ^ i = g ^ j := congrArg Subtype.val hEq
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmul : g ^ i * g ^ (j - i) = g ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hEq']
      exact mul_left_cancel hmul
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmul : g ^ j * g ^ (i - j) = g ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hEq']
      exact mul_left_cancel hmul
  · rintro ⟨n, hn, hgn⟩
    refine (Set.finite_univ.image fun r : Fin n ↦ g ^ (r : ℕ)).subset ?_
    rintro _ ⟨z, rfl⟩
    have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hrem_nn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_pos.ne'
    have hrem_lt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn_pos
    refine ⟨⟨(z % (n : ℤ)).toNat, by omega⟩, Set.mem_univ _, ?_⟩
    have hcast : (((z % (n : ℤ)).toNat : ℕ) : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hrem_nn
    calc
      g ^ (z % (n : ℤ)).toNat
        = g ^ (z % (n : ℤ)) := by rw [← zpow_natCast, hcast]
      _ = g ^ (z % (n : ℤ)) * (g ^ n) ^ (z / (n : ℤ)) := by rw [hgn, one_zpow, mul_one]
      _ = g ^ (z % (n : ℤ) + (n : ℤ) * (z / (n : ℤ))) := by
        rw [← zpow_natCast g n, ← zpow_mul, ← zpow_add]
      _ = g ^ z := by rw [add_comm, Int.mul_ediv_add_emod]

/-- In a discrete topological group, an element fails to belong to `aperiodicElements G` if and
only if it is a torsion element (has finite order). -/
theorem notMem_aperiodicElements_iff_isOfFinOrder_of_discrete {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (g : G) :
    g ∉ aperiodicElements G ↔ IsOfFinOrder g := by
  rw [mem_aperiodicElements_iff, MeasureTheory.isAperiodicElement_def, not_not,
    isCompactElement_iff_isOfFinOrder_of_discrete]

end ConvexPolynomialsAndAperiodic

/-! ### 2. Weight Class $\Psi(G)$ -/

section WeightClass

/-- Predicate characterizing weights $w \in \Psi(G)$ on a measurable group $(G, \vartheta)$:
$w : G \to \mathbb{R}$ is $\vartheta$-a.e. strongly measurable, strictly positive everywhere, and
globally bounded above. -/
@[expose, nolint defsWithUnderscore]
def IsPsiWeight {G : Type*} [MeasurableSpace G] (ϑ : Measure G) (w : G → ℝ) : Prop :=
  AEStronglyMeasurable w ϑ ∧ (∀ x : G, 0 < w x) ∧ ∃ M : ℝ, ∀ x : G, w x ≤ M

/-- Definitional equality for `IsPsiWeight`. -/
lemma isPsiWeight_def {G : Type*} [MeasurableSpace G] (ϑ : Measure G) (w : G → ℝ) :
    IsPsiWeight ϑ w =
      (AEStronglyMeasurable w ϑ ∧ (∀ x : G, 0 < w x) ∧ ∃ M : ℝ, ∀ x : G, w x ≤ M) :=
  rfl

/-- Characterization of `IsPsiWeight`. -/
@[simp, grind =]
lemma isPsiWeight_iff {G : Type*} [MeasurableSpace G] {ϑ : Measure G} {w : G → ℝ} :
    IsPsiWeight ϑ w ↔
      AEStronglyMeasurable w ϑ ∧ (∀ x : G, 0 < w x) ∧ ∃ M : ℝ, ∀ x : G, w x ≤ M :=
  Iff.rfl

/-- A weight satisfying `IsPsiWeight` is $\vartheta$-a.e. strongly measurable. -/
lemma IsPsiWeight.aestronglyMeasurable {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    {w : G → ℝ} (hw : IsPsiWeight ϑ w) :
    AEStronglyMeasurable w ϑ :=
  hw.1

/-- A weight satisfying `IsPsiWeight` is strictly positive everywhere. -/
lemma IsPsiWeight.pos {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    {w : G → ℝ} (hw : IsPsiWeight ϑ w) (x : G) :
    0 < w x :=
  hw.2.1 x

/-- A weight satisfying `IsPsiWeight` is globally bounded above. -/
lemma IsPsiWeight.exists_le {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    {w : G → ℝ} (hw : IsPsiWeight ϑ w) :
    ∃ M : ℝ, ∀ x : G, w x ≤ M :=
  hw.2.2

/-- Any weight satisfying `IsPsiWeight` has finite $L^\infty$ norm with respect to $\vartheta$. -/
lemma IsPsiWeight.eLpNorm_top_ne_top {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    {w : G → ℝ} (hw : IsPsiWeight ϑ w) :
    eLpNorm w ∞ ϑ ≠ ∞ := by
  obtain ⟨M, hM⟩ := hw.exists_le
  have hle : eLpNorm w ∞ ϑ ≤ ENNReal.ofReal (max M 0) := by
    rw [MeasureTheory.eLpNorm_exponent_top hw.aestronglyMeasurable]
    refine MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hw.pos x)]
    exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left M 0))
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Bundled weight $w \in \Psi(G)$ on a measurable space $(G, \vartheta)$: a $\vartheta$-a.e.
strongly measurable, everywhere strictly positive, globally bounded above real-valued function. -/
@[ext]
structure PsiWeight (G : Type*) [MeasurableSpace G] (ϑ : Measure G) where
  /-- Underlying real-valued weight function. -/
  toFun : G → ℝ
  /-- Measurability of the weight with respect to $\vartheta$. -/
  aestronglyMeasurable' : AEStronglyMeasurable toFun ϑ
  /-- Pointwise strict positivity of the weight. -/
  pos' : ∀ x : G, 0 < toFun x
  /-- Global upper bound on the weight. -/
  exists_le' : ∃ M : ℝ, ∀ x : G, toFun x ≤ M

attribute [nolint defsWithUnderscore] PsiWeight.toFun

@[nolint defsWithUnderscore]
instance {G : Type*} [MeasurableSpace G] (ϑ : Measure G) :
    CoeFun (PsiWeight G ϑ) (fun _ ↦ G → ℝ) where
  coe := PsiWeight.toFun

/-- Coercion of `PsiWeight.mk` to a function. -/
@[simp]
lemma PsiWeight.coe_mk {G : Type*} [MeasurableSpace G] {ϑ : Measure G} (f : G → ℝ)
    (hf1 : AEStronglyMeasurable f ϑ) (hf2 : ∀ x : G, 0 < f x)
    (hf3 : ∃ M : ℝ, ∀ x : G, f x ≤ M) :
    ((⟨f, hf1, hf2, hf3⟩ : PsiWeight G ϑ) : G → ℝ) = f :=
  rfl

/-- Any `PsiWeight` is $\vartheta$-a.e. strongly measurable. -/
lemma PsiWeight.aestronglyMeasurable {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) :
    AEStronglyMeasurable w ϑ :=
  w.aestronglyMeasurable'

/-- Any `PsiWeight` is strictly positive everywhere on $G$. -/
lemma PsiWeight.pos {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) (x : G) :
    0 < w x :=
  w.pos' x

/-- Any `PsiWeight` admits a global upper bound on $G$. -/
lemma PsiWeight.exists_le {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) :
    ∃ M : ℝ, ∀ x : G, w x ≤ M :=
  w.exists_le'

/-- Any `PsiWeight` admits a strictly positive global upper bound on $G$. -/
lemma PsiWeight.exists_pos_le {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : G, w x ≤ M :=
  let ⟨M, hM⟩ := w.exists_le
  ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    fun x ↦ (hM x).trans (le_max_left M 1)⟩

/-- Every `PsiWeight` satisfies `IsPsiWeight`. -/
lemma PsiWeight.isPsiWeight {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) :
    IsPsiWeight ϑ w :=
  ⟨w.aestronglyMeasurable, w.pos, w.exists_le⟩

/-- Every `PsiWeight` has finite $L^\infty$ norm with respect to $\vartheta$. -/
lemma PsiWeight.eLpNorm_top_ne_top {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) :
    eLpNorm (w : G → ℝ) ∞ ϑ ≠ ∞ :=
  w.isPsiWeight.eLpNorm_top_ne_top

/-- Positive scalar multiple $c \cdot w$ of a weight $w \in \Psi(G)$ for $c > 0$. -/
@[expose, nolint defsWithUnderscore]
def PsiWeight.smul_pos {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) {c : ℝ} (hc : 0 < c) : PsiWeight G ϑ where
  toFun x := c * w x
  aestronglyMeasurable' := w.aestronglyMeasurable.const_mul c
  pos' x := mul_pos hc (w.pos x)
  exists_le' :=
    let ⟨M, hM⟩ := w.exists_le
    ⟨c * M, fun x ↦ mul_le_mul_of_nonneg_left (hM x) hc.le⟩

/-- Definitional equality for `PsiWeight.smul_pos`. -/
lemma PsiWeight.smul_pos_def {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) {c : ℝ} (hc : 0 < c) :
    (w.smul_pos hc : G → ℝ) = fun x ↦ c * w x :=
  rfl

/-- Pointwise evaluation of `PsiWeight.smul_pos`. -/
@[simp, grind =]
lemma PsiWeight.smul_pos_apply {G : Type*} [MeasurableSpace G] {ϑ : Measure G}
    (w : PsiWeight G ϑ) {c : ℝ} (hc : 0 < c) (x : G) :
    w.smul_pos hc x = c * w x :=
  rfl

/-- The constant unit weight $1 \in \Psi(G)$. -/
@[expose, nolint defsWithUnderscore]
def PsiWeight.one (G : Type*) [MeasurableSpace G] (ϑ : Measure G) : PsiWeight G ϑ where
  toFun _ := 1
  aestronglyMeasurable' := MeasureTheory.aestronglyMeasurable_const
  pos' _ := zero_lt_one
  exists_le' := ⟨1, fun _ ↦ le_rfl⟩

/-- Definitional equality for `PsiWeight.one`. -/
lemma PsiWeight.one_def (G : Type*) [MeasurableSpace G] (ϑ : Measure G) :
    (PsiWeight.one G ϑ : G → ℝ) = fun _ ↦ 1 :=
  rfl

/-- Pointwise evaluation of `PsiWeight.one`. -/
@[simp, grind =]
lemma PsiWeight.one_apply (G : Type*) [MeasurableSpace G] (ϑ : Measure G) (x : G) :
    PsiWeight.one G ϑ x = 1 :=
  rfl

end WeightClass

/-! ### 3. Convolution with $\delta_g$, Weighted Translations, and Cocycle Products -/

section WeightedTranslationsAndCocycles

/-- Convolution $f * \delta_g$ of a function $f : G \to \alpha$ with the unit point mass at
$g \in G$, given by $(f * \delta_g)(x) = f(x g^{-1})$. -/
@[expose, nolint defsWithUnderscore]
def diracConv {G α : Type*} [Group G] (f : G → α) (g : G) : G → α :=
  MeasureTheory.rightTranslateFun g f

/-- Definitional equality for `diracConv`. -/
lemma diracConv_def {G α : Type*} [Group G] (f : G → α) (g : G) :
    diracConv f g = MeasureTheory.rightTranslateFun g f :=
  rfl

/-- Pointwise evaluation of `diracConv`: $(f * \delta_g)(x) = f(x g^{-1})$. -/
@[simp, grind =]
lemma diracConv_apply {G α : Type*} [Group G] (f : G → α) (g x : G) :
    diracConv f g x = f (x * g⁻¹) := by
  rw [diracConv_def, MeasureTheory.rightTranslateFun_apply]

/-- Convolution with $\delta_1$ is the identity on functions. -/
@[simp]
lemma diracConv_one {G α : Type*} [Group G] (f : G → α) :
    diracConv f (1 : G) = f := by
  rw [diracConv_def, MeasureTheory.rightTranslateFun_one]

/-- Associativity of Dirac convolution: $f * \delta_{g h} = (f * \delta_g) * \delta_h$. -/
lemma diracConv_mul {G α : Type*} [Group G] (f : G → α) (g h : G) :
    diracConv f (g * h) = diracConv (diracConv f g) h := by
  rw [diracConv_def, diracConv_def, diracConv_def, MeasureTheory.rightTranslateFun_mul]

/-- Composition of two Dirac convolutions: $(f * \delta_g) * \delta_h = f * \delta_{g h}$. -/
lemma diracConv_diracConv {G α : Type*} [Group G] (f : G → α) (g h : G) :
    diracConv (diracConv f g) h = diracConv f (g * h) :=
  (diracConv_mul f g h).symm

/-- Pointwise addition commutes with `diracConv`. -/
lemma diracConv_add {G α : Type*} [Group G] [Add α] (f₁ f₂ : G → α) (g : G) :
    diracConv (f₁ + f₂) g = diracConv f₁ g + diracConv f₂ g := by
  rw [diracConv_def, diracConv_def, diracConv_def, MeasureTheory.rightTranslateFun_add]

/-- Pointwise scalar multiplication commutes with `diracConv`. -/
lemma diracConv_smul {G R α : Type*} [Group G] [SMul R α] (c : R) (f : G → α) (g : G) :
    diracConv (c • f) g = c • diracConv f g := by
  rw [diracConv_def, diracConv_def, MeasureTheory.rightTranslateFun_smul]

/-- Pointwise multiplication commutes with `diracConv`. -/
lemma diracConv_mul_fun {G α : Type*} [Group G] [Mul α] (f₁ f₂ : G → α) (g : G) :
    diracConv (f₁ * f₂) g = diracConv f₁ g * diracConv f₂ g := by
  rw [diracConv_def, diracConv_def, diracConv_def, MeasureTheory.rightTranslateFun_mul_fun]

/-- Weighted translation operator $T_{g, w}(f) = w \cdot (f * \delta_g)$ on $L^p(G, \vartheta)$
for a right-invariant Borel measure $\vartheta$ and weight $w \in \Psi(G)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedTranslation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ :=
  MeasureTheory.weightedTranslationLp ϑ p g w w.aestronglyMeasurable w.eLpNorm_top_ne_top

/-- Definitional equality for `weightedTranslation`. -/
lemma weightedTranslation_def {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) :
    weightedTranslation ϑ p g w =
      MeasureTheory.weightedTranslationLp ϑ p g w
        w.aestronglyMeasurable w.eLpNorm_top_ne_top :=
  rfl

/-- Almost-everywhere representative of `weightedTranslation ϑ p g w f`. -/
theorem weightedTranslation_ae_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (f : Lp ℂ p ϑ) :
    ((weightedTranslation ϑ p g w f : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ]
      fun x ↦ (w x : ℂ) * diracConv (f : G → ℂ) g x := by
  rw [weightedTranslation_def, diracConv_def]
  exact MeasureTheory.weightedTranslationLp_ae_eq ϑ p g w
    w.aestronglyMeasurable w.eLpNorm_top_ne_top f

/-- Operator norm bound $\Vert T_{g, w}\Vert \le \Vert w\Vert_\infty$ for `weightedTranslation`. -/
theorem norm_weightedTranslation_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) :
    ‖weightedTranslation ϑ p g w‖ ≤ (eLpNorm (w : G → ℝ) ∞ ϑ).toReal := by
  rw [weightedTranslation_def]
  exact MeasureTheory.norm_weightedTranslationLp_le ϑ p g w
    w.aestronglyMeasurable w.eLpNorm_top_ne_top

/-- Scaling the weight $w \in \Psi(G)$ by $c > 0$ scales $T_{g, w}$ by $c$:
$T_{g, c w} = c \cdot T_{g, w}$. -/
theorem weightedTranslation_smul_weight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) {c : ℝ} (hc : 0 < c) :
    weightedTranslation ϑ p g (w.smul_pos hc) = (c : ℂ) • weightedTranslation ϑ p g w := by
  ext1 f
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [weightedTranslation_ae_eq ϑ p g (w.smul_pos hc) f,
    MeasureTheory.Lp.coeFn_smul (c : ℂ) (weightedTranslation ϑ p g w f),
    weightedTranslation_ae_eq ϑ p g w f] with x h1 h2 h3
  rw [h1]
  change _ = (((c : ℂ) • weightedTranslation ϑ p g w f : Lp ℂ p ϑ) : G → ℂ) x
  rw [h2, Pi.smul_apply, smul_eq_mul, h3, PsiWeight.smul_pos_apply, Complex.ofReal_mul,
    mul_assoc]

/-- Forward cocycle weight product $\prod_{i = 0}^{n - 1} w * \delta_{g^i}$. -/
@[expose, nolint defsWithUnderscore]
def forwardProduct {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) : G → ℝ :=
  MeasureTheory.forwardWeightProd g w n

/-- Definitional equality for `forwardProduct`. -/
lemma forwardProduct_def {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) :
    forwardProduct g w n = MeasureTheory.forwardWeightProd g w n :=
  rfl

/-- Base case $n = 0$ for `forwardProduct`. -/
@[simp, grind =]
lemma forwardProduct_zero {G : Type*} [Group G] (g : G) (w : G → ℝ) (x : G) :
    forwardProduct g w 0 x = 1 := by
  rw [forwardProduct_def, MeasureTheory.forwardWeightProd_zero]

/-- Inductive step for `forwardProduct`:
`forwardProduct g w (n + 1) x = forwardProduct g w n x * diracConv w (g ^ n) x`. -/
lemma forwardProduct_succ {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) (x : G) :
    forwardProduct g w (n + 1) x = forwardProduct g w n x * diracConv w (g ^ n) x := by
  rw [forwardProduct_def, diracConv_def]
  exact MeasureTheory.forwardWeightProd_succ g w n x

/-- Left-shift recurrence for `forwardProduct`:
`forwardProduct g w (n + 1) x = w x * forwardProduct g w n (x * g⁻¹)`. -/
lemma forwardProduct_succ' {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) (x : G) :
    forwardProduct g w (n + 1) x = w x * forwardProduct g w n (x * g⁻¹) := by
  rw [forwardProduct_def]
  exact MeasureTheory.forwardWeightProd_succ' g w n x

/-- Expansion of `forwardProduct` as a product of Dirac convolutions
$\prod_{i = 0}^{n - 1} (w * \delta_{g^i})(x)$. -/
lemma forwardProduct_eq_prod_diracConv {G : Type*} [Group G] (g : G) (w : G → ℝ)
    (n : ℕ) (x : G) :
    forwardProduct g w n x = ∏ i ∈ Finset.range n, diracConv w (g ^ i) x := by
  rw [forwardProduct_def, MeasureTheory.forwardWeightProd_def]
  rfl

/-- Backward cocycle weight product $\prod_{i = 1}^{n} w * \delta_{g^{-i}}$. -/
@[expose, nolint defsWithUnderscore]
def backwardProduct {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) : G → ℝ :=
  MeasureTheory.backwardWeightProd g w n

/-- Definitional equality for `backwardProduct`. -/
lemma backwardProduct_def {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) :
    backwardProduct g w n = MeasureTheory.backwardWeightProd g w n :=
  rfl

/-- Base case $n = 0$ for `backwardProduct`. -/
@[simp, grind =]
lemma backwardProduct_zero {G : Type*} [Group G] (g : G) (w : G → ℝ) (x : G) :
    backwardProduct g w 0 x = 1 := by
  rw [backwardProduct_def, MeasureTheory.backwardWeightProd_zero]

/-- Inductive step for `backwardProduct`:
`backwardProduct g w (n + 1) x = backwardProduct g w n x * diracConv w (g⁻¹ ^ (n + 1)) x`. -/
lemma backwardProduct_succ {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) (x : G) :
    backwardProduct g w (n + 1) x =
      backwardProduct g w n x * diracConv w (g⁻¹ ^ (n + 1)) x := by
  rw [backwardProduct_def, diracConv_def]
  exact MeasureTheory.backwardWeightProd_succ g w n x

/-- Bottom-shift recurrence for `backwardProduct`:
`backwardProduct g w (n + 1) x = w (x * g) * backwardProduct g w n (x * g)`. -/
lemma backwardProduct_succ' {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) (x : G) :
    backwardProduct g w (n + 1) x = w (x * g) * backwardProduct g w n (x * g) := by
  rw [backwardProduct_def]
  exact MeasureTheory.backwardWeightProd_succ' g w n x

/-- Expansion of `backwardProduct` as a product of Dirac convolutions
$\prod_{i = 1}^{n} (w * \delta_{g^{-i}})(x)$. -/
lemma backwardProduct_eq_prod_diracConv {G : Type*} [Group G] (g : G) (w : G → ℝ)
    (n : ℕ) (x : G) :
    backwardProduct g w n x = ∏ i ∈ Finset.Icc 1 n, diracConv w (g⁻¹ ^ i) x := by
  rw [backwardProduct_def, MeasureTheory.backwardWeightProd_def]
  rfl

/-- Right convolution by $\delta_{g^n}$ maps `backwardProduct g w n` to
`forwardProduct g w n`. -/
lemma diracConv_pow_backwardProduct {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) :
    diracConv (backwardProduct g w n) (g ^ n) = forwardProduct g w n := by
  rw [diracConv_def, backwardProduct_def, forwardProduct_def,
    MeasureTheory.rightTranslateFun_pow_backwardWeightProd]

/-- Right convolution by $\delta_{g^{-n}}$ maps `forwardProduct g w n` to
`backwardProduct g w n`. -/
lemma diracConv_inv_pow_forwardProduct {G : Type*} [Group G] (g : G) (w : G → ℝ) (n : ℕ) :
    diracConv (forwardProduct g w n) (g⁻¹ ^ n) = backwardProduct g w n := by
  rw [diracConv_def, forwardProduct_def, backwardProduct_def,
    MeasureTheory.rightTranslateFun_inv_pow_forwardWeightProd]

/-- Equality of $L^\infty$ norms between `backwardProduct g w n` and `forwardProduct g w n` under
any right-invariant Borel measure $\vartheta$. -/
theorem eLpNorm_top_backwardProduct_eq_forwardProduct {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) (w : G → ℝ) (n : ℕ) :
    eLpNorm (backwardProduct g w n) ∞ ϑ = eLpNorm (forwardProduct g w n) ∞ ϑ := by
  rw [backwardProduct_def, forwardProduct_def]
  exact MeasureTheory.eLpNorm_top_backwardWeightProd_eq_forwardWeightProd ϑ g w n

/-- Positivity of `forwardProduct` whenever the underlying weight is everywhere strictly
positive. -/
lemma forwardProduct_pos {G : Type*} [Group G] (g : G) {w : G → ℝ}
    (hw : ∀ x : G, 0 < w x) (n : ℕ) (x : G) :
    0 < forwardProduct g w n x := by
  rw [forwardProduct_eq_prod_diracConv]
  exact Finset.prod_pos fun i _ ↦ by rw [diracConv_apply]; exact hw _

/-- Positivity of `backwardProduct` whenever the underlying weight is everywhere strictly
positive. -/
lemma backwardProduct_pos {G : Type*} [Group G] (g : G) {w : G → ℝ}
    (hw : ∀ x : G, 0 < w x) (n : ℕ) (x : G) :
    0 < backwardProduct g w n x := by
  rw [backwardProduct_eq_prod_diracConv]
  exact Finset.prod_pos fun i _ ↦ by rw [diracConv_apply]; exact hw _

/-- Strong measurability of `forwardProduct g u n` under a right-invariant Borel measure
$\vartheta$. -/
lemma aestronglyMeasurable_forwardProduct {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) {u : G → ℝ}
    (hum : AEStronglyMeasurable u ϑ) (n : ℕ) :
    AEStronglyMeasurable (forwardProduct g u n) ϑ := by
  induction n with
  | zero =>
    have h0 : forwardProduct g u 0 = fun _ ↦ 1 := funext (forwardProduct_zero g u)
    rw [h0]
    exact MeasureTheory.aestronglyMeasurable_const
  | succ n ih =>
    have heq : forwardProduct g u (n + 1) =
        fun x ↦ forwardProduct g u n x * diracConv u (g ^ n) x :=
      funext (forwardProduct_succ g u n)
    have htr : diracConv u (g ^ n) = fun x ↦ u (x * (g ^ n)⁻¹) :=
      funext (diracConv_apply u (g ^ n))
    rw [heq, htr]
    exact ih.mul
      (hum.comp_measurePreserving (MeasureTheory.measurePreserving_mul_right ϑ (g ^ n)⁻¹))

/-- Strong measurability of `backwardProduct g u n` under a right-invariant Borel measure
$\vartheta$. -/
lemma aestronglyMeasurable_backwardProduct {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) {u : G → ℝ}
    (hum : AEStronglyMeasurable u ϑ) (n : ℕ) :
    AEStronglyMeasurable (backwardProduct g u n) ϑ := by
  rw [← diracConv_inv_pow_forwardProduct g u n]
  have htr : diracConv (forwardProduct g u n) (g⁻¹ ^ n) =
      fun x ↦ forwardProduct g u n (x * (g⁻¹ ^ n)⁻¹) :=
    funext (diracConv_apply (forwardProduct g u n) (g⁻¹ ^ n))
  rw [htr]
  exact (aestronglyMeasurable_forwardProduct ϑ g hum n).comp_measurePreserving
    (MeasureTheory.measurePreserving_mul_right ϑ (g⁻¹ ^ n)⁻¹)

/-- Finiteness of the $L^\infty$ norm of `forwardProduct g u n` when $u$ has finite $L^\infty$
norm. -/
lemma eLpNorm_top_forwardProduct_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) {u : G → ℝ}
    (hum : AEStronglyMeasurable u ϑ) (hub : eLpNorm u ∞ ϑ ≠ ∞) (n : ℕ) :
    eLpNorm (forwardProduct g u n) ∞ ϑ ≠ ∞ := by
  induction n with
  | zero =>
    have h0 : forwardProduct g u 0 = fun _ ↦ 1 := funext (forwardProduct_zero g u)
    rw [h0]
    exact (MeasureTheory.memLp_top_const (1 : ℝ)).eLpNorm_ne_top
  | succ n ih =>
    have hmul_le := MeasureTheory.eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm ∞
      (aestronglyMeasurable_forwardProduct ϑ g hum n) (f := diracConv u (g ^ n))
    have htr_eq : diracConv u (g ^ n) = fun x ↦ u (x * (g ^ n)⁻¹) :=
      funext (diracConv_apply u (g ^ n))
    have htr : eLpNorm (diracConv u (g ^ n)) ∞ ϑ = eLpNorm u ∞ ϑ := by
      rw [htr_eq]
      exact MeasureTheory.eLpNorm_comp_measurePreserving hum
        (MeasureTheory.measurePreserving_mul_right ϑ (g ^ n)⁻¹)
    have heq : forwardProduct g u (n + 1) =
        fun x ↦ forwardProduct g u n x * diracConv u (g ^ n) x :=
      funext (forwardProduct_succ g u n)
    rw [heq]
    exact (hmul_le.trans_lt (by rw [htr]; exact ENNReal.mul_lt_top ih.lt_top hub.lt_top)).ne

/-- Finiteness of the $L^\infty$ norm of `backwardProduct g u n` when $u$ has finite $L^\infty$
norm. -/
lemma eLpNorm_top_backwardProduct_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) {u : G → ℝ}
    (hum : AEStronglyMeasurable u ϑ) (hub : eLpNorm u ∞ ϑ ≠ ∞) (n : ℕ) :
    eLpNorm (backwardProduct g u n) ∞ ϑ ≠ ∞ := by
  rw [eLpNorm_top_backwardProduct_eq_forwardProduct]
  exact eLpNorm_top_forwardProduct_ne_top ϑ g hum hub n

/-- Iterated power identity for weighted translations on $L^p(G, \vartheta)$:
$$T_{g, w}^n(f) = \Big(\prod_{i = 0}^{n - 1} w * \delta_{g^i}\Big) (f * \delta_{g^n})$$
$\vartheta$-almost everywhere. -/
theorem weightedTranslation_pow_ae_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (n : ℕ) (f : Lp ℂ p ϑ) :
    (((weightedTranslation ϑ p g w ^ n) f : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ]
      fun x ↦ (forwardProduct g w n x : ℂ) * diracConv (f : G → ℂ) (g ^ n) x := by
  rw [weightedTranslation_def, forwardProduct_def, diracConv_def]
  exact MeasureTheory.weightedTranslationLp_pow_ae_eq ϑ p g w
    w.aestronglyMeasurable w.eLpNorm_top_ne_top n f

/-- Operator norm bound
$\Vert T_{g, w}^n\Vert \le \Vert\prod_{i=0}^{n-1} w * \delta_{g^i}\Vert_\infty$
for iterated powers of `weightedTranslation`. -/
theorem norm_weightedTranslation_pow_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (n : ℕ) :
    ‖weightedTranslation ϑ p g w ^ n‖ ≤
      (eLpNorm (forwardProduct g w n) ∞ ϑ).toReal := by
  rw [weightedTranslation_def, forwardProduct_def]
  exact MeasureTheory.norm_weightedTranslationLp_pow_le ϑ p g w
    w.aestronglyMeasurable w.eLpNorm_top_ne_top n

end WeightedTranslationsAndCocycles

/-! ### 4. Totalized-Default-Free `liminf` and Subsequence Characterizations -/

section LiminfAndSubsequences

/-- For a sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}^\infty$, $\liminf_{k \to \infty} u_k = 0$
if and only if there exists a strictly increasing subsequence $(u_{\varphi(k)})$ converging to
$0$. -/
theorem tendsto_subseq_zero_iff_ennreal_liminf_eq_zero (u : ℕ → ℝ≥0∞) :
    Filter.liminf u Filter.atTop = 0 ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    have hcl : MapClusterPt (0 : ℝ≥0∞) Filter.atTop u := by
      simpa [h] using (MapClusterPt.liminf (u := u) (f := Filter.atTop))
    exact Filter.subseq_tendsto_of_neBot hcl
  · rintro ⟨φ, hφ_mono, hφ_lim⟩
    have hle : Filter.map (u ∘ φ) Filter.atTop ≤ nhds (0 : ℝ≥0∞) ⊓ Filter.map u Filter.atTop :=
      le_inf hφ_lim (by rw [← Filter.map_map]; exact Filter.map_mono hφ_mono.tendsto_atTop)
    have hcl : MapClusterPt (0 : ℝ≥0∞) Filter.atTop u :=
      (Filter.map_neBot (f := Filter.atTop) (m := u ∘ φ)).mono hle
    exact le_antisymm (MapClusterPt.liminf_le hcl) bot_le

/-- Explicit characterization of `Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u` for real
sequences: $u$ is frequently bounded above along `Filter.atTop`. -/
lemma isCoboundedUnder_ge_atTop_iff (u : ℕ → ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u ↔
      ∃ M : ℝ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ u k ≤ M := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := h.frequently_le
    rw [Filter.frequently_atTop] at hM
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact Filter.IsCoboundedUnder.of_frequently_le (a := M) (Filter.frequently_atTop.mpr hM)

/-- For a nonnegative real sequence $u : \mathbb{N} \to \mathbb{R}$, guarding against the
totalized `sSup Set.univ = 0` default via `Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u`,
coboundedness together with $\liminf_{k \to \infty} u_k = 0$ is equivalent to the existence of a
strictly increasing subsequence $(u_{\varphi(k)})$ converging to $0$. -/
theorem tendsto_subseq_zero_iff_isCobounded_liminf_eq_zero (u : ℕ → ℝ) (hu : ∀ k : ℕ, 0 ≤ u k) :
    (Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u ∧ Filter.liminf u Filter.atTop = 0) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds 0) := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu)⟩
  constructor
  · rintro ⟨hcob, hlim⟩
    have hcl : MapClusterPt (0 : ℝ) Filter.atTop u := by
      simpa [hlim] using (MapClusterPt.liminf hcob hbdd)
    exact Filter.subseq_tendsto_of_neBot hcl
  · rintro ⟨φ, hφ_mono, hφ_lim⟩
    have hle : Filter.map (u ∘ φ) Filter.atTop ≤ nhds (0 : ℝ) ⊓ Filter.map u Filter.atTop :=
      le_inf hφ_lim (by rw [← Filter.map_map]; exact Filter.map_mono hφ_mono.tendsto_atTop)
    have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
      hφ_lim.isCoboundedUnder_ge.mono (hle.trans inf_le_right)
    have hcl : MapClusterPt (0 : ℝ) Filter.atTop u :=
      (Filter.map_neBot (f := Filter.atTop) (m := u ∘ φ)).mono hle
    exact ⟨hcob, le_antisymm (MapClusterPt.liminf_le hcl hbdd)
      (Filter.le_liminf_of_le hcob (Filter.eventually_map.mpr (Filter.Eventually.of_forall hu)))⟩

/-- For a sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}^\infty$,
$\liminf_{k \to \infty} u_k = \infty$ if and only if $u_k \to \infty$ in the order topology. -/
theorem ennreal_liminf_eq_top_iff_tendsto_nhds_top (u : ℕ → ℝ≥0∞) :
    Filter.liminf u Filter.atTop = ∞ ↔ Filter.Tendsto u Filter.atTop (nhds ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  simp only [Filter.eventually_atTop]
  constructor
  · intro h M
    by_contra! hno
    have hle : Filter.liminf u Filter.atTop ≤ M := by
      refine Filter.liminf_le_of_frequently_le' ?_
      rw [Filter.frequently_atTop]
      intro N
      exact hno N
    rw [h] at hle
    exact ENNReal.not_top_le_coe hle
  · intro h
    refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
    obtain ⟨N, hN⟩ := h (M + 1)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    exact ⟨N, fun n hn ↦ (ENNReal.coe_lt_coe.mpr (lt_add_one M)).le.trans (hN n hn).le⟩

/-- For an everywhere finite sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}^\infty$,
convergence $u_k \to \infty$ in $\mathbb{R}_{\ge 0}^\infty$ is equivalent to
$(u_k).\mathrm{toReal} \to +\infty$ in $\mathbb{R}$. -/
theorem tendsto_nhds_top_ennreal_iff_toReal {u : ℕ → ℝ≥0∞} (hu : ∀ k : ℕ, u k ≠ ∞) :
    Filter.Tendsto u Filter.atTop (nhds ∞) ↔
      Filter.Tendsto (fun k ↦ (u k).toReal) Filter.atTop Filter.atTop := by
  have hcongr : (fun k ↦ ENNReal.ofReal (u k).toReal) = u :=
    funext fun k ↦ ENNReal.ofReal_toReal (hu k)
  have h := ENNReal.tendsto_ofReal_nhds_top (f := fun k ↦ (u k).toReal) (l := Filter.atTop)
  simpa only [hcongr] using h

/-- For an everywhere finite sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}^\infty$,
convergence $u_k \to \infty$ is equivalent to $(u_k).\mathrm{toReal} \to +\infty$ in
$\mathbb{R}$. -/
theorem tendsto_atTop_ennreal_iff_toReal {u : ℕ → ℝ≥0∞} (hu : ∀ k : ℕ, u k ≠ ∞) :
    Filter.Tendsto u Filter.atTop (nhds ∞) ↔
      Filter.Tendsto (fun k ↦ (u k).toReal) Filter.atTop Filter.atTop :=
  tendsto_nhds_top_ennreal_iff_toReal hu

/-- For an everywhere finite sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}^\infty$,
$\liminf_{k \to \infty} u_k = \infty$ if and only if $(u_k).\mathrm{toReal} \to +\infty$ in
$\mathbb{R}$. -/
theorem ennreal_liminf_eq_top_iff_toReal {u : ℕ → ℝ≥0∞} (hu : ∀ k : ℕ, u k ≠ ∞) :
    Filter.liminf u Filter.atTop = ∞ ↔
      Filter.Tendsto (fun k ↦ (u k).toReal) Filter.atTop Filter.atTop :=
  (ennreal_liminf_eq_top_iff_tendsto_nhds_top u).trans (tendsto_nhds_top_ennreal_iff_toReal hu)

end LiminfAndSubsequences

end Papers.arxiv_2211_01623
