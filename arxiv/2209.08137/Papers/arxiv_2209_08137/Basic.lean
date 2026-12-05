module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Monetary Utility Functions on $C_b(X)$ Spaces: Basic Definitions and Properties

This module formalizes the foundational definitions and elementary properties of concave and
coherent monetary utility functions on the space $C_b(X)$ of bounded continuous real-valued
functions on a topological space $X$, together with the Fatou property and its characterization
via downward closure of the acceptability set. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_08137.IsConcaveMonetaryUtility`: concavity, positivity on $C_b^+(X)$,
  and cash additivity $u(f + a) = u(f) + a$.
- `Papers.arxiv_2209_08137.IsPositivelyHomogeneous` and
  `Papers.arxiv_2209_08137.IsCoherentMonetaryUtility`: positive homogeneity and coherent monetary
  utility functions.
- `Papers.arxiv_2209_08137.HasFatouProperty`: continuity along pointwise downward-converging
  sequences in $C_b(X)$, together with its equivalence to downward closure of the acceptability
  set (`IsConcaveMonetaryUtility.hasFatouProperty_iff_acceptSet_closed_downward`).
- `Papers.arxiv_2209_08137.acceptSet` and `Papers.arxiv_2209_08137.nonnegCone`: the
  acceptability set $\mathcal{A} = \{f \in C_b(X) \mid u(f) \ge 0\}$ and nonnegative cone
  $C_b^+(X)$, along with monotonicity, $1$-Lipschitz continuity, the cash-translation
  supremum formula, and convex-cone / closedness / normalization properties.
- `Papers.arxiv_2209_08137.limsup_apply_le_of_tendsto_of_bdd_of_penalty_rep`: upper
  semicontinuity along uniformly bounded pointwise convergent sequences from a penalty
  representation over probability measures.

## Source correspondence

- Definition 1 (`main.tex`, lines 165–174):
  `IsConcaveMonetaryUtility`, `IsPositivelyHomogeneous`, `IsCoherentMonetaryUtility`,
  `HasFatouProperty`, `acceptSet`, `nonnegCone`, `IsConcaveMonetaryUtility.isGreatest_acceptSet`,
  and `IsConcaveMonetaryUtility.eq_sSup_acceptSet`.
- Remark 1 (`main.tex`, lines 175–176):
  `limsup_apply_le_of_tendsto_of_bdd_of_penalty_rep`.
- Proposition 1 (`main.tex`, lines 178–186):
  `IsCoherentMonetaryUtility.convex_acceptSet`, `IsCoherentMonetaryUtility.smul_mem_acceptSet`,
  `IsConcaveMonetaryUtility.acceptSet_add_nonnegCone`,
  `IsConcaveMonetaryUtility.mem_acceptSet_of_le`, `IsCoherentMonetaryUtility.abs_apply_le_norm`,
  `HasFatouProperty.mem_acceptSet_of_antitone_tendsto`,
  `IsConcaveMonetaryUtility.isClosed_acceptSet`, and
  `IsCoherentMonetaryUtility.neg_one_notMem_acceptSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_08137

open BoundedContinuousFunction Filter MeasureTheory Topology
open scoped ENNReal Pointwise

section Definitions

/-- The cone `{f : X →ᵇ ℝ | 0 ≤ f}` of nonnegative bounded continuous functions on `X`. -/
def nonnegCone (X : Type*) [TopologicalSpace X] : Set (X →ᵇ ℝ) :=
  {f | 0 ≤ f}

/-- Membership characterization for `nonnegCone`. -/
@[simp]
theorem mem_nonnegCone_iff {X : Type*} [TopologicalSpace X] {f : X →ᵇ ℝ} :
    f ∈ nonnegCone X ↔ 0 ≤ f :=
  Iff.rfl

variable {X : Type*} [TopologicalSpace X]

/-- A real-valued functional `u` on `X →ᵇ ℝ` is a concave monetary utility function if it is
concave on the whole space, nonnegative on nonnegative functions, and cash-additive:
`u (f + const X a) = u f + a` for all `f : X →ᵇ ℝ` and `a : ℝ`. -/
structure IsConcaveMonetaryUtility (u : (X →ᵇ ℝ) → ℝ) : Prop where
  /-- Concavity of `u` on `X →ᵇ ℝ`. -/
  concave : ConcaveOn ℝ Set.univ u
  /-- Positivity of `u` on the nonnegative cone of `X →ᵇ ℝ`. -/
  nonneg_of_nonneg : ∀ f : X →ᵇ ℝ, 0 ≤ f → 0 ≤ u f
  /-- Cash additivity under constant shifts. -/
  translate : ∀ (f : X →ᵇ ℝ) (a : ℝ), u (f + BoundedContinuousFunction.const X a) = u f + a

/-- A real-valued functional `u` on `X →ᵇ ℝ` is positively homogeneous if `u (c • f) = c * u f`
for every `f : X →ᵇ ℝ` and every nonnegative scalar `c : ℝ`. -/
def IsPositivelyHomogeneous (u : (X →ᵇ ℝ) → ℝ) : Prop :=
  ∀ (f : X →ᵇ ℝ) (c : ℝ), 0 ≤ c → u (c • f) = c * u f

/-- Unfolding lemma for `IsPositivelyHomogeneous`. -/
theorem isPositivelyHomogeneous_iff (u : (X →ᵇ ℝ) → ℝ) :
    IsPositivelyHomogeneous u ↔ ∀ (f : X →ᵇ ℝ) (c : ℝ), 0 ≤ c → u (c • f) = c * u f :=
  Iff.rfl

/-- A real-valued functional `u` on `X →ᵇ ℝ` is a coherent monetary utility function if it is a
concave monetary utility function that is also positively homogeneous. -/
structure IsCoherentMonetaryUtility (u : (X →ᵇ ℝ) → ℝ) : Prop
    extends IsConcaveMonetaryUtility u where
  /-- Positive homogeneity of `u`. -/
  posHom : IsPositivelyHomogeneous u

/-- A functional `u` on `X →ᵇ ℝ` has the Fatou property if `u (f n) → u f₀` whenever
`(f n)` is an antitone sequence in `X →ᵇ ℝ` converging pointwise to `f₀ : X →ᵇ ℝ`. -/
def HasFatouProperty (u : (X →ᵇ ℝ) → ℝ) : Prop :=
  ∀ (f : ℕ → (X →ᵇ ℝ)) (f₀ : X →ᵇ ℝ),
    Antitone f →
    (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) →
    Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (u f₀))

/-- Unfolding lemma for `HasFatouProperty`. -/
theorem hasFatouProperty_iff (u : (X →ᵇ ℝ) → ℝ) :
    HasFatouProperty u ↔
      ∀ (f : ℕ → (X →ᵇ ℝ)) (f₀ : X →ᵇ ℝ),
        Antitone f →
        (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) →
        Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (u f₀)) :=
  Iff.rfl

/-- The acceptability set `{f : X →ᵇ ℝ | 0 ≤ u f}` associated with a utility functional `u`. -/
def acceptSet (u : (X →ᵇ ℝ) → ℝ) : Set (X →ᵇ ℝ) :=
  {f | 0 ≤ u f}

/-- Membership characterization for `acceptSet`. -/
@[simp]
theorem mem_acceptSet_iff {u : (X →ᵇ ℝ) → ℝ} {f : X →ᵇ ℝ} :
    f ∈ acceptSet u ↔ 0 ≤ u f :=
  Iff.rfl

end Definitions

section ConcaveProperties

variable {X : Type*} [TopologicalSpace X] {u : (X →ᵇ ℝ) → ℝ}

/-- A concave monetary utility function takes a nonnegative value at `0`. -/
theorem IsConcaveMonetaryUtility.nonneg_zero (hu : IsConcaveMonetaryUtility u) :
    0 ≤ u 0 :=
  hu.nonneg_of_nonneg 0 le_rfl

/-- Every concave monetary utility function is monotone with respect to the pointwise order on
`X →ᵇ ℝ` (without assuming positive homogeneity). -/
theorem IsConcaveMonetaryUtility.monotone (hu : IsConcaveMonetaryUtility u)
    {f g : X →ᵇ ℝ} (hfg : f ≤ g) : u f ≤ u g := by
  have hsmul_nonneg : ∀ {c : ℝ} {h : X →ᵇ ℝ}, 0 ≤ c → 0 ≤ h → 0 ≤ c • h := by
    intro c h hc hh x
    exact mul_nonneg hc (hh x)
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) ^ 2 * u f ≤ u g + ε * (2 - ε) * ‖g‖ := by
    intro ε hε0 hε1
    have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
    have hsum1 : (1 - ε) + ε = 1 := sub_add_cancel 1 ε
    have hdiff_nonneg : 0 ≤ ((1 - ε) / ε) • (g - f) :=
      hsmul_nonneg (div_nonneg h1ε hε0.le) (sub_nonneg.mpr hfg)
    have hcomb1 : (1 - ε) • f + ε • (((1 - ε) / ε) • (g - f)) = (1 - ε) • g := by
      rw [smul_smul, mul_div_cancel₀ _ hε0.ne', ← smul_add, add_sub_cancel]
    have hconc1 := hu.concave.2 (Set.mem_univ f)
      (Set.mem_univ (((1 - ε) / ε) • (g - f))) h1ε hε0.le hsum1
    rw [hcomb1, smul_eq_mul, smul_eq_mul] at hconc1
    have hpos1 : 0 ≤ ε * u (((1 - ε) / ε) • (g - f)) :=
      mul_nonneg hε0.le (hu.nonneg_of_nonneg _ hdiff_nonneg)
    have hbound1 : (1 - ε) * u f ≤ u ((1 - ε) • g) := by linarith
    have hg_shift_nonneg : 0 ≤ g + BoundedContinuousFunction.const X ‖g‖ := by
      intro x
      have hx : -‖g‖ ≤ g x := (abs_le.mp (norm_coe_le_norm g x)).1
      change 0 ≤ g x + ‖g‖
      linarith
    have h2ε : 0 ≤ 2 - ε := by linarith
    have hpos2 : 0 ≤ u ((2 - ε) • (g + BoundedContinuousFunction.const X ‖g‖)) :=
      hu.nonneg_of_nonneg _ (hsmul_nonneg h2ε hg_shift_nonneg)
    have hcomb2 :
        (1 - ε) • ((1 - ε) • g) +
          ε • ((2 - ε) • (g + BoundedContinuousFunction.const X ‖g‖)) =
          g + BoundedContinuousFunction.const X (ε * (2 - ε) * ‖g‖) := by
      ext x
      change (1 - ε) * ((1 - ε) * g x) + ε * ((2 - ε) * (g x + ‖g‖)) =
        g x + ε * (2 - ε) * ‖g‖
      ring
    have hconc2 := hu.concave.2 (Set.mem_univ ((1 - ε) • g))
      (Set.mem_univ ((2 - ε) • (g + BoundedContinuousFunction.const X ‖g‖))) h1ε hε0.le hsum1
    rw [hcomb2, hu.translate, smul_eq_mul, smul_eq_mul] at hconc2
    have hprod : (1 - ε) ^ 2 * u f ≤ (1 - ε) * u ((1 - ε) • g) := by
      calc
        (1 - ε) ^ 2 * u f = (1 - ε) * ((1 - ε) * u f) := by ring
        _ ≤ (1 - ε) * u ((1 - ε) • g) := mul_le_mul_of_nonneg_left hbound1 h1ε
    have hpos2' : 0 ≤ ε * u ((2 - ε) • (g + BoundedContinuousFunction.const X ‖g‖)) :=
      mul_nonneg hε0.le hpos2
    linarith
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [ε]
    push_cast
    ring
  have h_lhs : Filter.Tendsto (fun n ↦ (1 - ε n) ^ 2 * u f) Filter.atTop (nhds (u f)) := by
    have h1 : Filter.Tendsto (fun n ↦ (1 - ε n) ^ 2 * u f) Filter.atTop
        (nhds ((1 - 0) ^ 2 * u f)) :=
      ((tendsto_const_nhds.sub hε_tend).pow 2).mul tendsto_const_nhds
    simpa using h1
  have h_rhs : Filter.Tendsto (fun n ↦ u g + ε n * (2 - ε n) * ‖g‖) Filter.atTop (nhds (u g)) := by
    have h1 : Filter.Tendsto (fun n ↦ u g + ε n * (2 - ε n) * ‖g‖) Filter.atTop
        (nhds (u g + 0 * (2 - 0) * ‖g‖)) :=
      tendsto_const_nhds.add ((hε_tend.mul (tendsto_const_nhds.sub hε_tend)).mul tendsto_const_nhds)
    simpa using h1
  refine le_of_tendsto_of_tendsto' h_lhs h_rhs fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hε0 : 0 < ε n := one_div_pos.mpr hn_pos
  have hε1 : ε n < 1 := by
    rw [div_lt_one hn_pos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hstep (ε n) hε0 hε1

/-- A concave monetary utility function sends antitone sequences in `X →ᵇ ℝ` to antitone real
sequences. -/
theorem IsConcaveMonetaryUtility.antitone_apply (hu : IsConcaveMonetaryUtility u)
    {f : ℕ → (X →ᵇ ℝ)} (hant : Antitone f) :
    Antitone (fun n ↦ u (f n)) :=
  fun _ _ hmn ↦ hu.monotone (hant hmn)

/-- Under the Fatou property and concavity/monotonicity, an antitone sequence `f n` converging
pointwise to `f₀` satisfies both `Antitone (fun n ↦ u (f n))` and `u (f n) → u f₀`. -/
theorem HasFatouProperty.antitone_apply (hfatou : HasFatouProperty u)
    (hu : IsConcaveMonetaryUtility u) {f : ℕ → (X →ᵇ ℝ)} {f₀ : X →ᵇ ℝ}
    (hant : Antitone f)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Antitone (fun n ↦ u (f n)) ∧
      Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds (u f₀)) :=
  ⟨hu.antitone_apply hant, hfatou f f₀ hant htend⟩

/-- Every concave monetary utility function is `1`-Lipschitz: `|u f - u g| ≤ dist f g`. -/
theorem IsConcaveMonetaryUtility.abs_sub_le_dist (hu : IsConcaveMonetaryUtility u)
    (f g : X →ᵇ ℝ) : |u f - u g| ≤ dist f g := by
  have hle : ∀ p q : X →ᵇ ℝ, p ≤ q + BoundedContinuousFunction.const X (dist p q) := by
    intro p q x
    have hx : p x - q x ≤ dist p q :=
      (abs_le.mp (by simpa [Real.dist_eq] using dist_coe_le_dist (f := p) (g := q) x)).2
    change p x ≤ q x + dist p q
    linarith
  have h1 : u f - u g ≤ dist f g := by
    have h := hu.monotone (hle f g)
    rw [hu.translate] at h
    linarith
  have h2 : u g - u f ≤ dist f g := by
    have h := hu.monotone (hle g f)
    rw [hu.translate, dist_comm] at h
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Every concave monetary utility function is continuous with respect to the uniform norm. -/
theorem IsConcaveMonetaryUtility.continuous (hu : IsConcaveMonetaryUtility u) :
    Continuous u := by
  refine LipschitzWith.continuous (K := 1) ?_
  intro f g
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hu.abs_sub_le_dist f g)

/-- For any `f : X →ᵇ ℝ`, `u f` is the greatest real number `a` such that
`f - BoundedContinuousFunction.const X a ∈ acceptSet u`. -/
theorem IsConcaveMonetaryUtility.isGreatest_acceptSet (hu : IsConcaveMonetaryUtility u)
    (f : X →ᵇ ℝ) :
    IsGreatest {a : ℝ | f - BoundedContinuousFunction.const X a ∈ acceptSet u} (u f) := by
  have hsub : ∀ a : ℝ,
      f - BoundedContinuousFunction.const X a = f + BoundedContinuousFunction.const X (-a) := by
    intro a
    ext x
    simp [sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, mem_acceptSet_iff, hsub, hu.translate]
    linarith
  · intro a ha
    simp only [Set.mem_ofPred_eq, mem_acceptSet_iff, hsub, hu.translate] at ha
    linarith

/-- Cash-translation supremum formula: `u f = sSup {a : ℝ | f - const X a ∈ acceptSet u}`. -/
theorem IsConcaveMonetaryUtility.eq_sSup_acceptSet (hu : IsConcaveMonetaryUtility u)
    (f : X →ᵇ ℝ) :
    u f = sSup {a : ℝ | f - BoundedContinuousFunction.const X a ∈ acceptSet u} :=
  (hu.isGreatest_acceptSet f).csSup_eq.symm

end ConcaveProperties

section Proposition1

variable {X : Type*} [TopologicalSpace X] {u : (X →ᵇ ℝ) → ℝ}

/-- A coherent monetary utility function satisfies `u 0 = 0`. -/
theorem IsCoherentMonetaryUtility.map_zero (hu : IsCoherentMonetaryUtility u) :
    u 0 = 0 := by
  have h := hu.posHom 0 0 le_rfl
  simpa using h

/-- The acceptability set of a concave monetary utility function is convex. -/
theorem IsConcaveMonetaryUtility.convex_acceptSet (hu : IsConcaveMonetaryUtility u) :
    Convex ℝ (acceptSet u) := by
  intro f hf g hg a b ha hb hab
  rw [mem_acceptSet_iff] at hf hg ⊢
  have hconc := hu.concave.2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hconc
  have hnonneg : 0 ≤ a * u f + b * u g := add_nonneg (mul_nonneg ha hf) (mul_nonneg hb hg)
  exact le_trans hnonneg hconc

/-- The acceptability set of a coherent monetary utility function is convex. -/
theorem IsCoherentMonetaryUtility.convex_acceptSet (hu : IsCoherentMonetaryUtility u) :
    Convex ℝ (acceptSet u) :=
  hu.toIsConcaveMonetaryUtility.convex_acceptSet

/-- The acceptability set of a coherent monetary utility function is closed under nonnegative
scalar multiplication. -/
theorem IsCoherentMonetaryUtility.smul_mem_acceptSet (hu : IsCoherentMonetaryUtility u)
    {c : ℝ} (hc : 0 ≤ c) {f : X →ᵇ ℝ} (hf : f ∈ acceptSet u) :
    c • f ∈ acceptSet u := by
  rw [mem_acceptSet_iff] at hf ⊢
  rw [hu.posHom f c hc]
  exact mul_nonneg hc hf

/-- The nonnegative cone `nonnegCone X` is contained in `acceptSet u`. -/
theorem IsConcaveMonetaryUtility.nonnegCone_subset_acceptSet (hu : IsConcaveMonetaryUtility u) :
    nonnegCone X ⊆ acceptSet u :=
  fun f hf ↦ hu.nonneg_of_nonneg f hf

/-- Adding a nonnegative bounded continuous function preserves membership in `acceptSet u`. -/
theorem IsConcaveMonetaryUtility.add_nonneg_mem_acceptSet (hu : IsConcaveMonetaryUtility u)
    {f g : X →ᵇ ℝ} (hf : f ∈ acceptSet u) (hg : 0 ≤ g) :
    f + g ∈ acceptSet u := by
  rw [mem_acceptSet_iff] at hf ⊢
  have hle : f ≤ f + g := fun x ↦ by
    have hgx : (0 : ℝ) ≤ g x := hg x
    change f x ≤ f x + g x
    linarith
  exact le_trans hf (hu.monotone hle)

/-- `acceptSet u + nonnegCone X = acceptSet u`. -/
theorem IsConcaveMonetaryUtility.acceptSet_add_nonnegCone (hu : IsConcaveMonetaryUtility u) :
    acceptSet u + nonnegCone X = acceptSet u := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    exact hu.add_nonneg_mem_acceptSet hf hg
  · intro f hf
    exact ⟨f, hf, 0, mem_nonnegCone_iff.mpr le_rfl, add_zero f⟩

/-- `acceptSet u` is upward closed: if `f ∈ acceptSet u` and `f ≤ g`, then `g ∈ acceptSet u`. -/
theorem IsConcaveMonetaryUtility.mem_acceptSet_of_le (hu : IsConcaveMonetaryUtility u)
    {f g : X →ᵇ ℝ} (hf : f ∈ acceptSet u) (hfg : f ≤ g) :
    g ∈ acceptSet u :=
  le_trans hf (hu.monotone hfg)

/-- For a coherent monetary utility function, `|u f| ≤ ‖f‖` for every `f : X →ᵇ ℝ`. -/
theorem IsCoherentMonetaryUtility.abs_apply_le_norm (hu : IsCoherentMonetaryUtility u)
    (f : X →ᵇ ℝ) : |u f| ≤ ‖f‖ := by
  have h := hu.toIsConcaveMonetaryUtility.abs_sub_le_dist f 0
  rw [hu.map_zero, sub_zero, dist_zero_right] at h
  exact h

/-- Under the Fatou property, `acceptSet u` is closed under pointwise limits of antitone
sequences. -/
theorem HasFatouProperty.mem_acceptSet_of_antitone_tendsto (hfatou : HasFatouProperty u)
    {f : ℕ → (X →ᵇ ℝ)} {f₀ : X →ᵇ ℝ} (hfA : ∀ n, f n ∈ acceptSet u) (hant : Antitone f)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    f₀ ∈ acceptSet u :=
  ge_of_tendsto' (hfatou f f₀ hant htend) hfA

/-- For a concave monetary utility function `u`, the Fatou property holds if and only if
`acceptSet u` is closed under pointwise limits of antitone sequences in `X →ᵇ ℝ`. -/
theorem IsConcaveMonetaryUtility.hasFatouProperty_iff_acceptSet_closed_downward
    (hu : IsConcaveMonetaryUtility u) :
    HasFatouProperty u ↔
      ∀ (f : ℕ → (X →ᵇ ℝ)) (f₀ : X →ᵇ ℝ),
        (∀ n, f n ∈ acceptSet u) →
        Antitone f →
        (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) →
        f₀ ∈ acceptSet u := by
  refine ⟨fun hfatou f f₀ hfA hant htend ↦
    hfatou.mem_acceptSet_of_antitone_tendsto hfA hant htend, ?_⟩
  intro hclosed f f₀ hant htend
  have ha_ant : Antitone (fun n ↦ u (f n)) := hu.antitone_apply hant
  have hf0_le : ∀ n, f₀ ≤ f n := fun n x ↦
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hant hm x⟩)
  have hb_below : BddBelow (Set.range (fun n ↦ u (f n))) := by
    refine ⟨u f₀, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hu.monotone (hf0_le n)
  set L : ℝ := ⨅ n, u (f n)
  have htend_L : Filter.Tendsto (fun n ↦ u (f n)) Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf ha_ant hb_below
  let g : ℕ → (X →ᵇ ℝ) := fun n ↦ f n - BoundedContinuousFunction.const X L
  have hg_sub : ∀ h : X →ᵇ ℝ,
      h - BoundedContinuousFunction.const X L = h + BoundedContinuousFunction.const X (-L) := by
    intro h
    ext x
    simp [sub_eq_add_neg]
  have hgA : ∀ n, g n ∈ acceptSet u := by
    intro n
    rw [mem_acceptSet_iff]
    dsimp only [g]
    rw [hg_sub, hu.translate]
    have hL : L ≤ u (f n) := ciInf_le hb_below n
    linarith
  have hg_ant : Antitone g := by
    intro m n hmn x
    change f n x - L ≤ f m x - L
    exact sub_le_sub_right (hant hmn x) L
  have hg_tend : ∀ x, Filter.Tendsto (fun n ↦ g n x) Filter.atTop
      (nhds ((f₀ - BoundedContinuousFunction.const X L) x)) := by
    intro x
    change Filter.Tendsto (fun n ↦ f n x - L) Filter.atTop (nhds (f₀ x - L))
    exact (htend x).sub tendsto_const_nhds
  have hf0_mem := hclosed g (f₀ - BoundedContinuousFunction.const X L) hgA hg_ant hg_tend
  rw [mem_acceptSet_iff, hg_sub, hu.translate] at hf0_mem
  have hL_le_uf0 : L ≤ u f₀ := by linarith
  have huf0_le_L : u f₀ ≤ L :=
    le_ciInf fun n ↦ hu.monotone (hf0_le n)
  have hEq : L = u f₀ := le_antisymm hL_le_uf0 huf0_le_L
  rwa [← hEq]

/-- The acceptability set `acceptSet u` is closed in `X →ᵇ ℝ` for the uniform norm topology. -/
theorem IsConcaveMonetaryUtility.isClosed_acceptSet (hu : IsConcaveMonetaryUtility u) :
    IsClosed (acceptSet u) :=
  isClosed_Ici.preimage hu.continuous

/-- The constant function `-1` does not belong to `acceptSet u` for a coherent monetary utility
function `u`. -/
theorem IsCoherentMonetaryUtility.neg_one_notMem_acceptSet (hu : IsCoherentMonetaryUtility u) :
    -BoundedContinuousFunction.const X 1 ∉ acceptSet u := by
  rw [mem_acceptSet_iff]
  have hconst : -BoundedContinuousFunction.const X (1 : ℝ) =
      (0 : X →ᵇ ℝ) + BoundedContinuousFunction.const X (-1) := by
    ext x
    simp
  rw [hconst, hu.translate, hu.map_zero]
  norm_num

end Proposition1

section Remark1

/-- If `u` admits a penalty representation over a nonempty set `S` of probability measures on `X`,
then `Filter.limsup (fun n ↦ u (f n)) Filter.atTop ≤ u f₀` for every uniformly bounded sequence
`(f n)` in `X →ᵇ ℝ` converging pointwise to `f₀ : X →ᵇ ℝ`. -/
theorem limsup_apply_le_of_tendsto_of_bdd_of_penalty_rep
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : (X →ᵇ ℝ) → ℝ}
    {S : Set (MeasureTheory.ProbabilityMeasure X)} (hS : S.Nonempty)
    {c : MeasureTheory.ProbabilityMeasure X → ℝ≥0∞}
    (hrep : ∀ g : X →ᵇ ℝ,
      (u g : EReal) = ⨅ μ ∈ S, ((∫ x, g x ∂μ : ℝ) : EReal) + (c μ : EReal))
    {f : ℕ → (X →ᵇ ℝ)} {f₀ : X →ᵇ ℝ}
    (hbdd : ∃ M : ℝ, ∀ n x, |f n x| ≤ M)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Filter.limsup (fun n ↦ u (f n)) Filter.atTop ≤ u f₀ := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨μ₀, hμ₀⟩ := hS
  have hint_le : ∀ (μ : ProbabilityMeasure X) (n : ℕ), |∫ x, f n x ∂μ| ≤ M := by
    intro μ n
    calc
      |∫ x, f n x ∂μ| ≤ ∫ x, |f n x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, M ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const M) ?_
          exact Filter.Eventually.of_forall fun x ↦ hM n x
      _ = M := by simp
  have hlow : ∀ n : ℕ, -M ≤ u (f n) := by
    intro n
    suffices hE : ((-M : ℝ) : EReal) ≤ (u (f n) : EReal) from EReal.coe_le_coe_iff.mp hE
    rw [hrep (f n)]
    refine le_iInf₂ fun μ _ ↦ ?_
    have h1 : ((-M : ℝ) : EReal) ≤ ((∫ x, f n x ∂μ : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (abs_le.mp (hint_le μ n)).1
    calc
      ((-M : ℝ) : EReal) = ((-M : ℝ) : EReal) + 0 := (add_zero _).symm
      _ ≤ ((∫ x, f n x ∂μ : ℝ) : EReal) + (c μ : EReal) :=
          add_le_add h1 (EReal.coe_ennreal_nonneg (c μ))
  have hex_fin : ∃ μ₁ ∈ S, c μ₁ ≠ ⊤ := by
    by_contra! hall
    have htop : (u f₀ : EReal) = ⊤ := by
      rw [hrep f₀]
      refine iInf₂_eq_top.mpr fun μ hμ ↦ ?_
      simp [hall μ hμ]
    exact EReal.coe_ne_top (u f₀) htop
  obtain ⟨μ₁, hμ₁S, hμ₁c⟩ := hex_fin
  have hhigh : ∀ n : ℕ, u (f n) ≤ M + (c μ₁).toReal := by
    intro n
    suffices hE : (u (f n) : EReal) ≤ ((M + (c μ₁).toReal : ℝ) : EReal) from
      EReal.coe_le_coe_iff.mp hE
    rw [hrep (f n)]
    refine iInf₂_le_of_le μ₁ hμ₁S ?_
    have h1 : ((∫ x, f n x ∂μ₁ : ℝ) : EReal) ≤ (M : EReal) :=
      EReal.coe_le_coe_iff.mpr (abs_le.mp (hint_le μ₁ n)).2
    have hc1 : ((c μ₁).toReal : EReal) = (c μ₁ : EReal) := EReal.coe_ennreal_toReal hμ₁c
    calc
      ((∫ x, f n x ∂μ₁ : ℝ) : EReal) + (c μ₁ : EReal)
          ≤ (M : EReal) + ((c μ₁).toReal : EReal) := by rw [← hc1]; exact add_le_add h1 le_rfl
      _ = ((M + (c μ₁).toReal : ℝ) : EReal) := (EReal.coe_add M (c μ₁).toReal).symm
  have hcobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ u (f n)) :=
    isCoboundedUnder_le_of_eventually_le Filter.atTop (Filter.Eventually.of_forall hlow)
  have hbdd_top : IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ u (f n)) :=
    ⟨M + (c μ₁).toReal, Filter.eventually_map.mpr (Filter.Eventually.of_forall hhigh)⟩
  refine (Filter.limsup_le_iff hcobdd hbdd_top).mpr fun r hr ↦ ?_
  have hrE : (u f₀ : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr hr
  rw [hrep f₀] at hrE
  obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp hrE
  obtain ⟨hμS, hμ_lt⟩ := iInf_lt_iff.mp hμ
  have hμc : c μ ≠ ⊤ := by
    intro htop
    simp [htop] at hμ_lt
  have hμ_lt_real : ∫ x, f₀ x ∂μ + (c μ).toReal < r := by
    have hc_eq : ((c μ).toReal : EReal) = (c μ : EReal) := EReal.coe_ennreal_toReal hμc
    rw [← hc_eq, ← EReal.coe_add] at hμ_lt
    exact EReal.coe_lt_coe_iff.mp hμ_lt
  have hint_tend : Filter.Tendsto (fun n ↦ ∫ x, f n x ∂μ) Filter.atTop
      (nhds (∫ x, f₀ x ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (f n).continuous.aestronglyMeasurable) (integrable_const M)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM n x)
      (Filter.Eventually.of_forall htend)
  have hshift_tend : Filter.Tendsto (fun n ↦ ∫ x, f n x ∂μ + (c μ).toReal) Filter.atTop
      (nhds (∫ x, f₀ x ∂μ + (c μ).toReal)) :=
    hint_tend.add tendsto_const_nhds
  filter_upwards [hshift_tend.eventually (gt_mem_nhds hμ_lt_real)] with n hn
  have hE_le : (u (f n) : EReal) ≤ ((∫ x, f n x ∂μ + (c μ).toReal : ℝ) : EReal) := by
    rw [hrep (f n), EReal.coe_add, EReal.coe_ennreal_toReal hμc]
    exact iInf₂_le μ hμS
  exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hE_le (EReal.coe_lt_coe_iff.mpr hn))

end Remark1

end Papers.arxiv_2209_08137
