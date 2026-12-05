module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Topology.Dimension.InductiveDimension

import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Relative Distality, Regional Proximality, Enveloping Lifting, and Subshift Centralizers

This module develops the topological-dynamics infrastructure required for Section 6 of
Sebastián Donoso, Alejandro Maass, and Samuel Petite, *A geometric framework for asymptoticity
and expansivity in topological dynamics* (`arXiv:2210.00115`):

1. **Factor maps, fiber relations, and relative equicontinuity/distality**:
   `Papers.arxiv_2210_00115.IsFactorMap`, `Papers.arxiv_2210_00115.fiberRel`,
   `Papers.arxiv_2210_00115.IsEquicontinuousFactor`,
   `Papers.arxiv_2210_00115.IsDistalFactor`, `Papers.arxiv_2210_00115.relRegionallyProximal`,
   `Papers.arxiv_2210_00115.orbitClosureRel`, and trivial-factor equivalences with
   `MulAction.IsEquicontinuous` and `MulAction.IsDistal`.
2. **Relative regionally proximal characterization**:
   `isEquicontinuousFactor_iff_relRegionallyProximal_eq_diagonal` (Auslander's
   criterion $\mathbf{RP}(\pi) = \Delta_X$ for equicontinuous extensions of compact metric
   systems) and
   `Papers.arxiv_2210_00115.relRegionallyProximal_subset_diagonal_of_isClosed_orbitClosureRel`.
3. **Ellis enveloping semigroup factor lifting and distal extensions**:
   `Papers.arxiv_2210_00115.ellisFactorMap` (induced continuous surjective monoid homomorphism
   $\pi_* : E(G, X) \to E(G, Y)$), lifting of minimal idempotents, and
   `isAlmostPeriodicPt_fiberRel_of_isDistalFactor` (distal extensions over pointwise
   almost periodic bases have pointwise almost periodic fiber product $R_\pi$).
4. **Subshift centralizer discreteness and finiteness**:
   left shift action on `SymbolicDynamics.FullShift.MulSubshift A G`, uniform separation of the
   shift centralizer in `X ≃ₜ X` (`exists_uniform_sep_centralizer_subshift`), distality from
   finite orbits (`isDistal_of_finite_orbits`), and finiteness of equicontinuous uniformly
   discrete subgroups of homeomorphisms (`finite_of_isEquicontinuous_of_uniform_sep`).

## Main declarations

- `Papers.arxiv_2210_00115.IsFactorMap`, `Papers.arxiv_2210_00115.fiberRel`,
  `Papers.arxiv_2210_00115.IsEquicontinuousFactor`,
  `Papers.arxiv_2210_00115.IsDistalFactor`, `Papers.arxiv_2210_00115.relRegionallyProximal`,
  `Papers.arxiv_2210_00115.orbitClosureRel`.
- `Papers.arxiv_2210_00115.isEquicontinuousFactor_iff_relRegionallyProximal_eq_diagonal`,
  `Papers.arxiv_2210_00115.IsEquicontinuousFactor.isDistalFactor`,
  `Papers.arxiv_2210_00115.isEquicontinuousFactor_iff_isEquicontinuous`,
  `Papers.arxiv_2210_00115.isDistalFactor_iff_isDistal`.
- `Papers.arxiv_2210_00115.ellisFactorMap`,
  `Papers.arxiv_2210_00115.isAlmostPeriodicPt_fiberRel_of_isDistalFactor`,
  `Papers.arxiv_2210_00115.relRegionallyProximal_subset_diagonal_of_isClosed_orbitClosureRel`.
- `Papers.arxiv_2210_00115.subshiftShiftHomeo`, `Papers.arxiv_2210_00115.subshiftShiftSubgroup`,
  `Papers.arxiv_2210_00115.exists_uniform_sep_centralizer_subshift`,
  `Papers.arxiv_2210_00115.isDistal_of_finite_orbits`,
  `Papers.arxiv_2210_00115.finite_of_isEquicontinuous_of_uniform_sep`.

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Section 6 (`\label{sec:Cantor_dynamics}`): definitions of equicontinuous factor, distal factor,
  $\mathbf{RP}(\pi)$, orbit-closure relation $R$, Ellis semigroup factor lifting (used in
  `\label{cor:factor_distals_are_equicontinuous}`), and shift-centralizer discreteness (used in
  `\label{cor:MeyerovitchSalo}`).
-/

@[expose] public section

open Filter Function Metric Set Topology UniformSpace
open scoped Pointwise Topology Uniformity

namespace Papers.arxiv_2210_00115

/-! ### Factor Maps, Fiber Relations, and Relative Dynamical Predicates -/

section FactorDefs

variable (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SMul G X] [SMul G Y]

/-- A factor map $\pi : (X, T, G) \to (Y, S, G)$ between topological dynamical systems is a
continuous, surjective, $G$-equivariant map. -/
def IsFactorMap (π : X → Y) : Prop :=
  Continuous π ∧ Surjective π ∧ ∀ g : G, ∀ x : X, π (g • x) = g • π x

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsFactorMap`. -/
lemma isFactorMap_def (π : X → Y) :
    IsFactorMap G π = (Continuous π ∧ Surjective π ∧ ∀ g : G, ∀ x : X, π (g • x) = g • π x) :=
  rfl

@[simp, grind =]
theorem isFactorMap_iff {π : X → Y} :
    IsFactorMap G π ↔ Continuous π ∧ Surjective π ∧ ∀ g : G, ∀ x : X, π (g • x) = g • π x :=
  Iff.rfl

end FactorDefs

section FiberRel

variable {G X Y : Type*}

/-- The fiber product relation $R_\pi = \{(x, y) \in X \times X \mid \pi(x) = \pi(y)\}$. -/
def fiberRel (π : X → Y) : Set (X × X) :=
  {p : X × X | π p.1 = π p.2}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.fiberRel`. -/
lemma fiberRel_def (π : X → Y) :
    fiberRel π = {p : X × X | π p.1 = π p.2} := rfl

@[simp, grind =]
theorem mem_fiberRel_iff {π : X → Y} {p : X × X} :
    p ∈ fiberRel π ↔ π p.1 = π p.2 := Iff.rfl

/-- `fiberRel π` is closed in `X × X` whenever `π` is continuous and `Y` is Hausdorff. -/
theorem isClosed_fiberRel [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ : Continuous π) :
    IsClosed (fiberRel π) :=
  isClosed_eq (hπ.comp continuous_fst) (hπ.comp continuous_snd)

/-- `fiberRel π` is compact when `X` is compact, `Y` is Hausdorff, and `π` is continuous. -/
theorem isCompact_fiberRel [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ : Continuous π) :
    IsCompact (fiberRel π) :=
  (isClosed_fiberRel hπ).isCompact

/-- `fiberRel π` is zero-dimensional whenever `X` is zero-dimensional. -/
theorem zeroDimensionalSpace_fiberRel [TopologicalSpace X] [ZeroDimensionalSpace X]
    (π : X → Y) : ZeroDimensionalSpace (fiberRel π) := by
  have : ZeroDimensionalSpace (X × X) := inferInstance
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  intro p U hU hpU
  rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
  obtain ⟨V, hVcl, hpV, hVW⟩ :=
    zeroDimensionalSpace_iff_forall_isOpen.mp this p.1 W hW hpU
  exact ⟨Subtype.val ⁻¹' V, hVcl.preimage continuous_subtype_val, hpV, preimage_mono hVW⟩

/-- The orbit-closure relation $R = \{(x, y) \in X \times X \mid y \in \overline{Gx}\}$. -/
def orbitClosureRel (G X : Type*) [TopologicalSpace X] [SMul G X] : Set (X × X) :=
  {p : X × X | p.2 ∈ closure (MulAction.orbit G p.1)}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.orbitClosureRel`. -/
lemma orbitClosureRel_def (G X : Type*) [TopologicalSpace X] [SMul G X] :
    orbitClosureRel G X = {p : X × X | p.2 ∈ closure (MulAction.orbit G p.1)} := rfl

@[simp, grind =]
theorem mem_orbitClosureRel_iff {G X : Type*} [TopologicalSpace X] [SMul G X] {p : X × X} :
    p ∈ orbitClosureRel G X ↔ p.2 ∈ closure (MulAction.orbit G p.1) := Iff.rfl

/-- Diagonal `MulAction` of `G` on the invariant fiber relation `fiberRel π`. -/
@[instance_reducible]
def fiberRelMulAction [Monoid G] [MulAction G X] [SMul G Y] {π : X → Y}
    (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) : MulAction G (fiberRel π) where
  smul g p := ⟨(g • p.1.1, g • p.1.2), by
    change π (g • p.1.1) = π (g • p.1.2)
    rw [heq, heq, p.2]⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul G p.1.1) (one_smul G p.1.2))
  mul_smul g₁ g₂ p := Subtype.ext (Prod.ext (mul_smul g₁ g₂ p.1.1) (mul_smul g₁ g₂ p.1.2))

/-- Continuity of `g • ·` on `fiberRel π`. -/
theorem continuousConstSMul_fiberRel [Monoid G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [SMul G Y] {π : X → Y}
    (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    @ContinuousConstSMul G (fiberRel π) _ (fiberRelMulAction heq).toSMul := by
  let _ : MulAction G (fiberRel π) := fiberRelMulAction heq
  refine ⟨fun g ↦ Continuous.subtype_mk ?_ _⟩
  exact ((continuous_const_smul g).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))

/-- Joint continuity of the `G`-action on `fiberRel π` when `G` acts jointly continuously on `X`. -/
theorem continuousSMul_fiberRel [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [SMul G Y] {π : X → Y}
    (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    let _ : SMul G (fiberRel π) := (fiberRelMulAction heq).toSMul
    ContinuousSMul G (fiberRel π) := by
  intro _
  refine ⟨Continuous.subtype_mk ?_ _⟩
  have h1 : Continuous (fun q : G × fiberRel π ↦ q.1 • q.2.1.1) :=
    continuous_smul.comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have h2 : Continuous (fun q : G × fiberRel π ↦ q.1 • q.2.1.2) :=
    continuous_smul.comp
      (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  exact h1.prodMk h2

end FiberRel

section RelativeMetricPredicates

variable (G : Type*) {X Y : Type*} [MetricSpace X] [SMul G X]

/-- A factor map $\pi : X \to Y$ is **equicontinuous** (an equicontinuous extension) if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) < \delta$ and $\pi(x) = \pi(y)$
imply $d(g \cdot x, g \cdot y) < \varepsilon$ for all $g \in G$. -/
def IsEquicontinuousFactor (π : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → π x = π y → ∀ g : G, dist (g • x) (g • y) < ε

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsEquicontinuousFactor`. -/
lemma isEquicontinuousFactor_def (π : X → Y) :
    IsEquicontinuousFactor G π =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → π x = π y → ∀ g : G, dist (g • x) (g • y) < ε) :=
  rfl

@[simp, grind =]
theorem isEquicontinuousFactor_iff {π : X → Y} :
    IsEquicontinuousFactor G π ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → π x = π y → ∀ g : G, dist (g • x) (g • y) < ε :=
  Iff.rfl

/-- A factor map $\pi : X \to Y$ is **distal** (a distal extension) if whenever $\pi(x) = \pi(y)$
and $x \neq y$, $\inf_{g \in G} d(g \cdot x, g \cdot y) > 0$, equivalently there exists
$\delta > 0$ such that $d(g \cdot x, g \cdot y) \ge \delta$ for all $g \in G$. -/
def IsDistalFactor (π : X → Y) : Prop :=
  ∀ x y : X, π x = π y → x ≠ y → ∃ δ > 0, ∀ g : G, δ ≤ dist (g • x) (g • y)

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsDistalFactor`. -/
lemma isDistalFactor_def (π : X → Y) :
    IsDistalFactor G π =
      (∀ x y : X, π x = π y → x ≠ y → ∃ δ > 0, ∀ g : G, δ ≤ dist (g • x) (g • y)) := rfl

@[simp, grind =]
theorem isDistalFactor_iff {π : X → Y} :
    IsDistalFactor G π ↔
      ∀ x y : X, π x = π y → x ≠ y → ∃ δ > 0, ∀ g : G, δ ≤ dist (g • x) (g • y) := Iff.rfl

/-- The $\pi$-regionally proximal relation $\mathbf{RP}(\pi) \subseteq X \times X$. -/
def relRegionallyProximal (π : X → Y) : Set (X × X) :=
  {p : X × X | ∀ ε > 0, ∃ x' y' : X, ∃ g : G,
    π x' = π y' ∧ dist p.1 x' < ε ∧ dist p.2 y' < ε ∧ dist (g • x') (g • y') < ε}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.relRegionallyProximal`. -/
lemma relRegionallyProximal_def (π : X → Y) :
    relRegionallyProximal G π =
      {p : X × X | ∀ ε > 0, ∃ x' y' : X, ∃ g : G,
        π x' = π y' ∧ dist p.1 x' < ε ∧ dist p.2 y' < ε ∧ dist (g • x') (g • y') < ε} := rfl

@[simp, grind =]
theorem mem_relRegionallyProximal_iff {π : X → Y} {p : X × X} :
    p ∈ relRegionallyProximal G π ↔
      ∀ ε > 0, ∃ x' y' : X, ∃ g : G,
        π x' = π y' ∧ dist p.1 x' < ε ∧ dist p.2 y' < ε ∧ dist (g • x') (g • y') < ε := Iff.rfl

end RelativeMetricPredicates

/-! ### Characterizations of Equicontinuous and Distal Factors -/

section RelativeChar

variable {G X Y : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- Equivalence between `IsDistalFactor` and non-existence of proximal pairs in fibers. -/
theorem isDistalFactor_iff_proximal {π : X → Y} :
    IsDistalFactor G π ↔ ∀ x y : X, π x = π y → MulAction.Proximal G x y → x = y := by
  constructor
  · intro hdist x y hπ hprox
    by_contra hne
    obtain ⟨δ, hδ, hsep⟩ := hdist x y hπ hne
    obtain ⟨g, hg⟩ := (MulAction.proximal_iff_forall_pos_exists_dist_lt).mp hprox δ hδ
    linarith [hsep g]
  · intro hprox x y hπ hne
    by_contra h
    push Not at h
    have hp : MulAction.Proximal G x y :=
      (MulAction.proximal_iff_forall_pos_exists_dist_lt).mpr fun ε hε ↦ h ε hε
    exact hne (hprox x y hπ hp)

/-- Equivalence between `IsDistalFactor` and positivity of $\inf_{g \in G} d(gx, gy)$. -/
theorem isDistalFactor_iff_iInf_pos {π : X → Y} :
    IsDistalFactor G π ↔
      ∀ x y : X, π x = π y → x ≠ y → 0 < ⨅ g : G, dist (g • x) (g • y) := by
  constructor
  · intro hdist x y hπ hne
    obtain ⟨δ, hδ, hsep⟩ := hdist x y hπ hne
    exact hδ.trans_le (le_ciInf hsep)
  · intro hinf x y hπ hne
    have hpos := hinf x y hπ hne
    refine ⟨⨅ g : G, dist (g • x) (g • y), hpos, fun g ↦ ?_⟩
    exact ciInf_le ⟨0, by rintro _ ⟨h, rfl⟩; exact dist_nonneg⟩ g

/-- The diagonal $\Delta_X$ is always contained in $\mathbf{RP}(\pi)$. -/
theorem diagonal_subset_relRegionallyProximal (π : X → Y) :
    Set.diagonal X ⊆ relRegionallyProximal G π := by
  rintro ⟨x, y⟩ hxy ε hε
  have hEq : x = y := by simpa only [Set.mem_diagonal_iff] using hxy
  subst hEq
  exact ⟨x, x, 1, rfl, by simpa using hε, by simpa using hε, by simpa using hε⟩

/-- Every equicontinuous factor map is distal. -/
theorem IsEquicontinuousFactor.isDistalFactor [SMul G Y] {π : X → Y}
    (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) (h : IsEquicontinuousFactor G π) :
    IsDistalFactor G π := by
  intro x y hπ hne
  have hdpos : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨δ, hδ, hcont⟩ := h (dist x y) hdpos
  refine ⟨δ, hδ, fun g ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hπg : π (g • x) = π (g • y) := by rw [heq, heq, hπ]
  have hback := hcont (g • x) (g • y) hlt hπg g⁻¹
  simp only [inv_smul_smul] at hback
  exact lt_irrefl _ hback

/-- **Auslander's regional proximality criterion**: for a compact metric $G$-system $X$ and a
$G$-equivariant map $\pi : X \to Y$, $\pi$ is equicontinuous if and only if
$\mathbf{RP}(\pi) = \Delta_X$. -/
theorem isEquicontinuousFactor_iff_relRegionallyProximal_eq_diagonal
    [CompactSpace X] [SMul G Y] {π : X → Y}
    (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    IsEquicontinuousFactor G π ↔ relRegionallyProximal G π = Set.diagonal X := by
  constructor
  · intro hequi
    refine subset_antisymm ?_ (diagonal_subset_relRegionallyProximal π)
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_diagonal_iff]
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨δ, hδ, hcont⟩ := hequi (dist x y / 3) (by positivity)
    set η := min δ (dist x y / 3)
    have hη : 0 < η := lt_min hδ (by positivity)
    obtain ⟨x', y', g, hπ', hxx', hyy', hgxgy⟩ := hxy η hη
    have hgx_lt : dist (g • x') (g • y') < δ := hgxgy.trans_le (min_le_left _ _)
    have hπg : π (g • x') = π (g • y') := by rw [heq, heq, hπ']
    have hx'y' : dist x' y' < dist x y / 3 := by
      simpa only [inv_smul_smul] using hcont (g • x') (g • y') hgx_lt hπg g⁻¹
    have h1 : dist x x' < dist x y / 3 := hxx'.trans_le (min_le_right _ _)
    have h2 : dist y y' < dist x y / 3 := hyy'.trans_le (min_le_right _ _)
    have htri1 : dist x y ≤ dist x y' + dist y' y := dist_triangle _ _ _
    have htri2 : dist x y' ≤ dist x x' + dist x' y' := dist_triangle _ _ _
    rw [dist_comm y' y] at htri1
    linarith
  · intro hRP
    by_contra hnot
    rw [isEquicontinuousFactor_iff] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hbad⟩ := hnot
    have hstep : ∀ n : ℕ, ∃ x y : X, ∃ g : G,
        dist x y < 1 / ((n : ℝ) + 1) ∧ π x = π y ∧ ε₀ ≤ dist (g • x) (g • y) := by
      intro n
      obtain ⟨x, y, hxy, hπ, g, hge⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x, y, g, hxy, hπ, hge⟩
    choose x y g hxy hπ hge using hstep
    obtain ⟨p, -, φ, hφ, hlim⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := X × X))
        (x := fun n ↦ (g n • x n, g n • y n)) (fun _ ↦ mem_univ _)
    have hp_dist : ε₀ ≤ dist p.1 p.2 := by
      have hdist_lim : Tendsto (fun k ↦ dist (g (φ k) • x (φ k)) (g (φ k) • y (φ k)))
          atTop (𝓝 (dist p.1 p.2)) :=
        ((continuous_fst.dist continuous_snd).tendsto p).comp hlim
      exact ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hge (φ k))
    have hp_ne : p.1 ≠ p.2 := fun heq_p ↦ by
      rw [heq_p, dist_self] at hp_dist; linarith
    have hp_RP : p ∈ relRegionallyProximal G π := by
      intro ε hε
      have hlim1 : Tendsto (fun k ↦ g (φ k) • x (φ k)) atTop (𝓝 p.1) :=
        (continuous_fst.tendsto p).comp hlim
      have hlim2 : Tendsto (fun k ↦ g (φ k) • y (φ k)) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto p).comp hlim
      have hev1 : ∀ᶠ k in atTop, dist p.1 (g (φ k) • x (φ k)) < ε := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim1) ε hε
        exact eventually_atTop.mpr ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk⟩
      have hev2 : ∀ᶠ k in atTop, dist p.2 (g (φ k) • y (φ k)) < ε := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim2) ε hε
        exact eventually_atTop.mpr ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hev3 : ∀ᶠ k in atTop, N ≤ φ k := Filter.tendsto_atTop.mp hφ.tendsto_atTop N
      obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
      refine ⟨g (φ k) • x (φ k), g (φ k) • y (φ k), (g (φ k))⁻¹, ?_, hk1, hk2, ?_⟩
      · rw [heq, heq, hπ (φ k)]
      · simp only [inv_smul_smul]
        have h1 : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hk3
        have h2 : 1 / ((φ k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h3 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
          nlinarith
        exact (hxy (φ k)).trans h2
    rw [hRP, Set.mem_diagonal_iff] at hp_RP
    exact hp_ne hp_RP

/-- For a trivial target (`[Subsingleton Y]`), `IsEquicontinuousFactor G π` is equivalent to
`MulAction.IsEquicontinuous G X` on a compact metric space `X`. -/
theorem isEquicontinuousFactor_iff_isEquicontinuous [CompactSpace X] [Subsingleton Y]
    (π : X → Y) :
    IsEquicontinuousFactor G π ↔ MulAction.IsEquicontinuous G X := by
  rw [MulAction.isEquicontinuous_iff_isUniformEquicontinuous,
    MulAction.isUniformEquicontinuous_iff, Metric.uniformEquicontinuous_iff,
    isEquicontinuousFactor_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hcont⟩ := h ε hε
    exact ⟨δ, hδ, fun x y hxy g ↦ hcont x y hxy (Subsingleton.elim _ _) g⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hcont⟩ := h ε hε
    exact ⟨δ, hδ, fun x y hxy _ g ↦ hcont x y hxy g⟩

/-- For a trivial target (`[Subsingleton Y]`), `IsDistalFactor G π` is equivalent to
`MulAction.IsDistal G X`. -/
theorem isDistalFactor_iff_isDistal [Subsingleton Y] (π : X → Y) :
    IsDistalFactor G π ↔ MulAction.IsDistal G X := by
  rw [isDistalFactor_iff_proximal, MulAction.isDistal_iff]
  exact ⟨fun h x y hp ↦ h x y (Subsingleton.elim _ _) hp, fun h x y _ hp ↦ h hp⟩

/-- If the orbit-closure relation on $R_\pi$ is closed, then
$\mathbf{RP}(\pi) \subseteq \Delta_X$. -/
theorem relRegionallyProximal_subset_diagonal_of_isClosed_orbitClosureRel
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [SMul G Y] {π : X → Y}
    (hπ : Continuous π) (heq : ∀ g : G, ∀ x : X, π (g • x) = g • π x)
    (hclosed : @IsClosed (fiberRel π × fiberRel π) _
      (@orbitClosureRel G (fiberRel π) _ (fiberRelMulAction heq).toSMul)) :
    relRegionallyProximal G π ⊆ Set.diagonal X := by
  let _ : MulAction G (fiberRel π) := fiberRelMulAction heq
  rintro ⟨x, y⟩ hxy
  rw [Set.mem_diagonal_iff]
  have hstep : ∀ n : ℕ, ∃ x' y' : X, ∃ g : G,
      π x' = π y' ∧ dist x x' < 1 / ((n : ℝ) + 1) ∧ dist y y' < 1 / ((n : ℝ) + 1) ∧
      dist (g • x') (g • y') < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hxy (1 / ((n : ℝ) + 1)) (by positivity)
  choose x' y' g hπ' hx' hy' hgxgy using hstep
  have hlim_x : Tendsto x' atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
      nlinarith
    exact (hx' n).trans h2
  have hlim_y : Tendsto y' atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
      nlinarith
    exact (hy' n).trans h2
  have hπxy : π x = π y := by
    have h1 : Tendsto (fun n ↦ π (x' n)) atTop (𝓝 (π x)) := (hπ.tendsto x).comp hlim_x
    have h2 : Tendsto (fun n ↦ π (y' n)) atTop (𝓝 (π y)) := (hπ.tendsto y).comp hlim_y
    have h2' : Tendsto (fun n ↦ π (x' n)) atTop (𝓝 (π y)) := by
      simpa only [← hπ'] using h2
    exact tendsto_nhds_unique h1 h2'
  obtain ⟨z, -, φ, hφ, hlim_gx⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ (X := X))
      (x := fun n ↦ g n • x' n) (fun _ ↦ mem_univ _)
  have hlim_gy : Tendsto (fun k ↦ g (φ k) • y' (φ k)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_gx) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hφ.tendsto_atTop N₂)
    refine ⟨max N₁ N₃, fun k hk ↦ ?_⟩
    have h1 : dist (g (φ k) • x' (φ k)) z < ε / 2 := hN₁ k (le_of_max_le_left hk)
    have h2 : N₂ ≤ φ k := hN₃ k (le_of_max_le_right hk)
    have h3 : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h4 : (N₂ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr h2
      have h5 : 2 < ε * (N₂ : ℝ) := (div_lt_iff₀ hε).mp hN₂ |>.trans_eq (mul_comm _ _)
      nlinarith
    have htri := dist_triangle (g (φ k) • y' (φ k)) (g (φ k) • x' (φ k)) z
    rw [dist_comm (g (φ k) • y' (φ k)) (g (φ k) • x' (φ k))] at htri
    linarith [hgxgy (φ k)]
  let u : ℕ → fiberRel π := fun k ↦
    ⟨(g (φ k) • x' (φ k), g (φ k) • y' (φ k)), by change π _ = π _; rw [heq, heq, hπ']⟩
  let v : ℕ → fiberRel π := fun k ↦ ⟨(x' (φ k), y' (φ k)), hπ' (φ k)⟩
  let u₀ : fiberRel π := ⟨(z, z), rfl⟩
  let v₀ : fiberRel π := ⟨(x, y), hπxy⟩
  have hmem_R : ∀ k, (u k, v k) ∈ orbitClosureRel G (fiberRel π) := by
    intro k
    rw [mem_orbitClosureRel_iff]
    refine subset_closure ⟨(g (φ k))⁻¹, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (g (φ k))⁻¹ • (g (φ k) • x' (φ k)) = x' (φ k); exact inv_smul_smul _ _
    · change (g (φ k))⁻¹ • (g (φ k) • y' (φ k)) = y' (φ k); exact inv_smul_smul _ _
  have hlim_uv : Tendsto (fun k ↦ (u k, v k)) atTop (𝓝 (u₀, v₀)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · rw [tendsto_subtype_rng]
      exact hlim_gx.prodMk_nhds hlim_gy
    · rw [tendsto_subtype_rng]
      exact (hlim_x.comp hφ.tendsto_atTop).prodMk_nhds (hlim_y.comp hφ.tendsto_atTop)
  have hlim_mem : (u₀, v₀) ∈ orbitClosureRel G (fiberRel π) :=
    hclosed.mem_of_tendsto hlim_uv (Eventually.of_forall hmem_R)
  have hdiag_cl : IsClosed {w : fiberRel π | w.1.1 = w.1.2} :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)
  have horb_sub : MulAction.orbit G u₀ ⊆ {w : fiberRel π | w.1.1 = w.1.2} := by
    rintro _ ⟨h, rfl⟩
    rfl
  exact closure_minimal horb_sub hdiag_cl hlim_mem

end RelativeChar

/-! ### Ellis Enveloping Semigroup Factor Lifting and Distal Extensions -/

section EllisFactorDef

variable {G X Y : Type*} [Group G] [MetricSpace X] [MulAction G X] [MetricSpace Y] [MulAction G Y]

/-- Every element $p \in E(G, X)$ respects the fibers of a factor map $\pi : X \to Y$. -/
private lemma ellis_respects_fiber {π : X → Y} (hπ : IsFactorMap G π)
    (p : MulAction.EllisSemigroup G X) {x₁ x₂ : X} (hx : π x₁ = π x₂) :
    π (p x₁) = π (p x₂) := by
  have hcl : IsClosed {q : MulAction.EllisSemigroup G X | π (q x₁) = π (q x₂)} :=
    isClosed_eq (hπ.1.comp (MulAction.EllisSemigroup.continuous_eval x₁))
      (hπ.1.comp (MulAction.EllisSemigroup.continuous_eval x₂))
  have hsub : Set.range (MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := X)) ⊆
      {q : MulAction.EllisSemigroup G X | π (q x₁) = π (q x₂)} := by
    rintro _ ⟨g, rfl⟩
    change π (g • x₁) = π (g • x₂)
    rw [hπ.2.2, hπ.2.2, hx]
  exact closure_minimal hsub hcl (MulAction.EllisSemigroup.denseRange_toEllisSemigroup p)

/-- Underlying function of the induced Ellis semigroup map $\pi_* : E(G, X) \to E(G, Y)$. -/
noncomputable def ellisFactorFun {π : X → Y} (hπ : IsFactorMap G π)
    (p : MulAction.EllisSemigroup G X) (y : Y) : Y :=
  π (p (hπ.2.1 y).choose)

/-- `ellisFactorFun` satisfies $(\pi_*(p))(\pi(x)) = \pi(p(x))$. -/
theorem ellisFactorFun_apply_map {π : X → Y} (hπ : IsFactorMap G π)
    (p : MulAction.EllisSemigroup G X) (x : X) :
    ellisFactorFun hπ p (π x) = π (p x) :=
  ellis_respects_fiber hπ p (hπ.2.1 (π x)).choose_spec

/-- Continuity of `ellisFactorFun hπ`. -/
@[continuity, fun_prop]
theorem continuous_ellisFactorFun {π : X → Y} (hπ : IsFactorMap G π) :
    Continuous (ellisFactorFun hπ) := by
  refine continuous_pi fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hπ.2.1 y
  have hEq : (fun p ↦ ellisFactorFun hπ p (π x)) = fun p ↦ π (p x) :=
    funext fun p ↦ ellisFactorFun_apply_map hπ p x
  rw [hEq]
  exact hπ.1.comp (MulAction.EllisSemigroup.continuous_eval x)

/-- `ellisFactorFun hπ p` belongs to `MulAction.ellisSemigroupSet G Y`. -/
theorem ellisFactorFun_mem_ellisSemigroupSet {π : X → Y} (hπ : IsFactorMap G π)
    (p : MulAction.EllisSemigroup G X) :
    ellisFactorFun hπ p ∈ MulAction.ellisSemigroupSet G Y := by
  have hcl : IsClosed {q : MulAction.EllisSemigroup G X |
      ellisFactorFun hπ q ∈ MulAction.ellisSemigroupSet G Y} :=
    (MulAction.isClosed_ellisSemigroupSet (M := G) (X := Y)).preimage (continuous_ellisFactorFun hπ)
  have hsub : Set.range (MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := X)) ⊆
      {q : MulAction.EllisSemigroup G X |
        ellisFactorFun hπ q ∈ MulAction.ellisSemigroupSet G Y} := by
    rintro _ ⟨g, rfl⟩
    have hEq : ellisFactorFun hπ (MulAction.EllisSemigroup.toEllisSemigroup g) =
        (g • · : Y → Y) := by
      ext y
      obtain ⟨x, rfl⟩ := hπ.2.1 y
      rw [ellisFactorFun_apply_map]
      exact hπ.2.2 g x
    change ellisFactorFun hπ _ ∈ MulAction.ellisSemigroupSet G Y
    rw [hEq]
    exact MulAction.smul_mem_ellisSemigroupSet g
  exact closure_minimal hsub hcl (MulAction.EllisSemigroup.denseRange_toEllisSemigroup p)

/-- The induced Ellis enveloping semigroup homomorphism $\pi_* : E(G, X) \to E(G, Y)$ associated
to a factor map $\pi : (X, G) \to (Y, G)$. -/
noncomputable def ellisFactorMap [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {π : X → Y} (hπ : IsFactorMap G π) :
    MulAction.EllisSemigroup G X →* MulAction.EllisSemigroup G Y where
  toFun p := ⟨ellisFactorFun hπ p, ellisFactorFun_mem_ellisSemigroupSet hπ p⟩
  map_one' := by
    ext y
    obtain ⟨x, rfl⟩ := hπ.2.1 y
    exact ellisFactorFun_apply_map hπ 1 x
  map_mul' p q := by
    ext y
    obtain ⟨x, rfl⟩ := hπ.2.1 y
    change ellisFactorFun hπ (p * q) (π x) = ellisFactorFun hπ p (ellisFactorFun hπ q (π x))
    rw [ellisFactorFun_apply_map, ellisFactorFun_apply_map, ellisFactorFun_apply_map]
    rfl

@[simp]
theorem ellisFactorMap_apply_map [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {π : X → Y} (hπ : IsFactorMap G π) (p : MulAction.EllisSemigroup G X) (x : X) :
    (ellisFactorMap hπ p) (π x) = π (p x) :=
  ellisFactorFun_apply_map hπ p x

@[continuity, fun_prop]
theorem continuous_ellisFactorMap [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {π : X → Y} (hπ : IsFactorMap G π) :
    Continuous (ellisFactorMap hπ) :=
  (MulAction.EllisSemigroup.isInducing_coe (M := G) (X := Y)).continuous_iff.mpr
    (continuous_ellisFactorFun hπ)

/-- `ellisFactorMap hπ` commutes with the canonical embeddings of $G$. -/
theorem ellisFactorMap_toEllisSemigroup [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {π : X → Y} (hπ : IsFactorMap G π) (g : G) :
    ellisFactorMap hπ (MulAction.EllisSemigroup.toEllisSemigroup g) =
      MulAction.EllisSemigroup.toEllisSemigroup g := by
  ext y
  obtain ⟨x, rfl⟩ := hπ.2.1 y
  rw [ellisFactorMap_apply_map]
  exact hπ.2.2 g x

/-- `ellisFactorMap hπ` is surjective onto `MulAction.EllisSemigroup G Y`. -/
theorem surjective_ellisFactorMap [CompactSpace X] [ContinuousConstSMul G X]
    [ContinuousConstSMul G Y] {π : X → Y} (hπ : IsFactorMap G π) :
    Surjective (ellisFactorMap hπ) := by
  have hcl : IsClosed (Set.range (ellisFactorMap hπ)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (continuous_ellisFactorMap hπ)).isClosed
  have hsub : Set.range (MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := Y)) ⊆
      Set.range (ellisFactorMap hπ) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨MulAction.EllisSemigroup.toEllisSemigroup g, ellisFactorMap_toEllisSemigroup hπ g⟩
  have huniv : Set.range (ellisFactorMap hπ) = Set.univ := by
    refine subset_antisymm (subset_univ _) ?_
    rw [← (MulAction.EllisSemigroup.denseRange_toEllisSemigroup (M := G) (X := Y)).closure_eq]
    exact closure_minimal hsub hcl
  intro q
  have hmem : q ∈ Set.range (ellisFactorMap hπ) := huniv.symm ▸ mem_univ q
  exact hmem

end EllisFactorDef

section EllisLifting

variable {G X Y : Type*} [Group G] [MetricSpace X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [MetricSpace Y] [CompactSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- Lifting of minimal idempotents along `ellisFactorMap`: for any minimal left ideal $L_Y$ of
$E(G, Y)$ and any idempotent $u \in L_Y$, there exist a minimal left ideal $L_X$ of $E(G, X)$ and
an idempotent $v \in L_X$ such that $\pi_*(v) = u$. -/
theorem exists_minimal_idempotent_lift {π : X → Y} (hπ : IsFactorMap G π)
    {L_Y : Set (MulAction.EllisSemigroup G Y)} (hLY : Semigroup.IsMinimalLeftIdeal _ L_Y)
    {u : MulAction.EllisSemigroup G Y} (huL : u ∈ L_Y) (huIdem : IsIdempotentElem u) :
    ∃ L_X : Set (MulAction.EllisSemigroup G X), Semigroup.IsMinimalLeftIdeal _ L_X ∧
      ∃ v ∈ L_X, IsIdempotentElem v ∧ ellisFactorMap hπ v = u := by
  let J : Set (MulAction.EllisSemigroup G X) := (ellisFactorMap hπ) ⁻¹' L_Y
  have hLY_cl : IsClosed L_Y := MulAction.EllisSemigroup.isClosed_of_isMinimalLeftIdeal hLY
  have hJ_cl : IsClosed J := hLY_cl.preimage (continuous_ellisFactorMap hπ)
  have hJ_ideal : Semigroup.IsLeftIdeal _ J := by
    refine ⟨?_, fun s p hp ↦ ?_⟩
    · obtain ⟨p₀, hp₀⟩ := surjective_ellisFactorMap hπ u
      refine ⟨p₀, ?_⟩
      change ellisFactorMap hπ p₀ ∈ L_Y
      rw [hp₀]; exact huL
    · change ellisFactorMap hπ (s * p) ∈ L_Y
      rw [map_mul]
      exact hLY.mul_mem (ellisFactorMap hπ s) hp
  obtain ⟨L_X, hLX_sub, hLX_min⟩ :=
    MulAction.EllisSemigroup.exists_isMinimalLeftIdeal_subset_of_isClosed hJ_ideal hJ_cl
  have himg_ideal : Semigroup.IsLeftIdeal _ ((ellisFactorMap hπ) '' L_X) := by
    refine ⟨hLX_min.nonempty.image _, fun q _ ⟨p, hp, hpeq⟩ ↦ ?_⟩
    obtain ⟨s, rfl⟩ := surjective_ellisFactorMap hπ q
    refine ⟨s * p, hLX_min.mul_mem s hp, ?_⟩
    rw [map_mul, hpeq]
  have himg_sub : (ellisFactorMap hπ) '' L_X ⊆ L_Y := by
    rintro _ ⟨p, hp, rfl⟩; exact hLX_sub hp
  have himg_eq : (ellisFactorMap hπ) '' L_X = L_Y := hLY.eq_of_subset himg_sub himg_ideal
  let K : Set (MulAction.EllisSemigroup G X) := L_X ∩ (ellisFactorMap hπ) ⁻¹' {u}
  have hK_ne : K.Nonempty := by
    have : u ∈ (ellisFactorMap hπ) '' L_X := himg_eq.symm ▸ huL
    rcases this with ⟨p, hp, hpu⟩
    exact ⟨p, hp, hpu⟩
  have hK_comp : IsCompact K :=
    ((MulAction.EllisSemigroup.isClosed_of_isMinimalLeftIdeal hLX_min).inter
      (isClosed_singleton.preimage (continuous_ellisFactorMap hπ))).isCompact
  have hK_mul : ∀ p ∈ K, ∀ q ∈ K, p * q ∈ K := by
    rintro p ⟨hpL, hpu⟩ q ⟨hqL, hqu⟩
    refine ⟨hLX_min.mul_mem p hqL, ?_⟩
    change ellisFactorMap hπ (p * q) = u
    rw [map_mul, hpu, hqu, huIdem.eq]
  obtain ⟨v, hvK, hvIdem⟩ :=
    MulAction.EllisSemigroup.exists_isIdempotentElem_of_isCompact_subsemigroup hK_ne hK_comp hK_mul
  exact ⟨L_X, hLX_min, v, hvK.1, hvIdem, hvK.2⟩

/-- Evaluation of a minimal left ideal of $E(G, X)$ on a pair $(x, y) \in X \times X$ yields a
minimal $G$-invariant subset of $X \times X$. -/
private lemma isMinimalSet_eval_prod {L : Set (MulAction.EllisSemigroup G X)}
    (hL : Semigroup.IsMinimalLeftIdeal _ L) (x y : X) :
    MulAction.IsMinimalSet G ((fun p : MulAction.EllisSemigroup G X ↦ (p x, p y)) '' L) := by
  let ψ : MulAction.EllisSemigroup G X → X × X := fun p ↦ (p x, p y)
  have hψ_cont : Continuous ψ :=
    (MulAction.EllisSemigroup.continuous_eval x).prodMk (MulAction.EllisSemigroup.continuous_eval y)
  have hL_comp : IsCompact L := MulAction.EllisSemigroup.isCompact_of_isMinimalLeftIdeal hL
  refine ⟨hL.nonempty.image ψ, (hL_comp.image hψ_cont).isClosed, ?_, ?_⟩
  · rintro g _ ⟨_, ⟨p, hpL, rfl⟩, rfl⟩
    refine ⟨MulAction.EllisSemigroup.toEllisSemigroup g * p, hL.mul_mem _ hpL, ?_⟩
    rfl
  · intro C hCsub hCne hCcl hCinv
    let L' : Set (MulAction.EllisSemigroup G X) := L ∩ ψ ⁻¹' C
    have hL'_ne : L'.Nonempty := by
      rcases hCne with ⟨z, hzC⟩
      rcases hCsub hzC with ⟨p, hpL, rfl⟩
      exact ⟨p, hpL, hzC⟩
    have hL'_ideal : Semigroup.IsLeftIdeal _ L' := by
      refine ⟨hL'_ne, fun s p ⟨hpL, hpC⟩ ↦ ⟨hL.mul_mem s hpL, ?_⟩⟩
      change ψ (s * p) ∈ C
      have hcl_s : IsClosed {q : MulAction.EllisSemigroup G X | ψ (q * p) ∈ C} :=
        hCcl.preimage (hψ_cont.comp (MulAction.EllisSemigroup.continuous_mul_right p))
      have hsub_s : Set.range (MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := X)) ⊆
          {q : MulAction.EllisSemigroup G X | ψ (q * p) ∈ C} := by
        rintro _ ⟨g, rfl⟩
        change (g • p x, g • p y) ∈ C
        exact hCinv g ⟨(p x, p y), hpC, rfl⟩
      exact closure_minimal hsub_s hcl_s (MulAction.EllisSemigroup.denseRange_toEllisSemigroup s)
    have hL'_eq : L' = L := hL.eq_of_subset inter_subset_left hL'_ideal
    refine subset_antisymm hCsub ?_
    rintro _ ⟨p, hpL, rfl⟩
    rw [← hL'_eq] at hpL
    exact hpL.2

/-- **Key lifting lemma for Corollary 6.2**: If $\pi : (X, G) \to (Y, G)$ is a distal factor map
onto a pointwise almost periodic system $Y$, then the diagonal action on $R_\pi$ is pointwise
almost periodic. -/
theorem isAlmostPeriodicPt_fiberRel_of_isDistalFactor {π : X → Y}
    (hπ : IsFactorMap G π) (hY : ∀ y : Y, MulAction.IsAlmostPeriodicPt G y)
    (hdist : IsDistalFactor G π) :
    let _ : MulAction G (fiberRel π) := fiberRelMulAction hπ.2.2
    ∀ p : fiberRel π, MulAction.IsAlmostPeriodicPt G p := by
  intro _
  have : ContinuousConstSMul G (fiberRel π) := continuousConstSMul_fiberRel hπ.2.2
  have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ.1)
  rintro ⟨⟨x, y⟩, hxy⟩
  have hxy' : π x = π y := hxy
  have hminY : MulAction.IsMinimalSet G (closure (MulAction.orbit G (π x))) :=
    (hY (π x)).isMinimalSet_closure_orbit
  obtain ⟨L_Y, hLY⟩ := MulAction.EllisSemigroup.exists_isMinimalLeftIdeal (M := G) (X := Y)
  obtain ⟨u, huL, huIdem, hux⟩ :=
    MulAction.EllisSemigroup.exists_isIdempotentElem_eval_eq_self_of_isMinimalSet hLY hminY
      (subset_closure (MulAction.mem_orbit_self (π x)))
  obtain ⟨L_X, hLX, v, hvL, hvIdem, hvu⟩ := exists_minimal_idempotent_lift hπ hLY huL huIdem
  have hπvx : π (v x) = π x := by
    rw [← ellisFactorMap_apply_map hπ v x, hvu, hux]
  have hπvy : π (v y) = π y := by
    rw [← ellisFactorMap_apply_map hπ v y, hvu, ← hxy', hux]
  have hprox_x : MulAction.Proximal G x (v x) :=
    MulAction.proximal_iff_exists_ellisSemigroup_eq.mpr ⟨v, by
      change v x = (v * v) x; rw [hvIdem.eq]⟩
  have hprox_y : MulAction.Proximal G y (v y) :=
    MulAction.proximal_iff_exists_ellisSemigroup_eq.mpr ⟨v, by
      change v y = (v * v) y; rw [hvIdem.eq]⟩
  have hvx : v x = x := ((isDistalFactor_iff_proximal.mp hdist) x (v x) hπvx.symm hprox_x).symm
  have hvy : v y = y := ((isDistalFactor_iff_proximal.mp hdist) y (v y) hπvy.symm hprox_y).symm
  let M : Set (X × X) := (fun p : MulAction.EllisSemigroup G X ↦ (p x, p y)) '' L_X
  have hM_min : MulAction.IsMinimalSet G M := isMinimalSet_eval_prod hLX x y
  have hxyM : (x, y) ∈ M := ⟨v, hvL, Prod.ext hvx hvy⟩
  have hM_eq : closure (MulAction.orbit G (x, y)) = M := hM_min.closure_orbit_eq hxyM
  rw [MulAction.isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit]
  have hcl_sub : Subtype.val '' closure (MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π)) =
      closure (MulAction.orbit G (x, y)) := by
    have horb : Subtype.val '' MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π) =
        MulAction.orbit G (x, y) := by
      ext z
      simp only [mem_image, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨g • (⟨(x, y), hxy⟩ : fiberRel π), ⟨g, rfl⟩, rfl⟩
    rw [← horb]
    exact ((isClosed_fiberRel hπ.1).isClosedEmbedding_subtypeVal.closure_image_eq _).symm
  have hsmul_cl : ∀ g : G,
      g • closure (MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π)) ⊆
        closure (MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π)) := by
    intro g
    calc
      g • closure (MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π))
          ⊆ closure (g • MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π)) :=
        image_closure_subset_closure_image (continuous_const_smul g)
      _ ⊆ closure (MulAction.orbit G (⟨(x, y), hxy⟩ : fiberRel π)) :=
        closure_mono (by
          rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
          exact ⟨g * h, mul_smul g h (⟨(x, y), hxy⟩ : fiberRel π)⟩)
  refine ⟨⟨⟨(x, y), hxy⟩, subset_closure (MulAction.mem_orbit_self _)⟩, isClosed_closure,
    hsmul_cl, fun C hCsub hCne hCcl hCinv ↦ ?_⟩
  have hvalC_cl : IsClosed (Subtype.val '' C) :=
    (isClosed_fiberRel hπ.1).isClosedEmbedding_subtypeVal.isClosedMap C hCcl
  have hvalC_inv : ∀ g : G, g • (Subtype.val '' C) ⊆ Subtype.val '' C := by
    rintro g _ ⟨_, ⟨w, hwC, rfl⟩, rfl⟩
    exact ⟨g • w, hCinv g ⟨w, hwC, rfl⟩, rfl⟩
  have hvalC_sub : Subtype.val '' C ⊆ M := by
    rw [← hM_eq, ← hcl_sub]; exact image_mono hCsub
  have hvalC_eq : Subtype.val '' C = M :=
    hM_min.eq_of_subset hvalC_sub (hCne.image _) hvalC_cl hvalC_inv
  rw [← hM_eq, ← hcl_sub] at hvalC_eq
  exact Set.image_injective.mpr Subtype.val_injective hvalC_eq

end EllisLifting

/-! ### Subshift Centralizer Discreteness and Equicontinuous Finiteness -/

section SubshiftCentralizer

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- The left shift homeomorphism on a subshift $X \subseteq A^G$ induced by $g \in G$:
`(subshiftShiftHomeo X g x).1 h = x.1 (g⁻¹ * h)`. -/
def subshiftShiftHomeo (X : SymbolicDynamics.FullShift.MulSubshift A G) (g : G) : X ≃ₜ X where
  toFun := X.restrictShift g⁻¹
  invFun := X.restrictShift g
  left_inv x := Subtype.ext <| by
    change SymbolicDynamics.FullShift.mulShift g
      (SymbolicDynamics.FullShift.mulShift g⁻¹ x.1) = x.1
    rw [← SymbolicDynamics.FullShift.mulShift_mul, inv_mul_cancel,
      SymbolicDynamics.FullShift.mulShift_one]
  right_inv x := Subtype.ext <| by
    change SymbolicDynamics.FullShift.mulShift g⁻¹
      (SymbolicDynamics.FullShift.mulShift g x.1) = x.1
    rw [← SymbolicDynamics.FullShift.mulShift_mul, mul_inv_cancel,
      SymbolicDynamics.FullShift.mulShift_one]
  continuous_toFun := X.continuous_restrictShift g⁻¹
  continuous_invFun := X.continuous_restrictShift g

@[simp]
theorem subshiftShiftHomeo_apply (X : SymbolicDynamics.FullShift.MulSubshift A G) (g : G)
    (x : X) (h : G) :
    ((subshiftShiftHomeo X g x : X) : G → A) h = (x : G → A) (g⁻¹ * h) := rfl

/-- The shift homomorphism $G \to \mathrm{Homeo}(X)$ for a $G$-subshift $X$. -/
def subshiftShiftHom (X : SymbolicDynamics.FullShift.MulSubshift A G) : G →* (X ≃ₜ X) where
  toFun := subshiftShiftHomeo X
  map_one' := by
    ext x h; simp [subshiftShiftHomeo_apply]
  map_mul' g₁ g₂ := by
    ext x h
    change (x : G → A) ((g₁ * g₂)⁻¹ * h) = (x : G → A) (g₂⁻¹ * (g₁⁻¹ * h))
    rw [mul_inv_rev, mul_assoc]

/-- The subgroup $\langle T \rangle \le \mathrm{Homeo}(X)$ generated by the shift maps of a
$G$-subshift $X$. -/
def subshiftShiftSubgroup (X : SymbolicDynamics.FullShift.MulSubshift A G) : Subgroup (X ≃ₜ X) :=
  (subshiftShiftHom X).range

/-- **Uniform discreteness of the shift centralizer**: for any $G$-subshift $X \subseteq A^G$
over a finite discrete alphabet $A$ equipped with a compatible metric, there exists
$\varepsilon_0 > 0$ such that any two distinct homeomorphisms in
$\mathrm{Cent}_{\mathrm{Homeo}(X)}(\langle T \rangle)$ are at uniform distance at least
$\varepsilon_0$. -/
theorem exists_uniform_sep_centralizer_subshift [Finite A] [DiscreteTopology A]
    (X : SymbolicDynamics.FullShift.MulSubshift A G)
    (mX : MetricSpace X)
    (hmX : mX.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X)) :
    ∃ ε₀ > 0, ∀ φ ψ : X ≃ₜ X,
      φ ∈ Subgroup.centralizer (subshiftShiftSubgroup X : Set (X ≃ₜ X)) →
      ψ ∈ Subgroup.centralizer (subshiftShiftSubgroup X : Set (X ≃ₜ X)) →
      φ ≠ ψ → ∃ x : X, ε₀ ≤ @dist X mX.toDist (φ x) (ψ x) := by
  have : Fintype A := Fintype.ofFinite A
  have hcomp_orig : @CompactSpace X inferInstance := inferInstance
  have hcont_orig : @Continuous X A inferInstance _ (fun x : X ↦ (x : G → A) (1 : G)) :=
    (continuous_apply (1 : G)).comp continuous_subtype_val
  let U : Set (X × X) := {p : X × X | (p.1 : G → A) (1 : G) = (p.2 : G → A) (1 : G)}
  have hU_open_orig : @IsOpen (X × X) inferInstance U := by
    have hdiag : IsOpen (Set.diagonal A) := isOpen_discrete (Set.diagonal A)
    exact hdiag.preimage ((hcont_orig.comp continuous_fst).prodMk (hcont_orig.comp continuous_snd))
  have hcomp_mX : @CompactSpace X mX.toUniformSpace.toTopologicalSpace := by
    rw [hmX]; exact hcomp_orig
  have hU_open_mX : @IsOpen (X × X)
      (@instTopologicalSpaceProd X X mX.toUniformSpace.toTopologicalSpace
        mX.toUniformSpace.toTopologicalSpace) U := by
    rw [hmX]; exact hU_open_orig
  have hU_unif : U ∈ @uniformity X mX.toUniformSpace := by
    rw [@compactSpace_uniformity X mX.toUniformSpace hcomp_mX, Filter.mem_iSup]
    intro x
    exact @IsOpen.mem_nhds (X × X)
      (@instTopologicalSpaceProd X X mX.toUniformSpace.toTopologicalSpace
        mX.toUniformSpace.toTopologicalSpace) (x, x) U hU_open_mX rfl
  obtain ⟨ε₀, hε₀, hball⟩ := @Metric.mem_uniformity_dist X mX.toPseudoMetricSpace U |>.mp hU_unif
  refine ⟨ε₀, hε₀, fun φ ψ hφ hψ hne ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  apply hne
  ext x g
  have hcomm_φ : φ (subshiftShiftHomeo X g⁻¹ x) = subshiftShiftHomeo X g⁻¹ (φ x) := by
    have hmem : subshiftShiftHomeo X g⁻¹ ∈ (subshiftShiftSubgroup X : Set (X ≃ₜ X)) := ⟨g⁻¹, rfl⟩
    have := hφ (subshiftShiftHomeo X g⁻¹) hmem
    exact (congrFun (congrArg DFunLike.coe this) x).symm
  have hcomm_ψ : ψ (subshiftShiftHomeo X g⁻¹ x) = subshiftShiftHomeo X g⁻¹ (ψ x) := by
    have hmem : subshiftShiftHomeo X g⁻¹ ∈ (subshiftShiftSubgroup X : Set (X ≃ₜ X)) := ⟨g⁻¹, rfl⟩
    have := hψ (subshiftShiftHomeo X g⁻¹) hmem
    exact (congrFun (congrArg DFunLike.coe this) x).symm
  have hdist : @dist X mX.toDist (subshiftShiftHomeo X g⁻¹ (φ x))
      (subshiftShiftHomeo X g⁻¹ (ψ x)) < ε₀ := by
    rw [← hcomm_φ, ← hcomm_ψ]
    exact hlt (subshiftShiftHomeo X g⁻¹ x)
  have h1 := hball hdist
  simpa [U, subshiftShiftHomeo_apply] using h1

/-- If a subgroup $N \le \mathrm{Homeo}(X)$ acts on a metric space $X$ with all orbits finite,
then the action of $N$ on $X$ is distal. -/
theorem isDistal_of_finite_orbits {X : Type*} [MetricSpace X] (N : Subgroup (X ≃ₜ X))
    (hfin : ∀ x : X, (MulAction.orbit N x).Finite) :
    MulAction.IsDistal N X := by
  rw [MulAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist]
  intro x y hxy
  let S : Set ℝ := (fun f : N ↦ dist (f.1 x) (f.1 y)) '' Set.univ
  have hS_fin : S.Finite := by
    have hprod_fin : (MulAction.orbit N x ×ˢ MulAction.orbit N y).Finite :=
      (hfin x).prod (hfin y)
    have hsub : S ⊆
        (fun p : X × X ↦ dist p.1 p.2) '' (MulAction.orbit N x ×ˢ MulAction.orbit N y) := by
      rintro _ ⟨f, -, rfl⟩
      exact ⟨(f.1 x, f.1 y), ⟨⟨f, rfl⟩, ⟨f, rfl⟩⟩, rfl⟩
    exact (hprod_fin.image _).subset hsub
  have hS_ne : S.Nonempty := ⟨dist x y, 1, mem_univ _, rfl⟩
  have hS_pos : ∀ r ∈ S, 0 < r := by
    rintro _ ⟨f, -, rfl⟩
    exact dist_pos.mpr fun h ↦ hxy (f.1.injective h)
  obtain ⟨δ, hδS, hδmin⟩ := hS_fin.exists_minimalFor id S hS_ne
  refine ⟨δ, hS_pos δ hδS, fun f ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt' : dist (f.1 x) (f.1 y) < δ := hlt
  have hmem : dist (f.1 x) (f.1 y) ∈ S := ⟨f, mem_univ _, rfl⟩
  have hle : δ ≤ dist (f.1 x) (f.1 y) := hδmin hmem hlt'.le
  linarith

/-- Any equicontinuous subgroup $N \le \mathrm{Homeo}(X)$ on a compact metric space $X$ that is
uniformly discrete in the uniform metric is finite. -/
theorem finite_of_isEquicontinuous_of_uniform_sep {X : Type*} [MetricSpace X] [CompactSpace X]
    (N : Subgroup (X ≃ₜ X)) [MulAction.IsEquicontinuous N X]
    (hsep : ∃ ε₀ > 0, ∀ f ∈ N, ∀ g ∈ N, f ≠ g → ∃ x : X, ε₀ ≤ dist (f x) (g x)) :
    Finite N := by
  classical
  obtain ⟨ε₀, hε₀, hsep⟩ := hsep
  have hunif : MulAction.IsUniformEquicontinuous N X :=
    (MulAction.isEquicontinuous_iff_isUniformEquicontinuous).mp inferInstance
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.uniformEquicontinuous_iff.mp hunif.uniformEquicontinuous (ε₀ / 4) (by positivity)
  obtain ⟨I, hI⟩ :=
    (isCompact_univ (X := X)).elim_finite_subcover (fun x : X ↦ Metric.ball x δ)
      (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  obtain ⟨J, hJ⟩ :=
    (isCompact_univ (X := X)).elim_finite_subcover (fun x : X ↦ Metric.ball x (ε₀ / 4))
      (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  have hpick : ∀ (f : N) (i : I), ∃ j : J, f.1 i.1 ∈ Metric.ball j.1 (ε₀ / 4) := by
    intro f i
    have hmem : f.1 i.1 ∈ ⋃ j ∈ J, Metric.ball j (ε₀ / 4) := hJ (mem_univ _)
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨j, hj, hball⟩
    exact ⟨⟨j, hj⟩, hball⟩
  let code : N → (I → J) := fun f i ↦ (hpick f i).choose
  have hcode_inj : Injective code := by
    intro f g hfg
    by_contra hne
    obtain ⟨x, hx⟩ := hsep f.1 f.2 g.1 g.2 (fun h ↦ hne (Subtype.ext h))
    have hxI : x ∈ ⋃ i ∈ I, Metric.ball i δ := hI (mem_univ x)
    simp only [mem_iUnion] at hxI
    rcases hxI with ⟨i, hi, hxi⟩
    have hf1 : dist (f.1 x) (f.1 i) < ε₀ / 4 := hcont x i (Metric.mem_ball.mp hxi) f
    have hg1 : dist (g.1 x) (g.1 i) < ε₀ / 4 := hcont x i (Metric.mem_ball.mp hxi) g
    have hfJ : dist (f.1 i) (code f ⟨i, hi⟩).1 < ε₀ / 4 := (hpick f ⟨i, hi⟩).choose_spec
    have hgJ : dist (g.1 i) (code g ⟨i, hi⟩).1 < ε₀ / 4 := (hpick g ⟨i, hi⟩).choose_spec
    have heqJ : (code f ⟨i, hi⟩).1 = (code g ⟨i, hi⟩).1 := by
      rw [hfg]
    rw [← heqJ] at hgJ
    have hfg_i : dist (f.1 i) (g.1 i) < ε₀ / 2 := by
      have htri := dist_triangle (f.1 i) (code f ⟨i, hi⟩).1 (g.1 i)
      rw [dist_comm (code f ⟨i, hi⟩).1 (g.1 i)] at htri
      linarith
    have htri1 := dist_triangle (f.1 x) (f.1 i) (g.1 x)
    have htri2 := dist_triangle (f.1 i) (g.1 i) (g.1 x)
    rw [dist_comm (g.1 i) (g.1 x)] at htri2
    linarith
  exact Finite.of_injective code hcode_inj

end SubshiftCentralizer

end Papers.arxiv_2210_00115
