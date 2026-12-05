/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Control Set Theory, Conjugacy Preservation, and Local Accessibility

Formalizes the general control-set framework underlying Sections 4, 5, and 7 of Colonius,
Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean axioms: finite-horizon and
forward-time reachable and controllable sets, control viability, approximate controllability,
control sets (`Definition 4.4`), Zorn existence, uniqueness under overlapping interiors and along
continuous curves in interiors, topological conjugacy invariance, the point control-set criterion
(`Lemma 4.5` and `Theorem 7.1`), and local-accessibility interiority and closure-of-interior
theorems (`Colonius–Kliemann, Lemma 3.2.13(i), (iii)`).

## Main declarations

- `Papers.arxiv_2212_05308.sysReachableUpTo`, `Papers.arxiv_2212_05308.sysControllableUpTo`,
  `Papers.arxiv_2212_05308.sysReachableFrom`, `Papers.arxiv_2212_05308.sysControllableTo`,
  `Papers.arxiv_2212_05308.IsControlViable`, `Papers.arxiv_2212_05308.IsApproxControllableSet`,
  `Papers.arxiv_2212_05308.IsControlSet`, `Papers.arxiv_2212_05308.isControlSet_iff`
- `Papers.arxiv_2212_05308.exists_isControlSet_superset`,
  `Papers.arxiv_2212_05308.IsControlSet.eq_of_interior_inter_nonempty`,
  `Papers.arxiv_2212_05308.IsControlSet.eq_of_continuous_curve_in_interior`,
  `Papers.arxiv_2212_05308.IsControlSet.eq_of_continuous_curve_tendsto_interior`
- `Papers.arxiv_2212_05308.image_sysReachableFrom_homeomorph`,
  `Papers.arxiv_2212_05308.image_sysControllableTo_homeomorph`,
  `Papers.arxiv_2212_05308.isControlSet_image_homeomorph_iff`,
  `Papers.arxiv_2212_05308.isControlSet_image_homeomorph_unique`
- `Papers.arxiv_2212_05308.isControlSet_closure_reachable_inter_controllable_of_nhds`,
  `Papers.arxiv_2212_05308.isControlSet_closure_reachable_inter_controllable`,
  `Papers.arxiv_2212_05308.IsLocallyAccessible`,
  `Papers.arxiv_2212_05308.interior_subset_sysReachableFrom_of_isControlSet`,
  `Papers.arxiv_2212_05308.closure_eq_closure_interior_of_isControlSet`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Definition 4.4 (, `lines 1150–1160`, `2064–2066`,
    `2101–2105`): `sysReachableUpTo`, `sysControllableUpTo`, `sysReachableFrom`,
    `sysControllableTo`, `IsControlViable`, `IsApproxControllableSet`, `IsControlSet`.
  - Lemma 4.5 (, `lines 1164–1212`) and Theorem 7.1 (,
    `lines 2069–2127`): `isControlSet_closure_reachable_inter_controllable_of_nhds`,
    `isControlSet_closure_reachable_inter_controllable`, `exists_isControlSet_superset`,
    `subset_sysControllableTo_of_locallyAccessible`.
  - Theorem 4.6 uniqueness (, `lines 1308–1331`):
    `IsControlSet.eq_of_interior_inter_nonempty`,
    `IsControlSet.eq_of_continuous_curve_in_interior`,
    `IsControlSet.eq_of_continuous_curve_tendsto_interior`.
  - Section 5 conjugacies (`lines 1576–1592`): `image_sysReachableFrom_homeomorph`,
    `image_sysControllableTo_homeomorph`, `isControlSet_image_homeomorph_iff`,
    `isControlSet_image_homeomorph_unique`.
  - Section 4 remark (`lines 1333–1338`) and Theorem 7.2 (, `lines 2158–2175`):
    `IsLocallyAccessible`, `interior_subset_sysReachableFrom_of_isControlSet`,
    `closure_eq_closure_interior_of_isControlSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Set Topology
open scoped Topology

/-! ### 1. Reachable sets, controllable sets, and control sets -/

section ReachableDefs

variable {M W : Type*}

/-- States reachable from `x` within time horizon `[0, S]` using admissible controls in `𝒲`. -/
def sysReachableUpTo (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ) (x : M) : Set M :=
  {y | ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t x u = y}

theorem sysReachableUpTo_def (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ) (x : M) :
    sysReachableUpTo φ 𝒲 S x = {y | ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t x u = y} := by rfl

@[simp] theorem mem_sysReachableUpTo_iff {φ : ℝ → M → W → M} {𝒲 : Set W} {S : ℝ} {x y : M} :
    y ∈ sysReachableUpTo φ 𝒲 S x ↔ ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t x u = y := by rfl

/-- States controllable to `x` within time horizon `[0, S]` using admissible controls in `𝒲`. -/
def sysControllableUpTo (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ) (x : M) : Set M :=
  {y | ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t y u = x}

theorem sysControllableUpTo_def (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ) (x : M) :
    sysControllableUpTo φ 𝒲 S x = {y | ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t y u = x} := by rfl

@[simp] theorem mem_sysControllableUpTo_iff {φ : ℝ → M → W → M} {𝒲 : Set W} {S : ℝ} {x y : M} :
    y ∈ sysControllableUpTo φ 𝒲 S x ↔ ∃ t ∈ Set.Icc (0 : ℝ) S, ∃ u ∈ 𝒲, φ t y u = x := by rfl

/-- Forward-time reachable set from `x` over all times `t ≥ 0` and controls `u ∈ 𝒲`. -/
def sysReachableFrom (φ : ℝ → M → W → M) (𝒲 : Set W) (x : M) : Set M :=
  {y | ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t x u = y}

theorem sysReachableFrom_def (φ : ℝ → M → W → M) (𝒲 : Set W) (x : M) :
    sysReachableFrom φ 𝒲 x = {y | ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t x u = y} := by rfl

@[simp] theorem mem_sysReachableFrom_iff {φ : ℝ → M → W → M} {𝒲 : Set W} {x y : M} :
    y ∈ sysReachableFrom φ 𝒲 x ↔ ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t x u = y := by rfl

/-- Every finite-horizon reachable set is contained in `sysReachableFrom`. -/
theorem sysReachableUpTo_subset_sysReachableFrom (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ)
    (x : M) : sysReachableUpTo φ 𝒲 S x ⊆ sysReachableFrom φ 𝒲 x :=
  fun _ ⟨t, ht, u, hu, hφ⟩ ↦ ⟨t, ht.1, u, hu, hφ⟩

/-- Representation of `sysReachableFrom` as the union of `sysReachableUpTo` over `S > 0`. -/
theorem sysReachableFrom_eq_iUnion_upTo (φ : ℝ → M → W → M) (𝒲 : Set W) (x : M) :
    sysReachableFrom φ 𝒲 x = ⋃ S > (0 : ℝ), sysReachableUpTo φ 𝒲 S x := by
  ext y; simp only [mem_sysReachableFrom_iff, mem_iUnion, mem_sysReachableUpTo_iff]
  exact ⟨fun ⟨t, ht, u, hu, hφ⟩ ↦ ⟨max t 1, zero_lt_one.trans_le (le_max_right t 1), t,
      ⟨ht, le_max_left t 1⟩, u, hu, hφ⟩,
    fun ⟨_, _, t, ht, u, hu, hφ⟩ ↦ ⟨t, ht.1, u, hu, hφ⟩⟩

/-- Set of states controllable to `x` at some nonnegative time `t ≥ 0` via controls in `𝒲`. -/
def sysControllableTo (φ : ℝ → M → W → M) (𝒲 : Set W) (x : M) : Set M :=
  {y | ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t y u = x}

theorem sysControllableTo_def (φ : ℝ → M → W → M) (𝒲 : Set W) (x : M) :
    sysControllableTo φ 𝒲 x = {y | ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t y u = x} := by rfl

@[simp] theorem mem_sysControllableTo_iff {φ : ℝ → M → W → M} {𝒲 : Set W} {x y : M} :
    y ∈ sysControllableTo φ 𝒲 x ↔ ∃ t ≥ (0 : ℝ), ∃ u ∈ 𝒲, φ t y u = x := by rfl

/-- Duality between `sysControllableTo` and `sysReachableFrom`. -/
theorem mem_sysControllableTo_iff_mem_sysReachableFrom {φ : ℝ → M → W → M} {𝒲 : Set W}
    {x y : M} : y ∈ sysControllableTo φ 𝒲 x ↔ x ∈ sysReachableFrom φ 𝒲 y := by rfl

/-- Every finite-horizon controllable set is contained in `sysControllableTo`. -/
theorem sysControllableUpTo_subset_sysControllableTo (φ : ℝ → M → W → M) (𝒲 : Set W) (S : ℝ)
    (x : M) : sysControllableUpTo φ 𝒲 S x ⊆ sysControllableTo φ 𝒲 x :=
  fun _ ⟨t, ht, u, hu, hφ⟩ ↦ ⟨t, ht.1, u, hu, hφ⟩

/-- Reflexivity of `sysReachableFrom` when time `0` fixes every state for some control in `𝒲`. -/
theorem self_mem_sysReachableFrom {φ : ℝ → M → W → M} {𝒲 : Set W}
    (hzero : ∀ x, ∃ u ∈ 𝒲, φ 0 x u = x) (x : M) : x ∈ sysReachableFrom φ 𝒲 x :=
  let ⟨u, hu, hφ⟩ := hzero x; ⟨0, le_rfl, u, hu, hφ⟩

/-- Transitivity of `sysReachableFrom` under trajectory concatenation. -/
theorem sysReachableFrom_trans {φ : ℝ → M → W → M} {𝒲 : Set W}
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    {x y z : M} (hxy : y ∈ sysReachableFrom φ 𝒲 x) (hyz : z ∈ sysReachableFrom φ 𝒲 y) :
    z ∈ sysReachableFrom φ 𝒲 x := by
  rcases hxy with ⟨t₁, ht₁, u₁, hu₁, rfl⟩; rcases hyz with ⟨t₂, ht₂, u₂, hu₂, rfl⟩
  obtain ⟨v, hv, -, hv₂⟩ := hconcat x ht₁ hu₁ hu₂
  exact ⟨t₁ + t₂, add_nonneg ht₁ ht₂, v, hv, hv₂ t₂ ht₂⟩

/-- Inclusion `sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x` when `y` is reachable from `x`. -/
theorem sysReachableFrom_subset_of_mem {φ : ℝ → M → W → M} {𝒲 : Set W}
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    {x y : M} (hxy : y ∈ sysReachableFrom φ 𝒲 x) :
    sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x :=
  fun _ hyz ↦ sysReachableFrom_trans hconcat hxy hyz

/-- Forward control viability of a set `D`: every state in `D` admits an admissible forward
trajectory remaining in `D` for all `t ≥ 0`. -/
def IsControlViable (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) : Prop :=
  ∀ x ∈ D, ∃ u ∈ 𝒲, ∀ t ≥ (0 : ℝ), φ t x u ∈ D

theorem isControlViable_def (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) :
    IsControlViable φ 𝒲 D = ∀ x ∈ D, ∃ u ∈ 𝒲, ∀ t ≥ (0 : ℝ), φ t x u ∈ D := by rfl

/-- Binary union of control-viable sets is control-viable. -/
theorem isControlViable_union {φ : ℝ → M → W → M} {𝒲 : Set W} {D₁ D₂ : Set M}
    (h₁ : IsControlViable φ 𝒲 D₁) (h₂ : IsControlViable φ 𝒲 D₂) :
    IsControlViable φ 𝒲 (D₁ ∪ D₂) := by
  rintro x (hx | hx)
  · obtain ⟨u, hu, hφ⟩ := h₁ x hx; exact ⟨u, hu, fun t ht ↦ Or.inl (hφ t ht)⟩
  · obtain ⟨u, hu, hφ⟩ := h₂ x hx; exact ⟨u, hu, fun t ht ↦ Or.inr (hφ t ht)⟩

/-- Arbitrary union of control-viable sets is control-viable. -/
theorem isControlViable_sUnion {φ : ℝ → M → W → M} {𝒲 : Set W} {c : Set (Set M)}
    (hc : ∀ s ∈ c, IsControlViable φ 𝒲 s) : IsControlViable φ 𝒲 (⋃₀ c) := by
  rintro x ⟨s, hs, hxs⟩; obtain ⟨u, hu, hφ⟩ := hc s hs x hxs
  exact ⟨u, hu, fun t ht ↦ mem_sUnion.mpr ⟨s, hs, hφ t ht⟩⟩

end ReachableDefs

section TopologicalControlSets

variable {M W : Type*} [TopologicalSpace M]

/-- Approximate controllability on `D`: from every `x ∈ D`, `sysReachableFrom φ 𝒲 x` is dense in
`D` in the ambient topology (`D ⊆ closure (sysReachableFrom φ 𝒲 x)`). -/
def IsApproxControllableSet (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) : Prop :=
  ∀ x ∈ D, D ⊆ closure (sysReachableFrom φ 𝒲 x)

theorem isApproxControllableSet_def (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) :
    IsApproxControllableSet φ 𝒲 D = ∀ x ∈ D, D ⊆ closure (sysReachableFrom φ 𝒲 x) := by rfl

/-- Control set of `(φ, 𝒲)`: a nonempty set `D` that is control-viable, approximately
controllable, and maximal with respect to inclusion among sets having both properties. -/
def IsControlSet (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) : Prop :=
  D.Nonempty ∧ IsControlViable φ 𝒲 D ∧ IsApproxControllableSet φ 𝒲 D ∧
    ∀ D' : Set M, D ⊆ D' → IsControlViable φ 𝒲 D' → IsApproxControllableSet φ 𝒲 D' → D' = D

theorem isControlSet_def (φ : ℝ → M → W → M) (𝒲 : Set W) (D : Set M) :
    IsControlSet φ 𝒲 D = (D.Nonempty ∧ IsControlViable φ 𝒲 D ∧ IsApproxControllableSet φ 𝒲 D ∧
      ∀ D' : Set M, D ⊆ D' → IsControlViable φ 𝒲 D' → IsApproxControllableSet φ 𝒲 D' → D' = D) := by
  rfl

/-- Explicit characterization of `IsControlSet` expanding the three defining conditions. -/
theorem isControlSet_iff {φ : ℝ → M → W → M} {𝒲 : Set W} {D : Set M} :
    IsControlSet φ 𝒲 D ↔
      D.Nonempty ∧ (∀ x ∈ D, ∃ u ∈ 𝒲, ∀ t ≥ (0 : ℝ), φ t x u ∈ D) ∧
      (∀ x ∈ D, D ⊆ closure (sysReachableFrom φ 𝒲 x)) ∧
      (∀ D' : Set M, D ⊆ D' → (∀ x ∈ D', ∃ u ∈ 𝒲, ∀ t ≥ (0 : ℝ), φ t x u ∈ D') →
        (∀ x ∈ D', D' ⊆ closure (sysReachableFrom φ 𝒲 x)) → D' = D) := by rfl

/-- A control set is nonempty. -/
theorem IsControlSet.nonempty {φ : ℝ → M → W → M} {𝒲 : Set W} {D : Set M}
    (hD : IsControlSet φ 𝒲 D) : D.Nonempty := hD.1

/-- A control set is forward control-viable. -/
theorem IsControlSet.viable {φ : ℝ → M → W → M} {𝒲 : Set W} {D : Set M}
    (hD : IsControlSet φ 𝒲 D) : IsControlViable φ 𝒲 D := hD.2.1

/-- A control set is approximately controllable. -/
theorem IsControlSet.approxControllable {φ : ℝ → M → W → M} {𝒲 : Set W} {D : Set M}
    (hD : IsControlSet φ 𝒲 D) : IsApproxControllableSet φ 𝒲 D := hD.2.2.1

/-- Maximality of a control set with respect to control-viable, approximately controllable
supersets. -/
theorem IsControlSet.eq_of_subset {φ : ℝ → M → W → M} {𝒲 : Set W} {D D' : Set M}
    (hD : IsControlSet φ 𝒲 D) (hsub : D ⊆ D') (hviab : IsControlViable φ 𝒲 D')
    (happrox : IsApproxControllableSet φ 𝒲 D') : D' = D :=
  hD.2.2.2 D' hsub hviab happrox

/-! ### 2. Zorn existence, overlapping-interiors uniqueness, and connected-curve uniqueness -/

/-- Union of an inclusion chain of approximately controllable sets is approximately
controllable. -/
theorem isApproxControllableSet_sUnion_of_isChain {φ : ℝ → M → W → M} {𝒲 : Set W}
    {c : Set (Set M)} (hchain : IsChain (· ⊆ ·) c)
    (hc : ∀ s ∈ c, IsApproxControllableSet φ 𝒲 s) : IsApproxControllableSet φ 𝒲 (⋃₀ c) := by
  rintro x ⟨s₁, hs₁, hxs₁⟩ y ⟨s₂, hs₂, hys₂⟩
  exact (hchain.total hs₁ hs₂).elim (fun h12 ↦ hc s₂ hs₂ x (h12 hxs₁) hys₂)
    (fun h21 ↦ hc s₁ hs₁ x hxs₁ (h21 hys₂))

/-- Every nonempty control-viable and approximately controllable set is contained in a control
set (via Zorn's lemma). -/
theorem exists_isControlSet_superset {φ : ℝ → M → W → M} {𝒲 : Set W} {S : Set M}
    (hne : S.Nonempty) (hviab : IsControlViable φ 𝒲 S) (happrox : IsApproxControllableSet φ 𝒲 S) :
    ∃ D : Set M, S ⊆ D ∧ IsControlSet φ 𝒲 D := by
  let 𝒜 : Set (Set M) := {D | S ⊆ D ∧ IsControlViable φ 𝒲 D ∧ IsApproxControllableSet φ 𝒲 D}
  obtain ⟨D, hSD, hmax⟩ := zorn_subset_nonempty 𝒜
    (fun c hc hchain ⟨s₀, hs₀⟩ ↦ ⟨⋃₀ c, ⟨(hc hs₀).1.trans (subset_sUnion_of_mem hs₀),
      isControlViable_sUnion fun s hs ↦ (hc hs).2.1,
      isApproxControllableSet_sUnion_of_isChain hchain fun s hs ↦ (hc hs).2.2⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩) S ⟨Subset.rfl, hviab, happrox⟩
  exact ⟨D, hSD, hne.mono hSD, hmax.prop.2.1, hmax.prop.2.2, fun D' hsub hviab' happrox' ↦
    Subset.antisymm (hmax.le_of_ge ⟨hSD.trans hsub, hviab', happrox'⟩ hsub) hsub⟩

/-- Two control sets whose interiors intersect must coincide whenever reachability is
transitive. -/
theorem IsControlSet.eq_of_interior_inter_nonempty {φ : ℝ → M → W → M} {𝒲 : Set W}
    {D₁ D₂ : Set M} (hD₁ : IsControlSet φ 𝒲 D₁) (hD₂ : IsControlSet φ 𝒲 D₂)
    (hinter : (interior D₁ ∩ interior D₂).Nonempty)
    (htrans : ∀ x y, y ∈ sysReachableFrom φ 𝒲 x →
      sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x) : D₁ = D₂ := by
  obtain ⟨p, hp₁, hp₂⟩ := hinter
  have hviab : IsControlViable φ 𝒲 (D₁ ∪ D₂) := isControlViable_union hD₁.viable hD₂.viable
  have hhalf : ∀ {A B : Set M}, IsControlSet φ 𝒲 A → IsControlSet φ 𝒲 B →
      p ∈ interior A → p ∈ interior B → ∀ q ∈ A, A ∪ B ⊆ closure (sysReachableFrom φ 𝒲 q) := by
    intro A B hA hB hpA hpB q hq
    obtain ⟨r, hrB, hr_reach⟩ := mem_closure_iff.mp
      (hA.approxControllable q hq (interior_subset hpA)) (interior B) isOpen_interior hpB
    exact union_subset (hA.approxControllable q hq)
      ((hB.approxControllable r (interior_subset hrB)).trans (closure_mono (htrans q r hr_reach)))
  have happrox : IsApproxControllableSet φ 𝒲 (D₁ ∪ D₂) := by
    rintro q (hq | hq)
    · exact hhalf hD₁ hD₂ hp₁ hp₂ q hq
    · exact union_comm D₂ D₁ ▸ hhalf hD₂ hD₁ hp₂ hp₁ q hq
  exact (hD₁.eq_of_subset subset_union_left hviab happrox).symm.trans
    (hD₂.eq_of_subset subset_union_right hviab happrox)

/-- Connected-curve uniqueness of control sets: if `γ` is continuous on `(0, 1]` and `γ α ∈
interior (D α)` for control sets `D α` (`α ∈ (0, 1]`), then `D α = D 1` for all `α ∈ (0, 1]`. -/
theorem IsControlSet.eq_of_continuous_curve_in_interior {φ : ℝ → M → W → M} {𝒲 : Set W}
    {γ : ℝ → M} {D : ℝ → Set M} (hγ : ContinuousOn γ (Set.Ioc 0 1))
    (hD : ∀ α ∈ Set.Ioc (0 : ℝ) 1, IsControlSet φ 𝒲 (D α))
    (hmem : ∀ α ∈ Set.Ioc (0 : ℝ) 1, γ α ∈ interior (D α))
    (htrans : ∀ x y, y ∈ sysReachableFrom φ 𝒲 x →
      sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1, D α = D 1 := by
  have : ConnectedSpace (Set.Ioc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioc zero_lt_one)
  have hγ_cont : Continuous (fun a : Set.Ioc (0 : ℝ) 1 ↦ γ a.1) :=
    continuousOn_iff_continuous_domRestrict.mp hγ
  have hloc : ∀ b : Set.Ioc (0 : ℝ) 1,
      ∃ V : Set (Set.Ioc (0 : ℝ) 1), IsOpen V ∧ b ∈ V ∧ ∀ c ∈ V, D c.1 = D b.1 := fun b ↦
    ⟨(fun a : Set.Ioc (0 : ℝ) 1 ↦ γ a.1) ⁻¹' interior (D b.1),
      isOpen_interior.preimage hγ_cont, hmem b.1 b.2, fun c hc ↦
        (hD c.1 c.2).eq_of_interior_inter_nonempty (hD b.1 b.2) ⟨γ c.1, hmem c.1 c.2, hc⟩ htrans⟩
  let S : Set (Set.Ioc (0 : ℝ) 1) := {a | D a.1 = D 1}
  have hopen : IsOpen S := isOpen_iff_forall_mem_open.mpr fun b hb ↦
    let ⟨V, hVo, hbV, hVc⟩ := hloc b; ⟨V, fun c hc ↦ (hVc c hc).trans hb, hVo, hbV⟩
  have hopen_compl : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun b hb ↦
    let ⟨V, hVo, hbV, hVc⟩ := hloc b
    ⟨V, fun c hc hEq ↦ hb ((hVc c hc).symm.trans hEq), hVo, hbV⟩
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hopen_compl, hopen⟩
    ⟨⟨1, zero_lt_one, le_rfl⟩, rfl⟩
  exact fun α hα ↦ (huniv ▸ trivial : (⟨α, hα⟩ : Set.Ioc (0 : ℝ) 1) ∈ S)

/-- If `γ` is continuous on `[0, 1]`, `γ 0 ∈ interior D₀` for a control set `D₀`, and `γ α ∈
interior (D α)` for control sets `D α` (`α ∈ (0, 1]`), then `D 1 = D₀`. -/
theorem IsControlSet.eq_of_continuous_curve_tendsto_interior {φ : ℝ → M → W → M} {𝒲 : Set W}
    {γ : ℝ → M} {D : ℝ → Set M} {D₀ : Set M} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hD₀ : IsControlSet φ 𝒲 D₀) (hγ₀ : γ 0 ∈ interior D₀)
    (hD : ∀ α ∈ Set.Ioc (0 : ℝ) 1, IsControlSet φ 𝒲 (D α))
    (hmem : ∀ α ∈ Set.Ioc (0 : ℝ) 1, γ α ∈ interior (D α))
    (htrans : ∀ x y, y ∈ sysReachableFrom φ 𝒲 x →
      sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x) : D 1 = D₀ := by
  have hall := IsControlSet.eq_of_continuous_curve_in_interior
    (hγ.mono Set.Ioc_subset_Icc_self) hD hmem htrans
  obtain ⟨U, hU_open, h0U, hU_sub⟩ := mem_nhdsWithin.mp
    (hγ.continuousWithinAt ⟨le_rfl, zero_le_one⟩ (isOpen_interior.mem_nhds hγ₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let α₀ : ℝ := min (δ / 2) 1
  have hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hδ) zero_lt_one, min_le_right _ _⟩
  have hα₀_ball : α₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα₀.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact (hall α₀ hα₀).symm.trans <| (hD α₀ hα₀).eq_of_interior_inter_nonempty hD₀
    ⟨γ α₀, hmem α₀ hα₀, hU_sub ⟨hball hα₀_ball, hα₀.1.le, hα₀.2⟩⟩ htrans

/-! ### 3. Point control-set criterion under neighborhood or state continuity -/

/-- Any approximately controllable set `D'` containing `p₀ ∈ interior (sysControllableTo φ 𝒲 p₀)`
is contained in `closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀`. -/
theorem subset_closure_reachable_inter_controllable_of_isApproxControllableSet
    {φ : ℝ → M → W → M} {𝒲 : Set W}
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    {p₀ : M} (hp₀_ctrl : p₀ ∈ interior (sysControllableTo φ 𝒲 p₀)) {D' : Set M} (hp₀D' : p₀ ∈ D')
    (happrox' : IsApproxControllableSet φ 𝒲 D') :
    D' ⊆ closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀ := fun x hx ↦ by
  obtain ⟨z, hz_int, hz_reach⟩ := mem_closure_iff.mp (happrox' x hx hp₀D')
    (interior (sysControllableTo φ 𝒲 p₀)) isOpen_interior hp₀_ctrl
  exact ⟨happrox' p₀ hp₀D' hx, sysReachableFrom_trans hconcat hz_reach
    (mem_sysControllableTo_iff_mem_sysReachableFrom.mp (interior_subset hz_int))⟩

/-- Any set inside `interior (sysReachableFrom φ 𝒲 p₀)` and `interior (sysControllableTo φ 𝒲 p₀)`
lies in `interior (closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀)`. -/
theorem subset_interior_closure_reachable_inter_controllable {φ : ℝ → M → W → M} {𝒲 : Set W}
    {p₀ : M} {S : Set M} (hreach : S ⊆ interior (sysReachableFrom φ 𝒲 p₀))
    (hctrl : S ⊆ interior (sysControllableTo φ 𝒲 p₀)) :
    S ⊆ interior (closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀) := by
  rw [interior_inter]; exact subset_inter (hreach.trans (interior_mono subset_closure)) hctrl

/-- Point control-set criterion under neighborhood control approximation. -/
theorem isControlSet_closure_reachable_inter_controllable_of_nhds {φ : ℝ → M → W → M}
    {𝒲 : Set W} (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 →
      ∃ v ∈ 𝒲, (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
        (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    (hstep : ∀ (x : M) {t₁ t : ℝ}, 0 ≤ t → t ≤ t₁ → ∀ u ∈ 𝒲,
      ∃ u' ∈ 𝒲, φ (t₁ - t) (φ t x u) u' = φ t₁ x u)
    (hnear : ∀ (x : M) {t : ℝ}, 0 ≤ t → ∀ u ∈ 𝒲,
      ∀ V ∈ 𝓝 (φ t x u), ∀ᶠ z in 𝓝 x, ∃ u' ∈ 𝒲, φ t z u' ∈ V)
    {p₀ : M} (hp₀_reach : p₀ ∈ closure (sysReachableFrom φ 𝒲 p₀))
    (hp₀_ctrl : p₀ ∈ interior (sysControllableTo φ 𝒲 p₀))
    (hu₀ : ∃ u₀ ∈ 𝒲, ∀ t ≥ (0 : ℝ),
      φ t p₀ u₀ ∈ closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀) :
    IsControlSet φ 𝒲 (closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀) := by
  have hp₀D : p₀ ∈ closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀ :=
    ⟨hp₀_reach, interior_subset hp₀_ctrl⟩
  refine ⟨⟨p₀, hp₀D⟩, ?_, fun _ ⟨_, hx_ctrl⟩ _ ⟨hy_cl, _⟩ ↦
    closure_mono (sysReachableFrom_subset_of_mem hconcat hx_ctrl) hy_cl,
    fun D' hsub _ happrox' ↦ Subset.antisymm
      (subset_closure_reachable_inter_controllable_of_isApproxControllableSet hconcat hp₀_ctrl
        (hsub hp₀D) happrox') hsub⟩
  rintro x ⟨hx_cl, t₁, ht₁, u₁, hu₁, hφ₁⟩
  obtain ⟨u₀, hu₀_mem, hφ₀⟩ := hu₀; obtain ⟨v, hv, hv_le, hv_ge⟩ := hconcat x ht₁ hu₁ hu₀_mem
  refine ⟨v, hv, fun t ht ↦ ?_⟩
  rcases le_total t t₁ with ht_le | ht₁_le
  · obtain ⟨u', hu', hstep_eq⟩ := hstep x ht ht_le u₁ hu₁
    have hcl : φ t x u₁ ∈ closure (sysReachableFrom φ 𝒲 p₀) := mem_closure_iff_nhds.mpr fun V hV ↦
      let ⟨z, ⟨u'', hu'', hφz⟩, hz_r⟩ := (mem_closure_iff_nhds.mp hx_cl) _ (hnear x ht u₁ hu₁ V hV)
      ⟨φ t z u'', hφz, sysReachableFrom_trans hconcat hz_r ⟨t, ht, u'', hu'', rfl⟩⟩
    exact hv_le t ⟨ht, ht_le⟩ ▸ ⟨hcl, t₁ - t, sub_nonneg.mpr ht_le, u', hu', hstep_eq.trans hφ₁⟩
  · rw [(add_sub_cancel t₁ t).symm, hv_ge (t - t₁) (sub_nonneg.mpr ht₁_le), hφ₁]
    exact hφ₀ (t - t₁) (sub_nonneg.mpr ht₁_le)

/-- Point control-set criterion under state-continuity of `x ↦ φ t x u`: if
`p₀ ∈ closure (sysReachableFrom φ 𝒲 p₀) ∩ interior (sysControllableTo φ 𝒲 p₀)` and an admissible
control keeps `p₀`'s forward trajectory inside that intersection, then it is a control set. -/
theorem isControlSet_closure_reachable_inter_controllable {φ : ℝ → M → W → M} {𝒲 : Set W}
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    (hcont : ∀ (t : ℝ), 0 ≤ t → ∀ u ∈ 𝒲, Continuous (fun x ↦ φ t x u))
    (hstep : ∀ (x : M) {t₁ t : ℝ}, 0 ≤ t → t ≤ t₁ → ∀ u ∈ 𝒲,
      ∃ u' ∈ 𝒲, φ (t₁ - t) (φ t x u) u' = φ t₁ x u)
    {p₀ : M} (hp₀_reach : p₀ ∈ closure (sysReachableFrom φ 𝒲 p₀))
    (hp₀_ctrl : p₀ ∈ interior (sysControllableTo φ 𝒲 p₀))
    (hu₀ : ∃ u₀ ∈ 𝒲, ∀ t ≥ (0 : ℝ),
      φ t p₀ u₀ ∈ closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀) :
    IsControlSet φ 𝒲 (closure (sysReachableFrom φ 𝒲 p₀) ∩ sysControllableTo φ 𝒲 p₀) :=
  isControlSet_closure_reachable_inter_controllable_of_nhds hconcat hstep
    (fun _ {_} ht u hu _ hV ↦
      Filter.Eventually.mono ((hcont _ ht u hu).continuousAt.preimage_mem_nhds hV)
        fun _ hz ↦ ⟨u, hu, hz⟩)
    hp₀_reach hp₀_ctrl hu₀

/-- Local accessibility of `(φ, 𝒲)`: for every `x` and `S > 0`, both `sysReachableUpTo` and
`sysControllableUpTo` have nonempty interior. -/
def IsLocallyAccessible (φ : ℝ → M → W → M) (𝒲 : Set W) : Prop :=
  ∀ (x : M) (S : ℝ), 0 < S →
    (interior (sysReachableUpTo φ 𝒲 S x)).Nonempty ∧
      (interior (sysControllableUpTo φ 𝒲 S x)).Nonempty

theorem isLocallyAccessible_def (φ : ℝ → M → W → M) (𝒲 : Set W) :
    IsLocallyAccessible φ 𝒲 = ∀ (x : M) (S : ℝ), 0 < S →
      (interior (sysReachableUpTo φ 𝒲 S x)).Nonempty ∧
        (interior (sysControllableUpTo φ 𝒲 S x)).Nonempty := by rfl

end TopologicalControlSets

/-! ### 4. Preservation under topological conjugacy -/

section ConjugacyPreservation

variable {M N W : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {φ : ℝ → M → W → M} {ψ : ℝ → N → W → N} {𝒲 : Set W}

private theorem homeomorph_symm_intertwines (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) :
    ∀ t ≥ (0 : ℝ), ∀ y : N, ∀ u ∈ 𝒲, h.symm (ψ t y u) = φ t (h.symm y) u := fun t ht y u hu ↦ by
  rw [← h.apply_symm_apply y, ← hconj t ht (h.symm y) u hu, h.symm_apply_apply, h.symm_apply_apply]

/-- Finite-horizon reachable sets commute with a topological conjugacy `h : M ≃ₜ N`. -/
theorem image_sysReachableUpTo_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) (S : ℝ) (x : M) :
    h '' sysReachableUpTo φ 𝒲 S x = sysReachableUpTo ψ 𝒲 S (h x) := by
  ext y; constructor
  · rintro ⟨_, ⟨t, ht, u, hu, rfl⟩, rfl⟩; exact ⟨t, ht, u, hu, (hconj t ht.1 x u hu).symm⟩
  · rintro ⟨t, ht, u, hu, rfl⟩; exact ⟨φ t x u, ⟨t, ht, u, hu, rfl⟩, hconj t ht.1 x u hu⟩

/-- Finite-horizon controllable sets commute with a topological conjugacy `h : M ≃ₜ N`. -/
theorem image_sysControllableUpTo_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) (S : ℝ) (x : M) :
    h '' sysControllableUpTo φ 𝒲 S x = sysControllableUpTo ψ 𝒲 S (h x) := by
  ext y; constructor
  · rintro ⟨z, ⟨t, ht, u, hu, rfl⟩, rfl⟩; exact ⟨t, ht, u, hu, (hconj t ht.1 z u hu).symm⟩
  · rintro ⟨t, ht, u, hu, hψ⟩; refine ⟨h.symm y, ⟨t, ht, u, hu, ?_⟩, h.apply_symm_apply y⟩
    exact h.injective (by rw [hconj t ht.1 _ u hu, h.apply_symm_apply, hψ])

/-- Forward-time reachable sets commute with a topological conjugacy `h : M ≃ₜ N`. -/
theorem image_sysReachableFrom_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) (x : M) :
    h '' sysReachableFrom φ 𝒲 x = sysReachableFrom ψ 𝒲 (h x) := by
  ext y; constructor
  · rintro ⟨_, ⟨t, ht, u, hu, rfl⟩, rfl⟩; exact ⟨t, ht, u, hu, (hconj t ht x u hu).symm⟩
  · rintro ⟨t, ht, u, hu, rfl⟩; exact ⟨φ t x u, ⟨t, ht, u, hu, rfl⟩, hconj t ht x u hu⟩

/-- Controllable sets commute with a topological conjugacy `h : M ≃ₜ N`. -/
theorem image_sysControllableTo_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) (x : M) :
    h '' sysControllableTo φ 𝒲 x = sysControllableTo ψ 𝒲 (h x) := by
  ext y; constructor
  · rintro ⟨z, ⟨t, ht, u, hu, rfl⟩, rfl⟩; exact ⟨t, ht, u, hu, (hconj t ht z u hu).symm⟩
  · rintro ⟨t, ht, u, hu, hψ⟩; refine ⟨h.symm y, ⟨t, ht, u, hu, ?_⟩, h.apply_symm_apply y⟩
    exact h.injective (by rw [hconj t ht _ u hu, h.apply_symm_apply, hψ])

private theorem isControlViable_image_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M}
    (hviab : IsControlViable φ 𝒲 D) : IsControlViable ψ 𝒲 (h '' D) := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨u, hu, hφ⟩ := hviab x hx
  exact ⟨u, hu, fun t ht ↦ ⟨φ t x u, hφ t ht, hconj t ht x u hu⟩⟩

/-- Control viability is preserved and reflected by topological conjugacy. -/
theorem isControlViable_image_homeomorph_iff (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M} :
    IsControlViable ψ 𝒲 (h '' D) ↔ IsControlViable φ 𝒲 D :=
  ⟨fun hψ ↦ by
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using
      isControlViable_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) hψ,
    isControlViable_image_homeomorph h hconj⟩

private theorem isApproxControllableSet_image_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M}
    (happrox : IsApproxControllableSet φ 𝒲 D) : IsApproxControllableSet ψ 𝒲 (h '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  calc h '' D ⊆ h '' closure (sysReachableFrom φ 𝒲 x) := image_mono (happrox x hx)
    _ = closure (sysReachableFrom ψ 𝒲 (h x)) := by
      rw [h.image_closure, image_sysReachableFrom_homeomorph h hconj]

/-- Approximate controllability is preserved and reflected by topological conjugacy. -/
theorem isApproxControllableSet_image_homeomorph_iff (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M} :
    IsApproxControllableSet ψ 𝒲 (h '' D) ↔ IsApproxControllableSet φ 𝒲 D :=
  ⟨fun hψ ↦ by
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using
      isApproxControllableSet_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) hψ,
    isApproxControllableSet_image_homeomorph h hconj⟩

private theorem isControlSet_image_homeomorph (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M}
    (hD : IsControlSet φ 𝒲 D) : IsControlSet ψ 𝒲 (h '' D) := by
  refine ⟨hD.nonempty.image h, isControlViable_image_homeomorph h hconj hD.viable,
    isApproxControllableSet_image_homeomorph h hconj hD.approxControllable,
    fun D' hsub hviab' happrox' ↦ ?_⟩
  have hsub_symm : D ⊆ h.symm '' D' := fun x hx ↦ ⟨h x, hsub ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩
  have hEq := hD.eq_of_subset hsub_symm
    (isControlViable_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) hviab')
    (isApproxControllableSet_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) happrox')
  calc D' = h '' (h.symm '' D') := by simp [image_image]
    _ = h '' D := by rw [hEq]

/-- Control sets are preserved and reflected by topological conjugacy. -/
theorem isControlSet_image_homeomorph_iff (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M} :
    IsControlSet ψ 𝒲 (h '' D) ↔ IsControlSet φ 𝒲 D :=
  ⟨fun hψ ↦ by
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using
      isControlSet_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) hψ,
    isControlSet_image_homeomorph h hconj⟩

/-- Transfer of the unique control set with nonempty interior along a topological conjugacy
`h : M ≃ₜ N`, together with `interior (h '' D) = h '' interior D`. -/
theorem isControlSet_image_homeomorph_unique (h : M ≃ₜ N)
    (hconj : ∀ t ≥ (0 : ℝ), ∀ x : M, ∀ u ∈ 𝒲, h (φ t x u) = ψ t (h x) u) {D : Set M}
    (hD : IsControlSet φ 𝒲 D) (hint : (interior D).Nonempty)
    (huniq : ∀ E : Set M, IsControlSet φ 𝒲 E → (interior E).Nonempty → E = D) :
    IsControlSet ψ 𝒲 (h '' D) ∧ interior (h '' D) = h '' interior D ∧
      (interior (h '' D)).Nonempty ∧
      ∀ E' : Set N, IsControlSet ψ 𝒲 E' → (interior E').Nonempty → E' = h '' D := by
  have hint_eq : interior (h '' D) = h '' interior D := (h.image_interior D).symm
  refine ⟨(isControlSet_image_homeomorph_iff h hconj).mpr hD, hint_eq,
    hint_eq ▸ hint.image h, fun E' hE' hintE' ↦ ?_⟩
  have hEq : h.symm '' E' = D := huniq _
    (isControlSet_image_homeomorph h.symm (homeomorph_symm_intertwines h hconj) hE')
    ((h.symm.image_interior E').symm ▸ hintE'.image h.symm)
  calc E' = h '' (h.symm '' E') := by simp [image_image]
    _ = h '' D := by rw [hEq]

end ConjugacyPreservation

/-! ### 5. Metric local-accessibility consequences for control sets -/

section MetricLocalAccessibility

variable {M W : Type*} [MetricSpace M] {φ : ℝ → M → W → M} {𝒲 : Set W}

/-- Under local accessibility and small-time ball shrinking, any approximately controllable
neighborhood `W₀` of `p₀` lies in `sysControllableTo φ 𝒲 p₀`, placing `p₀` in its interior. -/
theorem subset_sysControllableTo_of_locallyAccessible
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    (hacc : IsLocallyAccessible φ 𝒲)
    (hsmall : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ S > 0,
      sysReachableUpTo φ 𝒲 S x ⊆ Metric.ball x ε ∧
        sysControllableUpTo φ 𝒲 S x ⊆ Metric.ball x ε)
    {W₀ : Set M} {p₀ : M} (hp₀ : p₀ ∈ interior W₀) (happrox : IsApproxControllableSet φ 𝒲 W₀) :
    W₀ ⊆ sysControllableTo φ 𝒲 p₀ ∧ p₀ ∈ interior (sysControllableTo φ 𝒲 p₀) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  obtain ⟨S, hS, -, hC_sub⟩ := hsmall p₀ ε hε; obtain ⟨z₀, hz₀⟩ := (hacc p₀ S hS).2
  have hU_sub : interior (sysControllableUpTo φ 𝒲 S p₀) ⊆ W₀ :=
    interior_subset.trans (hC_sub.trans (hball.trans interior_subset))
  have hsub : W₀ ⊆ sysControllableTo φ 𝒲 p₀ := fun x hx ↦ by
    obtain ⟨z, hz_int, hz_reach⟩ := mem_closure_iff.mp (happrox x hx (hU_sub hz₀))
      (interior (sysControllableUpTo φ 𝒲 S p₀)) isOpen_interior hz₀
    exact sysReachableFrom_trans hconcat hz_reach (mem_sysControllableTo_iff_mem_sysReachableFrom.mp
      (sysControllableUpTo_subset_sysControllableTo φ 𝒲 S p₀ (interior_subset hz_int)))
  exact ⟨hsub, interior_mono hsub hp₀⟩

/-- Under local accessibility and small-time ball shrinking, every state `x` of a control set `E`
reaches every point of `interior E` (`interior E ⊆ sysReachableFrom φ 𝒲 x`). -/
theorem interior_subset_sysReachableFrom_of_isControlSet
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    (hacc : IsLocallyAccessible φ 𝒲)
    (hsmall : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ S > 0,
      sysReachableUpTo φ 𝒲 S x ⊆ Metric.ball x ε ∧
        sysControllableUpTo φ 𝒲 S x ⊆ Metric.ball x ε)
    {E : Set M} (hE : IsControlSet φ 𝒲 E) {x : M} (hx : x ∈ E) :
    interior E ⊆ sysReachableFrom φ 𝒲 x :=
  fun _ hy ↦ (subset_sysControllableTo_of_locallyAccessible
    hconcat hacc hsmall hy hE.approxControllable).1 hx

/-- Under local accessibility, small-time ball shrinking, and state-continuity, every control set
`E` with nonempty interior satisfies `closure E = closure (interior E)`. -/
theorem closure_eq_closure_interior_of_isControlSet
    (hconcat : ∀ (x : M) {t₁ : ℝ}, 0 ≤ t₁ → ∀ {u₁ u₂ : W}, u₁ ∈ 𝒲 → u₂ ∈ 𝒲 → ∃ v ∈ 𝒲,
      (∀ t ∈ Set.Icc 0 t₁, φ t x v = φ t x u₁) ∧
      (∀ t ≥ 0, φ (t₁ + t) x v = φ t (φ t₁ x u₁) u₂))
    (hcont : ∀ (t : ℝ), 0 ≤ t → ∀ u ∈ 𝒲, Continuous (fun x ↦ φ t x u))
    (hstep : ∀ (x : M) {t₁ t : ℝ}, 0 ≤ t → t ≤ t₁ → ∀ u ∈ 𝒲,
      ∃ u' ∈ 𝒲, φ (t₁ - t) (φ t x u) u' = φ t₁ x u)
    (hacc : IsLocallyAccessible φ 𝒲)
    (hsmall : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ S > 0,
      sysReachableUpTo φ 𝒲 S x ⊆ Metric.ball x ε ∧
        sysControllableUpTo φ 𝒲 S x ⊆ Metric.ball x ε)
    {E : Set M} (hE : IsControlSet φ 𝒲 E) (hne : (interior E).Nonempty) :
    closure E = closure (interior E) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono interior_subset)
  obtain ⟨w₀, hw₀⟩ := hne; have hw₀E : w₀ ∈ E := interior_subset hw₀
  have hE_ctrl : E ⊆ sysControllableTo φ 𝒲 w₀ := fun q hq ↦
    interior_subset_sysReachableFrom_of_isControlSet hconcat hacc hsmall hE hq hw₀
  have hE_sub : E ⊆ closure (sysReachableFrom φ 𝒲 w₀) ∩ sysControllableTo φ 𝒲 w₀ :=
    subset_inter (hE.approxControllable w₀ hw₀E) hE_ctrl
  obtain ⟨u₀, hu₀, hφ₀⟩ := hE.viable w₀ hw₀E
  have hstar_cs := isControlSet_closure_reachable_inter_controllable hconcat hcont hstep
    (hE.approxControllable w₀ hw₀E hw₀E) (interior_mono hE_ctrl hw₀)
    ⟨u₀, hu₀, fun t ht ↦ hE_sub (hφ₀ t ht)⟩
  have hstar_eq : closure (sysReachableFrom φ 𝒲 w₀) ∩ sysControllableTo φ 𝒲 w₀ = E :=
    hE.eq_of_subset hE_sub hstar_cs.viable hstar_cs.approxControllable
  intro x hx; rw [mem_closure_iff]; intro V hV_open hxV
  obtain ⟨t₁, ht₁, u₁, hu₁, hφ₁⟩ := hE_ctrl hx
  let G : Set M := (fun z ↦ φ t₁ z u₁) ⁻¹' interior E ∩ V
  have hG_open : IsOpen G := (isOpen_interior.preimage (hcont t₁ ht₁ u₁ hu₁)).inter hV_open
  have hxG : x ∈ G := ⟨by simpa only [mem_preimage] using hφ₁.symm ▸ hw₀, hxV⟩
  obtain ⟨z₀, hz₀G, hz₀_reach⟩ :=
    mem_closure_iff.mp (hE.approxControllable w₀ hw₀E hx) G hG_open hxG
  obtain ⟨δ, hδ, hball_z₀⟩ := Metric.isOpen_iff.mp hG_open z₀ hz₀G
  obtain ⟨S, hS, hR_sub, -⟩ := hsmall z₀ δ hδ
  have hU₀_sub_G : interior (sysReachableUpTo φ 𝒲 S z₀) ⊆ G :=
    interior_subset.trans (hR_sub.trans hball_z₀)
  have hU₀_sub_E : interior (sysReachableUpTo φ 𝒲 S z₀) ⊆ E := hstar_eq ▸ fun y hy ↦
    ⟨subset_closure (sysReachableFrom_trans hconcat hz₀_reach
        (sysReachableUpTo_subset_sysReachableFrom φ 𝒲 S z₀ (interior_subset hy))),
      sysReachableFrom_trans hconcat ⟨t₁, ht₁, u₁, hu₁, rfl⟩
        (hE_ctrl (interior_subset (hU₀_sub_G hy).1))⟩
  obtain ⟨y₀, hy₀⟩ := (hacc z₀ S hS).1
  exact ⟨y₀, (hU₀_sub_G hy₀).2, interior_maximal hU₀_sub_E isOpen_interior hy₀⟩

end MetricLocalAccessibility

end Papers.arxiv_2212_05308
