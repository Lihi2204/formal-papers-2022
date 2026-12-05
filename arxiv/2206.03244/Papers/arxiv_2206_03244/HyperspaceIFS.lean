module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Topology.Hyperspace.CompactLimits
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Iterated Function Systems, Strict and Pointwise Attractors, and Vietoris–Kuratowski Limits

This module formalizes Sections 1 and 2 of Magdalena Nowak, *Pointwise attractors which are not
strict* (`arXiv:2206.03244`), under standard Lean axioms on Mathlib's Vietoris hyperspace
`TopologicalSpace.NonemptyCompacts X` and continuous self-map families `Finset C(X, X)`:

1. **Barnsley–Hutchinson operators and singleton orbits**: set-level operator `ifsSetOp`,
   hyperspace operator `ifsOp`, singleton orbit `ifsPointOrbit`, Vietoris continuity
   `continuous_ifsOp`, finite-union and iterate algebra, and family monotonicity.
2. **Vietoris basis, Kuratowski sequential set limits, and sequential limit calculus**:
   subbasis/basis convergence characterizations on `TopologicalSpace.NonemptyCompacts X`,
   `IsKuratowskiLimit` bridging `TopologicalSpace.seqSetLiminf` and
   `TopologicalSpace.seqSetLimsup`, first-countable subsequential characterization of the upper
   limit, Vietoris-to-Kuratowski implication in Hausdorff spaces, equivalence on compact spaces
   and inside compact supersets, finite-union preservation, inclusion monotonicity, and the
   Vietoris and Kuratowski squeeze theorems.
3. **Strict and pointwise attractors, basins, invariance, and homeomorphism conjugacy**:
   `IsStrictAttractor`, `strictBasin`, `pointwiseBasin`, and `IsPointwiseAttractor`, with
   maximality and openness of `strictBasin`, openness of `pointwiseBasin` for pointwise attractors,
   fixed-point invariance under `ifsOp`, strict-implies-pointwise, and homeomorphism conjugacy.
4. **Classical contracting IFS examples**: bridge from hyperbolic contracting IFSs on complete
   metric spaces to strict attractors with global basin `Set.univ`, instantiated on
   $(\mathbb{R}, \{x/2\})$, $(\mathbb{R}, \{x/2, (x+1)/2\})$, and
   $(\mathbb{C}, \{z/2, (z+1)/2, (z+i)/2, (z+1+i)/2\})$.
5. **Kwietniak's counterexample**: the continuous translation $\varphi(x) = x + 1$,
   $\varphi(\infty) = \infty$ on $\hat{\mathbb{R}} = \mathrm{OnePoint}\,\mathbb{R}$ (and its
   conjugate on $S^1$), where $\{\infty\}$ is a pointwise attractor with global basin
   $\hat{\mathbb{R}}$ yet not a strict attractor since $\varphi^{[n]}(\{\infty\} \cup (-\infty, x])$
   converges to $\hat{\mathbb{R}} \neq \{\infty\}$.

## Main declarations

- `Papers.arxiv_2206_03244.ifsSetOp`, `Papers.arxiv_2206_03244.ifsOp`,
  `Papers.arxiv_2206_03244.ifsPointOrbit`, `Papers.arxiv_2206_03244.continuous_ifsOp`.
- `Papers.arxiv_2206_03244.IsKuratowskiLimit`,
  `Papers.arxiv_2206_03244.isKuratowskiLimit_of_tendsto`,
  `Papers.arxiv_2206_03244.tendsto_iff_isKuratowskiLimit`,
  `Papers.arxiv_2206_03244.tendsto_iff_isKuratowskiLimit_of_subset_isCompact`,
  `Papers.arxiv_2206_03244.tendsto_finset_sup'`,
  `Papers.arxiv_2206_03244.tendsto_nonemptyCompacts_squeeze`,
  `Papers.arxiv_2206_03244.isKuratowskiLimit_squeeze`.
- `Papers.arxiv_2206_03244.IsStrictAttractor`, `Papers.arxiv_2206_03244.strictBasin`,
  `Papers.arxiv_2206_03244.pointwiseBasin`, `Papers.arxiv_2206_03244.IsPointwiseAttractor`,
  `Papers.arxiv_2206_03244.tendsto_ifsOp_iterate_of_subset_strictBasin`,
  `Papers.arxiv_2206_03244.IsStrictAttractor.isPointwiseAttractor`,
  `Papers.arxiv_2206_03244.IsPointwiseAttractor.ifsOp_eq`,
  `Papers.arxiv_2206_03244.IsPointwiseAttractor.isOpen_pointwiseBasin`,
  `Papers.arxiv_2206_03244.ifsConj`.
- `Papers.arxiv_2206_03244.isStrictAttractor_of_contracting_of_ifsSetOp_eq`,
  `Papers.arxiv_2206_03244.isStrictAttractor_halfSingletonIFS`,
  `Papers.arxiv_2206_03244.isStrictAttractor_unitIntervalIFS`,
  `Papers.arxiv_2206_03244.isStrictAttractor_unitSquareIFS`.
- `Papers.arxiv_2206_03244.kwietniakMap`, `Papers.arxiv_2206_03244.kwietniakCompact`,
  `Papers.arxiv_2206_03244.pointwiseBasin_kwietniak`,
  `Papers.arxiv_2206_03244.isPointwiseAttractor_kwietniak`,
  `Papers.arxiv_2206_03244.not_tendsto_kwietniakCompact`,
  `Papers.arxiv_2206_03244.not_isStrictAttractor_kwietniak`,
  `Papers.arxiv_2206_03244.isPointwiseAttractor_kwietniakCircle`,
  `Papers.arxiv_2206_03244.not_isStrictAttractor_kwietniakCircle`.

## Source correspondence

- Section 1:
  - Definition 1.1: `ifsSetOp`, `ifsOp`, `ifsPointOrbit`, `coe_ifsOp`, `coe_ifsOp_iterate`,
    `coe_ifsPointOrbit`, `continuous_ifsOp`.
  - Definition 1.2: `IsStrictAttractor`, `strictBasin`, `isOpen_strictBasin`,
    `tendsto_ifsOp_iterate_of_subset_strictBasin`, `isStrictAttractor_iff_subset_strictBasin`.
  - Classical Hutchinson examples: `strictBasin_eq_univ_of_contracting_of_ifsSetOp_eq`,
    `isStrictAttractor_of_contracting_of_ifsSetOp_eq`, `isStrictAttractor_halfSingletonIFS`,
    `isStrictAttractor_unitIntervalIFS`, `isStrictAttractor_unitSquareIFS`.
  - Definition 1.3 and attractor properties: `pointwiseBasin`, `IsPointwiseAttractor`,
    `strictBasin_subset_pointwiseBasin`, `IsStrictAttractor.isPointwiseAttractor`,
    `IsPointwiseAttractor.ifsOp_eq`, `IsPointwiseAttractor.ifsSetOp_eq`,
    `IsStrictAttractor.ifsOp_eq`, `IsPointwiseAttractor.isOpen_pointwiseBasin`, `ifsConj`,
    `isStrictAttractor_ifsConj_iff`, `isPointwiseAttractor_ifsConj_iff`, `strictBasin_ifsConj`,
    `pointwiseBasin_ifsConj`.
  - Example 1.4: `kwietniakMap`, `kwietniakCompact`,
    `pointwiseBasin_kwietniak`, `isPointwiseAttractor_kwietniak`, `not_tendsto_kwietniakCompact`,
    `not_isStrictAttractor_kwietniak`, `onePointRealHomeoUnitCircle`,
    `isPointwiseAttractor_kwietniakCircle`, `not_isStrictAttractor_kwietniakCircle`.
- Section 2:
  - Vietoris basis and Kuratowski limits: `tendsto_nonemptyCompacts_iff`,
    `tendsto_nonemptyCompacts_iff_vietorisBasic`, `IsKuratowskiLimit`,
    `mem_seqSetLimsup_iff_exists_seq_subseq`.
  - Remark 2.1: `(i)` `isKuratowskiLimit_of_tendsto`;
    `(ii)` `tendsto_iff_isKuratowskiLimit`;
    `(iii)` `tendsto_iff_isKuratowskiLimit_of_subset_isCompact`,
    `tendsto_iff_isKuratowskiLimit_of_le`;
    `(iv)` `tendsto_sup_nonemptyCompacts`, `tendsto_finset_sup'`;
    `(v)` `seqSetLiminf_and_seqSetLimsup_mono_of_subset`;
    `(vi)` `tendsto_nonemptyCompacts_squeeze`, `isKuratowskiLimit_squeeze`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped NNReal OnePoint

namespace Papers.arxiv_2206_03244

/-! ### Part 1: Barnsley–Hutchinson Operators and Singleton Orbits -/

section BarnsleyHutchinson

variable {X : Type*} [TopologicalSpace X]

/-- Set-level Barnsley–Hutchinson operator $\mathcal{F}(S) = \bigcup_{f \in \mathcal{F}} f(S)$
for a finite family `F : Finset C(X, X)` of continuous self-maps on `X`. -/
def ifsSetOp (F : Finset C(X, X)) (S : Set X) : Set X := ⋃ f ∈ F, f '' S
/-- Definitional unfolding of `ifsSetOp`. -/
lemma ifsSetOp_def (F : Finset C(X, X)) (S : Set X) : ifsSetOp F S = ⋃ f ∈ F, f '' S := by rfl
/-- Membership characterization for `ifsSetOp`. -/
@[simp, grind =] lemma mem_ifsSetOp_iff {F : Finset C(X, X)} {S : Set X} {x : X} :
    x ∈ ifsSetOp F S ↔ ∃ f ∈ F, ∃ y ∈ S, f y = x := by simp [ifsSetOp]
/-- The empty map family sends every subset to `∅`. -/
@[simp, grind =] lemma ifsSetOp_empty (S : Set X) : ifsSetOp (∅ : Finset C(X, X)) S = ∅ := by
  simp [ifsSetOp]
/-- Any map family sends `∅` to `∅`. -/
@[simp, grind =] lemma ifsSetOp_empty_right (F : Finset C(X, X)) : ifsSetOp F ∅ = ∅ := by
  simp [ifsSetOp]
/-- For a singleton family `{f}`, `ifsSetOp {f} S` is the direct image `f '' S`. -/
@[simp, grind =] lemma ifsSetOp_singleton (f : C(X, X)) (S : Set X) :
    ifsSetOp {f} S = f '' S := by simp [ifsSetOp]
/-- Adding a map `f` to `F` adds `f '' S` to `ifsSetOp F S`. -/
@[simp] lemma ifsSetOp_insert [DecidableEq C(X, X)] (f : C(X, X)) (F : Finset C(X, X))
    (S : Set X) : ifsSetOp (insert f F) S = f '' S ∪ ifsSetOp F S := by ext x; simp

/-- `ifsSetOp` distributes over union of map families. -/
lemma ifsSetOp_union [DecidableEq C(X, X)] (F₁ F₂ : Finset C(X, X)) (S : Set X) :
    ifsSetOp (F₁ ∪ F₂) S = ifsSetOp F₁ S ∪ ifsSetOp F₂ S := by
  ext x; simp [or_and_right, exists_or]

/-- `ifsSetOp` distributes over binary set unions. -/
lemma ifsSetOp_union_right (F : Finset C(X, X)) (S₁ S₂ : Set X) :
    ifsSetOp F (S₁ ∪ S₂) = ifsSetOp F S₁ ∪ ifsSetOp F S₂ := by
  ext x; simp only [ifsSetOp_def, image_union, mem_iUnion, mem_union, exists_prop]
  exact ⟨fun ⟨f, hf, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨f, hf, h1⟩) (fun h2 ↦ Or.inr ⟨f, hf, h2⟩),
    fun h ↦ h.elim (fun ⟨f, hf, h1⟩ ↦ ⟨f, hf, Or.inl h1⟩) (fun ⟨f, hf, h2⟩ ↦ ⟨f, hf, Or.inr h2⟩)⟩

/-- `ifsSetOp` commutes with arbitrary indexed unions of subsets. -/
lemma ifsSetOp_iUnion {ι : Type*} (F : Finset C(X, X)) (S : ι → Set X) :
    ifsSetOp F (⋃ i, S i) = ⋃ i, ifsSetOp F (S i) := by
  ext x; simp only [mem_ifsSetOp_iff, mem_iUnion]; tauto

/-- Monotonicity of `ifsSetOp` in the subset argument. -/
lemma ifsSetOp_mono {F : Finset C(X, X)} {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    ifsSetOp F S₁ ⊆ ifsSetOp F S₂ := biUnion_mono Subset.rfl fun _ _ ↦ image_mono h
/-- Monotonicity of `ifsSetOp` in the map family. -/
lemma ifsSetOp_mono_family {F₁ F₂ : Finset C(X, X)} (h : F₁ ⊆ F₂) (S : Set X) :
    ifsSetOp F₁ S ⊆ ifsSetOp F₂ S := biUnion_subset_biUnion_left h
/-- `ifsSetOp` preserves finiteness of subsets. -/
lemma finite_ifsSetOp {F : Finset C(X, X)} {S : Set X} (hS : S.Finite) : (ifsSetOp F S).Finite :=
  F.finite_toSet.biUnion fun f _ ↦ hS.image f

/-- Zeroth iterate of `ifsSetOp`. -/
@[simp, grind =] lemma ifsSetOp_iterate_zero (F : Finset C(X, X)) (S : Set X) :
    (ifsSetOp F)^[0] S = S := by rfl
/-- Successor iterate of `ifsSetOp` by outer application. -/
lemma ifsSetOp_iterate_succ (F : Finset C(X, X)) (n : ℕ) (S : Set X) :
    (ifsSetOp F)^[n + 1] S = ifsSetOp F ((ifsSetOp F)^[n] S) :=
  Function.iterate_succ_apply' (ifsSetOp F) n S

/-- Iterating `ifsSetOp` for a singleton family `{φ}` equals direct image under `φ^[n]`. -/
@[simp] lemma ifsSetOp_iterate_singleton_map (φ : C(X, X)) (n : ℕ) (S : Set X) :
    (ifsSetOp {φ})^[n] S = (⇑φ)^[n] '' S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ifsSetOp_iterate_succ, ih, ifsSetOp_singleton, ← image_comp, Function.iterate_succ']

/-- Iterates of `ifsSetOp` distribute over binary set unions. -/
lemma ifsSetOp_iterate_union_right (F : Finset C(X, X)) (n : ℕ) (S₁ S₂ : Set X) :
    (ifsSetOp F)^[n] (S₁ ∪ S₂) = (ifsSetOp F)^[n] S₁ ∪ (ifsSetOp F)^[n] S₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ifsSetOp_iterate_succ, ih, ifsSetOp_union_right, ← ifsSetOp_iterate_succ,
      ← ifsSetOp_iterate_succ]

/-- Iterates of `ifsSetOp` commute with arbitrary indexed unions. -/
lemma ifsSetOp_iterate_iUnion {ι : Type*} (F : Finset C(X, X)) (n : ℕ) (S : ι → Set X) :
    (ifsSetOp F)^[n] (⋃ i, S i) = ⋃ i, (ifsSetOp F)^[n] (S i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp_rw [ifsSetOp_iterate_succ, ih, ifsSetOp_iUnion]

/-- Monotonicity of `(ifsSetOp F)^[n]` in the subset argument. -/
lemma ifsSetOp_iterate_mono {F : Finset C(X, X)} (n : ℕ) {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    (ifsSetOp F)^[n] S₁ ⊆ (ifsSetOp F)^[n] S₂ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [ifsSetOp_iterate_succ, ifsSetOp_iterate_succ]; exact ifsSetOp_mono ih

/-- Monotonicity of `(ifsSetOp F)^[n]` in the map family: $W \subseteq \mathcal{F}$ implies
$W^n(S) \subseteq \mathcal{F}^n(S)$. -/
lemma ifsSetOp_iterate_mono_family {W F : Finset C(X, X)} (hWF : W ⊆ F) (n : ℕ) (S : Set X) :
    (ifsSetOp W)^[n] S ⊆ (ifsSetOp F)^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [ifsSetOp_iterate_succ, ifsSetOp_iterate_succ]
    exact (ifsSetOp_mono_family hWF _).trans (ifsSetOp_mono ih)

/-- Forward invariance under `ifsSetOp F` propagates to all iterates on subsets of `D`. -/
lemma ifsSetOp_iterate_subset_of_subset {F : Finset C(X, X)} {S D : Set X}
    (hD : ifsSetOp F D ⊆ D) (hSD : S ⊆ D) (n : ℕ) : (ifsSetOp F)^[n] S ⊆ D := by
  induction n with
  | zero => exact hSD
  | succ n ih => rw [ifsSetOp_iterate_succ]; exact (ifsSetOp_mono ih).trans hD

/-- Iterates of `ifsSetOp F` preserve finiteness of subsets. -/
lemma finite_ifsSetOp_iterate {F : Finset C(X, X)} {S : Set X} (hS : S.Finite) (n : ℕ) :
    ((ifsSetOp F)^[n] S).Finite := by
  induction n with
  | zero => exact hS
  | succ n ih => rw [ifsSetOp_iterate_succ]; exact finite_ifsSetOp ih

/-- Coercion of `Finset.sup'` in `NonemptyCompacts X` equals the `Finset`-indexed union. -/
lemma coe_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → NonemptyCompacts X) :
    ((s.sup' hs f : NonemptyCompacts X) : Set X) = ⋃ i ∈ s, (f i : Set X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih => rw [Finset.sup'_cons ht, NonemptyCompacts.coe_sup, ih]; ext x; simp

/-- Continuity of `Finset.sup'` in `NonemptyCompacts X` with the Vietoris topology. -/
theorem continuous_finset_sup' {ι Y : Type*} [TopologicalSpace Y] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Y → NonemptyCompacts X} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ s.sup' hs (fun i ↦ f i y)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Hyperspace Barnsley–Hutchinson operator $\mathcal{F} : \mathcal{K}(X) \to \mathcal{K}(X)$
sending $S$ to $\bigcup_{f \in \mathcal{F}} f(S)$. -/
def ifsOp {F : Finset C(X, X)} (hF : F.Nonempty) (S : NonemptyCompacts X) :
    NonemptyCompacts X where
  carrier := ifsSetOp F (S : Set X)
  isCompact' := F.finite_toSet.isCompact_biUnion fun f _ ↦ S.isCompact.image f.continuous
  nonempty' :=
    let ⟨f, hf⟩ := hF
    (S.nonempty.image f).mono (subset_biUnion_of_mem (u := fun g : C(X, X) ↦ g '' (S : Set X)) hf)

/-- Coercion of `ifsOp hF S` to `Set X` equals `ifsSetOp F S`. -/
@[simp, norm_cast, grind =] lemma coe_ifsOp {F : Finset C(X, X)} (hF : F.Nonempty)
    (S : NonemptyCompacts X) : (ifsOp hF S : Set X) = ifsSetOp F (S : Set X) := by rfl
/-- Membership in `ifsOp hF S` iff membership in some branch image `f '' S` (`f ∈ F`). -/
@[simp, grind =] lemma mem_ifsOp_iff {F : Finset C(X, X)} (hF : F.Nonempty)
    {S : NonemptyCompacts X} {x : X} : x ∈ ifsOp hF S ↔ ∃ f ∈ F, ∃ y ∈ S, f y = x := by
  rw [← SetLike.mem_coe, coe_ifsOp, mem_ifsSetOp_iff]; rfl
/-- Representation of `ifsOp hF S` as `Finset.sup'` of `S.map f f.continuous` over `f ∈ F`. -/
lemma ifsOp_eq_finset_sup' {F : Finset C(X, X)} (hF : F.Nonempty) (S : NonemptyCompacts X) :
    ifsOp hF S = F.sup' hF (fun f ↦ S.map f f.continuous) := by ext x; simp [coe_finset_sup']

/-- `ifsOp hF` is continuous on `NonemptyCompacts X` in the Vietoris topology. -/
@[fun_prop] theorem continuous_ifsOp {F : Finset C(X, X)} (hF : F.Nonempty) :
    Continuous (ifsOp hF) := by
  rw [funext (ifsOp_eq_finset_sup' hF)]
  exact continuous_finset_sup' hF fun f _ ↦ f.continuous.nonemptyCompacts_map

/-- Coercion of `(ifsOp hF)^[n] S` to `Set X` equals `(ifsSetOp F)^[n] S`. -/
@[simp, grind =] lemma coe_ifsOp_iterate {F : Finset C(X, X)} (hF : F.Nonempty)
    (S : NonemptyCompacts X) (n : ℕ) :
    ((ifsOp hF)^[n] S : Set X) = (ifsSetOp F)^[n] (S : Set X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', coe_ifsOp, ih, ← ifsSetOp_iterate_succ]

/-- For `{φ}`, `ifsOp` coincides with `NonemptyCompacts.map φ`. -/
@[simp] lemma ifsOp_singleton (φ : C(X, X)) (S : NonemptyCompacts X) :
    ifsOp (Finset.singleton_nonempty φ) S = S.map φ φ.continuous := by ext x; simp
/-- Iterating `ifsOp` for `{φ}` equals `NonemptyCompacts.map (φ^[n])`. -/
lemma ifsOp_iterate_singleton_map (φ : C(X, X)) (S : NonemptyCompacts X) (n : ℕ) :
    (ifsOp (Finset.singleton_nonempty φ))^[n] S = S.map (⇑φ)^[n] (φ.continuous.iterate n) := by
  ext x; simp
/-- Monotonicity of `ifsOp hF` on `NonemptyCompacts X`. -/
lemma ifsOp_mono {F : Finset C(X, X)} (hF : F.Nonempty) {S₁ S₂ : NonemptyCompacts X}
    (h : S₁ ≤ S₂) : ifsOp hF S₁ ≤ ifsOp hF S₂ := ifsSetOp_mono h
/-- `ifsOp hF` preserves binary suprema in `NonemptyCompacts X`. -/
@[simp] lemma ifsOp_sup {F : Finset C(X, X)} (hF : F.Nonempty) (S₁ S₂ : NonemptyCompacts X) :
    ifsOp hF (S₁ ⊔ S₂) = ifsOp hF S₁ ⊔ ifsOp hF S₂ :=
  NonemptyCompacts.ext (ifsSetOp_union_right F S₁ S₂)

/-- Iterates of `ifsOp hF` preserve binary suprema in `NonemptyCompacts X`. -/
lemma ifsOp_iterate_sup {F : Finset C(X, X)} (hF : F.Nonempty) (n : ℕ)
    (S₁ S₂ : NonemptyCompacts X) :
    (ifsOp hF)^[n] (S₁ ⊔ S₂) = (ifsOp hF)^[n] S₁ ⊔ (ifsOp hF)^[n] S₂ := by
  apply NonemptyCompacts.ext; simpa using ifsSetOp_iterate_union_right F n S₁ S₂

/-- Iterates of `ifsOp hF` commute with `Finset.sup'` in `NonemptyCompacts X`. -/
lemma ifsOp_iterate_finset_sup' {ι : Type*} {F : Finset C(X, X)} (hF : F.Nonempty) (n : ℕ)
    {s : Finset ι} (hs : s.Nonempty) (K : ι → NonemptyCompacts X) :
    (ifsOp hF)^[n] (s.sup' hs K) = s.sup' hs (fun i ↦ (ifsOp hF)^[n] (K i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih => rw [Finset.sup'_cons ht, ifsOp_iterate_sup, ih, Finset.sup'_cons ht]

/-- Singleton orbit $\mathcal{F}^n(x) := \mathcal{F}^n(\{x\}) \in \mathcal{K}(X)$. -/
def ifsPointOrbit {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) : NonemptyCompacts X :=
  (ifsOp hF)^[n] {x}
/-- Definitional unfolding of `ifsPointOrbit`. -/
lemma ifsPointOrbit_def {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) :
    ifsPointOrbit hF x n = (ifsOp hF)^[n] {x} := by rfl
/-- Coercion of `ifsPointOrbit hF x n` to `Set X` equals `(ifsSetOp F)^[n] {x}`. -/
@[simp, grind =] lemma coe_ifsPointOrbit {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) :
    (ifsPointOrbit hF x n : Set X) = (ifsSetOp F)^[n] {x} := by simp [ifsPointOrbit]
/-- Initial value `ifsPointOrbit hF x 0 = {x}`. -/
@[simp, grind =] lemma ifsPointOrbit_zero {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) :
    ifsPointOrbit hF x 0 = {x} := by rfl
/-- Step recurrence `ifsPointOrbit hF x (n + 1) = ifsOp hF (ifsPointOrbit hF x n)`. -/
lemma ifsPointOrbit_succ {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) :
    ifsPointOrbit hF x (n + 1) = ifsOp hF (ifsPointOrbit hF x n) :=
  Function.iterate_succ_apply' (ifsOp hF) n {x}
/-- For `{φ}`, `ifsPointOrbit` at step `n` is `{(⇑φ)^[n] x}`. -/
@[simp] lemma ifsPointOrbit_singleton (φ : C(X, X)) (x : X) (n : ℕ) :
    ifsPointOrbit (Finset.singleton_nonempty φ) x n = {(⇑φ)^[n] x} := by ext y; simp [ifsPointOrbit]
/-- Every singleton orbit stage `ifsPointOrbit hF x n` is a finite subset of `X`. -/
lemma finite_coe_ifsPointOrbit {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) :
    (ifsPointOrbit hF x n : Set X).Finite := by
  rw [coe_ifsPointOrbit]; exact finite_ifsSetOp_iterate (finite_singleton x) n
/-- Continuity of `x ↦ ifsPointOrbit hF x n` from `X` into `NonemptyCompacts X`. -/
@[fun_prop] theorem continuous_ifsPointOrbit {F : Finset C(X, X)} (hF : F.Nonempty) (n : ℕ) :
    Continuous (fun x : X ↦ ifsPointOrbit hF x n) :=
  ((continuous_ifsOp hF).iterate n).comp NonemptyCompacts.continuous_singleton

end BarnsleyHutchinson

/-! ### Part 2: Vietoris Convergence, Kuratowski Limits, and Sequential Limit Properties -/

section VietorisAndKuratowski

variable {X : Type*} [TopologicalSpace X]

/-- Subbasis characterization of convergence in `NonemptyCompacts X` equipped with the Vietoris
topology: `A_seq` tends to `A` iff it eventually enters every open superset of `A` and eventually
hits every open set intersecting `A`. -/
theorem tendsto_nonemptyCompacts_iff {ι : Type*} {l : Filter ι}
    {A_seq : ι → NonemptyCompacts X} {A : NonemptyCompacts X} :
    Tendsto A_seq l (𝓝 A) ↔
      (∀ U : Set X, IsOpen U → (A : Set X) ⊆ U → ∀ᶠ n in l, (A_seq n : Set X) ⊆ U) ∧
      (∀ V : Set X, IsOpen V → ((A : Set X) ∩ V).Nonempty →
        ∀ᶠ n in l, ((A_seq n : Set X) ∩ V).Nonempty) := by
  let : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  rw [NonemptyCompacts.isEmbedding_coe.tendsto_nhds_iff, tendsto_nhds_generateFrom_iff]
  constructor
  · exact fun h ↦ ⟨fun U hU hAU ↦ h U.powerset (Or.inl ⟨U, hU, rfl⟩) hAU,
      fun V hV hAV ↦ h {s | (s ∩ V).Nonempty} (Or.inr ⟨V, hV, rfl⟩) hAV⟩
  · rintro ⟨hupper, hlower⟩ _ (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) hA
    · exact hupper U hU hA
    · exact hlower V hV hA

/-- Basis characterization of convergence in `NonemptyCompacts X` via basic Vietoris open sets
$\langle U_1, \dots, U_k \rangle = \mathrm{vietorisBasic}\,U$ ($k \ge 1$). -/
theorem tendsto_nonemptyCompacts_iff_vietorisBasic {ι : Type*} {l : Filter ι}
    {A_seq : ι → NonemptyCompacts X} {A : NonemptyCompacts X} :
    Tendsto A_seq l (𝓝 A) ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ U : Fin k → Set X, (∀ i, IsOpen (U i)) →
        A ∈ NonemptyCompacts.vietorisBasic U →
        ∀ᶠ n in l, A_seq n ∈ NonemptyCompacts.vietorisBasic U := by
  refine ⟨fun h k _ U hU hA ↦
    h.eventually ((NonemptyCompacts.isOpen_vietorisBasic hU).mem_nhds hA), fun h ↦ ?_⟩
  rw [tendsto_nhds]
  intro W hW hAW
  obtain ⟨_, ⟨k, hk, U, hU, rfl⟩, hAB, hBW⟩ :=
    (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)).exists_subset_of_mem_open
      hAW hW
  exact (h k hk U hU hAB).mono fun _ hn ↦ hBW hn

private lemma tendsto_singleton_nonemptyCompacts_iff {ι : Type*} {l : Filter ι}
    {u : ι → X} {a : X} :
    Tendsto (fun n ↦ ({u n} : NonemptyCompacts X)) l (𝓝 {a}) ↔ Tendsto u l (𝓝 a) :=
  NonemptyCompacts.isEmbedding_singleton.tendsto_nhds_iff.symm

/-- Kuratowski sequential limit predicate $A = \mathrm{Lt}\,S_n$, meaning both $\mathrm{Li}\,S_n$
and $\mathrm{Ls}\,S_n$ equal $A$. -/
def IsKuratowskiLimit (S : ℕ → Set X) (A : Set X) : Prop :=
  TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A
/-- Definitional unfolding of `IsKuratowskiLimit`. -/
lemma isKuratowskiLimit_def (S : ℕ → Set X) (A : Set X) :
    IsKuratowskiLimit S A =
      (TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A) := by rfl
/-- Equivalence unfolding of `IsKuratowskiLimit`. -/
@[simp, grind =] lemma isKuratowskiLimit_iff {S : ℕ → Set X} {A : Set X} :
    IsKuratowskiLimit S A ↔
      TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A := by rfl

/-- Characterization of $A = \mathrm{Lt}\,S_n$ via $A \subseteq \mathrm{Li}\,S_n$ and
$\mathrm{Ls}\,S_n \subseteq A$. -/
lemma isKuratowskiLimit_iff_subset {S : ℕ → Set X} {A : Set X} :
    IsKuratowskiLimit S A ↔
      A ⊆ TopologicalSpace.seqSetLiminf S ∧ TopologicalSpace.seqSetLimsup S ⊆ A := by
  have hsub := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm.subset, h2.subset⟩,
    fun ⟨h1, h2⟩ ↦ ⟨subset_antisymm (hsub.trans h2) h1, subset_antisymm h2 (h1.trans hsub)⟩⟩

/-- In a first-countable space, for nonempty sets $S_n$, $x \in \mathrm{Ls}\,S_n$ iff there exist
a sequence $a_n \in S_n$ and a strictly increasing subsequence $a_{\varphi(k)} \to x$. -/
theorem mem_seqSetLimsup_iff_exists_seq_subseq [FirstCountableTopology X] {S : ℕ → Set X}
    (hS : ∀ n, (S n).Nonempty) {x : X} :
    x ∈ TopologicalSpace.seqSetLimsup S ↔
      ∃ (a : ℕ → X) (φ : ℕ → ℕ), (∀ n, a n ∈ S n) ∧ StrictMono φ ∧
        Tendsto (fun k ↦ a (φ k)) atTop (𝓝 x) := by
  rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
  constructor
  · rintro ⟨φ, u, hφ, hu, huS⟩
    have hex : ∀ n, ∃ y ∈ S n, ∀ k, φ k = n → y = u k := fun n ↦ by
      by_cases h : ∃ k, φ k = n
      · obtain ⟨k, rfl⟩ := h
        exact ⟨u k, huS k, fun j hj ↦ congr_arg u (hφ.injective hj).symm⟩
      · exact ⟨(hS n).some, (hS n).some_mem, fun k hk ↦ absurd ⟨k, hk⟩ h⟩
    choose a haS ha_eq using hex
    exact ⟨a, φ, haS, hφ, by simpa [fun k ↦ ha_eq (φ k) k rfl] using hu⟩
  · rintro ⟨a, φ, haS, hφ, hu⟩
    exact ⟨φ, fun k ↦ a (φ k), hφ, hu, fun k ↦ haS (φ k)⟩

/-- In a Hausdorff space, Vietoris convergence $A_n \to A$ in `NonemptyCompacts X` implies
Kuratowski convergence $A = \mathrm{Lt}\,A_n$. -/
theorem isKuratowskiLimit_of_tendsto [T2Space X] {A_seq : ℕ → NonemptyCompacts X}
    {A : NonemptyCompacts X} (h : Tendsto A_seq atTop (𝓝 A)) :
    IsKuratowskiLimit (fun n ↦ (A_seq n : Set X)) (A : Set X) := by
  have hc : Tendsto (fun n ↦ (A_seq n).toCompacts) atTop (𝓝 A.toCompacts) :=
    (NonemptyCompacts.continuous_toCompacts.tendsto A).comp h
  exact ⟨Compacts.seqSetLiminf_eq_of_tendsto hc, Compacts.seqSetLimsup_eq_of_tendsto hc⟩

/-- If $A_n \to A$ in `NonemptyCompacts X` on a Hausdorff space and $x \in A_n$ eventually, then
$x \in A$. -/
theorem mem_of_eventually_mem_of_tendsto [T2Space X] {A_seq : ℕ → NonemptyCompacts X}
    {A : NonemptyCompacts X} (h : Tendsto A_seq atTop (𝓝 A)) {x : X}
    (hx : ∀ᶠ n in atTop, x ∈ A_seq n) : x ∈ A := by
  have hLi := (isKuratowskiLimit_of_tendsto h).1
  rw [← SetLike.mem_coe, ← hLi, TopologicalSpace.mem_seqSetLiminf_iff]
  exact fun U hU ↦ hx.mono fun _ hxn ↦ ⟨x, mem_of_mem_nhds hU, hxn⟩

/-- In any topological space, if $A_n \subseteq D$ eventually for a compact set $D \subseteq X$,
then Kuratowski convergence $A = \mathrm{Lt}\,A_n$ implies Vietoris convergence $A_n \to A$. -/
theorem tendsto_of_isKuratowskiLimit_of_eventually_subset_isCompact {D : Set X} (hD : IsCompact D)
    {A_seq : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X}
    (hsub : ∀ᶠ n in atTop, (A_seq n : Set X) ⊆ D)
    (hK : IsKuratowskiLimit (fun n ↦ (A_seq n : Set X)) (A : Set X)) :
    Tendsto A_seq atTop (𝓝 A) := by
  rw [tendsto_nonemptyCompacts_iff]
  refine ⟨fun U hU hAU ↦ ?_, fun V hV ⟨x, hxA, hxV⟩ ↦ ?_⟩
  · have hno : ∀ x : ↥(D \ U), ∃ W : Set X,
        IsOpen W ∧ (x : X) ∈ W ∧ ∀ᶠ n in atTop, Disjoint W (A_seq n : Set X) := by
      intro ⟨x, _, hxU⟩
      have hxA : x ∉ (A : Set X) := fun h ↦ hxU (hAU h)
      rw [← hK.2, TopologicalSpace.mem_seqSetLimsup_iff_isOpen] at hxA
      push Not at hxA
      obtain ⟨W, hW, hxW, hfreq⟩ := hxA
      exact ⟨W, hW, hxW, hfreq.mono fun _ hn ↦ disjoint_iff_inter_eq_empty.mpr hn⟩
    choose W hW_open hxW hW_disj using hno
    obtain ⟨t, ht⟩ := (hD.diff hU).elim_finite_subcover W hW_open fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
    have hdisj_all : ∀ᶠ n in atTop, ∀ i ∈ t, Disjoint (W i) (A_seq n : Set X) :=
      Filter.eventually_all_finset t |>.mpr fun i _ ↦ hW_disj i
    refine (hsub.and hdisj_all).mono fun n ⟨hnD, hnd⟩ y hy ↦ ?_
    by_contra hyU
    obtain ⟨i, hit, hyWi⟩ := mem_iUnion₂.mp (ht ⟨hnD hy, hyU⟩)
    exact (hnd i hit).notMem_of_mem_left hyWi hy
  · have hxLi : x ∈ TopologicalSpace.seqSetLiminf (fun n ↦ (A_seq n : Set X)) := hK.1.symm ▸ hxA
    exact (hxLi V (hV.mem_nhds hxV)).mono fun _ h ↦ h.mono (inter_comm _ _).subset

/-- In a Hausdorff space, if every $A_n \subseteq D$ for a compact set $D \subseteq X$, then
Vietoris convergence $A_n \to A$ is equivalent to Kuratowski convergence $A = \mathrm{Lt}\,A_n$. -/
theorem tendsto_iff_isKuratowskiLimit_of_subset_isCompact [T2Space X] {D : Set X}
    (hD : IsCompact D) {A_seq : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X}
    (hsub : ∀ n, (A_seq n : Set X) ⊆ D) :
    Tendsto A_seq atTop (𝓝 A) ↔ IsKuratowskiLimit (fun n ↦ (A_seq n : Set X)) (A : Set X) :=
  ⟨isKuratowskiLimit_of_tendsto,
    tendsto_of_isKuratowskiLimit_of_eventually_subset_isCompact hD (Eventually.of_forall hsub)⟩

/-- Version of `tendsto_iff_isKuratowskiLimit_of_subset_isCompact` for `D : NonemptyCompacts X`. -/
theorem tendsto_iff_isKuratowskiLimit_of_le [T2Space X] (D : NonemptyCompacts X)
    {A_seq : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X} (hsub : ∀ n, A_seq n ≤ D) :
    Tendsto A_seq atTop (𝓝 A) ↔ IsKuratowskiLimit (fun n ↦ (A_seq n : Set X)) (A : Set X) :=
  tendsto_iff_isKuratowskiLimit_of_subset_isCompact D.isCompact hsub

/-- In a compact Hausdorff space, Vietoris convergence $A_n \to A$ in `NonemptyCompacts X` is
equivalent to Kuratowski convergence $A = \mathrm{Lt}\,A_n$. -/
theorem tendsto_iff_isKuratowskiLimit [CompactSpace X] [T2Space X]
    {A_seq : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X} :
    Tendsto A_seq atTop (𝓝 A) ↔ IsKuratowskiLimit (fun n ↦ (A_seq n : Set X)) (A : Set X) :=
  tendsto_iff_isKuratowskiLimit_of_subset_isCompact isCompact_univ fun _ ↦ subset_univ _

/-- Binary union continuity in the Vietoris topology: $A_n \to A$ and $B_n \to B$ imply
$A_n \cup B_n \to A \cup B$. -/
theorem tendsto_sup_nonemptyCompacts {ι : Type*} {l : Filter ι}
    {A_seq B_seq : ι → NonemptyCompacts X} {A B : NonemptyCompacts X}
    (hA : Tendsto A_seq l (𝓝 A)) (hB : Tendsto B_seq l (𝓝 B)) :
    Tendsto (fun n ↦ A_seq n ⊔ B_seq n) l (𝓝 (A ⊔ B)) :=
  (continuous_sup.tendsto (A, B)).comp (hA.prodMk_nhds hB)

/-- Nonempty finite union continuity in the Vietoris topology on `NonemptyCompacts X`. -/
theorem tendsto_finset_sup' {ι κ : Type*} {l : Filter κ} {s : Finset ι} (hs : s.Nonempty)
    {F_seq : ι → κ → NonemptyCompacts X} {A : ι → NonemptyCompacts X}
    (h : ∀ i ∈ s, Tendsto (F_seq i) l (𝓝 (A i))) :
    Tendsto (fun n ↦ s.sup' hs (fun i ↦ F_seq i n)) l (𝓝 (s.sup' hs A)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact tendsto_sup_nonemptyCompacts (h a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Simultaneous monotonicity of $\mathrm{Li}$ and $\mathrm{Ls}$ under $A_n \subseteq B_n$. -/
theorem seqSetLiminf_and_seqSetLimsup_mono_of_subset {A_seq B_seq : ℕ → Set X}
    (h : ∀ n, A_seq n ⊆ B_seq n) :
    TopologicalSpace.seqSetLiminf A_seq ⊆ TopologicalSpace.seqSetLiminf B_seq ∧
      TopologicalSpace.seqSetLimsup A_seq ⊆ TopologicalSpace.seqSetLimsup B_seq :=
  ⟨TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall h),
    TopologicalSpace.seqSetLimsup_mono (Eventually.of_forall h)⟩

/-- Eventual squeeze theorem in the Vietoris topology on `NonemptyCompacts X`. -/
theorem tendsto_nonemptyCompacts_squeeze_eventually {ι : Type*} {l : Filter ι}
    {A_seq B_seq C_seq : ι → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hAB : ∀ᶠ n in l, (A_seq n : Set X) ⊆ (B_seq n : Set X))
    (hBC : ∀ᶠ n in l, (B_seq n : Set X) ⊆ (C_seq n : Set X))
    (hA : Tendsto A_seq l (𝓝 L)) (hC : Tendsto C_seq l (𝓝 L)) :
    Tendsto B_seq l (𝓝 L) := by
  rw [tendsto_nonemptyCompacts_iff] at hA hC ⊢
  exact ⟨fun U hU hLU ↦ (hBC.and (hC.1 U hU hLU)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2,
    fun V hV hLV ↦ (hAB.and (hA.2 V hV hLV)).mono fun _ ⟨h1, h2⟩ ↦
      h2.mono (inter_subset_inter_left V h1)⟩

/-- Pointwise squeeze theorem in the Vietoris topology on `NonemptyCompacts X`: if
$A_n \subseteq B_n \subseteq C_n$ and $A_n \to L$, $C_n \to L$, then $B_n \to L$. -/
theorem tendsto_nonemptyCompacts_squeeze {ι : Type*} {l : Filter ι}
    {A_seq B_seq C_seq : ι → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hAB : ∀ n, (A_seq n : Set X) ⊆ (B_seq n : Set X))
    (hBC : ∀ n, (B_seq n : Set X) ⊆ (C_seq n : Set X))
    (hA : Tendsto A_seq l (𝓝 L)) (hC : Tendsto C_seq l (𝓝 L)) :
    Tendsto B_seq l (𝓝 L) :=
  tendsto_nonemptyCompacts_squeeze_eventually
    (Eventually.of_forall hAB) (Eventually.of_forall hBC) hA hC

/-- Kuratowski sequential limit squeeze theorem: if $A_n \subseteq B_n \subseteq C_n$ and
$L = \mathrm{Lt}\,A_n = \mathrm{Lt}\,C_n$, then $L = \mathrm{Lt}\,B_n$. -/
theorem isKuratowskiLimit_squeeze {A_seq B_seq C_seq : ℕ → Set X} {L : Set X}
    (hAB : ∀ n, A_seq n ⊆ B_seq n) (hBC : ∀ n, B_seq n ⊆ C_seq n)
    (hA : IsKuratowskiLimit A_seq L) (hC : IsKuratowskiLimit C_seq L) :
    IsKuratowskiLimit B_seq L := by
  rw [isKuratowskiLimit_iff_subset]
  exact ⟨hA.1.symm.subset.trans (TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall hAB)),
    (TopologicalSpace.seqSetLimsup_mono (Eventually.of_forall hBC)).trans hC.2.subset⟩

end VietorisAndKuratowski

/-! ### Part 3: Strict Attractors, Pointwise Attractors, Basins, and Homeomorphism Invariance -/

section AttractorsAndBasins

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a strict attractor of $(X, \mathcal{F})$ if
$\mathcal{F}$ is nonempty and $A$ has an open neighborhood $U \subseteq X$ such that
$\lim_{n \to \infty} \mathcal{F}^n(S) = A$ for every $S \in \mathcal{K}(X)$ with $S \subseteq U$. -/
def IsStrictAttractor (F : Finset C(X, X)) (A : NonemptyCompacts X) : Prop :=
  ∃ (hF : F.Nonempty) (U : Set X), IsOpen U ∧ (A : Set X) ⊆ U ∧
    ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
      Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A)

/-- Definitional unfolding of `IsStrictAttractor`. -/
lemma isStrictAttractor_def (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    IsStrictAttractor F A =
      ∃ (hF : F.Nonempty) (U : Set X), IsOpen U ∧ (A : Set X) ⊆ U ∧
        ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
          Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A) := by rfl

/-- Characterization of `IsStrictAttractor` when `hF : F.Nonempty` is given. -/
lemma isStrictAttractor_iff_of_nonempty {F : Finset C(X, X)} (hF : F.Nonempty)
    {A : NonemptyCompacts X} :
    IsStrictAttractor F A ↔
      ∃ U : Set X, IsOpen U ∧ (A : Set X) ⊆ U ∧
        ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
          Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A) :=
  ⟨fun ⟨_, U, hU⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨hF, U, hU⟩⟩

/-- Any IFS admitting a strict attractor is nonempty. -/
lemma IsStrictAttractor.nonempty {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsStrictAttractor F A) : F.Nonempty := h.choose
/-- The empty map family admits no strict attractor. -/
@[simp] lemma not_isStrictAttractor_empty (A : NonemptyCompacts X) :
    ¬ IsStrictAttractor (∅ : Finset C(X, X)) A := fun ⟨hF, _⟩ ↦ Finset.not_nonempty_empty hF

/-- The strict basin of attraction of $A$ for $(X, \mathcal{F})$, defined as the union of all open
sets $U \subseteq X$ such that $\mathcal{F}^n(S) \to A$ for every $S \in \mathcal{K}(X)$ with
$S \subseteq U$. -/
def strictBasin (F : Finset C(X, X)) (A : NonemptyCompacts X) : Set X :=
  ⋃₀ {U : Set X | IsOpen U ∧ ∃ hF : F.Nonempty,
    ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
      Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A)}

/-- Definitional unfolding of `strictBasin`. -/
lemma strictBasin_def (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    strictBasin F A =
      ⋃₀ {U : Set X | IsOpen U ∧ ∃ hF : F.Nonempty,
        ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
          Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A)} := by rfl

/-- Characterization of `strictBasin` when `hF : F.Nonempty` is given. -/
lemma strictBasin_eq_of_nonempty {F : Finset C(X, X)} (hF : F.Nonempty)
    (A : NonemptyCompacts X) :
    strictBasin F A =
      ⋃₀ {U : Set X | IsOpen U ∧
        ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
          Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A)} := by ext x; simp [strictBasin, hF]

/-- The strict basin of the empty map family is empty. -/
@[simp] lemma strictBasin_empty (A : NonemptyCompacts X) :
    strictBasin (∅ : Finset C(X, X)) A = ∅ := by ext x; simp [strictBasin]
/-- `strictBasin F A` is always an open subset of `X`. -/
theorem isOpen_strictBasin (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    IsOpen (strictBasin F A) := isOpen_sUnion fun _ hU ↦ hU.1

/-- Any open set $U$ on which compact subsets strictly converge to $A$ lies in `strictBasin F A`. -/
lemma subset_strictBasin_of_isOpen {F : Finset C(X, X)} (hF : F.Nonempty)
    {A : NonemptyCompacts X} {U : Set X} (hU : IsOpen U)
    (h : ∀ S : NonemptyCompacts X, (S : Set X) ⊆ U →
      Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A)) :
    U ⊆ strictBasin F A := subset_sUnion_of_mem ⟨hU, hF, h⟩

/-- Every strict attractor is contained in its strict basin. -/
lemma IsStrictAttractor.subset_strictBasin {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsStrictAttractor F A) : (A : Set X) ⊆ strictBasin F A :=
  let ⟨hF, _, hU, hAU, hS⟩ := h; hAU.trans (subset_strictBasin_of_isOpen hF hU hS)

/-- Maximality of `strictBasin` in a Hausdorff space: every nonempty compact subset
$S \subseteq \mathrm{strictBasin}(F, A)$ satisfies $\lim_{n \to \infty} \mathcal{F}^n(S) = A$. -/
theorem tendsto_ifsOp_iterate_of_subset_strictBasin [T2Space X] {F : Finset C(X, X)}
    (hF : F.Nonempty) {A S : NonemptyCompacts X} (hS : (S : Set X) ⊆ strictBasin F A) :
    Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A) := by
  have : CompactSpace ↥(S : Set X) := isCompact_iff_compactSpace.mp S.isCompact
  have hmem : ∀ y : ↥(S : Set X), ∃ U : Set X,
      (IsOpen U ∧ ∀ K : NonemptyCompacts X, (K : Set X) ⊆ U →
        Tendsto (fun n ↦ (ifsOp hF)^[n] K) atTop (𝓝 A)) ∧ (y : X) ∈ U := fun ⟨y, hy⟩ ↦ by
    obtain ⟨U, ⟨hU_open, _, hU_conv⟩, hyU⟩ := mem_sUnion.mp (hS hy)
    exact ⟨U, ⟨hU_open, hU_conv⟩, hyU⟩
  choose U hU hyU using hmem
  choose C hC_nhds hC_closed hC_sub using fun y : ↥(S : Set X) ↦
    exists_mem_nhds_isClosed_subset (((hU y).1.preimage continuous_subtype_val).mem_nhds (hyU y))
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥(S : Set X) ↦ interior (C y)) (fun _ ↦ isOpen_interior)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hC_nhds y)⟩)
  obtain ⟨x₀, hx₀⟩ := S.nonempty
  obtain ⟨y₀, hy₀⟩ := mem_iUnion.mp (ht_cov (mem_univ (⟨x₀, hx₀⟩ : ↥(S : Set X))))
  have ht_ne : t.Nonempty := ⟨y₀, (mem_iUnion.mp hy₀).1⟩
  let K : ↥(S : Set X) → NonemptyCompacts X := fun y ↦
    { carrier := Subtype.val '' C y
      isCompact' := (hC_closed y).isCompact.image continuous_subtype_val
      nonempty' := ⟨y.1, y, mem_of_mem_nhds (hC_nhds y), rfl⟩ }
  have hS_eq : S = t.sup' ht_ne K := by
    apply NonemptyCompacts.ext; rw [coe_finset_sup']
    refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ _ ↦ ?_)
    · obtain ⟨y, hy⟩ := mem_iUnion.mp (ht_cov (mem_univ (⟨x, hx⟩ : ↥(S : Set X))))
      obtain ⟨hyt, hxC⟩ := mem_iUnion.mp hy
      exact mem_iUnion₂.mpr ⟨y, hyt, ⟨⟨x, hx⟩, interior_subset hxC, rfl⟩⟩
    · rintro _ ⟨z, _, rfl⟩; exact z.2
  have hsup_conv := tendsto_finset_sup' ht_ne fun y _ ↦
    (hU y).2 (K y) (image_subset_iff.mpr (hC_sub y))
  rw [Finset.sup'_const ht_ne A] at hsup_conv
  simpa only [hS_eq, ifsOp_iterate_finset_sup'] using hsup_conv

/-- In a Hausdorff space, $A$ is a strict attractor of $(X, \mathcal{F})$ iff $A$ is contained in
`strictBasin F A`. -/
theorem isStrictAttractor_iff_subset_strictBasin [T2Space X] {F : Finset C(X, X)}
    {A : NonemptyCompacts X} : IsStrictAttractor F A ↔ (A : Set X) ⊆ strictBasin F A := by
  refine ⟨IsStrictAttractor.subset_strictBasin, fun hsub ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  obtain ⟨_, ⟨_, hF, _⟩, -⟩ := mem_sUnion.mp (hsub hx₀)
  exact ⟨hF, strictBasin F A, isOpen_strictBasin F A, hsub,
    fun S hS ↦ tendsto_ifsOp_iterate_of_subset_strictBasin hF hS⟩

/-- The pointwise basin $B_p(A, \mathcal{F})$ of $A \in \mathcal{K}(X)$, consisting of all points
$x \in X$ such that $\lim_{n \to \infty} \mathcal{F}^n(x) = A$. -/
def pointwiseBasin (F : Finset C(X, X)) (A : NonemptyCompacts X) : Set X :=
  {x : X | ∃ hF : F.Nonempty, Tendsto (ifsPointOrbit hF x) atTop (𝓝 A)}
/-- Definitional unfolding of `pointwiseBasin`. -/
lemma pointwiseBasin_def (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    pointwiseBasin F A =
      {x : X | ∃ hF : F.Nonempty, Tendsto (ifsPointOrbit hF x) atTop (𝓝 A)} := by rfl
/-- Membership characterization for `pointwiseBasin`. -/
@[simp, grind =] lemma mem_pointwiseBasin_iff {F : Finset C(X, X)} {A : NonemptyCompacts X}
    {x : X} : x ∈ pointwiseBasin F A ↔
      ∃ hF : F.Nonempty, Tendsto (ifsPointOrbit hF x) atTop (𝓝 A) := by rfl
/-- Membership characterization for `pointwiseBasin` when `hF : F.Nonempty` is given. -/
lemma mem_pointwiseBasin_iff_of_nonempty {F : Finset C(X, X)} (hF : F.Nonempty)
    {A : NonemptyCompacts X} {x : X} :
    x ∈ pointwiseBasin F A ↔ Tendsto (ifsPointOrbit hF x) atTop (𝓝 A) :=
  ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hF, hx⟩⟩
/-- The pointwise basin of the empty map family is empty. -/
@[simp] lemma pointwiseBasin_empty (A : NonemptyCompacts X) :
    pointwiseBasin (∅ : Finset C(X, X)) A = ∅ := by ext x; simp [pointwiseBasin]

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a pointwise attractor of $(X, \mathcal{F})$
if $A \subseteq \mathrm{int}\,B_p(A, \mathcal{F})$. -/
def IsPointwiseAttractor (F : Finset C(X, X)) (A : NonemptyCompacts X) : Prop :=
  (A : Set X) ⊆ interior (pointwiseBasin F A)
/-- Definitional unfolding of `IsPointwiseAttractor`. -/
lemma isPointwiseAttractor_def (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    IsPointwiseAttractor F A = ((A : Set X) ⊆ interior (pointwiseBasin F A)) := by rfl
/-- Equivalence unfolding of `IsPointwiseAttractor`. -/
@[simp, grind =] lemma isPointwiseAttractor_iff {F : Finset C(X, X)} {A : NonemptyCompacts X} :
    IsPointwiseAttractor F A ↔ (A : Set X) ⊆ interior (pointwiseBasin F A) := by rfl

/-- Any IFS admitting a pointwise attractor is nonempty. -/
lemma IsPointwiseAttractor.nonempty {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsPointwiseAttractor F A) : F.Nonempty :=
  let ⟨_, hx⟩ := A.nonempty; (interior_subset (h hx)).choose
/-- Every pointwise attractor is contained in its pointwise basin. -/
lemma IsPointwiseAttractor.subset_pointwiseBasin {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsPointwiseAttractor F A) : (A : Set X) ⊆ pointwiseBasin F A := h.trans interior_subset
/-- If `pointwiseBasin F A = Set.univ`, then `A` is a pointwise attractor. -/
lemma isPointwiseAttractor_of_pointwiseBasin_eq_univ {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : pointwiseBasin F A = Set.univ) : IsPointwiseAttractor F A := by
  rw [IsPointwiseAttractor, h, interior_univ]; exact subset_univ _
/-- The empty map family admits no pointwise attractor. -/
lemma not_isPointwiseAttractor_empty (A : NonemptyCompacts X) :
    ¬ IsPointwiseAttractor (∅ : Finset C(X, X)) A := fun h ↦ Finset.not_nonempty_empty h.nonempty

/-- The strict basin of attraction is contained in the pointwise basin of attraction. -/
theorem strictBasin_subset_pointwiseBasin (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    strictBasin F A ⊆ pointwiseBasin F A := fun x hx ↦
  let ⟨_, ⟨_, hF, hU⟩, hxU⟩ := mem_sUnion.mp hx; ⟨hF, hU {x} (singleton_subset_iff.mpr hxU)⟩

/-- Every strict attractor is a pointwise attractor. -/
theorem IsStrictAttractor.isPointwiseAttractor {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsStrictAttractor F A) : IsPointwiseAttractor F A :=
  h.subset_strictBasin.trans <|
    interior_maximal (strictBasin_subset_pointwiseBasin F A) (isOpen_strictBasin F A)

/-- In a Hausdorff space, if `pointwiseBasin F A` is nonempty, then $A$ is a fixed point of
`ifsOp hF`. -/
theorem ifsOp_eq_of_pointwiseBasin_nonempty [T2Space X] {F : Finset C(X, X)} (hF : F.Nonempty)
    {A : NonemptyCompacts X} (hne : (pointwiseBasin F A).Nonempty) : ifsOp hF A = A := by
  obtain ⟨x, _, hx⟩ := hne
  have h1 : Tendsto (fun n ↦ ifsPointOrbit hF x (n + 1)) atTop (𝓝 (ifsOp hF A)) := by
    simp_rw [ifsPointOrbit_succ]; exact ((continuous_ifsOp hF).tendsto A).comp hx
  exact tendsto_nhds_unique h1 (hx.comp (tendsto_add_atTop_nat 1))

/-- In a Hausdorff space, every pointwise attractor is a fixed point of `ifsOp`. -/
theorem IsPointwiseAttractor.ifsOp_eq [T2Space X] {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsPointwiseAttractor F A) (hF : F.Nonempty := h.nonempty) : ifsOp hF A = A :=
  ifsOp_eq_of_pointwiseBasin_nonempty hF (A.nonempty.mono h.subset_pointwiseBasin)
/-- Set-level fixed-point identity $\mathcal{F}(A) = A$ for a pointwise attractor. -/
theorem IsPointwiseAttractor.ifsSetOp_eq [T2Space X] {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsPointwiseAttractor F A) : ifsSetOp F (A : Set X) = (A : Set X) :=
  congr_arg SetLike.coe (h.ifsOp_eq h.nonempty)
/-- In a Hausdorff space, every strict attractor is a fixed point of `ifsOp`. -/
theorem IsStrictAttractor.ifsOp_eq [T2Space X] {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsStrictAttractor F A) (hF : F.Nonempty := h.nonempty) : ifsOp hF A = A :=
  h.isPointwiseAttractor.ifsOp_eq hF
/-- Set-level fixed-point identity $\mathcal{F}(A) = A$ for a strict attractor. -/
theorem IsStrictAttractor.ifsSetOp_eq [T2Space X] {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (h : IsStrictAttractor F A) : ifsSetOp F (A : Set X) = (A : Set X) :=
  h.isPointwiseAttractor.ifsSetOp_eq

/-- If $A$ is a pointwise attractor of $(X, \mathcal{F})$, then `pointwiseBasin F A` is open. -/
theorem IsPointwiseAttractor.isOpen_pointwiseBasin {F : Finset C(X, X)} {A : NonemptyCompacts X}
    (hA : IsPointwiseAttractor F A) : IsOpen (pointwiseBasin F A) := by
  classical
  have hF : F.Nonempty := hA.nonempty
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx_lim := (mem_pointwiseBasin_iff_of_nonempty hF).mp hx
  have hW : {K : NonemptyCompacts X | (K : Set X) ⊆ interior (pointwiseBasin F A)} ∈ 𝓝 A :=
    (NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_interior).mem_nhds hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hW)
  have hV_open : IsOpen ((fun y : X ↦ ifsPointOrbit hF y N) ⁻¹'
      {K : NonemptyCompacts X | (K : Set X) ⊆ interior (pointwiseBasin F A)}) :=
    (NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_interior).preimage
      (continuous_ifsPointOrbit hF N)
  refine mem_of_superset (hV_open.mem_nhds (hN N le_rfl)) fun y hy ↦ ?_
  rw [mem_pointwiseBasin_iff_of_nonempty hF, ← tendsto_add_atTop_iff_nat N]
  have hy_sub : (ifsPointOrbit hF y N : Set X) ⊆ pointwiseBasin F A := hy.trans interior_subset
  have hfin : (ifsPointOrbit hF y N : Set X).Finite := finite_coe_ifsPointOrbit hF y N
  let t : Finset X := hfin.toFinset
  have ht : t.Nonempty := hfin.toFinset_nonempty.mpr (ifsPointOrbit hF y N).nonempty
  have horb_eq : ifsPointOrbit hF y N = t.sup' ht (fun z ↦ ({z} : NonemptyCompacts X)) := by
    apply NonemptyCompacts.ext; rw [coe_finset_sup']; ext z; simp [t]
  have hstep : ∀ n : ℕ, ifsPointOrbit hF y (n + N) =
      t.sup' ht (fun z ↦ ifsPointOrbit hF z n) := fun n ↦ by
    change (ifsOp hF)^[n + N] {y} = _
    rw [Function.iterate_add_apply, show (ifsOp hF)^[N] {y} = ifsPointOrbit hF y N from rfl,
      horb_eq, ifsOp_iterate_finset_sup']
    rfl
  simp_rw [hstep]
  simpa only [Finset.sup'_const ht A] using tendsto_finset_sup' ht fun z hz ↦
    (mem_pointwiseBasin_iff_of_nonempty hF).mp (hy_sub (hfin.mem_toFinset.mp hz))

/-- `IsPointwiseAttractor F A` iff `pointwiseBasin F A` is open and contains `A`. -/
theorem isPointwiseAttractor_iff_isOpen_and_subset {F : Finset C(X, X)} {A : NonemptyCompacts X} :
    IsPointwiseAttractor F A ↔ IsOpen (pointwiseBasin F A) ∧ (A : Set X) ⊆ pointwiseBasin F A :=
  ⟨fun h ↦ ⟨h.isOpen_pointwiseBasin, h.subset_pointwiseBasin⟩,
    fun ⟨hopen, hsub⟩ ↦ by rwa [IsPointwiseAttractor, hopen.interior_eq]⟩

/-- Conjugation of `f : C(X, X)` by `e : X ≃ₜ Y`, yielding $e \circ f \circ e^{-1} \in C(Y, Y)$. -/
def conjContinuousMap (e : X ≃ₜ Y) (f : C(X, X)) : C(Y, Y) where
  toFun y := e (f (e.symm y))
  continuous_toFun := e.continuous.comp (f.continuous.comp e.symm.continuous)
/-- Pointwise evaluation of `conjContinuousMap e f`. -/
@[simp, grind =] lemma conjContinuousMap_apply (e : X ≃ₜ Y) (f : C(X, X)) (y : Y) :
    conjContinuousMap e f y = e (f (e.symm y)) := by rfl
@[simp] private lemma conjContinuousMap_symm_comp (e : X ≃ₜ Y) (f : C(X, X)) :
    conjContinuousMap e.symm (conjContinuousMap e f) = f := by ext x; simp

/-- Bijection `C(X, X) ≃ C(Y, Y)` induced by conjugating self-maps along `e : X ≃ₜ Y`. -/
def conjContinuousMapEquiv (e : X ≃ₜ Y) : C(X, X) ≃ C(Y, Y) where
  toFun := conjContinuousMap e
  invFun := conjContinuousMap e.symm
  left_inv f := conjContinuousMap_symm_comp e f
  right_inv g := conjContinuousMap_symm_comp e.symm g

/-- Conjugation of a finite IFS family `F : Finset C(X, X)` along `e : X ≃ₜ Y`. -/
def ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X)) : Finset C(Y, Y) :=
  F.map (conjContinuousMapEquiv e).toEmbedding
/-- Definitional unfolding of `ifsConj`. -/
lemma ifsConj_def (e : X ≃ₜ Y) (F : Finset C(X, X)) :
    ifsConj e F = F.map (conjContinuousMapEquiv e).toEmbedding := by rfl
/-- Membership characterization for `ifsConj`. -/
@[simp] lemma mem_ifsConj_iff {e : X ≃ₜ Y} {F : Finset C(X, X)} {g : C(Y, Y)} :
    g ∈ ifsConj e F ↔ ∃ f ∈ F, conjContinuousMap e f = g := by
  simp only [ifsConj, Finset.mem_map, Equiv.coe_toEmbedding]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Iff.rfl
/-- Conjugating `{f}` along `e` gives `{conjContinuousMap e f}`. -/
@[simp] lemma ifsConj_singleton (e : X ≃ₜ Y) (f : C(X, X)) :
    ifsConj e {f} = {conjContinuousMap e f} := by ext g; simp [eq_comm]
/-- `ifsConj e` preserves nonemptiness of finite map families. -/
@[simp] lemma ifsConj_nonempty_iff (e : X ≃ₜ Y) {F : Finset C(X, X)} :
    (ifsConj e F).Nonempty ↔ F.Nonempty := Finset.map_nonempty
/-- Conjugating along `e` and then along `e.symm` recovers `F`. -/
@[simp] lemma ifsConj_symm_ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X)) :
    ifsConj e.symm (ifsConj e F) = F := by
  ext f; simp only [mem_ifsConj_iff]
  exact ⟨by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; simpa using hh,
    fun hf ↦ ⟨conjContinuousMap e f, ⟨f, hf, rfl⟩, conjContinuousMap_symm_comp e f⟩⟩

/-- Equivariance of `ifsSetOp` under homeomorphic conjugation. -/
lemma ifsSetOp_ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X)) (S : Set X) :
    ifsSetOp (ifsConj e F) (e '' S) = e '' ifsSetOp F S := by
  ext y; simp only [mem_ifsSetOp_iff, mem_ifsConj_iff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, ⟨f, hf, x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨f, hf, x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, e x, ⟨x, hx, rfl⟩, by simp⟩

/-- Equivariance of `ifsOp` under homeomorphic conjugation. -/
lemma ifsOp_ifsConj (e : X ≃ₜ Y) {F : Finset C(X, X)} (hF : F.Nonempty) (S : NonemptyCompacts X) :
    ifsOp ((ifsConj_nonempty_iff e).mpr hF) (S.map e e.continuous) =
      (ifsOp hF S).map e e.continuous := NonemptyCompacts.ext (ifsSetOp_ifsConj e F S)

/-- Equivariance of `(ifsOp _)^[n]` under homeomorphic conjugation. -/
lemma ifsOp_ifsConj_iterate (e : X ≃ₜ Y) {F : Finset C(X, X)} (hF : F.Nonempty)
    (S : NonemptyCompacts X) (n : ℕ) :
    (ifsOp ((ifsConj_nonempty_iff e).mpr hF))^[n] (S.map e e.continuous) =
      ((ifsOp hF)^[n] S).map e e.continuous := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, ifsOp_ifsConj, Function.iterate_succ_apply']

/-- Equivariance of singleton orbits `ifsPointOrbit` under homeomorphic conjugation. -/
lemma ifsPointOrbit_ifsConj (e : X ≃ₜ Y) {F : Finset C(X, X)} (hF : F.Nonempty) (x : X) (n : ℕ) :
    ifsPointOrbit ((ifsConj_nonempty_iff e).mpr hF) (e x) n =
      (ifsPointOrbit hF x n).map e e.continuous := by
  rw [ifsPointOrbit_def, ← NonemptyCompacts.map_singleton e.continuous x, ifsOp_ifsConj_iterate,
    ifsPointOrbit_def]

/-- Homeomorphic conjugation transports `pointwiseBasin` by direct image along `e`. -/
theorem pointwiseBasin_ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    pointwiseBasin (ifsConj e F) (A.map e e.continuous) = e '' pointwiseBasin F A := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_pointwiseBasin_iff, ifsConj_nonempty_iff e, e.injective.mem_set_image]
  refine exists_congr fun hF ↦ ?_
  rw [show ifsPointOrbit ((ifsConj_nonempty_iff e).mpr hF) (e x) =
      fun n ↦ (ifsPointOrbit hF x n).map e e.continuous from funext (ifsPointOrbit_ifsConj e hF x)]
  exact (NonemptyCompacts.mapHomeomorph e).isEmbedding.tendsto_nhds_iff.symm

private lemma image_strictBasin_subset_ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X))
    (A : NonemptyCompacts X) :
    e '' strictBasin F A ⊆ strictBasin (ifsConj e F) (A.map e e.continuous) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, ⟨hU_open, hF, hU_conv⟩, hxU⟩ := mem_sUnion.mp hx
  refine subset_strictBasin_of_isOpen ((ifsConj_nonempty_iff e).mpr hF)
    (e.isOpenMap U hU_open) (fun S hS ↦ ?_) (mem_image_of_mem e hxU)
  have hS_eq : S = (S.map e.symm e.symm.continuous).map e e.continuous := by
    ext z; simp [← image_comp]
  rw [hS_eq, funext (ifsOp_ifsConj_iterate e hF (S.map e.symm e.symm.continuous))]
  refine (e.continuous.nonemptyCompacts_map.tendsto A).comp (hU_conv _ ?_)
  rintro z ⟨w, hwS, rfl⟩
  obtain ⟨u, huU, rfl⟩ := hS hwS; simpa using huU

/-- Homeomorphic conjugation transports `strictBasin` by direct image along `e`. -/
theorem strictBasin_ifsConj (e : X ≃ₜ Y) (F : Finset C(X, X)) (A : NonemptyCompacts X) :
    strictBasin (ifsConj e F) (A.map e e.continuous) = e '' strictBasin F A := by
  refine subset_antisymm ?_ (image_strictBasin_subset_ifsConj e F A)
  intro y hy
  have hy' := image_strictBasin_subset_ifsConj e.symm (ifsConj e F) (A.map e e.continuous)
    (mem_image_of_mem e.symm hy)
  have hmap : (A.map e e.continuous).map e.symm e.symm.continuous = A := by
    ext x; simp [← image_comp]
  rw [ifsConj_symm_ifsConj, hmap] at hy'
  exact ⟨e.symm y, hy', e.apply_symm_apply y⟩

/-- Homeomorphism invariance of `IsPointwiseAttractor`. -/
theorem isPointwiseAttractor_ifsConj_iff (e : X ≃ₜ Y) {F : Finset C(X, X)}
    {A : NonemptyCompacts X} :
    IsPointwiseAttractor (ifsConj e F) (A.map e e.continuous) ↔ IsPointwiseAttractor F A := by
  rw [isPointwiseAttractor_iff, isPointwiseAttractor_iff, pointwiseBasin_ifsConj,
    ← e.image_interior, NonemptyCompacts.coe_map]
  exact ⟨fun h x hx ↦ e.injective.mem_set_image.mp (h (mem_image_of_mem e hx)), image_mono⟩

private lemma IsStrictAttractor.map_homeomorph (e : X ≃ₜ Y) {F : Finset C(X, X)}
    {A : NonemptyCompacts X} (h : IsStrictAttractor F A) :
    IsStrictAttractor (ifsConj e F) (A.map e e.continuous) := by
  obtain ⟨hF, U, hU_open, hAU, hU_conv⟩ := h
  refine ⟨(ifsConj_nonempty_iff e).mpr hF, e '' U, e.isOpenMap U hU_open, image_mono hAU,
    fun S hS ↦ ?_⟩
  have hS_eq : S = (S.map e.symm e.symm.continuous).map e e.continuous := by
    ext z; simp [← image_comp]
  rw [hS_eq, funext (ifsOp_ifsConj_iterate e hF (S.map e.symm e.symm.continuous))]
  refine (e.continuous.nonemptyCompacts_map.tendsto A).comp (hU_conv _ ?_)
  rintro z ⟨w, hwS, rfl⟩
  obtain ⟨u, huU, rfl⟩ := hS hwS; simpa using huU

/-- Homeomorphism invariance of `IsStrictAttractor`. -/
theorem isStrictAttractor_ifsConj_iff (e : X ≃ₜ Y) {F : Finset C(X, X)}
    {A : NonemptyCompacts X} :
    IsStrictAttractor (ifsConj e F) (A.map e e.continuous) ↔ IsStrictAttractor F A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph e⟩
  have h' := h.map_homeomorph e.symm
  have hmap : (A.map e e.continuous).map e.symm e.symm.continuous = A := by
    ext x; simp [← image_comp]
  rwa [ifsConj_symm_ifsConj, hmap] at h'

end AttractorsAndBasins

/-! ### Part 4: Classical Contracting IFS Bridge and Concrete Real/Complex Examples -/

section ClassicalHutchinsonExamples

/-- Bridge to Hutchinson's theorem (`Dynamics.tendsto_iterate_hutchinsonOp`): on a complete metric
space, if every map in a nonempty finite family `F` is a strict contraction and
$\mathcal{F}(A) = A$, then $\mathcal{F}^n(S) \to A$ for every $S \in \mathcal{K}(X)$. -/
theorem tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {F : Finset C(X, X)} (hF : F.Nonempty)
    (hcontr : ∀ f ∈ F, ∃ r : ℝ≥0, ContractingWith r f)
    {A : NonemptyCompacts X} (hA : ifsSetOp F (A : Set X) = (A : Set X))
    (S : NonemptyCompacts X) :
    Tendsto (fun n ↦ (ifsOp hF)^[n] S) atTop (𝓝 A) := by
  have : Nonempty X := ⟨A.nonempty.some⟩
  have : Nonempty ↥F := hF.to_subtype
  choose r hr using fun f : ↥F ↦ hcontr f.1 f.2
  let R : ℝ≥0 := F.attach.sup' hF.attach r
  have hR_lt : R < 1 := (Finset.sup'_lt_iff hF.attach).mpr fun f _ ↦ (hr f).1
  have hhw : Dynamics.IsHyperbolicIFSWith R (fun f : ↥F ↦ (f.1 : X → X)) :=
    ⟨hR_lt, fun f ↦ (hr f).2.weaken (Finset.le_sup' r (Finset.mem_attach F f))⟩
  have hw : Dynamics.IsHyperbolicIFS (fun f : ↥F ↦ (f.1 : X → X)) := hhw.isHyperbolicIFS
  have hop : ifsOp hF = Dynamics.hutchinsonOp (fun f : ↥F ↦ (f.1 : X → X)) hw.continuous := by
    ext K x; simp
  have hA_eq : A = hw.attractor := by
    refine Dynamics.eq_attractor_of_iUnion_image_eq hw ((?_ : _ = ifsSetOp F (A : Set X)).trans hA)
    rw [ifsSetOp_def]; ext x; simp
  rw [hop, hA_eq]
  exact Dynamics.tendsto_iterate_hutchinsonOp hw S

/-- On a complete metric space, if every map in `F` is a strict contraction and
$\mathcal{F}(A) = A$, then `strictBasin F A = Set.univ`. -/
theorem strictBasin_eq_univ_of_contracting_of_ifsSetOp_eq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {F : Finset C(X, X)} (hF : F.Nonempty)
    (hcontr : ∀ f ∈ F, ∃ r : ℝ≥0, ContractingWith r f)
    {A : NonemptyCompacts X} (hA : ifsSetOp F (A : Set X) = (A : Set X)) :
    strictBasin F A = Set.univ :=
  eq_univ_of_univ_subset <| subset_strictBasin_of_isOpen hF isOpen_univ fun S _ ↦
    tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq hF hcontr hA S

/-- On a complete metric space, if every map in `F` is a strict contraction and
$\mathcal{F}(A) = A$, then $A$ is a strict and pointwise attractor with global basins. -/
theorem isStrictAttractor_of_contracting_of_ifsSetOp_eq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {F : Finset C(X, X)} (hF : F.Nonempty)
    (hcontr : ∀ f ∈ F, ∃ r : ℝ≥0, ContractingWith r f)
    {A : NonemptyCompacts X} (hA : ifsSetOp F (A : Set X) = (A : Set X)) :
    IsStrictAttractor F A ∧ strictBasin F A = Set.univ ∧
      pointwiseBasin F A = Set.univ ∧ IsPointwiseAttractor F A := by
  have hsb := strictBasin_eq_univ_of_contracting_of_ifsSetOp_eq hF hcontr hA
  have hsa : IsStrictAttractor F A :=
    isStrictAttractor_iff_subset_strictBasin.mpr (hsb ▸ subset_univ _)
  exact ⟨hsa, hsb, eq_univ_of_univ_subset (hsb ▸ strictBasin_subset_pointwiseBasin F A),
    hsa.isPointwiseAttractor⟩

private lemma contractingWith_half_add_real (c : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (x + c) / 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
    show (x + c) / 2 - (y + c) / 2 = (x - y) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma contractingWith_half_add_complex (c : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (fun z : ℂ ↦ (z + c) / 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
    show (z + c) / 2 - (w + c) / 2 = (z - w) / 2 by ring, norm_div, Complex.norm_ofNat]
  linarith

/-- Continuous contraction $x \mapsto x / 2$ on $\mathbb{R}$. -/
noncomputable def halfMapReal : C(ℝ, ℝ) := ⟨fun x ↦ x / 2, by fun_prop⟩
/-- Continuous contraction $x \mapsto (x + 1) / 2$ on $\mathbb{R}$. -/
noncomputable def halfAddOneMapReal : C(ℝ, ℝ) := ⟨fun x ↦ (x + 1) / 2, by fun_prop⟩
/-- Singleton IFS $\{x / 2\}$ on $\mathbb{R}$. -/
noncomputable def halfSingletonIFS : Finset C(ℝ, ℝ) := {halfMapReal}
/-- Two-map IFS $\{x / 2, (x + 1) / 2\}$ on $\mathbb{R}$. -/
noncomputable def unitIntervalIFS : Finset C(ℝ, ℝ) := by
  classical exact {halfMapReal, halfAddOneMapReal}

/-- The unit interval $[0, 1] \in \mathcal{K}(\mathbb{R})$. -/
def unitIntervalCompact : NonemptyCompacts ℝ :=
  ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩
/-- Coercion of `unitIntervalCompact` to `Set ℝ` is `Icc 0 1`. -/
@[simp, grind =] lemma coe_unitIntervalCompact : (unitIntervalCompact : Set ℝ) = Icc 0 1 := by rfl

/-- $\{0\}$ is a strict attractor of $(\mathbb{R}, \{x / 2\})$ with global basin $\mathbb{R}$. -/
theorem isStrictAttractor_halfSingletonIFS :
    IsStrictAttractor halfSingletonIFS ({0} : NonemptyCompacts ℝ) ∧
      strictBasin halfSingletonIFS ({0} : NonemptyCompacts ℝ) = Set.univ := by
  have h := isStrictAttractor_of_contracting_of_ifsSetOp_eq
    (Finset.singleton_nonempty halfMapReal)
    (fun f hf ↦ by
      rw [Finset.mem_singleton.mp hf]
      exact ⟨1 / 2, by simpa [halfMapReal] using contractingWith_half_add_real 0⟩)
    (A := ({0} : NonemptyCompacts ℝ)) (by ext x; simp [halfMapReal])
  exact ⟨h.1, h.2.1⟩

/-- $[0, 1]$ is a strict attractor of $(\mathbb{R}, \{x / 2, (x + 1) / 2\})$ with global basin
$\mathbb{R}$. -/
theorem isStrictAttractor_unitIntervalIFS :
    IsStrictAttractor unitIntervalIFS unitIntervalCompact ∧
      strictBasin unitIntervalIFS unitIntervalCompact = Set.univ := by
  classical
  have hF : unitIntervalIFS.Nonempty := by simp [unitIntervalIFS]
  have hcontr : ∀ f ∈ unitIntervalIFS, ∃ r : ℝ≥0, ContractingWith r f := by
    intro f hf
    simp only [unitIntervalIFS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨1 / 2, by simpa [halfMapReal] using contractingWith_half_add_real 0⟩
    · exact ⟨1 / 2, contractingWith_half_add_real 1⟩
  have hinv : ifsSetOp unitIntervalIFS (unitIntervalCompact : Set ℝ) =
      (unitIntervalCompact : Set ℝ) := by
    ext x
    simp only [unitIntervalIFS, ifsSetOp_insert, ifsSetOp_singleton, coe_unitIntervalCompact,
      mem_union, mem_image, mem_Icc, halfMapReal, halfAddOneMapReal, ContinuousMap.coe_mk]
    refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    · rintro (⟨y, ⟨hy0, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩) <;> constructor <;> linarith
    · by_cases hx : x ≤ 1 / 2
      · exact Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩, by ring⟩
      · exact Or.inr ⟨2 * x - 1, ⟨by linarith, by linarith⟩, by ring⟩
  have h := isStrictAttractor_of_contracting_of_ifsSetOp_eq hF hcontr hinv
  exact ⟨h.1, h.2.1⟩

/-- Four-branch contracting IFS $\{z/2, (z+1)/2, (z+i)/2, (z+1+i)/2\}$ on $\mathbb{C}$. -/
noncomputable def unitSquareIFS : Finset C(ℂ, ℂ) := by
  classical
  exact {⟨fun z ↦ z / 2, by fun_prop⟩, ⟨fun z ↦ (z + 1) / 2, by fun_prop⟩,
    ⟨fun z ↦ (z + Complex.I) / 2, by fun_prop⟩, ⟨fun z ↦ (z + 1 + Complex.I) / 2, by fun_prop⟩}

/-- The unit square $[0, 1]^2 = \{z \in \mathbb{C} \mid \mathrm{Re}\,z \in [0, 1] \wedge
\mathrm{Im}\,z \in [0, 1]\} \in \mathcal{K}(\mathbb{C})$. -/
def unitSquareCompact : NonemptyCompacts ℂ where
  carrier := {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}
  isCompact' := by
    have heq : {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1} =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Icc 0 1 ×ˢ Icc 0 1) := by
      ext z; simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      exact ⟨fun hz ↦ ⟨z.re, z.im, hz, Complex.re_add_im z⟩,
        by rintro ⟨a, b, hab, rfl⟩; simpa using hab⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  nonempty' := ⟨0, by simp⟩

/-- Coercion of `unitSquareCompact` to `Set ℂ`. -/
@[simp, grind =] lemma coe_unitSquareCompact :
    (unitSquareCompact : Set ℂ) = {z : ℂ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 1} := by rfl

private lemma mem_unitSquare_div_two {w c : ℂ}
    (hw : (w.re ∈ Icc (0 : ℝ) 1) ∧ (w.im ∈ Icc (0 : ℝ) 1))
    (hc : (c.re ∈ Icc (0 : ℝ) 1) ∧ (c.im ∈ Icc (0 : ℝ) 1)) :
    (((w + c) / 2).re ∈ Icc (0 : ℝ) 1) ∧ (((w + c) / 2).im ∈ Icc (0 : ℝ) 1) := by
  simp only [mem_Icc, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
    Complex.add_im] at hw hc ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- $[0, 1]^2 \subset \mathbb{C}$ is a strict attractor of
$(\mathbb{C}, \{z/2, (z+1)/2, (z+i)/2, (z+1+i)/2\})$ with global basin $\mathbb{C}$. -/
theorem isStrictAttractor_unitSquareIFS :
    IsStrictAttractor unitSquareIFS unitSquareCompact ∧
      strictBasin unitSquareIFS unitSquareCompact = Set.univ := by
  classical
  have hF : unitSquareIFS.Nonempty := by simp [unitSquareIFS]
  have hcontr : ∀ f ∈ unitSquareIFS, ∃ r : ℝ≥0, ContractingWith r f := by
    intro f hf
    simp only [unitSquareIFS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨1 / 2, by simpa using contractingWith_half_add_complex 0⟩
    · exact ⟨1 / 2, contractingWith_half_add_complex 1⟩
    · exact ⟨1 / 2, contractingWith_half_add_complex Complex.I⟩
    · exact ⟨1 / 2, by simpa [add_assoc] using contractingWith_half_add_complex (1 + Complex.I)⟩
  have hinv : ifsSetOp unitSquareIFS (unitSquareCompact : Set ℂ) =
      (unitSquareCompact : Set ℂ) := by
    ext z
    simp only [unitSquareIFS, ifsSetOp_insert, ifsSetOp_singleton, coe_unitSquareCompact,
      mem_union, mem_image, mem_ofPred_eq, ContinuousMap.coe_mk]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · simpa using mem_unitSquare_div_two hw (c := 0) (by simp)
      · exact mem_unitSquare_div_two hw (by simp)
      · exact mem_unitSquare_div_two hw (by simp)
      · simpa [add_assoc] using mem_unitSquare_div_two hw (c := 1 + Complex.I) (by simp)
    · rintro ⟨⟨hr0, hr1⟩, ⟨hi0, hi1⟩⟩
      by_cases hr : z.re ≤ 1 / 2 <;> by_cases hi : z.im ≤ 1 / 2
      · refine Or.inl ⟨2 * z, ?_, by ring⟩
        simp only [mem_Icc, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · refine Or.inr (Or.inr (Or.inl ⟨2 * z - Complex.I, ?_, by ring⟩))
        simp only [mem_Icc, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · refine Or.inr (Or.inl ⟨2 * z - 1, ?_, by ring⟩)
        simp only [mem_Icc, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · refine Or.inr (Or.inr (Or.inr ⟨2 * z - 1 - Complex.I, ?_, by ring⟩))
        simp only [mem_Icc, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.I_re,
          Complex.I_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h := isStrictAttractor_of_contracting_of_ifsSetOp_eq hF hcontr hinv
  exact ⟨h.1, h.2.1⟩

end ClassicalHutchinsonExamples

/-! ### Part 5: Kwietniak's Counterexample on $\hat{\mathbb{R}}$ and $S^1$ -/

section KwietniakExample

/-- Kwietniak's continuous translation map $\varphi : \hat{\mathbb{R}} \to \hat{\mathbb{R}}$ on
`OnePoint ℝ` given by $\varphi(x) = x + 1$ for $x \in \mathbb{R}$ and $\varphi(\infty) = \infty$. -/
def kwietniakMap : C(OnePoint ℝ, OnePoint ℝ) :=
  ((Homeomorph.addRight (1 : ℝ)).onePointCongr : C(OnePoint ℝ, OnePoint ℝ))
/-- `kwietniakMap` fixes `∞`. -/
@[simp, grind =] lemma kwietniakMap_infty : kwietniakMap (∞ : OnePoint ℝ) = ∞ := by rfl
/-- On finite real points, `kwietniakMap` adds `1`. -/
@[simp, grind =] lemma kwietniakMap_coe (x : ℝ) :
    kwietniakMap (x : OnePoint ℝ) = ((x + 1 : ℝ) : OnePoint ℝ) := by rfl

/-- Iterates of `kwietniakMap` fix `∞`. -/
@[simp] lemma kwietniakMap_iterate_infty (n : ℕ) : (⇑kwietniakMap)^[n] (∞ : OnePoint ℝ) = ∞ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, kwietniakMap_infty]

/-- Iterates of `kwietniakMap` translate finite points by `n`. -/
@[simp] lemma kwietniakMap_iterate_coe (x : ℝ) (n : ℕ) :
    (⇑kwietniakMap)^[n] (x : OnePoint ℝ) = ((x + n : ℝ) : OnePoint ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, kwietniakMap_coe]; congr 1; push_cast; ring

private lemma tendsto_coe_add_nat_infty (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((x + n : ℝ) : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro s ⟨_, hs_compact⟩
  obtain ⟨M, hM⟩ := hs_compact.isBounded.bddAbove
  refine eventually_atTop.mpr ⟨⌈M - x⌉₊ + 1, fun n hn ↦ Or.inl ⟨x + n, fun hmem ↦ ?_, rfl⟩⟩
  have hle : x + (n : ℝ) ≤ M := hM hmem
  have hgt : M - x < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (M - x)) (by exact_mod_cast hn)
  linarith

/-- The pointwise basin of `{∞}` under `{kwietniakMap}` is the entire space `OnePoint ℝ`. -/
theorem pointwiseBasin_kwietniak :
    pointwiseBasin {kwietniakMap} ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)) =
      Set.univ := by
  ext z
  simp only [mem_univ, iff_true,
    mem_pointwiseBasin_iff_of_nonempty (Finset.singleton_nonempty kwietniakMap)]
  rw [show ifsPointOrbit (Finset.singleton_nonempty kwietniakMap) z =
      fun n ↦ ({(⇑kwietniakMap)^[n] z} : NonemptyCompacts (OnePoint ℝ)) from
        funext (ifsPointOrbit_singleton kwietniakMap z),
    tendsto_singleton_nonemptyCompacts_iff]
  induction z using OnePoint.rec with
  | infty => simp_rw [kwietniakMap_iterate_infty]; exact tendsto_const_nhds
  | coe x => simp_rw [kwietniakMap_iterate_coe]; exact tendsto_coe_add_nat_infty x

/-- The singleton `{∞}` is a pointwise attractor of $(\hat{\mathbb{R}}, \{\varphi\})$. -/
theorem isPointwiseAttractor_kwietniak :
    IsPointwiseAttractor {kwietniakMap} ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)) :=
  isPointwiseAttractor_of_pointwiseBasin_eq_univ pointwiseBasin_kwietniak

/-- Compact set $K_x = \{\infty\} \cup (-\infty, x] \in \mathcal{K}(\hat{\mathbb{R}})$ in
Kwietniak's counterexample. -/
def kwietniakCompact (x : ℝ) : NonemptyCompacts (OnePoint ℝ) where
  carrier := {(∞ : OnePoint ℝ)} ∪ ((↑) : ℝ → OnePoint ℝ) '' Iic x
  isCompact' := by
    refine IsClosed.isCompact ?_
    rw [OnePoint.isClosed_iff_of_mem (Or.inl rfl)]
    have hpre : ((↑) : ℝ → OnePoint ℝ) ⁻¹'
        ({(∞ : OnePoint ℝ)} ∪ ((↑) : ℝ → OnePoint ℝ) '' Iic x) = Iic x := by ext y; simp
    rw [hpre]; exact isClosed_Iic
  nonempty' := ⟨∞, Or.inl rfl⟩

/-- Coercion of `kwietniakCompact x` to `Set (OnePoint ℝ)`. -/
@[simp, grind =] lemma coe_kwietniakCompact (x : ℝ) :
    (kwietniakCompact x : Set (OnePoint ℝ)) =
      {(∞ : OnePoint ℝ)} ∪ ((↑) : ℝ → OnePoint ℝ) '' Iic x := by rfl

/-- Action of `(ifsOp _)^[n]` on `kwietniakCompact x` shifts the right endpoint to `x + n`. -/
@[simp] lemma ifsOp_iterate_kwietniakCompact (x : ℝ) (n : ℕ) :
    (ifsOp (Finset.singleton_nonempty kwietniakMap))^[n] (kwietniakCompact x) =
      kwietniakCompact (x + n) := by
  apply NonemptyCompacts.ext
  rw [coe_ifsOp_iterate, ifsSetOp_iterate_singleton_map, coe_kwietniakCompact,
    coe_kwietniakCompact, image_union, image_singleton, kwietniakMap_iterate_infty, ← image_comp]
  have hcomp : (⇑kwietniakMap)^[n] ∘ ((↑) : ℝ → OnePoint ℝ) =
      ((↑) : ℝ → OnePoint ℝ) ∘ (fun y : ℝ ↦ y + n) := funext fun y ↦ kwietniakMap_iterate_coe y n
  rw [hcomp, image_comp]; congr 2; ext r; simp only [mem_image, mem_Iic]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ by linarith, fun hr ↦ ⟨r - n, by linarith, by ring⟩⟩

/-- For every $x \in \mathbb{R}$, $\varphi^{[n]}(K_x)$ converges in the Vietoris topology to
$\hat{\mathbb{R}} = \top$. -/
theorem tendsto_kwietniakCompact_top (x : ℝ) :
    Tendsto (fun n ↦ (ifsOp (Finset.singleton_nonempty kwietniakMap))^[n] (kwietniakCompact x))
      atTop (𝓝 (⊤ : NonemptyCompacts (OnePoint ℝ))) := by
  rw [tendsto_iff_isKuratowskiLimit, isKuratowskiLimit_iff_subset, NonemptyCompacts.coe_top]
  refine ⟨fun z _ ↦ ?_, subset_univ _⟩
  rw [TopologicalSpace.mem_seqSetLiminf_iff]
  intro U hU
  induction z using OnePoint.rec with
  | infty =>
    exact Eventually.of_forall fun n ↦
      ⟨∞, mem_of_mem_nhds hU, by simp [ifsOp_iterate_kwietniakCompact]⟩
  | coe r =>
    refine eventually_atTop.mpr ⟨⌈r - x⌉₊, fun n hn ↦ ⟨(r : OnePoint ℝ), mem_of_mem_nhds hU, ?_⟩⟩
    rw [ifsOp_iterate_kwietniakCompact, coe_kwietniakCompact]
    refine Or.inr ⟨r, ?_, rfl⟩
    have hle : r - x ≤ (n : ℝ) := (Nat.le_ceil (r - x)).trans (by exact_mod_cast hn)
    simpa only [mem_Iic] using by linarith

/-- For every $x \in \mathbb{R}$, $\{\infty\}$ is not the Vietoris limit of $\varphi^{[n]}(K_x)$. -/
theorem not_tendsto_kwietniakCompact (x : ℝ) :
    ¬ Tendsto (fun n ↦ (ifsOp (Finset.singleton_nonempty kwietniakMap))^[n] (kwietniakCompact x))
      atTop (𝓝 ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ))) := by
  intro h
  have hx_mem : ((x : ℝ) : OnePoint ℝ) ∈ ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)) :=
    mem_of_eventually_mem_of_tendsto h <| Eventually.of_forall fun n ↦ by
      rw [← SetLike.mem_coe, ifsOp_iterate_kwietniakCompact, coe_kwietniakCompact]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact Or.inr ⟨x, mem_Iic.mpr (by linarith), rfl⟩
  exact OnePoint.coe_ne_infty x (NonemptyCompacts.mem_singleton _ _ |>.mp hx_mem)

/-- Kwietniak's counterexample: `{∞}` is not a strict attractor of
$(\hat{\mathbb{R}}, \{\varphi\})$. -/
theorem not_isStrictAttractor_kwietniak :
    ¬ IsStrictAttractor {kwietniakMap} ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)) := by
  rintro ⟨_, U, hU_open, hinfU, hU_conv⟩
  have hinf_mem : (∞ : OnePoint ℝ) ∈ U := hinfU rfl
  obtain ⟨_, hC_compact⟩ := (OnePoint.isOpen_iff_of_mem hinf_mem).mp hU_open
  obtain ⟨m, hm⟩ := hC_compact.isBounded.bddBelow
  have hsub : (kwietniakCompact (m - 1) : Set (OnePoint ℝ)) ⊆ U := by
    rintro z (rfl | ⟨y, hy, rfl⟩)
    · exact hinf_mem
    · by_contra hyU; linarith [hm hyU, mem_Iic.mp hy]
  exact not_tendsto_kwietniakCompact (m - 1) (hU_conv (kwietniakCompact (m - 1)) hsub)

/-- The strict basin of `{∞}` under `{kwietniakMap}` does not contain `∞`. -/
theorem infty_notMem_strictBasin_kwietniak :
    (∞ : OnePoint ℝ) ∉
      strictBasin {kwietniakMap} ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)) := fun hmem ↦
  not_isStrictAttractor_kwietniak
    (isStrictAttractor_iff_subset_strictBasin.mpr (singleton_subset_iff.mpr hmem))

/-- Stereographic homeomorphism $\hat{\mathbb{R}} \simeq_t S^1$ onto the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def onePointRealHomeoUnitCircle :
    OnePoint ℝ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- Kwietniak's map conjugated onto the Euclidean unit circle $S^1$. -/
noncomputable def kwietniakCircleMap :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  conjContinuousMap onePointRealHomeoUnitCircle kwietniakMap

/-- Fixed point on the unit circle $S^1$ corresponding to $\infty \in \hat{\mathbb{R}}$. -/
noncomputable def kwietniakCirclePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  onePointRealHomeoUnitCircle ∞

/-- Transported Kwietniak example on $S^1$: `{kwietniakCirclePoint}` is a pointwise attractor of
`(S^1, {kwietniakCircleMap})` with global pointwise basin `Set.univ`. -/
theorem isPointwiseAttractor_kwietniakCircle :
    IsPointwiseAttractor {kwietniakCircleMap} {kwietniakCirclePoint} ∧
      pointwiseBasin {kwietniakCircleMap} {kwietniakCirclePoint} = Set.univ := by
  have hmap : ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)).map
      onePointRealHomeoUnitCircle onePointRealHomeoUnitCircle.continuous =
      {kwietniakCirclePoint} :=
    NonemptyCompacts.map_singleton onePointRealHomeoUnitCircle.continuous ∞
  have hconj : ifsConj onePointRealHomeoUnitCircle {kwietniakMap} = {kwietniakCircleMap} :=
    ifsConj_singleton onePointRealHomeoUnitCircle kwietniakMap
  rw [← hmap, ← hconj]
  refine ⟨(isPointwiseAttractor_ifsConj_iff onePointRealHomeoUnitCircle).mpr
      isPointwiseAttractor_kwietniak, ?_⟩
  rw [pointwiseBasin_ifsConj, pointwiseBasin_kwietniak, image_univ]
  exact onePointRealHomeoUnitCircle.surjective.range_eq

/-- Transported Kwietniak counterexample on $S^1$: `{kwietniakCirclePoint}` is not a strict
attractor of `(S^1, {kwietniakCircleMap})`. -/
theorem not_isStrictAttractor_kwietniakCircle :
    ¬ IsStrictAttractor {kwietniakCircleMap} {kwietniakCirclePoint} := by
  have hmap : ({(∞ : OnePoint ℝ)} : NonemptyCompacts (OnePoint ℝ)).map
      onePointRealHomeoUnitCircle onePointRealHomeoUnitCircle.continuous =
      {kwietniakCirclePoint} :=
    NonemptyCompacts.map_singleton onePointRealHomeoUnitCircle.continuous ∞
  have hconj : ifsConj onePointRealHomeoUnitCircle {kwietniakMap} = {kwietniakCircleMap} :=
    ifsConj_singleton onePointRealHomeoUnitCircle kwietniakMap
  rw [← hmap, ← hconj, isStrictAttractor_ifsConj_iff]
  exact not_isStrictAttractor_kwietniak

end KwietniakExample

end Papers.arxiv_2206_03244
