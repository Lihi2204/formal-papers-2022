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

public import Papers.arxiv_2206_03244.RetractAttractors

/-!
# Composition Families, Commuting ALR-Maps (Theorem 5.1), and Retracted Hole Maps (Remark 5.4)

This module formalizes the general Section 5 framework of Magdalena Nowak, *Pointwise attractors
which are not strict* (`arXiv:2206.03244v1`), under standard Lean axioms:

1. **Composition families $W^n$ and $W^{<\omega}$** (Section 5, p. 8):
   - `ifsComposeFam`, `ifsComposePow`, `ifsWordFamily`, and iterate bridge lemmas
     `ifsSetOp_ifsComposePow`, `mem_ifsPointOrbit_iff_exists_mem_ifsComposePow`, and
     `mem_ifsComposePow_succ_left_iff`.
2. **Commuting ALR-maps on invariant compact domains (Theorem 5.1 `\label{thm_cantor}`)**:
   - `exists_commuting_normal_form_of_mem_ifsComposePow_insert`,
     `isCompact_union_ifsPointOrbit_range`, `subset_pointwiseBasin_insert_of_commuting_alr`,
     `commuting_alr_attractor_on_domain`, and `commuting_alr_attractor_of_mapsTo_domain`.
3. **Simplified hole-retraction construction $\varphi = \varphi_0 \circ r_0$ (Remark 5.4)**:
   - `retractedHoleMap` and `retracted_hole_alr_attractor`: adding $\varphi = \varphi_0 \circ r_0$
     directly to an unmodified contracting IFS $W$ turns $A$ into a pointwise, non-strict
     attractor with preserved global basin without requiring commutativity.

## Main declarations

- `Papers.arxiv_2206_03244.ifsComposeFam`, `Papers.arxiv_2206_03244.ifsComposePow`,
  `Papers.arxiv_2206_03244.ifsWordFamily`, `Papers.arxiv_2206_03244.ifsSetOp_ifsComposePow`
- `Papers.arxiv_2206_03244.subset_pointwiseBasin_insert_of_commuting_alr`,
  `Papers.arxiv_2206_03244.commuting_alr_attractor_on_domain`,
  `Papers.arxiv_2206_03244.commuting_alr_attractor_of_mapsTo_domain`
- `Papers.arxiv_2206_03244.retractedHoleMap`,
  `Papers.arxiv_2206_03244.retracted_hole_alr_attractor`

## Source correspondence

- `arXiv:2206.03244v1`, Section 5:
  - Composition families $W \circ V$, $W^n$, $W^{<\omega}$: `ifsComposeFam`, `ifsComposePow`,
    `ifsWordFamily`, `ifsSetOp_ifsComposePow`, `comp_mem_ifsComposePow`.
  - Theorem 5.1: `subset_pointwiseBasin_insert_of_commuting_alr`,
    `commuting_alr_attractor_on_domain`, `commuting_alr_attractor_of_mapsTo_domain`.
  - Remark 5.4 ($\varphi = \varphi_0 \circ r_0$): `retractedHoleMap`,
    `retracted_hole_alr_attractor`.

## Formalization Notes

- **Theorem 5.1**: the proof establishes
  $D \subseteq B_p(A, W \cup \{\phi\})$ (hence $A$ is a pointwise, non-strict attractor whenever
  $A \subseteq \mathrm{int}(D)$, in particular $D = X$), and
  $B_p(A, W) \subseteq B_p(A, W \cup \{\phi\})$ holds when $W(X) \subseteq D$ or when $\phi$ and
  $W$ commute on all of $X$. Without an extra hypothesis outside $D$,
  $B_p(A, W) \subseteq B_p(A, W \cup \{\phi\})$ fails for $x \in B_p(A, W) \setminus D$, as
  witnessed in `CantorFractal.lean` (`not_mem_pointwiseBasin_cantor_of_eq_quad_on_middle`).
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal

namespace Papers.arxiv_2206_03244

/-! ### Part 1: Composition Families $W^n$ and $W^{<\omega}$ -/

section CompositionFamilies

variable {X : Type*} [TopologicalSpace X] [DecidableEq C(X, X)]

/-- Composition product $W \circ V = \{w \circ v \mid w \in W,\, v \in V\}$ of two finite families
of continuous self-maps on `X`. -/
@[expose] def ifsComposeFam (W V : Finset C(X, X)) : Finset C(X, X) :=
  W.biUnion fun w ↦ V.image fun v ↦ w.comp v

/-- Membership characterization for `ifsComposeFam`. -/
@[simp] lemma mem_ifsComposeFam_iff {W V : Finset C(X, X)} {f : C(X, X)} :
    f ∈ ifsComposeFam W V ↔ ∃ w ∈ W, ∃ v ∈ V, w.comp v = f := by
  simp [ifsComposeFam]

/-- Inductive composition powers $W^0 = \{\mathrm{id}\}$ and $W^{n + 1} = W^n \circ W$. -/
@[expose] def ifsComposePow (W : Finset C(X, X)) : ℕ → Finset C(X, X)
  | 0 => {ContinuousMap.id X}
  | n + 1 => ifsComposeFam (ifsComposePow W n) W

/-- Base case $W^0 = \{\mathrm{id}\}$. -/
@[simp] lemma ifsComposePow_zero (W : Finset C(X, X)) :
    ifsComposePow W 0 = {ContinuousMap.id X} := rfl

/-- Inductive step $W^{n + 1} = W^n \circ W$. -/
@[simp] lemma ifsComposePow_succ (W : Finset C(X, X)) (n : ℕ) :
    ifsComposePow W (n + 1) = ifsComposeFam (ifsComposePow W n) W := rfl

/-- Membership characterization for `ifsComposePow W (n + 1)` on the right. -/
lemma mem_ifsComposePow_succ_iff {W : Finset C(X, X)} {n : ℕ} {f : C(X, X)} :
    f ∈ ifsComposePow W (n + 1) ↔ ∃ g ∈ ifsComposePow W n, ∃ w ∈ W, g.comp w = f :=
  mem_ifsComposeFam_iff

/-- Each composition power $W^n$ of a nonempty family `W` is nonempty. -/
lemma ifsComposePow_nonempty {W : Finset C(X, X)} (hW : W.Nonempty) (n : ℕ) :
    (ifsComposePow W n).Nonempty := by
  induction n with
  | zero => exact Finset.singleton_nonempty _
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨w, hw⟩ := hW
    exact ⟨g.comp w, mem_ifsComposePow_succ_iff.mpr ⟨g, hg, w, hw, rfl⟩⟩

/-- Composition of a length-`k` word and a length-`s` word lies in `ifsComposePow W (k + s)`. -/
lemma comp_mem_ifsComposePow {W : Finset C(X, X)} {k s : ℕ} {w v : C(X, X)}
    (hw : w ∈ ifsComposePow W k) (hv : v ∈ ifsComposePow W s) :
    w.comp v ∈ ifsComposePow W (k + s) := by
  induction s generalizing v with
  | zero =>
    rw [ifsComposePow_zero, Finset.mem_singleton] at hv
    subst hv
    simpa using hw
  | succ s ih =>
    rw [mem_ifsComposePow_succ_iff] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
    rw [← Nat.add_assoc, mem_ifsComposePow_succ_iff]
    exact ⟨w.comp v₁, ih hv₁, v₂, hv₂, by ext x; rfl⟩

/-- Left-factorization of `ifsComposePow W (n + 1)` as `W ∘ W^n`. -/
lemma mem_ifsComposePow_succ_left_iff {W : Finset C(X, X)} {n : ℕ} {f : C(X, X)} :
    f ∈ ifsComposePow W (n + 1) ↔ ∃ w ∈ W, ∃ g ∈ ifsComposePow W n, w.comp g = f := by
  induction n generalizing f with
  | zero =>
    rw [mem_ifsComposePow_succ_iff]
    constructor
    · rintro ⟨g, hg, w, hw, rfl⟩
      rw [ifsComposePow_zero, Finset.mem_singleton] at hg
      subst hg
      exact ⟨w, hw, ContinuousMap.id X, by simp, by ext x; rfl⟩
    · rintro ⟨w, hw, g, hg, rfl⟩
      rw [ifsComposePow_zero, Finset.mem_singleton] at hg
      subst hg
      exact ⟨ContinuousMap.id X, by simp, w, hw, by ext x; rfl⟩
  | succ n ih =>
    rw [mem_ifsComposePow_succ_iff]
    constructor
    · rintro ⟨g, hg, u, hu, rfl⟩
      obtain ⟨w, hw, g', hg', rfl⟩ := ih.mp hg
      exact ⟨w, hw, g'.comp u, mem_ifsComposePow_succ_iff.mpr ⟨g', hg', u, hu, rfl⟩,
        by ext x; rfl⟩
    · rintro ⟨w, hw, g, hg, rfl⟩
      obtain ⟨g', hg', u, hu, rfl⟩ := mem_ifsComposePow_succ_iff.mp hg
      exact ⟨w.comp g', ih.mpr ⟨w, hw, g', hg', rfl⟩, u, hu, by ext x; rfl⟩

/-- The set-level operator of $W^n$ coincides with the $n$-fold iterate of `ifsSetOp W`. -/
theorem ifsSetOp_ifsComposePow (W : Finset C(X, X)) (n : ℕ) (S : Set X) :
    ifsSetOp (ifsComposePow W n) S = (ifsSetOp W)^[n] S := by
  induction n generalizing S with
  | zero =>
    ext y
    simp [ifsComposePow]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    ext y
    simp only [ifsComposePow_succ, mem_ifsSetOp_iff, mem_ifsComposeFam_iff]
    constructor
    · rintro ⟨_, ⟨g, hg, w, hw, rfl⟩, x, hx, rfl⟩
      exact ⟨g, hg, w x, ⟨w, hw, x, hx, rfl⟩, rfl⟩
    · rintro ⟨g, hg, _, ⟨w, hw, x, hx, rfl⟩, rfl⟩
      exact ⟨g.comp w, ⟨g, hg, w, hw, rfl⟩, x, hx, rfl⟩

/-- Pointwise membership in `(ifsPointOrbit hW x n : Set X)` via `ifsComposePow W n`. -/
lemma mem_ifsPointOrbit_iff_exists_mem_ifsComposePow {W : Finset C(X, X)} (hW : W.Nonempty)
    (x y : X) (n : ℕ) :
    y ∈ (ifsPointOrbit hW x n : Set X) ↔ ∃ f ∈ ifsComposePow W n, f x = y := by
  rw [coe_ifsPointOrbit, ← ifsSetOp_ifsComposePow, mem_ifsSetOp_iff]
  simp

/-- The family $W^{<\omega} = \bigcup_{n \in \mathbb{N}} W^n$ of all finite compositions
from `W`. -/
@[expose] def ifsWordFamily (W : Finset C(X, X)) : Set C(X, X) :=
  ⋃ n : ℕ, (ifsComposePow W n : Set C(X, X))

/-- Membership characterization for `ifsWordFamily`. -/
@[simp] lemma mem_ifsWordFamily_iff {W : Finset C(X, X)} {f : C(X, X)} :
    f ∈ ifsWordFamily W ↔ ∃ n : ℕ, f ∈ ifsComposePow W n := by
  simp [ifsWordFamily]

/-- `ContinuousMap.id X` always belongs to `ifsWordFamily W`. -/
lemma id_mem_ifsWordFamily (W : Finset C(X, X)) : ContinuousMap.id X ∈ ifsWordFamily W :=
  mem_ifsWordFamily_iff.mpr ⟨0, by simp⟩

/-- `ifsWordFamily W` is closed under composition. -/
lemma comp_mem_ifsWordFamily {W : Finset C(X, X)} {w v : C(X, X)}
    (hw : w ∈ ifsWordFamily W) (hv : v ∈ ifsWordFamily W) :
    w.comp v ∈ ifsWordFamily W := by
  obtain ⟨k, hk⟩ := mem_ifsWordFamily_iff.mp hw
  obtain ⟨s, hs⟩ := mem_ifsWordFamily_iff.mp hv
  exact mem_ifsWordFamily_iff.mpr ⟨k + s, comp_mem_ifsComposePow hk hs⟩

end CompositionFamilies

/-! ### Part 2: Commuting ALR-Maps and Theorem 5.1 -/

section CommutingTheorem

variable {X : Type*} [TopologicalSpace X] [DecidableEq C(X, X)]

private lemma mapsTo_of_mem_ifsComposePow {W : Finset C(X, X)} {D : Set X}
    (hWD : ∀ w ∈ W, ∀ x ∈ D, w x ∈ D) {k : ℕ} {w : C(X, X)} (hw : w ∈ ifsComposePow W k) :
    ∀ x ∈ D, w x ∈ D := by
  induction k generalizing w with
  | zero =>
    rw [ifsComposePow_zero, Finset.mem_singleton] at hw
    subst hw
    exact fun _ hx ↦ hx
  | succ k ih =>
    rw [mem_ifsComposePow_succ_iff] at hw
    obtain ⟨g, hg, u, hu, rfl⟩ := hw
    exact fun x hx ↦ ih hg (u x) (hWD u hu x hx)

private lemma commute_of_mem_ifsComposePow {W : Finset C(X, X)} {D : Set X} {φ : C(X, X)}
    (hWD : ∀ w ∈ W, ∀ x ∈ D, w x ∈ D) (hcomm : ∀ x ∈ D, ∀ w ∈ W, φ (w x) = w (φ x))
    {k : ℕ} {w : C(X, X)} (hw : w ∈ ifsComposePow W k) :
    ∀ x ∈ D, φ (w x) = w (φ x) := by
  induction k generalizing w with
  | zero =>
    rw [ifsComposePow_zero, Finset.mem_singleton] at hw
    subst hw
    exact fun _ _ ↦ rfl
  | succ k ih =>
    rw [mem_ifsComposePow_succ_iff] at hw
    obtain ⟨g, hg, u, hu, rfl⟩ := hw
    intro x hx
    change φ (g (u x)) = g (u (φ x))
    rw [ih hg (u x) (hWD u hu x hx), hcomm x hx u hu]

private lemma commute_iterate_of_mem_ifsComposePow {W : Finset C(X, X)} {D : Set X} {φ : C(X, X)}
    (hφD : ∀ x : X, φ x ∈ D) (hWD : ∀ w ∈ W, ∀ x ∈ D, w x ∈ D)
    (hcomm : ∀ x ∈ D, ∀ w ∈ W, φ (w x) = w (φ x))
    {k : ℕ} {w : C(X, X)} (hw : w ∈ ifsComposePow W k) (m : ℕ) :
    ∀ x ∈ D, (⇑φ)^[m] (w x) = w ((⇑φ)^[m] x) := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro x hx
    rw [iterate_succ_apply', iterate_succ_apply']
    have hmem : (⇑φ)^[m] x ∈ D := by
      cases m with
      | zero => exact hx
      | succ m => rw [iterate_succ_apply']; exact hφD _
    rw [ih x hx, commute_of_mem_ifsComposePow hWD hcomm hw _ hmem]

/-- Normal-form decomposition of words in `(insert φ W)^n` evaluated at `x ∈ D` when `φ` commutes
with `W` on `D`. -/
theorem exists_commuting_normal_form_of_mem_ifsComposePow_insert
    {W : Finset C(X, X)} {D : Set X} {φ : C(X, X)}
    (hφD : ∀ z : X, φ z ∈ D) (hWD : ∀ w ∈ W, ∀ x ∈ D, w x ∈ D)
    (hcomm : ∀ x ∈ D, ∀ w ∈ W, φ (w x) = w (φ x))
    {n : ℕ} {f : C(X, X)} (hf : f ∈ ifsComposePow (insert φ W) n)
    {x : X} (hx : x ∈ D) :
    f ∈ ifsComposePow W n ∨
      ∃ (k s : ℕ) (w v : C(X, X)), k + s < n ∧ w ∈ ifsComposePow W k ∧
        v ∈ ifsComposePow W s ∧ f x = w ((⇑φ)^[n - k - s] (v x)) := by
  induction n generalizing f x with
  | zero =>
    left
    simpa using hf
  | succ n ih =>
    rw [mem_ifsComposePow_succ_iff] at hf
    obtain ⟨g, hg, u, hu, rfl⟩ := hf
    rw [Finset.mem_insert] at hu
    rcases hu with huφ | huW
    · subst huφ
      rcases ih hg (hφD x) with hgW | ⟨k, s, w, v, hks, hw, hv, hg_eq⟩
      · right
        refine ⟨n, 0, g, ContinuousMap.id X, by omega, hgW, by simp, ?_⟩
        simp
      · right
        refine ⟨k, s, w, v, by omega, hw, hv, ?_⟩
        change g (u x) = _
        rw [hg_eq, ← commute_of_mem_ifsComposePow hWD hcomm hv x hx, ← iterate_succ_apply]
        congr 2
        omega
    · rcases ih hg (hWD u huW x hx) with hgW | ⟨k, s, w, v, hks, hw, hv, hg_eq⟩
      · left
        rw [mem_ifsComposePow_succ_iff]
        exact ⟨g, hgW, u, huW, rfl⟩
      · right
        refine ⟨k, s + 1, w, v.comp u, by omega, hw,
          comp_mem_ifsComposePow hv (by
            rw [show (1 : ℕ) = 0 + 1 from rfl, mem_ifsComposePow_succ_iff]
            exact ⟨ContinuousMap.id X, by simp, u, huW, by ext z; rfl⟩), ?_⟩
        change g (u x) = _
        rw [hg_eq]
        congr 2
        omega

omit [DecidableEq C(X, X)] in
/-- Compactness of $D \cup \bigcup_{k \in \mathbb{N}} W^k(x)$ when $D$ is compact and
$W^k(x) \to A \subseteq D$. -/
theorem isCompact_union_ifsPointOrbit_range {W : Finset C(X, X)} (hW : W.Nonempty)
    {D : Set X} (hD : IsCompact D) {A : NonemptyCompacts X} (hAD : (A : Set X) ⊆ D)
    {x : X} (hx : Tendsto (ifsPointOrbit hW x) atTop (𝓝 A)) :
    IsCompact (D ∪ ⋃ k : ℕ, (ifsPointOrbit hW x k : Set X)) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_
  obtain ⟨t₀, ht₀⟩ := hD.elim_finite_subcover U hU fun z hz ↦ hcov (Or.inl hz)
  let V : Set X := ⋃ i ∈ t₀, U i
  have hV_open : IsOpen V := isOpen_biUnion fun i _ ↦ hU i
  have hAV : (A : Set X) ⊆ V := hAD.trans fun z hz ↦ by
    obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht₀ hz)
    exact mem_iUnion₂.mpr ⟨i, hit, hzi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nonemptyCompacts_iff.mp hx).1 V hV_open hAV)
  have hfin : (⋃ k < N, (ifsPointOrbit hW x k : Set X)).Finite :=
    (finite_lt_nat N).biUnion fun k _ ↦ finite_coe_ifsPointOrbit hW x k
  obtain ⟨t₁, ht₁⟩ := hfin.isCompact.elim_finite_subcover U hU fun z hz ↦ hcov (Or.inr (by
    obtain ⟨k, _, hzk⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨k, hzk⟩))
  refine ⟨t₀ ∪ t₁, fun z hz ↦ ?_⟩
  rcases hz with hzD | hzU
  · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht₀ hzD)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hit, hzi⟩
  · obtain ⟨k, hzk⟩ := mem_iUnion.mp hzU
    by_cases hk : k < N
    · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht₁ (mem_iUnion₂.mpr ⟨k, hk, hzk⟩))
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_right _ hit, hzi⟩
    · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (hN k (Nat.not_lt.mp hk) hzk)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hit, hzi⟩

private lemma ifsPointOrbit_insert_subset_union_D {W : Finset C(X, X)} (hW : W.Nonempty)
    {φ : C(X, X)} {D : Set X} (hφD : ∀ z : X, φ z ∈ D)
    (hWD : ∀ w ∈ W, ∀ z ∈ D, w z ∈ D) (x : X) (n : ℕ) :
    (ifsPointOrbit (Finset.insert_nonempty φ W) x n : Set X) ⊆
      (ifsPointOrbit hW x n : Set X) ∪ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_insert]
    rintro y (⟨z, _, rfl⟩ | hyW)
    · exact Or.inr (hφD z)
    · rw [mem_ifsSetOp_iff] at hyW
      obtain ⟨w, hw, z, hz, rfl⟩ := hyW
      rcases ih (by rw [coe_ifsPointOrbit]; exact hz) with hzW | hzD
      · left
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ]
        exact mem_ifsSetOp_iff.mpr ⟨w, hw, z, by rw [← coe_ifsPointOrbit]; exact hzW, rfl⟩
      · exact Or.inr (hWD w hw z hzD)

private lemma ifsPointOrbit_insert_subset_compact_hull {W : Finset C(X, X)} (hW : W.Nonempty)
    {φ : C(X, X)} {D : Set X} (hφD : ∀ z : X, φ z ∈ D)
    (hWD : ∀ w ∈ W, ∀ z ∈ D, w z ∈ D) (x : X) (n : ℕ) :
    (ifsPointOrbit (Finset.insert_nonempty φ W) x n : Set X) ⊆
      D ∪ ⋃ k : ℕ, (ifsPointOrbit hW x k : Set X) := by
  induction n with
  | zero =>
    intro y hy
    right
    exact mem_iUnion.mpr ⟨0, by simpa using hy⟩
  | succ n ih =>
    rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_insert]
    rintro y (⟨z, _, rfl⟩ | hyW)
    · exact Or.inl (hφD z)
    · rw [mem_ifsSetOp_iff] at hyW
      obtain ⟨w, hw, z, hz, rfl⟩ := hyW
      rcases ih (by rw [coe_ifsPointOrbit]; exact hz) with hzD | hzU
      · exact Or.inl (hWD w hw z hzD)
      · right
        obtain ⟨k, hzk⟩ := mem_iUnion.mp hzU
        refine mem_iUnion.mpr ⟨k + 1, ?_⟩
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ]
        exact mem_ifsSetOp_iff.mpr ⟨w, hw, z, by rw [← coe_ifsPointOrbit]; exact hzk, rfl⟩

/-- Domain convergence step for **Theorem 5.1**: under hypotheses (1)–(3)
on a regular Hausdorff space `X`, every point `x ∈ D` belongs to `pointwiseBasin (insert φ W) A`. -/
theorem subset_pointwiseBasin_insert_of_commuting_alr [T2Space X] [RegularSpace X]
    {W : Finset C(X, X)} (hW : W.Nonempty) {A : NonemptyCompacts X}
    {D : Set X} (hD : IsCompact D)
    (h1 : (A : Set X) ⊆ ifsSetOp W D ∧ ifsSetOp W D ⊆ D ∧ D ⊆ pointwiseBasin W A)
    {ι : Type*} {I : ι → Set X}
    (hI_open : ∀ i, IsOpen (I i)) (hI_disj : Pairwise (Disjoint on I))
    (hDA_cov : D \ (A : Set X) ⊆ ⋃ i, I i)
    (hWI_fin : ∀ i, {w ∈ ifsWordFamily W | ((w '' D) ∩ I i).Nonempty}.Finite)
    {φ : C(X, X)} (halr : IsALRMap (⇑φ)) (hfix : fixedPoints (⇑φ) = (A : Set X))
    (hφD : ∀ z : X, φ z ∈ D) (hφI : ∀ i, (⇑φ) '' I i = I i)
    (hcomm : ∀ z ∈ D, ∀ w ∈ W, φ (w z) = w (φ z)) :
    D ⊆ pointwiseBasin (insert φ W) A := by
  classical
  intro x hxD
  have hF : (insert φ W).Nonempty := Finset.insert_nonempty φ W
  have hxW : x ∈ pointwiseBasin W A := h1.2.2 hxD
  have hx_tend : Tendsto (ifsPointOrbit hW x) atTop (𝓝 A) :=
    (mem_pointwiseBasin_iff_of_nonempty hW).mp hxW
  have hWD : ∀ w ∈ W, ∀ z ∈ D, w z ∈ D := fun w hw z hz ↦
    h1.2.1 (mem_ifsSetOp_iff.mpr ⟨w, hw, z, hz, rfl⟩)
  have hAD : (A : Set X) ⊆ D := h1.1.trans h1.2.1
  have hWA_sub : ifsSetOp W (A : Set X) ⊆ (A : Set X) := by
    have h1' := congr_arg SetLike.coe (ifsOp_eq_of_pointwiseBasin_nonempty hW ⟨x, hxW⟩)
    rw [coe_ifsOp] at h1'
    exact h1'.subset
  have hwA_sub : ∀ {k : ℕ} {w : C(X, X)}, w ∈ ifsComposePow W k →
      ∀ z ∈ (A : Set X), w z ∈ (A : Set X) :=
    fun hw z hz ↦ mapsTo_of_mem_ifsComposePow
      (fun w' hw' a ha ↦ hWA_sub (mem_ifsSetOp_iff.mpr ⟨w', hw', a, ha, rfl⟩)) hw z hz
  have hφ_fix : ∀ z ∈ (A : Set X), φ z = z := fun z hz ↦ (hfix.symm ▸ hz).eq
  have hφ_iter_fix : ∀ (m : ℕ) {z : X}, z ∈ (A : Set X) → (⇑φ)^[m] z = z := by
    intro m z hz
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, hφ_fix z hz]
  have hφ_iter_I : ∀ (m : ℕ) (j : ι) {z : X}, z ∈ I j → (⇑φ)^[m] z ∈ I j := by
    intro m j z hz
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [iterate_succ_apply', ← hφI j]
      exact mem_image_of_mem _ ih
  have hK_comp : IsCompact (D ∪ ⋃ k : ℕ, (ifsPointOrbit hW x k : Set X)) :=
    isCompact_union_ifsPointOrbit_range hW hD hAD hx_tend
  rw [mem_pointwiseBasin_iff_of_nonempty hF,
    tendsto_iff_isKuratowskiLimit_of_subset_isCompact hK_comp
      (ifsPointOrbit_insert_subset_compact_hull hW hφD hWD x),
    isKuratowskiLimit_iff_subset]
  refine ⟨?_, ?_⟩
  · have hLi_W : TopologicalSpace.seqSetLiminf (fun n ↦ (ifsPointOrbit hW x n : Set X)) =
        (A : Set X) := (isKuratowskiLimit_iff.mp (isKuratowskiLimit_of_tendsto hx_tend)).1
    rw [← hLi_W]
    exact (seqSetLiminf_and_seqSetLimsup_mono_of_subset fun n ↦ by
      simp only [coe_ifsPointOrbit]
      exact ifsSetOp_iterate_mono_family (Finset.subset_insert φ W) n {x}).1
  · intro y hy
    by_contra hyA
    by_cases hyD : y ∈ D
    · obtain ⟨i, hyI⟩ := mem_iUnion.mp (hDA_cov ⟨hyD, hyA⟩)
      obtain ⟨V, hV_open, hAV, hV_cl⟩ := A.isCompact.exists_isOpen_closure_subset
        (isClosed_singleton.isOpen_compl.mem_nhdsSet.mpr (subset_compl_singleton_iff.mpr hyA))
      let U : Set X := (closure V)ᶜ ∩ I i
      have hU_open : IsOpen U := isClosed_closure.isOpen_compl.inter (hI_open i)
      have hyU : y ∈ U := ⟨fun hyc ↦ hV_cl hyc rfl, hyI⟩
      have hUV_disj : Disjoint U V :=
        disjoint_compl_left.mono inter_subset_left subset_closure
      have hfreqU : ∃ᶠ n in atTop, (U ∩ (ifsPointOrbit hF x n : Set X)).Nonempty :=
        (TopologicalSpace.mem_seqSetLimsup_iff_isOpen.mp hy) U hU_open hyU
      have hev_V_W : ∀ᶠ n in atTop, (ifsPointOrbit hW x n : Set X) ⊆ V :=
        (tendsto_nonemptyCompacts_iff.mp hx_tend).1 V hV_open hAV
      let WI : Set C(X, X) := {w ∈ ifsWordFamily W | ((w '' D) ∩ I i).Nonempty}
      have hWI_fin' : WI.Finite := hWI_fin i
      have hex_step : ∀ n : ℕ, (U ∩ (ifsPointOrbit hF x n : Set X)).Nonempty →
          (ifsPointOrbit hW x n : Set X) ⊆ V →
          ∃ (k s : ℕ) (w v : C(X, X)), k + s < n ∧ w ∈ ifsComposePow W k ∧
            v ∈ ifsComposePow W s ∧ w ∈ WI ∧
            w ((⇑φ)^[n - k - s] (v x)) ∈ U := by
        intro n ⟨z, hzU, hzF⟩ hWV
        rw [mem_ifsPointOrbit_iff_exists_mem_ifsComposePow] at hzF
        obtain ⟨f, hfF, rfl⟩ := hzF
        rcases exists_commuting_normal_form_of_mem_ifsComposePow_insert hφD hWD hcomm hfF hxD with
          hfW | ⟨k, s, w, v, hks, hw, hv, hf_eq⟩
        · have hfV : f x ∈ V := hWV
            ((mem_ifsPointOrbit_iff_exists_mem_ifsComposePow hW x (f x) n).mpr ⟨f, hfW, rfl⟩)
          exact absurd hfV (hUV_disj.notMem_of_mem_left hzU)
        · rw [hf_eq] at hzU
          have hφ_in_D : (⇑φ)^[n - k - s] (v x) ∈ D := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k - s ≠ 0)
            rw [hm, iterate_succ_apply']
            exact hφD _
          exact ⟨k, s, w, v, hks, hw, hv, ⟨mem_ifsWordFamily_iff.mpr ⟨k, hw⟩,
            ⟨w ((⇑φ)^[n - k - s] (v x)), mem_image_of_mem w hφ_in_D, hzU.2⟩⟩, hzU⟩
      have hfreq_step : ∃ᶠ n in atTop,
          ∃ (k s : ℕ) (w v : C(X, X)), k + s < n ∧ w ∈ ifsComposePow W k ∧
            v ∈ ifsComposePow W s ∧ w ∈ WI ∧
            w ((⇑φ)^[n - k - s] (v x)) ∈ U :=
        (hfreqU.and_eventually hev_V_W).mono fun n ⟨h1', h2'⟩ ↦ hex_step n h1' h2'
      have hex_w0 : ∃ w₀ ∈ WI, ∃ᶠ n in atTop,
          ∃ (k s : ℕ) (v : C(X, X)), k + s < n ∧ w₀ ∈ ifsComposePow W k ∧
            v ∈ ifsComposePow W s ∧ w₀ ((⇑φ)^[n - k - s] (v x)) ∈ U := by
        by_contra hall
        push Not at hall
        have hev_none : ∀ᶠ n in atTop,
            ∀ w₀ ∈ WI, ¬ ∃ (k s : ℕ) (v : C(X, X)), k + s < n ∧ w₀ ∈ ifsComposePow W k ∧
              v ∈ ifsComposePow W s ∧ w₀ ((⇑φ)^[n - k - s] (v x)) ∈ U :=
          hWI_fin'.eventually_all.mpr fun w₀ hw₀ ↦
            (hall w₀ hw₀).mono fun _ h ⟨k, s, v, h1', h2', h3', h4'⟩ ↦ h k s v h1' h2' h3' h4'
        exact (hfreq_step.and_eventually hev_none).exists.elim fun _
          ⟨⟨k, s, w, v, hks, hw, hv, hwWI, hU⟩, hno⟩ ↦ hno w hwWI ⟨k, s, v, hks, hw, hv, hU⟩
      obtain ⟨w₀, hw₀_WI, hfreq_w0⟩ := hex_w0
      have h_inner_WI : ∀ {k s : ℕ} {v : C(X, X)} {m : ℕ},
          w₀ ∈ ifsComposePow W k → v ∈ ifsComposePow W s →
          w₀ ((⇑φ)^[m] (v x)) ∈ U → w₀.comp v ∈ WI := by
        intro k s v m hw₀_k hv hU'
        have hvx_D : v x ∈ D := mapsTo_of_mem_ifsComposePow hWD hv x hxD
        have hwvx_D : w₀ (v x) ∈ D := mapsTo_of_mem_ifsComposePow hWD hw₀_k (v x) hvx_D
        have hcomm_iter : w₀ ((⇑φ)^[m] (v x)) = (⇑φ)^[m] (w₀ (v x)) :=
          (commute_iterate_of_mem_ifsComposePow hφD hWD hcomm hw₀_k m (v x) hvx_D).symm
        rw [hcomm_iter] at hU'
        have hwvx_I : w₀ (v x) ∈ I i := by
          by_contra hnotI
          by_cases hwvx_A : w₀ (v x) ∈ (A : Set X)
          · rw [hφ_iter_fix m hwvx_A] at hU'
            exact hUV_disj.notMem_of_mem_left hU' (hAV hwvx_A)
          · obtain ⟨j, hj⟩ := mem_iUnion.mp (hDA_cov ⟨hwvx_D, hwvx_A⟩)
            have hji : j ≠ i := fun h ↦ hnotI (h ▸ hj)
            exact (hI_disj hji).notMem_of_mem_left (hφ_iter_I m j hj) hU'.2
        exact ⟨comp_mem_ifsWordFamily (mem_ifsWordFamily_iff.mpr ⟨k, hw₀_k⟩)
          (mem_ifsWordFamily_iff.mpr ⟨s, hv⟩),
          ⟨(w₀.comp v) x, mem_image_of_mem (w₀.comp v) hxD, hwvx_I⟩⟩
      have hex_u0 : ∃ u₀ ∈ WI, ∃ᶠ n in atTop,
          ∃ (k s : ℕ) (v : C(X, X)), k + s < n ∧ w₀ ∈ ifsComposePow W k ∧
            v ∈ ifsComposePow W s ∧ w₀.comp v = u₀ ∧
            w₀ ((⇑φ)^[n - k - s] (v x)) ∈ U := by
        by_contra hall
        push Not at hall
        have hev_none : ∀ᶠ n in atTop,
            ∀ u₀ ∈ WI, ¬ ∃ (k s : ℕ) (v : C(X, X)), k + s < n ∧ w₀ ∈ ifsComposePow W k ∧
              v ∈ ifsComposePow W s ∧ w₀.comp v = u₀ ∧
              w₀ ((⇑φ)^[n - k - s] (v x)) ∈ U :=
          hWI_fin'.eventually_all.mpr fun u₀ hu₀ ↦
            (hall u₀ hu₀).mono fun _ h ⟨k, s, v, h1', h2', h3', h4', h5'⟩ ↦
              h k s v h1' h2' h3' h4' h5'
        exact (hfreq_w0.and_eventually hev_none).exists.elim fun _
          ⟨⟨k, s, v, hks, hw₀_k, hv, hU'⟩, hno⟩ ↦
            hno (w₀.comp v) (h_inner_WI hw₀_k hv hU') ⟨k, s, v, hks, hw₀_k, hv, rfl, hU'⟩
      obtain ⟨u₀, _, hfreq_u0⟩ := hex_u0
      have hfreq_bounded_m : ∃ M : ℕ, ∃ᶠ n in atTop,
          ∃ (k s : ℕ) (v : C(X, X)), k + s < n ∧ n - k - s ≤ M ∧ w₀ ∈ ifsComposePow W k ∧
            v ∈ ifsComposePow W s ∧ w₀ ((⇑φ)^[n - k - s] (v x)) ∈ U := by
        by_contra h_unb
        push Not at h_unb
        have h_all_m : ∀ M : ℕ, ∃ m ≥ M, (⇑φ)^[m] (u₀ x) ∈ U := by
          intro M
          have hev_M : ∀ᶠ n in atTop, ∀ (k s : ℕ) (v : C(X, X)),
              k + s < n → n - k - s ≤ M → w₀ ∈ ifsComposePow W k →
              v ∈ ifsComposePow W s → w₀ ((⇑φ)^[n - k - s] (v x)) ∉ U := by
            simpa using h_unb M
          obtain ⟨n, ⟨k, s, v, hks, hw₀_k, hv, hcomp, hU'⟩, hnot⟩ :=
            (hfreq_u0.and_eventually hev_M).exists
          have hm_gt : ¬ (n - k - s ≤ M) := fun hle ↦ hnot k s v hks hle hw₀_k hv hU'
          have hvx_D : v x ∈ D := mapsTo_of_mem_ifsComposePow hWD hv x hxD
          have hcomm_iter : w₀ ((⇑φ)^[n - k - s] (v x)) = (⇑φ)^[n - k - s] (u₀ x) := by
            rw [← hcomp]
            exact (commute_iterate_of_mem_ifsComposePow hφD hWD hcomm hw₀_k (n - k - s)
              (v x) hvx_D).symm
          exact ⟨n - k - s, by omega, hcomm_iter ▸ hU'⟩
        obtain ⟨g, hg_fix, hg_tend⟩ := halr.isAttractingMap.2 (u₀ x)
        have hgV : g ∈ V := hAV (hfix ▸ hg_fix)
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hg_tend.eventually (hV_open.mem_nhds hgV))
        obtain ⟨m, hm, hmU⟩ := h_all_m M₀
        exact hUV_disj.notMem_of_mem_left hmU (hM₀ m hm)
      obtain ⟨M, hfreq_M⟩ := hfreq_bounded_m
      by_cases hw₀_all_A : ∀ d ∈ D, w₀ d ∈ (A : Set X)
      · obtain ⟨n, k, s, v, hks, _, _, _, hU'⟩ := hfreq_M.exists
        have hm_in_D : (⇑φ)^[n - k - s] (v x) ∈ D := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k - s ≠ 0)
          rw [hm, iterate_succ_apply']
          exact hφD _
        exact hUV_disj.notMem_of_mem_left hU' (hAV (hw₀_all_A _ hm_in_D))
      · push Not at hw₀_all_A
        obtain ⟨d₀, hd₀D, hd₀_notA⟩ := hw₀_all_A
        have hd₀_tend : Tendsto (ifsPointOrbit hW d₀) atTop (𝓝 A) :=
          (mem_pointwiseBasin_iff_of_nonempty hW).mp (h1.2.2 hd₀D)
        have hk_bdd : ∃ K_max : ℕ, ∀ k : ℕ, w₀ ∈ ifsComposePow W k → k ≤ K_max := by
          by_contra h_unb_k
          push Not at h_unb_k
          have hfreq_d₀ : ∃ᶠ k in atTop, w₀ d₀ ∈ (ifsPointOrbit hW d₀ k : Set X) := by
            rw [Filter.frequently_atTop]
            intro N
            obtain ⟨k, hk_mem, hk_gt⟩ := h_unb_k N
            refine ⟨k, by omega, ?_⟩
            exact (mem_ifsPointOrbit_iff_exists_mem_ifsComposePow hW d₀ (w₀ d₀) k).mpr
              ⟨w₀, hk_mem, rfl⟩
          have hLs := (isKuratowskiLimit_iff.mp (isKuratowskiLimit_of_tendsto hd₀_tend)).2
          rw [← hLs, TopologicalSpace.mem_seqSetLimsup_iff_isOpen] at hd₀_notA
          push Not at hd₀_notA
          obtain ⟨W₀, hW₀, hd₀W₀, hev_disj⟩ := hd₀_notA
          exact (hfreq_d₀.and_eventually hev_disj).exists.elim fun _ ⟨hmem, hdisj⟩ ↦
            Set.eq_empty_iff_forall_notMem.mp hdisj (w₀ d₀) ⟨hd₀W₀, hmem⟩
        obtain ⟨K_max, hK_max⟩ := hk_bdd
        have h_open_r : ∀ r ∈ Finset.Icc 1 M,
            ∃ V_r : Set X, IsOpen V_r ∧ (A : Set X) ⊆ V_r ∧
              ∀ z ∈ V_r, w₀ ((⇑φ)^[r] z) ∈ V := by
          intro r _
          have hcont : Continuous fun z : X ↦ w₀ ((⇑φ)^[r] z) :=
            w₀.continuous.comp (φ.continuous.iterate r)
          refine ⟨(fun z : X ↦ w₀ ((⇑φ)^[r] z)) ⁻¹' V, hV_open.preimage hcont, ?_, fun _ hz ↦ hz⟩
          intro a ha
          simp only [mem_preimage]
          rw [hφ_iter_fix r ha]
          obtain ⟨K₀, hw₀_K₀⟩ := mem_ifsWordFamily_iff.mp hw₀_WI.1
          exact hAV (hwA_sub hw₀_K₀ a ha)
        choose V_r hVr_open hAVr hVr_map using fun r (hr : r ∈ Finset.Icc 1 M) ↦ h_open_r r hr
        let V' : Set X := ⋂ r : ↥(Finset.Icc 1 M), V_r r.1 r.2
        have hV'_open : IsOpen V' := isOpen_iInter_of_finite fun r ↦ hVr_open r.1 r.2
        have hAV' : (A : Set X) ⊆ V' := subset_iInter fun r ↦ hAVr r.1 r.2
        obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
          ((tendsto_nonemptyCompacts_iff.mp hx_tend).1 V' hV'_open hAV')
        have hev_large : ∀ᶠ n in atTop, K_max + M + s₀ ≤ n :=
          eventually_atTop.mpr ⟨K_max + M + s₀, fun _ hn ↦ hn⟩
        obtain ⟨n, ⟨k, s, v, hks, hm_le, hw₀_k, hv, hU'⟩, hn_large⟩ :=
          (hfreq_M.and_eventually hev_large).exists
        have hk_le : k ≤ K_max := hK_max k hw₀_k
        have hs_ge : s₀ ≤ s := by omega
        have hvx_V' : v x ∈ V' := hs₀ s hs_ge
          ((mem_ifsPointOrbit_iff_exists_mem_ifsComposePow hW x (v x) s).mpr ⟨v, hv, rfl⟩)
        have hr_mem : n - k - s ∈ Finset.Icc 1 M :=
          Finset.mem_Icc.mpr ⟨by omega, hm_le⟩
        have hvx_Vr : v x ∈ V_r (n - k - s) hr_mem :=
          mem_iInter.mp hvx_V' ⟨n - k - s, hr_mem⟩
        exact hUV_disj.notMem_of_mem_left hU' (hVr_map (n - k - s) hr_mem (v x) hvx_Vr)
    · obtain ⟨V, hV_open, hDV, hV_cl⟩ := hD.exists_isOpen_closure_subset
        (isClosed_singleton.isOpen_compl.mem_nhdsSet.mpr (subset_compl_singleton_iff.mpr hyD))
      let U : Set X := (closure V)ᶜ
      have hU_open : IsOpen U := isClosed_closure.isOpen_compl
      have hyU : y ∈ U := fun hyc ↦ hV_cl hyc rfl
      have hUV_disj : Disjoint U V := disjoint_compl_left.mono_right subset_closure
      have hev_V : ∀ᶠ n in atTop, (ifsPointOrbit hF x n : Set X) ⊆ V := by
        have hev_W := (tendsto_nonemptyCompacts_iff.mp hx_tend).1 V hV_open (hAD.trans hDV)
        refine hev_W.mono fun n hn ↦ ?_
        exact (ifsPointOrbit_insert_subset_union_D hW hφD hWD x n).trans (union_subset hn hDV)
      have hfreqU : ∃ᶠ n in atTop, (U ∩ (ifsPointOrbit hF x n : Set X)).Nonempty :=
        (TopologicalSpace.mem_seqSetLimsup_iff_isOpen.mp hy) U hU_open hyU
      exact (hfreqU.and_eventually hev_V).exists.elim fun _ ⟨⟨z, hzU, hzF⟩, hsub⟩ ↦
        hUV_disj.notMem_of_mem_left hzU (hsub hzF)

/-- **Theorem 5.1 (`\label{thm_cantor}`, domain interior form)**: under hypotheses (1)–(3) on a
regular Hausdorff space `X`, if `(A : Set X) ⊆ interior D` (in particular when `D = Set.univ`),
then `A` is a pointwise attractor of `(X, insert φ W)` with `D ⊆ pointwiseBasin (insert φ W) A`,
and `A` is NOT a strict attractor of `(X, insert φ W)`. -/
theorem commuting_alr_attractor_on_domain [T2Space X] [RegularSpace X]
    {W : Finset C(X, X)} (hW : W.Nonempty) {A : NonemptyCompacts X}
    {D : Set X} (hD : IsCompact D) (hAD_int : (A : Set X) ⊆ interior D)
    (h1 : (A : Set X) ⊆ ifsSetOp W D ∧ ifsSetOp W D ⊆ D ∧ D ⊆ pointwiseBasin W A)
    {ι : Type*} {I : ι → Set X}
    (hI_open : ∀ i, IsOpen (I i)) (hI_disj : Pairwise (Disjoint on I))
    (hDA_cov : D \ (A : Set X) ⊆ ⋃ i, I i)
    (hWI_fin : ∀ i, {w ∈ ifsWordFamily W | ((w '' D) ∩ I i).Nonempty}.Finite)
    {φ : C(X, X)} (halr : IsALRMap (⇑φ)) (hfix : fixedPoints (⇑φ) = (A : Set X))
    (hφD : ∀ z : X, φ z ∈ D) (hφI : ∀ i, (⇑φ) '' I i = I i)
    (hcomm : ∀ z ∈ D, ∀ w ∈ W, φ (w z) = w (φ z)) :
    D ⊆ pointwiseBasin (insert φ W) A ∧
      IsPointwiseAttractor (insert φ W) A ∧ ¬ IsStrictAttractor (insert φ W) A := by
  have hsub := subset_pointwiseBasin_insert_of_commuting_alr hW hD h1 hI_open hI_disj
    hDA_cov hWI_fin halr hfix hφD hφI hcomm
  refine ⟨hsub, ?_, ?_⟩
  · rw [isPointwiseAttractor_iff]
    exact hAD_int.trans (interior_mono hsub)
  · exact not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_insert_self φ W)
      hfix.symm halr.hasLocalRepellor

/-- **Theorem 5.1 (`\label{thm_cantor}`, global basin when `W(X) ⊆ D`)**: if in addition every
`w ∈ W` maps `X` into `D`, then `pointwiseBasin (insert φ W) A = Set.univ`, so `A` is a pointwise
attractor with global basin and NOT a strict attractor of `(X, insert φ W)`. -/
theorem commuting_alr_attractor_of_mapsTo_domain [T2Space X] [RegularSpace X]
    {W : Finset C(X, X)} (hW : W.Nonempty) {A : NonemptyCompacts X}
    {D : Set X} (hD : IsCompact D) (hWX : ∀ w ∈ W, ∀ x : X, w x ∈ D)
    (h1 : (A : Set X) ⊆ ifsSetOp W D ∧ ifsSetOp W D ⊆ D ∧ D ⊆ pointwiseBasin W A)
    {ι : Type*} {I : ι → Set X}
    (hI_open : ∀ i, IsOpen (I i)) (hI_disj : Pairwise (Disjoint on I))
    (hDA_cov : D \ (A : Set X) ⊆ ⋃ i, I i)
    (hWI_fin : ∀ i, {w ∈ ifsWordFamily W | ((w '' D) ∩ I i).Nonempty}.Finite)
    {φ : C(X, X)} (halr : IsALRMap (⇑φ)) (hfix : fixedPoints (⇑φ) = (A : Set X))
    (hφD : ∀ z : X, φ z ∈ D) (hφI : ∀ i, (⇑φ) '' I i = I i)
    (hcomm : ∀ z ∈ D, ∀ w ∈ W, φ (w z) = w (φ z)) :
    pointwiseBasin (insert φ W) A = Set.univ ∧
      IsPointwiseAttractor (insert φ W) A ∧ ¬ IsStrictAttractor (insert φ W) A := by
  classical
  have hsub := subset_pointwiseBasin_insert_of_commuting_alr hW hD h1 hI_open hI_disj
    hDA_cov hWI_fin halr hfix hφD hφI hcomm
  have hF : (insert φ W).Nonempty := Finset.insert_nonempty φ W
  have hbasin : pointwiseBasin (insert φ W) A = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [mem_pointwiseBasin_iff_of_nonempty hF, ← tendsto_add_atTop_iff_nat 1]
    have hfin : (ifsPointOrbit hF x 1 : Set X).Finite := finite_coe_ifsPointOrbit hF x 1
    let t : Finset X := hfin.toFinset
    have ht : t.Nonempty := hfin.toFinset_nonempty.mpr (ifsPointOrbit hF x 1).nonempty
    have horb_eq : ifsPointOrbit hF x 1 = t.sup' ht (fun z ↦ ({z} : NonemptyCompacts X)) := by
      apply NonemptyCompacts.ext; rw [coe_finset_sup']; ext z; simp [t, eq_comm]
    have hstep : ∀ n : ℕ, ifsPointOrbit hF x (n + 1) =
        t.sup' ht (fun z ↦ ifsPointOrbit hF z n) := fun n ↦ by
      rw [ifsPointOrbit_def, Function.iterate_add_apply, ← ifsPointOrbit_def hF x 1,
        horb_eq, ifsOp_iterate_finset_sup']
      simp only [ifsPointOrbit_def]
    simp_rw [hstep]
    have hsup_tend := tendsto_finset_sup' ht fun z hz ↦ by
      have hz1 : z ∈ (ifsPointOrbit hF x 1 : Set X) := hfin.mem_toFinset.mp hz
      rw [coe_ifsPointOrbit, iterate_one, ifsSetOp_insert] at hz1
      have hzD : z ∈ D := by
        rcases hz1 with ⟨_, _, rfl⟩ | hzW
        · exact hφD _
        · rw [mem_ifsSetOp_iff] at hzW
          obtain ⟨w, hw, _, _, rfl⟩ := hzW
          exact hWX w hw _
      exact (mem_pointwiseBasin_iff_of_nonempty hF).mp (hsub hzD)
    simpa only [Finset.sup'_const ht A] using hsup_tend
  exact ⟨hbasin, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin,
    not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_insert_self φ W)
      hfix.symm halr.hasLocalRepellor⟩

end CommutingTheorem

/-! ### Part 3: Simplified Retracted Hole Map $\varphi = \varphi_0 \circ r_0$ (Remark 5.4) -/

section RetractedHoleRemark

variable {X : Type*} [TopologicalSpace X]

/-- Continuous self-map $\varphi = \varphi_0 \circ r_0$ on `X` induced by a continuous retraction
`r₀` onto `closure I₀` and a continuous self-map `φ₀` of `↥(closure I₀)`. -/
@[expose] def retractedHoleMap {I₀ : Set X} (r₀ : C(X, X)) (hr₀ : ∀ x : X, r₀ x ∈ closure I₀)
    (φ₀ : C(↥(closure I₀), ↥(closure I₀))) : C(X, X) where
  toFun x := (φ₀ ⟨r₀ x, hr₀ x⟩ : X)
  continuous_toFun :=
    continuous_subtype_val.comp (φ₀.continuous.comp (r₀.continuous.subtype_mk hr₀))

@[simp] lemma retractedHoleMap_apply {I₀ : Set X} (r₀ : C(X, X))
    (hr₀ : ∀ x : X, r₀ x ∈ closure I₀)
    (φ₀ : C(↥(closure I₀), ↥(closure I₀))) (x : X) :
    retractedHoleMap r₀ hr₀ φ₀ x = (φ₀ ⟨r₀ x, hr₀ x⟩ : X) := rfl

private lemma orbit_insert_retractedHole_decomp [DecidableEq C(X, X)]
    {W : Finset C(X, X)} (hW : W.Nonempty)
    {A : NonemptyCompacts X} (hWA : ifsSetOp W (A : Set X) ⊆ (A : Set X))
    {I₀ : Set X} (hI₀_disj : Disjoint I₀ (A : Set X)) (hfr_sub : frontier I₀ ⊆ (A : Set X))
    {r₀ : C(X, X)} (hr₀ : IsContinuousRetractionOnto r₀ (closure I₀))
    (hr₀_compl : ∀ x ∉ I₀, r₀ x ∈ frontier I₀)
    {φ₀ : C(↥(closure I₀), ↥(closure I₀))}
    (hfix₀ : ∀ z : ↥(closure I₀), (z : X) ∈ frontier I₀ → φ₀ z = z)
    (hW_miss : ∀ w ∈ W, ∀ x : X, w x ∉ I₀) (x : X) (n : ℕ) :
    ∀ y ∈ (ifsPointOrbit (Finset.insert_nonempty (retractedHoleMap r₀ hr₀.1 φ₀) W) x n : Set X),
      y ∈ (ifsPointOrbit hW x n : Set X) ∨ y ∈ (A : Set X) ∨
        ∃ (k m : ℕ) (w : C(X, X)), k + m + 1 = n ∧ w ∈ ifsComposePow W k ∧
          y = w ((⇑(retractedHoleMap r₀ hr₀.1 φ₀))^[m + 1] x) := by
  let φ := retractedHoleMap r₀ hr₀.1 φ₀
  have hφ_of_not_I₀ : ∀ z ∉ I₀, φ z ∈ (A : Set X) := fun z hz ↦ by
    have hfr : r₀ z ∈ frontier I₀ := hr₀_compl z hz
    have hfix_z : φ₀ ⟨r₀ z, hr₀.1 z⟩ = ⟨r₀ z, hr₀.1 z⟩ := hfix₀ _ hfr
    rw [retractedHoleMap_apply, hfix_z]
    exact hfr_sub hfr
  induction n with
  | zero =>
    intro y hy
    left
    simpa using hy
  | succ n ih =>
    rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_insert]
    rintro y (⟨z, hz, rfl⟩ | hyW)
    · rcases ih z (by rw [coe_ifsPointOrbit]; exact hz) with hzW | hzA | ⟨k, m, w, hkm, hw, rfl⟩
      · cases n with
        | zero =>
          rw [coe_ifsPointOrbit, iterate_zero, id_eq, mem_singleton_iff] at hzW
          subst hzW
          right; right
          exact ⟨0, 0, ContinuousMap.id X, rfl, by simp, rfl⟩
        | succ n =>
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hzW
          obtain ⟨u, huW, _, _, rfl⟩ := hzW
          right; left
          exact hφ_of_not_I₀ _ (hW_miss u huW _)
      · right; left
        exact hφ_of_not_I₀ z (hI₀_disj.notMem_of_mem_right hzA)
      · cases k with
        | zero =>
          rw [ifsComposePow_zero, Finset.mem_singleton] at hw
          subst hw
          right; right
          refine ⟨0, m + 1, ContinuousMap.id X, by omega, by simp, ?_⟩
          simp only [ContinuousMap.coe_id, id_eq]
          exact (iterate_succ_apply' (⇑φ) (m + 1) x).symm
        | succ k =>
          obtain ⟨u, huW, g, _, rfl⟩ := mem_ifsComposePow_succ_left_iff.mp hw
          right; left
          exact hφ_of_not_I₀ _ (hW_miss u huW _)
    · rw [mem_ifsSetOp_iff] at hyW
      obtain ⟨u, huW, z, hz, rfl⟩ := hyW
      rcases ih z (by rw [coe_ifsPointOrbit]; exact hz) with hzW | hzA | ⟨k, m, w, hkm, hw, rfl⟩
      · left
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ]
        exact mem_ifsSetOp_iff.mpr ⟨u, huW, z, by rw [← coe_ifsPointOrbit]; exact hzW, rfl⟩
      · right; left
        exact hWA (mem_ifsSetOp_iff.mpr ⟨u, huW, z, hzA, rfl⟩)
      · right; right
        refine ⟨k + 1, m, u.comp w, by omega,
          mem_ifsComposePow_succ_left_iff.mpr ⟨u, huW, w, hw, rfl⟩, rfl⟩

/-- **Remark 5.4 ($\varphi = \varphi_0 \circ r_0$)**: if `A` is a global strict attractor of
`(X, W)`, `I₀ ⊆ X \ A` is a nonempty open set with compact closure, `r₀ : C(X, X)` is a
retraction onto `closure I₀` sending `I₀ᶜ` into `frontier I₀ ⊆ A`, `φ₀` is an ALR-map on
`closure I₀` fixing `frontier I₀`, and every `w ∈ W` maps `X` outside `I₀`, then adding
`φ = φ₀ ∘ r₀` directly to the unmodified IFS `W` makes `A` a pointwise, non-strict attractor
with global basin `Set.univ`. -/
theorem retracted_hole_alr_attractor [T2Space X] [DecidableEq C(X, X)]
    {W : Finset C(X, X)} (hW : W.Nonempty) {A : NonemptyCompacts X}
    (hW_strict : ∀ S : NonemptyCompacts X, Tendsto (fun n ↦ (ifsOp hW)^[n] S) atTop (𝓝 A))
    (hWA : ifsSetOp W (A : Set X) = (A : Set X))
    {I₀ : Set X} (hI₀_open : IsOpen I₀) (hI₀_ne : I₀.Nonempty) (hI₀_cl : IsCompact (closure I₀))
    (hI₀_disj : Disjoint I₀ (A : Set X)) (hfr_sub : frontier I₀ ⊆ (A : Set X))
    {r₀ : C(X, X)} (hr₀ : IsContinuousRetractionOnto r₀ (closure I₀))
    (hr₀_compl : ∀ x ∉ I₀, r₀ x ∈ frontier I₀)
    {φ₀ : C(↥(closure I₀), ↥(closure I₀))} (halr₀ : IsALRMap (⇑φ₀))
    (hfix₀ : fixedPoints (⇑φ₀) = {z : ↥(closure I₀) | (z : X) ∈ frontier I₀})
    (hW_miss : ∀ w ∈ W, ∀ x : X, w x ∉ I₀) :
    let φ := retractedHoleMap r₀ hr₀.1 φ₀
    pointwiseBasin (insert φ W) A = Set.univ ∧
      IsPointwiseAttractor (insert φ W) A ∧ ¬ IsStrictAttractor (insert φ W) A := by
  classical
  intro φ
  have hF : (insert φ W).Nonempty := Finset.insert_nonempty φ W
  have hfix₀_mem : ∀ z : ↥(closure I₀), (z : X) ∈ frontier I₀ → φ₀ z = z := by
    intro z hz
    have hmem : z ∈ fixedPoints (⇑φ₀) := hfix₀.symm ▸ hz
    exact hmem.eq
  have h_nonstrict : ¬ IsStrictAttractor (insert φ W) A := by
    obtain ⟨a₀, u₀, hu₀⟩ := halr₀.hasLocalRepellor
    have ha₀_fr : (a₀ : X) ∈ frontier I₀ := by
      have : a₀ ∈ fixedPoints (⇑φ₀) := hu₀.1
      rwa [hfix₀] at this
    have hu₀_not_fr : (u₀ 0 : X) ∉ frontier I₀ := by
      intro hmem
      exact hu₀.2.2.1 (hfix₀.symm ▸ hmem)
    have hu₀_I₀ : (u₀ 0 : X) ∈ I₀ := by
      have hmem : (u₀ 0 : X) ∈ closure I₀ \ frontier I₀ := ⟨(u₀ 0).2, hu₀_not_fr⟩
      rw [frontier, Set.sdiff_sdiff_cancel_left (interior_subset.trans subset_closure),
        hI₀_open.interior_eq] at hmem
      exact hmem
    have hφ_step : ∀ z : ↥(closure I₀), φ (z : X) = (φ₀ z : X) := fun z ↦ by
      rw [retractedHoleMap_apply]
      have hr_eq : (⟨r₀ (z : X), hr₀.1 (z : X)⟩ : ↥(closure I₀)) = z :=
        Subtype.ext (hr₀.2 (z : X) z.2)
      rw [hr_eq]
    have hwit : IsWitnessingSeq (⇑φ) (a₀ : X) (fun n ↦ (u₀ n : X)) := by
      refine ⟨?_, (continuous_subtype_val.tendsto a₀).comp hu₀.2.1, ?_, fun n ↦ ?_⟩
      · change φ (a₀ : X) = (a₀ : X)
        rw [hφ_step a₀, hfix₀_mem a₀ ha₀_fr]
      · intro hfix_u
        have h1 : φ (u₀ 0 : X) = (u₀ 0 : X) := hfix_u.eq
        rw [hφ_step (u₀ 0)] at h1
        exact hu₀.2.2.1 (Subtype.ext h1)
      · dsimp only
        rw [hφ_step (u₀ (n + 1)), hu₀.2.2.2 n]
    exact not_isStrictAttractor_of_isLocalRepellor (Finset.mem_insert_self φ W)
      (hfr_sub ha₀_fr) hwit (hI₀_disj.notMem_of_mem_left hu₀_I₀)
  let K_cl : NonemptyCompacts X := ⟨⟨closure I₀, hI₀_cl⟩, hI₀_ne.closure⟩
  have hbasin : pointwiseBasin (insert φ W) A = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [mem_pointwiseBasin_iff_of_nonempty hF, tendsto_nonemptyCompacts_iff]
    refine ⟨fun V hV hAV ↦ ?_, fun U hU hAU ↦ ?_⟩
    · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((tendsto_nonemptyCompacts_iff.mp (hW_strict {x})).1 V hV hAV)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        ((tendsto_nonemptyCompacts_iff.mp (hW_strict K_cl)).1 V hV hAV)
      obtain ⟨g₀, hg₀_fix, hg₀_tend⟩ := halr₀.isAttractingMap.2 ⟨r₀ x, hr₀.1 x⟩
      have hg₀_A : (g₀ : X) ∈ (A : Set X) := by
        have : g₀ ∈ fixedPoints (⇑φ₀) := hg₀_fix
        rw [hfix₀] at this
        exact hfr_sub this
      have hφ_tend : Tendsto (fun m ↦ (⇑φ)^[m + 1] x) atTop (𝓝 (g₀ : X)) := by
        have h_iter_x : ∀ m : ℕ, (⇑φ)^[m + 1] x = ((⇑φ₀)^[m + 1] ⟨r₀ x, hr₀.1 x⟩ : X) := by
          intro m
          induction m with
          | zero => dsimp [φ]
          | succ m ih =>
            rw [iterate_succ_apply', ih, iterate_succ_apply', retractedHoleMap_apply]
            have hr_eq : (⟨r₀ (φ₀ ((⇑φ₀)^[m] ⟨r₀ x, hr₀.1 x⟩) : X),
                hr₀.1 (φ₀ ((⇑φ₀)^[m] ⟨r₀ x, hr₀.1 x⟩) : X)⟩ : ↥(closure I₀)) =
                φ₀ ((⇑φ₀)^[m] ⟨r₀ x, hr₀.1 x⟩) :=
              Subtype.ext (hr₀.2 _ (φ₀ ((⇑φ₀)^[m] ⟨r₀ x, hr₀.1 x⟩)).2)
            rw [hr_eq, ← iterate_succ_apply' (⇑φ₀) m, ← iterate_succ_apply' (⇑φ₀) (m + 1)]
        simp_rw [h_iter_x]
        exact (continuous_subtype_val.tendsto g₀).comp (hg₀_tend.comp (tendsto_add_atTop_nat 1))
      have hw_A : ∀ {k : ℕ} {w : C(X, X)}, w ∈ ifsComposePow W k →
          ∀ a ∈ (A : Set X), w a ∈ (A : Set X) :=
        fun hw a ha ↦ mapsTo_of_mem_ifsComposePow
          (fun w' hw' b hb ↦ hWA.subset (mem_ifsSetOp_iff.mpr ⟨w', hw', b, hb, rfl⟩)) hw a ha
      have h_pair_bdd : ∀ k < k₀, ∀ w ∈ ifsComposePow W k,
          ∃ M_w : ℕ, ∀ m ≥ M_w, w ((⇑φ)^[m + 1] x) ∈ V := by
        intro k _ w hw
        have hw_tend : Tendsto (fun m ↦ w ((⇑φ)^[m + 1] x)) atTop (𝓝 (w (g₀ : X))) :=
          (w.continuous.tendsto _).comp hφ_tend
        exact eventually_atTop.mp (hw_tend.eventually (hV.mem_nhds (hAV (hw_A hw _ hg₀_A))))
      choose M_w hM_w using fun (p : Σ k : Fin k₀, ↥(ifsComposePow W k)) ↦
        h_pair_bdd p.1.1 p.1.2 p.2.1 p.2.2
      let M_max : ℕ := Finset.univ.sup M_w
      refine eventually_atTop.mpr ⟨max N₁ (k₀ + M_max + 1), fun n hn y hy ↦ ?_⟩
      rcases orbit_insert_retractedHole_decomp hW hWA.subset hI₀_disj hfr_sub hr₀ hr₀_compl
        hfix₀_mem hW_miss x n y hy with hyW | hyA | ⟨k, m, w, hkm, hw, rfl⟩
      · rw [ifsPointOrbit_def] at hyW
        exact hN₁ n ((le_max_left _ _).trans hn) hyW
      · exact hAV hyA
      · by_cases hk : k < k₀
        · have hm_ge : M_w ⟨⟨k, hk⟩, ⟨w, hw⟩⟩ ≤ m := by
            have hle : M_w ⟨⟨k, hk⟩, ⟨w, hw⟩⟩ ≤ M_max := Finset.le_sup (Finset.mem_univ _)
            have hn2 : k₀ + M_max + 1 ≤ n := (le_max_right _ _).trans hn
            omega
          exact hM_w ⟨⟨k, hk⟩, ⟨w, hw⟩⟩ m hm_ge
        · have hk_ge : k₀ ≤ k := Nat.not_lt.mp hk
          have hφ_cl : (⇑φ)^[m + 1] x ∈ (K_cl : Set X) := by
            rw [iterate_succ_apply', retractedHoleMap_apply]
            exact (φ₀ _).2
          have hw_mem : w ((⇑φ)^[m + 1] x) ∈ ((ifsOp hW)^[k] K_cl : Set X) := by
            rw [coe_ifsOp_iterate, ← ifsSetOp_ifsComposePow]
            exact mem_ifsSetOp_iff.mpr ⟨w, hw, _, hφ_cl, rfl⟩
          exact hk₀ k hk_ge hw_mem
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_nonemptyCompacts_iff.mp (hW_strict {x})).2 U hU hAU)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨z, hzW, hzU⟩ := hN n hn
      refine ⟨z, ?_, hzU⟩
      rw [coe_ifsPointOrbit]
      rw [coe_ifsOp_iterate] at hzW
      exact ifsSetOp_iterate_mono_family (Finset.subset_insert φ W) n {x} hzW
  exact ⟨hbasin, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin, h_nonstrict⟩

end RetractedHoleRemark

end Papers.arxiv_2206_03244
