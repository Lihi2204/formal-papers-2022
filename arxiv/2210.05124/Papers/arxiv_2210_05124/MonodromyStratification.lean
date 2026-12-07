module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Papers.arxiv_2210_05124.CompatibleSheaf
public import Papers.arxiv_2210_05124.Monodromy

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Explicit 9-Stratum Manifold Stratification of `ℝ × ℝ` for Monodromy

Formalization of the 9-stratum `ManifoldStratification (𝓡 2) (ℝ × ℝ) 2` used in the running
compatible cellular sheaf example (Example 6.2, `theory.tex:752-791`) of Hickok
(`arXiv:2210.05124v2`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.monodromySkeleton`, `Papers.arxiv_2210_05124.monoOrigin`,
  `Papers.arxiv_2210_05124.monoA12`, `Papers.arxiv_2210_05124.monoA23`,
  `Papers.arxiv_2210_05124.monoA34`, `Papers.arxiv_2210_05124.monoA14`,
  `Papers.arxiv_2210_05124.monoQ1`, `Papers.arxiv_2210_05124.monoQ2`,
  `Papers.arxiv_2210_05124.monoQ3`, `Papers.arxiv_2210_05124.monoQ4`.
- `Papers.arxiv_2210_05124.monodromyStratification`,
  `Papers.arxiv_2210_05124.monodromyStratification_stratum_cases`,
  `Papers.arxiv_2210_05124.monodromyGraphCellComplex`,
  `Papers.arxiv_2210_05124.facePreorder_monodromyGraphCellComplex_eq`,
  `Papers.arxiv_2210_05124.simplexOrder_const_of_isMonodromyFiltration`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`, lines 752–791).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_05124

open CategoryTheory Set Topology
open scoped ContDiff Manifold

/-! ### 1. Explicit 9-Stratum Manifold Stratification of `ℝ × ℝ` -/

section MonodromyStratification

/-- Closed skeleton filtration `B^0 ⊆ B^1 ⊆ B^2 = ℝ × ℝ` of Example 6.2. -/
def monodromySkeleton : Fin 3 → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | 1 => {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  | 2 => Set.univ

@[simp] lemma monodromySkeleton_zero : monodromySkeleton 0 = {(0, 0)} := by rw [monodromySkeleton]
@[simp] lemma monodromySkeleton_one :
    monodromySkeleton 1 = {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by rw [monodromySkeleton]
@[simp] lemma monodromySkeleton_two : monodromySkeleton 2 = Set.univ := by rw [monodromySkeleton]

/-- The origin stratum `{(0, 0)} ⊆ ℝ × ℝ`. -/
def monoOrigin : Set (ℝ × ℝ) := {(0, 0)}
/-- Open positive `y`-axis stratum `A_{12} = {(0, y) | 0 < y}`. -/
def monoA12 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ 0 < p.2}
/-- Open negative `x`-axis stratum `A_{23} = {(x, 0) | x < 0}`. -/
def monoA23 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧ p.2 = 0}
/-- Open negative `y`-axis stratum `A_{34} = {(0, y) | y < 0}`. -/
def monoA34 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ p.2 < 0}
/-- Open positive `x`-axis stratum `A_{14} = {(x, 0) | 0 < x}`. -/
def monoA14 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}
/-- Open first-quadrant stratum `Q_1 = {(x, y) | 0 < x ∧ 0 < y}`. -/
def monoQ1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
/-- Open second-quadrant stratum `Q_2 = {(x, y) | x < 0 ∧ 0 < y}`. -/
def monoQ2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2}
/-- Open third-quadrant stratum `Q_3 = {(x, y) | x < 0 ∧ y < 0}`. -/
def monoQ3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0}
/-- Open fourth-quadrant stratum `Q_4 = {(x, y) | 0 < x ∧ y < 0}`. -/
def monoQ4 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0}

@[simp, grind =] lemma mem_monoOrigin_iff {p : ℝ × ℝ} : p ∈ monoOrigin ↔ p = (0, 0) := Iff.rfl
@[simp, grind =] lemma mem_monoA12_iff {p : ℝ × ℝ} : p ∈ monoA12 ↔ p.1 = 0 ∧ 0 < p.2 := Iff.rfl
@[simp, grind =] lemma mem_monoA23_iff {p : ℝ × ℝ} : p ∈ monoA23 ↔ p.1 < 0 ∧ p.2 = 0 := Iff.rfl
@[simp, grind =] lemma mem_monoA34_iff {p : ℝ × ℝ} : p ∈ monoA34 ↔ p.1 = 0 ∧ p.2 < 0 := Iff.rfl
@[simp, grind =] lemma mem_monoA14_iff {p : ℝ × ℝ} : p ∈ monoA14 ↔ 0 < p.1 ∧ p.2 = 0 := Iff.rfl
@[simp, grind =] lemma mem_monoQ1_iff {p : ℝ × ℝ} : p ∈ monoQ1 ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl
@[simp, grind =] lemma mem_monoQ2_iff {p : ℝ × ℝ} : p ∈ monoQ2 ↔ p.1 < 0 ∧ 0 < p.2 := Iff.rfl
@[simp, grind =] lemma mem_monoQ3_iff {p : ℝ × ℝ} : p ∈ monoQ3 ↔ p.1 < 0 ∧ p.2 < 0 := Iff.rfl
@[simp, grind =] lemma mem_monoQ4_iff {p : ℝ × ℝ} : p ∈ monoQ4 ↔ 0 < p.1 ∧ p.2 < 0 := Iff.rfl

private lemma monoOrigin_eq_prod : monoOrigin = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
  ext ⟨x, y⟩; simp
private lemma monoA12_eq_prod : monoA12 = ({0} : Set ℝ) ×ˢ Set.Ioi 0 := by ext ⟨x, y⟩; simp
private lemma monoA23_eq_prod : monoA23 = Set.Iio 0 ×ˢ ({0} : Set ℝ) := by ext ⟨x, y⟩; simp
private lemma monoA34_eq_prod : monoA34 = ({0} : Set ℝ) ×ˢ Set.Iio 0 := by ext ⟨x, y⟩; simp
private lemma monoA14_eq_prod : monoA14 = Set.Ioi 0 ×ˢ ({0} : Set ℝ) := by ext ⟨x, y⟩; simp
private lemma monoQ1_eq_prod : monoQ1 = Set.Ioi 0 ×ˢ Set.Ioi 0 := by ext ⟨x, y⟩; simp
private lemma monoQ2_eq_prod : monoQ2 = Set.Iio 0 ×ˢ Set.Ioi 0 := by ext ⟨x, y⟩; simp
private lemma monoQ3_eq_prod : monoQ3 = Set.Iio 0 ×ˢ Set.Iio 0 := by ext ⟨x, y⟩; simp
private lemma monoQ4_eq_prod : monoQ4 = Set.Ioi 0 ×ˢ Set.Iio 0 := by ext ⟨x, y⟩; simp

lemma closure_monoOrigin : closure monoOrigin = {(0, 0)} := isClosed_singleton.closure_eq
lemma closure_monoA12 : closure monoA12 = {p : ℝ × ℝ | p.1 = 0 ∧ 0 ≤ p.2} := by
  rw [monoA12_eq_prod, closure_prod_eq, closure_singleton, closure_Ioi]; ext ⟨x, y⟩; simp
lemma closure_monoA23 : closure monoA23 = {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0} := by
  rw [monoA23_eq_prod, closure_prod_eq, closure_singleton, closure_Iio]; ext ⟨x, y⟩; simp
lemma closure_monoA34 : closure monoA34 = {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ≤ 0} := by
  rw [monoA34_eq_prod, closure_prod_eq, closure_singleton, closure_Iio]; ext ⟨x, y⟩; simp
lemma closure_monoA14 : closure monoA14 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} := by
  rw [monoA14_eq_prod, closure_prod_eq, closure_singleton, closure_Ioi]; ext ⟨x, y⟩; simp
lemma closure_monoQ1 : closure monoQ1 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rw [monoQ1_eq_prod, closure_prod_eq, closure_Ioi]; ext ⟨x, y⟩; simp
lemma closure_monoQ2 : closure monoQ2 = {p : ℝ × ℝ | p.1 ≤ 0 ∧ 0 ≤ p.2} := by
  rw [monoQ2_eq_prod, closure_prod_eq, closure_Iio, closure_Ioi]; ext ⟨x, y⟩; simp
lemma closure_monoQ3 : closure monoQ3 = {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} := by
  rw [monoQ3_eq_prod, closure_prod_eq, closure_Iio]; ext ⟨x, y⟩; simp
lemma closure_monoQ4 : closure monoQ4 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ 0} := by
  rw [monoQ4_eq_prod, closure_prod_eq, closure_Ioi, closure_Iio]; ext ⟨x, y⟩; simp

private lemma isClosed_monodromySkeleton (m : Fin 3) : IsClosed (monodromySkeleton m) := by
  fin_cases m
  · exact isClosed_singleton
  · exact (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  · exact isClosed_univ

private lemma monotone_monodromySkeleton : Monotone monodromySkeleton := by
  intro i j _ _ _; fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def, monodromySkeleton]

private lemma diffSkeleton_monodromySkeleton_zero :
    diffSkeleton monodromySkeleton 0 = {(0, 0)} := by
  rw [diffSkeleton_zero, monodromySkeleton_zero]

private lemma diffSkeleton_monodromySkeleton_one :
    diffSkeleton monodromySkeleton 1 = {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} \ {(0, 0)} := by
  change diffSkeleton monodromySkeleton (0 : Fin 2).succ = _
  rw [diffSkeleton_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    monodromySkeleton_one, monodromySkeleton_zero]

private lemma diffSkeleton_monodromySkeleton_two :
    diffSkeleton monodromySkeleton 2 = {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
  change diffSkeleton monodromySkeleton (1 : Fin 2).succ = _
  rw [diffSkeleton_succ]; ext p; simp [not_or]

private lemma isEmbeddedSubmanifold_diff_monodromySkeleton (m : Fin 3) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ m.1 (diffSkeleton monodromySkeleton m) := by
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  rcases m with ⟨_ | _ | _ | _, hm⟩
  · change Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 0 (diffSkeleton monodromySkeleton 0)
    rw [diffSkeleton_monodromySkeleton_zero]; exact Manifold.isEmbeddedSubmanifold_singleton (0, 0)
  · change Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 1 (diffSkeleton monodromySkeleton 1)
    rw [diffSkeleton_monodromySkeleton_one]
    refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := ℝ) (G := ℝ)
      (Module.finrank_self ℝ) (by rw [Module.finrank_self, hfin2]) fun y hy ↦ ?_
    rcases hy with ⟨hy0 | hy0, hyne⟩
    · have hy2 : y.2 ≠ 0 := fun h ↦ hyne (Prod.ext hy0 h)
      let e := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph.restrOpen {p | p.2 ≠ 0}
        (isOpen_ne.preimage continuous_snd)
      have he : e.source = {p : ℝ × ℝ | p.2 ≠ 0} := by
        rw [OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_source,
          Set.univ_inter]
      refine ⟨e, he ▸ hy2, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_,
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contMDiff.contMDiffOn.congr fun _ _ ↦ rfl,
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).symm.contDiff.contMDiff.contMDiffOn.congr
          fun _ _ ↦ rfl⟩
      rw [he] at hz
      simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_prod, mem_univ, true_and, e]
      change ((z.1 = 0 ∨ z.2 = 0) ∧ z ≠ (0, 0)) ↔ z.1 = 0
      exact ⟨fun ⟨h, _⟩ ↦ h.resolve_right hz,
        fun h ↦ ⟨Or.inl h, fun heq ↦ hz (congrArg Prod.snd heq)⟩⟩
    · have hy1 : y.1 ≠ 0 := fun h ↦ hyne (Prod.ext h hy0)
      let e := (OpenPartialHomeomorph.refl (ℝ × ℝ)).restrOpen {p | p.1 ≠ 0}
        (isOpen_ne.preimage continuous_fst)
      have he : e.source = {p : ℝ × ℝ | p.1 ≠ 0} := by
        rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.refl_source,
          Set.univ_inter]
      refine ⟨e, he ▸ hy1, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_,
        contMDiffOn_id.congr fun _ _ ↦ rfl, contMDiffOn_id.congr fun _ _ ↦ rfl⟩
      rw [he] at hz
      simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_prod, mem_univ, true_and, e]
      change ((z.1 = 0 ∨ z.2 = 0) ∧ z ≠ (0, 0)) ↔ z.2 = 0
      exact ⟨fun ⟨h, _⟩ ↦ h.resolve_left hz,
        fun h ↦ ⟨Or.inr h, fun heq ↦ hz (congrArg Prod.fst heq)⟩⟩
  · change Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 2 (diffSkeleton monodromySkeleton 2)
    rw [diffSkeleton_monodromySkeleton_two, ← hfin2]
    exact Manifold.isEmbeddedSubmanifold_isOpen
      ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd))
  · omega

private lemma connectedComponentIn_eq_of_sep {A S U V : Set (ℝ × ℝ)}
    (hA : _root_.IsPreconnected A) (hAS : A ⊆ S) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hA_U : A ⊆ U) (hSA_V : S \ A ⊆ V) {x : ℝ × ℝ} (hx : x ∈ A) :
    connectedComponentIn S x = A := by
  refine le_antisymm ?_ (hA.subset_connectedComponentIn hx hAS)
  have hsub : connectedComponentIn S x ⊆ U ∪ V := (connectedComponentIn_subset S x).trans fun z hz ↦
    by_cases (fun h : z ∈ A ↦ Or.inl (hA_U h)) (fun h : z ∉ A ↦ Or.inr (hSA_V ⟨hz, h⟩))
  have hleU : connectedComponentIn S x ⊆ U :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV hsub
      ⟨x, mem_connectedComponentIn (hAS hx), hA_U hx⟩
  intro z hz; by_contra hzA
  exact Set.disjoint_left.mp hUV (hleU hz) (hSA_V ⟨connectedComponentIn_subset S x hz, hzA⟩)

private lemma connectedComponentIn_halfAxis (A : Set (ℝ × ℝ)) (hA : _root_.IsPreconnected A)
    {c d : ℝ × ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hA_eq : A = {p : ℝ × ℝ | c p = 0 ∧ 0 < d p})
    (hS_eq : ∀ p, p ∈ diffSkeleton monodromySkeleton 1 ↔
      (c p = 0 ∨ d p = 0) ∧ ¬ (c p = 0 ∧ d p = 0))
    {x : ℝ × ℝ} (hx : x ∈ A) :
    connectedComponentIn (diffSkeleton monodromySkeleton 1) x = A := by
  refine connectedComponentIn_eq_of_sep hA (fun p hp ↦ ?_)
    (isOpen_lt continuous_const (hd.sub (continuous_abs.comp hc)))
    (isOpen_lt (hd.sub (continuous_abs.comp hc)) continuous_const)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
    (fun p hp ↦ by rw [hA_eq] at hp; simpa [hp.1] using hp.2) (fun p ⟨hpS, hn⟩ ↦ ?_) hx
  · rw [hA_eq] at hp; exact (hS_eq p).mpr ⟨Or.inl hp.1, fun ⟨_, h⟩ ↦ hp.2.ne' h⟩
  · obtain ⟨hc0 | hd0, hne⟩ := (hS_eq p).mp hpS
    · have hnot : ¬ 0 < d p := fun h ↦ hn (hA_eq ▸ ⟨hc0, h⟩)
      simpa [hc0] using lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hne ⟨hc0, h⟩
    · simpa [hd0] using abs_pos.mpr fun h ↦ hne ⟨h, hd0⟩

private lemma connectedComponentIn_quadrant (A : Set (ℝ × ℝ))
    {a b a' b' : ℝ → Prop} (ha_p : _root_.IsPreconnected {t | a t})
    (hb_p : _root_.IsPreconnected {t | b t}) (ha : IsOpen {t | a t}) (hb : IsOpen {t | b t})
    (ha' : IsOpen {t | a' t}) (hb' : IsOpen {t | b' t})
    (hA_eq : A = {p : ℝ × ℝ | a p.1 ∧ b p.2}) (hsub : A ⊆ diffSkeleton monodromySkeleton 2)
    (hdisj : (∀ t, ¬ (a t ∧ a' t)) ∧ (∀ t, ¬ (b t ∧ b' t)))
    (hcova : ∀ t : ℝ, t ≠ 0 → a t ∨ a' t) (hcovb : ∀ t : ℝ, t ≠ 0 → b t ∨ b' t)
    {x : ℝ × ℝ} (hx : x ∈ A) :
    connectedComponentIn (diffSkeleton monodromySkeleton 2) x = A := by
  have hA_prod : A = {t | a t} ×ˢ {t | b t} := hA_eq
  refine connectedComponentIn_eq_of_sep (hA_prod ▸ ha_p.prod hb_p) hsub
    ((ha.preimage continuous_fst).inter (hb.preimage continuous_snd))
    ((ha'.preimage continuous_fst).union (hb'.preimage continuous_snd))
    (Set.disjoint_left.mpr fun p hp hpv ↦ hpv.elim (fun h1 ↦ hdisj.1 p.1 ⟨hp.1, h1⟩)
      (fun h2 ↦ hdisj.2 p.2 ⟨hp.2, h2⟩))
    (fun p hp ↦ by rwa [hA_eq] at hp) (fun p ⟨hpS, hpA⟩ ↦ ?_) hx
  rw [diffSkeleton_monodromySkeleton_two] at hpS; rw [hA_eq] at hpA
  exact (hcova p.1 hpS.1).elim
    (fun h1 ↦ (hcovb p.2 hpS.2).elim (fun h2 ↦ (hpA ⟨h1, h2⟩).elim) Or.inr) Or.inl

private lemma connectedComponentIn_monoA12 {x : ℝ × ℝ} (hx : x ∈ monoA12) :
    connectedComponentIn (diffSkeleton monodromySkeleton 1) x = monoA12 :=
  connectedComponentIn_halfAxis monoA12
    (by rw [monoA12_eq_prod]; exact isPreconnected_singleton.prod isPreconnected_Ioi)
    continuous_fst continuous_snd rfl
    (fun p ↦ by rw [diffSkeleton_monodromySkeleton_one]; simp [Prod.ext_iff]) hx

private lemma connectedComponentIn_monoA34 {x : ℝ × ℝ} (hx : x ∈ monoA34) :
    connectedComponentIn (diffSkeleton monodromySkeleton 1) x = monoA34 :=
  connectedComponentIn_halfAxis monoA34
    (by rw [monoA34_eq_prod]; exact isPreconnected_singleton.prod isPreconnected_Iio)
    continuous_fst continuous_snd.neg (by ext ⟨a, b⟩; simp)
    (fun p ↦ by rw [diffSkeleton_monodromySkeleton_one]; simp [Prod.ext_iff]) hx

private lemma connectedComponentIn_monoA14 {x : ℝ × ℝ} (hx : x ∈ monoA14) :
    connectedComponentIn (diffSkeleton monodromySkeleton 1) x = monoA14 :=
  connectedComponentIn_halfAxis monoA14
    (by rw [monoA14_eq_prod]; exact isPreconnected_Ioi.prod isPreconnected_singleton)
    continuous_snd continuous_fst (by ext ⟨a, b⟩; simp [and_comm])
    (fun p ↦ by rw [diffSkeleton_monodromySkeleton_one]; simp [Prod.ext_iff, or_comm, and_comm]) hx

private lemma connectedComponentIn_monoA23 {x : ℝ × ℝ} (hx : x ∈ monoA23) :
    connectedComponentIn (diffSkeleton monodromySkeleton 1) x = monoA23 :=
  connectedComponentIn_halfAxis monoA23
    (by rw [monoA23_eq_prod]; exact isPreconnected_Iio.prod isPreconnected_singleton)
    continuous_snd continuous_fst.neg (by ext ⟨a, b⟩; simp [and_comm])
    (fun p ↦ by rw [diffSkeleton_monodromySkeleton_one]; simp [Prod.ext_iff, or_comm, and_comm]) hx

private lemma connectedComponentIn_monoQ1 {x : ℝ × ℝ} (hx : x ∈ monoQ1) :
    connectedComponentIn (diffSkeleton monodromySkeleton 2) x = monoQ1 :=
  connectedComponentIn_quadrant monoQ1 isPreconnected_Ioi isPreconnected_Ioi
    isOpen_Ioi isOpen_Ioi isOpen_Iio isOpen_Iio rfl
    (fun _ hp ↦ by rw [diffSkeleton_monodromySkeleton_two]; exact ⟨ne_of_gt hp.1, ne_of_gt hp.2⟩)
    ⟨fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2, fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2⟩
    (fun _ ht ↦ (lt_or_gt_of_ne ht).symm) (fun _ ht ↦ (lt_or_gt_of_ne ht).symm) hx

private lemma connectedComponentIn_monoQ2 {x : ℝ × ℝ} (hx : x ∈ monoQ2) :
    connectedComponentIn (diffSkeleton monodromySkeleton 2) x = monoQ2 :=
  connectedComponentIn_quadrant monoQ2 isPreconnected_Iio isPreconnected_Ioi
    isOpen_Iio isOpen_Ioi isOpen_Ioi isOpen_Iio rfl
    (fun _ hp ↦ by rw [diffSkeleton_monodromySkeleton_two]; exact ⟨ne_of_lt hp.1, ne_of_gt hp.2⟩)
    ⟨fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2, fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2⟩
    (fun _ ht ↦ lt_or_gt_of_ne ht) (fun _ ht ↦ (lt_or_gt_of_ne ht).symm) hx

private lemma connectedComponentIn_monoQ3 {x : ℝ × ℝ} (hx : x ∈ monoQ3) :
    connectedComponentIn (diffSkeleton monodromySkeleton 2) x = monoQ3 :=
  connectedComponentIn_quadrant monoQ3 isPreconnected_Iio isPreconnected_Iio
    isOpen_Iio isOpen_Iio isOpen_Ioi isOpen_Ioi rfl
    (fun _ hp ↦ by rw [diffSkeleton_monodromySkeleton_two]; exact ⟨ne_of_lt hp.1, ne_of_lt hp.2⟩)
    ⟨fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2, fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2⟩
    (fun _ ht ↦ lt_or_gt_of_ne ht) (fun _ ht ↦ lt_or_gt_of_ne ht) hx

private lemma connectedComponentIn_monoQ4 {x : ℝ × ℝ} (hx : x ∈ monoQ4) :
    connectedComponentIn (diffSkeleton monodromySkeleton 2) x = monoQ4 :=
  connectedComponentIn_quadrant monoQ4 isPreconnected_Ioi isPreconnected_Iio
    isOpen_Ioi isOpen_Iio isOpen_Iio isOpen_Ioi rfl
    (fun _ hp ↦ by rw [diffSkeleton_monodromySkeleton_two]; exact ⟨ne_of_gt hp.1, ne_of_lt hp.2⟩)
    ⟨fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2, fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2⟩
    (fun _ ht ↦ (lt_or_gt_of_ne ht).symm) (fun _ ht ↦ lt_or_gt_of_ne ht) hx

private lemma connectedComponentIn_monoOrigin :
    connectedComponentIn (diffSkeleton monodromySkeleton 0) (0, 0) = monoOrigin := by
  rw [diffSkeleton_monodromySkeleton_zero]
  exact le_antisymm (connectedComponentIn_subset _ _)
    (Set.singleton_subset_iff.mpr (mem_connectedComponentIn rfl))

theorem strataSets_monodromySkeleton_eq :
    strataSets monodromySkeleton =
      {monoOrigin, monoA12, monoA23, monoA34, monoA14, monoQ1, monoQ2, monoQ3, monoQ4} := by
  ext Y
  simp only [mem_strataSets_iff, mem_connectedComponentsOf_iff, Fin.exists_fin_succ,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [diffSkeleton_monodromySkeleton_zero] at hx; rcases hx with rfl
      exact Or.inl connectedComponentIn_monoOrigin
    · rw [diffSkeleton_monodromySkeleton_one] at hx; rcases hx with ⟨h0 | h0, hne⟩
      · rcases lt_trichotomy x.2 0 with h2 | h2 | h2
        · simp [connectedComponentIn_monoA34 ⟨h0, h2⟩]
        · exact absurd (Prod.ext h0 h2) hne
        · simp [connectedComponentIn_monoA12 ⟨h0, h2⟩]
      · rcases lt_trichotomy x.1 0 with h1 | h1 | h1
        · simp [connectedComponentIn_monoA23 ⟨h1, h0⟩]
        · exact absurd (Prod.ext h1 h0) hne
        · simp [connectedComponentIn_monoA14 ⟨h1, h0⟩]
    · rw [diffSkeleton_monodromySkeleton_two] at hx
      rcases lt_or_gt_of_ne hx.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hx.2 with h2 | h2
      · simp [connectedComponentIn_monoQ3 ⟨h1, h2⟩]
      · simp [connectedComponentIn_monoQ2 ⟨h1, h2⟩]
      · simp [connectedComponentIn_monoQ4 ⟨h1, h2⟩]
      · simp [connectedComponentIn_monoQ1 ⟨h1, h2⟩]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨(0, 0), by rw [diffSkeleton_monodromySkeleton_zero]; rfl,
        connectedComponentIn_monoOrigin⟩
    · exact Or.inr (Or.inl ⟨(0, 1), by simp [diffSkeleton_monodromySkeleton_one],
        connectedComponentIn_monoA12 ⟨rfl, zero_lt_one⟩⟩)
    · exact Or.inr (Or.inl ⟨(-1, 0), by simp [diffSkeleton_monodromySkeleton_one],
        connectedComponentIn_monoA23 ⟨by norm_num, rfl⟩⟩)
    · exact Or.inr (Or.inl ⟨(0, -1), by simp [diffSkeleton_monodromySkeleton_one],
        connectedComponentIn_monoA34 ⟨rfl, by norm_num⟩⟩)
    · exact Or.inr (Or.inl ⟨(1, 0), by simp [diffSkeleton_monodromySkeleton_one],
        connectedComponentIn_monoA14 ⟨zero_lt_one, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨(1, 1), by simp [diffSkeleton_monodromySkeleton_two],
        connectedComponentIn_monoQ1 ⟨zero_lt_one, zero_lt_one⟩⟩)
    · exact Or.inr (Or.inr ⟨(-1, 1), by simp [diffSkeleton_monodromySkeleton_two],
        connectedComponentIn_monoQ2 ⟨by norm_num, zero_lt_one⟩⟩)
    · exact Or.inr (Or.inr ⟨(-1, -1), by simp [diffSkeleton_monodromySkeleton_two],
        connectedComponentIn_monoQ3 ⟨by norm_num, by norm_num⟩⟩)
    · exact Or.inr (Or.inr ⟨(1, -1), by simp [diffSkeleton_monodromySkeleton_two],
        connectedComponentIn_monoQ4 ⟨zero_lt_one, by norm_num⟩⟩)

private lemma frontier_interval_helper (S T : Set ℝ)
    (hS : S = {0} ∨ S = Set.Ioi 0 ∨ S = Set.Iio 0)
    (hT : T = {0} ∨ T = Set.Ioi 0 ∨ T = Set.Iio 0)
    (hne : (S ∩ closure T).Nonempty) : S ⊆ closure T := by
  rcases hS with rfl | rfl | rfl
  · rcases hne with ⟨_, rfl, hxT⟩; exact Set.singleton_subset_iff.mpr hxT
  · rcases hT with rfl | rfl | rfl
    · rw [closure_singleton] at hne; rcases hne with ⟨_, h1, h2⟩
      exact absurd (h2 ▸ h1) (lt_irrefl 0)
    · rw [closure_Ioi]; exact Set.Ioi_subset_Ici_self
    · rw [closure_Iio] at hne; rcases hne with ⟨_, h1, h2⟩
      exact absurd (h1.trans_le h2) (lt_irrefl 0)
  · rcases hT with rfl | rfl | rfl
    · rw [closure_singleton] at hne; rcases hne with ⟨_, h1, h2⟩
      exact absurd (h2 ▸ h1) (lt_irrefl 0)
    · rw [closure_Ioi] at hne; rcases hne with ⟨_, h1, h2⟩
      exact absurd (h2.trans_lt h1) (lt_irrefl 0)
    · rw [closure_Iio]; exact Set.Iio_subset_Iic_self

private lemma stratum_eq_prod_intervals {Y : Set (ℝ × ℝ)}
    (hY : Y ∈ strataSets monodromySkeleton) :
    ∃ A₁ A₂ : Set ℝ, (A₁ = {0} ∨ A₁ = Set.Ioi 0 ∨ A₁ = Set.Iio 0) ∧
      (A₂ = {0} ∨ A₂ = Set.Ioi 0 ∨ A₂ = Set.Iio 0) ∧ Y = A₁ ×ˢ A₂ := by
  rw [strataSets_monodromySkeleton_eq] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0}, {0}, Or.inl rfl, Or.inl rfl, monoOrigin_eq_prod⟩
  · exact ⟨{0}, Set.Ioi 0, Or.inl rfl, Or.inr (Or.inl rfl), monoA12_eq_prod⟩
  · exact ⟨Set.Iio 0, {0}, Or.inr (Or.inr rfl), Or.inl rfl, monoA23_eq_prod⟩
  · exact ⟨{0}, Set.Iio 0, Or.inl rfl, Or.inr (Or.inr rfl), monoA34_eq_prod⟩
  · exact ⟨Set.Ioi 0, {0}, Or.inr (Or.inl rfl), Or.inl rfl, monoA14_eq_prod⟩
  · exact ⟨Set.Ioi 0, Set.Ioi 0, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), monoQ1_eq_prod⟩
  · exact ⟨Set.Iio 0, Set.Ioi 0, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), monoQ2_eq_prod⟩
  · exact ⟨Set.Iio 0, Set.Iio 0, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), monoQ3_eq_prod⟩
  · exact ⟨Set.Ioi 0, Set.Iio 0, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), monoQ4_eq_prod⟩

private lemma finite_strataSets_monodromySkeleton : (strataSets monodromySkeleton).Finite := by
  rw [strataSets_monodromySkeleton_eq]; exact Set.toFinite _

/-- Explicit 9-stratum manifold stratification of `ℝ × ℝ` for the running monodromy example
(Example 6.2, `theory.tex:781-785`). -/
noncomputable def monodromyStratification : ManifoldStratification 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 where
  skeleton := monodromySkeleton
  isClosed_skeleton := isClosed_monodromySkeleton
  skeleton_mono := monotone_monodromySkeleton
  skeleton_last := monodromySkeleton_two
  isEmbeddedSubmanifold_diff := isEmbeddedSubmanifold_diff_monodromySkeleton
  locallyFinite_strata := by
    have : Finite {Y : Set (ℝ × ℝ) // Y ∈ strataSets monodromySkeleton} :=
      finite_strataSets_monodromySkeleton.to_subtype
    exact locallyFinite_of_finite _
  frontier_axiom Y₁ Y₂ hY₁ hY₂ hne := by
    obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := stratum_eq_prod_intervals hY₁
    obtain ⟨A₁, A₂, hA₁, hA₂, rfl⟩ := stratum_eq_prod_intervals hY₂
    rw [closure_prod_eq] at hne ⊢; rcases hne with ⟨⟨x, y⟩, ⟨hxA, hyA⟩, ⟨hxB, hyB⟩⟩
    exact Set.prod_mono (frontier_interval_helper A₁ B₁ hA₁ hB₁ ⟨x, hxA, hxB⟩)
      (frontier_interval_helper A₂ B₂ hA₂ hB₂ ⟨y, hyA, hyB⟩)

private lemma mem_strata_of_mem_list {Y : Set (ℝ × ℝ)}
    (hY : Y ∈ ({monoOrigin, monoA12, monoA23, monoA34, monoA14,
      monoQ1, monoQ2, monoQ3, monoQ4} : Set (Set (ℝ × ℝ)))) :
    Y ∈ monodromyStratification.strata := by
  change Y ∈ strataSets monodromySkeleton; rwa [strataSets_monodromySkeleton_eq]

/-- The origin stratum `(0, 0)` as an element of `monodromyStratification.Stratum`. -/
def stratumOrigin : monodromyStratification.Stratum :=
  ⟨monoOrigin, mem_strata_of_mem_list (by simp)⟩
/-- The positive `y`-axis stratum `A_{12}` as an element of `monodromyStratification.Stratum`. -/
def stratumA12 : monodromyStratification.Stratum := ⟨monoA12, mem_strata_of_mem_list (by simp)⟩
/-- The negative `x`-axis stratum `A_{23}` as an element of `monodromyStratification.Stratum`. -/
def stratumA23 : monodromyStratification.Stratum := ⟨monoA23, mem_strata_of_mem_list (by simp)⟩
/-- The negative `y`-axis stratum `A_{34}` as an element of `monodromyStratification.Stratum`. -/
def stratumA34 : monodromyStratification.Stratum := ⟨monoA34, mem_strata_of_mem_list (by simp)⟩
/-- The positive `x`-axis stratum `A_{14}` as an element of `monodromyStratification.Stratum`. -/
def stratumA14 : monodromyStratification.Stratum := ⟨monoA14, mem_strata_of_mem_list (by simp)⟩
/-- The first-quadrant stratum `Q_1` as an element of `monodromyStratification.Stratum`. -/
def stratumQ1 : monodromyStratification.Stratum := ⟨monoQ1, mem_strata_of_mem_list (by simp)⟩
/-- The second-quadrant stratum `Q_2` as an element of `monodromyStratification.Stratum`. -/
def stratumQ2 : monodromyStratification.Stratum := ⟨monoQ2, mem_strata_of_mem_list (by simp)⟩
/-- The third-quadrant stratum `Q_3` as an element of `monodromyStratification.Stratum`. -/
def stratumQ3 : monodromyStratification.Stratum := ⟨monoQ3, mem_strata_of_mem_list (by simp)⟩
/-- The fourth-quadrant stratum `Q_4` as an element of `monodromyStratification.Stratum`. -/
def stratumQ4 : monodromyStratification.Stratum := ⟨monoQ4, mem_strata_of_mem_list (by simp)⟩

@[simp] lemma stratumOrigin_coe : stratumOrigin.1 = monoOrigin := by rw [stratumOrigin]
@[simp] lemma stratumA12_coe : stratumA12.1 = monoA12 := by rw [stratumA12]
@[simp] lemma stratumA23_coe : stratumA23.1 = monoA23 := by rw [stratumA23]
@[simp] lemma stratumA34_coe : stratumA34.1 = monoA34 := by rw [stratumA34]
@[simp] lemma stratumA14_coe : stratumA14.1 = monoA14 := by rw [stratumA14]
@[simp] lemma stratumQ1_coe : stratumQ1.1 = monoQ1 := by rw [stratumQ1]
@[simp] lemma stratumQ2_coe : stratumQ2.1 = monoQ2 := by rw [stratumQ2]
@[simp] lemma stratumQ3_coe : stratumQ3.1 = monoQ3 := by rw [stratumQ3]
@[simp] lemma stratumQ4_coe : stratumQ4.1 = monoQ4 := by rw [stratumQ4]

/-- Exact 9-way classification of `monodromyStratification.Stratum`. -/
theorem monodromyStratification_stratum_cases (α : monodromyStratification.Stratum) :
    α = stratumOrigin ∨ α = stratumA12 ∨ α = stratumA23 ∨ α = stratumA34 ∨ α = stratumA14 ∨
      α = stratumQ1 ∨ α = stratumQ2 ∨ α = stratumQ3 ∨ α = stratumQ4 := by
  have hmem : α.1 ∈ strataSets monodromySkeleton := α.2
  rw [strataSets_monodromySkeleton_eq] at hmem
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h <;> simp [Subtype.ext_iff, h]

instance instFiniteStratumMonodromyStratification : Finite monodromyStratification.Stratum :=
  finite_strataSets_monodromySkeleton.to_subtype

/-- Every stratum of `monodromyStratification` has finitely many boundary faces. -/
theorem finite_faces_monodromyStratification (α : monodromyStratification.Stratum) :
    {β : monodromyStratification.Stratum | β.1 ⊆ closure α.1}.Finite :=
  Set.toFinite _

/-- Topological 1-complex `G` attached to `monodromyStratification`. -/
noncomputable def monodromyGraphCellComplex :
    CellComplex (SheafGraphSpace monodromyStratification)
      (SheafGraphCell monodromyStratification) :=
  sheafGraphCellComplex monodromyStratification finite_faces_monodromyStratification

/-- Equivalence between `monodromyGraphCellComplex.facePreorder` and the combinatorial face
preorder `instPreorderSheafGraphCell monodromyStratification`. -/
theorem facePreorder_monodromyGraphCellComplex_eq :
    monodromyGraphCellComplex.facePreorder =
      instPreorderSheafGraphCell monodromyStratification :=
  facePreorder_sheafGraphCellComplex_eq monodromyStratification finite_faces_monodromyStratification

private lemma same_sign_zero_iff {a₁ a₂ : ℝ} (ha : (0 < a₁ ↔ 0 < a₂) ∧ (a₁ < 0 ↔ a₂ < 0)) :
    a₁ = 0 ↔ a₂ = 0 := by
  rcases lt_trichotomy a₁ 0 with h | rfl | h
  · exact iff_of_false h.ne (ha.2.mp h).ne
  · exact iff_of_true rfl
      (le_antisymm (not_lt.mp fun h ↦ absurd (ha.1.mpr h) (lt_irrefl 0))
        (not_lt.mp fun h ↦ absurd (ha.2.mpr h) (lt_irrefl 0)))
  · exact iff_of_false h.ne' (ha.1.mp h).ne'

private lemma axis_pair_lt_iff {g₁ g₂ : ℝ × ℝ → ℝ} (c : ℝ × ℝ → ℝ) {p₁ p₂ : ℝ × ℝ}
    (hc : (0 < c p₁ ↔ 0 < c p₂) ∧ (c p₁ < 0 ↔ c p₂ < 0))
    (hneg : ∀ p, c p < 0 → g₁ p < g₂ p) (heq : ∀ p, c p = 0 → g₁ p = g₂ p)
    (hpos : ∀ p, 0 < c p → g₂ p < g₁ p) :
    (g₁ p₁ < g₂ p₁ ↔ g₁ p₂ < g₂ p₂) ∧ (g₂ p₁ < g₁ p₁ ↔ g₂ p₂ < g₁ p₂) := by
  rcases lt_trichotomy (c p₁) 0 with h1 | h1 | h1
  · exact ⟨iff_of_true (hneg p₁ h1) (hneg p₂ (hc.2.mp h1)),
      iff_of_false (not_lt_of_gt (hneg p₁ h1)) (not_lt_of_gt (hneg p₂ (hc.2.mp h1)))⟩
  · rw [heq p₁ h1, heq p₂ ((same_sign_zero_iff hc).mp h1)]; simp
  · exact ⟨iff_of_false (not_lt_of_gt (hpos p₁ h1)) (not_lt_of_gt (hpos p₂ (hc.1.mp h1))),
      iff_of_true (hpos p₁ h1) (hpos p₂ (hc.1.mp h1))⟩

private lemma simplexOrder_eq_of_same_signs {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p₁ p₂ : ℝ × ℝ}
    (hx : (0 < p₁.1 ↔ 0 < p₂.1) ∧ (p₁.1 < 0 ↔ p₂.1 < 0))
    (hy : (0 < p₁.2 ↔ 0 < p₂.2) ∧ (p₁.2 < 0 ↔ p₂.2 < 0)) :
    simplexOrder monodromyComplex (fun σ ↦ f σ p₁) =
      simplexOrder monodromyComplex (fun σ ↦ f σ p₂) := by
  have h0 : ∀ (p : ℝ × ℝ) {ρ : TauCeti.SetLike.Face monodromyComplex},
      ρ ≠ monoA → ρ ≠ monoB → ρ ≠ monoC → ρ ≠ monoD → f ρ.1 p = 0 :=
    fun p {ρ} hA hB hC hD ↦ hf.eq_zero_of_other ρ.2 (fun h ↦ hA (Subtype.ext h))
      (fun h ↦ hB (Subtype.ext h)) (fun h ↦ hC (Subtype.ext h)) (fun h ↦ hD (Subtype.ext h)) p
  have hpos : ∀ (p : ℝ × ℝ) {ρ : TauCeti.SetLike.Face monodromyComplex},
      ρ = monoA ∨ ρ = monoB ∨ ρ = monoC ∨ ρ = monoD → 0 < f ρ.1 p := fun p {ρ} hρ ↦ by
    rcases hρ with rfl | rfl | rfl | rfl
    exacts [hf.a_pos p, hf.b_pos p, (hf.a_pos p).trans (hf.a_lt_c p),
      (hf.a_pos p).trans (hf.a_lt_d p)]
  have hAB_p := axis_pair_lt_iff (g₁ := fun p ↦ f monoA.1 p) (g₂ := fun p ↦ f monoB.1 p)
    Prod.snd hy (fun ⟨_, _⟩ h ↦ hf.a_lt_b_of_neg h)
    (fun ⟨x, y⟩ h ↦ by dsimp at h; subst h; exact hf.a_eq_b_of_snd_zero x)
    (fun ⟨_, _⟩ h ↦ hf.b_lt_a_of_pos h)
  have hCD_p := axis_pair_lt_iff (g₁ := fun p ↦ f monoC.1 p) (g₂ := fun p ↦ f monoD.1 p)
    Prod.fst hx (fun ⟨_, _⟩ h ↦ hf.c_lt_d_of_neg h)
    (fun ⟨x, y⟩ h ↦ by dsimp at h; subst h; exact hf.c_eq_d_of_fst_zero y)
    (fun ⟨_, _⟩ h ↦ hf.d_lt_c_of_pos h)
  have hsame : ∀ σ τ : TauCeti.SetLike.Face monodromyComplex,
      f σ.1 p₁ < f τ.1 p₁ ↔ f σ.1 p₂ < f τ.1 p₂ := fun σ τ ↦ by
    by_cases hσ : σ = monoA ∨ σ = monoB ∨ σ = monoC ∨ σ = monoD <;>
      by_cases hτ : τ = monoA ∨ τ = monoB ∨ τ = monoC ∨ τ = monoD
    · rcases hσ with rfl | rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl | rfl <;>
        first
          | simp only [lt_self_iff_false] | exact hAB_p.1 | exact hAB_p.2
          | exact hCD_p.1 | exact hCD_p.2
          | exact iff_of_true (hf.a_lt_c p₁) (hf.a_lt_c p₂)
          | exact iff_of_true (hf.a_lt_d p₁) (hf.a_lt_d p₂)
          | exact iff_of_true (hf.b_lt_c p₁) (hf.b_lt_c p₂)
          | exact iff_of_true (hf.b_lt_d p₁) (hf.b_lt_d p₂)
          | exact iff_of_false (not_lt_of_gt (hf.a_lt_c p₁)) (not_lt_of_gt (hf.a_lt_c p₂))
          | exact iff_of_false (not_lt_of_gt (hf.a_lt_d p₁)) (not_lt_of_gt (hf.a_lt_d p₂))
          | exact iff_of_false (not_lt_of_gt (hf.b_lt_c p₁)) (not_lt_of_gt (hf.b_lt_c p₂))
          | exact iff_of_false (not_lt_of_gt (hf.b_lt_d p₁)) (not_lt_of_gt (hf.b_lt_d p₂))
    · simp only [not_or] at hτ
      rw [h0 p₁ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2, h0 p₂ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2]
      exact iff_of_false (not_lt_of_gt (hpos p₁ hσ)) (not_lt_of_gt (hpos p₂ hσ))
    · simp only [not_or] at hσ
      rw [h0 p₁ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2, h0 p₂ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2]
      exact iff_of_true (hpos p₁ hτ) (hpos p₂ hτ)
    · simp only [not_or] at hσ hτ
      rw [h0 p₁ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2, h0 p₁ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2,
        h0 p₂ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2, h0 p₂ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2]
  exact simplexOrder_eq_iff.mpr ⟨hsame, fun σ τ ↦ by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, hsame σ τ, hsame τ σ]⟩

/-- Constancy of the induced simplex order on every stratum of `monodromyStratification` for any
monodromy filtration `f`. -/
theorem simplexOrder_const_of_isMonodromyFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    ∃ prec_α, ∀ y ∈ α.1, simplexOrder monodromyComplex (fun σ ↦ f σ y) = prec_α := by
  have hconst : ∀ {S : Set (ℝ × ℝ)} (p₀ : ℝ × ℝ),
      (∀ y ∈ S, ((0 < y.1 ↔ 0 < p₀.1) ∧ (y.1 < 0 ↔ p₀.1 < 0)) ∧
        ((0 < y.2 ↔ 0 < p₀.2) ∧ (y.2 < 0 ↔ p₀.2 < 0))) →
      ∃ prec_S, ∀ y ∈ S, simplexOrder monodromyComplex (fun σ ↦ f σ y) = prec_S :=
    fun p₀ hp ↦ ⟨simplexOrder monodromyComplex (fun σ ↦ f σ p₀), fun y hy ↦
      simplexOrder_eq_of_same_signs hf (hp y hy).1 (hp y hy).2⟩
  rcases monodromyStratification_stratum_cases α with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hconst (0, 0) fun y hy ↦ by rw [stratumOrigin_coe, mem_monoOrigin_iff] at hy; simp [hy]
  · exact hconst (0, 1) fun y hy ↦ by
      rw [stratumA12_coe, mem_monoA12_iff] at hy; simp [hy.1, hy.2, not_lt.mpr hy.2.le]
  · exact hconst (-1, 0) fun y hy ↦ by
      rw [stratumA23_coe, mem_monoA23_iff] at hy; simp [hy.1, hy.2, not_lt.mpr hy.1.le]
  · exact hconst (0, -1) fun y hy ↦ by
      rw [stratumA34_coe, mem_monoA34_iff] at hy; simp [hy.1, hy.2, not_lt.mpr hy.2.le]
  · exact hconst (1, 0) fun y hy ↦ by
      rw [stratumA14_coe, mem_monoA14_iff] at hy; simp [hy.1, hy.2, not_lt.mpr hy.1.le]
  · exact hconst (1, 1) fun y hy ↦ by
      rw [stratumQ1_coe, mem_monoQ1_iff] at hy
      simp [hy.1, hy.2, not_lt.mpr hy.1.le, not_lt.mpr hy.2.le]
  · exact hconst (-1, 1) fun y hy ↦ by
      rw [stratumQ2_coe, mem_monoQ2_iff] at hy
      simp [hy.1, hy.2, not_lt.mpr hy.1.le, not_lt.mpr hy.2.le]
  · exact hconst (-1, -1) fun y hy ↦ by
      rw [stratumQ3_coe, mem_monoQ3_iff] at hy
      simp [hy.1, hy.2, not_lt.mpr hy.1.le, not_lt.mpr hy.2.le]
  · exact hconst (1, -1) fun y hy ↦ by
      rw [stratumQ4_coe, mem_monoQ4_iff] at hy
      simp [hy.1, hy.2, not_lt.mpr hy.1.le, not_lt.mpr hy.2.le]

private lemma stratumIdx_eval_pt {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) (p : ℝ × ℝ)
    (hp : p ∈ α.1) {swapAB swapCD : Bool}
    (hAB : swapAB = true ↔ 0 < p.2) (hCD : swapCD = true ↔ 0 < p.1) :
    stratumIdx monodromyIdx0 f monodromyStratification α = monodromyIdx swapAB swapCD := by
  rw [stratumIdx_eq_induced monodromyIdx0 (simplexOrder_const_of_isMonodromyFiltration hf) hp]
  exact induced_monodromyIdx_eq hf p hAB hCD

@[simp] theorem stratumIdx_stratumOrigin {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumOrigin = monodromyIdx false false :=
  stratumIdx_eval_pt hf _ (0, 0) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumA12 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumA12 = monodromyIdx true false :=
  stratumIdx_eval_pt hf _ (0, 1) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumA23 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumA23 = monodromyIdx false false :=
  stratumIdx_eval_pt hf _ (-1, 0) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumA34 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumA34 = monodromyIdx false false :=
  stratumIdx_eval_pt hf _ (0, -1) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumA14 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumA14 = monodromyIdx false true :=
  stratumIdx_eval_pt hf _ (1, 0) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumQ1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumQ1 = monodromyIdx true true :=
  stratumIdx_eval_pt hf _ (1, 1) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumQ2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumQ2 = monodromyIdx true false :=
  stratumIdx_eval_pt hf _ (-1, 1) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumQ3 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumQ3 = monodromyIdx false false :=
  stratumIdx_eval_pt hf _ (-1, -1) (by simp) (by simp) (by simp)
@[simp] theorem stratumIdx_stratumQ4 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    stratumIdx monodromyIdx0 f monodromyStratification stratumQ4 = monodromyIdx false true :=
  stratumIdx_eval_pt hf _ (1, -1) (by simp) (by simp) (by simp)

end MonodromyStratification

end Papers.arxiv_2210_05124

end
