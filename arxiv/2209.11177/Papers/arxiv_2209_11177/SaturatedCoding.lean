module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2209_11177.CriticalModels
public import Papers.arxiv_2209_11177.HardUSTCON
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration and Saturated Coding of Critical Models (Section 5, Part I)

Formalizes Definitions 5.1, 5.4, 5.6, and 5.8, Propositions 5.5 and 5.9, and Lemma 5.7
(`noniter.tex:1–615`) of Antoine Amarilli, *"Uniform Reliability for Unbounded
Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`), under standard Lean axioms:

* **Definition 5.1** (`CriticalModel.iteration`, `CriticalModel.IsIterable`,
  `CriticalModel.IsNonIterable`): 1-step iteration of a critical model.
* **Definition 5.4** (`CriticalModel.saturatedCoding`): the `q`-saturated coding `I_{G, q}` of a
  bipartite graph `G = (U, V, E)` in `M` and its 5-way disjoint fact partition.
* **Proposition 5.5** (`CriticalModel.not_query_of_isIllFormed`): ill-formed subinstances
  violate `Q`.
* **Definition 5.6 & Lemma 5.7** (`CriticalModel.IsValidFor`, `CriticalModel.IsValidSat`,
  `CriticalModel.IsInvalidSat`, `CriticalModel.satPoly`,
  `CriticalModel.exists_satPoly_invalid_lt`): polynomial saturation bounds invalid subinstances
  strictly below `2 ^ (-(χ * |I| + 1))`.
* **Definition 5.8 & Proposition 5.9** (`CriticalModel.IsGoodSat`, `CriticalModel.IsBadSat`,
  `CriticalModel.hasHom_of_isGoodSat`): well-formed valid good subinstances satisfy `Q`.
-/

public section

namespace Papers.arxiv_2209_11177

open Polynomial

section SaturatedCoding

variable {σ : Type} [DecidableEq σ]

/-! ### Definition 5.1: Iteration of a critical model (`noniter.tex:12–52`) -/

/-- Fresh constant `u'` created in the 1-step iteration of `M`. -/
@[expose] def CriticalModel.uPrime {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  freshBase M.I

/-- Fresh constant `v'` created in the 1-step iteration of `M`. -/
@[expose] def CriticalModel.vPrime {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  freshBase M.I + 1

/-- `M.vPrime` equals `M.uPrime + 1`. -/
theorem CriticalModel.vPrime_eq_uPrime_add_one {Q : Query σ} (M : CriticalModel Q) :
    M.vPrime = M.uPrime + 1 :=
  rfl

/-- **Definition 5.1** (`noniter.tex:12–40`): the **iteration** of a critical model
`M = (I, (u, v), F_L, F_R)`, obtained by removing `coveringFacts I u v`, copying `(u, v)` onto
`(u, v')`, `(u', v')`, and `(u', v)` for fresh `u', v'`, copying `leftIncidentFacts I u v \ {F_L}`
with `u ↦ u'`, and copying `rightIncidentFacts I u v \ {F_R}` with `v ↦ v'`. -/
@[expose] def CriticalModel.iteration {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  let u' := M.uPrime
  let v' := M.vPrime
  (M.I \ coveringFacts M.I M.u M.v) ∪
  instantiateEdgeType M.edgeSig M.u v' ∪
  instantiateEdgeType M.edgeSig u' v' ∪
  instantiateEdgeType M.edgeSig u' M.v ∪
  ((leftIncidentFacts M.I M.u M.v).erase M.FL).image (Fact.map (replaceConst M.u u')) ∪
  ((rightIncidentFacts M.I M.u M.v).erase M.FR).image (Fact.map (replaceConst M.v v'))

/-- Membership characterization for `M.iteration`. -/
theorem CriticalModel.mem_iteration {Q : Query σ} {M : CriticalModel Q} {F : Fact σ} :
    F ∈ M.iteration ↔
      F ∈ M.I \ coveringFacts M.I M.u M.v ∨
      F ∈ instantiateEdgeType M.edgeSig M.u M.vPrime ∨
      F ∈ instantiateEdgeType M.edgeSig M.uPrime M.vPrime ∨
      F ∈ instantiateEdgeType M.edgeSig M.uPrime M.v ∨
      F ∈ ((leftIncidentFacts M.I M.u M.v).erase M.FL).image
        (Fact.map (replaceConst M.u M.uPrime)) ∨
      F ∈ ((rightIncidentFacts M.I M.u M.v).erase M.FR).image
        (Fact.map (replaceConst M.v M.vPrime)) := by
  simp only [iteration, Finset.mem_union]
  tauto

/-- A critical model `M` is **iterable** if its iteration satisfies `Q` (`noniter.tex:51–52`). -/
@[expose] def CriticalModel.IsIterable {Q : Query σ} (M : CriticalModel Q) : Prop :=
  Q M.iteration

/-- A critical model `M` is **non-iterable** if its iteration violates `Q` (`noniter.tex:51–52`). -/
@[expose] def CriticalModel.IsNonIterable {Q : Query σ} (M : CriticalModel Q) : Prop :=
  ¬ Q M.iteration

theorem CriticalModel.edgeSig_subset_iteration {Q : Query σ} (M : CriticalModel Q) :
    M.edgeSig ⊆ edgeType M.iteration M.u M.vPrime ∧
    M.edgeSig ⊆ edgeType M.iteration M.uPrime M.vPrime ∧
    M.edgeSig ⊆ edgeType M.iteration M.uPrime M.v := by
  have hu : M.u < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom
  have hv : M.v < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
  refine ⟨fun lbl h ↦ mem_edgeType.mpr ⟨by dsimp [vPrime]; omega, ?_⟩,
    fun lbl h ↦ mem_edgeType.mpr ⟨by dsimp [uPrime, vPrime]; omega, ?_⟩,
    fun lbl h ↦ mem_edgeType.mpr ⟨by dsimp [uPrime]; omega, ?_⟩⟩
  · rcases lbl with ⟨R, _ | _⟩ <;>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))))
  · rcases lbl with ⟨R, _ | _⟩ <;>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))))
  · rcases lbl with ⟨R, _ | _⟩ <;>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))

/-! ### Saturated copy sets `T`, `W` and Definition 5.4: `q`-saturated coding `I_{G, q}` -/

/-- Left copy elements `T` of `M` not used in `M.FL` (`noniter.tex:89–96`). -/
@[expose] def CriticalModel.satT {Q : Query σ} (M : CriticalModel Q) : Finset ℕ :=
  (leftCopyElems M.I M.u M.v).filter fun t ↦ ¬ M.FL.Uses t

/-- Membership in `M.satT`. -/
theorem CriticalModel.mem_satT {Q : Query σ} {M : CriticalModel Q} {t : ℕ} :
    t ∈ M.satT ↔ t ∈ leftCopyElems M.I M.u M.v ∧ ¬ M.FL.Uses t :=
  Finset.mem_filter

/-- Right copy elements `W` of `M` not used in `M.FR` (`noniter.tex:90–96`). -/
@[expose] def CriticalModel.satW {Q : Query σ} (M : CriticalModel Q) : Finset ℕ :=
  (rightCopyElems M.I M.u M.v).filter fun w ↦ ¬ M.FR.Uses w

/-- Membership in `M.satW`. -/
theorem CriticalModel.mem_satW {Q : Query σ} {M : CriticalModel Q} {w : ℕ} :
    w ∈ M.satW ↔ w ∈ rightCopyElems M.I M.u M.v ∧ ¬ M.FR.Uses w :=
  Finset.mem_filter

theorem CriticalModel.disjoint_satT_satW {Q : Query σ} (M : CriticalModel Q) :
    Disjoint M.satT M.satW :=
  (disjoint_leftCopyElems_rightCopyElems M.I M.u M.v).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem CriticalModel.u_notMem_satTW {Q : Query σ} (M : CriticalModel Q) :
    M.u ∉ M.satT ∧ M.u ∉ M.satW ∧ M.v ∉ M.satT ∧ M.v ∉ M.satW := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1.1.1 rfl,
    fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 rfl,
    fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 rfl,
    fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1.1.1 rfl⟩

/-- No left-incident fact uses any element of `satW`, and no right-incident fact uses any element
of `satT` (copy elements never form triangles with `(u, v)`). -/
theorem CriticalModel.incident_not_uses_opp {Q : Query σ} (M : CriticalModel Q) :
    (∀ F ∈ leftIncidentFacts M.I M.u M.v, ∀ w ∈ M.satW, ¬ F.Uses w) ∧
    (∀ F ∈ rightIncidentFacts M.I M.u M.v, ∀ t ∈ M.satT, ¬ F.Uses t) := by
  refine ⟨fun F hF w hw hFw ↦ ?_, fun F hF t ht hFt ↦ ?_⟩
  · obtain ⟨_, hwu, hwv, hnt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
    obtain ⟨hFI, hFu, _⟩ := mem_leftIncidentFacts.mp hF
    exact hnt ⟨⟨hwu.symm, F, (mem_coveringFacts_iff_uses hwu.symm).mpr ⟨hFI, hFu, hFw⟩⟩,
      isEdge_comm.mp hwv.1⟩
  · obtain ⟨_, htv, hut, hnt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    obtain ⟨hFI, hFv, _⟩ := mem_rightIncidentFacts.mp hF
    exact hnt ⟨hut.1, ⟨htv.symm, F, (mem_coveringFacts_iff_uses htv.symm).mpr ⟨hFI, hFv, hFt⟩⟩⟩

/-- Whether a fact `F` uses any element of `M.satT ∪ M.satW`. -/
@[expose] def CriticalModel.usesSatTW {Q : Query σ} (M : CriticalModel Q) (F : Fact σ) : Bool :=
  decide (F.fst ∈ M.satT ∨ F.fst ∈ M.satW ∨ F.snd ∈ M.satT ∨ F.snd ∈ M.satW)

/-- `M.usesSatTW F = false` iff neither constant of `F` lies in `M.satT` or `M.satW`. -/
theorem CriticalModel.usesSatTW_eq_false_iff {Q : Query σ} {M : CriticalModel Q} {F : Fact σ} :
    M.usesSatTW F = false ↔
      F.fst ∉ M.satT ∧ F.fst ∉ M.satW ∧ F.snd ∉ M.satT ∧ F.snd ∉ M.satW := by
  simp [usesSatTW]

/-- Model-side base facts: facts of `M.I` using neither `u`, `v`, nor `T ∪ W`
(`noniter.tex:239–243`). -/
@[expose] def CriticalModel.rawBaseFacts {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  M.I.filter fun F ↦ ¬ F.Uses M.u ∧ ¬ F.Uses M.v ∧ M.usesSatTW F = false

/-- Model-side type-1 saturated facts: facts of `M.I` using `T ∪ W` and neither `u` nor `v`
(`noniter.tex:303–308`). -/
@[expose] def CriticalModel.rawSatType1 {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  M.I.filter fun F ↦ ¬ F.Uses M.u ∧ ¬ F.Uses M.v ∧ M.usesSatTW F = true

/-- Model-side non-saturated left-incident facts (`Ψ_L = card`, `noniter.tex:250–254`). -/
@[expose] def CriticalModel.rawNonSatLeft {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  (leftIncidentFacts M.I M.u M.v).filter fun F ↦ M.usesSatTW F = false

/-- Model-side non-saturated right-incident facts (`Ψ_R = card`, `noniter.tex:255–260`). -/
@[expose] def CriticalModel.rawNonSatRight {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  (rightIncidentFacts M.I M.u M.v).filter fun F ↦ M.usesSatTW F = false

theorem CriticalModel.FL_mem_rawNonSatLeft {Q : Query σ} (M : CriticalModel Q) :
    M.FL ∈ M.rawNonSatLeft := by
  refine Finset.mem_filter.mpr ⟨M.FL_mem, ?_⟩
  simp only [usesSatTW, decide_eq_false_iff_not, not_or]
  have hnw := M.incident_not_uses_opp.1 M.FL M.FL_mem
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2 (Or.inl rfl),
    fun h ↦ hnw _ h (Or.inl rfl),
    fun h ↦ (Finset.mem_filter.mp h).2 (Or.inr rfl),
    fun h ↦ hnw _ h (Or.inr rfl)⟩

theorem CriticalModel.FR_mem_rawNonSatRight {Q : Query σ} (M : CriticalModel Q) :
    M.FR ∈ M.rawNonSatRight := by
  refine Finset.mem_filter.mpr ⟨M.FR_mem, ?_⟩
  simp only [usesSatTW, decide_eq_false_iff_not, not_or]
  have hnt := M.incident_not_uses_opp.2 M.FR M.FR_mem
  refine ⟨fun h ↦ hnt _ h (Or.inl rfl),
    fun h ↦ (Finset.mem_filter.mp h).2 (Or.inl rfl),
    fun h ↦ hnt _ h (Or.inr rfl),
    fun h ↦ (Finset.mem_filter.mp h).2 (Or.inr rfl)⟩

/-- Every left extra fact belongs to `rawNonSatLeft` (and every right extra fact belongs to
`rawNonSatRight`). -/
theorem CriticalModel.extra_subset_rawNonSat {Q : Query σ} (M : CriticalModel Q) :
    leftExtraFacts M.I M.u M.v ⊆ M.rawNonSatLeft ∧
    rightExtraFacts M.I M.u M.v ⊆ M.rawNonSatRight := by
  refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨hLI, hngc⟩ := Finset.mem_sdiff.mp hF
    refine Finset.mem_filter.mpr ⟨hLI, ?_⟩
    simp only [usesSatTW, decide_eq_false_iff_not]
    rintro (h1 | h2 | h3 | h4)
    · have ht := (Finset.mem_filter.mp h1).1
      exact hngc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F.fst, ht,
        (mem_coveringFacts_iff_uses (Finset.mem_filter.mp ht).2.2.1.1.1).mpr
          ⟨(mem_leftIncidentFacts.mp hLI).1, (mem_leftIncidentFacts.mp hLI).2.1, Or.inl rfl⟩⟩))
    · exact M.incident_not_uses_opp.1 F hLI F.fst h2 (Or.inl rfl)
    · have ht := (Finset.mem_filter.mp h3).1
      exact hngc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F.snd, ht,
        (mem_coveringFacts_iff_uses (Finset.mem_filter.mp ht).2.2.1.1.1).mpr
          ⟨(mem_leftIncidentFacts.mp hLI).1, (mem_leftIncidentFacts.mp hLI).2.1, Or.inr rfl⟩⟩))
    · exact M.incident_not_uses_opp.1 F hLI F.snd h4 (Or.inr rfl)
  · obtain ⟨hRI, hngc⟩ := Finset.mem_sdiff.mp hF
    refine Finset.mem_filter.mpr ⟨hRI, ?_⟩
    simp only [usesSatTW, decide_eq_false_iff_not]
    rintro (h1 | h2 | h3 | h4)
    · exact M.incident_not_uses_opp.2 F hRI F.fst h1 (Or.inl rfl)
    · have hw := (Finset.mem_filter.mp h2).1
      exact hngc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F.fst, hw,
        (mem_coveringFacts_iff_uses (Finset.mem_filter.mp hw).2.2.1.1.1).mpr
          ⟨(mem_rightIncidentFacts.mp hRI).1, Or.inl rfl, (mem_rightIncidentFacts.mp hRI).2.1⟩⟩))
    · exact M.incident_not_uses_opp.2 F hRI F.snd h3 (Or.inr rfl)
    · have hw := (Finset.mem_filter.mp h4).1
      exact hngc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F.snd, hw,
        (mem_coveringFacts_iff_uses (Finset.mem_filter.mp hw).2.2.1.1.1).mpr
          ⟨(mem_rightIncidentFacts.mp hRI).1, Or.inr rfl, (mem_rightIncidentFacts.mp hRI).2.1⟩⟩))

/-- `Θ + Ψ_L + Ψ_R ≤ |M.I|` (`noniter.tex:1001–1006`). -/
theorem CriticalModel.weight_add_nonSat_le_card {Q : Query σ} (M : CriticalModel Q) :
    Q.criticalWeight + M.rawNonSatLeft.card + M.rawNonSatRight.card ≤ M.I.card := by
  rw [← M.weight_eq, edgeWeight_eq_card_coveringFacts]
  have hd1 : Disjoint (coveringFacts M.I M.u M.v) M.rawNonSatLeft := by
    rw [Finset.disjoint_left]; intro F hc hL
    exact (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hL).1).2.2
      ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.2
  have hd2 : Disjoint (coveringFacts M.I M.u M.v ∪ M.rawNonSatLeft) M.rawNonSatRight := by
    rw [Finset.disjoint_left]; intro F h12 hR
    have hnu := (mem_rightIncidentFacts.mp (Finset.mem_filter.mp hR).1).2.2
    rcases Finset.mem_union.mp h12 with hc | hL
    · exact hnu ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.1
    · exact hnu (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hL).1).2.1
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  refine Finset.card_le_card fun F hF ↦ ?_
  simp only [Finset.mem_union] at hF
  rcases hF with (h1 | h2) | h3
  · exact coveringFacts_subset _ _ _ h1
  · exact (mem_leftIncidentFacts.mp (Finset.mem_filter.mp h2).1).1
  · exact (mem_rightIncidentFacts.mp (Finset.mem_filter.mp h3).1).1

/-- Disjoint mod-5 constant encodings for the saturated coding `I_{G, q}`:
base constants `5x`, left vertices `5i + 1`, right vertices `5j + 2`, saturated left copy elements
`5(aq + p) + 3`, and saturated right copy elements `5(bq + p) + 4`. -/
@[expose] def satBase (x : ℕ) : ℕ := 5 * x

/-- Constant `u_i` encoding left vertex `i ∈ U` in `I_{G, q}`. -/
@[expose] def satU (i : ℕ) : ℕ := 5 * i + 1

/-- Constant `v_j` encoding right vertex `j ∈ V` in `I_{G, q}`. -/
@[expose] def satV (j : ℕ) : ℕ := 5 * j + 2

/-- Constant `t_{a, p}` encoding copy `p < q` of `a ∈ T` in `I_{G, q}`. -/
@[expose] def satTC (q a p : ℕ) : ℕ := 5 * (a * q + p) + 3

/-- Constant `w_{b, p}` encoding copy `p < q` of `b ∈ W` in `I_{G, q}`. -/
@[expose] def satWC (q b p : ℕ) : ℕ := 5 * (b * q + p) + 4

@[simp] theorem satBase_mod_five (x : ℕ) : satBase x % 5 = 0 := by simp [satBase]
@[simp] theorem satU_mod_five (i : ℕ) : satU i % 5 = 1 := by simp [satU]
@[simp] theorem satV_mod_five (j : ℕ) : satV j % 5 = 2 := by simp [satV]
@[simp] theorem satTC_mod_five (q a p : ℕ) : satTC q a p % 5 = 3 := by simp [satTC]
@[simp] theorem satWC_mod_five (q b p : ℕ) : satWC q b p % 5 = 4 := by simp [satWC]

@[simp] theorem satBase_div_five (x : ℕ) : satBase x / 5 = x := by simp [satBase]
@[simp] theorem satU_div_five (i : ℕ) : satU i / 5 = i := by simp [satU]; omega
@[simp] theorem satV_div_five (j : ℕ) : satV j / 5 = j := by simp [satV]; omega
@[simp] theorem satTC_div_five (q a p : ℕ) : satTC q a p / 5 = a * q + p := by simp [satTC]; omega
@[simp] theorem satWC_div_five (q b p : ℕ) : satWC q b p / 5 = b * q + p := by simp [satWC]; omega

@[simp] theorem satBase_inj {x y : ℕ} : satBase x = satBase y ↔ x = y := by simp [satBase]
@[simp] theorem satU_inj {i j : ℕ} : satU i = satU j ↔ i = j := by simp [satU]
@[simp] theorem satV_inj {i j : ℕ} : satV i = satV j ↔ i = j := by simp [satV]
@[simp] theorem satTC_one_zero_inj {a₁ a₂ : ℕ} : satTC 1 a₁ 0 = satTC 1 a₂ 0 ↔ a₁ = a₂ := by
  simp [satTC]
@[simp] theorem satWC_one_zero_inj {b₁ b₂ : ℕ} : satWC 1 b₁ 0 = satWC 1 b₂ 0 ↔ b₁ = b₂ := by
  simp [satWC]

private lemma ne_mod5 {x y : ℕ} (h : x % 5 ≠ y % 5) : x ≠ y := fun r ↦ h (r ▸ rfl)

@[simp] theorem satBase_ne_satU (x i : ℕ) : satBase x ≠ satU i := ne_mod5 (by simp)
@[simp] theorem satU_ne_satBase (i x : ℕ) : satU i ≠ satBase x := ne_mod5 (by simp)
@[simp] theorem satBase_ne_satV (x j : ℕ) : satBase x ≠ satV j := ne_mod5 (by simp)
@[simp] theorem satV_ne_satBase (j x : ℕ) : satV j ≠ satBase x := ne_mod5 (by simp)
@[simp] theorem satBase_ne_satTC (x q a p : ℕ) : satBase x ≠ satTC q a p := ne_mod5 (by simp)
@[simp] theorem satTC_ne_satBase (q a p x : ℕ) : satTC q a p ≠ satBase x := ne_mod5 (by simp)
@[simp] theorem satBase_ne_satWC (x q b p : ℕ) : satBase x ≠ satWC q b p := ne_mod5 (by simp)
@[simp] theorem satWC_ne_satBase (q b p x : ℕ) : satWC q b p ≠ satBase x := ne_mod5 (by simp)
@[simp] theorem satU_ne_satV (i j : ℕ) : satU i ≠ satV j := ne_mod5 (by simp)
@[simp] theorem satV_ne_satU (j i : ℕ) : satV j ≠ satU i := ne_mod5 (by simp)
@[simp] theorem satU_ne_satTC (i q a p : ℕ) : satU i ≠ satTC q a p := ne_mod5 (by simp)
@[simp] theorem satTC_ne_satU (q a p i : ℕ) : satTC q a p ≠ satU i := ne_mod5 (by simp)
@[simp] theorem satU_ne_satWC (i q b p : ℕ) : satU i ≠ satWC q b p := ne_mod5 (by simp)
@[simp] theorem satWC_ne_satU (q b p i : ℕ) : satWC q b p ≠ satU i := ne_mod5 (by simp)
@[simp] theorem satV_ne_satTC (j q a p : ℕ) : satV j ≠ satTC q a p := ne_mod5 (by simp)
@[simp] theorem satTC_ne_satV (q a p j : ℕ) : satTC q a p ≠ satV j := ne_mod5 (by simp)
@[simp] theorem satV_ne_satWC (j q b p : ℕ) : satV j ≠ satWC q b p := ne_mod5 (by simp)
@[simp] theorem satWC_ne_satV (q b p j : ℕ) : satWC q b p ≠ satV j := ne_mod5 (by simp)
@[simp] theorem satTC_ne_satWC (q₁ a p₁ q₂ b p₂ : ℕ) : satTC q₁ a p₁ ≠ satWC q₂ b p₂ :=
  ne_mod5 (by simp)
@[simp] theorem satWC_ne_satTC (q₁ b p₁ q₂ a p₂ : ℕ) : satWC q₁ b p₁ ≠ satTC q₂ a p₂ :=
  ne_mod5 (by simp)

private lemma mul_add_inj {q a₁ p₁ a₂ p₂ : ℕ} (h1 : p₁ < q) (h2 : p₂ < q)
    (heq : a₁ * q + p₁ = a₂ * q + p₂) : a₁ = a₂ ∧ p₁ = p₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | h | hgt
    · have : (a₁ + 1) * q ≤ a₂ * q := Nat.mul_le_mul_right q hlt; nlinarith
    · exact h
    · have : (a₂ + 1) * q ≤ a₁ * q := Nat.mul_le_mul_right q hgt; nlinarith
  subst ha; exact ⟨rfl, by omega⟩

/-- Constant renaming sending `M.I` into copy `(i, j, p)` of `I_{G, q}`
(`noniter.tex:590–591`). -/
@[expose] def CriticalModel.satEmbed {Q : Query σ} (M : CriticalModel Q) (q i j p x : ℕ) : ℕ :=
  if x = M.u then satU i
  else if x = M.v then satV j
  else if x ∈ M.satT then satTC q x p
  else if x ∈ M.satW then satWC q x p
  else satBase x

@[simp] theorem CriticalModel.satEmbed_u {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ) :
    M.satEmbed q i j p M.u = satU i := by simp [satEmbed]

@[simp] theorem CriticalModel.satEmbed_v {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ) :
    M.satEmbed q i j p M.v = satV j := by simp [satEmbed, M.uv_ne.symm]

theorem CriticalModel.satEmbed_of_mem_satT {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ)
    {x : ℕ} (hx : x ∈ M.satT) : M.satEmbed q i j p x = satTC q x p := by
  have huv := M.u_notMem_satTW
  simp [satEmbed, hx, show x ≠ M.u from fun r ↦ huv.1 (r ▸ hx),
    show x ≠ M.v from fun r ↦ huv.2.2.1 (r ▸ hx)]

theorem CriticalModel.satEmbed_of_mem_satW {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ)
    {x : ℕ} (hx : x ∈ M.satW) : M.satEmbed q i j p x = satWC q x p := by
  have huv := M.u_notMem_satTW
  have hnT : x ∉ M.satT := fun ht ↦ Finset.disjoint_left.mp M.disjoint_satT_satW ht hx
  simp [satEmbed, hx, hnT, show x ≠ M.u from fun r ↦ huv.2.1 (r ▸ hx),
    show x ≠ M.v from fun r ↦ huv.2.2.2 (r ▸ hx)]

theorem CriticalModel.satEmbed_of_notMem {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ)
    {x : ℕ} (hxu : x ≠ M.u) (hxv : x ≠ M.v) (hnT : x ∉ M.satT) (hnW : x ∉ M.satW) :
    M.satEmbed q i j p x = satBase x := by simp [satEmbed, hxu, hxv, hnT, hnW]

theorem CriticalModel.satEmbed_cases {Q : Query σ} (M : CriticalModel Q) (q i j p x : ℕ) :
    (x = M.u ∧ M.satEmbed q i j p x = satU i) ∨
    (x = M.v ∧ M.satEmbed q i j p x = satV j) ∨
    (x ≠ M.u ∧ x ≠ M.v ∧ x ∈ M.satT ∧ M.satEmbed q i j p x = satTC q x p) ∨
    (x ≠ M.u ∧ x ≠ M.v ∧ x ∈ M.satW ∧ M.satEmbed q i j p x = satWC q x p) ∨
    (x ≠ M.u ∧ x ≠ M.v ∧ x ∉ M.satT ∧ x ∉ M.satW ∧ M.satEmbed q i j p x = satBase x) := by
  by_cases hu : x = M.u
  · exact Or.inl ⟨hu, hu ▸ M.satEmbed_u q i j p⟩
  · by_cases hv : x = M.v
    · exact Or.inr (Or.inl ⟨hv, hv ▸ M.satEmbed_v q i j p⟩)
    · by_cases hT : x ∈ M.satT
      · exact Or.inr (Or.inr (Or.inl ⟨hu, hv, hT, M.satEmbed_of_mem_satT q i j p hT⟩))
      · by_cases hW : x ∈ M.satW
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv, hW, M.satEmbed_of_mem_satW q i j p hW⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hu, hv, hT, hW, M.satEmbed_of_notMem q i j p hu hv hT hW⟩)))

/-- Projection homomorphism from `I_{G, q}` back to `M.I` identifying all `u_i ↦ u`, `v_j ↦ v`,
`t_{a, p} ↦ a`, `w_{b, p} ↦ b`, and `satBase x ↦ x` (`noniter.tex:281–283`). -/
@[expose] def CriticalModel.satProj {Q : Query σ} (M : CriticalModel Q) (q z : ℕ) : ℕ :=
  if z % 5 = 0 then z / 5
  else if z % 5 = 1 then M.u
  else if z % 5 = 2 then M.v
  else (z / 5) / q

/-- Base facts of `I_{G, q}` (`noniter.tex:239–243`). -/
@[expose] def CriticalModel.satBaseFacts {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  M.rawBaseFacts.image (Fact.map satBase)

/-- Relevant saturated facts in copy `p < q` for a vertex pair `(i, j)`: type-1 saturated facts in
copy `p`, plus left saturated copies `(u_i, t_{a, p})` and right saturated copies `(w_{b, p}, v_j)`
(`noniter.tex:328–341`). -/
@[expose] def CriticalModel.satRelevantCopy {Q : Query σ} (M : CriticalModel Q) (q i j p : ℕ) :
    DBInstance σ :=
  M.rawSatType1.image (Fact.map (M.satEmbed q 0 0 p)) ∪
  M.satT.biUnion (fun a ↦ instantiateEdgeType M.edgeSig (satU i) (satTC q a p)) ∪
  M.satW.biUnion (fun b ↦ instantiateEdgeType M.edgeSig (satWC q b p) (satV j))

/-- Full `p`-th saturated copy in `I_{G, q}` (`noniter.tex:321–324`). -/
@[expose] def CriticalModel.satCopy {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q p : ℕ) : DBInstance σ :=
  M.rawSatType1.image (Fact.map (M.satEmbed q 0 0 p)) ∪
  (G.U ×ˢ M.satT).biUnion (fun ia ↦ instantiateEdgeType M.edgeSig (satU ia.1) (satTC q ia.2 p)) ∪
  (G.V ×ˢ M.satW).biUnion (fun jb ↦ instantiateEdgeType M.edgeSig (satWC q jb.2 p) (satV jb.1))

/-- All saturated facts of `I_{G, q}` across `p ∈ range q` (`noniter.tex:244–249`). -/
@[expose] def CriticalModel.satAllFacts {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q : ℕ) : DBInstance σ :=
  (Finset.range q).biUnion (M.satCopy G q)

/-- Non-saturated left-incident facts of left vertex `i ∈ G.U` in `I_{G, q}`
(`noniter.tex:250–254`). -/
@[expose] def CriticalModel.satLeftVertexFacts {Q : Query σ} (M : CriticalModel Q) (i : ℕ) :
    DBInstance σ :=
  M.rawNonSatLeft.image (Fact.map fun x ↦ if x = M.u then satU i else satBase x)

/-- Non-saturated right-incident facts of right vertex `j ∈ G.V` in `I_{G, q}`
(`noniter.tex:255–260`). -/
@[expose] def CriticalModel.satRightVertexFacts {Q : Query σ} (M : CriticalModel Q) (j : ℕ) :
    DBInstance σ :=
  M.rawNonSatRight.image (Fact.map fun x ↦ if x = M.v then satV j else satBase x)

/-- Copy of `e` placed on `(u_i, v_j)` for a bipartite edge `e = (i, j) ∈ G.E`
(`noniter.tex:261–262`). -/
@[expose] def CriticalModel.satEdgeFacts {Q : Query σ} (M : CriticalModel Q) (e : ℕ × ℕ) :
    DBInstance σ :=
  instantiateEdgeType M.edgeSig (satU e.1) (satV e.2)

/-- Combined non-base, non-saturated facts of `I_{G, q}` (the 3rd, 4th, and 5th fact classes of
`noniter.tex:250–263`). -/
@[expose] def CriticalModel.satActiveFacts {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) : DBInstance σ :=
  G.U.biUnion M.satLeftVertexFacts ∪
  G.V.biUnion M.satRightVertexFacts ∪
  G.E.biUnion M.satEdgeFacts

/-- **Definition 5.4** (`\label{def:satcoding}`, `noniter.tex:173–220`): the `q`-saturated coding
`I_{G, q}` of a bipartite graph `G = (U, V, E)` in a critical model `M`. -/
@[expose] def CriticalModel.saturatedCoding {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q : ℕ) : DBInstance σ :=
  M.satBaseFacts ∪ M.satAllFacts G q ∪ M.satActiveFacts G

theorem CriticalModel.mem_satCopy {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {q p : ℕ} {F : Fact σ} :
    F ∈ M.satCopy G q p ↔
      F ∈ M.rawSatType1.image (Fact.map (M.satEmbed q 0 0 p)) ∨
      F ∈ (G.U ×ˢ M.satT).biUnion
        (fun ia ↦ instantiateEdgeType M.edgeSig (satU ia.1) (satTC q ia.2 p)) ∨
      F ∈ (G.V ×ˢ M.satW).biUnion
        (fun jb ↦ instantiateEdgeType M.edgeSig (satWC q jb.2 p) (satV jb.1)) := by
  simp only [satCopy, Finset.mem_union]; tauto

theorem CriticalModel.mem_satAllFacts {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {q : ℕ} {F : Fact σ} :
    F ∈ M.satAllFacts G q ↔ ∃ p ∈ Finset.range q, F ∈ M.satCopy G q p := Finset.mem_biUnion

theorem CriticalModel.mem_satLeftVertexFacts {Q : Query σ} {M : CriticalModel Q} {i : ℕ}
    {F : Fact σ} :
    F ∈ M.satLeftVertexFacts i ↔
      ∃ K ∈ M.rawNonSatLeft, K.map (fun x ↦ if x = M.u then satU i else satBase x) = F :=
  Finset.mem_image

theorem CriticalModel.mem_satRightVertexFacts {Q : Query σ} {M : CriticalModel Q} {j : ℕ}
    {F : Fact σ} :
    F ∈ M.satRightVertexFacts j ↔
      ∃ K ∈ M.rawNonSatRight, K.map (fun x ↦ if x = M.v then satV j else satBase x) = F :=
  Finset.mem_image

theorem CriticalModel.mem_satEdgeFacts {Q : Query σ} {M : CriticalModel Q} {e : ℕ × ℕ}
    {F : Fact σ} :
    F ∈ M.satEdgeFacts e ↔ F ∈ instantiateEdgeType M.edgeSig (satU e.1) (satV e.2) := Iff.rfl

theorem CriticalModel.mem_satActiveFacts {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {F : Fact σ} :
    F ∈ M.satActiveFacts G ↔
      F ∈ G.U.biUnion M.satLeftVertexFacts ∨ F ∈ G.V.biUnion M.satRightVertexFacts ∨
      F ∈ G.E.biUnion M.satEdgeFacts := by simp only [satActiveFacts, Finset.mem_union]; tauto

theorem CriticalModel.mem_saturatedCoding {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {q : ℕ} {F : Fact σ} :
    F ∈ M.saturatedCoding G q ↔
      F ∈ M.satBaseFacts ∨ F ∈ M.satAllFacts G q ∨ F ∈ M.satActiveFacts G := by
  simp only [saturatedCoding, Finset.mem_union]; tauto

/-! ### Disjointness and cardinalities of the 5-way fact partition -/

theorem mod5_satBase {Q : Query σ} (F : Fact σ) {M : CriticalModel Q}
    (hF : F ∈ M.satBaseFacts) :
    F.fst % 5 = 0 ∧ F.snd % 5 = 0 := by
  obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hF
  simp

theorem mod5_satCopy {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph} {q p : ℕ}
    (hp : p < q) {F : Fact σ} (hF : F ∈ M.satCopy G q p) :
    (F.fst % 5 ∈ ({3, 4} : Finset ℕ) ∧ (F.fst / 5) % q = p) ∨
    (F.snd % 5 ∈ ({3, 4} : Finset ℕ) ∧ (F.snd / 5) % q = p) := by
  have hmod (a : ℕ) : (a * q + p) % q = p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  simp only [CriticalModel.satCopy, Finset.mem_union] at hF
  rcases hF with (h1 | h2) | h3
  · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, hnu, hnv, htw⟩ := Finset.mem_filter.mp hK
    simp only [CriticalModel.usesSatTW, decide_eq_true_eq] at htw
    have hnu1 : K.fst ≠ M.u := fun r ↦ hnu (Or.inl r.symm)
    have hnv1 : K.fst ≠ M.v := fun r ↦ hnv (Or.inl r.symm)
    have hnu2 : K.snd ≠ M.u := fun r ↦ hnu (Or.inr r.symm)
    have hnv2 : K.snd ≠ M.v := fun r ↦ hnv (Or.inr r.symm)
    have nTW := Finset.disjoint_left.mp M.disjoint_satT_satW
    rcases htw with h | h | h | h
    · exact Or.inl (by simp [CriticalModel.satEmbed, hnu1, hnv1, h, hmod])
    · have hnT : K.fst ∉ M.satT := fun ht ↦ nTW ht h
      exact Or.inl (by simp [CriticalModel.satEmbed, hnu1, hnv1, hnT, h, hmod])
    · exact Or.inr (by simp [CriticalModel.satEmbed, hnu2, hnv2, h, hmod])
    · have hnT : K.snd ∉ M.satT := fun ht ↦ nTW ht h
      exact Or.inr (by simp [CriticalModel.satEmbed, hnu2, hnv2, hnT, h, hmod])
  · obtain ⟨⟨i, a⟩, _, hFi⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFi
    · exact Or.inl (by simp [hmod])
    · exact Or.inr (by simp [hmod])
  · obtain ⟨⟨j, b⟩, _, hFj⟩ := Finset.mem_biUnion.mp h3
    obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFj
    · exact Or.inr (by simp [hmod])
    · exact Or.inl (by simp [hmod])

theorem mod5_satCopy_not_opp {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {q p : ℕ} {F : Fact σ} (hF : F ∈ M.satCopy G q p) :
    F.fst % 5 ∈ ({3, 4} : Finset ℕ) → F.snd % 5 ∈ ({3, 4} : Finset ℕ) →
      (F.fst / 5) % q = (F.snd / 5) % q := by
  simp only [CriticalModel.satCopy, Finset.mem_union] at hF
  rcases hF with (h1 | h2) | h3
  · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
    intro m1 m2
    have hval (x : ℕ) (hm : M.satEmbed q 0 0 p x % 5 ∈ ({3, 4} : Finset ℕ)) :
        (M.satEmbed q 0 0 p x / 5) % q = p % q := by
      simp only [CriticalModel.satEmbed] at hm ⊢
      split_ifs at hm ⊢ <;> simp only [satU, satV, satTC, satWC, satBase, Finset.mem_insert,
        Finset.mem_singleton] at hm ⊢ <;> (try omega)
      · rw [show (5 * (x * q + p) + 3) / 5 = x * q + p by omega, Nat.mul_comm, Nat.mul_add_mod]
      · rw [show (5 * (x * q + p) + 4) / 5 = x * q + p by omega, Nat.mul_comm, Nat.mul_add_mod]
    exact (hval K.fst m1).trans (hval K.snd m2).symm
  · obtain ⟨⟨i, a⟩, _, hFi⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFi <;> simp [satU, satTC]
  · obtain ⟨⟨j, b⟩, _, hFj⟩ := Finset.mem_biUnion.mp h3
    obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFj <;> simp [satV, satWC]

theorem mod5_satLeft {Q : Query σ} {M : CriticalModel Q} {i : ℕ} {F : Fact σ}
    (hF : F ∈ M.satLeftVertexFacts i) :
    (F.fst = satU i ∧ (F.snd = satU i ∨ F.snd % 5 = 0)) ∨
    (F.snd = satU i ∧ F.fst % 5 = 0) := by
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨_, hKu, _⟩ := mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK).1
  simp only [Fact.map_fst, Fact.map_snd]
  rcases hKu with h1 | h2
  · rw [← h1, ite_eq_left rfl]
    by_cases hs : K.snd = M.u <;> simp [hs]
  · rw [← h2, ite_eq_left rfl]
    by_cases hf : K.fst = M.u <;> simp [hf]

theorem mod5_satRight {Q : Query σ} {M : CriticalModel Q} {j : ℕ} {F : Fact σ}
    (hF : F ∈ M.satRightVertexFacts j) :
    (F.fst = satV j ∧ (F.snd = satV j ∨ F.snd % 5 = 0)) ∨
    (F.snd = satV j ∧ F.fst % 5 = 0) := by
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨_, hKv, _⟩ := mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK).1
  simp only [Fact.map_fst, Fact.map_snd]
  rcases hKv with h1 | h2
  · rw [← h1, ite_eq_left rfl]
    by_cases hs : K.snd = M.v <;> simp [hs]
  · rw [← h2, ite_eq_left rfl]
    by_cases hf : K.fst = M.v <;> simp [hf]

theorem mod5_satEdge {Q : Query σ} {M : CriticalModel Q} {e : ℕ × ℕ} {F : Fact σ}
    (hF : F ∈ M.satEdgeFacts e) :
    (F.fst = satU e.1 ∧ F.snd = satV e.2) ∨ (F.fst = satV e.2 ∧ F.snd = satU e.1) := by
  obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hF <;> simp

theorem CriticalModel.satPartition_disjoint {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (q : ℕ) :
    Disjoint M.satBaseFacts (M.satAllFacts G q) ∧
    Disjoint (M.satBaseFacts ∪ M.satAllFacts G q) (M.satActiveFacts G) ∧
    (Finset.range q : Set ℕ).PairwiseDisjoint (M.satCopy G q) := by
  have hmod_act {F : Fact σ} (hF : F ∈ M.satActiveFacts G) :
      F.fst % 5 ∈ ({0, 1, 2} : Finset ℕ) ∧ F.snd % 5 ∈ ({0, 1, 2} : Finset ℕ) ∧
      ¬ (F.fst % 5 = 0 ∧ F.snd % 5 = 0) := by
    simp only [satActiveFacts, Finset.mem_union] at hF
    rcases hF with (hL | hR) | hE
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
      rcases mod5_satLeft hi with ⟨h1, h2 | h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2, satU]
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
      rcases mod5_satRight hj with ⟨h1, h2 | h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2, satV]
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
      rcases mod5_satEdge he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, satU, satV]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro F hB hS
    obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
    have ⟨b1, b2⟩ := mod5_satBase F hB
    rcases mod5_satCopy (Finset.mem_range.mp hp) hFp with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [b1, b2] at h
  · rw [Finset.disjoint_left]; intro F hBS hA
    obtain ⟨a1, a2, an0⟩ := hmod_act hA
    rcases Finset.mem_union.mp hBS with hB | hS
    · exact an0 (mod5_satBase F hB)
    · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
      rcases mod5_satCopy (Finset.mem_range.mp hp) hFp with ⟨h, _⟩ | ⟨h, _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at a1 h; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at a2 h; omega
  · intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    have h₁ := Finset.mem_range.mp hp₁; have h₂ := Finset.mem_range.mp hp₂
    rcases mod5_satCopy h₁ h1 with ⟨m1, e1⟩ | ⟨m1, e1⟩ <;>
      rcases mod5_satCopy h₂ h2 with ⟨m2, e2⟩ | ⟨m2, e2⟩
    · exact hne (e1.symm.trans e2)
    · exact hne (e1.symm.trans ((mod5_satCopy_not_opp h2 m1 m2).trans e2))
    · exact hne (e1.symm.trans ((mod5_satCopy_not_opp h2 m2 m1).symm.trans e2))
    · exact hne (e1.symm.trans e2)

theorem CriticalModel.satActive_cards {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph) :
    (∀ i, (M.satLeftVertexFacts i).card = M.rawNonSatLeft.card) ∧
    (∀ j, (M.satRightVertexFacts j).card = M.rawNonSatRight.card) ∧
    (∀ e, (M.satEdgeFacts e).card = Q.criticalWeight) ∧
    (M.satActiveFacts G).card =
      M.rawNonSatLeft.card * G.U.card + M.rawNonSatRight.card * G.V.card +
        Q.criticalWeight * G.E.card := by
  have hcL (i : ℕ) : (M.satLeftVertexFacts i).card = M.rawNonSatLeft.card := by
    refine Finset.card_image_of_injOn fun F₁ _ F₂ _ heq ↦ ?_
    have hinj {x y : ℕ} (h : (if x = M.u then satU i else satBase x) =
        if y = M.u then satU i else satBase y) : x = y := by
      split_ifs at h <;> simp_all
    simp only [Fact.ext_iff, Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
    exact Fact.ext heq.1 (hinj heq.2.1) (hinj heq.2.2)
  have hcR (j : ℕ) : (M.satRightVertexFacts j).card = M.rawNonSatRight.card := by
    refine Finset.card_image_of_injOn fun F₁ _ F₂ _ heq ↦ ?_
    have hinj {x y : ℕ} (h : (if x = M.v then satV j else satBase x) =
        if y = M.v then satV j else satBase y) : x = y := by
      split_ifs at h <;> simp_all
    simp only [Fact.ext_iff, Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
    exact Fact.ext heq.1 (hinj heq.2.1) (hinj heq.2.2)
  have hcE (e : ℕ × ℕ) : (M.satEdgeFacts e).card = Q.criticalWeight := by
    rw [satEdgeFacts, card_instantiateEdgeType (by simp [satU, satV]; omega), M.card_edgeSig]
  have hu1 (i : ℕ) : satU i % 5 = 1 := by simp [satU]
  have hv2 (j : ℕ) : satV j % 5 = 2 := by simp [satV]
  have hL1 {i : ℕ} {F : Fact σ} (h : F ∈ M.satLeftVertexFacts i) :
      (F.fst = satU i ∨ F.snd = satU i) ∧ F.fst % 5 ≠ 2 ∧ F.snd % 5 ≠ 2 := by
    rcases mod5_satLeft h with ⟨a, b | b⟩ | ⟨b, a⟩ <;>
      refine ⟨by tauto, ?_, ?_⟩ <;> simp [a, b, satU]
  have hR2 {j : ℕ} {F : Fact σ} (h : F ∈ M.satRightVertexFacts j) :
      (F.fst = satV j ∨ F.snd = satV j) ∧ F.fst % 5 ≠ 1 ∧ F.snd % 5 ≠ 1 := by
    rcases mod5_satRight h with ⟨a, b | b⟩ | ⟨b, a⟩ <;>
      refine ⟨by tauto, ?_, ?_⟩ <;> simp [a, b, satV]
  have hdL : (G.U : Set ℕ).PairwiseDisjoint M.satLeftVertexFacts :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases (hL1 h1).1 with a | a <;> rcases (hL1 h2).1 with c | c
      · simp only [satU] at a c; omega
      · rcases mod5_satLeft h2 with ⟨d, _⟩ | ⟨_, d⟩ <;> simp only [a, satU] at d <;> omega
      · rcases mod5_satLeft h1 with ⟨b, _⟩ | ⟨_, b⟩ <;> simp only [c, satU] at b <;> omega
      · simp only [satU] at a c; omega
  have hdR : (G.V : Set ℕ).PairwiseDisjoint M.satRightVertexFacts :=
    fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases (hR2 h1).1 with a | a <;> rcases (hR2 h2).1 with c | c
      · simp only [satV] at a c; omega
      · rcases mod5_satRight h2 with ⟨d, _⟩ | ⟨_, d⟩ <;> simp only [a, satV] at d <;> omega
      · rcases mod5_satRight h1 with ⟨b, _⟩ | ⟨_, b⟩ <;> simp only [c, satV] at b <;> omega
      · simp only [satV] at a c; omega
  have hdE : (G.E : Set (ℕ × ℕ)).PairwiseDisjoint M.satEdgeFacts :=
    fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases mod5_satEdge h1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases mod5_satEdge h2 with ⟨c, d⟩ | ⟨c, d⟩ <;>
        simp only [satU, satV] at a b c d <;>
        [exact hne (Prod.ext (by omega) (by omega)); omega; omega;
         exact hne (Prod.ext (by omega) (by omega))]
  have hdLR : Disjoint (G.U.biUnion M.satLeftVertexFacts) (G.V.biUnion M.satRightVertexFacts) :=
    Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      rcases (hR2 hj).1 with c | c
      · exact (hL1 hi).2.1 (c ▸ hv2 j)
      · exact (hL1 hi).2.2 (c ▸ hv2 j)
  have hdLRE : Disjoint (G.U.biUnion M.satLeftVertexFacts ∪ G.V.biUnion M.satRightVertexFacts)
      (G.E.biUnion M.satEdgeFacts) :=
    Finset.disjoint_left.mpr fun F h12 hE ↦ by
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
      rcases Finset.mem_union.mp h12 with hL | hR
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
        rcases mod5_satEdge he with ⟨_, d⟩ | ⟨c, _⟩
        · exact (hL1 hi).2.2 (d ▸ hv2 e.2)
        · exact (hL1 hi).2.1 (c ▸ hv2 e.2)
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
        rcases mod5_satEdge he with ⟨c, _⟩ | ⟨_, d⟩
        · exact (hR2 hj).2.1 (c ▸ hu1 e.1)
        · exact (hR2 hj).2.2 (d ▸ hu1 e.1)
  refine ⟨hcL, hcR, hcE, ?_⟩
  rw [satActiveFacts, Finset.card_union_of_disjoint hdLRE, Finset.card_union_of_disjoint hdLR,
    Finset.card_biUnion hdL, Finset.card_biUnion hdR, Finset.card_biUnion hdE]
  simp [hcL, hcR, hcE, Nat.mul_comm]

/-! ### Proposition 5.5: Ill-formed subinstances violate `Q` (`noniter.tex:275–288`) -/

/-- A subinstance `J ⊆ I_{G, q}` is **well-formed** if it contains all base facts
(`noniter.tex:271–272`). -/
@[expose] def CriticalModel.IsWellFormedSat {Q : Query σ} (M : CriticalModel Q)
    (J : DBInstance σ) : Prop := M.satBaseFacts ⊆ J

/-- A subinstance `J ⊆ I_{G, q}` is **ill-formed** if it misses at least one base fact
(`noniter.tex:271–272`). -/
@[expose] def CriticalModel.IsIllFormedSat {Q : Query σ} (M : CriticalModel Q)
    (J : DBInstance σ) : Prop := ¬ M.IsWellFormedSat J

/-- **Proposition 5.5** (`\label{prp:badill2}`, `noniter.tex:275–288`): for `q > 0`, no ill-formed
subinstance `J ⊆ I_{G, q}` satisfies a homomorphism-closed query `Q`. -/
theorem CriticalModel.not_query_of_isIllFormed {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) {G : BipartiteGraph} {q : ℕ} (hq : 0 < q)
    {J : DBInstance σ} (hJ : J ⊆ M.saturatedCoding G q) (hill : M.IsIllFormedSat J) :
    ¬ Q J := by
  obtain ⟨Fb, hFb, hFb_not⟩ := Finset.not_subset.mp hill
  obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hFb
  obtain ⟨hF₀I, _, _, _⟩ := Finset.mem_filter.mp hF₀
  have hproj_base (x : ℕ) : M.satProj q (satBase x) = x := by simp [satProj, satBase]
  have hproj_U (i : ℕ) : M.satProj q (satU i) = M.u := by simp [satProj, satU]
  have hproj_V (j : ℕ) : M.satProj q (satV j) = M.v := by simp [satProj, satV]
  have hproj_T (a p : ℕ) (hp : p < q) : M.satProj q (satTC q a p) = a := by
    have h1 : (5 * (a * q + p) + 3) % 5 = 3 := by omega
    have h2 : (5 * (a * q + p) + 3) / 5 = a * q + p := by omega
    have h3 : (a * q + p) / q = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hp, add_zero]
    simp [satProj, satTC, h1, h2, h3]
  have hproj_W (b p : ℕ) (hp : p < q) : M.satProj q (satWC q b p) = b := by
    have h1 : (5 * (b * q + p) + 4) % 5 = 4 := by omega
    have h2 : (5 * (b * q + p) + 4) / 5 = b * q + p := by omega
    have h3 : (b * q + p) / q = b := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hp, add_zero]
    simp [satProj, satWC, h1, h2, h3]
  have hproj_emb (p : ℕ) (hp : p < q) (x : ℕ) : M.satProj q (M.satEmbed q 0 0 p x) = x := by
    simp only [satEmbed]
    split_ifs with h1 h2 h3 h4
    · rw [h1, hproj_U]
    · rw [h2, hproj_V]
    · exact hproj_T x p hp
    · exact hproj_W x p hp
    · exact hproj_base x
  have hhom : HasHom J (M.I.erase F₀) := by
    refine ⟨M.satProj q, fun F hFJ ↦ ?_⟩
    have hFC := hJ hFJ
    have hne : F.map (M.satProj q) ≠ F₀ := by
      intro heq
      have hFC' := hFC
      simp only [saturatedCoding, satActiveFacts, Finset.mem_union] at hFC'
      rcases hFC' with (hB | hS) | ((hL | hR) | hE)
      · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hB
        have hm : (K.map satBase).map (M.satProj q) = K :=
          Fact.ext rfl (hproj_base K.fst) (hproj_base K.snd)
        exact hFb_not (hm.symm.trans heq ▸ hFJ)
      · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
        have hp' := Finset.mem_range.mp hp
        have hbad : M.usesSatTW (F.map (M.satProj q)) = true := by
          simp only [satCopy, Finset.mem_union] at hFp
          rcases hFp with (h1 | h2) | h3
          · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
            have hm : (K.map (M.satEmbed q 0 0 p)).map (M.satProj q) = K :=
              Fact.ext rfl (hproj_emb p hp' K.fst) (hproj_emb p hp' K.snd)
            rw [hm]; exact (Finset.mem_filter.mp hK).2.2.2
          · obtain ⟨⟨i, a⟩, hia, hFi⟩ := Finset.mem_biUnion.mp h2
            have ha := (Finset.mem_product.mp hia).2
            obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFi <;>
              simp [usesSatTW, hproj_T a p hp', ha]
          · obtain ⟨⟨j, b⟩, hjb, hFj⟩ := Finset.mem_biUnion.mp h3
            have hb := (Finset.mem_product.mp hjb).2
            obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFj <;>
              simp [usesSatTW, hproj_W b p hp', hb]
        rw [heq, (Finset.mem_filter.mp hF₀).2.2.2] at hbad; cases hbad
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
        have hu : (F.map (M.satProj q)).Uses M.u := by
          rcases mod5_satLeft hi with ⟨a, _⟩ | ⟨a, _⟩
          · exact Or.inl (by simp [a, hproj_U])
          · exact Or.inr (by simp [a, hproj_U])
        exact (Finset.mem_filter.mp hF₀).2.1 (heq ▸ hu)
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
        have hv : (F.map (M.satProj q)).Uses M.v := by
          rcases mod5_satRight hj with ⟨a, _⟩ | ⟨a, _⟩
          · exact Or.inl (by simp [a, hproj_V])
          · exact Or.inr (by simp [a, hproj_V])
        exact (Finset.mem_filter.mp hF₀).2.2.1 (heq ▸ hv)
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
        have hu : (F.map (M.satProj q)).Uses M.u := by
          rcases mod5_satEdge he with ⟨a, _⟩ | ⟨_, a⟩
          · exact Or.inl (by simp [a, hproj_U])
          · exact Or.inr (by simp [a, hproj_U])
        exact (Finset.mem_filter.mp hF₀).2.1 (heq ▸ hu)
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    simp only [saturatedCoding, satActiveFacts, Finset.mem_union] at hFC
    rcases hFC with (hB | hS) | ((hL | hR) | hE)
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hB
      have hm : (K.map satBase).map (M.satProj q) = K :=
        Fact.ext rfl (hproj_base K.fst) (hproj_base K.snd)
      rw [hm]; exact (Finset.mem_filter.mp hK).1
    · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
      have hp' := Finset.mem_range.mp hp
      simp only [satCopy, Finset.mem_union] at hFp
      rcases hFp with (h1 | h2) | h3
      · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
        have hm : (K.map (M.satEmbed q 0 0 p)).map (M.satProj q) = K :=
          Fact.ext rfl (hproj_emb p hp' K.fst) (hproj_emb p hp' K.snd)
        rw [hm]; exact (Finset.mem_filter.mp hK).1
      · obtain ⟨⟨i, a⟩, hia, hFi⟩ := Finset.mem_biUnion.mp h2
        have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hia).2).1
        have hta : edgeType M.I M.u a = M.edgeSig := (Finset.mem_filter.mp ha).2.2.1.2
        exact map_mem_of_edgeType_subset (by rw [hproj_U, hproj_T a p hp', hta]) hFi
      · obtain ⟨⟨j, b⟩, hjb, hFj⟩ := Finset.mem_biUnion.mp h3
        have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hjb).2).1
        have htb : edgeType M.I b M.v = M.edgeSig := (Finset.mem_filter.mp hb).2.2.1.2
        exact map_mem_of_edgeType_subset (by rw [hproj_W b p hp', hproj_V, htb]) hFj
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hi
      have hmap (x : ℕ) : M.satProj q (if x = M.u then satU i else satBase x) = x := by
        split_ifs with h <;> simp [h, hproj_U, hproj_base]
      have hm : (K.map fun x ↦ if x = M.u then satU i else satBase x).map (M.satProj q) = K :=
        Fact.ext rfl (hmap K.fst) (hmap K.snd)
      rw [hm]; exact (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK).1).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hj
      have hmap (x : ℕ) : M.satProj q (if x = M.v then satV j else satBase x) = x := by
        split_ifs with h <;> simp [h, hproj_V, hproj_base]
      have hm : (K.map fun x ↦ if x = M.v then satV j else satBase x).map (M.satProj q) = K :=
        Fact.ext rfl (hmap K.fst) (hmap K.snd)
      rw [hm]; exact (mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK).1).1
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
      exact map_mem_of_edgeType_subset (by rw [hproj_U, hproj_V]; exact Finset.Subset.rfl) he
  exact fun hQJ ↦ M.minimal.2 (Finset.erase_ssubset hF₀I) (hQ hQJ hhom)

/-! ### Definition 5.6 & Lemma 5.7: Saturation index, validity, and negligible invalidity -/

/-- **Definition 5.6** (`noniter.tex:325–341`): `J` is **valid** for saturation index
`ι : ℕ × ℕ → ℕ` (into `range q`) if for every `(i, j) ∈ G.U × G.V`, `ι (i, j) < q` and `J`
contains all relevant facts `M.satRelevantCopy q i j (ι (i, j))` of copy `ι (i, j)`. -/
@[expose] def CriticalModel.IsValidFor {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q : ℕ) (ι : ℕ × ℕ → ℕ) (J : DBInstance σ) : Prop :=
  ∀ i ∈ G.U, ∀ j ∈ G.V, ι (i, j) < q ∧ M.satRelevantCopy q i j (ι (i, j)) ⊆ J

/-- A subinstance `J` is **valid** if it is valid for some saturation index `ι`
(`noniter.tex:346–348`). -/
@[expose] def CriticalModel.IsValidSat {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q : ℕ) (J : DBInstance σ) : Prop := ∃ ι : ℕ × ℕ → ℕ, M.IsValidFor G q ι J

/-- A subinstance `J` is **invalid** if it is not valid (`noniter.tex:346–348`). -/
@[expose] def CriticalModel.IsInvalidSat {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (q : ℕ) (J : DBInstance σ) : Prop := ¬ M.IsValidSat G q J

/-- Every relevant copy `M.satRelevantCopy q i j p` (`i ∈ G.U, j ∈ G.V, p < q`) is contained in
`M.satCopy G q p` and has cardinality at most `M.I.card` (`noniter.tex:454–459`). -/
theorem CriticalModel.satRelevantCopy_subset_and_card {Q : Query σ} (M : CriticalModel Q)
    {G : BipartiteGraph} {q i j p : ℕ} (hi : i ∈ G.U) (hj : j ∈ G.V) :
    M.satRelevantCopy q i j p ⊆ M.satCopy G q p ∧
    (M.satRelevantCopy q i j p).card ≤ M.I.card := by
  refine ⟨fun F hF ↦ ?_, ?_⟩
  · simp only [satRelevantCopy, Finset.mem_union] at hF
    rcases hF with (h1 | h2) | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · obtain ⟨a, ha, hFa⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(i, a), Finset.mem_product.mpr ⟨hi, ha⟩, hFa⟩))
    · obtain ⟨b, hb, hFb⟩ := Finset.mem_biUnion.mp h3
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(j, b), Finset.mem_product.mpr ⟨hj, hb⟩, hFb⟩)
  · let rawRel : DBInstance σ :=
      M.rawSatType1 ∪ M.satT.biUnion (coveringFacts M.I M.u) ∪
      M.satW.biUnion (fun b ↦ coveringFacts M.I b M.v)
    have hsubI : rawRel ⊆ M.I := fun F hF ↦ by
      simp only [rawRel, Finset.mem_union] at hF
      rcases hF with (h1 | h2) | h3
      · exact (Finset.mem_filter.mp h1).1
      · obtain ⟨a, _, hFa⟩ := Finset.mem_biUnion.mp h2; exact coveringFacts_subset _ _ _ hFa
      · obtain ⟨b, _, hFb⟩ := Finset.mem_biUnion.mp h3; exact coveringFacts_subset _ _ _ hFb
    have hsurj : M.satRelevantCopy q i j p ⊆ rawRel.image (Fact.map (M.satEmbed q i j p)) := by
      have hnTW := Finset.disjoint_left.mp M.disjoint_satT_satW
      have huvTW := M.u_notMem_satTW
      intro F hF
      simp only [satRelevantCopy, Finset.mem_union] at hF
      rcases hF with (h1 | h2) | h3
      · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, hnu, hnv, _⟩ := Finset.mem_filter.mp hK
        have h1' : M.satEmbed q i j p K.fst = M.satEmbed q 0 0 p K.fst := by
          simp [satEmbed, show K.fst ≠ M.u from fun r ↦ hnu (Or.inl r.symm),
            show K.fst ≠ M.v from fun r ↦ hnv (Or.inl r.symm)]
        have h2' : M.satEmbed q i j p K.snd = M.satEmbed q 0 0 p K.snd := by
          simp [satEmbed, show K.snd ≠ M.u from fun r ↦ hnu (Or.inr r.symm),
            show K.snd ≠ M.v from fun r ↦ hnv (Or.inr r.symm)]
        exact Finset.mem_image.mpr ⟨K, Finset.mem_union_left _ (Finset.mem_union_left _ hK),
          Fact.map_congr h1' h2'⟩
      · obtain ⟨a, ha, hFa⟩ := Finset.mem_biUnion.mp h2
        have ha_cp := (Finset.mem_filter.mp ha).1
        have hta : edgeType M.I M.u a = M.edgeSig := (Finset.mem_filter.mp ha_cp).2.2.1.2
        have hne_au : a ≠ M.u := fun r ↦ huvTW.1 (r ▸ ha)
        have hne_av : a ≠ M.v := fun r ↦ huvTW.2.2.1 (r ▸ ha)
        have heu : M.satEmbed q i j p M.u = satU i := by simp [satEmbed]
        have hea : M.satEmbed q i j p a = satTC q a p := by simp [satEmbed, hne_au, hne_av, ha]
        rw [← heu, ← hea, ← hta, ← map_instantiateEdgeType, instantiateEdgeType_edgeType] at hFa
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hFa
        exact Finset.mem_image.mpr ⟨K, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, ha, hK⟩)), rfl⟩
      · obtain ⟨b, hb, hFb⟩ := Finset.mem_biUnion.mp h3
        have hb_cp := (Finset.mem_filter.mp hb).1
        have htb : edgeType M.I b M.v = M.edgeSig := (Finset.mem_filter.mp hb_cp).2.2.1.2
        have hne_bu : b ≠ M.u := fun r ↦ huvTW.2.1 (r ▸ hb)
        have hne_bv : b ≠ M.v := fun r ↦ huvTW.2.2.2 (r ▸ hb)
        have hnT : b ∉ M.satT := fun ht ↦ hnTW ht hb
        have heb : M.satEmbed q i j p b = satWC q b p := by
          simp [satEmbed, hne_bu, hne_bv, hnT, hb]
        have hev : M.satEmbed q i j p M.v = satV j := by simp [satEmbed, M.uv_ne.symm]
        rw [← heb, ← hev, ← htb, ← map_instantiateEdgeType, instantiateEdgeType_edgeType] at hFb
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hFb
        exact Finset.mem_image.mpr ⟨K, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨b, hb, hK⟩), rfl⟩
    exact (Finset.card_le_card hsurj).trans
      (Finset.card_image_le.trans (Finset.card_le_card hsubI))

/-- Explicit degree-3 saturation polynomial `P_M(χ) = χ^2 * (2^{|I|} * ((|I| + 2) * χ + 2))`
depending only on `|M.I|` for Lemma 5.7 (`noniter.tex:367–374`). -/
noncomputable def CriticalModel.satPoly {Q : Query σ} (M : CriticalModel Q) : Polynomial ℕ :=
  X ^ 2 * (C (2 ^ M.I.card * (M.I.card + 2)) * X + C (2 * 2 ^ M.I.card))

theorem CriticalModel.satPoly_eval {Q : Query σ} (M : CriticalModel Q) (χ : ℕ) :
    M.satPoly.eval χ = χ * χ * (2 ^ M.I.card * ((M.I.card + 2) * χ + 2)) := by
  simp [satPoly]; ring

/-- Number of invalid subinstances of `A` with respect to `(G, q)`. -/
noncomputable def CriticalModel.invalidSatCount {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (q : ℕ) (A : DBInstance σ) : ℕ := by
  classical
  exact (A.powerset.filter (M.IsInvalidSat G q)).card

/-- Characterization of `M.invalidSatCount G q A` under any decidability witness. -/
theorem CriticalModel.invalidSatCount_eq_card_filter {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (q : ℕ) (A : DBInstance σ) [DecidablePred (M.IsInvalidSat G q)] :
    M.invalidSatCount G q A = (A.powerset.filter (M.IsInvalidSat G q)).card := by
  unfold invalidSatCount
  congr 1; ext; simp

/-- Proportion of invalid saturated subsets (equal to the proportion of invalid subinstances of
`I_{G, q}`, since validity depends only on `M.satAllFacts G q`). -/
theorem CriticalModel.invalid_satAll_lt {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (_hnonempty : 0 < G.U.card + G.V.card + G.E.card) :
    let χ := G.U.card + G.V.card + G.E.card
    let q := M.satPoly.eval χ
    let S := M.satAllFacts G q
    ((M.invalidSatCount G q S : ℚ) / (2 : ℚ) ^ S.card) <
      (1 / 2 : ℚ) ^ (χ * M.I.card + 1) := by
  classical
  intro χ q S
  rw [M.invalidSatCount_eq_card_filter]
  set s := M.I.card
  set q' := 2 ^ s * ((s + 2) * χ + 2)
  have hq_eq : q = χ * χ * q' := M.satPoly_eval χ
  have hUV_le : G.U.card * G.V.card ≤ χ * χ :=
    Nat.mul_le_mul (by dsimp [χ]; omega) (by dsimp [χ]; omega)
  by_cases hUV0 : G.U.card * G.V.card = 0
  · -- Either `G.U = ∅` or `G.V = ∅`, so EVERY subset is vacuously valid!
    have hfilt0 : S.powerset.filter (M.IsInvalidSat G q) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun J hJ ↦ (Finset.mem_filter.mp hJ).2
        ⟨fun _ ↦ 0, fun i hi j hj ↦ ?_⟩
      rcases Nat.mul_eq_zero.mp hUV0 with hU | hV
      · exact absurd hi (by rw [Finset.card_eq_zero.mp hU]; simp)
      · exact absurd hj (by rw [Finset.card_eq_zero.mp hV]; simp)
    rw [hfilt0, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · -- Routine-subinstance analysis (`noniter.tex:383–507`)
    have hs_pos : 0 < s := Finset.card_pos.mpr M.tight.1.1.2 |>
      fun h ↦ h.trans_le (Finset.card_le_card (coveringFacts_subset _ _ _))
    set us := G.U.sort (· ≤ ·)
    set vs := G.V.sort (· ≤ ·)
    let pairIdx (ij : ℕ × ℕ) : ℕ := us.idxOf ij.1 * G.V.card + vs.idxOf ij.2
    have hpair_lt : ∀ ij ∈ G.U ×ˢ G.V, pairIdx ij < G.U.card * G.V.card := fun ⟨i, j⟩ hij ↦ by
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have h1 : us.idxOf i < G.U.card := by
        simpa [us] using List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hi)
      have h2 : vs.idxOf j < G.V.card := by
        simpa [vs] using List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hj)
      have : (us.idxOf i + 1) * G.V.card ≤ G.U.card * G.V.card := Nat.mul_le_mul_right _ h1
      dsimp [pairIdx]; nlinarith
    have hpair_inj : ∀ ij₁ ∈ G.U ×ˢ G.V, ∀ ij₂ ∈ G.U ×ˢ G.V,
        pairIdx ij₁ = pairIdx ij₂ → ij₁ = ij₂ := fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ by
      obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp h₂
      have k1 : vs.idxOf j₁ < G.V.card := by
        simpa [vs] using List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hj₁)
      have k2 : vs.idxOf j₂ < G.V.card := by
        simpa [vs] using List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hj₂)
      obtain ⟨eu, ev⟩ := mul_add_inj k1 k2 heq
      have hu : i₁ = i₂ := by
        have g1 : us[us.idxOf i₁]'(List.idxOf_lt_length_iff.mpr
          ((Finset.mem_sort (· ≤ ·)).mpr hi₁)) = i₁ := List.getElem_idxOf _
        have g2 : us[us.idxOf i₂]'(List.idxOf_lt_length_iff.mpr
          ((Finset.mem_sort (· ≤ ·)).mpr hi₂)) = i₂ := List.getElem_idxOf _
        rw [← g1, ← g2]; simp [eu]
      have hv : j₁ = j₂ := by
        have g1 : vs[vs.idxOf j₁]'(List.idxOf_lt_length_iff.mpr
          ((Finset.mem_sort (· ≤ ·)).mpr hj₁)) = j₁ := List.getElem_idxOf _
        have g2 : vs[vs.idxOf j₂]'(List.idxOf_lt_length_iff.mpr
          ((Finset.mem_sort (· ≤ ·)).mpr hj₂)) = j₂ := List.getElem_idxOf _
        rw [← g1, ← g2]; simp [ev]
      exact Prod.ext hu hv
    let slot (ij : ℕ × ℕ) (t : ℕ) : ℕ := pairIdx ij * q' + t
    have hslot_lt : ∀ ij ∈ G.U ×ˢ G.V, ∀ t < q', slot ij t < q := fun ij hij t ht ↦ by
      have hp := hpair_lt ij hij
      have h1 : (pairIdx ij + 1) * q' ≤ (G.U.card * G.V.card) * q' := Nat.mul_le_mul_right q' hp
      have h2 : (G.U.card * G.V.card) * q' ≤ χ * χ * q' := Nat.mul_le_mul_right q' hUV_le
      dsimp [slot]; rw [hq_eq]; nlinarith
    let relAt (ij : ℕ × ℕ) (t : ℕ) : DBInstance σ := M.satRelevantCopy q ij.1 ij.2 (slot ij t)
    have hrel_disj : ∀ ij₁ ∈ G.U ×ˢ G.V, ∀ t₁ ∈ Finset.range q',
        ∀ ij₂ ∈ G.U ×ˢ G.V, ∀ t₂ ∈ Finset.range q',
        (ij₁, t₁) ≠ (ij₂, t₂) → Disjoint (relAt ij₁ t₁) (relAt ij₂ t₂) := by
      intro ij₁ h₁ t₁ ht₁ ij₂ h₂ t₂ ht₂ hne
      have hs_ne : slot ij₁ t₁ ≠ slot ij₂ t₂ := fun hs ↦ hne <| by
        obtain ⟨hp, rfl⟩ := mul_add_inj (Finset.mem_range.mp ht₁) (Finset.mem_range.mp ht₂) hs
        exact Prod.ext (hpair_inj ij₁ h₁ ij₂ h₂ hp) rfl
      have ⟨sub1, _⟩ := M.satRelevantCopy_subset_and_card (q := q) (p := slot ij₁ t₁)
        (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₁).2
      have ⟨sub2, _⟩ := M.satRelevantCopy_subset_and_card (q := q) (p := slot ij₂ t₂)
        (Finset.mem_product.mp h₂).1 (Finset.mem_product.mp h₂).2
      exact ((M.satPartition_disjoint G q).2.2
        (Finset.mem_range.mpr (hslot_lt ij₁ h₁ t₁ (Finset.mem_range.mp ht₁)))
        (Finset.mem_range.mpr (hslot_lt ij₂ h₂ t₂ (Finset.mem_range.mp ht₂))) hs_ne).mono sub1 sub2
    let isRoutine (J : DBInstance σ) : Prop :=
      ∀ ij ∈ G.U ×ˢ G.V, ∃ t ∈ Finset.range q', relAt ij t ⊆ J
    have hroutine_valid : ∀ {J}, isRoutine J → M.IsValidSat G q J := fun {J} hr ↦ by
      let ι (ij : ℕ × ℕ) : ℕ :=
        if h : ij ∈ G.U ×ˢ G.V then slot ij (hr ij h).choose else 0
      refine ⟨ι, fun i hi j hj ↦ ?_⟩
      have h : (i, j) ∈ G.U ×ˢ G.V := Finset.mem_product.mpr ⟨hi, hj⟩
      obtain ⟨ht, hsub⟩ := (hr (i, j) h).choose_spec
      simp only [ι, dite_eq_left h]
      exact ⟨hslot_lt (i, j) h _ (Finset.mem_range.mp ht), hsub⟩
    -- Union bound over `ij ∈ G.U ×ˢ G.V`: if `¬ isRoutine J`, some `ij` fails ALL `t ∈ range q'`!
    let failPair (ij : ℕ × ℕ) (J : DBInstance σ) : Prop :=
      ∀ t ∈ Finset.range q', ¬ relAt ij t ⊆ J
    have hinv_sub : S.powerset.filter (M.IsInvalidSat G q) ⊆
        (G.U ×ˢ G.V).biUnion fun ij ↦ S.powerset.filter (failPair ij) := by
      intro J hJ
      obtain ⟨hJS, hinv⟩ := Finset.mem_filter.mp hJ
      have hnr : ¬ isRoutine J := fun hr ↦ hinv (hroutine_valid hr)
      simp only [isRoutine, not_forall, not_exists, not_and] at hnr
      obtain ⟨ij, hij, hall⟩ := hnr
      exact Finset.mem_biUnion.mpr ⟨ij, hij, Finset.mem_filter.mpr ⟨hJS, hall⟩⟩
    -- Independence across the `q'` pairwise-disjoint blocks `relAt ij t ⊆ S`
    have hblock_fail : ∀ (B : Finset (DBInstance σ)),
        (∀ A ∈ B, A ⊆ S) → (B : Set (DBInstance σ)).PairwiseDisjoint id →
        (((S.powerset.filter fun J ↦ ∀ A ∈ B, ¬ A ⊆ J).card : ℚ) / (2 : ℚ) ^ S.card) =
        ∏ A ∈ B, (1 - (1 / 2 : ℚ) ^ A.card) := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp [Finset.card_powerset]
      | @insert A₀ B hA₀ ih =>
        intro hsub hpd
        have hA₀S : A₀ ⊆ S := hsub A₀ (Finset.mem_insert_self A₀ B)
        have hBS : ∀ A ∈ B, A ⊆ S \ A₀ := fun A hA ↦ Finset.subset_sdiff.mpr
          ⟨hsub A (Finset.mem_insert_of_mem hA),
           (hpd (Finset.mem_insert_of_mem hA) (Finset.mem_insert_self A₀ B)
            (fun h ↦ hA₀ (h ▸ hA)))⟩
        set R := S \ A₀
        have hdAR : Disjoint A₀ R := Finset.disjoint_sdiff
        have hsplit (Q₀ : DBInstance σ → Prop) [DecidablePred Q₀]
            (PB : Finset (DBInstance σ))
            (hPB : ∀ P, P ∈ PB ↔ P ⊆ A₀ ∧ Q₀ P) :
            (S.powerset.filter fun J ↦ Q₀ (J ∩ A₀) ∧ ∀ A ∈ B, ¬ A ⊆ J).card =
              PB.card * (R.powerset.filter fun K ↦ ∀ A ∈ B, ¬ A ⊆ K).card := by
          rw [← Finset.card_product]
          refine Finset.card_bij (fun J _ ↦ (J ∩ A₀, J ∩ R))
            (fun J hJ ↦ by
              obtain ⟨_, hQ, hall⟩ := Finset.mem_filter.mp hJ
              exact Finset.mem_product.mpr ⟨(hPB _).mpr ⟨Finset.inter_subset_right, hQ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
                  fun A hA hAK ↦ hall A hA (hAK.trans Finset.inter_subset_left)⟩⟩)
            (fun J₁ h₁ J₂ h₂ heq ↦ by
              rw [← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1),
                ← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1),
                ← Finset.union_sdiff_of_subset hA₀S, Finset.inter_union_distrib_left,
                Finset.inter_union_distrib_left, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
            (fun ⟨P, K⟩ h ↦ by
              obtain ⟨hP, hK⟩ := Finset.mem_product.mp h
              obtain ⟨hKp, hall⟩ := Finset.mem_filter.mp hK
              have sK := Finset.mem_powerset.mp hKp
              obtain ⟨sP, hQP⟩ := (hPB P).mp hP
              have hiP : (P ∪ K) ∩ A₀ = P := by
                simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sP,
                  Finset.disjoint_iff_inter_eq_empty.mp
                    (Finset.disjoint_of_subset_left sK hdAR.symm), Finset.union_empty]
              have hiK : (P ∪ K) ∩ R = K := by
                simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sK,
                  Finset.disjoint_iff_inter_eq_empty.mp
                    (Finset.disjoint_of_subset_left sP hdAR), Finset.empty_union]
              exact ⟨P ∪ K, Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.union_subset (sP.trans hA₀S)
                  (sK.trans Finset.sdiff_subset)),
                 by rwa [hiP],
                 fun A hA hAU ↦ hall A hA (hiK ▸ Finset.subset_inter hAU (hBS A hA))⟩,
                Prod.ext hiP hiK⟩)
        have hcard_bij : (S.powerset.filter fun J ↦ ∀ A ∈ insert A₀ B, ¬ A ⊆ J).card =
            (2 ^ A₀.card - 1) * (R.powerset.filter fun K ↦ ∀ A ∈ B, ¬ A ⊆ K).card := by
          have heq_f : (S.powerset.filter fun J ↦ ∀ A ∈ insert A₀ B, ¬ A ⊆ J) =
              (S.powerset.filter fun J ↦ (J ∩ A₀ ≠ A₀) ∧ ∀ A ∈ B, ¬ A ⊆ J) :=
            Finset.filter_congr fun J _ ↦ by
              rw [Finset.forall_mem_insert]
              exact and_congr_left fun _ ↦
                ⟨fun h he ↦ h (he ▸ Finset.inter_subset_left),
                 fun h hs ↦ h (Finset.Subset.antisymm Finset.inter_subset_right
                   (Finset.subset_inter hs le_rfl))⟩
          have := hsplit (· ≠ A₀) (A₀.powerset.erase A₀) (fun P ↦ by simp [and_comm])
          rw [heq_f, this, Finset.card_erase_of_mem (by simp), Finset.card_powerset]
        have hSc : S.card = A₀.card + R.card := by
          have := Finset.card_sdiff_add_card_eq_card hA₀S; dsimp [R]; omega
        have hfactor_A₀ : (((2 ^ A₀.card - 1 : ℕ) : ℚ) / (2 : ℚ) ^ A₀.card) =
            1 - (1 / 2 : ℚ) ^ A₀.card := by
          rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
            sub_div, div_self (pow_ne_zero _ (by norm_num)), div_pow, one_pow]
        have hihR : (((R.powerset.filter fun K ↦ ∀ A ∈ B, ¬ A ⊆ K).card : ℚ) / (2 : ℚ) ^ R.card) =
            ∏ A ∈ B, (1 - (1 / 2 : ℚ) ^ A.card) := by
          have hpair : (S.powerset.filter fun J ↦ ∀ A ∈ B, ¬ A ⊆ J).card =
              2 ^ A₀.card * (R.powerset.filter fun K ↦ ∀ A ∈ B, ¬ A ⊆ K).card := by
            have := hsplit (fun _ ↦ True) A₀.powerset (fun P ↦ by simp)
            simpa [Finset.card_powerset] using this
          have hih := ih (fun A hA ↦ hsub A (Finset.mem_insert_of_mem hA))
            (hpd.subset (Finset.subset_insert A₀ B))
          rw [hpair, hSc, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            mul_div_mul_left _ _ (by positivity)] at hih
          exact hih
        rw [hcard_bij, Finset.prod_insert hA₀, Nat.cast_mul, hSc, pow_add, mul_div_mul_comm,
          hfactor_A₀, hihR]
    have hpair_bound : ∀ ij ∈ G.U ×ˢ G.V,
        (((S.powerset.filter (failPair ij)).card : ℚ) / (2 : ℚ) ^ S.card) ≤
        (1 - (1 / 2 : ℚ) ^ s) ^ q' := by
      intro ij hij
      by_cases hempty : ∃ t ∈ Finset.range q', relAt ij t = ∅
      · obtain ⟨t, ht, h0⟩ := hempty
        have hf0 : S.powerset.filter (failPair ij) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun J hJ ↦
            (Finset.mem_filter.mp hJ).2 t ht (by simp [h0])
        rw [hf0, Finset.card_empty, Nat.cast_zero, zero_div]
        exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) q'
      · push Not at hempty
        have hinj : Set.InjOn (relAt ij) (Finset.range q') := fun t₁ ht₁ t₂ ht₂ heq ↦ by
          by_contra hne
          have hd := hrel_disj ij hij t₁ ht₁ ij hij t₂ ht₂ (fun h ↦ hne (Prod.mk.inj h).2)
          rw [heq] at hd
          exact (hempty t₂ ht₂).ne_empty (disjoint_self.mp hd)
        let B := (Finset.range q').image (relAt ij)
        have hBsub : ∀ A ∈ B, A ⊆ S := fun A hA ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA
          have ⟨sub, _⟩ := M.satRelevantCopy_subset_and_card (q := q) (p := slot ij t)
            (Finset.mem_product.mp hij).1 (Finset.mem_product.mp hij).2
          exact fun F hF ↦ Finset.mem_biUnion.mpr
            ⟨slot ij t, Finset.mem_range.mpr (hslot_lt ij hij t (Finset.mem_range.mp ht)), sub hF⟩
        have hBpd : (B : Set (DBInstance σ)).PairwiseDisjoint id := fun A₁ h₁ A₂ h₂ hne ↦ by
          obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
          exact hrel_disj ij hij t₁ ht₁ ij hij t₂ ht₂ (fun h ↦ hne (by rw [(Prod.mk.inj h).2]))
        have hfeq : (S.powerset.filter (failPair ij)) =
            (S.powerset.filter fun J ↦ ∀ A ∈ B, ¬ A ⊆ J) := by
          refine Finset.filter_congr fun J _ ↦ ?_
          simp [failPair, B]
        rw [hfeq, hblock_fail B hBsub hBpd, Finset.prod_image hinj]
        have hprod_le : ∀ m, m ≤ q' →
            (∏ t ∈ Finset.range m, (1 - (1 / 2 : ℚ) ^ (relAt ij t).card)) ≤
              (1 - (1 / 2 : ℚ) ^ s) ^ m := by
          intro m hm; induction m with
          | zero => simp
          | succ m ihm =>
            have ⟨_, hle⟩ := M.satRelevantCopy_subset_and_card (q := q) (p := slot ij m)
              (Finset.mem_product.mp hij).1 (Finset.mem_product.mp hij).2
            rw [Finset.prod_range_succ, pow_succ]
            exact mul_le_mul (ihm (Nat.le_of_succ_le hm))
              (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) 1)
              (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
              (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) m)
        exact hprod_le q' le_rfl
    -- Combine the union bound with `(1 - 2^{-s})^{2^s * K} ≤ (1/2)^K`
    let ζ : ℚ := (1 / 2 : ℚ) ^ s
    have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
    have hζ1 : ζ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hs_pos.ne'
    have hζden : ζ.den = 2 ^ s := by
      have hmk : (⟨1, 2 ^ s, by positivity, Nat.coprime_one_left _⟩ : ℚ) = ζ := by
        rw [← Rat.num_div_den ⟨1, 2 ^ s, by positivity, Nat.coprime_one_left _⟩]
        simp [ζ, one_div, inv_pow]
      exact congrArg Rat.den hmk.symm
    have hdecay : (1 - ζ) ^ q' ≤ (1 / 2 : ℚ) ^ ((s + 2) * χ + 2) := by
      have := one_sub_rat_pow_den_mul_le hζ0 hζ1 ((s + 2) * χ + 2)
      rwa [hζden] at this
    have hUV_pow : ((G.U.card * G.V.card : ℕ) : ℚ) < (2 : ℚ) ^ (2 * χ) := by
      have hlt : G.U.card * G.V.card < 2 ^ χ * 2 ^ χ :=
        (Nat.le_trans hUV_le le_rfl).trans_lt
          (Nat.mul_lt_mul'' (Nat.lt_two_pow_self) (Nat.lt_two_pow_self))
      rw [← pow_add, ← two_mul] at hlt
      exact_mod_cast hlt
    calc (((S.powerset.filter (M.IsInvalidSat G q)).card : ℚ) / (2 : ℚ) ^ S.card)
        ≤ ∑ ij ∈ G.U ×ˢ G.V, (((S.powerset.filter (failPair ij)).card : ℚ) / (2 : ℚ) ^ S.card) := by
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hinv_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ G.U ×ˢ G.V, (1 - ζ) ^ q' := Finset.sum_le_sum hpair_bound
      _ = ((G.U.card * G.V.card : ℕ) : ℚ) * (1 - ζ) ^ q' := by simp [Finset.card_product]
      _ ≤ ((G.U.card * G.V.card : ℕ) : ℚ) * (1 / 2 : ℚ) ^ ((s + 2) * χ + 2) :=
          mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg _)
      _ < (2 : ℚ) ^ (2 * χ) * (1 / 2 : ℚ) ^ ((s + 2) * χ + 2) :=
          mul_lt_mul_of_pos_right hUV_pow (by positivity)
      _ = (1 / 2 : ℚ) ^ (χ * s + 2) := by
          rw [show (s + 2) * χ + 2 = 2 * χ + (χ * s + 2) by ring, pow_add, ← mul_assoc,
            one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      _ < (1 / 2 : ℚ) ^ (χ * s + 1) := by
          rw [show χ * s + 2 = (χ * s + 1) + 1 by ring, pow_succ]
          have hpos : (0 : ℚ) < (1 / 2) ^ (χ * s + 1) := by positivity
          linarith

/-- **Lemma 5.7** (`\label{lem:negligible}`, `noniter.tex:367–374`): there exists a polynomial `P_M`
depending only on `M` such that for any non-empty bipartite graph `G` with `χ = |U| + |V| + |E| > 0`
and `q = P_M(χ)`, the proportion of subinstances of `I_{G, q}` that are invalid is strictly less
than `2 ^ (-(χ * |I| + 1))`. -/
theorem CriticalModel.exists_satPoly_invalid_lt {Q : Query σ} (M : CriticalModel Q) :
    ∃ P_M : Polynomial ℕ, ∀ (G : BipartiteGraph),
      let χ := G.U.card + G.V.card + G.E.card
      0 < χ →
      let q := P_M.eval χ
      let I_Gq := M.saturatedCoding G q
      ((M.invalidSatCount G q I_Gq : ℚ) / (2 : ℚ) ^ I_Gq.card) <
        (1 / 2 : ℚ) ^ (χ * M.I.card + 1) := by
  classical
  refine ⟨M.satPoly, fun G hχ ↦ ?_⟩
  set χ := G.U.card + G.V.card + G.E.card
  set q := M.satPoly.eval χ
  set S := M.satAllFacts G q
  set R := M.satBaseFacts ∪ M.satActiveFacts G
  obtain ⟨hd1, hd2, _⟩ := M.satPartition_disjoint G q
  have hdSR : Disjoint S R := by
    rw [Finset.disjoint_union_right]
    exact ⟨hd1.symm, hd2.mono_left Finset.subset_union_right⟩
  have hIeq : M.saturatedCoding G q = S ∪ R := by
    ext F; simp only [saturatedCoding, S, R, Finset.mem_union]; tauto
  have hinv_iff : ∀ J : DBInstance σ, M.IsInvalidSat G q J ↔ M.IsInvalidSat G q (J ∩ S) := by
    intro J
    refine not_congr (exists_congr fun ι ↦ forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦
      and_congr_right fun hlt ↦ ⟨fun hsub ↦ Finset.subset_inter hsub ?_,
        fun hsub ↦ hsub.trans Finset.inter_subset_left⟩)
    have ⟨sub, _⟩ := M.satRelevantCopy_subset_and_card (q := q) (p := ι (i, j)) hi hj
    exact fun F hF ↦ Finset.mem_biUnion.mpr ⟨ι (i, j), Finset.mem_range.mpr hlt, sub hF⟩
  have hcard : ((S ∪ R).powerset.filter (M.IsInvalidSat G q)).card =
      (S.powerset.filter (M.IsInvalidSat G q)).card * 2 ^ R.card := by
    rw [← Finset.card_powerset R, ← Finset.card_product]
    refine Finset.card_bij (fun J _ ↦ (J ∩ S, J ∩ R))
      (fun J hJ ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         (hinv_iff J).mp (Finset.mem_filter.mp hJ).2⟩,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun J₁ h₁ J₂ h₂ heq ↦ by
        obtain ⟨e1, e2⟩ := Prod.mk.inj heq
        have u1 : J₁ ∩ (S ∪ R) = J₁ :=
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1)
        have u2 : J₂ ∩ (S ∪ R) = J₂ :=
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1)
        rw [← u1, ← u2, Finset.inter_union_distrib_left J₁ S R,
          Finset.inter_union_distrib_left J₂ S R, e1, e2])
      (fun ⟨JS, JR⟩ h ↦ by
        obtain ⟨hJS, hJR⟩ := Finset.mem_product.mp h
        obtain ⟨hJSp, hinv⟩ := Finset.mem_filter.mp hJS
        have sS := Finset.mem_powerset.mp hJSp; have sR := Finset.mem_powerset.mp hJR
        have hiS : (JS ∪ JR) ∩ S = JS := by
          have e1 : JS ∩ S = JS := Finset.inter_eq_left.mpr sS
          have e2 : JR ∩ S = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sR hdSR.symm)
          simp only [Finset.union_inter_distrib_right, e1, e2, Finset.union_empty]
        have hiR : (JS ∪ JR) ∩ R = JR := by
          have e1 : JR ∩ R = JR := Finset.inter_eq_left.mpr sR
          have e2 : JS ∩ R = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sS hdSR)
          simp only [Finset.union_inter_distrib_right, e1, e2, Finset.empty_union]
        have hinvU : M.IsInvalidSat G q (JS ∪ JR) := by
          rw [hinv_iff, hiS]; exact hinv
        exact ⟨JS ∪ JR, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset_union sS sR), hinvU⟩,
          Prod.ext hiS hiR⟩)
  dsimp only
  rw [M.invalidSatCount_eq_card_filter, hIeq, hcard, ← M.invalidSatCount_eq_card_filter,
    Finset.card_union_of_disjoint hdSR, pow_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity)]
  exact M.invalid_satAll_lt G hχ

/-! ### Definition 5.8, Proposition 5.9 & Proposition 5.10: Good and bad subinstances -/

/-- Left vertex `i` is **complete** in `J` if `M.satLeftVertexFacts i ⊆ J`
(`noniter.tex:530–534`). -/
@[expose] def CriticalModel.IsLeftComplete {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (i : ℕ) : Prop :=
  M.satLeftVertexFacts i ⊆ J

theorem CriticalModel.isLeftComplete_iff {Q : Query σ} {M : CriticalModel Q} {J : DBInstance σ}
    {i : ℕ} :
    M.IsLeftComplete J i ↔ M.satLeftVertexFacts i ⊆ J :=
  Iff.rfl

instance instDecidableIsLeftComplete {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (i : ℕ) : Decidable (M.IsLeftComplete J i) :=
  inferInstanceAs (Decidable (M.satLeftVertexFacts i ⊆ J))

/-- Right vertex `j` is **complete** in `J` if `M.satRightVertexFacts j ⊆ J`
(`noniter.tex:530–534`). -/
@[expose] def CriticalModel.IsRightComplete {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (j : ℕ) : Prop :=
  M.satRightVertexFacts j ⊆ J

theorem CriticalModel.isRightComplete_iff {Q : Query σ} {M : CriticalModel Q} {J : DBInstance σ}
    {j : ℕ} :
    M.IsRightComplete J j ↔ M.satRightVertexFacts j ⊆ J :=
  Iff.rfl

instance instDecidableIsRightComplete {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (j : ℕ) : Decidable (M.IsRightComplete J j) :=
  inferInstanceAs (Decidable (M.satRightVertexFacts j ⊆ J))

/-- Edge `e = (i, j)` is **complete** in `J` if `M.satEdgeFacts e ⊆ J` (`noniter.tex:535–538`). -/
@[expose] def CriticalModel.IsEdgeCompleteSat {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (e : ℕ × ℕ) : Prop :=
  M.satEdgeFacts e ⊆ J

theorem CriticalModel.isEdgeCompleteSat_iff {Q : Query σ} {M : CriticalModel Q} {J : DBInstance σ}
    {e : ℕ × ℕ} :
    M.IsEdgeCompleteSat J e ↔ M.satEdgeFacts e ⊆ J :=
  Iff.rfl

instance instDecidableIsEdgeCompleteSat {Q : Query σ} (M : CriticalModel Q) (J : DBInstance σ)
    (e : ℕ × ℕ) : Decidable (M.IsEdgeCompleteSat J e) :=
  inferInstanceAs (Decidable (M.satEdgeFacts e ⊆ J))

/-- **Definition 5.8** (`\label{def:complete}`, `noniter.tex:526–541`): `J` is **good** if some edge
`e = (i, j) ∈ G.E` has `e`, `i`, and `j` all complete in `J`. -/
@[expose] def CriticalModel.IsGoodSat {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (J : DBInstance σ) : Prop :=
  ∃ e ∈ G.E, M.IsLeftComplete J e.1 ∧ M.IsRightComplete J e.2 ∧ M.IsEdgeCompleteSat J e

theorem CriticalModel.isGoodSat_iff {Q : Query σ} {M : CriticalModel Q} {G : BipartiteGraph}
    {J : DBInstance σ} :
    M.IsGoodSat G J ↔
      ∃ e ∈ G.E, M.IsLeftComplete J e.1 ∧ M.IsRightComplete J e.2 ∧ M.IsEdgeCompleteSat J e :=
  Iff.rfl

instance instDecidableIsGoodSat {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (J : DBInstance σ) : Decidable (M.IsGoodSat G J) :=
  inferInstanceAs (Decidable
    (∃ e ∈ G.E, M.IsLeftComplete J e.1 ∧ M.IsRightComplete J e.2 ∧ M.IsEdgeCompleteSat J e))

/-- `J` is **bad** if it is not good (`noniter.tex:540`). -/
@[expose] def CriticalModel.IsBadSat {Q : Query σ} (M : CriticalModel Q) (G : BipartiteGraph)
    (J : DBInstance σ) : Prop :=
  ¬ M.IsGoodSat G J

/-- **Proposition 5.9** (`\label{prp:good2}`, `noniter.tex:570–613`): every good, valid, well-formed
subinstance `J ⊆ I_{G, q}` receives a homomorphism from `M.I` (and hence satisfies `Q`). -/
theorem CriticalModel.hasHom_of_isGoodSat {Q : Query σ} (M : CriticalModel Q)
    {G : BipartiteGraph} {q : ℕ} {J : DBInstance σ}
    (hwf : M.IsWellFormedSat J) (hval : M.IsValidSat G q J) (hgood : M.IsGoodSat G J) :
    HasHom M.I J := by
  obtain ⟨e, he, hL, hR, hE⟩ := hgood
  obtain ⟨hi, hj⟩ := G.valid he
  obtain ⟨ι, hι⟩ := hval
  set p := ι e
  obtain ⟨_, hrel⟩ := hι e.1 hi e.2 hj
  have hnTW := Finset.disjoint_left.mp M.disjoint_satT_satW
  have huvTW := M.u_notMem_satTW
  refine ⟨M.satEmbed q e.1 e.2 p, fun F hFI ↦ ?_⟩
  by_cases hFu : F.Uses M.u
  · by_cases hFv : F.Uses M.v
    · -- Covering fact of `(u, v)`
      have hcov : F ∈ instantiateEdgeType M.edgeSig M.u M.v := by
        rw [M.instantiateEdgeType_edgeSig_self]
        exact (mem_coveringFacts_iff_uses M.uv_ne).mpr ⟨hFI, hFu, hFv⟩
      have hmap : F.map (M.satEmbed q e.1 e.2 p) ∈
          instantiateEdgeType M.edgeSig (M.satEmbed q e.1 e.2 p M.u) (M.satEmbed q e.1 e.2 p M.v) :=
        by rw [← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hcov
      simp only [satEmbed, ↓reduceIte, M.uv_ne.symm] at hmap
      exact hE hmap
    · -- Left-incident fact of `(u, v)`
      have hLI : F ∈ leftIncidentFacts M.I M.u M.v := mem_leftIncidentFacts.mpr ⟨hFI, hFu, hFv⟩
      by_cases htw : M.usesSatTW F = false
      · have hcongr (x : ℕ) (hx : x = F.fst ∨ x = F.snd) :
            M.satEmbed q e.1 e.2 p x = if x = M.u then satU e.1 else satBase x := by
          simp only [usesSatTW, decide_eq_false_iff_not, not_or] at htw
          by_cases hxu : x = M.u
          · simp [satEmbed, hxu]
          · have hxv : x ≠ M.v := fun r ↦ hFv (by rcases hx with rfl | rfl <;> simp [← r])
            have hnT : x ∉ M.satT := by rcases hx with rfl | rfl <;> [exact htw.1; exact htw.2.2.1]
            have hnW : x ∉ M.satW := by
              rcases hx with rfl | rfl <;> [exact htw.2.1; exact htw.2.2.2]
            simp [satEmbed, hxu, hxv, hnT, hnW]
        rw [Fact.map_congr (h := fun x ↦ if x = M.u then satU e.1 else satBase x)
          (hcongr F.fst (Or.inl rfl)) (hcongr F.snd (Or.inr rfl))]
        exact hL (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hLI, htw⟩))
      · have htw' : M.usesSatTW F = true := Bool.not_eq_false _ |>.mp htw
        simp only [usesSatTW, decide_eq_true_eq] at htw'
        have hexT : ∃ a ∈ M.satT, F.Uses a := by
          rcases htw' with h | h | h | h
          · exact ⟨F.fst, h, Or.inl rfl⟩
          · exact absurd (Or.inl rfl) (M.incident_not_uses_opp.1 F hLI F.fst h)
          · exact ⟨F.snd, h, Or.inr rfl⟩
          · exact absurd (Or.inr rfl) (M.incident_not_uses_opp.1 F hLI F.snd h)
        obtain ⟨a, ha, hFa⟩ := hexT
        have hta : edgeType M.I M.u a = M.edgeSig :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.1.2
        have hne_au : a ≠ M.u := fun r ↦ huvTW.1 (r ▸ ha)
        have hne_av : a ≠ M.v := fun r ↦ huvTW.2.2.1 (r ▸ ha)
        have hcov : F ∈ instantiateEdgeType M.edgeSig M.u a := by
          rw [← hta, instantiateEdgeType_edgeType]
          exact (mem_coveringFacts_iff_uses hne_au.symm).mpr ⟨hFI, hFu, hFa⟩
        have hmap : F.map (M.satEmbed q e.1 e.2 p) ∈
            instantiateEdgeType M.edgeSig (satU e.1) (satTC q a p) := by
          have : (satU e.1, satTC q a p) =
              (M.satEmbed q e.1 e.2 p M.u, M.satEmbed q e.1 e.2 p a) := by
            simp [satEmbed, hne_au, hne_av, ha]
          rw [show satU e.1 = M.satEmbed q e.1 e.2 p M.u from congrArg Prod.fst this,
            show satTC q a p = M.satEmbed q e.1 e.2 p a from congrArg Prod.snd this,
            ← map_instantiateEdgeType]
          exact Finset.mem_image_of_mem _ hcov
        exact hrel (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, ha, hmap⟩)))
  · by_cases hFv : F.Uses M.v
    · -- Right-incident fact of `(u, v)`
      have hRI : F ∈ rightIncidentFacts M.I M.u M.v := mem_rightIncidentFacts.mpr ⟨hFI, hFv, hFu⟩
      by_cases htw : M.usesSatTW F = false
      · have hcongr (x : ℕ) (hx : x = F.fst ∨ x = F.snd) :
            M.satEmbed q e.1 e.2 p x = if x = M.v then satV e.2 else satBase x := by
          simp only [usesSatTW, decide_eq_false_iff_not, not_or] at htw
          have hxu : x ≠ M.u := fun r ↦ hFu (by rcases hx with rfl | rfl <;> simp [← r])
          by_cases hxv : x = M.v
          · simp [satEmbed, hxv, M.uv_ne.symm]
          · have hnT : x ∉ M.satT := by rcases hx with rfl | rfl <;> [exact htw.1; exact htw.2.2.1]
            have hnW : x ∉ M.satW := by
              rcases hx with rfl | rfl <;> [exact htw.2.1; exact htw.2.2.2]
            simp [satEmbed, hxu, hxv, hnT, hnW]
        rw [Fact.map_congr (h := fun x ↦ if x = M.v then satV e.2 else satBase x)
          (hcongr F.fst (Or.inl rfl)) (hcongr F.snd (Or.inr rfl))]
        exact hR (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hRI, htw⟩))
      · have htw' : M.usesSatTW F = true := Bool.not_eq_false _ |>.mp htw
        simp only [usesSatTW, decide_eq_true_eq] at htw'
        have hexW : ∃ b ∈ M.satW, F.Uses b := by
          rcases htw' with h | h | h | h
          · exact absurd (Or.inl rfl) (M.incident_not_uses_opp.2 F hRI F.fst h)
          · exact ⟨F.fst, h, Or.inl rfl⟩
          · exact absurd (Or.inr rfl) (M.incident_not_uses_opp.2 F hRI F.snd h)
          · exact ⟨F.snd, h, Or.inr rfl⟩
        obtain ⟨b, hb, hFb⟩ := hexW
        have htb : edgeType M.I b M.v = M.edgeSig :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2.1.2
        have hne_bu : b ≠ M.u := fun r ↦ huvTW.2.1 (r ▸ hb)
        have hne_bv : b ≠ M.v := fun r ↦ huvTW.2.2.2 (r ▸ hb)
        have hnT : b ∉ M.satT := fun ht ↦ hnTW ht hb
        have hcov : F ∈ instantiateEdgeType M.edgeSig b M.v := by
          rw [← htb, instantiateEdgeType_edgeType]
          exact (mem_coveringFacts_iff_uses hne_bv).mpr ⟨hFI, hFb, hFv⟩
        have hmap : F.map (M.satEmbed q e.1 e.2 p) ∈
            instantiateEdgeType M.edgeSig (satWC q b p) (satV e.2) := by
          have hb' : M.satEmbed q e.1 e.2 p b = satWC q b p := by
            simp [satEmbed, hne_bu, hne_bv, hnT, hb]
          have hv' : M.satEmbed q e.1 e.2 p M.v = satV e.2 := by simp [satEmbed, M.uv_ne.symm]
          rw [← hb', ← hv', ← map_instantiateEdgeType]
          exact Finset.mem_image_of_mem _ hcov
        exact hrel (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hmap⟩))
    · -- Neither `u` nor `v`: either base fact or type-1 saturated fact
      have hnu1 : F.fst ≠ M.u := fun r ↦ hFu (Or.inl r.symm)
      have hnv1 : F.fst ≠ M.v := fun r ↦ hFv (Or.inl r.symm)
      have hnu2 : F.snd ≠ M.u := fun r ↦ hFu (Or.inr r.symm)
      have hnv2 : F.snd ≠ M.v := fun r ↦ hFv (Or.inr r.symm)
      by_cases htw : M.usesSatTW F = false
      · have hs := htw; simp only [usesSatTW, decide_eq_false_iff_not, not_or] at hs
        rw [Fact.map_congr (h := satBase) (by simp [satEmbed, hnu1, hnv1, hs.1, hs.2.1])
          (by simp [satEmbed, hnu2, hnv2, hs.2.2.1, hs.2.2.2])]
        exact hwf (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hFI, hFu, hFv, htw⟩))
      · have htw' : M.usesSatTW F = true := Bool.not_eq_false _ |>.mp htw
        rw [Fact.map_congr (h := M.satEmbed q 0 0 p)
          (by simp [satEmbed, hnu1, hnv1]) (by simp [satEmbed, hnu2, hnv2])]
        exact hrel (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hFI, hFu, hFv, htw'⟩))))

end SaturatedCoding

end Papers.arxiv_2209_11177
