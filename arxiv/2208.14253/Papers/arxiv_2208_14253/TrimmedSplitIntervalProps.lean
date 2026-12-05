module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Leśniak, Magdalena Nowak, "Split
   square and split carpet as examples of non-metrizable IFS attractors", arXiv:2208.14253,
   https://arxiv.org/abs/2208.14253, DOI: https://doi.org/10.4064/bc125-6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.SplitInterval
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2208_14253.TrimmedSplitInterval

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Encodable

/-!
# Properties of the Trimmed Split Interval $\mathbb{I}$ and Coordinate Maps

This module establishes the topological invariants of `TrimmedSplitInterval` and the continuity
criterion for strictly increasing coordinate maps from Section 2 of Krzysztof Leśniak and Magdalena
Nowak, *Split square and split carpet as examples of non-metrizable IFS attractors*
(`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

We construct an explicit homeomorphism `homeomorphSplitIntervalIcc` onto
$[0^+, 1^-] \subseteq \mathrm{SplitInterval}$ inside Alexandroff's double-arrow space, deduce
Hausdorffness, compactness, zero-dimensionality, separability, and non-metrizability, prove
continuity of $g_1 \times \mathrm{id}$ for strictly increasing continuous maps
$g_1 : [0, 1] \to [0, 1]$, and exhibit a monotone continuous witness failing continuity.

## Main declarations

- `Papers.arxiv_2208_14253.TrimmedSplitInterval.homeomorphSplitIntervalIcc`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.not_metrizableSpace`:
  bridge to `TopologicalSpace.SplitInterval` and topological invariants of $\mathbb{I}$.
- `Papers.arxiv_2208_14253.TrimmedSplitInterval.mapCoord`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.preimage_mapCoord_basicI`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.continuous_mapCoord`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.exists_monotone_continuous_not_continuous_coord`:
  continuity of strictly increasing coordinate maps $g_1 \times \mathrm{id}$ and sharpness against
  mere monotonicity.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 2: topological invariants of $\mathbb{I}$ and
   part (a) (`continuous_mapCoord`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

namespace TrimmedSplitInterval

open Filter Set Topology
open TopologicalSpace (MetrizableSpace SeparableSpace SplitInterval exists_countable_basis)

lemma mem_Icc_splitInterval_coord_pos {q : SplitInterval}
    (hq : q ∈ Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))
    (hs : q.side = false) : (q.coord : ℝ) ∈ Set.Ioc 0 1 := by
  refine ⟨?_, q.coord.2.2⟩
  rcases SplitInterval.le_iff.mp hq.1 with hlt | ⟨-, hside⟩
  · exact hlt
  · rw [SplitInterval.side_mk, hs] at hside; exact absurd hside (by decide)

lemma mem_Icc_splitInterval_coord_lt_one {q : SplitInterval}
    (hq : q ∈ Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))
    (hs : q.side ≠ false) : (q.coord : ℝ) ∈ Set.Ico 0 1 := by
  refine ⟨q.coord.2.1, ?_⟩
  rcases SplitInterval.le_iff.mp hq.2 with hlt | ⟨-, hside⟩
  · exact hlt
  · rw [SplitInterval.side_mk, Bool.eq_true_of_not_eq_false hs] at hside
    exact absurd hside (by decide)

lemma mem_Icc_splitInterval_of_Ioc {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Set.Ioc 0 1) :
    SplitInterval.mk t false ∈
      Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false) := by
  rw [Set.mem_Icc, SplitInterval.le_iff, SplitInterval.le_iff]
  refine ⟨Or.inl (Subtype.coe_lt_coe.mp ht.1), ?_⟩
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact Or.inl (Subtype.coe_lt_coe.mp hlt)
  · exact Or.inr ⟨Subtype.ext heq, by simp⟩

lemma mem_Icc_splitInterval_of_Ico {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Set.Ico 0 1) :
    SplitInterval.mk t true ∈
      Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false) := by
  rw [Set.mem_Icc, SplitInterval.le_iff, SplitInterval.le_iff]
  refine ⟨?_, Or.inl (Subtype.coe_lt_coe.mp ht.2)⟩
  rcases lt_or_eq_of_le ht.1 with hlt | heq
  · exact Or.inl (Subtype.coe_lt_coe.mp hlt)
  · exact Or.inr ⟨Subtype.ext (by change (0 : ℝ) = t; exact heq), by simp⟩

/-- Forward map from `TrimmedSplitInterval` to $[0^+, 1^-] \subseteq \mathrm{SplitInterval}$. -/
def toSplitIntervalIcc (p : TrimmedSplitInterval) :
    ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false)) :=
  if hs : p.sheet = 0 then
    ⟨SplitInterval.mk p.xIcc false,
      mem_Icc_splitInterval_of_Ioc (p.coe_xIcc.symm ▸ p.mem_Ioc_of_sheet_eq_zero hs)⟩
  else
    ⟨SplitInterval.mk p.xIcc true, mem_Icc_splitInterval_of_Ico
      (p.coe_xIcc.symm ▸ p.mem_Ico_of_sheet_eq_one (p.sheet_eq_zero_or_one.resolve_left hs))⟩

/-- Definitional expansion of `TrimmedSplitInterval.toSplitIntervalIcc`. -/
lemma toSplitIntervalIcc_def (p : TrimmedSplitInterval) :
    toSplitIntervalIcc p =
      if hs : p.sheet = 0 then
        ⟨SplitInterval.mk p.xIcc false,
          mem_Icc_splitInterval_of_Ioc (p.coe_xIcc.symm ▸ p.mem_Ioc_of_sheet_eq_zero hs)⟩
      else
        ⟨SplitInterval.mk p.xIcc true,
          mem_Icc_splitInterval_of_Ico
            (p.coe_xIcc.symm ▸
              p.mem_Ico_of_sheet_eq_one (p.sheet_eq_zero_or_one.resolve_left hs))⟩ := (rfl)

/-- Inverse map from $[0^+, 1^-] \subseteq \mathrm{SplitInterval}$ to `TrimmedSplitInterval`. -/
def ofSplitIntervalIcc
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    TrimmedSplitInterval :=
  if hs : q.1.side = false then mk0 (q.1.coord : ℝ) (mem_Icc_splitInterval_coord_pos q.2 hs)
  else mk1 (q.1.coord : ℝ) (mem_Icc_splitInterval_coord_lt_one q.2 hs)

/-- Definitional expansion of `TrimmedSplitInterval.ofSplitIntervalIcc`. -/
lemma ofSplitIntervalIcc_def
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    ofSplitIntervalIcc q =
      if hs : q.1.side = false then
        mk0 (q.1.coord : ℝ) (mem_Icc_splitInterval_coord_pos q.2 hs)
      else
        mk1 (q.1.coord : ℝ) (mem_Icc_splitInterval_coord_lt_one q.2 hs) := (rfl)

@[simp] lemma x_toSplitIntervalIcc (p : TrimmedSplitInterval) :
    ((toSplitIntervalIcc p).1.coord : ℝ) = p.x := by
  by_cases hs : p.sheet = 0 <;> simp [toSplitIntervalIcc, hs]

@[simp] lemma side_toSplitIntervalIcc (p : TrimmedSplitInterval) :
    (toSplitIntervalIcc p).1.side = if p.sheet = 0 then false else true := by
  by_cases hs : p.sheet = 0 <;> simp [toSplitIntervalIcc, hs]

@[simp] lemma x_ofSplitIntervalIcc
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    (ofSplitIntervalIcc q).x = (q.1.coord : ℝ) := by
  by_cases hs : q.1.side = false <;> simp [ofSplitIntervalIcc, hs]

@[simp] lemma sheet_ofSplitIntervalIcc
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    (ofSplitIntervalIcc q).sheet = if q.1.side = false then 0 else 1 := by
  by_cases hs : q.1.side = false <;> simp [ofSplitIntervalIcc, hs]

/-- Left inverse identity for `toSplitIntervalIcc` and `ofSplitIntervalIcc`. -/
lemma ofSplitIntervalIcc_toSplitIntervalIcc (p : TrimmedSplitInterval) :
    ofSplitIntervalIcc (toSplitIntervalIcc p) = p := by
  rcases p.mem_cases with ⟨_, hs⟩ | ⟨_, hs⟩ <;> ext <;> simp [hs]

/-- Right inverse identity for `toSplitIntervalIcc` and `ofSplitIntervalIcc`. -/
lemma toSplitIntervalIcc_ofSplitIntervalIcc
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    toSplitIntervalIcc (ofSplitIntervalIcc q) = q := by
  apply Subtype.ext; ext
  · simp
  · rw [side_toSplitIntervalIcc, sheet_ofSplitIntervalIcc]; cases q.1.side <;> simp

private lemma preimage_toSplitIntervalIcc_Ioi (a : SplitInterval) :
    (Subtype.val ∘ toSplitIntervalIcc) ⁻¹' Set.Ioi a =
      if a.side = false then (if (a.coord : ℝ) = 1 then ∅ else basicI (a.coord : ℝ) 1)
      else (if (a.coord : ℝ) = 1 then ∅ else basicI0 (a.coord : ℝ) 1) := by
  ext p
  have hlt_iff : (toSplitIntervalIcc p).1 ∈ Set.Ioi a ↔
      (a.coord : ℝ) < p.x ∨ ((a.coord : ℝ) = p.x ∧ a.side < (toSplitIntervalIcc p).1.side) := by
    change a < (toSplitIntervalIcc p).1 ↔ _
    rw [SplitInterval.lt_iff, ← Subtype.coe_lt_coe, Subtype.ext_iff, x_toSplitIntervalIcc]
  rw [Set.mem_preimage, Function.comp_apply, hlt_iff, side_toSplitIntervalIcc]
  cases ha_side : a.side <;> by_cases ha_one : (a.coord : ℝ) = 1
  · simp only [ha_one, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_or, not_and]
    refine ⟨not_lt.mpr p.x_mem_Icc.2, fun heq hlt ↦ ?_⟩
    rcases p.mem_cases with ⟨_, hs⟩ | ⟨hx, hs⟩
    · simp [hs] at hlt
    · exact absurd heq.symm hx.2.ne
  · simp only [ha_one, ↓reduceIte, mem_basicI_iff]
    rcases p.mem_cases with ⟨hx, hs⟩ | ⟨hx, hs⟩
    · simp [hs, hx.2]
    · simp only [hs, one_ne_zero, ↓reduceIte, Bool.false_lt_true, and_true, and_false, false_or,
        Set.mem_Ico, hx.2]
      exact ⟨fun h ↦ h.elim le_of_lt le_of_eq, fun h ↦ lt_or_eq_of_le h⟩
  · simp only [ha_one, ↓reduceIte, Bool.true_eq_false, Set.mem_empty_iff_false, iff_false,
      not_or, not_and]
    exact ⟨not_lt.mpr p.x_mem_Icc.2, fun _ hlt ↦ not_lt_of_ge (Bool.le_true _) hlt⟩
  · simp only [ha_one, ↓reduceIte, Bool.true_eq_false, mem_basicI0_iff]
    rcases p.mem_cases with ⟨hx, hs⟩ | ⟨hx, hs⟩ <;> simp [hs, hx.2]

private lemma preimage_toSplitIntervalIcc_Iio (a : SplitInterval) :
    (Subtype.val ∘ toSplitIntervalIcc) ⁻¹' Set.Iio a =
      if a.side = false then (if (a.coord : ℝ) = 0 then ∅ else basicI1 0 (a.coord : ℝ))
      else (if (a.coord : ℝ) = 0 then ∅ else basicI 0 (a.coord : ℝ)) := by
  ext p
  have hlt_iff : (toSplitIntervalIcc p).1 ∈ Set.Iio a ↔
      p.x < (a.coord : ℝ) ∨ (p.x = (a.coord : ℝ) ∧ (toSplitIntervalIcc p).1.side < a.side) := by
    change (toSplitIntervalIcc p).1 < a ↔ _
    rw [SplitInterval.lt_iff, ← Subtype.coe_lt_coe, Subtype.ext_iff, x_toSplitIntervalIcc]
  rw [Set.mem_preimage, Function.comp_apply, hlt_iff, side_toSplitIntervalIcc]
  cases ha_side : a.side <;> by_cases ha_zero : (a.coord : ℝ) = 0
  · simp only [ha_zero, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_or, not_and]
    exact ⟨not_lt.mpr p.x_mem_Icc.1, fun _ hlt ↦ not_lt_of_ge (Bool.false_le _) hlt⟩
  · simp only [ha_zero, ↓reduceIte, mem_basicI1_iff]
    rcases p.mem_cases with ⟨hx, hs⟩ | ⟨hx, hs⟩ <;> simp [hs, hx.1]
  · simp only [ha_zero, ↓reduceIte, Bool.true_eq_false, Set.mem_empty_iff_false, iff_false,
      not_or, not_and]
    refine ⟨not_lt.mpr p.x_mem_Icc.1, fun hp0 hlt ↦ ?_⟩
    rcases p.mem_cases with ⟨hx, hs⟩ | ⟨_, hs⟩
    · exact hx.1.ne' hp0
    · simp [hs] at hlt
  · simp only [ha_zero, ↓reduceIte, Bool.true_eq_false, mem_basicI_iff]
    rcases p.mem_cases with ⟨hx, hs⟩ | ⟨hx, hs⟩
    · simp only [hs, ↓reduceIte, Bool.false_lt_true, and_true, Set.mem_Ioc, hx.1, true_and,
        Set.mem_Ico, zero_ne_one, and_false, or_false]
      exact ⟨fun h ↦ h.elim le_of_lt le_of_eq, fun h ↦ lt_or_eq_of_le h⟩
    · simp [hs, hx.1]

private lemma image_toSplitIntervalIcc_basicI (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    toSplitIntervalIcc '' basicI a b =
      Subtype.val ⁻¹' Set.Ioo (SplitInterval.mk ⟨a, ha, hab.le.trans hb⟩ false)
        (SplitInterval.mk ⟨b, ha.trans hab.le, hb⟩ true) := by
  ext q
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_Ioo, SplitInterval.lt_iff,
    SplitInterval.coord_mk, SplitInterval.side_mk]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hlt1 : a < p.x ∨ (a = p.x ∧ false < (toSplitIntervalIcc p).1.side) →
        (⟨a, ha, hab.le.trans hb⟩ : Set.Icc (0 : ℝ) 1) < (toSplitIntervalIcc p).1.coord ∨
          (⟨a, ha, hab.le.trans hb⟩ : Set.Icc (0 : ℝ) 1) = (toSplitIntervalIcc p).1.coord ∧
            false < (toSplitIntervalIcc p).1.side := by
      rw [← Subtype.coe_lt_coe, Subtype.ext_iff, x_toSplitIntervalIcc]; exact id
    have hlt2 : p.x < b ∨ (p.x = b ∧ (toSplitIntervalIcc p).1.side < true) →
        (toSplitIntervalIcc p).1.coord < (⟨b, ha.trans hab.le, hb⟩ : Set.Icc (0 : ℝ) 1) ∨
          (toSplitIntervalIcc p).1.coord = (⟨b, ha.trans hab.le, hb⟩ : Set.Icc (0 : ℝ) 1) ∧
            (toSplitIntervalIcc p).1.side < true := by
      rw [← Subtype.coe_lt_coe, Subtype.ext_iff, x_toSplitIntervalIcc]; exact id
    rcases mem_basicI_iff.mp hp with ⟨⟨hap, hpb⟩, hs⟩ | ⟨⟨hap, hpb⟩, hs⟩
    · exact ⟨hlt1 (Or.inl hap), hlt2 (by simpa [hs] using lt_or_eq_of_le hpb)⟩
    · exact ⟨hlt1 (by simpa [hs, eq_comm] using lt_or_eq_of_le hap), hlt2 (Or.inl hpb)⟩
  · rintro ⟨hq1, hq2⟩
    refine ⟨ofSplitIntervalIcc q, ?_, toSplitIntervalIcc_ofSplitIntervalIcc q⟩
    rw [mem_basicI_iff, x_ofSplitIntervalIcc, sheet_ofSplitIntervalIcc]
    by_cases hs : q.1.side = false
    · left; refine ⟨⟨?_, ?_⟩, by simp [hs]⟩
      · rcases hq1 with hlt | ⟨-, hside⟩
        · exact hlt
        · simp [hs] at hside
      · rcases hq2 with hlt | ⟨heq, -⟩
        · exact (Subtype.coe_lt_coe.mpr hlt).le
        · exact (congrArg Subtype.val heq).le
    · have htrue : q.1.side = true := Bool.eq_true_of_not_eq_false hs
      right; refine ⟨⟨?_, ?_⟩, by simp [hs]⟩
      · rcases hq1 with hlt | ⟨heq, -⟩
        · exact (Subtype.coe_lt_coe.mpr hlt).le
        · exact (congrArg Subtype.val heq).le
      · rcases hq2 with hlt | ⟨-, hside⟩
        · exact hlt
        · simp [htrue] at hside

/-- Explicit homeomorphism between $\mathbb{I}$ and
$[0^+, 1^-] \subseteq \mathrm{SplitInterval}$ inside Alexandroff's double-arrow space. -/
def homeomorphSplitIntervalIcc :
    TrimmedSplitInterval ≃ₜ ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false)) where
  toFun := toSplitIntervalIcc
  invFun := ofSplitIntervalIcc
  left_inv := ofSplitIntervalIcc_toSplitIntervalIcc
  right_inv := toSplitIntervalIcc_ofSplitIntervalIcc
  continuous_toFun := by
    rw [continuous_induced_rng, OrderTopology.topology_eq_generate_intervals (α := SplitInterval),
      continuous_generateFrom_iff]
    rintro _ ⟨a, rfl | rfl⟩
    · rw [preimage_toSplitIntervalIcc_Ioi]
      split_ifs <;>
        first | exact isOpen_empty | exact isOpen_basicI _ _ | exact isOpen_basicI0 _ _
    · rw [preimage_toSplitIntervalIcc_Iio]
      split_ifs <;>
        first | exact isOpen_empty | exact isOpen_basicI _ _ | exact isOpen_basicI1 _ _
  continuous_invFun := by
    have hopen : IsOpenMap toSplitIntervalIcc := isTopologicalBasis_basicI.isOpenMap_iff.mpr <| by
      rintro _ ⟨a, b, ha, hab, hb, rfl⟩
      rw [image_toSplitIntervalIcc_basicI a b ha hab hb]
      exact isOpen_Ioo.preimage continuous_subtype_val
    rw [continuous_def]; intro U hU; convert hopen U hU using 1; ext q
    exact ⟨fun hq ↦ ⟨ofSplitIntervalIcc q, hq, toSplitIntervalIcc_ofSplitIntervalIcc q⟩,
      fun ⟨p, hp, heq⟩ ↦ heq ▸ by simpa [ofSplitIntervalIcc_toSplitIntervalIcc] using hp⟩

@[simp] lemma homeomorphSplitIntervalIcc_apply (p : TrimmedSplitInterval) :
    homeomorphSplitIntervalIcc p = toSplitIntervalIcc p := (rfl)

@[simp] lemma homeomorphSplitIntervalIcc_symm_apply
    (q : ↥(Set.Icc (SplitInterval.mk 0 true) (SplitInterval.mk 1 false))) :
    homeomorphSplitIntervalIcc.symm q = ofSplitIntervalIcc q := (rfl)

/-- `TrimmedSplitInterval` is Hausdorff. -/
instance instT2Space : T2Space TrimmedSplitInterval :=
  homeomorphSplitIntervalIcc.isEmbedding.t2Space

/-- `TrimmedSplitInterval` is compact. -/
instance instCompactSpace : CompactSpace TrimmedSplitInterval :=
  homeomorphSplitIntervalIcc.symm.compactSpace

/-- `TrimmedSplitInterval` is zero-dimensional. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace TrimmedSplitInterval :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨a, b, _, _, _, rfl⟩; exact isClopen_basicI a b) isTopologicalBasis_basicI

/-- `TrimmedSplitInterval` is separable. -/
instance instSeparableSpace : SeparableSpace TrimmedSplitInterval := by
  let f : TrimmedSplitInterval → ℝ × ℕ := fun p ↦ (p.x, p.sheet)
  have hf_inj : Function.Injective f := fun p q h ↦
    ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let D : Set TrimmedSplitInterval := {p | ∃ q : ℚ, p.x = (q : ℝ)}
  have hDsub : f '' D ⊆ Set.range ((↑) : ℚ → ℝ) ×ˢ ({0, 1} : Set ℕ) := by
    rintro _ ⟨p, ⟨q, hq⟩, rfl⟩
    exact ⟨⟨q, hq.symm⟩, p.sheet_eq_zero_or_one.elim
      (fun hs ↦ Or.inl hs) (fun hs ↦ Or.inr (Set.mem_singleton_iff.mpr hs))⟩
  have hDcnt : D.Countable :=
    ((((Set.countable_range ((↑) : ℚ → ℝ)).prod
      ((Set.countable_singleton 0).union (Set.countable_singleton 1))).mono hDsub).preimage
      hf_inj).mono (Set.subset_preimage_image f D)
  refine ⟨⟨D, hDcnt, ?_⟩⟩
  rw [isTopologicalBasis_basicI.dense_iff]
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩ -
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  let hq01 : (q : ℝ) ∈ Set.Ioc 0 1 := ⟨ha.trans_lt hqa, hqb.le.trans hb⟩
  refine ⟨mk0 (q : ℝ) hq01, ?_, ⟨q, x_mk0 _ _⟩⟩
  exact mem_basicI_iff.mpr (Or.inl ⟨⟨(x_mk0 _ _).symm ▸ hqa, (x_mk0 _ _).symm ▸ hqb.le⟩,
    sheet_mk0 _ _⟩)

/-- `TrimmedSplitInterval` is not metrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace TrimmedSplitInterval := by
  intro hmet
  have hsc : SecondCountableTopology TrimmedSplitInterval := inferInstance
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis TrimmedSplitInterval
  let mkpt (r : Set.Ioo (0 : ℝ) 1) : TrimmedSplitInterval := mk1 (r : ℝ) ⟨r.2.1.le, r.2.2⟩
  have hmem_basic (r : Set.Ioo (0 : ℝ) 1) : mkpt r ∈ basicI (r : ℝ) 1 :=
    mem_basicI_iff.mpr (Or.inr ⟨⟨(x_mk1 _ _).symm ▸ le_rfl, (x_mk1 _ _).symm ▸ r.2.2⟩,
      sheet_mk1 _ _⟩)
  have hex : ∀ r : Set.Ioo (0 : ℝ) 1,
      ∃ U ∈ B, mkpt r ∈ U ∧ U ⊆ basicI (r : ℝ) 1 := fun r ↦
    hBbasis.exists_subset_of_mem_open (hmem_basic r) (isOpen_basicI _ _)
  choose f hfB hmem hfsub using hex
  have hinj : Function.Injective (fun r : Set.Ioo (0 : ℝ) 1 ↦ (⟨f r, hfB r⟩ : B)) := by
    intro r s hrs; have heq : f r = f s := congrArg Subtype.val hrs
    have h1 := mem_basicI_iff.mp (hfsub s (heq ▸ hmem r))
    have h2 := mem_basicI_iff.mp (hfsub r (heq.symm ▸ hmem s))
    have hsr : (s : ℝ) ≤ r := h1.elim
      (fun h ↦ absurd ((sheet_mk1 _ _).symm.trans h.2) one_ne_zero)
      (fun h ↦ h.1.1.trans_eq (x_mk1 _ _))
    have hrs' : (r : ℝ) ≤ s := h2.elim
      (fun h ↦ absurd ((sheet_mk1 _ _).symm.trans h.2) one_ne_zero)
      (fun h ↦ h.1.1.trans_eq (x_mk1 _ _))
    exact Subtype.ext (le_antisymm hrs' hsr)
  have : Countable B := hBcnt.to_subtype
  have hcntIoo : Countable (Set.Ioo (0 : ℝ) 1) := hinj.countable
  have hle : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-! #### Continuity of strictly increasing coordinate maps -/

lemma mapCoord_mem_Ioc {g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁ : StrictMono g₁) {p : TrimmedSplitInterval} (hs : p.sheet = 0) :
    (g₁ p.xIcc : ℝ) ∈ Set.Ioc 0 1 := by
  have h0lt : (0 : Set.Icc (0 : ℝ) 1) < p.xIcc :=
    Subtype.coe_lt_coe.mp (p.coe_xIcc.symm ▸ (p.mem_Ioc_of_sheet_eq_zero hs).1)
  exact ⟨(g₁ 0).2.1.trans_lt (Subtype.coe_lt_coe.mp (hg₁ h0lt)), (g₁ p.xIcc).2.2⟩

lemma mapCoord_mem_Ico {g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁ : StrictMono g₁) {p : TrimmedSplitInterval} (hs : p.sheet ≠ 0) :
    (g₁ p.xIcc : ℝ) ∈ Set.Ico 0 1 := by
  have hlt1 : p.xIcc < (1 : Set.Icc (0 : ℝ) 1) :=
    Subtype.coe_lt_coe.mp
      (p.coe_xIcc.symm ▸ (p.mem_Ico_of_sheet_eq_one (p.sheet_eq_zero_or_one.resolve_left hs)).2)
  have hlt : (g₁ p.xIcc : ℝ) < (g₁ 1 : ℝ) := Subtype.coe_lt_coe.mp (hg₁ hlt1)
  exact ⟨(g₁ p.xIcc).2.1, hlt.trans_le (g₁ 1).2.2⟩

/-- Apply a strictly increasing map $g_1 : [0, 1] \to [0, 1]$ to the first coordinate of
`TrimmedSplitInterval`, leaving the sheet index unchanged. -/
def mapCoord (g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hg₁ : StrictMono g₁)
    (p : TrimmedSplitInterval) : TrimmedSplitInterval :=
  if hs : p.sheet = 0 then mk0 (g₁ p.xIcc : ℝ) (mapCoord_mem_Ioc hg₁ hs)
  else mk1 (g₁ p.xIcc : ℝ) (mapCoord_mem_Ico hg₁ hs)

/-- Definitional expansion of `TrimmedSplitInterval.mapCoord`. -/
lemma mapCoord_def (g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hg₁ : StrictMono g₁)
    (p : TrimmedSplitInterval) :
    mapCoord g₁ hg₁ p =
      if hs : p.sheet = 0 then mk0 (g₁ p.xIcc : ℝ) (mapCoord_mem_Ioc hg₁ hs)
      else mk1 (g₁ p.xIcc : ℝ) (mapCoord_mem_Ico hg₁ hs) := (rfl)

@[simp, grind =] lemma x_mapCoord (g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (p : TrimmedSplitInterval) :
    (mapCoord g₁ hg₁ p).x = (g₁ p.xIcc : ℝ) := by
  by_cases hs : p.sheet = 0 <;> simp [mapCoord, hs]

@[simp, grind =] lemma sheet_mapCoord (g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hg₁ : StrictMono g₁) (p : TrimmedSplitInterval) : (mapCoord g₁ hg₁ p).sheet = p.sheet := by
  rcases p.sheet_eq_zero_or_one with hs | hs <;> simp [mapCoord, hs]

private lemma exists_preimage_Icc_val {g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁_cont : Continuous g₁) {y : ℝ} (hy0 : (g₁ 0 : ℝ) ≤ y) (hy1 : y ≤ (g₁ 1 : ℝ)) :
    ∃ t : Set.Icc (0 : ℝ) 1, (g₁ t : ℝ) = y := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : ℝ → ℝ := fun t ↦ (g₁ (clamp t) : ℝ)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_subtype_val.comp (hg₁_cont.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _))).continuousOn
  have h0 : clamp 0 = 0 := by ext; simp [clamp]
  have h1 : clamp 1 = 1 := by ext; simp [clamp]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf_cont
    ⟨by simpa [f, h0] using hy0, by simpa [f, h1] using hy1⟩
  exact ⟨⟨t, ht⟩, by simpa [f, show clamp t = ⟨t, ht⟩ by ext; simp [clamp, ht.1, ht.2]] using hft⟩

/-- Preimage of a basic interval $I(a, b)$ under `mapCoord g₁ hg₁` is a basic interval
$I(a', b')$. -/
theorem preimage_mapCoord_basicI {g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁_mono : StrictMono g₁) (hg₁_cont : Continuous g₁) {a b : ℝ} :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ b' ≤ 1 ∧ mapCoord g₁ hg₁_mono ⁻¹' basicI a b = basicI a' b' := by
  by_cases hab : b ≤ a
  · exact ⟨0, 0, le_rfl, zero_le_one, by
      rw [basicI_eq_empty_of_le hab, basicI_eq_empty_of_le le_rfl, Set.preimage_empty]⟩
  · push Not at hab
    by_cases h1 : (g₁ 1 : ℝ) ≤ a
    · refine ⟨1, 1, zero_le_one, le_rfl, ?_⟩
      rw [basicI_eq_empty_of_le le_rfl]; ext p
      simp only [Set.mem_preimage, mem_basicI_iff, x_mapCoord, sheet_mapCoord,
        Set.mem_empty_iff_false, iff_false]
      have hle : (g₁ p.xIcc : ℝ) ≤ a :=
        (Subtype.coe_le_coe.mpr (hg₁_mono.monotone
          (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.2)))).trans h1
      rintro (⟨⟨hap, -⟩, -⟩ | ⟨⟨hap, -⟩, hs⟩)
      · linarith
      · have hlt1 : p.xIcc < (1 : Set.Icc (0 : ℝ) 1) :=
          Subtype.coe_lt_coe.mp (p.coe_xIcc.symm ▸ (p.mem_Ico_of_sheet_eq_one hs).2)
        have hstrict := (Subtype.coe_lt_coe.mpr (hg₁_mono hlt1)).trans_le h1
        linarith
    · by_cases h2 : b ≤ (g₁ 0 : ℝ)
      · refine ⟨0, 0, le_rfl, zero_le_one, ?_⟩
        rw [basicI_eq_empty_of_le le_rfl]; ext p
        simp only [Set.mem_preimage, mem_basicI_iff, x_mapCoord, sheet_mapCoord,
          Set.mem_empty_iff_false, iff_false]
        have hge : b ≤ (g₁ p.xIcc : ℝ) := h2.trans (Subtype.coe_le_coe.mpr
          (hg₁_mono.monotone (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.1))))
        rintro (⟨⟨-, hpb⟩, hs⟩ | ⟨⟨-, hpb⟩, -⟩)
        · have h0lt : (0 : Set.Icc (0 : ℝ) 1) < p.xIcc :=
            Subtype.coe_lt_coe.mp (p.coe_xIcc.symm ▸ (p.mem_Ioc_of_sheet_eq_zero hs).1)
          have hstrict := h2.trans_lt (Subtype.coe_lt_coe.mpr (hg₁_mono h0lt))
          linarith
        · linarith
      · push Not at h1 h2
        have hlower : ∃ a' : ℝ, 0 ≤ a' ∧ a' ≤ 1 ∧
            (∀ p : TrimmedSplitInterval, p.sheet = 0 → (a < (g₁ p.xIcc : ℝ) ↔ a' < p.x)) ∧
            (∀ p : TrimmedSplitInterval, p.sheet = 1 → (a ≤ (g₁ p.xIcc : ℝ) ↔ a' ≤ p.x)) := by
          by_cases ha0 : a < (g₁ 0 : ℝ)
          · refine ⟨0, le_rfl, zero_le_one, fun p hs ↦ ?_, fun p _ ↦ ?_⟩
            · exact ⟨fun _ ↦ (p.mem_Ioc_of_sheet_eq_zero hs).1,
                fun _ ↦ ha0.trans_le (Subtype.coe_le_coe.mpr
                  (hg₁_mono.monotone (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.1))))⟩
            · exact ⟨fun _ ↦ p.x_mem_Icc.1,
                fun _ ↦ ha0.le.trans (Subtype.coe_le_coe.mpr
                  (hg₁_mono.monotone (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.1))))⟩
          · push Not at ha0; obtain ⟨t, ht⟩ := exists_preimage_Icc_val hg₁_cont ha0 h1.le
            refine ⟨t.1, t.2.1, t.2.2, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
            · rw [← ht, Subtype.coe_lt_coe, hg₁_mono.lt_iff_lt, ← Subtype.coe_lt_coe, coe_xIcc]
            · rw [← ht, Subtype.coe_le_coe, hg₁_mono.le_iff_le, ← Subtype.coe_le_coe, coe_xIcc]
        have hupper : ∃ b' : ℝ, 0 ≤ b' ∧ b' ≤ 1 ∧
            (∀ p : TrimmedSplitInterval, p.sheet = 0 → ((g₁ p.xIcc : ℝ) ≤ b ↔ p.x ≤ b')) ∧
            (∀ p : TrimmedSplitInterval, p.sheet = 1 → ((g₁ p.xIcc : ℝ) < b ↔ p.x < b')) := by
          by_cases hb1 : (g₁ 1 : ℝ) < b
          · refine ⟨1, zero_le_one, le_rfl, fun p _ ↦ ?_, fun p hs ↦ ?_⟩
            · exact ⟨fun _ ↦ p.x_mem_Icc.2,
                fun _ ↦ (Subtype.coe_le_coe.mpr
                  (hg₁_mono.monotone
                    (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.2)))).trans hb1.le⟩
            · exact ⟨fun _ ↦ (p.mem_Ico_of_sheet_eq_one hs).2,
                fun _ ↦ (Subtype.coe_le_coe.mpr
                  (hg₁_mono.monotone
                    (Subtype.coe_le_coe.mp (p.coe_xIcc.symm ▸ p.x_mem_Icc.2)))).trans_lt hb1⟩
          · push Not at hb1; obtain ⟨s, hs⟩ := exists_preimage_Icc_val hg₁_cont h2.le hb1
            refine ⟨s.1, s.2.1, s.2.2, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
            · rw [← hs, Subtype.coe_le_coe, hg₁_mono.le_iff_le, ← Subtype.coe_le_coe, coe_xIcc]
            · rw [← hs, Subtype.coe_lt_coe, hg₁_mono.lt_iff_lt, ← Subtype.coe_lt_coe, coe_xIcc]
        obtain ⟨a', ha'0, -, ha'0_iff, ha'1_iff⟩ := hlower
        obtain ⟨b', -, hb'1, hb'0_iff, hb'1_iff⟩ := hupper
        refine ⟨a', b', ha'0, hb'1, ?_⟩
        ext p; simp only [Set.mem_preimage, mem_basicI_iff, x_mapCoord, sheet_mapCoord]
        rcases p.sheet_eq_zero_or_one with hs | hs
        · simp only [hs, zero_ne_one, and_false, or_false, and_true, Set.mem_Ioc]
          exact and_congr (ha'0_iff p hs) (hb'0_iff p hs)
        · simp only [hs, one_ne_zero, and_false, false_or, and_true, Set.mem_Ico]
          exact and_congr (ha'1_iff p hs) (hb'1_iff p hs)

/-- For strictly increasing continuous $g_1 : [0, 1] \to [0, 1]$, the coordinate map
$g_1 \times \mathrm{id} : \mathbb{I} \to \mathbb{I}$ is continuous. -/
theorem continuous_mapCoord {g₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hg₁_mono : StrictMono g₁) (hg₁_cont : Continuous g₁) :
    Continuous (mapCoord g₁ hg₁_mono) := by
  rw [continuous_def]; intro U hU
  obtain ⟨S, hSB, rfl⟩ := isTopologicalBasis_basicI.open_eq_sUnion hU
  rw [Set.preimage_sUnion]; refine isOpen_biUnion fun B hB ↦ ?_
  rcases hSB hB with ⟨a, b, -, -, -, rfl⟩
  obtain ⟨a', b', -, -, heq⟩ := preimage_mapCoord_basicI hg₁_mono hg₁_cont (a := a) (b := b)
  rw [heq]; exact isOpen_basicI a' b'

/-- Sharpness witness: strict monotonicity cannot be weakened to monotonicity in the continuity
criterion for coordinate maps on `TrimmedSplitInterval`. -/
theorem exists_monotone_continuous_not_continuous_coord :
    ∃ (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (hg : ∀ x, (g x : ℝ) ∈ Set.Ioo 0 1),
      Monotone g ∧ Continuous g ∧
        ¬ Continuous (fun p : TrimmedSplitInterval ↦
          if p.sheet = 0 then mk0 (g p.xIcc : ℝ) (Set.Ioo_subset_Ioc_self (hg p.xIcc))
          else mk1 (g p.xIcc : ℝ) (Set.Ioo_subset_Ico_self (hg p.xIcc))) := by
  let half : Set.Icc (0 : ℝ) 1 := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ half
  have hmem01 : ∀ x, (g x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨g, hmem01, fun _ _ _ ↦ le_rfl, continuous_const, fun hcont ↦ ?_⟩
  let f : TrimmedSplitInterval → TrimmedSplitInterval := fun p ↦
    if p.sheet = 0 then mk0 (g p.xIcc : ℝ) (Set.Ioo_subset_Ioc_self (hmem01 p.xIcc))
    else mk1 (g p.xIcc : ℝ) (Set.Ioo_subset_Ico_self (hmem01 p.xIcc))
  have hpre : f ⁻¹' basicI (1 / 2) 1 = {p : TrimmedSplitInterval | p.sheet = 1} := by
    ext p; rcases p.sheet_eq_zero_or_one with hs | hs
    · simp [f, hs, g, half]
    · simp [f, hs, g, half]; norm_num
  have hopen : IsOpen {p : TrimmedSplitInterval | p.sheet = 1} := by
    rw [← hpre]; exact (isOpen_basicI (1 / 2) 1).preimage hcont
  let h01 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  let p0 : TrimmedSplitInterval := mk1 0 h01
  obtain ⟨_, ⟨a, b, ha, hab, hb, rfl⟩, hp0, hsub⟩ :=
    isTopologicalBasis_basicI.exists_subset_of_mem_open (sheet_mk1 0 h01 : p0.sheet = 1) hopen
  have ha_le : a ≤ 0 := (mem_basicI_iff.mp hp0).elim
    (fun h ↦ absurd ((sheet_mk1 0 h01).symm.trans h.2) one_ne_zero)
    (fun h ↦ (x_mk1 0 h01).symm ▸ h.1.1)
  have hb2_mem : b / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hab, ha], by linarith [hab, hb]⟩
  have hmem : mk0 (b / 2) hb2_mem ∈ basicI a b :=
    mem_basicI_iff.mpr (Or.inl ⟨⟨(x_mk0 _ _).symm ▸ by linarith [hab, ha_le],
      (x_mk0 _ _).symm ▸ by linarith [hab]⟩, sheet_mk0 _ _⟩)
  exact zero_ne_one ((sheet_mk0 _ _).symm.trans (hsub hmem))

end TrimmedSplitInterval

end Papers.arxiv_2208_14253
