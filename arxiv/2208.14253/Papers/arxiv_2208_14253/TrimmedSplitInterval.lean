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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Bases

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order

/-!
# The Trimmed Split Interval $\mathbb{I}$: Carrier and Basis Topology

This module constructs the trimmed split interval
$\mathbb{I} = (0, 1] \times \{0\} \cup [0, 1) \times \{1\}$ from Section 2 of Krzysztof Leśniak
and Magdalena Nowak, *Split square and split carpet as examples of non-metrizable IFS attractors*
(`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

It equips `TrimmedSplitInterval` with both the two-form Engelking basis ($I_0(a, b)$ and
$I_1(a, b)$) and the scaled split-interval basis ($I(a, b)$), proves their equivalence, and
establishes intersection, complement, openness, closedness, and clopenness laws for basic sets.

## Main declarations

- `Papers.arxiv_2208_14253.trimmedSplitIntervalSet`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval`:
  carrier $(0, 1] \times \{0\} \cup [0, 1) \times \{1\} \subseteq \mathbb{R} \times \mathbb{N}$.
- `Papers.arxiv_2208_14253.TrimmedSplitInterval.x`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.sheet`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.xIcc`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.mk0`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.mk1`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.ext`:
  coordinate/sheet projections, sheet constructors, and extensionality.
- `Papers.arxiv_2208_14253.TrimmedSplitInterval.basicI0`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.basicI1`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.basicI`:
  Engelking basic sets $I_0(a, b)$, $I_1(a, b)$ and scaled split intervals $I(a, b)$.
- `Papers.arxiv_2208_14253.TrimmedSplitInterval.instTopologicalSpace_eq_generateFrom_basicI`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.isTopologicalBasis_basicI`,
  `Papers.arxiv_2208_14253.TrimmedSplitInterval.isClopen_basicI`:
  basis equivalence and clopenness of $I(a, b)$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 2 (lines 269–297): definition of $\mathbb{I}$,
  Engelking basis $I_0(a, b), I_1(a, b)$, scaled split intervals $I(a, b)$, and basis equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

open Filter Set Topology

/-- Underlying subset $(0, 1] \times \{0\} \cup [0, 1) \times \{1\}$ inside
$\mathbb{R} \times \mathbb{N}$ of the trimmed split interval $\mathbb{I}$. -/
@[expose] def trimmedSplitIntervalSet : Set (ℝ × ℕ) :=
  Set.Ioc 0 1 ×ˢ {0} ∪ Set.Ico 0 1 ×ˢ {1}

/-- Definitional expansion of `trimmedSplitIntervalSet`. -/
lemma trimmedSplitIntervalSet_def :
    trimmedSplitIntervalSet = Set.Ioc 0 1 ×ˢ {0} ∪ Set.Ico 0 1 ×ˢ {1} := rfl

/-- Membership characterization for `trimmedSplitIntervalSet`. -/
@[simp, grind =] lemma mem_trimmedSplitIntervalSet_iff {p : ℝ × ℕ} :
    p ∈ trimmedSplitIntervalSet ↔
      (p.1 ∈ Set.Ioc 0 1 ∧ p.2 = 0) ∨ (p.1 ∈ Set.Ico 0 1 ∧ p.2 = 1) := by
  simp [trimmedSplitIntervalSet]

/-- The trimmed split interval $\mathbb{I} = (0, 1] \times \{0\} \cup [0, 1) \times \{1\}$. -/
@[expose] def TrimmedSplitInterval : Type := ↥trimmedSplitIntervalSet

namespace TrimmedSplitInterval

/-- Real coordinate projection $\mathbb{I} \to \mathbb{R}$. -/
def x (p : TrimmedSplitInterval) : ℝ := p.1.1

/-- Definitional expansion of `TrimmedSplitInterval.x`. -/
lemma x_def (p : TrimmedSplitInterval) : p.x = p.1.1 := (rfl)

/-- Sheet index projection $\mathbb{I} \to \mathbb{N}$ taking values in $\{0, 1\}$. -/
def sheet (p : TrimmedSplitInterval) : ℕ := p.1.2

/-- Definitional expansion of `TrimmedSplitInterval.sheet`. -/
lemma sheet_def (p : TrimmedSplitInterval) : p.sheet = p.1.2 := (rfl)

/-- Defining sheet-and-interval disjunction for a point of `TrimmedSplitInterval`. -/
theorem mem_cases (p : TrimmedSplitInterval) :
    (p.x ∈ Set.Ioc 0 1 ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico 0 1 ∧ p.sheet = 1) :=
  mem_trimmedSplitIntervalSet_iff.mp p.2

/-- Every point of `TrimmedSplitInterval` lies on sheet `0` or sheet `1`. -/
theorem sheet_eq_zero_or_one (p : TrimmedSplitInterval) : p.sheet = 0 ∨ p.sheet = 1 :=
  p.mem_cases.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)

/-- Points of `TrimmedSplitInterval` on sheet `0` have coordinate in $(0, 1]$. -/
theorem mem_Ioc_of_sheet_eq_zero {p : TrimmedSplitInterval} (h : p.sheet = 0) :
    p.x ∈ Set.Ioc 0 1 :=
  p.mem_cases.elim And.left fun hs ↦ absurd (h.symm.trans hs.2) zero_ne_one

/-- Points of `TrimmedSplitInterval` on sheet `1` have coordinate in $[0, 1)$. -/
theorem mem_Ico_of_sheet_eq_one {p : TrimmedSplitInterval} (h : p.sheet = 1) :
    p.x ∈ Set.Ico 0 1 :=
  p.mem_cases.elim (fun hs ↦ absurd (hs.2.symm.trans h) zero_ne_one) And.left

/-- Every point of `TrimmedSplitInterval` has coordinate in $[0, 1]$. -/
theorem x_mem_Icc (p : TrimmedSplitInterval) : p.x ∈ Set.Icc (0 : ℝ) 1 :=
  p.mem_cases.elim (fun h ↦ Set.Ioc_subset_Icc_self h.1) (fun h ↦ Set.Ico_subset_Icc_self h.1)

/-- Coordinate projection of `TrimmedSplitInterval` into `Set.Icc (0 : ℝ) 1`. -/
def xIcc (p : TrimmedSplitInterval) : Set.Icc (0 : ℝ) 1 := ⟨p.x, p.x_mem_Icc⟩

/-- Definitional expansion of `TrimmedSplitInterval.xIcc`. -/
lemma xIcc_def (p : TrimmedSplitInterval) : p.xIcc = ⟨p.x, p.x_mem_Icc⟩ := (rfl)

/-- Coercion of `p.xIcc` to `ℝ` equals `p.x`. -/
@[simp, grind =] lemma coe_xIcc (p : TrimmedSplitInterval) : (p.xIcc : ℝ) = p.x := (rfl)

/-- Construct a point on $(0, 1] \times \{0\} \subseteq \mathbb{I}$. -/
def mk0 (x : ℝ) (hx : x ∈ Set.Ioc 0 1) : TrimmedSplitInterval := ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩

/-- Definitional expansion of `TrimmedSplitInterval.mk0`. -/
lemma mk0_def (x : ℝ) (hx : x ∈ Set.Ioc 0 1) : mk0 x hx = ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩ := (rfl)

/-- Construct a point on $[0, 1) \times \{1\} \subseteq \mathbb{I}$. -/
def mk1 (x : ℝ) (hx : x ∈ Set.Ico 0 1) : TrimmedSplitInterval := ⟨(x, 1), Or.inr ⟨hx, rfl⟩⟩

/-- Definitional expansion of `TrimmedSplitInterval.mk1`. -/
lemma mk1_def (x : ℝ) (hx : x ∈ Set.Ico 0 1) : mk1 x hx = ⟨(x, 1), Or.inr ⟨hx, rfl⟩⟩ := (rfl)

@[simp, grind =] lemma x_mk0 (x : ℝ) (hx : x ∈ Set.Ioc 0 1) : (mk0 x hx).x = x := (rfl)
@[simp, grind =] lemma sheet_mk0 (x : ℝ) (hx : x ∈ Set.Ioc 0 1) : (mk0 x hx).sheet = 0 := (rfl)
@[simp, grind =] lemma x_mk1 (x : ℝ) (hx : x ∈ Set.Ico 0 1) : (mk1 x hx).x = x := (rfl)
@[simp, grind =] lemma sheet_mk1 (x : ℝ) (hx : x ∈ Set.Ico 0 1) : (mk1 x hx).sheet = 1 := (rfl)
@[simp, grind =] lemma xIcc_mk0 (x : ℝ) (hx : x ∈ Set.Ioc 0 1) :
    (mk0 x hx).xIcc = ⟨x, Set.Ioc_subset_Icc_self hx⟩ := (rfl)
@[simp, grind =] lemma xIcc_mk1 (x : ℝ) (hx : x ∈ Set.Ico 0 1) :
    (mk1 x hx).xIcc = ⟨x, Set.Ico_subset_Icc_self hx⟩ := (rfl)

/-- Points of `TrimmedSplitInterval` are determined by coordinate and sheet index. -/
@[ext] theorem ext {p q : TrimmedSplitInterval} (hx : p.x = q.x) (hs : p.sheet = q.sheet) :
    p = q := Subtype.ext (Prod.ext hx hs)

/-- `TrimmedSplitInterval` is inhabited by $(1, 0)$. -/
instance instInhabited : Inhabited TrimmedSplitInterval := ⟨mk0 1 ⟨zero_lt_one, le_rfl⟩⟩

/-- `TrimmedSplitInterval` is nontrivial, witnessed by $(0, 1) \ne (1, 0)$. -/
instance instNontrivial : Nontrivial TrimmedSplitInterval :=
  ⟨⟨mk1 0 ⟨le_rfl, zero_lt_one⟩, mk0 1 ⟨zero_lt_one, le_rfl⟩,
    fun h ↦ zero_ne_one (congrArg x h)⟩⟩

/-! #### Basic sets and topology on `TrimmedSplitInterval` -/

/-- First Engelking basic neighborhood $I_0(a, b)$ in `TrimmedSplitInterval`. -/
def basicI0 (a b : ℝ) : Set TrimmedSplitInterval :=
  {p | (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ioo a b ∧ p.sheet = 1)}

/-- Definitional expansion of `TrimmedSplitInterval.basicI0`. -/
lemma basicI0_def (a b : ℝ) :
    basicI0 a b = {p | (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ioo a b ∧ p.sheet = 1)} :=
  (rfl)

@[simp, grind =] lemma mem_basicI0_iff {p : TrimmedSplitInterval} {a b : ℝ} :
    p ∈ basicI0 a b ↔ (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ioo a b ∧ p.sheet = 1) :=
  Iff.rfl

/-- Second Engelking basic neighborhood $I_1(a, b)$ in `TrimmedSplitInterval`. -/
def basicI1 (a b : ℝ) : Set TrimmedSplitInterval :=
  {p | (p.x ∈ Set.Ioo a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1)}

/-- Definitional expansion of `TrimmedSplitInterval.basicI1`. -/
lemma basicI1_def (a b : ℝ) :
    basicI1 a b = {p | (p.x ∈ Set.Ioo a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1)} :=
  (rfl)

@[simp, grind =] lemma mem_basicI1_iff {p : TrimmedSplitInterval} {a b : ℝ} :
    p ∈ basicI1 a b ↔ (p.x ∈ Set.Ioo a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1) :=
  Iff.rfl

/-- Scaled split interval $I(a, b) = (a, b] \times \{0\} \cup [a, b) \times \{1\}$. -/
def basicI (a b : ℝ) : Set TrimmedSplitInterval :=
  {p | (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1)}

/-- Definitional expansion of `TrimmedSplitInterval.basicI`. -/
lemma basicI_def (a b : ℝ) :
    basicI a b = {p | (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1)} :=
  (rfl)

@[simp, grind =] lemma mem_basicI_iff {p : TrimmedSplitInterval} {a b : ℝ} :
    p ∈ basicI a b ↔ (p.x ∈ Set.Ioc a b ∧ p.sheet = 0) ∨ (p.x ∈ Set.Ico a b ∧ p.sheet = 1) :=
  Iff.rfl

/-- Topology on `TrimmedSplitInterval` generated by $\{I_0(a, b)\} \cup \{I_1(a, b)\}$
for $0 \le a < b \le 1$. -/
@[instance_reducible]
def instTopologicalSpace : TopologicalSpace TrimmedSplitInterval :=
  TopologicalSpace.generateFrom
    ({s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI0 a b} ∪
      {s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI1 a b})

attribute [instance] instTopologicalSpace

/-- Definitional expansion of `TrimmedSplitInterval.instTopologicalSpace`. -/
lemma instTopologicalSpace_def :
    instTopologicalSpace =
      TopologicalSpace.generateFrom
        ({s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI0 a b} ∪
          {s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI1 a b}) := (rfl)

/-- Every scaled split interval $I(a, b)$ is the union $I_0(a, b) \cup I_1(a, b)$. -/
theorem basicI_eq_union (a b : ℝ) : basicI a b = basicI0 a b ∪ basicI1 a b := by
  ext p
  simp only [mem_basicI_iff, Set.mem_union, mem_basicI0_iff, mem_basicI1_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inr h)),
    fun h ↦ h.elim
      (fun h' ↦ h'.elim Or.inl fun ⟨hx, hs⟩ ↦ Or.inr ⟨Set.Ioo_subset_Ico_self hx, hs⟩)
      (fun h' ↦ h'.elim (fun ⟨hx, hs⟩ ↦ Or.inl ⟨Set.Ioo_subset_Ioc_self hx, hs⟩) Or.inr)⟩

/-- For $a < b$, $I_0(a, b) = \bigcup_{n \in \mathbb{N}} I(a + (b - a)/(n + 1), b)$. -/
theorem basicI0_eq_iUnion {a b : ℝ} (hab : a < b) :
    basicI0 a b = ⋃ n : ℕ, basicI (a + (b - a) / ((n : ℝ) + 1)) b := by
  ext p
  simp only [mem_basicI0_iff, Set.mem_iUnion, mem_basicI_iff]
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro (⟨⟨hap, hpb⟩, hs⟩ | ⟨⟨hap, hpb⟩, hs⟩) <;>
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hap) hba)
      have hmul := mul_lt_mul_of_pos_right hn hba
      rw [div_mul_cancel₀ _ hba.ne'] at hmul
      have hdiv : (b - a) / ((n : ℝ) + 1) < p.x - a := by
        simpa [one_div, div_eq_inv_mul] using hmul
      first | exact ⟨n, Or.inl ⟨⟨by linarith, hpb⟩, hs⟩⟩
            | exact ⟨n, Or.inr ⟨⟨by linarith, hpb⟩, hs⟩⟩
  · rintro ⟨n, ⟨⟨han, hpb⟩, hs⟩ | ⟨⟨han, hpb⟩, hs⟩⟩
    · have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
      exact Or.inl ⟨⟨by linarith, hpb⟩, hs⟩
    · have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
      exact Or.inr ⟨⟨by linarith, hpb⟩, hs⟩

/-- For $a < b$, $I_1(a, b) = \bigcup_{n \in \mathbb{N}} I(a, b - (b - a)/(n + 1))$. -/
theorem basicI1_eq_iUnion {a b : ℝ} (hab : a < b) :
    basicI1 a b = ⋃ n : ℕ, basicI a (b - (b - a) / ((n : ℝ) + 1)) := by
  ext p
  simp only [mem_basicI1_iff, Set.mem_iUnion, mem_basicI_iff]
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro (⟨⟨hap, hpb⟩, hs⟩ | ⟨⟨hap, hpb⟩, hs⟩) <;>
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hpb) hba)
      have hmul := mul_lt_mul_of_pos_right hn hba
      rw [div_mul_cancel₀ _ hba.ne'] at hmul
      have hdiv : (b - a) / ((n : ℝ) + 1) < b - p.x := by
        simpa [one_div, div_eq_inv_mul] using hmul
      first | exact ⟨n, Or.inl ⟨⟨hap, by linarith⟩, hs⟩⟩
            | exact ⟨n, Or.inr ⟨⟨hap, by linarith⟩, hs⟩⟩
  · rintro ⟨n, ⟨⟨hap, hbn⟩, hs⟩ | ⟨⟨hap, hbn⟩, hs⟩⟩
    · have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
      exact Or.inl ⟨⟨hap, by linarith⟩, hs⟩
    · have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
      exact Or.inr ⟨⟨hap, by linarith⟩, hs⟩

/-- When $b \le a$, the scaled split interval $I(a, b)$ is empty. -/
theorem basicI_eq_empty_of_le {a b : ℝ} (hab : b ≤ a) : basicI a b = ∅ := by
  ext p; simp only [mem_basicI_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩) <;> linarith

/-- The unit scaled split interval $I(0, 1)$ is the entire space `TrimmedSplitInterval`. -/
@[simp] theorem basicI_zero_one : basicI 0 1 = Set.univ := by
  ext p; simp only [mem_basicI_iff, Set.mem_univ, iff_true]; exact p.mem_cases

/-- Intersection formula $I(a, b) \cap I(a', b') = I(a \vee a', b \wedge b')$. -/
theorem basicI_inter (a b a' b' : ℝ) :
    basicI a b ∩ basicI a' b' = basicI (a ⊔ a') (b ⊓ b') := by
  ext p
  simp only [Set.mem_inter_iff, mem_basicI_iff, ← Set.Ioc_inter_Ioc, ← Set.Ico_inter_Ico,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hx, hs⟩ | ⟨hx, hs⟩, ⟨hx', hs'⟩ | ⟨hx', hs'⟩⟩
    · exact Or.inl ⟨⟨hx, hx'⟩, hs⟩
    · omega
    · omega
    · exact Or.inr ⟨⟨hx, hx'⟩, hs⟩
  · rintro (⟨⟨hx, hx'⟩, hs⟩ | ⟨⟨hx, hx'⟩, hs⟩)
    · exact ⟨Or.inl ⟨hx, hs⟩, Or.inl ⟨hx', hs⟩⟩
    · exact ⟨Or.inr ⟨hx, hs⟩, Or.inr ⟨hx', hs⟩⟩

/-- For $0 \le a$ and $b \le 1$, $I(a, b)$ is nonempty iff $a < b$. -/
theorem nonempty_basicI_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (basicI a b).Nonempty ↔ a < b :=
  ⟨fun hne ↦ by_contra fun hba ↦
      Set.not_nonempty_empty (basicI_eq_empty_of_le (not_lt.mp hba) ▸ hne),
    fun hab ↦ ⟨mk1 a ⟨ha, hab.trans_le hb⟩, Or.inr ⟨⟨le_rfl, hab⟩, rfl⟩⟩⟩

/-- For $0 \le a$ and $b \le 1$, $I(a, b) = \emptyset$ iff $b \le a$. -/
theorem basicI_eq_empty_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    basicI a b = ∅ ↔ b ≤ a := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_basicI_iff ha hb, not_lt]

/-- Complement formula $\mathbb{I} \setminus I(a, b) = I(0, a) \cup I(b, 1)$. -/
theorem compl_basicI (a b : ℝ) : (basicI a b)ᶜ = basicI 0 a ∪ basicI b 1 := by
  ext p
  simp only [Set.mem_compl_iff, mem_basicI_iff, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
  rcases p.mem_cases with ⟨⟨hx0, hx1⟩, hs⟩ | ⟨⟨hx0, hx1⟩, hs⟩
  · simp only [hs, zero_ne_one, and_false, and_true, or_false]
    constructor
    · intro h; by_cases hxa : p.x ≤ a
      · exact Or.inl ⟨hx0, hxa⟩
      · exact Or.inr ⟨by grind, hx1⟩
    · rintro (⟨-, hxa⟩ | ⟨hbx, -⟩) ⟨hax, hxb⟩ <;> linarith
  · simp only [hs, one_ne_zero, and_false, and_true, false_or]
    constructor
    · intro h; by_cases hxa : p.x < a
      · exact Or.inl ⟨hx0, hxa⟩
      · exact Or.inr ⟨by grind, hx1⟩
    · rintro (⟨-, hxa⟩ | ⟨hbx, -⟩) ⟨hax, hxb⟩ <;> linarith

/-- Equivalence between the Engelking two-form basis and the scaled split-interval basis. -/
theorem instTopologicalSpace_eq_generateFrom_basicI :
    instTopologicalSpace =
      TopologicalSpace.generateFrom
        {s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI a b} := by
  refine le_antisymm (le_generateFrom fun s ⟨a, b, ha, hab, hb, hs⟩ ↦ ?_)
      (le_generateFrom fun s hs ↦ ?_)
  · subst hs; rw [basicI_eq_union]
    exact (@TopologicalSpace.isOpen_generateFrom_of_mem _ _ _
        (Or.inl ⟨a, b, ha, hab, hb, rfl⟩)).union
      (@TopologicalSpace.isOpen_generateFrom_of_mem _ _ _ (Or.inr ⟨a, b, ha, hab, hb, rfl⟩))
  · rcases hs with ⟨a, b, ha, hab, hb, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩
    · rw [basicI0_eq_iUnion hab]
      refine @isOpen_iUnion _ _ (TopologicalSpace.generateFrom _) _ fun n ↦ ?_
      rcases n with _ | m
      · rw [show a + (b - a) / (((0 : ℕ) : ℝ) + 1) = b by ring, basicI_eq_empty_of_le le_rfl]
        exact @isOpen_empty _ (TopologicalSpace.generateFrom _)
      · have hpos : 0 ≤ (b - a) / (((m + 1 : ℕ) : ℝ) + 1) :=
          div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
        have hlt : (b - a) / (((m + 1 : ℕ) : ℝ) + 1) < b - a :=
          div_lt_self (sub_pos.mpr hab) (by norm_cast; omega)
        exact @TopologicalSpace.isOpen_generateFrom_of_mem _ _ _
          ⟨a + (b - a) / (((m + 1 : ℕ) : ℝ) + 1), b, by linarith, by linarith, hb, rfl⟩
    · rw [basicI1_eq_iUnion hab]
      refine @isOpen_iUnion _ _ (TopologicalSpace.generateFrom _) _ fun n ↦ ?_
      rcases n with _ | m
      · rw [show b - (b - a) / (((0 : ℕ) : ℝ) + 1) = a by ring, basicI_eq_empty_of_le le_rfl]
        exact @isOpen_empty _ (TopologicalSpace.generateFrom _)
      · have hlt : (b - a) / (((m + 1 : ℕ) : ℝ) + 1) < b - a :=
          div_lt_self (sub_pos.mpr hab) (by norm_cast; omega)
        have hpos : 0 ≤ (b - a) / (((m + 1 : ℕ) : ℝ) + 1) :=
          div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
        exact @TopologicalSpace.isOpen_generateFrom_of_mem _ _ _
          ⟨a, b - (b - a) / (((m + 1 : ℕ) : ℝ) + 1), ha, by linarith, by linarith, rfl⟩

/-- The family $\{I(a, b) \mid 0 \le a < b \le 1\}$ is a topological basis for
`TrimmedSplitInterval`. -/
theorem isTopologicalBasis_basicI :
    TopologicalSpace.IsTopologicalBasis
      {s | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s = basicI a b} where
  exists_subset_inter := by
    rintro _ ⟨a, b, ha, -, hb, rfl⟩ _ ⟨a', b', ha', -, hb', rfl⟩ p hp
    have hab_inter := basicI_inter a b a' b'
    have hlt := (nonempty_basicI_iff (le_sup_of_le_left ha) (inf_le_of_left_le hb)).mp
      ⟨p, hab_inter ▸ hp⟩
    exact ⟨basicI (a ⊔ a') (b ⊓ b'),
      ⟨a ⊔ a', b ⊓ b', le_sup_of_le_left ha, hlt, inf_le_of_left_le hb, rfl⟩,
      hab_inter ▸ hp, hab_inter.symm.subset⟩
  sUnion_eq := by
    ext p; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨basicI 0 1, ⟨0, 1, le_rfl, zero_lt_one, le_rfl, rfl⟩, basicI_zero_one ▸ Set.mem_univ p⟩
  eq_generateFrom := instTopologicalSpace_eq_generateFrom_basicI

/-- Every scaled split interval $I(a, b)$ is open in `TrimmedSplitInterval`. -/
theorem isOpen_basicI (a b : ℝ) : IsOpen (basicI a b) := by
  have heq : basicI a b = basicI (a ⊔ 0) (b ⊓ 1) := by
    rw [← basicI_inter, basicI_zero_one, Set.inter_univ]
  rw [heq]
  by_cases hlt : a ⊔ 0 < b ⊓ 1
  · exact isTopologicalBasis_basicI.isOpen ⟨_, _, le_sup_right, hlt, inf_le_right, rfl⟩
  · rw [basicI_eq_empty_of_le (not_lt.mp hlt)]; exact isOpen_empty

/-- Every basic set $I_0(a, b)$ is open in `TrimmedSplitInterval`. -/
theorem isOpen_basicI0 (a b : ℝ) : IsOpen (basicI0 a b) := by
  by_cases hab : a < b
  · rw [basicI0_eq_iUnion hab]; exact isOpen_iUnion fun _ ↦ isOpen_basicI _ _
  · have hemp : basicI0 a b = ∅ := by
      ext p; simp only [mem_basicI0_iff, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩) <;> linarith
    rw [hemp]; exact isOpen_empty

/-- Every basic set $I_1(a, b)$ is open in `TrimmedSplitInterval`. -/
theorem isOpen_basicI1 (a b : ℝ) : IsOpen (basicI1 a b) := by
  by_cases hab : a < b
  · rw [basicI1_eq_iUnion hab]; exact isOpen_iUnion fun _ ↦ isOpen_basicI _ _
  · have hemp : basicI1 a b = ∅ := by
      ext p; simp only [mem_basicI1_iff, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩) <;> linarith
    rw [hemp]; exact isOpen_empty

/-- Every scaled split interval $I(a, b)$ is closed in `TrimmedSplitInterval`. -/
theorem isClosed_basicI (a b : ℝ) : IsClosed (basicI a b) := by
  rw [← isOpen_compl_iff, compl_basicI]; exact (isOpen_basicI 0 a).union (isOpen_basicI b 1)

/-- Every scaled split interval $I(a, b)$ is clopen in `TrimmedSplitInterval`. -/
theorem isClopen_basicI (a b : ℝ) : IsClopen (basicI a b) :=
  ⟨isClosed_basicI a b, isOpen_basicI a b⟩

end TrimmedSplitInterval

end Papers.arxiv_2208_14253
