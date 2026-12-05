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

public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2208_14253.SplitSquare

/-!
# Sorgenfrey-Plane Slices of the Split Square $\mathbb{Q}$

This module formalizes the quadrant-slice geometry of `SplitSquare` from Section 2 of Krzysztof
Leśniak and Magdalena Nowak, *Split square and split carpet as examples of non-metrizable IFS
attractors* (`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

Each quadrant slice $\{p \in \mathbb{Q} \mid p.\mathrm{sheet} = t\}$ ($t \in \{1, 2, 3, 4\}$) is
shown to be homeomorphic to $[0, 1) \times [0, 1)$ in the Sorgenfrey plane
`TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine` via orientation-matching
coordinate reflections, and to be dense in $\mathbb{Q}$ while neither open nor closed.

## Main declarations

- `Papers.arxiv_2208_14253.SplitSquare.SorgenfreyIco`:
  subspace $[0, 1)$ of `TopologicalSpace.SorgenfreyLine`.
- `Papers.arxiv_2208_14253.SplitSquare.sheetHomeomorphSorgenfreyIco`,
  `Papers.arxiv_2208_14253.SplitSquare.sheetFourHomeomorphSorgenfreyIco`:
  homeomorphisms from each quadrant slice $\{p \in \mathbb{Q} \mid p.\mathrm{sheet} = t\}$ onto
  `SorgenfreyIco × SorgenfreyIco`.
- `Papers.arxiv_2208_14253.SplitSquare.dense_slice`,
  `Papers.arxiv_2208_14253.SplitSquare.not_isOpen_slice`,
  `Papers.arxiv_2208_14253.SplitSquare.not_isClosed_slice`:
  density and non-openness / non-closedness of each quadrant slice in $\mathbb{Q}$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 2 (lines 218–222, ):
  each slice $\mathbb{Q} \cap [0, 1]^2 \times \{t\}$ ($t = 1, 2, 3, 4$) carries the topology
  induced from the Sorgenfrey plane.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

namespace SplitSquare

open Filter Set Topology
open TopologicalSpace (SorgenfreyLine)

/-- Points of `TopologicalSpace.SorgenfreyLine` lying in $[0, 1)$. -/
abbrev SorgenfreyIco : Type := {s : SorgenfreyLine | s.toReal ∈ Set.Ico (0 : ℝ) 1}

/-- Ambient coordinate reflection map from `SplitSquare` into the Sorgenfrey plane
`SorgenfreyLine × SorgenfreyLine` aligning sheet `t` with $[0, 1) \times [0, 1)$. -/
def sliceToSorgenfreyAux (t : ℕ) (p : SplitSquare) : SorgenfreyLine × SorgenfreyLine :=
  match t with
  | 1 => (SorgenfreyLine.ofReal p.x, SorgenfreyLine.ofReal (1 - p.y))
  | 2 => (SorgenfreyLine.ofReal (1 - p.x), SorgenfreyLine.ofReal (1 - p.y))
  | 3 => (SorgenfreyLine.ofReal (1 - p.x), SorgenfreyLine.ofReal p.y)
  | _ => (SorgenfreyLine.ofReal p.x, SorgenfreyLine.ofReal p.y)

lemma sliceToSorgenfreyAux_mem {t : ℕ} {p : SplitSquare} (hp : p.sheet = t) :
    (sliceToSorgenfreyAux t p).1.toReal ∈ Set.Ico (0 : ℝ) 1 ∧
    (sliceToSorgenfreyAux t p).2.toReal ∈ Set.Ico (0 : ℝ) 1 := by
  rcases p.mem_cases with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩
  · have ht : t = 1 := hp.symm.trans hs; subst ht
    simp only [sliceToSorgenfreyAux, SorgenfreyLine.toReal_ofReal, Set.mem_Ico]
    exact ⟨hx, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  · have ht : t = 2 := hp.symm.trans hs; subst ht
    simp only [sliceToSorgenfreyAux, SorgenfreyLine.toReal_ofReal, Set.mem_Ico]
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  · have ht : t = 3 := hp.symm.trans hs; subst ht
    simp only [sliceToSorgenfreyAux, SorgenfreyLine.toReal_ofReal, Set.mem_Ico]
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩
  · have ht : t = 4 := hp.symm.trans hs; subst ht
    simp only [sliceToSorgenfreyAux, SorgenfreyLine.toReal_ofReal, Set.mem_Ico]; exact ⟨hx, hy⟩

/-- Forward map from the quadrant slice `{p : SplitSquare | p.sheet = t}` to
`SorgenfreyIco × SorgenfreyIco`. -/
def sliceToSorgenfrey (t : ℕ) (p : {p : SplitSquare | p.sheet = t}) :
    SorgenfreyIco × SorgenfreyIco :=
  (⟨(sliceToSorgenfreyAux t p.1).1, (sliceToSorgenfreyAux_mem p.2).1⟩,
   ⟨(sliceToSorgenfreyAux t p.1).2, (sliceToSorgenfreyAux_mem p.2).2⟩)

/-- Inverse coordinate map from `SorgenfreyIco × SorgenfreyIco` into `SplitSquare` at quadrant
index `t`. -/
def sorgenfreyToSliceAux (t : ℕ) (u : SorgenfreyIco × SorgenfreyIco) : SplitSquare :=
  match t with
  | 1 => mk1 u.1.1.toReal (1 - u.2.1.toReal) u.1.2
      ⟨by linarith [u.2.2.1, u.2.2.2], by linarith [u.2.2.1, u.2.2.2]⟩
  | 2 => mk2 (1 - u.1.1.toReal) (1 - u.2.1.toReal)
      ⟨by linarith [u.1.2.1, u.1.2.2], by linarith [u.1.2.1, u.1.2.2]⟩
      ⟨by linarith [u.2.2.1, u.2.2.2], by linarith [u.2.2.1, u.2.2.2]⟩
  | 3 => mk3 (1 - u.1.1.toReal) u.2.1.toReal
      ⟨by linarith [u.1.2.1, u.1.2.2], by linarith [u.1.2.1, u.1.2.2]⟩ u.2.2
  | _ => mk4 u.1.1.toReal u.2.1.toReal u.1.2 u.2.2

lemma sorgenfreyToSliceAux_sheet {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (u : SorgenfreyIco × SorgenfreyIco) : (sorgenfreyToSliceAux t u).sheet = t := by
  rcases ht with rfl | rfl | rfl | rfl
  · exact sheet_mk1 _ _ _ _
  · exact sheet_mk2 _ _ _ _
  · exact sheet_mk3 _ _ _ _
  · exact sheet_mk4 _ _ _ _

/-- Inverse map from `SorgenfreyIco × SorgenfreyIco` onto the quadrant slice
`{p : SplitSquare | p.sheet = t}` for $t \in \{1, 2, 3, 4\}$. -/
def sorgenfreyToSlice (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (u : SorgenfreyIco × SorgenfreyIco) : {p : SplitSquare | p.sheet = t} :=
  ⟨sorgenfreyToSliceAux t u, sorgenfreyToSliceAux_sheet ht u⟩

@[simp] lemma x_sorgenfreyToSliceAux_one (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 1 u).x = u.1.1.toReal := x_mk1 _ _ _ _
@[simp] lemma y_sorgenfreyToSliceAux_one (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 1 u).y = 1 - u.2.1.toReal := y_mk1 _ _ _ _
@[simp] lemma x_sorgenfreyToSliceAux_two (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 2 u).x = 1 - u.1.1.toReal := x_mk2 _ _ _ _
@[simp] lemma y_sorgenfreyToSliceAux_two (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 2 u).y = 1 - u.2.1.toReal := y_mk2 _ _ _ _
@[simp] lemma x_sorgenfreyToSliceAux_three (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 3 u).x = 1 - u.1.1.toReal := x_mk3 _ _ _ _
@[simp] lemma y_sorgenfreyToSliceAux_three (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 3 u).y = u.2.1.toReal := y_mk3 _ _ _ _
@[simp] lemma x_sorgenfreyToSliceAux_four (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 4 u).x = u.1.1.toReal := x_mk4 _ _ _ _
@[simp] lemma y_sorgenfreyToSliceAux_four (u : SorgenfreyIco × SorgenfreyIco) :
    (sorgenfreyToSliceAux 4 u).y = u.2.1.toReal := y_mk4 _ _ _ _

lemma sorgenfreyToSlice_sliceToSorgenfrey (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (p : {p : SplitSquare | p.sheet = t}) :
    sorgenfreyToSlice t ht (sliceToSorgenfrey t p) = p := by
  apply Subtype.ext; have hps : p.1.sheet = t := p.2
  rcases ht with rfl | rfl | rfl | rfl <;> ext <;>
    simp [sorgenfreyToSlice, sliceToSorgenfrey, sliceToSorgenfreyAux, hps,
      sorgenfreyToSliceAux]

lemma sliceToSorgenfrey_sorgenfreyToSlice (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (u : SorgenfreyIco × SorgenfreyIco) :
    sliceToSorgenfrey t (sorgenfreyToSlice t ht u) = u := by
  rcases ht with rfl | rfl | rfl | rfl <;> ext <;>
    simp [sorgenfreyToSlice, sliceToSorgenfrey, sliceToSorgenfreyAux]

private lemma preimage_sliceToSorgenfrey_basis (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (a b c d : SorgenfreyLine) :
    sliceToSorgenfrey t ⁻¹'
        ((Subtype.val ⁻¹' Set.Ico a b) ×ˢ (Subtype.val ⁻¹' Set.Ico c d)) =
      Subtype.val ⁻¹' (match t with
        | 1 => basicQ a.toReal b.toReal (1 - d.toReal) (1 - c.toReal)
        | 2 => basicQ (1 - b.toReal) (1 - a.toReal) (1 - d.toReal) (1 - c.toReal)
        | 3 => basicQ (1 - b.toReal) (1 - a.toReal) c.toReal d.toReal
        | _ => basicQ a.toReal b.toReal c.toReal d.toReal) := by
  ext p; have hps : p.1.sheet = t := p.2
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ico, sliceToSorgenfrey,
      sliceToSorgenfreyAux, ← SorgenfreyLine.toReal_le_toReal,
      ← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal, mem_basicQ_iff, hps,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, and_false, or_false, false_or,
      and_true, Set.mem_Ioc]
  · exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma image_sliceToSorgenfrey_basicQ (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4)
    (a b c d : ℝ) :
    sliceToSorgenfrey t '' (Subtype.val ⁻¹' basicQ a b c d) =
      match t with
      | 1 => (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal a) (SorgenfreyLine.ofReal b)) ×ˢ
          (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal (1 - d)) (SorgenfreyLine.ofReal (1 - c)))
      | 2 => (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal (1 - b))
            (SorgenfreyLine.ofReal (1 - a))) ×ˢ
          (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal (1 - d)) (SorgenfreyLine.ofReal (1 - c)))
      | 3 => (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal (1 - b))
            (SorgenfreyLine.ofReal (1 - a))) ×ˢ
          (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal c) (SorgenfreyLine.ofReal d))
      | _ => (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal a) (SorgenfreyLine.ofReal b)) ×ˢ
          (Subtype.val ⁻¹' Set.Ico (SorgenfreyLine.ofReal c) (SorgenfreyLine.ofReal d)) := by
  ext u; constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ basicQ a b c d := hp; rw [mem_basicQ_iff] at hp'
    have hps : p.1.sheet = t := p.2
    rcases ht with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Ico, sliceToSorgenfrey,
        sliceToSorgenfreyAux, ← SorgenfreyLine.toReal_le_toReal,
        ← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal] <;>
    · rcases hp' with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ <;>
        first
        | exact absurd (hs.symm.trans hps) (by decide)
        | exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩,
            ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩⟩
  · intro hu
    refine ⟨sorgenfreyToSlice t ht u, ?_, sliceToSorgenfrey_sorgenfreyToSlice t ht u⟩
    rcases ht with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal,
        ← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal] at hu
    · exact mem_basicQ_iff.mpr (Or.inl ⟨by simpa [sorgenfreyToSlice] using hu.1,
        ⟨by simp [sorgenfreyToSlice]; linarith [hu.2.2],
         by simp [sorgenfreyToSlice]; linarith [hu.2.1]⟩, sheet_mk1 _ _ _ _⟩)
    · exact mem_basicQ_iff.mpr (Or.inr (Or.inl ⟨⟨by simp [sorgenfreyToSlice]; linarith [hu.1.2],
        by simp [sorgenfreyToSlice]; linarith [hu.1.1]⟩,
        ⟨by simp [sorgenfreyToSlice]; linarith [hu.2.2],
         by simp [sorgenfreyToSlice]; linarith [hu.2.1]⟩, sheet_mk2 _ _ _ _⟩))
    · exact mem_basicQ_iff.mpr (Or.inr (Or.inr (Or.inl
        ⟨⟨by simp [sorgenfreyToSlice]; linarith [hu.1.2],
          by simp [sorgenfreyToSlice]; linarith [hu.1.1]⟩,
         by simpa [sorgenfreyToSlice] using hu.2, sheet_mk3 _ _ _ _⟩)))
    · exact mem_basicQ_iff.mpr (Or.inr (Or.inr (Or.inr
        ⟨by simpa [sorgenfreyToSlice] using hu.1,
         by simpa [sorgenfreyToSlice] using hu.2, sheet_mk4 _ _ _ _⟩)))

/-- Every quadrant slice $\{p \in \mathbb{Q} \mid p.\mathrm{sheet} = t\}$ ($t \in \{1, 2, 3, 4\}$)
is homeomorphic to $[0, 1) \times [0, 1)$ in the Sorgenfrey plane. -/
def sheetHomeomorphSorgenfreyIco (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) :
    {p : SplitSquare | p.sheet = t} ≃ₜ SorgenfreyIco × SorgenfreyIco where
  toFun := sliceToSorgenfrey t
  invFun := sorgenfreyToSlice t ht
  left_inv := sorgenfreyToSlice_sliceToSorgenfrey t ht
  right_inv := sliceToSorgenfrey_sorgenfreyToSlice t ht
  continuous_toFun := by
    have hbasis_sorg : TopologicalSpace.IsTopologicalBasis (Set.image2 (· ×ˢ ·)
        (Set.image (Set.preimage (Subtype.val : SorgenfreyIco → SorgenfreyLine))
          SorgenfreyLine.sorgenfreyBasis)
        (Set.image (Set.preimage (Subtype.val : SorgenfreyIco → SorgenfreyLine))
          SorgenfreyLine.sorgenfreyBasis)) :=
      (IsInducing.subtypeVal.isTopologicalBasis
        SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis).prod
        (IsInducing.subtypeVal.isTopologicalBasis SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis)
    rw [hbasis_sorg.eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨s, ⟨s₀, hs₀, rfl⟩, w, ⟨w₀, hw₀, rfl⟩, rfl⟩
    rcases SorgenfreyLine.mem_sorgenfreyBasis_iff.mp hs₀ with ⟨a, b, -, rfl⟩
    rcases SorgenfreyLine.mem_sorgenfreyBasis_iff.mp hw₀ with ⟨c, d, -, rfl⟩
    rw [preimage_sliceToSorgenfrey_basis t ht]
    rcases ht with rfl | rfl | rfl | rfl <;>
      exact (isOpen_basicQ _ _ _ _).preimage continuous_subtype_val
  continuous_invFun := by
    have hbasis_slice : TopologicalSpace.IsTopologicalBasis
        (Set.image (Set.preimage (Subtype.val : {p : SplitSquare | p.sheet = t} → SplitSquare))
          {s | ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧
            s = basicQ a b c d}) :=
      IsInducing.subtypeVal.isTopologicalBasis isTopologicalBasis_basicQ
    have hopen : IsOpenMap (sliceToSorgenfrey t) := hbasis_slice.isOpenMap_iff.mpr <| by
      rintro _ ⟨_, ⟨a, b, c, d, -, -, -, -, -, -, rfl⟩, rfl⟩
      rw [image_sliceToSorgenfrey_basicQ t ht]
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ((SorgenfreyLine.isOpen_Ico _ _).preimage continuous_subtype_val).prod
          ((SorgenfreyLine.isOpen_Ico _ _).preimage continuous_subtype_val)
    rw [continuous_def]; intro U hU; convert hopen U hU using 1; ext u
    exact ⟨fun hu ↦ ⟨sorgenfreyToSlice t ht u, hu, sliceToSorgenfrey_sorgenfreyToSlice t ht u⟩,
      fun ⟨p, hp, heq⟩ ↦ heq ▸ by simpa [sorgenfreyToSlice_sliceToSorgenfrey] using hp⟩

/-- The fourth quadrant slice $\{p \in \mathbb{Q} \mid p.\mathrm{sheet} = 4\}$ is homeomorphic via
$p \mapsto (p.x, p.y)$ to $[0, 1) \times [0, 1)$ in the Sorgenfrey plane. -/
def sheetFourHomeomorphSorgenfreyIco :
    {p : SplitSquare | p.sheet = 4} ≃ₜ SorgenfreyIco × SorgenfreyIco :=
  sheetHomeomorphSorgenfreyIco 4 (Or.inr (Or.inr (Or.inr rfl)))

@[simp] lemma sheetFourHomeomorphSorgenfreyIco_apply (p : {p : SplitSquare | p.sheet = 4}) :
    ((sheetFourHomeomorphSorgenfreyIco p).1.1 : SorgenfreyLine) = SorgenfreyLine.ofReal p.1.x ∧
    ((sheetFourHomeomorphSorgenfreyIco p).2.1 : SorgenfreyLine) = SorgenfreyLine.ofReal p.1.y :=
  ⟨(rfl), (rfl)⟩

/-- Each quadrant slice $\{p \in \mathbb{Q} \mid p.\mathrm{sheet} = t\}$ is dense in
`SplitSquare`. -/
theorem dense_slice {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) :
    Dense {p : SplitSquare | p.sheet = t} := by
  rw [isTopologicalBasis_basicQ.dense_iff]
  rintro _ ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, rfl⟩ -
  have hx01 : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy01 : (c + d) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨mkOfMemIoo hx01 hy01 ht, mem_basicQ_of_mem_Ioo ?_ ?_, sheet_mkOfMemIoo hx01 hy01 ht⟩
  · rw [x_mkOfMemIoo]; exact ⟨by linarith, by linarith⟩
  · rw [y_mkOfMemIoo]; exact ⟨by linarith, by linarith⟩

/-- None of the four quadrant slices is open in `SplitSquare`. -/
theorem not_isOpen_slice {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) :
    ¬ IsOpen {p : SplitSquare | p.sheet = t} := by
  intro hopen
  let s : ℕ := if t = 4 then 1 else 4
  have hs_ne : s ≠ t := by rcases ht with rfl | rfl | rfl | rfl <;> simp [s]
  have hs_mem : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
    rcases ht with rfl | rfl | rfl | rfl <;> simp [s]
  let p : SplitSquare := mkOfMemIoo (x := 1 / 2) (y := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ht
  obtain ⟨_, ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, rfl⟩, -, hsub⟩ :=
    isTopologicalBasis_basicQ.exists_subset_of_mem_open (sheet_mkOfMemIoo _ _ ht : p.sheet = t)
      hopen
  have hx01 : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy01 : (c + d) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let q : SplitSquare := mkOfMemIoo hx01 hy01 hs_mem
  have hqin : q ∈ basicQ a b c d := by
    refine mem_basicQ_of_mem_Ioo ?_ ?_
    · rw [show q.x = (a + b) / 2 from x_mkOfMemIoo hx01 hy01 hs_mem]
      exact ⟨by linarith, by linarith⟩
    · rw [show q.y = (c + d) / 2 from y_mkOfMemIoo hx01 hy01 hs_mem]
      exact ⟨by linarith, by linarith⟩
  exact hs_ne ((sheet_mkOfMemIoo hx01 hy01 hs_mem).symm.trans (hsub hqin))

/-- None of the four quadrant slices is closed in `SplitSquare`. -/
theorem not_isClosed_slice {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) :
    ¬ IsClosed {p : SplitSquare | p.sheet = t} := by
  intro hclosed
  have huniv : {p : SplitSquare | p.sheet = t} = Set.univ :=
    hclosed.closure_eq.symm.trans (dense_slice ht).closure_eq
  let s : ℕ := if t = 4 then 1 else 4
  have hs_ne : s ≠ t := by rcases ht with rfl | rfl | rfl | rfl <;> simp [s]
  have hs_mem : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
    rcases ht with rfl | rfl | rfl | rfl <;> simp [s]
  let q : SplitSquare := mkOfMemIoo (x := 1 / 2) (y := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hs_mem
  have hmem : q ∈ {p : SplitSquare | p.sheet = t} := by rw [huniv]; exact Set.mem_univ q
  exact hs_ne ((sheet_mkOfMemIoo _ _ hs_mem).symm.trans hmem)

end SplitSquare

end Papers.arxiv_2208_14253
