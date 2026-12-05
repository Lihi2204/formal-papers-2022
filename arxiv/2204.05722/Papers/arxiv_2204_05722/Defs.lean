module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import Mathlib.Topology.Order.LocalExtr

/-!
# Core Definitions for Multimodal Maps, Min-Max Sequences, and Transversal Crossings

Formalizes the foundational definitions of Sections 2 and 3 of Amigó and Giménez, *"A simplified
algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- `Papers.arxiv_2204_05722.bp`, `Papers.arxiv_2204_05722.lapInterval`,
  `Papers.arxiv_2204_05722.IsMultimodal`, `Papers.arxiv_2204_05722.IsMultimodalMap`:
  $l$-modal continuous self-maps of $[a, b]$ with $l$ interior turning points $c_1 < \dots < c_l$
  and alternating strict monotonicity on closed laps.
- `Papers.arxiv_2204_05722.ItinerarySym`, `Papers.arxiv_2204_05722.itinerary`,
  `Papers.arxiv_2204_05722.kneadingSeq`: symbolic itineraries and kneading sequences.
- `Papers.arxiv_2204_05722.MinMaxBase`, `Papers.arxiv_2204_05722.MinMaxSym`,
  `Papers.arxiv_2204_05722.minMaxSeq`, `Papers.arxiv_2204_05722.badSyms`: min-max sequences
  (Definition 1) and bad symbols $\mathcal{B}^i$ relative to the $i$-th critical line.
- `Papers.arxiv_2204_05722.transversalPts`, `Papers.arxiv_2204_05722.transversalCount`,
  `Papers.arxiv_2204_05722.sumTransversal`, `Papers.arxiv_2204_05722.badIndexSet`,
  `Papers.arxiv_2204_05722.badContribution`, `Papers.arxiv_2204_05722.sumBadContribution`:
  transversal intersection counts $s_\nu^i$, $s_\nu$, bad-symbol index sets $K_\nu^i$, and bad
  contributions $S_\nu^i$, $S_\nu$.
- `Papers.arxiv_2204_05722.IsBoundaryAnchored`,
  `Papers.arxiv_2204_05722.isBoundaryAnchored_iff_posShape`,
  `Papers.arxiv_2204_05722.isBoundaryAnchored_iff_negShape`: boundary-anchoring condition and
  endpoint equations `(boundary)` and `(boundary2)`.

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:220-245`: `IsMultimodal`, `IsMultimodalMap`, `bp`, `lapInterval`.
- `SIMPLIFIEDALGOarXiv2022.tex:303-323`: `ItinerarySym`, `itinerary`, `kneadingSeq`.
- `SIMPLIFIEDALGOarXiv2022.tex:327-342`: `MinMaxBase`, `MinMaxSym`, `minMaxSeq`.
- `SIMPLIFIEDALGOarXiv2022.tex:410-425`: `badSyms`.
- `SIMPLIFIEDALGOarXiv2022.tex:435-489`: `transversalPts`, `transversalCount`,
  `sumTransversal`, `badIndexSet`, `badContribution`, `sumBadContribution`.
- `SIMPLIFIEDALGOarXiv2022.tex:491-509`: `IsBoundaryAnchored`, `isBoundaryAnchored_iff_posShape`,
  `isBoundaryAnchored_iff_negShape`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:436-439` ($s_\nu^i$): the printed definition checks single-index
  $f^\mu(x) \ne c_i$ and $f^{\nu\prime}(x) \ne 0$. `transversalPts` repairs both to
  $\forall \mu < \nu,\ \forall k,\ f^\mu(x) \ne c_k$ without smoothness/nonzero-derivative
  clauses; counterexamples against both printed clauses (`refute_literal_transversal_single_index`
  and `refute_literal_transversal_deriv`) are proved in `Examples.lean`.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Multimodal Maps and Lap Partition -/

/-- Closed interval breakpoints $a < c_1 < \dots < c_l < b$ indexed by `Fin (l + 2)`. -/
def bp (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin (l + 2)) : ℝ :=
  if h0 : i.1 = 0 then a
  else if hl : i.1 = l + 1 then b
  else c ⟨i.1 - 1, by omega⟩

/-- Definitional expansion of `bp`. -/
lemma bp_def (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin (l + 2)) :
    bp a b c i =
      if h0 : i.1 = 0 then a
      else if hl : i.1 = l + 1 then b
      else c ⟨i.1 - 1, by omega⟩ := by
  unfold bp; rfl

@[simp]
lemma bp_zero (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) : bp a b c 0 = a := by
  simp [bp]

@[simp]
lemma bp_last (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) :
    bp a b c (Fin.last (l + 1)) = b := by
  simp [bp]

lemma bp_succ_castSucc (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (k : Fin l) :
    bp a b c k.succ.castSucc = c k := by
  have h0 : (k.succ.castSucc : Fin (l + 2)).1 ≠ 0 := by simp
  have hl : (k.succ.castSucc : Fin (l + 2)).1 ≠ l + 1 := by simp; omega
  simp only [bp, h0, hl, ↓reduceDIte]
  exact congrArg c (Fin.ext (by simp))

@[simp]
lemma bp_castSucc_succ (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (k : Fin l) :
    bp a b c k.castSucc.succ = c k := by
  rw [← Fin.castSucc_succ]; exact bp_succ_castSucc a b c k

lemma bp_castSucc_eq_c (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) {j : Fin (l + 1)} (hj : 0 < j.1) :
    bp a b c j.castSucc = c ⟨j.1 - 1, by omega⟩ := by
  have h0 : (j.castSucc : Fin (l + 2)).1 ≠ 0 := by
    rw [Fin.val_castSucc]; exact hj.ne'
  have hl : (j.castSucc : Fin (l + 2)).1 ≠ l + 1 := by
    rw [Fin.val_castSucc]; exact j.2.ne
  simp only [bp, h0, hl, ↓reduceDIte]
  rfl

lemma bp_succ_eq_c (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) {j : Fin (l + 1)} (hj : j.1 < l) :
    bp a b c j.succ = c ⟨j.1, hj⟩ := by
  have h0 : (j.succ : Fin (l + 2)).1 ≠ 0 := by simp
  have hl : (j.succ : Fin (l + 2)).1 ≠ l + 1 := by
    rw [Fin.val_succ]; omega
  simp only [bp, h0, hl, ↓reduceDIte]
  exact congrArg c (Fin.ext (by simp))

/-- Partition interval $I_j$ (`j : Fin (l + 1)`, zero-based for paper's $I_1, \dots, I_{l+1}$):
$I_0 = [a, c_0)$, $I_j = (c_{j-1}, c_j)$ for $0 < j < l$, and $I_l = (c_{l-1}, b]$ ($l \ge 1$). -/
def lapInterval (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (j : Fin (l + 1)) : Set ℝ :=
  if j.1 = 0 then Ico a (bp a b c j.succ)
  else if j.1 = l then Ioc (bp a b c j.castSucc) b
  else Ioo (bp a b c j.castSucc) (bp a b c j.succ)

/-- Definitional expansion of `lapInterval`. -/
lemma lapInterval_def (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (j : Fin (l + 1)) :
    lapInterval a b c j =
      if j.1 = 0 then Ico a (bp a b c j.succ)
      else if j.1 = l then Ioc (bp a b c j.castSucc) b
      else Ioo (bp a b c j.castSucc) (bp a b c j.succ) := by
  unfold lapInterval; rfl

@[simp]
lemma lapInterval_zero (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) :
    lapInterval a b c 0 = Ico a (bp a b c (0 : Fin (l + 1)).succ) := by
  simp [lapInterval]

lemma lapInterval_last (a b : ℝ) {l : ℕ} (hl : 0 < l) (c : Fin l → ℝ) :
    lapInterval a b c (Fin.last l) = Ioc (bp a b c (Fin.last l).castSucc) b := by
  simp [lapInterval, Nat.ne_of_gt hl]

lemma lapInterval_interior (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) {j : Fin (l + 1)}
    (hj0 : j.1 ≠ 0) (hjl : j.1 ≠ l) :
    lapInterval a b c j = Ioo (bp a b c j.castSucc) (bp a b c j.succ) := by
  simp [lapInterval, hj0, hjl]

/-- An $l$-modal continuous self-map $f : [a, b] \to [a, b]$ with critical points
$c_0 < \dots < c_{l-1}$ in $(a, b)$ and shape `posShape` (`true` for positive shape where $f$
increases on $I_0 = [a, c_0)$, `false` for negative shape). -/
structure IsMultimodal (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ) (posShape : Bool) :
    Prop where
  /-- There is at least one interior turning point ($l \ge 1$). -/
  hl_pos : 0 < l
  /-- The domain $[a, b]$ is nondegenerate ($a < b$). -/
  hab : a < b
  /-- Critical points are strictly increasing ($c_0 < c_1 < \dots < c_{l-1}$). -/
  hc_strict : StrictMono c
  /-- Every critical point lies strictly inside $(a, b)$. -/
  hc_mem : ∀ k : Fin l, c k ∈ Ioo a b
  /-- $f$ is continuous on $[a, b]$. -/
  hf_cont : ContinuousOn f (Icc a b)
  /-- $f$ maps $[a, b]$ into $[a, b]$. -/
  hf_maps : MapsTo f (Icc a b) (Icc a b)
  /-- On each closed lap $[t_j, t_{j+1}]$, $f$ is strictly increasing when `posShape == Even j`
  and strictly decreasing otherwise. -/
  hf_laps : ∀ j : Fin (l + 1),
    if posShape == decide (Even j.1)
    then StrictMonoOn f (Icc (bp a b c j.castSucc) (bp a b c j.succ))
    else StrictAntiOn f (Icc (bp a b c j.castSucc) (bp a b c j.succ))

/-- A map $f \in \mathcal{M}_l([a, b])$ is $l$-modal with either positive or negative shape. -/
def IsMultimodalMap (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ) : Prop :=
  ∃ posShape : Bool, IsMultimodal f a b l c posShape

/-- Definitional expansion of `IsMultimodalMap`. -/
lemma isMultimodalMap_def (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ) :
    IsMultimodalMap f a b l c = (∃ posShape : Bool, IsMultimodal f a b l c posShape) := by
  unfold IsMultimodalMap; rfl

lemma IsMultimodal.isMultimodalMap {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    IsMultimodalMap f a b l c :=
  ⟨posShape, hf⟩

lemma lapInterval_subset_Icc (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (j : Fin (l + 1)) :
    lapInterval a b c j ⊆ Icc (bp a b c j.castSucc) (bp a b c j.succ) := by
  intro x hx
  dsimp only [lapInterval] at hx
  split_ifs at hx with h0 hl
  · have h0' : j = 0 := Fin.ext h0
    subst h0'; simp only [Fin.castSucc_zero, bp_zero] at hx ⊢; exact ⟨hx.1, hx.2.le⟩
  · have hl' : j = Fin.last l := Fin.ext hl
    subst hl'; simp only [Fin.succ_last, bp_last] at hx ⊢; exact ⟨hx.1.le, hx.2⟩
  · exact ⟨hx.1.le, hx.2.le⟩

namespace IsMultimodal

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

lemma bp_strictMono (hf : IsMultimodal f a b l c posShape) : StrictMono (bp a b c) := by
  intro i₁ i₂ hi
  have hi_lt : i₁.1 < i₂.1 := hi
  dsimp only [bp]
  split_ifs with h10 h1l h20 h2l h20' h2l'
  · omega
  · exact hf.hab
  · exact (hf.hc_mem ⟨i₂.1 - 1, by omega⟩).1
  · omega
  · omega
  · omega
  · omega
  · exact (hf.hc_mem ⟨i₁.1 - 1, by omega⟩).2
  · exact hf.hc_strict (Fin.mk_lt_mk.mpr (by omega))

lemma bp_isStrictIntervalSubdivision (hf : IsMultimodal f a b l c posShape) :
    Order.IsStrictIntervalSubdivision (bp a b c) a b :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨hf.bp_strictMono, bp_zero a b c, bp_last a b c⟩

lemma bp_isIntervalSubdivision (hf : IsMultimodal f a b l c posShape) :
    Order.IsIntervalSubdivision (bp a b c) a b :=
  hf.bp_isStrictIntervalSubdivision.isIntervalSubdivision

lemma bp_mem_Icc (hf : IsMultimodal f a b l c posShape) (i : Fin (l + 2)) :
    bp a b c i ∈ Icc a b :=
  hf.bp_isIntervalSubdivision.mem_Icc i

lemma lap_Icc_subset (hf : IsMultimodal f a b l c posShape) (j : Fin (l + 1)) :
    Icc (bp a b c j.castSucc) (bp a b c j.succ) ⊆ Icc a b := fun _ hx ↦
  ⟨(hf.bp_mem_Icc j.castSucc).1.trans hx.1, hx.2.trans (hf.bp_mem_Icc j.succ).2⟩

lemma lapInterval_subset_domain (hf : IsMultimodal f a b l c posShape) (j : Fin (l + 1)) :
    lapInterval a b c j ⊆ Icc a b :=
  (lapInterval_subset_Icc a b c j).trans (hf.lap_Icc_subset j)

lemma isLapSubdivision (hf : IsMultimodal f a b l c posShape) :
    Dynamics.IsLapSubdivision f a b (bp a b c) := by
  refine ⟨hf.bp_isIntervalSubdivision, fun j ↦ ?_⟩
  have hj := hf.hf_laps j
  split_ifs at hj
  · exact Or.inl hj.monotoneOn
  · exact Or.inr hj.antitoneOn

lemma isPiecewiseMonotoneOnIcc (hf : IsMultimodal f a b l c posShape) :
    Dynamics.IsPiecewiseMonotoneOnIcc f a b :=
  ⟨l + 1, by have := hf.hl_pos; omega, bp a b c, hf.isLapSubdivision⟩

lemma strictMonoOn_or_strictAntiOn_lap (hf : IsMultimodal f a b l c posShape)
    (j : Fin (l + 1)) :
    ((posShape == decide (Even j.1)) = true ∧
        StrictMonoOn f (Icc (bp a b c j.castSucc) (bp a b c j.succ))) ∨
      ((posShape == decide (Even j.1)) = false ∧
        StrictAntiOn f (Icc (bp a b c j.castSucc) (bp a b c j.succ))) := by
  have hj := hf.hf_laps j
  cases h : (posShape == decide (Even j.1)) <;> simp_all

lemma strictMonoOn_lapInterval (hf : IsMultimodal f a b l c posShape) {j : Fin (l + 1)}
    (h : (posShape == decide (Even j.1)) = true) :
    StrictMonoOn f (lapInterval a b c j) := by
  have hj := hf.hf_laps j
  simp only [h, ↓reduceIte] at hj
  exact hj.mono (lapInterval_subset_Icc a b c j)

lemma strictAntiOn_lapInterval (hf : IsMultimodal f a b l c posShape) {j : Fin (l + 1)}
    (h : (posShape == decide (Even j.1)) = false) :
    StrictAntiOn f (lapInterval a b c j) := by
  have hj := hf.hf_laps j
  simp [h] at hj
  exact hj.mono (lapInterval_subset_Icc a b c j)

lemma c_mem_nhds_Icc (hf : IsMultimodal f a b l c posShape) (k : Fin l) :
    Ioo (bp a b c k.castSucc.castSucc) (bp a b c k.succ.succ) ∈ 𝓝 (c k) := by
  rw [← bp_succ_castSucc a b c k]
  refine Ioo_mem_nhds (hf.bp_strictMono ?_) (hf.bp_strictMono ?_)
  · exact Fin.lt_def.mpr (by simp)
  · exact Fin.lt_def.mpr (by simp)

lemma isLocalExtr_c (hf : IsMultimodal f a b l c posShape) (k : Fin l) :
    ((posShape == decide (Even k.1)) = true ∧
        (∀ x ∈ Ioo (bp a b c k.castSucc.castSucc) (bp a b c k.succ.succ),
          x ≠ c k → f x < f (c k)) ∧ IsLocalMaxOn f (Icc a b) (c k)) ∨
      ((posShape == decide (Even k.1)) = false ∧
        (∀ x ∈ Ioo (bp a b c k.castSucc.castSucc) (bp a b c k.succ.succ),
          x ≠ c k → f (c k) < f x) ∧ IsLocalMinOn f (Icc a b) (c k)) := by
  have h1 : bp a b c k.castSucc.castSucc < c k := by
    rw [← bp_succ_castSucc a b c k]; exact hf.bp_strictMono (Fin.lt_def.mpr (by simp))
  have h2 : c k < bp a b c k.succ.succ := by
    rw [← bp_succ_castSucc a b c k]; exact hf.bp_strictMono (Fin.lt_def.mpr (by simp))
  have hleft_eq : (k.castSucc : Fin (l + 1)).succ = k.succ.castSucc := rfl
  have hright_eq : (k.succ : Fin (l + 1)).castSucc = k.succ.castSucc := rfl
  have hl_mono := hf.hf_laps k.castSucc
  have hr_mono := hf.hf_laps k.succ
  have hev : decide (Even (k.succ : Fin (l + 1)).1) = !decide (Even k.1) := by
    simp only [Fin.val_succ]
    by_cases h : Even k.1 <;> simp [h, Nat.even_add_one]
  rw [hleft_eq, bp_succ_castSucc] at hl_mono
  rw [hright_eq, bp_succ_castSucc] at hr_mono
  cases hp : (posShape == decide (Even k.1))
  · right
    have hL : (posShape == decide (Even (k.castSucc : Fin (l + 1)).1)) = false := hp
    have hR : (posShape == decide (Even (k.succ : Fin (l + 1)).1)) = true := by
      rw [hev]; cases hps : posShape <;> simp_all
    simp only [hL, Bool.false_eq_true, ↓reduceIte] at hl_mono
    simp only [hR, ↓reduceIte] at hr_mono
    have hstrict : ∀ x ∈ Ioo (bp a b c k.castSucc.castSucc) (bp a b c k.succ.succ),
        x ≠ c k → f (c k) < f x := fun x hx hne ↦ by
      rcases lt_or_gt_of_ne hne with hxlt | hxgt
      · exact hl_mono ⟨hx.1.le, hxlt.le⟩ ⟨h1.le, le_rfl⟩ hxlt
      · exact hr_mono ⟨le_rfl, h2.le⟩ ⟨hxgt.le, hx.2.le⟩ hxgt
    refine ⟨rfl, hstrict, ?_⟩
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [nhdsWithin_le_nhds (hf.c_mem_nhds_Icc k)] with x hx
    rcases eq_or_ne x (c k) with rfl | hne
    · rfl
    · exact (hstrict x hx hne).le
  · left
    have hL : (posShape == decide (Even (k.castSucc : Fin (l + 1)).1)) = true := hp
    have hR : (posShape == decide (Even (k.succ : Fin (l + 1)).1)) = false := by
      rw [hev]; cases hps : posShape <;> simp_all
    simp only [hL, ↓reduceIte] at hl_mono
    simp only [hR, Bool.false_eq_true, ↓reduceIte] at hr_mono
    have hstrict : ∀ x ∈ Ioo (bp a b c k.castSucc.castSucc) (bp a b c k.succ.succ),
        x ≠ c k → f x < f (c k) := fun x hx hne ↦ by
      rcases lt_or_gt_of_ne hne with hxlt | hxgt
      · exact hl_mono ⟨hx.1.le, hxlt.le⟩ ⟨h1.le, le_rfl⟩ hxlt
      · exact hr_mono ⟨le_rfl, h2.le⟩ ⟨hxgt.le, hx.2.le⟩ hxgt
    refine ⟨rfl, hstrict, ?_⟩
    rw [IsLocalMaxOn, IsMaxFilter]
    filter_upwards [nhdsWithin_le_nhds (hf.c_mem_nhds_Icc k)] with x hx
    rcases eq_or_ne x (c k) with rfl | hne
    · rfl
    · exact (hstrict x hx hne).le

lemma lapInterval_pairwiseDisjoint (hf : IsMultimodal f a b l c posShape) :
    (univ : Set (Fin (l + 1))).PairwiseDisjoint (lapInterval a b c) := by
  have aux (j₁ j₂ : Fin (l + 1)) (hlt : j₁ < j₂) {x : ℝ}
      (hx1 : x ∈ lapInterval a b c j₁) (hx2 : x ∈ lapInterval a b c j₂) : False := by
    have hsub1 := lapInterval_subset_Icc a b c j₁
    have hsub2 := lapInterval_subset_Icc a b c j₂
    have hle1 : x ≤ bp a b c j₁.succ := (hsub1 hx1).2
    have hge2 : bp a b c j₂.castSucc ≤ x := (hsub2 hx2).1
    have hbp_le : bp a b c j₁.succ ≤ bp a b c j₂.castSucc :=
      hf.bp_strictMono.monotone (Fin.le_def.mpr hlt)
    have heq : bp a b c j₁.succ = bp a b c j₂.castSucc :=
      le_antisymm hbp_le (hge2.trans hle1)
    have hj1_last : j₁.succ = j₂.castSucc := hf.bp_strictMono.injective heq
    have hj1_lt_l : j₁.1 < l := by
      have := congrArg Fin.val hj1_last
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    have hx1_lt : x < bp a b c j₁.succ := by
      have h1 := hx1
      dsimp only [lapInterval] at h1
      split_ifs at h1 with h0 hl
      · exact h1.2
      · omega
      · exact h1.2
    linarith
  intro j₁ _ j₂ _ hj
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact aux j₁ j₂ hlt hx1 hx2
  · exact absurd rfl hj
  · exact aux j₂ j₁ hgt hx2 hx1

lemma mem_lapInterval_or_eq_c (hf : IsMultimodal f a b l c posShape) {x : ℝ}
    (hx : x ∈ Icc a b) :
    (∃! k : Fin l, x = c k) ∨ ∃! j : Fin (l + 1), x ∈ lapInterval a b c j := by
  by_cases hcrit : ∃ k : Fin l, x = c k
  · left
    obtain ⟨k, rfl⟩ := hcrit
    exact ⟨k, rfl, fun k' hk' ↦ hf.hc_strict.injective hk'.symm⟩
  · right
    push Not at hcrit
    have hl_pos : 0 < l := hf.hl_pos
    have h_last_mem : b ∈ lapInterval a b c (Fin.last l) := by
      rw [lapInterval_last a b hl_pos c]
      refine ⟨?_, le_rfl⟩
      have : (Fin.last l).castSucc < (Fin.last l).succ := Fin.castSucc_lt_succ
      exact (hf.bp_strictMono this).trans_eq (bp_last a b c)
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · refine ⟨Fin.last l, h_last_mem, fun j hj ↦ ?_⟩
      by_contra hne
      exact disjoint_left.mp (hf.lapInterval_pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
        hj h_last_mem
    · obtain ⟨j, hj, -⟩ := hf.bp_isIntervalSubdivision.existsUnique_mem_Ico ⟨hx.1, hxb⟩
      have hj_mem : x ∈ lapInterval a b c j := by
        dsimp only [lapInterval]
        split_ifs with h0 hl
        · have hj0 : j = 0 := Fin.ext h0
          simpa [hj0, bp_zero] using hj
        · have hlo_ne : x ≠ bp a b c j.castSucc := by
            intro heq
            have h1 : j.1 - 1 < l := by omega
            have heq' : x = c ⟨j.1 - 1, h1⟩ := heq.trans (bp_castSucc_eq_c a b c (by omega))
            exact hcrit ⟨j.1 - 1, h1⟩ heq'
          exact ⟨lt_of_le_of_ne hj.1 hlo_ne.symm, hxb.le⟩
        · have hlo_ne : x ≠ bp a b c j.castSucc := by
            intro heq
            have h1 : j.1 - 1 < l := by omega
            have heq' : x = c ⟨j.1 - 1, h1⟩ := heq.trans (bp_castSucc_eq_c a b c (by omega))
            exact hcrit ⟨j.1 - 1, h1⟩ heq'
          exact ⟨lt_of_le_of_ne hj.1 hlo_ne.symm, hj.2⟩
      exact ⟨j, hj_mem, fun j' hj' ↦ by
        by_contra hne
        exact disjoint_left.mp (hf.lapInterval_pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
          hj' hj_mem⟩

lemma disjoint_c_lapInterval (hf : IsMultimodal f a b l c posShape) (k : Fin l)
    (j : Fin (l + 1)) : c k ∉ lapInterval a b c j := by
  intro hmem
  dsimp only [lapInterval] at hmem
  split_ifs at hmem with h0 hl
  · have hbp : bp a b c j.succ = c ⟨0, hf.hl_pos⟩ := by
      have : j = 0 := Fin.ext h0; subst this; exact bp_succ_eq_c a b c hf.hl_pos
    rw [hbp] at hmem
    have hlt : k < ⟨0, hf.hl_pos⟩ := hf.hc_strict.lt_iff_lt.mp hmem.2
    exact Nat.not_lt_zero k.1 hlt
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero h0
    rw [bp_castSucc_eq_c a b c hj_pos] at hmem
    have hlt : ⟨j.1 - 1, by omega⟩ < k := hf.hc_strict.lt_iff_lt.mp hmem.1
    change j.1 - 1 < k.1 at hlt
    omega
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero h0
    have hj_lt : j.1 < l := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hl
    rw [bp_castSucc_eq_c a b c hj_pos, bp_succ_eq_c a b c hj_lt] at hmem
    have h1 : ⟨j.1 - 1, by omega⟩ < k := hf.hc_strict.lt_iff_lt.mp hmem.1
    have h2 : k < ⟨j.1, hj_lt⟩ := hf.hc_strict.lt_iff_lt.mp hmem.2
    change j.1 - 1 < k.1 at h1
    change k.1 < j.1 at h2
    omega

lemma lapInterval_mem_nhdsWithin_Icc (hf : IsMultimodal f a b l c posShape) (j : Fin (l + 1))
    {x : ℝ} (hx : x ∈ lapInterval a b c j) : lapInterval a b c j ∈ 𝓝[Icc a b] x := by
  dsimp only [lapInterval] at hx ⊢
  split_ifs at hx ⊢ with h0 hl
  · have h_eq : Ico a (bp a b c j.succ) = Icc a b ∩ Iio (bp a b c j.succ) := by
      ext y; refine ⟨fun hy ↦ ⟨⟨hy.1, ?_⟩, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
      exact hy.2.le.trans (hf.bp_mem_Icc j.succ).2
    rw [h_eq]
    exact inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds hx.2)
  · have h_eq : Ioc (bp a b c j.castSucc) b = Icc a b ∩ Ioi (bp a b c j.castSucc) := by
      ext y; refine ⟨fun hy ↦ ⟨⟨?_, hy.2⟩, hy.1⟩, fun hy ↦ ⟨hy.2, hy.1.2⟩⟩
      exact (hf.bp_mem_Icc j.castSucc).1.trans hy.1.le
    rw [h_eq]
    exact inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds hx.1)
  · have h_eq : Ioo (bp a b c j.castSucc) (bp a b c j.succ) =
        Icc a b ∩ Ioo (bp a b c j.castSucc) (bp a b c j.succ) := by
      ext y
      refine ⟨fun hy ↦ ⟨⟨(hf.bp_mem_Icc j.castSucc).1.trans hy.1.le,
        hy.2.le.trans (hf.bp_mem_Icc j.succ).2⟩, hy⟩, fun hy ↦ hy.2⟩
    rw [h_eq]
    exact inter_mem_nhdsWithin (Icc a b) (Ioo_mem_nhds hx.1 hx.2)

lemma eq_c_or_mem_lapInterval_iff_lt (hf : IsMultimodal f a b l c posShape) (i : Fin l)
    {x : ℝ} (hx : x ∈ Icc a b) :
    x ≤ c i ↔ (∃ k : Fin l, k ≤ i ∧ x = c k) ∨
      ∃ j : Fin (l + 1), j.1 ≤ i.1 ∧ x ∈ lapInterval a b c j := by
  rcases hf.mem_lapInterval_or_eq_c hx with ⟨k, rfl, -⟩ | ⟨j, hj_mem, -⟩
  · constructor
    · intro hle
      left; exact ⟨k, hf.hc_strict.le_iff_le.mp hle, rfl⟩
    · rintro (⟨k', hk', heq⟩ | ⟨j, _, hj_mem⟩)
      · have : k = k' := hf.hc_strict.injective heq
        subst this; exact hf.hc_strict.monotone hk'
      · exact False.elim (hf.disjoint_c_lapInterval k j hj_mem)
  · constructor
    · intro hle
      right
      refine ⟨j, ?_, hj_mem⟩
      by_contra! hgt
      have hj_pos : 0 < j.1 := by omega
      have hlo : bp a b c j.castSucc < x := by
        have h1 := hj_mem
        dsimp only [lapInterval] at h1
        split_ifs at h1 with h0 hl
        · omega
        · exact h1.1
        · exact h1.1
      rw [bp_castSucc_eq_c a b c hj_pos] at hlo
      have hci_le : c i ≤ c ⟨j.1 - 1, by omega⟩ :=
        hf.hc_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · rintro (⟨k, _, heq⟩ | ⟨j', hj'_le, hj'_mem⟩)
      · exact False.elim (hf.disjoint_c_lapInterval k j (heq ▸ hj_mem))
      · have hj_eq : j = j' := by
          by_contra hne
          exact disjoint_left.mp (hf.lapInterval_pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
            hj_mem hj'_mem
        subst hj_eq
        have hj_lt : j.1 < l := by omega
        have hhi : x < bp a b c j.succ := by
          have h1 := hj_mem
          dsimp only [lapInterval] at h1
          split_ifs at h1 with h0 hl
          · exact h1.2
          · omega
          · exact h1.2
        rw [bp_succ_eq_c a b c hj_lt] at hhi
        exact (hhi.le).trans (hf.hc_strict.monotone (Fin.mk_le_mk.mpr hj'_le))

lemma eq_c_or_mem_lapInterval_iff_ge (hf : IsMultimodal f a b l c posShape) (i : Fin l)
    {x : ℝ} (hx : x ∈ Icc a b) :
    c i ≤ x ↔ (∃ k : Fin l, i ≤ k ∧ x = c k) ∨
      ∃ j : Fin (l + 1), i.1 < j.1 ∧ x ∈ lapInterval a b c j := by
  rcases hf.mem_lapInterval_or_eq_c hx with ⟨k, rfl, -⟩ | ⟨j, hj_mem, -⟩
  · constructor
    · intro hge
      left; exact ⟨k, hf.hc_strict.le_iff_le.mp hge, rfl⟩
    · rintro (⟨k', hk', heq⟩ | ⟨j, _, hj_mem⟩)
      · have : k = k' := hf.hc_strict.injective heq
        subst this; exact hf.hc_strict.monotone hk'
      · exact False.elim (hf.disjoint_c_lapInterval k j hj_mem)
  · constructor
    · intro hge
      right
      refine ⟨j, ?_, hj_mem⟩
      by_contra! hle
      have hj_lt : j.1 < l := by omega
      have hhi : x < bp a b c j.succ := by
        have h1 := hj_mem
        dsimp only [lapInterval] at h1
        split_ifs at h1 with h0 hl
        · exact h1.2
        · omega
        · exact h1.2
      rw [bp_succ_eq_c a b c hj_lt] at hhi
      have hle_ci : c ⟨j.1, hj_lt⟩ ≤ c i := hf.hc_strict.monotone (Fin.mk_le_mk.mpr hle)
      linarith
    · rintro (⟨k, _, heq⟩ | ⟨j', hj'_gt, hj'_mem⟩)
      · exact False.elim (hf.disjoint_c_lapInterval k j (heq ▸ hj_mem))
      · have hj_eq : j = j' := by
          by_contra hne
          exact disjoint_left.mp (hf.lapInterval_pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
            hj_mem hj'_mem
        subst hj_eq
        have hj_pos : 0 < j.1 := by omega
        have hlo : bp a b c j.castSucc < x := by
          have h1 := hj_mem
          dsimp only [lapInterval] at h1
          split_ifs at h1 with h0 hl
          · omega
          · exact h1.1
          · exact h1.1
        rw [bp_castSucc_eq_c a b c hj_pos] at hlo
        exact (hf.hc_strict.monotone (Fin.mk_le_mk.mpr (by omega))).trans hlo.le

end IsMultimodal

/-! ### Itineraries, Kneading Sequences, Min-Max Sequences, and Bad Symbols -/

/-- Symbolic itinerary alphabet $\{I_0, c_0, I_1, \dots, c_{l-1}, I_l\}$ for an $l$-modal map
(0-based indices for paper's $I_1, c_1, \dots, c_l, I_{l+1}$). -/
inductive ItinerarySym (l : ℕ) : Type
  | interval (j : Fin (l + 1)) : ItinerarySym l
  | crit (k : Fin l) : ItinerarySym l
  deriving DecidableEq

instance (l : ℕ) : Fintype (ItinerarySym l) :=
  Fintype.ofEquiv (Fin (l + 1) ⊕ Fin l)
    { toFun := Sum.elim ItinerarySym.interval ItinerarySym.crit
      invFun := fun
        | .interval j => Sum.inl j
        | .crit k => Sum.inr k
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- The $n$-th itinerary symbol $i_n(x)$ of $x \in [a, b]$ under $f$. -/
noncomputable def itinerary (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (x : ℝ) (n : ℕ) : ItinerarySym l := by
  classical
  exact if hk : ∃ k : Fin l, f^[n] x = c k then
    ItinerarySym.crit (Classical.choose hk)
  else if hj : ∃ j : Fin (l + 1), f^[n] x ∈ lapInterval a b c j then
    ItinerarySym.interval (Classical.choose hj)
  else
    ItinerarySym.interval 0

lemma itinerary_succ (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (x : ℝ) (n : ℕ) :
    itinerary f a b c x (n + 1) = itinerary f a b c (f x) n := by
  unfold itinerary
  rfl

lemma itinerary_eq_crit_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) {x : ℝ} (n : ℕ) (k : Fin l) :
    itinerary f a b c x n = ItinerarySym.crit k ↔ f^[n] x = c k := by
  classical
  dsimp only [itinerary]
  split_ifs with hk hj
  · constructor
    · intro h
      have hk_eq : Classical.choose hk = k := ItinerarySym.crit.inj h
      rw [← hk_eq]
      exact Classical.choose_spec hk
    · intro h
      have hk_eq : Classical.choose hk = k :=
        hf.hc_strict.injective ((Classical.choose_spec hk).symm.trans h)
      rw [hk_eq]
  · constructor
    · intro h; cases h
    · intro h; exact False.elim (hk ⟨k, h⟩)
  · constructor
    · intro h; cases h
    · intro h; exact False.elim (hk ⟨k, h⟩)

lemma itinerary_eq_interval_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) {x : ℝ} (hx : x ∈ Icc a b) (n : ℕ)
    (j : Fin (l + 1)) :
    itinerary f a b c x n = ItinerarySym.interval j ↔ f^[n] x ∈ lapInterval a b c j := by
  classical
  have hiter : f^[n] x ∈ Icc a b := hf.hf_maps.iterate n hx
  dsimp only [itinerary]
  split_ifs with hk hj
  · constructor
    · intro h; cases h
    · intro h
      obtain ⟨k, hk_eq⟩ := hk
      exact False.elim (hf.disjoint_c_lapInterval k j (hk_eq ▸ h))
  · constructor
    · intro h
      have hj_eq : Classical.choose hj = j := ItinerarySym.interval.inj h
      rw [← hj_eq]
      exact Classical.choose_spec hj
    · intro h
      have hj_eq : Classical.choose hj = j := by
        by_contra hne
        exact disjoint_left.mp (hf.lapInterval_pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
          (Classical.choose_spec hj) h
      rw [hj_eq]
  · exfalso
    rcases hf.mem_lapInterval_or_eq_c hiter with ⟨k, hk_eq, -⟩ | ⟨j', hj'_mem, -⟩
    · exact hk ⟨k, hk_eq⟩
    · exact hj ⟨j', hj'_mem⟩

/-- Kneading sequence $\gamma_n^i$ (`1 ≤ n` matches $i_{n-1}(f(c_i)) = i_n(c_i)$). -/
noncomputable def kneadingSeq (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (n : ℕ) : ItinerarySym l :=
  itinerary f a b c (c i) n

/-- Definitional expansion of `kneadingSeq`. -/
lemma kneadingSeq_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (n : ℕ) :
    kneadingSeq f a b c i n = itinerary f a b c (c i) n := by
  unfold kneadingSeq; rfl

lemma kneadingSeq_succ (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (n : ℕ) :
    kneadingSeq f a b c i (n + 1) = itinerary f a b c (f (c i)) n :=
  itinerary_succ f a b c (c i) n

/-- Base $\{m, M\}$ of a min-max symbol indicating local minimum (`min`) or local maximum
(`max`). -/
inductive MinMaxBase : Type
  | min : MinMaxBase
  | max : MinMaxBase
  deriving DecidableEq

instance : Fintype MinMaxBase :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .min else .max
      invFun := fun
        | .min => true
        | .max => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun m ↦ by cases m <;> rfl }

/-- Min-max symbol $m^\gamma$ or $M^\gamma$ combining extremum type `base` and itinerary symbol
`exp`. -/
@[ext]
structure MinMaxSym (l : ℕ) : Type where
  /-- Whether the extremum is a local minimum (`min`) or local maximum (`max`). -/
  base : MinMaxBase
  /-- The itinerary symbol of the critical iterate. -/
  exp : ItinerarySym l
  deriving DecidableEq

instance (l : ℕ) : Fintype (MinMaxSym l) :=
  Fintype.ofEquiv (MinMaxBase × ItinerarySym l)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun s ↦ (s.base, s.exp)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Min-max sequence $\omega_n^i$ (Definition 1, `n ≥ 1`): base records whether $f^n$ has a local
minimum (`m`) or local maximum (`M`) at $c_i$, and exponent is the kneading symbol $\gamma_n^i$. -/
noncomputable def minMaxSeq (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (n : ℕ) : MinMaxSym l := by
  classical
  exact
    { base := if IsLocalMinOn (f^[n]) (Icc a b) (c i) then MinMaxBase.min else MinMaxBase.max
      exp := kneadingSeq f a b c i n }

@[simp]
lemma minMaxSeq_exp (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (n : ℕ) :
    (minMaxSeq f a b c i n).exp = kneadingSeq f a b c i n := by
  unfold minMaxSeq
  rfl

@[simp]
lemma minMaxSeq_base_eq_min_iff (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (n : ℕ) :
    (minMaxSeq f a b c i n).base = .min ↔ IsLocalMinOn (f^[n]) (Icc a b) (c i) := by
  classical
  dsimp only [minMaxSeq]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ hc.elim, fun hm ↦ absurd hm h⟩

@[simp]
lemma minMaxSeq_base_eq_max_iff (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (n : ℕ) :
    (minMaxSeq f a b c i n).base = .max ↔ ¬ IsLocalMinOn (f^[n]) (Icc a b) (c i) := by
  classical
  dsimp only [minMaxSeq]
  split_ifs with h
  · exact ⟨fun hc ↦ hc.elim, fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Predicate characterizing whether a min-max symbol is bad with respect to the $i$-th critical
line $y = c_i$: either a local maximum below or on $c_i$, or a local minimum above or on $c_i$. -/
def IsBadSym {l : ℕ} (i : Fin l) (ω : MinMaxSym l) : Bool :=
  match ω.base, ω.exp with
  | .max, .interval j => decide (j.1 ≤ i.1)
  | .max, .crit k => decide (k.1 ≤ i.1)
  | .min, .crit k => decide (i.1 ≤ k.1)
  | .min, .interval j => decide (i.1 < j.1)

/-- The finite set $\mathcal{B}^i$ of bad min-max symbols with respect to the $i$-th critical
line. -/
def badSyms {l : ℕ} (i : Fin l) : Finset (MinMaxSym l) :=
  Finset.univ.filter fun ω ↦ IsBadSym i ω = true

lemma mem_badSyms_iff {l : ℕ} (i : Fin l) (ω : MinMaxSym l) :
    ω ∈ badSyms i ↔
      (ω.base = .max ∧ ((∃ j : Fin (l + 1), ω.exp = .interval j ∧ j.1 ≤ i.1) ∨
        (∃ k : Fin l, ω.exp = .crit k ∧ k.1 ≤ i.1))) ∨
      (ω.base = .min ∧ ((∃ k : Fin l, ω.exp = .crit k ∧ i.1 ≤ k.1) ∨
        (∃ j : Fin (l + 1), ω.exp = .interval j ∧ i.1 < j.1))) := by
  rcases ω with ⟨b, e⟩
  simp only [badSyms, IsBadSym]
  cases b <;> cases e <;> simp

lemma card_badSyms {l : ℕ} (i : Fin l) : (badSyms i).card = 2 * (l + 1) := by
  let e1 : Fin (i.1 + 1) ↪ MinMaxSym l :=
    ⟨fun t ↦ ⟨.max, .interval ⟨t.1, by omega⟩⟩, fun a b h ↦ by
      have h1 := congrArg (fun x ↦ x.exp) h
      injection h1 with hj
      exact Fin.ext (by simpa using congrArg Fin.val hj)⟩
  let e2 : Fin (i.1 + 1) ↪ MinMaxSym l :=
    ⟨fun t ↦ ⟨.max, .crit ⟨t.1, by omega⟩⟩, fun a b h ↦ by
      have h1 := congrArg (fun x ↦ x.exp) h
      injection h1 with hk
      exact Fin.ext (by simpa using congrArg Fin.val hk)⟩
  let e3 : Fin (l - i.1) ↪ MinMaxSym l :=
    ⟨fun t ↦ ⟨.min, .crit ⟨i.1 + t.1, by omega⟩⟩, fun a b h ↦ by
      have h1 := congrArg (fun x ↦ x.exp) h
      injection h1 with hk
      exact Fin.ext (by have := congrArg Fin.val hk; simp only at this; omega)⟩
  let e4 : Fin (l - i.1) ↪ MinMaxSym l :=
    ⟨fun t ↦ ⟨.min, .interval ⟨i.1 + 1 + t.1, by omega⟩⟩, fun a b h ↦ by
      have h1 := congrArg (fun x ↦ x.exp) h
      injection h1 with hj
      exact Fin.ext (by have := congrArg Fin.val hj; simp only at this; omega)⟩
  let s1 := Finset.univ.map e1
  let s2 := Finset.univ.map e2
  let s3 := Finset.univ.map e3
  let s4 := Finset.univ.map e4
  have h_eq : badSyms i = s1 ∪ (s2 ∪ (s3 ∪ s4)) := by
    ext ω
    rw [mem_badSyms_iff]
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, s1, s2, s3, s4]
    constructor
    · rintro (⟨hb, ⟨j, he, hj⟩ | ⟨k, he, hk⟩⟩ | ⟨hb, ⟨k, he, hk⟩ | ⟨j, he, hj⟩⟩)
      · left; refine ⟨⟨j.1, by omega⟩, MinMaxSym.ext hb.symm ?_⟩
        rw [he]; exact congrArg ItinerarySym.interval (Fin.ext rfl)
      · right; left; refine ⟨⟨k.1, by omega⟩, MinMaxSym.ext hb.symm ?_⟩
        rw [he]; exact congrArg ItinerarySym.crit (Fin.ext rfl)
      · right; right; left; refine ⟨⟨k.1 - i.1, by omega⟩, MinMaxSym.ext hb.symm ?_⟩
        rw [he]; exact congrArg ItinerarySym.crit (Fin.ext (by simp; omega))
      · right; right; right; refine ⟨⟨j.1 - (i.1 + 1), by omega⟩, MinMaxSym.ext hb.symm ?_⟩
        rw [he]; exact congrArg ItinerarySym.interval (Fin.ext (by simp; omega))
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
      · left; refine ⟨rfl, Or.inl ⟨⟨t.1, by omega⟩, rfl, Nat.lt_succ_iff.mp t.2⟩⟩
      · left; refine ⟨rfl, Or.inr ⟨⟨t.1, by omega⟩, rfl, Nat.lt_succ_iff.mp t.2⟩⟩
      · right; refine ⟨rfl, Or.inl ⟨⟨i.1 + t.1, by omega⟩, rfl, by simp⟩⟩
      · right; refine ⟨rfl, Or.inr ⟨⟨i.1 + 1 + t.1, by omega⟩, rfl, by simp; omega⟩⟩
  have hd1 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, s1, s2, s3, s4]
      at hx1 hx2
    obtain ⟨t, rfl⟩ := hx1
    rcases hx2 with ⟨t', h⟩ | ⟨t', h⟩ | ⟨t', h⟩
    · have := congrArg MinMaxSym.exp h; simp [e1, e2] at this
    · have := congrArg MinMaxSym.base h; simp [e1, e3] at this
    · have := congrArg MinMaxSym.base h; simp [e1, e4] at this
  have hd2 : Disjoint s2 (s3 ∪ s4) := by
    rw [Finset.disjoint_left]
    rintro x hx2 hx34
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, s2, s3, s4] at hx2 hx34
    obtain ⟨t, rfl⟩ := hx2
    rcases hx34 with ⟨t', h⟩ | ⟨t', h⟩
    · have := congrArg MinMaxSym.base h; simp [e2, e3] at this
    · have := congrArg MinMaxSym.base h; simp [e2, e4] at this
  have hd3 : Disjoint s3 s4 := by
    rw [Finset.disjoint_left]
    rintro x hx3 hx4
    simp only [Finset.mem_map, Finset.mem_univ, true_and, s3, s4] at hx3 hx4
    obtain ⟨t, rfl⟩ := hx3
    obtain ⟨t', h⟩ := hx4
    have := congrArg MinMaxSym.exp h; simp [e3, e4] at this
  rw [h_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3]
  simp only [s1, s2, s3, s4, Finset.card_map, Finset.card_fin]
  omega

lemma badSym_max_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i k : Fin l) {n : ℕ}
    (hmax : (minMaxSeq f a b c k n).base = .max) :
    minMaxSeq f a b c k n ∈ badSyms i ↔ f^[n] (c k) ≤ c i := by
  have hmem : f^[n] (c k) ∈ Icc a b := hf.hf_maps.iterate n (Ioo_subset_Icc_self (hf.hc_mem k))
  rw [mem_badSyms_iff, (hf.eq_c_or_mem_lapInterval_iff_lt i hmem)]
  simp only [minMaxSeq_exp, kneadingSeq_def, hmax, reduceCtorEq, false_and, or_false, true_and]
  constructor
  · rintro (⟨j, heq, hj⟩ | ⟨r, heq, hr⟩)
    · right
      exact ⟨j, hj, (itinerary_eq_interval_iff hf (Ioo_subset_Icc_self (hf.hc_mem k)) n j).mp heq⟩
    · left
      exact ⟨r, Fin.le_def.mpr hr,
        (itinerary_eq_crit_iff hf n r).mp heq⟩
  · rintro (⟨r, hr, heq⟩ | ⟨j, hj, hmem_j⟩)
    · right
      exact ⟨r, (itinerary_eq_crit_iff hf n r).mpr heq, hr⟩
    · left
      exact ⟨j, (itinerary_eq_interval_iff hf (Ioo_subset_Icc_self (hf.hc_mem k)) n j).mpr hmem_j,
        hj⟩

lemma badSym_min_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i k : Fin l) {n : ℕ}
    (hmin : (minMaxSeq f a b c k n).base = .min) :
    minMaxSeq f a b c k n ∈ badSyms i ↔ c i ≤ f^[n] (c k) := by
  have hmem : f^[n] (c k) ∈ Icc a b := hf.hf_maps.iterate n (Ioo_subset_Icc_self (hf.hc_mem k))
  rw [mem_badSyms_iff, (hf.eq_c_or_mem_lapInterval_iff_ge i hmem)]
  simp only [minMaxSeq_exp, kneadingSeq_def, hmin, reduceCtorEq, false_and, true_and, false_or]
  constructor
  · rintro (⟨r, heq, hr⟩ | ⟨j, heq, hj⟩)
    · left
      exact ⟨r, Fin.le_def.mpr hr,
        (itinerary_eq_crit_iff hf n r).mp heq⟩
    · right
      exact ⟨j, hj, (itinerary_eq_interval_iff hf (Ioo_subset_Icc_self (hf.hc_mem k)) n j).mp heq⟩
  · rintro (⟨r, hr, heq⟩ | ⟨j, hj, hmem_j⟩)
    · left
      exact ⟨r, (itinerary_eq_crit_iff hf n r).mpr heq, hr⟩
    · right
      exact ⟨j, (itinerary_eq_interval_iff hf (Ioo_subset_Icc_self (hf.hc_mem k)) n j).mpr hmem_j,
        hj⟩

/-! ### Transversal Intersections, Bad-Symbol Index Sets, and Sums -/

/-- Set of interior points $x \in (a, b)$ whose $\nu$-th iterate hits $c_i$ transversally for the
first time along critical orbits: $f^\nu(x) = c_i$ and $f^\mu(x) \ne c_k$ for all $\mu < \nu$
and all $k$. -/
def transversalPts (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (ν : ℕ) :
    Set ℝ :=
  {x : ℝ | x ∈ Ioo a b ∧ f^[ν] x = c i ∧ ∀ μ < ν, ∀ k : Fin l, f^[μ] x ≠ c k}

/-- Definitional expansion of `transversalPts`. -/
lemma transversalPts_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (ν : ℕ) :
    transversalPts f a b c i ν =
      {x : ℝ | x ∈ Ioo a b ∧ f^[ν] x = c i ∧ ∀ μ < ν, ∀ k : Fin l, f^[μ] x ≠ c k} := by
  unfold transversalPts; rfl

@[simp]
lemma mem_transversalPts_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {i : Fin l} {ν : ℕ} {x : ℝ} :
    x ∈ transversalPts f a b c i ν ↔
      x ∈ Ioo a b ∧ f^[ν] x = c i ∧ ∀ μ < ν, ∀ k : Fin l, f^[μ] x ≠ c k := by
  unfold transversalPts; rfl

/-- Number $s_\nu^i$ of transversal intersections of $y = f^\nu(x)$ with $y = c_i$ on $(a, b)$. -/
noncomputable def transversalCount (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : ℕ :=
  (transversalPts f a b c i ν).ncard

/-- Definitional expansion of `transversalCount`. -/
lemma transversalCount_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν = (transversalPts f a b c i ν).ncard := by
  unfold transversalCount; rfl

lemma transversalCount_zero {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i : Fin l) :
    transversalCount f a b c i 0 = 1 := by
  have hset : transversalPts f a b c i 0 = {c i} := by
    ext x
    simp only [mem_transversalPts_iff, Function.iterate_zero, id_eq, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true, mem_singleton_iff]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ by subst hx; exact ⟨hf.hc_mem i, rfl⟩⟩
  rw [transversalCount_def, hset, Set.ncard_singleton]

/-- Total transversal crossing count $s_\nu = \sum_{i=1}^l s_\nu^i$ (`snu`, `(1)`). -/
noncomputable def sumTransversal (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (ν : ℕ) : ℕ :=
  ∑ i : Fin l, transversalCount f a b c i ν

/-- Definitional expansion of `sumTransversal`. -/
lemma sumTransversal_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (ν : ℕ) :
    sumTransversal f a b c ν = ∑ i : Fin l, transversalCount f a b c i ν := by
  unfold sumTransversal; rfl

lemma sumTransversal_zero {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    sumTransversal f a b c 0 = l := by
  simp [sumTransversal_def, transversalCount_zero hf]

/-- Bad-symbol index set $K_\nu^i = \{(k, \kappa) \mid 1 \le \kappa \le \nu,\;
\omega_\kappa^k \in \mathcal{B}^i\}$ (`Kni`). -/
noncomputable def badIndexSet (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : Finset (Fin l × ℕ) :=
  (Finset.univ ×ˢ Finset.Icc 1 ν).filter fun p ↦ minMaxSeq f a b c p.1 p.2 ∈ badSyms i

/-- Definitional expansion of `badIndexSet`. -/
lemma badIndexSet_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (ν : ℕ) :
    badIndexSet f a b c i ν =
      (Finset.univ ×ˢ Finset.Icc 1 ν).filter fun p ↦ minMaxSeq f a b c p.1 p.2 ∈ badSyms i := by
  unfold badIndexSet; rfl

@[simp]
lemma mem_badIndexSet_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {i : Fin l} {ν : ℕ} {p : Fin l × ℕ} :
    p ∈ badIndexSet f a b c i ν ↔
      1 ≤ p.2 ∧ p.2 ≤ ν ∧ minMaxSeq f a b c p.1 p.2 ∈ badSyms i := by
  simp [badIndexSet_def, and_assoc]

@[simp]
lemma badIndexSet_zero (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) :
    badIndexSet f a b c i 0 = ∅ := by
  ext p
  simp only [mem_badIndexSet_iff, Finset.notMem_empty, iff_false]
  omega

lemma badIndexSet_mono (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l)
    {μ ν : ℕ} (h : μ ≤ ν) : badIndexSet f a b c i μ ⊆ badIndexSet f a b c i ν := by
  intro p hp
  rw [mem_badIndexSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans h, hp.2.2⟩

lemma badIndexSet_sdiff (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l)
    {ν : ℕ} (hν : 1 ≤ ν) :
    badIndexSet f a b c i ν \ badIndexSet f a b c i (ν - 1) =
      (Finset.univ.filter fun k : Fin l ↦ minMaxSeq f a b c k ν ∈ badSyms i).image
        fun k ↦ (k, ν) := by
  ext ⟨k, κ⟩
  simp only [Finset.mem_sdiff, mem_badIndexSet_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, hle, hbad⟩, hnot⟩
    have hκ : κ = ν := by
      by_contra hne
      exact hnot ⟨h1, by omega, hbad⟩
    subst hκ
    exact ⟨k, hbad, rfl, rfl⟩
  · rintro ⟨k', hbad, rfl, rfl⟩
    refine ⟨⟨hν, le_rfl, hbad⟩, fun h ↦ by omega⟩

/-- Bad-symbol contribution
$S_\nu^i = 2 \sum_{(k, \kappa) \in K_\nu^i} s_{\nu - \kappa}^k$ (`notation0`). -/
noncomputable def badContribution (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : ℕ :=
  2 * ∑ p ∈ badIndexSet f a b c i ν, transversalCount f a b c p.1 (ν - p.2)

/-- Definitional expansion of `badContribution`. -/
lemma badContribution_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) (ν : ℕ) :
    badContribution f a b c i ν =
      2 * ∑ p ∈ badIndexSet f a b c i ν, transversalCount f a b c p.1 (ν - p.2) := by
  unfold badContribution; rfl

@[simp]
lemma badContribution_zero (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (i : Fin l) :
    badContribution f a b c i 0 = 0 := by
  simp [badContribution_def]

/-- Total bad contribution $S_\nu = \sum_{i=1}^l S_\nu^i$ (`notation`). -/
noncomputable def sumBadContribution (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (ν : ℕ) : ℕ :=
  ∑ i : Fin l, badContribution f a b c i ν

/-- Definitional expansion of `sumBadContribution`. -/
lemma sumBadContribution_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (ν : ℕ) :
    sumBadContribution f a b c ν = ∑ i : Fin l, badContribution f a b c i ν := by
  unfold sumBadContribution; rfl

@[simp]
lemma sumBadContribution_zero (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) :
    sumBadContribution f a b c 0 = 0 := by
  simp [sumBadContribution_def]

/-! ### Boundary-Anchored Condition -/

/-- A self-map $f$ of $[a, b]$ is *boundary-anchored* if $f(\{a, b\}) \subseteq \{a, b\}$. -/
def IsBoundaryAnchored (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  f a ∈ ({a, b} : Set ℝ) ∧ f b ∈ ({a, b} : Set ℝ)

/-- Definitional expansion of `IsBoundaryAnchored`. -/
lemma isBoundaryAnchored_def (f : ℝ → ℝ) (a b : ℝ) :
    IsBoundaryAnchored f a b = (f a ∈ ({a, b} : Set ℝ) ∧ f b ∈ ({a, b} : Set ℝ)) := by
  unfold IsBoundaryAnchored; rfl

lemma isBoundaryAnchored_iff_image_subset (f : ℝ → ℝ) (a b : ℝ) :
    IsBoundaryAnchored f a b ↔ f '' ({a, b} : Set ℝ) ⊆ {a, b} := by
  simp [isBoundaryAnchored_def, Set.pair_subset_iff]

lemma isBoundaryAnchored_iff_posShape {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    (hf : IsMultimodal f a b l c true) :
    IsBoundaryAnchored f a b ↔ f a = a ∧ f b = if Odd l then a else b := by
  have hl_pos : 0 < l := hf.hl_pos
  have ha_lt_c0 : a < c ⟨0, hl_pos⟩ := (hf.hc_mem _).1
  have hcl_lt_b : c ⟨l - 1, by omega⟩ < b := (hf.hc_mem _).2
  have hfa_lt : f a < f (c ⟨0, hl_pos⟩) := by
    have h0 := hf.hf_laps 0
    have hev : (true == decide (Even (0 : Fin (l + 1)).1)) = true := by simp
    simp only [hev, ↓reduceIte] at h0
    have hbp0 : bp a b c (0 : Fin (l + 1)).castSucc = a := bp_zero a b c
    have hbp1 : bp a b c (0 : Fin (l + 1)).succ = c ⟨0, hl_pos⟩ := bp_succ_eq_c a b c hl_pos
    rw [hbp0, hbp1] at h0
    exact h0 ⟨le_rfl, ha_lt_c0.le⟩ ⟨ha_lt_c0.le, le_rfl⟩ ha_lt_c0
  have hfb_dir :
      (Odd l → f b < f (c ⟨l - 1, by omega⟩)) ∧
      (¬ Odd l → f (c ⟨l - 1, by omega⟩) < f b) := by
    have hl := hf.hf_laps (Fin.last l)
    have hbp_lo : bp a b c (Fin.last l).castSucc = c ⟨l - 1, by omega⟩ :=
      bp_castSucc_eq_c a b c hl_pos
    have hbp_hi : bp a b c (Fin.last l).succ = b := by
      have : (Fin.last l).succ = Fin.last (l + 1) := rfl
      rw [this, bp_last]
    rw [hbp_lo, hbp_hi] at hl
    constructor
    · intro hodd
      have hfalse : (true == decide (Even (Fin.last l).1)) = false := by
        simp [Nat.not_even_iff_odd.mpr hodd]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hl
      exact hl ⟨le_rfl, hcl_lt_b.le⟩ ⟨hcl_lt_b.le, le_rfl⟩ hcl_lt_b
    · intro heven
      have hev : (true == decide (Even (Fin.last l).1)) = true := by
        simp [Nat.not_odd_iff_even.mp heven]
      simp only [hev, ↓reduceIte] at hl
      exact hl ⟨le_rfl, hcl_lt_b.le⟩ ⟨hcl_lt_b.le, le_rfl⟩ hcl_lt_b
  have hfc_mem : ∀ k : Fin l, f (c k) ∈ Icc a b := fun k ↦
    hf.hf_maps (Ioo_subset_Icc_self (hf.hc_mem k))
  have hfa_eq_of_mem : f a ∈ ({a, b} : Set ℝ) → f a = a := by
    rintro (h | h)
    · exact h
    · exfalso
      have h' : f a = b := h
      have := (hfc_mem ⟨0, hl_pos⟩).2
      linarith
  have hfb_eq_of_mem : f b ∈ ({a, b} : Set ℝ) → f b = if Odd l then a else b := by
    rintro (h | h)
    · have h' : f b = a := h
      split_ifs with hodd
      · exact h'
      · exfalso
        have := (hfc_mem ⟨l - 1, by omega⟩).1
        have := hfb_dir.2 hodd
        linarith
    · have h' : f b = b := h
      split_ifs with hodd
      · exfalso
        have := (hfc_mem ⟨l - 1, by omega⟩).2
        have := hfb_dir.1 hodd
        linarith
      · exact h'
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨hfa_eq_of_mem ha, hfb_eq_of_mem hb⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  refine ⟨by rw [ha]; exact mem_insert _ _, ?_⟩
  rw [hb]; split_ifs
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

lemma isBoundaryAnchored_iff_negShape {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    (hf : IsMultimodal f a b l c false) :
    IsBoundaryAnchored f a b ↔ f a = b ∧ f b = if Odd l then b else a := by
  have hl_pos : 0 < l := hf.hl_pos
  have ha_lt_c0 : a < c ⟨0, hl_pos⟩ := (hf.hc_mem _).1
  have hcl_lt_b : c ⟨l - 1, by omega⟩ < b := (hf.hc_mem _).2
  have hfa_gt : f (c ⟨0, hl_pos⟩) < f a := by
    have h0 := hf.hf_laps 0
    have hev : (false == decide (Even (0 : Fin (l + 1)).1)) = false := by simp
    simp only [hev, Bool.false_eq_true, ↓reduceIte] at h0
    have hbp0 : bp a b c (0 : Fin (l + 1)).castSucc = a := bp_zero a b c
    have hbp1 : bp a b c (0 : Fin (l + 1)).succ = c ⟨0, hl_pos⟩ := bp_succ_eq_c a b c hl_pos
    rw [hbp0, hbp1] at h0
    exact h0 ⟨le_rfl, ha_lt_c0.le⟩ ⟨ha_lt_c0.le, le_rfl⟩ ha_lt_c0
  have hfb_dir :
      (Odd l → f (c ⟨l - 1, by omega⟩) < f b) ∧
      (¬ Odd l → f b < f (c ⟨l - 1, by omega⟩)) := by
    have hl := hf.hf_laps (Fin.last l)
    have hbp_lo : bp a b c (Fin.last l).castSucc = c ⟨l - 1, by omega⟩ :=
      bp_castSucc_eq_c a b c hl_pos
    have hbp_hi : bp a b c (Fin.last l).succ = b := by
      have : (Fin.last l).succ = Fin.last (l + 1) := rfl
      rw [this, bp_last]
    rw [hbp_lo, hbp_hi] at hl
    constructor
    · intro hodd
      have hev : (false == decide (Even (Fin.last l).1)) = true := by
        simp [Nat.not_even_iff_odd.mpr hodd]
      simp only [hev, ↓reduceIte] at hl
      exact hl ⟨le_rfl, hcl_lt_b.le⟩ ⟨hcl_lt_b.le, le_rfl⟩ hcl_lt_b
    · intro heven
      have hfalse : (false == decide (Even (Fin.last l).1)) = false := by
        simp [Nat.not_odd_iff_even.mp heven]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hl
      exact hl ⟨le_rfl, hcl_lt_b.le⟩ ⟨hcl_lt_b.le, le_rfl⟩ hcl_lt_b
  have hfc_mem : ∀ k : Fin l, f (c k) ∈ Icc a b := fun k ↦
    hf.hf_maps (Ioo_subset_Icc_self (hf.hc_mem k))
  have hfa_eq_of_mem : f a ∈ ({a, b} : Set ℝ) → f a = b := by
    rintro (h | h)
    · exfalso
      have h' : f a = a := h
      have := (hfc_mem ⟨0, hl_pos⟩).1
      linarith
    · exact h
  have hfb_eq_of_mem : f b ∈ ({a, b} : Set ℝ) → f b = if Odd l then b else a := by
    rintro (h | h)
    · have h' : f b = a := h
      split_ifs with hodd
      · exfalso
        have := (hfc_mem ⟨l - 1, by omega⟩).1
        have := hfb_dir.1 hodd
        linarith
      · exact h'
    · have h' : f b = b := h
      split_ifs with hodd
      · exact h'
      · exfalso
        have := (hfc_mem ⟨l - 1, by omega⟩).2
        have := hfb_dir.2 hodd
        linarith
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨hfa_eq_of_mem ha, hfb_eq_of_mem hb⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  refine ⟨by rw [ha]; exact mem_insert_of_mem _ (mem_singleton _), ?_⟩
  rw [hb]; split_ifs
  · exact mem_insert_of_mem _ (mem_singleton _)
  · exact mem_insert _ _

/-! ### Non-Vacuity Inhabitants -/

/-- Non-vacuity witness for positive-shape boundary-anchored unimodal maps (full tent map). -/
theorem exists_isMultimodal_posShape :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ),
      IsMultimodal f a b l c true ∧ IsBoundaryAnchored f a b := by
  let f : ℝ → ℝ := fun x ↦ 1 - |2 * x - 1|
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 2 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  refine ⟨f, 0, 1, 1, c, ⟨Nat.one_pos, zero_lt_one, fun i j h ↦ ?_,
    fun k ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun j ↦ ?_⟩, ?_⟩
  · omega
  · exact continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).abs
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have h_abs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, sub_le_self 1 (abs_nonneg _)⟩
  · fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn f (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rw [hbp0, hbp1]
        intro x hx y hy hxy
        have hx_le : x ≤ 1 / 2 := hx.2
        have hy_le : y ≤ 1 / 2 := hy.2
        have hx' : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith)
        have hy' : |2 * y - 1| = -(2 * y - 1) := abs_of_nonpos (by linarith)
        dsimp only [f]; rw [hx', hy']; linarith
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn f (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rw [hbp1, hbp2]
        intro x hx y hy hxy
        have hx_ge : 1 / 2 ≤ x := hx.1
        have hy_ge : 1 / 2 ≤ y := hy.1
        have hx' : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith)
        have hy' : |2 * y - 1| = 2 * y - 1 := abs_of_nonneg (by linarith)
        dsimp only [f]; rw [hx', hy']; linarith
  · refine ⟨Or.inl (by dsimp [f]; norm_num), Or.inl (by dsimp [f]; norm_num)⟩

/-- Non-vacuity witness for negative-shape boundary-anchored unimodal maps (inverted tent map). -/
theorem exists_isMultimodal_negShape :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ),
      IsMultimodal f a b l c false ∧ IsBoundaryAnchored f a b := by
  let f : ℝ → ℝ := fun x ↦ |2 * x - 1|
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 2 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  refine ⟨f, 0, 1, 1, c, ⟨Nat.one_pos, zero_lt_one, fun i j h ↦ ?_,
    fun k ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun j ↦ ?_⟩, ?_⟩
  · omega
  · exact ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).abs
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · fin_cases j
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn f (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rw [hbp0, hbp1]
        intro x hx y hy hxy
        have hx_le : x ≤ 1 / 2 := hx.2
        have hy_le : y ≤ 1 / 2 := hy.2
        have hx' : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith)
        have hy' : |2 * y - 1| = -(2 * y - 1) := abs_of_nonpos (by linarith)
        dsimp only [f]; rw [hx', hy']; linarith
    · split_ifs with hcond
      · change StrictMonoOn f (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rw [hbp1, hbp2]
        intro x hx y hy hxy
        have hx_ge : 1 / 2 ≤ x := hx.1
        have hy_ge : 1 / 2 ≤ y := hy.1
        have hx' : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith)
        have hy' : |2 * y - 1| = 2 * y - 1 := abs_of_nonneg (by linarith)
        dsimp only [f]; rw [hx', hy']; linarith
      · exfalso; revert hcond; decide
  · refine ⟨Or.inr (by dsimp [f]; norm_num), Or.inr (by dsimp [f]; norm_num)⟩

end Papers.arxiv_2204_05722
