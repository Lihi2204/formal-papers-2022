module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473, https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2206_06473.PreMeasures

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability


/-!
# Bayesian Merging of Opinions and Polarization on Cantor Space

This module formalizes absolute continuity, total variational distance, evidence cylinders,
open-minded measures, conditionalization on finite evidence, Blackwell–Dubin's merging-of-opinions
theorem, and Nielsen–Stewart's polarization theorem on binary Cantor space `ℕ → Bool` from
Sven Neth, *"A Dilemma for Solomonoff Prediction"* (`arXiv:2206.06473v1`):

- **Absolute continuity and cylinder domination**: characterizes `P ≪ Q` via positivity on
  measurable events and proves that cylinder domination
  `c * P.real (wordCylinder x) ≤ Q.real (wordCylinder x)` (`c > 0`) implies `P ≪ Q` using outer
  regularity on Cantor space and prefix-minimal cylinder covers (`Computability.minimalPrefixes`).
- **Total variational distance**: defines `totalVariationDist P Q = sSup { |P.real A - Q.real A| }`
  (taking values in `[0, 1]` on probability measures), establishes metric properties, proves
  `totalVariationDist P Q = (1 / 2) * MeasureTheory.tvDist P Q` on probability measures, and
  deduces `totalVariationDist P Q = 1` for mutually singular probability measures.
- **Evidence cylinders, open-mindedness, and conditionalization**: defines `evidenceCylinder`,
  `IsOpenMindedMeasure` (bridging to `IsOpenMinded` on pre-measures), and `condEvidenceMeasure`,
  together with pointwise cylinder conditional expectation formulas along
  `ProbabilityTheory.prefixFiltration Bool`.
- **Blackwell–Dubin merging and Nielsen–Stewart polarization**: proves almost-sure convergence
  `totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω) → 0` under `P ≪ Q`
  (as well as mutual merging under `P ≪ Q` and `Q ≪ P` and deterministic convergence at joint
  atoms), measurability of the limiting polarization events, and Nielsen–Stewart's theorem that
  when `P` and `Q` are open-minded and `¬ (P ≪ Q)`, `P` assigns strictly positive probability to
  convergence of the posterior total variational distance to `1`.

## Main declarations

- `Papers.arxiv_2206_06473.absolutelyContinuous_iff_measure_pos`,
  `Papers.arxiv_2206_06473.absolutelyContinuous_iff_measureReal_pos`,
  `Papers.arxiv_2206_06473.absolutelyContinuous_of_cylinder_domination`,
  `Papers.arxiv_2206_06473.absolutelyContinuous_toMeasure_of_cylinder_domination`:
  event-positivity characterizations of absolute continuity and cylinder domination criterion.
- `Papers.arxiv_2206_06473.totalVariationDist`,
  `Papers.arxiv_2206_06473.totalVariationDist_nonneg`,
  `Papers.arxiv_2206_06473.totalVariationDist_le_one`,
  `Papers.arxiv_2206_06473.abs_measureReal_sub_le_totalVariationDist`,
  `Papers.arxiv_2206_06473.totalVariationDist_comm`,
  `Papers.arxiv_2206_06473.totalVariationDist_triangle`,
  `Papers.arxiv_2206_06473.totalVariationDist_eq_half_tvDist`,
  `Papers.arxiv_2206_06473.totalVariationDist_eq_one_of_mutuallySingular`:
  total variational distance on Cantor space and comparison with `MeasureTheory.tvDist`.
- `Papers.arxiv_2206_06473.evidenceCylinder`,
  `Papers.arxiv_2206_06473.IsOpenMindedMeasure`,
  `Papers.arxiv_2206_06473.isOpenMindedMeasure_toMeasure_iff`,
  `Papers.arxiv_2206_06473.condEvidenceMeasure`,
  `Papers.arxiv_2206_06473.isProbabilityMeasure_condEvidenceMeasure`,
  `Papers.arxiv_2206_06473.condEvidenceMeasure_real_apply`,
  `Papers.arxiv_2206_06473.condEvidenceMeasure_univ_le_one`:
  finite-prefix evidence cylinders, open-minded probability measures, and posterior updates.
- `Papers.arxiv_2206_06473.eq_of_mem_wordCylinder_of_stronglyMeasurable_prefixFiltration`,
  `Papers.arxiv_2206_06473.condExp_prefixFiltration_eq_setIntegral_div`,
  `Papers.arxiv_2206_06473.condEvidenceMeasure_real_eq_condExp_indicator`:
  pointwise cylinder constancy and conditional expectation identities.
- `Papers.arxiv_2206_06473.blackwell_dubin_merging`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_mutual`,
  `Papers.arxiv_2206_06473.tendsto_totalVariationDist_condEvidenceMeasure_of_atom`,
  `Papers.arxiv_2206_06473.measurableSet_tendsto_totalVariationDist_condEvidenceMeasure`,
  `Papers.arxiv_2206_06473.nielsen_stewart_polarization`,
  `Papers.arxiv_2206_06473.nielsen_stewart_polarization_real`:
  Blackwell–Dubin merging of opinions and Nielsen–Stewart polarization.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 3, Definition 3 (`solomonoff-dilemma-final.tex:170-172`): absolute continuity
    `absolutelyContinuous_iff_measure_pos`, `absolutelyContinuous_iff_measureReal_pos`.
  - Section 3, Definition 4 (`solomonoff-dilemma-final.tex:174-176`): total variational distance
    `totalVariationDist`.
  - Section 3, Definition 5 (`solomonoff-dilemma-final.tex:179-181`): evidence cylinders
    `evidenceCylinder`.
  - Section 3, Definition 6 (`solomonoff-dilemma-final.tex:183-185`): open-minded probability
    measures `IsOpenMindedMeasure`, `isOpenMindedMeasure_toMeasure_iff`.
  - Section 3, Definition 7 (`solomonoff-dilemma-final.tex:189-191`): conditionalized measures
    `condEvidenceMeasure`.
  - Section 3, Theorem 1 (, `solomonoff-dilemma-final.tex:195-201`) & mutual
    merging (`solomonoff-dilemma-final.tex:202-203`): `blackwell_dubin_merging`,
    `blackwell_dubin_merging_mutual`.
  - Section 3, cylinder domination (`solomonoff-dilemma-final.tex:204-205`):
    `absolutelyContinuous_of_cylinder_domination`.
  - Section 5, Nielsen–Stewart Theorem 3 (`solomonoff-dilemma-final.tex:290-292`):
    `nielsen_stewart_polarization`, `nielsen_stewart_polarization_real`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_06473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Absolute Continuity and Cylinder Domination -/

section AbsoluteContinuity

/-- A measure `P` on `ℕ → Bool` is absolutely continuous with respect to `Q` if and only if
every subset with positive `P`-measure also has positive `Q`-measure. -/
theorem absolutelyContinuous_iff_measure_pos {P Q : Measure (ℕ → Bool)} :
    P ≪ Q ↔ ∀ A : Set (ℕ → Bool), 0 < P A → 0 < Q A := by
  constructor
  · intro hPQ A hPA
    exact pos_iff_ne_zero.mpr fun hQA ↦ hPA.ne' (hPQ hQA)
  · intro h A hQA
    by_contra hPA
    exact (h A (pos_iff_ne_zero.mpr hPA)).ne' hQA

/-- For finite measures `P` and `Q` on `ℕ → Bool`, `P ≪ Q` holds if and only if every measurable
event `A` with `0 < P.real A` satisfies `0 < Q.real A`. -/
theorem absolutelyContinuous_iff_measureReal_pos {P Q : Measure (ℕ → Bool)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    P ≪ Q ↔ ∀ A : Set (ℕ → Bool), MeasurableSet A → 0 < P.real A → 0 < Q.real A := by
  rw [absolutelyContinuous_iff_measure_pos]
  constructor
  · intro h A _ hPA
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hPA ⊢
    exact ⟨h A hPA.1, measure_lt_top Q A⟩
  · intro h A hPA
    have hPB : 0 < P.real (toMeasurable Q A) := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨hPA.trans_le (measure_mono (subset_toMeasurable Q A)), measure_lt_top P _⟩
    have hQB : 0 < Q.real (toMeasurable Q A) := h _ (measurableSet_toMeasurable Q A) hPB
    rw [measureReal_def, ENNReal.toReal_pos_iff, measure_toMeasurable] at hQB
    exact hQB.1

/-- **Cylinder domination implies absolute continuity**: if `P` and `Q` are probability
measures on `ℕ → Bool` and there exists `c > 0` such that
`c * P.real (wordCylinder x) ≤ Q.real (wordCylinder x)` for every finite binary word `x`, then
`P ≪ Q`. -/
theorem absolutelyContinuous_of_cylinder_domination {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hdom : ∃ c > 0, ∀ x : List Bool,
      c * P.real (ProbabilityTheory.wordCylinder x) ≤
        Q.real (ProbabilityTheory.wordCylinder x)) :
    P ≪ Q := by
  obtain ⟨c, hc, hdom⟩ := hdom
  have hdom_enn : ∀ x : List Bool,
      ENNReal.ofReal c * P (ProbabilityTheory.wordCylinder x) ≤
        Q (ProbabilityTheory.wordCylinder x) := by
    intro x
    have hP_fin : P (ProbabilityTheory.wordCylinder x) ≠ ⊤ := measure_ne_top P _
    have hQ_fin : Q (ProbabilityTheory.wordCylinder x) ≠ ⊤ := measure_ne_top Q _
    rw [← ENNReal.ofReal_toReal hP_fin, ← ENNReal.ofReal_toReal hQ_fin,
      ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hdom x)
  have hopen : ∀ U : Set (ℕ → Bool), IsOpen U → ENNReal.ofReal c * P U ≤ Q U := by
    intro U hU
    let S : Set (List Bool) := {x : List Bool | ProbabilityTheory.wordCylinder x ⊆ U}
    let M : Set (List Bool) := Computability.minimalPrefixes S
    have hU_eq : U = ⋃ x ∈ M, ProbabilityTheory.wordCylinder x := by
      ext ω
      simp only [M, Set.mem_iUnion]
      constructor
      · intro hω
        obtain ⟨n, hn⟩ := Computability.exists_prefixWord_wordCylinder_subset hU hω
        have hmemS : Computability.prefixWord ω n ∈ S := by
          simpa only [S, Set.mem_ofPred_eq, wordCylinder_eq_piNat] using hn
        obtain ⟨y, hyM, hyx⟩ := Computability.exists_mem_minimalPrefixes_isPrefix hmemS
        refine ⟨y, hyM, ?_⟩
        rw [wordCylinder_eq_piNat]
        exact hyx.wordCylinder_subset (Computability.prefixWord_self_mem_wordCylinder ω n)
      · rintro ⟨x, hxM, hωx⟩
        exact (Computability.minimalPrefixes_subset S hxM) hωx
    have hdisj : M.PairwiseDisjoint ProbabilityTheory.wordCylinder := by
      intro x hx y hy hxy
      change Disjoint (ProbabilityTheory.wordCylinder x) (ProbabilityTheory.wordCylinder y)
      rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat, PiNat.disjoint_wordCylinder_iff]
      rintro (hpref | hpref)
      · exact hxy (Computability.isPrefixFree_minimalPrefixes S x hx y hy hpref)
      · exact hxy (Computability.isPrefixFree_minimalPrefixes S y hy x hx hpref).symm
    have hcount : M.Countable := M.to_countable
    have hPU : P U = ∑' x : M, P (ProbabilityTheory.wordCylinder x.1) := by
      rw [hU_eq, measure_biUnion hcount hdisj
        (fun x _ ↦ ProbabilityTheory.measurableSet_wordCylinder x)]
    have hQU : Q U = ∑' x : M, Q (ProbabilityTheory.wordCylinder x.1) := by
      rw [hU_eq, measure_biUnion hcount hdisj
        (fun x _ ↦ ProbabilityTheory.measurableSet_wordCylinder x)]
    rw [hPU, hQU, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun x : M ↦ hdom_enn x.1
  intro A hQA
  by_contra hPA
  have hr_pos : 0 < ENNReal.ofReal c * P A :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hPA
  obtain ⟨U, hAU, hUo, hQU⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal c * P A)
    (by rwa [hQA])
  have hmono : ENNReal.ofReal c * P A ≤ ENNReal.ofReal c * P U := by gcongr
  exact lt_irrefl (ENNReal.ofReal c * P A) <| (hmono.trans (hopen U hUo)).trans_lt hQU

/-- If a pre-measure `q` dominates `p` up to a positive constant `c > 0` on all finite binary
words, then the Carathéodory extension `hp.toMeasure` is absolutely continuous with respect to
`hq.toMeasure`. -/
theorem absolutelyContinuous_toMeasure_of_cylinder_domination {p q : List Bool → ℝ}
    (hp : IsPreMeasure p) (hq : IsPreMeasure q)
    (hdom : ∃ c > 0, ∀ x : List Bool, c * p x ≤ q x) :
    hp.toMeasure ≪ hq.toMeasure := by
  refine absolutelyContinuous_of_cylinder_domination ?_
  simpa only [hp.toMeasure_real_wordCylinder, hq.toMeasure_real_wordCylinder] using hdom

end AbsoluteContinuity

/-! ### 2. Total Variational Distance on Cantor Space -/

section TotalVariation

/-- The **total variational distance** $\sup_{A \in \mathfrak{F}} |P(A) - Q(A)|$ between two
measures on `ℕ → Bool`, normalized to `[0, 1]` on probability measures. -/
@[expose] noncomputable def totalVariationDist (P Q : Measure (ℕ → Bool)) : ℝ :=
  sSup {r : ℝ | ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ r = |P.real A - Q.real A|}

/-- Definitional unfolding of `totalVariationDist`. -/
theorem totalVariationDist_def (P Q : Measure (ℕ → Bool)) :
    totalVariationDist P Q =
      sSup {r : ℝ | ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ r = |P.real A - Q.real A|} := rfl

private lemma zero_mem_tvSet (P Q : Measure (ℕ → Bool)) :
    (0 : ℝ) ∈ {r : ℝ | ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ r = |P.real A - Q.real A|} :=
  ⟨∅, MeasurableSet.empty, by simp⟩

private lemma tvSet_nonempty (P Q : Measure (ℕ → Bool)) :
    {r : ℝ | ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ r = |P.real A - Q.real A|}.Nonempty :=
  ⟨0, zero_mem_tvSet P Q⟩

private lemma tvSet_bddAbove (P Q : Measure (ℕ → Bool)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove {r : ℝ | ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ r = |P.real A - Q.real A|} := by
  refine ⟨P.real Set.univ + Q.real Set.univ, ?_⟩
  rintro r ⟨A, _, rfl⟩
  calc |P.real A - Q.real A|
      ≤ |P.real A| + |Q.real A| := abs_sub _ _
    _ = P.real A + Q.real A := by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    _ ≤ P.real Set.univ + Q.real Set.univ :=
        add_le_add (measureReal_mono (Set.subset_univ A)) (measureReal_mono (Set.subset_univ A))

/-- Total variational distance is nonnegative. -/
theorem totalVariationDist_nonneg (P Q : Measure (ℕ → Bool)) :
    0 ≤ totalVariationDist P Q :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Total variational distance between a probability measure `P` and a sub-probability measure
`Q` (`Q Set.univ ≤ 1`) is at most `1`. -/
theorem totalVariationDist_le_one (P Q : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (hQ : Q Set.univ ≤ 1) :
    totalVariationDist P Q ≤ 1 := by
  have hQfin : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
  refine csSup_le (tvSet_nonempty P Q) ?_
  rintro r ⟨A, _, rfl⟩
  have hP1 : P.real A ≤ 1 := by
    rw [measureReal_def]
    calc (P A).toReal
        ≤ (P Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top P Set.univ)
          (measure_mono (Set.subset_univ A))
      _ = 1 := by simp
  have hQ1 : Q.real A ≤ 1 := by
    rw [measureReal_def]
    calc (Q A).toReal
        ≤ (Q Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top Q Set.univ)
          (measure_mono (Set.subset_univ A))
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hQ
      _ = 1 := ENNReal.toReal_one
  exact abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := Q) (s := A)],
    by linarith [measureReal_nonneg (μ := P) (s := A)]⟩

/-- For finite measures `P` and `Q`, the discrepancy `|P.real A - Q.real A|` on any measurable
event `A` is bounded above by `totalVariationDist P Q`. -/
theorem abs_measureReal_sub_le_totalVariationDist (P Q : Measure (ℕ → Bool))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ totalVariationDist P Q :=
  le_csSup (tvSet_bddAbove P Q) ⟨A, hA, rfl⟩

/-- Total variational distance is symmetric. -/
theorem totalVariationDist_comm (P Q : Measure (ℕ → Bool)) :
    totalVariationDist P Q = totalVariationDist Q P := by
  unfold totalVariationDist
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun A ↦ and_congr_right fun _ ↦ by rw [abs_sub_comm]

/-- Total variational distance satisfies the triangle inequality on finite measures. -/
theorem totalVariationDist_triangle (P Q R : Measure (ℕ → Bool))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    totalVariationDist P R ≤ totalVariationDist P Q + totalVariationDist Q R := by
  refine csSup_le (tvSet_nonempty P R) ?_
  rintro r ⟨A, hA, rfl⟩
  calc |P.real A - R.real A|
      ≤ |P.real A - Q.real A| + |Q.real A - R.real A| := abs_sub_le _ _ _
    _ ≤ totalVariationDist P Q + totalVariationDist Q R :=
        add_le_add (abs_measureReal_sub_le_totalVariationDist P Q hA)
          (abs_measureReal_sub_le_totalVariationDist Q R hA)

/-- On probability measures on `ℕ → Bool`, `totalVariationDist P Q` equals half of Mathlib's
signed-measure total variation distance `MeasureTheory.tvDist P Q`. -/
theorem totalVariationDist_eq_half_tvDist (P Q : Measure (ℕ → Bool))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDist P Q = (1 / 2) * MeasureTheory.tvDist P Q := by
  have huniv : P Set.univ = Q Set.univ := by simp
  have hle1 : totalVariationDist P Q ≤ (1 / 2) * MeasureTheory.tvDist P Q := by
    have hpos : ∀ A : Set (ℕ → Bool), MeasurableSet A →
        P.real A - Q.real A ≤ (1 / 2) * MeasureTheory.tvDist P Q := by
      intro A hA
      rcases le_or_gt (Q A) (P A) with hQP | hPQ
      · have hsub : P A - Q A ≤ ⨆ (B : Set (ℕ → Bool)) (_ : MeasurableSet B), P B - Q B :=
          le_iSup₂ (f := fun (B : Set (ℕ → Bool)) (_ : MeasurableSet B) ↦ P B - Q B) A hA
        have h2 : 2 * (P A - Q A) ≤ MeasureTheory.etvDist P Q := by
          rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv]
          gcongr
        have h2r := ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top P Q) h2
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_sub_of_le hQP (measure_ne_top P A)] at h2r
        change 2 * (P.real A - Q.real A) ≤ MeasureTheory.tvDist P Q at h2r
        linarith
      · have hPQr : P.real A ≤ Q.real A :=
          ENNReal.toReal_mono (measure_ne_top Q A) hPQ.le
        have htv : 0 ≤ MeasureTheory.tvDist P Q := MeasureTheory.tvDist_nonneg
        linarith
    refine csSup_le (tvSet_nonempty P Q) ?_
    rintro r ⟨A, hA, rfl⟩
    refine abs_sub_le_iff.mpr ⟨hpos A hA, ?_⟩
    have hc := hpos Aᶜ hA.compl
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hc
    linarith
  have hle2 : MeasureTheory.tvDist P Q ≤ 2 * totalVariationDist P Q := by
    have hev : ∀ A : Set (ℕ → Bool), MeasurableSet A →
        P A ≤ Q A + ENNReal.ofReal (totalVariationDist P Q) := by
      intro A hA
      have habs : P.real A - Q.real A ≤ totalVariationDist P Q :=
        (le_abs_self _).trans (abs_measureReal_sub_le_totalVariationDist P Q hA)
      have hr : P.real A ≤ Q.real A + totalVariationDist P Q := by linarith
      rw [measureReal_def, measureReal_def] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top P A),
        ← ENNReal.ofReal_toReal (measure_ne_top Q A),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (totalVariationDist_nonneg P Q)]
      exact ENNReal.ofReal_le_ofReal hr
    have he := (MeasureTheory.etvDist_le_two_mul_iff huniv).mpr hev
    have her := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (totalVariationDist_nonneg P Q)] at her
    exact her
  linarith

/-- The total variational distance from a measure to itself is `0`. -/
@[simp]
theorem totalVariationDist_self (P : Measure (ℕ → Bool)) :
    totalVariationDist P P = 0 := by
  unfold totalVariationDist
  refine le_antisymm (csSup_le (tvSet_nonempty P P) ?_) (totalVariationDist_nonneg P P)
  rintro r ⟨A, _, rfl⟩
  simp

/-- Two probability measures on `ℕ → Bool` have total variational distance `0` if and only if
they are equal. -/
@[simp]
theorem totalVariationDist_eq_zero_iff {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDist P Q = 0 ↔ P = Q := by
  rw [totalVariationDist_eq_half_tvDist, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), MeasureTheory.tvDist_eq_zero_iff]

/-- The total variational distance between a probability measure and the zero measure is `1`. -/
@[simp]
theorem totalVariationDist_zero_right (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] :
    totalVariationDist P 0 = 1 := by
  refine le_antisymm (totalVariationDist_le_one P (Q := 0) (by simp)) ?_
  have h1 : |P.real Set.univ - (0 : Measure (ℕ → Bool)).real Set.univ| ≤
      totalVariationDist P 0 :=
    abs_measureReal_sub_le_totalVariationDist P 0 MeasurableSet.univ
  simpa using h1

/-- Mutually singular probability measures on `ℕ → Bool` have total variational distance `1`. -/
theorem totalVariationDist_eq_one_of_mutuallySingular {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ⟂ₘ Q) :
    totalVariationDist P Q = 1 := by
  rw [totalVariationDist_eq_half_tvDist, MeasureTheory.tvDist_of_mutuallySingular hPQ]
  simp only [probReal_univ]
  norm_num

end TotalVariation

/-! ### 3. Evidence Cylinders, Open-Minded Measures, and Conditionalization -/

section EvidenceAndConditioning

/-- The **evidence cylinder** $E_n(\omega) = \Gamma_{\omega \upharpoonright n}$ consisting of
all infinite binary sequences agreeing with `ω` on the first `n` bits. -/
@[expose] def evidenceCylinder (n : ℕ) (ω : ℕ → Bool) : Set (ℕ → Bool) :=
  ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω)

/-- Definitional unfolding of `evidenceCylinder`. -/
theorem evidenceCylinder_def (n : ℕ) (ω : ℕ → Bool) :
    evidenceCylinder n ω =
      ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω) := rfl

/-- Every evidence cylinder `evidenceCylinder n ω` is measurable in `ℕ → Bool`. -/
@[measurability]
theorem measurableSet_evidenceCylinder (n : ℕ) (ω : ℕ → Bool) :
    MeasurableSet (evidenceCylinder n ω) :=
  ProbabilityTheory.measurableSet_wordCylinder _

/-- Every sequence `ω` belongs to its own `n`-bit evidence cylinder `evidenceCylinder n ω`. -/
@[simp]
theorem self_mem_evidenceCylinder (n : ℕ) (ω : ℕ → Bool) :
    ω ∈ evidenceCylinder n ω := by
  simp [evidenceCylinder_def]

/-- Every evidence cylinder `evidenceCylinder n ω` is measurable with respect to
`ProbabilityTheory.prefixFiltration Bool n`. -/
theorem measurableSet_evidenceCylinder_prefixFiltration (n : ℕ) (ω : ℕ → Bool) :
    MeasurableSet[ProbabilityTheory.prefixFiltration Bool n] (evidenceCylinder n ω) :=
  ProbabilityTheory.measurableSet_wordCylinder_prefixFiltration (by simp)

/-- The sequence of evidence cylinders `n ↦ evidenceCylinder n ω` is antitone. -/
theorem antitone_evidenceCylinder (ω : ℕ → Bool) :
    Antitone (fun n : ℕ ↦ evidenceCylinder n ω) :=
  antitone_wordCylinder_prefixList ω

/-- The intersection of all evidence cylinders around `ω` is the singleton `{ω}`. -/
theorem iInter_evidenceCylinder (ω : ℕ → Bool) :
    (⋂ n : ℕ, evidenceCylinder n ω) = {ω} :=
  iInter_wordCylinder_prefixList ω

/-- A measure `P` on `ℕ → Bool` is **open-minded** if it assigns strictly positive probability
`0 < P.real (wordCylinder x)` to every finite binary word `x`. -/
@[expose] def IsOpenMindedMeasure (P : Measure (ℕ → Bool)) : Prop :=
  ∀ x : List Bool, 0 < P.real (ProbabilityTheory.wordCylinder x)

/-- Definitional unfolding of `IsOpenMindedMeasure`. -/
theorem isOpenMindedMeasure_def (P : Measure (ℕ → Bool)) :
    IsOpenMindedMeasure P =
      (∀ x : List Bool, 0 < P.real (ProbabilityTheory.wordCylinder x)) := rfl

/-- Logical equivalence unfolding `IsOpenMindedMeasure`. -/
@[simp, grind =]
theorem isOpenMindedMeasure_iff {P : Measure (ℕ → Bool)} :
    IsOpenMindedMeasure P ↔ ∀ x : List Bool, 0 < P.real (ProbabilityTheory.wordCylinder x) :=
  Iff.rfl

/-- A pre-measure extension `hp.toMeasure` is an open-minded measure if and only if the
underlying pre-measure `p` is open-minded. -/
theorem isOpenMindedMeasure_toMeasure_iff {p : List Bool → ℝ} (hp : IsPreMeasure p) :
    IsOpenMindedMeasure hp.toMeasure ↔ IsOpenMinded p := by
  simp only [isOpenMindedMeasure_iff, isOpenMinded_iff, hp.toMeasure_real_wordCylinder]

theorem IsOpenMindedMeasure.wordCylinder_real_pos {P : Measure (ℕ → Bool)}
    (hP : IsOpenMindedMeasure P) (x : List Bool) :
    0 < P.real (ProbabilityTheory.wordCylinder x) :=
  hP x

theorem IsOpenMindedMeasure.wordCylinder_pos {P : Measure (ℕ → Bool)}
    (hP : IsOpenMindedMeasure P) (x : List Bool) :
    0 < P (ProbabilityTheory.wordCylinder x) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hpos := hP x
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsOpenMindedMeasure.evidenceCylinder_real_pos {P : Measure (ℕ → Bool)}
    (hP : IsOpenMindedMeasure P) (n : ℕ) (ω : ℕ → Bool) :
    0 < P.real (evidenceCylinder n ω) :=
  hP _

theorem IsOpenMindedMeasure.evidenceCylinder_pos {P : Measure (ℕ → Bool)}
    (hP : IsOpenMindedMeasure P) (n : ℕ) (ω : ℕ → Bool) :
    0 < P (evidenceCylinder n ω) :=
  hP.wordCylinder_pos _

/-- The posterior measure $P(\cdot \mid E_n(\omega))$ obtained by conditionalizing `P` on the
first `n` bits of `ω`. -/
@[expose] noncomputable def condEvidenceMeasure (P : Measure (ℕ → Bool)) (n : ℕ)
    (ω : ℕ → Bool) : Measure (ℕ → Bool) :=
  P[|evidenceCylinder n ω]

/-- Definitional unfolding of `condEvidenceMeasure`. -/
theorem condEvidenceMeasure_def (P : Measure (ℕ → Bool)) (n : ℕ) (ω : ℕ → Bool) :
    condEvidenceMeasure P n ω = P[|evidenceCylinder n ω] := rfl

/-- For any measure `Q` on `ℕ → Bool` (even without open-mindedness), `condEvidenceMeasure Q n ω`
has total mass at most `1`. -/
theorem condEvidenceMeasure_univ_le_one (Q : Measure (ℕ → Bool)) (n : ℕ) (ω : ℕ → Bool) :
    condEvidenceMeasure Q n ω Set.univ ≤ 1 := by
  rw [condEvidenceMeasure_def]
  exact prob_le_one

/-- `condEvidenceMeasure Q n ω` is always a finite measure. -/
instance instIsFiniteMeasure_condEvidenceMeasure (Q : Measure (ℕ → Bool)) (n : ℕ) (ω : ℕ → Bool) :
    IsFiniteMeasure (condEvidenceMeasure Q n ω) :=
  ⟨(condEvidenceMeasure_univ_le_one Q n ω).trans_lt ENNReal.one_lt_top⟩

/-- For any finite open-minded measure `P` (in particular any open-minded probability measure),
`condEvidenceMeasure P n ω` is a probability measure. -/
theorem isProbabilityMeasure_condEvidenceMeasure {P : Measure (ℕ → Bool)} [IsFiniteMeasure P]
    (hP : IsOpenMindedMeasure P) (n : ℕ) (ω : ℕ → Bool) :
    IsProbabilityMeasure (condEvidenceMeasure P n ω) :=
  ProbabilityTheory.cond_isProbabilityMeasure (hP.evidenceCylinder_pos n ω).ne'

/-- Real-valued evaluation formula for `condEvidenceMeasure P n ω` on any event `A`. -/
theorem condEvidenceMeasure_real_apply (P : Measure (ℕ → Bool)) (n : ℕ) (ω : ℕ → Bool)
    (A : Set (ℕ → Bool)) :
    (condEvidenceMeasure P n ω).real A =
      P.real (evidenceCylinder n ω ∩ A) / P.real (evidenceCylinder n ω) := by
  rw [measureReal_def, condEvidenceMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_evidenceCylinder n ω),
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, measureReal_def, measureReal_def]

end EvidenceAndConditioning

/-! ### 4. Pointwise Cylinder Conditional Expectation -/

section CylinderCondExp

/-- Any real-valued function strongly measurable with respect to
`ProbabilityTheory.prefixFiltration Bool n` is constant on every word cylinder of length `n`. -/
theorem eq_of_mem_wordCylinder_of_stronglyMeasurable_prefixFiltration {n : ℕ}
    {g : (ℕ → Bool) → ℝ} (hg : StronglyMeasurable[ProbabilityTheory.prefixFiltration Bool n] g)
    {w : List Bool} (hw : w.length = n) {ω₁ ω₂ : ℕ → Bool}
    (h₁ : ω₁ ∈ ProbabilityTheory.wordCylinder w) (h₂ : ω₂ ∈ ProbabilityTheory.wordCylinder w) :
    g ω₁ = g ω₂ := by
  have hm : @Measurable (ℕ → Bool) ℝ (ProbabilityTheory.prefixFiltration Bool n) _ g :=
    hg.measurable
  have hpre : MeasurableSet[ProbabilityTheory.prefixFiltration Bool n] (g ⁻¹' {g ω₁}) :=
    hm (measurableSet_singleton (g ω₁))
  obtain ⟨T, hT⟩ := ProbabilityTheory.measurableSet_prefixFiltration_iff.mp hpre
  have h1 : ProbabilityTheory.prefixList n ω₁ ∈ T := by
    have : ω₁ ∈ (ProbabilityTheory.prefixList n) ⁻¹' T := hT.symm ▸ Set.mem_singleton (g ω₁)
    exact this
  have hpref1 : ProbabilityTheory.prefixList n ω₁ = w := by
    simpa [hw] using ProbabilityTheory.mem_wordCylinder_iff.mp h₁
  have hpref2 : ProbabilityTheory.prefixList n ω₂ = w := by
    simpa [hw] using ProbabilityTheory.mem_wordCylinder_iff.mp h₂
  have h2 : ω₂ ∈ g ⁻¹' {g ω₁} := by
    rw [← hT, Set.mem_preimage, hpref2, ← hpref1]
    exact h1
  exact (Set.mem_singleton_iff.mp h2).symm

/-- For an open-minded probability measure `P` on `ℕ → Bool` and any `P`-integrable function `f`,
the conditional expectation `P[f | prefixFiltration Bool n]` equals the cylinder average
`(∫ η in evidenceCylinder n ω, f η ∂P) / P.real (evidenceCylinder n ω)` pointwise everywhere. -/
theorem condExp_prefixFiltration_eq_setIntegral_div {P : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] (hP : IsOpenMindedMeasure P) {f : (ℕ → Bool) → ℝ}
    (hf : Integrable f P) (n : ℕ) (ω : ℕ → Bool) :
    (P[f | ProbabilityTheory.prefixFiltration Bool n]) ω =
      (∫ η in evidenceCylinder n ω, f η ∂P) / P.real (evidenceCylinder n ω) := by
  set g := P[f | ProbabilityTheory.prefixFiltration Bool n]
  have hg_sm : StronglyMeasurable[ProbabilityTheory.prefixFiltration Bool n] g :=
    stronglyMeasurable_condExp
  have hcongr : EqOn g (fun _ ↦ g ω) (evidenceCylinder n ω) := by
    intro η hη
    exact eq_of_mem_wordCylinder_of_stronglyMeasurable_prefixFiltration hg_sm
      (ProbabilityTheory.length_prefixList n ω) hη (self_mem_evidenceCylinder n ω)
  have hset : ∫ η in evidenceCylinder n ω, g η ∂P = ∫ η in evidenceCylinder n ω, f η ∂P :=
    setIntegral_condExp ((ProbabilityTheory.prefixFiltration Bool).le n) hf
      (measurableSet_evidenceCylinder_prefixFiltration n ω)
  rw [setIntegral_congr_fun (measurableSet_evidenceCylinder n ω) hcongr,
    setIntegral_const, smul_eq_mul] at hset
  have hpos : P.real (evidenceCylinder n ω) ≠ 0 := (hP.evidenceCylinder_real_pos n ω).ne'
  exact (eq_div_iff_mul_eq hpos).mpr (mul_comm (g ω) _ ▸ hset)

/-- For an open-minded probability measure `P` and a measurable event `A`, the posterior
probability `(condEvidenceMeasure P n ω).real A` equals the conditional expectation of `A`'s
indicator given `ProbabilityTheory.prefixFiltration Bool n` pointwise everywhere. -/
theorem condEvidenceMeasure_real_eq_condExp_indicator {P : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] (hP : IsOpenMindedMeasure P) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → Bool) :
    (condEvidenceMeasure P n ω).real A =
      (P[A.indicator (fun _ ↦ (1 : ℝ)) | ProbabilityTheory.prefixFiltration Bool n]) ω := by
  have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [condEvidenceMeasure_real_apply, condExp_prefixFiltration_eq_setIntegral_div hP hint n ω,
    setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

end CylinderCondExp

/-! ### 5. Blackwell–Dubin Merging of Opinions -/

section MergingOfOpinions

/-- **Blackwell–Dubin merging of opinions**: if `P` and `Q` are open-minded probability measures
on `ℕ → Bool` with `P ≪ Q`, then `P`-almost surely the total variational distance between the
posterior measures `condEvidenceMeasure P n ω` and `condEvidenceMeasure Q n ω` converges to `0`
as `n → ∞`. -/
theorem blackwell_dubin_merging {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsOpenMindedMeasure P) (hQ : IsOpenMindedMeasure Q) (hPQ : P ≪ Q) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
      Filter.atTop (nhds 0) := by
  let f : (ℕ → Bool) → ℝ := fun η ↦ (P.rnDeriv Q η).toReal
  have hf_meas : StronglyMeasurable f :=
    (Measure.measurable_rnDeriv P Q).ennreal_toReal.stronglyMeasurable
  have hf_int : Integrable f Q := Measure.integrable_toReal_rnDeriv
  let fn : ℕ → (ℕ → Bool) → ℝ :=
    fun n ↦ Q[f | ProbabilityTheory.prefixFiltration Bool n]
  have hfn_eq : ∀ n ω, fn n ω =
      P.real (evidenceCylinder n ω) / Q.real (evidenceCylinder n ω) := by
    intro n ω
    dsimp only [fn]
    rw [condExp_prefixFiltration_eq_setIntegral_div hQ hf_int n ω]
    have hset := setIntegral_toReal_rnDeriv_mul hPQ (f := fun _ ↦ (1 : ℝ))
      (measurableSet_evidenceCylinder n ω)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at hset
    exact congrArg (· / Q.real (evidenceCylinder n ω)) hset
  have hfn_pos : ∀ n ω, 0 < fn n ω := by
    intro n ω
    rw [hfn_eq n ω]
    exact div_pos (hP.evidenceCylinder_real_pos n ω) (hQ.evidenceCylinder_real_pos n ω)
  let R : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    (∫ η in evidenceCylinder n ω, |f η - fn n ω| ∂Q) / Q.real (evidenceCylinder n ω)
  have htv_bound : ∀ n ω,
      totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω) ≤
        R n ω / fn n ω := by
    intro n ω
    have hq_pos : 0 < Q.real (evidenceCylinder n ω) := hQ.evidenceCylinder_real_pos n ω
    have hp_ne : P.real (evidenceCylinder n ω) ≠ 0 := (hP.evidenceCylinder_real_pos n ω).ne'
    have hfn_pos' : 0 < fn n ω := hfn_pos n ω
    refine csSup_le (tvSet_nonempty _ _) ?_
    rintro r ⟨A, hA, rfl⟩
    refine (le_div_iff₀' hfn_pos').mpr ?_
    have hsetA := setIntegral_toReal_rnDeriv_mul hPQ (f := fun _ ↦ (1 : ℝ))
      ((measurableSet_evidenceCylinder n ω).inter hA)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at hsetA
    have hdiff : fn n ω * ((condEvidenceMeasure P n ω).real A -
        (condEvidenceMeasure Q n ω).real A) =
        (∫ η in evidenceCylinder n ω ∩ A, (f η - fn n ω) ∂Q) /
          Q.real (evidenceCylinder n ω) := by
      rw [condEvidenceMeasure_real_apply, condEvidenceMeasure_real_apply, hfn_eq n ω]
      have halg : (P.real (evidenceCylinder n ω) / Q.real (evidenceCylinder n ω)) *
            (P.real (evidenceCylinder n ω ∩ A) / P.real (evidenceCylinder n ω) -
              Q.real (evidenceCylinder n ω ∩ A) / Q.real (evidenceCylinder n ω)) =
          (P.real (evidenceCylinder n ω ∩ A) -
            (P.real (evidenceCylinder n ω) / Q.real (evidenceCylinder n ω)) *
              Q.real (evidenceCylinder n ω ∩ A)) / Q.real (evidenceCylinder n ω) := by
        field_simp [hp_ne, hq_pos.ne']
      rw [halg, ← hfn_eq n ω, ← hsetA,
        integral_sub hf_int.integrableOn (integrableOn_const (hs := measure_ne_top Q _))]
      simp only [setIntegral_const, smul_eq_mul, mul_comm (Q.real _)]
      rfl
    calc fn n ω * |(condEvidenceMeasure P n ω).real A - (condEvidenceMeasure Q n ω).real A|
        = |fn n ω * ((condEvidenceMeasure P n ω).real A -
            (condEvidenceMeasure Q n ω).real A)| := by
          rw [abs_mul, abs_of_pos hfn_pos']
      _ = |∫ η in evidenceCylinder n ω ∩ A, (f η - fn n ω) ∂Q| /
            Q.real (evidenceCylinder n ω) := by
          rw [hdiff, abs_div, abs_of_pos hq_pos]
      _ ≤ (∫ η in evidenceCylinder n ω ∩ A, |f η - fn n ω| ∂Q) /
            Q.real (evidenceCylinder n ω) := by
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun η ↦ f η - fn n ω)
      _ ≤ R n ω := by
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          refine setIntegral_mono_set
            (hf_int.sub (integrable_const (fn n ω))).abs.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall Set.inter_subset_left)
  have hf_iSup : StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration Bool n] f := by
    rw [ProbabilityTheory.iSup_prefixFiltration_eq_pi Bool]
    exact hf_meas
  have hfn_tendsto_Q : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ fn n ω) atTop (nhds (f ω)) :=
    hf_int.tendsto_ae_condExp hf_iSup
  have hq_tendsto_Q : ∀ q : ℚ, ∀ᵐ ω ∂Q,
      Tendsto (fun n ↦
        (Q[fun η ↦ |f η - (q : ℝ)| | ProbabilityTheory.prefixFiltration Bool n]) ω)
        atTop (nhds |f ω - (q : ℝ)|) := by
    intro q
    have hfq_int : Integrable (fun η ↦ |f η - (q : ℝ)|) Q :=
      (hf_int.sub (integrable_const (q : ℝ))).abs
    have hfq_iSup :
        StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration Bool n]
          (fun η ↦ |f η - (q : ℝ)|) := by
      rw [ProbabilityTheory.iSup_prefixFiltration_eq_pi Bool]
      have hsub : StronglyMeasurable (fun η ↦ f η - (q : ℝ)) :=
        hf_meas.sub stronglyMeasurable_const
      simpa only [Real.norm_eq_abs] using hsub.norm
    exact hfq_int.tendsto_ae_condExp hfq_iSup
  have hfn_tendsto_P : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop (nhds (f ω)) :=
    hPQ.ae_le hfn_tendsto_Q
  have hq_tendsto_P : ∀ᵐ ω ∂P, ∀ q : ℚ,
      Tendsto (fun n ↦
        (Q[fun η ↦ |f η - (q : ℝ)| | ProbabilityTheory.prefixFiltration Bool n]) ω)
        atTop (nhds |f ω - (q : ℝ)|) :=
    hPQ.ae_le (ae_all_iff.mpr hq_tendsto_Q)
  have hf_pos_P : ∀ᵐ ω ∂P, 0 < f ω := by
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with ω h0 htop
    exact ENNReal.toReal_pos_iff.mpr ⟨h0, htop⟩
  filter_upwards [hfn_tendsto_P, hq_tendsto_P, hf_pos_P] with ω hfn_ω hq_ω hf_ω
  have hR_tendsto : Tendsto (fun n ↦ R n ω) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq_gt, hq_lt⟩ :=
      exists_rat_btwn (sub_lt_self (f ω) (by positivity : (0 : ℝ) < ε / 4))
    have hfq_lt : |f ω - (q : ℝ)| < ε / 4 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hsum_tendsto :
        Tendsto (fun n ↦
          (Q[fun η ↦ |f η - (q : ℝ)| | ProbabilityTheory.prefixFiltration Bool n]) ω +
            |(q : ℝ) - f ω| + |f ω - fn n ω|)
          atTop (nhds (|f ω - (q : ℝ)| + |(q : ℝ) - f ω| + |f ω - f ω|)) := by
      refine ((hq_ω q).add tendsto_const_nhds).add ?_
      exact Tendsto.abs ((tendsto_const_nhds (x := f ω)).sub hfn_ω)
    have hlim_lt : |f ω - (q : ℝ)| + |(q : ℝ) - f ω| + |f ω - f ω| < ε := by
      rw [abs_sub_comm (q : ℝ) (f ω), sub_self, abs_zero, add_zero]
      linarith
    obtain ⟨N, hN⟩ := (eventually_atTop.mp (hsum_tendsto.eventually (eventually_lt_nhds hlim_lt)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hq_pos : 0 < Q.real (evidenceCylinder n ω) := hQ.evidenceCylinder_real_pos n ω
    have hR_nonneg : 0 ≤ R n ω := by
      refine div_nonneg ?_ hq_pos.le
      exact setIntegral_nonneg (measurableSet_evidenceCylinder n ω) fun _ _ ↦ abs_nonneg _
    have hfq_int : Integrable (fun η ↦ |f η - (q : ℝ)|) Q :=
      (hf_int.sub (integrable_const (q : ℝ))).abs
    have htri_int : ∫ η in evidenceCylinder n ω, |f η - fn n ω| ∂Q ≤
        (∫ η in evidenceCylinder n ω, |f η - (q : ℝ)| ∂Q) +
          Q.real (evidenceCylinder n ω) * (|(q : ℝ) - f ω| + |f ω - fn n ω|) := by
      have hpt : ∀ η, |f η - fn n ω| ≤
          |f η - (q : ℝ)| + (|(q : ℝ) - f ω| + |f ω - fn n ω|) := fun η ↦ by
        linarith [abs_sub_le (f η) (q : ℝ) (fn n ω), abs_sub_le (q : ℝ) (f ω) (fn n ω)]
      have hint_lhs : IntegrableOn (fun η ↦ |f η - fn n ω|) (evidenceCylinder n ω) Q :=
        (hf_int.sub (integrable_const (fn n ω))).abs.integrableOn
      have hint_rhs : IntegrableOn
          (fun η ↦ |f η - (q : ℝ)| + (|(q : ℝ) - f ω| + |f ω - fn n ω|))
          (evidenceCylinder n ω) Q :=
        (hfq_int.add (integrable_const _)).integrableOn
      calc ∫ η in evidenceCylinder n ω, |f η - fn n ω| ∂Q
          ≤ ∫ η in evidenceCylinder n ω,
              (|f η - (q : ℝ)| + (|(q : ℝ) - f ω| + |f ω - fn n ω|)) ∂Q :=
            setIntegral_mono_on hint_lhs hint_rhs (measurableSet_evidenceCylinder n ω)
              fun η _ ↦ hpt η
        _ = (∫ η in evidenceCylinder n ω, |f η - (q : ℝ)| ∂Q) +
              Q.real (evidenceCylinder n ω) * (|(q : ℝ) - f ω| + |f ω - fn n ω|) := by
            rw [integral_add hfq_int.integrableOn (integrableOn_const (hs := measure_ne_top Q _)),
              setIntegral_const, smul_eq_mul]
    have hR_le : R n ω ≤
        (Q[fun η ↦ |f η - (q : ℝ)| | ProbabilityTheory.prefixFiltration Bool n]) ω +
          |(q : ℝ) - f ω| + |f ω - fn n ω| := by
      dsimp only [R]
      rw [condExp_prefixFiltration_eq_setIntegral_div hQ hfq_int n ω, div_le_iff₀ hq_pos]
      calc ∫ η in evidenceCylinder n ω, |f η - fn n ω| ∂Q
          ≤ (∫ η in evidenceCylinder n ω, |f η - (q : ℝ)| ∂Q) +
              Q.real (evidenceCylinder n ω) * (|(q : ℝ) - f ω| + |f ω - fn n ω|) := htri_int
        _ = ((∫ η in evidenceCylinder n ω, |f η - (q : ℝ)| ∂Q) /
              Q.real (evidenceCylinder n ω) + |(q : ℝ) - f ω| + |f ω - fn n ω|) *
              Q.real (evidenceCylinder n ω) := by
            field_simp [hq_pos.ne']
            ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hR_nonneg]
    exact hR_le.trans_lt (hN n hn)
  have hdiv_tendsto : Tendsto (fun n ↦ R n ω / fn n ω) atTop (nhds 0) := by
    have h := Tendsto.div hR_tendsto hfn_ω hf_ω.ne'
    rwa [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_tendsto
    (fun n ↦ totalVariationDist_nonneg _ _) (fun n ↦ htv_bound n ω)

/-- **Mutual merging of opinions**: if `P` and `Q` are open-minded probability measures on
`ℕ → Bool` that are mutually absolutely continuous (`P ≪ Q` and `Q ≪ P`), then the total
variational distance between `condEvidenceMeasure P n ω` and `condEvidenceMeasure Q n ω`
converges to `0` both `P`-almost surely and `Q`-almost surely. -/
theorem blackwell_dubin_merging_mutual {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsOpenMindedMeasure P) (hQ : IsOpenMindedMeasure Q)
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    (∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω ∂Q, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
      Filter.atTop (nhds 0)) := by
  refine ⟨blackwell_dubin_merging hP hQ hPQ, ?_⟩
  filter_upwards [blackwell_dubin_merging hQ hP hQP] with ω hω
  simpa only [totalVariationDist_comm] using hω

private lemma tendsto_tvDist_dirac_condEvidenceMeasure_of_atom {P : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] {ω : ℕ → Bool} (hPω : 0 < P {ω}) :
    Tendsto (fun n ↦ MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure P n ω))
      atTop (nhds 0) := by
  have hPω_real : 0 < P.real {ω} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hPω, measure_lt_top P {ω}⟩
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (condEvidenceMeasure P n ω) := by
    intro n
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    exact (hPω.trans_le (measure_mono (Set.singleton_subset_iff.mpr
      (self_mem_evidenceCylinder n ω)))).ne'
  have h_eq : ∀ n : ℕ,
      MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure P n ω) =
        2 * (1 - P.real {ω} / P.real (evidenceCylinder n ω)) := by
    intro n
    have := hprob n
    rw [MeasureTheory.tvDist_dirac_left ω, condEvidenceMeasure_real_apply,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (self_mem_evidenceCylinder n ω))]
  simp_rw [h_eq]
  have hcyl : Tendsto (fun n : ℕ ↦ P.real (evidenceCylinder n ω)) atTop (nhds (P.real {ω})) :=
    tendsto_measureReal_wordCylinder_prefixList P ω
  have hdiv : Tendsto (fun n : ℕ ↦ P.real {ω} / P.real (evidenceCylinder n ω)) atTop (nhds 1) := by
    have h := Tendsto.div (tendsto_const_nhds (x := P.real {ω})) hcyl hPω_real.ne'
    rwa [div_self hPω_real.ne'] at h
  have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul 2
  simpa only [sub_self, mul_zero] using hmul

/-- At any sequence `ω : ℕ → Bool` that is a joint atom of two probability measures `P` and `Q`
(`0 < P {ω}` and `0 < Q {ω}`), the posterior total variational distance converges deterministically
to `0` as `n → ∞`. -/
theorem tendsto_totalVariationDist_condEvidenceMeasure_of_atom {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ω : ℕ → Bool}
    (hPω : 0 < P {ω}) (hQω : 0 < Q {ω}) :
    Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
      Filter.atTop (nhds 0) := by
  have hP_prob : ∀ n : ℕ, IsProbabilityMeasure (condEvidenceMeasure P n ω) := fun n ↦
    ProbabilityTheory.cond_isProbabilityMeasure
      (hPω.trans_le (measure_mono (Set.singleton_subset_iff.mpr
        (self_mem_evidenceCylinder n ω)))).ne'
  have hQ_prob : ∀ n : ℕ, IsProbabilityMeasure (condEvidenceMeasure Q n ω) := fun n ↦
    ProbabilityTheory.cond_isProbabilityMeasure
      (hQω.trans_le (measure_mono (Set.singleton_subset_iff.mpr
        (self_mem_evidenceCylinder n ω)))).ne'
  have hsum : Tendsto
      (fun n ↦ (1 / 2 : ℝ) *
        (MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure P n ω) +
          MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure Q n ω)))
      atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_tvDist_dirac_condEvidenceMeasure_of_atom hPω).add
        (tendsto_tvDist_dirac_condEvidenceMeasure_of_atom hQω)).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n ↦ totalVariationDist_nonneg _ _) (fun n ↦ ?_)
  have := hP_prob n
  have := hQ_prob n
  rw [totalVariationDist_eq_half_tvDist]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc MeasureTheory.tvDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω)
      ≤ MeasureTheory.tvDist (condEvidenceMeasure P n ω) (Measure.dirac ω) +
          MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure Q n ω) :=
        MeasureTheory.tvDist_triangle _ (Measure.dirac ω) _
    _ = MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure P n ω) +
          MeasureTheory.tvDist (Measure.dirac ω) (condEvidenceMeasure Q n ω) := by
        rw [MeasureTheory.tvDist_comm]

end MergingOfOpinions

/-! ### 6. Measurability and Nielsen–Stewart Polarization -/

section Polarization

/-- For each `n : ℕ`, `ω ↦ totalVariationDist (condEvidenceMeasure P n ω)
(condEvidenceMeasure Q n ω)` is measurable on `ℕ → Bool` (since it factors through
`ProbabilityTheory.prefixList n ω`). -/
@[fun_prop]
theorem measurable_totalVariationDist_condEvidenceMeasure
    (P Q : Measure (ℕ → Bool)) (n : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦
      totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω)) := by
  let g : List Bool → ℝ := fun w ↦
    totalVariationDist (P[|ProbabilityTheory.wordCylinder w])
      (Q[|ProbabilityTheory.wordCylinder w])
  have hsm : StronglyMeasurable[ProbabilityTheory.prefixFiltration Bool n]
      (fun ω : ℕ → Bool ↦ g (ProbabilityTheory.prefixList n ω)) :=
    ProbabilityTheory.stronglyMeasurable_comp_prefixList n g
  exact hsm.measurable.mono ((ProbabilityTheory.prefixFiltration Bool).le n) le_rfl

/-- For every target `r : ℝ`, the set of sequences `ω : ℕ → Bool` along which the posterior
total variational distance converges to `r` is measurable. -/
@[measurability]
theorem measurableSet_tendsto_totalVariationDist_condEvidenceMeasure
    (P Q : Measure (ℕ → Bool)) (r : ℝ) :
    MeasurableSet {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
        Filter.atTop (nhds r)} :=
  measurableSet_tendsto (nhds r) (measurable_totalVariationDist_condEvidenceMeasure P Q)

/-- **Nielsen–Stewart polarization theorem**: if `P` and `Q` are open-minded probability measures
on `ℕ → Bool` with `¬ (P ≪ Q)`, then `P` assigns strictly positive probability to the event that the
posterior total variational distance converges to `1`. -/
theorem nielsen_stewart_polarization {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsOpenMindedMeasure P) (hQ : IsOpenMindedMeasure Q) (hnot : ¬ (P ≪ Q)) :
    0 < P {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
        Filter.atTop (nhds 1)} := by
  let Ps : Measure (ℕ → Bool) := P.singularPart Q
  have hPs_ne : Ps ≠ 0 := fun h0 ↦ hnot ((Measure.singularPart_eq_zero P Q).mp h0)
  have hPs_pos : 0 < Ps Set.univ := Measure.measure_univ_pos.mpr hPs_ne
  have hsing : Ps ⟂ₘ Q := P.mutuallySingular_singularPart Q
  let N : Set (ℕ → Bool) := hsing.nullSet
  let S : Set (ℕ → Bool) := Nᶜ
  have hN : MeasurableSet N := hsing.measurableSet_nullSet
  have hS : MeasurableSet S := hN.compl
  have hPs_N : Ps N = 0 := by
    have := hsing.restrict_nullSet
    simp [N]
  have hQ_S : Q S = 0 := by
    have := hsing.restrict_compl_nullSet
    simp [N, S]
  let g : (ℕ → Bool) → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).indicator hS
  have hg_iSup : StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration Bool n] g := by
    rw [ProbabilityTheory.iSup_prefixFiltration_eq_pi Bool]
    exact (stronglyMeasurable_const.indicator hS)
  have hg_tendsto_P : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (P[g | ProbabilityTheory.prefixFiltration Bool n]) ω) atTop (nhds (g ω)) :=
    hg_int.tendsto_ae_condExp hg_iSup
  have hPs_le_P : Ps ≤ P := Measure.singularPart_le P Q
  have hg_tendsto_Ps : ∀ᵐ ω ∂Ps,
      Tendsto (fun n ↦ (P[g | ProbabilityTheory.prefixFiltration Bool n]) ω) atTop (nhds 1) := by
    have hPs_mem_S : ∀ᵐ ω ∂Ps, ω ∈ S := by
      rw [ae_iff]
      simpa [S] using hPs_N
    filter_upwards [hPs_le_P.absolutelyContinuous.ae_le hg_tendsto_P, hPs_mem_S] with ω hω hωS
    simpa only [g, Set.indicator_of_mem hωS] using hω
  let Pol : Set (ℕ → Bool) := {ω : ℕ → Bool |
    Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
      Filter.atTop (nhds 1)}
  have hPol_ae : ∀ᵐ ω ∂Ps, ω ∈ Pol := by
    filter_upwards [hg_tendsto_Ps] with ω hω
    have hP_S : ∀ n : ℕ, (condEvidenceMeasure P n ω).real S =
        (P[g | ProbabilityTheory.prefixFiltration Bool n]) ω := fun n ↦
      condEvidenceMeasure_real_eq_condExp_indicator hP hS n ω
    have hQ_S_cond : ∀ n : ℕ, (condEvidenceMeasure Q n ω).real S = 0 := by
      intro n
      rw [condEvidenceMeasure_real_apply]
      have h0 : Q.real (evidenceCylinder n ω ∩ S) = 0 := by
        rw [measureReal_def, measure_mono_null Set.inter_subset_right hQ_S, ENNReal.toReal_zero]
      rw [h0, zero_div]
    have hle_tv : ∀ n : ℕ,
        (condEvidenceMeasure P n ω).real S ≤
          totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω) := by
      intro n
      have := isProbabilityMeasure_condEvidenceMeasure hP n ω
      have := isProbabilityMeasure_condEvidenceMeasure hQ n ω
      have hdiff : (condEvidenceMeasure P n ω).real S =
          |(condEvidenceMeasure P n ω).real S - (condEvidenceMeasure Q n ω).real S| := by
        rw [hQ_S_cond n, sub_zero, abs_of_nonneg measureReal_nonneg]
      rw [hdiff]
      exact abs_measureReal_sub_le_totalVariationDist _ _ hS
    have htv_le_one : ∀ n : ℕ,
        totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω) ≤ 1 := by
      intro n
      have := isProbabilityMeasure_condEvidenceMeasure hP n ω
      have := isProbabilityMeasure_condEvidenceMeasure hQ n ω
      exact totalVariationDist_le_one _ _ (condEvidenceMeasure_univ_le_one Q n ω)
    have hP_S_tendsto :
        Tendsto (fun n ↦ (condEvidenceMeasure P n ω).real S) atTop (nhds 1) := by
      simpa only [hP_S] using hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hP_S_tendsto tendsto_const_nhds
      hle_tv htv_le_one
  have hPol_meas : MeasurableSet Pol :=
    measurableSet_tendsto_totalVariationDist_condEvidenceMeasure P Q 1
  have hPs_Pol : Ps Pol = Ps Set.univ := by
    have hcompl : Ps Polᶜ = 0 := mem_ae_iff.mp hPol_ae
    have hadd := measure_add_measure_compl (μ := Ps) hPol_meas
    rw [hcompl, add_zero] at hadd
    exact hadd
  exact hPs_pos.trans_le (hPs_Pol ▸ hPs_le_P Pol)

/-- Real-valued probability version of `nielsen_stewart_polarization`: when `P` and `Q` are
open-minded and `¬ (P ≪ Q)`, `P.real` assigns strictly positive probability to polarization toward
`1`. -/
theorem nielsen_stewart_polarization_real {P Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsOpenMindedMeasure P) (hQ : IsOpenMindedMeasure Q) (hnot : ¬ (P ≪ Q)) :
    0 < P.real {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω) (condEvidenceMeasure Q n ω))
        Filter.atTop (nhds 1)} := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨nielsen_stewart_polarization hP hQ hnot, measure_lt_top P _⟩

end Polarization

/-! ### 7. Concrete Cantor-Space Benchmark Witnesses -/

section BenchmarkExamples

/-- `Computability.fairCoinMeasure` is an open-minded probability measure on `ℕ → Bool`. -/
theorem isOpenMindedMeasure_fairCoinMeasure :
    IsOpenMindedMeasure Computability.fairCoinMeasure := by
  rw [← toMeasure_fairCoinPreMeasure, isOpenMindedMeasure_toMeasure_iff]
  exact isOpenMinded_fairCoinPreMeasure

/-- No point-mass measure `Measure.dirac ω` on `ℕ → Bool` is open-minded. -/
theorem not_isOpenMindedMeasure_dirac (ω : ℕ → Bool) :
    ¬ IsOpenMindedMeasure (Measure.dirac ω) := by
  rw [← toMeasure_diracPreMeasure ω, isOpenMindedMeasure_toMeasure_iff]
  exact not_isOpenMinded_diracPreMeasure ω

/-- Every point mass `Measure.dirac ω` is at maximum total variational distance `1` from
`Computability.fairCoinMeasure`. -/
theorem totalVariationDist_dirac_fairCoinMeasure (ω : ℕ → Bool) :
    totalVariationDist (Measure.dirac ω) Computability.fairCoinMeasure = 1 := by
  rw [totalVariationDist_eq_half_tvDist, MeasureTheory.tvDist_dirac_left ω]
  have h0 : Computability.fairCoinMeasure.real {ω} = 0 := by
    simp [measureReal_def, Computability.fairCoinMeasure_singleton]
  rw [h0]
  norm_num

end BenchmarkExamples

end Papers.arxiv_2206_06473
