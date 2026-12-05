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

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Probability.TreeMeasure


/-!
# Cylinders, Pre-Measures, and Carathéodory Extension on Cantor Space

This module formalizes the foundational cylinder, pre-measure, Carathéodory extension,
open-mindedness, and computability notions on binary Cantor space `ℕ → Bool` from
Sven Neth, *"A Dilemma for Solomonoff Prediction"* (`arXiv:2206.06473v1`):

- **Binary cylinders and sequence prefixes**: bridges `ProbabilityTheory.wordCylinder` and
  `ProbabilityTheory.prefixList` (`PaperLib.Probability.TreeMeasure`) with
  `PiNat.wordCylinder` (`TauCeti.Topology.Instances.CantorSpace`) and `Computability.prefixWord`
  (`PaperLib.Computability.ComputableAnalysis.WordMachine`), including the concatenation
  characterization $\Gamma_x = \{x\omega : \omega \in \mathcal{B}^\infty\}$ and singleton
  cylinder-shrinking continuity.
- **Pre-measures and Carathéodory extension**: defines `IsPreMeasure` on binary words
  `List Bool → ℝ` ($p(\varepsilon) = 1$, $p(x) \ge 0$, $p(x) = p(x0) + p(x1)$) and constructs
  the unique extending probability measure `IsPreMeasure.toMeasure` on `ℕ → Bool` via
  `ProbabilityTheory.treePathMeasure`.
- **Open-mindedness and computability**: defines `IsOpenMinded` ($p(x) > 0$ for all $x$) and
  `IsComputablePreMeasure` (effective rational approximation within $1/k$ for $k > 0$),
  together with concrete instances for the fair-coin measure, deterministic point masses, and
  convex mixtures.

## Main declarations

- `Papers.arxiv_2206_06473.wordCylinder_eq_range_prependWord`,
  `Papers.arxiv_2206_06473.mem_wordCylinder_iff_exists_prependWord`,
  `Papers.arxiv_2206_06473.cylinderFamily`,
  `Papers.arxiv_2206_06473.measurableSpace_eq_generateFrom_wordCylinder`,
  `Papers.arxiv_2206_06473.iInter_wordCylinder_prefixList`,
  `Papers.arxiv_2206_06473.tendsto_measureReal_wordCylinder_prefixList`:
  cylinder characterizations, $\sigma$-algebra generation, and singleton cylinder-limit continuity.
- `Papers.arxiv_2206_06473.IsPreMeasure`, `Papers.arxiv_2206_06473.IsPreMeasure.mem_Icc`,
  `Papers.arxiv_2206_06473.IsPreMeasure.toMeasure`,
  `Papers.arxiv_2206_06473.IsPreMeasure.toMeasure_wordCylinder`,
  `Papers.arxiv_2206_06473.IsPreMeasure.toMeasure_real_wordCylinder`,
  `Papers.arxiv_2206_06473.IsPreMeasure.existsUnique_measure`,
  `Papers.arxiv_2206_06473.isPreMeasure_measureReal`:
  cylinder pre-measures and unique Carathéodory extension to probability measures on `ℕ → Bool`.
- `Papers.arxiv_2206_06473.IsOpenMinded`, `Papers.arxiv_2206_06473.IsComputableWordFn`,
  `Papers.arxiv_2206_06473.IsComputablePreMeasure`,
  `Papers.arxiv_2206_06473.fairCoinPreMeasure`, `Papers.arxiv_2206_06473.diracPreMeasure`,
  `Papers.arxiv_2206_06473.convexPreMeasure`:
  open-mindedness, computable word functions and pre-measures, and canonical benchmark examples.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 2, Definition 1 (`solomonoff-dilemma-final.tex:75-77`): cylinder sets
    `ProbabilityTheory.wordCylinder` and `wordCylinder_eq_range_prependWord`.
  - Section 2, Definition 2 (`solomonoff-dilemma-final.tex:81-87`) & Carathéodory extension
    (`solomonoff-dilemma-final.tex:88`): `IsPreMeasure`, `IsPreMeasure.toMeasure`,
    `IsPreMeasure.existsUnique_measure`.
  - Section 3, Definition 6 (`solomonoff-dilemma-final.tex:183-185`): open-minded pre-measures
    `IsOpenMinded`.
  - Section 4, Definition 8 (`solomonoff-dilemma-final.tex:221-226`): computable pre-measures
    `IsComputablePreMeasure`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_06473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Binary Cylinders and Prefix Continuity -/

section Cylinders

/-- `ProbabilityTheory.wordCylinder x` coincides with `PiNat.wordCylinder x` on `ℕ → Bool`. -/
theorem wordCylinder_eq_piNat (x : List Bool) :
    ProbabilityTheory.wordCylinder x = PiNat.wordCylinder x := by
  ext ω
  rw [ProbabilityTheory.mem_wordCylinder_iff_forall, PiNat.mem_wordCylinder_iff]

/-- `ProbabilityTheory.prefixList n ω` coincides with `Computability.prefixWord ω n`. -/
theorem prefixList_eq_prefixWord (n : ℕ) (ω : ℕ → Bool) :
    ProbabilityTheory.prefixList n ω = Computability.prefixWord ω n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [ProbabilityTheory.getElem_prefixList ω hi₁, Computability.getElem_prefixWord ω n i hi₂]

/-- Every cylinder `Γ_x` is the range of prepending `x` to infinite binary sequences:
$\Gamma_x = \{x\omega : \omega \in \mathcal{B}^\infty\}$. -/
theorem wordCylinder_eq_range_prependWord (x : List Bool) :
    ProbabilityTheory.wordCylinder x = Set.range (PiNat.prependWord x) := by
  ext ω
  rw [wordCylinder_eq_piNat]
  constructor
  · intro hω
    refine ⟨fun k ↦ ω (x.length + k), ?_⟩
    ext i
    by_cases hi : i < x.length
    · rw [PiNat.prependWord_apply_of_lt hi, PiNat.mem_wordCylinder_iff.mp hω i hi]
    · have hle : x.length ≤ i := Nat.not_lt.mp hi
      rw [PiNat.prependWord_apply_of_le hle, Nat.add_sub_of_le hle]
  · rintro ⟨η, rfl⟩
    exact PiNat.prependWord_mem_wordCylinder x η

/-- Membership in `ProbabilityTheory.wordCylinder x` holds if and only if the sequence equals
`PiNat.prependWord x η` for some `η : ℕ → Bool`. -/
theorem mem_wordCylinder_iff_exists_prependWord {x : List Bool} {ω : ℕ → Bool} :
    ω ∈ ProbabilityTheory.wordCylinder x ↔ ∃ η : ℕ → Bool, ω = PiNat.prependWord x η := by
  rw [wordCylinder_eq_range_prependWord, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- A binary word `x` is a prefix of `y` if and only if `wordCylinder y ⊆ wordCylinder x`. -/
theorem wordCylinder_subset_iff_isPrefix {x y : List Bool} :
    ProbabilityTheory.wordCylinder y ⊆ ProbabilityTheory.wordCylinder x ↔ x <+: y := by
  rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat, PiNat.wordCylinder_subset_wordCylinder_iff]

/-- The intersection of the cylinders around all finite prefixes of `ω` is the singleton `{ω}`. -/
theorem iInter_wordCylinder_prefixList (ω : ℕ → Bool) :
    (⋂ n : ℕ, ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω)) = {ω} := by
  ext η
  simp only [mem_iInter, ProbabilityTheory.mem_wordCylinder_iff, length_prefixList,
    mem_singleton_iff]
  constructor
  · intro h
    ext k
    have hlt : k < (ProbabilityTheory.prefixList (k + 1) η).length := by simp
    have hlt' : k < (ProbabilityTheory.prefixList (k + 1) ω).length := by simp
    have hget := congrArg (fun l : List Bool ↦ l[k]?) (h (k + 1))
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt',
      Option.some.injEq, getElem_prefixList, getElem_prefixList] at hget
    exact hget
  · rintro rfl n
    rfl

/-- Antitonicity of the shrinking cylinder sequence `n ↦ wordCylinder (prefixList n ω)`. -/
theorem antitone_wordCylinder_prefixList (ω : ℕ → Bool) :
    Antitone (fun n : ℕ ↦ ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω)) := by
  intro m n hmn
  rw [wordCylinder_subset_iff_isPrefix, prefixList_eq_prefixWord, prefixList_eq_prefixWord]
  exact Computability.prefixWord_isPrefix_iff.mpr hmn

/-- For any finite measure `μ` on `ℕ → Bool`, the cylinder masses along `prefixList n ω` converge
to `μ {ω}` in `ℝ≥0∞`. -/
theorem tendsto_measure_wordCylinder_prefixList (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ]
    (ω : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦ μ (ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω)))
      atTop (nhds (μ {ω})) := by
  rw [← iInter_wordCylinder_prefixList ω]
  exact tendsto_measure_iInter_atTop
    (fun n ↦ (ProbabilityTheory.measurableSet_wordCylinder _).nullMeasurableSet)
    (antitone_wordCylinder_prefixList ω)
    ⟨0, measure_ne_top μ _⟩

/-- For any finite measure `μ` on `ℕ → Bool`, the real cylinder masses along `prefixList n ω`
converge to `μ.real {ω}`. -/
theorem tendsto_measureReal_wordCylinder_prefixList (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ]
    (ω : ℕ → Bool) :
    Tendsto
      (fun n : ℕ ↦ μ.real (ProbabilityTheory.wordCylinder (ProbabilityTheory.prefixList n ω)))
      atTop (nhds (μ.real {ω})) := by
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ {ω})).tendsto.comp
    (tendsto_measure_wordCylinder_prefixList μ ω)
  simpa [Function.comp_def, measureReal_def] using ht

/-- The family $\mathfrak{C} = \{\Gamma_x : x \in \mathcal{B}^*\}$ of all binary cylinders. -/
@[expose] def cylinderFamily : Set (Set (ℕ → Bool)) :=
  Set.range ProbabilityTheory.wordCylinder

/-- Definitional unfolding of `cylinderFamily`. -/
theorem cylinderFamily_def :
    cylinderFamily = Set.range ProbabilityTheory.wordCylinder := rfl

/-- The product $\sigma$-algebra $\mathfrak{F}$ on `ℕ → Bool` is generated by `cylinderFamily`. -/
theorem measurableSpace_eq_generateFrom_wordCylinder :
    (inferInstance : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom cylinderFamily := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [← ProbabilityTheory.iSup_prefixFiltration_eq_pi Bool]
    refine iSup_le fun n s hs ↦ ?_
    obtain ⟨F, rfl⟩ := ProbabilityTheory.measurableSet_prefixFiltration_eq_biUnion hs
    exact MeasurableSet.biUnion (Finset.countable_toSet F) fun w _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨w.1, rfl⟩
  · rintro _ ⟨w, rfl⟩
    exact ProbabilityTheory.measurableSet_wordCylinder w

end Cylinders

/-! ### 2. Pre-Measures and Carathéodory Extension -/

section PreMeasure

/-- A binary cylinder **pre-measure** $p : \mathcal{B}^* \to [0, 1]$ assigning $p(\varepsilon) = 1$,
nonnegative values $p(x) \ge 0$, and satisfying finite additivity $p(x) = p(x0) + p(x1)$. -/
@[expose] def IsPreMeasure (p : List Bool → ℝ) : Prop :=
  (∀ x : List Bool, 0 ≤ p x) ∧ p [] = 1 ∧
    ∀ x : List Bool, p x = p (x ++ [false]) + p (x ++ [true])

/-- Definitional unfolding of `IsPreMeasure`. -/
theorem isPreMeasure_def (p : List Bool → ℝ) :
    IsPreMeasure p = ((∀ x : List Bool, 0 ≤ p x) ∧ p [] = 1 ∧
      ∀ x : List Bool, p x = p (x ++ [false]) + p (x ++ [true])) := rfl

/-- Logical equivalence unfolding `IsPreMeasure`. -/
@[simp, grind =]
theorem isPreMeasure_iff {p : List Bool → ℝ} :
    IsPreMeasure p ↔ (∀ x : List Bool, 0 ≤ p x) ∧ p [] = 1 ∧
      ∀ x : List Bool, p x = p (x ++ [false]) + p (x ++ [true]) := Iff.rfl

theorem IsPreMeasure.nonneg {p : List Bool → ℝ} (hp : IsPreMeasure p) (x : List Bool) :
    0 ≤ p x := hp.1 x

theorem IsPreMeasure.nil {p : List Bool → ℝ} (hp : IsPreMeasure p) :
    p [] = 1 := hp.2.1

theorem IsPreMeasure.add_children {p : List Bool → ℝ} (hp : IsPreMeasure p) (x : List Bool) :
    p x = p (x ++ [false]) + p (x ++ [true]) := hp.2.2 x

/-- Extending a word by one bit cannot increase the value of a pre-measure. -/
theorem IsPreMeasure.append_singleton_le {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (x : List Bool) (b : Bool) : p (x ++ [b]) ≤ p x := by
  rw [hp.add_children x]
  cases b
  · linarith [hp.nonneg (x ++ [true])]
  · linarith [hp.nonneg (x ++ [false])]

/-- Every pre-measure takes values in `[0, 1]`. -/
theorem IsPreMeasure.le_one {p : List Bool → ℝ} (hp : IsPreMeasure p) (x : List Bool) :
    p x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => exact hp.nil.le
  | append_singleton xs b ih => exact (hp.append_singleton_le xs b).trans ih

/-- Every pre-measure maps binary words into `[0, 1]`. -/
theorem IsPreMeasure.mem_Icc {p : List Bool → ℝ} (hp : IsPreMeasure p) (x : List Bool) :
    p x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg x, hp.le_one x⟩

/-- Every pre-measure is antitone with respect to the prefix order `<+:`. -/
theorem IsPreMeasure.antitone_of_prefix {p : List Bool → ℝ} (hp : IsPreMeasure p)
    {x y : List Bool} (hxy : x <+: y) : p y ≤ p x := by
  rcases hxy with ⟨zs, rfl⟩
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton zs b ih =>
    rw [← List.append_assoc]
    exact (hp.append_singleton_le (x ++ zs) b).trans ih

/-- The cylinder masses of any probability measure on `ℕ → Bool` form a pre-measure. -/
theorem isPreMeasure_measureReal (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    IsPreMeasure (fun x : List Bool ↦ μ.real (ProbabilityTheory.wordCylinder x)) := by
  refine ⟨fun _ ↦ measureReal_nonneg, ?_, fun x ↦ ?_⟩
  · simp [measureReal_def]
  · dsimp only
    have hunion : ProbabilityTheory.wordCylinder x =
        ProbabilityTheory.wordCylinder (x ++ [false]) ∪
          ProbabilityTheory.wordCylinder (x ++ [true]) := by
      rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat, wordCylinder_eq_piNat]
      exact Computability.wordCylinder_eq_union_children x
    have hdisj : Disjoint (ProbabilityTheory.wordCylinder (x ++ [false]))
        (ProbabilityTheory.wordCylinder (x ++ [true])) := by
      rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat]
      exact Computability.disjoint_wordCylinder_children x
    rw [hunion, measureReal_union hdisj (ProbabilityTheory.measurableSet_wordCylinder _)]

private noncomputable def preMeasureTransition (p : List Bool → ℝ) (w : List Bool) (b : Bool) :
    ℝ :=
  if p w = 0 then (1 / 2 : ℝ) else p (w ++ [b]) / p w

private lemma preMeasureTransition_nonneg {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (w : List Bool) (b : Bool) : 0 ≤ preMeasureTransition p w b := by
  dsimp only [preMeasureTransition]
  split_ifs with hw
  · norm_num
  · exact div_nonneg (hp.nonneg _) (hp.nonneg _)

private lemma preMeasureTransition_sum {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (w : List Bool) : ∑ b : Bool, preMeasureTransition p w b = 1 := by
  rw [Fintype.sum_bool]
  dsimp only [preMeasureTransition]
  split_ifs with hw
  · norm_num
  · rw [← add_div, add_comm, ← hp.add_children w, div_self hw]

private lemma wordWeight_preMeasureTransition {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (w : List Bool) : ProbabilityTheory.wordWeight (preMeasureTransition p) w = p w := by
  induction w using List.reverseRecOn with
  | nil => rw [ProbabilityTheory.wordWeight_nil, hp.nil]
  | append_singleton xs b ih =>
    rw [ProbabilityTheory.wordWeight_append_singleton, ih]
    dsimp only [preMeasureTransition]
    split_ifs with hxs
    · rw [hxs, zero_mul]
      have h0 : p (xs ++ [false]) + p (xs ++ [true]) = 0 := (hp.add_children xs).symm.trans hxs
      cases b <;> linarith [hp.nonneg (xs ++ [false]), hp.nonneg (xs ++ [true])]
    · exact mul_div_cancel₀ _ hxs

/-- The unique probability measure on `ℕ → Bool` extending a pre-measure `p` via Carathéodory's
extension theorem (realized through `ProbabilityTheory.treePathMeasure`). -/
noncomputable def IsPreMeasure.toMeasure {p : List Bool → ℝ} (hp : IsPreMeasure p) :
    Measure (ℕ → Bool) :=
  ProbabilityTheory.treePathMeasure (preMeasureTransition p)
    (preMeasureTransition_nonneg hp) (preMeasureTransition_sum hp)

/-- `IsPreMeasure.toMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasure_toMeasure {p : List Bool → ℝ} (hp : IsPreMeasure p) :
    IsProbabilityMeasure hp.toMeasure := by
  rw [IsPreMeasure.toMeasure]
  infer_instance

/-- Exact `ℝ≥0∞`-valued measure of a word cylinder under `hp.toMeasure`. -/
@[simp]
theorem IsPreMeasure.toMeasure_wordCylinder {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (x : List Bool) :
    hp.toMeasure (ProbabilityTheory.wordCylinder x) = ENNReal.ofReal (p x) := by
  rw [IsPreMeasure.toMeasure, ProbabilityTheory.treePathMeasure_wordCylinder,
    wordWeight_preMeasureTransition hp]

/-- Exact real-valued measure of a word cylinder under `hp.toMeasure`. -/
@[simp]
theorem IsPreMeasure.toMeasure_real_wordCylinder {p : List Bool → ℝ} (hp : IsPreMeasure p)
    (x : List Bool) :
    hp.toMeasure.real (ProbabilityTheory.wordCylinder x) = p x := by
  rw [IsPreMeasure.toMeasure, ProbabilityTheory.treePathMeasure_real_wordCylinder,
    wordWeight_preMeasureTransition hp]

/-- Any measure on `ℕ → Bool` assigning `ENNReal.ofReal (p x)` to every word cylinder equals
`hp.toMeasure`. -/
theorem IsPreMeasure.eq_toMeasure_of_forall_wordCylinder {p : List Bool → ℝ} (hp : IsPreMeasure p)
    {μ : Measure (ℕ → Bool)}
    (hμ : ∀ x : List Bool, μ (ProbabilityTheory.wordCylinder x) = ENNReal.ofReal (p x)) :
    μ = hp.toMeasure := by
  rw [IsPreMeasure.toMeasure]
  refine ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder
    (preMeasureTransition_nonneg hp) (preMeasureTransition_sum hp) fun x ↦ ?_
  rw [hμ x, wordWeight_preMeasureTransition hp]

/-- Any finite measure on `ℕ → Bool` whose real cylinder masses equal `p x` equals
`hp.toMeasure`. -/
theorem IsPreMeasure.eq_toMeasure_of_forall_measureReal_wordCylinder {p : List Bool → ℝ}
    (hp : IsPreMeasure p) {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (hμ : ∀ x : List Bool, μ.real (ProbabilityTheory.wordCylinder x) = p x) :
    μ = hp.toMeasure := by
  refine hp.eq_toMeasure_of_forall_wordCylinder fun x ↦ ?_
  rw [← hμ x, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- **Carathéodory extension and uniqueness**: every binary cylinder pre-measure `p` determines a
unique probability measure `μ` on `ℕ → Bool` with `μ.real (wordCylinder x) = p x` for all `x`. -/
theorem IsPreMeasure.existsUnique_measure {p : List Bool → ℝ} (hp : IsPreMeasure p) :
    ∃! μ : Measure (ℕ → Bool),
      IsProbabilityMeasure μ ∧ ∀ x : List Bool, μ.real (ProbabilityTheory.wordCylinder x) = p x :=
  ⟨hp.toMeasure, ⟨inferInstance, hp.toMeasure_real_wordCylinder⟩,
    fun μ ⟨hprob, hμ⟩ ↦
      @IsPreMeasure.eq_toMeasure_of_forall_measureReal_wordCylinder p hp μ
        ⟨hprob.measure_univ ▸ ENNReal.one_lt_top⟩ hμ⟩

end PreMeasure

/-! ### 3. Open-Mindedness, Computable Pre-Measures, and Benchmark Examples -/

section OpenMindedAndComputable

/-- A pre-measure `p : List Bool → ℝ` is **open-minded** if it assigns strictly positive
probability `0 < p x` to every finite binary word `x`. -/
@[expose] def IsOpenMinded (p : List Bool → ℝ) : Prop :=
  ∀ x : List Bool, 0 < p x

/-- Definitional unfolding of `IsOpenMinded`. -/
theorem isOpenMinded_def (p : List Bool → ℝ) :
    IsOpenMinded p = ∀ x : List Bool, 0 < p x := rfl

/-- Logical equivalence unfolding `IsOpenMinded`. -/
@[simp, grind =]
theorem isOpenMinded_iff {p : List Bool → ℝ} :
    IsOpenMinded p ↔ ∀ x : List Bool, 0 < p x := Iff.rfl

/-- A real-valued word function `f : List Bool → ℝ` (such as a semimeasure or pre-measure) is
**computable** if there is a computable rational approximation `g : List Bool → ℕ → ℚ` such that
`|f x - g x k| < 1 / k` for all `x` and all `k > 0`. -/
@[expose] def IsComputableWordFn (f : List Bool → ℝ) : Prop :=
  ∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
    ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ)

/-- Definitional unfolding of `IsComputableWordFn`. -/
theorem isComputableWordFn_def (f : List Bool → ℝ) :
    IsComputableWordFn f =
      (∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ)) := rfl

/-- Logical equivalence unfolding `IsComputableWordFn`. -/
@[simp, grind =]
theorem isComputableWordFn_iff {f : List Bool → ℝ} :
    IsComputableWordFn f ↔
      ∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ) := Iff.rfl

/-- A pre-measure `p : List Bool → ℝ` is **computable** if there is a computable rational
approximation `g : List Bool → ℕ → ℚ` such that `|p x - g x k| < 1 / k` for all `x` and
all `k > 0`. -/
@[expose] def IsComputablePreMeasure (p : List Bool → ℝ) : Prop :=
  ∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
    ∀ (x : List Bool) (k : ℕ), 0 < k → |p x - (g x k : ℝ)| < 1 / (k : ℝ)

/-- Definitional unfolding of `IsComputablePreMeasure`. -/
theorem isComputablePreMeasure_def (p : List Bool → ℝ) :
    IsComputablePreMeasure p =
      (∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (k : ℕ), 0 < k → |p x - (g x k : ℝ)| < 1 / (k : ℝ)) := rfl

/-- Logical equivalence unfolding `IsComputablePreMeasure`. -/
@[simp, grind =]
theorem isComputablePreMeasure_iff {p : List Bool → ℝ} :
    IsComputablePreMeasure p ↔
      ∃ g : List Bool → ℕ → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (k : ℕ), 0 < k → |p x - (g x k : ℝ)| < 1 / (k : ℝ) := Iff.rfl

/-- `IsComputablePreMeasure` coincides with `IsComputableWordFn`. -/
theorem isComputablePreMeasure_iff_isComputableWordFn {p : List Bool → ℝ} :
    IsComputablePreMeasure p ↔ IsComputableWordFn p := Iff.rfl

/-- The fair-coin pre-measure $p(x) = 2^{-|x|}$ on binary words. -/
@[expose] noncomputable def fairCoinPreMeasure (x : List Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ x.length

/-- Definitional unfolding of `fairCoinPreMeasure`. -/
theorem fairCoinPreMeasure_def (x : List Bool) :
    fairCoinPreMeasure x = (2 : ℝ)⁻¹ ^ x.length := rfl

/-- `fairCoinPreMeasure` is a valid pre-measure. -/
theorem isPreMeasure_fairCoinPreMeasure : IsPreMeasure fairCoinPreMeasure := by
  refine ⟨fun x ↦ pow_nonneg (by norm_num) _, ?_, fun x ↦ ?_⟩
  · rw [fairCoinPreMeasure_def, List.length_nil, pow_zero]
  · simp only [fairCoinPreMeasure_def, List.length_append, List.length_singleton, pow_succ]
    ring

/-- `fairCoinPreMeasure` is open-minded. -/
theorem isOpenMinded_fairCoinPreMeasure : IsOpenMinded fairCoinPreMeasure := by
  intro x
  exact pow_pos (by norm_num) x.length

/-- `fairCoinPreMeasure` is a computable pre-measure (exact rational values
`(1 / 2) ^ x.length`). -/
theorem isComputablePreMeasure_fairCoinPreMeasure :
    IsComputablePreMeasure fairCoinPreMeasure := by
  let g : List Bool → ℕ → ℚ := fun x _ ↦ (1 / 2 : ℚ) ^ x.length
  have hg : Computable₂ g := by
    have hpow : Computable (fun n : ℕ ↦ (1 / 2 : ℚ) ^ n) :=
      Computability.computable_rat_pow.comp (Computable.const (1 / 2 : ℚ)) Computable.id
    exact (hpow.comp (Primrec.list_length.to_comp.comp Computable.fst)).to₂
  refine ⟨g, hg, fun x k hk ↦ ?_⟩
  have hcast : ((g x k : ℚ) : ℝ) = fairCoinPreMeasure x := by
    simp [g, fairCoinPreMeasure_def]
  rw [hcast, sub_self, abs_zero]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr hk)

/-- The Carathéodory extension of `fairCoinPreMeasure` equals `Computability.fairCoinMeasure`. -/
theorem toMeasure_fairCoinPreMeasure :
    isPreMeasure_fairCoinPreMeasure.toMeasure = Computability.fairCoinMeasure := by
  symm
  refine isPreMeasure_fairCoinPreMeasure.eq_toMeasure_of_forall_wordCylinder fun x ↦ ?_
  rw [wordCylinder_eq_piNat, Computability.fairCoinMeasure_wordCylinder, fairCoinPreMeasure_def,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

/-- The point-mass (Dirac) pre-measure concentrated on an infinite sequence `ω : ℕ → Bool`. -/
@[expose] def diracPreMeasure (ω : ℕ → Bool) (x : List Bool) : ℝ :=
  if ProbabilityTheory.prefixList x.length ω = x then 1 else 0

/-- Definitional unfolding of `diracPreMeasure`. -/
theorem diracPreMeasure_def (ω : ℕ → Bool) (x : List Bool) :
    diracPreMeasure ω x = if ProbabilityTheory.prefixList x.length ω = x then 1 else 0 := rfl

private lemma diracPreMeasure_eq_ite_mem (ω : ℕ → Bool) (x : List Bool)
    [Decidable (ω ∈ ProbabilityTheory.wordCylinder x)] :
    diracPreMeasure ω x = if ω ∈ ProbabilityTheory.wordCylinder x then 1 else 0 := by
  simp only [diracPreMeasure_def, ProbabilityTheory.mem_wordCylinder_iff]

/-- `diracPreMeasure ω` is a valid pre-measure for every `ω : ℕ → Bool`. -/
theorem isPreMeasure_diracPreMeasure (ω : ℕ → Bool) : IsPreMeasure (diracPreMeasure ω) := by
  classical
  refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · dsimp only [diracPreMeasure]; split_ifs <;> norm_num
  · rw [diracPreMeasure_def, List.length_nil, ProbabilityTheory.prefixList_zero]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · have hunion : ProbabilityTheory.wordCylinder x =
        ProbabilityTheory.wordCylinder (x ++ [false]) ∪
          ProbabilityTheory.wordCylinder (x ++ [true]) := by
      rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat, wordCylinder_eq_piNat]
      exact Computability.wordCylinder_eq_union_children x
    have hdisj : Disjoint (ProbabilityTheory.wordCylinder (x ++ [false]))
        (ProbabilityTheory.wordCylinder (x ++ [true])) := by
      rw [wordCylinder_eq_piNat, wordCylinder_eq_piNat]
      exact Computability.disjoint_wordCylinder_children x
    rw [diracPreMeasure_eq_ite_mem, diracPreMeasure_eq_ite_mem, diracPreMeasure_eq_ite_mem]
    by_cases h0 : ω ∈ ProbabilityTheory.wordCylinder (x ++ [false])
    · have h1 : ω ∉ ProbabilityTheory.wordCylinder (x ++ [true]) :=
        Set.disjoint_left.mp hdisj h0
      have hx : ω ∈ ProbabilityTheory.wordCylinder x := hunion ▸ Or.inl h0
      split_ifs
      norm_num
    · by_cases h1 : ω ∈ ProbabilityTheory.wordCylinder (x ++ [true])
      · have hx : ω ∈ ProbabilityTheory.wordCylinder x := hunion ▸ Or.inr h1
        split_ifs
        norm_num
      · have hx : ω ∉ ProbabilityTheory.wordCylinder x := by
          rw [hunion, mem_union]
          tauto
        split_ifs
        norm_num

/-- No Dirac pre-measure `diracPreMeasure ω` is open-minded (it rules out `[!ω 0]`). -/
theorem not_isOpenMinded_diracPreMeasure (ω : ℕ → Bool) : ¬ IsOpenMinded (diracPreMeasure ω) := by
  intro hopen
  have hpos := hopen [!ω 0]
  dsimp only [diracPreMeasure] at hpos
  split_ifs at hpos with hmem
  · have h0 := ProbabilityTheory.mem_wordCylinder_iff_forall.mp hmem 0 (by simp)
    rw [List.getElem_singleton] at h0
    cases h : ω 0 <;> rw [h] at h0 <;> contradiction
  · exact lt_irrefl 0 hpos

/-- For any computable sequence `ω : ℕ → Bool`, `diracPreMeasure ω` is a computable pre-measure. -/
theorem isComputablePreMeasure_diracPreMeasure {ω : ℕ → Bool} (hω : Computable ω) :
    IsComputablePreMeasure (diracPreMeasure ω) := by
  let g : List Bool → ℕ → ℚ := fun x _ ↦
    bif decide (Computability.prefixWord ω x.length = x) then 1 else 0
  have hdec : Computable (fun x : List Bool ↦ decide (Computability.prefixWord ω x.length = x)) :=
    Primrec.eq.decide.to_comp.comp
      ((Computability.computable_prefixWord hω).comp Primrec.list_length.to_comp) Computable.id
  have hg : Computable₂ g := by
    have hg1 : Computable (fun x : List Bool ↦
        bif decide (Computability.prefixWord ω x.length = x) then (1 : ℚ) else 0) :=
      Computable.cond hdec (Computable.const 1) (Computable.const 0)
    exact (hg1.comp Computable.fst).to₂
  refine ⟨g, hg, fun x k hk ↦ ?_⟩
  have hcast : ((g x k : ℚ) : ℝ) = diracPreMeasure ω x := by
    dsimp only [g, diracPreMeasure]
    rw [prefixList_eq_prefixWord]
    by_cases h : Computability.prefixWord ω x.length = x <;> simp [h]
  rw [hcast, sub_self, abs_zero]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr hk)

/-- The Carathéodory extension of `diracPreMeasure ω` equals `Measure.dirac ω`. -/
theorem toMeasure_diracPreMeasure (ω : ℕ → Bool) :
    (isPreMeasure_diracPreMeasure ω).toMeasure = Measure.dirac ω := by
  classical
  symm
  refine (isPreMeasure_diracPreMeasure ω).eq_toMeasure_of_forall_wordCylinder fun x ↦ ?_
  rw [Measure.dirac_apply' _ (ProbabilityTheory.measurableSet_wordCylinder x),
    diracPreMeasure_eq_ite_mem]
  dsimp only [indicator]
  split_ifs <;> simp

/-- Convex combination $\alpha p_1 + (1 - \alpha) p_2$ of two pre-measures. -/
@[expose] def convexPreMeasure (α : ℝ) (p₁ p₂ : List Bool → ℝ) (x : List Bool) : ℝ :=
  α * p₁ x + (1 - α) * p₂ x

/-- Definitional unfolding of `convexPreMeasure`. -/
theorem convexPreMeasure_def (α : ℝ) (p₁ p₂ : List Bool → ℝ) (x : List Bool) :
    convexPreMeasure α p₁ p₂ x = α * p₁ x + (1 - α) * p₂ x := rfl

/-- Any convex combination (`0 ≤ α ≤ 1`) of two pre-measures is a pre-measure. -/
theorem isPreMeasure_convexPreMeasure {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p₁ p₂ : List Bool → ℝ} (hp₁ : IsPreMeasure p₁) (hp₂ : IsPreMeasure p₂) :
    IsPreMeasure (convexPreMeasure α p₁ p₂) := by
  have h1' : 0 ≤ 1 - α := sub_nonneg.mpr h1
  refine ⟨fun x ↦ add_nonneg (mul_nonneg h0 (hp₁.nonneg x)) (mul_nonneg h1' (hp₂.nonneg x)),
    ?_, fun x ↦ ?_⟩
  · rw [convexPreMeasure_def, hp₁.nil, hp₂.nil]
    ring
  · simp only [convexPreMeasure_def, hp₁.add_children x, hp₂.add_children x]
    ring

/-- If `0 < α ≤ 1` and `p₁` is open-minded, then `convexPreMeasure α p₁ p₂` is open-minded. -/
theorem isOpenMinded_convexPreMeasure_left {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {p₁ p₂ : List Bool → ℝ} (ho₁ : IsOpenMinded p₁) (hp₂ : IsPreMeasure p₂) :
    IsOpenMinded (convexPreMeasure α p₁ p₂) := by
  intro x
  have h1' : 0 ≤ 1 - α := sub_nonneg.mpr h1
  exact add_pos_of_pos_of_nonneg (mul_pos h0 (ho₁ x)) (mul_nonneg h1' (hp₂.nonneg x))

/-- Any rational convex combination (`0 ≤ q ≤ 1`) of two computable pre-measures is computable. -/
theorem isComputablePreMeasure_convexPreMeasure {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {p₁ p₂ : List Bool → ℝ} (hc₁ : IsComputablePreMeasure p₁)
    (hc₂ : IsComputablePreMeasure p₂) :
    IsComputablePreMeasure (convexPreMeasure (q : ℝ) p₁ p₂) := by
  obtain ⟨g₁, hg₁, happ₁⟩ := hc₁
  obtain ⟨g₂, hg₂, happ₂⟩ := hc₂
  let g : List Bool → ℕ → ℚ := fun x k ↦ q * g₁ x (2 * k) + (1 - q) * g₂ x (2 * k)
  have hg : Computable₂ g := by
    have h2 : Computable (fun p : List Bool × ℕ ↦ 2 * p.2) :=
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
    have hterm1 : Computable (fun p : List Bool × ℕ ↦ q * g₁ p.1 (2 * p.2)) :=
      Computability.computable_rat_mul.comp (Computable.const q) (hg₁.comp Computable.fst h2)
    have hterm2 : Computable (fun p : List Bool × ℕ ↦ (1 - q) * g₂ p.1 (2 * p.2)) :=
      Computability.computable_rat_mul.comp (Computable.const (1 - q))
        (hg₂.comp Computable.fst h2)
    exact (Computability.computable_rat_add.comp hterm1 hterm2).to₂
  refine ⟨g, hg, fun x k hk ↦ ?_⟩
  have h2k : 0 < 2 * k := by omega
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h0
  have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := by
    have : (q : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hd1 : |p₁ x - (g₁ x (2 * k) : ℝ)| < 1 / (2 * (k : ℝ)) := by
    convert happ₁ x (2 * k) h2k using 2
    push_cast
    ring
  have hd2 : |p₂ x - (g₂ x (2 * k) : ℝ)| < 1 / (2 * (k : ℝ)) := by
    convert happ₂ x (2 * k) h2k using 2
    push_cast
    ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiff : convexPreMeasure (q : ℝ) p₁ p₂ x - (g x k : ℝ) =
      (q : ℝ) * (p₁ x - (g₁ x (2 * k) : ℝ)) +
        (1 - (q : ℝ)) * (p₂ x - (g₂ x (2 * k) : ℝ)) := by
    simp only [convexPreMeasure_def, g, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    ring
  rw [hdiff]
  calc |(q : ℝ) * (p₁ x - (g₁ x (2 * k) : ℝ)) + (1 - (q : ℝ)) * (p₂ x - (g₂ x (2 * k) : ℝ))|
      ≤ |(q : ℝ) * (p₁ x - (g₁ x (2 * k) : ℝ))| +
          |(1 - (q : ℝ)) * (p₂ x - (g₂ x (2 * k) : ℝ))| := abs_add_le _ _
    _ = (q : ℝ) * |p₁ x - (g₁ x (2 * k) : ℝ)| +
          (1 - (q : ℝ)) * |p₂ x - (g₂ x (2 * k) : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hq1]
    _ < (q : ℝ) * (1 / (2 * (k : ℝ))) + (1 - (q : ℝ)) * (1 / (2 * (k : ℝ))) := by
        by_cases hq_zero : (q : ℝ) = 0
        · rw [hq_zero]
          convert hd2 using 2 <;> ring
        · by_cases hq_one : (q : ℝ) = 1
          · rw [hq_one]
            convert hd1 using 2 <;> ring
          · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
            have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr (lt_of_le_of_ne (by linarith) hq_one)
            exact add_lt_add (mul_lt_mul_of_pos_left hd1 hq_pos)
              (mul_lt_mul_of_pos_left hd2 hq1_pos)
    _ = 1 / (2 * (k : ℝ)) := by ring
    _ < 1 / (k : ℝ) := one_div_lt_one_div_of_lt hk_pos (by linarith)

/-- The Carathéodory extension of `convexPreMeasure α p₁ p₂` is the convex combination of the
Carathéodory extensions of `p₁` and `p₂`. -/
theorem toMeasure_convexPreMeasure {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p₁ p₂ : List Bool → ℝ} (hp₁ : IsPreMeasure p₁) (hp₂ : IsPreMeasure p₂) :
    (isPreMeasure_convexPreMeasure h0 h1 hp₁ hp₂).toMeasure =
      ENNReal.ofReal α • hp₁.toMeasure + ENNReal.ofReal (1 - α) • hp₂.toMeasure := by
  symm
  refine (isPreMeasure_convexPreMeasure h0 h1 hp₁ hp₂).eq_toMeasure_of_forall_wordCylinder
    fun x ↦ ?_
  have h1' : 0 ≤ 1 - α := sub_nonneg.mpr h1
  rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp₁.toMeasure_wordCylinder,
    hp₂.toMeasure_wordCylinder, convexPreMeasure_def]
  rw [ENNReal.ofReal_add (mul_nonneg h0 (hp₁.nonneg x)) (mul_nonneg h1' (hp₂.nonneg x)),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1']

end OpenMindedAndComputable

end Papers.arxiv_2206_06473
