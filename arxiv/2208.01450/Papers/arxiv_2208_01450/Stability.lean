module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2208_01450.Sequents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of Sequent Barcodes

This module formalizes under standard Lean axioms the stability theory of sequent barcodes under
perturbations of measurable data maps on probability spaces from `arXiv:2208.01450v1`
(Section 2.4).

## Main declarations

* `Papers.«arxiv-2208.01450».barcodeDist`: the $L^1$ symmetric-difference distance
  $d_B(\mathcal{F}, \mathcal{F}') = \sum_{p \in P} |I_p(\mathcal{F}) \mathbin{\Delta}
  I_p(\mathcal{F}')|$ between barcodes of poset filtrations on a finite preordered type, together
  with nonnegativity, symmetry, self-zero, and triangle inequality.
* `Papers.«arxiv-2208.01450».dataDist`: the symmetric-difference distance
  $d_{\mathrm{data}}(D, D') = \sum_{v \in V_A \oplus V_S} m(D(v) \mathbin{\Delta} D'(v))$ between
  measurable data maps, together with pseudometric properties and variable-type decomposition.
* `Papers.«arxiv-2208.01450».IsGranular`, `Papers.«arxiv-2208.01450».significantSequents`,
  `Papers.«arxiv-2208.01450».filtrationDelta`: $\varepsilon$-granularity of data maps, the subset
  of $\delta$-significant sequents, the restricted sub-filtration $\mathcal{F}_\delta(D)$ of
  Filtration I, closed entry thresholds, and the uniform antecedent measure lower bound
  $\delta \cdot \varepsilon \le m(\bigcap_{a \in \Gamma} D(a))$ on probability spaces.
* `Papers.«arxiv-2208.01450».sequentBirthTime`,
  `Papers.«arxiv-2208.01450».abs_sequentBirthTime_sub_le`,
  `Papers.«arxiv-2208.01450».not_forall_sequent_abs_sequentBirthTime_sub_le`: the Filtration I
  birth threshold $t(s, D) = \inf \{t \in [0, 1] \mid s \in \mathcal{S}'_t(D)\}$, the repaired
  Lipschitz bound on birth times for sequents in $(\mathcal{F}_\delta(D))_1$, and the unit-interval
  probability space counterexample when the significance membership hypothesis on $s$ is omitted.
* `Papers.«arxiv-2208.01450».stabilityConst`,
  `Papers.«arxiv-2208.01450».barcodeDist_filtrationDelta_le`,
  `Papers.«arxiv-2208.01450».exists_uniform_barcodeDist_filtrationDelta_le`,
  `Papers.«arxiv-2208.01450».exists_nontrivial_stability_witness`: Lipschitz stability of
  $\mathcal{F}_\delta$ sequent barcodes with respect to $d_{\mathrm{data}}$ and joint non-vacuity
  on a multi-sequent worked data map perturbation.

## Source correspondence

* `\label{def:barcode-distance}` (`main.tex` lines 818–828): `barcodeDist`, `barcodeDist_def`,
  `barcodeDist_self`, `barcodeDist_comm`, `barcodeDist_nonneg`, `barcodeDist_triangle`.
* `\label{def:dist-data}` (`main.tex` lines 830–841): `dataDist`, `dataDist_def`, `dataDist_self`,
  `dataDist_comm`, `dataDist_nonneg`, `dataDist_triangle`, `dataDist_eq_add_sums`.
* Section 2.4.2 (`main.tex` lines 849–872): `IsGranular`, `significantSequents`,
  `filtrationDelta`, `filtrationDelta_sets_unitOne`, `hasClosedEntry_filtrationDelta`,
  `mul_le_measureReal_antecedentSet_of_mem_significantSequents`.
* `\label{lem:stability}` (`main.tex` lines 891–972): `sequentBirthTime`,
  `sequentBirthTime_eq_filtrationIEntryTime`, `sequentBirthTime_eq_one_sub_div`,
  `abs_sequentBirthTime_sub_le_two_div`, `abs_sequentBirthTime_sub_le`,
  `not_forall_sequent_abs_sequentBirthTime_sub_le`.
* `\label{thm:stability}` (`main.tex` lines 877–888, 974–987): `stabilityConst`,
  `barcodeDist_filtrationDelta_le_stabilityConst`, `barcodeDist_filtrationDelta_le`,
  `exists_uniform_barcodeDist_filtrationDelta_le`.

See `README.md#formalization-notes` for discussion of the $\mathcal{F}_\delta$-membership
hypothesis in Lemma 2.1 and the birth-time formula $1 - p / q$.
-/

public section

open scoped ENNReal symmDiff

namespace Papers.arxiv_2208_01450

/-! ### Barcode distance and data map distance -/

/-- Distance $d_B(\mathcal{F}, \mathcal{F}') = \sum_{p \in P} |I_p(\mathcal{F}) \mathbin{\Delta}
I_p(\mathcal{F}')|$ between the barcodes of two poset filtrations of a finite preordered type $P$,
where $|\cdot|$ denotes real Lebesgue measure on $\mathbb{R}$. -/
noncomputable def barcodeDist {P : Type*} [Preorder P] [Fintype P]
    (F F' : PosetFiltration P) : ℝ :=
  ∑ p : P, MeasureTheory.volume.real
    (symmDiff (persistenceInterval F p) (persistenceInterval F' p))

/-- Unfolding lemma for `barcodeDist`. -/
theorem barcodeDist_def {P : Type*} [Preorder P] [Fintype P]
    (F F' : PosetFiltration P) :
    barcodeDist F F' = ∑ p : P, MeasureTheory.volume.real
      (symmDiff (persistenceInterval F p) (persistenceInterval F' p)) := by
  rfl

@[simp]
theorem barcodeDist_self {P : Type*} [Preorder P] [Fintype P] (F : PosetFiltration P) :
    barcodeDist F F = 0 := by
  simp [barcodeDist]

/-- Symmetry of `barcodeDist`. -/
theorem barcodeDist_comm {P : Type*} [Preorder P] [Fintype P]
    (F F' : PosetFiltration P) : barcodeDist F F' = barcodeDist F' F := by
  unfold barcodeDist
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [symmDiff_comm]

/-- Nonnegativity of `barcodeDist`. -/
theorem barcodeDist_nonneg {P : Type*} [Preorder P] [Fintype P]
    (F F' : PosetFiltration P) : 0 ≤ barcodeDist F F' :=
  Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg

/-- Each element's persistence-interval symmetric difference is bounded by `barcodeDist`. -/
theorem volume_real_symmDiff_persistenceInterval_le_barcodeDist {P : Type*} [Preorder P]
    [Fintype P] (F F' : PosetFiltration P) (p : P) :
    MeasureTheory.volume.real (symmDiff (persistenceInterval F p) (persistenceInterval F' p)) ≤
      barcodeDist F F' := by
  rw [barcodeDist_def]
  exact Finset.single_le_sum
    (f := fun q ↦ MeasureTheory.volume.real
      (symmDiff (persistenceInterval F q) (persistenceInterval F' q)))
    (fun _ _ ↦ MeasureTheory.measureReal_nonneg) (Finset.mem_univ p)

private lemma volume_persistenceInterval_ne_top {P : Type*} [Preorder P]
    (F : PosetFiltration P) (p : P) :
    MeasureTheory.volume (persistenceInterval F p) ≠ ⊤ := by
  have hle : MeasureTheory.volume (persistenceInterval F p) ≤
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.measure_mono (persistenceInterval_subset_Icc F p)
  have hIcc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact (hle.trans_lt hIcc).ne

/-- Triangle inequality for `barcodeDist`. -/
theorem barcodeDist_triangle {P : Type*} [Preorder P] [Fintype P]
    (F F' F'' : PosetFiltration P) :
    barcodeDist F F'' ≤ barcodeDist F F' + barcodeDist F' F'' := by
  unfold barcodeDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact MeasureTheory.measureReal_symmDiff_le (persistenceInterval F'' p)
    (volume_persistenceInterval_ne_top F p) (volume_persistenceInterval_ne_top F' p)

/-- When two poset filtrations have the same terminal subposet $S = P_1 = P'_1$, `barcodeDist`
reduces to summing over elements of $S$. -/
theorem barcodeDist_eq_sum_filter {P : Type*} [Preorder P] [Fintype P]
    {F F' : PosetFiltration P} {S : Set P} [DecidablePred (· ∈ S)]
    (hF : F.sets unitOne = S) (hF' : F'.sets unitOne = S) :
    barcodeDist F F' = ∑ p ∈ Finset.univ.filter (· ∈ S),
      MeasureTheory.volume.real
        (symmDiff (persistenceInterval F p) (persistenceInterval F' p)) := by
  unfold barcodeDist
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpnot ↦ ?_
  have hpS : p ∉ S := fun hp ↦ hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  have he1 : persistenceInterval F p = ∅ :=
    persistenceInterval_eq_empty_of_notMem_one (hF ▸ hpS)
  have he2 : persistenceInterval F' p = ∅ :=
    persistenceInterval_eq_empty_of_notMem_one (hF' ▸ hpS)
  simp [he1, he2]

/-- Symmetric-difference distance $d_{\mathrm{data}}(D, D') = \sum_{v \in V_A \oplus V_S}
m(D(v) \mathbin{\Delta} D'(v))$ between two measurable data maps on $(X, m)$. -/
noncomputable def dataDist {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) : ℝ :=
  ∑ v : VA ⊕ VS, m.real (symmDiff (D v) (D' v))

/-- Unfolding lemma for `dataDist`. -/
theorem dataDist_def {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) :
    dataDist m D D' = ∑ v : VA ⊕ VS, m.real (symmDiff (D v) (D' v)) := by
  rfl

@[simp]
theorem dataDist_self {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) :
    dataDist m D D = 0 := by
  simp [dataDist]

/-- Symmetry of `dataDist`. -/
theorem dataDist_comm {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) :
    dataDist m D D' = dataDist m D' D := by
  unfold dataDist
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [symmDiff_comm]

/-- Nonnegativity of `dataDist`. -/
theorem dataDist_nonneg {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) :
    0 ≤ dataDist m D D' :=
  Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg

/-- Triangle inequality for `dataDist` on any finite measure space. -/
theorem dataDist_triangle {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D D' D'' : DataMap VA VS X) :
    dataDist m D D'' ≤ dataDist m D D' + dataDist m D' D'' := by
  unfold dataDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  exact MeasureTheory.measureReal_symmDiff_le (D'' v)

/-- Decomposition of `dataDist` into separate sums over antecedent variables $V_A$ and succedent
variables $V_S$. -/
theorem dataDist_eq_add_sums {VA VS X : Type*} [Fintype VA] [Fintype VS] [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) :
    dataDist m D D' =
      (∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a)))) +
      (∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x)))) :=
  Fintype.sum_sum_type _

/-- Each single variable's symmetric-difference measure is bounded by `dataDist`. -/
theorem measureReal_symmDiff_le_dataDist {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) (D D' : DataMap VA VS X) (v : VA ⊕ VS) :
    m.real (symmDiff (D v) (D' v)) ≤ dataDist m D D' := by
  rw [dataDist_def]
  exact Finset.single_le_sum (f := fun w ↦ m.real (symmDiff (D w) (D' w)))
    (fun _ _ ↦ MeasureTheory.measureReal_nonneg) (Finset.mem_univ v)

/-! ### Granularity, significant sequents, and the restricted filtration -/

/-- A data map $D$ on $(X, m)$ is $\varepsilon$-granular if every antecedent variable $a \in V_A$
and every succedent variable $x \in V_S$ has real measure strictly greater than $\varepsilon$. -/
def IsGranular {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X) (ε : ℝ)
    (D : DataMap VA VS X) : Prop :=
  (∀ a : VA, ε < m.real (D (.inl a))) ∧ (∀ x : VS, ε < m.real (D (.inr x)))

/-- Unfolding lemma for `IsGranular`. -/
theorem isGranular_def {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (ε : ℝ) (D : DataMap VA VS X) :
    IsGranular m ε D =
      ((∀ a : VA, ε < m.real (D (.inl a))) ∧ (∀ x : VS, ε < m.real (D (.inr x)))) := by
  rfl

@[simp, grind =]
theorem isGranular_iff {VA VS X : Type*} [MeasurableSpace X] {m : MeasureTheory.Measure X}
    {ε : ℝ} {D : DataMap VA VS X} :
    IsGranular m ε D ↔
      (∀ a : VA, ε < m.real (D (.inl a))) ∧ (∀ x : VS, ε < m.real (D (.inr x))) :=
  Iff.rfl

/-- Characterization of `IsGranular` uniformly over the sum type $V_A \oplus V_S$. -/
theorem isGranular_iff_forall_sum {VA VS X : Type*} [MeasurableSpace X]
    {m : MeasureTheory.Measure X} {ε : ℝ} {D : DataMap VA VS X} :
    IsGranular m ε D ↔ ∀ v : VA ⊕ VS, ε < m.real (D v) := by
  rw [isGranular_iff]
  exact (Sum.forall (p := fun v ↦ ε < m.real (D v))).symm

/-- Monotonicity of `IsGranular` under decreasing the threshold $\varepsilon$. -/
theorem IsGranular.mono {VA VS X : Type*} [MeasurableSpace X] {m : MeasureTheory.Measure X}
    {ε₁ ε₂ : ℝ} {D : DataMap VA VS X} (hε : ε₁ ≤ ε₂) (h : IsGranular m ε₂ D) :
    IsGranular m ε₁ D :=
  ⟨fun a ↦ hε.trans_lt (h.1 a), fun x ↦ hε.trans_lt (h.2 x)⟩

/-- The set of $\delta$-significant sequents for a data map $D$, consisting of all sequents
$s = (\Gamma \vdash \Delta)$ satisfying $m(\bigcap_{b \in \Gamma} D(b)) / m(D(a)) > \delta$ for
every $a \in \Gamma$. -/
def significantSequents {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (δ : ℝ) (D : DataMap VA VS X) : Set (Sequent VA VS) :=
  {s | ∀ a ∈ s.antecedent, δ < m.real (D.antecedentSet s) / m.real (D (.inl a))}

/-- Unfolding lemma for `significantSequents`. -/
theorem significantSequents_def {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) :
    significantSequents m δ D =
      {s | ∀ a ∈ s.antecedent, δ < m.real (D.antecedentSet s) / m.real (D (.inl a))} := by
  rfl

@[simp, grind =]
theorem mem_significantSequents_iff {VA VS X : Type*} [MeasurableSpace X]
    {m : MeasureTheory.Measure X} {δ : ℝ} {D : DataMap VA VS X} {s : Sequent VA VS} :
    s ∈ significantSequents m δ D ↔
      ∀ a ∈ s.antecedent, δ < m.real (D.antecedentSet s) / m.real (D (.inl a)) :=
  Iff.rfl

/-- Every sequent with empty antecedent belongs to `significantSequents`. -/
theorem mem_significantSequents_of_antecedent_eq_empty {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) {s : Sequent VA VS}
    (hs : s.antecedent = ∅) : s ∈ significantSequents m δ D := by
  simp [hs]

/-- In particular, the empty sequent $\bot = (\emptyset \vdash \emptyset)$ is always significant. -/
theorem bot_mem_significantSequents {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) :
    (⊥ : Sequent VA VS) ∈ significantSequents m δ D :=
  mem_significantSequents_of_antecedent_eq_empty m δ D (Sequent.bot_antecedent VA VS)

/-- `significantSequents` depends only on the antecedent variable assignments
$D(\mathrm{inl}\,a)$. -/
theorem significantSequents_congr_inl {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) {D D' : DataMap VA VS X}
    (h : ∀ a : VA, D (.inl a) = D' (.inl a)) :
    significantSequents m δ D = significantSequents m δ D' := by
  ext s
  have hAnt : D.antecedentSet s = D'.antecedentSet s := by
    rw [DataMap.antecedentSet_def, DataMap.antecedentSet_def]
    exact Set.iInter₂_congr fun a _ ↦ h a
  simp only [mem_significantSequents_iff, hAnt]
  exact forall₂_congr fun a _ ↦ by rw [h a]

/-- On a finite measure space with $\delta \ge 0$, membership in `significantSequents` is
equivalent to the cleared-denominator inequality
$\delta \cdot m(D(a)) < m(\bigcap_{b \in \Gamma} D(b))$ for every $a \in \Gamma$. -/
theorem mem_significantSequents_iff_mul_lt {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] {δ : ℝ} (hδ : 0 ≤ δ)
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    s ∈ significantSequents m δ D ↔
      ∀ a ∈ s.antecedent, δ * m.real (D (.inl a)) < m.real (D.antecedentSet s) := by
  rw [mem_significantSequents_iff]
  refine forall₂_congr fun a ha ↦ ?_
  by_cases h0 : m.real (D (.inl a)) = 0
  · have hsub : D.antecedentSet s ⊆ D (.inl a) := by
      rw [DataMap.antecedentSet_def]
      exact Set.biInter_subset_of_mem ha
    have hAnt0 : m.real (D.antecedentSet s) = 0 :=
      MeasureTheory.measureReal_mono_null hsub h0
    rw [h0, hAnt0, div_zero, mul_zero]
    exact ⟨fun h ↦ absurd h (not_lt_of_ge hδ), fun h ↦ absurd h (lt_irrefl 0)⟩
  · have hpos : 0 < m.real (D (.inl a)) :=
      lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm h0)
    exact lt_div_iff₀ hpos

/-- The restricted sub-filtration $\mathcal{F}_\delta(D)$ of Filtration I in which only
$\delta$-significant sequents appear. -/
def filtrationDelta {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (δ : ℝ) (D : DataMap VA VS X) : PosetFiltration (Sequent VA VS) where
  sets t := (filtrationI m D).sets t ∩ significantSequents m δ D
  monotone' _ _ htt' _ hs := ⟨(filtrationI m D).mono htt' hs.1, hs.2⟩

/-- Unfolding lemma for `(filtrationDelta m δ D).sets`. -/
theorem filtrationDelta_sets_def {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) (t : UnitInterval) :
    (filtrationDelta m δ D).sets t = (filtrationI m D).sets t ∩ significantSequents m δ D := by
  rfl

@[simp, grind =]
theorem mem_filtrationDelta_sets_iff {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) (t : UnitInterval)
    (s : Sequent VA VS) :
    s ∈ (filtrationDelta m δ D).sets t ↔
      s ∈ (filtrationI m D).sets t ∧ s ∈ significantSequents m δ D :=
  Iff.rfl

/-- At $t = 1$, `(filtrationDelta m δ D).sets unitOne` is precisely `significantSequents m δ D`. -/
@[simp]
theorem filtrationDelta_sets_unitOne {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) :
    (filtrationDelta m δ D).sets unitOne = significantSequents m δ D := by
  rw [filtrationDelta_sets_def, filtrationI_sets_unitOne, Set.univ_inter]

/-- In any poset filtration, the set of elements appearing at some parameter $t \in [0, 1]$
coincides with $P_1$. -/
theorem iUnion_posetFiltration_sets {P : Type*} [Preorder P] (F : PosetFiltration P) :
    (⋃ t : UnitInterval, F.sets t) = F.sets unitOne := by
  ext p
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨t, hp⟩ ↦ F.mono (le_unitOne t) hp, fun hp ↦ ⟨unitOne, hp⟩⟩

/-- Characterization of `(filtrationDelta m δ D).sets t` via `filtrationIEntryTime`. -/
theorem mem_filtrationDelta_sets_iff_entryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (δ : ℝ) (D : DataMap VA VS X) (t : UnitInterval)
    (s : Sequent VA VS) :
    s ∈ (filtrationDelta m δ D).sets t ↔
      filtrationIEntryTime m D s ≤ (t : ℝ) ∧ s ∈ significantSequents m δ D := by
  rw [mem_filtrationDelta_sets_iff, mem_filtrationI_sets_iff_entryTime]

/-- On any finite measure space, `filtrationDelta m δ D` satisfies
`PosetFiltration.HasClosedEntry`. -/
theorem hasClosedEntry_filtrationDelta {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (δ : ℝ)
    (D : DataMap VA VS X) :
    (filtrationDelta m δ D).HasClosedEntry := by
  rw [PosetFiltration.hasClosedEntry_def]
  intro s hs1
  rw [filtrationDelta_sets_unitOne] at hs1
  refine ⟨filtrationIEntryTime m D s, filtrationIEntryTime_mem_Icc m D s, fun t ↦ ?_⟩
  rw [mem_filtrationDelta_sets_iff_entryTime]
  exact ⟨And.left, fun hle ↦ ⟨hle, hs1⟩⟩

/-- Lower bound $\delta \cdot \varepsilon \le m(\bigcap_{a \in \Gamma} D(a))$ for every
$\delta$-significant sequent of an $\varepsilon$-granular data map on a probability space, covering
both empty antecedents ($m(X) = 1 \ge \delta \cdot \varepsilon$) and nonempty antecedents. -/
theorem mul_le_measureReal_antecedentSet_of_mem_significantSequents {VA VS X : Type*}
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {D : DataMap VA VS X} (hgran : IsGranular m ε D) {s : Sequent VA VS}
    (hs : s ∈ significantSequents m δ D) :
    δ * ε ≤ m.real (D.antecedentSet s) := by
  rcases s.antecedent.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · have hAnt : D.antecedentSet s = Set.univ := by
      rw [DataMap.antecedentSet_def, hempty]
      simp
    rw [hAnt, MeasureTheory.probReal_univ]
    nlinarith
  · have ha_gt : ε < m.real (D (.inl a)) := hgran.1 a
    have ha_pos : 0 < m.real (D (.inl a)) := hε₀.trans ha_gt
    have hsig : δ < m.real (D.antecedentSet s) / m.real (D (.inl a)) := hs a ha
    have hmul : δ * m.real (D (.inl a)) < m.real (D.antecedentSet s) :=
      (lt_div_iff₀ ha_pos).mp hsig
    have hle : δ * ε ≤ δ * m.real (D (.inl a)) :=
      mul_le_mul_of_nonneg_left ha_gt.le hδ₀.le
    exact hle.trans hmul.le

/-! ### Birth thresholds and Lipschitz stability of birth times -/

/-- Filtration I birth threshold $t(s, D) = \inf \{t \in [0, 1] \mid s \in \mathcal{S}'_t(D)\}$
of a sequent $s$ under a data map $D$. -/
noncomputable def sequentBirthTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (s : Sequent VA VS) : ℝ :=
  sInf {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, s ∈ (filtrationI m D).sets ⟨t, ht⟩}

/-- Unfolding lemma for `sequentBirthTime`. -/
theorem sequentBirthTime_def {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (s : Sequent VA VS) :
    sequentBirthTime m D s =
      sInf {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, s ∈ (filtrationI m D).sets ⟨t, ht⟩} := by
  rfl

/-- On any finite measure space (in particular on any probability space), `sequentBirthTime` agrees
with `filtrationIEntryTime`. -/
theorem sequentBirthTime_eq_filtrationIEntryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    sequentBirthTime m D s = filtrationIEntryTime m D s := by
  let b := filtrationIEntryTime m D s
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := filtrationIEntryTime_mem_Icc m D s
  have hSet : {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, s ∈ (filtrationI m D).sets ⟨t, ht⟩} =
      Set.Icc b 1 := by
    ext t
    constructor
    · rintro ⟨ht, hst⟩
      exact ⟨(mem_filtrationI_sets_iff_entryTime m D ⟨t, ht⟩ s).mp hst, ht.2⟩
    · rintro ⟨hbt, ht1⟩
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, ht1⟩
      exact ⟨ht, (mem_filtrationI_sets_iff_entryTime m D ⟨t, ht⟩ s).mpr hbt⟩
  rw [sequentBirthTime_def, hSet]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨b, fun _ hx ↦ hx.1⟩ ⟨le_rfl, hb.2⟩
  · exact le_csInf ⟨1, hb.2, le_rfl⟩ fun _ hx ↦ hx.1

/-- On any finite measure space, `sequentBirthTime m D s` belongs to $[0, 1]$. -/
theorem sequentBirthTime_mem_Icc {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    sequentBirthTime m D s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sequentBirthTime_eq_filtrationIEntryTime]
  exact filtrationIEntryTime_mem_Icc m D s

/-- Characterization of membership in `(filtrationI m D).sets t` via `sequentBirthTime` on a finite
measure space. -/
theorem mem_filtrationI_sets_iff_sequentBirthTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (t : UnitInterval) (s : Sequent VA VS) :
    s ∈ (filtrationI m D).sets t ↔ sequentBirthTime m D s ≤ (t : ℝ) := by
  rw [sequentBirthTime_eq_filtrationIEntryTime, mem_filtrationI_sets_iff_entryTime]

/-- When $m(\bigcap_{a \in \Gamma} D(a)) > 0$ on a finite measure space, the Filtration I birth
threshold equals $1 - m(\bigcap_{a \in \Gamma} D(a) \cap \bigcup_{x \in \Delta} D(x)) /
m(\bigcap_{a \in \Gamma} D(a))$. -/
theorem sequentBirthTime_eq_one_sub_div {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) (hpos : 0 < m.real (D.antecedentSet s)) :
    sequentBirthTime m D s =
      1 - m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) := by
  let r : ℝ := 1 - m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s)
  have hle : m.real (D.antecedentSet s ∩ D.succedentSet s) ≤ m.real (D.antecedentSet s) :=
    MeasureTheory.measureReal_mono Set.inter_subset_left
  have hdiv0 : 0 ≤ m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) :=
    div_nonneg MeasureTheory.measureReal_nonneg hpos.le
  have hdiv1 : m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) ≤ 1 :=
    (div_le_one hpos).mpr hle
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hdiv1, sub_le_self 1 hdiv0⟩
  have hb : sequentBirthTime m D s ∈ Set.Icc (0 : ℝ) 1 := sequentBirthTime_mem_Icc m D s
  have hiff : ∀ t : UnitInterval, sequentBirthTime m D s ≤ (t : ℝ) ↔ r ≤ (t : ℝ) := by
    intro t
    rw [← mem_filtrationI_sets_iff_sequentBirthTime, mem_filtrationI_sets_iff,
      fuzzySubset_iff_div m (1 - (t : ℝ)) hpos]
    constructor <;> intro h <;> dsimp only [r] at h ⊢ <;> linarith
  exact le_antisymm ((hiff ⟨r, hr⟩).mpr le_rfl) ((hiff ⟨sequentBirthTime m D s, hb⟩).mp le_rfl)

/-- When $m(\bigcap_{a \in \Gamma} D(a)) = 0$ on a finite measure space, `sequentBirthTime m D s`
equals $0$. -/
theorem sequentBirthTime_eq_zero_of_measureReal_eq_zero {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) (hzero : m.real (D.antecedentSet s) = 0) :
    sequentBirthTime m D s = 0 := by
  have hb : 0 ≤ sequentBirthTime m D s := (sequentBirthTime_mem_Icc m D s).1
  have hs0 : s ∈ (filtrationI m D).sets unitZero := by
    rw [mem_filtrationI_sets_iff, fuzzySubset_def, hzero, mul_zero]
    exact MeasureTheory.measureReal_nonneg
  have hle0 : sequentBirthTime m D s ≤ 0 := by
    simpa using (mem_filtrationI_sets_iff_sequentBirthTime m D unitZero s).mp hs0
  exact le_antisymm hle0 hb

/-- On any probability space, the empty sequent $\bot = (\emptyset \vdash \emptyset)$ has birth
threshold $1$. -/
@[simp]
theorem sequentBirthTime_bot {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m] (D : DataMap VA VS X) :
    sequentBirthTime m D (⊥ : Sequent VA VS) = 1 := by
  have hpos : 0 < m.real (D.antecedentSet ⊥) := by
    rw [DataMap.antecedentSet_bot, MeasureTheory.probReal_univ]
    norm_num
  rw [sequentBirthTime_eq_one_sub_div m D ⊥ hpos, DataMap.antecedentSet_bot,
    DataMap.succedentSet_bot, Set.inter_empty, MeasureTheory.measureReal_empty, zero_div,
    sub_zero]

private lemma abs_measureReal_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (A B : Set X) :
    |m.real A - m.real B| ≤ m.real (symmDiff A B) := by
  rw [abs_sub_le_iff]
  constructor
  · calc m.real A - m.real B ≤ m.real (A \ B) := MeasureTheory.le_measureReal_sdiff
      _ ≤ m.real (symmDiff A B) :=
        MeasureTheory.measureReal_mono (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inl hx))
  · calc m.real B - m.real A ≤ m.real (B \ A) := MeasureTheory.le_measureReal_sdiff
      _ ≤ m.real (symmDiff B A) :=
        MeasureTheory.measureReal_mono (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inl hx))
      _ = m.real (symmDiff A B) := by rw [symmDiff_comm]

private lemma symmDiff_biInter_subset {ι α : Type*} (I : Finset ι) (f g : ι → Set α) :
    symmDiff (⋂ i ∈ I, f i) (⋂ i ∈ I, g i) ⊆ ⋃ i ∈ I, symmDiff (f i) (g i) := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨hxf, hxg⟩ | ⟨hxg, hxf⟩
  · rw [Set.mem_iInter₂] at hxf hxg
    push Not at hxg
    rcases hxg with ⟨i, hi, hxgi⟩
    exact Set.mem_biUnion hi (Set.mem_symmDiff.mpr (Or.inl ⟨hxf i hi, hxgi⟩))
  · rw [Set.mem_iInter₂] at hxf hxg
    push Not at hxf
    rcases hxf with ⟨i, hi, hxfi⟩
    exact Set.mem_biUnion hi (Set.mem_symmDiff.mpr (Or.inr ⟨hxg i hi, hxfi⟩))

private lemma symmDiff_biUnion_subset {ι α : Type*} (J : Finset ι) (f g : ι → Set α) :
    symmDiff (⋃ j ∈ J, f j) (⋃ j ∈ J, g j) ⊆ ⋃ j ∈ J, symmDiff (f j) (g j) := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨hxf, hxg⟩ | ⟨hxg, hxf⟩
  · rcases Set.mem_iUnion₂.mp hxf with ⟨j, hj, hxfj⟩
    have hxgj : x ∉ g j := fun h ↦ hxg (Set.mem_biUnion hj h)
    exact Set.mem_biUnion hj (Set.mem_symmDiff.mpr (Or.inl ⟨hxfj, hxgj⟩))
  · rcases Set.mem_iUnion₂.mp hxg with ⟨j, hj, hxgj⟩
    have hxfj : x ∉ f j := fun h ↦ hxf (Set.mem_biUnion hj h)
    exact Set.mem_biUnion hj (Set.mem_symmDiff.mpr (Or.inr ⟨hxgj, hxfj⟩))

private lemma symmDiff_inter_subset_union {α : Type*} (A A' B B' : Set α) :
    symmDiff (A ∩ B) (A' ∩ B') ⊆ symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨⟨hxA, hxB⟩, hnot⟩ | ⟨⟨hxA', hxB'⟩, hnot⟩
  · by_cases hxA' : x ∈ A'
    · have hxB' : x ∉ B' := fun h ↦ hnot ⟨hxA', h⟩
      exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hxB, hxB'⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hxA, hxA'⟩))
  · by_cases hxA : x ∈ A
    · have hxB : x ∉ B := fun h ↦ hnot ⟨hxA, h⟩
      exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hxB', hxB⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hxA', hxA⟩))

/-- The antecedent symmetric-difference measure of any sequent is bounded by the antecedent part of
`dataDist`, and in particular by `dataDist m D D'`. -/
theorem measureReal_symmDiff_antecedentSet_le {VA VS X : Type*} [Fintype VA]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D D' : DataMap VA VS X) (s : Sequent VA VS) :
    m.real (symmDiff (D.antecedentSet s) (D'.antecedentSet s)) ≤
      ∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a))) := by
  calc m.real (symmDiff (D.antecedentSet s) (D'.antecedentSet s))
      ≤ m.real (⋃ a ∈ s.antecedent, symmDiff (D (.inl a)) (D' (.inl a))) := by
        rw [DataMap.antecedentSet_def, DataMap.antecedentSet_def]
        exact MeasureTheory.measureReal_mono (symmDiff_biInter_subset _ _ _)
          (MeasureTheory.measure_ne_top m _)
    _ ≤ ∑ a ∈ s.antecedent, m.real (symmDiff (D (.inl a)) (D' (.inl a))) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a))) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ MeasureTheory.measureReal_nonneg

/-- The succedent symmetric-difference measure of any sequent is bounded by the succedent part of
`dataDist`. -/
theorem measureReal_symmDiff_succedentSet_le {VA VS X : Type*} [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D D' : DataMap VA VS X) (s : Sequent VA VS) :
    m.real (symmDiff (D.succedentSet s) (D'.succedentSet s)) ≤
      ∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x))) := by
  calc m.real (symmDiff (D.succedentSet s) (D'.succedentSet s))
      ≤ m.real (⋃ x ∈ s.succedent, symmDiff (D (.inr x)) (D' (.inr x))) := by
        rw [DataMap.succedentSet_def, DataMap.succedentSet_def]
        exact MeasureTheory.measureReal_mono (symmDiff_biUnion_subset _ _ _)
          (MeasureTheory.measure_ne_top m _)
    _ ≤ ∑ x ∈ s.succedent, m.real (symmDiff (D (.inr x)) (D' (.inr x))) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x))) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ MeasureTheory.measureReal_nonneg

/-- Perturbation bound $|m(\bigcap_{a \in \Gamma} D(a)) - m(\bigcap_{a \in \Gamma} D'(a))| \le
d_{\mathrm{data}}(D, D')$ on any finite measure space. -/
theorem abs_measureReal_antecedentSet_sub_le_dataDist {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D D' : DataMap VA VS X) (s : Sequent VA VS) :
    |m.real (D.antecedentSet s) - m.real (D'.antecedentSet s)| ≤ dataDist m D D' := by
  have hsum_nonneg : 0 ≤ ∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x))) :=
    Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
  calc |m.real (D.antecedentSet s) - m.real (D'.antecedentSet s)|
      ≤ m.real (symmDiff (D.antecedentSet s) (D'.antecedentSet s)) :=
        abs_measureReal_sub_le_symmDiff m _ _
    _ ≤ ∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a))) :=
        measureReal_symmDiff_antecedentSet_le m D D' s
    _ ≤ (∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a)))) +
          (∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x)))) :=
        le_add_of_nonneg_right hsum_nonneg
    _ = dataDist m D D' := (dataDist_eq_add_sums m D D').symm

/-- Perturbation bound $|m(\bigcap_{a \in \Gamma} D(a) \cap \bigcup_{x \in \Delta} D(x)) -
m(\bigcap_{a \in \Gamma} D'(a) \cap \bigcup_{x \in \Delta} D'(x))| \le d_{\mathrm{data}}(D, D')$
on any finite measure space. -/
theorem abs_measureReal_inter_sub_le_dataDist {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D D' : DataMap VA VS X) (s : Sequent VA VS) :
    |m.real (D.antecedentSet s ∩ D.succedentSet s) -
        m.real (D'.antecedentSet s ∩ D'.succedentSet s)| ≤
      dataDist m D D' := by
  calc |m.real (D.antecedentSet s ∩ D.succedentSet s) -
          m.real (D'.antecedentSet s ∩ D'.succedentSet s)|
      ≤ m.real (symmDiff (D.antecedentSet s ∩ D.succedentSet s)
          (D'.antecedentSet s ∩ D'.succedentSet s)) :=
        abs_measureReal_sub_le_symmDiff m _ _
    _ ≤ m.real (symmDiff (D.antecedentSet s) (D'.antecedentSet s) ∪
          symmDiff (D.succedentSet s) (D'.succedentSet s)) :=
        MeasureTheory.measureReal_mono (symmDiff_inter_subset_union _ _ _ _)
    _ ≤ m.real (symmDiff (D.antecedentSet s) (D'.antecedentSet s)) +
          m.real (symmDiff (D.succedentSet s) (D'.succedentSet s)) :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ (∑ a : VA, m.real (symmDiff (D (.inl a)) (D' (.inl a)))) +
          (∑ x : VS, m.real (symmDiff (D (.inr x)) (D' (.inr x)))) :=
        add_le_add (measureReal_symmDiff_antecedentSet_le m D D' s)
          (measureReal_symmDiff_succedentSet_le m D D' s)
    _ = dataDist m D D' := (dataDist_eq_add_sums m D D').symm

private lemma abs_div_sub_div_le_of_le {p q p' q' lb : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hlb0 : 0 < lb) (hlbq : lb ≤ q) (hqq' : q ≤ q') :
    |p / q - p' / q'| ≤ (|p - p'| + |q - q'|) / lb := by
  have hq0 : 0 < q := hlb0.trans_le hlbq
  have hq'0 : 0 < q' := hq0.trans_le hqq'
  have hId : p / q - p' / q' = (p / q) * ((q' - q) / q') - (p' - p) / q' := by
    field_simp [hq0.ne', hq'0.ne']
    ring
  have hpq0 : 0 ≤ p / q := div_nonneg hp0 hq0.le
  have hpq1 : p / q ≤ 1 := (div_le_one hq0).mpr hpq
  have hdq0 : 0 ≤ (q' - q) / q' := div_nonneg (sub_nonneg.mpr hqq') hq'0.le
  calc |p / q - p' / q'|
      = |(p / q) * ((q' - q) / q') - (p' - p) / q'| := by rw [hId]
    _ ≤ |(p / q) * ((q' - q) / q')| + |(p' - p) / q'| := abs_sub _ _
    _ = (p / q) * ((q' - q) / q') + |p' - p| / q' := by
        rw [abs_of_nonneg (mul_nonneg hpq0 hdq0), abs_div, abs_of_pos hq'0]
    _ ≤ 1 * ((q' - q) / q') + |p' - p| / q' := by
        gcongr
    _ = (|p - p'| + |q - q'|) / q' := by
        rw [one_mul, abs_sub_comm p p', abs_sub_comm q q',
          abs_of_nonneg (sub_nonneg.mpr hqq'), add_div, add_comm]
    _ ≤ (|p - p'| + |q - q'|) / lb :=
        div_le_div_of_nonneg_left (by positivity) hlb0 (hlbq.trans hqq')

private lemma abs_div_sub_div_le {p q p' q' lb : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hp'0 : 0 ≤ p') (hp'q' : p' ≤ q') (hlb0 : 0 < lb) (hlbq : lb ≤ q) (hlbq' : lb ≤ q') :
    |p / q - p' / q'| ≤ (|p - p'| + |q - q'|) / lb := by
  rcases le_total q q' with hqq' | hq'q
  · exact abs_div_sub_div_le_of_le hp0 hpq hlb0 hlbq hqq'
  · rw [abs_sub_comm, abs_sub_comm p p', abs_sub_comm q q']
    exact abs_div_sub_div_le_of_le hp'0 hp'q' hlb0 hlbq' hq'q

/-- Explicit Lipschitz bound on `sequentBirthTime` for any sequent in the common significant
sequent set $(\mathcal{F}_\delta(D))_1 = (\mathcal{F}_\delta(D'))_1$ of two $\varepsilon$-granular
data maps on a probability space. -/
theorem abs_sequentBirthTime_sub_le_two_div {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {D D' : DataMap VA VS X} (hD : IsGranular m ε D) (hD' : IsGranular m ε D')
    (hEq : (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne)
    {s : Sequent VA VS} (hs : s ∈ (filtrationDelta m δ D).sets unitOne) :
    |sequentBirthTime m D s - sequentBirthTime m D' s| ≤
      (2 / (δ * ε)) * dataDist m D D' := by
  have hsD : s ∈ significantSequents m δ D := by
    simpa using hs
  have hsD' : s ∈ significantSequents m δ D' := by
    have hs' : s ∈ (filtrationDelta m δ D').sets unitOne := hEq ▸ hs
    simpa using hs'
  have hlb0 : 0 < δ * ε := mul_pos hδ₀ hε₀
  have hq_ge : δ * ε ≤ m.real (D.antecedentSet s) :=
    mul_le_measureReal_antecedentSet_of_mem_significantSequents m hε₀ hε₁ hδ₀ hδ₁ hD hsD
  have hq'_ge : δ * ε ≤ m.real (D'.antecedentSet s) :=
    mul_le_measureReal_antecedentSet_of_mem_significantSequents m hε₀ hε₁ hδ₀ hδ₁ hD' hsD'
  have hq_pos : 0 < m.real (D.antecedentSet s) := hlb0.trans_le hq_ge
  have hq'_pos : 0 < m.real (D'.antecedentSet s) := hlb0.trans_le hq'_ge
  rw [sequentBirthTime_eq_one_sub_div m D s hq_pos,
    sequentBirthTime_eq_one_sub_div m D' s hq'_pos]
  have hsub : (1 - m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s)) -
      (1 - m.real (D'.antecedentSet s ∩ D'.succedentSet s) / m.real (D'.antecedentSet s)) =
      -(m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) -
        m.real (D'.antecedentSet s ∩ D'.succedentSet s) / m.real (D'.antecedentSet s)) := by
    ring
  rw [hsub, abs_neg]
  calc |m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) -
          m.real (D'.antecedentSet s ∩ D'.succedentSet s) / m.real (D'.antecedentSet s)|
      ≤ (|m.real (D.antecedentSet s ∩ D.succedentSet s) -
            m.real (D'.antecedentSet s ∩ D'.succedentSet s)| +
          |m.real (D.antecedentSet s) - m.real (D'.antecedentSet s)|) / (δ * ε) :=
        abs_div_sub_div_le MeasureTheory.measureReal_nonneg
          (MeasureTheory.measureReal_mono Set.inter_subset_left)
          MeasureTheory.measureReal_nonneg
          (MeasureTheory.measureReal_mono Set.inter_subset_left)
          hlb0 hq_ge hq'_ge
    _ ≤ (dataDist m D D' + dataDist m D D') / (δ * ε) :=
        div_le_div_of_nonneg_right
          (add_le_add (abs_measureReal_inter_sub_le_dataDist m D D' s)
            (abs_measureReal_antecedentSet_sub_le_dataDist m D D' s))
          hlb0.le
    _ = (2 / (δ * ε)) * dataDist m D D' := by ring

/-- Repaired birth-time stability lemma: on any probability space $(X, m)$ with $0 < \varepsilon,
\delta \le 1$, there exists a constant $C > 0$ (depending only on $\varepsilon, \delta$) such that
for any two $\varepsilon$-granular data maps $D, D'$ having the same significant sequents
$(\mathcal{F}_\delta(D))_1 = (\mathcal{F}_\delta(D'))_1$ and every
$s \in (\mathcal{F}_\delta(D))_1$, $|t(s, D) - t(s, D')| \le C \cdot d_{\mathrm{data}}(D, D')$. -/
theorem abs_sequentBirthTime_sub_le {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C > 0, ∀ D D' : DataMap VA VS X,
      IsGranular m ε D → IsGranular m ε D' →
      (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne →
      ∀ s ∈ (filtrationDelta m δ D).sets unitOne,
        |sequentBirthTime m D s - sequentBirthTime m D' s| ≤ C * dataDist m D D' :=
  ⟨2 / (δ * ε), by positivity, fun _ _ hD hD' hEq _ hs ↦
    abs_sequentBirthTime_sub_le_two_div m hε₀ hε₁ hδ₀ hδ₁ hD hD' hEq hs⟩

/-! ### Unit-interval counterexample when the significance membership hypothesis is omitted -/

private lemma unitInterval_volume_real_Iic (x : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (Set.Iic x) = (x : ℝ) := by
  rw [MeasureTheory.measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal x.2.1]

private lemma unitInterval_volume_real_Icc {x y : Set.Icc (0 : ℝ) 1} (hxy : x ≤ y) :
    MeasureTheory.volume.real (Set.Icc x y) = (y : ℝ) - (x : ℝ) := by
  have hsub : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr hxy
  rw [MeasureTheory.measureReal_def, unitInterval.volume_Icc, ENNReal.toReal_ofReal hsub]

private lemma unitInterval_volume_real_Ioi (x : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (Set.Ioi x) = 1 - (x : ℝ) := by
  have hsub : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
  rw [MeasureTheory.measureReal_def, unitInterval.volume_Ioi, ENNReal.toReal_ofReal hsub]

private lemma unitInterval_volume_real_Ici (x : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (Set.Ici x) = 1 - (x : ℝ) := by
  have hsub : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
  rw [MeasureTheory.measureReal_def, unitInterval.volume_Ici, ENNReal.toReal_ofReal hsub]

/-- On the unit-interval probability space `X = Set.Icc (0 : ℝ) 1` equipped with standard Lebesgue
probability measure `MeasureTheory.volume` (`Measure.comap Subtype.val MeasureTheory.volume`),
with `VA = Fin 2`, `VS = Fin 1`, `ε = 1 / 4`, and `δ = 1 / 2`, there is no constant `C > 0` such
that for all `ε`-granular data maps `D, D'` satisfying
`(filtrationDelta MeasureTheory.volume δ D).sets unitOne =
(filtrationDelta MeasureTheory.volume δ D').sets unitOne` and **all** sequents
`s : Sequent (Fin 2) (Fin 1)` (without `s ∈ (filtrationDelta MeasureTheory.volume δ D).sets
unitOne`), `|sequentBirthTime MeasureTheory.volume D s -
sequentBirthTime MeasureTheory.volume D' s| ≤ C * dataDist MeasureTheory.volume D D'`. -/
theorem not_forall_sequent_abs_sequentBirthTime_sub_le :
    ¬ ∃ C > 0, ∀ D D' : DataMap (Fin 2) (Fin 1) (Set.Icc (0 : ℝ) 1),
      IsGranular MeasureTheory.volume (1 / 4) D →
      IsGranular MeasureTheory.volume (1 / 4) D' →
      (filtrationDelta MeasureTheory.volume (1 / 2) D).sets unitOne =
        (filtrationDelta MeasureTheory.volume (1 / 2) D').sets unitOne →
      ∀ s : Sequent (Fin 2) (Fin 1),
        |sequentBirthTime MeasureTheory.volume D s -
            sequentBirthTime MeasureTheory.volume D' s| ≤
          C * dataDist MeasureTheory.volume D D' := by
  rintro ⟨C, hCpos, hbound⟩
  let η : ℝ := min (1 / 20) (1 / (2 * C))
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη20 : η ≤ 1 / 20 := min_le_left _ _
  have hηC : η ≤ 1 / (2 * C) := min_le_right _ _
  have hCη : C * η ≤ 1 / 2 := by
    calc C * η ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hηC hCpos.le
      _ = 1 / 2 := by field_simp [hCpos.ne']
  let uLow : Set.Icc (0 : ℝ) 1 := ⟨1 / 3 - η, ⟨by linarith, by linarith⟩⟩
  let uThird : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  let uTwoThirds : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
  have hLowThird : uLow ≤ uThird := Subtype.mk_le_mk.mpr (by linarith)
  have hLowTwoThirds : uLow ≤ uTwoThirds := Subtype.mk_le_mk.mpr (by linarith)
  have hThirdTwoThirds : uThird ≤ uTwoThirds := Subtype.mk_le_mk.mpr (by norm_num)
  let D : DataMap (Fin 2) (Fin 1) (Set.Icc (0 : ℝ) 1) :=
    { toFun := fun
        | .inl 0 => Set.Iic uThird
        | .inl 1 => Set.Icc uLow uTwoThirds
        | .inr 0 => Set.Ioi uThird
      measurableSet' := fun
        | .inl 0 => measurableSet_Iic
        | .inl 1 => measurableSet_Icc
        | .inr 0 => measurableSet_Ioi }
  let D' : DataMap (Fin 2) (Fin 1) (Set.Icc (0 : ℝ) 1) :=
    { toFun := fun
        | .inl 0 => Set.Iic uThird
        | .inl 1 => Set.Icc uLow uTwoThirds
        | .inr 0 => Set.Ici uLow
      measurableSet' := fun
        | .inl 0 => measurableSet_Iic
        | .inl 1 => measurableSet_Icc
        | .inr 0 => measurableSet_Ici }
  have hInlEq : ∀ a : Fin 2, D (.inl a) = D' (.inl a) := by
    intro a
    fin_cases a <;> rfl
  have hGranD : IsGranular MeasureTheory.volume (1 / 4) D := by
    rw [isGranular_iff]
    constructor
    · intro a
      fin_cases a
      · change (1 / 4 : ℝ) < MeasureTheory.volume.real (Set.Iic uThird)
        rw [unitInterval_volume_real_Iic]
        norm_num [uThird]
      · change (1 / 4 : ℝ) < MeasureTheory.volume.real (Set.Icc uLow uTwoThirds)
        rw [unitInterval_volume_real_Icc hLowTwoThirds]
        change (1 / 4 : ℝ) < 2 / 3 - (1 / 3 - η)
        linarith
    · intro x
      fin_cases x
      change (1 / 4 : ℝ) < MeasureTheory.volume.real (Set.Ioi uThird)
      rw [unitInterval_volume_real_Ioi]
      norm_num [uThird]
  have hGranD' : IsGranular MeasureTheory.volume (1 / 4) D' := by
    rw [isGranular_iff]
    constructor
    · intro a
      rw [← hInlEq a]
      exact hGranD.1 a
    · intro x
      fin_cases x
      change (1 / 4 : ℝ) < MeasureTheory.volume.real (Set.Ici uLow)
      rw [unitInterval_volume_real_Ici]
      change (1 / 4 : ℝ) < 1 - (1 / 3 - η)
      linarith
  have hSigEq : (filtrationDelta MeasureTheory.volume (1 / 2) D).sets unitOne =
      (filtrationDelta MeasureTheory.volume (1 / 2) D').sets unitOne := by
    rw [filtrationDelta_sets_unitOne, filtrationDelta_sets_unitOne]
    exact significantSequents_congr_inl MeasureTheory.volume (1 / 2) hInlEq
  have hSymmInr : symmDiff (Set.Ioi uThird) (Set.Ici uLow) = Set.Icc uLow uThird := by
    ext z
    simp only [Set.mem_symmDiff, Set.mem_Ioi, Set.mem_Ici, Set.mem_Icc, not_le, not_lt]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (hLowThird.trans_lt h1) (not_lt_of_ge h2.le)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h1, h2⟩
  have hDist : dataDist MeasureTheory.volume D D' = η := by
    rw [dataDist_eq_add_sums]
    have hSumA : (∑ a : Fin 2,
        MeasureTheory.volume.real (symmDiff (D (.inl a)) (D' (.inl a)))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hInlEq a, symmDiff_self, Set.bot_eq_empty, MeasureTheory.measureReal_empty]
    have hSumS : (∑ x : Fin 1,
        MeasureTheory.volume.real (symmDiff (D (.inr x)) (D' (.inr x)))) = η := by
      rw [Fin.sum_univ_one]
      change MeasureTheory.volume.real (symmDiff (Set.Ioi uThird) (Set.Ici uLow)) = η
      rw [hSymmInr, unitInterval_volume_real_Icc hLowThird]
      change (1 / 3 : ℝ) - (1 / 3 - η) = η
      ring
    rw [hSumA, hSumS, zero_add]
  let s : Sequent (Fin 2) (Fin 1) := ⟨{0, 1}, {0}⟩
  have hAntD : D.antecedentSet s = Set.Icc uLow uThird := by
    ext z
    rw [DataMap.antecedentSet_def]
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp,
      forall_eq, Set.mem_Icc]
    change z ∈ Set.Iic uThird ∧ z ∈ Set.Icc uLow uTwoThirds ↔ uLow ≤ z ∧ z ≤ uThird
    simp only [Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hThirdTwoThirds⟩⟩
  have hAntD' : D'.antecedentSet s = Set.Icc uLow uThird := by
    have hEqAnt : D'.antecedentSet s = D.antecedentSet s := by
      rw [DataMap.antecedentSet_def, DataMap.antecedentSet_def]
      exact Set.iInter₂_congr fun a _ ↦ (hInlEq a).symm
    exact hEqAnt.trans hAntD
  have hMeasAnt : MeasureTheory.volume.real (Set.Icc uLow uThird) = η := by
    rw [unitInterval_volume_real_Icc hLowThird]
    change (1 / 3 : ℝ) - (1 / 3 - η) = η
    ring
  have hSuccD : D.succedentSet s = Set.Ioi uThird := by
    ext z
    rw [DataMap.succedentSet_def]
    simp [s, D]
  have hSuccD' : D'.succedentSet s = Set.Ici uLow := by
    ext z
    rw [DataMap.succedentSet_def]
    simp [s, D']
  have hInterD : D.antecedentSet s ∩ D.succedentSet s = ∅ := by
    rw [hAntD, hSuccD]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h1 h2
    exact not_lt_of_ge h1.2 h2
  have hInterD' : D'.antecedentSet s ∩ D'.succedentSet s = Set.Icc uLow uThird := by
    rw [hAntD', hSuccD']
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1⟩⟩
  have hBirthD : sequentBirthTime MeasureTheory.volume D s = 1 := by
    have hposD : 0 < MeasureTheory.volume.real (D.antecedentSet s) := by
      rw [hAntD, hMeasAnt]
      exact hηpos
    rw [sequentBirthTime_eq_one_sub_div MeasureTheory.volume D s hposD, hInterD,
      MeasureTheory.measureReal_empty, zero_div, sub_zero]
  have hBirthD' : sequentBirthTime MeasureTheory.volume D' s = 0 := by
    have hposD' : 0 < MeasureTheory.volume.real (D'.antecedentSet s) := by
      rw [hAntD', hMeasAnt]
      exact hηpos
    rw [sequentBirthTime_eq_one_sub_div MeasureTheory.volume D' s hposD', hInterD', hAntD',
      hMeasAnt, div_self hηpos.ne', sub_self]
  have hInst := hbound D D' hGranD hGranD' hSigEq s
  rw [hBirthD, hBirthD', hDist, sub_zero, abs_one] at hInst
  linarith

/-! ### Persistence interval endpoint formulas and barcode stability -/

/-- When no strictly smaller sequent belongs to `significantSequents m δ D`, the persistence
interval of $s \in (\mathcal{F}_\delta(D))_1$ in `filtrationDelta m δ D` is the closed interval
$[t(s, D), 1]$. -/
theorem persistenceInterval_filtrationDelta_eq_Icc {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (δ : ℝ)
    (D : DataMap VA VS X) {s : Sequent VA VS} (hs : s ∈ significantSequents m δ D)
    (hmin : ∀ r ∈ significantSequents m δ D, ¬ r < s) :
    persistenceInterval (filtrationDelta m δ D) s =
      Set.Icc (sequentBirthTime m D s) 1 := by
  have hb : sequentBirthTime m D s ∈ Set.Icc (0 : ℝ) 1 := sequentBirthTime_mem_Icc m D s
  ext t
  rw [mem_persistenceInterval_iff]
  constructor
  · rintro ⟨ht, hst⟩
    rw [mem_minElements_iff_eq] at hst
    have hsFil : s ∈ (filtrationI m D).sets ⟨t, ht⟩ :=
      ((mem_filtrationDelta_sets_iff m δ D ⟨t, ht⟩ s).mp hst.1).1
    exact ⟨(mem_filtrationI_sets_iff_sequentBirthTime m D ⟨t, ht⟩ s).mp hsFil, ht.2⟩
  · rintro ⟨hbt, ht1⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, ht1⟩
    refine ⟨ht, ?_⟩
    rw [mem_minElements_iff_eq]
    refine ⟨?_, fun r hrt hrs ↦ ?_⟩
    · rw [mem_filtrationDelta_sets_iff, mem_filtrationI_sets_iff_sequentBirthTime]
      exact ⟨hbt, hs⟩
    · have hrSig : r ∈ significantSequents m δ D :=
        ((mem_filtrationDelta_sets_iff m δ D ⟨t, ht⟩ r).mp hrt).2
      by_contra hne
      exact hmin r hrSig (lt_of_le_of_ne hrs hne)

/-- When the finite set $K$ of strictly smaller $\delta$-significant sequents is nonempty, the
persistence interval of $s \in (\mathcal{F}_\delta(D))_1$ in `filtrationDelta m δ D` is the
half-open interval $[t(s, D), \min_{r \in K} t(r, D))$ (which is automatically empty whenever
$t(s, D) \ge \min_{r \in K} t(r, D)$). -/
theorem persistenceInterval_filtrationDelta_eq_Ico {VA VS X : Type*}
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (δ : ℝ)
    (D : DataMap VA VS X) {s : Sequent VA VS} (hs : s ∈ significantSequents m δ D)
    {K : Finset (Sequent VA VS)}
    (hK_mem : ∀ r, r ∈ K ↔ r ∈ significantSequents m δ D ∧ r < s) (hK : K.Nonempty) :
    persistenceInterval (filtrationDelta m δ D) s =
      Set.Ico (sequentBirthTime m D s) (K.inf' hK (sequentBirthTime m D)) := by
  have hb : sequentBirthTime m D s ∈ Set.Icc (0 : ℝ) 1 := sequentBirthTime_mem_Icc m D s
  have hd_le_one : K.inf' hK (sequentBirthTime m D) ≤ 1 := by
    rcases hK with ⟨r₀, hr₀⟩
    exact (Finset.inf'_le (sequentBirthTime m D) hr₀).trans (sequentBirthTime_mem_Icc m D r₀).2
  ext t
  rw [mem_persistenceInterval_iff]
  constructor
  · rintro ⟨ht, hst⟩
    rw [mem_minElements_iff_eq] at hst
    have hsFil : s ∈ (filtrationI m D).sets ⟨t, ht⟩ :=
      ((mem_filtrationDelta_sets_iff m δ D ⟨t, ht⟩ s).mp hst.1).1
    have hbt : sequentBirthTime m D s ≤ t :=
      (mem_filtrationI_sets_iff_sequentBirthTime m D ⟨t, ht⟩ s).mp hsFil
    have htd : t < K.inf' hK (sequentBirthTime m D) := by
      rw [Finset.lt_inf'_iff]
      intro r hrK
      rcases (hK_mem r).mp hrK with ⟨hrSig, hrlt⟩
      by_contra hnotlt
      have hrtI : r ∈ (filtrationI m D).sets ⟨t, ht⟩ :=
        (mem_filtrationI_sets_iff_sequentBirthTime m D ⟨t, ht⟩ r).mpr (le_of_not_gt hnotlt)
      have hrt : r ∈ (filtrationDelta m δ D).sets ⟨t, ht⟩ :=
        (mem_filtrationDelta_sets_iff m δ D ⟨t, ht⟩ r).mpr ⟨hrtI, hrSig⟩
      exact hrlt.ne (hst.2 r hrt hrlt.le)
    exact ⟨hbt, htd⟩
  · rintro ⟨hbt, htd⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, htd.le.trans hd_le_one⟩
    refine ⟨ht, ?_⟩
    rw [mem_minElements_iff_eq]
    refine ⟨?_, fun r hrt hrs ↦ ?_⟩
    · rw [mem_filtrationDelta_sets_iff, mem_filtrationI_sets_iff_sequentBirthTime]
      exact ⟨hbt, hs⟩
    · by_contra hne
      have hrlt : r < s := lt_of_le_of_ne hrs hne
      rcases (mem_filtrationDelta_sets_iff m δ D ⟨t, ht⟩ r).mp hrt with ⟨hrtI, hrSig⟩
      have hrK : r ∈ K := (hK_mem r).mpr ⟨hrSig, hrlt⟩
      have hd_le_r : K.inf' hK (sequentBirthTime m D) ≤ sequentBirthTime m D r :=
        Finset.inf'_le (sequentBirthTime m D) hrK
      have hr_le_t : sequentBirthTime m D r ≤ t :=
        (mem_filtrationI_sets_iff_sequentBirthTime m D ⟨t, ht⟩ r).mp hrtI
      exact not_lt_of_ge (hd_le_r.trans hr_le_t) htd

/-- Real Lebesgue measure of the symmetric difference of two closed intervals $[b, u]$ and
$[b', u]$ sharing their right endpoint is at most $|b - b'|$. -/
theorem volume_real_symmDiff_Icc_right_le (b b' u : ℝ) :
    MeasureTheory.volume.real (symmDiff (Set.Icc b u) (Set.Icc b' u)) ≤ |b - b'| := by
  have hsub : symmDiff (Set.Icc b u) (Set.Icc b' u) ⊆ Set.Icc (min b b') (max b b') := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨⟨hbx, hxu⟩, hnot⟩ | ⟨⟨hb'x, hxu⟩, hnot⟩
    · have hxb' : x < b' := lt_of_not_ge fun hb'x ↦ hnot ⟨hb'x, hxu⟩
      exact ⟨(min_le_left b b').trans hbx, hxb'.le.trans (le_max_right b b')⟩
    · have hxb : x < b := lt_of_not_ge fun hbx ↦ hnot ⟨hbx, hxu⟩
      exact ⟨(min_le_right b b').trans hb'x, hxb.le.trans (le_max_left b b')⟩
  have hfin : MeasureTheory.volume (Set.Icc (min b b') (max b b')) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  calc MeasureTheory.volume.real (symmDiff (Set.Icc b u) (Set.Icc b' u))
      ≤ MeasureTheory.volume.real (Set.Icc (min b b') (max b b')) :=
        MeasureTheory.measureReal_mono hsub hfin
    _ = max b b' - min b b' := Real.volume_real_Icc_of_le min_le_max
    _ = |b - b'| := (max_sub_min_eq_abs b b').trans (abs_sub_comm b' b)

/-- Real Lebesgue measure of the symmetric difference of any two half-open intervals $[b, d)$ and
$[b', d')$ is at most $|b - b'| + |d - d'|$ (including degenerate or empty intervals). -/
theorem volume_real_symmDiff_Ico_le (b d b' d' : ℝ) :
    MeasureTheory.volume.real (symmDiff (Set.Ico b d) (Set.Ico b' d')) ≤
      |b - b'| + |d - d'| := by
  have hsub : symmDiff (Set.Ico b d) (Set.Ico b' d') ⊆
      Set.Ico (min b b') (max b b') ∪ Set.Ico (min d d') (max d d') := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨⟨hbx, hxd⟩, hnot⟩ | ⟨⟨hb'x, hxd'⟩, hnot⟩
    · by_cases hb'x : b' ≤ x
      · have hd'x : d' ≤ x := le_of_not_gt fun hxd' ↦ hnot ⟨hb'x, hxd'⟩
        exact Or.inr ⟨(min_le_right d d').trans hd'x, hxd.trans_le (le_max_left d d')⟩
      · have hxb' : x < b' := lt_of_not_ge hb'x
        exact Or.inl ⟨(min_le_left b b').trans hbx, hxb'.trans_le (le_max_right b b')⟩
    · by_cases hbx : b ≤ x
      · have hdx : d ≤ x := le_of_not_gt fun hxd ↦ hnot ⟨hbx, hxd⟩
        exact Or.inr ⟨(min_le_left d d').trans hdx, hxd'.trans_le (le_max_right d d')⟩
      · have hxb : x < b := lt_of_not_ge hbx
        exact Or.inl ⟨(min_le_right b b').trans hb'x, hxb.trans_le (le_max_left b b')⟩
  have hfin1 : MeasureTheory.volume (Set.Ico (min b b') (max b b')) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hfin2 : MeasureTheory.volume (Set.Ico (min d d') (max d d')) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hfinU : MeasureTheory.volume
      (Set.Ico (min b b') (max b b') ∪ Set.Ico (min d d') (max d d')) ≠ ⊤ :=
    MeasureTheory.measure_union_ne_top hfin1 hfin2
  calc MeasureTheory.volume.real (symmDiff (Set.Ico b d) (Set.Ico b' d'))
      ≤ MeasureTheory.volume.real
          (Set.Ico (min b b') (max b b') ∪ Set.Ico (min d d') (max d d')) :=
        MeasureTheory.measureReal_mono hsub hfinU
    _ ≤ MeasureTheory.volume.real (Set.Ico (min b b') (max b b')) +
          MeasureTheory.volume.real (Set.Ico (min d d') (max d d')) :=
        MeasureTheory.measureReal_union_le _ _
    _ = (max b b' - min b b') + (max d d' - min d d') := by
        rw [Real.volume_real_Ico_of_le min_le_max, Real.volume_real_Ico_of_le min_le_max]
    _ = |b - b'| + |d - d'| := by
        rw [max_sub_min_eq_abs, abs_sub_comm b' b, max_sub_min_eq_abs, abs_sub_comm d' d]

private lemma abs_inf'_sub_inf'_le {α : Type*} (K : Finset α) (hK : K.Nonempty)
    (f g : α → ℝ) {M : ℝ} (hM : ∀ r ∈ K, |f r - g r| ≤ M) :
    |K.inf' hK f - K.inf' hK g| ≤ M := by
  rw [abs_sub_le_iff]
  constructor
  · have hle : K.inf' hK f - M ≤ K.inf' hK g := by
      refine Finset.le_inf' hK _ fun r hr ↦ ?_
      have h1 : K.inf' hK f ≤ f r := Finset.inf'_le f hr
      have h2 : f r - g r ≤ M := (abs_sub_le_iff.mp (hM r hr)).1
      linarith
    linarith
  · have hle : K.inf' hK g - M ≤ K.inf' hK f := by
      refine Finset.le_inf' hK _ fun r hr ↦ ?_
      have h1 : K.inf' hK g ≤ g r := Finset.inf'_le g hr
      have h2 : g r - f r ≤ M := (abs_sub_le_iff.mp (hM r hr)).2
      linarith
    linarith

/-- Explicit positive Lipschitz constant
$C(V_A, V_S, \varepsilon, \delta) = 2^{|V_A|} \cdot 2^{|V_S|} \cdot \frac{4}{\delta \cdot
\varepsilon}$ for sequent barcode stability, depending only on $|V_A|$, $|V_S|$, $\varepsilon$, and
$\delta$. -/
noncomputable def stabilityConst (VA VS : Type*) [Fintype VA] [Fintype VS] (ε δ : ℝ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card VA * (2 : ℝ) ^ Fintype.card VS) * (4 / (δ * ε))

/-- Unfolding lemma for `stabilityConst`. -/
theorem stabilityConst_def (VA VS : Type*) [Fintype VA] [Fintype VS] (ε δ : ℝ) :
    stabilityConst VA VS ε δ =
      ((2 : ℝ) ^ Fintype.card VA * (2 : ℝ) ^ Fintype.card VS) * (4 / (δ * ε)) := by
  rfl

/-- `stabilityConst VA VS ε δ` is strictly positive whenever $\varepsilon > 0$ and $\delta > 0$. -/
theorem stabilityConst_pos (VA VS : Type*) [Fintype VA] [Fintype VS] {ε δ : ℝ}
    (hε₀ : 0 < ε) (hδ₀ : 0 < δ) : 0 < stabilityConst VA VS ε δ := by
  rw [stabilityConst_def]
  positivity

/-- Explicit Lipschitz bound for `barcodeDist` between $\mathcal{F}_\delta(D)$ and
$\mathcal{F}_\delta(D')$ with constant `stabilityConst VA VS ε δ`. -/
theorem barcodeDist_filtrationDelta_le_stabilityConst {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {D D' : DataMap VA VS X} (hD : IsGranular m ε D) (hD' : IsGranular m ε D')
    (hEq : (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne) :
    barcodeDist (filtrationDelta m δ D) (filtrationDelta m δ D') ≤
      stabilityConst VA VS ε δ * dataDist m D D' := by
  classical
  let M : ℝ := (2 / (δ * ε)) * dataDist m D D'
  have hM_nonneg : 0 ≤ M := mul_nonneg (by positivity) (dataDist_nonneg m D D')
  have hSigEq : significantSequents m δ D = significantSequents m δ D' := by
    simpa only [filtrationDelta_sets_unitOne] using hEq
  have hBirthBound : ∀ r ∈ significantSequents m δ D,
      |sequentBirthTime m D r - sequentBirthTime m D' r| ≤ M := by
    intro r hr
    have hr1 : r ∈ (filtrationDelta m δ D).sets unitOne := by
      simpa only [filtrationDelta_sets_unitOne] using hr
    exact abs_sequentBirthTime_sub_le_two_div m hε₀ hε₁ hδ₀ hδ₁ hD hD' hEq hr1
  have hTerm : ∀ s : Sequent VA VS,
      MeasureTheory.volume.real
        (symmDiff (persistenceInterval (filtrationDelta m δ D) s)
          (persistenceInterval (filtrationDelta m δ D') s)) ≤
        (4 / (δ * ε)) * dataDist m D D' := by
    intro s
    by_cases hs : s ∈ significantSequents m δ D
    · have hs' : s ∈ significantSequents m δ D' := hSigEq ▸ hs
      let K : Finset (Sequent VA VS) :=
        Finset.univ.filter fun r ↦ r ∈ significantSequents m δ D ∧ r < s
      have hKD : ∀ r, r ∈ K ↔ r ∈ significantSequents m δ D ∧ r < s := by
        intro r
        simp [K]
      have hKD' : ∀ r, r ∈ K ↔ r ∈ significantSequents m δ D' ∧ r < s := by
        intro r
        rw [hKD, hSigEq]
      rcases K.eq_empty_or_nonempty with hKempty | hK
      · have hminD : ∀ r ∈ significantSequents m δ D, ¬ r < s := by
          intro r hr hrlt
          have hrK : r ∈ K := (hKD r).mpr ⟨hr, hrlt⟩
          rw [hKempty] at hrK
          exact Finset.notMem_empty r hrK
        have hminD' : ∀ r ∈ significantSequents m δ D', ¬ r < s := by
          rw [← hSigEq]
          exact hminD
        rw [persistenceInterval_filtrationDelta_eq_Icc m δ D hs hminD,
          persistenceInterval_filtrationDelta_eq_Icc m δ D' hs' hminD']
        calc MeasureTheory.volume.real
              (symmDiff (Set.Icc (sequentBirthTime m D s) 1)
                (Set.Icc (sequentBirthTime m D' s) 1))
            ≤ |sequentBirthTime m D s - sequentBirthTime m D' s| :=
              volume_real_symmDiff_Icc_right_le _ _ _
          _ ≤ M := hBirthBound s hs
          _ ≤ 2 * M := by linarith
          _ = (4 / (δ * ε)) * dataDist m D D' := by dsimp [M]; ring
      · rw [persistenceInterval_filtrationDelta_eq_Ico m δ D hs hKD hK,
          persistenceInterval_filtrationDelta_eq_Ico m δ D' hs' hKD' hK]
        have hdBound : |K.inf' hK (sequentBirthTime m D) -
            K.inf' hK (sequentBirthTime m D')| ≤ M :=
          abs_inf'_sub_inf'_le K hK _ _ fun r hrK ↦ hBirthBound r ((hKD r).mp hrK).1
        calc MeasureTheory.volume.real
              (symmDiff
                (Set.Ico (sequentBirthTime m D s) (K.inf' hK (sequentBirthTime m D)))
                (Set.Ico (sequentBirthTime m D' s) (K.inf' hK (sequentBirthTime m D'))))
            ≤ |sequentBirthTime m D s - sequentBirthTime m D' s| +
                |K.inf' hK (sequentBirthTime m D) - K.inf' hK (sequentBirthTime m D')| :=
              volume_real_symmDiff_Ico_le _ _ _ _
          _ ≤ M + M := add_le_add (hBirthBound s hs) hdBound
          _ = (4 / (δ * ε)) * dataDist m D D' := by dsimp [M]; ring
    · have hs1 : s ∉ (filtrationDelta m δ D).sets unitOne := by
        simpa only [filtrationDelta_sets_unitOne] using hs
      have hs1' : s ∉ (filtrationDelta m δ D').sets unitOne := hEq ▸ hs1
      rw [persistenceInterval_eq_empty_of_notMem_one hs1,
        persistenceInterval_eq_empty_of_notMem_one hs1', symmDiff_self, Set.bot_eq_empty,
        MeasureTheory.measureReal_empty]
      exact mul_nonneg (by positivity) (dataDist_nonneg m D D')
  calc barcodeDist (filtrationDelta m δ D) (filtrationDelta m δ D')
      ≤ ∑ _s : Sequent VA VS, (4 / (δ * ε)) * dataDist m D D' :=
        Finset.sum_le_sum fun s _ ↦ hTerm s
    _ = (Fintype.card (Sequent VA VS) : ℝ) * ((4 / (δ * ε)) * dataDist m D D') := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = stabilityConst VA VS ε δ * dataDist m D D' := by
        rw [card_sequent, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
          stabilityConst_def]
        ring

/-- Stability of sequent barcodes: for $0 < \varepsilon, \delta \le 1$ on any probability space
$(X, m)$, there exists a constant $C > 0$ (depending only on $|V_A|$, $|V_S|$, $\varepsilon$, and
$\delta$) such that for any two $\varepsilon$-granular data maps $D, D'$ whose restricted
filtrations $\mathcal{F}_\delta(D)$ and $\mathcal{F}_\delta(D')$ contain the same set of sequents,
$d_B(\mathcal{F}_\delta(D), \mathcal{F}_\delta(D')) \le C \cdot d_{\mathrm{data}}(D, D')$. -/
theorem barcodeDist_filtrationDelta_le {VA VS X : Type*} [Fintype VA] [Fintype VS]
    [MeasurableSpace X] (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C > 0, ∀ D D' : DataMap VA VS X,
      IsGranular m ε D → IsGranular m ε D' →
      (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne →
      barcodeDist (filtrationDelta m δ D) (filtrationDelta m δ D') ≤
        C * dataDist m D D' :=
  ⟨stabilityConst VA VS ε δ, stabilityConst_pos VA VS hε₀ hδ₀,
    fun _ _ hD hD' hEq ↦
      barcodeDist_filtrationDelta_le_stabilityConst m hε₀ hε₁ hδ₀ hδ₁ hD hD' hEq⟩

/-- Uniform-across-spaces form of sequent barcode stability: the Lipschitz constant $C > 0$
depends solely on $|V_A|$, $|V_S|$, $\varepsilon$, and $\delta$, and applies simultaneously across
all probability spaces $(X, m)$. -/
theorem exists_uniform_barcodeDist_filtrationDelta_le (VA VS : Type*) [Fintype VA] [Fintype VS]
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
      [MeasureTheory.IsProbabilityMeasure m] (D D' : DataMap VA VS X),
      IsGranular m ε D → IsGranular m ε D' →
      (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne →
      barcodeDist (filtrationDelta m δ D) (filtrationDelta m δ D') ≤
        C * dataDist m D D' :=
  ⟨stabilityConst VA VS ε δ, stabilityConst_pos VA VS hε₀ hδ₀,
    fun m _ _ _ hD hD' hEq ↦
      barcodeDist_filtrationDelta_le_stabilityConst m hε₀ hε₁ hδ₀ hδ₁ hD hD' hEq⟩

/-! ### Joint intended-domain non-vacuity of barcode stability -/

private def perturbedExampleFinset : Fin 2 ⊕ Fin 2 → Finset (Fin 5)
  | .inl 0 => {0, 1, 2, 3}
  | .inl 1 => {1, 2, 3, 4}
  | .inr 0 => {0, 1, 2, 3}
  | .inr 1 => {2, 3, 4}

/-- One-point succedent perturbation of `exampleDataMap` on `Fin 5` assigning $\{0, 1, 2, 3\}$ to
succedent variable $0$ while preserving all antecedent sets. -/
def perturbedExampleDataMap : DataMap (Fin 2) (Fin 2) (Fin 5) where
  toFun v := perturbedExampleFinset v
  measurableSet' _ := MeasurableSet.of_discrete

/-- Joint non-vacuity of `barcodeDist_filtrationDelta_le` on the five-point probability space
`(Fin 5, exampleMeasure)`: `exampleDataMap` and `perturbedExampleDataMap` are both $(1/2)$-granular,
share the exact same proper multi-element $(4/5)$-significant sequent set, and satisfy both
$d_{\mathrm{data}}(D, D') > 0$ and
$d_B(\mathcal{F}_{4/5}(D), \mathcal{F}_{4/5}(D')) > 0$. -/
theorem exists_nontrivial_stability_witness :
    ∃ (VA VS X : Type) (_ : Fintype VA) (_ : Fintype VS) (_ : MeasurableSpace X)
      (m : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure m)
      (ε δ : ℝ) (D D' : DataMap VA VS X),
      0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsGranular m ε D ∧ IsGranular m ε D' ∧
      (filtrationDelta m δ D).sets unitOne = (filtrationDelta m δ D').sets unitOne ∧
      (filtrationDelta m δ D).sets unitOne ≠ Set.univ ∧
      (∃ s₁ s₂ : Sequent VA VS, s₁ ≠ s₂ ∧
        s₁ ∈ (filtrationDelta m δ D).sets unitOne ∧
        s₂ ∈ (filtrationDelta m δ D).sets unitOne) ∧
      0 < dataDist m D D' ∧
      0 < barcodeDist (filtrationDelta m δ D) (filtrationDelta m δ D') := by
  let D := exampleDataMap
  let D' := perturbedExampleDataMap
  have hcoe0123 : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) = {0, 1, 2, 3} := by simp
  have hcoe1234 : (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = {1, 2, 3, 4} := by simp
  have hcoe012 : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) = {0, 1, 2} := by simp
  have hcoe234 : (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = {2, 3, 4} := by simp
  refine ⟨Fin 2, Fin 2, Fin 5, inferInstance, inferInstance, inferInstance,
    exampleMeasure, inferInstance, 1 / 2, 4 / 5, D, D',
    by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isGranular_iff]
    constructor
    · intro a
      fin_cases a
      · change (1 / 2 : ℝ) < exampleMeasure.real (exampleDataMap (.inl 0))
        rw [exampleDataMap_inl_zero, ← hcoe0123, exampleMeasure_real_coe_finset]
        norm_num
      · change (1 / 2 : ℝ) < exampleMeasure.real (exampleDataMap (.inl 1))
        rw [exampleDataMap_inl_one, ← hcoe1234, exampleMeasure_real_coe_finset]
        norm_num
    · intro x
      fin_cases x
      · change (1 / 2 : ℝ) < exampleMeasure.real (exampleDataMap (.inr 0))
        rw [exampleDataMap_inr_zero, ← hcoe012, exampleMeasure_real_coe_finset]
        norm_num
      · change (1 / 2 : ℝ) < exampleMeasure.real (exampleDataMap (.inr 1))
        rw [exampleDataMap_inr_one, ← hcoe234, exampleMeasure_real_coe_finset]
        norm_num
  · rw [isGranular_iff]
    constructor
    · intro a
      fin_cases a <;>
      · change (1 / 2 : ℝ) < exampleMeasure.real (perturbedExampleFinset _ : Set (Fin 5))
        rw [exampleMeasure_real_coe_finset]
        norm_num [perturbedExampleFinset]
    · intro x
      fin_cases x <;>
      · change (1 / 2 : ℝ) < exampleMeasure.real (perturbedExampleFinset _ : Set (Fin 5))
        rw [exampleMeasure_real_coe_finset]
        norm_num [perturbedExampleFinset]
  · rw [filtrationDelta_sets_unitOne, filtrationDelta_sets_unitOne]
    refine significantSequents_congr_inl exampleMeasure (4 / 5) fun a ↦ ?_
    fin_cases a
    · change exampleDataMap (.inl 0) = (perturbedExampleFinset (.inl 0) : Set (Fin 5))
      rw [exampleDataMap_inl_zero]
      simp [perturbedExampleFinset]
    · change exampleDataMap (.inl 1) = (perturbedExampleFinset (.inl 1) : Set (Fin 5))
      rw [exampleDataMap_inl_one]
      simp [perturbedExampleFinset]
  · intro hUniv
    let sBad : Sequent (Fin 2) (Fin 2) := ⟨{0, 1}, ∅⟩
    have hsBad : sBad ∈ (filtrationDelta exampleMeasure (4 / 5) D).sets unitOne :=
      hUniv.symm ▸ Set.mem_univ sBad
    rw [filtrationDelta_sets_unitOne, mem_significantSequents_iff] at hsBad
    have h0 : (4 / 5 : ℝ) <
        exampleMeasure.real (D.antecedentSet sBad) / exampleMeasure.real (D (.inl 0)) :=
      hsBad 0 (by simp [sBad])
    have hAntEq : D.antecedentSet sBad = (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext z
      rw [DataMap.antecedentSet_def]
      simp only [sBad, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp,
        forall_eq, D, exampleDataMap_inl_zero, exampleDataMap_inl_one]
      fin_cases z <;> decide
    have hInl0 : D (.inl 0) = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      change exampleDataMap (.inl 0) = _
      rw [exampleDataMap_inl_zero, hcoe0123]
    rw [hAntEq, hInl0, exampleMeasure_real_coe_finset, exampleMeasure_real_coe_finset] at h0
    norm_num at h0
  · refine ⟨⊥, ⟨∅, {0}⟩, ?_, ?_, ?_⟩
    · intro hEq
      have hS := congrArg Sequent.succedent hEq
      simp at hS
    · rw [filtrationDelta_sets_unitOne]
      exact bot_mem_significantSequents exampleMeasure (4 / 5) D
    · rw [filtrationDelta_sets_unitOne]
      exact mem_significantSequents_of_antecedent_eq_empty exampleMeasure (4 / 5) D rfl
  · have h3 : symmDiff (D (.inr 0)) (D' (.inr 0)) = (({3} : Finset (Fin 5)) : Set (Fin 5)) := by
      have hD0 : D (.inr 0) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        change exampleDataMap (.inr 0) = _
        rw [exampleDataMap_inr_zero, hcoe012]
      have hD'0 : D' (.inr 0) = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := rfl
      have hFin : symmDiff ({0, 1, 2} : Finset (Fin 5)) {0, 1, 2, 3} = {3} := by decide
      rw [hD0, hD'0, ← Finset.coe_symmDiff, hFin]
    have hpos3 : 0 < exampleMeasure.real (symmDiff (D (.inr 0)) (D' (.inr 0))) := by
      rw [h3, exampleMeasure_real_coe_finset]
      norm_num
    exact hpos3.trans_le (measureReal_symmDiff_le_dataDist exampleMeasure D D' (.inr 0))
  · let s₀ : Sequent (Fin 2) (Fin 2) := ⟨∅, {0}⟩
    have hs₀SigD : s₀ ∈ significantSequents exampleMeasure (4 / 5) D :=
      mem_significantSequents_of_antecedent_eq_empty exampleMeasure (4 / 5) D rfl
    have hs₀SigD' : s₀ ∈ significantSequents exampleMeasure (4 / 5) D' :=
      mem_significantSequents_of_antecedent_eq_empty exampleMeasure (4 / 5) D' rfl
    let K : Finset (Sequent (Fin 2) (Fin 2)) := {⊥}
    have hK : K.Nonempty := Finset.singleton_nonempty ⊥
    have hlt_iff_bot : ∀ r : Sequent (Fin 2) (Fin 2), r < s₀ ↔ r = ⊥ := by
      intro r
      rw [Sequent.lt_iff]
      constructor
      · rintro ⟨⟨hA, hS⟩, hstrict⟩
        have hrA : r.antecedent = ∅ := Finset.subset_empty.mp hA
        rcases hstrict with hA' | hS'
        · exact absurd hA' (Finset.not_ssubset_empty _)
        · have hrS : r.succedent = ∅ := Finset.ssubset_singleton_iff.mp hS'
          exact Sequent.ext hrA hrS
      · rintro rfl
        refine ⟨⟨Finset.empty_subset _, Finset.empty_subset _⟩, Or.inr ?_⟩
        simp [s₀]
    have hKD : ∀ r, r ∈ K ↔ r ∈ significantSequents exampleMeasure (4 / 5) D ∧ r < s₀ := by
      intro r
      rw [Finset.mem_singleton, hlt_iff_bot]
      exact ⟨fun h ↦ ⟨h ▸ bot_mem_significantSequents _ _ _, h⟩, And.right⟩
    have hKD' : ∀ r, r ∈ K ↔ r ∈ significantSequents exampleMeasure (4 / 5) D' ∧ r < s₀ := by
      intro r
      rw [Finset.mem_singleton, hlt_iff_bot]
      exact ⟨fun h ↦ ⟨h ▸ bot_mem_significantSequents _ _ _, h⟩, And.right⟩
    have hAntS₀D : D.antecedentSet s₀ = Set.univ := by
      rw [DataMap.antecedentSet_def]; simp [s₀]
    have hAntS₀D' : D'.antecedentSet s₀ = Set.univ := by
      rw [DataMap.antecedentSet_def]; simp [s₀]
    have hSuccS₀D : D.succedentSet s₀ = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext z; rw [DataMap.succedentSet_def]; simp [s₀, D, exampleDataMap_inr_zero]
    have hSuccS₀D' : D'.succedentSet s₀ = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext z
      rw [DataMap.succedentSet_def]
      simp [s₀, D', perturbedExampleDataMap, perturbedExampleFinset]
    have hBirthS₀D : sequentBirthTime exampleMeasure D s₀ = 2 / 5 := by
      have hpos : 0 < exampleMeasure.real (D.antecedentSet s₀) := by
        rw [hAntS₀D, MeasureTheory.probReal_univ]; norm_num
      rw [sequentBirthTime_eq_one_sub_div exampleMeasure D s₀ hpos, hAntS₀D, hSuccS₀D,
        Set.univ_inter, MeasureTheory.probReal_univ, exampleMeasure_real_coe_finset]
      norm_num
    have hBirthS₀D' : sequentBirthTime exampleMeasure D' s₀ = 1 / 5 := by
      have hpos : 0 < exampleMeasure.real (D'.antecedentSet s₀) := by
        rw [hAntS₀D', MeasureTheory.probReal_univ]; norm_num
      rw [sequentBirthTime_eq_one_sub_div exampleMeasure D' s₀ hpos, hAntS₀D', hSuccS₀D',
        Set.univ_inter, MeasureTheory.probReal_univ, exampleMeasure_real_coe_finset]
      norm_num
    have hIntD : persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D) s₀ =
        Set.Ico (2 / 5) 1 := by
      rw [persistenceInterval_filtrationDelta_eq_Ico exampleMeasure (4 / 5) D hs₀SigD hKD hK,
        hBirthS₀D]
      simp [K]
    have hIntD' : persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D') s₀ =
        Set.Ico (1 / 5) 1 := by
      rw [persistenceInterval_filtrationDelta_eq_Ico exampleMeasure (4 / 5) D' hs₀SigD' hKD' hK,
        hBirthS₀D']
      simp [K]
    have hSubIco : Set.Ico (1 / 5 : ℝ) (2 / 5) ⊆
        symmDiff (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D) s₀)
          (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D') s₀) := by
      rw [hIntD, hIntD']
      intro t ht
      rw [Set.mem_symmDiff]
      refine Or.inr ⟨⟨ht.1, ht.2.trans_le (by norm_num)⟩, fun htD ↦ ?_⟩
      linarith [ht.2, htD.1]
    have hFinSymm : MeasureTheory.volume
        (symmDiff (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D) s₀)
          (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D') s₀)) ≠ ⊤ :=
      MeasureTheory.measure_union_ne_top
        (MeasureTheory.measure_ne_top_of_subset Set.sdiff_subset
          (volume_persistenceInterval_ne_top _ _))
        (MeasureTheory.measure_ne_top_of_subset Set.sdiff_subset
          (volume_persistenceInterval_ne_top _ _))
    have hVolPos : (0 : ℝ) < MeasureTheory.volume.real
        (symmDiff (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D) s₀)
          (persistenceInterval (filtrationDelta exampleMeasure (4 / 5) D') s₀)) := by
      have h15 : (0 : ℝ) < MeasureTheory.volume.real (Set.Ico (1 / 5 : ℝ) (2 / 5)) := by
        rw [Real.volume_real_Ico_of_le (by norm_num)]
        norm_num
      exact h15.trans_le (MeasureTheory.measureReal_mono hSubIco hFinSymm)
    exact hVolPos.trans_le (volume_real_symmDiff_persistenceInterval_le_barcodeDist _ _ s₀)

end Papers.arxiv_2208_01450
