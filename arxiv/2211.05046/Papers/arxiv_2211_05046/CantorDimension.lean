module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Perfect
public import «Papers».arxiv_2211_05046.CurveComponents

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Orevkov's Cantor Set, Pole-Accumulation Closure, and Zero Hausdorff Dimension

This module formalizes the topological, exhaustion, pole-accumulation, and Hausdorff-dimension
properties of the set $C = \bigcap_{n \ge 1} \Delta_n \subseteq \overline{\mathbb{C}}$ in Sections
4.1, 4.3, and 4.4 of `arXiv:2211.05046v3`:

1. **Definition of $C$, pole inclusion, and compact exhaustion** (Section 4.1): `cantorSetC`,
   its complement identity $(C)^c = \bigcup_n K_n$, the pole-union inclusion
   $\bigcup_{n \ge 1} \gamma_n^{-1}(\{\infty\}) \subseteq C$, nonemptiness, strict exhaustion
   inclusions $K_n \subset \mathrm{int}(K_{n+1})$, openness of $C^c$, closedness and compactness
   of $C$, and absorption of compact subsets of $C^c$ into $\mathrm{int}(K_k)$.
2. **Pole accumulation, closure formula, Brouwer Cantor-set proof, and boundary** (Sections 4.1
   and 4.4): every point of $C$ is an accumulation point of $\bigcup_{n \ge 1}
   \gamma_n^{-1}(\{\infty\})$, yielding $C = \mathrm{cl}\left(\bigcup_{n \ge 1}
   \gamma_n^{-1}(\{\infty\})\right)$, perfectness, total disconnectedness, `IsCantorSet C` via
   Brouwer's theorem, density of $C^c$ in $\overline{\mathbb{C}}$, and $\partial(C^c) = C$.
3. **Zero Hausdorff $d$-measure and zero Hausdorff dimension** (Section 4.3): covering $C$ by the
   $k_{n+1}$ components of $\Delta_n$ of spherical diameter $< 1 / k_{n+1}^n$ proves
   $\mathcal{H}^d(C) = 0$ for every $d > 0$, hence $\dim_H(C) = 0$ on $\overline{\mathbb{C}}$ and
   on its finite trace in $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2211_05046.instMeasurableSpaceOnePointComplex`,
  `Papers.arxiv_2211_05046.instBorelSpaceOnePointComplex`.
* `Papers.arxiv_2211_05046.cantorSetC`,
  `Papers.arxiv_2211_05046.compl_cantorSetC_eq_iUnion_compactK`,
  `Papers.arxiv_2211_05046.iUnion_preimage_infty_subset_cantorSetC`,
  `Papers.arxiv_2211_05046.infty_mem_cantorSetC`, `Papers.arxiv_2211_05046.nonempty_cantorSetC`.
* `Papers.arxiv_2211_05046.compactK_ssubset_interior_succ`,
  `Papers.arxiv_2211_05046.compactK_mono`,
  `Papers.arxiv_2211_05046.deltaSet_antitone`,
  `Papers.arxiv_2211_05046.iUnion_interior_compactK_eq`,
  `Papers.arxiv_2211_05046.interior_iUnion_compactK_eq`,
  `Papers.arxiv_2211_05046.isOpen_compl_cantorSetC`,
  `Papers.arxiv_2211_05046.interior_compl_cantorSetC_eq`,
  `Papers.arxiv_2211_05046.isClosed_cantorSetC`,
  `Papers.arxiv_2211_05046.isCompact_cantorSetC`,
  `Papers.arxiv_2211_05046.exists_subset_interior_compactK_of_isCompact`.
* `Papers.arxiv_2211_05046.accPt_poles_of_mem_cantorSetC`,
  `Papers.arxiv_2211_05046.cantorSetC_eq_closure_iUnion_poles`,
  `Papers.arxiv_2211_05046.preperfect_cantorSetC`, `Papers.arxiv_2211_05046.perfect_cantorSetC`,
  `Papers.arxiv_2211_05046.isTotallyDisconnected_cantorSetC`,
  `Papers.arxiv_2211_05046.isCantorSet_cantorSetC`,
  `Papers.arxiv_2211_05046.dense_compl_cantorSetC`,
  `Papers.arxiv_2211_05046.frontier_compl_cantorSetC`.
* `Papers.arxiv_2211_05046.hausdorffMeasure_cantorSetC_eq_zero`,
  `Papers.arxiv_2211_05046.dimH_cantorSetC_eq_zero`,
  `Papers.arxiv_2211_05046.dimH_affine_cantorSetC_eq_zero`.

## Source correspondence

* Section 4.1 (`\label{defcant}`, `\label{cantordefinition}`, `\label{descr}`, `\label{closedc}`,
  conditions `\label{ne}`, `\label{per}`, `\label{com}`, `\label{td}`, `\label{met}`, `main.tex`
  lines 486–516): `cantorSetC`, `iUnion_preimage_infty_subset_cantorSetC`, `nonempty_cantorSetC`,
  `compactK_ssubset_interior_succ`, `iUnion_interior_compactK_eq`, `interior_iUnion_compactK_eq`,
  `interior_compl_cantorSetC_eq`, `isClosed_cantorSetC`, `isCompact_cantorSetC`,
  `perfect_cantorSetC`, `isTotallyDisconnected_cantorSetC`, `isCantorSet_cantorSetC`.
* Section 4.2 (`main.tex` line 543, normal exhaustion of $\overline{\mathbb{C}} \setminus C$):
  `exists_subset_interior_compactK_of_isCompact`, `frontier_compl_cantorSetC`.
* Section 4.3 (`main.tex` lines 589–610, zero Hausdorff $\varepsilon$-measure and Hausdorff
  dimension): `hausdorffMeasure_cantorSetC_eq_zero`, `dimH_cantorSetC_eq_zero`,
  `dimH_affine_cantorSetC_eq_zero`.
* Section 4.4 (`\label{lastdefinition}`, `main.tex` lines 624–634):
  `accPt_poles_of_mem_cantorSetC`, `cantorSetC_eq_closure_iUnion_poles`,
  `cantorSetC_eq_closure_iUnion_nat_poles`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold NNReal OnePoint Papers.arxiv_2211_05046

namespace Papers.arxiv_2211_05046

/-! ### 1. Scoped Borel measurable space on `OnePoint ℂ` -/

/-- Borel measurable space on the Riemann sphere `OnePoint ℂ`. -/
@[instance_reducible]
noncomputable def instMeasurableSpaceOnePointComplex : MeasurableSpace (OnePoint ℂ) :=
  borel (OnePoint ℂ)

scoped[Papers.arxiv_2211_05046] attribute [instance] instMeasurableSpaceOnePointComplex

/-- Compatibility of `instMeasurableSpaceOnePointComplex` with the topology on `OnePoint ℂ`. -/
theorem instBorelSpaceOnePointComplex : BorelSpace (OnePoint ℂ) :=
  ⟨rfl⟩

scoped[Papers.arxiv_2211_05046] attribute [instance] instBorelSpaceOnePointComplex

/-! ### 2. Definition of `cantorSetC`, basic set identities, and nonemptiness -/

/-- Intersection $C = \bigcap_{n \ge 0} \Delta_{n+1} \subseteq \overline{\mathbb{C}}$ of the
exterior preimage sets `deltaSet ε a R (n + 1)`. -/
noncomputable def cantorSetC (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) : Set (OnePoint ℂ) :=
  ⋂ n : ℕ, deltaSet ε a R (n + 1)

/-- Definitional unfolding of `cantorSetC`. -/
theorem cantorSetC_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    cantorSetC ε a R = ⋂ n : ℕ, deltaSet ε a R (n + 1) :=
  rfl

@[simp, grind =]
theorem mem_cantorSetC_iff {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {z : OnePoint ℂ} :
    z ∈ cantorSetC ε a R ↔ ∀ n : ℕ, z ∈ deltaSet ε a R (n + 1) :=
  Set.mem_iInter

/-- Membership in `cantorSetC ε a R` expressed over all positive indices `n ≥ 1`. -/
theorem mem_cantorSetC_iff_forall_ge_one {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {z : OnePoint ℂ} :
    z ∈ cantorSetC ε a R ↔ ∀ n : ℕ, 1 ≤ n → z ∈ deltaSet ε a R n := by
  rw [mem_cantorSetC_iff]
  refine ⟨fun h n hn1 ↦ ?_, fun h n ↦ h (n + 1) (Nat.le_add_left 1 n)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact h m

/-- Re-indexing `cantorSetC ε a R` as a bounded intersection over `n ≥ 1`. -/
theorem cantorSetC_eq_biInter_ge_one (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    cantorSetC ε a R = ⋂ (n : ℕ) (_ : 1 ≤ n), deltaSet ε a R n := by
  ext z
  simp only [mem_cantorSetC_iff_forall_ge_one, Set.mem_iInter]

/-- The complement of `cantorSetC ε a R` in `OnePoint ℂ` is the union of all `compactK ε a R n`. -/
theorem compl_cantorSetC_eq_iUnion_compactK (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    (cantorSetC ε a R)ᶜ = ⋃ n : ℕ, compactK ε a R n := by
  ext z
  simp only [cantorSetC_def, Set.compl_iInter, Set.mem_iUnion, Set.mem_compl_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by simpa [compactK_succ] using hn⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  cases n with
  | zero => simp [compactK_zero] at hn
  | succ m => exact ⟨m, by simpa [compactK_succ] using hn⟩

/-- Since `compactK ε a R 0 = ∅`, restricting the union of `compactK ε a R n` to `1 ≤ n` leaves it
unchanged. -/
theorem iUnion_ge_one_compactK_eq (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    (⋃ (n : ℕ) (_ : 1 ≤ n), compactK ε a R n) = ⋃ n : ℕ, compactK ε a R n := by
  ext z
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨n, _, hzn⟩ ↦ ⟨n, hzn⟩, fun ⟨n, hzn⟩ ↦ ?_⟩
  cases n with
  | zero => simp [compactK_zero] at hzn
  | succ m => exact ⟨m + 1, Nat.le_add_left 1 m, hzn⟩

private lemma gammaMap_eq_infty_of_le {ε : ℕ → ℝ} {a : ℕ → ℂ} {m k : ℕ} {z : OnePoint ℂ}
    (hinf : gammaMap ε a m z = ∞) (hmk : m ≤ k) :
    gammaMap ε a k z = ∞ := by
  induction hmk with
  | refl => exact hinf
  | @step l _ ih => rw [gammaMap_succ, ih, shearExt_infty]

/-- Restricting the union of pole sets `gammaMap ε a n ⁻¹' {∞}` to `1 ≤ n` leaves it unchanged. -/
theorem iUnion_ge_one_preimage_infty_eq (ε : ℕ → ℝ) (a : ℕ → ℂ) :
    (⋃ (n : ℕ) (_ : 1 ≤ n),
      gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) =
      ⋃ n : ℕ, gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, _, hzn⟩ ↦ ⟨n, hzn⟩, fun ⟨n, hzn⟩ ↦ ?_⟩
  exact ⟨max 1 n, le_max_left 1 n, gammaMap_eq_infty_of_le hzn (le_max_right 1 n)⟩

/-- The point at infinity `∞` of the Riemann sphere belongs to `cantorSetC ε a R`. -/
theorem infty_mem_cantorSetC (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    (∞ : OnePoint ℂ) ∈ cantorSetC ε a R := by
  rw [mem_cantorSetC_iff]
  intro n
  rw [mem_deltaSet_iff, gammaMap_infty]
  exact OnePoint.infty_notMem_image_coe

/-- `cantorSetC ε a R` is always nonempty. -/
theorem nonempty_cantorSetC (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    (cantorSetC ε a R).Nonempty :=
  ⟨∞, infty_mem_cantorSetC ε a R⟩

/-! ### 3. Exhaustion monotonicity, closedness, compactness, and pole inclusion -/

/-- Under step-by-step `HasPairOfPantsStep`, `deltaSet ε a R` is strictly decreasing on
`Set.Ici 1`. -/
theorem deltaSet_strictAntiOn {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    StrictAntiOn (deltaSet ε a R) (Set.Ici 1) := by
  intro m hm k hk hmk
  clear hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmk)
  induction d with
  | zero =>
    simpa only [Nat.add_zero] using
      ((hasPairOfPantsStep_def (hgen (m + 1)) hm le_rfl R).mp (hP m hm)).2.1
  | succ l ih =>
    have hl1 : 1 ≤ m + 1 + l := by omega
    rw [show m + 1 + (l + 1) = (m + 1 + l) + 1 by omega]
    exact (((hasPairOfPantsStep_def (hgen (m + 1 + l + 1)) hl1 le_rfl R).mp
      (hP (m + 1 + l) hl1)).2.1).trans (ih (by omega))

/-- Under step-by-step `HasPairOfPantsStep`, `deltaSet ε a R` is antitone on `Set.Ici 1`. -/
theorem deltaSet_antitone {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    AntitoneOn (deltaSet ε a R) (Set.Ici 1) :=
  (deltaSet_strictAntiOn hgen hP).antitoneOn

/-- Under step-by-step `HasPairOfPantsStep`, the union over all `n : ℕ` of the pole sets
`gammaMap ε a n ⁻¹' {∞}` is contained in `cantorSetC ε a R`. -/
theorem iUnion_nat_preimage_infty_subset_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (⋃ n : ℕ, gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) ⊆
      cantorSetC ε a R := by
  intro z hz
  obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp hz
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hzn
  rw [mem_cantorSetC_iff]
  intro m
  let k : ℕ := max (m + 1) n
  have hzk : gammaMap ε a k z = ∞ := gammaMap_eq_infty_of_le hzn (le_max_right (m + 1) n)
  have hdel_k : z ∈ deltaSet ε a R k := by
    rw [mem_deltaSet_iff, hzk]
    exact OnePoint.infty_notMem_image_coe
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hmk : m + 1 ≤ k := le_max_left (m + 1) n
  exact deltaSet_antitone hgen hP hm1 (hm1.trans hmk) hmk hdel_k

/-- Under step-by-step `HasPairOfPantsStep`, the union over `n ≥ 1` of the pole sets
`gammaMap ε a n ⁻¹' {∞}` is contained in `cantorSetC ε a R`. -/
theorem iUnion_preimage_infty_subset_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (⋃ (n : ℕ) (_ : 1 ≤ n),
      gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) ⊆
      cantorSetC ε a R := by
  rw [iUnion_ge_one_preimage_infty_eq]
  exact iUnion_nat_preimage_infty_subset_cantorSetC hgen hP

/-- Under step-by-step `HasPairOfPantsStep`, every compact piece `compactK ε a R n` is contained in
`interior (compactK ε a R (n + 1))`. -/
theorem compactK_subset_interior_succ {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R)
    (n : ℕ) :
    compactK ε a R n ⊆ interior (compactK ε a R (n + 1)) := by
  cases n with
  | zero => simp [compactK_zero]
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    exact ((hasPairOfPantsStep_def (hgen (m + 2)) hm1 le_rfl R).mp (hP (m + 1) hm1)).2.2.1.subset

/-- Under `HasPoleDiskDecomp` and `HasPairOfPantsStep`, every compact piece `compactK ε a R n` is
strictly contained in `interior (compactK ε a R (n + 1))`. -/
theorem compactK_ssubset_interior_succ {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R)
    (n : ℕ) :
    compactK ε a R n ⊂ interior (compactK ε a R (n + 1)) := by
  cases n with
  | zero => exact (hD 1 le_rfl).compactK_zero_ssubset_interior_one
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    exact ((hasPairOfPantsStep_def (hgen (m + 2)) hm1 le_rfl R).mp (hP (m + 1) hm1)).2.2.1

/-- Under `HasPoleDiskDecomp` and `HasPairOfPantsStep`, `compactK ε a R` is strictly increasing on
`ℕ`. -/
theorem compactK_strictMono {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    StrictMono (compactK ε a R) :=
  strictMono_nat_of_lt_succ fun n ↦
    (compactK_ssubset_interior_succ hgen hD hP n).trans_subset interior_subset

/-- Under step-by-step `HasPairOfPantsStep`, `compactK ε a R` is monotone on `ℕ`. -/
theorem compactK_mono {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    Monotone (compactK ε a R) :=
  monotone_nat_of_le_succ fun n ↦
    (compactK_subset_interior_succ hgen hP n).trans interior_subset

/-- The union of the interiors `interior (compactK ε a R n)` equals the union of `compactK ε a R n`
itself. -/
theorem iUnion_interior_compactK_eq {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (⋃ n : ℕ, interior (compactK ε a R n)) = ⋃ n : ℕ, compactK ε a R n :=
  Subset.antisymm (Set.iUnion_mono fun _ ↦ interior_subset)
    (Set.iUnion_subset fun n ↦ (compactK_subset_interior_succ hgen hP n).trans
      (Set.subset_iUnion (fun k ↦ interior (compactK ε a R k)) (n + 1)))

/-- The complement `(cantorSetC ε a R)ᶜ` is open in `OnePoint ℂ`. -/
theorem isOpen_compl_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    IsOpen (cantorSetC ε a R)ᶜ := by
  rw [compl_cantorSetC_eq_iUnion_compactK, ← iUnion_interior_compactK_eq hgen hP]
  exact isOpen_iUnion fun _ ↦ isOpen_interior

/-- The interior of `⋃ n, compactK ε a R n` equals `⋃ n, interior (compactK ε a R n)`. -/
theorem interior_iUnion_compactK_eq {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    interior (⋃ n : ℕ, compactK ε a R n) = ⋃ n : ℕ, interior (compactK ε a R n) := by
  rw [← compl_cantorSetC_eq_iUnion_compactK, (isOpen_compl_cantorSetC hgen hP).interior_eq,
    compl_cantorSetC_eq_iUnion_compactK, iUnion_interior_compactK_eq hgen hP]

/-- The interior of `(cantorSetC ε a R)ᶜ` equals `(cantorSetC ε a R)ᶜ`. -/
theorem interior_compl_cantorSetC_eq {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    interior (cantorSetC ε a R)ᶜ = (cantorSetC ε a R)ᶜ :=
  (isOpen_compl_cantorSetC hgen hP).interior_eq

/-- Under step-by-step `HasPairOfPantsStep`, `cantorSetC ε a R` is closed in `OnePoint ℂ`. -/
theorem isClosed_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    IsClosed (cantorSetC ε a R) :=
  isOpen_compl_iff.mp (isOpen_compl_cantorSetC hgen hP)

/-- Under step-by-step `HasPairOfPantsStep`, `cantorSetC ε a R` is compact in `OnePoint ℂ`. -/
theorem isCompact_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    IsCompact (cantorSetC ε a R) :=
  (isClosed_cantorSetC hgen hP).isCompact

/-- Normal exhaustion absorption: every compact subset `L ⊆ (cantorSetC ε a R)ᶜ` is contained in
`interior (compactK ε a R k)` (and hence in `compactK ε a R k`) for some `k ≥ 1`. -/
theorem exists_subset_interior_compactK_of_isCompact {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R)
    {L : Set (OnePoint ℂ)} (hL : IsCompact L) (hsub : L ⊆ (cantorSetC ε a R)ᶜ) :
    ∃ k : ℕ, 1 ≤ k ∧ L ⊆ interior (compactK ε a R k) ∧ L ⊆ compactK ε a R k := by
  have hcov : L ⊆ ⋃ n : ℕ, interior (compactK ε a R n) := by
    rwa [iUnion_interior_compactK_eq hgen hP, ← compl_cantorSetC_eq_iUnion_compactK]
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun n ↦ interior (compactK ε a R n))
    (fun _ ↦ isOpen_interior) hcov
  let k : ℕ := max 1 (s.sup id)
  have hLint : L ⊆ interior (compactK ε a R k) := by
    refine hs.trans (Set.iUnion₂_subset fun i hi ↦ interior_mono ?_)
    exact compactK_mono hgen hP ((Finset.le_sup (f := id) hi).trans (le_max_right 1 _))
  exact ⟨k, le_max_left 1 _, hLint, hLint.trans interior_subset⟩

/-! ### 4. Pole accumulation, closure characterization, Cantor-set theorem, and boundary -/

private lemma one_div_fibK_pow_le_half_pow {n : ℕ} (hn1 : 1 ≤ n) :
    1 / ((fibK (n + 1) : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ n := by
  have hfib2 : 2 ≤ fibK (n + 1) := two_le_fibK_of_two_le (Nat.succ_le_succ hn1)
  have hcast : (2 : ℝ) ≤ (fibK (n + 1) : ℝ) := by exact_mod_cast hfib2
  have hpow : (2 : ℝ) ^ n ≤ (fibK (n + 1) : ℝ) ^ n := pow_le_pow_left₀ zero_le_two hcast n
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hpow

private lemma tendsto_one_div_fibK_pow_atTop :
    Tendsto (fun n : ℕ ↦ 1 / ((fibK (n + 1) : ℝ) ^ n)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  exact one_div_fibK_pow_le_half_pow hn1

/-- Every point `z ∈ cantorSetC ε a R` is an accumulation point of the union of pole sets
`⋃ (n : ℕ) (_ : 1 ≤ n), gammaMap ε a n ⁻¹' {∞}`. -/
theorem accPt_poles_of_mem_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R)
    {z : OnePoint ℂ} (hz : z ∈ cantorSetC ε a R) :
    AccPt z (𝓟 (⋃ (n : ℕ) (_ : 1 ≤ n),
      gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))})) := by
  let P : Set (OnePoint ℂ) := ⋃ (n : ℕ) (_ : 1 ≤ n),
    gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 / ((fibK (n + 1) : ℝ) ^ n) < r :=
    (Filter.eventually_ge_atTop 1).and
      (tendsto_one_div_fibK_pow_atTop.eventually (gt_mem_nhds hr))
  obtain ⟨n, hn1, hdiam_r⟩ := hev.exists
  have hzn : z ∈ deltaSet ε a R n := mem_cantorSetC_iff_forall_ge_one.mp hz n hn1
  obtain ⟨_, _, _, hU_base, _, hunion, _⟩ := (hasPoleDiskDecomp_def (hgen n) hn1 le_rfl R).mp
    (hD n hn1)
  rw [hunion, Set.mem_iUnion₂] at hzn
  obtain ⟨p, hp, hzp⟩ := hzn
  have hp_mem_comp : p ∈ deltaPoleComponent ε a R n p := (hU_base p hp).2.2.1
  have hdiam_lt : Metric.diam (deltaPoleComponent ε a R n p) < r :=
    ((hU_base p hp).2.2.2).trans hdiam_r
  have hD1' : HasPoleDiskDecomp (hgen (n + 2)) (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ n + 2)
      R :=
    (hasPoleDiskDecomp_congr_prefix (hgen (n + 1)) (hgen (n + 2)) (by omega) le_rfl (by omega)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl).mp (hD (n + 1) (by omega))
  have hP0' : HasPairOfPantsStep (hgen (n + 2)) hn1 (by omega : n + 1 ≤ n + 2) R :=
    (hasPairOfPantsStep_congr_prefix (hgen (n + 1)) (hgen (n + 2)) hn1 le_rfl (by omega)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rfl rfl).mp (hP n hn1)
  have hp' : p ∈ gammaPoleFinset (hgen (n + 2)) (by omega : n ≤ n + 2) := by
    rwa [← gammaPoleFinset_congr_prefix (hgen n) (hgen (n + 2)) le_rfl (by omega)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  obtain ⟨q, hq_pol, hqp, hq_comp⟩ := exists_distinct_pole_in_component_add_two (hgen (n + 2))
    hn1 le_rfl hD1' (hD (n + 2) (by omega)) hP0' (hP (n + 1) (by omega)) hp'
  have hp_P : p ∈ P :=
    Set.mem_iUnion₂.mpr ⟨n, hn1, (mem_gammaPoleFinset_iff (hgen n) le_rfl).mp hp⟩
  have hq_P : q ∈ P :=
    Set.mem_iUnion₂.mpr ⟨n + 2, by omega,
      (mem_gammaPoleFinset_iff (hgen (n + 2)) le_rfl).mp hq_pol⟩
  have hbdd : Bornology.IsBounded (deltaPoleComponent ε a R n p) :=
    (Metric.isBounded_of_compactSpace (α := OnePoint ℂ)).subset (Set.subset_univ _)
  by_cases hzp_eq : z = p
  · subst hzp_eq
    have hdist : dist q z < r := (Metric.dist_le_diam_of_mem hbdd hq_comp hzp).trans_lt hdiam_lt
    exact ⟨q, ⟨hball hdist, hq_P⟩, hqp⟩
  · have hdist : dist p z < r :=
      (Metric.dist_le_diam_of_mem hbdd hp_mem_comp hzp).trans_lt hdiam_lt
    exact ⟨p, ⟨hball hdist, hp_P⟩, Ne.symm hzp_eq⟩

/-- Pole-closure characterization: `cantorSetC ε a R` equals the closure in `OnePoint ℂ` of
`⋃ (n : ℕ) (_ : 1 ≤ n), gammaMap ε a n ⁻¹' {∞}`. -/
theorem cantorSetC_eq_closure_iUnion_poles {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    cantorSetC ε a R = closure (⋃ (n : ℕ) (_ : 1 ≤ n),
      gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) :=
  Subset.antisymm
    (fun _ hz ↦
      mem_closure_iff_clusterPt.mpr (accPt_poles_of_mem_cantorSetC hgen hD hP hz).clusterPt)
    ((isClosed_cantorSetC hgen hP).closure_subset_iff.mpr
      (iUnion_preimage_infty_subset_cantorSetC hgen hP))

/-- Full-`ℕ` pole-closure characterization: `cantorSetC ε a R` equals the closure in `OnePoint ℂ`
of `⋃ n : ℕ, gammaMap ε a n ⁻¹' {∞}`. -/
theorem cantorSetC_eq_closure_iUnion_nat_poles {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    cantorSetC ε a R =
      closure (⋃ n : ℕ, gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) := by
  rw [← iUnion_ge_one_preimage_infty_eq, cantorSetC_eq_closure_iUnion_poles hgen hD hP]

/-- `cantorSetC ε a R` is dense-in-itself (`Preperfect`). -/
theorem preperfect_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    Preperfect (cantorSetC ε a R) := fun _ hz ↦
  (accPt_poles_of_mem_cantorSetC hgen hD hP hz).mono
    (Filter.principal_mono.mpr (iUnion_preimage_infty_subset_cantorSetC hgen hP))

/-- `cantorSetC ε a R` is a `Perfect` subset of `OnePoint ℂ` (closed with no isolated points). -/
theorem perfect_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    Perfect (cantorSetC ε a R) :=
  ⟨isClosed_cantorSetC hgen hP, preperfect_cantorSetC hgen hD hP⟩

/-- No singleton in the subspace `cantorSetC ε a R` is open. -/
theorem not_isOpen_singleton_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R)
    (x : cantorSetC ε a R) :
    ¬ IsOpen ({x} : Set (cantorSetC ε a R)) := by
  intro hopen
  obtain ⟨U, hUo, hpre⟩ := isOpen_induced_iff.mp hopen
  have hxU : (x : OnePoint ℂ) ∈ U := by
    have : x ∈ (Subtype.val : cantorSetC ε a R → OnePoint ℂ) ⁻¹' U := by simp [hpre]
    exact this
  obtain ⟨y, ⟨hyU, hyC⟩, hy_ne⟩ :=
    preperfect_iff_nhds.mp (preperfect_cantorSetC hgen hD hP) x.1 x.2 U (hUo.mem_nhds hxU)
  have hy_sub : (⟨y, hyC⟩ : cantorSetC ε a R) ∈ ({x} : Set (cantorSetC ε a R)) := by
    rw [← hpre]
    exact hyU
  exact hy_ne (congrArg Subtype.val (Set.mem_singleton_iff.mp hy_sub))

/-- Under step-by-step `HasPoleDiskDecomp`, `cantorSetC ε a R` is totally disconnected. -/
theorem isTotallyDisconnected_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R) :
    IsTotallyDisconnected (cantorSetC ε a R) := by
  intro s hs_sub hs_pre x hx y hy
  have hdist_le : ∀ n : ℕ, dist x y ≤ 1 / ((fibK (n + 2) : ℝ) ^ (n + 1)) := by
    intro n
    have hm1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hs_del : s ⊆ deltaSet ε a R (n + 1) := fun w hw ↦
      mem_cantorSetC_iff.mp (hs_sub hw) n
    obtain ⟨_, _, _, hU_base, _, hunion, _⟩ :=
      (hasPoleDiskDecomp_def (hgen (n + 1)) hm1 le_rfl R).mp (hD (n + 1) hm1)
    have hx_del : x ∈ deltaSet ε a R (n + 1) := hs_del hx
    rw [hunion, Set.mem_iUnion₂] at hx_del
    obtain ⟨p, hp, hxp⟩ := hx_del
    have hcomp_eq : connectedComponentIn (deltaSet ε a R (n + 1)) x =
        deltaPoleComponent ε a R (n + 1) p := by
      rw [deltaPoleComponent_def] at hxp ⊢
      exact (connectedComponentIn_eq hxp).symm
    have hs_comp : s ⊆ deltaPoleComponent ε a R (n + 1) p :=
      hcomp_eq ▸ hs_pre.subset_connectedComponentIn hx hs_del
    have hbdd : Bornology.IsBounded (deltaPoleComponent ε a R (n + 1) p) :=
      (Metric.isBounded_of_compactSpace (α := OnePoint ℂ)).subset (Set.subset_univ _)
    exact (Metric.dist_le_diam_of_mem hbdd (hs_comp hx) (hs_comp hy)).trans
      (hU_base p hp).2.2.2.le
  have htend : Tendsto (fun n : ℕ ↦ 1 / ((fibK (n + 2) : ℝ) ^ (n + 1))) atTop (𝓝 0) :=
    tendsto_one_div_fibK_pow_atTop.comp (tendsto_add_atTop_nat 1)
  have hle0 : dist x y ≤ 0 := ge_of_tendsto' htend hdist_le
  exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)

/-- Under `HasPoleDiskDecomp` and `HasPairOfPantsStep`, `cantorSetC ε a R` is a Cantor set
(homeomorphic to the ternary Cantor set `cantorSet`). -/
theorem isCantorSet_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    IsCantorSet (cantorSetC ε a R) :=
  isCantorSet_of_brouwer (nonempty_cantorSetC ε a R)
    (not_isOpen_singleton_cantorSetC hgen hD hP) (isCompact_cantorSetC hgen hP)
    (isTotallyDisconnected_cantorSetC hgen hD)

private lemma not_subset_of_isTotallyDisconnected_of_mem_open {s U : Set (OnePoint ℂ)}
    (hs : IsTotallyDisconnected s) (hU : IsOpen U) {w₀ : ℂ}
    (hw₀ : (w₀ : OnePoint ℂ) ∈ U) :
    ¬ U ⊆ s := by
  intro hUs
  have hU_aff : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_aff w₀ hw₀
  let B : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball w₀ r
  have hB_sub : B ⊆ s := (Set.image_subset_iff.mpr hball).trans hUs
  have hB_pre : IsPreconnected B :=
    (convex_ball w₀ r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub : B.Subsingleton := hs B hB_sub hB_pre
  let w₁ : ℂ := w₀ + ((r / 2 : ℝ) : ℂ)
  have hw₀_B : (w₀ : OnePoint ℂ) ∈ B := ⟨w₀, Metric.mem_ball_self hr, rfl⟩
  have hw₁_ball : w₁ ∈ Metric.ball w₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have hw₁_B : (w₁ : OnePoint ℂ) ∈ B := ⟨w₁, hw₁_ball, rfl⟩
  have heq : w₁ = w₀ := OnePoint.coe_injective (hsub hw₁_B hw₀_B)
  have h0 : ((r / 2 : ℝ) : ℂ) = 0 := sub_eq_zero.mp (by simpa [w₁] using congrArg (· - w₀) heq)
  have hr0 : (r / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
  linarith

/-- The complement `(cantorSetC ε a R)ᶜ` is dense in `OnePoint ℂ`. -/
theorem dense_compl_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R) :
    closure (cantorSetC ε a R)ᶜ = Set.univ := by
  have htd := isTotallyDisconnected_cantorSetC hgen hD
  refine Set.eq_univ_iff_forall.mpr fun z₀ ↦ mem_closure_iff.mpr fun U hU hz₀ ↦ ?_
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hUs : U ⊆ cantorSetC ε a R := fun x hxU ↦ by
    by_contra hxC
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxC⟩
  induction z₀ using OnePoint.rec with
  | coe w₀ => exact not_subset_of_isTotallyDisconnected_of_mem_open htd hU hz₀ hUs
  | infty =>
    obtain ⟨_, hK_comp⟩ := (OnePoint.isOpen_iff_of_mem hz₀).mp hU
    obtain ⟨M, hM⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK_comp.isBounded
    let w₀ : ℂ := ((max M 0 + 1 : ℝ) : ℂ)
    have hw₀_norm : M < ‖w₀‖ := by
      have hpos : 0 < max M 0 + 1 := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      linarith [le_max_left M 0]
    have hw₀_U : (w₀ : OnePoint ℂ) ∈ U := by
      by_contra hnot
      have hw₀_M : ‖w₀‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM hnot
      linarith
    exact not_subset_of_isTotallyDisconnected_of_mem_open htd hU hw₀_U hUs

/-- The topological frontier of `(cantorSetC ε a R)ᶜ` in `OnePoint ℂ` is `cantorSetC ε a R`. -/
theorem frontier_compl_cantorSetC {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    frontier (cantorSetC ε a R)ᶜ = cantorSetC ε a R := by
  rw [frontier, dense_compl_cantorSetC hgen hD, interior_compl_cantorSetC_eq hgen hP]
  ext z
  simp

/-! ### 5. Zero Hausdorff measure and zero Hausdorff dimension -/

private lemma fibK_mul_one_div_pow_rpow {m : ℕ} {d : ℝ} :
    (fibK (m + 2) : ℝ) * (1 / ((fibK (m + 2) : ℝ) ^ (m + 1))) ^ d =
      (fibK (m + 2) : ℝ) ^ (1 - d * ((m + 1 : ℕ) : ℝ)) := by
  set b : ℝ := (fibK (m + 2) : ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr (fibK_pos (m + 2))
  have h1 : 1 / (b ^ (m + 1)) = b ^ (-(((m + 1 : ℕ) : ℝ))) := by
    rw [one_div, ← Real.rpow_natCast b (m + 1), Real.rpow_neg hb.le]
  calc b * (1 / (b ^ (m + 1))) ^ d
      = b ^ (1 : ℝ) * (b ^ (-(((m + 1 : ℕ) : ℝ)))) ^ d := by
        rw [Real.rpow_one, h1]
    _ = b ^ (1 : ℝ) * b ^ (-(d * ((m + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_mul hb.le,
          show -(((m + 1 : ℕ) : ℝ)) * d = -(d * ((m + 1 : ℕ) : ℝ)) by ring]
    _ = b ^ (1 - d * ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hb, sub_eq_add_neg]

private lemma tendsto_fibK_rpow_sub_atTop {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m : ℕ ↦ (fibK (m + 2) : ℝ) ^ (1 - d * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hexp_bot : Tendsto (fun m : ℕ ↦ 1 - d * ((m + 1 : ℕ) : ℝ)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro B
    refine Filter.eventually_atTop.mpr ⟨⌈(1 - B) / d⌉₊, fun m hm ↦ ?_⟩
    have hm_cast : ((1 - B) / d : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hmul : 1 - B ≤ d * ((m + 1 : ℕ) : ℝ) := by
      have hd_le := mul_le_mul_of_nonneg_left hm_cast hd.le
      rw [mul_div_cancel₀ _ hd.ne'] at hd_le
      push_cast
      linarith
    linarith
  have htwo_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (1 - d * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp hexp_bot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_lim
    (Eventually.of_forall fun m ↦
      Real.rpow_nonneg (Nat.cast_nonneg (fibK (m + 2))) _) ?_
  filter_upwards [hexp_bot.eventually (eventually_le_atBot 0)] with m hexp_nonpos
  have hfib2 : (2 : ℝ) ≤ (fibK (m + 2) : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_fibK_of_two_le (Nat.le_add_left 2 m))
  exact Real.rpow_le_rpow_of_nonpos zero_lt_two hfib2 hexp_nonpos

/-- For every `d > 0`, the `d`-dimensional spherical Hausdorff measure of `cantorSetC ε a R`
is zero. -/
theorem hausdorffMeasure_cantorSetC_eq_zero {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R)
    {d : ℝ} (hd : 0 < d) :
    MeasureTheory.Measure.hausdorffMeasure d (cantorSetC ε a R) = 0 := by
  let ι : ℕ → Type := fun m ↦ ↥(gammaPoleFinset (hgen (m + 1)) le_rfl)
  let t : ∀ m : ℕ, ι m → Set (OnePoint ℂ) := fun m i ↦ deltaPoleComponent ε a R (m + 1) i.1
  let r : ℕ → ENNReal := fun m ↦ ENNReal.ofReal (1 / ((fibK (m + 2) : ℝ) ^ (m + 1)))
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_fibK_pow_atTop.comp (tendsto_add_atTop_nat 1))
  have ht_each : ∀ m : ℕ, ∀ i : ι m, Metric.ediam (t m i) ≤ r m := by
    intro m i
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    obtain ⟨_, _, _, hU_base, _⟩ :=
      (hasPoleDiskDecomp_def (hgen (m + 1)) hm1 le_rfl R).mp (hD (m + 1) hm1)
    have hbdd : Bornology.IsBounded (t m i) :=
      (Metric.isBounded_of_compactSpace (α := OnePoint ℂ)).subset (Set.subset_univ _)
    rw [← ENNReal.ofReal_toReal hbdd.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal (hU_base i.1 i.2).2.2.2.le
  have hcov_each : ∀ m : ℕ, cantorSetC ε a R ⊆ ⋃ i : ι m, t m i := by
    intro m z hz
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    obtain ⟨_, _, _, _, _, hunion, _⟩ :=
      (hasPoleDiskDecomp_def (hgen (m + 1)) hm1 le_rfl R).mp (hD (m + 1) hm1)
    have hzm : z ∈ deltaSet ε a R (m + 1) := mem_cantorSetC_iff.mp hz m
    rw [hunion, Set.mem_iUnion₂] at hzm
    obtain ⟨p, hp, hzp⟩ := hzm
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hzp⟩
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum d (cantorSetC ε a R)
    r hr t (Eventually.of_forall ht_each) (Eventually.of_forall hcov_each)
  let bound : ℕ → ENNReal := fun m ↦
    ENNReal.ofReal ((fibK (m + 2) : ℝ) ^ (1 - d * ((m + 1 : ℕ) : ℝ)))
  have hsum_le : ∀ m : ℕ, (∑ i : ι m, Metric.ediam (t m i) ^ d) ≤ bound m := by
    intro m
    have hcard : Fintype.card (ι m) = fibK (m + 2) := by
      rw [Fintype.card_coe, card_gammaPoleFinset]
    have h1_nonneg : 0 ≤ 1 / ((fibK (m + 2) : ℝ) ^ (m + 1)) := by
      have := fibK_pos (m + 2)
      positivity
    calc ∑ i : ι m, Metric.ediam (t m i) ^ d
        ≤ ∑ _i : ι m, (r m) ^ d :=
          Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (ht_each m i) hd.le
      _ = (Fintype.card (ι m) : ENNReal) * (r m) ^ d := by simp
      _ = ENNReal.ofReal (fibK (m + 2) : ℝ) *
            ENNReal.ofReal ((1 / ((fibK (m + 2) : ℝ) ^ (m + 1))) ^ d) := by
          rw [hcard, ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg h1_nonneg hd.le]
      _ = ENNReal.ofReal ((fibK (m + 2) : ℝ) *
            (1 / ((fibK (m + 2) : ℝ) ^ (m + 1))) ^ d) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ = bound m := by rw [fibK_mul_one_div_pow_rpow]
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_fibK_rpow_sub_atTop hd)
  have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ i : ι m, Metric.ediam (t m i) ^ d) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
      (fun _ ↦ zero_le) hsum_le
  exact le_zero_iff.mp (hmeas_le.trans_eq hsum_lim.liminf_eq)

/-- Under step-by-step `HasPoleDiskDecomp`, the Hausdorff dimension of `cantorSetC ε a R` in
`OnePoint ℂ` is zero. -/
theorem dimH_cantorSetC_eq_zero {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R) :
    dimH (cantorSetC ε a R) = 0 := by
  refine le_zero_iff.mp (dimH_le fun d hd_top ↦ ?_)
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
    exact False.elim (ENNReal.zero_ne_top
      ((hausdorffMeasure_cantorSetC_eq_zero hgen hD hd_pos).symm.trans hd_top))

/-- Under step-by-step `HasPoleDiskDecomp`, the finite trace `OnePoint.some ⁻¹' cantorSetC ε a R`
in `ℂ` has Hausdorff dimension zero. -/
theorem dimH_affine_cantorSetC_eq_zero {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hD : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPoleDiskDecomp (hgen n) hn1 le_rfl R) :
    dimH (OnePoint.some ⁻¹' cantorSetC ε a R) = 0 := by
  rw [dimH_preimage_some_eq, dimH_cantorSetC_eq_zero hgen hD]

end Papers.arxiv_2211_05046
