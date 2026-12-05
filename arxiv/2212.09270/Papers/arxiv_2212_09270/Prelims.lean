module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Yeshwanth Cherapanamjeri,
   Abhishek Shetty, Nikita Zhivotovskiy, "The One-Inclusion Graph Algorithm is not Always
   Optimal", arXiv:2212.09270 (v1), https://arxiv.org/abs/2212.09270. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Preliminaries: One-Inclusion Graphs, Star Sets, and the Indicator Class

This module formalizes the preliminary definitions, the Haussler–Littlestone–Warmuth orientation
theorem, the one-inclusion graph prediction algorithm, the leave-one-out out-degree bound, and
the integer singleton-indicator concept class from `arXiv:2212.09270v1` in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2212_09270.restrictToFinset`, `Papers.arxiv_2212_09270.proj`: restriction of
  binary hypotheses and projection $\mathcal{F}|_S$ of a hypothesis class onto a finite subset.
* `Papers.arxiv_2212_09270.Shatters`, `Papers.arxiv_2212_09270.HasVCDimLe`,
  `Papers.arxiv_2212_09270.HasVCDim`, `Papers.arxiv_2212_09270.vcDim`: shattering and
  Vapnik–Chervonenkis dimension.
* `Papers.arxiv_2212_09270.sampleSet`, `Papers.arxiv_2212_09270.predError`: set of unique
  sample points and prediction error $\mathrm{err}_P(h)$ under a measure $P$.
* `Papers.arxiv_2212_09270.IsStarSet`, `Papers.arxiv_2212_09270.StarSetWitness`,
  `Papers.arxiv_2212_09270.HasArbitraryStarSets`: star sets and classes with star sets of
  arbitrary size.
* `Papers.arxiv_2212_09270.oneInclusionGraphOfFamily`,
  `Papers.arxiv_2212_09270.oneInclusionGraph`, `Papers.arxiv_2212_09270.GraphOrientation`,
  `Papers.arxiv_2212_09270.OIGOrientation`, `Papers.arxiv_2212_09270.outDegree`,
  `Papers.arxiv_2212_09270.maxOutDegree`, `Papers.arxiv_2212_09270.OrientationRuleOn`,
  `Papers.arxiv_2212_09270.OrientationRule`, `Papers.arxiv_2212_09270.IsValidOrientationRule`:
  one-inclusion graphs, edge orientations, vertex/maximum out-degree, and valid orientation rules.
* `Papers.arxiv_2212_09270.exists_oigOrientation_maxOutDegree_le`: the
  Haussler–Littlestone–Warmuth theorem showing that every finite projection of a hypothesis class
  of VC dimension at most $d$ admits an orientation of maximum out-degree at most $d$.
* `Papers.arxiv_2212_09270.oigPredict`, `Papers.arxiv_2212_09270.card_looErrors_le_outDegree`:
  the one-inclusion graph prediction rule and its pointwise leave-one-out out-degree bound.
* `Papers.arxiv_2212_09270.indicatorClassInt`,
  `Papers.arxiv_2212_09270.closureOrientationInt`,
  `Papers.arxiv_2212_09270.badSingleEdgeOrientationInt`: the class $\mathcal{F}^{\mathrm{ind}}$
  of functions taking value `true` on at most one integer, its VC dimension $1$, its star sets,
  and the two valid orientations illustrated in the paper's overview figure.

## Source correspondence

* Section 2 (`prelims.tex:1-100`): problem setting, projections, shattering, VC dimension,
  Definition 2.1, Definition 2.2, Definition 2.3, out-degree and maximum
  out-degree (`prelims.tex:57-62`), Definition 2.4 (`prelims.tex:68-74`), Theorem 2.5
  (`\label{thm:hlw_out_degree}`, `prelims.tex:77-83`), Algorithm 1 (`\label{alg:OIG}`,
  `prelims.tex:84-100`).
* Section 1 and Section 1.1 (`intro.tex:30-35, 71-86, 119-136`, `figures/valid.tikz`,
  `figures/closure.tikz`): leave-one-out analysis and the indicator class
  $\mathcal{F}^{\mathrm{ind}}$ on $\mathbb{Z}$ with Figure 1 orientations.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped Sym2

namespace Papers.arxiv_2212_09270

variable {X : Type*}

/-! ### Section 2: Problem setting, projections, shattering, and VC dimension -/

/-- Restriction of a binary hypothesis `f : X → Bool` to a finite subset `S : Finset X`. -/
def restrictToFinset (S : Finset X) (f : X → Bool) : S → Bool := fun x ↦ f x.1

theorem restrictToFinset_def (S : Finset X) (f : X → Bool) :
    restrictToFinset S f = fun x ↦ f x.1 := rfl

@[simp, grind =]
theorem restrictToFinset_apply (S : Finset X) (f : X → Bool) (x : S) :
    restrictToFinset S f x = f x.1 := rfl

instance instDecidableEqFinsetFunBool (S : Finset X) : DecidableEq (S → Bool) :=
  Fintype.decidablePiFintype

/-- The projection $\mathcal{F}|_S$ of a hypothesis class `F : Set (X → Bool)` onto a finite set
`S : Finset X`, consisting of all labelings `S → Bool` realized by hypotheses in `F`. -/
noncomputable def proj (F : Set (X → Bool)) (S : Finset X) : Finset (S → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun g : S → Bool ↦ ∃ f ∈ F, restrictToFinset S f = g

theorem proj_def (F : Set (X → Bool)) (S : Finset X) :
    proj F S =
      let _ := Classical.propDecidable
      Finset.univ.filter fun g : S → Bool ↦ ∃ f ∈ F, restrictToFinset S f = g := rfl

@[simp, grind =]
theorem mem_proj_iff {F : Set (X → Bool)} {S : Finset X} {g : S → Bool} :
    g ∈ proj F S ↔ ∃ f ∈ F, restrictToFinset S f = g := by
  classical simp [proj]

theorem restrictToFinset_mem_proj {F : Set (X → Bool)} {f : X → Bool} (hf : f ∈ F)
    (S : Finset X) : restrictToFinset S f ∈ proj F S :=
  mem_proj_iff.mpr ⟨f, hf, rfl⟩

@[simp]
theorem proj_nonempty_iff {F : Set (X → Bool)} {S : Finset X} :
    (proj F S).Nonempty ↔ F.Nonempty := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨restrictToFinset S f, restrictToFinset_mem_proj hf S⟩⟩
  rcases mem_proj_iff.mp hg with ⟨f, hf, -⟩
  exact ⟨f, hf⟩

theorem proj_mono {F G : Set (X → Bool)} (hFG : F ⊆ G) (S : Finset X) :
    proj F S ⊆ proj G S := by
  intro g hg
  rcases mem_proj_iff.mp hg with ⟨f, hf, rfl⟩
  exact restrictToFinset_mem_proj (hFG hf) S

/-- A finite subset `S : Finset X` is shattered by `F : Set (X → Bool)` if the projection
`proj F S` realizes every function `S → Bool`. -/
def Shatters (F : Set (X → Bool)) (S : Finset X) : Prop :=
  let _ := Classical.propDecidable
  proj F S = Finset.univ

theorem shatters_def (F : Set (X → Bool)) (S : Finset X) :
    Shatters F S =
      (let _ := Classical.propDecidable
       proj F S = Finset.univ) := rfl

@[grind =]
theorem shatters_iff {F : Set (X → Bool)} {S : Finset X} :
    Shatters F S ↔ ∀ g : S → Bool, ∃ f ∈ F, restrictToFinset S f = g := by
  classical simp [Shatters, Finset.ext_iff]

@[simp]
theorem shatters_empty_iff {F : Set (X → Bool)} :
    Shatters F (∅ : Finset X) ↔ F.Nonempty := by
  rw [shatters_iff]
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ g ↦ ⟨f, hf, funext fun ⟨x, hx⟩ ↦
    False.elim (Finset.notMem_empty x hx)⟩⟩
  rcases h (fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)) with ⟨f, hf, -⟩
  exact ⟨f, hf⟩

theorem Shatters.nonempty {F : Set (X → Bool)} {S : Finset X} (h : Shatters F S) :
    F.Nonempty := by
  rcases shatters_iff.mp h (fun _ ↦ false) with ⟨f, hf, -⟩
  exact ⟨f, hf⟩

theorem Shatters.mono_right {F : Set (X → Bool)} {S T : Finset X} (hTS : T ⊆ S)
    (hS : Shatters F S) : Shatters F T := by
  classical
  rw [shatters_iff] at hS ⊢
  intro g
  let g' : S → Bool := fun x ↦ if hx : x.1 ∈ T then g ⟨x.1, hx⟩ else false
  rcases hS g' with ⟨f, hf, hfg⟩
  refine ⟨f, hf, funext fun ⟨x, hx⟩ ↦ ?_⟩
  simpa [g', hx] using congr_fun hfg ⟨x, hTS hx⟩

/-- A hypothesis class `F` has VC dimension at most `d` if every finite subset shattered by `F`
has cardinality at most `d`. -/
def HasVCDimLe (F : Set (X → Bool)) (d : ℕ) : Prop := ∀ S : Finset X, Shatters F S → S.card ≤ d

theorem hasVCDimLe_def (F : Set (X → Bool)) (d : ℕ) :
    HasVCDimLe F d = (∀ S : Finset X, Shatters F S → S.card ≤ d) := rfl

@[simp, grind =]
theorem hasVCDimLe_iff {F : Set (X → Bool)} {d : ℕ} :
    HasVCDimLe F d ↔ ∀ S : Finset X, Shatters F S → S.card ≤ d := Iff.rfl

theorem HasVCDimLe.mono {F : Set (X → Bool)} {d₁ d₂ : ℕ} (h : HasVCDimLe F d₁) (hd : d₁ ≤ d₂) :
    HasVCDimLe F d₂ := fun S hS ↦ (h S hS).trans hd

/-- A hypothesis class `F` has exact finite VC dimension `d` if every shattered finite set has
cardinality at most `d` and there exists a shattered finite set of cardinality `d`. -/
def HasVCDim (F : Set (X → Bool)) (d : ℕ) : Prop :=
  HasVCDimLe F d ∧ ∃ S : Finset X, S.card = d ∧ Shatters F S

theorem hasVCDim_def (F : Set (X → Bool)) (d : ℕ) :
    HasVCDim F d = (HasVCDimLe F d ∧ ∃ S : Finset X, S.card = d ∧ Shatters F S) := rfl

@[simp, grind =]
theorem hasVCDim_iff {F : Set (X → Bool)} {d : ℕ} :
    HasVCDim F d ↔ HasVCDimLe F d ∧ ∃ S : Finset X, S.card = d ∧ Shatters F S := Iff.rfl

theorem HasVCDim.hasVCDimLe {F : Set (X → Bool)} {d : ℕ} (h : HasVCDim F d) :
    HasVCDimLe F d := h.1

/-- The Vapnik–Chervonenkis dimension of `F`, defined as the supremum of cardinalities of finite
subsets of `X` shattered by `F`. -/
noncomputable def vcDim (F : Set (X → Bool)) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset X, S.card = k ∧ Shatters F S}

theorem vcDim_def (F : Set (X → Bool)) :
    vcDim F = sSup {k : ℕ | ∃ S : Finset X, S.card = k ∧ Shatters F S} := rfl

theorem HasVCDim.vcDim_eq {F : Set (X → Bool)} {d : ℕ} (h : HasVCDim F d) :
    vcDim F = d := by
  rw [vcDim]
  rcases h with ⟨hle, S, hcard, hshat⟩
  have hmem : d ∈ {k : ℕ | ∃ S : Finset X, S.card = k ∧ Shatters F S} := ⟨S, hcard, hshat⟩
  have hbdd : ∀ k ∈ {k : ℕ | ∃ S : Finset X, S.card = k ∧ Shatters F S}, k ≤ d := by
    rintro k ⟨T, rfl, hT⟩; exact hle T hT
  exact le_antisymm (csSup_le ⟨d, hmem⟩ hbdd) (le_csSup ⟨d, hbdd⟩ hmem)

/-- The training set $S \subseteq \mathcal{X}$ of unique elements observed in an $n$-tuple
training sample $\bar{S} = (X_1, \dots, X_n)$. -/
def sampleSet [DecidableEq X] {n : ℕ} (barS : Fin n → X) : Finset X := Finset.univ.image barS

theorem sampleSet_def [DecidableEq X] {n : ℕ} (barS : Fin n → X) :
    sampleSet barS = Finset.univ.image barS := rfl

@[simp, grind =]
theorem mem_sampleSet_iff [DecidableEq X] {n : ℕ} {barS : Fin n → X} {x : X} :
    x ∈ sampleSet barS ↔ ∃ i : Fin n, barS i = x := by simp [sampleSet]

theorem card_sampleSet_le [DecidableEq X] {n : ℕ} (barS : Fin n → X) :
    (sampleSet barS).card ≤ n := by
  simpa [sampleSet] using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := barS)

theorem one_le_card_sampleSet [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (barS : Fin n → X) :
    1 ≤ (sampleSet barS).card :=
  Finset.Nonempty.card_pos ⟨barS ⟨0, hn⟩, mem_sampleSet_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩

/-- The prediction error $\mathrm{err}_P(h) = P(h(X) \neq f^\star(X))$ of a hypothesis `h` with
respect to target hypothesis `fStar` under a distribution `P`. -/
noncomputable def predError [MeasurableSpace X] (P : Measure X) (fStar h : X → Bool) : ℝ :=
  P.real {x : X | h x ≠ fStar x}

theorem predError_def [MeasurableSpace X] (P : Measure X) (fStar h : X → Bool) :
    predError P fStar h = P.real {x : X | h x ≠ fStar x} := rfl

theorem predError_nonneg [MeasurableSpace X] (P : Measure X) (fStar h : X → Bool) :
    0 ≤ predError P fStar h := measureReal_nonneg

theorem predError_le_one [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (fStar h : X → Bool) : predError P fStar h ≤ 1 := measureReal_le_one

theorem predError_uniformOfFinset [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Finset X) (fStar h : X → Bool) :
    predError (Measure.uniformOfFinset A) fStar h =
      (#(A.filter fun x ↦ h x ≠ fStar x) : ℝ) / (#A : ℝ) := by
  rw [predError, measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp

/-! ### Star sets -/

/-- A finite subset `S : Finset X` is a star set for `F` if there is a center classifier `f₀ ∈ F`
and for every `x ∈ S` a leaf classifier `f ∈ F` that disagrees with `f₀` on `S` exclusively at
`x`. -/
def IsStarSet (F : Set (X → Bool)) (S : Finset X) : Prop :=
  ∃ f₀ ∈ F, ∀ x ∈ S, ∃ f ∈ F, ∀ y ∈ S, (f y ≠ f₀ y) ↔ y = x

theorem isStarSet_def (F : Set (X → Bool)) (S : Finset X) :
    IsStarSet F S = (∃ f₀ ∈ F, ∀ x ∈ S, ∃ f ∈ F, ∀ y ∈ S, (f y ≠ f₀ y) ↔ y = x) := rfl

@[simp, grind =]
theorem isStarSet_iff {F : Set (X → Bool)} {S : Finset X} :
    IsStarSet F S ↔ ∃ f₀ ∈ F, ∀ x ∈ S, ∃ f ∈ F, ∀ y ∈ S, (f y ≠ f₀ y) ↔ y = x := Iff.rfl

/-- An explicitly indexed star set of size `m` for `F`, consisting of `m` distinct points
`pts : Fin m ↪ X`, a center hypothesis `center ∈ F`, and `m` leaf hypotheses `leaf i ∈ F` such
that `leaf i` and `center` disagree at `pts j` if and only if `j = i`. -/
structure StarSetWitness (F : Set (X → Bool)) (m : ℕ) where
  /-- The `m` distinct domain elements `x₁, ..., xₘ` of the star set. -/
  pts : Fin m ↪ X
  /-- The center classifier `f₀ ∈ F`. -/
  center : X → Bool
  /-- The leaf classifiers `f₁, ..., fₘ ∈ F` witnessing the star set. -/
  leaf : Fin m → X → Bool
  center_mem : center ∈ F
  leaf_mem : ∀ i : Fin m, leaf i ∈ F
  disagree_iff : ∀ i j : Fin m, (leaf i (pts j) ≠ center (pts j)) ↔ j = i

/-- The underlying `m`-element `Finset X` of a `StarSetWitness`. -/
def starFinset {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) : Finset X :=
  Finset.univ.map W.pts

theorem starFinset_def {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) :
    starFinset W = Finset.univ.map W.pts := rfl

@[simp, grind =]
theorem card_starFinset {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) :
    (starFinset W).card = m := by simp [starFinset]

@[simp, grind =]
theorem mem_starFinset_iff {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) {x : X} :
    x ∈ starFinset W ↔ ∃ i : Fin m, W.pts i = x := by simp [starFinset]

theorem pts_mem_starFinset {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) (i : Fin m) :
    W.pts i ∈ starFinset W := (mem_starFinset_iff W).mpr ⟨i, rfl⟩

theorem StarSetWitness.isStarSet {F : Set (X → Bool)} {m : ℕ} (W : StarSetWitness F m) :
    IsStarSet F (starFinset W) := by
  refine ⟨W.center, W.center_mem, fun x hx ↦ ?_⟩
  rcases (mem_starFinset_iff W).mp hx with ⟨i, rfl⟩
  refine ⟨W.leaf i, W.leaf_mem i, fun y hy ↦ ?_⟩
  rcases (mem_starFinset_iff W).mp hy with ⟨j, rfl⟩
  rw [W.disagree_iff i j, W.pts.injective.eq_iff]

theorem IsStarSet.nonempty_witness {F : Set (X → Bool)} {S : Finset X} {m : ℕ}
    (hcard : S.card = m) (hstar : IsStarSet F S) :
    Nonempty (StarSetWitness F m) := by
  classical
  have hcard' : Fintype.card S = m := by simpa using hcard
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq hcard').symm
  let pts : Fin m ↪ X := ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij)⟩
  rcases hstar with ⟨f₀, hf₀, hleaf⟩
  choose leaf hleaf_mem hleaf_dis using fun i : Fin m ↦ hleaf (pts i) (e i).2
  refine ⟨⟨pts, f₀, leaf, hf₀, hleaf_mem, fun i j ↦ ?_⟩⟩
  rw [hleaf_dis i (pts j) (e j).2, pts.injective.eq_iff]

/-- A hypothesis class `F` has star sets of arbitrary size if for every natural number `n`, there
exists an `n`-element subset `S : Finset X` that is a star set for `F`. -/
def HasArbitraryStarSets (F : Set (X → Bool)) : Prop :=
  ∀ n : ℕ, ∃ S : Finset X, S.card = n ∧ IsStarSet F S

theorem hasArbitraryStarSets_def (F : Set (X → Bool)) :
    HasArbitraryStarSets F = (∀ n : ℕ, ∃ S : Finset X, S.card = n ∧ IsStarSet F S) := rfl

@[simp, grind =]
theorem hasArbitraryStarSets_iff {F : Set (X → Bool)} :
    HasArbitraryStarSets F ↔ ∀ n : ℕ, ∃ S : Finset X, S.card = n ∧ IsStarSet F S := Iff.rfl

theorem hasArbitraryStarSets_iff_nonempty_witness {F : Set (X → Bool)} :
    HasArbitraryStarSets F ↔ ∀ m : ℕ, Nonempty (StarSetWitness F m) := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · rcases h m with ⟨S, hcard, hstar⟩; exact hstar.nonempty_witness hcard
  · rcases h m with ⟨W⟩; exact ⟨starFinset W, card_starFinset W, W.isStarSet⟩

theorem HasArbitraryStarSets.nonempty_witness {F : Set (X → Bool)}
    (h : HasArbitraryStarSets F) (m : ℕ) : Nonempty (StarSetWitness F m) :=
  hasArbitraryStarSets_iff_nonempty_witness.mp h m

theorem StarSetWitness.shatters_singleton {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (i : Fin m) : Shatters F {W.pts i} := by
  rw [shatters_iff]
  intro g
  let x₀ : ({W.pts i} : Finset X) := ⟨W.pts i, Finset.mem_singleton_self _⟩
  by_cases hg : g x₀ = W.center (W.pts i)
  · refine ⟨W.center, W.center_mem, funext fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : (⟨y, hy⟩ : ({W.pts i} : Finset X)) = x₀ := Subtype.ext (Finset.mem_singleton.mp hy)
    rw [hy', restrictToFinset_apply, hg]
  · refine ⟨W.leaf i, W.leaf_mem i, funext fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : (⟨y, hy⟩ : ({W.pts i} : Finset X)) = x₀ := Subtype.ext (Finset.mem_singleton.mp hy)
    rw [hy', restrictToFinset_apply]
    have hne : W.leaf i (W.pts i) ≠ W.center (W.pts i) := (W.disagree_iff i i).mpr rfl
    revert hg hne
    cases g x₀ <;> cases W.center (W.pts i) <;> cases W.leaf i (W.pts i) <;> decide

theorem HasArbitraryStarSets.nonempty {F : Set (X → Bool)} (hstar : HasArbitraryStarSets F) :
    F.Nonempty := by
  rcases hstar.nonempty_witness 0 with ⟨W⟩
  exact ⟨W.center, W.center_mem⟩

theorem HasArbitraryStarSets.one_le_of_hasVCDimLe {F : Set (X → Bool)} {d : ℕ}
    (hstar : HasArbitraryStarSets F) (hvc : HasVCDimLe F d) : 1 ≤ d := by
  rcases hstar.nonempty_witness 1 with ⟨W⟩
  simpa using hvc {W.pts 0} (W.shatters_singleton 0)

/-! ### One-inclusion graphs, orientations, out-degree, and the Haussler–Littlestone–Warmuth
bound -/

/-- The one-inclusion graph on a finite family `A : Finset (S → Bool)` of boolean functions on
`S : Finset X`, with an undirected edge connecting two distinct functions if and only if their
Hamming distance is `1`. -/
def oneInclusionGraphOfFamily {S : Finset X} (A : Finset (S → Bool)) : SimpleGraph A where
  Adj u v := hammingDist u.1 v.1 = 1
  symm := by exact ⟨fun _ _ h ↦ by rwa [hammingDist_comm]⟩
  loopless := by exact ⟨fun u h ↦ by simp at h⟩

@[simp, grind =]
theorem oneInclusionGraphOfFamily_adj {S : Finset X} {A : Finset (S → Bool)} (u v : A) :
    (oneInclusionGraphOfFamily A).Adj u v ↔ hammingDist u.1 v.1 = 1 :=
  Iff.rfl

instance instDecidableRelOneInclusionGraphOfFamilyAdj {S : Finset X} (A : Finset (S → Bool)) :
    DecidableRel (oneInclusionGraphOfFamily A).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hammingDist u.1 v.1 = 1))

/-- The one-inclusion graph $\mathcal{G}(\mathcal{F}|_S)$ of a hypothesis class `F` projected onto
`S : Finset X`. -/
noncomputable def oneInclusionGraph (F : Set (X → Bool)) (S : Finset X) :
    SimpleGraph (proj F S) := oneInclusionGraphOfFamily (proj F S)

theorem oneInclusionGraph_def (F : Set (X → Bool)) (S : Finset X) :
    oneInclusionGraph F S = oneInclusionGraphOfFamily (proj F S) := rfl

@[simp, grind =]
theorem oneInclusionGraph_adj {F : Set (X → Bool)} {S : Finset X} (u v : proj F S) :
    (oneInclusionGraph F S).Adj u v ↔ hammingDist u.1 v.1 = 1 := Iff.rfl

noncomputable instance instDecidableRelOneInclusionGraphAdj (F : Set (X → Bool)) (S : Finset X) :
    DecidableRel (oneInclusionGraph F S).Adj :=
  instDecidableRelOneInclusionGraphOfFamilyAdj (proj F S)

/-- An orientation of a finite simple graph `G`, assigning to each edge `e ∈ G.edgeFinset` a head
vertex `head e ∈ e`. -/
@[ext]
structure GraphOrientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The head vertex selected for each edge of `G`. -/
  head : G.edgeFinset → V
  head_mem : ∀ e : G.edgeFinset, head e ∈ (e.1 : Sym2 V)

/-- An orientation $\sigma_S : E \to V$ of the one-inclusion graph $\mathcal{G}(\mathcal{F}|_S)$. -/
abbrev OIGOrientation (F : Set (X → Bool)) (S : Finset X) : Type _ :=
  GraphOrientation (oneInclusionGraph F S)

/-- The out-degree $\mathrm{out}(v; \sigma)$ of a vertex `v` in an oriented graph `σ`, defined as
the number of edges incident to `v` whose chosen head is not `v`. -/
def outDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : GraphOrientation G) (v : V) : ℕ :=
  #(Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e.1 : Sym2 V) ∧ σ.head e ≠ v)

theorem outDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : GraphOrientation G) (v : V) :
    outDegree σ v =
      #(Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e.1 : Sym2 V) ∧ σ.head e ≠ v) := rfl

/-- The maximum out-degree $\mathrm{out}(\sigma) = \max_{v \in V} \mathrm{out}(v; \sigma)$ of an
oriented graph `σ`. -/
def maxOutDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : GraphOrientation G) : ℕ :=
  Finset.univ.sup (outDegree σ)

theorem maxOutDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : GraphOrientation G) :
    maxOutDegree σ = Finset.univ.sup (outDegree σ) := rfl

theorem outDegree_le_maxOutDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : GraphOrientation G) (v : V) :
    outDegree σ v ≤ maxOutDegree σ :=
  Finset.le_sup (f := outDegree σ) (Finset.mem_univ v)

@[simp, grind =]
theorem maxOutDegree_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : GraphOrientation G} {k : ℕ} :
    maxOutDegree σ ≤ k ↔ ∀ v : V, outDegree σ v ≤ k := by simp [maxOutDegree]

/-- An orientation rule $\sigma = \{\sigma_S : S \in \mathcal{A}\}$ for a collection
`𝒜 : Set (Finset X)` of finite subsets of the domain. -/
def OrientationRuleOn (F : Set (X → Bool)) (𝒜 : Set (Finset X)) : Type _ :=
  ∀ S : 𝒜, OIGOrientation F S.1

/-- A global orientation rule $\sigma = \{\sigma_S : S \subseteq \mathcal{X} \text{ finite}\}$
assigning an orientation to the one-inclusion graph of every finite subset `S : Finset X`. -/
def OrientationRule (F : Set (X → Bool)) : Type _ := ∀ S : Finset X, OIGOrientation F S

/-- An orientation rule `σ` on a collection `𝒜` has uniform maximum out-degree at most `B` if
$\mathrm{out}(\sigma_S) \le B$ for every $S \in \mathcal{A}$. -/
def HasMaxOutDegreeLeOn (F : Set (X → Bool)) (𝒜 : Set (Finset X)) (B : ℕ)
    (σ : OrientationRuleOn F 𝒜) : Prop := ∀ S : 𝒜, maxOutDegree (σ S) ≤ B

@[simp, grind =]
theorem hasMaxOutDegreeLeOn_iff {F : Set (X → Bool)} {𝒜 : Set (Finset X)} {B : ℕ}
    {σ : OrientationRuleOn F 𝒜} :
    HasMaxOutDegreeLeOn F 𝒜 B σ ↔ ∀ S : 𝒜, maxOutDegree (σ S) ≤ B := Iff.rfl

/-- An orientation rule `σ` for `F` with VC dimension `d` is valid (with the paper's explicit
uniform bound $d + 1$ from the main construction) if $\mathrm{out}(\sigma_S) \le d + 1$ for every
finite subset `S : Finset X`. -/
def IsValidOrientationRule (F : Set (X → Bool)) (d : ℕ) (σ : OrientationRule F) : Prop :=
  ∀ S : Finset X, maxOutDegree (σ S) ≤ d + 1

theorem isValidOrientationRule_def (F : Set (X → Bool)) (d : ℕ) (σ : OrientationRule F) :
    IsValidOrientationRule F d σ = (∀ S : Finset X, maxOutDegree (σ S) ≤ d + 1) := rfl

@[simp, grind =]
theorem isValidOrientationRule_iff {F : Set (X → Bool)} {d : ℕ} {σ : OrientationRule F} :
    IsValidOrientationRule F d σ ↔ ∀ S : Finset X, maxOutDegree (σ S) ≤ d + 1 := Iff.rfl

/-- An orientation rule `σ` for `F` is strictly $d$-valid if $\mathrm{out}(\sigma_S) \le d$ for
every finite subset `S : Finset X`. -/
def IsStrictValidOrientationRule (F : Set (X → Bool)) (d : ℕ) (σ : OrientationRule F) : Prop :=
  ∀ S : Finset X, maxOutDegree (σ S) ≤ d

@[simp, grind =]
theorem isStrictValidOrientationRule_iff {F : Set (X → Bool)} {d : ℕ} {σ : OrientationRule F} :
    IsStrictValidOrientationRule F d σ ↔ ∀ S : Finset X, maxOutDegree (σ S) ≤ d := Iff.rfl

theorem IsStrictValidOrientationRule.isValidOrientationRule {F : Set (X → Bool)} {d : ℕ}
    {σ : OrientationRule F} (h : IsStrictValidOrientationRule F d σ) :
    IsValidOrientationRule F d σ := fun S ↦ (h S).trans (Nat.le_succ d)

/-- Extend a partial orientation rule `σ₀ : OrientationRuleOn F 𝒜` to a global
`OrientationRule F` using `defaultRule : OrientationRule F` outside `𝒜`. -/
noncomputable def extendOrientationRule {F : Set (X → Bool)} {𝒜 : Set (Finset X)}
    (σ₀ : OrientationRuleOn F 𝒜) (defaultRule : OrientationRule F) : OrientationRule F :=
  let _ := Classical.propDecidable
  fun S ↦ if hS : S ∈ 𝒜 then σ₀ ⟨S, hS⟩ else defaultRule S

@[simp]
theorem extendOrientationRule_of_mem {F : Set (X → Bool)} {𝒜 : Set (Finset X)}
    (σ₀ : OrientationRuleOn F 𝒜) (defaultRule : OrientationRule F) {S : Finset X} (hS : S ∈ 𝒜) :
    extendOrientationRule σ₀ defaultRule S = σ₀ ⟨S, hS⟩ := by simp [extendOrientationRule, hS]

@[simp]
theorem extendOrientationRule_of_notMem {F : Set (X → Bool)} {𝒜 : Set (Finset X)}
    (σ₀ : OrientationRuleOn F 𝒜) (defaultRule : OrientationRule F) {S : Finset X} (hS : S ∉ 𝒜) :
    extendOrientationRule σ₀ defaultRule S = defaultRule S := by simp [extendOrientationRule, hS]

theorem isValidOrientationRule_extendOrientationRule {F : Set (X → Bool)} {d : ℕ}
    {𝒜 : Set (Finset X)} (σ₀ : OrientationRuleOn F 𝒜) (defaultRule : OrientationRule F)
    (h₀ : HasMaxOutDegreeLeOn F 𝒜 (d + 1) σ₀)
    (hdef : IsValidOrientationRule F d defaultRule) :
    IsValidOrientationRule F d (extendOrientationRule σ₀ defaultRule) := by
  intro S
  by_cases hS : S ∈ 𝒜
  · rw [extendOrientationRule_of_mem σ₀ defaultRule hS]; exact h₀ ⟨S, hS⟩
  · rw [extendOrientationRule_of_notMem σ₀ defaultRule hS]; exact hdef S

/-! #### Haussler–Littlestone–Warmuth density bound and orientation theorem -/

private def coordEdges {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (a : α) :
    Finset (Finset α) := 𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a

private lemma mem_coordEdges {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {a : α}
    {B : Finset α} : B ∈ coordEdges 𝒜 a ↔ insert a B ∈ 𝒜 ∧ B ∈ 𝒜 ∧ a ∉ B := by
  simp only [coordEdges, mem_inter, mem_memberSubfamily, mem_nonMemberSubfamily]; tauto

private lemma coordEdges_mono {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜 ⊆ ℬ) (a : α) : coordEdges 𝒜 a ⊆ coordEdges ℬ a := by
  intro B hB; rw [mem_coordEdges] at hB ⊢; exact ⟨h hB.1, h hB.2.1, hB.2.2⟩

private lemma coordEdges_inter {α : Type*} [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (a : α) :
    coordEdges (𝒜 ∩ ℬ) a = coordEdges 𝒜 a ∩ coordEdges ℬ a := by
  ext B; simp only [mem_inter, mem_coordEdges]; tauto

private lemma nonMemberSubfamily_coordEdges_comm {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) {a x : α} (hxa : x ≠ a) :
    coordEdges (𝒜.nonMemberSubfamily a) x = (coordEdges 𝒜 x).nonMemberSubfamily a := by
  ext B; have hne : a ≠ x := hxa.symm
  simp only [mem_coordEdges, mem_nonMemberSubfamily, mem_insert, hne, false_or]; tauto

private lemma memberSubfamily_coordEdges_comm {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) {a x : α} (hxa : x ≠ a) :
    coordEdges (𝒜.memberSubfamily a) x = (coordEdges 𝒜 x).memberSubfamily a := by
  ext B
  have hcomm : insert a (insert x B) = insert x (insert a B) := Finset.insert_comm a x B
  have hne : a ≠ x := hxa.symm
  simp only [mem_coordEdges, mem_memberSubfamily, hcomm, mem_insert, hxa, hne, false_or]; tauto

private lemma card_coordEdges_le_of_ne {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) {a x : α} (hxa : x ≠ a) :
    #(coordEdges 𝒜 x) ≤
      #(coordEdges (𝒜.memberSubfamily a ∪ 𝒜.nonMemberSubfamily a) x) +
        #(coordEdges (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) x) := by
  rw [← card_memberSubfamily_add_card_nonMemberSubfamily a (coordEdges 𝒜 x),
    ← memberSubfamily_coordEdges_comm 𝒜 hxa,
    ← nonMemberSubfamily_coordEdges_comm 𝒜 hxa,
    ← card_union_add_card_inter,
    ← coordEdges_inter]
  refine Nat.add_le_add (card_le_card ?_) le_rfl
  exact union_subset (coordEdges_mono subset_union_left x) (coordEdges_mono subset_union_right x)

private lemma notMem_of_shatters_of_forall_notMem {α : Type*} [DecidableEq α]
    {ℬ : Finset (Finset α)} {a : α} {s : Finset α}
    (h : ∀ u ∈ ℬ, a ∉ u) (hs : ℬ.Shatters s) : a ∉ s := by
  rcases hs.exists_superset with ⟨u, hu, hsu⟩
  exact fun has ↦ h u hu (hsu has)

private lemma vcDim_union_member_nonMember_le {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) :
    (𝒜.memberSubfamily a ∪ 𝒜.nonMemberSubfamily a).vcDim ≤ 𝒜.vcDim := by
  refine Finset.sup_mono fun s hs ↦ ?_
  rw [mem_shatterer] at hs ⊢
  have has : a ∉ s := by
    refine notMem_of_shatters_of_forall_notMem (fun u hu ↦ ?_) hs
    simp only [mem_union, mem_memberSubfamily, mem_nonMemberSubfamily] at hu
    rcases hu with ⟨-, hau⟩ | ⟨-, hau⟩ <;> exact hau
  intro t ht
  rcases hs ht with ⟨u, hu, rfl⟩
  simp only [mem_union, mem_memberSubfamily, mem_nonMemberSubfamily] at hu
  rcases hu with ⟨hu₁, _⟩ | ⟨hu₀, _⟩
  · exact ⟨insert a u, hu₁, inter_insert_of_notMem has⟩
  · exact ⟨u, hu₀, rfl⟩

private lemma vcDim_inter_member_nonMember_add_one_le {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α)
    (hne : (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a).Nonempty) :
    (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a).vcDim + 1 ≤ 𝒜.vcDim := by
  set ℬ := 𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a
  have hshat_insert : ∀ s ∈ ℬ.shatterer, 𝒜.Shatters (insert a s) := by
    intro s hs t ht
    rw [mem_shatterer] at hs
    rw [subset_insert_iff] at ht
    by_cases hat : a ∈ t
    · rcases hs ht with ⟨u, hu, hsu⟩
      have hu₁ : insert a u ∈ 𝒜 := (mem_memberSubfamily.mp (mem_inter.mp hu).1).1
      refine ⟨insert a u, hu₁, ?_⟩
      rw [← insert_inter_distrib, hsu, insert_erase hat]
    · rcases hs ht with ⟨u, hu, hsu⟩
      have hu₀ := mem_nonMemberSubfamily.mp (mem_inter.mp hu).2
      refine ⟨u, hu₀.1, ?_⟩
      rwa [insert_inter_of_notMem hu₀.2, hsu, erase_eq_self]
  have hle : ∀ s ∈ ℬ.shatterer, #s + 1 ≤ 𝒜.vcDim := by
    intro s hs
    have has : a ∉ s := by
      refine notMem_of_shatters_of_forall_notMem (fun u hu ↦ ?_) (mem_shatterer.mp hs)
      exact (mem_nonMemberSubfamily.mp (mem_inter.mp hu).2).2
    rw [← card_insert_of_notMem has]
    exact (hshat_insert s hs).card_le_vcDim
  have hempty : (∅ : Finset α) ∈ ℬ.shatterer := mem_shatterer.mpr (shatters_empty.mpr hne)
  have hpos : 1 ≤ 𝒜.vcDim := by simpa using hle ∅ hempty
  have hsup : ℬ.vcDim ≤ 𝒜.vcDim - 1 :=
    Finset.sup_le fun s hs ↦ Nat.le_sub_one_of_lt (Nat.lt_of_add_one_le (hle s hs))
  omega

private def dirEdgeCount {α : Type*} [DecidableEq α] (U : Finset α) (𝒜 : Finset (Finset α)) : ℕ :=
  ∑ a ∈ U, #(coordEdges 𝒜 a)

private lemma dirEdgeCount_le_vcDim_mul_card {α : Type*} [DecidableEq α]
    (U : Finset α) (𝒜 : Finset (Finset α)) :
    dirEdgeCount U 𝒜 ≤ 𝒜.vcDim * #𝒜 := by
  induction U using Finset.induction_on generalizing 𝒜 with
  | empty => simp [dirEdgeCount]
  | @insert a U' haU' ih =>
    rw [dirEdgeCount, Finset.sum_insert haU']
    set 𝒜₁ := 𝒜.memberSubfamily a
    set 𝒜₀ := 𝒜.nonMemberSubfamily a
    set 𝒜_tr := 𝒜₁ ∪ 𝒜₀
    set 𝒜_int := 𝒜₁ ∩ 𝒜₀
    have hsum_le :
        ∑ x ∈ U', #(coordEdges 𝒜 x) ≤
          dirEdgeCount U' 𝒜_tr + dirEdgeCount U' 𝒜_int := by
      rw [dirEdgeCount, dirEdgeCount, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      exact card_coordEdges_le_of_ne 𝒜 (fun h ↦ haU' (h ▸ hx))
    have hcard_sum : #𝒜_tr + #𝒜_int = #𝒜 := by
      rw [card_union_add_card_inter, card_memberSubfamily_add_card_nonMemberSubfamily]
    have htr_le : dirEdgeCount U' 𝒜_tr ≤ 𝒜.vcDim * #𝒜_tr :=
      (ih 𝒜_tr).trans (Nat.mul_le_mul_right #𝒜_tr (vcDim_union_member_nonMember_le 𝒜 a))
    have hint_le : #(coordEdges 𝒜 a) + dirEdgeCount U' 𝒜_int ≤ 𝒜.vcDim * #𝒜_int := by
      change #𝒜_int + dirEdgeCount U' 𝒜_int ≤ 𝒜.vcDim * #𝒜_int
      by_cases hne : 𝒜_int.Nonempty
      · have hvc_int := vcDim_inter_member_nonMember_add_one_le 𝒜 a hne
        calc
          #𝒜_int + dirEdgeCount U' 𝒜_int ≤ #𝒜_int + 𝒜_int.vcDim * #𝒜_int :=
            Nat.add_le_add_left (ih 𝒜_int) _
          _ = (𝒜_int.vcDim + 1) * #𝒜_int := by ring
          _ ≤ 𝒜.vcDim * #𝒜_int := Nat.mul_le_mul_right #𝒜_int hvc_int
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hint0 : dirEdgeCount U' 𝒜_int ≤ 𝒜_int.vcDim * #𝒜_int := ih 𝒜_int
        rw [hne] at hint0 ⊢
        simpa using hint0
    calc
      #(coordEdges 𝒜 a) + ∑ x ∈ U', #(coordEdges 𝒜 x) ≤
          #(coordEdges 𝒜 a) + (dirEdgeCount U' 𝒜_tr + dirEdgeCount U' 𝒜_int) :=
        Nat.add_le_add_left hsum_le _
      _ = dirEdgeCount U' 𝒜_tr + (#(coordEdges 𝒜 a) + dirEdgeCount U' 𝒜_int) := by omega
      _ ≤ 𝒜.vcDim * #𝒜_tr + 𝒜.vcDim * #𝒜_int := Nat.add_le_add htr_le hint_le
      _ = 𝒜.vcDim * (#𝒜_tr + #𝒜_int) := by ring
      _ = 𝒜.vcDim * #𝒜 := by rw [hcard_sum]

private def boolFunToFinset {S : Finset X} (g : S → Bool) : Finset S :=
  Finset.univ.filter fun x : S ↦ g x = true

private def finsetToBoolFun [DecidableEq X] {S : Finset X} (B : Finset S) : S → Bool :=
  fun x ↦ decide (x ∈ B)

private lemma finsetToBoolFun_boolFunToFinset [DecidableEq X] {S : Finset X} (g : S → Bool) :
    finsetToBoolFun (boolFunToFinset g) = g := by
  funext x
  simp [finsetToBoolFun, boolFunToFinset]

private lemma boolFunToFinset_injective {S : Finset X} :
    Function.Injective (boolFunToFinset (S := S)) := by
  classical
  exact Function.LeftInverse.injective finsetToBoolFun_boolFunToFinset

private lemma card_edgeFinset_oneInclusionGraphOfFamily_le [DecidableEq X] {S : Finset X}
    (A : Finset (S → Bool)) :
    #(oneInclusionGraphOfFamily A).edgeFinset ≤
      dirEdgeCount (Finset.univ : Finset S) (A.image boolFunToFinset) := by
  set 𝒜 : Finset (Finset S) := A.image boolFunToFinset
  let sigmaEdges : Finset (Σ _ : S, Finset S) :=
    (Finset.univ : Finset S).sigma fun x : S ↦ coordEdges 𝒜 x
  let pairOfSigma : (Σ _ : S, Finset S) → Sym2 (S → Bool) :=
    fun p ↦ s(finsetToBoolFun p.2, finsetToBoolFun (insert p.1 p.2))
  have hcard_sigma : #sigmaEdges = dirEdgeCount (Finset.univ : Finset S) 𝒜 := by
    simp [sigmaEdges, dirEdgeCount, Finset.card_sigma]
  have hinj_map : Function.Injective (Sym2.map (Subtype.val : A → S → Bool)) :=
    Sym2.map.injective Subtype.coe_injective
  have hsub :
      (oneInclusionGraphOfFamily A).edgeFinset.image (Sym2.map Subtype.val) ⊆
        sigmaEdges.image pairOfSigma := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
      | _ u v =>
      have hadj : hammingDist u.1 v.1 = 1 := (oneInclusionGraphOfFamily A).mem_edgeFinset.mp he
      rw [hammingDist, Finset.card_eq_one] at hadj
      rcases hadj with ⟨x, hx⟩
      have hne_x : u.1 x ≠ v.1 x := by
        have hmem : x ∈ ({i : S | u.1 i ≠ v.1 i} : Finset S) := by rw [hx]; simp
        exact (Finset.mem_filter.mp hmem).2
      have h_eq_other : ∀ y : S, y ≠ x → u.1 y = v.1 y := by
        intro y hy; by_contra hne_y
        have hmem : y ∈ ({i : S | u.1 i ≠ v.1 i} : Finset S) := by simp [hne_y]
        rw [hx, Finset.mem_singleton] at hmem; exact hy hmem
      have hex : ∃ g₀ ∈ A, ∃ g₁ ∈ A, g₀ x = false ∧ g₁ x = true ∧
          (∀ y : S, y ≠ x → g₀ y = g₁ y) ∧ s(u.1, v.1) = s(g₀, g₁) := by
        cases hux : u.1 x
        · have hvx : v.1 x = true := by revert hne_x; rw [hux]; cases v.1 x <;> decide
          exact ⟨u.1, u.2, v.1, v.2, hux, hvx, h_eq_other, rfl⟩
        · have hvx : v.1 x = false := by revert hne_x; rw [hux]; cases v.1 x <;> decide
          exact ⟨v.1, v.2, u.1, u.2, hvx, hux, fun y hy ↦ (h_eq_other y hy).symm, Sym2.eq_swap⟩
      rcases hex with ⟨g₀, hg₀A, g₁, hg₁A, hg₀x, hg₁x, h_other, hsym_eq⟩
      let B : Finset S := boolFunToFinset g₀
      have hxB : x ∉ B := by simp [B, boolFunToFinset, hg₀x]
      have hinsB : insert x B = boolFunToFinset g₁ := by
        ext y; by_cases hy : y = x
        · subst hy; simp [B, boolFunToFinset, hg₁x]
        · simp [B, boolFunToFinset, hy, h_other y hy]
      have hB_mem : B ∈ coordEdges 𝒜 x := by
        rw [mem_coordEdges]
        exact ⟨hinsB ▸ Finset.mem_image_of_mem _ hg₁A, Finset.mem_image_of_mem _ hg₀A, hxB⟩
      refine Finset.mem_image.mpr ⟨⟨x, B⟩, by simp [sigmaEdges, hB_mem], ?_⟩
      dsimp [pairOfSigma]
      rw [hinsB, finsetToBoolFun_boolFunToFinset, finsetToBoolFun_boolFunToFinset, ← hsym_eq]
  calc
    #(oneInclusionGraphOfFamily A).edgeFinset =
        #((oneInclusionGraphOfFamily A).edgeFinset.image (Sym2.map Subtype.val)) :=
      (Finset.card_image_of_injective _ hinj_map).symm
    _ ≤ #(sigmaEdges.image pairOfSigma) := Finset.card_le_card hsub
    _ ≤ #sigmaEdges := Finset.card_image_le
    _ = dirEdgeCount (Finset.univ : Finset S) 𝒜 := hcard_sigma

private lemma vcDim_image_boolFunToFinset_le [DecidableEq X] {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) {S : Finset X} {A : Finset (S → Bool)} (hA : A ⊆ proj F S) :
    (A.image boolFunToFinset).vcDim ≤ d := by
  set 𝒜 : Finset (Finset S) := A.image boolFunToFinset
  refine Finset.sup_le fun s hs ↦ ?_
  rw [mem_shatterer] at hs
  let T : Finset X := s.image Subtype.val
  have hcard : T.card = #s := Finset.card_image_of_injective s Subtype.coe_injective
  rw [← hcard]
  refine hvc T (shatters_iff.mpr fun g ↦ ?_)
  let pred : S → Prop := fun x : S ↦ ∃ hx : x.1 ∈ T, g ⟨x.1, hx⟩ = true
  let t : Finset S := @Finset.filter S pred (fun _ ↦ Classical.propDecidable _) s
  have ht_sub : t ⊆ s := @Finset.filter_subset S pred (fun _ ↦ Classical.propDecidable _) s
  rcases hs ht_sub with ⟨u, hu, hsu⟩
  rcases Finset.mem_image.mp hu with ⟨h, hhA, rfl⟩
  rcases mem_proj_iff.mp (hA hhA) with ⟨f, hfF, rfl⟩
  refine ⟨f, hfF, funext fun ⟨y, hyT⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp hyT with ⟨x, hxs, rfl⟩
  have hx_inter : x ∈ s ∩ boolFunToFinset (restrictToFinset S f) ↔ f x.1 = true := by
    rw [Finset.mem_inter, boolFunToFinset, Finset.mem_filter]
    simp [hxs]
  have hx_t : x ∈ t ↔ g ⟨x.1, hyT⟩ = true := by simp [t, pred, hxs, hyT]
  have hiff : f x.1 = true ↔ g ⟨x.1, hyT⟩ = true := hx_inter.symm.trans (hsu ▸ hx_t)
  rw [restrictToFinset_apply]
  revert hiff
  cases f x.1 <;> cases g ⟨x.1, hyT⟩ <;> decide

/-- Edge-density bound for induced subgraphs of the one-inclusion graph: for any hypothesis class
`F` with VC dimension at most `d`, any finite subset `S : Finset X`, and any set of projected
hypotheses `A ⊆ proj F S`, the one-inclusion graph on `A` has at most `d * #A` edges. -/
theorem card_edgeFinset_oneInclusionGraphOfFamily_le_mul {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) {S : Finset X} {A : Finset (S → Bool)} (hA : A ⊆ proj F S) :
    #(oneInclusionGraphOfFamily A).edgeFinset ≤ d * #A := by
  classical
  have hcard_img : #(A.image boolFunToFinset) = #A :=
    Finset.card_image_of_injective A boolFunToFinset_injective
  calc
    #(oneInclusionGraphOfFamily A).edgeFinset ≤
        dirEdgeCount (Finset.univ : Finset S) (A.image boolFunToFinset) :=
      card_edgeFinset_oneInclusionGraphOfFamily_le A
    _ ≤ (A.image boolFunToFinset).vcDim * #(A.image boolFunToFinset) :=
      dirEdgeCount_le_vcDim_mul_card _ _
    _ = (A.image boolFunToFinset).vcDim * #A := by rw [hcard_img]
    _ ≤ d * #A := Nat.mul_le_mul_right #A (vcDim_image_boolFunToFinset_le hvc hA)

/-- For any finite subset `A ⊆ proj F S` where `F` has VC dimension at most `d`, the one-inclusion
graph on `A` admits an orientation of maximum out-degree at most `d`. -/
theorem exists_orientation_oneInclusionGraphOfFamily_le {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) {S : Finset X} {A : Finset (S → Bool)} (hA : A ⊆ proj F S) :
    ∃ σ : GraphOrientation (oneInclusionGraphOfFamily A), maxOutDegree σ ≤ d := by
  classical
  let G := oneInclusionGraphOfFamily A
  let t : G.edgeFinset → Finset (A × Fin d) :=
    fun e ↦ (Finset.univ.filter fun v : A ↦ v ∈ (e.1 : Sym2 A)) ×ˢ Finset.univ
  have hHall : ∀ E' : Finset G.edgeFinset, #E' ≤ #(E'.biUnion t) := by
    intro E'
    let W : Finset A := Finset.univ.filter fun v : A ↦ ∃ e ∈ E', v ∈ (e.1 : Sym2 A)
    let A_W : Finset (S → Bool) := W.image Subtype.val
    have hAW_sub : A_W ⊆ proj F S := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨v, -, rfl⟩
      exact hA v.2
    have hAW_card : #A_W = #W := Finset.card_image_of_injective W Subtype.coe_injective
    have hinj : Function.Injective (fun e : G.edgeFinset ↦ Sym2.map Subtype.val e.1) :=
      (Sym2.map.injective Subtype.coe_injective).comp Subtype.coe_injective
    have hE'_sub :
        E'.image (fun e : G.edgeFinset ↦ Sym2.map Subtype.val e.1) ⊆
          (oneInclusionGraphOfFamily A_W).edgeFinset.image (Sym2.map Subtype.val) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨e_val, he_mem⟩, heE', rfl⟩
      induction e_val using Sym2.ind with
      | _ u v =>
        have hadj : hammingDist u.1 v.1 = 1 := G.mem_edgeFinset.mp he_mem
        have huW : u ∈ W := by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨s(u, v), he_mem⟩, heE', Sym2.mem_mk_left u v⟩
        have hvW : v ∈ W := by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨s(u, v), he_mem⟩, heE', Sym2.mem_mk_right u v⟩
        let u' : A_W := ⟨u.1, Finset.mem_image_of_mem _ huW⟩
        let v' : A_W := ⟨v.1, Finset.mem_image_of_mem _ hvW⟩
        have hadj' : s(u', v') ∈ (oneInclusionGraphOfFamily A_W).edgeFinset :=
          (oneInclusionGraphOfFamily A_W).mem_edgeFinset.mpr hadj
        exact Finset.mem_image.mpr ⟨s(u', v'), hadj', rfl⟩
    have hW_sub : W ×ˢ (Finset.univ : Finset (Fin d)) ⊆ E'.biUnion t := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpW, _⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hpW
      rcases hpW with ⟨e, heE', hpe⟩
      exact Finset.mem_biUnion.mpr ⟨e, heE', by simp [t, hpe]⟩
    have hmap_card :
        #((oneInclusionGraphOfFamily A_W).edgeFinset.image (Sym2.map Subtype.val)) =
          #(oneInclusionGraphOfFamily A_W).edgeFinset :=
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
    calc
      #E' = #(E'.image (fun e : G.edgeFinset ↦ Sym2.map Subtype.val e.1)) :=
        (Finset.card_image_of_injective E' hinj).symm
      _ ≤ #((oneInclusionGraphOfFamily A_W).edgeFinset.image (Sym2.map Subtype.val)) :=
        Finset.card_le_card hE'_sub
      _ = #(oneInclusionGraphOfFamily A_W).edgeFinset := hmap_card
      _ ≤ d * #A_W := card_edgeFinset_oneInclusionGraphOfFamily_le_mul hvc hAW_sub
      _ = #W * d := by rw [hAW_card, Nat.mul_comm]
      _ = #(W ×ˢ (Finset.univ : Finset (Fin d))) := by simp
      _ ≤ #(E'.biUnion t) := Finset.card_le_card hW_sub
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with ⟨φ, hφ_inj, hφ_mem⟩
  have hφ_vert : ∀ e : G.edgeFinset, (φ e).1 ∈ (e.1 : Sym2 A) :=
    fun e ↦ (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem e)).1).2
  let σ : GraphOrientation G :=
    { head := fun e ↦ Sym2.Mem.other (hφ_vert e)
      head_mem := fun e ↦ Sym2.other_mem (hφ_vert e) }
  refine ⟨σ, maxOutDegree_le_iff.mpr fun v ↦ ?_⟩
  rw [outDegree]
  let outE := Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e.1 : Sym2 A) ∧ σ.head e ≠ v
  have htail : ∀ e ∈ outE, (φ e).1 = v := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hve, hhead_ne⟩
    have hspec : s((φ e).1, σ.head e) = e.1 := Sym2.other_spec (hφ_vert e)
    rw [← hspec, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · rfl
    · exact False.elim (hhead_ne rfl)
  have hinj_snd : Set.InjOn (fun e : G.edgeFinset ↦ (φ e).2) outE := by
    intro e₁ he₁ e₂ he₂ hsnd
    exact hφ_inj (Prod.ext (by rw [htail e₁ he₁, htail e₂ he₂]) hsnd)
  calc
    #outE = #(outE.image fun e : G.edgeFinset ↦ (φ e).2) :=
      (Finset.card_image_of_injOn hinj_snd).symm
    _ ≤ #(Finset.univ : Finset (Fin d)) := Finset.card_le_card (Finset.subset_univ _)
    _ = d := by simp

/-- **Haussler–Littlestone–Warmuth Orientation Theorem**: for any hypothesis class `F` with VC
dimension at most `d` and any finite subset `S : Finset X`, there exists an orientation `σ` of
the one-inclusion graph `oneInclusionGraph F S` with maximum out-degree at most `d`. -/
theorem exists_oigOrientation_maxOutDegree_le {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) (S : Finset X) :
    ∃ σ : OIGOrientation F S, maxOutDegree σ ≤ d :=
  exists_orientation_oneInclusionGraphOfFamily_le hvc Subset.rfl

/-- Every hypothesis class `F` with VC dimension at most `d` admits a strictly $d$-valid global
orientation rule. -/
theorem exists_isStrictValidOrientationRule {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) :
    ∃ σ : OrientationRule F, IsStrictValidOrientationRule F d σ := by
  choose σ hσ using fun S : Finset X ↦ exists_oigOrientation_maxOutDegree_le hvc S
  exact ⟨σ, hσ⟩

/-! ### Algorithm 1: One-inclusion graph prediction and leave-one-out out-degree bound -/

/-- Candidate labeling on `insert x S` that agrees with `fStar` on all points distinct from `x`
and assigns label `b` to `x`. -/
def extLabel [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) (b : Bool) :
    ↑(insert x S) → Bool :=
  fun z ↦ if z.1 = x then b else fStar z.1

theorem extLabel_def [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) (b : Bool) :
    extLabel S fStar x b = fun z ↦ if z.1 = x then b else fStar z.1 :=
  rfl

@[grind =]
theorem extLabel_apply [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) (b : Bool)
    (z : ↑(insert x S)) :
    extLabel S fStar x b z = if z.1 = x then b else fStar z.1 :=
  rfl

@[simp, grind =]
theorem extLabel_self [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) (b : Bool) :
    extLabel S fStar x b ⟨x, Finset.mem_insert_self x S⟩ = b := by
  simp [extLabel]

@[simp, grind =]
theorem extLabel_of_ne [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) (b : Bool)
    {z : ↑(insert x S)} (hz : z.1 ≠ x) :
    extLabel S fStar x b z = fStar z.1 := by
  simp [extLabel, hz]

@[simp]
theorem extLabel_fStar [DecidableEq X] (S : Finset X) (fStar : X → Bool) (x : X) :
    extLabel S fStar x (fStar x) = restrictToFinset (insert x S) fStar := by
  funext z
  by_cases hz : z.1 = x <;> simp [extLabel, hz]

theorem extLabel_mem_proj_self [DecidableEq X] {F : Set (X → Bool)} (S : Finset X)
    {fStar : X → Bool} (hf : fStar ∈ F) (x : X) :
    extLabel S fStar x (fStar x) ∈ proj F (insert x S) := by
  rw [extLabel_fStar]
  exact restrictToFinset_mem_proj hf (insert x S)

theorem hammingDist_extLabel_false_true [DecidableEq X] (S : Finset X) (fStar : X → Bool)
    (x : X) :
    hammingDist (extLabel S fStar x false) (extLabel S fStar x true) = 1 := by
  rw [hammingDist, Finset.card_eq_one]
  refine ⟨⟨x, Finset.mem_insert_self x S⟩, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
  by_cases hz : z.1 = x <;> simp [extLabel, hz]

theorem hammingDist_restrictToFinset_extLabel_not [DecidableEq X] (S : Finset X)
    (fStar : X → Bool) (x : X) :
    hammingDist (restrictToFinset (insert x S) fStar) (extLabel S fStar x (!fStar x)) = 1 := by
  rw [← extLabel_fStar]
  cases fStar x
  · exact hammingDist_extLabel_false_true S fStar x
  · rw [hammingDist_comm]
    exact hammingDist_extLabel_false_true S fStar x

/-- The one-inclusion graph prediction algorithm $\widehat{f}_{\mathrm{OIG}(S,\sigma)}(x)$:
given a training set `S`, target labels `fStar` on `S`, orientation rule `σ`, and test point `x`,
if there is a unique label for `x` consistent with `(S, fStar(S))` and `F`, predict that label;
otherwise let `e` be the edge in $\mathcal{G}(\mathcal{F}|_{S \cup \{x\}})$ between the two
extensions consistent with `(S, fStar(S))` and predict the value assigned to `x` by
$\sigma_{S \cup \{x\}}(e)$. -/
noncomputable def oigPredict [DecidableEq X] (F : Set (X → Bool)) (σ : OrientationRule F)
    (S : Finset X) (fStar : X → Bool) (x : X) : Bool :=
  if x ∈ S then
    fStar x
  else if h0 : extLabel S fStar x false ∈ proj F (insert x S) then
    if h1 : extLabel S fStar x true ∈ proj F (insert x S) then
      let v0 : proj F (insert x S) := ⟨extLabel S fStar x false, h0⟩
      let v1 : proj F (insert x S) := ⟨extLabel S fStar x true, h1⟩
      let e : (oneInclusionGraph F (insert x S)).edgeFinset :=
        ⟨s(v0, v1), (oneInclusionGraph F (insert x S)).mem_edgeFinset.mpr
          (hammingDist_extLabel_false_true S fStar x)⟩
      ((σ (insert x S)).head e).1 ⟨x, Finset.mem_insert_self x S⟩
    else
      false
  else if extLabel S fStar x true ∈ proj F (insert x S) then
    true
  else
    fStar x

@[simp]
theorem oigPredict_of_mem [DecidableEq X] {F : Set (X → Bool)} (σ : OrientationRule F)
    {S : Finset X} (fStar : X → Bool) {x : X} (hx : x ∈ S) :
    oigPredict F σ S fStar x = fStar x := by
  simp [oigPredict, hx]

theorem oigPredict_of_notMem_of_unique [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) {S : Finset X} {fStar : X → Bool} (hf : fStar ∈ F)
    {x : X} (hx : x ∉ S) (hnot : extLabel S fStar x (!fStar x) ∉ proj F (insert x S)) :
    oigPredict F σ S fStar x = fStar x := by
  have hself : extLabel S fStar x (fStar x) ∈ proj F (insert x S) :=
    extLabel_mem_proj_self S hf x
  cases hfx : fStar x
  · have h0 : extLabel S fStar x false ∈ proj F (insert x S) := by simpa [hfx] using hself
    have h1 : extLabel S fStar x true ∉ proj F (insert x S) := by simpa [hfx] using hnot
    simp only [oigPredict, hx, ↓reduceIte, h0, h1, ↓reduceDIte]
  · have h0 : extLabel S fStar x false ∉ proj F (insert x S) := by simpa [hfx] using hnot
    have h1 : extLabel S fStar x true ∈ proj F (insert x S) := by simpa [hfx] using hself
    simp only [oigPredict, hx, ↓reduceIte, h0, h1, ↓reduceDIte]

/-- The edge in `oneInclusionGraph F (insert x S)` connecting `restrictToFinset (insert x S) fStar`
and `extLabel S fStar x (!fStar x)`. -/
noncomputable def oigQueryEdge [DecidableEq X] {F : Set (X → Bool)} {S : Finset X}
    {fStar : X → Bool} (hf : fStar ∈ F) {x : X}
    (halt : extLabel S fStar x (!fStar x) ∈ proj F (insert x S)) :
    (oneInclusionGraph F (insert x S)).edgeFinset :=
  ⟨s(⟨restrictToFinset (insert x S) fStar, restrictToFinset_mem_proj hf (insert x S)⟩,
     ⟨extLabel S fStar x (!fStar x), halt⟩),
   (oneInclusionGraph F (insert x S)).mem_edgeFinset.mpr
     (hammingDist_restrictToFinset_extLabel_not S fStar x)⟩

theorem oigPredict_of_notMem_of_mem_proj [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) {S : Finset X} {fStar : X → Bool} (hf : fStar ∈ F)
    {x : X} (hx : x ∉ S) (halt : extLabel S fStar x (!fStar x) ∈ proj F (insert x S)) :
    oigPredict F σ S fStar x =
      ((σ (insert x S)).head (oigQueryEdge hf halt)).1 ⟨x, Finset.mem_insert_self x S⟩ := by
  have hself : extLabel S fStar x (fStar x) ∈ proj F (insert x S) :=
    extLabel_mem_proj_self S hf x
  rcases Bool.eq_false_or_eq_true (fStar x) with hfx | hfx
  · have h0 : extLabel S fStar x false ∈ proj F (insert x S) := by simpa [hfx] using halt
    have h1 : extLabel S fStar x true ∈ proj F (insert x S) := by simpa [hfx] using hself
    simp only [oigPredict, hx, ↓reduceIte, h0, h1, ↓reduceDIte]
    refine congr_fun (congr_arg Subtype.val
      (congr_arg (σ (insert x S)).head (Subtype.ext ?_))) _
    simp [oigQueryEdge, Subtype.ext_iff, ← extLabel_fStar, hfx]
  · have h0 : extLabel S fStar x false ∈ proj F (insert x S) := by simpa [hfx] using hself
    have h1 : extLabel S fStar x true ∈ proj F (insert x S) := by simpa [hfx] using halt
    simp only [oigPredict, hx, ↓reduceIte, h0, h1, ↓reduceDIte]
    refine congr_fun (congr_arg Subtype.val
      (congr_arg (σ (insert x S)).head (Subtype.ext ?_))) _
    simp [oigQueryEdge, ← extLabel_fStar, hfx]

theorem oigPredict_ne_iff_head_eq_alt [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) {S : Finset X} {fStar : X → Bool} (hf : fStar ∈ F)
    {x : X} (hx : x ∉ S) (halt : extLabel S fStar x (!fStar x) ∈ proj F (insert x S)) :
    oigPredict F σ S fStar x ≠ fStar x ↔
      (σ (insert x S)).head (oigQueryEdge hf halt) = ⟨extLabel S fStar x (!fStar x), halt⟩ := by
  let vStar : proj F (insert x S) :=
    ⟨restrictToFinset (insert x S) fStar, restrictToFinset_mem_proj hf (insert x S)⟩
  let vAlt : proj F (insert x S) := ⟨extLabel S fStar x (!fStar x), halt⟩
  rw [oigPredict_of_notMem_of_mem_proj σ hf hx halt]
  have hmem : (σ (insert x S)).head (oigQueryEdge hf halt) ∈
      (s(vStar, vAlt) : Sym2 (proj F (insert x S))) :=
    (σ (insert x S)).head_mem (oigQueryEdge hf halt)
  rw [Sym2.mem_iff] at hmem
  have hne_v : vStar ≠ vAlt := fun h ↦ by
    have hval := congr_fun (Subtype.ext_iff.mp h) ⟨x, Finset.mem_insert_self x S⟩
    simp [vStar, vAlt] at hval
  rcases hmem with hhead | hhead <;> rw [hhead] <;> simp [vStar, vAlt, hne_v]

theorem oigPredict_ne_of_insert_eq [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) {S S' : Finset X} {fStar : X → Bool} (hf : fStar ∈ F)
    {x : X} (hS' : insert x S = S') (herr : oigPredict F σ S fStar x ≠ fStar x) :
    x ∉ S ∧
      ∃ e ∈ (Finset.univ.filter fun e : (oneInclusionGraph F S').edgeFinset ↦
        (⟨restrictToFinset S' fStar, restrictToFinset_mem_proj hf S'⟩ : proj F S') ∈
          (e.1 : Sym2 (proj F S')) ∧
        (σ S').head e ≠ ⟨restrictToFinset S' fStar, restrictToFinset_mem_proj hf S'⟩),
      ∀ z : S', ((σ S').head e).1 z ≠ fStar z.1 ↔ z.1 = x := by
  subst hS'
  have hx : x ∉ S := fun hxS ↦ herr (oigPredict_of_mem σ fStar hxS)
  have halt : extLabel S fStar x (!fStar x) ∈ proj F (insert x S) := by
    by_contra hnot
    exact herr (oigPredict_of_notMem_of_unique σ hf hx hnot)
  have hhead := (oigPredict_ne_iff_head_eq_alt σ hf hx halt).mp herr
  refine ⟨hx, oigQueryEdge hf halt, ?_, fun z ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Sym2.mem_mk_left _ _, ?_⟩
    rw [hhead]
    intro h
    have hval := congr_fun (Subtype.ext_iff.mp h) ⟨x, Finset.mem_insert_self x S⟩
    simp at hval
  · rw [hhead]
    by_cases hz : z.1 = x <;> simp [extLabel, hz]

/-- The leave-one-out training set obtained by omitting index `i` from an `(n + 1)`-sample `xs`. -/
def looSampleSet [DecidableEq X] {n : ℕ} (xs : Fin (n + 1) → X) (i : Fin (n + 1)) : Finset X :=
  (Finset.univ.erase i).image xs

@[simp]
theorem insert_looSampleSet [DecidableEq X] {n : ℕ} (xs : Fin (n + 1) → X) (i : Fin (n + 1)) :
    insert (xs i) (looSampleSet xs i) = sampleSet xs := by
  ext x
  simp only [looSampleSet, sampleSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true, true_and]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · exact Or.inl (congr_arg xs hji)
    · exact Or.inr ⟨j, hji, rfl⟩

/-- Pointwise leave-one-out out-degree bound for the one-inclusion graph algorithm: for any
`(n + 1)`-tuple of points `xs : Fin (n + 1) → X` and target hypothesis `fStar ∈ F`, the number of
leave-one-out indices `i` where `oigPredict` trained on `looSampleSet xs i` errs on `xs i` is at
most the out-degree of `restrictToFinset (sampleSet xs) fStar` in `σ (sampleSet xs)`. -/
theorem card_looErrors_le_outDegree [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) {n : ℕ} (xs : Fin (n + 1) → X) {fStar : X → Bool} (hf : fStar ∈ F) :
    #(Finset.univ.filter fun i : Fin (n + 1) ↦
        oigPredict F σ (looSampleSet xs i) fStar (xs i) ≠ fStar (xs i)) ≤
      outDegree (σ (sampleSet xs))
        ⟨restrictToFinset (sampleSet xs) fStar, restrictToFinset_mem_proj hf (sampleSet xs)⟩ := by
  let S' := sampleSet xs
  let vStar : proj F S' := ⟨restrictToFinset S' fStar, restrictToFinset_mem_proj hf S'⟩
  let errIdx := Finset.univ.filter fun i : Fin (n + 1) ↦
    oigPredict F σ (looSampleSet xs i) fStar (xs i) ≠ fStar (xs i)
  let outE := Finset.univ.filter fun e : (oneInclusionGraph F S').edgeFinset ↦
    vStar ∈ (e.1 : Sym2 (proj F S')) ∧ (σ S').head e ≠ vStar
  have hex : ∀ i ∈ errIdx,
      xs i ∉ looSampleSet xs i ∧
      ∃ e ∈ outE, ∀ z : S', ((σ S').head e).1 z ≠ fStar z.1 ↔ z.1 = xs i :=
    fun i hi ↦ oigPredict_ne_of_insert_eq σ hf (insert_looSampleSet xs i)
      (Finset.mem_filter.mp hi).2
  choose φ hφ_mem hφ_dis using fun i : errIdx ↦ (hex i.1 i.2).2
  have hinj : Function.Injective φ := by
    intro i₁ i₂ hφ
    have hx₁ : xs i₁.1 ∈ S' := mem_sampleSet_iff.mpr ⟨i₁.1, rfl⟩
    have hdis₁ := (hφ_dis i₁ ⟨xs i₁.1, hx₁⟩).mpr rfl
    rw [hφ] at hdis₁
    have hxs_eq : xs i₁.1 = xs i₂.1 := (hφ_dis i₂ ⟨xs i₁.1, hx₁⟩).mp hdis₁
    by_contra hne
    have hne' : i₂.1 ≠ i₁.1 := fun h ↦ hne (Subtype.ext h.symm)
    have hmem_loo : xs i₁.1 ∈ looSampleSet xs i₁.1 := by
      rw [hxs_eq, looSampleSet, Finset.mem_image]
      exact ⟨i₂.1, Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩, rfl⟩
    exact (hex i₁.1 i₁.2).1 hmem_loo
  calc
    #errIdx = #(Finset.univ : Finset errIdx) := by simp
    _ = #(Finset.univ.image φ) := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ #outE := Finset.card_le_card (fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      exact hφ_mem i)
    _ = outDegree (σ S') vStar := rfl

/-! ### Section 1.1: The integer indicator class $\mathcal{F}^{\mathrm{ind}}$ and Figure 1 -/

/-- The indicator hypothesis class $\mathcal{F}^{\mathrm{ind}}$ on $\mathbb{Z}$, consisting of all
boolean functions taking the value `true` on at most one integer. -/
def indicatorClassInt : Set (ℤ → Bool) :=
  {f : ℤ → Bool | ∀ x y : ℤ, f x = true → f y = true → x = y}

theorem indicatorClassInt_def :
    indicatorClassInt = {f : ℤ → Bool | ∀ x y : ℤ, f x = true → f y = true → x = y} :=
  rfl

@[simp, grind =]
theorem mem_indicatorClassInt_iff {f : ℤ → Bool} :
    f ∈ indicatorClassInt ↔ ∀ x y : ℤ, f x = true → f y = true → x = y :=
  Iff.rfl

/-- The all-false hypothesis $f_0 : \mathbb{Z} \to \mathrm{Bool}$. -/
def zeroHypInt : ℤ → Bool := fun _ ↦ false

@[simp, grind =]
theorem zeroHypInt_apply (x : ℤ) : zeroHypInt x = false := rfl

theorem zeroHypInt_mem_indicatorClassInt : zeroHypInt ∈ indicatorClassInt := by
  intro x y hx; simp [zeroHypInt] at hx

/-- The singleton-indicator hypothesis $f_a : \mathbb{Z} \to \mathrm{Bool}$ taking value `true`
solely at $a \in \mathbb{Z}$. -/
def pointIndInt (a : ℤ) : ℤ → Bool := fun x ↦ decide (x = a)

@[simp, grind =]
theorem pointIndInt_apply (a x : ℤ) : pointIndInt a x = decide (x = a) := rfl

theorem pointIndInt_mem_indicatorClassInt (a : ℤ) : pointIndInt a ∈ indicatorClassInt := by
  intro x y hx hy
  simp only [pointIndInt, decide_eq_true_eq] at hx hy
  rw [hx, hy]

theorem shatters_singleton_indicatorClassInt (a : ℤ) : Shatters indicatorClassInt {a} := by
  rw [shatters_iff]
  intro g
  let x₀ : ({a} : Finset ℤ) := ⟨a, Finset.mem_singleton_self a⟩
  cases hg : g x₀
  · refine ⟨zeroHypInt, zeroHypInt_mem_indicatorClassInt, ?_⟩
    funext ⟨x, hx⟩
    have hx' : (⟨x, hx⟩ : ({a} : Finset ℤ)) = x₀ := Subtype.ext (Finset.mem_singleton.mp hx)
    simp [hx', x₀, hg]
  · refine ⟨pointIndInt a, pointIndInt_mem_indicatorClassInt a, ?_⟩
    funext ⟨x, hx⟩
    have hx' : (⟨x, hx⟩ : ({a} : Finset ℤ)) = x₀ := Subtype.ext (Finset.mem_singleton.mp hx)
    simp [hx', x₀, hg]

theorem hasVCDimLe_indicatorClassInt : HasVCDimLe indicatorClassInt 1 := by
  intro S hS
  by_contra hlt
  rcases Finset.one_lt_card.mp (not_le.mp hlt) with ⟨a, ha, b, hb, hab⟩
  rcases shatters_iff.mp hS (fun _ ↦ true) with ⟨f, hf, hfg⟩
  exact hab (hf a b (congr_fun hfg ⟨a, ha⟩) (congr_fun hfg ⟨b, hb⟩))

theorem hasVCDim_indicatorClassInt : HasVCDim indicatorClassInt 1 :=
  ⟨hasVCDimLe_indicatorClassInt, ⟨{0}, Finset.card_singleton 0,
    shatters_singleton_indicatorClassInt 0⟩⟩

@[simp]
theorem vcDim_indicatorClassInt : vcDim indicatorClassInt = 1 :=
  hasVCDim_indicatorClassInt.vcDim_eq

theorem isStarSet_indicatorClassInt (S : Finset ℤ) : IsStarSet indicatorClassInt S :=
  ⟨zeroHypInt, zeroHypInt_mem_indicatorClassInt, fun x _ ↦
    ⟨pointIndInt x, pointIndInt_mem_indicatorClassInt x, fun y _ ↦ by simp [pointIndInt]⟩⟩

theorem hasArbitraryStarSets_indicatorClassInt : HasArbitraryStarSets indicatorClassInt := by
  intro n
  refine ⟨(Finset.range n).image Nat.cast, ?_, isStarSet_indicatorClassInt _⟩
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- The all-zero projected vertex $f_0|_{S'} \in \mathcal{F}^{\mathrm{ind}}|_{S'}$. -/
noncomputable def zeroProjVertexInt (S' : Finset ℤ) : proj indicatorClassInt S' :=
  ⟨restrictToFinset S' zeroHypInt,
    restrictToFinset_mem_proj zeroHypInt_mem_indicatorClassInt S'⟩

/-- Every edge of the one-inclusion graph of `indicatorClassInt` on `S'` is incident to the
all-zero projected hypothesis `zeroProjVertexInt S'`, making the graph a star graph centered at
`zeroProjVertexInt S'`. -/
theorem zeroProjVertexInt_mem_of_edge {S' : Finset ℤ}
    (e : (oneInclusionGraph indicatorClassInt S').edgeFinset) :
    zeroProjVertexInt S' ∈ (e.1 : Sym2 (proj indicatorClassInt S')) := by
  rcases e with ⟨e_val, he_mem⟩
  induction e_val using Sym2.ind with
  | _ u v =>
    have hadj : hammingDist u.1 v.1 = 1 :=
      (oneInclusionGraph indicatorClassInt S').mem_edgeFinset.mp he_mem
    rw [hammingDist, Finset.card_eq_one] at hadj
    rcases hadj with ⟨x, hx⟩
    have hne_x : u.1 x ≠ v.1 x := by
      have hmem : x ∈ ({i : S' | u.1 i ≠ v.1 i} : Finset S') := by rw [hx]; simp
      exact (Finset.mem_filter.mp hmem).2
    have h_eq_other : ∀ y : S', y ≠ x → u.1 y = v.1 y := by
      intro y hy
      by_contra hne_y
      have hmem : y ∈ ({i : S' | u.1 i ≠ v.1 i} : Finset S') := by simp [hne_y]
      rw [hx, Finset.mem_singleton] at hmem
      exact hy hmem
    rw [Sym2.mem_iff]
    cases hux : u.1 x
    · have hvx : v.1 x = true := by revert hne_x; rw [hux]; cases v.1 x <;> decide
      rcases mem_proj_iff.mp v.2 with ⟨fv, hfv, hfv_eq⟩
      left; ext y
      by_cases hy : y = x
      · subst hy; simp [zeroProjVertexInt, hux]
      · have hv_false : v.1 y = false := by
          by_contra hvy
          have hvy_true : v.1 y = true := by revert hvy; cases v.1 y <;> decide
          have h1 : fv y.1 = true := by rw [← restrictToFinset_apply S' fv y, hfv_eq, hvy_true]
          have h2 : fv x.1 = true := by rw [← restrictToFinset_apply S' fv x, hfv_eq, hvx]
          exact hy (Subtype.ext (hfv y.1 x.1 h1 h2))
        rw [h_eq_other y hy, hv_false]; rfl
    · have hvx : v.1 x = false := by revert hne_x; rw [hux]; cases v.1 x <;> decide
      rcases mem_proj_iff.mp u.2 with ⟨fu, hfu, hfu_eq⟩
      right; ext y
      by_cases hy : y = x
      · subst hy; simp [zeroProjVertexInt, hvx]
      · have hu_false : u.1 y = false := by
          by_contra huy
          have huy_true : u.1 y = true := by revert huy; cases u.1 y <;> decide
          have h1 : fu y.1 = true := by rw [← restrictToFinset_apply S' fu y, hfu_eq, huy_true]
          have h2 : fu x.1 = true := by rw [← restrictToFinset_apply S' fu x, hfu_eq, hux]
          exact hy (Subtype.ext (hfu y.1 x.1 h1 h2))
        rw [← h_eq_other y hy, hu_false]; rfl

private lemma card_incident_edges_le_one_of_ne_zeroProjVertexInt {S' : Finset ℤ}
    {v : proj indicatorClassInt S'} (hv : v ≠ zeroProjVertexInt S') :
    #(Finset.univ.filter fun e : (oneInclusionGraph indicatorClassInt S').edgeFinset ↦
        v ∈ (e.1 : Sym2 (proj indicatorClassInt S'))) ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have hv₁ : v ∈ (e₁.1 : Sym2 (proj indicatorClassInt S')) := (Finset.mem_filter.mp he₁).2
  have hv₂ : v ∈ (e₂.1 : Sym2 (proj indicatorClassInt S')) := (Finset.mem_filter.mp he₂).2
  exact Subtype.ext (Sym2.eq_of_ne_mem hv hv₁ (zeroProjVertexInt_mem_of_edge e₁)
    hv₂ (zeroProjVertexInt_mem_of_edge e₂))

/-- The closure orientation on $\mathcal{G}(\mathcal{F}^{\mathrm{ind}}|_{S'})$ (Figure 1(b),
`figures/closure.tikz`), directing every edge towards the all-zero hypothesis $f_0|_{S'}$. -/
noncomputable def closureOrientationInt (S' : Finset ℤ) :
    OIGOrientation indicatorClassInt S' where
  head _ := zeroProjVertexInt S'
  head_mem e := zeroProjVertexInt_mem_of_edge e

/-- Global orientation rule assigning `closureOrientationInt S'` to every finite subset
`S' : Finset ℤ`. -/
noncomputable def closureOrientationRuleInt : OrientationRule indicatorClassInt :=
  fun S' ↦ closureOrientationInt S'

theorem maxOutDegree_closureOrientationInt_le_one (S' : Finset ℤ) :
    maxOutDegree (closureOrientationInt S') ≤ 1 := by
  rw [maxOutDegree_le_iff]
  intro v
  by_cases hv : v = zeroProjVertexInt S'
  · subst hv; simp [outDegree, closureOrientationInt]
  · refine (Finset.card_le_card ?_).trans (card_incident_edges_le_one_of_ne_zeroProjVertexInt hv)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1

theorem isStrictValidOrientationRule_closureOrientationRuleInt :
    IsStrictValidOrientationRule indicatorClassInt 1 closureOrientationRuleInt :=
  maxOutDegree_closureOrientationInt_le_one

@[simp]
theorem oigPredict_closureOrientationRuleInt_zeroHypInt (S : Finset ℤ) (x : ℤ) :
    oigPredict indicatorClassInt closureOrientationRuleInt S zeroHypInt x = zeroHypInt x := by
  by_cases hx : x ∈ S
  · exact oigPredict_of_mem closureOrientationRuleInt zeroHypInt hx
  · have halt : extLabel S zeroHypInt x (!zeroHypInt x) ∈ proj indicatorClassInt (insert x S) := by
      have h_eq : extLabel S zeroHypInt x (!zeroHypInt x) =
          restrictToFinset (insert x S) (pointIndInt x) := by
        funext z; by_cases hz : z.1 = x <;> simp [extLabel, zeroHypInt, pointIndInt, hz]
      rw [h_eq]
      exact restrictToFinset_mem_proj (pointIndInt_mem_indicatorClassInt x) (insert x S)
    rw [oigPredict_of_notMem_of_mem_proj closureOrientationRuleInt
      zeroHypInt_mem_indicatorClassInt hx halt]
    rfl

/-- The Figure 1(a) orientation on $\mathcal{G}(\mathcal{F}^{\mathrm{ind}}|_{S'})$
(`figures/valid.tikz`): for a training set `S` and test point `xTest`, on `S' = insert xTest S`
it directs the red edge $\{f_0, f_{x_{\mathrm{test}}}\}$ towards $f_{x_{\mathrm{test}}}$ and all
other edges $\{f_0, f_i\}$ towards $f_0$. -/
noncomputable def badSingleEdgeOrientationInt (S : Finset ℤ) (xTest : ℤ) (S' : Finset ℤ) :
    OIGOrientation indicatorClassInt S' where
  head e :=
    let vTest : proj indicatorClassInt S' :=
      ⟨restrictToFinset S' (pointIndInt xTest),
        restrictToFinset_mem_proj (pointIndInt_mem_indicatorClassInt xTest) S'⟩
    if S' = insert xTest S ∧ vTest ∈ (e.1 : Sym2 (proj indicatorClassInt S')) then
      vTest
    else
      zeroProjVertexInt S'
  head_mem e := by
    dsimp only
    split_ifs with h
    · exact h.2
    · exact zeroProjVertexInt_mem_of_edge e

/-- Global orientation rule induced by `badSingleEdgeOrientationInt S xTest`. -/
noncomputable def badSingleEdgeOrientationRuleInt (S : Finset ℤ) (xTest : ℤ) :
    OrientationRule indicatorClassInt :=
  fun S' ↦ badSingleEdgeOrientationInt S xTest S'

theorem maxOutDegree_badSingleEdgeOrientationInt_le_one (S : Finset ℤ) (xTest : ℤ)
    (S' : Finset ℤ) :
    maxOutDegree (badSingleEdgeOrientationInt S xTest S') ≤ 1 := by
  rw [maxOutDegree_le_iff]
  intro v
  by_cases hv : v = zeroProjVertexInt S'
  · subst hv
    rw [outDegree]
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    rcases (Finset.mem_filter.mp he₁).2 with ⟨h0₁, hne₁⟩
    rcases (Finset.mem_filter.mp he₂).2 with ⟨h0₂, hne₂⟩
    dsimp [badSingleEdgeOrientationInt] at hne₁ hne₂
    split_ifs at hne₁ with h₁
    swap; · exact False.elim (hne₁ rfl)
    split_ifs at hne₂ with h₂
    swap; · exact False.elim (hne₂ rfl)
    exact Subtype.ext (Sym2.eq_of_ne_mem hne₁ h₁.2 h0₁ h₂.2 h0₂)
  · refine (Finset.card_le_card ?_).trans (card_incident_edges_le_one_of_ne_zeroProjVertexInt hv)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1

theorem isStrictValidOrientationRule_badSingleEdgeOrientationRuleInt (S : Finset ℤ) (xTest : ℤ) :
    IsStrictValidOrientationRule indicatorClassInt 1
      (badSingleEdgeOrientationRuleInt S xTest) :=
  maxOutDegree_badSingleEdgeOrientationInt_le_one S xTest

theorem oigPredict_badSingleEdgeOrientationRuleInt_eq_true {S : Finset ℤ} {xTest : ℤ}
    (hx : xTest ∉ S) :
    oigPredict indicatorClassInt (badSingleEdgeOrientationRuleInt S xTest) S zeroHypInt xTest =
      true := by
  have h_eq : extLabel S zeroHypInt xTest (!zeroHypInt xTest) =
      restrictToFinset (insert xTest S) (pointIndInt xTest) := by
    funext z; by_cases hz : z.1 = xTest <;> simp [extLabel, zeroHypInt, pointIndInt, hz]
  have halt : extLabel S zeroHypInt xTest (!zeroHypInt xTest) ∈
      proj indicatorClassInt (insert xTest S) := by
    rw [h_eq]
    exact restrictToFinset_mem_proj (pointIndInt_mem_indicatorClassInt xTest) (insert xTest S)
  rw [oigPredict_of_notMem_of_mem_proj (badSingleEdgeOrientationRuleInt S xTest)
    zeroHypInt_mem_indicatorClassInt hx halt]
  dsimp [badSingleEdgeOrientationRuleInt, badSingleEdgeOrientationInt]
  have hmem :
      (⟨restrictToFinset (insert xTest S) (pointIndInt xTest),
        restrictToFinset_mem_proj (pointIndInt_mem_indicatorClassInt xTest) (insert xTest S)⟩ :
          proj indicatorClassInt (insert xTest S)) ∈
      (s(⟨restrictToFinset (insert xTest S) zeroHypInt,
          restrictToFinset_mem_proj zeroHypInt_mem_indicatorClassInt (insert xTest S)⟩,
        ⟨extLabel S zeroHypInt xTest (!zeroHypInt xTest), halt⟩) :
          Sym2 (proj indicatorClassInt (insert xTest S))) := by
    rw [Sym2.mem_iff]; right; ext z; exact congr_fun h_eq.symm z
  split_ifs with h
  · simp [pointIndInt]
  · exact False.elim (h ⟨rfl, hmem⟩)

end Papers.arxiv_2212_09270
