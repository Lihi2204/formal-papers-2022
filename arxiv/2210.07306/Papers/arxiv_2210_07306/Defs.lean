module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import TauCeti.Combinatorics.Young.Corner

/-!
# Feynman Checkers and Young Diagrams: Core Definitions and Scaling

This module formalizes the foundational objects of Fedor Kuyanov and Alexey Slizkov,
*"Feynman checkers: number-theoretic properties"* (`arXiv:2210.07306`, Sections 1–2):

1. **Young diagrams of size `w × h` (§1)**:
   - `Papers.arxiv_2210_07306.YoungStripeDiagram`: the paper's formal representation as a weakly
     increasing
     sequence of `h ≥ 1` positive integers `1 ≤ x_1 ≤ ... ≤ x_h = w`, with step count
     `Papers.arxiv_2210_07306.YoungStripeDiagram.steps` counting distinct stripe lengths and
     finite sets
     `Papers.arxiv_2210_07306.oddStepDiagrams` / `Papers.arxiv_2210_07306.evenStepDiagrams`.
   - `Papers.arxiv_2210_07306.youngDiagramFinset`: the corresponding finite set of canonical
     `YoungDiagram`s of width `μ.rowLen 0 = w` and height `μ.colLen 0 = h`, partitioned into
     `Papers.arxiv_2210_07306.oddCornerYoungDiagrams` and
     `Papers.arxiv_2210_07306.evenCornerYoungDiagrams` by the parity of
     `(YoungDiagram.corners μ).card`.
2. **Feynman checkers model (§2, Definition 1 & Remark 2)**:
   - `Papers.arxiv_2210_07306.InLattice`: lattice membership `(x, t) ∈ ε ℤ² = {(x, t) : x/ε,
     t/ε ∈
     ℤ}`.
   - `Papers.arxiv_2210_07306.IsCheckerPath`, `Papers.arxiv_2210_07306.turns`,
     `Papers.arxiv_2210_07306.IsAdmissibleCheckerPath`, and
     `Papers.arxiv_2210_07306.admissiblePaths`: checker paths
     on `ε ℤ²` from `(0, 0)` to `(x, t)` containing `(ε, ε)` and orthogonal-step turn counts.
   - `Papers.arxiv_2210_07306.waveFunction` (`a(x, t, m, ε)`), `Papers.arxiv_2210_07306.prob`
     (`P`),
     `Papers.arxiv_2210_07306.tildeA1` (`ã_1`), `Papers.arxiv_2210_07306.tildeA2` (`ã_2`),
     `Papers.arxiv_2210_07306.tildeA`
     (`ã_k`), `Papers.arxiv_2210_07306.theta` (`θ`), and default `ε = 1` / `m = ε = 1`
     specializations.
   - `Papers.arxiv_2210_07306.waveFunction_eps_scaling` (Remark 2):
     `a(x, t, m, ε) = a(x / ε, t / ε, m * ε, 1)` for `ε > 0`, with induced scaling identities for
     `prob`, `tildeA1`, `tildeA2`, `tildeA`, and `theta`.

## Main declarations

- `Papers.arxiv_2210_07306.YoungStripeDiagram`,
  `Papers.arxiv_2210_07306.YoungStripeDiagram.steps`,
  `Papers.arxiv_2210_07306.oddStepDiagrams`, `Papers.arxiv_2210_07306.evenStepDiagrams`,
  `Papers.arxiv_2210_07306.oddStepCount`, `Papers.arxiv_2210_07306.evenStepCount`
- `Papers.arxiv_2210_07306.youngDiagramFinset`,
  `Papers.arxiv_2210_07306.oddCornerYoungDiagrams`,
  `Papers.arxiv_2210_07306.evenCornerYoungDiagrams`
- `Papers.arxiv_2210_07306.InLattice`, `Papers.arxiv_2210_07306.OrthogonalVec`,
  `Papers.arxiv_2210_07306.IsCheckerPath`,
  `Papers.arxiv_2210_07306.turns`, `Papers.arxiv_2210_07306.IsAdmissibleCheckerPath`,
  `Papers.arxiv_2210_07306.admissiblePaths`, `Papers.arxiv_2210_07306.mem_admissiblePaths_iff`
- `Papers.arxiv_2210_07306.waveFunction`, `Papers.arxiv_2210_07306.prob`,
  `Papers.arxiv_2210_07306.tildeA1`,
  `Papers.arxiv_2210_07306.tildeA2`, `Papers.arxiv_2210_07306.tildeA`,
  `Papers.arxiv_2210_07306.theta`
- `Papers.arxiv_2210_07306.waveFunction_eps_scaling`,
  `Papers.arxiv_2210_07306.tildeA1_eps_scaling`,
  `Papers.arxiv_2210_07306.tildeA2_eps_scaling`, `Papers.arxiv_2210_07306.theta_eps_scaling`

## Source correspondence

- §1, p. 1 (formal definition of Young diagram of size `w × h` and number of steps):
  `YoungStripeDiagram`, `YoungStripeDiagram.steps`, `oddStepDiagrams`, `evenStepDiagrams`,
  `youngDiagramFinset`, `oddCornerYoungDiagrams`, `evenCornerYoungDiagrams`.
- §2, Definition 1 (`\label{checkers-definition}`, equation `\label{a-definition}`):
  `InLattice`, `OrthogonalVec`, `IsCheckerPath`, `turns`, `IsAdmissibleCheckerPath`,
  `admissiblePaths`, `waveFunction`, `prob`, `tildeA1`, `tildeA2`, `tildeA`,
  `waveFunctionEps1`, `waveFunctionStd`, `tildeA1Eps1`, `tildeA1Std`, `tildeA2Eps1`, `tildeA2Std`.
- §2, Remark 2:
  `waveFunction_eps_scaling`, `prob_eps_scaling`, `tildeA1_eps_scaling`, `tildeA2_eps_scaling`,
  `tildeA_eps_scaling`.
- §2, Proposition 4 phase:
  `theta`, `thetaEps1`, `thetaStd`, `theta_eps_scaling`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Section 1: Young diagrams of size `w × h` and step counts -/

/-- A **Young diagram of size `w × h`** in the formal stripe representation of §1: a sequence of
`h ≥ 1` positive integers `1 ≤ x_0 ≤ ... ≤ x_{h - 1} = w` representing stripe lengths from top to
bottom. -/
@[ext]
structure YoungStripeDiagram (w h : ℕ) where
  /-- Height positivity `h ≥ 1` ensuring the bottom stripe `x_{h - 1}` exists. -/
  height_pos : 0 < h
  /-- Stripe lengths `x_0, ..., x_{h - 1}` from top to bottom. -/
  stripe : Fin h → ℕ
  /-- Every stripe length is a positive integer. -/
  stripe_pos : ∀ i : Fin h, 1 ≤ stripe i
  /-- Stripe lengths increase weakly from top to bottom. -/
  mono : Monotone stripe
  /-- The bottom stripe has length `w`. -/
  last_eq : stripe ⟨h - 1, Nat.sub_lt height_pos zero_lt_one⟩ = w

namespace YoungStripeDiagram

instance instDecidableEq {w h : ℕ} : DecidableEq (YoungStripeDiagram w h) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.stripe = D₂.stripe) YoungStripeDiagram.ext_iff.symm

/-- Every stripe of `D : YoungStripeDiagram w h` has length at most `w`. -/
theorem stripe_le_width {w h : ℕ} (D : YoungStripeDiagram w h) (i : Fin h) : D.stripe i ≤ w := by
  have hle : i ≤ ⟨h - 1, Nat.sub_lt D.height_pos zero_lt_one⟩ := by
    change i.val ≤ h - 1
    omega
  exact (D.mono hle).trans D.last_eq.le

/-- Any `YoungStripeDiagram w h` implies `1 ≤ w`. -/
theorem width_pos {w h : ℕ} (D : YoungStripeDiagram w h) : 0 < w := by
  have h1 := D.stripe_pos ⟨h - 1, Nat.sub_lt D.height_pos zero_lt_one⟩
  rw [D.last_eq] at h1
  exact h1

noncomputable instance instFintype (w h : ℕ) : Fintype (YoungStripeDiagram w h) := by
  classical
  by_cases hh : 0 < h
  · refine Fintype.ofInjective
      (fun D : YoungStripeDiagram w h ↦ fun i : Fin h ↦
        (⟨D.stripe i, Nat.lt_succ_of_le (D.stripe_le_width i)⟩ : Fin (w + 1))) ?_
    intro D₁ D₂ heq
    ext i
    exact Fin.mk.inj_iff.mp (congr_fun heq i)
  · exact ⟨∅, fun D ↦ (hh D.height_pos).elim⟩

/-- The **number of steps** (outer corners) of a Young diagram `D`: the number of distinct stripe
lengths among `x_0, ..., x_{h - 1}` (§1). -/
def steps {w h : ℕ} (D : YoungStripeDiagram w h) : ℕ :=
  (Finset.univ.image D.stripe).card

theorem steps_def {w h : ℕ} (D : YoungStripeDiagram w h) :
    D.steps = (Finset.univ.image D.stripe).card := by
  rfl

end YoungStripeDiagram

/-- Finite set of Young stripe diagrams of size `w × h` with an odd number of steps. -/
noncomputable def oddStepDiagrams (w h : ℕ) : Finset (YoungStripeDiagram w h) := by
  classical
  exact Finset.univ.filter fun D ↦ Odd D.steps

/-- Finite set of Young stripe diagrams of size `w × h` with an even number of steps. -/
noncomputable def evenStepDiagrams (w h : ℕ) : Finset (YoungStripeDiagram w h) := by
  classical
  exact Finset.univ.filter fun D ↦ Even D.steps

@[simp, grind =]
theorem mem_oddStepDiagrams {w h : ℕ} {D : YoungStripeDiagram w h} :
    D ∈ oddStepDiagrams w h ↔ Odd D.steps := by
  classical
  simp [oddStepDiagrams]

@[simp, grind =]
theorem mem_evenStepDiagrams {w h : ℕ} {D : YoungStripeDiagram w h} :
    D ∈ evenStepDiagrams w h ↔ Even D.steps := by
  classical
  simp [evenStepDiagrams]

/-- Number of Young stripe diagrams of size `w × h` with an odd number of steps. -/
noncomputable def oddStepCount (w h : ℕ) : ℕ :=
  (oddStepDiagrams w h).card

/-- Number of Young stripe diagrams of size `w × h` with an even number of steps. -/
noncomputable def evenStepCount (w h : ℕ) : ℕ :=
  (evenStepDiagrams w h).card

theorem oddStepCount_def (w h : ℕ) : oddStepCount w h = (oddStepDiagrams w h).card := by rfl

theorem evenStepCount_def (w h : ℕ) : evenStepCount w h = (evenStepDiagrams w h).card := by rfl

/-- Canonical `YoungDiagram`s of width `μ.rowLen 0 = w` and height `μ.colLen 0 = h` as a finite
set. -/
noncomputable def youngDiagramFinset (w h : ℕ) : Finset YoungDiagram := by
  classical
  let lowerCells : Finset (Finset (ℕ × ℕ)) :=
    (Finset.range h ×ˢ Finset.range w).powerset.filter
      (fun s : Finset (ℕ × ℕ) ↦ IsLowerSet (s : Set (ℕ × ℕ)))
  exact (lowerCells.attach.image
    (fun (sub : { s : Finset (ℕ × ℕ) // s ∈ lowerCells }) ↦
      (⟨sub.val, (Finset.mem_filter.mp sub.property).2⟩ : YoungDiagram))).filter
      fun μ ↦ μ.rowLen 0 = w ∧ μ.colLen 0 = h

@[simp, grind =]
theorem mem_youngDiagramFinset {w h : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagramFinset w h ↔ μ.rowLen 0 = w ∧ μ.colLen 0 = h := by
  classical
  unfold youngDiagramFinset
  rw [Finset.mem_filter]
  refine ⟨fun ⟨_, hμ⟩ ↦ hμ, fun ⟨hr, hc⟩ ↦ ⟨?_, hr, hc⟩⟩
  rw [Finset.mem_image]
  have hcells : μ.cells ∈ (Finset.range h ×ˢ Finset.range w).powerset.filter
      (fun s : Finset (ℕ × ℕ) ↦ IsLowerSet (s : Set (ℕ × ℕ))) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp ↦ ?_, μ.isLowerSet⟩
    rw [YoungDiagram.mem_cells] at hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hp0 : (p.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le p.2) hp
    have h0p : (0, p.2) ∈ μ := μ.up_left_mem (Nat.zero_le p.1) le_rfl hp
    exact ⟨hc ▸ YoungDiagram.mem_iff_lt_colLen.mp hp0, hr ▸ YoungDiagram.mem_iff_lt_rowLen.mp h0p⟩
  exact ⟨⟨μ.cells, hcells⟩, Finset.mem_attach _ _, rfl⟩

/-- Canonical `YoungDiagram`s of width `w` and height `h` having an odd number of outer corners
`(YoungDiagram.corners μ).card`. -/
noncomputable def oddCornerYoungDiagrams (w h : ℕ) : Finset YoungDiagram := by
  classical
  exact (youngDiagramFinset w h).filter fun μ ↦ Odd (YoungDiagram.corners μ).card

/-- Canonical `YoungDiagram`s of width `w` and height `h` having an even number of outer corners
`(YoungDiagram.corners μ).card`. -/
noncomputable def evenCornerYoungDiagrams (w h : ℕ) : Finset YoungDiagram := by
  classical
  exact (youngDiagramFinset w h).filter fun μ ↦ Even (YoungDiagram.corners μ).card

@[simp, grind =]
theorem mem_oddCornerYoungDiagrams {w h : ℕ} {μ : YoungDiagram} :
    μ ∈ oddCornerYoungDiagrams w h ↔
      μ ∈ youngDiagramFinset w h ∧ Odd (YoungDiagram.corners μ).card := by
  classical
  simp [oddCornerYoungDiagrams]

@[simp, grind =]
theorem mem_evenCornerYoungDiagrams {w h : ℕ} {μ : YoungDiagram} :
    μ ∈ evenCornerYoungDiagrams w h ↔
      μ ∈ youngDiagramFinset w h ∧ Even (YoungDiagram.corners μ).card := by
  classical
  simp [evenCornerYoungDiagrams]

/-! ### Section 2: Lattice `ε ℤ²`, checker paths, and turns -/

/-- Membership in the rescaled lattice `ε ℤ² = {(x, t) : x / ε, t / ε ∈ ℤ}` (Definition 1). -/
def InLattice (ε : ℝ) (p : ℝ × ℝ) : Prop :=
  (∃ nx : ℤ, p.1 / ε = nx) ∧ (∃ nt : ℤ, p.2 / ε = nt)

theorem inLattice_def (ε : ℝ) (p : ℝ × ℝ) :
    InLattice ε p ↔ (∃ nx : ℤ, p.1 / ε = nx) ∧ (∃ nt : ℤ, p.2 / ε = nt) := by
  rfl

theorem inLattice_iff_exists_mul {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ} :
    InLattice ε p ↔ ∃ nx nt : ℤ, p = (nx * ε, nt * ε) := by
  rw [inLattice_def]
  constructor
  · rintro ⟨⟨nx, hnx⟩, ⟨nt, hnt⟩⟩
    refine ⟨nx, nt, Prod.ext ?_ ?_⟩
    · exact (div_eq_iff hε).mp hnx
    · exact (div_eq_iff hε).mp hnt
  · rintro ⟨nx, nt, rfl⟩
    exact ⟨⟨nx, mul_div_cancel_right₀ _ hε⟩, ⟨nt, mul_div_cancel_right₀ _ hε⟩⟩

@[simp]
theorem inLattice_zero {ε : ℝ} (hε : ε ≠ 0) : InLattice ε (0, 0) :=
  (inLattice_iff_exists_mul hε).mpr ⟨0, 0, by simp⟩

@[simp]
theorem inLattice_eps_eps {ε : ℝ} (hε : ε ≠ 0) : InLattice ε (ε, ε) :=
  (inLattice_iff_exists_mul hε).mpr ⟨1, 1, by simp⟩

@[simp, grind =]
theorem inLattice_one_iff {p : ℝ × ℝ} :
    InLattice 1 p ↔ (∃ nx : ℤ, p.1 = nx) ∧ (∃ nt : ℤ, p.2 = nt) := by
  simp [InLattice]

/-- Euclidean orthogonality of two step vectors in `ℝ²`. -/
def OrthogonalVec (u v : ℝ × ℝ) : Prop :=
  u.1 * v.1 + u.2 * v.2 = 0

theorem orthogonalVec_def (u v : ℝ × ℝ) :
    OrthogonalVec u v ↔ u.1 * v.1 + u.2 * v.2 = 0 := by
  rfl

/-- A finite nonempty sequence `s : List (ℝ × ℝ)` of lattice points in `ε ℤ²` is a **checker
path**
if every displacement `s[j + 1] - s[j]` equals `(ε, ε)` or `(-ε, ε)` (Definition 1). -/
def IsCheckerPath (ε : ℝ) (s : List (ℝ × ℝ)) : Prop :=
  s ≠ [] ∧ (∀ p ∈ s, InLattice ε p) ∧
    ∀ (j : ℕ) (hj : j + 1 < s.length),
      s[j + 1] - s[j] = (ε, ε) ∨ s[j + 1] - s[j] = (-ε, ε)

theorem isCheckerPath_def (ε : ℝ) (s : List (ℝ × ℝ)) :
    IsCheckerPath ε s ↔
      s ≠ [] ∧ (∀ p ∈ s, InLattice ε p) ∧
        ∀ (j : ℕ) (hj : j + 1 < s.length),
          s[j + 1] - s[j] = (ε, ε) ∨ s[j + 1] - s[j] = (-ε, ε) := by
  rfl

/-- Number of interior vertices `s[j]` (`1 ≤ j`, `j + 1 < s.length`) of a path `s` at which the
vectors to the next and previous points, `s[j + 1] - s[j]` and `s[j - 1] - s[j]`, are orthogonal
(Definition 1). -/
noncomputable def turns (s : List (ℝ × ℝ)) : ℕ := by
  classical
  exact ((Finset.range s.length).filter fun j ↦
    ∃ (h1 : 1 ≤ j) (h2 : j + 1 < s.length),
      OrthogonalVec (s[j + 1] - s[j]) (s[j - 1]'(by omega) - s[j])).card

/-- Predicate that `s` is a checker path on `ε ℤ²` from `(0, 0)` to `(x, t)` containing `(ε, ε)`
(Definition 1). -/
def IsAdmissibleCheckerPath (x t ε : ℝ) (s : List (ℝ × ℝ)) : Prop :=
  IsCheckerPath ε s ∧ s.head? = some (0, 0) ∧ s.getLast? = some (x, t) ∧ (ε, ε) ∈ s

theorem isAdmissibleCheckerPath_def (x t ε : ℝ) (s : List (ℝ × ℝ)) :
    IsAdmissibleCheckerPath x t ε s ↔
      IsCheckerPath ε s ∧ s.head? = some (0, 0) ∧ s.getLast? = some (x, t) ∧ (ε, ε) ∈ s := by
  rfl

/-! ### Explicit step-sign parameterization of checker paths -/

/-- The `k`-th vertex (`k : Fin (n + 1)`) of the checker path starting at `(0, 0)` with `n` step
signs `σ : Fin n → Bool` (`true` for `(+ε, ε)`, `false` for `(-ε, ε)`). -/
def vertexOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) (k : Fin (n + 1)) : ℝ × ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val), (if σ i then ε else -ε),
    (k.val : ℝ) * ε)

/-- The checker path `s : List (ℝ × ℝ)` of length `n + 1` starting at `(0, 0)` determined by step
signs `σ : Fin n → Bool`. -/
def pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) : List (ℝ × ℝ) :=
  List.ofFn (vertexOfSigns ε σ)

@[simp]
theorem length_pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) :
    (pathOfSigns ε σ).length = n + 1 := by
  simp [pathOfSigns]

@[simp]
theorem head?_pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) :
    (pathOfSigns ε σ).head? = some (0, 0) := by
  simp [pathOfSigns, vertexOfSigns]

@[simp]
theorem getLast?_pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) :
    (pathOfSigns ε σ).getLast? =
      some (∑ i : Fin n, (if σ i then ε else -ε), (n : ℝ) * ε) := by
  have hlen : (pathOfSigns ε σ).length = n + 1 := length_pathOfSigns ε σ
  rw [List.getLast?_eq_getElem?, hlen]
  simp only [Nat.add_sub_cancel, pathOfSigns, List.getElem?_ofFn]
  rw [dite_eq_left (Nat.lt_succ_self n)]
  congr 1
  simp only [vertexOfSigns, Prod.mk.injEq, and_true]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

theorem step_pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) (j : ℕ) (hj : j < n) :
    (pathOfSigns ε σ)[j + 1]'(by simp; omega) - (pathOfSigns ε σ)[j]'(by simp; omega) =
      (if σ ⟨j, hj⟩ then ε else -ε, ε) := by
  simp only [pathOfSigns, List.getElem_ofFn, vertexOfSigns]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by
    simp
  ext
  · simp only [Prod.fst_sub, hfilt, Finset.sum_insert hnotMem]
    ring
  · simp only [Prod.snd_sub, Nat.cast_add, Nat.cast_one]
    ring

theorem isCheckerPath_pathOfSigns {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (σ : Fin n → Bool) :
    IsCheckerPath ε (pathOfSigns ε σ) := by
  refine ⟨by simp [pathOfSigns], ?_, ?_⟩
  · intro p hp
    rw [pathOfSigns, List.mem_ofFn] at hp
    rcases hp with ⟨k, rfl⟩
    rw [inLattice_iff_exists_mul hε]
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val),
      (if σ i then (1 : ℤ) else -1), k.val, ?_⟩
    ext
    · simp only [vertexOfSigns, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    · simp [vertexOfSigns]
  · intro j hj
    rw [length_pathOfSigns] at hj
    have hjn : j < n := by omega
    rw [step_pathOfSigns ε σ j hjn]
    cases σ ⟨j, hjn⟩ <;> simp

theorem pathOfSigns_injective {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} :
    Function.Injective (pathOfSigns ε : (Fin n → Bool) → List (ℝ × ℝ)) := by
  intro σ₁ σ₂ h
  ext ⟨j, hj⟩
  have hstep1 := step_pathOfSigns ε σ₁ j hj
  have hstep2 := step_pathOfSigns ε σ₂ j hj
  have heq : (if σ₁ ⟨j, hj⟩ then ε else -ε, ε) = (if σ₂ ⟨j, hj⟩ then ε else -ε, ε) := by
    rw [← hstep1, ← hstep2]
    simp only [h]
  have hfst : (if σ₁ ⟨j, hj⟩ then ε else -ε) = (if σ₂ ⟨j, hj⟩ then ε else -ε) :=
    congr_arg Prod.fst heq
  cases h1 : σ₁ ⟨j, hj⟩ <;> cases h2 : σ₂ ⟨j, hj⟩
  · rfl
  · exfalso; rw [h1, h2] at hfst; simp at hfst; exact hε (by linarith)
  · exfalso; rw [h1, h2] at hfst; simp at hfst; exact hε (by linarith)
  · rfl

theorem eq_pathOfSigns_of_isCheckerPath {ε : ℝ} (hε : 0 < ε) {s : List (ℝ × ℝ)}
    (hs : IsCheckerPath ε s) (hhead : s.head? = some (0, 0)) :
    ∃ σ : Fin (s.length - 1) → Bool, s = pathOfSigns ε σ := by
  have hslen : 1 ≤ s.length := List.length_pos_of_ne_nil hs.1
  let n := s.length - 1
  have hn : s.length = n + 1 := (Nat.sub_add_cancel hslen).symm
  let σ : Fin n → Bool := fun i ↦ decide (0 < (s[i.val + 1]'(by omega) - s[i.val]'(by omega)).1)
  refine ⟨σ, List.ext_getElem (by simp [hn]) fun k hk1 hk2 ↦ ?_⟩
  induction k with
  | zero =>
    have h0 : s[0] = (0, 0) := by
      rw [List.head?_eq_some_iff] at hhead
      rcases hhead with ⟨t, ht⟩
      simp [ht]
    rw [h0]
    simp [pathOfSigns, vertexOfSigns]
  | succ k ih =>
    have hkn : k < n := by omega
    have ihk := ih (by omega) (by omega)
    have hstep_s := hs.2.2 k (by omega)
    have hstep_p := step_pathOfSigns ε σ k hkn
    have hmatch : s[k + 1] - s[k]'(by omega) =
        (pathOfSigns ε σ)[k + 1] - (pathOfSigns ε σ)[k]'(by simp; omega) := by
      rw [hstep_p]
      rcases hstep_s with hpos | hneg
      · have hpos1 : (s[k + 1] - s[k]'(by omega)).1 = ε := congr_arg Prod.fst hpos
        have hb : σ ⟨k, hkn⟩ = true := by
          simp only [σ, decide_eq_true_eq]
          linarith
        rw [hb, hpos]; simp
      · have hneg1 : (s[k + 1] - s[k]'(by omega)).1 = -ε := congr_arg Prod.fst hneg
        have hb : σ ⟨k, hkn⟩ = false := by
          simp only [σ, decide_eq_false_iff_not, not_lt]
          linarith
        rw [hb, hneg]; simp
    calc s[k + 1] = (s[k + 1] - s[k]'(by omega)) + s[k]'(by omega) := (sub_add_cancel _ _).symm
      _ = ((pathOfSigns ε σ)[k + 1] - (pathOfSigns ε σ)[k]'(by simp; omega)) +
            (pathOfSigns ε σ)[k]'(by simp; omega) := by rw [hmatch, ihk]
      _ = (pathOfSigns ε σ)[k + 1] := sub_add_cancel _ _

theorem turns_pathOfSigns {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (σ : Fin n → Bool) :
    turns (pathOfSigns ε σ) =
      ((Finset.range n).filter fun j ↦
        ∃ (h1 : 1 ≤ j) (h2 : j < n), σ ⟨j, h2⟩ ≠ σ ⟨j - 1, by omega⟩).card := by
  classical
  have hlen : (pathOfSigns ε σ).length = n + 1 := length_pathOfSigns ε σ
  unfold turns
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj_len, h1, h2, horth⟩
    have hjn : j < n := by omega
    refine ⟨hjn, h1, hjn, ?_⟩
    have hs_next := step_pathOfSigns ε σ j hjn
    have hs_prev := step_pathOfSigns ε σ (j - 1) (by omega)
    have hprev_neg : (pathOfSigns ε σ)[j - 1]'(by omega) - (pathOfSigns ε σ)[j]'(by omega) =
        -(if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by
      have hidx : j - 1 + 1 = j := by omega
      have hsub : (pathOfSigns ε σ)[j]'(by omega) - (pathOfSigns ε σ)[j - 1]'(by omega) =
          (if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by
        simpa [hidx] using hs_prev
      calc (pathOfSigns ε σ)[j - 1]'(by omega) - (pathOfSigns ε σ)[j]'(by omega)
          = -((pathOfSigns ε σ)[j]'(by omega) - (pathOfSigns ε σ)[j - 1]'(by omega)) := by abel
        _ = -(if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by rw [hsub]
    rw [hs_next, hprev_neg, OrthogonalVec] at horth
    intro heq
    rw [heq] at horth
    cases hb : σ ⟨j - 1, by omega⟩
    · rw [hb] at horth
      have hsq : ε * ε = 0 := by
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_neg, Prod.snd_neg] at horth
        linarith
      exact hε (mul_self_eq_zero.mp hsq)
    · rw [hb] at horth
      have hsq : ε * ε = 0 := by
        simp only [↓reduceIte, Prod.fst_neg, Prod.snd_neg] at horth
        linarith
      exact hε (mul_self_eq_zero.mp hsq)
  · rintro ⟨hjn, h1, _, hne⟩
    refine ⟨by omega, h1, by omega, ?_⟩
    have hs_next := step_pathOfSigns ε σ j hjn
    have hs_prev := step_pathOfSigns ε σ (j - 1) (by omega)
    have hprev_neg : (pathOfSigns ε σ)[j - 1]'(by omega) - (pathOfSigns ε σ)[j]'(by omega) =
        -(if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by
      have hidx : j - 1 + 1 = j := by omega
      have hsub : (pathOfSigns ε σ)[j]'(by omega) - (pathOfSigns ε σ)[j - 1]'(by omega) =
          (if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by
        simpa [hidx] using hs_prev
      calc (pathOfSigns ε σ)[j - 1]'(by omega) - (pathOfSigns ε σ)[j]'(by omega)
          = -((pathOfSigns ε σ)[j]'(by omega) - (pathOfSigns ε σ)[j - 1]'(by omega)) := by abel
        _ = -(if σ ⟨j - 1, by omega⟩ then ε else -ε, ε) := by rw [hsub]
    rw [hs_next, hprev_neg, OrthogonalVec]
    cases hb1 : σ ⟨j, hjn⟩ <;> cases hb2 : σ ⟨j - 1, by omega⟩
    · exact (hne (hb1.trans hb2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_neg, Prod.snd_neg]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_neg, Prod.snd_neg]; ring
    · exact (hne (hb1.trans hb2.symm)).elim

theorem mem_eps_eps_pathOfSigns_iff {ε : ℝ} (hε : 0 < ε) {n : ℕ} (σ : Fin n → Bool) :
    (ε, ε) ∈ pathOfSigns ε σ ↔ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true := by
  rw [pathOfSigns, List.mem_ofFn]
  constructor
  · rintro ⟨k, hk⟩
    simp only [vertexOfSigns, Prod.mk.injEq] at hk
    have hk1 : k.val = 1 := by
      have : (k.val : ℝ) = 1 := by nlinarith [hk.2, hε]
      exact_mod_cast this
    have hn : 0 < n := by omega
    refine ⟨hn, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < k.val) = {⟨0, hn⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hfst := hk.1
    rw [hfilt, Finset.sum_singleton] at hfst
    cases hb : σ ⟨0, hn⟩
    · rw [hb] at hfst
      simp only [Bool.false_eq_true, ↓reduceIte] at hfst
      linarith
    · rfl
  · rintro ⟨hn, h0⟩
    refine ⟨⟨1, by omega⟩, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < (1 : ℕ)) = {⟨0, hn⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp only [vertexOfSigns, Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (1 : ℕ)),
      (if σ i then ε else -ε)) = ε
    rw [hfilt, Finset.sum_singleton, h0]
    simp

/-- Finite set of all admissible checker paths on `ε ℤ²` from `(0, 0)` to `(x, t)` containing
`(ε, ε)` (for `ε > 0`; empty if `ε ≤ 0`). -/
noncomputable def admissiblePaths (x t ε : ℝ) : Finset (List (ℝ × ℝ)) := by
  classical
  exact if 0 < ε then
    ((Finset.univ : Finset (Fin ⌊t / ε⌋₊ → Bool)).image (pathOfSigns ε)).filter
      (IsAdmissibleCheckerPath x t ε)
  else ∅

theorem mem_admissiblePaths_iff {x t ε : ℝ} (hε : 0 < ε) {s : List (ℝ × ℝ)} :
    s ∈ admissiblePaths x t ε ↔ IsAdmissibleCheckerPath x t ε s := by
  classical
  unfold admissiblePaths
  rw [ite_eq_left hε]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨?_, hs⟩⟩
  rcases eq_pathOfSigns_of_isCheckerPath hε hs.1 hs.2.1 with ⟨σ, hσ⟩
  have hlast := hs.2.2.1
  rw [hσ, getLast?_pathOfSigns, Option.some.injEq, Prod.mk.injEq] at hlast
  have ht : t / ε = (s.length - 1 : ℕ) := by
    rw [← hlast.2, mul_div_cancel_right₀ _ hε.ne']
  have hfloor : ⌊t / ε⌋₊ = s.length - 1 := by
    rw [ht, Nat.floor_natCast]
  refine ⟨σ ∘ Fin.cast hfloor, Eq.trans ?_ hσ.symm⟩
  generalize s.length - 1 = k at hfloor σ
  cases hfloor
  rfl

/-! ### Wave function `a`, probability `P`, `ã_1`, `ã_2`, `θ`, and `ε`-scaling -/

/-- The **Feynman checkers wave function** `a(x, t, m, ε)` (Definition 1, equation (1)):
`a(x, t, m, ε) := (1 + m^2 ε^2)^((1 - t/ε)/2) * i * ∑_s (-i m ε)^(turns s)`, summed over all
checker paths `s` on `ε ℤ²` from `(0, 0)` to `(x, t)` containing `(ε, ε)`. -/
noncomputable def waveFunction (x t m ε : ℝ) : ℂ :=
  ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - t / ε) / 2) : ℝ) * Complex.I *
    ∑ s ∈ admissiblePaths x t ε, (-Complex.I * (m : ℂ) * (ε : ℂ)) ^ turns s

theorem waveFunction_def (x t m ε : ℝ) :
    waveFunction x t m ε =
      ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - t / ε) / 2) : ℝ) * Complex.I *
        ∑ s ∈ admissiblePaths x t ε, (-Complex.I * (m : ℂ) * (ε : ℂ)) ^ turns s := by
  rfl

/-- Electron detection probability `P(x, t, m, ε) := |a(x, t, m, ε)|^2` (Definition 1). -/
noncomputable def prob (x t m ε : ℝ) : ℝ :=
  ‖waveFunction x t m ε‖ ^ 2

theorem prob_def (x t m ε : ℝ) : prob x t m ε = ‖waveFunction x t m ε‖ ^ 2 := by rfl

/-- Shifted real part `ã_1(x, t, m, ε) := Re a(x, t + ε, m, ε)` (Definition 1). -/
noncomputable def tildeA1 (x t m ε : ℝ) : ℝ :=
  (waveFunction x (t + ε) m ε).re

theorem tildeA1_def (x t m ε : ℝ) : tildeA1 x t m ε = (waveFunction x (t + ε) m ε).re := by rfl

/-- Shifted imaginary part `ã_2(x, t, m, ε) := Im a(x + ε, t + ε, m, ε)` (Definition 1). -/
noncomputable def tildeA2 (x t m ε : ℝ) : ℝ :=
  (waveFunction (x + ε) (t + ε) m ε).im

theorem tildeA2_def (x t m ε : ℝ) :
    tildeA2 x t m ε = (waveFunction (x + ε) (t + ε) m ε).im := by
  rfl

/-- Indexed family `ã_k(x, t, m, ε)` (`k ∈ {1, 2}`) combining `ã_1` and `ã_2` for Theorem 3. -/
noncomputable def tildeA (k : ℕ) (x t m ε : ℝ) : ℝ :=
  if k = 1 then tildeA1 x t m ε else if k = 2 then tildeA2 x t m ε else 0

theorem tildeA_def (k : ℕ) (x t m ε : ℝ) :
    tildeA k x t m ε =
      if k = 1 then tildeA1 x t m ε else if k = 2 then tildeA2 x t m ε else 0 := by
  rw [tildeA]

@[simp, grind =]
theorem tildeA_one (x t m ε : ℝ) : tildeA 1 x t m ε = tildeA1 x t m ε := by
  simp [tildeA]

@[simp, grind =]
theorem tildeA_two (x t m ε : ℝ) : tildeA 2 x t m ε = tildeA2 x t m ε := by
  simp [tildeA]

/-- Wave function `a(x, t, m) := a(x, t, m, 1)` omitting `ε` when `ε = 1` (Definition 1). -/
noncomputable abbrev waveFunctionEps1 (x t m : ℝ) : ℂ := waveFunction x t m 1

/-- Wave function `a(x, t) := a(x, t, 1, 1)` omitting `m, ε` when `m = ε = 1` (Definition 1). -/
noncomputable abbrev waveFunctionStd (x t : ℝ) : ℂ := waveFunction x t 1 1

/-- Shifted real part `ã_1(x, t, m) := ã_1(x, t, m, 1)` when `ε = 1` (Definition 1). -/
noncomputable abbrev tildeA1Eps1 (x t m : ℝ) : ℝ := tildeA1 x t m 1

/-- Shifted real part `ã_1(x, t) := ã_1(x, t, 1, 1)` when `m = ε = 1` (Definition 1). -/
noncomputable abbrev tildeA1Std (x t : ℝ) : ℝ := tildeA1 x t 1 1

/-- Shifted imaginary part `ã_2(x, t, m) := ã_2(x, t, m, 1)` when `ε = 1` (Definition 1). -/
noncomputable abbrev tildeA2Eps1 (x t m : ℝ) : ℝ := tildeA2 x t m 1

/-- Shifted imaginary part `ã_2(x, t) := ã_2(x, t, 1, 1)` when `m = ε = 1` (Definition 1). -/
noncomputable abbrev tildeA2Std (x t : ℝ) : ℝ := tildeA2 x t 1 1

/-- The asymptotic phase function `θ(x, t, m, ε)` from Proposition 4, equation (2):
`(t / ε) * (arcsin (m ε / √((1 + m^2 ε^2)(1 - (x/t)^2))) -
  (x/t) * arcsin (m ε (x/t) / √(1 - (x/t)^2))) + π / 4`. -/
noncomputable def theta (x t m ε : ℝ) : ℝ :=
  (t / ε) *
      (Real.arcsin (m * ε / Real.sqrt ((1 + m ^ 2 * ε ^ 2) * (1 - (x / t) ^ 2))) -
        (x / t) * Real.arcsin (m * ε * (x / t) / Real.sqrt (1 - (x / t) ^ 2))) +
    Real.pi / 4

theorem theta_def (x t m ε : ℝ) :
    theta x t m ε =
      (t / ε) *
          (Real.arcsin (m * ε / Real.sqrt ((1 + m ^ 2 * ε ^ 2) * (1 - (x / t) ^ 2))) -
            (x / t) * Real.arcsin (m * ε * (x / t) / Real.sqrt (1 - (x / t) ^ 2))) +
        Real.pi / 4 := by
  rfl

/-- Phase `θ(x, t, m) := θ(x, t, m, 1)` when `ε = 1` (§2, after Proposition 4). -/
noncomputable abbrev thetaEps1 (x t m : ℝ) : ℝ := theta x t m 1

/-- Phase `θ(x, t) := θ(x, t, 1, 1)` when `m = ε = 1` (§2, after Proposition 4). -/
noncomputable abbrev thetaStd (x t : ℝ) : ℝ := theta x t 1 1

/-! ### Remark 2: Lattice step normalization `ε ↦ 1` -/

/-- Rescaling all vertices of `pathOfSigns 1 σ` by `(ε, ε)` yields `pathOfSigns ε σ`. -/
theorem map_scale_pathOfSigns (ε : ℝ) {n : ℕ} (σ : Fin n → Bool) :
    (pathOfSigns 1 σ).map (fun p ↦ (p.1 * ε, p.2 * ε)) = pathOfSigns ε σ := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_map, pathOfSigns, List.getElem_ofFn, vertexOfSigns, Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

theorem isAdmissibleCheckerPath_pathOfSigns_iff {x t ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (σ : Fin n → Bool) :
    IsAdmissibleCheckerPath x t ε (pathOfSigns ε σ) ↔
      (∑ i : Fin n, (if σ i then ε else -ε)) = x ∧
        (n : ℝ) * ε = t ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true := by
  simp only [IsAdmissibleCheckerPath, isCheckerPath_pathOfSigns hε.ne', head?_pathOfSigns,
    getLast?_pathOfSigns, Option.some.injEq, Prod.mk.injEq, mem_eps_eps_pathOfSigns_iff hε,
    true_and, and_assoc]

/-- **Remark 2**: for every `ε > 0`,
`a(x, t, m, ε) = a(x / ε, t / ε, m * ε, 1)`. -/
theorem waveFunction_eps_scaling {x t m ε : ℝ} (hε : 0 < ε) :
    waveFunction x t m ε = waveFunction (x / ε) (t / ε) (m * ε) 1 := by
  classical
  have hε0 : ε ≠ 0 := hε.ne'
  let n := ⌊t / ε⌋₊
  have hn_eq : ⌊(t / ε) / 1⌋₊ = n := by simp [n]
  rw [waveFunction_def, waveFunction_def]
  have hpref : ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - t / ε) / 2) : ℝ) =
      ((1 + (m * ε) ^ 2 * 1 ^ 2 : ℝ) ^ ((1 - (t / ε) / 1) / 2) : ℝ) := by
    congr 1 <;> ring
  rw [hpref]
  congr 1
  unfold admissiblePaths
  rw [ite_eq_left hε, ite_eq_left zero_lt_one]
  have hcast : ∀ (N : ℕ), N = n →
      ∑ s ∈ ((Finset.univ : Finset (Fin N → Bool)).image (pathOfSigns 1)).filter
          (IsAdmissibleCheckerPath (x / ε) (t / ε) 1),
        (-Complex.I * ↑(m * ε) * ((1 : ℝ) : ℂ)) ^ turns s =
      ∑ s ∈ ((Finset.univ : Finset (Fin n → Bool)).image (pathOfSigns 1)).filter
          (IsAdmissibleCheckerPath (x / ε) (t / ε) 1),
        (-Complex.I * ↑(m * ε) * ((1 : ℝ) : ℂ)) ^ turns s := by
    rintro N rfl; rfl
  rw [hcast _ hn_eq]
  rw [Finset.sum_filter, Finset.sum_image fun σ₁ _ σ₂ _ h ↦ pathOfSigns_injective hε0 h]
  rw [Finset.sum_filter, Finset.sum_image fun σ₁ _ σ₂ _ h ↦ pathOfSigns_injective one_ne_zero h]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isAdmissibleCheckerPath_pathOfSigns_iff hε,
    isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one]
  have hiff : ((∑ i : Fin n, (if σ i then ε else -ε)) = x ∧
        (n : ℝ) * ε = t ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true) ↔
      ((∑ i : Fin n, (if σ i then (1 : ℝ) else -1)) = x / ε ∧
        (n : ℝ) * 1 = t / ε ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true) := by
    have hsum : (∑ i : Fin n, (if σ i then ε else -ε)) =
        (∑ i : Fin n, (if σ i then (1 : ℝ) else -1)) * ε := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, mul_one]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(eq_div_iff hε0).mpr h1, (eq_div_iff hε0).mpr h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(eq_div_iff hε0).mp h1, (eq_div_iff hε0).mp h2, h3⟩
  by_cases hadm : (∑ i : Fin n, (if σ i then (1 : ℝ) else -1)) = x / ε ∧
      (n : ℝ) * 1 = t / ε ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true
  · have hadmL : (∑ i : Fin n, (if σ i then ε else -ε)) = x ∧
        (n : ℝ) * ε = t ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true := hiff.mpr hadm
    rw [ite_eq_left hadmL, ite_eq_left hadm, turns_pathOfSigns hε0, turns_pathOfSigns one_ne_zero]
    congr 1
    push_cast
    ring
  · have hadmL : ¬ ((∑ i : Fin n, (if σ i then ε else -ε)) = x ∧
        (n : ℝ) * ε = t ∧ ∃ hn : 0 < n, σ ⟨0, hn⟩ = true) := fun h ↦ hadm (hiff.mp h)
    rw [ite_eq_right hadmL, ite_eq_right hadm]

/-- Scaling invariance of `P(x, t, m, ε)` for `ε > 0` (Remark 2). -/
theorem prob_eps_scaling {x t m ε : ℝ} (hε : 0 < ε) :
    prob x t m ε = prob (x / ε) (t / ε) (m * ε) 1 := by
  simp [prob, waveFunction_eps_scaling hε]

/-- Scaling invariance of `ã_1(x, t, m, ε)` for `ε > 0` (Remark 2). -/
theorem tildeA1_eps_scaling {x t m ε : ℝ} (hε : 0 < ε) :
    tildeA1 x t m ε = tildeA1 (x / ε) (t / ε) (m * ε) 1 := by
  have h : (t + ε) / ε = t / ε + 1 := by field_simp [hε.ne']
  simp [tildeA1, waveFunction_eps_scaling hε, h]

/-- Scaling invariance of `ã_2(x, t, m, ε)` for `ε > 0` (Remark 2). -/
theorem tildeA2_eps_scaling {x t m ε : ℝ} (hε : 0 < ε) :
    tildeA2 x t m ε = tildeA2 (x / ε) (t / ε) (m * ε) 1 := by
  have hx : (x + ε) / ε = x / ε + 1 := by field_simp [hε.ne']
  have ht : (t + ε) / ε = t / ε + 1 := by field_simp [hε.ne']
  simp [tildeA2, waveFunction_eps_scaling hε, hx, ht]

/-- Scaling invariance of `ã_k(x, t, m, ε)` for `ε > 0` (Remark 2). -/
theorem tildeA_eps_scaling (k : ℕ) {x t m ε : ℝ} (hε : 0 < ε) :
    tildeA k x t m ε = tildeA k (x / ε) (t / ε) (m * ε) 1 := by
  unfold tildeA
  split_ifs
  · exact tildeA1_eps_scaling hε
  · exact tildeA2_eps_scaling hε
  · rfl

/-- Scaling invariance of `θ(x, t, m, ε)` for `ε > 0`. -/
theorem theta_eps_scaling {x t m ε : ℝ} (hε : 0 < ε) :
    theta x t m ε = theta (x / ε) (t / ε) (m * ε) 1 := by
  have hxt : (x / ε) / (t / ε) = x / t := div_div_div_cancel_right₀ hε.ne' x t
  simp only [theta, div_one, mul_one, one_pow, hxt]
  congr 4
  ring_nf

end Papers.arxiv_2210_07306
