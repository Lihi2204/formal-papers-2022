module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NowhereZeroFlow.ModuloOrientation
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking

import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions and Setup for Modulo-5 Orientations of Random 9-Regular Graphs

This module establishes the core definitions, random variables, and structural equivalences for
Michelle Delcourt, Reaz Huq, and Paweł Prałat, *"Almost all 9-regular graphs have a modulo-5
orientation"* (`arXiv:2210.12103`):

1. **Configuration model $\mathcal{P}_{n, 9}$**: constant degree sequence `nineDeg n` (`9` at each
   vertex of `Fin n`), labelled half-edges `NineHalfEdge n`, pairings `NinePairing n`, and the
   canonical pairing measure `nineConfigMeasure n`.
2. **Valid orientations and orientation count $Y(n)$**: modulo-`5` pairing orientations
   (`SimpleGraph.IsModuloPairingOrientation 5`), equivalence with every vertex having in-degree
   `2` or `7` (`isValidPairingOrientation_iff_inDegree_two_or_seven`), the finite set of valid
   orientations `validOrientationSet n σ`, and the counting random variable
   `validOrientationCount n σ` ($Y(n)$).
3. **Cycle counts $X_k(n)$**: directed $k$-cycles `IsDirectedCycle` in a pairing `σ`, the free
   dihedral $D_k$-action of order $2k$ (`2 * k ∣ directedCycleCount n k σ`), and the unoriented
   $k$-cycle count `cycleCount n k σ` ($X_k(n)$ for $k \ge 1$).
4. **Canonical flow/orientation conjectures and non-vacuity witness**: specialization of
   `SimpleGraph.TutteThreeFlowConjecture`, `SimpleGraph.JaegerModuloOrientationConjecture 2`,
   and the `K_{9, 9}` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2210_12103.nineDeg`, `Papers.arxiv_2210_12103.NineHalfEdge`,
  `Papers.arxiv_2210_12103.NinePairing`, `Papers.arxiv_2210_12103.nineConfigMeasure`.
* `Papers.arxiv_2210_12103.IsValidPairingOrientation`,
  `Papers.arxiv_2210_12103.isValidPairingOrientation_iff_inDegree_two_or_seven`,
  `Papers.arxiv_2210_12103.validOrientationSet`,
  `Papers.arxiv_2210_12103.validOrientationCount`.
* `Papers.arxiv_2210_12103.DirectedCycleData`, `Papers.arxiv_2210_12103.IsDirectedCycle`,
  `Papers.arxiv_2210_12103.directedCycleCount`, `Papers.arxiv_2210_12103.cycleCount`,
  `Papers.arxiv_2210_12103.two_mul_mul_cycleCount_eq_directedCycleCount`.
* `Papers.arxiv_2210_12103.jaegerConjectureNineRegular`,
  `Papers.arxiv_2210_12103.exists_nineRegular_eightEdgeConnected_moduloFive_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 1 &
Subsection 1.1):
* Section 1 (`Conj. 1`, `Conj. 2`, `Conj. 3`): `SimpleGraph.TutteThreeFlowConjecture`,
  `SimpleGraph.TutteThreeFlowConjectureRegular`, `jaegerConjectureNineRegular`,
  `isValidPairingOrientation_iff_inDegree_two_or_seven`.
* Subsection 1.1 ($\mathcal{P}_{n, 9}$, $Y(n)$, $X_i(n)$): `nineDeg`, `NineHalfEdge`,
  `NinePairing`, `nineConfigMeasure`, `validOrientationSet`, `validOrientationCount`,
  `cycleCount`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2210_12103

/-! ### 1. Configuration Model $\mathcal{P}_{n, 9}$ and Valid Orientations -/

/-- The constant degree sequence equal to `9` on `Fin n`. -/
def nineDeg (n : ℕ) : Fin n → ℕ :=
  Function.const (Fin n) 9

/-- Definitional unfolding of `nineDeg`. -/
lemma nineDeg_def (n : ℕ) : nineDeg n = Function.const (Fin n) 9 :=
  rfl

/-- Evaluation of `nineDeg` at any vertex. -/
@[simp, grind =]
lemma nineDeg_apply (n : ℕ) (v : Fin n) : nineDeg n v = 9 :=
  rfl

/-- Total number of half-edges in the `9`-regular configuration model on `n` vertices. -/
lemma sum_nineDeg (n : ℕ) : ∑ v : Fin n, nineDeg n v = 9 * n := by
  simp [nineDeg, Nat.mul_comm]

/-- Labelled half-edge type `Σ v : Fin n, Fin 9` for the configuration model
$\mathcal{P}_{n, 9}$. -/
abbrev NineHalfEdge (n : ℕ) : Type :=
  SimpleGraph.HalfEdge (nineDeg n)

/-- Definitional unfolding of `NineHalfEdge`. -/
lemma NineHalfEdge_def (n : ℕ) : NineHalfEdge n = SimpleGraph.HalfEdge (nineDeg n) :=
  rfl

/-- Cardinality of `NineHalfEdge n` equals `9 * n`. -/
lemma card_nineHalfEdge (n : ℕ) : Fintype.card (NineHalfEdge n) = 9 * n := by
  rw [SimpleGraph.card_halfEdge, sum_nineDeg]

/-- Permutation carrier for pairings in $\mathcal{P}_{n, 9}$. -/
abbrev NinePairing (n : ℕ) : Type :=
  Equiv.Perm (NineHalfEdge n)

/-- Discrete measurable space on `NinePairing n` scoped to `Papers.arxiv_2210_12103`. -/
scoped instance instMeasurableSpaceNinePairing (n : ℕ) : MeasurableSpace (NinePairing n) :=
  ⊤

/-- Discrete measurable singletons on `NinePairing n` scoped to `Papers.arxiv_2210_12103`. -/
scoped instance instMeasurableSingletonClassNinePairing (n : ℕ) :
    MeasurableSingletonClass (NinePairing n) :=
  ⟨fun _ ↦ trivial⟩

/-- The canonical configuration-model probability measure on `NinePairing n`. -/
noncomputable def nineConfigMeasure (n : ℕ) : Measure (NinePairing n) :=
  SimpleGraph.configPairingMeasure (nineDeg n)

/-- Definitional unfolding of `nineConfigMeasure`. -/
lemma nineConfigMeasure_def (n : ℕ) :
    nineConfigMeasure n = SimpleGraph.configPairingMeasure (nineDeg n) :=
  rfl

/-- When `n` is even, `nineConfigMeasure n` is a probability measure. -/
lemma isProbabilityMeasure_nineConfigMeasure {n : ℕ} (hn : Even n) :
    IsProbabilityMeasure (nineConfigMeasure n) := by
  refine SimpleGraph.isProbabilityMeasure_configPairingMeasure ?_
  rw [sum_nineDeg]
  exact hn.mul_left 9

/-- A half-edge orientation `dir : NineHalfEdge n → Bool` of a pairing `σ` is *valid* if it is a
modulo-`5` pairing orientation of `σ`. -/
def IsValidPairingOrientation {n : ℕ} (σ : NinePairing n) (dir : NineHalfEdge n → Bool) : Prop :=
  SimpleGraph.IsModuloPairingOrientation 5 σ dir

/-- Definitional unfolding of `IsValidPairingOrientation`. -/
lemma isValidPairingOrientation_def {n : ℕ} (σ : NinePairing n) (dir : NineHalfEdge n → Bool) :
    IsValidPairingOrientation σ dir = SimpleGraph.IsModuloPairingOrientation 5 σ dir :=
  rfl

/-- Characterization of `IsValidPairingOrientation`: `dir` flips along every paired edge and every
vertex has in-degree `2` or `7`. -/
theorem isValidPairingOrientation_iff_inDegree_two_or_seven {n : ℕ} {σ : NinePairing n}
    {dir : NineHalfEdge n → Bool} :
    IsValidPairingOrientation σ dir ↔
      SimpleGraph.IsPairingOrientation σ dir ∧
        ∀ v : Fin n, SimpleGraph.pairingInDegree dir v = 2 ∨
          SimpleGraph.pairingInDegree dir v = 7 := by
  rw [isValidPairingOrientation_def, SimpleGraph.isModuloPairingOrientation_iff]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  have hle : SimpleGraph.pairingInDegree dir v ≤ 9 := SimpleGraph.pairingInDegree_le dir v
  rw [nineDeg_apply, Nat.ModEq]
  omega

/-- The finite set of all valid modulo-`5` pairing orientations of `σ : NinePairing n`. -/
noncomputable def validOrientationSet (n : ℕ) (σ : NinePairing n) :
    Finset (NineHalfEdge n → Bool) := by
  classical
  exact Finset.univ.filter (IsValidPairingOrientation σ)

/-- Membership characterization for `validOrientationSet`. -/
@[simp, grind =]
theorem mem_validOrientationSet {n : ℕ} {σ : NinePairing n} {dir : NineHalfEdge n → Bool} :
    dir ∈ validOrientationSet n σ ↔ IsValidPairingOrientation σ dir := by
  classical
  simp [validOrientationSet]

/-- The random variable $Y(n)$ counting valid modulo-`5` orientations of a pairing `σ`. -/
noncomputable def validOrientationCount (n : ℕ) (σ : NinePairing n) : ℕ :=
  #(validOrientationSet n σ)

/-- Definitional unfolding of `validOrientationCount`. -/
lemma validOrientationCount_def (n : ℕ) (σ : NinePairing n) :
    validOrientationCount n σ = #(validOrientationSet n σ) :=
  rfl

/-- `0 < validOrientationCount n σ` if and only if `σ` admits a modulo-`5` pairing orientation. -/
theorem validOrientationCount_pos_iff {n : ℕ} {σ : NinePairing n} :
    0 < validOrientationCount n σ ↔
      ∃ dir : NineHalfEdge n → Bool, IsValidPairingOrientation σ dir := by
  rw [validOrientationCount_def, Finset.card_pos, Finset.Nonempty]
  simp only [mem_validOrientationSet]

/-- On a simple pairing `σ`, `0 < validOrientationCount n σ` holds if and only if the induced
simple graph `SimpleGraph.pairingToSimpleGraph σ` admits a modulo-`5` orientation. -/
theorem validOrientationCount_pos_iff_hasModuloOrientation {n : ℕ} {σ : NinePairing n}
    (hσ : SimpleGraph.IsSimplePairing σ) :
    0 < validOrientationCount n σ ↔
      (SimpleGraph.pairingToSimpleGraph σ).HasModuloOrientation 5 := by
  rw [validOrientationCount_pos_iff]
  exact SimpleGraph.exists_isModuloPairingOrientation_iff_hasModuloOrientation hσ 5

/-! ### 2. Directed and Unoriented Cycle Counts $X_k(n)$ in $\mathcal{P}_{n, 9}$ -/

/-- A directed `k`-cycle candidate in `Fin n` with degree `9`: a tuple `(v, h₁, h₂)` specifying
`k` vertices `v i`, incoming half-edge indices `h₁ i`, and outgoing half-edge indices `h₂ i`. -/
abbrev DirectedCycleData (n k : ℕ) : Type :=
  (Fin k → Fin n) × (Fin k → Fin 9) × (Fin k → Fin 9)

/-- Predicate stating that `c : DirectedCycleData n k` forms a directed simple `k`-cycle in the
pairing `σ`: the `k` vertices are pairwise distinct, at each step `h₁ i ≠ h₂ i`, and `σ` pairs
`⟨v i, h₂ i⟩` with `⟨v (i + 1), h₁ (i + 1)⟩`. -/
def IsDirectedCycle {n k : ℕ} [NeZero k] (σ : NinePairing n) (c : DirectedCycleData n k) : Prop :=
  Function.Injective c.1 ∧
    (∀ i : Fin k, c.2.1 i ≠ c.2.2 i) ∧
    (∀ i : Fin k, σ ⟨c.1 i, c.2.2 i⟩ = ⟨c.1 (i + 1), c.2.1 (i + 1)⟩)

/-- Definitional unfolding of `IsDirectedCycle`. -/
lemma isDirectedCycle_def {n k : ℕ} [NeZero k] (σ : NinePairing n) (c : DirectedCycleData n k) :
    IsDirectedCycle σ c =
      (Function.Injective c.1 ∧
        (∀ i : Fin k, c.2.1 i ≠ c.2.2 i) ∧
        (∀ i : Fin k, σ ⟨c.1 i, c.2.2 i⟩ = ⟨c.1 (i + 1), c.2.1 (i + 1)⟩)) :=
  rfl

/-- Finite set of all directed `k`-cycles present in `σ`. -/
noncomputable def directedCycleSet (n k : ℕ) [NeZero k] (σ : NinePairing n) :
    Finset (DirectedCycleData n k) := by
  classical
  exact Finset.univ.filter (IsDirectedCycle σ)

/-- Membership in `directedCycleSet`. -/
@[simp, grind =]
theorem mem_directedCycleSet {n k : ℕ} [NeZero k] {σ : NinePairing n} {c : DirectedCycleData n k} :
    c ∈ directedCycleSet n k σ ↔ IsDirectedCycle σ c := by
  classical
  simp [directedCycleSet]

/-- Number of directed `k`-cycles in `σ`. -/
noncomputable def directedCycleCount (n k : ℕ) [NeZero k] (σ : NinePairing n) : ℕ :=
  #(directedCycleSet n k σ)

/-- Definitional unfolding of `directedCycleCount`. -/
lemma directedCycleCount_def (n k : ℕ) [NeZero k] (σ : NinePairing n) :
    directedCycleCount n k σ = #(directedCycleSet n k σ) :=
  rfl

/-- Dihedral `Bool × Fin k` action on `DirectedCycleData n k` by cyclic rotation (`false`) and
reversal (`true`). -/
private def dihedralAct {n k : ℕ} (g : Bool × Fin k) (c : DirectedCycleData n k) :
    DirectedCycleData n k :=
  match g.1 with
  | false => (fun i ↦ c.1 (i + g.2), fun i ↦ c.2.1 (i + g.2), fun i ↦ c.2.2 (i + g.2))
  | true => (fun i ↦ c.1 (-i + g.2), fun i ↦ c.2.2 (-i + g.2), fun i ↦ c.2.1 (-i + g.2))

private lemma dihedralAct_preserves {n k : ℕ} [NeZero k] {σ : NinePairing n}
    (hσ : SimpleGraph.IsPairing σ) (g : Bool × Fin k) {c : DirectedCycleData n k}
    (hc : IsDirectedCycle σ c) : IsDirectedCycle σ (dihedralAct g c) := by
  rcases hc with ⟨hinj, hne, hpair⟩
  rcases g with ⟨_ | _, r⟩
  · refine ⟨fun i j hij ↦ ?_, fun i ↦ hne (i + r), fun i ↦ ?_⟩
    · exact add_right_cancel (hinj hij)
    · dsimp only [dihedralAct]
      have h := hpair (i + r)
      rwa [show i + 1 + r = i + r + 1 by abel]
  · refine ⟨fun i j hij ↦ ?_, fun i ↦ (hne (-i + r)).symm, fun i ↦ ?_⟩
    · exact neg_inj.mp (add_right_cancel (hinj hij))
    · dsimp only [dihedralAct]
      have h := hpair (-(i + 1) + r)
      have hidx : -(i + 1) + r + 1 = -i + r := by abel
      rw [hidx] at h
      have hsym := congrArg σ h
      rw [hσ.apply_apply] at hsym
      exact hsym.symm

private lemma dihedralAct_injective {n k : ℕ} [NeZero k] {σ : NinePairing n}
    {c : DirectedCycleData n k} (hc : IsDirectedCycle σ c) :
    Function.Injective (fun g : Bool × Fin k ↦ dihedralAct g c) := by
  rcases hc with ⟨hinj, hne, _⟩
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ heq
  have hv0 : (dihedralAct (b₁, r₁) c).1 0 = (dihedralAct (b₂, r₂) c).1 0 :=
    congrFun (congrArg Prod.fst heq) 0
  have hh0 : (dihedralAct (b₁, r₁) c).2.1 0 = (dihedralAct (b₂, r₂) c).2.1 0 :=
    congrFun (congrArg (fun x : DirectedCycleData n k ↦ x.2.1) heq) 0
  cases b₁ <;> cases b₂
  · simp only [dihedralAct, zero_add] at hv0
    exact Prod.ext rfl (hinj hv0)
  · simp only [dihedralAct, zero_add, neg_zero] at hv0 hh0
    have hr : r₁ = r₂ := hinj hv0
    subst hr
    exact absurd hh0 (hne r₁)
  · simp only [dihedralAct, zero_add, neg_zero] at hv0 hh0
    have hr : r₁ = r₂ := hinj hv0
    subst hr
    exact absurd hh0.symm (hne r₁)
  · simp only [dihedralAct, neg_zero, zero_add] at hv0
    exact Prod.ext rfl (hinj hv0)

private lemma dihedralAct_comp {n k : ℕ} [NeZero k] (g₁ g₂ : Bool × Fin k)
    (c : DirectedCycleData n k) :
    dihedralAct g₁ (dihedralAct g₂ c) =
      dihedralAct
        (xor g₁.1 g₂.1, if g₂.1 then -g₁.2 + g₂.2 else g₁.2 + g₂.2) c := by
  rcases g₁ with ⟨_ | _, r₁⟩ <;> rcases g₂ with ⟨_ | _, r₂⟩
  · have hpair : (xor false false, if false then -r₁ + r₂ else r₁ + r₂) = (false, r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor false true, if true then -r₁ + r₂ else r₁ + r₂) = (true, -r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor true false, if false then -r₁ + r₂ else r₁ + r₂) = (true, r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor true true, if true then -r₁ + r₂ else r₁ + r₂) = (false, -r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf

private lemma dihedralAct_zero {n k : ℕ} [NeZero k] (c : DirectedCycleData n k) :
    dihedralAct (false, 0) c = c := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    simp [dihedralAct]

private lemma dihedralAct_inv {n k : ℕ} [NeZero k] (g : Bool × Fin k)
    (c : DirectedCycleData n k) :
    dihedralAct (g.1, if g.1 then g.2 else -g.2) (dihedralAct g c) = c := by
  rcases g with ⟨_ | _, r⟩ <;> simp [dihedralAct_comp, dihedralAct_zero]

/-- For every pairing `σ` and cycle length `k ≥ 1`, the dihedral group of order `2 * k` acts
freely on `directedCycleSet n k σ`, so `2 * k` divides `directedCycleCount n k σ`. -/
theorem two_mul_dvd_directedCycleCount {n k : ℕ} [NeZero k] {σ : NinePairing n}
    (hσ : SimpleGraph.IsPairing σ) :
    2 * k ∣ directedCycleCount n k σ := by
  classical
  rw [directedCycleCount_def]
  set S := directedCycleSet n k σ
  let orb (c : DirectedCycleData n k) : Finset (DirectedCycleData n k) :=
    Finset.univ.image (fun g : Bool × Fin k ↦ dihedralAct g c)
  have horb_card : ∀ c ∈ S, #(orb c) = 2 * k := by
    intro c hc
    have hc' : IsDirectedCycle σ c := mem_directedCycleSet.mp hc
    rw [Finset.card_image_of_injective _ (dihedralAct_injective hc'), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have horb_sub : ∀ c ∈ S, orb c ⊆ S := by
    intro c hc d hd
    rcases Finset.mem_image.mp hd with ⟨g, _, rfl⟩
    exact mem_directedCycleSet.mpr (dihedralAct_preserves hσ g (mem_directedCycleSet.mp hc))
  have horb_eq_or_disj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, Disjoint (orb c₁) (orb c₂) ∨ orb c₁ = orb c₂ := by
    intro c₁ _ c₂ _
    by_cases h : ∃ g : Bool × Fin k, dihedralAct g c₁ = c₂
    · right
      rcases h with ⟨g₀, rfl⟩
      let g₀' : Bool × Fin k := (g₀.1, if g₀.1 then g₀.2 else -g₀.2)
      ext d
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨(xor g.1 g₀'.1, if g₀'.1 then -g.2 + g₀'.2 else g.2 + g₀'.2), ?_⟩
        rw [← dihedralAct_comp, dihedralAct_inv]
      · rintro ⟨g, rfl⟩
        exact ⟨_, (dihedralAct_comp g g₀ c₁).symm⟩
    · left
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      rcases Finset.mem_image.mp hd₁ with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hd₂ with ⟨g₂, _, heq⟩
      apply h
      have hact := congrArg (dihedralAct (g₂.1, if g₂.1 then g₂.2 else -g₂.2)) heq
      rw [dihedralAct_inv, dihedralAct_comp] at hact
      exact ⟨_, hact.symm⟩
  let P := S.image orb
  have hdisjP : (P : Set (Finset (DirectedCycleData n k))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨c₂, hc₂, rfl⟩
    exact (horb_eq_or_disj c₁ hc₁ c₂ hc₂).resolve_right hne
  have hunion : P.biUnion id = S := by
    ext d
    simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hd⟩
      exact horb_sub c hc hd
    · intro hd
      refine ⟨orb d, ⟨d, hd, rfl⟩,
        Finset.mem_image.mpr ⟨(false, 0), Finset.mem_univ _, dihedralAct_zero d⟩⟩
  have hcardS : #S = ∑ A ∈ P, #A := by
    rw [← hunion, Finset.card_biUnion hdisjP]
    simp
  have hcardA : ∀ A ∈ P, #A = 2 * k := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨c, hc, rfl⟩
    exact horb_card c hc
  rw [hcardS, Finset.sum_congr rfl hcardA, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

/-- The random variable $X_k(n)$ counting unoriented simple `k`-cycles in `σ : NinePairing n`. -/
noncomputable def cycleCount (n k : ℕ) [NeZero k] (σ : NinePairing n) : ℕ :=
  directedCycleCount n k σ / (2 * k)

/-- Definitional unfolding of `cycleCount`. -/
lemma cycleCount_def (n k : ℕ) [NeZero k] (σ : NinePairing n) :
    cycleCount n k σ = directedCycleCount n k σ / (2 * k) :=
  rfl

/-- Exact scaling relation `(2 * k) * cycleCount n k σ = directedCycleCount n k σ` for any pairing
`σ` and `k ≥ 1`. -/
theorem two_mul_mul_cycleCount_eq_directedCycleCount {n k : ℕ} [NeZero k] {σ : NinePairing n}
    (hσ : SimpleGraph.IsPairing σ) :
    2 * k * cycleCount n k σ = directedCycleCount n k σ := by
  rw [cycleCount_def]
  exact Nat.mul_div_cancel' (two_mul_dvd_directedCycleCount hσ)

/-! ### 3. Jaeger's Conjecture ($p = 2$) and Concrete Non-Vacuity Witness -/

/-- Jaeger's modulo-orientation conjecture specialized to `p = 2`: every finite `9`-regular,
`8`-edge-connected simple graph admits a modulo-`5` orientation. -/
def jaegerConjectureNineRegular : Prop :=
  SimpleGraph.JaegerModuloOrientationConjecture 2

/-- Definitional unfolding of `jaegerConjectureNineRegular`. -/
lemma jaegerConjectureNineRegular_def :
    jaegerConjectureNineRegular = SimpleGraph.JaegerModuloOrientationConjecture 2 :=
  rfl

/-- Non-vacuity witness: there exists a finite `9`-regular, `8`-edge-connected simple graph
(specifically `K_{9, 9}` on `Bool × Fin 9`) admitting a modulo-`5` orientation. -/
theorem exists_nineRegular_eightEdgeConnected_moduloFive_witness :
    ∃ G : SimpleGraph (Bool × Fin 9), ∃ _ : DecidableRel G.Adj,
      G.IsRegularOfDegree 9 ∧ G.IsEdgeConnected 8 ∧ G.HasModuloOrientation 5 := by
  obtain ⟨G, inst, hreg, _, hconn8, hmod⟩ :=
    SimpleGraph.exists_nineRegular_eightEdgeConnected_hasModuloOrientation_five
  exact ⟨G, inst, hreg, hconn8, hmod⟩

end Papers.arxiv_2210_12103
