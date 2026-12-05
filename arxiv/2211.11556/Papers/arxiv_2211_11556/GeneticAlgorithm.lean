module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.HoudayerClusters

import Mathlib.Tactic.FinCases

/-!
# Houdayer Genetic Algorithm, Constrained Feasibility, and Ground-State Exploration

Formalization of the Houdayer-move genetic algorithm (Algorithm 1), polynomial time-complexity
bound, constrained-optimization feasibility preservation, sharpness counterexample, ground-state
generation, and non-ergodicity counterexample from Section 5.2 of `arXiv:2211.11556v1`, proved
in Lean under standard Lean axioms.

## Main declarations
- **Crossover pools, pairing, and mutation**: `origCrossoverPair`, `card_origCrossoverPair_le`,
  `genCrossoverPair`, `card_genCrossoverPair_le`, `allPairCombos`, `card_allPairCombos`, `gaPairs`,
  `card_gaPairs_le_sq`, `pairCrossoverPool`, `origCrossoverPool`, `genCrossoverPool`,
  `singleSiteMutate`, `card_singleSiteMutate`, `hammingDistance_singleSiteMutate`, `poolMutate`.
- **Truncation selection and full GA**: `selectLowestEnergyStep`, `selectLowestEnergy`,
  `selectLowestEnergy_subset`, `card_selectLowestEnergy`, `selectLowestEnergy_le_of_mem_sdiff`,
  `poolMinEnergy`, `poolMinEnergy_selectLowestEnergy`, `gaStep`, `gaRun`, `gaOrigStep`, `gaOrigRun`,
  `poolMinEnergy_gaStep_le`, `poolMinEnergy_gaRun_le`, `poolMinEnergy_gaOrigRun_le`.
- **Operation-count complexity**: `gaOrigPairOps`, `gaOrigIterOps`, `gaOrigRunOps`,
  `gaOrigRunOps_le`.
- **Constrained optimization feasibility and sharpness**: `constrained_optimization_condition`,
  `constrained_optimization_contrapositive`, `constrained_optimization_alphabet`,
  `constrained_optimization_alphabet_config`, `constrained_optimization_nonneg_groundEnergy`,
  `gaOptimalStep_lt_of_forall_add_lt`, `gaRun_lt_and_crossover_lt`, `sharpnessPath3`,
  `lemma_constrained_optimization_sharpness`.
- **Ground-state generation and non-ergodicity**: `houdayerMove_mem_groundStates`,
  `gaOptimalStepWith`, `gaOptimalRunWith`, `gaOptimalStep`, `gaOptimalRun`,
  `gaOptimalRun_subset_groundStates`, `gaOptimalRun_top_eq_self`, `gaOptimalRun_not_ergodic`.

## Source correspondence
In `applications/genetic_algorithm.tex` (Section 5.2,
`arXiv:2211.11556v1`):
- `\label{section:ga_description}`, `\label{alg:genetic_algorithm}`,
  `\label{fig:genetic_algorithm}`, Remark 5.3 (deterministic multi-pair crossover), and the
  $O(Nk^2|V|^2)$ complexity bound: `origCrossoverPair`, `genCrossoverPair`, `allPairCombos`,
  `gaPairs`, `pairCrossoverPool`, `origCrossoverPool`, `genCrossoverPool`, `singleSiteMutate`,
  `selectLowestEnergy`, `gaStep`, `gaRun`, `gaOrigStep`, `gaOrigRun`, `poolMinEnergy_gaRun_le`,
  `gaOrigRunOps_le`.
- `\label{lemma:constrained_optimization_condition}`,
  `\label{equation:feasibility_threshold_condition}`, and `\label{fig:feasibility_threshold}`
  (Remark 5.4 and `images/diagtest.pdf`): `constrained_optimization_condition`,
  `constrained_optimization_contrapositive`, `constrained_optimization_alphabet`,
  `constrained_optimization_nonneg_groundEnergy`, `gaOptimalStep_lt_of_forall_add_lt`,
  `gaRun_lt_and_crossover_lt`, `lemma_constrained_optimization_sharpness`.
- `\label{section:ground_state_generation}` and Remark 5.5: `houdayerMove_mem_groundStates`,
  `gaOptimalStep`, `gaOptimalRun`, `gaOptimalRun_subset_groundStates`, `gaOptimalRun_top_eq_self`,
  `gaOptimalRun_not_ergodic`.
-/

@[expose] public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph

/-! ### Crossover pools, pairing, and single-site mutation -/

section CrossoverAndMutation

/-- Pool of configurations generated from a pair `p` by applying single-cluster Houdayer moves
over all clusters `C ∈ houdayerClusters G p`. -/
noncomputable def origCrossoverPair {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset (V → α) :=
  let _ : DecidableEq (V → α) := Classical.decEq (V → α)
  (houdayerClusters G p).biUnion fun C ↦ {(houdayerMove p {C}).1, (houdayerMove p {C}).2}

/-- Definitional unfolding of `origCrossoverPair` for an arbitrary `DecidableEq` instance. -/
theorem origCrossoverPair_def {V α : Type*} [Fintype V] [DecidableEq (V → α)]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    origCrossoverPair G p =
      (houdayerClusters G p).biUnion fun C ↦ {(houdayerMove p {C}).1, (houdayerMove p {C}).2} :=
  by
  classical
  ext ω; dsimp only [origCrossoverPair]; simp only [Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]

/-- Membership characterization for `origCrossoverPair G p`. -/
@[simp, grind =] theorem mem_origCrossoverPair_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (ω : V → α) :
    ω ∈ origCrossoverPair G p ↔
      ∃ C ∈ houdayerClusters G p, ω = (houdayerMove p {C}).1 ∨ ω = (houdayerMove p {C}).2 := by
  classical
  rw [origCrossoverPair_def, Finset.mem_biUnion]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- `origCrossoverPair G p` is invariant under swapping the input pair `p`. -/
theorem origCrossoverPair_symm {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    origCrossoverPair G (p.2, p.1) = origCrossoverPair G p := by
  classical
  ext ω; simp only [mem_origCrossoverPair_iff, houdayerClusters_symm]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  have hswap : houdayerMove (p.2, p.1) {C} = (houdayerMove p {C}).swap := by
    ext i <;> simp only [Prod.fst_swap, Prod.snd_swap, houdayerMove_fst_apply,
      houdayerMove_snd_apply]
  rw [hswap, Prod.fst_swap, Prod.snd_swap, or_comm]

/-- Single-cluster crossover produces at most `2 * (houdayerClusters G p).card` configurations. -/
theorem card_origCrossoverPair_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    (origCrossoverPair G p).card ≤ 2 * (houdayerClusters G p).card := by
  classical
  rw [origCrossoverPair_def]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ C ∈ houdayerClusters G p,
        ({(houdayerMove p {C}).1, (houdayerMove p {C}).2} : Finset (V → α)).card
      ≤ ∑ _C ∈ houdayerClusters G p, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * (houdayerClusters G p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Single-cluster crossover produces at most `2 * Fintype.card V` configurations. -/
theorem card_origCrossoverPair_le_two_mul_card {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    (origCrossoverPair G p).card ≤ 2 * Fintype.card V :=
  (card_origCrossoverPair_le G p).trans (Nat.mul_le_mul_left 2 (card_houdayerClusters_le_card G p))

/-- Every configuration in `origCrossoverPair G p` has an energy-conserving partner in
`origCrossoverPair G p`. -/
theorem graphHamiltonian_spinReal_origCrossoverPair_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (p : (V → Bool) × (V → Bool))
    {ω : V → Bool} (hω : ω ∈ origCrossoverPair G p) :
    ∃ ω' ∈ origCrossoverPair G p,
      graphHamiltonian G J h (spinReal ω) + graphHamiltonian G J h (spinReal ω') =
        graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by
  rcases (mem_origCrossoverPair_iff G p ω).mp hω with ⟨C, hC, rfl | rfl⟩
  · exact ⟨(houdayerMove p {C}).2, (mem_origCrossoverPair_iff G p _).mpr ⟨C, hC, Or.inr rfl⟩,
      graphHamiltonian_spinReal_houdayerMove_add G J h p (Finset.singleton_subset_iff.mpr hC)⟩
  · refine ⟨(houdayerMove p {C}).1, (mem_origCrossoverPair_iff G p _).mpr ⟨C, hC, Or.inl rfl⟩, ?_⟩
    rw [add_comm]
    exact graphHamiltonian_spinReal_houdayerMove_add G J h p (Finset.singleton_subset_iff.mpr hC)

/-- Pool of configurations generated from a pair `p` by applying generalized Houdayer moves
over all subsets `T ⊆ houdayerClusters G p`. -/
noncomputable def genCrossoverPair {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset (V → α) :=
  let _ : DecidableEq (V → α) := Classical.decEq (V → α)
  (houdayerClusters G p).powerset.biUnion fun T ↦ {(houdayerMove p T).1, (houdayerMove p T).2}

/-- Definitional unfolding of `genCrossoverPair` for an arbitrary `DecidableEq` instance. -/
theorem genCrossoverPair_def {V α : Type*} [Fintype V] [DecidableEq (V → α)]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    genCrossoverPair G p =
      (houdayerClusters G p).powerset.biUnion
        fun T ↦ {(houdayerMove p T).1, (houdayerMove p T).2} := by
  classical
  ext ω; dsimp only [genCrossoverPair]
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Membership characterization for `genCrossoverPair G p`. -/
@[simp, grind =] theorem mem_genCrossoverPair_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (ω : V → α) :
    ω ∈ genCrossoverPair G p ↔
      ∃ T ⊆ houdayerClusters G p, ω = (houdayerMove p T).1 ∨ ω = (houdayerMove p T).2 := by
  classical
  rw [genCrossoverPair_def, Finset.mem_biUnion]
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]

/-- Both parent configurations belong to `genCrossoverPair G p` (via `T = ∅`). -/
theorem mem_genCrossoverPair_of_mem_pair {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    p.1 ∈ genCrossoverPair G p ∧ p.2 ∈ genCrossoverPair G p := by
  have hem : (∅ : Finset (Finset V)) ⊆ houdayerClusters G p := Finset.empty_subset _
  exact ⟨(mem_genCrossoverPair_iff G p p.1).mpr ⟨∅, hem, Or.inl (by simp)⟩,
    (mem_genCrossoverPair_iff G p p.2).mpr ⟨∅, hem, Or.inr (by simp)⟩⟩

/-- `origCrossoverPair G p` is contained in `genCrossoverPair G p`. -/
theorem origCrossoverPair_subset_genCrossoverPair {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    origCrossoverPair G p ⊆ genCrossoverPair G p := by
  intro ω hω
  rcases (mem_origCrossoverPair_iff G p ω).mp hω with ⟨C, hC, h⟩
  exact (mem_genCrossoverPair_iff G p ω).mpr ⟨{C}, Finset.singleton_subset_iff.mpr hC, h⟩

/-- Generalized crossover produces at most `2 * 2 ^ (houdayerClusters G p).card` configurations. -/
theorem card_genCrossoverPair_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    (genCrossoverPair G p).card ≤ 2 * 2 ^ (houdayerClusters G p).card := by
  classical
  rw [genCrossoverPair_def]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ T ∈ (houdayerClusters G p).powerset,
        ({(houdayerMove p T).1, (houdayerMove p T).2} : Finset (V → α)).card
      ≤ ∑ _T ∈ (houdayerClusters G p).powerset, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * 2 ^ (houdayerClusters G p).card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset, mul_comm]

/-- Every configuration in `genCrossoverPair G p` has an energy-conserving partner in
`genCrossoverPair G p`. -/
theorem graphHamiltonian_spinReal_genCrossoverPair_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (p : (V → Bool) × (V → Bool))
    {ω : V → Bool} (hω : ω ∈ genCrossoverPair G p) :
    ∃ ω' ∈ genCrossoverPair G p,
      graphHamiltonian G J h (spinReal ω) + graphHamiltonian G J h (spinReal ω') =
        graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by
  rcases (mem_genCrossoverPair_iff G p ω).mp hω with ⟨T, hT, rfl | rfl⟩
  · exact ⟨(houdayerMove p T).2, (mem_genCrossoverPair_iff G p _).mpr ⟨T, hT, Or.inr rfl⟩,
      graphHamiltonian_spinReal_houdayerMove_add G J h p hT⟩
  · refine ⟨(houdayerMove p T).1, (mem_genCrossoverPair_iff G p _).mpr ⟨T, hT, Or.inl rfl⟩, ?_⟩
    rw [add_comm]; exact graphHamiltonian_spinReal_houdayerMove_add G J h p hT

/-- Unordered pairs of distinct configurations `{σ, τ}` drawn from a pool `P`. -/
def allPairCombos {α : Type*} (P : Finset α) : Finset (Finset α) :=
  P.powersetCard 2

/-- Definitional unfolding of `allPairCombos`. -/
theorem allPairCombos_def {α : Type*} (P : Finset α) :
    allPairCombos P = P.powersetCard 2 := rfl

/-- Membership characterization for `allPairCombos P`. -/
@[simp, grind =] theorem mem_allPairCombos_iff {α : Type*}
    (P : Finset α) (s : Finset α) : s ∈ allPairCombos P ↔ s ⊆ P ∧ s.card = 2 :=
  Finset.mem_powersetCard

/-- `allPairCombos P` contains exactly `Nat.choose P.card 2` unordered pairs. -/
theorem card_allPairCombos {α : Type*} (P : Finset α) :
    (allPairCombos P).card = Nat.choose P.card 2 := Finset.card_powersetCard 2 P

/-- Ordered pairs `(σ, τ)` of distinct configurations drawn from a pool `P`. -/
def gaPairs {α : Type*} (P : Finset α) : Finset (α × α) := P.offDiag

/-- Definitional unfolding of `gaPairs`. -/
theorem gaPairs_def {α : Type*} (P : Finset α) : gaPairs P = P.offDiag := rfl

/-- Membership characterization for `gaPairs P`. -/
@[simp, grind =] theorem mem_gaPairs_iff {α : Type*} (P : Finset α) (p : α × α) :
    p ∈ gaPairs P ↔ p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2 := Finset.mem_offDiag

/-- `gaPairs P` has cardinality `P.card * P.card - P.card`. -/
theorem card_gaPairs {α : Type*} (P : Finset α) :
    (gaPairs P).card = P.card * P.card - P.card := Finset.offDiag_card P

/-- `gaPairs P` has cardinality `P.card * (P.card - 1)`. -/
theorem card_gaPairs_eq_mul_pred {α : Type*} (P : Finset α) :
    (gaPairs P).card = P.card * (P.card - 1) := by
  rw [card_gaPairs, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- `gaPairs P` has cardinality at most `P.card ^ 2`. -/
theorem card_gaPairs_le_sq {α : Type*} (P : Finset α) : (gaPairs P).card ≤ P.card ^ 2 := by
  rw [card_gaPairs, sq]; exact Nat.sub_le _ _

/-- Twice the number of unordered pairs equals the number of ordered off-diagonal pairs. -/
theorem two_mul_card_allPairCombos {α : Type*} (P : Finset α) :
    2 * (allPairCombos P).card = (gaPairs P).card := by
  rw [card_allPairCombos, card_gaPairs_eq_mul_pred, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self P.card).two_dvd

/-- Pool of offspring generated by applying a crossover operator `crossover G` to every pair in
`gaPairs P`. -/
noncomputable def pairCrossoverPool {V α : Type*}
    (G : SimpleGraph V) (crossover : SimpleGraph V → (V → α) × (V → α) → Finset (V → α))
    (P : Finset (V → α)) : Finset (V → α) :=
  let _ : DecidableEq (V → α) := Classical.decEq (V → α)
  (gaPairs P).biUnion (crossover G)

/-- Definitional unfolding of `pairCrossoverPool`. -/
theorem pairCrossoverPool_def {V α : Type*} [DecidableEq (V → α)]
    (G : SimpleGraph V) (crossover : SimpleGraph V → (V → α) × (V → α) → Finset (V → α))
    (P : Finset (V → α)) :
    pairCrossoverPool G crossover P = (gaPairs P).biUnion (crossover G) := by
  classical ext ω; dsimp only [pairCrossoverPool]; simp only [Finset.mem_biUnion]

/-- Membership characterization for `pairCrossoverPool`. -/
@[simp, grind =] theorem mem_pairCrossoverPool_iff {V α : Type*}
    (G : SimpleGraph V) (crossover : SimpleGraph V → (V → α) × (V → α) → Finset (V → α))
    (P : Finset (V → α)) (ω : V → α) :
    ω ∈ pairCrossoverPool G crossover P ↔ ∃ p ∈ gaPairs P, ω ∈ crossover G p := by
  classical rw [pairCrossoverPool_def, Finset.mem_biUnion]

/-- Pool-wide single-cluster Houdayer crossover offspring of `P`. -/
noncomputable def origCrossoverPool {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) : Finset (V → α) :=
  pairCrossoverPool G origCrossoverPair P

/-- Definitional unfolding of `origCrossoverPool`. -/
theorem origCrossoverPool_def {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) :
    origCrossoverPool G P = pairCrossoverPool G origCrossoverPair P := rfl

/-- Membership characterization for `origCrossoverPool`. -/
@[simp, grind =] theorem mem_origCrossoverPool_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) (ω : V → α) :
    ω ∈ origCrossoverPool G P ↔ ∃ p ∈ gaPairs P, ω ∈ origCrossoverPair G p :=
  mem_pairCrossoverPool_iff G origCrossoverPair P ω

/-- Cardinality of `origCrossoverPool G P` is at most `(gaPairs P).card * (2 * Fintype.card V)`. -/
theorem card_origCrossoverPool_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) :
    (origCrossoverPool G P).card ≤ (gaPairs P).card * (2 * Fintype.card V) := by
  classical
  rw [origCrossoverPool_def, pairCrossoverPool_def]
  calc
    ((gaPairs P).biUnion (origCrossoverPair G)).card
      ≤ ∑ p ∈ gaPairs P, (origCrossoverPair G p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ gaPairs P, 2 * Fintype.card V :=
        Finset.sum_le_sum fun p _ ↦ card_origCrossoverPair_le_two_mul_card G p
    _ = (gaPairs P).card * (2 * Fintype.card V) := by rw [Finset.sum_const, smul_eq_mul]

/-- Cardinality of `origCrossoverPool G P` is at most `P.card ^ 2 * (2 * Fintype.card V)`. -/
theorem card_origCrossoverPool_le_sq {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) :
    (origCrossoverPool G P).card ≤ P.card ^ 2 * (2 * Fintype.card V) :=
  (card_origCrossoverPool_le G P).trans
    (Nat.mul_le_mul_right _ (card_gaPairs_le_sq P))

/-- Pool-wide generalized Houdayer crossover offspring of `P`. -/
noncomputable def genCrossoverPool {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) : Finset (V → α) :=
  pairCrossoverPool G genCrossoverPair P

/-- Definitional unfolding of `genCrossoverPool`. -/
theorem genCrossoverPool_def {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) :
    genCrossoverPool G P = pairCrossoverPool G genCrossoverPair P := rfl

/-- Membership characterization for `genCrossoverPool`. -/
@[simp, grind =] theorem mem_genCrossoverPool_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) (ω : V → α) :
    ω ∈ genCrossoverPool G P ↔ ∃ p ∈ gaPairs P, ω ∈ genCrossoverPair G p :=
  mem_pairCrossoverPool_iff G genCrossoverPair P ω

/-- `origCrossoverPool G P` is contained in `genCrossoverPool G P`. -/
theorem origCrossoverPool_subset_genCrossoverPool {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Finset (V → α)) :
    origCrossoverPool G P ⊆ genCrossoverPool G P := by
  intro ω hω
  rcases (mem_origCrossoverPool_iff G P ω).mp hω with ⟨p, hp, hmem⟩
  exact (mem_genCrossoverPool_iff G P ω).mpr
    ⟨p, hp, origCrossoverPair_subset_genCrossoverPair G p hmem⟩

/-- On the complete graph `⊤`, `genCrossoverPool ⊤ P ⊆ P`. -/
theorem genCrossoverPool_top_subset {V α : Type*} [Fintype V] (P : Finset (V → α)) :
    genCrossoverPool (⊤ : SimpleGraph V) P ⊆ P := by
  intro ω hω
  rcases (mem_genCrossoverPool_iff (⊤ : SimpleGraph V) P ω).mp hω with ⟨p, hp, hmem⟩
  rcases (mem_genCrossoverPair_iff (⊤ : SimpleGraph V) p ω).mp hmem with ⟨T, hT, hω_eq⟩
  have hp1 : p.1 ∈ P := ((mem_gaPairs_iff P p).mp hp).1
  have hp2 : p.2 ∈ P := ((mem_gaPairs_iff P p).mp hp).2.1
  have hcard : (houdayerClusters (⊤ : SimpleGraph V) p).card ≤ 1 :=
    card_houdayerClusters_top_le_one p
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hT_empty : T = ∅ := by
      rw [Finset.card_eq_zero.mp h0] at hT
      exact Finset.subset_empty.mp hT
    subst hT_empty
    rcases hω_eq with rfl | rfl <;> simp [hp1, hp2]
  · obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp h1
    have hT_sub : T ⊆ {C} := hC_eq ▸ hT
    rcases Finset.subset_singleton_iff.mp hT_sub with rfl | rfl
    · rcases hω_eq with rfl | rfl <;> simp [hp1, hp2]
    · have hswap := origSingleCluster_eq_swap (⊤ : SimpleGraph V) p h1
        (hC_eq ▸ Finset.mem_singleton_self C)
      rcases hω_eq with rfl | rfl <;> simp [hswap, hp1, hp2]

/-- Single-site mutation pool of `ω : V → Bool`, flipping one coordinate `i : V` at a time. -/
noncomputable def singleSiteMutate {V : Type*} [Fintype V] (ω : V → Bool) : Finset (V → Bool) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  Finset.univ.image (fun i ↦ Function.update ω i (!ω i))

/-- Definitional unfolding of `singleSiteMutate` for explicit `DecidableEq` instances. -/
theorem singleSiteMutate_def {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq (V → Bool)]
    (ω : V → Bool) :
    singleSiteMutate ω = Finset.univ.image (fun i ↦ Function.update ω i (!ω i)) := by
  classical
  ext τ; dsimp only [singleSiteMutate]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, funext fun j ↦ ?_⟩ <;>
    by_cases hij : j = i <;> simp [hij]

/-- Membership characterization for `singleSiteMutate ω`. -/
@[simp, grind =] theorem mem_singleSiteMutate_iff {V : Type*} [Fintype V] [DecidableEq V]
    (ω τ : V → Bool) : τ ∈ singleSiteMutate ω ↔ ∃ i : V, τ = Function.update ω i (!ω i) := by
  classical
  rw [singleSiteMutate_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, eq_comm]

/-- Single-site mutation produces exactly `Fintype.card V` distinct neighbors. -/
theorem card_singleSiteMutate {V : Type*} [Fintype V] (ω : V → Bool) :
    (singleSiteMutate ω).card = Fintype.card V := by
  classical
  rw [singleSiteMutate_def]
  have hinj : Function.Injective (fun i : V ↦ Function.update ω i (!ω i)) := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    simp only [Function.update_self, Function.update_of_ne hne] at hval
    exact Bool.not_ne_self (ω i) hval
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Single-site mutation produces at most `Fintype.card V` configurations. -/
theorem card_singleSiteMutate_le {V : Type*} [Fintype V] (ω : V → Bool) :
    (singleSiteMutate ω).card ≤ Fintype.card V := (card_singleSiteMutate ω).le

/-- Every single-site mutant has Hamming distance `1` from the input configuration. -/
theorem hammingDistance_singleSiteMutate {V : Type*} [Fintype V]
    {ω τ : V → Bool} (hτ : τ ∈ singleSiteMutate ω) : hammingDistance ω τ = 1 := by
  classical
  rcases (mem_singleSiteMutate_iff ω τ).mp hτ with ⟨i, rfl⟩
  rw [hammingDistance_def]
  have hfilt : Finset.univ.filter (fun j : V ↦ ω j ≠ Function.update ω i (!ω i) j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt, Finset.card_singleton]

/-- Pool-wide mutation applying `mutate` to every configuration in `Q`. -/
noncomputable def poolMutate {V : Type*} (mutate : (V → Bool) → Finset (V → Bool))
    (Q : Finset (V → Bool)) : Finset (V → Bool) :=
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  Q.biUnion mutate

/-- Definitional unfolding of `poolMutate`. -/
theorem poolMutate_def {V : Type*} [DecidableEq (V → Bool)]
    (mutate : (V → Bool) → Finset (V → Bool)) (Q : Finset (V → Bool)) :
    poolMutate mutate Q = Q.biUnion mutate := by
  classical ext ω; dsimp only [poolMutate]; simp only [Finset.mem_biUnion]

/-- Membership characterization for `poolMutate`. -/
@[simp, grind =] theorem mem_poolMutate_iff {V : Type*}
    (mutate : (V → Bool) → Finset (V → Bool)) (Q : Finset (V → Bool)) (ω : V → Bool) :
    ω ∈ poolMutate mutate Q ↔ ∃ η ∈ Q, ω ∈ mutate η := by
  classical rw [poolMutate_def, Finset.mem_biUnion]

end CrossoverAndMutation

/-! ### Truncation selection, full genetic algorithm, monotonicity, and complexity -/

section SelectionAndGA

/-- Single greedy truncation-selection step: given candidate pool `P` and selected subset `acc`,
inserts a configuration in `P \ acc` minimizing `graphHamiltonian G J h (spinReal ·)` when
`P \ acc` is nonempty. -/
noncomputable def selectLowestEnergyStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (P acc : Finset (V → Bool)) : Finset (V → Bool) :=
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  if hrem : (P \ acc).Nonempty then
    insert (Classical.choose ((P \ acc).exists_min_image
      (fun ω ↦ graphHamiltonian G J h (spinReal ω)) hrem)) acc
  else acc

/-- Definitional unfolding of `selectLowestEnergyStep` for an arbitrary `DecidableEq` instance. -/
theorem selectLowestEnergyStep_def {V : Type*} [Fintype V] [inst : DecidableEq (V → Bool)]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (P acc : Finset (V → Bool)) :
    selectLowestEnergyStep G J h P acc =
      if hrem : (P \ acc).Nonempty then
        insert (Classical.choose ((P \ acc).exists_min_image
          (fun ω ↦ graphHamiltonian G J h (spinReal ω)) hrem)) acc
      else acc := by
  dsimp only [selectLowestEnergyStep]
  have hinst : Classical.decEq (V → Bool) = inst := Subsingleton.elim _ _
  cases hinst
  rfl

/-- Deterministic truncation selection retaining up to `k` lowest-energy configurations from `P`.
-/
noncomputable def selectLowestEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) : Finset (V → Bool) :=
  (selectLowestEnergyStep G J h P)^[k] ∅

/-- Definitional unfolding of `selectLowestEnergy`. -/
theorem selectLowestEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) :
    selectLowestEnergy G J h k P = (selectLowestEnergyStep G J h P)^[k] ∅ := rfl

private def IsLowerPrefix {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (P acc : Finset (V → Bool)) : Prop :=
  acc ⊆ P ∧
    ∀ x ∈ acc, ∀ y ∈ P \ acc,
      graphHamiltonian G J h (spinReal x) ≤ graphHamiltonian G J h (spinReal y)

private lemma isLowerPrefix_empty {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (P : Finset (V → Bool)) : IsLowerPrefix G J h P ∅ :=
  ⟨Finset.empty_subset P, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩

private lemma isLowerPrefix_step {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (P acc : Finset (V → Bool)) (hacc : IsLowerPrefix G J h P acc) :
    IsLowerPrefix G J h P (selectLowestEnergyStep G J h P acc) := by
  classical
  rw [selectLowestEnergyStep_def]
  split_ifs with hrem
  · set ω := Classical.choose ((P \ acc).exists_min_image
      (fun η ↦ graphHamiltonian G J h (spinReal η)) hrem)
    have hω_spec := Classical.choose_spec ((P \ acc).exists_min_image
      (fun η ↦ graphHamiltonian G J h (spinReal η)) hrem)
    have hωP : ω ∈ P := (Finset.mem_sdiff.mp hω_spec.1).1
    refine ⟨Finset.insert_subset hωP hacc.1, fun x hx y hy ↦ ?_⟩
    have hy_sdiff : y ∈ P \ acc := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hy).1, fun hy_acc ↦ (Finset.mem_sdiff.mp hy).2
        (Finset.mem_insert_of_mem hy_acc)⟩
    rcases Finset.mem_insert.mp hx with rfl | hx_acc
    · exact hω_spec.2 y hy_sdiff
    · exact hacc.2 x hx_acc y hy_sdiff
  · exact hacc

private lemma isLowerPrefix_iterate {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (P : Finset (V → Bool)) (k : ℕ) :
    IsLowerPrefix G J h P ((selectLowestEnergyStep G J h P)^[k] ∅) := by
  induction k with
  | zero => exact isLowerPrefix_empty G J h P
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isLowerPrefix_step G J h P _ ih

private lemma card_selectLowestEnergyStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {P acc : Finset (V → Bool)} (hsub : acc ⊆ P) :
    (selectLowestEnergyStep G J h P acc).card = min P.card (acc.card + 1) := by
  classical
  rw [selectLowestEnergyStep_def]
  split_ifs with hrem
  · set ω := Classical.choose ((P \ acc).exists_min_image
      (fun η ↦ graphHamiltonian G J h (spinReal η)) hrem)
    have hω_spec := Classical.choose_spec ((P \ acc).exists_min_image
      (fun η ↦ graphHamiltonian G J h (spinReal η)) hrem)
    have hω_notMem : ω ∉ acc := (Finset.mem_sdiff.mp hω_spec.1).2
    have hlt : acc.card < P.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ by subst heq; simp at hrem⟩)
    rw [Finset.card_insert_of_notMem hω_notMem]
    omega
  · have heq : acc = P := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hrem))
    subst heq
    omega

/-- `selectLowestEnergy G J h k P` is always a subset of `P`. -/
theorem selectLowestEnergy_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) :
    selectLowestEnergy G J h k P ⊆ P :=
  (isLowerPrefix_iterate G J h P k).1

/-- `selectLowestEnergy G J h k P` retains exactly `min k P.card` configurations. -/
theorem card_selectLowestEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) :
    (selectLowestEnergy G J h k P).card = min k P.card := by
  rw [selectLowestEnergy_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      card_selectLowestEnergyStep G J h (isLowerPrefix_iterate G J h P k).1, ih]
    omega

/-- `selectLowestEnergy G J h k P` has cardinality at most `k`. -/
theorem card_selectLowestEnergy_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) :
    (selectLowestEnergy G J h k P).card ≤ k :=
  (card_selectLowestEnergy G J h k P).le.trans (min_le_left k P.card)

/-- `selectLowestEnergy G J h k P` is nonempty whenever `0 < k` and `P.Nonempty`. -/
theorem selectLowestEnergy_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {k : ℕ} (hk : 0 < k) {P : Finset (V → Bool)}
    (hP : P.Nonempty) : (selectLowestEnergy G J h k P).Nonempty := by
  rw [← Finset.card_pos, card_selectLowestEnergy]
  exact lt_min hk (Finset.card_pos.mpr hP)

/-- Every selected configuration in `selectLowestEnergy G J h k P` has energy at most that of
every unselected configuration in `P \ selectLowestEnergy G J h k P`. -/
theorem selectLowestEnergy_le_of_mem_sdiff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool))
    {x y : V → Bool} (hx : x ∈ selectLowestEnergy G J h k P)
    (hy : y ∈ P \ selectLowestEnergy G J h k P) :
    graphHamiltonian G J h (spinReal x) ≤ graphHamiltonian G J h (spinReal y) :=
  (isLowerPrefix_iterate G J h P k).2 x hx y hy

/-- Minimum Ising energy $\min_{\omega \in P} \mathcal{H}(\sigma(\omega))$ over a nonempty pool
`P`. -/
noncomputable def poolMinEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (P : Finset (V → Bool)) (hP : P.Nonempty) : ℝ :=
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  (P.image (fun ω ↦ graphHamiltonian G J h (spinReal ω))).min' (hP.image _)

/-- Definitional unfolding of `poolMinEnergy`. -/
theorem poolMinEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (P : Finset (V → Bool)) (hP : P.Nonempty) :
    poolMinEnergy G J h P hP =
      (P.image (fun ω ↦ graphHamiltonian G J h (spinReal ω))).min' (hP.image _) := rfl

/-- `poolMinEnergy G J h P hP` is at most the energy of any member of `P`. -/
theorem poolMinEnergy_le_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {P : Finset (V → Bool)} (hP : P.Nonempty)
    {ω : V → Bool} (hω : ω ∈ P) :
    poolMinEnergy G J h P hP ≤ graphHamiltonian G J h (spinReal ω) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hω)

/-- There exists a member of `P` attaining `poolMinEnergy G J h P hP`. -/
theorem exists_mem_poolMinEnergy_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {P : Finset (V → Bool)} (hP : P.Nonempty) :
    ∃ ω ∈ P, graphHamiltonian G J h (spinReal ω) = poolMinEnergy G J h P hP := by
  have hmem := Finset.min'_mem
    (P.image (fun ω ↦ graphHamiltonian G J h (spinReal ω))) (hP.image _)
  rcases Finset.mem_image.mp hmem with ⟨ω, hωP, hω⟩
  exact ⟨ω, hωP, hω⟩

/-- Enlarging a nonempty pool cannot increase its minimum energy. -/
theorem poolMinEnergy_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {Q P : Finset (V → Bool)} (hQP : Q ⊆ P)
    (hQ : Q.Nonempty) (hP : P.Nonempty) :
    poolMinEnergy G J h P hP ≤ poolMinEnergy G J h Q hQ := by
  obtain ⟨ω, hωQ, hω_eq⟩ := exists_mem_poolMinEnergy_eq G J h hQ
  exact hω_eq ▸ poolMinEnergy_le_of_mem G J h hP (hQP hωQ)

/-- Truncation selection preserves the minimum pool energy whenever `0 < k` and `P.Nonempty`. -/
theorem poolMinEnergy_selectLowestEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {k : ℕ} (hk : 0 < k) {P : Finset (V → Bool)}
    (hP : P.Nonempty) :
    poolMinEnergy G J h (selectLowestEnergy G J h k P)
        (selectLowestEnergy_nonempty G J h hk hP) =
      poolMinEnergy G J h P hP := by
  classical
  have hsel := selectLowestEnergy_nonempty G J h hk hP
  refine le_antisymm ?_
    (poolMinEnergy_mono G J h (selectLowestEnergy_subset G J h k P) hsel hP)
  obtain ⟨ω₀, hω₀P, hω₀_eq⟩ := exists_mem_poolMinEnergy_eq G J h hP
  by_cases hmem : ω₀ ∈ selectLowestEnergy G J h k P
  · exact hω₀_eq ▸ poolMinEnergy_le_of_mem G J h hsel hmem
  · obtain ⟨x, hx⟩ := selectLowestEnergy_nonempty G J h hk hP
    have hx_le := selectLowestEnergy_le_of_mem_sdiff G J h k P hx
      (Finset.mem_sdiff.mpr ⟨hω₀P, hmem⟩)
    exact (poolMinEnergy_le_of_mem G J h hsel hx).trans (hx_le.trans_eq hω₀_eq)

/-- If a subpool `P₀ ⊆ P` has at least `k` elements all strictly below `thresh`, then every
configuration retained by `selectLowestEnergy G J h k P` has energy strictly below `thresh`. -/
theorem forall_lt_selectLowestEnergy_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {k : ℕ} {P₀ P : Finset (V → Bool)} (hsub : P₀ ⊆ P)
    (hk : k ≤ P₀.card) {thresh : ℝ}
    (hlt : ∀ ω ∈ P₀, graphHamiltonian G J h (spinReal ω) < thresh) :
    ∀ x ∈ selectLowestEnergy G J h k P, graphHamiltonian G J h (spinReal x) < thresh := by
  classical
  intro x hx; by_contra hge; push Not at hge
  have hsub_sel : P₀ ⊆ selectLowestEnergy G J h k P := fun y hy ↦ by
    by_contra hy_not
    have hxy := selectLowestEnergy_le_of_mem_sdiff G J h k P hx
      (Finset.mem_sdiff.mpr ⟨hsub hy, hy_not⟩)
    linarith [hlt y hy]
  have hx_notMem : x ∉ P₀ := fun hxP₀ ↦ absurd (hlt x hxP₀) (not_lt.mpr hge)
  have hcard_lt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sel, fun heq ↦ hx_notMem (heq ▸ hx)⟩)
  have hcard_le := card_selectLowestEnergy_le G J h k P
  omega

/-- One iteration of the genetic algorithm: crossover over `gaPairs P`, mutation over the
resulting offspring, union with `P`, and truncation selection to `k` lowest-energy states. -/
noncomputable def gaStep {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (P : Finset (V → Bool)) : Finset (V → Bool) :=
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  let offspring := pairCrossoverPool G crossover P
  let mutations := poolMutate mutate offspring
  selectLowestEnergy G J h k (P ∪ (offspring ∪ mutations))

/-- Definitional unfolding of `gaStep` for an arbitrary `DecidableEq` instance. -/
theorem gaStep_def {V : Type*} [Fintype V] [inst : DecidableEq (V → Bool)]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (P : Finset (V → Bool)) :
    gaStep G J h k crossover mutate P =
      let offspring := pairCrossoverPool G crossover P
      let mutations := poolMutate mutate offspring
      selectLowestEnergy G J h k (P ∪ (offspring ∪ mutations)) := by
  dsimp only [gaStep]
  have hinst : Classical.decEq (V → Bool) = inst := Subsingleton.elim _ _
  cases hinst; rfl

/-- `N`-iteration genetic algorithm starting from initial population `P₀`. -/
noncomputable def gaRun {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (N : ℕ) (P₀ : Finset (V → Bool)) :
    Finset (V → Bool) :=
  (gaStep G J h k crossover mutate)^[N] P₀

/-- Definitional unfolding of `gaRun`. -/
theorem gaRun_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (N : ℕ) (P₀ : Finset (V → Bool)) :
    gaRun G J h k crossover mutate N P₀ = (gaStep G J h k crossover mutate)^[N] P₀ := rfl

/-- One iteration of the concrete genetic algorithm instantiated with `origCrossoverPair` and
`singleSiteMutate`. -/
noncomputable def gaOrigStep {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) : Finset (V → Bool) :=
  gaStep G J h k origCrossoverPair singleSiteMutate P

/-- Definitional unfolding of `gaOrigStep`. -/
theorem gaOrigStep_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ) (P : Finset (V → Bool)) :
    gaOrigStep G J h k P = gaStep G J h k origCrossoverPair singleSiteMutate P := rfl

/-- `N`-iteration concrete genetic algorithm instantiated with `origCrossoverPair` and
`singleSiteMutate`. -/
noncomputable def gaOrigRun {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k N : ℕ) (P₀ : Finset (V → Bool)) : Finset (V → Bool) :=
  gaRun G J h k origCrossoverPair singleSiteMutate N P₀

/-- Definitional unfolding of `gaOrigRun`. -/
theorem gaOrigRun_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k N : ℕ) (P₀ : Finset (V → Bool)) :
    gaOrigRun G J h k N P₀ = (gaOrigStep G J h k)^[N] P₀ := rfl

/-- A single `gaStep` always outputs at most `k` configurations. -/
theorem card_gaStep_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (P : Finset (V → Bool)) :
    (gaStep G J h k crossover mutate P).card ≤ k := by
  classical rw [gaStep_def]; exact card_selectLowestEnergy_le _ _ _ _ _

/-- `gaStep` preserves pool nonemptiness whenever `0 < k`. -/
theorem gaStep_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} (hk : 0 < k)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) {P : Finset (V → Bool)} (hP : P.Nonempty) :
    (gaStep G J h k crossover mutate P).Nonempty := by
  classical rw [gaStep_def]
  exact selectLowestEnergy_nonempty G J h hk (hP.mono Finset.subset_union_left)

/-- One `gaStep` never increases the minimum pool energy. -/
theorem poolMinEnergy_gaStep_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} (hk : 0 < k)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) {P : Finset (V → Bool)} (hP : P.Nonempty) :
    poolMinEnergy G J h (gaStep G J h k crossover mutate P)
        (gaStep_nonempty G J h hk crossover mutate hP) ≤
      poolMinEnergy G J h P hP := by
  classical
  have hunion_ne : (P ∪ (pairCrossoverPool G crossover P ∪
      poolMutate mutate (pairCrossoverPool G crossover P))).Nonempty :=
    hP.mono Finset.subset_union_left
  calc
    poolMinEnergy G J h (gaStep G J h k crossover mutate P)
        (gaStep_nonempty G J h hk crossover mutate hP)
      = poolMinEnergy G J h (P ∪ (pairCrossoverPool G crossover P ∪
          poolMutate mutate (pairCrossoverPool G crossover P))) hunion_ne := by
          simp only [gaStep_def]; exact poolMinEnergy_selectLowestEnergy G J h hk hunion_ne
    _ ≤ poolMinEnergy G J h P hP :=
        poolMinEnergy_mono G J h Finset.subset_union_left hP hunion_ne

/-- If `P₀.card ≤ k`, then `(gaRun ... N P₀).card ≤ k` for every `N : ℕ`. -/
theorem card_gaRun_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) {P₀ : Finset (V → Bool)} (hP₀ : P₀.card ≤ k)
    (N : ℕ) : (gaRun G J h k crossover mutate N P₀).card ≤ k := by
  rw [gaRun_def]
  cases N with
  | zero => simpa using hP₀
  | succ N => rw [Function.iterate_succ_apply']; exact card_gaStep_le G J h k crossover mutate _

/-- `gaRun` preserves pool nonemptiness for all `N : ℕ` whenever `0 < k` and `P₀.Nonempty`. -/
theorem gaRun_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} (hk : 0 < k)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (N : ℕ) {P₀ : Finset (V → Bool)}
    (hP₀ : P₀.Nonempty) : (gaRun G J h k crossover mutate N P₀).Nonempty := by
  rw [gaRun_def]; induction N with
  | zero => simpa using hP₀
  | succ N ih =>
    rw [Function.iterate_succ_apply']; exact gaStep_nonempty G J h hk crossover mutate ih

/-- **Minimum-energy monotonicity for Algorithm 1**: after `N` iterations, the minimum pool
energy satisfies $H_0^{\mathrm{final}} \le H_0^{\mathrm{init}}$ whenever $0 < k$ and
$P_0 \neq \emptyset$. -/
theorem poolMinEnergy_gaRun_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} (hk : 0 < k)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (N : ℕ) {P₀ : Finset (V → Bool)}
    (hP₀ : P₀.Nonempty) :
    poolMinEnergy G J h (gaRun G J h k crossover mutate N P₀)
        (gaRun_nonempty G J h hk crossover mutate N hP₀) ≤
      poolMinEnergy G J h P₀ hP₀ := by
  induction N with
  | zero => simp [gaRun_def]
  | succ N ih =>
    have hprev := gaRun_nonempty G J h hk crossover mutate N hP₀
    have hstep := poolMinEnergy_gaStep_le G J h hk crossover mutate hprev
    calc
      poolMinEnergy G J h (gaRun G J h k crossover mutate (N + 1) P₀)
          (gaRun_nonempty G J h hk crossover mutate (N + 1) hP₀)
        = poolMinEnergy G J h (gaStep G J h k crossover mutate
            (gaRun G J h k crossover mutate N P₀))
            (gaStep_nonempty G J h hk crossover mutate hprev) := by
            simp only [gaRun_def, Function.iterate_succ_apply']
      _ ≤ poolMinEnergy G J h (gaRun G J h k crossover mutate N P₀) hprev := hstep
      _ ≤ poolMinEnergy G J h P₀ hP₀ := ih

/-- Minimum-energy monotonicity specialized to `gaOrigRun`. -/
theorem poolMinEnergy_gaOrigRun_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} (hk : 0 < k) (N : ℕ) {P₀ : Finset (V → Bool)} (hP₀ : P₀.Nonempty) :
    poolMinEnergy G J h (gaOrigRun G J h k N P₀)
        (gaRun_nonempty G J h hk origCrossoverPair singleSiteMutate N hP₀) ≤
      poolMinEnergy G J h P₀ hP₀ :=
  poolMinEnergy_gaRun_le G J h hk origCrossoverPair singleSiteMutate N hP₀

/-- Elementary operation count for processing one pair `p` under single-cluster crossover and
single-site mutation: cluster discovery `|V| + |E(G)|`, single-cluster crossover flips
`|(houdayerClusters G p)| * (2 * |V|)`, and single-site mutant generation
`|(origCrossoverPair G p)| * |V|`. -/
noncomputable def gaOrigPairOps {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → Bool) × (V → Bool)) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  (Fintype.card V + G.edgeFinset.card) +
    (houdayerClusters G p).card * (2 * Fintype.card V) +
    (origCrossoverPair G p).card * Fintype.card V

/-- Definitional unfolding of `gaOrigPairOps` for an arbitrary `Fintype G.edgeSet` instance. -/
theorem gaOrigPairOps_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (V → Bool) × (V → Bool)) :
    gaOrigPairOps G p = (Fintype.card V + G.edgeFinset.card) +
      (houdayerClusters G p).card * (2 * Fintype.card V) +
      (origCrossoverPair G p).card * Fintype.card V := by
  classical dsimp only [gaOrigPairOps]; congr 4
  exact congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _)

/-- Total pair-processing operations in one iteration from pool `P`. -/
noncomputable def gaOrigIterOps {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Finset (V → Bool)) : ℕ :=
  ∑ p ∈ gaPairs P, gaOrigPairOps G p

/-- Definitional unfolding of `gaOrigIterOps`. -/
theorem gaOrigIterOps_def {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset (V → Bool)) :
    gaOrigIterOps G P = ∑ p ∈ gaPairs P, gaOrigPairOps G p := rfl

/-- Total pair-processing operations across `N` iterations of `gaOrigRun` starting from `P₀`. -/
noncomputable def gaOrigRunOps {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ) (P₀ : Finset (V → Bool)) (N : ℕ) : ℕ :=
  ∑ t ∈ Finset.range N, gaOrigIterOps G (gaOrigRun G J h k t P₀)

/-- Definitional unfolding of `gaOrigRunOps`. -/
theorem gaOrigRunOps_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (k : ℕ) (P₀ : Finset (V → Bool)) (N : ℕ) :
    gaOrigRunOps G J h k P₀ N =
      ∑ t ∈ Finset.range N, gaOrigIterOps G (gaOrigRun G J h k t P₀) := rfl

private lemma card_edgeFinset_le_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
  classical
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact (SimpleGraph.top_adj u v).mpr (G.ne_of_adj he)
  have hcard : G.edgeFinset.card ≤ Nat.choose (Fintype.card V) 2 :=
    (Finset.card_le_card hsub).trans_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  refine hcard.trans ?_
  rw [Nat.choose_two_right]
  refine (Nat.div_le_self _ 2).trans ?_
  rw [sq]; exact Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)

/-- Each pair processed in `gaOrigStep` requires at most `6 * (Fintype.card V) ^ 2` operations.
-/
theorem gaOrigPairOps_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → Bool) × (V → Bool)) :
    gaOrigPairOps G p ≤ 6 * (Fintype.card V) ^ 2 := by
  classical
  rw [gaOrigPairOps_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hE : G.edgeFinset.card = 0 :=
      Nat.eq_zero_of_le_zero ((card_edgeFinset_le_sq G).trans (by simp [h0]))
    have hC : (houdayerClusters G p).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_houdayerClusters_le_card G p).trans (by simp [h0]))
    simp [h0, hE, hC]
  · have hV : Fintype.card V ≤ (Fintype.card V) ^ 2 :=
      by rw [sq]; exact Nat.le_mul_of_pos_right _ hpos
    have hE : G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := card_edgeFinset_le_sq G
    have hC : (houdayerClusters G p).card * (2 * Fintype.card V) ≤ 2 * (Fintype.card V) ^ 2 :=
      (Nat.mul_le_mul_right _ (card_houdayerClusters_le_card G p)).trans (by ring_nf; rfl)
    have hO : (origCrossoverPair G p).card * Fintype.card V ≤ 2 * (Fintype.card V) ^ 2 :=
      (Nat.mul_le_mul_right _ (card_origCrossoverPair_le_two_mul_card G p)).trans (by ring_nf; rfl)
    omega

/-- One iteration of `gaOrigStep` starting from a pool `P` of size `P.card ≤ k` requires at most
`6 * k ^ 2 * (Fintype.card V) ^ 2` operations. -/
theorem gaOrigIterOps_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} {P : Finset (V → Bool)} (hP : P.card ≤ k) :
    gaOrigIterOps G P ≤ 6 * k ^ 2 * (Fintype.card V) ^ 2 := by
  rw [gaOrigIterOps_def]
  calc
    ∑ p ∈ gaPairs P, gaOrigPairOps G p
      ≤ ∑ _p ∈ gaPairs P, 6 * (Fintype.card V) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ gaOrigPairOps_le G p
    _ = (gaPairs P).card * (6 * (Fintype.card V) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k ^ 2 * (6 * (Fintype.card V) ^ 2) :=
        Nat.mul_le_mul_right _ ((card_gaPairs_le_sq P).trans (Nat.pow_le_pow_left hP 2))
    _ = 6 * k ^ 2 * (Fintype.card V) ^ 2 := by ring

/-- **Polynomial $O(Nk^2|V|^2)$ operation-count bound** for `gaOrigRun`: for `P₀.card ≤ k`, `N`
iterations execute at most `6 * N * k ^ 2 * (Fintype.card V) ^ 2` elementary operations. -/
theorem gaOrigRunOps_le {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {k : ℕ} {P₀ : Finset (V → Bool)} (hP₀ : P₀.card ≤ k) (N : ℕ) :
    gaOrigRunOps G J h k P₀ N ≤ 6 * N * k ^ 2 * (Fintype.card V) ^ 2 := by
  rw [gaOrigRunOps_def]
  calc
    ∑ t ∈ Finset.range N, gaOrigIterOps G (gaOrigRun G J h k t P₀)
      ≤ ∑ _t ∈ Finset.range N, 6 * k ^ 2 * (Fintype.card V) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦
          gaOrigIterOps_le G (card_gaRun_le G J h k origCrossoverPair singleSiteMutate hP₀ t)
    _ = N * (6 * k ^ 2 * (Fintype.card V) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = 6 * N * k ^ 2 * (Fintype.card V) ^ 2 := by ring

end SelectionAndGA

/-! ### Mutation-free, selection-free genetic algorithm for optimal and feasible pools -/

section OptimalGA

/-- One iteration of the mutation-free, selection-free genetic algorithm with crossover operator
`crossover`: returns `P ∪ pairCrossoverPool G crossover P`. -/
noncomputable def gaOptimalStepWith {V : Type*} (G : SimpleGraph V)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (P : Finset (V → Bool)) : Finset (V → Bool) :=
  let _ : DecidableEq (V → Bool) := Classical.decEq (V → Bool)
  P ∪ pairCrossoverPool G crossover P

/-- Definitional unfolding of `gaOptimalStepWith` for an arbitrary `DecidableEq` instance. -/
theorem gaOptimalStepWith_def {V : Type*} [inst : DecidableEq (V → Bool)]
    (G : SimpleGraph V)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (P : Finset (V → Bool)) :
    gaOptimalStepWith G crossover P = P ∪ pairCrossoverPool G crossover P := by
  dsimp only [gaOptimalStepWith]
  have hinst : Classical.decEq (V → Bool) = inst := Subsingleton.elim _ _
  cases hinst
  rfl

/-- `N`-iteration mutation-free, selection-free genetic algorithm with crossover operator
`crossover`. -/
noncomputable def gaOptimalRunWith {V : Type*} (G : SimpleGraph V)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (N : ℕ) (P₀ : Finset (V → Bool)) : Finset (V → Bool) :=
  (gaOptimalStepWith G crossover)^[N] P₀

/-- Definitional unfolding of `gaOptimalRunWith`. -/
theorem gaOptimalRunWith_def {V : Type*} (G : SimpleGraph V)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (N : ℕ) (P₀ : Finset (V → Bool)) :
    gaOptimalRunWith G crossover N P₀ = (gaOptimalStepWith G crossover)^[N] P₀ := rfl

/-- One iteration of the mutation-free, selection-free genetic algorithm using all generalized
Houdayer moves (`genCrossoverPair`). -/
noncomputable def gaOptimalStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Finset (V → Bool)) : Finset (V → Bool) :=
  gaOptimalStepWith G genCrossoverPair P

/-- Definitional unfolding of `gaOptimalStep`. -/
theorem gaOptimalStep_def {V : Type*} [Fintype V] [DecidableEq (V → Bool)] (G : SimpleGraph V)
    (P : Finset (V → Bool)) :
    gaOptimalStep G P = P ∪ genCrossoverPool G P := by
  rw [gaOptimalStep, gaOptimalStepWith_def, genCrossoverPool_def]

/-- `N`-iteration mutation-free, selection-free genetic algorithm using all generalized Houdayer
moves (`genCrossoverPair`). -/
noncomputable def gaOptimalRun {V : Type*} [Fintype V] (G : SimpleGraph V)
    (N : ℕ) (P₀ : Finset (V → Bool)) : Finset (V → Bool) :=
  (gaOptimalStep G)^[N] P₀

/-- Definitional unfolding of `gaOptimalRun`. -/
theorem gaOptimalRun_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (N : ℕ) (P₀ : Finset (V → Bool)) :
    gaOptimalRun G N P₀ = (gaOptimalStep G)^[N] P₀ := rfl

/-- Every pool `P` is contained in `gaOptimalStep G P`. -/
theorem subset_gaOptimalStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Finset (V → Bool)) : P ⊆ gaOptimalStep G P := by
  classical rw [gaOptimalStep_def]; exact Finset.subset_union_left

/-- Monotonicity along iterations: `P₀ ⊆ gaOptimalRun G N P₀`. -/
theorem subset_gaOptimalRun {V : Type*} [Fintype V] (G : SimpleGraph V)
    (N : ℕ) (P₀ : Finset (V → Bool)) : P₀ ⊆ gaOptimalRun G N P₀ := by
  rw [gaOptimalRun_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_gaOptimalStep G _)

/-- Single-cluster optimal GA iterations stay inside generalized-crossover iterations. -/
theorem gaOptimalRunWith_orig_subset_gaOptimalRun {V : Type*} [Fintype V] (G : SimpleGraph V)
    (N : ℕ) (P₀ : Finset (V → Bool)) :
    gaOptimalRunWith G origCrossoverPair N P₀ ⊆ gaOptimalRun G N P₀ := by
  classical
  have hstep : ∀ A B : Finset (V → Bool), A ⊆ B →
      gaOptimalStepWith G origCrossoverPair A ⊆ gaOptimalStep G B := by
    intro A B hAB ω hω
    rw [gaOptimalStepWith_def] at hω
    rw [gaOptimalStep_def]
    rcases Finset.mem_union.mp hω with hA | hcross
    · exact Finset.mem_union_left _ (hAB hA)
    · refine Finset.mem_union_right _ ?_
      rw [← origCrossoverPool_def] at hcross
      rcases (mem_origCrossoverPool_iff G A ω).mp hcross with ⟨p, hp, hmem⟩
      have hpB : p ∈ gaPairs B := by
        rw [mem_gaPairs_iff] at hp ⊢
        exact ⟨hAB hp.1, hAB hp.2.1, hp.2.2⟩
      exact (mem_genCrossoverPool_iff G B ω).mpr
        ⟨p, hpB, origCrossoverPair_subset_genCrossoverPair G p hmem⟩
  rw [gaOptimalRunWith_def, gaOptimalRun_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep _ _ ih

end OptimalGA

/-! ### Constrained optimization feasibility threshold and sharpness counterexample -/

section ConstrainedOptimization

/-- **Constrained feasibility preservation**: if `p` satisfies
$\mathcal{H}(\sigma(p_1)) + \mathcal{H}(\sigma(p_2)) < \lambda + \mathcal{H}_0$, then for
every `T ⊆ houdayerClusters G p`, both configurations produced by `houdayerMove p T` have energy
strictly below $\lambda$. -/
theorem constrained_optimization_condition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ)
    {p : (V → Bool) × (V → Bool)} {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hlt : graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) <
      lam + groundEnergy G J h) :
    graphHamiltonian G J h (spinReal (houdayerMove p T).1) < lam ∧
      graphHamiltonian G J h (spinReal (houdayerMove p T).2) < lam := by
  have hcons := graphHamiltonian_spinReal_houdayerMove_add G J h p hT
  have hge1 := groundEnergy_le G J h (houdayerMove p T).1
  have hge2 := groundEnergy_le G J h (houdayerMove p T).2
  exact ⟨by linarith, by linarith⟩

/-- Contrapositive of the feasibility inequality on any pair of configurations: if one of
`p.1, p.2` is infeasible (`lam ≤ H`), then `lam + groundEnergy G J h ≤ H(p.1) + H(p.2)`. -/
theorem constrained_optimization_contrapositive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ)
    (p : (V → Bool) × (V → Bool))
    (hinf : lam ≤ graphHamiltonian G J h (spinReal p.1) ∨
      lam ≤ graphHamiltonian G J h (spinReal p.2)) :
    lam + groundEnergy G J h ≤
      graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by
  have hge1 := groundEnergy_le G J h p.1
  have hge2 := groundEnergy_le G J h p.2
  rcases hinf with h1 | h2 <;> linarith

/-- Contrapositive form for Houdayer moves: if either output of `houdayerMove p T` is
infeasible (`lam ≤ H`), then the input pair satisfies
`lam + groundEnergy G J h ≤ H(p.1) + H(p.2)`. -/
theorem constrained_optimization_pair_contrapositive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ)
    {p : (V → Bool) × (V → Bool)} {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hinf : lam ≤ graphHamiltonian G J h (spinReal (houdayerMove p T).1) ∨
      lam ≤ graphHamiltonian G J h (spinReal (houdayerMove p T).2)) :
    lam + groundEnergy G J h ≤
      graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by
  rw [← graphHamiltonian_spinReal_houdayerMove_add G J h p hT]
  exact constrained_optimization_contrapositive G J h lam (houdayerMove p T) hinf

/-- Binary-alphabet `{a, b}` variant of constrained feasibility preservation using
`spinVecToAlphabetVec a b`, where the alphabet ground energy is
`groundEnergy G (alphabetCoupling a b J) (alphabetField G J h a b) + alphabetConstShift G J h a b`.
-/
theorem constrained_optimization_alphabet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (a b lam : ℝ)
    {p : (V → Bool) × (V → Bool)} {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hlt : graphHamiltonian G J h (spinVecToAlphabetVec a b p.1) +
        graphHamiltonian G J h (spinVecToAlphabetVec a b p.2) <
      lam + (groundEnergy G (alphabetCoupling a b J) (alphabetField G J h a b) +
        alphabetConstShift G J h a b)) :
    graphHamiltonian G J h (spinVecToAlphabetVec a b (houdayerMove p T).1) < lam ∧
      graphHamiltonian G J h (spinVecToAlphabetVec a b (houdayerMove p T).2) < lam := by
  set J' := alphabetCoupling a b J
  set h' := alphabetField G J h a b
  set c := alphabetConstShift G J h a b
  have h1 : graphHamiltonian G J h (spinVecToAlphabetVec a b p.1) =
      graphHamiltonian G J' h' (spinReal p.1) + c := by
    simp only [spinVecToAlphabetVec_def]
    exact graphHamiltonian_spinToAlphabet G J h a b (spinReal p.1)
  have h2 : graphHamiltonian G J h (spinVecToAlphabetVec a b p.2) =
      graphHamiltonian G J' h' (spinReal p.2) + c := by
    simp only [spinVecToAlphabetVec_def]
    exact graphHamiltonian_spinToAlphabet G J h a b (spinReal p.2)
  have ht1 : graphHamiltonian G J h (spinVecToAlphabetVec a b (houdayerMove p T).1) =
      graphHamiltonian G J' h' (spinReal (houdayerMove p T).1) + c := by
    simp only [spinVecToAlphabetVec_def]
    exact graphHamiltonian_spinToAlphabet G J h a b (spinReal (houdayerMove p T).1)
  have ht2 : graphHamiltonian G J h (spinVecToAlphabetVec a b (houdayerMove p T).2) =
      graphHamiltonian G J' h' (spinReal (houdayerMove p T).2) + c := by
    simp only [spinVecToAlphabetVec_def]
    exact graphHamiltonian_spinToAlphabet G J h a b (spinReal (houdayerMove p T).2)
  have hlt' : graphHamiltonian G J' h' (spinReal p.1) +
      graphHamiltonian G J' h' (spinReal p.2) < (lam - c) + groundEnergy G J' h' := by
    linarith
  have hres := constrained_optimization_condition G J' h' (lam - c) hT hlt'
  exact ⟨by linarith, by linarith⟩

/-- Direct real-valued `{a, b}` variant of constrained feasibility preservation for configurations
satisfying `IsAlphabetConfig a b`. -/
theorem constrained_optimization_alphabet_config {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {a b : ℝ} (hab : a ≠ b) (lam : ℝ)
    {p : (V → ℝ) × (V → ℝ)} (hp1 : IsAlphabetConfig a b p.1) (hp2 : IsAlphabetConfig a b p.2)
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hlt : graphHamiltonian G J h p.1 + graphHamiltonian G J h p.2 <
      lam + (groundEnergy G (alphabetCoupling a b J) (alphabetField G J h a b) +
        alphabetConstShift G J h a b)) :
    graphHamiltonian G J h (houdayerMove p T).1 < lam ∧
      graphHamiltonian G J h (houdayerMove p T).2 < lam := by
  have hge_of : ∀ σ : V → ℝ, IsAlphabetConfig a b σ →
      groundEnergy G (alphabetCoupling a b J) (alphabetField G J h a b) +
        alphabetConstShift G J h a b ≤ graphHamiltonian G J h σ := by
    intro σ hσ
    let ω : V → Bool := (configAlphabetEquiv hab).symm ⟨σ, hσ⟩
    have hω_eq : (fun i ↦ spinToAlphabet a b (spinReal ω i)) = σ := by
      have hcoe := congrArg Subtype.val ((configAlphabetEquiv hab).apply_symm_apply ⟨σ, hσ⟩)
      simpa only [configAlphabetEquiv_apply_coe, spinVecToAlphabetVec_def] using hcoe
    rw [← hω_eq, graphHamiltonian_spinToAlphabet]
    linarith [groundEnergy_le G (alphabetCoupling a b J) (alphabetField G J h a b) ω]
  have hτ1 : IsAlphabetConfig a b (houdayerMove p T).1 := fun i ↦ by
    rw [houdayerMove_fst_apply]; split_ifs <;> [exact hp2 i; exact hp1 i]
  have hτ2 : IsAlphabetConfig a b (houdayerMove p T).2 := fun i ↦ by
    rw [houdayerMove_snd_apply]; split_ifs <;> [exact hp1 i; exact hp2 i]
  have hcons := graphHamiltonian_houdayerMove_add G J h p hT
  have hge1 := hge_of _ hτ1; have hge2 := hge_of _ hτ2
  exact ⟨by linarith, by linarith⟩

/-- Scaled-penalty specialization: when `0 ≤ groundEnergy G J h`, the simplified threshold
`H(p.1) + H(p.2) < lam` suffices to keep both outputs below `lam`. -/
theorem constrained_optimization_nonneg_groundEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ)
    (hnonneg : 0 ≤ groundEnergy G J h) {p : (V → Bool) × (V → Bool)}
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hlt : graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) < lam) :
    graphHamiltonian G J h (spinReal (houdayerMove p T).1) < lam ∧
      graphHamiltonian G J h (spinReal (houdayerMove p T).2) < lam :=
  constrained_optimization_condition G J h lam hT (by linarith)

/-- One-step generalized crossover preserves `< lam` whenever all pairs in `P × P` satisfy the
feasibility sum bound `< lam + groundEnergy G J h`. -/
theorem genCrossoverPool_lt_of_forall_add_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ) (P : Finset (V → Bool))
    (hpairs : ∀ ω₁ ∈ P, ∀ ω₂ ∈ P,
      graphHamiltonian G J h (spinReal ω₁) + graphHamiltonian G J h (spinReal ω₂) <
        lam + groundEnergy G J h) :
    ∀ τ ∈ genCrossoverPool G P, graphHamiltonian G J h (spinReal τ) < lam := by
  intro τ hτ
  rcases (mem_genCrossoverPool_iff G P τ).mp hτ with ⟨p, hp, hmem⟩
  rcases (mem_gaPairs_iff P p).mp hp with ⟨hp1, hp2, _⟩
  rcases (mem_genCrossoverPair_iff G p τ).mp hmem with ⟨T, hT, rfl | rfl⟩
  · exact (constrained_optimization_condition G J h lam hT (hpairs p.1 hp1 p.2 hp2)).1
  · exact (constrained_optimization_condition G J h lam hT (hpairs p.1 hp1 p.2 hp2)).2

/-- One-step single-cluster crossover preserves `< lam` under the pair sum bound. -/
theorem origCrossoverPool_lt_of_forall_add_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ) (P : Finset (V → Bool))
    (hpairs : ∀ ω₁ ∈ P, ∀ ω₂ ∈ P,
      graphHamiltonian G J h (spinReal ω₁) + graphHamiltonian G J h (spinReal ω₂) <
        lam + groundEnergy G J h) :
    ∀ τ ∈ origCrossoverPool G P, graphHamiltonian G J h (spinReal τ) < lam :=
  fun τ hτ ↦ genCrossoverPool_lt_of_forall_add_lt G J h lam P hpairs τ
    (origCrossoverPool_subset_genCrossoverPool G P hτ)

/-- One step of `gaOptimalStep` preserves `< lam` whenever all pairs in `P × P` satisfy
`H(ω₁) + H(ω₂) < lam + groundEnergy G J h`. -/
theorem gaOptimalStep_lt_of_forall_add_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (lam : ℝ) (P : Finset (V → Bool))
    (hpairs : ∀ ω₁ ∈ P, ∀ ω₂ ∈ P,
      graphHamiltonian G J h (spinReal ω₁) + graphHamiltonian G J h (spinReal ω₂) <
        lam + groundEnergy G J h) :
    ∀ τ ∈ gaOptimalStep G P, graphHamiltonian G J h (spinReal τ) < lam := by
  classical
  intro τ hτ
  rw [gaOptimalStep_def] at hτ
  rcases Finset.mem_union.mp hτ with hP | hcross
  · have hself := hpairs τ hP τ hP
    have hge := groundEnergy_le G J h τ
    linarith
  · exact genCrossoverPool_lt_of_forall_add_lt G J h lam P hpairs τ hcross

/-- Multi-step constrained feasibility persistence: if `k ≤ P₀.card` and every initial
configuration satisfies `H(ω) < (lam + groundEnergy G J h) / 2`, then at every iteration `N` of
`gaRun`, every configuration in the population remains below `(lam + groundEnergy G J h) / 2` (and
below `lam`), and every crossover offspring generated from that population remains below `lam`. -/
theorem gaRun_lt_and_crossover_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (k : ℕ)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (lam : ℝ) {P₀ : Finset (V → Bool)}
    (hk : k ≤ P₀.card)
    (hlt : ∀ ω ∈ P₀, graphHamiltonian G J h (spinReal ω) < (lam + groundEnergy G J h) / 2) :
    ∀ N : ℕ,
      (∀ ω ∈ gaRun G J h k crossover mutate N P₀,
        graphHamiltonian G J h (spinReal ω) < (lam + groundEnergy G J h) / 2) ∧
      (∀ ω ∈ gaRun G J h k crossover mutate N P₀,
        graphHamiltonian G J h (spinReal ω) < lam) ∧
      (∀ τ ∈ genCrossoverPool G (gaRun G J h k crossover mutate N P₀),
        graphHamiltonian G J h (spinReal τ) < lam) := by
  have hinv : ∀ N : ℕ,
      k ≤ (gaRun G J h k crossover mutate N P₀).card ∧
      ∀ ω ∈ gaRun G J h k crossover mutate N P₀,
        graphHamiltonian G J h (spinReal ω) < (lam + groundEnergy G J h) / 2 := by
    intro N
    induction N with
    | zero => simpa [gaRun_def] using ⟨hk, hlt⟩
    | succ N ih =>
      classical
      have hcard_ge : k ≤ (gaRun G J h k crossover mutate (N + 1) P₀).card := by
        rw [gaRun_def, Function.iterate_succ_apply', gaStep_def, card_selectLowestEnergy]
        exact le_min le_rfl (ih.1.trans (Finset.card_le_card Finset.subset_union_left))
      have hlt_next : ∀ ω ∈ gaRun G J h k crossover mutate (N + 1) P₀,
          graphHamiltonian G J h (spinReal ω) < (lam + groundEnergy G J h) / 2 := by
        rw [gaRun_def, Function.iterate_succ_apply', gaStep_def]
        exact forall_lt_selectLowestEnergy_of_card_le G J h Finset.subset_union_left ih.1 ih.2
      exact ⟨hcard_ge, hlt_next⟩
  intro N
  rcases hinv N with ⟨_, hN⟩
  refine ⟨hN, fun ω hω ↦ ?_, genCrossoverPool_lt_of_forall_add_lt G J h lam _
    fun ω₁ h₁ ω₂ h₂ ↦ by linarith [hN ω₁ h₁, hN ω₂ h₂]⟩
  have hge := groundEnergy_le G J h ω
  linarith [hN ω hω]

/-- 3-vertex path graph $0 - 1 - 2$ on `Fin 3`, used for the feasibility-threshold sharpness
counterexample. -/
def sharpnessPath3 : SimpleGraph (Fin 3) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `sharpnessPath3`. -/
theorem sharpnessPath3_def :
    sharpnessPath3 =
      { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := rfl

/-- Adjacency characterization in `sharpnessPath3`. -/
@[simp, grind =] theorem sharpnessPath3_adj (i j : Fin 3) :
    sharpnessPath3.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

private lemma sharpnessPath3_eval (ω : Fin 3 → Bool) :
    graphHamiltonian sharpnessPath3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (spinReal ω) =
      -(ProbabilityTheory.isingSpin (ω 0) * ProbabilityTheory.isingSpin (ω 1) +
          ProbabilityTheory.isingSpin (ω 1) * ProbabilityTheory.isingSpin (ω 2)) -
        (ProbabilityTheory.isingSpin (ω 0) + ProbabilityTheory.isingSpin (ω 1) +
          ProbabilityTheory.isingSpin (ω 2)) := by
  classical
  have hE : sharpnessPath3.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
    ext e; induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases i <;> fin_cases j <;> simp [sharpnessPath3]
  have hne : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
  rw [graphHamiltonian_def, graphHamiltonianQuad_def, graphHamiltonianLin_def, hE,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton, Fin.sum_univ_three]
  simp only [edgeSpinProd_mk, spinReal_apply, one_mul]; ring

/-- **Sharpness counterexample** on the 3-vertex path graph `sharpnessPath3` with $J \equiv 1$,
$h \equiv 1$, and threshold $\lambda = 0$: two feasible configurations $\sigma^{(1)}, \sigma^{(2)}$
with $\mathcal{H}(\sigma^{(1)}) + \mathcal{H}(\sigma^{(2)}) = -2 \ge \lambda + \mathcal{H}_0 = -5$
produce an infeasible configuration $\tau^{(2)}$ with $\mathcal{H}(\tau^{(2)}) = 3 \ge 0 = \lambda$
after flipping cluster `{0}`. -/
theorem lemma_constrained_optimization_sharpness :
    let G : SimpleGraph (Fin 3) := sharpnessPath3
    let J : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let h : Fin 3 → ℝ := fun _ ↦ 1
    let lam : ℝ := 0
    let σ₁ : Fin 3 → Bool := ![false, true, true]
    let σ₂ : Fin 3 → Bool := ![true, true, false]
    let T : Finset (Finset (Fin 3)) := {{0}}
    groundEnergy G J h = -5 ∧
      graphHamiltonian G J h (spinReal σ₁) = -1 ∧
      graphHamiltonian G J h (spinReal σ₂) = -1 ∧
      graphHamiltonian G J h (spinReal σ₁) < lam ∧
      graphHamiltonian G J h (spinReal σ₂) < lam ∧
      lam + groundEnergy G J h ≤
        graphHamiltonian G J h (spinReal σ₁) + graphHamiltonian G J h (spinReal σ₂) ∧
      T ⊆ houdayerClusters G (σ₁, σ₂) ∧
      (houdayerMove (σ₁, σ₂) T).2 = ![false, true, false] ∧
      graphHamiltonian G J h (spinReal (houdayerMove (σ₁, σ₂) T).2) = 3 ∧
      lam ≤ graphHamiltonian G J h (spinReal (houdayerMove (σ₁, σ₂) T).2) := by
  classical
  intro G J h lam σ₁ σ₂ T
  have hground : groundEnergy G J h = -5 := by
    refine le_antisymm ?_ ?_
    · have htop : graphHamiltonian G J h (spinReal ![true, true, true]) = -5 := by
        rw [sharpnessPath3_eval]; norm_num
      exact htop ▸ groundEnergy_le G J h ![true, true, true]
    · obtain ⟨ω, hω⟩ := exists_groundState G J h
      rw [← hω, sharpnessPath3_eval]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num
  have hσ₁ : graphHamiltonian G J h (spinReal σ₁) = -1 := by
    rw [sharpnessPath3_eval]; simp [σ₁]
  have hσ₂ : graphHamiltonian G J h (spinReal σ₂) = -1 := by
    rw [sharpnessPath3_eval]; simp [σ₂]
  have hT : T ⊆ houdayerClusters G (σ₁, σ₂) := by
    rw [Finset.singleton_subset_iff, mem_houdayerClusters_iff_component]
    refine ⟨(disagreeGraph G (σ₁, σ₂)).connectedComponentMk 0,
      ⟨0, ConnectedComponent.connectedComponentMk_mem, by decide⟩, ?_⟩
    ext x; simp only [Finset.mem_coe, Finset.mem_singleton, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    refine ⟨fun hx ↦ hx ▸ SimpleGraph.Reachable.rfl, fun hr ↦ ?_⟩
    obtain ⟨w⟩ := hr.symm
    cases w with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      rw [disagreeGraph_adj] at hadj
      fin_cases y <;> simp_all [G, sharpnessPath3, σ₁, σ₂]
  have hτ₂_eq : (houdayerMove (σ₁, σ₂) T).2 = ![false, true, false] := by
    ext i; fin_cases i <;> simp [houdayerMove_snd_apply, T, σ₁, σ₂]
  have hτ₂ : graphHamiltonian G J h (spinReal (houdayerMove (σ₁, σ₂) T).2) = 3 := by
    rw [hτ₂_eq, sharpnessPath3_eval]; norm_num
  exact ⟨hground, hσ₁, hσ₂, by linarith, by linarith, by linarith, hT, hτ₂_eq, hτ₂, by linarith⟩

end ConstrainedOptimization

/-! ### Ground-state generation and non-ergodicity counterexample -/

section GroundStateGeneration

/-- **Ground-state preservation under generalized Houdayer moves**: if `p.1` and `p.2` both
belong to `groundStates G J h` and `T ⊆ houdayerClusters G p`, then both components of
`houdayerMove p T` also belong to `groundStates G J h`. -/
theorem houdayerMove_mem_groundStates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {p : (V → Bool) × (V → Bool)}
    (hp1 : p.1 ∈ groundStates G J h) (hp2 : p.2 ∈ groundStates G J h)
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    (houdayerMove p T).1 ∈ groundStates G J h ∧ (houdayerMove p T).2 ∈ groundStates G J h := by
  simp_rw [mem_groundStates_iff] at hp1 hp2 ⊢
  have hcons := graphHamiltonian_spinReal_houdayerMove_add G J h p hT
  have hge1 := groundEnergy_le G J h (houdayerMove p T).1
  have hge2 := groundEnergy_le G J h (houdayerMove p T).2
  exact ⟨le_antisymm (by linarith) hge1, le_antisymm (by linarith) hge2⟩

/-- One step of `gaOptimalStep G` preserves `groundStates G J h`. -/
theorem gaOptimalStep_subset_groundStates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {P : Finset (V → Bool)}
    (hP : P ⊆ groundStates G J h) : gaOptimalStep G P ⊆ groundStates G J h := by
  classical
  intro ω hω; rw [gaOptimalStep_def] at hω
  rcases Finset.mem_union.mp hω with hωP | hcross
  · exact hP hωP
  · rcases (mem_genCrossoverPool_iff G P ω).mp hcross with ⟨p, hp, hmem⟩
    rcases (mem_gaPairs_iff P p).mp hp with ⟨hp1, hp2, _⟩
    rcases (mem_genCrossoverPair_iff G p ω).mp hmem with ⟨T, hT, rfl | rfl⟩
    · exact (houdayerMove_mem_groundStates G J h (hP hp1) (hP hp2) hT).1
    · exact (houdayerMove_mem_groundStates G J h (hP hp1) (hP hp2) hT).2

/-- All `N` iterations of `gaOptimalRun G` remain inside `groundStates G J h` whenever
`P₀ ⊆ groundStates G J h`. -/
theorem gaOptimalRun_subset_groundStates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (N : ℕ) {P₀ : Finset (V → Bool)}
    (hP₀ : P₀ ⊆ groundStates G J h) : gaOptimalRun G N P₀ ⊆ groundStates G J h := by
  rw [gaOptimalRun_def]; induction N with
  | zero => simpa using hP₀
  | succ N ih => rw [Function.iterate_succ_apply']; exact gaOptimalStep_subset_groundStates G J h ih

/-- On the complete graph `⊤`, `gaOptimalStep ⊤ P = P` for every population `P`. -/
theorem gaOptimalStep_top_eq_self {V : Type*} [Fintype V] (P : Finset (V → Bool)) :
    gaOptimalStep (⊤ : SimpleGraph V) P = P := by
  classical rw [gaOptimalStep_def]; exact Finset.union_eq_left.mpr (genCrossoverPool_top_subset P)

/-- On the complete graph `⊤`, `gaOptimalRun ⊤ N P₀ = P₀` for every `N : ℕ`. -/
theorem gaOptimalRun_top_eq_self {V : Type*} [Fintype V] (N : ℕ) (P₀ : Finset (V → Bool)) :
    gaOptimalRun (⊤ : SimpleGraph V) N P₀ = P₀ := by
  rw [gaOptimalRun_def]; induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ih, gaOptimalStep_top_eq_self]

private lemma complete_fin3_antiferro_eval (ω : Fin 3 → Bool) :
    graphHamiltonian (completeGraph (Fin 3)) (fun _ ↦ (-1 : ℝ)) 0 (spinReal ω) =
      ProbabilityTheory.isingSpin (ω 0) * ProbabilityTheory.isingSpin (ω 1) +
        ProbabilityTheory.isingSpin (ω 0) * ProbabilityTheory.isingSpin (ω 2) +
        ProbabilityTheory.isingSpin (ω 1) * ProbabilityTheory.isingSpin (ω 2) := by
  classical
  rw [graphHamiltonian_spinReal_eq_isingHamiltonian, ProbabilityTheory.isingHamiltonian_def]
  simp only [Fin.sum_univ_three, adjCouplingMatrix_apply, completeGraph, top_adj, ne_eq,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  norm_num [Fin.ext_iff]; ring

/-- **Non-ergodicity counterexample** on `completeGraph (Fin 3)` with $J \equiv -1$ and $h = 0$:
the ground-state manifold has 6 configurations at energy `-1`, yet starting from the 2-element
ground-state pool `P₀ = {![true, true, false], ![false, false, true]}`, `gaOptimalRun` remains
trapped at `P₀` for every `N : ℕ`, missing `![true, false, true] ∈ groundStates G J h`. -/
theorem gaOptimalRun_not_ergodic :
    let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
    let J : Sym2 (Fin 3) → ℝ := fun _ ↦ -1
    let h : Fin 3 → ℝ := 0
    let P₀ : Finset (Fin 3 → Bool) := {![true, true, false], ![false, false, true]}
    groundEnergy G J h = -1 ∧
      (groundStates G J h).card = 6 ∧
      P₀.card = 2 ∧
      P₀ ⊆ groundStates G J h ∧
      (∀ N : ℕ, gaOptimalRun G N P₀ = P₀) ∧
      (∀ N : ℕ, ![true, false, true] ∈ groundStates G J h \ gaOptimalRun G N P₀) := by
  classical
  intro G J h P₀
  have hground : groundEnergy G J h = -1 := by
    refine le_antisymm ?_ ?_
    · have hval : graphHamiltonian G J h (spinReal ![true, true, false]) = -1 := by
        rw [complete_fin3_antiferro_eval]; norm_num
      exact hval ▸ groundEnergy_le G J h ![true, true, false]
    · obtain ⟨ω, hω⟩ := exists_groundState G J h
      rw [← hω, complete_fin3_antiferro_eval]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num
  have hgs_eq : groundStates G J h =
      Finset.univ \ {![true, true, true], ![false, false, false]} := by
    ext ω
    rw [show ω = ![ω 0, ω 1, ω 2] from funext fun i ↦ by fin_cases i <;> rfl]
    generalize ω 0 = a; generalize ω 1 = b; generalize ω 2 = c
    simp only [mem_groundStates_iff, hground, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and]
    dsimp only [h]; rw [complete_fin3_antiferro_eval]
    simp_rw [ProbabilityTheory.isingSpin_def]
    cases a <;> cases b <;> cases c <;>
      · conv_lhs => norm_num
        decide
  have hcard_gs : (groundStates G J h).card = 6 := by
    have hsub : {![true, true, true], ![false, false, false]} ⊆
        (Finset.univ : Finset (Fin 3 → Bool)) := Finset.subset_univ _
    rw [hgs_eq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin,
      Finset.card_pair (by decide : ![true, true, true] ≠ ![false, false, false])]
    norm_num
  have hP₀_card : P₀.card = 2 :=
    Finset.card_pair (by decide : ![true, true, false] ≠ ![false, false, true])
  have hP₀_sub : P₀ ⊆ groundStates G J h := by
    intro ω hω; rw [hgs_eq, Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hω ⊢
    rcases hω with rfl | rfl <;> decide
  have hrun : ∀ N : ℕ, gaOptimalRun G N P₀ = P₀ := fun N ↦ gaOptimalRun_top_eq_self N P₀
  have hmiss : ∀ N : ℕ, ![true, false, true] ∈ groundStates G J h \ gaOptimalRun G N P₀ := by
    intro N; rw [hrun N, Finset.mem_sdiff, hgs_eq, Finset.mem_sdiff]
    exact ⟨⟨Finset.mem_univ _, by decide⟩, by simp [P₀]⟩
  exact ⟨hground, hcard_gs, hP₀_card, hP₀_sub, hrun, hmiss⟩

end GroundStateGeneration

end Papers.arxiv_2211_11556
