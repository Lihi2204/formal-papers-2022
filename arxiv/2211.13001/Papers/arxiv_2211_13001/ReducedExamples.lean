module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2211_13001.Emergent
public import Papers.arxiv_2211_13001.ReducedConvergence

import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Sparse Basepoint Simplex Examples, Non-Vacuity Witnesses, and Counterexamples

Formalizes the canonical sparse simplex families `reducedSimplicesTwo` (`S₂`) and
`reducedSimplicesThree` (`S₃`) from Example 4.1 of Dohyun Kim, Hansol Park, and
Woojoo Shim (`arXiv:2211.13001v1`), proves direct specializations of basepoint-nondegeneracy
alignment to `S₂` and `S₃`, establishes joint non-vacuity witnesses on non-equilibrium initial
configurations for Theorems 3.1, 4.1, and Corollary 4.1, and provides machine-checked
counterexamples (including an open-ball
counterexample refuting Corollary 4.1 on generic initial data) for all documented source
discrepancies, under standard Lean axioms.

## Main declarations

* `reducedSimplicesTwo`, `reducedSimplicesTwo_def`, `reducedSimplicesTwo_isPermSymmetric`,
  `card_reducedSimplicesTwo`, `simplicialFiber_reducedSimplicesTwo_nonempty`,
  `mem_reducedSimplicesTwo`, `mem_reducedSimplicesTwo_ofNat`, `reducedSimplicesThree`,
  `reducedSimplicesThree_def`, `reducedSimplicesThree_isPermSymmetric`,
  `card_reducedSimplicesThree`, `simplicialFiber_reducedSimplicesThree_nonempty`,
  `mem_reducedSimplicesThree`, `mem_reducedSimplicesThree_ofNat`:
  canonical basepoint-closure simplex sets `S₂` and `S₃`.
* `exists_affineSubspace_tendsto_of_reducedSimplicesTwo_gradient`,
  `exists_affineSubspace_tendsto_of_reducedSimplicesTwo_weighted`,
  `exists_affineSubspace_tendsto_of_reducedSimplicesThree_gradient`,
  `exists_affineSubspace_tendsto_of_reducedSimplicesThree_weighted`:
  direct `S₂` (`1 ≤ d`, `3 ≤ N`) and `S₃` (`2 ≤ d`, `4 ≤ N`) specializations of basepoint
  alignment.
* `simplexFlow_and_reducedFlow_nonvacuity_witness`,
  `reducedSimplicesTwo_collinear_nonvacuity_witness`:
  joint satisfiability witnesses on non-equilibrium `ℝ²` initial configurations (`V > 0`).
* `reducedWeightedField_ne_gradient_reducedPotential_witness`,
  `stationary_noncollinear_counterexample_reducedSimplicesTwo`,
  `exists_open_ball_noncollinear_limit_reducedSimplicesTwo`,
  `collinear_four_counterexample_of_eq`, `kappa_zero_stationary_noncollinear_witness`,
  `affineEquilibriumSet_not_ssubset_of_two_particles`,
  `card_basepointClosureSimplices_two_three_ne`:
  machine-checked counterexamples for `## Formalization Notes` in
  `Papers/arxiv_2211_13001/README.md`.

## Source correspondence & formalization notes

* Example 4.1 and Section 4 (`\label{sec:5}`, `arXiv:2211.13001v1`):
  `reducedSimplicesTwo` and `reducedSimplicesThree` (`S₃` corrects the 3-tuple LHS typo
  `(i, j, k) = (1, 2, 3, ℓ)` to `(i, j, k, m) = (1, 2, 3, ℓ)`), plus counterexamples for
  `\eqref{E-2}`, Theorem 3.1, Remark 3.1(2), Theorem 4.1, Corollary 4.1 (`\label{C5.1}`,
  open-ball generic-initial-data failure), the
  four-point collinearity lemma, and the `(n + 1)!` orbit count.
-/

@[expose] public section

open Filter Metric Set PaperLib
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2211_13001

/-! ### 1. Sparse basepoint-closure simplex families `S₂` and `S₃` -/

section ReducedSimplexExamples

private def canonicalTuple (m N : ℕ) (h : m ≤ N) : Fin m → Fin N := fun a ↦ ⟨a.1, by omega⟩

private noncomputable def canonicalSimplices (m N : ℕ) : Finset (Fin (m + 1) → Fin N) :=
  if h : m ≤ N then basepointClosureSimplices ({canonicalTuple m N h} : Finset (Fin m → Fin N))
  else ∅

private lemma canonicalSimplices_isPermSymmetric (m N : ℕ) :
    IsPermSymmetricSimplices (canonicalSimplices m N) := by
  rw [canonicalSimplices]
  split_ifs
  · exact basepointClosureSimplices_isPermSymmetric _
  · intro j σ hj; simp at hj

private lemma card_canonicalSimplices {m N : ℕ} (h : m ≤ N) :
    (canonicalSimplices m N).card = (m + 1).factorial * (N - m) := by
  rw [canonicalSimplices, dite_eq_left h,
    card_basepointClosureSimplices_singleton (j₀ := canonicalTuple m N h)
      (fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab))]

private lemma simplicialFiber_canonicalSimplices_nonempty {m N : ℕ} (h : m + 1 ≤ N) (i : Fin N) :
    (simplicialFiber (canonicalSimplices m N) i).Nonempty := by
  have hm : m ≤ N := by omega
  rw [canonicalSimplices, dite_eq_left hm]
  refine simplicialFiber_basepointClosureSimplices_nonempty
    ⟨canonicalTuple m N hm, Finset.mem_singleton_self _, ⟨m, by omega⟩, ?_⟩ i
  rintro ⟨a, ha⟩
  exact absurd (Fin.mk.inj ha) (by omega)

private lemma snoc_canonicalTuple_mem {m N : ℕ} {ℓ : Fin N} (hℓ : m ≤ (ℓ : ℕ)) :
    Fin.snoc (canonicalTuple m N (by omega)) ℓ ∈ canonicalSimplices m N := by
  rw [canonicalSimplices, dite_eq_left (by omega : m ≤ N)]
  refine snoc_mem_basepointClosureSimplices (Finset.mem_singleton_self _) ?_
  rintro ⟨a, ha⟩
  have hval := congrArg Fin.val ha
  dsimp [canonicalTuple] at hval
  omega

/-- Sparse `2`-simplex family `S₂` generated by permutations of `(0, 1, ℓ)` for `2 ≤ ℓ < N`. -/
def reducedSimplicesTwo (N : ℕ) : Finset (Fin 3 → Fin N) :=
  if h : 2 ≤ N then
    basepointClosureSimplices ({![⟨0, by omega⟩, ⟨1, by omega⟩]} : Finset (Fin 2 → Fin N))
  else ∅

/-- Definitional unfolding of `reducedSimplicesTwo`. -/
theorem reducedSimplicesTwo_def (N : ℕ) :
    reducedSimplicesTwo N = if h : 2 ≤ N then basepointClosureSimplices
      ({![⟨0, by omega⟩, ⟨1, by omega⟩]} : Finset (Fin 2 → Fin N)) else ∅ :=
  rfl

private lemma reducedSimplicesTwo_eq_canonical (N : ℕ) :
    reducedSimplicesTwo N = canonicalSimplices 2 N := by
  rw [reducedSimplicesTwo_def, canonicalSimplices]
  split_ifs with h
  · rw [show (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N) = canonicalTuple 2 N h from by
      ext a; fin_cases a <;> rfl]
  · rfl

/-- `reducedSimplicesTwo N` is permutation-symmetric for every `N`. -/
theorem reducedSimplicesTwo_isPermSymmetric (N : ℕ) :
    IsPermSymmetricSimplices (reducedSimplicesTwo N) :=
  reducedSimplicesTwo_eq_canonical N ▸ canonicalSimplices_isPermSymmetric 2 N

/-- Exact cardinality `(reducedSimplicesTwo N).card = 6 * (N - 2)` when `2 ≤ N`. -/
theorem card_reducedSimplicesTwo {N : ℕ} (h : 2 ≤ N) :
    (reducedSimplicesTwo N).card = 6 * (N - 2) := by
  rw [reducedSimplicesTwo_eq_canonical, card_canonicalSimplices h]
  norm_num [Nat.factorial]

/-- For `3 ≤ N`, every fiber `simplicialFiber (reducedSimplicesTwo N) i` is nonempty. -/
theorem simplicialFiber_reducedSimplicesTwo_nonempty {N : ℕ} (h : 3 ≤ N) (i : Fin N) :
    (simplicialFiber (reducedSimplicesTwo N) i).Nonempty :=
  reducedSimplicesTwo_eq_canonical N ▸ simplicialFiber_canonicalSimplices_nonempty h i

/-- Membership of `![⟨0, ...⟩, ⟨1, ...⟩, ℓ]` in `reducedSimplicesTwo N` for `2 ≤ ℓ.val`. -/
theorem mem_reducedSimplicesTwo {N : ℕ} {ℓ : Fin N} (hℓ : 2 ≤ (ℓ : ℕ)) :
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ℓ] ∈ reducedSimplicesTwo N := by
  rw [reducedSimplicesTwo_eq_canonical,
    ← show Fin.snoc (canonicalTuple 2 N (by omega)) ℓ = ![⟨0, by omega⟩, ⟨1, by omega⟩, ℓ] from by
      ext a; fin_cases a <;> rfl]
  exact snoc_canonicalTuple_mem hℓ

/-- `OfNat` form of `mem_reducedSimplicesTwo` when `[NeZero N]`. -/
theorem mem_reducedSimplicesTwo_ofNat {N : ℕ} [NeZero N] {ℓ : Fin N} (hℓ : 2 ≤ (ℓ : ℕ)) :
    ![(0 : Fin N), 1, ℓ] ∈ reducedSimplicesTwo N := by
  rw [show ![(0 : Fin N), 1, ℓ] = ![⟨0, by omega⟩, ⟨1, by omega⟩, ℓ] from by
    ext a
    fin_cases a
    · rfl
    · simp [Nat.mod_eq_of_lt (show 1 < N by omega)]
    · rfl]
  exact mem_reducedSimplicesTwo hℓ

/-- Sparse `3`-simplex family `S₃` generated by permutations of `(0, 1, 2, ℓ)` for `3 ≤ ℓ < N`. -/
def reducedSimplicesThree (N : ℕ) : Finset (Fin 4 → Fin N) :=
  if h : 3 ≤ N then
    basepointClosureSimplices
      ({![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]} : Finset (Fin 3 → Fin N))
  else ∅

/-- Definitional unfolding of `reducedSimplicesThree`. -/
theorem reducedSimplicesThree_def (N : ℕ) :
    reducedSimplicesThree N = if h : 3 ≤ N then basepointClosureSimplices
      ({![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]} : Finset (Fin 3 → Fin N)) else ∅ :=
  rfl

private lemma reducedSimplicesThree_eq_canonical (N : ℕ) :
    reducedSimplicesThree N = canonicalSimplices 3 N := by
  rw [reducedSimplicesThree_def, canonicalSimplices]
  split_ifs with h
  · rw [show (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N) =
      canonicalTuple 3 N h from by ext a; fin_cases a <;> rfl]
  · rfl

/-- `reducedSimplicesThree N` is permutation-symmetric for every `N`. -/
theorem reducedSimplicesThree_isPermSymmetric (N : ℕ) :
    IsPermSymmetricSimplices (reducedSimplicesThree N) :=
  reducedSimplicesThree_eq_canonical N ▸ canonicalSimplices_isPermSymmetric 3 N

/-- Exact cardinality `(reducedSimplicesThree N).card = 24 * (N - 3)` when `3 ≤ N`. -/
theorem card_reducedSimplicesThree {N : ℕ} (h : 3 ≤ N) :
    (reducedSimplicesThree N).card = 24 * (N - 3) := by
  rw [reducedSimplicesThree_eq_canonical, card_canonicalSimplices h]
  norm_num [Nat.factorial]

/-- For `4 ≤ N`, every fiber `simplicialFiber (reducedSimplicesThree N) i` is nonempty. -/
theorem simplicialFiber_reducedSimplicesThree_nonempty {N : ℕ} (h : 4 ≤ N) (i : Fin N) :
    (simplicialFiber (reducedSimplicesThree N) i).Nonempty :=
  reducedSimplicesThree_eq_canonical N ▸ simplicialFiber_canonicalSimplices_nonempty h i

/-- Membership of `![⟨0, ...⟩, ⟨1, ...⟩, ⟨2, ...⟩, ℓ]` in `reducedSimplicesThree N`. -/
theorem mem_reducedSimplicesThree {N : ℕ} {ℓ : Fin N} (hℓ : 3 ≤ (ℓ : ℕ)) :
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ℓ] ∈ reducedSimplicesThree N := by
  rw [reducedSimplicesThree_eq_canonical,
    ← show Fin.snoc (canonicalTuple 3 N (by omega)) ℓ =
        ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ℓ] from by ext a; fin_cases a <;> rfl]
  exact snoc_canonicalTuple_mem hℓ

/-- `OfNat` form of `mem_reducedSimplicesThree` when `[NeZero N]`. -/
theorem mem_reducedSimplicesThree_ofNat {N : ℕ} [NeZero N] {ℓ : Fin N} (hℓ : 3 ≤ (ℓ : ℕ)) :
    ![(0 : Fin N), 1, 2, ℓ] ∈ reducedSimplicesThree N := by
  rw [show ![(0 : Fin N), 1, 2, ℓ] = ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ℓ] from by
    ext a
    fin_cases a
    · rfl
    · simp [Nat.mod_eq_of_lt (show 1 < N by omega)]
    · simp [Nat.mod_eq_of_lt (show 2 < N by omega)]
    · rfl]
  exact mem_reducedSimplicesThree hℓ

private lemma snoc_base2_mem_reducedSimplicesTwo {N : ℕ} (hN : 3 ≤ N) {i : Fin N}
    (hi : i ∉ Set.range (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N)) :
    Fin.snoc (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N) i ∈ reducedSimplicesTwo N := by
  have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi ⟨0, h.symm⟩
  have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi ⟨1, h.symm⟩
  have hi2 : 2 ≤ (i : ℕ) := by
    by_contra hlt
    have hi_le : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi_le with h0 | h1
    · exact hi0 (Fin.ext h0)
    · exact hi1 (Fin.ext h1)
  rw [show Fin.snoc (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N) i =
      ![⟨0, by omega⟩, ⟨1, by omega⟩, i] from by ext a; fin_cases a <;> rfl]
  exact mem_reducedSimplicesTwo hi2

private lemma snoc_base3_mem_reducedSimplicesThree {N : ℕ} (hN : 4 ≤ N) {i : Fin N}
    (hi : i ∉ Set.range (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N)) :
    Fin.snoc (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N) i ∈
      reducedSimplicesThree N := by
  have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi ⟨0, h.symm⟩
  have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi ⟨1, h.symm⟩
  have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ hi ⟨2, h.symm⟩
  have hi3 : 3 ≤ (i : ℕ) := by
    by_contra hlt
    have hi_le : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    rcases hi_le with h0 | h1 | h2
    · exact hi0 (Fin.ext h0)
    · exact hi1 (Fin.ext h1)
    · exact hi2 (Fin.ext h2)
  rw [show Fin.snoc (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N) i =
      ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, i] from by ext a; fin_cases a <;> rfl]
  exact mem_reducedSimplicesThree hi3

/-- For `1 ≤ d`, `3 ≤ N`, and `0 < κ`, every reduced gradient flow solution on
`reducedSimplicesTwo N` converges to a limit `X_inf` in which every `j ∈ reducedSimplicesTwo N` is
collinear, and whenever `X_inf 0 ≠ X_inf 1` all limit points lie on a common line
`P ∈ affineSubspaces d 1`. -/
theorem exists_affineSubspace_tendsto_of_reducedSimplicesTwo_gradient {d N : ℕ}
    (hd : 1 ≤ d) (hN : 3 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {X : ℝ → Config d N} (hX : IsReducedGradientFlowSolution 2 κ (reducedSimplicesTwo N) X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ reducedSimplicesTwo N, ∃ P ∈ affineSubspaces d 1, ∀ a : Fin 3, X_inf (k a) ∈ P) ∧
      (X_inf ⟨0, by omega⟩ ≠ X_inf ⟨1, by omega⟩ →
        ∃ P ∈ affineSubspaces d 1, ∀ i : Fin N, X_inf i ∈ P) := by
  obtain ⟨X_inf, hlim, hper, hcol⟩ :=
    exists_affineSubspace_tendsto_of_basepoint_nondeg_gradient
      (by omega : 1 ≤ 2) (by omega : 2 ≤ d + 1) hκ hX
      ![⟨0, by omega⟩, ⟨1, by omega⟩] fun _ hi ↦ snoc_base2_mem_reducedSimplicesTwo hN hi
  refine ⟨X_inf, hlim, hper, fun hne ↦ ?_⟩
  have hne' : Affine.simplexVol (fun a : Fin ((2 - 1) + 1) ↦
      X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) ≠ 0 := by
    rw [show (fun a : Fin ((2 - 1) + 1) ↦ X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) =
        ![X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩] from by ext a c; fin_cases a <;> rfl,
      Affine.simplexVol_one]
    exact dist_ne_zero.mpr hne
  exact hcol hne'

/-- For `1 ≤ d`, `3 ≤ N`, and `0 < κ`, every fiber-weighted reduced flow solution on
`reducedSimplicesTwo N` converges to a limit `X_inf` in which every `j ∈ reducedSimplicesTwo N` is
collinear, and whenever `X_inf 0 ≠ X_inf 1` all limit points lie on a common line
`P ∈ affineSubspaces d 1`. -/
theorem exists_affineSubspace_tendsto_of_reducedSimplicesTwo_weighted {d N : ℕ}
    (hd : 1 ≤ d) (hN : 3 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution 2 κ (reducedSimplicesTwo N) X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ reducedSimplicesTwo N, ∃ P ∈ affineSubspaces d 1, ∀ a : Fin 3, X_inf (k a) ∈ P) ∧
      (X_inf ⟨0, by omega⟩ ≠ X_inf ⟨1, by omega⟩ →
        ∃ P ∈ affineSubspaces d 1, ∀ i : Fin N, X_inf i ∈ P) := by
  obtain ⟨X_inf, hlim, hper, hcol⟩ :=
    exists_affineSubspace_tendsto_of_basepoint_nondeg_weighted
      (by omega : 1 ≤ 2) (by omega : 2 ≤ d + 1) hκ
      (reducedSimplicesTwo_isPermSymmetric N) (simplicialFiber_reducedSimplicesTwo_nonempty hN) hX
      ![⟨0, by omega⟩, ⟨1, by omega⟩] fun _ hi ↦ snoc_base2_mem_reducedSimplicesTwo hN hi
  refine ⟨X_inf, hlim, hper, fun hne ↦ ?_⟩
  have hne' : Affine.simplexVol (fun a : Fin ((2 - 1) + 1) ↦
      X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) ≠ 0 := by
    rw [show (fun a : Fin ((2 - 1) + 1) ↦ X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) =
        ![X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩] from by ext a c; fin_cases a <;> rfl,
      Affine.simplexVol_one]
    exact dist_ne_zero.mpr hne
  exact hcol hne'

/-- For `2 ≤ d`, `4 ≤ N`, and `0 < κ`, every reduced gradient flow solution on
`reducedSimplicesThree N` converges to `X_inf` in which every `j ∈ reducedSimplicesThree N` is
coplanar, and whenever `X_inf 0, X_inf 1, X_inf 2` are not collinear all limit points lie in a
common plane `P ∈ affineSubspaces d 2`. -/
theorem exists_affineSubspace_tendsto_of_reducedSimplicesThree_gradient {d N : ℕ}
    (hd : 2 ≤ d) (hN : 4 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {X : ℝ → Config d N} (hX : IsReducedGradientFlowSolution 3 κ (reducedSimplicesThree N) X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ reducedSimplicesThree N, ∃ P ∈ affineSubspaces d 2, ∀ a : Fin 4, X_inf (k a) ∈ P) ∧
      (¬ Collinear ℝ ({X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩, X_inf ⟨2, by omega⟩} :
          Set (EuclideanSpace ℝ (Fin d))) →
        ∃ P ∈ affineSubspaces d 2, ∀ i : Fin N, X_inf i ∈ P) := by
  obtain ⟨X_inf, hlim, hper, hpl⟩ :=
    exists_affineSubspace_tendsto_of_basepoint_nondeg_gradient
      (by omega : 1 ≤ 3) (by omega : 3 ≤ d + 1) hκ hX
      ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
      fun _ hi ↦ snoc_base3_mem_reducedSimplicesThree hN hi
  refine ⟨X_inf, hlim, hper, fun hnc ↦ hpl ?_⟩
  have hindep : AffineIndependent ℝ (fun a : Fin ((3 - 1) + 1) ↦
      X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) := by
    rw [show (fun a : Fin ((3 - 1) + 1) ↦ X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] :
        Fin 3 → Fin N) (finCongr (Nat.sub_add_cancel (by omega)) a))) =
        ![X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩, X_inf ⟨2, by omega⟩] from by
      ext a c; fin_cases a <;> rfl]
    exact affineIndependent_iff_not_collinear_set.mpr hnc
  exact ((Affine.simplexVol_pos_iff _).mpr hindep).ne'

/-- For `2 ≤ d`, `4 ≤ N`, and `0 < κ`, every fiber-weighted reduced flow solution on
`reducedSimplicesThree N` converges to `X_inf` in which every `j ∈ reducedSimplicesThree N` is
coplanar, and whenever `X_inf 0, X_inf 1, X_inf 2` are not collinear all limit points lie in a
common plane `P ∈ affineSubspaces d 2`. -/
theorem exists_affineSubspace_tendsto_of_reducedSimplicesThree_weighted {d N : ℕ}
    (hd : 2 ≤ d) (hN : 4 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution 3 κ (reducedSimplicesThree N) X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ reducedSimplicesThree N, ∃ P ∈ affineSubspaces d 2, ∀ a : Fin 4, X_inf (k a) ∈ P) ∧
      (¬ Collinear ℝ ({X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩, X_inf ⟨2, by omega⟩} :
          Set (EuclideanSpace ℝ (Fin d))) →
        ∃ P ∈ affineSubspaces d 2, ∀ i : Fin N, X_inf i ∈ P) := by
  obtain ⟨X_inf, hlim, hper, hpl⟩ :=
    exists_affineSubspace_tendsto_of_basepoint_nondeg_weighted
      (by omega : 1 ≤ 3) (by omega : 3 ≤ d + 1) hκ
      (reducedSimplicesThree_isPermSymmetric N)
      (simplicialFiber_reducedSimplicesThree_nonempty hN) hX
      ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
      fun _ hi ↦ snoc_base3_mem_reducedSimplicesThree hN hi
  refine ⟨X_inf, hlim, hper, fun hnc ↦ hpl ?_⟩
  have hindep : AffineIndependent ℝ (fun a : Fin ((3 - 1) + 1) ↦
      X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin N)
        (finCongr (Nat.sub_add_cancel (by omega)) a))) := by
    rw [show (fun a : Fin ((3 - 1) + 1) ↦ X_inf ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] :
        Fin 3 → Fin N) (finCongr (Nat.sub_add_cancel (by omega)) a))) =
        ![X_inf ⟨0, by omega⟩, X_inf ⟨1, by omega⟩, X_inf ⟨2, by omega⟩] from by
      ext a c; fin_cases a <;> rfl]
    exact affineIndependent_iff_not_collinear_set.mpr hnc
  exact ((Affine.simplexVol_pos_iff _).mpr hindep).ne'

end ReducedSimplexExamples

/-! ### 2. Joint non-vacuity witnesses and counterexamples -/

section NonVacuityWitnesses

private lemma simplexVol_two_sq_zero_e0_e1 :
    Affine.simplexVol ![(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1] ^ 2 = 1 / 4 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have he1 : ‖e₁‖ = 1 := by simp [e₁]
  have hinner : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have h01 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 = 1 := by simp [he0]
  have h12 : ‖e₀ - e₁‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, he0, he1, hinner]
    norm_num
  have h20 : ‖e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by simp [he1]
  rw [simplexVol_two_sq_heron]
  dsimp [Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(1 / 16 : ℝ) * (-2 * ‖0 - e₀‖ ^ 2 * ‖e₀ - e₁‖ ^ 2 -
      2 * ‖e₀ - e₁‖ ^ 2 * ‖e₁ - 0‖ ^ 2 - 2 * ‖e₁ - 0‖ ^ 2 * ‖0 - e₀‖ ^ 2 +
      ‖0 - e₀‖ ^ 4 + ‖e₀ - e₁‖ ^ 4 + ‖e₁ - 0‖ ^ 4) = 1 / 4
  rw [show ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 4 =
      (‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2) ^ 2 from by ring,
    show ‖e₀ - e₁‖ ^ 4 = (‖e₀ - e₁‖ ^ 2) ^ 2 from by ring,
    show ‖e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4 =
      (‖e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2 from by ring, h01, h12, h20]
  norm_num

private lemma not_collinear_zero_e0_e1 :
    ¬ Collinear ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpos : 0 < Affine.simplexVol ![(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1] := by
    have hne : Affine.simplexVol ![(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] ≠ 0 := by
      intro hz
      have hsq := simplexVol_two_sq_zero_e0_e1
      rw [hz, zero_pow two_ne_zero] at hsq
      norm_num at hsq
    exact lt_of_le_of_ne (Affine.simplexVol_nonneg _) hne.symm
  exact affineIndependent_iff_not_collinear_set.mp ((Affine.simplexVol_pos_iff _).mp hpos)

private lemma simplicialFiber_reducedSimplicesTwo_four_two :
    simplicialFiber (reducedSimplicesTwo 4) (2 : Fin 4) = {![0, 1], ![1, 0]} := by
  ext j
  rw [mem_simplicialFiber_iff, Finset.mem_insert, Finset.mem_singleton, reducedSimplicesTwo_def,
    dite_eq_left (by omega : 2 ≤ 4), mem_basepointClosureSimplices_iff]
  constructor
  · rintro ⟨b, hb, i, _, hk⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [mem_orbitFinset_iff] at hk
    obtain ⟨σ, hσ⟩ := hk
    have h2 : (Fin.snoc (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin 4) i : Fin 3 → Fin 4)
        (σ (Fin.last 2)) = (2 : Fin 4) := by
      simpa only [Function.comp_apply, Fin.snoc_last] using congrFun hσ (Fin.last 2)
    have hlast : σ (Fin.last 2) = Fin.last 2 := by
      rcases Fin.eq_castSucc_or_eq_last (σ (Fin.last 2)) with ⟨a, ha⟩ | ha
      · rw [ha, Fin.snoc_castSucc] at h2
        fin_cases a <;> simp at h2
      · exact ha
    have hi2 : i = 2 := by
      rw [hlast, Fin.snoc_last] at h2
      exact h2
    subst hi2
    have h0_ne : σ 0 ≠ Fin.last 2 := fun h ↦ by
      have := σ.injective (h.trans hlast.symm)
      simp at this
    have h1_ne : σ 1 ≠ Fin.last 2 := fun h ↦ by
      have := σ.injective (h.trans hlast.symm)
      simp at this
    rcases Fin.eq_castSucc_or_eq_last (σ 0) with ⟨a0, ha0⟩ | h0'
    · rcases Fin.eq_castSucc_or_eq_last (σ 1) with ⟨a1, ha1⟩ | h1'
      · have h01 : a0 ≠ a1 := fun h ↦ by
          have := σ.injective (ha0.trans ((congrArg Fin.castSucc h).trans ha1.symm))
          simp at this
        have hj0 : j 0 = (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin 4) a0 := by
          have h0 := (congrFun hσ 0).symm
          rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc] at h0
          rw [h0, Function.comp_apply, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, ha0,
            Fin.snoc_castSucc]
        have hj1 : j 1 = (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin 4) a1 := by
          have h1 := (congrFun hσ 1).symm
          rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc] at h1
          rw [h1, Function.comp_apply, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, ha1,
            Fin.snoc_castSucc]
        fin_cases a0 <;> fin_cases a1
        · exact absurd rfl h01
        · left; ext x; fin_cases x <;> simp [hj0, hj1]
        · right; ext x; fin_cases x <;> simp [hj0, hj1]
        · exact absurd rfl h01
      · exact False.elim (h1_ne h1')
    · exact False.elim (h0_ne h0')
  · rintro (rfl | rfl)
    · refine ⟨![0, 1], Finset.mem_singleton_self _, 2, ?_, mem_orbitFinset_iff.mpr ⟨1, by
        ext a; fin_cases a <;> rfl⟩⟩
      rintro ⟨a, ha⟩; fin_cases a <;> simp at ha
    · refine ⟨![0, 1], Finset.mem_singleton_self _, 2, ?_,
        mem_orbitFinset_iff.mpr ⟨Equiv.swap 0 1, by ext a; fin_cases a <;> rfl⟩⟩
      rintro ⟨a, ha⟩; fin_cases a <;> simp at ha

private lemma exists_open_ball_trapped_reducedGradientFlow {n d N : ℕ}
    {κ : ℝ} (hκ : 0 ≤ κ) {S : Finset (Fin (n + 1) → Fin N)}
    {X_star : Config d N} (hzero : reducedPotential n κ S X_star = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X : ℝ → Config d N},
      IsReducedGradientFlowSolution n κ S X →
      X 0 ∈ Metric.ball X_star δ →
      ∀ t ≥ 0, X t ∈ Metric.ball X_star ε := by
  let e := configEquivEuclidean d N
  let P := reducedPotentialPoly n κ d N S
  have hfun : reducedPotential n κ S (d := d) (N := N) =
      fun Y : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e Y)) P :=
    funext (reducedPotential_eq_eval_poly n κ S)
  obtain ⟨δ, hδ_pos, htrap⟩ :=
    EuclideanSpace.exists_open_ball_trapped_of_mvPolynomial_isometry_gradientFlow_localMin
      e P (x₀ := X_star) zero_lt_one
      (fun Y _ ↦ by
        rw [← reducedPotential_eq_eval_poly n κ S, ← reducedPotential_eq_eval_poly n κ S, hzero]
        exact reducedPotential_nonneg n hκ S Y)
      hε
  refine ⟨δ, hδ_pos, fun {X} hX hX0 t ht ↦ htrap hX.1 (fun s hs ↦ ?_) hX0 t ht⟩
  rw [← hfun]
  exact hX.2 s hs

private lemma exists_open_ball_trapped_reducedWeightedFlow {n d N : ℕ}
    {κ : ℝ} (hκ : 0 ≤ κ) {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X_star : Config d N} (hzero : reducedPotential n κ S X_star = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X : ℝ → Config d N},
      IsReducedWeightedFlowSolution n κ S X →
      X 0 ∈ Metric.ball X_star δ →
      ∀ t ≥ 0, X t ∈ Metric.ball X_star ε := by
  let W : Config d N ≃L[ℝ] Config d N := reducedWeightEquiv S hcov
  let e := configEquivEuclidean d N
  let P := scaledReducedPotentialPoly n κ d N S
  have hfun : scaledReducedPotential n κ S hcov (d := d) =
      fun Z : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e Z)) P :=
    funext (scaledReducedPotential_eq_eval_poly n κ S hcov)
  have hzero_sc : scaledReducedPotential n κ S hcov (W X_star) = 0 := by
    rw [scaledReducedPotential_def, W.symm_apply_apply, hzero, mul_zero]
  obtain ⟨εY, hεY_pos, hεY_sub⟩ :=
    Metric.continuousAt_iff.mp (W.symm.continuous.continuousAt (x := W X_star)) ε hε
  obtain ⟨δY, hδY_pos, htrapY⟩ :=
    EuclideanSpace.exists_open_ball_trapped_of_mvPolynomial_isometry_gradientFlow_localMin
      e P (x₀ := W X_star) zero_lt_one
      (fun Z _ ↦ by
        rw [← scaledReducedPotential_eq_eval_poly n κ S hcov,
          ← scaledReducedPotential_eq_eval_poly n κ S hcov, hzero_sc]
        exact scaledReducedPotential_nonneg n hκ S hcov Z)
      hεY_pos
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.continuousAt_iff.mp (W.continuous.continuousAt (x := X_star)) δY hδY_pos
  refine ⟨δ, hδ_pos, fun {X} hX hX0 t ht ↦ ?_⟩
  let Y : ℝ → Config d N := fun s ↦ W (X s)
  have hY_cont : ContinuousOn Y (Set.Ici 0) := W.continuous.comp_continuousOn hX.1
  have hY_deriv : ∀ s ∈ Set.Ioi 0,
      HasDerivAt Y (-∇ (fun Z : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e Z)) P) (Y s)) s :=
    fun s hs ↦ by
      rw [← hfun, show -∇ (scaledReducedPotential n κ S hcov) (Y s) =
          W (-reducedWeightedField n κ S (X s)) from by
        dsimp [Y]; rw [map_neg, gradient_scaledReducedPotential κ hS hcov (X s)]]
      exact (W : Config d N →L[ℝ] Config d N).hasFDerivAt.comp_hasDerivAt s (hX.2 s hs)
  have hYt : Y t ∈ Metric.ball (W X_star) εY :=
    htrapY hY_cont hY_deriv (Metric.mem_ball.2 (hδ_sub (Metric.mem_ball.1 hX0))) t ht
  have hXt := hεY_sub (Metric.mem_ball.1 hYt)
  simpa only [Y, W.symm_apply_apply, Metric.mem_ball] using hXt

/-- Joint non-vacuity witness on the non-collinear initial configuration
`X₀ = ![0, e₀, e₁, e₀ + e₁]` in `ℝ²` (`κ = 1`, `n = 2`, `N = 4`), verifying strictly positive
initial full and reduced potentials alongside global existence and asymptotic collapse into
`1`-dimensional affine subspaces. -/
theorem simplexFlow_and_reducedFlow_nonvacuity_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X₀ : Config 2 4 := WithLp.toLp 2 ![0, e₀, e₁, e₀ + e₁]
    0 < simplexPotential 2 1 X₀ ∧
    0 < reducedPotential 2 1 (reducedSimplicesTwo 4) X₀ ∧
    (∃ X : ℝ → Config 2 4, X 0 = X₀ ∧ IsSimplexFlowSolution 2 1 X ∧
      ∃ X_inf : Config 2 4, ∃ P ∈ affineSubspaces 2 1,
        Tendsto X atTop (𝓝 X_inf) ∧ ∀ i : Fin 4, X_inf i ∈ P) ∧
    (∃ Y : ℝ → Config 2 4, Y 0 = X₀ ∧ IsReducedWeightedFlowSolution 2 1 (reducedSimplicesTwo 4) Y ∧
      ∃ Y_inf : Config 2 4, Tendsto Y atTop (𝓝 Y_inf) ∧
        ∀ j ∈ reducedSimplicesTwo 4, ∃ P ∈ affineSubspaces 2 1, ∀ k : Fin 3, Y_inf (j k) ∈ P) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X₀ : Config 2 4 := WithLp.toLp 2 ![0, e₀, e₁, e₀ + e₁]
  have hvol_pos : 0 < Affine.simplexVol (fun k : Fin 3 ↦ X₀ (![0, 1, 2] k)) ^ 2 := by
    have hcomp : (fun k : Fin 3 ↦ X₀ (![0, 1, 2] k)) = ![0, e₀, e₁] := by
      ext k c; fin_cases k <;> rfl
    rw [hcomp, simplexVol_two_sq_zero_e0_e1]
    norm_num
  have hs_pos : 0 < simplexPotential 2 1 X₀ := by
    rw [simplexPotential_def]
    refine mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨![0, 1, 2], Finset.mem_univ _, hvol_pos⟩
  have hr_pos : 0 < reducedPotential 2 1 (reducedSimplicesTwo 4) X₀ := by
    rw [reducedPotential_def]
    have hcard : 0 < ((reducedSimplicesTwo 4).card : ℝ) := by
      rw [card_reducedSimplicesTwo (by decide)]
      norm_num
    refine mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨![0, 1, 2], mem_reducedSimplicesTwo_ofNat (by decide), hvol_pos⟩
  obtain ⟨X, hX0, hX_sol, _⟩ := exists_unique_isSimplexFlowSolution (n := 2) (κ := 1) zero_le_one X₀
  obtain ⟨X_inf, hlimX, P, hP, hmemX⟩ :=
    exists_affineSubspace_tendsto_of_isSimplexFlowSolution
      (by decide) (by decide) zero_lt_one hX_sol
  obtain ⟨Y, hY0, hY_sol, _⟩ := exists_unique_isReducedWeightedFlowSolution (n := 2) (κ := 1)
    zero_le_one (reducedSimplicesTwo_isPermSymmetric 4)
    (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) X₀
  obtain ⟨Y_inf, hlimY, hmemY⟩ :=
    exists_affineSubspace_tendsto_of_isReducedWeightedFlowSolution (by decide) (by decide)
      zero_lt_one (reducedSimplicesTwo_isPermSymmetric 4)
      (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) hY_sol
  exact ⟨hs_pos, hr_pos, ⟨X, hX0, hX_sol, X_inf, P, hP, hlimX, hmemX⟩,
    ⟨Y, hY0, hY_sol, Y_inf, hlimY, hmemY⟩⟩

/-- Non-equilibrium joint non-vacuity witness for global collinear alignment on
`reducedSimplicesTwo 4` in `ℝ²` (`κ = 1`): there exists an initial configuration `X₀` with strictly
positive reduced potential (`0 < reducedPotential 2 1 (reducedSimplicesTwo 4) X₀`) whose reduced
gradient-flow and fiber-weighted-flow trajectories converge to limits `X_inf`, `Y_inf` satisfying
`X_inf 0 ≠ X_inf 1` and `Y_inf 0 ≠ Y_inf 1` and hence lying on `1`-dimensional affine subspaces. -/
theorem reducedSimplicesTwo_collinear_nonvacuity_witness :
    ∃ X₀ : Config 2 4,
      0 < reducedPotential 2 1 (reducedSimplicesTwo 4) X₀ ∧
      (∃ X : ℝ → Config 2 4, X 0 = X₀ ∧
        IsReducedGradientFlowSolution 2 1 (reducedSimplicesTwo 4) X ∧
        ∃ X_inf : Config 2 4, Tendsto X atTop (𝓝 X_inf) ∧ X_inf 0 ≠ X_inf 1 ∧
          ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, X_inf i ∈ P) ∧
      (∃ Y : ℝ → Config 2 4, Y 0 = X₀ ∧
        IsReducedWeightedFlowSolution 2 1 (reducedSimplicesTwo 4) Y ∧
        ∃ Y_inf : Config 2 4, Tendsto Y atTop (𝓝 Y_inf) ∧ Y_inf 0 ≠ Y_inf 1 ∧
          ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, Y_inf i ∈ P) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X_col : Config 2 4 := WithLp.toLp 2 ![0, e₀, 0, 0]
  have hzero_col : reducedPotential 2 1 (reducedSimplicesTwo 4) X_col = 0 := by
    rw [reducedPotential_def]
    suffices hsum : ∑ j ∈ reducedSimplicesTwo 4,
        Affine.simplexVol (fun k : Fin 3 ↦ X_col (j k)) ^ 2 = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ sq_eq_zero_iff.mpr ?_
    refine Affine.simplexVol_of_not_affineIndependent fun hind ↦ ?_
    have hcard := hind.finrank_vectorSpan (Fintype.card_fin 3)
    have hsub : vectorSpan ℝ (Set.range fun k : Fin 3 ↦ X_col (j k)) ≤ Submodule.span ℝ {e₀} := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨kx, rfl⟩, _, ⟨ky, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      refine Submodule.sub_mem _ ?_ ?_
      · have hmem : ∀ i : Fin 4, X_col i ∈ Submodule.span ℝ {e₀} := fun i ↦ by
          fin_cases i
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span (Set.mem_singleton e₀)
          · exact Submodule.zero_mem _
          · exact Submodule.zero_mem _
        exact hmem (j kx)
      · have hmem : ∀ i : Fin 4, X_col i ∈ Submodule.span ℝ {e₀} := fun i ↦ by
          fin_cases i
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span (Set.mem_singleton e₀)
          · exact Submodule.zero_mem _
          · exact Submodule.zero_mem _
        exact hmem (j ky)
    have he0_ne : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e₀] at h0
    have hle := Submodule.finrank_mono hsub
    rw [hcard, finrank_span_singleton he0_ne] at hle
    omega
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := exists_open_ball_trapped_reducedGradientFlow
    (n := 2) (d := 2) (N := 4) (S := reducedSimplicesTwo 4) zero_le_one hzero_col
    (ε := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, htrap₂⟩ := exists_open_ball_trapped_reducedWeightedFlow
    (n := 2) (d := 2) (N := 4) (S := reducedSimplicesTwo 4) zero_le_one
    (reducedSimplicesTwo_isPermSymmetric 4)
    (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) hzero_col
    (ε := 1 / 4) (by norm_num)
  let η : ℝ := min (min δ₁ δ₂) 1 / 2
  have hη_pos : 0 < η := by positivity
  have hmin_pos : 0 < min (min δ₁ δ₂) 1 := by positivity
  let X₀ : Config 2 4 := WithLp.toLp 2 ![0, e₀, η • e₁, 0]
  have hdist_X₀ : dist X₀ X_col = η := by
    have hsub : X₀ - X_col = WithLp.toLp 2 ![0, 0, η • e₁, 0] := by
      ext i c; fin_cases i <;> simp [X₀, X_col]
    rw [dist_eq_norm, hsub, PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin 4, ‖(WithLp.toLp 2 ![0, 0, η • e₁, 0] : Config 2 4) i‖ ^ 2) = η ^ 2 := by
      rw [Fin.sum_univ_four]
      have he1 : ‖e₁‖ = 1 := by simp [e₁]
      simp [norm_smul, he1, Real.norm_of_nonneg hη_pos.le]
    rw [hsum, Real.sqrt_sq hη_pos.le]
  have hX₀_ball₁ : X₀ ∈ Metric.ball X_col δ₁ := by
    rw [Metric.mem_ball, hdist_X₀]
    exact (half_lt_self hmin_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hX₀_ball₂ : X₀ ∈ Metric.ball X_col δ₂ := by
    rw [Metric.mem_ball, hdist_X₀]
    exact (half_lt_self hmin_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hpot_pos : 0 < reducedPotential 2 1 (reducedSimplicesTwo 4) X₀ := by
    have hvol_pos : 0 < Affine.simplexVol (fun k : Fin 3 ↦ X₀ (![0, 1, 2] k)) ^ 2 := by
      have hcomp : (fun k : Fin 3 ↦ X₀ (![0, 1, 2] k)) = ![0, e₀, η • e₁] := by
        ext k c; fin_cases k <;> rfl
      rw [hcomp]
      have he0 : ‖e₀‖ = 1 := by simp [e₀]
      have he1 : ‖e₁‖ = 1 := by simp [e₁]
      have hinner : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
      have h01 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 = 1 := by simp [he0]
      have h20 : ‖η • e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = η ^ 2 := by
        simp [norm_smul, he1]
      have h12 : ‖e₀ - η • e₁‖ ^ 2 = 1 + η ^ 2 := by
        rw [norm_sub_sq_real, he0, inner_smul_right, hinner, norm_smul, he1,
          Real.norm_of_nonneg hη_pos.le]
        ring
      rw [simplexVol_two_sq_heron]
      dsimp [Matrix.cons_val_zero, Matrix.cons_val_one]
      change -(1 / 16 : ℝ) * (-2 * ‖0 - e₀‖ ^ 2 * ‖e₀ - η • e₁‖ ^ 2 -
          2 * ‖e₀ - η • e₁‖ ^ 2 * ‖η • e₁ - 0‖ ^ 2 -
          2 * ‖η • e₁ - 0‖ ^ 2 * ‖0 - e₀‖ ^ 2 +
          ‖0 - e₀‖ ^ 4 + ‖e₀ - η • e₁‖ ^ 4 + ‖η • e₁ - 0‖ ^ 4) > 0
      have hval : -(1 / 16 : ℝ) * (-2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 *
            ‖e₀ - η • e₁‖ ^ 2 -
          2 * ‖e₀ - η • e₁‖ ^ 2 * ‖η • e₁ - 0‖ ^ 2 -
          2 * ‖η • e₁ - 0‖ ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 +
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 4 + ‖e₀ - η • e₁‖ ^ 4 +
          ‖η • e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) = η ^ 2 / 4 := by
        rw [show ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 4 =
            (‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2) ^ 2 from by ring,
          show ‖e₀ - η • e₁‖ ^ 4 = (‖e₀ - η • e₁‖ ^ 2) ^ 2 from by ring,
          show ‖η • e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4 =
            (‖η • e₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2 from by ring,
          h01, h12, h20]
        ring
      rw [hval]
      positivity
    rw [reducedPotential_def]
    have hcard : 0 < ((reducedSimplicesTwo 4).card : ℝ) := by
      rw [card_reducedSimplicesTwo (by decide)]
      norm_num
    exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨![0, 1, 2], mem_reducedSimplicesTwo_ofNat (by decide), hvol_pos⟩)
  have hne_of_closedBall : ∀ Z : Config 2 4, Z ∈ Metric.closedBall X_col (1 / 4) → Z 0 ≠ Z 1 := by
    intro Z hZ heq
    have h0 : ‖Z 0 - X_col 0‖ ≤ dist Z X_col := norm_le_pi_norm (Z - X_col) 0 |> fun _ ↦ by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (Z - X_col) 0
    have h1 : ‖Z 1 - X_col 1‖ ≤ dist Z X_col := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (Z - X_col) 1
    have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
    have htri : ‖e₀‖ ≤ ‖Z 0 - 0‖ + ‖Z 1 - e₀‖ := by
      have : e₀ = (Z 0 - 0) - (Z 1 - e₀) := by rw [heq]; abel
      calc ‖e₀‖ = ‖(Z 0 - 0) - (Z 1 - e₀)‖ := congrArg norm this
        _ ≤ ‖Z 0 - 0‖ + ‖Z 1 - e₀‖ := norm_sub_le _ _
    have hZ_le : dist Z X_col ≤ 1 / 4 := Metric.mem_closedBall.mp hZ
    have h0' : ‖Z 0 - 0‖ ≤ 1 / 4 := by simpa [X_col] using h0.trans hZ_le
    have h1' : ‖Z 1 - e₀‖ ≤ 1 / 4 := by simpa [X_col] using h1.trans hZ_le
    linarith
  obtain ⟨X, hX0, hX_sol, _⟩ := exists_unique_isReducedGradientFlowSolution
    (n := 2) (κ := 1) (S := reducedSimplicesTwo 4) zero_le_one X₀
  obtain ⟨X_inf, hlimX, _, hcolX⟩ := exists_affineSubspace_tendsto_of_reducedSimplicesTwo_gradient
    (by decide : 1 ≤ 2) (by decide : 3 ≤ 4) zero_lt_one hX_sol
  have hX_closed : X_inf ∈ Metric.closedBall X_col (1 / 4) := by
    refine isClosed_closedBall.mem_of_tendsto hlimX ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Metric.ball_subset_closedBall (htrap₁ hX_sol (hX0.symm ▸ hX₀_ball₁) t ht)
  have hX_ne : X_inf 0 ≠ X_inf 1 := hne_of_closedBall X_inf hX_closed
  obtain ⟨Y, hY0, hY_sol, _⟩ := exists_unique_isReducedWeightedFlowSolution
    (n := 2) (κ := 1) (S := reducedSimplicesTwo 4) zero_le_one
    (reducedSimplicesTwo_isPermSymmetric 4)
    (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) X₀
  obtain ⟨Y_inf, hlimY, _, hcolY⟩ := exists_affineSubspace_tendsto_of_reducedSimplicesTwo_weighted
    (by decide : 1 ≤ 2) (by decide : 3 ≤ 4) zero_lt_one hY_sol
  have hY_closed : Y_inf ∈ Metric.closedBall X_col (1 / 4) := by
    refine isClosed_closedBall.mem_of_tendsto hlimY ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Metric.ball_subset_closedBall (htrap₂ hY_sol (hY0.symm ▸ hX₀_ball₂) t ht)
  have hY_ne : Y_inf 0 ≠ Y_inf 1 := hne_of_closedBall Y_inf hY_closed
  exact ⟨X₀, hpot_pos,
    ⟨X, hX0, hX_sol, X_inf, hlimX, hX_ne, hcolX hX_ne⟩,
    ⟨Y, hY0, hY_sol, Y_inf, hlimY, hY_ne, hcolY hY_ne⟩⟩

/-- On `S = reducedSimplicesTwo 4`, the fiber-weighted vector field `reducedWeightedField` (carrying
per-particle denominator `2 * |S_i|`) does not equal `∇ (reducedPotential)` (carrying uniform
denominator `2 * |S|`). -/
theorem reducedWeightedField_ne_gradient_reducedPotential_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X : Config 2 4 := WithLp.toLp 2 ![0, e₀, e₁, 0]
    reducedWeightedField 2 1 (reducedSimplicesTwo 4) X ≠
      ∇ (reducedPotential 2 1 (reducedSimplicesTwo 4)) X := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X : Config 2 4 := WithLp.toLp 2 ![0, e₀, e₁, 0]
  let S := reducedSimplicesTwo 4
  have hS_ne : S.Nonempty := ⟨![0, 1, 2], mem_reducedSimplicesTwo_ofNat (by decide)⟩
  have hfi2 : (simplicialFiber S 2).Nonempty := ⟨![0, 1], by
    rw [simplicialFiber_reducedSimplicesTwo_four_two]; exact Finset.mem_insert_self _ _⟩
  have hScard : S.card = 12 := by simpa [S] using card_reducedSimplicesTwo (N := 4) (by decide)
  have hFcard : (simplicialFiber S 2).card = 2 := by
    rw [simplicialFiber_reducedSimplicesTwo_four_two, Finset.card_pair]
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hterm_inner : ∀ j ∈ simplicialFiber S (2 : Fin 4),
      ⟪∇ (fun y ↦ Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) e₁, e₁⟫ =
        (1 / 2 : ℝ) := by
    intro j hj
    rw [simplicialFiber_reducedSimplicesTwo_four_two, Finset.mem_insert,
      Finset.mem_singleton] at hj
    have hvol : Affine.simplexVol (fun a : Fin 2 ↦ X (j a)) = 1 := by
      rw [Affine.simplexVol_one]
      rcases hj with rfl | rfl <;> simp [X, e₀]
    have hspan_sub : affineSpan ℝ (Set.range fun a : Fin 2 ↦ X (j a)) ≤
        AffineSubspace.mk' 0 (Submodule.span ℝ {e₀}) := by
      refine affineSpan_le.mpr fun _ ⟨a, ha⟩ ↦ ?_
      subst ha
      refine SetLike.mem_coe.mpr (AffineSubspace.mem_mk'.mpr ?_)
      rw [vsub_eq_sub, sub_zero]
      rcases hj with rfl | rfl <;> fin_cases a <;>
        first | exact Submodule.zero_mem _ | exact Submodule.subset_span (Set.mem_singleton e₀)
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.orthProj
      (affineSpan ℝ (Set.range fun a : Fin 2 ↦ X (j a)))
      ⟨X (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ e₁
    have hp_mem : p ∈ Submodule.span ℝ {e₀} := by
      have hp_aff : p ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {e₀}) :=
        hspan_sub (SetLike.coe_mem _)
      simpa [AffineSubspace.mem_mk'] using hp_aff
    have hp_orth : ⟪p, e₁⟫ = 0 := by
      rw [Submodule.mem_span_singleton] at hp_mem
      obtain ⟨c, hc⟩ := hp_mem
      rw [← hc]
      simp [e₀, e₁, EuclideanSpace.inner_single_right]
    rw [(Affine.hasGradientAt_simplexVol_snoc_sq (fun a ↦ X (j a)) e₁).gradient, hvol, one_pow,
      mul_one, real_inner_smul_left, inner_sub_left, show ⟪e₁, e₁⟫ = 1 by simp [e₁], hp_orth]
    norm_num
  have hgrad_ne : ∇ (reducedPotential 2 1 S) X 2 ≠ 0 := by
    intro hz
    have hinn : ⟪∇ (reducedPotential 2 1 S) X 2, e₁⟫ = 0 := by rw [hz, inner_zero_left]
    rw [gradient_reducedPotential_apply 1 (reducedSimplicesTwo_isPermSymmetric 4) X 2,
      show X 2 = e₁ from rfl, real_inner_smul_left, sum_inner,
      Finset.sum_congr rfl hterm_inner, Finset.sum_const, nsmul_eq_mul, hScard, hFcard] at hinn
    norm_num at hinn
  intro heq
  have heq2 := congrArg (fun Z : Config 2 4 ↦ Z 2) heq
  rw [reducedWeightedField_apply_eq_gradient_div
      (reducedSimplicesTwo_isPermSymmetric 4) hS_ne hfi2 X,
    hScard, hFcard, show ((12 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 6 by norm_num] at heq2
  exact hgrad_ne (by
    have h5 : (5 : ℝ) • ∇ (reducedPotential 2 1 S) X 2 = 0 := by
      rw [show (5 : ℝ) = 6 - 1 by norm_num, sub_smul, one_smul, heq2, sub_self]
    exact (smul_eq_zero.mp h5).resolve_left (by norm_num))

/-- Stationary collapsed-basepoint equilibrium on `reducedSimplicesTwo 4`: for
`X₀ = ![0, 0, e₀, e₁]`, the constant trajectory solves both the reduced gradient flow and the
fiber-weighted flow, yet `{X₀ 0, X₀ 1, X₀ 2, X₀ 3}` does not lie in any `1`-dimensional affine
subspace. -/
theorem stationary_noncollinear_counterexample_reducedSimplicesTwo (κ : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X₀ : Config 2 4 := WithLp.toLp 2 ![0, 0, e₀, e₁]
    IsReducedGradientFlowSolution 2 κ (reducedSimplicesTwo 4) (fun _ ↦ X₀) ∧
    IsReducedWeightedFlowSolution 2 κ (reducedSimplicesTwo 4) (fun _ ↦ X₀) ∧
    ¬ ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, X₀ i ∈ P := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X₀ : Config 2 4 := WithLp.toLp 2 ![0, 0, e₀, e₁]
  let S := reducedSimplicesTwo 4
  have hterm0 : ∀ (i : Fin 4) (j : Fin 2 → Fin 4), j ∈ simplicialFiber S i →
      ∇ (fun y ↦ Affine.simplexVol (Fin.snoc (fun a ↦ X₀ (j a)) y) ^ 2) (X₀ i) = 0 := by
    intro i j hj
    rw [mem_simplicialFiber_iff, show S = reducedSimplicesTwo 4 from rfl,
      reducedSimplicesTwo_def, dite_eq_left (by omega : 2 ≤ 4),
      mem_basepointClosureSimplices_iff] at hj
    obtain ⟨b, hb, ℓ, _, hk⟩ := hj
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [mem_orbitFinset_iff] at hk
    obtain ⟨σ, hσ⟩ := hk
    have h0_in : (0 : Fin 4) ∈ Set.range (Fin.snoc j i) := by
      refine ⟨σ⁻¹ 0, ?_⟩
      simpa using (congrFun hσ (σ⁻¹ 0)).symm
    have h1_in : (1 : Fin 4) ∈ Set.range (Fin.snoc j i) := by
      refine ⟨σ⁻¹ 1, ?_⟩
      simpa using (congrFun hσ (σ⁻¹ 1)).symm
    rw [(Affine.hasGradientAt_simplexVol_snoc_sq (fun a ↦ X₀ (j a)) (X₀ i)).gradient]
    fin_cases i
    · obtain ⟨u, hu⟩ := h1_in
      rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl
      · have hja : j a = 1 := by simpa only [Fin.snoc_castSucc] using hu
        have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
            affineSpan ℝ (Set.range fun k : Fin 2 ↦ X₀ (j k)) :=
          subset_affineSpan ℝ _ ⟨a, by dsimp only; rw [hja]; rfl⟩
        have hproj : (EuclideanGeometry.orthProj
            (affineSpan ℝ (Set.range fun k : Fin 2 ↦ X₀ (j k)))
            ⟨X₀ (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ 0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
          (EuclideanGeometry.orthProj_eq_self_iff _ _).mpr hzero_mem
        change _ • (X₀ 0 - (EuclideanGeometry.orthProj _ _ (X₀ 0) :
          EuclideanSpace ℝ (Fin 2))) = 0
        rw [show X₀ 0 = 0 from rfl, hproj, sub_self, smul_zero]
      · simp only [Fin.snoc_last] at hu
        exact absurd hu (by decide)
    · obtain ⟨u, hu⟩ := h0_in
      rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl
      · have hja : j a = 0 := by simpa only [Fin.snoc_castSucc] using hu
        have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
            affineSpan ℝ (Set.range fun k : Fin 2 ↦ X₀ (j k)) :=
          subset_affineSpan ℝ _ ⟨a, by dsimp only; rw [hja]; rfl⟩
        have hproj : (EuclideanGeometry.orthProj
            (affineSpan ℝ (Set.range fun k : Fin 2 ↦ X₀ (j k)))
            ⟨X₀ (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ 0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
          (EuclideanGeometry.orthProj_eq_self_iff _ _).mpr hzero_mem
        change _ • (X₀ 1 - (EuclideanGeometry.orthProj _ _ (X₀ 1) :
          EuclideanSpace ℝ (Fin 2))) = 0
        rw [show X₀ 1 = 0 from rfl, hproj, sub_self, smul_zero]
      · simp only [Fin.snoc_last] at hu
        exact absurd hu (by decide)
    · obtain ⟨u0, hu0⟩ := h0_in
      obtain ⟨u1, hu1⟩ := h1_in
      rcases Fin.eq_castSucc_or_eq_last u0 with ⟨a0, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last u1 with ⟨a1, rfl⟩ | rfl
        · have h01 : X₀ (j 0) = X₀ (j 1) := by
            have ha0 : j a0 = 0 := by simpa only [Fin.snoc_castSucc] using hu0
            have ha1 : j a1 = 1 := by simpa only [Fin.snoc_castSucc] using hu1
            fin_cases a0 <;> fin_cases a1 <;> simp_all [X₀]
          rw [show Affine.simplexVol (fun a : Fin 2 ↦ X₀ (j a)) = 0 from by
            rw [Affine.simplexVol_one, dist_eq_zero.mpr h01]]
          simp
        · simp only [Fin.snoc_last] at hu1
          exact absurd hu1 (by decide)
      · simp only [Fin.snoc_last] at hu0
        exact absurd hu0 (by decide)
    · obtain ⟨u0, hu0⟩ := h0_in
      obtain ⟨u1, hu1⟩ := h1_in
      rcases Fin.eq_castSucc_or_eq_last u0 with ⟨a0, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last u1 with ⟨a1, rfl⟩ | rfl
        · have h01 : X₀ (j 0) = X₀ (j 1) := by
            have ha0 : j a0 = 0 := by simpa only [Fin.snoc_castSucc] using hu0
            have ha1 : j a1 = 1 := by simpa only [Fin.snoc_castSucc] using hu1
            fin_cases a0 <;> fin_cases a1 <;> simp_all [X₀]
          rw [show Affine.simplexVol (fun a : Fin 2 ↦ X₀ (j a)) = 0 from by
            rw [Affine.simplexVol_one, dist_eq_zero.mpr h01]]
          simp
        · simp only [Fin.snoc_last] at hu1
          exact absurd hu1 (by decide)
      · simp only [Fin.snoc_last] at hu0
        exact absurd hu0 (by decide)
  have hgrad0 : ∇ (reducedPotential 2 κ S) X₀ = 0 := by
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.zero_apply, gradient_reducedPotential_apply κ (reducedSimplicesTwo_isPermSymmetric 4),
      Finset.sum_eq_zero (hterm0 i), smul_zero]
  have hfield0 : reducedWeightedField 2 κ S X₀ = 0 := by
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.zero_apply, reducedWeightedField_apply, Finset.sum_eq_zero (hterm0 i), smul_zero]
  refine ⟨⟨continuousOn_const, fun t _ ↦ by rw [hgrad0, neg_zero]; exact hasDerivAt_const t X₀⟩,
    ⟨continuousOn_const, fun t _ ↦ by rw [hfield0, neg_zero]; exact hasDerivAt_const t X₀⟩, ?_⟩
  rintro ⟨P, hP_mem, hP_all⟩
  rw [mem_affineSubspaces_iff] at hP_mem
  have hsub : vectorSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀, e₁} :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ P.direction := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (0 : EuclideanSpace ℝ (Fin 2)) _),
      Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · exact AffineSubspace.vsub_mem_direction (hP_all 0) (hP_all 0)
    · exact AffineSubspace.vsub_mem_direction (hP_all 2) (hP_all 0)
    · exact AffineSubspace.vsub_mem_direction (hP_all 3) (hP_all 0)
  exact not_collinear_zero_e0_e1
    (collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hsub).trans hP_mem.2.le))

/-- Nonempty open-ball counterexample on `reducedSimplicesTwo 4` (`κ > 0`): around
`X_star = ![0, 0, e₀, e₁]` in `Config 2 4`, there exists a nonempty open set `U` of initial
configurations such that every reduced gradient-flow and fiber-weighted-flow trajectory starting in
`U` converges to an asymptotic limit `X_inf` whose four particles do not lie in any `1`-dimensional
affine subspace. Because `U` is a nonempty open set in `Config 2 4`, it intersects every open dense,
Baire residual, Zariski-open, and full-Lebesgue-measure subset of initial data. -/
theorem exists_open_ball_noncollinear_limit_reducedSimplicesTwo {κ : ℝ} (hκ : 0 < κ) :
    ∃ U : Set (Config 2 4), IsOpen U ∧ U.Nonempty ∧
      (∀ X₀ ∈ U, ∀ X : ℝ → Config 2 4, X 0 = X₀ →
        IsReducedGradientFlowSolution 2 κ (reducedSimplicesTwo 4) X →
        ∃ X_inf : Config 2 4, Tendsto X atTop (𝓝 X_inf) ∧
          ¬ ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, X_inf i ∈ P) ∧
      (∀ X₀ ∈ U, ∀ Y : ℝ → Config 2 4, Y 0 = X₀ →
        IsReducedWeightedFlowSolution 2 κ (reducedSimplicesTwo 4) Y →
        ∃ Y_inf : Config 2 4, Tendsto Y atTop (𝓝 Y_inf) ∧
          ¬ ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, Y_inf i ∈ P) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X_star : Config 2 4 := WithLp.toLp 2 ![0, 0, e₀, e₁]
  let S := reducedSimplicesTwo 4
  have hzero_star : reducedPotential 2 κ S X_star = 0 := by
    have hstat := (stationary_noncollinear_counterexample_reducedSimplicesTwo κ).1
    have hgrad0 : ∇ (reducedPotential 2 κ S) X_star = 0 := by
      have hd1 := hstat.2 1 zero_lt_one
      have hd0 : HasDerivAt (fun _ : ℝ ↦ X_star) 0 1 := hasDerivAt_const 1 X_star
      exact neg_eq_zero.mp (hd1.unique hd0)
    have heuler := inner_gradient_reducedPotential_self (n := 2) κ S X_star
    rw [hgrad0, inner_zero_right] at heuler
    exact (mul_eq_zero.mp heuler.symm).resolve_left (by norm_num)
  have hvol_cont : Continuous (fun Z : Config 2 4 ↦ Affine.simplexVol ![Z 0, Z 2, Z 3]) := by
    have hp : Continuous (fun Z : Config 2 4 ↦ (![Z 0, Z 2, Z 3] :
        Fin 3 → EuclideanSpace ℝ (Fin 2))) := by
      refine continuous_pi fun a ↦ ?_
      fin_cases a <;> exact PiLp.continuous_apply 2 _ _
    have hsq_cont : Continuous (fun Z : Config 2 4 ↦ Affine.simplexVol ![Z 0, Z 2, Z 3] ^ 2) :=
      (Affine.contDiff_simplexVol_sq (V := EuclideanSpace ℝ (Fin 2)) (n := 2)
        (0 : WithTop ℕ∞)).continuous.comp hp
    have heq : (fun Z : Config 2 4 ↦ Affine.simplexVol ![Z 0, Z 2, Z 3]) =
        fun Z ↦ Real.sqrt (Affine.simplexVol ![Z 0, Z 2, Z 3] ^ 2) :=
      funext fun Z ↦ (Real.sqrt_sq (Affine.simplexVol_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp hsq_cont
  have hvol_star : 0 < Affine.simplexVol ![X_star 0, X_star 2, X_star 3] := by
    have hsq : Affine.simplexVol ![X_star 0, X_star 2, X_star 3] ^ 2 = 1 / 4 := by
      simpa [X_star, e₀, e₁] using simplexVol_two_sq_zero_e0_e1
    have hne : Affine.simplexVol ![X_star 0, X_star 2, X_star 3] ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow two_ne_zero] at hsq
      norm_num at hsq
    exact lt_of_le_of_ne (Affine.simplexVol_nonneg _) hne.symm
  obtain ⟨r_vol, hr_vol_pos, hr_vol⟩ :=
    Metric.continuousAt_iff.mp hvol_cont.continuousAt
      (Affine.simplexVol ![X_star 0, X_star 2, X_star 3] / 2) (half_pos hvol_star)
  let ε : ℝ := r_vol / 2
  have hε_pos : 0 < ε := half_pos hr_vol_pos
  have hnot_col_closedBall : ∀ Z ∈ Metric.closedBall X_star ε,
      ¬ ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, Z i ∈ P := by
    intro Z hZ ⟨P, hP_mem, hP_all⟩
    have hZ_lt : dist Z X_star < r_vol :=
      (Metric.mem_closedBall.mp hZ).trans_lt (half_lt_self hr_vol_pos)
    have hdist_vol := hr_vol hZ_lt
    rw [Real.dist_eq] at hdist_vol
    have hvol_Z_pos : 0 < Affine.simplexVol ![Z 0, Z 2, Z 3] := by
      linarith [(abs_lt.mp hdist_vol).1]
    have hind : AffineIndependent ℝ ![Z 0, Z 2, Z 3] :=
      (Affine.simplexVol_pos_iff ![Z 0, Z 2, Z 3]).mp hvol_Z_pos
    have hrank2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![Z 0, Z 2, Z 3])) = 2 :=
      hind.finrank_vectorSpan (Fintype.card_fin 3)
    have hsub : vectorSpan ℝ (Set.range ![Z 0, Z 2, Z 3]) ≤ P.direction := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      dsimp only
      have ha : (![Z 0, Z 2, Z 3] : Fin 3 → EuclideanSpace ℝ (Fin 2)) a ∈ P := by
        fin_cases a <;> exact hP_all _
      have hb : (![Z 0, Z 2, Z 3] : Fin 3 → EuclideanSpace ℝ (Fin 2)) b ∈ P := by
        fin_cases b <;> exact hP_all _
      exact AffineSubspace.vsub_mem_direction ha hb
    rw [mem_affineSubspaces_iff] at hP_mem
    have hle := Submodule.finrank_mono hsub
    rw [hrank2, hP_mem.2] at hle
    omega
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := exists_open_ball_trapped_reducedGradientFlow
    (n := 2) (d := 2) (N := 4) (S := S) hκ.le hzero_star hε_pos
  obtain ⟨δ₂, hδ₂, htrap₂⟩ := exists_open_ball_trapped_reducedWeightedFlow
    (n := 2) (d := 2) (N := 4) (S := S) hκ.le
    (reducedSimplicesTwo_isPermSymmetric 4)
    (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) hzero_star hε_pos
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨Metric.ball X_star δ, Metric.isOpen_ball, ⟨X_star, Metric.mem_ball_self hδ_pos⟩,
    fun X₀ hX₀ X hX0 hX_sol ↦ ?_, fun X₀ hX₀ Y hY0 hY_sol ↦ ?_⟩
  · obtain ⟨_, X_inf, _, _, hlimX⟩ :=
      integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution hκ.le hX_sol
    have hX0_mem : X 0 ∈ Metric.ball X_star δ₁ :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 (hX0 ▸ hX₀)).trans_le (min_le_left _ _))
    have hclosed : X_inf ∈ Metric.closedBall X_star ε := by
      refine isClosed_closedBall.mem_of_tendsto hlimX ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Metric.ball_subset_closedBall (htrap₁ hX_sol hX0_mem t ht)
    exact ⟨X_inf, hlimX, hnot_col_closedBall X_inf hclosed⟩
  · obtain ⟨_, Y_inf, _, _, hlimY⟩ :=
      integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution hκ.le
        (reducedSimplicesTwo_isPermSymmetric 4)
        (simplicialFiber_reducedSimplicesTwo_nonempty (by decide)) hY_sol
    have hY0_mem : Y 0 ∈ Metric.ball X_star δ₂ :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 (hY0 ▸ hX₀)).trans_le (min_le_right _ _))
    have hclosed : Y_inf ∈ Metric.closedBall X_star ε := by
      refine isClosed_closedBall.mem_of_tendsto hlimY ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Metric.ball_subset_closedBall (htrap₂ hY_sol hY0_mem t ht)
    exact ⟨Y_inf, hlimY, hnot_col_closedBall Y_inf hclosed⟩

/-- Direct non-density refutation of Corollary 4.1 on `reducedSimplicesTwo 4`:
under all standing and local hypotheses (`1 ≤ 2 ≤ 2 + 1`, `0 < κ`, permutation symmetry,
nonempty fibers, strictly increasing basepoint indices `(0, 1)`, and star coverage
`(0, 1, i) ∈ S` for `i ∉ {0, 1}`), the set of initial configurations whose trajectory converges
into a `1`-dimensional affine subspace is not dense in `Config 2 4` for either the reduced gradient
flow or the fiber-weighted reduced flow (`\eqref{E-2}`). -/
theorem not_dense_limit_in_affineSubspaces_reducedSimplicesTwo {κ : ℝ} (hκ : 0 < κ) :
    IsPermSymmetricSimplices (reducedSimplicesTwo 4) ∧
    (∀ i : Fin 4, (simplicialFiber (reducedSimplicesTwo 4) i).Nonempty) ∧
    StrictMono (![(0 : Fin 4), 1]) ∧
    (∀ i : Fin 4, i ∉ Set.range (![(0 : Fin 4), 1]) →
      Fin.snoc (![(0 : Fin 4), 1]) i ∈ reducedSimplicesTwo 4) ∧
    ¬ Dense {X₀ : Config 2 4 | ∀ X : ℝ → Config 2 4, X 0 = X₀ →
      IsReducedGradientFlowSolution 2 κ (reducedSimplicesTwo 4) X →
      ∃ X_inf : Config 2 4, Tendsto X atTop (𝓝 X_inf) ∧
        ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, X_inf i ∈ P} ∧
    ¬ Dense {X₀ : Config 2 4 | ∀ Y : ℝ → Config 2 4, Y 0 = X₀ →
      IsReducedWeightedFlowSolution 2 κ (reducedSimplicesTwo 4) Y →
      ∃ Y_inf : Config 2 4, Tendsto Y atTop (𝓝 Y_inf) ∧
        ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 4, Y_inf i ∈ P} := by
  have hS := reducedSimplicesTwo_isPermSymmetric 4
  have hcov := simplicialFiber_reducedSimplicesTwo_nonempty (N := 4) (by decide)
  obtain ⟨U, hU_open, hU_ne, hU_grad, hU_weighted⟩ :=
    exists_open_ball_noncollinear_limit_reducedSimplicesTwo hκ
  refine ⟨hS, hcov, by decide, fun _ hi ↦ snoc_base2_mem_reducedSimplicesTwo (by decide) hi,
    ?_, ?_⟩
  · intro hd
    obtain ⟨X₀, hX₀_U, hX₀_mem⟩ := hd.inter_open_nonempty U hU_open hU_ne
    obtain ⟨X, hX0, hX_sol, _⟩ :=
      exists_unique_isReducedGradientFlowSolution (n := 2) hκ.le (reducedSimplicesTwo 4) X₀
    obtain ⟨X_inf, hlim, hnot⟩ := hU_grad X₀ hX₀_U X hX0 hX_sol
    obtain ⟨X_inf', hlim', hP⟩ := hX₀_mem X hX0 hX_sol
    exact hnot (tendsto_nhds_unique hlim hlim' ▸ hP)
  · intro hd
    obtain ⟨X₀, hX₀_U, hX₀_mem⟩ := hd.inter_open_nonempty U hU_open hU_ne
    obtain ⟨Y, hY0, hY_sol, _⟩ :=
      exists_unique_isReducedWeightedFlowSolution (n := 2) hκ.le hS hcov X₀
    obtain ⟨Y_inf, hlim, hnot⟩ := hU_weighted X₀ hX₀_U Y hY0 hY_sol
    obtain ⟨Y_inf', hlim', hP⟩ := hX₀_mem Y hY0 hY_sol
    exact hnot (tendsto_nhds_unique hlim hlim' ▸ hP)

/-- Counterexample to the unguarded four-point collinearity implication: when `x₂ = x₃`,
`simplexVol ![x₁, x₂, x₃] = 0` and `simplexVol ![x₂, x₃, x₄] = 0` need not imply collinearity. -/
theorem collinear_four_counterexample_of_eq :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Affine.simplexVol ![e₀, 0, 0] = 0 ∧
    Affine.simplexVol ![0, 0, e₁] = 0 ∧
    ¬ Collinear ℝ ({e₀, 0, 0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  refine ⟨Affine.simplexVol_of_not_affineIndependent fun h ↦ by
      have := h.injective (by simp : ![(EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)), 0, 0] 1 = ![EuclideanSpace.single 0 (1 : ℝ), 0, 0] 2)
      simp at this,
    Affine.simplexVol_of_not_affineIndependent fun h ↦ by
      have := h.injective (by simp : ![(0 : EuclideanSpace ℝ (Fin 2)), 0,
        EuclideanSpace.single 1 1] 0 = ![0, 0, EuclideanSpace.single 1 1] 1)
      simp at this,
    fun hcol ↦ not_collinear_zero_e0_e1 (hcol.subset fun y hy ↦ by
      rcases hy with rfl | rfl | rfl <;> simp)⟩

/-- Zero-coupling counterexample (`κ = 0`): when `κ = 0`, any non-collinear configuration in `ℝ²`
remains stationary under both the full simplex flow and the reduced gradient flow. -/
theorem kappa_zero_stationary_noncollinear_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X₀ : Config 2 3 := WithLp.toLp 2 ![0, e₀, e₁]
    IsSimplexFlowSolution 2 0 (fun _ ↦ X₀) ∧
    IsReducedGradientFlowSolution 2 0 Finset.univ (fun _ ↦ X₀) ∧
    ¬ ∃ P ∈ affineSubspaces 2 1, ∀ i : Fin 3, X₀ i ∈ P := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X₀ : Config 2 3 := WithLp.toLp 2 ![0, e₀, e₁]
  have hs0 : simplexPotential 2 0 (d := 2) (N := 3) = fun _ ↦ 0 := by
    ext Y; simp [simplexPotential_def]
  have hr0 : reducedPotential 2 0 (d := 2) (N := 3) Finset.univ = fun _ ↦ 0 := by
    ext Y; simp [reducedPotential_def]
  have hgs : ∇ (simplexPotential 2 0) X₀ = 0 := by rw [hs0]; simp
  have hgr : ∇ (reducedPotential 2 0 Finset.univ) X₀ = 0 := by rw [hr0]; simp
  refine ⟨⟨continuousOn_const, fun t _ ↦ by rw [hgs, neg_zero]; exact hasDerivAt_const t X₀⟩,
    ⟨continuousOn_const, fun t _ ↦ by rw [hgr, neg_zero]; exact hasDerivAt_const t X₀⟩, ?_⟩
  rintro ⟨P, hP_mem, hP_all⟩
  rw [mem_affineSubspaces_iff] at hP_mem
  have hsub : vectorSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀, e₁} :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ P.direction := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (0 : EuclideanSpace ℝ (Fin 2)) _),
      Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · exact AffineSubspace.vsub_mem_direction (hP_all 0) (hP_all 0)
    · exact AffineSubspace.vsub_mem_direction (hP_all 1) (hP_all 0)
    · exact AffineSubspace.vsub_mem_direction (hP_all 2) (hP_all 0)
  exact not_collinear_zero_e0_e1
    (collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hsub).trans hP_mem.2.le))

/-- Particle-count threshold counterexample: with `N = 2` particles in `ℝ²`, every configuration
already lies on a `1`-dimensional affine subspace, so `affineEquilibriumSet 2 2 2` coincides with
`affineEquilibriumSet 2 2 3`. -/
theorem affineEquilibriumSet_not_ssubset_of_two_particles :
    affineEquilibriumSet 2 2 2 = affineEquilibriumSet 2 2 3 := by
  rw [affineEquilibriumSet_top]
  ext X
  simp only [mem_affineEquilibriumSet_iff, Set.mem_univ, iff_true]
  by_cases hv : X 1 -ᵥ X 0 = 0
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e₀] at h0
    refine ⟨AffineSubspace.mk' (X 0) (Submodule.span ℝ {e₀}), ?_, fun i ↦ ?_⟩
    · rw [mem_affineSubspaces_iff]
      exact ⟨⟨X 0, AffineSubspace.self_mem_mk' _ _⟩,
        by rw [AffineSubspace.direction_mk', finrank_span_singleton he0]⟩
    · rw [AffineSubspace.mem_mk']
      fin_cases i
      · simp
      · rw [show (⟨1, by omega⟩ : Fin 2) = (1 : Fin 2) from rfl, hv]
        exact Submodule.zero_mem _
  · refine ⟨AffineSubspace.mk' (X 0) (Submodule.span ℝ {X 1 -ᵥ X 0}), ?_, fun i ↦ ?_⟩
    · rw [mem_affineSubspaces_iff]
      exact ⟨⟨X 0, AffineSubspace.self_mem_mk' _ _⟩,
        by rw [AffineSubspace.direction_mk', finrank_span_singleton hv]⟩
    · rw [AffineSubspace.mem_mk']
      fin_cases i
      · simp
      · exact Submodule.subset_span (Set.mem_singleton _)

/-- Permutation-orbit factor counterexample: for `n = 2` and `N = 3`, the basepoint closure of
`{(0, 1)}` has cardinality `(2 + 1)! * (3 - 2) = 6`, whereas `2! * (3 - 2) = 2`. -/
theorem card_basepointClosureSimplices_two_three_ne :
    (basepointClosureSimplices ({![(0 : Fin 3), 1]} : Finset (Fin 2 → Fin 3))).card = 6 ∧
    Nat.factorial 2 * (3 - 2) = 2 := by
  refine ⟨?_, by decide⟩
  rw [card_basepointClosureSimplices_singleton (j₀ := ![(0 : Fin 3), 1]) (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all)]
  decide

end NonVacuityWitnesses

end Papers.arxiv_2211_13001
