module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2211_01248.Hierarchies

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Integrality Properties of the Krawtchouk LP Hierarchies

This module formalizes the integrality, non-integrality, and approximate-integrality results for
the Krawtchouk linear programming hierarchies in Leonardo Nagami Coregliano, Fernando Granha
Jeronimo, and Chris Jones, *Exact Completeness of LP Hierarchies for Linear Codes*
(`arXiv:2211.01248v1`), together with a concrete intended-domain binary linear code witness,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.isIntegralSubspaceSolution_upperSum_iff`: Möbius-inversion
  characterization showing that $S \mapsto \sum_{U \ge S} p(U)$ is an integral subspace solution
  if and only if $p$ is a subspace probability distribution.
- `Papers.arxiv_2211_01248.nonintegralPseudoprob`,
  `Papers.arxiv_2211_01248.exists_not_integral_krawtchoukPseudoprobOrig`: explicit family of
  feasible pseudoprobability solutions with a negative entry whenever $k_0 \ge 2$, proving that
  the Krawtchouk pseudoprobability polytope is non-integral at every level $\ell$.
- `Papers.arxiv_2211_01248.exists_level_not_origFeasible_of_exists_neg`,
  `Papers.arxiv_2211_01248.exists_level_not_origFeasible_of_not_probDist`: approximate
  integrality showing that any pseudoprobability assignment with a negative entry becomes
  infeasible at all sufficiently high levels $\ell' \ge \ell$.
- `Papers.arxiv_2211_01248.isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_partialKrawtchoukPseudoprobOrigFeasible`,
  `Papers.arxiv_2211_01248.partialKrawtchoukPseudoprobOrigObj_le`: exact integrality and
  objective bound for the partial-Fourier Krawtchouk pseudoprobability polytope when $\ell \ge n$.
- `Papers.arxiv_2211_01248.parityCheckCode`,
  `Papers.arxiv_2211_01248.parityCheckLine`,
  `Papers.arxiv_2211_01248.maxLinearCodeDim_zmod2_three_two`,
  `Papers.arxiv_2211_01248.maxLinearCodeSize_zmod2_three_two`,
  `Papers.arxiv_2211_01248.exists_not_integral_zmod2_three_two`,
  `Papers.arxiv_2211_01248.literalNonintegralPseudoprob`,
  `Papers.arxiv_2211_01248.sum_literalNonintegralPseudoprob_ne_one`: the $[3, 2, 2]_2$ binary
  parity-check code witnessing $k_0 = 2$, $A_2^{\mathrm{Lin}}(3, 2) = 4$, non-vacuity of the
  non-integrality construction, and infeasibility of the literal $|S|^\ell$ branch typo.

## Source correspondence

- `integrality_prop.tex` lines 13–59 (`arXiv:2211.01248v1`, Proposition `\ref{prop:notintegral}`):
  `nonintegralPseudoprob`, `isKrawtchoukPseudoprobOrigFeasible_nonintegralPseudoprob`,
  `isKrawtchoukPseudoprobDimFeasible_nonintegralPseudoprob`, and
  `exists_not_integral_krawtchoukPseudoprobOrig`.
- `integrality_prop.tex` lines 66–82 (Proposition `\ref{prop:intersectionintegral}`):
  `exists_level_not_origFeasible_of_exists_neg` and
  `exists_level_not_origFeasible_of_not_probDist`.
- `integrality_prop.tex` lines 88–109 (Proposition `\ref{prop:integ_ll_hier}`):
  `isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible`,
  `isIntegralSubspaceSolution_of_partialKrawtchoukPseudoprobOrigFeasible`,
  `isIntegralTupleSolution_of_partialKrawtchoukPseudoprobOrigFeasible`,
  `partialKrawtchoukPseudoprobOrigObj_le`, and
  `partialKrawtchoukPseudoprobOrigVal_eq_maxLinearCodeSize`.

## Formalization Notes

- In `integrality_prop.tex` lines 28–29 and 50 of `arXiv:2211.01248v1`, the proof of Proposition
  `\ref{prop:notintegral}` writes $|S|^\ell$ in the branch $S = T$ (and in the cancellation on
  line 50) where $|T'|^\ell$ is intended so that $\widetilde{\mathbb{P}}[T] +
  \widetilde{\mathbb{P}}[T'] = 1 - \epsilon$; `sum_literalNonintegralPseudoprob_ne_one` shows on
  the $[3, 2, 2]_2$ parity-check code ($\ell = 3$, $\epsilon = 1/2$) that literal $|S|^\ell$ sums
  to $121/128 \neq 1$, whereas `nonintegralPseudoprob` uses $|T'|^\ell$ and proves Proposition
  `\ref{prop:notintegral}` verbatim.
- In `prelim.tex` lines 13–14 of `arXiv:2211.01248v1`, after defining code rate as
  $r(\mathcal{C}) \coloneqq \log_q(|\mathcal{C}|)/n$, the prose writes
  $r(\mathcal{C}) = \dim_{\mathbb{F}_q}(\mathcal{C})$ for linear codes without dividing by $n$;
  `codeRate_parityCheckCode_ne_finrank` exhibits the discrepancy on the $[3, 2, 2]_2$ binary
  parity-check code ($r(\mathcal{C}) = 2/3 \neq 2$).
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Subspace Möbius Uniqueness and Non-Integrality of the Full-Fourier Polytope -/

section NonIntegrality

/-- Singleton collapse of the subspace interval $[U, U]$. -/
@[simp]
theorem subspacesIcc_self {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (U : LinearCode F (Fin n)) :
    subspacesIcc U U = {U} := by
  ext S
  simp [le_antisymm_iff, and_comm]

private theorem sum_mul_subspaceTrueSolution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (w : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) :
    ∑ T : LinearCode F (Fin n), w T * subspaceTrueSolution T S =
      ∑ T ∈ subspacesGe S, w T := by
  classical
  rw [Finset.sum_congr rfl fun T _ ↦ show w T * subspaceTrueSolution T S =
      if S ≤ T then w T else 0 by
    by_cases hST : S ≤ T
    · simp [hST]
    · simp [hST]]
  have hge : subspacesGe S = Finset.univ.filter (S ≤ ·) := by
    ext T
    simp
  rw [hge, Finset.sum_filter]

private theorem eq_sum_subspaceMu_mul_upperSum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (q : LinearCode F (Fin n) → ℝ) (T : LinearCode F (Fin n)) :
    q T = ∑ S : LinearCode F (Fin n), subspaceMu T S * ∑ U ∈ subspacesGe S, q U := by
  classical
  have hstep :
      (∑ S : LinearCode F (Fin n), subspaceMu T S * ∑ U ∈ subspacesGe S, q U) =
        ∑ S : LinearCode F (Fin n), ∑ U : LinearCode F (Fin n),
          if S ≤ U then subspaceMu T S * q U else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hge : subspacesGe S = Finset.univ.filter (S ≤ ·) := by ext U; simp
    rw [hge, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    split_ifs <;> ring
  rw [hstep, Finset.sum_comm]
  have hinner :
      ∀ U : LinearCode F (Fin n),
        (∑ S : LinearCode F (Fin n), if S ≤ U then subspaceMu T S * q U else 0) =
          (if T = U then 1 else 0) * q U := by
    intro U
    have h1 :
        (∑ S : LinearCode F (Fin n), if S ≤ U then subspaceMu T S * q U else 0) =
          (∑ S ∈ subspacesIcc T U, subspaceMu T S) * q U := by
      have hIcc : subspacesIcc T U = Finset.univ.filter (fun S ↦ T ≤ S ∧ S ≤ U) := by
        ext S; simp
      rw [hIcc, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hTS : T ≤ S
      · by_cases hSU : S ≤ U <;> simp [hTS, hSU]
      · simp [hTS, subspaceMu_of_not_le hTS]
    rw [h1, sum_subspaceMu_Icc_left]
  simp [hinner]

/-- Upper-set sums $S \mapsto \sum_{U \ge S} p(U)$ form an integral subspace solution if and only
if $p$ is a subspace probability distribution. -/
theorem isIntegralSubspaceSolution_upperSum_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    IsIntegralSubspaceSolution (fun S ↦ ∑ U ∈ subspacesGe S, p U) ↔ IsSubspaceProbDist p := by
  rw [isIntegralSubspaceSolution_def]
  constructor
  · rintro ⟨w, hw, hsum⟩
    have hpw : p = w := by
      ext T
      rw [eq_sum_subspaceMu_mul_upperSum p T, eq_sum_subspaceMu_mul_upperSum w T]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [hsum S, sum_mul_subspaceTrueSolution]
    rwa [hpw]
  · intro hp
    exact ⟨p, hp, fun S ↦ (sum_mul_subspaceTrueSolution p S).symm⟩

/-- Every solution feasible for the distance-constrained Krawtchouk pseudoprobability program is
also feasible for its dimension-weakened relaxation. -/
theorem IsKrawtchoukPseudoprobOrigFeasible.isKrawtchoukPseudoprobDimFeasible {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ p := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  rw [isKrawtchoukPseudoprobDimFeasible_def]
  refine ⟨hp.1, fun S hdim ↦ hp.2.1 S ?_, hp.2.2.1, hp.2.2.2⟩
  rw [← not_hasMinDistAtLeast_iff]
  intro hS
  exact absurd hS.finrank_le_maxLinearCodeDim (not_le_of_gt hdim)

/-- Three-point pseudoprobability assignment supported on a code $T$, a $1$-dimensional subspace
$T' \le T$, and the zero subspace $\bot$, assigning $1 - (\varepsilon - \varepsilon / |T'|^\ell)$
to $T$, $-\varepsilon / |T'|^\ell$ to $T'$, and $\varepsilon$ to $\bot$. -/
noncomputable def nonintegralPseudoprob {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) (S : LinearCode F (Fin n)) : ℝ := by
  classical
  exact
    if S = T then 1 - (ε - ε / (Nat.card T' : ℝ) ^ ℓ)
    else if S = T' then -(ε / (Nat.card T' : ℝ) ^ ℓ)
    else if S = ⊥ then ε
    else 0

theorem nonintegralPseudoprob_def {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) (S : LinearCode F (Fin n)) :
    nonintegralPseudoprob T T' ℓ ε S = by
      classical
      exact
        if S = T then 1 - (ε - ε / (Nat.card T' : ℝ) ^ ℓ)
        else if S = T' then -(ε / (Nat.card T' : ℝ) ^ ℓ)
        else if S = ⊥ then ε
        else 0 := by
  rfl

@[simp]
theorem nonintegralPseudoprob_self_left {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) :
    nonintegralPseudoprob T T' ℓ ε T = 1 - (ε - ε / (Nat.card T' : ℝ) ^ ℓ) := by
  classical simp [nonintegralPseudoprob]

@[simp]
theorem nonintegralPseudoprob_self_right {F : Type*} [Field F] {n : ℕ}
    {T T' : LinearCode F (Fin n)} (h : T' ≠ T) (ℓ : ℕ) (ε : ℝ) :
    nonintegralPseudoprob T T' ℓ ε T' = -(ε / (Nat.card T' : ℝ) ^ ℓ) := by
  classical simp [nonintegralPseudoprob, h]

@[simp]
theorem nonintegralPseudoprob_bot {F : Type*} [Field F] {n : ℕ}
    {T T' : LinearCode F (Fin n)} (hT : ⊥ ≠ T) (hT' : ⊥ ≠ T') (ℓ : ℕ) (ε : ℝ) :
    nonintegralPseudoprob T T' ℓ ε ⊥ = ε := by
  classical simp [nonintegralPseudoprob, hT, hT']

theorem nonintegralPseudoprob_of_ne {F : Type*} [Field F] {n : ℕ}
    {T T' S : LinearCode F (Fin n)} (hST : S ≠ T) (hST' : S ≠ T') (hS0 : S ≠ ⊥) (ℓ : ℕ)
    (ε : ℝ) :
    nonintegralPseudoprob T T' ℓ ε S = 0 := by
  classical simp [nonintegralPseudoprob, hST, hST', hS0]

/-- Feasibility of `nonintegralPseudoprob T T' ℓ ε` for the distance-constrained Krawtchouk
pseudoprobability program whenever $T$ has minimum distance at least $d$ and dimension at least
$2$, $T' \le T$ has dimension $1$, and $0 < \varepsilon < 1$. -/
theorem isKrawtchoukPseudoprobOrigFeasible_nonintegralPseudoprob {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d : ℕ} {T T' : LinearCode F (Fin n)} (hT : HasMinDistAtLeast d T)
    (hT'T : T' ≤ T) (hdimT' : Module.finrank F T' = 1) (hdimT : 2 ≤ Module.finrank F T)
    (ℓ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ (nonintegralPseudoprob T T' ℓ ε) := by
  classical
  have hdim0 : Module.finrank F (⊥ : LinearCode F (Fin n)) = 0 := by simp
  have hT'neT : T' ≠ T := fun h ↦ by rw [h] at hdimT'; omega
  have h0neT : (⊥ : LinearCode F (Fin n)) ≠ T := fun h ↦ by rw [h] at hdim0; omega
  have h0neT' : (⊥ : LinearCode F (Fin n)) ≠ T' := fun h ↦ by rw [h] at hdim0; omega
  have hcardT'_pos : (0 : ℝ) < ((Nat.card T' : ℝ) ^ ℓ) := by
    apply pow_pos
    rw [natCard_linearCode]
    exact_mod_cast Nat.pow_pos Fintype.card_pos
  have hcard0 : Nat.card (⊥ : LinearCode F (Fin n)) = 1 := by
    rw [natCard_linearCode, hdim0, pow_zero]
  have hp_nonneg_of_ne : ∀ S : LinearCode F (Fin n), S ≠ T' →
      0 ≤ nonintegralPseudoprob T T' ℓ ε S := by
    intro S hS
    by_cases hST : S = T
    · rw [hST, nonintegralPseudoprob_self_left]
      have hdiv : 0 ≤ ε / (Nat.card T' : ℝ) ^ ℓ := div_nonneg hε0.le hcardT'_pos.le
      linarith
    · by_cases hS0 : S = ⊥
      · rw [hS0, nonintegralPseudoprob_bot h0neT h0neT']
        exact hε0.le
      · rw [nonintegralPseudoprob_of_ne hST hS hS0]
  rw [isKrawtchoukPseudoprobOrigFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpair : ({T, T', ⊥} : Finset (LinearCode F (Fin n))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_insert (by simp [hT'neT.symm, h0neT.symm]),
        Finset.sum_insert (by simp [h0neT'.symm]), Finset.sum_singleton,
        nonintegralPseudoprob_self_left, nonintegralPseudoprob_self_right hT'neT,
        nonintegralPseudoprob_bot h0neT h0neT']
      ring
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      exact nonintegralPseudoprob_of_ne hS.1 hS.2.1 hS.2.2 ℓ ε
  · intro S hw
    have hnot : ¬ HasMinDistAtLeast d S := not_hasMinDistAtLeast_iff.mpr hw
    have hST : S ≠ T := fun h ↦ hnot (h ▸ hT)
    have hST' : S ≠ T' := fun h ↦ hnot (h ▸ hT.mono hT'T)
    have hS0 : S ≠ ⊥ := fun h ↦ hnot (h ▸ hasMinDistAtLeast_bot d)
    exact nonintegralPseudoprob_of_ne hST hST' hS0 ℓ ε
  · intro U
    by_cases hT'U : T' ≤ U
    · have hpair : ({T', ⊥} : Finset (LinearCode F (Fin n))) ⊆ subspacesLe U := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rw [mem_subspacesLe]
        rcases hS with rfl | rfl
        · exact hT'U
        · exact bot_le
      rw [← Finset.sum_sdiff hpair]
      have htwo :
          ∑ S ∈ ({T', ⊥} : Finset (LinearCode F (Fin n))),
              (Nat.card S : ℝ) ^ ℓ * nonintegralPseudoprob T T' ℓ ε S = 0 := by
        rw [Finset.sum_insert (by simp [h0neT'.symm]), Finset.sum_singleton,
          nonintegralPseudoprob_self_right hT'neT, nonintegralPseudoprob_bot h0neT h0neT',
          hcard0, Nat.cast_one, one_pow, one_mul, mul_neg, mul_div_cancel₀ _ hcardT'_pos.ne',
          neg_add_cancel]
      rw [htwo, add_zero]
      refine Finset.sum_nonneg fun S hS ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      exact mul_nonneg (by positivity) (hp_nonneg_of_ne S hS.2.1)
    · refine Finset.sum_nonneg fun S hS ↦ ?_
      rw [mem_subspacesLe] at hS
      have hST' : S ≠ T' := fun h ↦ hT'U (h ▸ hS)
      exact mul_nonneg (by positivity) (hp_nonneg_of_ne S hST')
  · intro U
    by_cases hUT' : U ≤ T'
    · have hpair : ({T, T'} : Finset (LinearCode F (Fin n))) ⊆ subspacesGe U := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rw [mem_subspacesGe]
        rcases hS with rfl | rfl
        · exact hUT'.trans hT'T
        · exact hUT'
      rw [← Finset.sum_sdiff hpair]
      have htwo :
          ∑ S ∈ ({T, T'} : Finset (LinearCode F (Fin n))),
              nonintegralPseudoprob T T' ℓ ε S = 1 - ε := by
        rw [Finset.sum_insert (by simp [hT'neT.symm]), Finset.sum_singleton,
          nonintegralPseudoprob_self_left, nonintegralPseudoprob_self_right hT'neT]
        ring
      rw [htwo]
      have hrest :
          0 ≤ ∑ S ∈ subspacesGe U \ {T, T'}, nonintegralPseudoprob T T' ℓ ε S := by
        refine Finset.sum_nonneg fun S hS ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        exact hp_nonneg_of_ne S hS.2.2
      linarith
    · refine Finset.sum_nonneg fun S hS ↦ ?_
      rw [mem_subspacesGe] at hS
      have hST' : S ≠ T' := fun h ↦ hUT' (h ▸ hS)
      exact hp_nonneg_of_ne S hST'

/-- Feasibility of `nonintegralPseudoprob T T' ℓ ε` for the dimension-weakened Krawtchouk
pseudoprobability program under the same hypotheses. -/
theorem isKrawtchoukPseudoprobDimFeasible_nonintegralPseudoprob {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d : ℕ} {T T' : LinearCode F (Fin n)} (hT : HasMinDistAtLeast d T)
    (hT'T : T' ≤ T) (hdimT' : Module.finrank F T' = 1) (hdimT : 2 ≤ Module.finrank F T)
    (ℓ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ (nonintegralPseudoprob T T' ℓ ε) :=
  (isKrawtchoukPseudoprobOrigFeasible_nonintegralPseudoprob hT hT'T hdimT' hdimT ℓ hε0
    hε1).isKrawtchoukPseudoprobDimFeasible

/-- Whenever the maximum linear code dimension satisfies $k_0 \ge 2$, every hierarchy level
$\ell \in \mathbb{N}$ admits a feasible Krawtchouk pseudoprobability assignment $p$ with a
strictly negative entry, so $p$ is neither a probability distribution nor induces an integral
subspace solution. -/
theorem exists_not_integral_krawtchoukPseudoprobOrig {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d : ℕ} (ℓ : ℕ) (hk₀ : 2 ≤ maxLinearCodeDim F n d) :
    ∃ p : LinearCode F (Fin n) → ℝ,
      IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧
        (∃ S : LinearCode F (Fin n), p S < 0) ∧
        ¬ IsSubspaceProbDist p ∧
        ¬ IsIntegralSubspaceSolution (fun S ↦ ∑ U ∈ subspacesGe S, p U) := by
  obtain ⟨T, hT, hdimT⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have h2T : 2 ≤ Module.finrank F T := by omega
  obtain ⟨T', hT'T, hdimT'⟩ := Submodule.exists_le_and_finrank_eq T (h := 1) (by omega)
  let p := nonintegralPseudoprob T T' ℓ (1 / 2)
  have hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p :=
    isKrawtchoukPseudoprobOrigFeasible_nonintegralPseudoprob hT hT'T hdimT' h2T ℓ
      (by norm_num) (by norm_num)
  have hT'neT : T' ≠ T := fun h ↦ by rw [h] at hdimT'; omega
  have hnegT' : p T' < 0 := by
    change nonintegralPseudoprob T T' ℓ (1 / 2) T' < 0
    rw [nonintegralPseudoprob_self_right hT'neT]
    have hcardT'_pos : (0 : ℝ) < ((Nat.card T' : ℝ) ^ ℓ) := by
      apply pow_pos
      rw [natCard_linearCode]
      exact_mod_cast Nat.pow_pos Fintype.card_pos
    have hdiv_pos : 0 < (1 / 2 : ℝ) / (Nat.card T' : ℝ) ^ ℓ :=
      div_pos (by norm_num) hcardT'_pos
    linarith
  have hnotProb : ¬ IsSubspaceProbDist p := fun hprob ↦
    not_lt_of_ge ((isSubspaceProbDist_iff.mp hprob).1 T') hnegT'
  refine ⟨p, hp, ⟨T', hnegT'⟩, hnotProb, ?_⟩
  rwa [isIntegralSubspaceSolution_upperSum_iff]

/-- Dimension-weakened counterpart of `exists_not_integral_krawtchoukPseudoprobOrig`: whenever
$k_0 \ge 2$, every hierarchy level $\ell$ admits a feasible solution to the dimension-weakened
Krawtchouk pseudoprobability program with a negative entry. -/
theorem exists_not_integral_krawtchoukPseudoprobDim {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d : ℕ} (ℓ : ℕ) (hk₀ : 2 ≤ maxLinearCodeDim F n d) :
    ∃ p : LinearCode F (Fin n) → ℝ,
      IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧
        (∃ S : LinearCode F (Fin n), p S < 0) ∧
        ¬ IsSubspaceProbDist p ∧
        ¬ IsIntegralSubspaceSolution (fun S ↦ ∑ U ∈ subspacesGe S, p U) := by
  obtain ⟨p, hp, hneg, hprob, hint⟩ := exists_not_integral_krawtchoukPseudoprobOrig ℓ hk₀
  exact ⟨p, hp.isKrawtchoukPseudoprobDimFeasible, hneg, hprob, hint⟩

end NonIntegrality

/-! ### 2. Approximate Integrality Across Hierarchy Levels -/

section ApproximateIntegrality

/-- Any subspace assignment $p$ taking at least one strictly negative value violates the subspace
Fourier constraint at a maximal-dimension negative subspace for all sufficiently large levels
$\ell' \ge \ell$, hence is infeasible for both the distance-constrained and dimension-weakened
Krawtchouk pseudoprobability programs at every level $\ell' \ge L$. -/
theorem exists_level_not_origFeasible_of_exists_neg {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (d ℓ : ℕ) {p : LinearCode F (Fin n) → ℝ}
    (hneg : ∃ S : LinearCode F (Fin n), p S < 0) :
    ∃ L : ℕ, ℓ ≤ L ∧ ∀ ℓ' : ℕ, L ≤ ℓ' →
      ¬ IsKrawtchoukPseudoprobOrigFeasible d ℓ' p ∧
        ¬ IsKrawtchoukPseudoprobDimFeasible d ℓ' p := by
  classical
  obtain ⟨S₀, hS₀⟩ := hneg
  let negSet : Finset (LinearCode F (Fin n)) := Finset.univ.filter (fun S ↦ p S < 0)
  have hne : negSet.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨U, hUmem, _⟩ := negSet.exists_max_image (fun S ↦ Module.finrank F S) hne
  have hpU : p U < 0 := (Finset.mem_filter.mp hUmem).2
  let R : Finset (LinearCode F (Fin n)) := (subspacesLe U).erase U
  let M : ℝ := ∑ S ∈ R, |p S|
  obtain ⟨K, hK⟩ := exists_nat_gt (M / (-p U))
  refine ⟨max ℓ K, le_max_left ℓ K, fun ℓ' hℓ' ↦ ?_⟩
  have hKℓ' : K ≤ ℓ' := (le_max_right ℓ K).trans hℓ'
  have htwo_card : ∀ S ∈ R, 2 * Nat.card S ≤ Nat.card U := by
    intro S hS
    rw [Finset.mem_erase, mem_subspacesLe] at hS
    have hlt_dim : Module.finrank F S < Module.finrank F U := by
      refine lt_of_le_of_ne (Submodule.finrank_mono hS.2) fun heq ↦ ?_
      exact hS.1 (Submodule.eq_of_le_of_finrank_eq hS.2 heq)
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [natCard_linearCode S, natCard_linearCode U]
    calc
      2 * Fintype.card F ^ Module.finrank F S
          ≤ Fintype.card F * Fintype.card F ^ Module.finrank F S :=
        Nat.mul_le_mul_right _ hq2
      _ = Fintype.card F ^ (Module.finrank F S + 1) := (pow_succ' _ _).symm
      _ ≤ Fintype.card F ^ Module.finrank F U :=
        Nat.pow_le_pow_right Fintype.card_pos hlt_dim
  have hsum_neg : ∑ S ∈ subspacesLe U, (Nat.card S : ℝ) ^ ℓ' * p S < 0 := by
    have hU_in : U ∈ subspacesLe U := mem_subspacesLe.mpr le_rfl
    rw [← Finset.add_sum_erase _ _ hU_in]
    have hrem_bound :
        (2 : ℝ) ^ ℓ' * ∑ S ∈ R, (Nat.card S : ℝ) ^ ℓ' * p S ≤
          (Nat.card U : ℝ) ^ ℓ' * M := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hcard_le : (2 : ℝ) * (Nat.card S : ℝ) ≤ (Nat.card U : ℝ) := by
        exact_mod_cast htwo_card S hS
      have hpow_le : (2 : ℝ) ^ ℓ' * (Nat.card S : ℝ) ^ ℓ' ≤ (Nat.card U : ℝ) ^ ℓ' := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hcard_le ℓ'
      calc
        (2 : ℝ) ^ ℓ' * ((Nat.card S : ℝ) ^ ℓ' * p S)
            ≤ (2 : ℝ) ^ ℓ' * ((Nat.card S : ℝ) ^ ℓ' * |p S|) := by
          gcongr
          exact le_abs_self (p S)
        _ = ((2 : ℝ) ^ ℓ' * (Nat.card S : ℝ) ^ ℓ') * |p S| := by ring
        _ ≤ (Nat.card U : ℝ) ^ ℓ' * |p S| := by gcongr
    have hcardU_pos : (0 : ℝ) < (Nat.card U : ℝ) ^ ℓ' := by
      apply pow_pos
      rw [natCard_linearCode]
      exact_mod_cast Nat.pow_pos Fintype.card_pos
    have h2pow_gt : M / (-p U) < (2 : ℝ) ^ ℓ' := by
      have h1 : (K : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hKℓ'
      have h2 : (ℓ' : ℝ) < (2 : ℝ) ^ ℓ' := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hcoef_neg : (2 : ℝ) ^ ℓ' * p U + M < 0 := by
      have hpos : 0 < -p U := neg_pos.mpr hpU
      have hlt : M < (2 : ℝ) ^ ℓ' * (-p U) := (div_lt_iff₀ hpos).mp h2pow_gt
      linarith
    have hprod_neg :
        (2 : ℝ) ^ ℓ' * ((Nat.card U : ℝ) ^ ℓ' * p U +
          ∑ S ∈ R, (Nat.card S : ℝ) ^ ℓ' * p S) < 0 := by
      calc
        (2 : ℝ) ^ ℓ' * ((Nat.card U : ℝ) ^ ℓ' * p U +
            ∑ S ∈ R, (Nat.card S : ℝ) ^ ℓ' * p S)
            = (Nat.card U : ℝ) ^ ℓ' * ((2 : ℝ) ^ ℓ' * p U) +
                (2 : ℝ) ^ ℓ' * ∑ S ∈ R, (Nat.card S : ℝ) ^ ℓ' * p S := by ring
        _ ≤ (Nat.card U : ℝ) ^ ℓ' * ((2 : ℝ) ^ ℓ' * p U) +
              (Nat.card U : ℝ) ^ ℓ' * M := by linarith
        _ = (Nat.card U : ℝ) ^ ℓ' * ((2 : ℝ) ^ ℓ' * p U + M) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hcardU_pos hcoef_neg
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ' := by positivity
    nlinarith
  refine ⟨fun horig ↦ ?_, fun hdim ↦ ?_⟩
  · rw [isKrawtchoukPseudoprobOrigFeasible_def] at horig
    exact not_le_of_gt hsum_neg (horig.2.2.1 U)
  · rw [isKrawtchoukPseudoprobDimFeasible_def] at hdim
    exact not_le_of_gt hsum_neg (hdim.2.2.1 U)

/-- Every non-integral feasible solution $p$ to level $\ell$ of the distance-constrained
Krawtchouk pseudoprobability program becomes infeasible at some higher level $\ell' \ge \ell$. -/
theorem exists_level_not_origFeasible_of_not_probDist {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p) (hni : ¬ IsSubspaceProbDist p) :
    ∃ ℓ' : ℕ, ℓ ≤ ℓ' ∧ ¬ IsKrawtchoukPseudoprobOrigFeasible d ℓ' p := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  have hneg : ∃ S : LinearCode F (Fin n), p S < 0 := by
    by_contra hnoneg
    push Not at hnoneg
    exact hni (isSubspaceProbDist_iff.mpr ⟨hnoneg, hp.1⟩)
  obtain ⟨L, hℓL, hL⟩ := exists_level_not_origFeasible_of_exists_neg d ℓ hneg
  exact ⟨L, hℓL, (hL L le_rfl).1⟩

/-- Every non-integral feasible solution $p$ to level $\ell$ of the dimension-weakened Krawtchouk
pseudoprobability program becomes infeasible at some higher hierarchy level $\ell' \ge \ell$. -/
theorem exists_level_not_dimFeasible_of_not_probDist {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) (hni : ¬ IsSubspaceProbDist p) :
    ∃ ℓ' : ℕ, ℓ ≤ ℓ' ∧ ¬ IsKrawtchoukPseudoprobDimFeasible d ℓ' p := by
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  have hneg : ∃ S : LinearCode F (Fin n), p S < 0 := by
    by_contra hnoneg
    push Not at hnoneg
    exact hni (isSubspaceProbDist_iff.mpr ⟨hnoneg, hp.1⟩)
  obtain ⟨L, hℓL, hL⟩ := exists_level_not_origFeasible_of_exists_neg d ℓ hneg
  exact ⟨L, hℓL, (hL L le_rfl).2⟩

end ApproximateIntegrality

/-! ### 3. Exact Integrality of the Partial-Fourier Polytope for $\ell \ge n$ -/

section PartialIntegrality

/-- Every subspace in the support of a feasible partial-Fourier Krawtchouk pseudoprobability
solution has minimum Hamming distance at least $d$. -/
theorem hasMinDistAtLeast_of_partialKrawtchoukPseudoprobOrigFeasible {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) {S : LinearCode F (Fin n)}
    (hS : p S ≠ 0) :
    HasMinDistAtLeast d S := by
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def] at hp
  by_contra hnot
  exact hS (hp.2.1 S (not_hasMinDistAtLeast_iff.mp hnot))

/-- For $\ell \ge n$, every feasible solution $p$ to the distance-constrained partial-Fourier
Krawtchouk pseudoprobability program is a true probability distribution on subspaces of $F^n$. -/
theorem isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsSubspaceProbDist p := by
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def] at hp
  rw [isSubspaceProbDist_iff]
  refine ⟨fun U ↦ ?_, hp.1⟩
  have hUle : Module.finrank F U ≤ n := by
    simpa using Submodule.finrank_le U
  let r : ℕ := n - Module.finrank F U
  have hfour := hp.2.2.1 U U r le_rfl le_rfl (by omega) (by omega)
  rw [subspacesIcc_self, Finset.sum_singleton] at hfour
  have hcard_pos : (0 : ℝ) < (Nat.card U : ℝ) ^ r := by
    apply pow_pos
    rw [natCard_linearCode]
    exact_mod_cast Nat.pow_pos Fintype.card_pos
  exact (mul_nonneg_iff_of_pos_left hcard_pos).mp hfour

/-- For $\ell \ge n$, every feasible solution $p$ to the distance-constrained partial-Fourier
Krawtchouk pseudoprobability program induces an integral subspace solution
$S \mapsto \sum_{T \ge S} p(T)$. -/
theorem isIntegralSubspaceSolution_of_partialKrawtchoukPseudoprobOrigFeasible {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hℓ : n ≤ ℓ) (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsIntegralSubspaceSolution (fun S ↦ ∑ T ∈ subspacesGe S, p T) :=
  (isIntegralSubspaceSolution_upperSum_iff p).mpr
    (isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible hℓ hp)

/-- For $\ell \ge n$, every feasible solution $p$ to the distance-constrained partial-Fourier
Krawtchouk pseudoprobability program induces an integral $\ell$-tuple solution supported on linear
codes of minimum distance at least $d$. -/
theorem isIntegralTupleSolution_of_partialKrawtchoukPseudoprobOrigFeasible {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsIntegralTupleSolution d (fun x : Fin ℓ → Fin n → F ↦
      ∑ T ∈ subspacesGe (tupleSpan x), p T) := by
  rw [isIntegralTupleSolution_def]
  refine ⟨p, isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible hℓ hp,
    fun C hC ↦ hasMinDistAtLeast_of_partialKrawtchoukPseudoprobOrigFeasible hp hC, fun x ↦ ?_⟩
  simp_rw [← subspaceTrueSolution_tupleSpan]
  exact (sum_mul_subspaceTrueSolution p (tupleSpan x)).symm

/-- For $\ell \ge n$, every feasible solution $p$ to the distance-constrained partial-Fourier
Krawtchouk pseudoprobability program has objective value at most $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem partialKrawtchoukPseudoprobOrigObj_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    partialKrawtchoukPseudoprobObj p ≤ maxLinearCodeSize F n d := by
  obtain ⟨hnonneg, hsum⟩ := isSubspaceProbDist_iff.mp
    (isSubspaceProbDist_of_partialKrawtchoukPseudoprobOrigFeasible hℓ hp)
  rw [partialKrawtchoukPseudoprobObj_def]
  calc
    ∑ S : LinearCode F (Fin n), (Nat.card S : ℝ) * p S
        ≤ ∑ S : LinearCode F (Fin n), (maxLinearCodeSize F n d : ℝ) * p S := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hpS : p S = 0
      · simp [hpS]
      · have hdist := hasMinDistAtLeast_of_partialKrawtchoukPseudoprobOrigFeasible hp hpS
        have hcard : (Nat.card S : ℝ) ≤ maxLinearCodeSize F n d := by
          exact_mod_cast hdist.natCard_le_maxLinearCodeSize
        exact mul_le_mul_of_nonneg_right hcard (hnonneg S)
    _ = (maxLinearCodeSize F n d : ℝ) * ∑ S : LinearCode F (Fin n), p S :=
      (Finset.mul_sum _ _ _).symm
    _ = maxLinearCodeSize F n d := by rw [hsum, mul_one]

/-- Exact completeness consequence of integrality: for $\ell \ge n$, the optimal value of the
distance-constrained partial-Fourier Krawtchouk pseudoprobability program equals
$A_q^{\mathrm{Lin}}(n, d)$. -/
theorem partialKrawtchoukPseudoprobOrigVal_eq_maxLinearCodeSize {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    partialKrawtchoukPseudoprobOrigVal F n d ℓ = maxLinearCodeSize F n d := by
  classical
  obtain ⟨C, hC, hdimC⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  let pC : LinearCode F (Fin n) → ℝ := fun S ↦ if S = C then 1 else 0
  have hpC : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ pC := by
    rw [isPartialKrawtchoukPseudoprobOrigFeasible_def]
    refine ⟨by simp [pC], ?_, ?_, ?_⟩
    · intro S hw
      have hSC : S ≠ C := fun h ↦ not_hasMinDistAtLeast_iff.mpr hw (h ▸ hC)
      simp [pC, hSC]
    · intro T U r _ _ _ _
      refine Finset.sum_nonneg fun S _ ↦ ?_
      by_cases hSC : S = C <;> simp [pC, hSC]
    · intro U
      refine Finset.sum_nonneg fun S _ ↦ ?_
      by_cases hSC : S = C <;> simp [pC, hSC]
  have hobjC : partialKrawtchoukPseudoprobObj pC = maxLinearCodeSize F n d := by
    rw [partialKrawtchoukPseudoprobObj_def]
    simp only [pC, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [maxLinearCodeSize_eq_pow_maxLinearCodeDim, ← hdimC, ← natCard_linearCode]
  rw [partialKrawtchoukPseudoprobOrigVal_def]
  apply le_antisymm
  · refine csSup_le ⟨maxLinearCodeSize F n d, pC, hpC, hobjC⟩ ?_
    rintro v ⟨p, hp, rfl⟩
    exact partialKrawtchoukPseudoprobOrigObj_le hℓ hp
  · refine le_csSup ⟨maxLinearCodeSize F n d, ?_⟩ ⟨pC, hpC, hobjC⟩
    rintro v ⟨p, hp, rfl⟩
    exact partialKrawtchoukPseudoprobOrigObj_le hℓ hp

end PartialIntegrality

/-! ### 4. Concrete Binary Parity-Check Code Witness ($F = \mathbb{F}_2$, $n = 3$, $d = 2$) -/

section ConcreteBinaryWitness

/-- The $[3, 2, 2]_2$ binary even-weight parity-check code
$\{w \in \mathbb{F}_2^3 \mid w_0 + w_1 + w_2 = 0\}$. -/
def parityCheckCode : LinearCode (ZMod 2) (Fin 3) :=
  LinearMap.ker
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0 +
      LinearMap.proj 1 + LinearMap.proj 2)

theorem parityCheckCode_def :
    parityCheckCode =
      LinearMap.ker
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0 +
          LinearMap.proj 1 + LinearMap.proj 2) := by
  rfl

@[simp]
theorem mem_parityCheckCode {w : Fin 3 → ZMod 2} :
    w ∈ parityCheckCode ↔ w 0 + w 1 + w 2 = 0 := by
  simp [parityCheckCode]

/-- The binary parity-check code in $\mathbb{F}_2^3$ has minimum Hamming distance at least $2$. -/
theorem hasMinDistAtLeast_parityCheckCode : HasMinDistAtLeast 2 parityCheckCode := by
  rw [hasMinDistAtLeast_iff_hammingNorm]
  have hdec : ∀ w : Fin 3 → ZMod 2, w 0 + w 1 + w 2 = 0 → w ≠ 0 → 2 ≤ hammingNorm w := by
    decide
  intro w hw hw0
  exact hdec w (mem_parityCheckCode.mp hw) hw0

/-- The binary parity-check code in $\mathbb{F}_2^3$ has $\mathbb{F}_2$-dimension $2$. -/
theorem finrank_parityCheckCode : Module.finrank (ZMod 2) parityCheckCode = 2 := by
  have hcard : Nat.card parityCheckCode = 4 := by
    have heq : parityCheckCode ≃ {w : Fin 3 → ZMod 2 // w 0 + w 1 + w 2 = 0} :=
      { toFun := fun w ↦ ⟨w.1, mem_parityCheckCode.mp w.2⟩
        invFun := fun w ↦ ⟨w.1, mem_parityCheckCode.mpr w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  rw [natCard_linearCode, ZMod.card] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- Maximum dimension of a binary linear code of blocklength $3$ and minimum distance $2$ equals
$2$. -/
theorem maxLinearCodeDim_zmod2_three_two : maxLinearCodeDim (ZMod 2) 3 2 = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim (ZMod 2) 3 2
    rw [← hdim]
    have hle3 : Module.finrank (ZMod 2) S ≤ 3 := by
      simpa using Submodule.finrank_le S
    by_contra hgt
    have h3 : Module.finrank (ZMod 2) S = 3 := by omega
    have htop : S = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa using h3
    let e₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    have he₀_mem : e₀ ∈ S := by simp [htop]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have : e₀ 0 = 0 := congr_fun h0 0
      simp [e₀] at this
    have hdist := hasMinDistAtLeast_iff_hammingNorm.mp hS e₀ he₀_mem he₀_ne
    have hwt : hammingNorm e₀ = 1 := by decide
    omega
  · simpa [finrank_parityCheckCode] using
      hasMinDistAtLeast_parityCheckCode.finrank_le_maxLinearCodeDim

/-- Maximum size $A_2^{\mathrm{Lin}}(3, 2)$ of a binary linear code of blocklength $3$ and minimum
distance $2$ equals $4$. -/
theorem maxLinearCodeSize_zmod2_three_two : maxLinearCodeSize (ZMod 2) 3 2 = 4 := by
  rw [maxLinearCodeSize_eq_pow_maxLinearCodeDim, maxLinearCodeDim_zmod2_three_two, ZMod.card]
  rfl

/-- Concrete intended-domain non-vacuity witness: at blocklength $n = 3$, minimum distance
$d = 2$, and hierarchy level $\ell = 3$ over $\mathbb{F}_2$, there exists a feasible Krawtchouk
pseudoprobability assignment that is not a subspace probability distribution. -/
theorem exists_not_integral_zmod2_three_two :
    ∃ p : LinearCode (ZMod 2) (Fin 3) → ℝ,
      IsKrawtchoukPseudoprobOrigFeasible 2 3 p ∧ ¬ IsSubspaceProbDist p := by
  have hk₀ : 2 ≤ maxLinearCodeDim (ZMod 2) 3 2 := by rw [maxLinearCodeDim_zmod2_three_two]
  obtain ⟨p, hp, -, hni, -⟩ := exists_not_integral_krawtchoukPseudoprobOrig 3 hk₀
  exact ⟨p, hp, hni⟩

/-- Concrete witness that the rate of the $[3, 2, 2]_2$ parity-check code is $2/3 \neq 2$,
demonstrating that the rate of a linear code of blocklength $n$ is $\dim_F(C)/n$ rather than
$\dim_F(C)$. -/
theorem codeRate_parityCheckCode_ne_finrank :
    codeRate (ZMod 2) (parityCheckCode : Set (Fin 3 → ZMod 2)) ≠
      (Module.finrank (ZMod 2) parityCheckCode : ℝ) := by
  rw [codeRate_linearCode, finrank_parityCheckCode]
  norm_num

/-- One-dimensional subspace of `parityCheckCode` spanned by $(1, 1, 0) \in \mathbb{F}_2^3$. -/
def parityCheckLine : LinearCode (ZMod 2) (Fin 3) :=
  Submodule.span (ZMod 2) {fun i : Fin 3 ↦ if (i : ℕ) < 2 then 1 else 0}

theorem parityCheckLine_def :
    parityCheckLine =
      Submodule.span (ZMod 2) {fun i : Fin 3 ↦ if (i : ℕ) < 2 then 1 else 0} := by
  rfl

/-- `parityCheckLine` is a $1$-dimensional subspace contained in `parityCheckCode`. -/
theorem parityCheckLine_le_and_finrank :
    parityCheckLine ≤ parityCheckCode ∧ Module.finrank (ZMod 2) parityCheckLine = 1 := by
  rw [parityCheckLine_def]
  refine ⟨Submodule.span_le.mpr ?_, finrank_span_singleton ?_⟩
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_parityCheckCode]
    decide
  · intro h0
    have : (1 : ZMod 2) = 0 := congr_fun h0 0
    exact one_ne_zero this

/-- Three-point pseudoprobability formula with $|S|^\ell$ evaluated literally in each nonzero
subspace branch, assigning $1 - (\varepsilon - \varepsilon / |S|^\ell)$ to $S = T$,
$-\varepsilon / |S|^\ell$ to $S = T'$, and $\varepsilon$ to $S = \bot$. -/
noncomputable def literalNonintegralPseudoprob {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) (S : LinearCode F (Fin n)) : ℝ := by
  classical
  exact
    if S = T then 1 - (ε - ε / (Nat.card S : ℝ) ^ ℓ)
    else if S = T' then -(ε / (Nat.card S : ℝ) ^ ℓ)
    else if S = ⊥ then ε
    else 0

theorem literalNonintegralPseudoprob_def {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) (S : LinearCode F (Fin n)) :
    literalNonintegralPseudoprob T T' ℓ ε S = by
      classical
      exact
        if S = T then 1 - (ε - ε / (Nat.card S : ℝ) ^ ℓ)
        else if S = T' then -(ε / (Nat.card S : ℝ) ^ ℓ)
        else if S = ⊥ then ε
        else 0 := by
  rfl

@[simp]
theorem literalNonintegralPseudoprob_self_left {F : Type*} [Field F] {n : ℕ}
    (T T' : LinearCode F (Fin n)) (ℓ : ℕ) (ε : ℝ) :
    literalNonintegralPseudoprob T T' ℓ ε T = 1 - (ε - ε / (Nat.card T : ℝ) ^ ℓ) := by
  classical simp [literalNonintegralPseudoprob]

@[simp]
theorem literalNonintegralPseudoprob_self_right {F : Type*} [Field F] {n : ℕ}
    {T T' : LinearCode F (Fin n)} (h : T' ≠ T) (ℓ : ℕ) (ε : ℝ) :
    literalNonintegralPseudoprob T T' ℓ ε T' = -(ε / (Nat.card T' : ℝ) ^ ℓ) := by
  classical simp [literalNonintegralPseudoprob, h]

@[simp]
theorem literalNonintegralPseudoprob_bot {F : Type*} [Field F] {n : ℕ}
    {T T' : LinearCode F (Fin n)} (hT : ⊥ ≠ T) (hT' : ⊥ ≠ T') (ℓ : ℕ) (ε : ℝ) :
    literalNonintegralPseudoprob T T' ℓ ε ⊥ = ε := by
  classical simp [literalNonintegralPseudoprob, hT, hT']

theorem literalNonintegralPseudoprob_of_ne {F : Type*} [Field F] {n : ℕ}
    {T T' S : LinearCode F (Fin n)} (hST : S ≠ T) (hST' : S ≠ T') (hS0 : S ≠ ⊥) (ℓ : ℕ)
    (ε : ℝ) :
    literalNonintegralPseudoprob T T' ℓ ε S = 0 := by
  classical simp [literalNonintegralPseudoprob, hST, hST', hS0]

/-- On the $[3, 2, 2]_2$ code $T =$ `parityCheckCode` of maximum dimension $k_0 = 2$ and its
$1$-dimensional subspace $T' =$ `parityCheckLine` at level $\ell = 3$ and $\varepsilon = 1/2$,
using $|S|^\ell = |T|^\ell$ literally in the $S = T$ branch yields total weight $121/128 \neq 1$,
violating normalization and hence feasibility. -/
theorem sum_literalNonintegralPseudoprob_ne_one :
    (∑ S : LinearCode (ZMod 2) (Fin 3),
        literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2) S) = 121 / 128 ∧
      (∑ S : LinearCode (ZMod 2) (Fin 3),
        literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2) S) ≠ 1 ∧
      ¬ IsKrawtchoukPseudoprobOrigFeasible 2 3
        (literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2)) ∧
      ¬ IsKrawtchoukPseudoprobDimFeasible 2 3
        (literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2)) := by
  classical
  have hdimT := finrank_parityCheckCode
  have hdimT' := parityCheckLine_le_and_finrank.2
  have hdim0 : Module.finrank (ZMod 2) (⊥ : LinearCode (ZMod 2) (Fin 3)) = 0 := by simp
  have hT'neT : parityCheckLine ≠ parityCheckCode := fun h ↦ by rw [h] at hdimT'; omega
  have h0neT : (⊥ : LinearCode (ZMod 2) (Fin 3)) ≠ parityCheckCode := fun h ↦ by
    rw [h] at hdim0; omega
  have h0neT' : (⊥ : LinearCode (ZMod 2) (Fin 3)) ≠ parityCheckLine := fun h ↦ by
    rw [h] at hdim0; omega
  have hcardT : Nat.card parityCheckCode = 4 := by
    rw [natCard_linearCode, hdimT, ZMod.card]; rfl
  have hcardT' : Nat.card parityCheckLine = 2 := by
    rw [natCard_linearCode, hdimT', ZMod.card]; rfl
  have hsum :
      (∑ S : LinearCode (ZMod 2) (Fin 3),
          literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2) S) =
        121 / 128 := by
    have hsub :
        ({parityCheckCode, parityCheckLine, ⊥} : Finset (LinearCode (ZMod 2) (Fin 3))) ⊆
          Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hT'neT.symm, h0neT.symm]),
        Finset.sum_insert (by simp [h0neT'.symm]), Finset.sum_singleton,
        literalNonintegralPseudoprob_self_left,
        literalNonintegralPseudoprob_self_right hT'neT,
        literalNonintegralPseudoprob_bot h0neT h0neT', hcardT, hcardT']
      norm_num
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      exact literalNonintegralPseudoprob_of_ne hS.1 hS.2.1 hS.2.2 3 (1 / 2)
  have hne :
      (∑ S : LinearCode (ZMod 2) (Fin 3),
          literalNonintegralPseudoprob parityCheckCode parityCheckLine 3 (1 / 2) S) ≠ 1 := by
    rw [hsum]; norm_num
  refine ⟨hsum, hne, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isKrawtchoukPseudoprobOrigFeasible_def] at h
    exact hne h.1
  · rw [isKrawtchoukPseudoprobDimFeasible_def] at h
    exact hne h.1

end ConcreteBinaryWitness

end Papers.arxiv_2211_01248
