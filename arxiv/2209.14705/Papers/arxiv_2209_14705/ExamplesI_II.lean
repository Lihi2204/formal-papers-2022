module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14705.Kinetics

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples I and II: Reversible Feedback Cycles and *E. coli* Carbon Metabolism

Formalizes Sections 9.1 (Example I: reversible feedback cycles) and 9.2 (Example II: glyoxylate
cycle vs. tricarboxylic acid cycle in *E. coli*) of Nicola Vassena, *"Structural conditions for
saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (SIAM J. Appl. Dyn.
Syst. 22(3), 1639–1672, 2023), under standard Lean axioms.

## Main declarations
- Example I ($M = 1$): `feedbackCycleOneNetwork`, `feedbackCycleOne_isPosEquilibriumRate`,
  `feedbackCycleOne_isSNPair`, `feedbackCycleOne_saddleNode`, `feedbackCycleOne_michaelisMenten`.
- Example I ($M = n + 2 \ge 2$): `feedbackCycleNetwork`, `feedbackCycle_isPosEquilibriumRate`,
  `feedbackCycleJ1`, `feedbackCycleJ2`, `feedbackCycle_cs_eq`, `feedbackCycle_nonzeroCS_iff`,
  `feedbackCycle_isMinimalDistance`, `feedbackCycleJp`, `feedbackCycle_isSNPair`,
  `feedbackCycle_behaviorPoly_eq`, `feedbackCycle_saddleNode`, `feedbackCycleMMA`,
  `feedbackCycleMMB`, `feedbackCycleJacOne`, `feedbackCycleJacOne_isSN1`,
  `feedbackCycle_michaelisMenten_bifurcation`.
- Example II (*E. coli*): `ecoliNetwork`, `ecoliRate`, `ecoli_isPosEquilibriumRate`, `ecoliJ1`,
  `ecoliJ2`, `ecoliJp`, `ecoli_isSNPair`, `ecoli_saddleNode_monotone`,
  `ecoli_saddleNode_michaelisMenten`.

## Source correspondence (`VassenSN_revised.tex`, `arXiv:2209.14705`)
- Section 9.1 (`\label{ex1}`, L500–560): reversible feedback cycle family, Child Selection
  classification, SN-pair structure, and explicit Michaelis–Menten bifurcation at
  $(\bar{x}, \bar{r}, \bar{r}') = (\mathbf{1}, \mathbf{4}, \mathbf{1})$ for every reaction.
- Section 9.2 (`\label{ex2}`, L562–627, `ecoli.png`): 9-species, 13-reaction metabolic network,
  equilibrium constraints `\eqref{eqcyc}`, distance-1 SN-pair on *Isocitrate* ($A$), monotone
  chemical saddle-node bifurcation, and Michaelis–Menten bifurcation when
  $\bar{r}_4 \neq \bar{r}_8$ (equivalently $\bar{r}_1 \neq \bar{r}_2$).

## Formalization notes
In Section 9.1 (`VassenSN_revised.tex` L554), for $f_1(x_1) = 16 x_1 / (1 + 3 x_1)$ and
$f_2(x_1) = 256 (x_1 / (1 + 7 x_1))^2$, the exact second-derivative difference at $x_1 = 1$ is
$f_1''(1) - f_2''(1) = -3/2 - (-13/8) = 1/8 \neq 0$ (opposite sign from $-1/8$, so `(SN3)` still
holds).
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Polynomial Set Topology
open scoped ContDiff Matrix

section ExampleIOneSpecies

/-- Single-species autocatalytic cycle $m_0 \rightleftarrows 2m_0$ (`M = 1` case of Example I):
reaction `0` is $m_0 \to 2m_0$ and reaction `1` is $2m_0 \to m_0$. -/
@[expose] def feedbackCycleOneNetwork : ChemicalNetwork (Fin 1) (Fin 2) where
  reactantCoeff := ![![1], ![2]]
  productCoeff := ![![2], ![1]]
  reactantCoeff_nonneg j m := by fin_cases j <;> (fin_cases m; norm_num)
  productCoeff_nonneg j m := by fin_cases j <;> (fin_cases m; norm_num)

theorem feedbackCycleOne_stoichMatrix (m : Fin 1) (j : Fin 2) :
    feedbackCycleOneNetwork.stoichMatrix m j = if j = 0 then 1 else -1 := by
  fin_cases m; fin_cases j <;> (simp [feedbackCycleOneNetwork]; norm_num)

/-- Any constant positive rate `fun _ ↦ c` (`0 < c`) is an equilibrium rate for `M = 1`. -/
theorem feedbackCycleOne_isPosEquilibriumRate {c : ℝ} (hc : 0 < c) :
    feedbackCycleOneNetwork.IsPosEquilibriumRate (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, ?_⟩
  ext m; fin_cases m
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, feedbackCycleOneNetwork]; ring

/-- First Child Selection $\mathbf{J}_1(m_0) = 0$ on `feedbackCycleOneNetwork`. -/
@[expose] def feedbackCycleOneJ1 : ChildSelection feedbackCycleOneNetwork where
  toFun := ![0]
  injective' _a _b _ := Subsingleton.elim _a _b
  reactant' m := by fin_cases m; simp [feedbackCycleOneNetwork]

/-- Second Child Selection $\mathbf{J}_2(m_0) = 1$ on `feedbackCycleOneNetwork`. -/
@[expose] def feedbackCycleOneJ2 : ChildSelection feedbackCycleOneNetwork where
  toFun := ![1]
  injective' _a _b _ := Subsingleton.elim _a _b
  reactant' m := by fin_cases m; simp [feedbackCycleOneNetwork]

private lemma feedbackCycleOneJ1_zero : feedbackCycleOneJ1 0 = 0 := rfl
private lemma feedbackCycleOneJ2_zero : feedbackCycleOneJ2 0 = 1 := rfl

private lemma feedbackCycleOne_behaviorCoeff_J1 : behaviorCoeff feedbackCycleOneJ1 = 1 := by
  rw [behaviorCoeff_def, Matrix.det_eq_elem_of_subsingleton _ 0, stoichSubmatrix_apply,
    feedbackCycleOneJ1_zero, feedbackCycleOne_stoichMatrix]; norm_num

private lemma feedbackCycleOne_behaviorCoeff_J2 : behaviorCoeff feedbackCycleOneJ2 = -1 := by
  rw [behaviorCoeff_def, Matrix.det_eq_elem_of_subsingleton _ 0, stoichSubmatrix_apply,
    feedbackCycleOneJ2_zero, feedbackCycleOne_stoichMatrix]; norm_num

private lemma feedbackCycleOne_csDist : csDist feedbackCycleOneJ1 feedbackCycleOneJ2 = 1 := by
  have hf : (Finset.univ.filter fun m : Fin 1 ↦
      feedbackCycleOneJ1 m ≠ feedbackCycleOneJ2 m) = {0} := by decide
  rw [csDist_def, hf, Finset.card_singleton]

/-- `(feedbackCycleOneJ1, feedbackCycleOneJ2)` forms a distance-1 SN-pair on `Fin 1`. -/
theorem feedbackCycleOne_isSNPair : IsSNPair feedbackCycleOneJ1 feedbackCycleOneJ2 := by
  have h1 : IsNonzeroCS feedbackCycleOneJ1 := by
    change behaviorCoeff _ ≠ 0; rw [feedbackCycleOne_behaviorCoeff_J1]; norm_num
  have h2 : IsNonzeroCS feedbackCycleOneJ2 := by
    change behaviorCoeff _ ≠ 0; rw [feedbackCycleOne_behaviorCoeff_J2]; norm_num
  let Jp : PartialChildSelection feedbackCycleOneNetwork 0 :=
    ⟨fun ⟨n, hn⟩ ↦ absurd (Subsingleton.elim n 0) hn,
      fun ⟨n, hn⟩ ↦ absurd (Subsingleton.elim n 0) hn,
      fun ⟨n, hn⟩ ↦ absurd (Subsingleton.elim n 0) hn⟩
  have hbeta : partialBehaviorCoeff Jp ≠ 0 := by
    rw [partialBehaviorCoeff_def,
      @Matrix.det_isEmpty _ _ _ _ _ ⟨fun ⟨n, hn⟩ ↦ hn (Subsingleton.elim n 0)⟩]
    exact one_ne_zero
  refine ⟨isMinimalDistance_of_dist_eq_one h1 h2 feedbackCycleOne_csDist, ?_,
    0, Jp, by decide, hbeta, fun ⟨n, hn⟩ ↦ absurd (Subsingleton.elim n 0) hn⟩
  rw [feedbackCycleOne_behaviorCoeff_J1, feedbackCycleOne_behaviorCoeff_J2]; norm_num

/-- Monotone chemical saddle-node bifurcation for `feedbackCycleOneNetwork` along either reaction
`η = 0` or `η = 1`. -/
theorem feedbackCycleOne_saddleNode (η : Fin 2) :
    ∃ (f : Fin 2 → (Fin 1 → ℝ) → ℝ → ℝ) (xbar : Fin 1 → ℝ) (lamStar : ℝ)
      (κ : ℕ) (v w : Fin 1 → ℝ),
      xbar ∈ posOrthant (Fin 1) ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : Fin 2,
        feedbackCycleOneNetwork.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : Fin 2, j ≠ η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation
        (fun x lam ↦ feedbackCycleOneNetwork.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant (Fin 1) ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  have hrbar := feedbackCycleOne_isPosEquilibriumRate one_pos
  fin_cases η
  · exact crn_saddleNode_of_isSNPair feedbackCycleOne_isSNPair ⟨_, hrbar⟩ (mStar := 0) rfl
      (by decide)
  · exact crn_saddleNode_of_isSNPair feedbackCycleOne_isSNPair.symm ⟨_, hrbar⟩ (mStar := 0) rfl
      (by decide)

private lemma feedbackCycleOne_reactantCoeff (j : Fin 2) :
    feedbackCycleOneNetwork.reactantCoeff j 0 = if j.1 = 0 then 1 else 2 := by
  fin_cases j <;> rfl

/-- Explicit Michaelis–Menten saddle-node bifurcation for `feedbackCycleOneNetwork` at constant
equilibrium flux `fun _ ↦ c` (`0 < c`). -/
theorem feedbackCycleOne_michaelisMenten {c : ℝ} (hc : 0 < c) (η : Fin 2) :
    ∃ (xbar : Fin 1 → ℝ) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 1 → ℝ) (κ : ℕ) (v w : Fin 1 → ℝ),
      xbar ∈ posOrthant (Fin 1) ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧
      HasSaddleNodeBifurcation (michaelisMentenDrift feedbackCycleOneNetwork a b η 0)
        (posOrthant (Fin 1) ×ˢ Ioi (0 : ℝ)) xbar (b η 0) κ v w := by
  fin_cases η
  · refine michaelisMenten_saddleNode_of_dist_one feedbackCycleOne_isSNPair
      feedbackCycleOne_csDist (mStar := 0) feedbackCycleOneJ1_zero feedbackCycleOneJ2_zero
      (by decide) (feedbackCycleOne_isPosEquilibriumRate hc) (fun heq ↦ ?_)
    rw [feedbackCycleOne_behaviorCoeff_J1, feedbackCycleOne_behaviorCoeff_J2,
      feedbackCycleOne_reactantCoeff, feedbackCycleOne_reactantCoeff] at heq
    norm_num at heq; field_simp [hc.ne'] at heq; norm_num at heq
  · refine michaelisMenten_saddleNode_of_dist_one feedbackCycleOne_isSNPair.symm
      ((csDist_comm _ _).trans feedbackCycleOne_csDist) (mStar := 0)
      feedbackCycleOneJ2_zero feedbackCycleOneJ1_zero (by decide)
      (feedbackCycleOne_isPosEquilibriumRate hc) (fun heq ↦ ?_)
    rw [feedbackCycleOne_behaviorCoeff_J1, feedbackCycleOne_behaviorCoeff_J2,
      feedbackCycleOne_reactantCoeff, feedbackCycleOne_reactantCoeff] at heq
    norm_num at heq; field_simp [hc.ne'] at heq; norm_num at heq

end ExampleIOneSpecies

section ExampleIGeneralCycle

private lemma mod_one_cycle (n : ℕ) : 1 % (2 * (n + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
private lemma val_one_cycle (n : ℕ) : ((1 : Fin (2 * (n + 2))) : ℕ) = 1 := by rw [Fin.val_one]

private lemma sum_fin_mul_ite_val (M : ℕ) (f : Fin M → ℝ) (a : ℕ) (ha : a < M) (c : ℝ) :
    (∑ r : Fin M, f r * if r.1 = a then c else 0) = f ⟨a, ha⟩ * c := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro r _ hr; simp [show r.1 ≠ a from fun h ↦ hr (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_ite_val (M a : ℕ) (ha : a < M) (c : ℝ) :
    (∑ r : Fin M, if r.1 = a then c else 0) = c := by
  simpa using sum_fin_mul_ite_val M (fun _ ↦ (1 : ℝ)) a ha c

private lemma sum_fin_sub_succ {N : ℕ} (δ : ℕ → ℝ) :
    (∑ k : Fin N, (δ (k.1 + 1) - δ k.1)) = δ N - δ 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma sum_fin_sub_pred {N : ℕ} (δ : ℕ → ℝ) :
    (∑ k : Fin N, (δ k.1 - δ (k.1 + 1))) = δ 0 - δ N := by
  have h : (∑ k : Fin N, (δ k.1 - δ (k.1 + 1))) = -∑ k : Fin N, (δ (k.1 + 1) - δ k.1) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, sum_fin_sub_succ]; ring

/-- Reactant stoichiometric coefficient $s^j_m$ for the general reversible feedback cycle
`feedbackCycleNetwork n` of length $M = n + 2$. -/
@[expose] def feedbackCycleReactant (n : ℕ) (j : Fin (2 * (n + 2))) (m : Fin (n + 2)) : ℝ :=
  if m.1 = j.1 / 2 then (if j.1 = 1 then 2 else 1) else 0

/-- Product stoichiometric coefficient $\tilde{s}^j_m$ for `feedbackCycleNetwork n`.
Reaction `2 * i` is $m_i \to m_{i+1}$ ($i < n + 1$) or $m_{n+1} \to 2m_0$ ($i = n + 1$);
reaction `2 * i + 1` is $2m_0 \to m_{n+1}$ ($i = 0$) or $m_i \to m_{i-1}$ ($i > 0$). -/
@[expose] def feedbackCycleProduct (n : ℕ) (j : Fin (2 * (n + 2))) (m : Fin (n + 2)) : ℝ :=
  if j.1 % 2 = 0 then
    if j.1 / 2 = n + 1 then (if m.1 = 0 then 2 else 0)
    else (if m.1 = j.1 / 2 + 1 then 1 else 0)
  else
    if j.1 / 2 = 0 then (if m.1 = n + 1 then 1 else 0)
    else (if m.1 = j.1 / 2 - 1 then 1 else 0)

/-- General reversible feedback cycle of length $M = n + 2 \ge 2$ (`VassenSN_revised.tex`,
Section 9.1): $M$ species `Fin (n + 2)` and $2M$ reactions `Fin (2 * (n + 2))`. -/
@[expose] def feedbackCycleNetwork (n : ℕ) :
    ChemicalNetwork (Fin (n + 2)) (Fin (2 * (n + 2))) where
  reactantCoeff := feedbackCycleReactant n
  productCoeff := feedbackCycleProduct n
  reactantCoeff_nonneg j m := by dsimp [feedbackCycleReactant]; split_ifs <;> norm_num
  productCoeff_nonneg j m := by dsimp [feedbackCycleProduct]; split_ifs <;> norm_num

@[simp] theorem feedbackCycleNetwork_reactantCoeff (n : ℕ) (j : Fin (2 * (n + 2)))
    (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).reactantCoeff j m = feedbackCycleReactant n j m := rfl

@[simp] theorem feedbackCycleNetwork_productCoeff (n : ℕ) (j : Fin (2 * (n + 2)))
    (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).productCoeff j m = feedbackCycleProduct n j m := rfl

theorem feedbackCycleNetwork_isReactant_iff (n : ℕ) (j : Fin (2 * (n + 2)))
    (m : Fin (n + 2)) : (feedbackCycleNetwork n).IsReactant j m ↔ m.1 = j.1 / 2 := by
  rw [ChemicalNetwork.isReactant_iff, feedbackCycleNetwork_reactantCoeff, feedbackCycleReactant]
  split_ifs with hm hj <;> simp [hm]

private lemma feedbackCycle_stoich_even_lt (n : ℕ) {k : ℕ} (hk : k < n + 1) (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k, by omega⟩ =
      (if m.1 = k + 1 then 1 else 0) - (if m.1 = k then 1 else 0) := by
  simp only [ChemicalNetwork.stoichMatrix_apply, feedbackCycleNetwork_productCoeff,
    feedbackCycleNetwork_reactantCoeff, feedbackCycleProduct, feedbackCycleReactant,
    show (⟨2 * k, by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 by dsimp; omega,
    show (⟨2 * k, by omega⟩ : Fin (2 * (n + 2))).1 / 2 = k by dsimp; omega,
    show (⟨2 * k, by omega⟩ : Fin (2 * (n + 2))).1 ≠ 1 by dsimp; omega,
    show k ≠ n + 1 by omega, ↓reduceIte]

private lemma feedbackCycle_stoich_even_last (n : ℕ) (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).stoichMatrix m ⟨2 * (n + 1), by omega⟩ =
      (if m.1 = 0 then 2 else 0) - (if m.1 = n + 1 then 1 else 0) := by
  simp only [ChemicalNetwork.stoichMatrix_apply, feedbackCycleNetwork_productCoeff,
    feedbackCycleNetwork_reactantCoeff, feedbackCycleProduct, feedbackCycleReactant,
    show (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 by dsimp; omega,
    show (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 2))).1 / 2 = n + 1 by dsimp; omega,
    show (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 2))).1 ≠ 1 by dsimp; omega, ↓reduceIte]

private lemma feedbackCycle_stoich_odd_zero (n : ℕ) (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).stoichMatrix m ⟨1, by omega⟩ =
      (if m.1 = n + 1 then 1 else 0) - (if m.1 = 0 then 2 else 0) := by
  simp only [ChemicalNetwork.stoichMatrix_apply, feedbackCycleNetwork_productCoeff,
    feedbackCycleNetwork_reactantCoeff, feedbackCycleProduct, feedbackCycleReactant]; norm_num

private lemma feedbackCycle_stoich_odd_pos (n : ℕ) {k : ℕ} (hk0 : 0 < k) (hk : k < n + 2)
    (m : Fin (n + 2)) :
    (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k + 1, by omega⟩ =
      (if m.1 = k - 1 then 1 else 0) - (if m.1 = k then 1 else 0) := by
  simp only [ChemicalNetwork.stoichMatrix_apply, feedbackCycleNetwork_productCoeff,
    feedbackCycleNetwork_reactantCoeff, feedbackCycleProduct, feedbackCycleReactant,
    show (⟨2 * k + 1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 ≠ 0 by dsimp; omega,
    show (⟨2 * k + 1, by omega⟩ : Fin (2 * (n + 2))).1 / 2 = k by dsimp; omega,
    show k ≠ 0 by omega,
    show (⟨2 * k + 1, by omega⟩ : Fin (2 * (n + 2))).1 ≠ 1 by dsimp; omega, ↓reduceIte]

private def feedbackCycleReactionEquiv (n : ℕ) : Fin (n + 2) × Fin 2 ≃ Fin (2 * (n + 2)) :=
  ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩,
    fun j ↦ (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩),
    fun ⟨⟨k, hk⟩, ⟨b, hb⟩⟩ ↦ by ext <;> dsimp <;> omega, fun j ↦ by ext; dsimp; omega⟩

private lemma feedbackCycle_sum_reactions (n : ℕ) (f : Fin (2 * (n + 2)) → ℝ) :
    ∑ j : Fin (2 * (n + 2)), f j =
      ∑ k : Fin (n + 2), (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  rw [← (feedbackCycleReactionEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]; rfl

/-- Constant positive flux `fun _ ↦ c` (`0 < c`) is a positive equilibrium rate vector for
`feedbackCycleNetwork n`. -/
theorem feedbackCycle_isPosEquilibriumRate (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (feedbackCycleNetwork n).IsPosEquilibriumRate (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, ?_⟩
  ext m; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← Finset.sum_mul, feedbackCycle_sum_reactions, Finset.sum_add_distrib]
  let δ : ℕ → ℝ := fun a ↦ if m.1 = a then 1 else 0
  have heven : ∑ k : Fin (n + 2), (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.1, by omega⟩ =
      (if m.1 = 0 then 2 else 0) - δ 0 := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin (n + 1),
        (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.castSucc.1, by omega⟩ =
          δ (k.1 + 1) - δ k.1 := fun k ↦ by
      simpa only [Fin.val_castSucc] using feedbackCycle_stoich_even_lt n k.2 m
    simp_rw [hcast, sum_fin_sub_succ]
    rw [show (⟨2 * (Fin.last (n + 1)).1, by omega⟩ : Fin (2 * (n + 2))) =
      ⟨2 * (n + 1), by omega⟩ from rfl, feedbackCycle_stoich_even_last]; ring
  have hodd : ∑ k : Fin (n + 2), (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.1 + 1, by omega⟩ =
      δ 0 - (if m.1 = 0 then 2 else 0) := by
    rw [Fin.sum_univ_succ]
    have hsucc : ∀ k : Fin (n + 1),
        (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.succ.1 + 1, by omega⟩ =
          δ k.1 - δ (k.1 + 1) := fun k ↦ by
      simpa only [Fin.val_succ, Nat.add_sub_cancel] using
        feedbackCycle_stoich_odd_pos n (by simp) k.succ.2 m
    simp_rw [hsucc, sum_fin_sub_pred]
    rw [show (⟨2 * (0 : Fin (n + 2)).1 + 1, by omega⟩ : Fin (2 * (n + 2))) = ⟨1, by omega⟩ from
      rfl, feedbackCycle_stoich_odd_zero]; ring
  rw [heven, hodd]; ring

/-- Forward Child Selection $\mathbf{J}_1(m_i) = 2i$ on `feedbackCycleNetwork n`. -/
@[expose] def feedbackCycleJ1 (n : ℕ) : ChildSelection (feedbackCycleNetwork n) where
  toFun m := ⟨2 * m.1, by omega⟩
  injective' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  reactant' m := (feedbackCycleNetwork_isReactant_iff n _ m).mpr (by dsimp; omega)

/-- Backward Child Selection $\mathbf{J}_2(m_i) = 2i + 1$ on `feedbackCycleNetwork n`. -/
@[expose] def feedbackCycleJ2 (n : ℕ) : ChildSelection (feedbackCycleNetwork n) where
  toFun m := ⟨2 * m.1 + 1, by omega⟩
  injective' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  reactant' m := (feedbackCycleNetwork_isReactant_iff n _ m).mpr (by dsimp; omega)

@[simp] theorem feedbackCycleJ1_apply (n : ℕ) (m : Fin (n + 2)) :
    (feedbackCycleJ1 n m).1 = 2 * m.1 := rfl

@[simp] theorem feedbackCycleJ2_apply (n : ℕ) (m : Fin (n + 2)) :
    (feedbackCycleJ2 n m).1 = 2 * m.1 + 1 := rfl

/-- Every Child Selection of `feedbackCycleNetwork n` chooses at each species $m$ either
$\mathbf{J}_1(m)$ or $\mathbf{J}_2(m)$. -/
theorem feedbackCycle_cs_eq (n : ℕ) (J : ChildSelection (feedbackCycleNetwork n))
    (m : Fin (n + 2)) : J m = feedbackCycleJ1 n m ∨ J m = feedbackCycleJ2 n m := by
  have hm := (feedbackCycleNetwork_isReactant_iff n (J m) m).mp (J.isReactant m)
  rcases (by omega : (J m).1 = 2 * m.1 ∨ (J m).1 = 2 * m.1 + 1) with h1 | h2
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Fin.ext h2)

private lemma det_updateRow_add_univ_sum {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (A.updateRow 0 (fun c ↦ ∑ r : Fin (m + 1), A r c)).det = A.det := by
  have hrow : (fun c ↦ ∑ r : Fin (m + 1), A r c) = ∑ r : Fin (m + 1), (1 : ℝ) • A r := by
    ext c; rw [Finset.sum_apply]; simp
  rw [hrow, Matrix.det_updateRow_sum, one_smul]

/-- $\alpha_{\mathbf{J}_1} = (-1)^{n + 1} = (-1)^{M - 1}$ for `feedbackCycleNetwork n`. -/
theorem feedbackCycle_behaviorCoeff_J1 (n : ℕ) :
    behaviorCoeff (feedbackCycleJ1 n) = (-1 : ℝ) ^ (n + 1) := by
  rw [behaviorCoeff_def]
  let A := stoichSubmatrix (feedbackCycleJ1 n)
  rw [← det_updateRow_add_univ_sum A, Matrix.det_succ_row_zero]
  have hrow0 : ∀ c : Fin (n + 2),
      (A.updateRow 0 (fun c ↦ ∑ r : Fin (n + 2), A r c)) 0 c =
        if c.1 = n + 1 then 1 else 0 := fun c ↦ by
    rw [Matrix.updateRow_self]
    by_cases hc : c.1 = n + 1
    · simp only [hc, ↓reduceIte]
      have hcol : ∀ r : Fin (n + 2), A r c =
          (if r.1 = 0 then 2 else 0) - (if r.1 = n + 1 then 1 else 0) := fun r ↦ by
        rw [show A r c = (feedbackCycleNetwork n).stoichMatrix r (feedbackCycleJ1 n c) from rfl,
          show feedbackCycleJ1 n c = ⟨2 * (n + 1), by omega⟩ from Fin.ext (by simp [hc]),
          feedbackCycle_stoich_even_last]
      simp_rw [hcol, Finset.sum_sub_distrib, sum_fin_ite_val (n + 2) 0 (Nat.zero_lt_succ _) 2,
        sum_fin_ite_val (n + 2) (n + 1) (Nat.lt_succ_self _) 1]; norm_num
    · have hclt : c.1 < n + 1 := by have := c.2; omega
      simp only [hc, ↓reduceIte]
      have hcol : ∀ r : Fin (n + 2), A r c =
          (if r.1 = c.1 + 1 then 1 else 0) - (if r.1 = c.1 then 1 else 0) := fun r ↦
        feedbackCycle_stoich_even_lt n hclt r
      simp_rw [hcol, Finset.sum_sub_distrib, sum_fin_ite_val (n + 2) (c.1 + 1) (by omega) 1,
        sum_fin_ite_val (n + 2) c.1 c.2 1, sub_self]
  let cLast : Fin (n + 2) := Fin.last (n + 1)
  rw [Finset.sum_eq_single cLast]
  · rw [hrow0 cLast]; simp only [show cLast.1 = n + 1 from rfl, ↓reduceIte, mul_one]
    let B := (A.updateRow 0 (fun c ↦ ∑ r : Fin (n + 2), A r c)).submatrix
      Fin.succ cLast.succAbove
    have hupper : B.IsUpperTriangular := fun r c hcr ↦ by
      dsimp only [B]
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_last]
      change (feedbackCycleNetwork n).stoichMatrix r.succ ⟨2 * c.1, by omega⟩ = 0
      rw [feedbackCycle_stoich_even_lt n c.2]; have hc_lt : c.1 < r.1 := hcr
      simp [Fin.val_succ, show r.1 ≠ c.1 by omega, show r.1 + 1 ≠ c.1 by omega]
    have hBdet : B.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hupper]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      dsimp only [B]
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_last]
      change (feedbackCycleNetwork n).stoichMatrix r.succ ⟨2 * r.1, by omega⟩ = 1
      rw [feedbackCycle_stoich_even_lt n r.2]; simp [Fin.val_succ]
    change (-1 : ℝ) ^ (n + 1) * B.det = (-1 : ℝ) ^ (n + 1); rw [hBdet, mul_one]
  · intro c _ hc; have h : c.1 ≠ n + 1 := fun h ↦ hc (Fin.ext h)
    simp only [hrow0 c, h, ↓reduceIte, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ cLast) hnot

/-- $\alpha_{\mathbf{J}_2} = (-1)^{n + 2} = (-1)^M$ for `feedbackCycleNetwork n`. -/
theorem feedbackCycle_behaviorCoeff_J2 (n : ℕ) :
    behaviorCoeff (feedbackCycleJ2 n) = (-1 : ℝ) ^ (n + 2) := by
  rw [behaviorCoeff_def]
  let A := stoichSubmatrix (feedbackCycleJ2 n)
  rw [← det_updateRow_add_univ_sum A, Matrix.det_succ_row_zero]
  have hrow0 : ∀ c : Fin (n + 2),
      (A.updateRow 0 (fun c ↦ ∑ r : Fin (n + 2), A r c)) 0 c =
        if c.1 = 0 then -1 else 0 := fun c ↦ by
    rw [Matrix.updateRow_self]
    by_cases hc : c.1 = 0
    · simp only [hc, ↓reduceIte]
      have hcol : ∀ r : Fin (n + 2), A r c =
          (if r.1 = n + 1 then 1 else 0) - (if r.1 = 0 then 2 else 0) := fun r ↦ by
        rw [show A r c = (feedbackCycleNetwork n).stoichMatrix r (feedbackCycleJ2 n c) from rfl,
          show feedbackCycleJ2 n c = ⟨1, by omega⟩ from Fin.ext (by simp [hc]),
          feedbackCycle_stoich_odd_zero]
      simp_rw [hcol, Finset.sum_sub_distrib,
        sum_fin_ite_val (n + 2) (n + 1) (Nat.lt_succ_self _) 1,
        sum_fin_ite_val (n + 2) 0 (Nat.zero_lt_succ _) 2]; norm_num
    · have hc0 : 0 < c.1 := Nat.pos_of_ne_zero hc
      simp only [hc, ↓reduceIte]
      have hcol : ∀ r : Fin (n + 2), A r c =
          (if r.1 = c.1 - 1 then 1 else 0) - (if r.1 = c.1 then 1 else 0) := fun r ↦
        feedbackCycle_stoich_odd_pos n hc0 c.2 r
      simp_rw [hcol, Finset.sum_sub_distrib, sum_fin_ite_val (n + 2) (c.1 - 1) (by omega) 1,
        sum_fin_ite_val (n + 2) c.1 c.2 1, sub_self]
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · rw [hrow0 0]; simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul]
    let B := (A.updateRow 0 (fun c ↦ ∑ r : Fin (n + 2), A r c)).submatrix
      Fin.succ (0 : Fin (n + 2)).succAbove
    have hupper : B.IsUpperTriangular := fun r c hcr ↦ by
      dsimp only [B]
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_zero]
      change (feedbackCycleNetwork n).stoichMatrix r.succ ⟨2 * c.succ.1 + 1, by omega⟩ = 0
      rw [feedbackCycle_stoich_odd_pos n (by simp) c.succ.2 r.succ]; have hc_lt : c.1 < r.1 := hcr
      simp [Fin.val_succ, show r.1 + 1 ≠ c.1 by omega, show r.1 ≠ c.1 by omega]
    have hBdet : B.det = (-1 : ℝ) ^ (n + 1) := by
      rw [Matrix.det_of_isUpperTriangular hupper]
      have hdiag : ∀ r : Fin (n + 1), B r r = -1 := fun r ↦ by
        dsimp only [B]
        rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_zero]
        change (feedbackCycleNetwork n).stoichMatrix r.succ ⟨2 * r.succ.1 + 1, by omega⟩ = -1
        rw [feedbackCycle_stoich_odd_pos n (by simp) r.succ.2 r.succ]; simp [Fin.val_succ]
      simp [hdiag]
    change (-1 : ℝ) * B.det = (-1 : ℝ) ^ (n + 2); rw [hBdet]; ring
  · intro c _ hc; have h : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
    simp only [hrow0 c, h, ↓reduceIte, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ (0 : Fin (n + 2))) hnot

private lemma exists_forward_backward_adjacent (n : ℕ)
    (J : ChildSelection (feedbackCycleNetwork n))
    (h1 : J ≠ feedbackCycleJ1 n) (h2 : J ≠ feedbackCycleJ2 n) :
    ∃ i : Fin (n + 2), J i = feedbackCycleJ1 n i ∧
      J ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ =
        feedbackCycleJ2 n ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
  by_contra hnot; push Not at hnot
  have himp : ∀ i : Fin (n + 2), J i = feedbackCycleJ1 n i →
      J ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ =
        feedbackCycleJ1 n ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := fun i hi ↦
    (feedbackCycle_cs_eq n J _).resolve_right (hnot i hi)
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 2), J a = feedbackCycleJ1 n a := by
    by_contra hall; push Not at hall
    exact h2 (DFunLike.ext _ _ fun m ↦ (feedbackCycle_cs_eq n J m).resolve_left (hall m))
  have hwalk : ∀ d : ℕ, J ⟨(a.1 + d) % (n + 2), Nat.mod_lt _ (by omega)⟩ =
      feedbackCycleJ1 n ⟨(a.1 + d) % (n + 2), Nat.mod_lt _ (by omega)⟩ := fun d ↦ by
    induction d with
    | zero =>
      rwa [show (⟨(a.1 + 0) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = a from
        Fin.ext (by simp [Nat.mod_eq_of_lt a.2])]
    | succ d ih =>
      convert himp _ ih using 2 <;> ext <;> dsimp <;>
        rw [Nat.add_mod ((a.1 + d) % (n + 2)) 1 (n + 2), Nat.mod_mod, ← Nat.add_mod, add_assoc]
  apply h1; refine DFunLike.ext _ _ fun m ↦ ?_
  have hm_eq : m = ⟨(a.1 + (m.1 + (n + 2) - a.1)) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
    ext; dsimp
    rw [show a.1 + (m.1 + (n + 2) - a.1) = m.1 + (n + 2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  rw [hm_eq]; exact hwalk (m.1 + (n + 2) - a.1)

/-- Only $\mathbf{J}_1$ and $\mathbf{J}_2$ are nonzero Child Selections of
`feedbackCycleNetwork n`. -/
theorem feedbackCycle_nonzeroCS_iff (n : ℕ) (J : ChildSelection (feedbackCycleNetwork n)) :
    IsNonzeroCS J ↔ J = feedbackCycleJ1 n ∨ J = feedbackCycleJ2 n := by
  constructor
  · intro hnz; by_contra hnot; push Not at hnot
    obtain ⟨i, hi1, hi2⟩ := exists_forward_backward_adjacent n J hnot.1 hnot.2
    let i' : Fin (n + 2) := ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩
    have hii' : i ≠ i' := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp [i'] at hv
      by_cases hil : i.1 < n + 1
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.1 = n + 1 by omega, Nat.mod_self] at hv; omega
    have hcol_sum : ∀ r : Fin (n + 2),
        stoichSubmatrix J r i + stoichSubmatrix J r i' = 0 := fun r ↦ by
      rw [stoichSubmatrix_apply, stoichSubmatrix_apply, hi1, hi2]
      by_cases hil : i.1 < n + 1
      · have hi'_val : i'.1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [show feedbackCycleJ1 n i = ⟨2 * i.1, by omega⟩ from rfl,
          show feedbackCycleJ2 n i' = ⟨2 * (i.1 + 1) + 1, by omega⟩ from
            Fin.ext (by simp [hi'_val]),
          feedbackCycle_stoich_even_lt n hil,
          feedbackCycle_stoich_odd_pos n (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]; ring
      · have hi_eq : i.1 = n + 1 := by omega
        have hi'_val : i'.1 = 0 := by dsimp [i']; rw [hi_eq, Nat.mod_self]
        rw [show feedbackCycleJ1 n i = ⟨2 * (n + 1), by omega⟩ from Fin.ext (by simp [hi_eq]),
          show feedbackCycleJ2 n i' = ⟨1, by omega⟩ from Fin.ext (by simp [hi'_val]),
          feedbackCycle_stoich_even_last, feedbackCycle_stoich_odd_zero]; ring
    exact hnz (by
      rw [behaviorCoeff_def, ← Matrix.det_updateCol_add_self (stoichSubmatrix J) hii']
      exact Matrix.det_eq_zero_of_column_eq_zero i fun r ↦ by
        rw [Matrix.updateCol_self]; exact hcol_sum r)
  · rintro (rfl | rfl)
    · change behaviorCoeff _ ≠ 0
      rw [feedbackCycle_behaviorCoeff_J1]; exact pow_ne_zero _ (by norm_num)
    · change behaviorCoeff _ ≠ 0
      rw [feedbackCycle_behaviorCoeff_J2]; exact pow_ne_zero _ (by norm_num)

/-- $d(\mathbf{J}_1, \mathbf{J}_2) = M = n + 2$. -/
theorem feedbackCycle_csDist (n : ℕ) :
    csDist (feedbackCycleJ1 n) (feedbackCycleJ2 n) = n + 2 := by
  rw [csDist_def]
  have hall : (Finset.univ.filter fun m : Fin (n + 2) ↦
      feedbackCycleJ1 n m ≠ feedbackCycleJ2 n m) = Finset.univ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [hall, Finset.card_fin]

/-- $\mathbf{J}_1$ and $\mathbf{J}_2$ are at minimal distance in `feedbackCycleNetwork n`. -/
theorem feedbackCycle_isMinimalDistance (n : ℕ) :
    IsMinimalDistance (feedbackCycleJ1 n) (feedbackCycleJ2 n) := by
  refine ⟨fun h ↦ by have := congrArg (fun J ↦ (J 0).1) h; simp at this,
    (feedbackCycle_nonzeroCS_iff n _).mpr (Or.inl rfl),
    (feedbackCycle_nonzeroCS_iff n _).mpr (Or.inr rfl), fun J₃ h13 h23 ↦ ?_⟩
  by_contra hnz
  rcases (feedbackCycle_nonzeroCS_iff n J₃).mp hnz with rfl | rfl
  · rw [csDist_comm] at h23; exact absurd h23 (lt_irrefl _)
  · exact absurd h13 (lt_irrefl _)

/-- Partial Child Selection $\mathbf{J}^{\vee 0}$ on species $m \neq 0$ choosing
$\mathbf{J}_1(m)$. -/
@[expose] def feedbackCycleJp (n : ℕ) : PartialChildSelection (feedbackCycleNetwork n) 0 where
  toFun m := feedbackCycleJ1 n m.1
  injective' _a _b h := Subtype.ext ((feedbackCycleJ1 n).injective h)
  reactant' m := (feedbackCycleJ1 n).isReactant m.1

/-- $\beta_{\mathbf{J}^{\vee 0}} = (-1)^{n + 1} \neq 0$ for `feedbackCycleJp n`. -/
theorem feedbackCycle_partialBehaviorCoeff_Jp (n : ℕ) :
    partialBehaviorCoeff (feedbackCycleJp n) = (-1 : ℝ) ^ (n + 1) := by
  let e : Fin (n + 1) ≃ {m : Fin (n + 2) // m ≠ 0} :=
    ⟨fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩,
      fun m ↦ ⟨m.1.1 - 1, by have hm0 : m.1.1 ≠ 0 := fun h ↦ m.2 (Fin.ext h); omega⟩,
      fun k ↦ Fin.ext (by simp),
      fun m ↦ Subtype.ext (Fin.ext (by
        have hm0 : m.1.1 ≠ 0 := fun h ↦ m.2 (Fin.ext h); dsimp; omega))⟩
  rw [partialBehaviorCoeff_def, ← Matrix.det_submatrix_equiv_self e]
  let B := (partialStoichSubmatrix (feedbackCycleJp n)).submatrix e e
  have hlower : B.IsLowerTriangular := fun r c hrc ↦ by
    dsimp only [B, e]; rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply]
    change (feedbackCycleNetwork n).stoichMatrix r.succ (feedbackCycleJ1 n c.succ) = 0
    have hr_lt : r.1 < c.1 := hrc
    by_cases hcn : c.1 < n
    · rw [show feedbackCycleJ1 n c.succ = ⟨2 * (c.1 + 1), by omega⟩ from rfl,
        feedbackCycle_stoich_even_lt n (by omega)]
      simp [Fin.val_succ, show r.1 ≠ c.1 + 1 by omega, show r.1 ≠ c.1 by omega]
    · have hc_eq : c.1 = n := by omega
      rw [show feedbackCycleJ1 n c.succ = ⟨2 * (n + 1), by omega⟩ from
          Fin.ext (by simp [hc_eq]), feedbackCycle_stoich_even_last]
      simp [Fin.val_succ, show r.1 ≠ n by omega]
  rw [Matrix.det_of_isLowerTriangular B hlower]
  have hdiag : ∀ r : Fin (n + 1), B r r = -1 := fun r ↦ by
    dsimp only [B, e]; rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply]
    change (feedbackCycleNetwork n).stoichMatrix r.succ (feedbackCycleJ1 n r.succ) = -1
    by_cases hrn : r.1 < n
    · rw [show feedbackCycleJ1 n r.succ = ⟨2 * (r.1 + 1), by omega⟩ from rfl,
        feedbackCycle_stoich_even_lt n (by omega)]; simp [Fin.val_succ]
    · have hr_eq : r.1 = n := by omega
      rw [show feedbackCycleJ1 n r.succ = ⟨2 * (n + 1), by omega⟩ from
          Fin.ext (by simp [hr_eq]), feedbackCycle_stoich_even_last]
      simp [Fin.val_succ, hr_eq]
  simp [hdiag]

/-- `(feedbackCycleJ1 n, feedbackCycleJ2 n)` is an SN-pair of `feedbackCycleNetwork n`. -/
theorem feedbackCycle_isSNPair (n : ℕ) :
    IsSNPair (feedbackCycleJ1 n) (feedbackCycleJ2 n) := by
  refine ⟨feedbackCycle_isMinimalDistance n, ?_, 0, feedbackCycleJp n,
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_, fun _ ↦ Or.inl rfl⟩
  · rw [feedbackCycle_behaviorCoeff_J1, feedbackCycle_behaviorCoeff_J2, pow_succ (-1 : ℝ) (n + 1)]
    have hsq : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    nlinarith [hsq]
  · rw [feedbackCycle_partialBehaviorCoeff_Jp]; exact pow_ne_zero _ (by norm_num)

/-- Symbolic determinant polynomial $P(\mathbf{r}') = (-1)^{n+1}\mathbf{r}'[\mathbf{J}_1] +
(-1)^{n+2}\mathbf{r}'[\mathbf{J}_2]$. -/
theorem feedbackCycle_behaviorPoly_eq (n : ℕ) (r' : Fin (2 * (n + 2)) → Fin (n + 2) → ℝ) :
    (feedbackCycleNetwork n).behaviorPoly r' =
      (-1 : ℝ) ^ (n + 1) * behaviorMonomial (feedbackCycleJ1 n) r' +
      (-1 : ℝ) ^ (n + 2) * behaviorMonomial (feedbackCycleJ2 n) r' := by
  classical
  let s : Finset (ChildSelection (feedbackCycleNetwork n)) :=
    {feedbackCycleJ1 n, feedbackCycleJ2 n}
  rw [ChemicalNetwork.behaviorPoly_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J ↦ J ∈ s)]
  have hzero : (∑ J ∈ Finset.univ.filter (fun J ↦ J ∉ s),
      behaviorCoeff J * behaviorMonomial J r') = 0 :=
    Finset.sum_eq_zero fun J hJ ↦ by
      have h0 : behaviorCoeff J = 0 := by
        by_contra hnz
        exact (Finset.mem_filter.mp hJ).2 (by
          simpa [s] using (feedbackCycle_nonzeroCS_iff n J).mp hnz)
      rw [h0, zero_mul]
  have hset : Finset.univ.filter (fun J ↦ J ∈ s) = s := by ext J; simp
  rw [hzero, add_zero, hset, Finset.sum_pair (feedbackCycle_isMinimalDistance n).1,
    feedbackCycle_behaviorCoeff_J1, feedbackCycle_behaviorCoeff_J2]

/-- General saddle-node bifurcation theorem (`\ref{SNmy}`) for `feedbackCycleNetwork n` along
any of the $2M$ reactions `η : Fin (2 * (n + 2))`. -/
theorem feedbackCycle_saddleNode (n : ℕ) (η : Fin (2 * (n + 2))) :
    ∃ (f : Fin (2 * (n + 2)) → (Fin (n + 2) → ℝ) → ℝ → ℝ) (xbar : Fin (n + 2) → ℝ)
      (lamStar : ℝ) (κ : ℕ) (v w : Fin (n + 2) → ℝ),
      xbar ∈ posOrthant (Fin (n + 2)) ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : Fin (2 * (n + 2)),
        (feedbackCycleNetwork n).IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : Fin (2 * (n + 2)), j ≠ η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation
        (fun x lam ↦ (feedbackCycleNetwork n).crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant (Fin (n + 2)) ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  have hη_lt := η.2; let mStar : Fin (n + 2) := ⟨η.1 / 2, by omega⟩
  have hrbar : ∃ r, (feedbackCycleNetwork n).IsPosEquilibriumRate r :=
    ⟨_, feedbackCycle_isPosEquilibriumRate n one_pos⟩
  by_cases heven : η.1 % 2 = 0
  · exact crn_saddleNode_of_isSNPair (feedbackCycle_isSNPair n) hrbar (mStar := mStar)
      (Fin.ext (by change 2 * (η.1 / 2) = η.1; omega)) (fun h ↦ by
        have hv := congrArg Fin.val h; simp only [feedbackCycleJ2_apply, mStar] at hv; omega)
  · exact crn_saddleNode_of_isSNPair (feedbackCycle_isSNPair n).symm hrbar (mStar := mStar)
      (Fin.ext (by change 2 * (η.1 / 2) + 1 = η.1; omega)) (fun h ↦ by
        have hv := congrArg Fin.val h; simp only [feedbackCycleJ1_apply, mStar] at hv; omega)

end ExampleIGeneralCycle

section ExampleIMichaelisMenten

/-- Calibrated Michaelis–Menten saturation parameters $\mathpzc{b}$ for Example I at
$\bar{x} = \mathbf{1}$, $\bar{r} = \mathbf{4}$, $\bar{r}' = \mathbf{1}$. -/
@[expose] noncomputable def feedbackCycleMMB (n : ℕ) :
    Fin (2 * (n + 2)) → Fin (n + 2) → ℝ :=
  hillBParamArray (feedbackCycleNetwork n)
    (fun _ ↦ 4) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)

/-- Calibrated Michaelis–Menten amplitude parameters $\mathpzc{a}$ for Example I at
$\bar{x} = \mathbf{1}$, $\bar{r} = \mathbf{4}$, $\bar{r}' = \mathbf{1}$. -/
@[expose] noncomputable def feedbackCycleMMA (n : ℕ) (j : Fin (2 * (n + 2))) : ℝ :=
  hillAParam 4 (feedbackCycleMMB n j) (fun _ ↦ 1)
    ((feedbackCycleNetwork n).reactantCoeff j) (fun _ ↦ 1)

private lemma feedbackCycleMM_posb (n : ℕ) :
    ∀ (j : Fin (2 * (n + 2))) (m : Fin (n + 2)),
      (feedbackCycleNetwork n).IsReactant j m →
      (1 : ℝ) / (1 * (feedbackCycleNetwork n).reactantCoeff j m) < (4 : ℝ) / 1 := by
  intro j m hm
  have hm_eq := (feedbackCycleNetwork_isReactant_iff n j m).mp hm
  rw [feedbackCycleNetwork_reactantCoeff, feedbackCycleReactant]
  simp only [hm_eq, ↓reduceIte]; split_ifs <;> norm_num

theorem feedbackCycleMMB_pos (n : ℕ) :
    ∀ (j : Fin (2 * (n + 2))) (m : Fin (n + 2)), 0 < feedbackCycleMMB n j m :=
  hillBParamArray_pos (feedbackCycleNetwork n) (fun _ _ ↦ one_pos) (fun _ ↦ one_pos)
    (feedbackCycleMM_posb n)

theorem feedbackCycleMMA_pos (n : ℕ) :
    ∀ j : Fin (2 * (n + 2)), 0 < feedbackCycleMMA n j := fun j ↦
  hillAParam_pos (by norm_num) (fun m ↦ (feedbackCycleMMB_pos n j m).le) (fun _ ↦ one_pos)

@[simp] theorem feedbackCycleMMB_one_zero (n : ℕ) :
    feedbackCycleMMB n (1 : Fin (2 * (n + 2))) 0 = 7 := by
  have hr : (feedbackCycleNetwork n).IsReactant (1 : Fin (2 * (n + 2))) 0 :=
    (feedbackCycleNetwork_isReactant_iff n _ _).mpr (by simp [mod_one_cycle])
  dsimp only [feedbackCycleMMB]
  rw [hillBParamArray_of_isReactant _ _ _ _ _ hr, hillBParam_def]
  simp [feedbackCycleReactant, mod_one_cycle]; norm_num

theorem feedbackCycleMMB_ne_one (n : ℕ) {j : Fin (2 * (n + 2))} {m : Fin (n + 2)}
    (hm : (feedbackCycleNetwork n).IsReactant j m) (hj : j ≠ 1) :
    feedbackCycleMMB n j m = 3 := by
  have hm_eq := (feedbackCycleNetwork_isReactant_iff n j m).mp hm
  have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by rw [val_one_cycle, h]))
  dsimp only [feedbackCycleMMB]
  rw [hillBParamArray_of_isReactant _ _ _ _ _ hm, hillBParam_def]
  simp [feedbackCycleReactant, hm_eq, hj1]; norm_num

@[simp] theorem feedbackCycleMMA_one (n : ℕ) :
    feedbackCycleMMA n (1 : Fin (2 * (n + 2))) = 256 := by
  dsimp only [feedbackCycleMMA]
  rw [hillAParam_def, Finset.prod_eq_single (0 : Fin (n + 2))]
  · rw [feedbackCycleMMB_one_zero]; simp [feedbackCycleReactant, mod_one_cycle]; norm_num
  · intro m _ hm0
    simp [feedbackCycleReactant, mod_one_cycle, show m.1 ≠ 0 from fun h ↦ hm0 (Fin.ext h)]
  · intro hnot; exact absurd (Finset.mem_univ (0 : Fin (n + 2))) hnot

@[simp] theorem feedbackCycleMMA_ne_one (n : ℕ) {j : Fin (2 * (n + 2))} (hj : j ≠ 1) :
    feedbackCycleMMA n j = 16 := by
  let m0 : Fin (n + 2) := ⟨j.1 / 2, by omega⟩
  have hm0 : (feedbackCycleNetwork n).IsReactant j m0 :=
    (feedbackCycleNetwork_isReactant_iff n j m0).mpr rfl
  have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by rw [val_one_cycle, h]))
  dsimp only [feedbackCycleMMA]
  rw [hillAParam_def, Finset.prod_eq_single m0]
  · rw [feedbackCycleMMB_ne_one n hm0 hj]
    simp [feedbackCycleReactant, m0, hj1, Real.rpow_neg_one]; norm_num
  · intro m _ hmm0
    simp [feedbackCycleReactant, show m.1 ≠ j.1 / 2 from fun h ↦ hmm0 (Fin.ext h)]
  · intro hnot; exact absurd (Finset.mem_univ m0) hnot

/-- Symbolic Jacobian $G(\mathbf{1})$ of `feedbackCycleNetwork n` at $\bar{\mathbf{r}}' \equiv 1$.
-/
@[expose] noncomputable def feedbackCycleJacOne (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (feedbackCycleNetwork n).symbolicJacobian (fun _ _ ↦ 1)

/-- Right kernel vector $v = (1, \dots, 1)^T$ of $G(\mathbf{1})$. -/
@[expose] def feedbackCycleRightVec (n : ℕ) : Fin (n + 2) → ℝ := fun _ ↦ 1

/-- Left kernel vector $w = (M, M + 1, \dots, 2M - 1)^T$ of $G(\mathbf{1})$. -/
@[expose] def feedbackCycleLeftVec (n : ℕ) : Fin (n + 2) → ℝ := fun i ↦ (n + 2 : ℝ) + i.1

private lemma feedbackCycleJacOne_apply (n : ℕ) (m k : Fin (n + 2)) :
    feedbackCycleJacOne n m k =
      (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.1, by omega⟩ +
      (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.1 + 1, by omega⟩ := by
  dsimp only [feedbackCycleJacOne]
  rw [ChemicalNetwork.symbolicJacobian_apply, feedbackCycle_sum_reactions, Finset.sum_eq_single k]
  · have hr1 : (feedbackCycleNetwork n).IsReactant ⟨2 * k.1, by omega⟩ k :=
      (feedbackCycleNetwork_isReactant_iff n _ k).mpr (by dsimp; omega)
    have hr2 : (feedbackCycleNetwork n).IsReactant ⟨2 * k.1 + 1, by omega⟩ k :=
      (feedbackCycleNetwork_isReactant_iff n _ k).mpr (by dsimp; omega)
    rw [(feedbackCycleNetwork n).activeDeriv_of_isReactant _ hr1,
      (feedbackCycleNetwork n).activeDeriv_of_isReactant _ hr2]; ring
  · intro c _ hck
    have hk1 : ¬ (feedbackCycleNetwork n).IsReactant ⟨2 * c.1, by omega⟩ k := by
      rw [feedbackCycleNetwork_isReactant_iff]; dsimp; intro h; exact hck (Fin.ext (by omega))
    have hk2 : ¬ (feedbackCycleNetwork n).IsReactant ⟨2 * c.1 + 1, by omega⟩ k := by
      rw [feedbackCycleNetwork_isReactant_iff]; dsimp; intro h; exact hck (Fin.ext (by omega))
    rw [(feedbackCycleNetwork n).activeDeriv_of_not_isReactant _ hk1,
      (feedbackCycleNetwork n).activeDeriv_of_not_isReactant _ hk2]; ring
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma feedbackCycleJacOne_diag (n : ℕ) (i : Fin (n + 2)) :
    feedbackCycleJacOne n i i = if i.1 = 0 then -3 else -2 := by
  rw [feedbackCycleJacOne_apply]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have h0 := feedbackCycle_stoich_even_lt n (k := 0) (Nat.zero_lt_succ n) 0
    have h1 := feedbackCycle_stoich_odd_zero n 0
    simp only [mul_zero] at h0
    simp only [Fin.val_zero, mul_zero, zero_add, ↓reduceIte]
    rw [h0, h1]; simp; norm_num
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hi0, ↓reduceIte, feedbackCycle_stoich_odd_pos n hi_pos i.2 i]
    by_cases hil : i.1 < n + 1
    · rw [feedbackCycle_stoich_even_lt n hil i]
      simp [show i.1 ≠ i.1 - 1 by omega]; norm_num
    · have hil_eq : i.1 = n + 1 := by omega
      rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * (n + 2))) = ⟨2 * (n + 1), by omega⟩ from
          Fin.ext (by simp [hil_eq]), feedbackCycle_stoich_even_last]
      simp [hil_eq]; norm_num

private lemma feedbackCycleJacOne_offdiag_nonneg (n : ℕ) {i j : Fin (n + 2)} (hij : i ≠ j) :
    0 ≤ feedbackCycleJacOne n i j := by
  rw [feedbackCycleJacOne_apply]
  have h1 : ¬ (feedbackCycleNetwork n).IsReactant ⟨2 * j.1, by omega⟩ i := by
    rw [feedbackCycleNetwork_isReactant_iff]; dsimp; intro h; exact hij (Fin.ext (by omega))
  have h2 : ¬ (feedbackCycleNetwork n).IsReactant ⟨2 * j.1 + 1, by omega⟩ i := by
    rw [feedbackCycleNetwork_isReactant_iff]; dsimp; intro h; exact hij (Fin.ext (by omega))
  rw [ChemicalNetwork.isReactant_iff, not_not] at h1 h2
  rw [ChemicalNetwork.stoichMatrix_apply, ChemicalNetwork.stoichMatrix_apply, h1, h2,
    sub_zero, sub_zero]
  exact add_nonneg ((feedbackCycleNetwork n).productCoeff_nonneg _ _)
    ((feedbackCycleNetwork n).productCoeff_nonneg _ _)

/-- Right kernel identity $G(\mathbf{1}) v = 0$ for `v ≡ 1`. -/
theorem feedbackCycleJacOne_mulVec_right (n : ℕ) :
    feedbackCycleJacOne n *ᵥ feedbackCycleRightVec n = 0 := by
  have heq := (feedbackCycle_isPosEquilibriumRate n one_pos).2
  ext m; have hm := congrFun heq m
  simp only [Matrix.mulVec, dotProduct, feedbackCycleRightVec, mul_one, Pi.zero_apply] at hm ⊢
  rw [feedbackCycle_sum_reactions] at hm; rw [← hm]
  exact Finset.sum_congr rfl fun k _ ↦ feedbackCycleJacOne_apply n m k

/-- Exact pairing $\langle w, S^j \rangle = (-1)^{j \bmod 2}$ for every reaction $j$. -/
theorem feedbackCycleLeftVec_dot_stoichCol (n : ℕ) (j : Fin (2 * (n + 2))) :
    feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).stoichCol j =
      if j.1 % 2 = 0 then 1 else -1 := by
  change (∑ m : Fin (n + 2),
      feedbackCycleLeftVec n m * (feedbackCycleNetwork n).stoichMatrix m j) =
    if j.1 % 2 = 0 then 1 else -1
  have hj_lt := j.2
  by_cases hev : j.1 % 2 = 0
  · simp only [hev, ↓reduceIte]
    by_cases hkl : j.1 / 2 < n + 1
    · rw [show j = ⟨2 * (j.1 / 2), by omega⟩ from Fin.ext (show j.1 = 2 * (j.1 / 2) by omega)]
      simp_rw [feedbackCycle_stoich_even_lt n hkl, mul_sub, Finset.sum_sub_distrib,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (j.1 / 2 + 1) (by omega) 1,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (j.1 / 2) (by omega) 1]
      simp [feedbackCycleLeftVec]
    · have hk_last : j.1 / 2 = n + 1 := by omega
      rw [show j = ⟨2 * (n + 1), by omega⟩ from Fin.ext (show j.1 = 2 * (n + 1) by omega)]
      simp_rw [feedbackCycle_stoich_even_last, mul_sub, Finset.sum_sub_distrib,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) 0 (Nat.zero_lt_succ _) 2,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (n + 1) (Nat.lt_succ_self _) 1]
      simp [feedbackCycleLeftVec]; ring
  · simp only [hev, ↓reduceIte]
    by_cases hk0 : j.1 / 2 = 0
    · rw [show j = ⟨1, by omega⟩ from Fin.ext (show j.1 = 1 by omega)]
      simp_rw [feedbackCycle_stoich_odd_zero, mul_sub, Finset.sum_sub_distrib,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (n + 1) (Nat.lt_succ_self _) 1,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) 0 (Nat.zero_lt_succ _) 2]
      simp [feedbackCycleLeftVec]; ring
    · have hk_pos : 0 < j.1 / 2 := by omega
      rw [show j = ⟨2 * (j.1 / 2) + 1, by omega⟩ from
          Fin.ext (show j.1 = 2 * (j.1 / 2) + 1 by omega)]
      simp_rw [feedbackCycle_stoich_odd_pos n hk_pos (by omega), mul_sub,
        Finset.sum_sub_distrib,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (j.1 / 2 - 1) (by omega) 1,
        sum_fin_mul_ite_val (n + 2) (feedbackCycleLeftVec n) (j.1 / 2) (by omega) 1]
      simp only [feedbackCycleLeftVec, mul_one]
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- Left kernel identity $w^T G(\mathbf{1}) = 0$ for $w_i = M + i$. -/
theorem feedbackCycleLeftVec_vecMul_jacOne (n : ℕ) :
    feedbackCycleLeftVec n ᵥ* feedbackCycleJacOne n = 0 := by
  ext k; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hterm : ∀ m : Fin (n + 2),
      feedbackCycleLeftVec n m * feedbackCycleJacOne n m k =
        feedbackCycleLeftVec n m * (feedbackCycleNetwork n).stoichMatrix m ⟨2 * k.1, by omega⟩ +
        feedbackCycleLeftVec n m * (feedbackCycleNetwork n).stoichMatrix m
          ⟨2 * k.1 + 1, by omega⟩ := fun m ↦ by rw [feedbackCycleJacOne_apply, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 := feedbackCycleLeftVec_dot_stoichCol n ⟨2 * k.1, by omega⟩
  have h2 := feedbackCycleLeftVec_dot_stoichCol n ⟨2 * k.1 + 1, by omega⟩
  have hev1 : (⟨2 * k.1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 := by dsimp; omega
  have hev2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 ≠ 0 := by dsimp; omega
  simp only [hev1, ↓reduceIte] at h1; simp only [hev2, ↓reduceIte] at h2
  change (feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).stoichCol ⟨2 * k.1, by omega⟩) +
    (feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).stoichCol ⟨2 * k.1 + 1, by omega⟩) = 0
  rw [h1, h2, add_neg_cancel]

private lemma feedbackCycleJacOne_submatrix_entry (n : ℕ) (r c : Fin (n + 1)) :
    feedbackCycleJacOne n r.succ c.succ =
      (if r.1 = c.1 + 1 then 1 else 0) - (if r.1 = c.1 then 2 else 0) +
      (if r.1 + 1 = c.1 then 1 else 0) := by
  rw [feedbackCycleJacOne_apply]
  have hodd := feedbackCycle_stoich_odd_pos n (by simp) c.succ.2 r.succ
  by_cases hcn : c.1 < n
  · rw [feedbackCycle_stoich_even_lt n (k := c.succ.1) (by rw [Fin.val_succ]; omega) r.succ, hodd]
    simp only [Fin.val_succ, Nat.add_sub_cancel, add_left_inj]
    split_ifs <;> first | omega | ring
  · have hc_eq : c.1 = n := by omega
    rw [show (⟨2 * c.succ.1, by omega⟩ : Fin (2 * (n + 2))) = ⟨2 * (n + 1), by omega⟩ from
        Fin.ext (by simp [hc_eq]), feedbackCycle_stoich_even_last, hodd]
    have hr0 : r.1 + 1 ≠ 0 := Nat.succ_ne_zero _
    have hrn1 : r.1 ≠ n + 1 := by have := r.2; omega
    simp only [Fin.val_succ, Nat.add_sub_cancel, hc_eq, hr0, hrn1, ↓reduceIte, add_left_inj]
    split_ifs <;> first | omega | ring

private lemma sum_fin_ite_val_eq {M : ℕ} (f : Fin M → ℝ) (a : ℕ) :
    (∑ c : Fin M, if c.1 = a then f c else 0) = if ha : a < M then f ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro c _ hc; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hc
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ c.2) ha

/-- The $(0, 0)$ cofactor of $G(\mathbf{1})$ is nonzero
($\ker G(\mathbf{1})_{\vee 0} = \{0\}$). -/
theorem feedbackCycleJacOne_adjugate_zero_zero_ne_zero (n : ℕ) :
    (feedbackCycleJacOne n).adjugate 0 0 ≠ 0 := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (feedbackCycleJacOne n).submatrix Fin.succ Fin.succ
  have hker0 : ∀ u : Fin (n + 1) → ℝ, B *ᵥ u = 0 → u = 0 := fun u hu ↦ by
    have hrow : ∀ r : Fin (n + 1), (∑ c : Fin (n + 1), B r c * u c) = 0 := fun r ↦ congrFun hu r
    have hrow_sum : ∀ r : Fin (n + 1), (∑ c : Fin (n + 1), B r c * u c) =
        (if hr0 : 0 < r.1 then u ⟨r.1 - 1, by omega⟩ else 0) - 2 * u r +
        (if hrn : r.1 < n then u ⟨r.1 + 1, by omega⟩ else 0) := fun r ↦ by
      have hterm : ∀ c : Fin (n + 1), B r c * u c =
          (if c.1 + 1 = r.1 then u c else 0) - (if c.1 = r.1 then 2 * u c else 0) +
          (if c.1 = r.1 + 1 then u c else 0) := fun c ↦ by
        dsimp only [B]; rw [Matrix.submatrix_apply, feedbackCycleJacOne_submatrix_entry]
        split_ifs <;> first | omega | ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : (∑ c : Fin (n + 1), if c.1 + 1 = r.1 then u c else 0) =
          if hr0 : 0 < r.1 then u ⟨r.1 - 1, by omega⟩ else 0 := by
        split_ifs with hr0
        · simp_rw [show ∀ c : Fin (n + 1), (c.1 + 1 = r.1) ↔ c.1 = r.1 - 1 from
              fun c ↦ by omega, sum_fin_ite_val_eq]; simp [show r.1 - 1 < n + 1 by omega]
        · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      have hs2 : (∑ c : Fin (n + 1), if c.1 = r.1 then 2 * u c else 0) = 2 * u r := by
        rw [sum_fin_ite_val_eq]; simp [r.2]
      have hs3 : (∑ c : Fin (n + 1), if c.1 = r.1 + 1 then u c else 0) =
          if hrn : r.1 < n then u ⟨r.1 + 1, by omega⟩ else 0 := by
        rw [sum_fin_ite_val_eq]; split_ifs <;> first | omega | rfl
      rw [hs1, hs2, hs3]
    have hprog : ∀ k : ℕ, (hk : k < n + 1) →
        u ⟨k, hk⟩ = ((k : ℝ) + 1) * u ⟨0, Nat.zero_lt_succ n⟩ := fun k ↦ by
      induction k using Nat.strong_induction_on with | _ k ih =>
      rcases k with _ | _ | k
      · intro _; simp
      · intro hk; have hsum := hrow ⟨0, Nat.zero_lt_succ n⟩; rw [hrow_sum] at hsum
        simp only [Nat.lt_irrefl, ↓reduceDIte, show (0 : ℕ) < n by omega] at hsum
        push_cast; linarith
      · intro hk; have hsum := hrow ⟨k + 1, by omega⟩; rw [hrow_sum] at hsum
        simp only [Nat.succ_pos, ↓reduceDIte, show k + 1 < n by omega, Nat.add_sub_cancel] at hsum
        rw [ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)] at hsum
        push_cast at hsum ⊢; linarith
    have hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
      have hlast := hrow ⟨n, Nat.lt_succ_self n⟩; rw [hrow_sum] at hlast
      cases n with
      | zero => simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast; linarith
      | succ m =>
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.lt_irrefl, Nat.add_sub_cancel] at hlast
        rw [hprog m (by omega), hprog (m + 1) (Nat.lt_succ_self _)] at hlast
        have hfac : u ⟨0, Nat.zero_lt_succ (m + 1)⟩ * (-((m : ℝ) + 3)) = 0 := by
          push_cast at hlast; linarith
        exact (mul_eq_zero.mp hfac).resolve_right (neg_ne_zero.mpr (by positivity))
    ext ⟨k, hk⟩; rw [hprog k hk, hu0, mul_zero]; rfl
  have hBdet : B.det ≠ 0 := fun h0 ↦
    let ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; hu_ne (hker0 u hu_ker)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
    show (feedbackCycleJacOne n).submatrix (0 : Fin (n + 2)).succAbove
      (0 : Fin (n + 2)).succAbove = B by ext r c; simp [B, Fin.succAbove_zero],
    Fin.val_zero, add_zero, pow_zero, one_mul]
  exact hBdet

/-- $\mathrm{tr}\,\mathrm{Adj}\,G(\mathbf{1}) \neq 0$, so `0` has algebraic multiplicity `1`. -/
theorem feedbackCycleJacOne_rootMultiplicity_zero (n : ℕ) :
    (feedbackCycleJacOne n).charpoly.rootMultiplicity 0 = 1 := by
  let G := feedbackCycleJacOne n
  have hv_ne : feedbackCycleRightVec n ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [feedbackCycleRightVec] at this
  have hw_ne : feedbackCycleLeftVec n ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [feedbackCycleLeftVec] at this; linarith
  have hdet : G.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨feedbackCycleRightVec n, hv_ne, feedbackCycleJacOne_mulVec_right n⟩
  have hadj_ne : G.adjugate ≠ 0 := fun h ↦
    feedbackCycleJacOne_adjugate_zero_zero_ne_zero n (by simp [G, h])
  have hrank : G.rank + 1 = Fintype.card (Fin (n + 2)) :=
    Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj_ne⟩
  obtain ⟨u₀, w₀, hu₀_ne, hw₀_ne, hu₀, hw₀, hadj⟩ :=
    Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hrank
  have hbal := G.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
  have hbalT := Gᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at hbalT
  have hu_span : LinearMap.ker G.mulVecLin = Submodule.span ℝ {u₀} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀))
      (by rw [finrank_span_singleton hu₀_ne]; omega)).symm
  have hw_span : LinearMap.ker Gᵀ.mulVecLin = Submodule.span ℝ {w₀} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀))
      (by rw [finrank_span_singleton hw₀_ne]; omega)).symm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (by
    rw [← hu_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact feedbackCycleJacOne_mulVec_right n : feedbackCycleRightVec n ∈ Submodule.span ℝ {u₀})
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (by
    rw [← hw_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact feedbackCycleLeftVec_vecMul_jacOne n : feedbackCycleLeftVec n ∈ Submodule.span ℝ {w₀})
  have hdot_pos : 0 < feedbackCycleLeftVec n ⬝ᵥ feedbackCycleRightVec n :=
    Finset.sum_pos (fun i _ ↦ by
      simp only [feedbackCycleLeftVec, feedbackCycleRightVec, mul_one]; positivity)
      Finset.univ_nonempty
  have htr_ne : G.adjugate.trace ≠ 0 := fun h0 ↦ by
    have htr_eq : a * b * G.adjugate.trace =
        feedbackCycleLeftVec n ⬝ᵥ feedbackCycleRightVec n := by
      rw [← ha, ← hb, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hwu : w₀ ⬝ᵥ u₀ = G.adjugate.trace := by
        simp [hadj, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [hwu]; ring
    rw [h0, mul_zero] at htr_eq; exact hdot_pos.ne htr_eq
  exact (rootMultiplicity_charpoly_zero_eq_one_iff G).mpr ⟨hdet, htr_ne⟩

/-- By Gershgorin's row disc theorem on $G(\mathbf{1})$ (nonnegative off-diagonals, negative
diagonals, zero row sums), every nonzero eigenvalue $z$ satisfies $\mathrm{Re}(z) < 0$. -/
theorem feedbackCycleJacOne_eig_re_lt_zero (n : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (feedbackCycleJacOne n).charpoly = 0) (hz0 : z ≠ 0) :
    z.re < 0 := by
  let G := feedbackCycleJacOne n
  have hdet0 : (Matrix.scalar (Fin (n + 2)) z - G.map (algebraMap ℝ ℂ)).det = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map,
      Matrix.eval_charpoly] at hz
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2)))
    (fun k ↦ ‖u k‖) Finset.univ_nonempty
  have hui_pos : 0 < ‖u i‖ := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu_ne
    exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi_max k (Finset.mem_univ k))
  have hrow := congrFun hu_ker i
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Pi.zero_apply] at hrow
  have hrow_eq : (z - (G i i : ℂ)) * u i = ∑ j ∈ Finset.univ.erase i, (G i j : ℂ) * u j := by
    have hmul : (G.map (algebraMap ℝ ℂ) *ᵥ u) i =
        (G i i : ℂ) * u i + ∑ j ∈ Finset.univ.erase i, (G i j : ℂ) * u j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (Matrix.diagonal (fun _ ↦ z) *ᵥ u) i = z * u i := by
      simp [Matrix.mulVec_diagonal]
    rw [hdiag, hmul] at hrow; linear_combination hrow
  have hrow_sum : ∑ j ∈ Finset.univ.erase i, G i j = -G i i := by
    have h0 := congrFun (feedbackCycleJacOne_mulVec_right n) i
    simp only [Matrix.mulVec, dotProduct, feedbackCycleRightVec, mul_one, Pi.zero_apply] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    change G i i + ∑ j ∈ Finset.univ.erase i, G i j = 0 at h0; linarith
  have hnorm_le : ‖z - (G i i : ℂ)‖ * ‖u i‖ ≤ (-G i i) * ‖u i‖ := calc
    ‖z - (G i i : ℂ)‖ * ‖u i‖ = ‖(z - (G i i : ℂ)) * u i‖ := (norm_mul _ _).symm
    _ = ‖∑ j ∈ Finset.univ.erase i, (G i j : ℂ) * u j‖ := congrArg norm hrow_eq
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(G i j : ℂ) * u j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i, G i j * ‖u j‖ := Finset.sum_congr rfl fun j hj ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (feedbackCycleJacOne_offdiag_nonneg n (Finset.ne_of_mem_erase hj).symm)]
    _ ≤ ∑ j ∈ Finset.univ.erase i, G i j * ‖u i‖ := Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j))
          (feedbackCycleJacOne_offdiag_nonneg n (Finset.ne_of_mem_erase hj).symm)
    _ = (-G i i) * ‖u i‖ := by rw [← Finset.sum_mul, hrow_sum]
  have hdisc := le_of_mul_le_mul_right hnorm_le hui_pos
  have hGii_neg : G i i < 0 := by
    dsimp [G]; rw [feedbackCycleJacOne_diag]; split_ifs <;> norm_num
  have hsq : ‖z - (G i i : ℂ)‖ ^ 2 ≤ (-G i i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdisc 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at hsq
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) fun hre0 ↦
    hz0 (Complex.ext hre0 (by simp only [Complex.zero_im]; nlinarith [hsq, hre0, sq_nonneg z.im]))

/-- Full spectral `(SN1)` condition for `G(1)` with stable index `κ = n + 1 = M - 1`. -/
theorem feedbackCycleJacOne_isSN1 (n : ℕ) :
    IsSN1 (feedbackCycleJacOne n) (n + 1) (feedbackCycleRightVec n) (feedbackCycleLeftVec n) := by
  let G := feedbackCycleJacOne n; have hrm := feedbackCycleJacOne_rootMultiplicity_zero n
  have hv_ne : feedbackCycleRightVec n ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [feedbackCycleRightVec] at this
  have hw_ne : feedbackCycleLeftVec n ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [feedbackCycleLeftVec] at this; linarith
  let P : ℂ[X] := G.charpoly.map (algebraMap ℝ ℂ)
  have hcard : P.roots.card = n + 2 := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
      (Matrix.charpoly_monic G).natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroot0 : G.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic G).ne_zero, hrm]; exact one_pos
  have hmem0 : (0 : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  let rs' := P.roots.erase 0; have hcons : 0 ::ₘ rs' = P.roots := Multiset.cons_erase hmem0
  have hcount0 : P.roots.count 0 = 1 := by
    rw [Polynomial.count_roots, show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ), hrm]
  have hrs'_neg : ∀ z ∈ rs', z.re < 0 := fun z hz ↦ by
    have hzne : z ≠ 0 := fun h0 ↦ by
      have he := Multiset.count_erase_self (0 : ℂ) P.roots
      have hc : 0 < rs'.count 0 := Multiset.count_pos.mpr (h0 ▸ hz)
      rw [hcount0] at he; change rs'.count 0 = 1 - 1 at he; omega
    have hmem : z ∈ P.roots := hcons ▸ Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hmem
    exact feedbackCycleJacOne_eig_re_lt_zero n hmem hzne
  have hcard_rs' : rs'.card = n + 1 := by
    have hc := congrArg Multiset.card hcons; rw [Multiset.card_cons, hcard] at hc; omega
  have hneg_cnt : P.roots.countP (fun z : ℂ ↦ z.re < 0) = n + 1 := by
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs' (by norm_num),
      Multiset.countP_eq_card.mpr hrs'_neg, hcard_rs']
  have hpos_cnt : P.roots.countP (fun z : ℂ ↦ 0 < z.re) =
      Fintype.card (Fin (n + 2)) - (n + 1) - 1 := by
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) rs' (by norm_num),
      Multiset.countP_eq_zero.mpr fun z hz ↦ not_lt.mpr (hrs'_neg z hz).le, Fintype.card_fin]
    omega
  exact ⟨hrm, hv_ne, feedbackCycleJacOne_mulVec_right n, hw_ne,
    feedbackCycleLeftVec_vecMul_jacOne n,
    fun _ hz h0 ↦ (feedbackCycleJacOne_eig_re_lt_zero n hz h0).ne, hneg_cnt, hpos_cnt⟩

/-- Exact `(SN3)` quadratic form value $w^T D^2 g(\mathbf{1})[v, v] = \frac{1}{8} \neq 0$
for Example I (`VassenSN_revised.tex` L554 corrected sign). -/
theorem feedbackCycleMM_quadForm_eq (n : ℕ) :
    feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).symbolicSecondDerivQuadForm
      (hillSecondDeriv (feedbackCycleNetwork n) (fun _ ↦ 4) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ ↦ 1))
      (feedbackCycleRightVec n) = 1 / 8 := by
  let d2 := hillSecondDeriv (feedbackCycleNetwork n)
    (fun _ ↦ 4) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
  rw [(feedbackCycleNetwork n).dotProduct_symbolicSecondDerivQuadForm]
  have hinner : ∀ j : Fin (2 * (n + 2)),
      (∑ n₁ : Fin (n + 2), ∑ n₂ : Fin (n + 2),
        (feedbackCycleNetwork n).activeSecondDeriv d2 j n₁ n₂ *
          feedbackCycleRightVec n n₁ * feedbackCycleRightVec n n₂) =
        d2 j ⟨j.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ := fun j ↦ by
    let k : Fin (n + 2) := ⟨j.1 / 2, by omega⟩
    have hrk : (feedbackCycleNetwork n).IsReactant j k :=
      (feedbackCycleNetwork_isReactant_iff n j k).mpr rfl
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [(feedbackCycleNetwork n).activeSecondDeriv_of_isReactant d2 hrk hrk]
        simp [feedbackCycleRightVec, k]
      · intro n₂ _ hn₂
        have hr2 : ¬ ((feedbackCycleNetwork n).IsReactant j k ∧
            (feedbackCycleNetwork n).IsReactant j n₂) := by
          rintro ⟨_, h2⟩; rw [feedbackCycleNetwork_isReactant_iff] at h2
          exact hn₂ (Fin.ext (by dsimp [k]; omega))
        rw [(feedbackCycleNetwork n).activeSecondDeriv_of_not d2 hr2]; ring
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    · intro n₁ _ hn₁; refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
      have hr1 : ¬ ((feedbackCycleNetwork n).IsReactant j n₁ ∧
          (feedbackCycleNetwork n).IsReactant j n₂) := by
        rintro ⟨h1, _⟩; rw [feedbackCycleNetwork_isReactant_iff] at h1
        exact hn₁ (Fin.ext (by dsimp [k]; omega))
      rw [(feedbackCycleNetwork n).activeSecondDeriv_of_not d2 hr1]; ring
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hsum : (∑ j : Fin (2 * (n + 2)),
      (feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).stoichCol j) *
        (∑ n₁ : Fin (n + 2), ∑ n₂ : Fin (n + 2),
          (feedbackCycleNetwork n).activeSecondDeriv d2 j n₁ n₂ *
            feedbackCycleRightVec n n₁ * feedbackCycleRightVec n n₂)) =
      ∑ j : Fin (2 * (n + 2)),
        (if j.1 % 2 = 0 then (1 : ℝ) else -1) *
          d2 j ⟨j.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [feedbackCycleLeftVec_dot_stoichCol, hinner j]
  rw [hsum, feedbackCycle_sum_reactions]
  have hpair : ∀ k : Fin (n + 2),
      (if (⟨2 * k.1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 then (1 : ℝ) else -1) *
          d2 ⟨2 * k.1, by omega⟩ ⟨(2 * k.1) / 2, by omega⟩ ⟨(2 * k.1) / 2, by omega⟩ +
        (if (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 then (1 : ℝ) else -1) *
          d2 ⟨2 * k.1 + 1, by omega⟩ ⟨(2 * k.1 + 1) / 2, by omega⟩
            ⟨(2 * k.1 + 1) / 2, by omega⟩ =
        if k = 0 then 1 / 8 else 0 := fun k ↦ by
    have hev : (⟨2 * k.1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 = 0 := by dsimp; omega
    have hodd : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * (n + 2))).1 % 2 ≠ 0 := by dsimp; omega
    have hd1 : (2 * k.1) / 2 = k.1 := by omega
    have hd2 : (2 * k.1 + 1) / 2 = k.1 := by omega
    simp only [hev, hodd, ↓reduceIte]
    dsimp only [d2]; rw [hillSecondDeriv_diag, hillSecondDeriv_diag]
    by_cases hk0 : k = 0
    · subst hk0; simp [feedbackCycleReactant, mod_one_cycle]; norm_num
    · have hne1 : (⟨2 * k.1, by omega⟩ : Fin (2 * (n + 2))).1 ≠ 1 := by simp
      simp [hk0, feedbackCycleReactant, hd1, hd2, hne1]
  simp only [hpair, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Explicit Michaelis–Menten rate expressions from `VassenSN_revised.tex` L528–532. -/
theorem feedbackCycleMM_rate_formulas (n : ℕ) (x : Fin (n + 2) → ℝ) :
    michaelisMentenRate (feedbackCycleMMA n (1 : Fin (2 * (n + 2))))
      (feedbackCycleMMB n (1 : Fin (2 * (n + 2))))
      ((feedbackCycleNetwork n).reactantCoeff (1 : Fin (2 * (n + 2)))) x =
      256 * (x 0 / (1 + 7 * x 0)) ^ 2 ∧
    ∀ j : Fin (2 * (n + 2)), j ≠ 1 →
      michaelisMentenRate (feedbackCycleMMA n j) (feedbackCycleMMB n j)
        ((feedbackCycleNetwork n).reactantCoeff j) x =
        16 * (x ⟨j.1 / 2, by omega⟩ / (1 + 3 * x ⟨j.1 / 2, by omega⟩)) := by
  constructor
  · change hillRate _ _ _ _ _ = _
    rw [hillRate_def, feedbackCycleMMA_one, Finset.prod_eq_single (0 : Fin (n + 2))]
    · rw [feedbackCycleMMB_one_zero]; simp [feedbackCycleReactant, mod_one_cycle]
    · intro m _ hm0
      simp [feedbackCycleReactant, mod_one_cycle, show m.1 ≠ 0 from fun h ↦ hm0 (Fin.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ (0 : Fin (n + 2))) hnot
  · intro j hj; let m0 : Fin (n + 2) := ⟨j.1 / 2, by omega⟩
    have hm0 : (feedbackCycleNetwork n).IsReactant j m0 :=
      (feedbackCycleNetwork_isReactant_iff n j m0).mpr rfl
    have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by rw [val_one_cycle, h]))
    change hillRate _ _ _ _ _ = _
    rw [hillRate_def, feedbackCycleMMA_ne_one n hj, Finset.prod_eq_single m0]
    · rw [feedbackCycleMMB_ne_one n hm0 hj]
      simp [feedbackCycleReactant, m0, hj1, Real.rpow_one]
    · intro m _ hmm0
      simp [feedbackCycleReactant, show m.1 ≠ j.1 / 2 from fun h ↦ hmm0 (Fin.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ m0) hnot

/-- Explicit Michaelis–Menten saddle-node bifurcation (`VassenSN_revised.tex` L526–560) for ALL
$n \in \mathbb{N}$ ($M = n + 2$) and ALL reactions $\eta \in \mathrm{Fin}\,(2M)$ at
$\bar{x} = \mathbf{1}$, $\bar{r} = \mathbf{4}$, $\bar{r}' = \mathbf{1}$ with stable dimension
$\kappa = n + 1 = M - 1$. -/
theorem feedbackCycle_michaelisMenten_bifurcation (n : ℕ) (η : Fin (2 * (n + 2))) :
    let mStar : Fin (n + 2) := ⟨η.1 / 2, by omega⟩
    let xbar : Fin (n + 2) → ℝ := fun _ ↦ 1
    let a := feedbackCycleMMA n
    let b := feedbackCycleMMB n
    HasSaddleNodeBifurcation
      (michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar)
      (posOrthant (Fin (n + 2)) ×ˢ Ioi (0 : ℝ)) xbar (b η mStar) (n + 1)
      (feedbackCycleRightVec n) (feedbackCycleLeftVec n) := by
  intro mStar xbar a b
  let rbar : Fin (2 * (n + 2)) → ℝ := fun _ ↦ 4
  let c : Fin (2 * (n + 2)) → Fin (n + 2) → ℝ := fun _ _ ↦ 1
  have hrbar : (feedbackCycleNetwork n).IsPosEquilibriumRate rbar :=
    feedbackCycle_isPosEquilibriumRate n (by norm_num)
  have hxbar : xbar ∈ posOrthant (Fin (n + 2)) := fun _ ↦ one_pos
  have hposb := feedbackCycleMM_posb n
  have ha_pos := feedbackCycleMMA_pos n; have hb_pos := feedbackCycleMMB_pos n
  have heq : michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar xbar (b η mStar) = 0 :=
    hillDrift_calibrated_eq_zero (feedbackCycleNetwork n) hrbar (fun _ _ ↦ one_pos)
      hxbar hposb η mStar
  have hjac : spatialJacobian (michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar)
      xbar (b η mStar) = feedbackCycleJacOne n :=
    spatialJacobian_hillDrift_calibrated (feedbackCycleNetwork n) (fun _ ↦ by norm_num)
      (fun _ _ _ ↦ one_pos) (fun _ _ ↦ one_pos) hxbar hposb η mStar
  have hreact : (feedbackCycleNetwork n).IsReactant η mStar :=
    (feedbackCycleNetwork_isReactant_iff n η mStar).mpr rfl
  have hw_dot : feedbackCycleLeftVec n ⬝ᵥ (feedbackCycleNetwork n).stoichCol η ≠ 0 := by
    rw [feedbackCycleLeftVec_dot_stoichCol]; split_ifs <;> norm_num
  have hSN2 : IsSN2 (michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar)
      xbar (b η mStar) (feedbackCycleLeftVec n) :=
    ((feedbackCycleNetwork n).isSN2_crnDrift_single_iff
      (hasDerivAt_hillParamRate_self (feedbackCycleNetwork n) a c η mStar hxbar
        (hb_pos η mStar).le)
      (hillParamRate_deriv_ne_zero (feedbackCycleNetwork n) c hreact (ha_pos η)
        (fun m ↦ (hb_pos η m).le) hxbar (hb_pos η mStar).le)
      (fun _ hj ↦ hasDerivAt_hillParamRate_ne (feedbackCycleNetwork n) a b c η mStar hj
        xbar (b η mStar))).mpr hw_dot
  have hSN3 : IsSN3 (michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar)
      xbar (b η mStar) (feedbackCycleRightVec n) (feedbackCycleLeftVec n) := by
    have hff := fderiv_fderiv_hillDrift_calibrated (feedbackCycleNetwork n)
      (fun _ ↦ by norm_num) (fun _ _ _ ↦ one_pos) (fun _ _ ↦ one_pos) hxbar hposb η mStar
      (feedbackCycleRightVec n)
    change fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦
      hillDrift (feedbackCycleNetwork n) a b c η mStar y (b η mStar)) x) xbar
        (feedbackCycleRightVec n) (feedbackCycleRightVec n) = _ at hff
    rw [isSN3_iff, hff, feedbackCycleMM_quadForm_eq n]; norm_num
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin (n + 2) → ℝ) × ℝ ↦
        michaelisMentenDrift (feedbackCycleNetwork n) a b η mStar p.1 p.2)
      (posOrthant (Fin (n + 2)) ×ˢ Ioi (0 : ℝ)) :=
    hillDrift_contDiffOn (feedbackCycleNetwork n) a c η mStar (fun j m ↦ (hb_pos j m).le)
  exact hasSaddleNodeBifurcation_of_SN ((isOpen_posOrthant (Fin (n + 2))).prod isOpen_Ioi)
    ⟨hxbar, hb_pos η mStar⟩ hg_cd heq (hjac ▸ feedbackCycleJacOne_isSN1 n) hSN2 hSN3

end ExampleIMichaelisMenten

section ExampleIIEColi

/-- Integer reactant stoichiometry table for the *E. coli* carbon metabolism network. -/
@[expose] def ecoliReactantZ : Fin 13 → Fin 9 → ℤ
  | 0  => ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1  => ![1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2  => ![1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3  => ![0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 4  => ![0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 5  => ![0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 6  => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 7  => ![0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 8  => ![0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 9  => ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  | 10 => ![0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 11 => ![0, 0, 0, 0, 0, 0, 0, 1, 1]
  | 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Integer product stoichiometry table for the *E. coli* carbon metabolism network. -/
@[expose] def ecoliProductZ : Fin 13 → Fin 9 → ℤ
  | 0  => ![0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1  => ![0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 2  => ![0, 0, 1, 0, 0, 0, 0, 1, 0]
  | 3  => ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4  => ![0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 5  => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 6  => ![0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 7  => ![0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 8  => ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9  => ![0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 10 => ![1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => ![0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- *E. coli* central carbon metabolism network (`VassenSN_revised.tex` L572–596, `ecoli.png`)
combining the TCA cycle and the glyoxylate bypass:
species `0..8 = A..I` (*Isocitrate*, *$\alpha$-Ketoglutarate*, *Succinate*, *Fumarate*,
*Malate*, *Oxaloacetate*, *Citrate*, *Glyoxylate*, *Acetate*) and reactions `0 = F_I`,
`1..12 = r₁..r₁₂`. -/
@[expose] def ecoliNetwork : ChemicalNetwork (Fin 9) (Fin 13) where
  reactantCoeff j m := (ecoliReactantZ j m : ℝ)
  productCoeff j m := (ecoliProductZ j m : ℝ)
  reactantCoeff_nonneg j m := Int.cast_nonneg (by revert j m; decide)
  productCoeff_nonneg j m := Int.cast_nonneg (by revert j m; decide)

private lemma ecoli_stoichMatrix_eq_int (m : Fin 9) (j : Fin 13) :
    ecoliNetwork.stoichMatrix m j = ((ecoliProductZ j m - ecoliReactantZ j m : ℤ) : ℝ) := by
  simp [ecoliNetwork]

private lemma det_map_int_cast {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ) :
    (M.map (Int.castRingHom ℝ)).det = ((M.det : ℤ) : ℝ) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

/-- Equilibrium flux family `\eqref{eqcyc}` (`VassenSN_revised.tex` L600–609) parameterized by
arbitrary outflow and TCA flux rates `r₃, r₄, r₈, r₁₂`. -/
@[expose] def ecoliRate (r₃ r₄ r₈ r₁₂ : ℝ) : Fin 13 → ℝ :=
  ![3 * r₃ + r₄ + 2 * r₈ + r₁₂, r₃ + r₄, r₃ + r₈, r₃, r₄, r₃ + r₄ + r₈, r₃ + r₄ + r₈,
    2 * r₃ + r₄ + 2 * r₈, r₈, 2 * r₃ + r₄ + r₈, 2 * r₃ + r₄ + r₈, r₃ + r₈, r₁₂]

/-- `ecoliRate r₃ r₄ r₈ r₁₂` is a positive equilibrium rate vector for any
`r₃, r₄, r₈, r₁₂ > 0`. -/
theorem ecoli_isPosEquilibriumRate {r₃ r₄ r₈ r₁₂ : ℝ}
    (hr₃ : 0 < r₃) (hr₄ : 0 < r₄) (hr₈ : 0 < r₈) (hr₁₂ : 0 < r₁₂) :
    ecoliNetwork.IsPosEquilibriumRate (ecoliRate r₃ r₄ r₈ r₁₂) := by
  refine ⟨fun j ↦ by fin_cases j <;> dsimp [ecoliRate] <;> positivity, ?_⟩
  ext m; simp only [Matrix.mulVec, dotProduct, ecoli_stoichMatrix_eq_int, Pi.zero_apply]
  fin_cases m <;> simp [Fin.sum_univ_succ, ecoliProductZ, ecoliReactantZ, ecoliRate] <;> ring

/-- First Child Selection $\mathbf{J}_1(A..I) = (1, 3, 5, 6, 7, 9, 10, 11, 12)$ (TCA branch on
*Isocitrate*). -/
@[expose] def ecoliJ1 : ChildSelection ecoliNetwork where
  toFun := ![1, 3, 5, 6, 7, 9, 10, 11, 12]
  injective' a b h := by fin_cases a <;> fin_cases b <;> simp_all
  reactant' m := by fin_cases m <;> simp [ecoliNetwork, ecoliReactantZ]

/-- Second Child Selection $\mathbf{J}_2(A..I) = (2, 3, 5, 6, 7, 9, 10, 11, 12)$ (glyoxylate
branch on *Isocitrate*). -/
@[expose] def ecoliJ2 : ChildSelection ecoliNetwork where
  toFun := ![2, 3, 5, 6, 7, 9, 10, 11, 12]
  injective' a b h := by fin_cases a <;> fin_cases b <;> simp_all
  reactant' m := by fin_cases m <;> simp [ecoliNetwork, ecoliReactantZ]

private lemma ecoliJ1_zero : ecoliJ1 0 = 1 := rfl
private lemma ecoliJ2_zero : ecoliJ2 0 = 2 := rfl

/-- Partial Child Selection $\mathbf{J}^{\vee A}(B..I) = (3, 5, 6, 7, 9, 10, 11, 12)$ on
species $m \neq A$. -/
@[expose] def ecoliJp : PartialChildSelection ecoliNetwork 0 where
  toFun m := ecoliJ1 m.1
  injective' _a _b h := Subtype.ext (ecoliJ1.injective h)
  reactant' m := ecoliJ1.isReactant m.1

/-- Hamming distance $d(\mathbf{J}_1, \mathbf{J}_2) = 1$ (differing solely at *Isocitrate* `0`).
-/
theorem ecoli_csDist : csDist ecoliJ1 ecoliJ2 = 1 := by
  have hf : (Finset.univ.filter fun m : Fin 9 ↦ ecoliJ1 m ≠ ecoliJ2 m) = {0} := by decide
  rw [csDist_def, hf, Finset.card_singleton]

private def ecoliPerm1 : Fin 9 ≃ Fin 9 :=
  ⟨![7, 2, 3, 4, 5, 6, 0, 1, 8], ![6, 7, 1, 2, 3, 4, 5, 0, 8],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private def ecoliPerm2Rows : Fin 9 ≃ Fin 9 :=
  ⟨![0, 7, 2, 3, 4, 5, 6, 1, 8], ![0, 7, 2, 3, 4, 5, 6, 1, 8],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private def ecoliPermJp : Fin 8 ≃ {m : Fin 9 // m ≠ 0} :=
  ⟨fun k ↦ ⟨(![7, 2, 3, 4, 5, 6, 1, 8] : Fin 8 → Fin 9) k, by fin_cases k <;> decide⟩,
    fun m ↦ (![0, 6, 1, 2, 3, 4, 5, 0, 7] : Fin 9 → Fin 8) m.1,
    fun k ↦ by fin_cases k <;> rfl,
    fun ⟨m, hm⟩ ↦ Subtype.ext (by fin_cases m <;> first | exact absurd rfl hm | rfl)⟩

/-- $\alpha_{\mathbf{J}_1} = -1$ via lower-triangular ordering `[H, C, D, E, F, G, A, B, I]`. -/
theorem ecoli_behaviorCoeff_J1 : behaviorCoeff ecoliJ1 = -1 := by
  let S1Z : Matrix (Fin 9) (Fin 9) ℤ :=
    Matrix.of fun r c ↦ ecoliProductZ (ecoliJ1 c) r - ecoliReactantZ (ecoliJ1 c) r
  have hmap : stoichSubmatrix ecoliJ1 = S1Z.map (Int.castRingHom ℝ) := by
    ext r c; rw [stoichSubmatrix_apply, ecoli_stoichMatrix_eq_int]; rfl
  have hTdet : (S1Z.submatrix ecoliPerm1 ecoliPerm1).det = -1 := by
    rw [Matrix.det_of_isLowerTriangular _ (fun r c hrc ↦ by
      revert hrc; fin_cases r <;> fin_cases c <;> decide)]
    decide
  rw [behaviorCoeff_def, hmap, det_map_int_cast,
    ← Matrix.det_submatrix_equiv_self ecoliPerm1, hTdet]; norm_num

/-- $\alpha_{\mathbf{J}_2} = +1$ via adding rows `{C, D, E, F, G}` into row `A` and permuting
rows `[A, H, C, D, E, F, G, B, I]` against columns `[H, A, C, D, E, F, G, B, I]`. -/
theorem ecoli_behaviorCoeff_J2 : behaviorCoeff ecoliJ2 = 1 := by
  let S2Z : Matrix (Fin 9) (Fin 9) ℤ :=
    Matrix.of fun r c ↦ ecoliProductZ (ecoliJ2 c) r - ecoliReactantZ (ecoliJ2 c) r
  have hmap : stoichSubmatrix ecoliJ2 = S2Z.map (Int.castRingHom ℝ) := by
    ext r c; rw [stoichSubmatrix_apply, ecoli_stoichMatrix_eq_int]; rfl
  rw [behaviorCoeff_def, hmap, det_map_int_cast]
  let coeff : Fin 9 → ℤ := ![1, 0, 1, 1, 1, 1, 1, 0, 0]
  let S2Z' := S2Z.updateRow 0 (∑ k : Fin 9, coeff k • S2Z k)
  have hupd : S2Z'.det = S2Z.det := by
    dsimp [S2Z']; rw [Matrix.det_updateRow_sum]; simp [coeff]
  let T : Matrix (Fin 9) (Fin 9) ℤ :=
    (S2Z'.submatrix ecoliPerm2Rows ecoliPerm2Rows).submatrix id (Equiv.swap 0 1)
  have hTdet : T.det = -1 := by
    rw [Matrix.det_of_isLowerTriangular T (fun r c hrc ↦ by
      revert hrc; fin_cases r <;> fin_cases c <;> decide)]
    decide
  have hsw : T.det = -S2Z'.det := by
    dsimp [T]; rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self,
      Equiv.Perm.sign_swap (by decide)]; simp
  have hS2det : S2Z.det = 1 := by linarith
  rw [hS2det]; norm_num

/-- $\beta_{\mathbf{J}^{\vee A}} = 1 \neq 0$ via lower-triangular ordering
`[H, C, D, E, F, G, B, I]`. -/
theorem ecoli_partialBehaviorCoeff_Jp : partialBehaviorCoeff ecoliJp = 1 := by
  let SpZ : Matrix {m : Fin 9 // m ≠ 0} {m : Fin 9 // m ≠ 0} ℤ :=
    Matrix.of fun r c ↦ ecoliProductZ (ecoliJp c) r.1 - ecoliReactantZ (ecoliJp c) r.1
  have hmap : partialStoichSubmatrix ecoliJp = SpZ.map (Int.castRingHom ℝ) := by
    ext r c; rw [partialStoichSubmatrix_apply, ecoli_stoichMatrix_eq_int]; rfl
  have hTdet : (SpZ.submatrix ecoliPermJp ecoliPermJp).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (fun r c hrc ↦ by
      revert hrc; fin_cases r <;> fin_cases c <;> decide)]
    decide
  rw [partialBehaviorCoeff_def, hmap, det_map_int_cast,
    ← Matrix.det_submatrix_equiv_self ecoliPermJp, hTdet]; norm_num

/-- `(ecoliJ1, ecoliJ2)` forms a distance-1 SN-pair in `ecoliNetwork`. -/
theorem ecoli_isSNPair : IsSNPair ecoliJ1 ecoliJ2 := by
  have h1 : IsNonzeroCS ecoliJ1 := by
    change behaviorCoeff _ ≠ 0; rw [ecoli_behaviorCoeff_J1]; norm_num
  have h2 : IsNonzeroCS ecoliJ2 := by
    change behaviorCoeff _ ≠ 0; rw [ecoli_behaviorCoeff_J2]; norm_num
  refine ⟨isMinimalDistance_of_dist_eq_one h1 h2 ecoli_csDist, ?_, 0, ecoliJp, by decide, ?_,
    fun _ ↦ Or.inl rfl⟩
  · rw [ecoli_behaviorCoeff_J1, ecoli_behaviorCoeff_J2]; norm_num
  · rw [ecoli_partialBehaviorCoeff_Jp]; norm_num

/-- Monotone chemical saddle-node bifurcation (`\ref{SNmy}`) for `ecoliNetwork` along either
reaction `η = 1` (TCA branch) or `η = 2` (glyoxylate branch). -/
theorem ecoli_saddleNode_monotone {η : Fin 13} (hη : η = 1 ∨ η = 2) :
    ∃ (f : Fin 13 → (Fin 9 → ℝ) → ℝ → ℝ) (xbar : Fin 9 → ℝ) (lamStar : ℝ)
      (κ : ℕ) (v w : Fin 9 → ℝ),
      xbar ∈ posOrthant (Fin 9) ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : Fin 13, ecoliNetwork.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : Fin 13, j ≠ η → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation (fun x lam ↦ ecoliNetwork.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant (Fin 9) ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := by
  have hrbar := ecoli_isPosEquilibriumRate one_pos one_pos one_pos one_pos
  rcases hη with rfl | rfl
  · exact crn_saddleNode_of_isSNPair ecoli_isSNPair ⟨_, hrbar⟩ (mStar := 0) rfl (by decide)
  · exact crn_saddleNode_of_isSNPair ecoli_isSNPair.symm ⟨_, hrbar⟩ (mStar := 0) rfl (by decide)

/-- Michaelis–Menten saddle-node bifurcation (`\ref{SNMM}`) for `ecoliNetwork` along reaction
`η = 1` or `η = 2` whenever `r₃, r₄, r₈, r₁₂ > 0` satisfy `r₄ ≠ r₈` (i.e. `r̄₁ ≠ r̄₂`). -/
theorem ecoli_saddleNode_michaelisMenten {r₃ r₄ r₈ r₁₂ : ℝ}
    (hr₃ : 0 < r₃) (hr₄ : 0 < r₄) (hr₈ : 0 < r₈) (hr₁₂ : 0 < r₁₂)
    (hne : r₄ ≠ r₈) {η : Fin 13} (hη : η = 1 ∨ η = 2) :
    ∃ (xbar : Fin 9 → ℝ) (a : Fin 13 → ℝ) (b : Fin 13 → Fin 9 → ℝ) (κ : ℕ) (v w : Fin 9 → ℝ),
      xbar ∈ posOrthant (Fin 9) ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧
      HasSaddleNodeBifurcation (michaelisMentenDrift ecoliNetwork a b η 0)
        (posOrthant (Fin 9) ×ˢ Ioi (0 : ℝ)) xbar (b η 0) κ v w := by
  have hrbar := ecoli_isPosEquilibriumRate hr₃ hr₄ hr₈ hr₁₂
  have hpos1 : (0 : ℝ) < r₃ + r₄ := by linarith
  have hpos2 : (0 : ℝ) < r₃ + r₈ := by linarith
  have hr1 : ecoliNetwork.reactantCoeff 1 0 = 1 := by simp [ecoliNetwork, ecoliReactantZ]
  have hr2 : ecoliNetwork.reactantCoeff 2 0 = 1 := by simp [ecoliNetwork, ecoliReactantZ]
  rcases hη with rfl | rfl
  · refine michaelisMenten_saddleNode_of_dist_one ecoli_isSNPair ecoli_csDist (mStar := 0)
      ecoliJ1_zero ecoliJ2_zero (by decide) hrbar (fun heq ↦ ?_)
    rw [ecoli_behaviorCoeff_J1, ecoli_behaviorCoeff_J2, hr1, hr2] at heq
    dsimp [ecoliRate] at heq; field_simp [hpos1.ne', hpos2.ne'] at heq; exact hne (by linarith)
  · refine michaelisMenten_saddleNode_of_dist_one ecoli_isSNPair.symm
      ((csDist_comm _ _).trans ecoli_csDist) (mStar := 0) ecoliJ2_zero ecoliJ1_zero
      (by decide) hrbar (fun heq ↦ ?_)
    rw [ecoli_behaviorCoeff_J1, ecoli_behaviorCoeff_J2, hr1, hr2] at heq
    dsimp [ecoliRate] at heq; field_simp [hpos1.ne', hpos2.ne'] at heq; exact hne (by linarith)

end ExampleIIEColi

end Papers.arxiv_2209_14705
