module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.CircuitBoardThreeStep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circuit Board Enumeration for Three Rows (`r = 3`)

This module proves the exact bijection, rational generating function, first $10$ terms, and
eventual recurrence $A_3(k) = 4\,A_3(k - 4)$ for $3 \times k$ Circuit Board spanning trees from
Section 6 of George Spahn's *Enumerating solutions to grid based puzzles with a fixed number of
rows* (`arXiv:2202.06234`, lines 161–165), building on the $15$-state frontier automaton
constructed in `Papers.arxiv_2202_06234.CircuitBoardThreeAutomaton` and the frontier invariant
from `Papers.arxiv_2202_06234.CircuitBoardThreePrefix`.

We prove:

1. **Exact Automaton Bijection (`circuitBoardThreeEquivStatePath`)**: for every `k : ℕ`,
   Circuit Board spanning trees `CircuitBoardTree 3 k` on the $3 \times k$ rectangular grid are
   in canonical bijection with length-`k` paths in `CB3Step` from `CB3State.start` to
   `CB3State.accept`.
2. **Exact Generating Function (`circuitBoardThree_genFun_eq`)**: in $\mathbb{Z}\llbracket X
   \rrbracket$,
   $$(4 X^4 - 1) \sum_{k \ge 0} A_3(k)\,X^k = X^2 (4 X^8 - 6 X^4 - 1).$$
3. **Exact First $10$ Terms (`circuitBoardThree_first_ten`)**:
   $A_3(1), \dots, A_3(10) = 0, 1, 0, 0, 0, 10, 0, 0, 0, 36$.
4. **Exact Recurrence (`circuitBoardThree_recurrence`)**: for every $k \ge 11$ (after the first
   $10$ terms — sharp since $A_3(10) = 36 \ne 4 \cdot 10 = 4 A_3(6)$):
   $$A_3(k) = 4 \cdot A_3(k - 4).$$

## Main declarations

- `Papers.arxiv_2202_06234.circuitBoardThreeToPath`,
  `Papers.arxiv_2202_06234.pathToCircuitBoardThree`,
  `Papers.arxiv_2202_06234.circuitBoardThreeEquivStatePath`
- `Papers.arxiv_2202_06234.circuitBoardThreeGenFun`,
  `Papers.arxiv_2202_06234.circuitBoardThree_genFun_eq`,
  `Papers.arxiv_2202_06234.circuitBoardThree_first_ten`,
  `Papers.arxiv_2202_06234.circuitBoardThree_recurrence`,
  `Papers.arxiv_2202_06234.circuitBoardThree_recurrence_sharp`

## Source correspondence

- `main.tex` (Section 6, lines 161–165):
  first 10 terms `0, 1, 0, 0, 0, 10, 0, 0, 0, 36`, rational generating function
  $x^2 (4 x^8 - 6 x^4 - 1) / (4 x^4 - 1)$, and recurrence $A_3(k) = 4 A_3(k - 4)$ after the
  first 10 terms.

## Formalization Notes

None.
-/

open Combinatorics.Grid SimpleGraph Polynomial Finset
open scoped PowerSeries

namespace Papers.arxiv_2202_06234

public section

/-! ### 1. Exact Bijection with Automaton Paths -/

section TreeAutomatonBijection

private noncomputable def cb3ToPathGo {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    (d : DecidableRel T.Adj) (hT : IsCircuitBoardTree 3 k T) :
    ∀ m : ℕ, m ≤ k → { s : CB3State // MatchesFrontier T m s }
  | 0, _ => ⟨CB3State.start, (matchesFrontier_zero T _).mpr rfl⟩
  | m + 1, hm =>
    let _ := d
    let prev := cb3ToPathGo T d hT m (Nat.le_of_succ_le hm)
    let c : Fin k := ⟨m, hm⟩
    let hex := frontier_step_backward hT (c := c) prev.2
    ⟨Classical.choose hex.exists, (Classical.choose_spec hex.exists).2⟩

private lemma cb3ToPathGo_step {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    (d : DecidableRel T.Adj) (hT : IsCircuitBoardTree 3 k T) (c : Fin k) :
    cb3StepCol (cb3ToPathGo T d hT c.1 (Nat.le_of_lt_succ c.castSucc.isLt)).1
      (cb3ToPathGo T d hT (c.1 + 1) c.isLt).1 = some (colOfGraph T c) := by
  let _ := d
  dsimp only [cb3ToPathGo]
  exact (Classical.choose_spec (frontier_step_backward hT (c := c)
    (cb3ToPathGo T d hT c.1 (Nat.le_of_lt_succ c.castSucc.isLt)).2).exists).1

/-- Forward map from a $3 \times k$ Circuit Board spanning tree to a length-`k` accepting path in
`CB3Step`. -/
noncomputable def circuitBoardThreeToPath {k : ℕ} (T : CircuitBoardTree 3 k) :
    StatePath CB3Step CB3State.start k CB3State.accept := by
  classical
  let d := Classical.decRel T.1.Adj
  refine
    ⟨fun i ↦ (cb3ToPathGo T.1 d T.2 i.1 (Nat.le_of_lt_succ i.isLt)).1,
     rfl,
     ?_,
     fun t ↦ ?_⟩
  · have hlast := (cb3ToPathGo T.1 d T.2 k (le_refl k)).2
    by_cases hk0 : k = 0
    · exfalso
      have htr := T.2.2.1.connected
      let v := Classical.choice htr.nonempty
      have hlt : v.2.1 < k := v.2.isLt
      omega
    · exact ((matchesFrontier_self hk0 T.1 _).mp hlast).1
  · have hstep := cb3ToPathGo_step T.1 d T.2 t
    rw [cb3Step_def]
    change (cb3StepCol (cb3ToPathGo T.1 d T.2 t.1 (Nat.le_of_lt_succ t.castSucc.isLt)).1
      (cb3ToPathGo T.1 d T.2 (t.1 + 1) t.isLt).1).isSome = true
    rw [hstep]
    rfl

private lemma circuitBoardThreeToPath_step {k : ℕ} (T : CircuitBoardTree 3 k)
    [d : DecidableRel T.1.Adj] (c : Fin k) :
    cb3StepCol ((circuitBoardThreeToPath T).1 c.castSucc)
      ((circuitBoardThreeToPath T).1 c.succ) = some (colOfGraph T.1 c) := by
  classical
  have h1 : (circuitBoardThreeToPath T).1 c.castSucc =
      (cb3ToPathGo T.1 (Classical.decRel T.1.Adj) T.2 c.1
        (Nat.le_of_lt_succ c.castSucc.isLt)).1 := rfl
  have h2 : (circuitBoardThreeToPath T).1 c.succ =
      (cb3ToPathGo T.1 (Classical.decRel T.1.Adj) T.2 (c.1 + 1) c.isLt).1 := rfl
  rw [h1, h2, cb3ToPathGo_step]
  exact congrArg some (colOfGraph_dec_irrel T.1 (Classical.decRel T.1.Adj) d c)

/-- Inverse map reconstructing a $3 \times k$ Circuit Board spanning tree from a length-`k`
accepting path in `CB3Step`. -/
def pathToCircuitBoardThree {k : ℕ}
    (p : StatePath CB3Step CB3State.start k CB3State.accept) :
    CircuitBoardTree 3 k := by
  let cols : Fin k → CB3Col := fun c ↦
    (cb3StepCol (p.1 c.castSucc) (p.1 c.succ)).get (p.2.2.2 c)
  have hstep_eq : ∀ c : Fin k, cb3StepCol (p.1 c.castSucc) (p.1 c.succ) = some (cols c) :=
    fun c ↦ (Option.some_get (p.2.2.2 c)).symm
  have hlast : ∀ c : Fin k, ¬ (c.1 + 1 < k) →
      (cols c).h0 = false ∧ (cols c).h1 = false ∧ (cols c).h2 = false := by
    intro c hc
    have hck : c.1 + 1 = k := by have := c.isLt; omega
    have hsuc : c.succ = Fin.last k := Fin.ext hck
    have hacc : p.1 c.succ = CB3State.accept := by rw [hsuc, p.2.2.1]
    exact (cb3Step_only_last_accept (hstep_eq c)).mp hacc
  let T : SimpleGraph (Fin 3 × Fin k) := graphOfCols cols
  have hcol : ∀ c : Fin k, colOfGraph T c = cols c := colOfGraph_graphOfCols cols hlast
  have hnotacc : ∀ c : Fin k, c.1 + 1 < k → p.1 c.succ ≠ CB3State.accept := by
    intro c hlt hacc
    let c' : Fin k := ⟨c.1 + 1, hlt⟩
    have hc' : c.succ = c'.castSucc := Fin.ext rfl
    have hstep' := p.2.2.2 c'
    rw [← hc', hacc] at hstep'
    exact cb3Step_no_exit_accept _ hstep'
  have hle : T ≤ rectGridGraph 3 k := graphOfCols_le_rectGrid cols
  have hind : ∀ m : ℕ, ∀ hm : m ≤ k,
      MatchesFrontier T m (p.1 ⟨m, Nat.lt_succ_of_le hm⟩) ∧
      (∀ c : Fin k, c.1 < m → ∀ i : Fin 3, T.degree (i, c) = 1 ∨ T.degree (i, c) = 3) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨?_, fun c hc ↦ absurd hc (Nat.not_lt_zero _)⟩
      have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, p.2.1, matchesFrontier_zero]
    | succ m ih =>
      intro hm
      obtain ⟨hfront_m, hdeg_m⟩ := ih (Nat.le_of_succ_le hm)
      let c : Fin k := ⟨m, hm⟩
      have hstep_c : cb3StepCol (p.1 c.castSucc) (p.1 c.succ) = some (colOfGraph T c) := by
        rw [hstep_eq c, hcol c]
      obtain ⟨hfront_succ, hdeg_c⟩ :=
        frontier_step_forward hle hfront_m (hnotacc c) hstep_c
      refine ⟨hfront_succ, fun d hd i ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | heq
      · exact hdeg_m d hlt i
      · have hdc : d = c := Fin.ext heq
        rw [hdc]; exact hdeg_c i
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    have hacc0 : p.1 0 = CB3State.accept := by
      simpa only [Fin.last_zero] using p.2.2.1
    have hacc : CB3State.start = CB3State.accept := p.2.1.symm.trans hacc0
    exact absurd hacc (by decide)
  have hres := hind k (le_refl k)
  have hfront_k := hres.1
  have hdeg_all := hres.2
  have hlast_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast_eq, p.2.2.1, matchesFrontier_self hk_ne0] at hfront_k
  refine ⟨T, ?_⟩
  rw [isCircuitBoardTree_iff_degree]
  exact ⟨hle, hfront_k.2, fun v ↦ hdeg_all v.2 v.2.isLt v.1⟩

private lemma val_pathToCircuitBoardThree {k : ℕ}
    (p : StatePath CB3Step CB3State.start k CB3State.accept) :
    (pathToCircuitBoardThree p).1 =
      graphOfCols (fun c : Fin k ↦
        (cb3StepCol (p.1 c.castSucc) (p.1 c.succ)).get (p.2.2.2 c)) := rfl

/-- Exact bijection between $3 \times k$ Circuit Board spanning trees and length-`k` paths from
`CB3State.start` to `CB3State.accept` in the $15$-state frontier automaton `CB3Step`. -/
noncomputable def circuitBoardThreeEquivStatePath (k : ℕ) :
    CircuitBoardTree 3 k ≃ StatePath CB3Step CB3State.start k CB3State.accept where
  toFun := circuitBoardThreeToPath
  invFun := pathToCircuitBoardThree
  left_inv T := by
    classical
    apply Subtype.ext
    have hcols :
        (fun c : Fin k ↦
          (cb3StepCol ((circuitBoardThreeToPath T).1 c.castSucc)
            ((circuitBoardThreeToPath T).1 c.succ)).get
            ((circuitBoardThreeToPath T).2.2.2 c)) =
          colOfGraph T.1 := by
      funext c
      exact Option.get_of_eq_some _ (circuitBoardThreeToPath_step T c)
    rw [val_pathToCircuitBoardThree, hcols]
    exact graphOfCols_colOfGraph T.1 T.2.1
  right_inv p := by
    classical
    apply Subtype.ext
    funext i
    let T := pathToCircuitBoardThree p
    have hcols_eq : ∀ c : Fin k,
        colOfGraph T.1 c = (cb3StepCol (p.1 c.castSucc) (p.1 c.succ)).get (p.2.2.2 c) := by
      intro c
      have hlast : ∀ d : Fin k, ¬ (d.1 + 1 < k) →
          ((cb3StepCol (p.1 d.castSucc) (p.1 d.succ)).get (p.2.2.2 d)).h0 = false ∧
          ((cb3StepCol (p.1 d.castSucc) (p.1 d.succ)).get (p.2.2.2 d)).h1 = false ∧
          ((cb3StepCol (p.1 d.castSucc) (p.1 d.succ)).get (p.2.2.2 d)).h2 = false := by
        intro d hd
        have hdk : d.1 + 1 = k := by have := d.isLt; omega
        have hsuc : d.succ = Fin.last k := Fin.ext hdk
        have hacc : p.1 d.succ = CB3State.accept := by rw [hsuc, p.2.2.1]
        exact (cb3Step_only_last_accept
          ((Option.some_get (p.2.2.2 d)).symm :
            cb3StepCol (p.1 d.castSucc) (p.1 d.succ) = some _)).mp hacc
      have hcols : T.1 = graphOfCols
          (fun d ↦ (cb3StepCol (p.1 d.castSucc) (p.1 d.succ)).get (p.2.2.2 d)) :=
        val_pathToCircuitBoardThree p
      rw [hcols, colOfGraph_dec_irrel (graphOfCols _) (Classical.decRel (graphOfCols _).Adj)
        (instDecidableRelGraphOfCols _)]
      exact colOfGraph_graphOfCols
        (fun d ↦ (cb3StepCol (p.1 d.castSucc) (p.1 d.succ)).get (p.2.2.2 d)) hlast c
    have hagree : ∀ m : ℕ, ∀ hm : m ≤ k,
        (circuitBoardThreeToPath T).1 ⟨m, Nat.lt_succ_of_le hm⟩ =
          p.1 ⟨m, Nat.lt_succ_of_le hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, (circuitBoardThreeToPath T).2.1, p.2.1]
      | succ m ih =>
        intro hm
        let c : Fin k := ⟨m, hm⟩
        have hprev := ih (Nat.le_of_succ_le hm)
        have h1 : cb3StepCol ((circuitBoardThreeToPath T).1 c.castSucc)
            ((circuitBoardThreeToPath T).1 c.succ) = some (colOfGraph T.1 c) :=
          circuitBoardThreeToPath_step T c
        have h2 : cb3StepCol (p.1 c.castSucc) (p.1 c.succ) = some (colOfGraph T.1 c) := by
          rw [hcols_eq c]
          exact (Option.some_get (p.2.2.2 c)).symm
        change (circuitBoardThreeToPath T).1 c.succ = p.1 c.succ
        rw [show c.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ from rfl, hprev] at h1
        exact cb3Step_unique_next (p.1 c.castSucc) _ _ (colOfGraph T.1 c) h1 h2
    exact hagree i.1 (Nat.le_of_lt_succ i.isLt)

end TreeAutomatonBijection

/-! ### 2. Generating Function, First 10 Terms, and Exact Recurrence for `r = 3` -/

section MainTheorems

/-- The formal power series $\sum_{k \ge 0} A_3(k)\,X^k \in \mathbb{Z}\llbracket X \rrbracket$
enumerating $3 \times k$ Circuit Board spanning trees. -/
@[expose] noncomputable def circuitBoardThreeGenFun : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (circuitBoardCount 3 k : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.circuitBoardThreeGenFun`. -/
theorem circuitBoardThreeGenFun_def :
    circuitBoardThreeGenFun = PowerSeries.mk fun k ↦ (circuitBoardCount 3 k : ℤ) := rfl

private lemma circuitBoardThreeGenFun_eq_stateGenFun :
    circuitBoardThreeGenFun =
      stateGenFun (adjMatrixOfRel CB3Step ℤ) (Pi.single CB3State.start (1 : ℤ))
        CB3State.accept := by
  ext k
  classical
  rw [circuitBoardThreeGenFun_def, PowerSeries.coeff_mk, coeff_stateGenFun,
    circuitBoardCount_def, Nat.card_congr (circuitBoardThreeEquivStatePath k),
    Nat.card_eq_fintype_card, card_statePath_eq_walkCount, walkCount_single]

/-- **Section 6 Generating Function ($r = 3$)**: in $\mathbb{Z}\llbracket X \rrbracket$,
$$(4 X^4 - 1) \sum_{k \ge 0} A_3(k)\,X^k = X^2 (4 X^8 - 6 X^4 - 1).$$ -/
theorem circuitBoardThree_genFun_eq :
    ((4 * Polynomial.X ^ 4 - 1 : ℤ[X]) : ℤ⟦X⟧) * circuitBoardThreeGenFun =
      ((Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]) : ℤ⟦X⟧) := by
  rw [circuitBoardThreeGenFun_eq_stateGenFun]
  exact cb3_stateGenFun_accept_eq

private lemma polyQCB3_coeff (k : ℕ) :
    (4 * Polynomial.X ^ 4 - 1 : ℤ[X]).coeff k =
      if k = 0 then -1 else if k = 4 then 4 else 0 := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma polyPCB3_accept_coeff (k : ℕ) :
    (Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]).coeff k =
      if k = 2 then -1 else if k = 6 then -6 else if k = 10 then 4 else 0 := by
  have hrew : (Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]) =
      -Polynomial.X ^ 2 - 6 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 10 := by ring
  rw [hrew]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp

private lemma polyQCB3_natDegree_le :
    (4 * Polynomial.X ^ 4 - 1 : ℤ[X]).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyQCB3_coeff]
  split_ifs <;> omega

private lemma circuitBoardCount_three_eq_of_le {k : ℕ} (hk : 4 ≤ k) :
    4 * (circuitBoardCount 3 (k - 4) : ℤ) - (circuitBoardCount 3 k : ℤ) =
      (Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]).coeff k := by
  have hsum := sum_coeff_mul_eq_of_poly_mul_mk_eq polyQCB3_natDegree_le
    circuitBoardThree_genFun_eq hk
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    polyQCB3_coeff] at hsum
  simp only [Nat.sub_zero, show (1 : ℕ) ≠ 0 by decide,
    show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 4 by decide, show (4 : ℕ) ≠ 0 by decide,
    ↓reduceIte, zero_mul, add_zero] at hsum
  linarith

/-- **Section 6 Recurrence ($r = 3$)**: for every $k \ge 11$ (after the first $10$ terms),
$A_3(k) = 4\,A_3(k - 4)$. -/
theorem circuitBoardThree_recurrence (k : ℕ) (hk : 11 ≤ k) :
    circuitBoardCount 3 k = 4 * circuitBoardCount 3 (k - 4) := by
  have h := circuitBoardCount_three_eq_of_le (by omega : 4 ≤ k)
  rw [polyPCB3_accept_coeff] at h
  have hne : k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 10 := by omega
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at h
  omega

/-- **Section 6 First 10 Terms ($r = 3$)**:
$A_3(1), \dots, A_3(10) = 0, 1, 0, 0, 0, 10, 0, 0, 0, 36$. -/
theorem circuitBoardThree_first_ten :
    [circuitBoardCount 3 1,
     circuitBoardCount 3 2,
     circuitBoardCount 3 3,
     circuitBoardCount 3 4,
     circuitBoardCount 3 5,
     circuitBoardCount 3 6,
     circuitBoardCount 3 7,
     circuitBoardCount 3 8,
     circuitBoardCount 3 9,
     circuitBoardCount 3 10] =
      [0, 1, 0, 0, 0, 10, 0, 0, 0, 36] := by
  have h0 : circuitBoardCount 3 0 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h1 : circuitBoardCount 3 1 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h3 : circuitBoardCount 3 3 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h4 : circuitBoardCount 3 4 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h5 : circuitBoardCount 3 5 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h7 : circuitBoardCount 3 7 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h8 : circuitBoardCount 3 8 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have h9 : circuitBoardCount 3 9 = 0 := circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)
  have hextract2 : PowerSeries.coeff 2
      (((4 * Polynomial.X ^ 4 - 1 : ℤ[X]) : ℤ⟦X⟧) * circuitBoardThreeGenFun) =
      (Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]).coeff 2 := by
    rw [circuitBoardThree_genFun_eq, Polynomial.coeff_coe]
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a ((4 * Polynomial.X ^ 4 - 1 : ℤ[X]) : ℤ⟦X⟧) *
        PowerSeries.coeff b circuitBoardThreeGenFun)] at hextract2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_coe, polyQCB3_coeff, circuitBoardThreeGenFun_def, PowerSeries.coeff_mk]
    at hextract2
  rw [polyPCB3_accept_coeff] at hextract2
  have h2 : circuitBoardCount 3 2 = 1 := by
    simp only [Nat.sub_zero, Nat.sub_self, h0, h1, Nat.cast_zero, mul_zero, add_zero, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 4 by decide] at hextract2
    norm_num at hextract2
    omega
  have h6 : circuitBoardCount 3 6 = 10 := by
    have h := circuitBoardCount_three_eq_of_le (k := 6) (by omega)
    rw [polyPCB3_accept_coeff] at h
    norm_num [h2] at h
    omega
  have h10 : circuitBoardCount 3 10 = 36 := by
    have h := circuitBoardCount_three_eq_of_le (k := 10) (by omega)
    rw [polyPCB3_accept_coeff] at h
    norm_num [h6] at h
    omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Sharpness of the threshold `k ≥ 11` in `circuitBoardThree_recurrence`: at `k = 10`,
$A_3(10) = 36 \ne 4 \cdot 10 = 4\,A_3(6)$. -/
theorem circuitBoardThree_recurrence_sharp :
    circuitBoardCount 3 10 ≠ 4 * circuitBoardCount 3 6 := by
  have ht := circuitBoardThree_first_ten
  have h6 : circuitBoardCount 3 6 = 10 := by
    have h := congrArg (fun l ↦ l[5]?) ht
    simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] using h
  have h10 : circuitBoardCount 3 10 = 36 := by
    have h := congrArg (fun l ↦ l[9]?) ht
    simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] using h
  omega

end MainTheorems

end

end Papers.arxiv_2202_06234
