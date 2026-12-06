module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.Markov.Basic
public import TauCeti.KnotTheory.PDCode.Jones.Skein
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.KnotTheory.BraidWord.Cyclic
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.BraidWord.Jones
import TauCeti.KnotTheory.BraidWord.Stabilization
import TauCeti.KnotTheory.TemperleyLieb
import all TauCeti.KnotTheory.Markov.Basic

/-!
# The Jones Polynomial, Skein Relations, Split Unknot, and Hopf Link

This module formalizes Section 2.2 of Matthew Stevens, *Knots, Braids, and Knot Invariants*
(`arXiv:2202.06118v1`), split out from `Papers.arxiv_2202_06118.LinksAndJones`. It states the
three Jones skein axioms (`IsJonesInvariant`), verifies them for
`TauCeti.OrientedPDCode.jonesPolynomial`, establishes the split-union multiplication formula with
a disjoint unknot on both oriented PD-codes and closed braids (`braidJonesPolynomial`), and
evaluates the Jones polynomial `-T⁵ - T` of the positive Hopf link via the skein relation. (The
polygonal triangle unknot evaluation `jonesPolynomialLink_trianglePolygonalKnot` remains in
`Papers.arxiv_2202_06118.LinksAndJones`.)

## Main declarations

- `Papers.arxiv_2202_06118.IsJonesInvariant`,
  `Papers.arxiv_2202_06118.jonesPolynomial_isJonesInvariant`: the three Jones skein axioms and
  their verification for `TauCeti.OrientedPDCode.jonesPolynomial`.
- `Papers.arxiv_2202_06118.jonesPolynomial_split_unknot_eq`,
  `Papers.arxiv_2202_06118.jonesPolynomial_split_unknot`: pre-divided and simplified split-union
  unknot multiplication laws on oriented PD-codes.
- `Papers.arxiv_2202_06118.braidJonesPolynomial`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_def`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_mk`,
  `Papers.arxiv_2202_06118.MarkovEquiv.braidJonesPolynomial_eq`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_one_strand`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_strandIncl`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_sigma`,
  `Papers.arxiv_2202_06118.braidJonesPolynomial_skein`,
  `Papers.arxiv_2202_06118.jonesPolynomial_braid_split_unknot_skein`,
  `Papers.arxiv_2202_06118.jonesPolynomial_braid_split_unknot`: closed-braid Jones polynomial
  via `TauCeti.BraidWord.closure` and `TauCeti.MarkovBraid.jonesTrace`, its skein relation, and
  its split-union unknot multiplication law.
- `Papers.arxiv_2202_06118.hopfLinkBraid`,
  `Papers.arxiv_2202_06118.hopfLinkBraid_def`,
  `Papers.arxiv_2202_06118.hopfLinkBraid_componentCount`,
  `Papers.arxiv_2202_06118.hopfLinkBraid_skein_eq`,
  `Papers.arxiv_2202_06118.jonesPolynomial_hopfLink`: skein derivation of the Jones polynomial
  `-T⁵ - T` of the positive Hopf link.

## Source correspondence

- Section 2.2 (`confusion.tex`, lines 645–726):
  - Definition 2.9: `IsJonesInvariant`, `jonesPolynomial_isJonesInvariant` (with the polygonal
    triangle unknot witness `jonesPolynomialLink_trianglePolygonalKnot` in `LinksAndJones.lean`).
  - Proposition 2.10: `braidJonesPolynomial`, `braidJonesPolynomial_def`,
    `braidJonesPolynomial_mk`, `MarkovEquiv.braidJonesPolynomial_eq`,
    `braidJonesPolynomial_one_strand`, `braidJonesPolynomial_strandIncl`,
    `braidJonesPolynomial_sigma`, `braidJonesPolynomial_skein`,
    `jonesPolynomial_split_unknot_eq`, `jonesPolynomial_split_unknot`,
    `jonesPolynomial_braid_split_unknot_skein`, `jonesPolynomial_braid_split_unknot`.
  - Example 2.11: `hopfLinkBraid`, `hopfLinkBraid_def`, `hopfLinkBraid_componentCount`,
    `hopfLinkBraid_skein_eq`, `jonesPolynomial_hopfLink`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open LaurentPolynomial TauCeti

/-! ### Section 2.2: The Jones Polynomial, Split Union with Unknot, and Hopf Link -/

/-- A function `V` assigning a Laurent polynomial in `ℤ[T;T⁻¹]` (with `T = t^{1/2}`) to every
oriented PD-code satisfies the **Jones skein axioms** when it is Reidemeister invariant, takes the
value `1` on the unknot, and satisfies `T⁻² V(L₊) - T² V(L₋) + (T⁻¹ - T) V(L₀) = 0` at every
inserted crossing. -/
structure IsJonesInvariant (V : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → ℤ[T;T⁻¹]) : Prop where
  /-- Reidemeister-equivalent oriented link diagrams have the same polynomial. -/
  reidemeister_invariant : ∀ {n₁ n₂ : ℕ} {D₁ : TauCeti.OrientedPDCode n₁}
    {D₂ : TauCeti.OrientedPDCode n₂}, TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂ → V D₁ = V D₂
  /-- The crossing-free unknot has Jones polynomial `1`. -/
  unknot_eq_one : ∀ o : Bool, V (TauCeti.OrientedPDCode.unknot o) = 1
  /-- The oriented skein relation holds at every crossing inserted between distinct arcs. -/
  skein_relation : ∀ {n : ℕ} (D : TauCeti.OrientedPDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p),
    T (-2) * V (D.insertCrossing p q (D.orientation p ^^ D.orientation q) hqp hqe) -
      T 2 * V (D.insertCrossing p q (!(D.orientation p ^^ D.orientation q)) hqp hqe) +
      (T (-1) - T 1) * V (D.orientedSmoothing p q) = 0

/-- `TauCeti.OrientedPDCode.jonesPolynomial` satisfies all three axioms of `IsJonesInvariant`. -/
theorem jonesPolynomial_isJonesInvariant :
    IsJonesInvariant (fun {n} (D : TauCeti.OrientedPDCode n) ↦ D.jonesPolynomial) where
  reidemeister_invariant h := h.jonesPolynomial_eq
  unknot_eq_one o := TauCeti.OrientedPDCode.jonesPolynomial_unknot o
  skein_relation D p q hqp hqe := by
    have h := D.jonesPolynomial_insertCrossing_skein p q hqp hqe
    linear_combination h

private lemma T_mul_T (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) :=
  (T_add a b).symm

private lemma T_neg_one_sub_T_one_mul_loop :
    ((T (-1) - T 1 : ℤ[T;T⁻¹])) * (-(T 1 + T (-1))) = T 2 - T (-2) := by
  rw [sub_mul, mul_neg, mul_neg, mul_add, mul_add, T_mul_T, T_mul_T, T_mul_T, T_mul_T]
  norm_num
  ring

/-- The skein relation applied to a split union `D ⊔ unknot` (`D.adjoinCircle o`) yields the
pre-divided identity `(T⁻¹ - T) V(D ⊔ unknot) = (T² - T⁻²) V(D)` when `D` is nonempty. -/
theorem jonesPolynomial_split_unknot_eq {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (h : 0 < D.toPDCode.componentCount) (o : Bool) :
    (T (-1) - T 1) * (D.adjoinCircle o).jonesPolynomial = (T 2 - T (-2)) * D.jonesPolynomial := by
  rw [D.jonesPolynomial_adjoinCircle o h, ← mul_assoc, T_neg_one_sub_T_one_mul_loop]

/-- Adjoining a disjoint unknot to a nonempty oriented link diagram multiplies its Jones polynomial
by `-(T + T⁻¹) = (t - t⁻¹) / (t⁻¹/² - t¹/²)`. -/
theorem jonesPolynomial_split_unknot {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (h : 0 < D.toPDCode.componentCount) (o : Bool) :
    (D.adjoinCircle o).jonesPolynomial = -(T 1 + T (-1)) * D.jonesPolynomial :=
  D.jonesPolynomial_adjoinCircle o h

/-- The Jones polynomial of the oriented link closure of a braid `β : TauCeti.MarkovBraid`,
descended from `TauCeti.BraidWord.closure` and `TauCeti.OrientedPDCode.jonesPolynomial`. -/
def braidJonesPolynomial (β : TauCeti.MarkovBraid) : ℤ[T;T⁻¹] :=
  β.liftWord fun w ↦ w.closure.jonesPolynomial

/-- Defining equation for `braidJonesPolynomial`. -/
theorem braidJonesPolynomial_def (β : TauCeti.MarkovBraid) :
    braidJonesPolynomial β = β.liftWord fun w ↦ w.closure.jonesPolynomial :=
  (rfl)

/-- Evaluating `braidJonesPolynomial` on a braid represented by a braid word `w` recovers the
Jones polynomial of `w.closure`. -/
theorem braidJonesPolynomial_mk {n : ℕ} (w : TauCeti.BraidWord (n + 1)) :
    braidJonesPolynomial ⟨n, w.toBraid⟩ = w.closure.jonesPolynomial :=
  TauCeti.MarkovBraid.liftWord_mk (fun {_} w ↦ w.closure.jonesPolynomial)
    (fun h ↦ (TauCeti.BraidWord.reidemeisterEquiv_closure_of_toBraid_eq h).jonesPolynomial_eq) w

/-- Markov-equivalent braids have the same closed-braid Jones polynomial. -/
theorem MarkovEquiv.braidJonesPolynomial_eq {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) :
    braidJonesPolynomial β = braidJonesPolynomial γ :=
  TauCeti.MarkovEquiv.liftWord_eq (fun {_} w ↦ w.closure.jonesPolynomial)
    (fun h ↦ (TauCeti.BraidWord.reidemeisterEquiv_closure_of_toBraid_eq h).jonesPolynomial_eq)
    (fun w k ↦ (TauCeti.BraidWord.reidemeisterEquiv_closure_rotate w k).jonesPolynomial_eq.symm)
    (fun w ε ↦ (TauCeti.BraidWord.reidemeisterEquiv_closure_stabilize w ε).jonesPolynomial_eq) h

private theorem eq_of_jonesDelta_mul_eval₂_eq {p q : ℤ[T;T⁻¹]}
    (h : TauCeti.TemperleyLieb.jonesDelta (LaurentPolynomial.genericUnit ℤ) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          ((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) p =
      TauCeti.TemperleyLieb.jonesDelta (LaurentPolynomial.genericUnit ℤ) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          ((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) q) : p = q := by
  have hδ : TauCeti.TemperleyLieb.jonesDelta (LaurentPolynomial.genericUnit ℤ) ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (T 2 - T (-2) : ℤ[T;T⁻¹])) h0
    rw [TauCeti.TemperleyLieb.jonesDelta_def, LaurentPolynomial.genericUnit_val,
      LaurentPolynomial.genericUnit_inv, sq, sq, ← T_add, ← T_add] at hmul
    have h4 : (T (-4) - T 4 : ℤ[T;T⁻¹]) = 0 := by
      calc
        (T (-4) - T 4 : ℤ[T;T⁻¹])
          = -(T (1 + 1) + T (-1 + -1)) * (T 2 - T (-2)) := by
              rw [show (1 + 1 : ℤ) = 2 by rfl, show (-1 + -1 : ℤ) = -2 by rfl,
                neg_add, add_mul, neg_mul, neg_mul, mul_sub, mul_sub,
                ← T_add, ← T_add, ← T_add, ← T_add]
              norm_num
        _ = 0 * (T 2 - T (-2)) := hmul
        _ = 0 := zero_mul _
    exact LaurentPolynomial.T_sub_T_ne_zero (R := ℤ) (by decide : (-4 : ℤ) ≠ 4) h4
  have heval := mul_left_cancel₀ hδ h
  have hu : LaurentPolynomial.genericUnit ℤ = (isUnit_T (R := ℤ) 1).unit :=
    Units.ext (by simp [LaurentPolynomial.genericUnit_val])
  have hC : Int.castRingHom ℤ[T;T⁻¹] = LaurentPolynomial.C := Subsingleton.elim _ _
  rw [hu, hC] at heval
  exact TauCeti.eval₂_C_inv_pow_injective two_ne_zero heval

private theorem jonesTrace_genericUnit_eq (β : TauCeti.MarkovBraid) :
    β.jonesTrace (LaurentPolynomial.genericUnit ℤ) =
      TauCeti.TemperleyLieb.jonesDelta (LaurentPolynomial.genericUnit ℤ) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          ((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) (braidJonesPolynomial β) := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := TauCeti.BraidWord.toBraid_surjective b
  rw [braidJonesPolynomial_mk, TauCeti.BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial]

/-- Every one-strand braid has closed-braid Jones polynomial `1`. -/
theorem braidJonesPolynomial_one_strand (b : TauCeti.BraidGroup 1) :
    braidJonesPolynomial ⟨0, b⟩ = 1 := by
  apply eq_of_jonesDelta_mul_eval₂_eq
  rw [← jonesTrace_genericUnit_eq, TauCeti.MarkovBraid.jonesTrace_one_strand, map_one, mul_one]

/-- Adjoining an uncrossed top strand multiplies `braidJonesPolynomial` by `-(T + T⁻¹)`. -/
theorem braidJonesPolynomial_strandIncl {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) :
    braidJonesPolynomial ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ =
      -(T 1 + T (-1)) * braidJonesPolynomial ⟨n, b⟩ := by
  apply eq_of_jonesDelta_mul_eval₂_eq
  have hinv : (((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2 : (ℤ[T;T⁻¹])ˣ)⁻¹) =
      (LaurentPolynomial.genericUnit ℤ) ^ 2 := by
    rw [inv_pow, inv_inv]
  rw [← jonesTrace_genericUnit_eq, TauCeti.MarkovBraid.jonesTrace_strandIncl,
    jonesTrace_genericUnit_eq]
  simp only [map_mul, map_neg, map_add, eval₂_T, zpow_one, zpow_neg_one, hinv,
    Units.val_pow_eq_pow_val]
  rw [TauCeti.TemperleyLieb.jonesDelta_def]
  ring

/-- The single positive crossing on two strands closes to the unknot and has Jones polynomial
`1`. -/
theorem braidJonesPolynomial_sigma :
    braidJonesPolynomial ⟨1, TauCeti.BraidGroup.sigma 0⟩ = 1 := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl,
    MarkovEquiv.braidJonesPolynomial_eq TauCeti.markovEquiv_sigma_last_one_one,
    braidJonesPolynomial_one_strand]

/-- The oriented Jones skein relation for `braidJonesPolynomial` in any braid context. -/
theorem braidJonesPolynomial_skein {n : ℕ} (b c : TauCeti.BraidGroup (n + 1)) (i : Fin n) :
    T (-2) * braidJonesPolynomial ⟨n, b * TauCeti.BraidGroup.sigma (n := n + 1) i * c⟩ -
        T 2 * braidJonesPolynomial ⟨n, b * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      (T 1 - T (-1)) * braidJonesPolynomial ⟨n, b * c⟩ := by
  apply eq_of_jonesDelta_mul_eval₂_eq
  have htr := TauCeti.MarkovBraid.jonesTrace_skein (LaurentPolynomial.genericUnit ℤ) b c i
  rw [jonesTrace_genericUnit_eq, jonesTrace_genericUnit_eq, jonesTrace_genericUnit_eq] at htr
  simp only [map_sub, map_mul, eval₂_T]
  have hm2 :
      ((((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) ^ (-2 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
        ((LaurentPolynomial.genericUnit ℤ : ℤ[T;T⁻¹]) ^ 4) := by
    simp [LaurentPolynomial.genericUnit_val]
  have hp2 :
      ((((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) ^ (2 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
        (((LaurentPolynomial.genericUnit ℤ)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 4 := by
    simp [LaurentPolynomial.genericUnit_inv]
  have hp1 :
      ((((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) ^ (1 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
        (((LaurentPolynomial.genericUnit ℤ)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 := by
    simp
  have hm1 :
      ((((LaurentPolynomial.genericUnit ℤ)⁻¹ ^ 2) ^ (-1 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
        ((LaurentPolynomial.genericUnit ℤ : ℤ[T;T⁻¹]) ^ 2) := by
    simp
  rw [hm2, hp2, hp1, hm1]
  linear_combination htr

/-- Closed-braid skein and Markov stabilization derivation of the split-union unknot identity:
introducing a positive or negative stabilization twist on an unlinked top strand gives
`T⁻² V(β) - T² V(β) + (T⁻¹ - T) V(β ⊔ unknot) = 0`. -/
theorem jonesPolynomial_braid_split_unknot_skein {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) :
    T (-2) * braidJonesPolynomial ⟨n, b⟩ -
      T 2 * braidJonesPolynomial ⟨n, b⟩ +
      (T (-1) - T 1) *
        braidJonesPolynomial ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ = 0 := by
  have hskein :=
    braidJonesPolynomial_skein (TauCeti.BraidGroup.strandIncl b) 1 (Fin.last n)
  have hpos :
      braidJonesPolynomial
          ⟨n + 1, TauCeti.BraidGroup.strandIncl b * TauCeti.BraidGroup.sigma (Fin.last n) * 1⟩ =
        braidJonesPolynomial ⟨n, b⟩ := by
    rw [mul_one]
    exact MarkovEquiv.braidJonesPolynomial_eq (TauCeti.IsMarkovMove.stabilize b).markovEquiv
  have hneg :
      braidJonesPolynomial
          ⟨n + 1,
            TauCeti.BraidGroup.strandIncl b * (TauCeti.BraidGroup.sigma (Fin.last n))⁻¹ * 1⟩ =
        braidJonesPolynomial ⟨n, b⟩ := by
    rw [mul_one]
    exact MarkovEquiv.braidJonesPolynomial_eq (TauCeti.IsMarkovMove.stabilizeInv b).markovEquiv
  rw [hpos, hneg, mul_one] at hskein
  linear_combination hskein

/-- Closed-braid counterpart of the split-union unknot formula: adjoining an uncrossed top strand
multiplies the closed-braid Jones polynomial by `-(T + T⁻¹)`. -/
theorem jonesPolynomial_braid_split_unknot {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) :
    braidJonesPolynomial ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ =
      -(T 1 + T (-1)) * braidJonesPolynomial ⟨n, b⟩ :=
  braidJonesPolynomial_strandIncl b

/-- The two-strand braid presentation `⟨1, σ₀²⟩` of the positive oriented Hopf link. -/
def hopfLinkBraid : TauCeti.MarkovBraid :=
  ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2⟩

/-- Defining equation for `hopfLinkBraid`. -/
theorem hopfLinkBraid_def :
    hopfLinkBraid = ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2⟩ :=
  (rfl)

private theorem componentCount_eq_orbitCount (β : TauCeti.MarkovBraid) :
    β.componentCount =
      TauCeti.orbitCount (TauCeti.BraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (rfl)

/-- The positive Hopf link has two link components. -/
theorem hopfLinkBraid_componentCount : hopfLinkBraid.componentCount = 2 := by
  rw [hopfLinkBraid_def, componentCount_eq_orbitCount]
  have hperm : TauCeti.BraidGroup.permHom 2 (TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2) = 1 := by
    rw [map_pow, TauCeti.BraidGroup.permHom_sigma, sq,
      TauCeti.BraidGroup.transposition_mul_self]
  rw [hperm, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The oriented skein relation resolving one crossing of `hopfLinkBraid` into the two-component
unlink `⟨1, 1⟩` (`L₋`) and the one-strand unknot `⟨0, 1⟩` (`L₀`). -/
theorem hopfLinkBraid_skein_eq :
    T (-2) * braidJonesPolynomial hopfLinkBraid -
      T 2 * braidJonesPolynomial ⟨1, 1⟩ +
      (T (-1) - T 1) * braidJonesPolynomial ⟨0, 1⟩ = 0 := by
  have hskein := braidJonesPolynomial_skein (n := 1) (TauCeti.BraidGroup.sigma 0) 1 0
  have hplus :
      braidJonesPolynomial
          ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 * TauCeti.BraidGroup.sigma 0 * 1⟩ =
        braidJonesPolynomial hopfLinkBraid := by
    rw [hopfLinkBraid_def, mul_one, sq]
  have hminus :
      braidJonesPolynomial
          ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 * (TauCeti.BraidGroup.sigma 0)⁻¹ * 1⟩ =
        braidJonesPolynomial ⟨1, 1⟩ := by
    rw [mul_one, mul_inv_cancel]
  have hzero :
      braidJonesPolynomial ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 * 1⟩ =
        braidJonesPolynomial ⟨0, 1⟩ := by
    rw [mul_one, braidJonesPolynomial_sigma, braidJonesPolynomial_one_strand]
  rw [hplus, hminus, hzero] at hskein
  linear_combination hskein

/-- Evaluation of the Jones polynomial of the positive Hopf link via the skein relation and the
two-component unlink formula: `V(Hopf) = -T⁵ - T` (corresponding to `-t^{5/2} - t^{1/2}`). -/
theorem jonesPolynomial_hopfLink : braidJonesPolynomial hopfLinkBraid = -T 5 - T 1 := by
  have hskein := hopfLinkBraid_skein_eq
  have htwo :
      braidJonesPolynomial ⟨1, 1⟩ = -(T 1 + T (-1)) * braidJonesPolynomial ⟨0, 1⟩ := by
    have h1 :
        (1 : TauCeti.BraidGroup 2) = TauCeti.BraidGroup.strandIncl (1 : TauCeti.BraidGroup 1) :=
      (map_one TauCeti.BraidGroup.strandIncl).symm
    rw [h1, jonesPolynomial_braid_split_unknot]
  rw [htwo, braidJonesPolynomial_one_strand (1 : TauCeti.BraidGroup 1)] at hskein
  have hm := congrArg ((T 2 : ℤ[T;T⁻¹]) * ·) hskein
  have hlhs :
      (T 2 : ℤ[T;T⁻¹]) *
        (T (-2) * braidJonesPolynomial hopfLinkBraid -
          T 2 * (-(T 1 + T (-1)) * 1) + (T (-1) - T 1) * 1) =
        braidJonesPolynomial hopfLinkBraid + T 5 + T 1 := by
    calc
      (T 2 : ℤ[T;T⁻¹]) *
          (T (-2) * braidJonesPolynomial hopfLinkBraid -
            T 2 * (-(T 1 + T (-1)) * 1) + (T (-1) - T 1) * 1)
        = (T 2 * T (-2)) * braidJonesPolynomial hopfLinkBraid +
            (T 2 * T 2) * T 1 + (T 2 * T 2) * T (-1) +
            T 2 * T (-1) - T 2 * T 1 := by ring
      _ = T (2 + -2) * braidJonesPolynomial hopfLinkBraid +
            T (2 + 2) * T 1 + T (2 + 2) * T (-1) +
            T (2 + -1) - T (2 + 1) := by simp only [T_mul_T]
      _ = 1 * braidJonesPolynomial hopfLinkBraid +
            T ((2 + 2) + 1) + T ((2 + 2) + -1) + T (2 + -1) - T (2 + 1) := by
            rw [show (2 + -2 : ℤ) = 0 by norm_num, T_zero, T_mul_T, T_mul_T]
      _ = braidJonesPolynomial hopfLinkBraid + T 5 + T 1 := by
            rw [show (2 + 2 + 1 : ℤ) = 5 by norm_num, show (2 + 2 + -1 : ℤ) = 3 by norm_num,
              show (2 + -1 : ℤ) = 1 by norm_num, show (2 + 1 : ℤ) = 3 by norm_num]
            ring
  rw [hlhs, mul_zero] at hm
  linear_combination hm

end Papers.arxiv_2202_06118
