module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Papers.arxiv_2211_01076.Factorizations
public import Papers.arxiv_2211_01076.RabinCertificates

/-!
# Concrete Factorization Counts and Enumerations in Subsection 7.4

Over `ZMod 2` and `ZMod 3`, this module formalizes the exact enumeration and divisibility
examples in Subsection 7.4 (`Examples`, Examples (1)–(2)) of Dinesh S. Thakur, *Fermat-Wilson
Supercongruences, arithmetic derivatives and strange factorizations*, Journal de Théorie des
Nombres de Bordeaux (2024), `arXiv:2211.01076` (v1), via computable `List ℕ` Rabin
irreducibility and factor certificates from `RabinCertificates`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Certificate Tables and Computable Verification -/

section CertificateTables

private def irrCertsThreeSixPosOne : List (List ℕ × List (ℕ × List ℕ × List ℕ)) := [
  ([2, 1, 0, 0, 0, 0, 1], [(2, [2, 2, 0, 2], [0, 2, 1, 1, 2, 2]), (3, [2], [0, 2, 2])]),
  ([2, 1, 0, 1, 0, 0, 1], [(2, [1, 2, 0, 2], [1, 2, 2, 1, 1, 2]), (3, [2], [0, 1, 2])]),
  ([1, 1, 0, 2, 0, 0, 1], [(2, [0, 2, 0, 2], [2, 1, 0, 2, 0, 2]), (3, [2], [1, 0, 2])]) ]

private def irrCertsThreeSixNegOne : List (List ℕ × List (ℕ × List ℕ × List ℕ)) := [
  ([2, 2, 0, 0, 0, 0, 1], [(2, [2, 1, 0, 1], [0, 2, 2, 1, 1, 2]), (3, [2], [0, 2, 1])]),
  ([1, 2, 0, 1, 0, 0, 1], [(2, [0, 1, 0, 1], [1, 1, 0, 2, 0, 2]), (3, [2], [2, 0, 1])]),
  ([2, 2, 0, 2, 0, 0, 1], [(2, [1, 1, 0, 1], [2, 2, 1, 1, 2, 2]), (3, [2], [0, 1, 1])]) ]

private def redCertsThreeSixWilson : List (List ℕ × List ℕ) := [
  ([1, 0, 0, 0, 0, 0, 1], [1, 0, 1]), ([2, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([2, 0, 0, 2, 0, 0, 1], [2, 2, 1]), ([2, 0, 0, 0, 1, 0, 1], [2, 1, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 1], [2, 0, 1, 1]), ([1, 2, 0, 0, 1, 0, 1], [1, 2, 1, 1]),
  ([2, 0, 0, 0, 2, 0, 1], [1, 0, 1]), ([2, 2, 0, 1, 2, 0, 1], [2, 2, 1]),
  ([2, 1, 0, 2, 2, 0, 1], [2, 1, 1]) ]

private def irrCertsThreeSixWilson : List (List ℕ × List (ℕ × List ℕ × List ℕ)) :=
  irrCertsThreeSixPosOne ++ irrCertsThreeSixNegOne ++ [
  ([1, 0, 0, 1, 1, 0, 1], [(2, [2, 1, 2, 1], [2, 2, 1, 0, 2]), (3, [0, 2, 0, 2], [1, 0, 2, 1, 2])]),
  ([1, 1, 0, 1, 1, 0, 1], [(2, [0, 2, 2, 1], [1, 0, 1, 2, 2]), (3, [1, 2, 0, 2], [0, 0, 2, 0, 2])]),
  ([2, 2, 0, 1, 1, 0, 1], [(2, [2, 0, 2, 1], [0, 1, 1, 1, 2]), (3, [2, 2, 0, 2], [1, 0, 2, 2, 2])]),
  ([1, 0, 0, 2, 1, 0, 1], [(2, [2, 2, 2, 2], [1, 2, 2, 0, 1]), (3, [0, 1, 0, 1], [2, 0, 1, 1, 1])]),
  ([2, 1, 0, 2, 1, 0, 1], [(2, [2, 0, 2, 2], [0, 1, 2, 1, 1]), (3, [2, 1, 0, 1], [2, 0, 1, 2, 1])]),
  ([1, 2, 0, 2, 1, 0, 1], [(2, [0, 1, 2, 2], [2, 0, 2, 2, 1]), (3, [1, 1, 0, 1], [0, 0, 1, 0, 1])]),
  ([1, 0, 0, 0, 2, 0, 1], [(2, [1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 2]), (3, [1], [0, 0, 0, 1, 0, 2])]),
  ([1, 2, 0, 1, 2, 0, 1], [(2, [2, 1, 0, 1, 1], [2, 1, 2, 2, 1, 2]), (3, [1], [0, 1, 2, 0, 1, 2])]),
  ([1, 1, 0, 2, 2, 0, 1], [(2, [2, 2, 0, 2, 1], [1, 1, 1, 2, 2, 2]),
    (3, [1], [0, 1, 1, 0, 2, 2])]) ]

private def redCertsThreeNinePosOne : List (List ℕ × List ℕ) := [
  ([1, 1, 0, 1, 0, 0, 0, 0, 0, 1], [2, 0, 1, 1]), ([2, 1, 0, 1, 0, 0, 0, 0, 0, 1], [1, 0, 2, 1]) ]

private def redCertsThreeNineNegOne : List (List ℕ × List ℕ) := [
  ([1, 2, 0, 0, 0, 0, 0, 0, 0, 1], [2, 2, 0, 1]), ([2, 2, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 0, 1]),
  ([1, 2, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1]), ([2, 2, 0, 1, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 1, 0, 0, 1], [2, 2, 1]), ([2, 2, 0, 0, 0, 0, 2, 0, 0, 1], [1, 0, 1]),
  ([1, 2, 0, 1, 0, 0, 2, 0, 0, 1], [2, 2, 1]), ([1, 2, 0, 2, 0, 0, 2, 0, 0, 1], [2, 1, 1]) ]

private def irrCertsThreeNinePosOne : List (List ℕ × List (ℕ × List ℕ × List ℕ)) := [
  ([2, 1, 0, 0, 0, 0, 1, 0, 0, 1], [(3, [0, 0, 1, 2, 0, 2, 1], [1, 0, 2, 0, 2, 0, 1, 2, 2])]),
  ([1, 1, 0, 1, 0, 0, 1, 0, 0, 1], [(3, [1, 2, 2, 2, 2, 2, 1], [0, 1, 1, 2, 0, 2, 1, 1, 2])]),
  ([2, 1, 0, 2, 0, 0, 1, 0, 0, 1], [(3, [0, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1, 2, 0, 2])]),
  ([1, 1, 0, 0, 0, 0, 2, 0, 0, 1], [(3, [0, 0, 2, 2, 0, 2, 2], [2, 0, 1, 0, 1, 0, 2, 2, 1])]),
  ([2, 1, 0, 1, 0, 0, 2, 0, 0, 1], [(3, [2, 2, 1, 2, 1, 2, 2], [0, 1, 2, 2, 0, 2, 2, 1, 1])]),
  ([1, 1, 0, 2, 0, 0, 2, 0, 0, 1], [(3, [0, 0, 0, 0, 2, 2, 2], [2, 0, 2, 0, 1, 1, 1, 0, 1])]) ]

private def redCertsTwoFourteen : List (List ℕ × List ℕ) := [
  ([1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1]),
  ([1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 0, 1, 1, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1]),
  ([1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1], [1, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 1]),
  ([1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1]),
  ([1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 1, 1]),
  ([1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1], [1, 1, 0, 1]),
  ([1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 1, 1]),
  ([1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1], [1, 1, 1]),
  ([1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 1, 1, 1, 0, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 1]),
  ([1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1], [1, 0, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1], [1, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 0, 1, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 1, 0, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [1, 1, 1]) ]

private abbrev Cert214Row := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def irrCertsTwoFourteenData : List Cert214Row := [
  ([1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
   [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [1, 1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
   [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1]),
  ([1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
   [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0], [1], [1, 0, 0, 0, 1, 0, 0, 1],
   [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
   [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0],
   [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0], [1, 0, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0],
   [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0], [1], [1, 1, 1, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]),
  ([1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0], [1, 0, 1, 1], [1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0],
   [1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0, 1, 0, 1, 1, 1],
   [1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1]),
  ([1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0],
   [1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], [1], [1, 1, 1, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]),
  ([1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], [1, 0, 1, 1], [1, 0, 0, 1, 1, 1, 1, 0, 0, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0],
   [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0], [1], [1, 1, 1, 0, 0, 0, 1, 1, 1, 1],
   [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1]),
  ([1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 1, 1], [1, 1, 1, 0, 1, 0, 1],
   [0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1]) ]

private def irrCertsTwoFourteen : List (List ℕ × List (ℕ × List ℕ × List ℕ)) :=
  irrCertsTwoFourteenData.map fun r ↦
    (r.1, [(7, r.2.2.2.2.1, r.2.2.2.2.2.1), (2, r.2.2.2.1, r.2.2.2.2.2.2)])

private def pListConstDeriv (p d c : ℕ) (l : List ℕ) : Bool :=
  (l.getD 1 0 == c) &&
    (List.range d).all fun k ↦ !decide (1 ≤ k) || decide (p ∣ k + 1) || (l.getD (k + 1) 0 == 0)

private def pListThreeSixWilson (l : List ℕ) : Bool := l.getD 2 0 == 0 && l.getD 5 0 == 0

private def checkTwoFourteenRow (r : Cert214Row) : Bool :=
  let (f, x7, x10, u2, u7, v7, v2) := r; let x3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1]
  decide (f.length = 15) && f.all (fun x ↦ decide (x < 2)) && (f.getLast? == some 1) &&
  pListConstDeriv 2 14 1 f &&
  (natPolyFrobPow 2 f 3 [0, 1] == x3) && (natPolyFrobPow 2 f 4 x3 == x7) &&
  (natPolyFrobPow 2 f 3 x7 == x10) && (natPolyTrim 2 (natPolyFrobPow 2 f 4 x10) == [0, 1]) &&
  (natPolyTrim 2 (natPolyAdd 2 (natPolyMul 2 u7 f)
    (natPolyMul 2 v7 (natPolySub 2 x7 [0, 1]))) == [1]) && natCheckBezout 2 f (2, u2, v2)

private lemma natPolyFrobPow_add (p : ℕ) (g : List ℕ) :
    ∀ (a b : ℕ) (x : List ℕ),
      natPolyFrobPow p g (a + b) x = natPolyFrobPow p g b (natPolyFrobPow p g a x)
  | 0, _, x => by simp [natPolyFrobPow]
  | a + 1, b, x => by
    rw [Nat.add_right_comm, natPolyFrobPow, natPolyFrobPow]
    exact natPolyFrobPow_add p g a b (natPolyPowMod p g x p)

private lemma natRabinCertValid_of_checkTwoFourteenRow (r : Cert214Row)
    (hr : checkTwoFourteenRow r = true) :
    (natRabinCertValid 2 14 r.1
      [(7, r.2.2.2.2.1, r.2.2.2.2.2.1), (2, r.2.2.2.1, r.2.2.2.2.2.2)] &&
      pListConstDeriv 2 14 1 r.1) = true := by
  rcases r with ⟨f, x7, x10, u2, u7, v7, v2⟩
  dsimp only [checkTwoFourteenRow] at hr; simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hlt⟩, hlast⟩, hp⟩, hx3⟩, hx7⟩, hx10⟩, hx14⟩, hbez7⟩, hbez2⟩ := hr
  have hf7 : natPolyFrobPow 2 f 7 [0, 1] = x7 := by
    rw [show (7 : ℕ) = 3 + 4 from rfl, natPolyFrobPow_add, beq_iff_eq.mp hx3, beq_iff_eq.mp hx7]
  have hf14 : natPolyTrim 2 (natPolyFrobPow 2 f 14 [0, 1]) = [0, 1] := by
    rw [show (14 : ℕ) = (7 + 3) + 4 from rfl, natPolyFrobPow_add, natPolyFrobPow_add,
      hf7, beq_iff_eq.mp hx10, beq_iff_eq.mp hx14]
  have hchk7 : natCheckBezout 2 f (7, u7, v7) = true := by
    change (natPolyTrim 2 (natPolyAdd 2 (natPolyMul 2 u7 f)
      (natPolyMul 2 v7 (natPolySub 2 (natPolyFrobPow 2 f 7 [0, 1]) [0, 1]))) == [1]) = true
    rw [hf7]; exact hbez7
  have hvalid : natRabinCertValid 2 14 f [(7, u7, v7), (2, u2, v2)] = true := by
    change (decide (2 ≤ 14) && decide (f.length = 15) && f.all (fun x ↦ decide (x < 2)) &&
      (f.getLast? == some 1) && (natPolyTrim 2 (natPolyFrobPow 2 f 14 [0, 1]) == [0, 1]) &&
      ((List.range 15).filter (fun ℓ ↦ ℓ.Prime && decide (14 % ℓ = 0))).all (fun ℓ ↦
        [(7, u7, v7), (2, u2, v2)].any fun e ↦ e.1 == 14 / ℓ && natCheckBezout 2 f e)) = true
    rw [show ((List.range 15).filter (fun ℓ ↦ ℓ.Prime && decide (14 % ℓ = 0))) = [2, 7] by decide,
      hf14, beq_self_eq_true, hlast, hlt, hlen, show decide (2 ≤ 14) = true from rfl]
    simp [hchk7, hbez2]
  exact Bool.and_eq_true _ _ |>.mpr ⟨hvalid, hp⟩

private lemma irrCertsThreeSixPosOne_ok :
    irrCertsThreeSixPosOne.all
      (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListConstDeriv 3 6 1 e.1) = true := by decide
private lemma irrCertsThreeSixNegOne_ok :
    irrCertsThreeSixNegOne.all
      (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListConstDeriv 3 6 2 e.1) = true := by decide
private lemma redCertsThreeSixWilson_ok :
    redCertsThreeSixWilson.all (fun e ↦ natFactorCertValid 3 6 e.1 e.2) = true := by decide
private lemma irrCertsThreeSixWilson_ok :
    irrCertsThreeSixWilson.all
      (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListThreeSixWilson e.1) = true := by
  have h1 : (irrCertsThreeSixWilson.take 8).all
      (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListThreeSixWilson e.1) = true := by decide
  have h2 : (irrCertsThreeSixWilson.drop 8).all
      (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListThreeSixWilson e.1) = true := by decide
  rw [← List.take_append_drop 8 irrCertsThreeSixWilson, List.all_append, h1, h2, Bool.and_self]
private lemma redCertsThreeNinePosOne_ok :
    redCertsThreeNinePosOne.all (fun e ↦ natFactorCertValid 3 9 e.1 e.2) = true := by decide
private lemma redCertsThreeNineNegOne_ok :
    redCertsThreeNineNegOne.all (fun e ↦ natFactorCertValid 3 9 e.1 e.2) = true := by decide
private lemma irrCertsThreeNinePosOne_ok :
    irrCertsThreeNinePosOne.all
      (fun e ↦ natRabinCertValid 3 9 e.1 e.2 && pListConstDeriv 3 9 1 e.1) = true := by decide
private lemma redCertsTwoFourteen_p0 :
    (redCertsTwoFourteen.take 5).all (fun e ↦ natFactorCertValid 2 14 e.1 e.2) = true := by
  decide
private lemma redCertsTwoFourteen_p1 :
    ((redCertsTwoFourteen.drop 5).take 5).all
      (fun e ↦ natFactorCertValid 2 14 e.1 e.2) = true := by decide
private lemma redCertsTwoFourteen_p2 :
    ((redCertsTwoFourteen.drop 10).take 5).all
      (fun e ↦ natFactorCertValid 2 14 e.1 e.2) = true := by decide
private lemma redCertsTwoFourteen_p3 :
    (redCertsTwoFourteen.drop 15).all (fun e ↦ natFactorCertValid 2 14 e.1 e.2) = true := by
  decide
private lemma redCertsTwoFourteen_ok :
    redCertsTwoFourteen.all (fun e ↦ natFactorCertValid 2 14 e.1 e.2) = true := by
  rw [← List.take_append_drop 10 redCertsTwoFourteen, List.all_append,
    ← List.take_append_drop 5 (redCertsTwoFourteen.take 10), List.all_append, List.take_take,
    Nat.min_eq_left (by decide), List.drop_take,
    ← List.take_append_drop 5 (redCertsTwoFourteen.drop 10), List.all_append, List.drop_drop,
    redCertsTwoFourteen_p0, redCertsTwoFourteen_p1, redCertsTwoFourteen_p2,
    redCertsTwoFourteen_p3]
  rfl
private lemma irrCertsTwoFourteen_ok :
    irrCertsTwoFourteen.all
      (fun e ↦ natRabinCertValid 2 14 e.1 e.2 && pListConstDeriv 2 14 1 e.1) = true := by
  have hc : ∀ i : Fin 12, checkTwoFourteenRow irrCertsTwoFourteenData[i.val] = true :=
    fun i ↦ by fin_cases i <;> decide
  rw [irrCertsTwoFourteen, List.all_map, List.all_eq_true]
  intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact natRabinCertValid_of_checkTwoFourteenRow _ (hc ⟨i, hi⟩)

private def cov3x2 (c : ℕ) (irrs : List (List ℕ × List (ℕ × List ℕ × List ℕ))) : Bool :=
  (List.range 3).all fun a0 ↦ (List.range 3).all fun a1 ↦
    let f : List ℕ := [a0, c, 0, a1, 0, 0, 1]
    natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
      irrs.any (fun e ↦ e.1 == f)
private def threeSixWilsonCov : Bool :=
  (List.range 3).all fun c0 ↦ (List.range 3).all fun c1 ↦ (List.range 3).all fun c3 ↦
    (List.range 3).all fun c4 ↦
      let f : List ℕ := [c0, c1, 0, c3, c4, 0, 1]
      natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
        redCertsThreeSixWilson.any (fun e ↦ e.1 == f) ||
        irrCertsThreeSixWilson.any (fun e ↦ e.1 == f)
private def cov3x3 (c : ℕ) (reds : List (List ℕ × List ℕ))
    (irrs : List (List ℕ × List (ℕ × List ℕ × List ℕ))) : Bool :=
  (List.range 3).all fun a0 ↦ (List.range 3).all fun a1 ↦ (List.range 3).all fun a2 ↦
    let f : List ℕ := [a0, c, 0, a1, 0, 0, a2, 0, 0, 1]
    natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
      reds.any (fun e ↦ e.1 == f) || irrs.any (fun e ↦ e.1 == f)
private def twoFourteenCov (a0 a1 : ℕ) : Bool :=
  (List.range 2).all fun a2 ↦ (List.range 2).all fun a3 ↦ (List.range 2).all fun a4 ↦
    (List.range 2).all fun a5 ↦ (List.range 2).all fun a6 ↦
      let f : List ℕ := [a0, 1, a1, 0, a2, 0, a3, 0, a4, 0, a5, 0, a6, 0, 1]
      natPolyEval 2 f 0 == 0 || natPolyEval 2 f 1 == 0 ||
        redCertsTwoFourteen.any (fun e ↦ e.1 == f) || irrCertsTwoFourteen.any (fun e ↦ e.1 == f)
private lemma cov3x2_1_ok : cov3x2 1 irrCertsThreeSixPosOne = true := by decide
private lemma cov3x2_2_ok : cov3x2 2 irrCertsThreeSixNegOne = true := by decide
private lemma threeSixWilsonCov_ok : threeSixWilsonCov = true := by decide
private lemma cov3x3_neg_ok : cov3x3 2 redCertsThreeNineNegOne [] = true := by decide
private lemma cov3x3_pos_ok :
    cov3x3 1 redCertsThreeNinePosOne irrCertsThreeNinePosOne = true := by decide
private lemma twoFourteenCov_ok (a0 a1 : Fin 2) :
    twoFourteenCov a0.val a1.val = true := by fin_cases a0 <;> fin_cases a1 <;> decide

end CertificateTables

/-! ### 2. Coefficient Bridges and Exact Enumeration Theorems -/

section Enumerations

private lemma val_eq_zero_zmod {p : ℕ} [NeZero p] {x : ZMod p} (hx : x.val = 0) : x = 0 :=
  ZMod.val_injective p (hx.trans ZMod.val_zero.symm)

private lemma coeff_toNatPoly {p : ℕ} :
    ∀ (l : List ℕ) (i : ℕ), (toNatPoly p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, i + 1 => by simp [coeff_toNatPoly l i]

private lemma polyToNatList_eq_of_fin {p d : ℕ} [NeZero p] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = d) {l : List ℕ} (hlen : l.length = d + 1) (hlt : ∀ x ∈ l, x < p)
    (hcoeff : ∀ i : Fin (d + 1), f.coeff i.val = ((l.getD i.val 0 : ℕ) : ZMod p)) :
    polyToNatList d f = l := by
  have hpoly : f = toNatPoly p l := by
    ext k; rw [coeff_toNatPoly]
    rcases le_or_gt k d with hk | hk
    · exact hcoeff ⟨k, Nat.lt_succ_of_le hk⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hpoly, polyToNatList_toNatPoly hlen hlt]

private lemma coeff_one_eq_of_derivative_eq_C {p : ℕ} {f : (ZMod p)[X]} {c : ZMod p}
    (hder : derivative f = C c) : f.coeff 1 = c := by
  simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one, coeff_C_zero] using
    congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) hder

private lemma coeff_succ_eq_zero_of_derivative_eq_C {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {c : ZMod p} (hder : derivative f = C c) {k : ℕ} (hk : 1 ≤ k) (hndvd : ¬ p ∣ k + 1) :
    f.coeff (k + 1) = 0 := by
  have hc := congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) hder
  rw [coeff_derivative, coeff_C_of_ne_zero (by omega)] at hc
  have hne : ((k : ZMod p) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]; exact (ZMod.natCast_eq_zero_iff (k + 1) p).not.mpr hndvd
  exact (mul_eq_zero.mp hc).resolve_right hne

private lemma getD_polyToNatList_val {p d : ℕ} [NeZero p] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = d) (i : ℕ) : (polyToNatList d f).getD i 0 = (f.coeff i).val := by
  have h0 : ((polyToNatList d f).getD i 0 : ZMod p) = f.coeff i := by
    conv_rhs => rw [← toNatPoly_polyToNatList hdeg]
    exact (coeff_toNatPoly (polyToNatList d f) i).symm
  have hlt : (polyToNatList d f).getD i 0 < p := by
    change (((List.range (d + 1)).map fun j ↦ (f.coeff j).val).getD i 0) < p
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (List.range (d + 1))[i]? <;> simp [NeZero.pos p, ZMod.val_lt]
  have h := congrArg ZMod.val h0
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h

private lemma derivative_eq_C_iff_pListConstDeriv {p d : ℕ} [Fact p.Prime]
    {℘ : (ZMod p)[X]} (hdeg : ℘.natDegree = d) (c : ZMod p) :
    derivative ℘ = C c ↔ pListConstDeriv p d c.val (polyToNatList d ℘) = true := by
  simp only [pListConstDeriv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    getD_polyToNatList_val hdeg]
  refine ⟨fun hder ↦ ⟨congrArg ZMod.val (coeff_one_eq_of_derivative_eq_C hder), fun k _ ↦ ?_⟩, ?_⟩
  · by_cases hk1 : 1 ≤ k
    · by_cases hdvd : p ∣ k + 1
      · exact Or.inl (Or.inr hdvd)
      · right; rw [coeff_succ_eq_zero_of_derivative_eq_C hder hk1 hdvd, ZMod.val_zero]
    · exact Or.inl (Or.inl hk1)
  · rintro ⟨hc1, hrest⟩; ext m; rcases m with _ | m
    · simpa [coeff_derivative] using ZMod.val_injective p hc1
    · rw [coeff_derivative, coeff_C_of_ne_zero (by omega)]
      rcases lt_or_ge (m + 1) d with hlt | hge
      · by_cases hdvd : p ∣ m + 2
        · have h0 : ((m + 1 : ℕ) : ZMod p) + 1 = 0 := by
            rw [← Nat.cast_add_one]; exact (ZMod.natCast_eq_zero_iff (m + 2) p).mpr hdvd
          rw [h0, mul_zero]
        · rcases hrest (m + 1) hlt with (hnot | hdiv) | hzero
          · exact absurd (Nat.succ_pos m) hnot
          · exact absurd hdiv hdvd
          · rw [val_eq_zero_zmod hzero, zero_mul]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : ℘.natDegree < m + 2)]

private lemma coeff_add_two_eq_zero_of_der2 {℘ : (ZMod 3)[X]}
    (hder2 : derivative (derivative ℘) = 0) (k : ℕ) (hndvd : ¬ 3 ∣ (k + 1) * (k + 2)) :
    ℘.coeff (k + 2) = 0 := by
  have hc := congrArg (fun g : (ZMod 3)[X] ↦ g.coeff k) hder2
  rw [coeff_derivative, coeff_derivative, coeff_zero, mul_assoc] at hc
  have hne : (((k + 1 : ℕ) : ZMod 3) + 1) * ((k : ZMod 3) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one (k + 1), ← Nat.cast_add_one k, mul_comm, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff ((k + 1) * (k + 2)) 3).not.mpr hndvd
  exact (mul_eq_zero.mp hc).resolve_right hne

private lemma derivative_derivative_eq_zero_zmod_three_six_iff {℘ : (ZMod 3)[X]}
    (hdeg : ℘.natDegree = 6) :
    derivative (derivative ℘) = 0 ↔ pListThreeSixWilson (polyToNatList 6 ℘) = true := by
  simp only [pListThreeSixWilson, Bool.and_eq_true, beq_iff_eq, getD_polyToNatList_val hdeg]
  refine ⟨fun h ↦ ⟨by rw [coeff_add_two_eq_zero_of_der2 h 0 (by decide), ZMod.val_zero],
      by rw [coeff_add_two_eq_zero_of_der2 h 3 (by decide), ZMod.val_zero]⟩, fun ⟨h2, h5⟩ ↦ ?_⟩
  ext k; rw [coeff_derivative, coeff_derivative, coeff_zero]
  rcases Nat.lt_or_ge k 5 with hk | hk
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [val_eq_zero_zmod h2]
    · rw [show (((1 + 1 : ℕ) : ZMod 3) + 1) = 0 from by decide, mul_zero, zero_mul]
    · rw [show (((2 : ℕ) : ZMod 3) + 1) = 0 from by decide, mul_zero]
    · simp [val_eq_zero_zmod h5]
    · rw [show (((4 + 1 : ℕ) : ZMod 3) + 1) = 0 from by decide, mul_zero, zero_mul]
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : ℘.natDegree < k + 2)]

private lemma cover_three_of_bool {d : ℕ} {f : (ZMod 3)[X]} {l : List ℕ}
    (hl : polyToNatList d f = l) {reds : List (List ℕ × List ℕ)}
    {irrs : List (List ℕ × List (ℕ × List ℕ × List ℕ))}
    (h : (natPolyEval 3 l 0 == 0 || natPolyEval 3 l 1 == 0 || natPolyEval 3 l 2 == 0 ||
      reds.any (fun e ↦ e.1 == l) || irrs.any (fun e ↦ e.1 == l)) = true) :
    (∃ x : Fin 3, natPolyEval 3 (polyToNatList d f) x.val = 0) ∨
      reds.any (fun e ↦ e.1 == polyToNatList d f) = true ∨
      irrs.any (fun e ↦ e.1 == polyToNatList d f) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; rw [hl]
  rcases h with (((h0 | h1) | h2) | hr) | hi
  · exact Or.inl ⟨0, h0⟩
  · exact Or.inl ⟨1, h1⟩
  · exact Or.inl ⟨2, h2⟩
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hi)

private lemma polyToNatList_of_derivative_eq_C {p d : ℕ} [Fact p.Prime] {℘ : (ZMod p)[X]}
    (hmon : ℘.Monic) (hdeg : ℘.natDegree = d) {c : ZMod p} (hder : derivative ℘ = C c) :
    polyToNatList d ℘ = (List.range (d + 1)).map (fun i ↦ if i = 1 then c.val
      else if i = d then 1 else if 2 ≤ i ∧ ¬ p ∣ i then 0 else (℘.coeff i).val) := by
  refine polyToNatList_eq_of_fin hdeg (by simp) ?_ fun i ↦ ?_
  · simp only [List.mem_map, List.mem_range]; rintro _ ⟨_, _, rfl⟩
    split_ifs
    · exact ZMod.val_lt c
    · exact Nat.Prime.one_lt Fact.out
    · exact NeZero.pos p
    · exact ZMod.val_lt _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some]
    split_ifs with h1 hd_eq h2
    · rw [h1]; exact (coeff_one_eq_of_derivative_eq_C hder).trans (ZMod.natCast_zmod_val c).symm
    · rw [hd_eq]; exact (hdeg ▸ hmon.coeff_natDegree).trans Nat.cast_one.symm
    · have hk : 1 ≤ i.val - 1 := by omega
      have hnd : ¬ p ∣ (i.val - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]; exact h2.2
      have h0 := coeff_succ_eq_zero_of_derivative_eq_C hder hk hnd
      rw [Nat.sub_add_cancel (by omega)] at h0; exact h0.trans Nat.cast_zero.symm
    · exact (ZMod.natCast_zmod_val _).symm

private lemma polyToNatList_three_six {℘ : (ZMod 3)[X]} (hmon : ℘.Monic) (hdeg : ℘.natDegree = 6)
    (c : ZMod 3) (hder : derivative ℘ = C c) :
    polyToNatList 6 ℘ = [(℘.coeff 0).val, c.val, 0, (℘.coeff 3).val, 0, 0, 1] :=
  (polyToNatList_of_derivative_eq_C hmon hdeg hder).trans rfl

private lemma polyToNatList_three_six_wilson {℘ : (ZMod 3)[X]} (hmon : ℘.Monic)
    (hdeg : ℘.natDegree = 6) (hder2 : derivative (derivative ℘) = 0) :
    polyToNatList 6 ℘ =
      [(℘.coeff 0).val, (℘.coeff 1).val, 0, (℘.coeff 3).val, (℘.coeff 4).val, 0, 1] := by
  refine polyToNatList_eq_of_fin hdeg rfl (by simp [ZMod.val_lt]) fun i ↦ ?_
  match i.val, i.isLt with
  | 0, _ | 1, _ | 3, _ | 4, _ => exact (ZMod.natCast_zmod_val _).symm
  | 6, _ => exact (hdeg ▸ hmon.coeff_natDegree).trans Nat.cast_one.symm
  | 2, _ | 5, _ =>
    exact (coeff_add_two_eq_zero_of_der2 hder2 _ (by decide)).trans Nat.cast_zero.symm
  | _ + 7, hi => exact absurd hi (by omega)

private lemma polyToNatList_three_nine {℘ : (ZMod 3)[X]} (hmon : ℘.Monic) (hdeg : ℘.natDegree = 9)
    (c : ZMod 3) (hder : derivative ℘ = C c) :
    polyToNatList 9 ℘ =
      [(℘.coeff 0).val, c.val, 0, (℘.coeff 3).val, 0, 0, (℘.coeff 6).val, 0, 0, 1] :=
  (polyToNatList_of_derivative_eq_C hmon hdeg hder).trans rfl

private lemma polyToNatList_two_fourteen {℘ : (ZMod 2)[X]} (hmon : ℘.Monic)
    (hdeg : ℘.natDegree = 14) (hder : derivative ℘ = C 1) :
    polyToNatList 14 ℘ = [(℘.coeff 0).val, 1, (℘.coeff 2).val, 0, (℘.coeff 4).val, 0,
      (℘.coeff 6).val, 0, (℘.coeff 8).val, 0, (℘.coeff 10).val, 0, (℘.coeff 12).val, 0, 1] :=
  (polyToNatList_of_derivative_eq_C hmon hdeg hder).trans rfl

attribute [local instance 10] Classical.propDecidable

private lemma filter_monicIrred_congr {p d : ℕ} [Fact p.Prime] (P Q : (ZMod p)[X] → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ ℘ : (ZMod p)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = d → (P ℘ ↔ Q ℘)) :
    (monicIrreduciblesFinset (ZMod p) d).filter P =
      (monicIrreduciblesFinset (ZMod p) d).filter Q := by
  ext ℘; simp only [Finset.mem_filter, and_congr_right_iff]; intro h℘
  obtain ⟨hm, hi, hd⟩ := mem_monicIrreduciblesFinset.mp h℘; exact h ℘ hm hi hd

private lemma specialWilson_iff_deriv {p d : ℕ} [Fact p.Prime] (hd : 1 < d) {c c' : ZMod p}
    (hc : c ≠ 0) {℘ : (ZMod p)[X]} (hm : ℘.Monic) (hi : Irreducible ℘) (hdeg : ℘.natDegree = d)
    (hs : (-1 : (ZMod p)[X]) ^ (d - 1) * C c = C c') :
    ℘ ∣ carlitzL (ZMod p) (d - 1) - C c ↔ derivative ℘ = C c' := by
  have h := (specialWilson_tfae hd hc hm hi hdeg).out 1 3; rwa [hs] at h

private lemma card_constDeriv_zmod_three_six_aux (c : ZMod 3)
    (certs : List (List ℕ × List (ℕ × List ℕ × List ℕ))) (hlen : certs.length = 3)
    (hok : certs.all (fun e ↦ natRabinCertValid 3 6 e.1 e.2 && pListConstDeriv 3 6 c.val e.1) =
      true) (hnodup : (certs.map Prod.fst).Nodup) (hcov : cov3x2 c.val certs = true) :
    ((monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ derivative ℘ = C c)).card = 3 := by
  have hcover : ∀ ℘ : (ZMod 3)[X], ℘.Monic → ℘.natDegree = 6 → derivative ℘ = C c →
      (∃ x : Fin 3, natPolyEval 3 (polyToNatList 6 ℘) x.val = 0) ∨
      ([] : List (List ℕ × List ℕ)).any (fun e ↦ e.1 == polyToNatList 6 ℘) = true ∨
      certs.any (fun e ↦ e.1 == polyToNatList 6 ℘) = true := fun ℘ hmon hdeg hder ↦ by
    simp only [cov3x2, List.all_eq_true, List.mem_range] at hcov
    exact cover_three_of_bool (polyToNatList_three_six hmon hdeg c hder) (by
      simpa using hcov (℘.coeff 0).val (ZMod.val_lt _) (℘.coeff 3).val (ZMod.val_lt _))
  exact (card_filter_monicIrreduciblesFinset_of_certs 3 6 (by decide)
    (fun ℘ ↦ derivative ℘ = C c) (pListConstDeriv 3 6 c.val) certs []
    (fun ℘ _ _ hdeg ↦ derivative_eq_C_iff_pListConstDeriv hdeg c)
    hok hnodup (by decide) hcover).1.trans hlen

/-- **Example 7.4(1) (`q = 3, d = 6`, constant derivatives)**: over `ZMod 3`, there are `6` monic
irreducibles of degree `6` with nonzero constant derivative (`3` with derivative `1` dividing
`L_5 + 1` with multiplicity at least `2`, and `3` with derivative `-1` dividing `L_5 - 1` with
multiplicity at least `2`). -/
theorem card_constDeriv_zmod_three_six :
    let S := monicIrreduciblesFinset (ZMod 3) 6
    (S.filter (fun ℘ ↦ ∃ c : ZMod 3, c ≠ 0 ∧ derivative ℘ = C c)).card = 6 ∧
      (S.filter (fun ℘ ↦ derivative ℘ = C 1)).card = 3 ∧
      (S.filter (fun ℘ ↦ derivative ℘ = C (-1))).card = 3 ∧
      (∀ ℘ ∈ S.filter (fun ℘ ↦ derivative ℘ = C 1), ℘ ^ 2 ∣ carlitzL (ZMod 3) 5 + 1) ∧
      (∀ ℘ ∈ S.filter (fun ℘ ↦ derivative ℘ = C (-1)), ℘ ^ 2 ∣ carlitzL (ZMod 3) 5 - 1) := by
  intro S
  have hpos := card_constDeriv_zmod_three_six_aux 1 irrCertsThreeSixPosOne rfl
    irrCertsThreeSixPosOne_ok (by decide) cov3x2_1_ok
  have hneg := card_constDeriv_zmod_three_six_aux (-1) irrCertsThreeSixNegOne rfl
    irrCertsThreeSixNegOne_ok (by decide) cov3x2_2_ok
  have hunion : S.filter (fun ℘ ↦ ∃ c : ZMod 3, c ≠ 0 ∧ derivative ℘ = C c) =
      S.filter (fun ℘ ↦ derivative ℘ = C 1) ∪ S.filter (fun ℘ ↦ derivative ℘ = C (-1)) := by
    ext ℘; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hS, c, hc, hder⟩ ↦ ?_, by rintro (⟨hS, h⟩ | ⟨hS, h⟩) <;>
      [exact ⟨hS, 1, by decide, h⟩; exact ⟨hS, -1, by decide, h⟩]⟩
    rcases (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1) c hc with rfl | rfl <;>
      [exact Or.inl ⟨hS, hder⟩; exact Or.inr ⟨hS, hder⟩]
  have hdisj : Disjoint (S.filter (fun ℘ ↦ derivative ℘ = C 1))
      (S.filter (fun ℘ ↦ derivative ℘ = C (-1))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (C_inj.mp (h1.symm.trans h2)) (by decide)
  have hdvd : ∀ (c c' : ZMod 3), c' ≠ 0 → c = -c' →
      ∀ ℘ ∈ S.filter (fun ℘ ↦ derivative ℘ = C c), ℘ ^ 2 ∣ carlitzL (ZMod 3) 5 - C c' := by
    intro c c' hc' hcc' ℘ h℘; rw [Finset.mem_filter, mem_monicIrreduciblesFinset] at h℘
    obtain ⟨⟨hmon, hirr, hdeg⟩, hder⟩ := h℘
    have hs : (-1 : (ZMod 3)[X]) ^ (6 - 1) * C c' = C c := by
      rw [hcc', show (6 - 1 : ℕ) = 2 * 2 + 1 from rfl, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul, pow_one, neg_one_mul, ← C_neg]
    have hpow := pow_char_sub_one_dvd_carlitzL_sub_C (by decide : 1 < 6) hc' hmon hirr hdeg
      ((specialWilson_iff_deriv (by decide : 1 < 6) hc' hmon hirr hdeg hs).mpr hder)
    rwa [ZMod.ringChar_zmod_n] at hpow
  refine ⟨by rw [hunion, Finset.card_union_of_disjoint hdisj, hpos, hneg], hpos, hneg, ?_, ?_⟩
  · intro ℘ h℘; simpa [C_neg, C_1, sub_neg_eq_add] using hdvd 1 (-1) (by decide) (by decide) ℘ h℘
  · intro ℘ h℘; simpa [C_1] using hdvd (-1) 1 (by decide) (by decide) ℘ h℘

/-- **Example 7.4(1) (`q = 3, d = 6`, Wilson primes)**: over `ZMod 3`, there are `15` monic
irreducible Wilson primes of degree `6` (equivalently having vanishing second derivative or dividing
`-derivative (carlitzL (ZMod 3) 5)`). -/
theorem card_wilson_zmod_three_six :
    let S := monicIrreduciblesFinset (ZMod 3) 6
    (S.filter (fun ℘ ↦ derivative (derivative ℘) = 0)).card = 15 ∧
      (S.filter (fun ℘ ↦ IsWilsonPrime (ZMod 3) ℘)).card = 15 ∧
      (S.filter (fun ℘ ↦ ℘ ∣ -derivative (carlitzL (ZMod 3) 5))).card = 15 := by
  intro S; dsimp only [S]
  have hcover : ∀ ℘ : (ZMod 3)[X], ℘.Monic → ℘.natDegree = 6 → derivative (derivative ℘) = 0 →
      (∃ x : Fin 3, natPolyEval 3 (polyToNatList 6 ℘) x.val = 0) ∨
      redCertsThreeSixWilson.any (fun e ↦ e.1 == polyToNatList 6 ℘) = true ∨
      irrCertsThreeSixWilson.any (fun e ↦ e.1 == polyToNatList 6 ℘) = true :=
    fun ℘ hmon hdeg hder2 ↦ by
      have h := threeSixWilsonCov_ok; simp only [threeSixWilsonCov, List.all_eq_true,
        List.mem_range] at h
      exact cover_three_of_bool (polyToNatList_three_six_wilson hmon hdeg hder2)
        (h (℘.coeff 0).val (ZMod.val_lt _) (℘.coeff 1).val (ZMod.val_lt _)
          (℘.coeff 3).val (ZMod.val_lt _) (℘.coeff 4).val (ZMod.val_lt _))
  have hcard0 : ((monicIrreduciblesFinset (ZMod 3) 6).filter
      (fun ℘ ↦ derivative (derivative ℘) = 0)).card = 15 :=
    (card_filter_monicIrreduciblesFinset_of_certs 3 6 (by decide)
      (fun ℘ ↦ derivative (derivative ℘) = 0) pListThreeSixWilson irrCertsThreeSixWilson
      redCertsThreeSixWilson
      (fun ℘ _ _ hdeg ↦ derivative_derivative_eq_zero_zmod_three_six_iff hdeg)
      irrCertsThreeSixWilson_ok (by decide) redCertsThreeSixWilson_ok hcover).1.trans (by decide)
  have hp3 : 2 < ringChar (ZMod 3) := by rw [ZMod.ringChar_zmod_n]; decide
  have hfw := filter_monicIrred_congr (d := 6) (fun ℘ ↦ IsWilsonPrime (ZMod 3) ℘)
    (fun ℘ ↦ derivative (derivative ℘) = 0)
    (fun _ hm hi hd ↦ (wilson_tfae_carlitzHarmonic hp3 hm hi hd).out 1 2)
  have hfd := filter_monicIrred_congr (d := 6) (fun ℘ ↦ ℘ ∣ -derivative (carlitzL (ZMod 3) 5))
    (fun ℘ ↦ derivative (derivative ℘) = 0) (fun _ hm hi hd ↦ by
      simpa only [show (6 - 1 : ℕ) = 5 from rfl] using
        (wilson_tfae_carlitzHarmonic hp3 hm hi hd).out 3 2)
  exact ⟨hcard0, by rw [hfw, hcard0], by rw [hfd, hcard0]⟩

private lemma specialWilson_zmod_three_nine_iff {℘ : (ZMod 3)[X]} (hmon : ℘.Monic)
    (hirr : Irreducible ℘) (hdeg : ℘.natDegree = 9) :
    ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1 ↔ ℘ ∣ carlitzL (ZMod 3) 8 - 1 := by
  have hfac : carlitzL (ZMod 3) 8 ^ 2 - 1 =
      (carlitzL (ZMod 3) 8 - 1) * (carlitzL (ZMod 3) 8 + 1) := by ring
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ hfac ▸ dvd_mul_of_dvd_left hdvd _⟩
  rw [hfac] at hdvd; rcases hirr.prime.dvd_mul.mp hdvd with hsub | hadd
  · exact hsub
  · exfalso
    have hs : (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (-1 : ZMod 3) = C (-1) := by
      rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow, one_mul]
    have hder := (specialWilson_iff_deriv (by decide : 1 < 9) (by decide : (-1 : ZMod 3) ≠ 0)
      hmon hirr hdeg hs).mp (by simpa only [C_neg, C_1, sub_neg_eq_add] using hadd)
    have hcover : ∀ g : (ZMod 3)[X], g.Monic → g.natDegree = 9 → derivative g = C (-1) →
        (∃ x : Fin 3, natPolyEval 3 (polyToNatList 9 g) x.val = 0) ∨
        redCertsThreeNineNegOne.any (fun e ↦ e.1 == polyToNatList 9 g) = true ∨
        ([] : List (List ℕ × List (ℕ × List ℕ × List ℕ))).any (fun e ↦ e.1 == polyToNatList 9 g) =
          true := fun g hg_mon hg_deg hg_der ↦ by
      have h := cov3x3_neg_ok; simp only [cov3x3, List.all_eq_true, List.mem_range] at h
      exact cover_three_of_bool (polyToNatList_three_nine hg_mon hg_deg (-1) hg_der) (by
        simpa using h (g.coeff 0).val (ZMod.val_lt _) (g.coeff 3).val (ZMod.val_lt _)
          (g.coeff 6).val (ZMod.val_lt _))
    obtain ⟨_, he, _⟩ := forall_mem_filter_monicIrreduciblesFinset_of_certs 3 9 (by decide)
      (fun g ↦ derivative g = C (-1)) [] redCertsThreeNineNegOne redCertsThreeNineNegOne_ok
      hcover ℘ (Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hmon, hirr, hdeg⟩, hder⟩)
    exact List.not_mem_nil he

/-- **Example 7.4(1) (`q = 3, d = 9`)**: over `ZMod 3`, there are `6` monic irreducibles of
degree `9` dividing `L_8 ^ 2 - 1`, and all `6` divide `L_8 - 1`. -/
theorem card_specialWilson_zmod_three_nine :
    let S := monicIrreduciblesFinset (ZMod 3) 9
    (S.filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1)).card = 6 ∧
      (S.filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 - 1)).card = 6 ∧
      (∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 9 →
        ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1 → ℘ ∣ carlitzL (ZMod 3) 8 - 1) := by
  intro S; dsimp only [S]
  have hcover : ∀ ℘ : (ZMod 3)[X], ℘.Monic → ℘.natDegree = 9 → derivative ℘ = C 1 →
      (∃ x : Fin 3, natPolyEval 3 (polyToNatList 9 ℘) x.val = 0) ∨
      redCertsThreeNinePosOne.any (fun e ↦ e.1 == polyToNatList 9 ℘) = true ∨
      irrCertsThreeNinePosOne.any (fun e ↦ e.1 == polyToNatList 9 ℘) = true :=
    fun ℘ hmon hdeg hder ↦ by
      have h := cov3x3_pos_ok; simp only [cov3x3, List.all_eq_true, List.mem_range] at h
      exact cover_three_of_bool (polyToNatList_three_nine hmon hdeg 1 hder)
        (h (℘.coeff 0).val (ZMod.val_lt _) (℘.coeff 3).val (ZMod.val_lt _)
          (℘.coeff 6).val (ZMod.val_lt _))
  have hcard_der : ((monicIrreduciblesFinset (ZMod 3) 9).filter
      (fun ℘ ↦ derivative ℘ = C 1)).card = 6 :=
    (card_filter_monicIrreduciblesFinset_of_certs 3 9 (by decide)
      (fun ℘ ↦ derivative ℘ = C 1) (pListConstDeriv 3 9 1) irrCertsThreeNinePosOne
      redCertsThreeNinePosOne (fun ℘ _ _ hdeg ↦ derivative_eq_C_iff_pListConstDeriv hdeg 1)
      irrCertsThreeNinePosOne_ok (by decide) redCertsThreeNinePosOne_ok hcover).1.trans (by decide)
  have hf_sub := filter_monicIrred_congr (d := 9) (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 - 1)
    (fun ℘ ↦ derivative ℘ = C 1) fun _ hm hi hd ↦ by
      have hs : (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (1 : ZMod 3) = C 1 := by
        rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow, one_mul]
      simpa only [C_1] using specialWilson_iff_deriv (by decide : 1 < 9)
        (by decide : (1 : ZMod 3) ≠ 0) hm hi hd hs
  have hf_sq := filter_monicIrred_congr (d := 9) (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1)
    (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 - 1) fun _ hm hi hd ↦
      specialWilson_zmod_three_nine_iff hm hi hd
  exact ⟨by rw [hf_sq, hf_sub, hcard_der], by rw [hf_sub, hcard_der],
    fun _ hm hi hd ↦ (specialWilson_zmod_three_nine_iff hm hi hd).mp⟩

/-- **Example 7.4(2) (`q = 2, d = 14`)**: over `ZMod 2`, there are `12` monic irreducibles of
degree `14` with nonzero constant derivative, equivalently dividing `L_{13} + 1`. -/
theorem card_constDeriv_zmod_two_fourteen :
    let S := monicIrreduciblesFinset (ZMod 2) 14
    (S.filter (fun ℘ ↦ ∃ c : ZMod 2, c ≠ 0 ∧ derivative ℘ = C c)).card = 12 ∧
      (S.filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 2) 13 + 1)).card = 12 := by
  intro S; dsimp only [S]
  have hcover : ∀ ℘ : (ZMod 2)[X], ℘.Monic → ℘.natDegree = 14 → derivative ℘ = C 1 →
      (∃ x : Fin 2, natPolyEval 2 (polyToNatList 14 ℘) x.val = 0) ∨
      redCertsTwoFourteen.any (fun e ↦ e.1 == polyToNatList 14 ℘) = true ∨
      irrCertsTwoFourteen.any (fun e ↦ e.1 == polyToNatList 14 ℘) = true :=
    fun ℘ hmon hdeg hder ↦ by
      have hcov := twoFourteenCov_ok ⟨(℘.coeff 0).val, ZMod.val_lt _⟩
        ⟨(℘.coeff 2).val, ZMod.val_lt _⟩
      simp only [twoFourteenCov, List.all_eq_true, List.mem_range] at hcov
      have hb := hcov (℘.coeff 4).val (ZMod.val_lt _) (℘.coeff 6).val (ZMod.val_lt _)
        (℘.coeff 8).val (ZMod.val_lt _) (℘.coeff 10).val (ZMod.val_lt _)
        (℘.coeff 12).val (ZMod.val_lt _)
      rw [← polyToNatList_two_fourteen hmon hdeg hder] at hb
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with ((r0 | r1) | hr) | hi
      · exact Or.inl ⟨0, r0⟩
      · exact Or.inl ⟨1, r1⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr hi)
  have hcard_der : ((monicIrreduciblesFinset (ZMod 2) 14).filter
      (fun ℘ ↦ derivative ℘ = C 1)).card = 12 :=
    (card_filter_monicIrreduciblesFinset_of_certs 2 14 (by decide)
      (fun ℘ ↦ derivative ℘ = C 1) (pListConstDeriv 2 14 1) irrCertsTwoFourteen
      redCertsTwoFourteen (fun ℘ _ _ hdeg ↦ derivative_eq_C_iff_pListConstDeriv hdeg 1)
      irrCertsTwoFourteen_ok (by decide) redCertsTwoFourteen_ok hcover).1.trans (by decide)
  have hfc := filter_monicIrred_congr (d := 14)
    (fun ℘ ↦ ∃ c : ZMod 2, c ≠ 0 ∧ derivative ℘ = C c) (fun ℘ ↦ derivative ℘ = C 1)
    fun _ _ _ _ ↦ ⟨fun ⟨c, hc, hd⟩ ↦ ((by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc) ▸ hd,
      fun h ↦ ⟨1, by decide, h⟩⟩
  have hfl := filter_monicIrred_congr (d := 14) (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 2) 13 + 1)
    (fun ℘ ↦ derivative ℘ = C 1) fun _ hm hi hd ↦ by
      have hneg1 : (-1 : (ZMod 2)[X]) = 1 := by rw [← C_1, ← C_neg]; exact congrArg C (by decide)
      have hs : (-1 : (ZMod 2)[X]) ^ (14 - 1) * C (1 : ZMod 2) = C 1 := by
        rw [hneg1, one_pow, one_mul]
      have h := specialWilson_iff_deriv (by decide : 1 < 14) (by decide : (1 : ZMod 2) ≠ 0)
        hm hi hd hs
      rwa [show carlitzL (ZMod 2) 13 - C (1 : ZMod 2) = carlitzL (ZMod 2) 13 + 1 from by
        rw [C_1, sub_eq_add_neg, neg_eq_neg_one_mul, hneg1, one_mul]] at h
  exact ⟨by rw [hfc, hcard_der], by rw [hfl, hcard_der]⟩

end Enumerations

/-! ### 3. Joint Non-Vacuity Benchmark -/

section Benchmarks

attribute [local instance 10] Classical.propDecidable

private lemma cert_row_witness {p d : ℕ} [Fact p.Prime] {PList : List ℕ → Bool}
    {certs : List (List ℕ × List (ℕ × List ℕ × List ℕ))}
    (hok : certs.all (fun e ↦ natRabinCertValid p d e.1 e.2 && PList e.1) = true)
    (i : ℕ) {e : List ℕ × List (ℕ × List ℕ × List ℕ)} (hi : certs[i]? = some e)
    (hlen : e.1.length = d + 1) (hlt : ∀ x ∈ e.1, x < p) :
    (toNatPoly p e.1).Monic ∧ (toNatPoly p e.1).natDegree = d ∧ Irreducible (toNatPoly p e.1) ∧
      PList (polyToNatList d (toNatPoly p e.1)) = true := by
  obtain ⟨hc, hp⟩ := (Bool.and_eq_true _ _).mp
    ((List.all_eq_true.mp hok) e (List.mem_of_getElem? hi))
  obtain ⟨hm, hd, hirr⟩ := irreducible_of_natRabinCertValid hc
  exact ⟨hm, hd, hirr, by rwa [polyToNatList_toNatPoly hlen hlt]⟩

/-- Joint non-vacuity benchmark for Subsection 7.4 (`Examples (1)–(2)`), simultaneously verifying
all four exact enumeration theorems together with explicit irreducible polynomial witnesses in each
family via `toNatPoly`. -/
theorem factorizationExamples_nonvacuity :
    let ℘₁ : (ZMod 3)[X] := toNatPoly 3 [2, 1, 0, 0, 0, 0, 1]
    let ℘₂ : (ZMod 3)[X] := toNatPoly 3 [2, 2, 0, 0, 0, 0, 1]
    let ℘₃ : (ZMod 3)[X] := toNatPoly 3 [1, 0, 0, 1, 1, 0, 1]
    let ℘₄ : (ZMod 3)[X] := toNatPoly 3 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1]
    let ℘₅ : (ZMod 2)[X] := toNatPoly 2 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1]
    ((monicIrreduciblesFinset (ZMod 3) 6).filter
      (fun ℘ ↦ ∃ c : ZMod 3, c ≠ 0 ∧ derivative ℘ = C c)).card = 6 ∧
    ((monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ IsWilsonPrime (ZMod 3) ℘)).card = 15 ∧
    ((monicIrreduciblesFinset (ZMod 3) 9).filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1)).card =
      6 ∧
    ((monicIrreduciblesFinset (ZMod 2) 14).filter
      (fun ℘ ↦ ∃ c : ZMod 2, c ≠ 0 ∧ derivative ℘ = C c)).card = 12 ∧
    (℘₁ ∈ (monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ derivative ℘ = C 1) ∧
      ℘₁ ^ 2 ∣ carlitzL (ZMod 3) 5 + 1) ∧
    (℘₂ ∈ (monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ derivative ℘ = C (-1)) ∧
      ℘₂ ^ 2 ∣ carlitzL (ZMod 3) 5 - 1) ∧
    (℘₃ ∈ (monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ IsWilsonPrime (ZMod 3) ℘) ∧
      (∀ c : ZMod 3, c ≠ 0 → derivative ℘₃ ≠ C c)) ∧
    (℘₄ ∈ (monicIrreduciblesFinset (ZMod 3) 9).filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 3) 8 - 1)) ∧
    (℘₅ ∈ (monicIrreduciblesFinset (ZMod 2) 14).filter (fun ℘ ↦ ℘ ∣ carlitzL (ZMod 2) 13 + 1)) := by
  intro ℘₁ ℘₂ ℘₃ ℘₄ ℘₅
  have h1 := card_constDeriv_zmod_three_six; have h2 := card_wilson_zmod_three_six
  have h3 := card_specialWilson_zmod_three_nine; have h4 := card_constDeriv_zmod_two_fourteen
  obtain ⟨hm1, hd1, hi1, hp1⟩ := cert_row_witness irrCertsThreeSixPosOne_ok 0
    (rfl : irrCertsThreeSixPosOne[0]? = some _) rfl (by decide)
  obtain ⟨hm2, hd2, hi2, hp2⟩ := cert_row_witness irrCertsThreeSixNegOne_ok 0
    (rfl : irrCertsThreeSixNegOne[0]? = some _) rfl (by decide)
  obtain ⟨hm3, hd3, hi3, hp3⟩ := cert_row_witness irrCertsThreeSixWilson_ok 6
    (rfl : irrCertsThreeSixWilson[6]? = some _) rfl (by decide)
  obtain ⟨hm4, hd4, hi4, hp4⟩ := cert_row_witness irrCertsThreeNinePosOne_ok 0
    (rfl : irrCertsThreeNinePosOne[0]? = some _) rfl (by decide)
  obtain ⟨hm5, hd5, hi5, hp5⟩ := cert_row_witness irrCertsTwoFourteen_ok 0
    (rfl : irrCertsTwoFourteen[0]? = some _) rfl (by decide)
  have h℘₁_mem : ℘₁ ∈ (monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ derivative ℘ = C 1) :=
    Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hm1, hi1, hd1⟩,
      (derivative_eq_C_iff_pListConstDeriv hd1 1).mpr hp1⟩
  have h℘₂_mem :
      ℘₂ ∈ (monicIrreduciblesFinset (ZMod 3) 6).filter (fun ℘ ↦ derivative ℘ = C (-1)) :=
    Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hm2, hi2, hd2⟩,
      (derivative_eq_C_iff_pListConstDeriv hd2 (-1)).mpr hp2⟩
  have h℘₃_wil : IsWilsonPrime (ZMod 3) ℘₃ := by
    have hp : 2 < ringChar (ZMod 3) := by rw [ZMod.ringChar_zmod_n]; decide
    exact ((wilson_tfae_carlitzHarmonic hp hm3 hi3 hd3).out 1 2).mpr
      ((derivative_derivative_eq_zero_zmod_three_six_iff hd3).mpr hp3)
  have h℘₃_ne : ∀ c : ZMod 3, c ≠ 0 → derivative ℘₃ ≠ C c := fun c hc heq ↦ by
    have hv : (polyToNatList 6 ℘₃).getD 1 0 = 0 := by
      rw [polyToNatList_toNatPoly (by decide) (by decide)]; decide
    rw [getD_polyToNatList_val hd3, coeff_one_eq_of_derivative_eq_C heq] at hv
    exact hc (val_eq_zero_zmod hv)
  have h℘₄_dvd : ℘₄ ∣ carlitzL (ZMod 3) 8 - 1 := by
    have hs : (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (1 : ZMod 3) = C 1 := by
      rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow, one_mul]
    exact (specialWilson_iff_deriv (by decide : 1 < 9) (by decide : (1 : ZMod 3) ≠ 0)
      hm4 hi4 hd4 hs).mpr ((derivative_eq_C_iff_pListConstDeriv hd4 1).mpr hp4)
  have h℘₅_dvd : ℘₅ ∣ carlitzL (ZMod 2) 13 + 1 := by
    have hneg1 : (-1 : (ZMod 2)[X]) = 1 := by rw [← C_1, ← C_neg]; exact congrArg C (by decide)
    have hs : (-1 : (ZMod 2)[X]) ^ (14 - 1) * C (1 : ZMod 2) = C 1 := by
      rw [hneg1, one_pow, one_mul]
    have h' := (specialWilson_iff_deriv (by decide : 1 < 14) (by decide : (1 : ZMod 2) ≠ 0)
      hm5 hi5 hd5 hs).mpr ((derivative_eq_C_iff_pListConstDeriv hd5 1).mpr hp5)
    rwa [show carlitzL (ZMod 2) 13 - C (1 : ZMod 2) = carlitzL (ZMod 2) 13 + 1 from by
      rw [C_1, sub_eq_add_neg, neg_eq_neg_one_mul, hneg1, one_mul]] at h'
  exact ⟨h1.1, h2.2.1, h3.1, h4.1, ⟨h℘₁_mem, h1.2.2.2.1 ℘₁ h℘₁_mem⟩,
    ⟨h℘₂_mem, h1.2.2.2.2 ℘₂ h℘₂_mem⟩,
    ⟨Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hm3, hi3, hd3⟩, h℘₃_wil⟩, h℘₃_ne⟩,
    Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hm4, hi4, hd4⟩, h℘₄_dvd⟩,
    Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hm5, hi5, hd5⟩, h℘₅_dvd⟩⟩

end Benchmarks

end Papers.arxiv_2211_01076

end
