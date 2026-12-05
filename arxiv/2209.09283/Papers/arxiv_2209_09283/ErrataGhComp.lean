module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09283.CountingFunctions
public import Papers.arxiv_2209_09283.TableWitnesses3
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal

/-!
# Class-number-4 certificates for the composite-index bound counterexample

This helper module certifies fifty-five square-free real quadratic radicands `1 < d ≤ 10545` of
class number `h_d = 4` realizing fifty-five pairwise distinct Dedekind zeta triples
`(a_{60}, a_7, a_{11})`, providing the concrete real-quadratic-field witnesses for the disproof
of `\eqref{eq.ghcomp}` (`MLCN.tex` line 502 of `arXiv:2209.09283v1`) in `Errata`.

Every certificate separates positive-leading and negative-leading Gauss reduced forms so that all
decidable list checks operate on domains of size at most `130`.

## Main declarations

* `Papers.«arxiv-2209.09283».ghCompEntries`: list of `55` pairs `(d, (a_{60}, a_7, a_{11}))`.
* `Papers.«arxiv-2209.09283».ghCompEntries_length`: `ghCompEntries.length = 55`.
* `Papers.«arxiv-2209.09283».ghCompEntries_snd_nodup`: the `55` triples are pairwise distinct.
* `Papers.«arxiv-2209.09283».ghComp_witnesses`: every entry `(d, v)` satisfies `1 < d ≤ 10545`,
  `Squarefree (d : ℤ)`, `classNumberQuad d = 4`, and `zetaTriple d 60 7 11 = v`.

## Source correspondence

* `MLCN.tex`, Section 3.2 (`\eqref{eq.ghcomp}`, line 502,
  `arXiv:2209.09283v1`).

## Formalization notes

* Supports the disproof of `\eqref{eq.ghcomp}` in `Papers.«arxiv-2209.09283».Errata` by exhibiting
  `55 > (Ω(60) + 2)(Ω(7) + 2)(Ω(11) + 2) = 54` distinct `(a_{60}, a_7, a_{11})` triples among
  real quadratic fields of class number `4`.
-/

public section

open Matrix NumberField TauCeti
open TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields TauCeti.QuadraticOrder
open scoped NumberField

namespace Papers.arxiv_2209_09283

/-! ### Explicit evaluation of `zetaTriple d 60 7 11` -/

local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private def kroneckerEleven (D : ℤ) : ℤ :=
  if D % 11 == 0 then 0
  else if D % 11 == 1 || D % 11 == 3 || D % 11 == 4 || D % 11 == 5 || D % 11 == 9 then 1
  else -1
private lemma kroneckerSym_eleven_eq (D : ℤ) :
    kroneckerSym D (11 : ℕ) = kroneckerEleven D := by
  rw [kroneckerSym_eq_legendreSym D 11 (by decide), legendreSym.mod, kroneckerEleven]
  have := Int.emod_nonneg D (by norm_num : (11 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 11)
  interval_cases (D % 11) <;> decide
private def zetaTriple60_7_11Explicit (d : ℤ) : ℤ × ℤ × ℤ :=
  (zetaCoeffQuadSmall d 4 * (zetaCoeffQuadSmall d 3 * zetaCoeffQuadSmall d 5),
   zetaCoeffQuadSmall d 7,
   1 + kroneckerEleven (quadDiscExplicit d))
private lemma zetaTriple_60_7_11_eq_explicit (d : ℤ) :
    zetaTriple d 60 7 11 = zetaTriple60_7_11Explicit d := by
  have h60 : zetaCoeffQuad d 60 =
      zetaCoeffQuadSmall d 4 * (zetaCoeffQuadSmall d 3 * zetaCoeffQuadSmall d 5) := by
    rw [show (60 : ℕ) = 4 * (3 * 5) from rfl,
      zetaCoeffQuad_mul_of_coprime d (by decide),
      zetaCoeffQuad_mul_of_coprime d (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide)]
  have h7 : zetaCoeffQuad d 7 = zetaCoeffQuadSmall d 7 :=
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide)
  have h11 : zetaCoeffQuad d 11 = 1 + kroneckerEleven (quadDiscExplicit d) := by
    rw [zetaCoeffQuad_prime d (by decide), kroneckerSym_eleven_eq, quadDisc_eq_explicit]
  rw [zetaTriple_def, zetaTriple60_7_11Explicit, h60, h7, h11]

/-! ### Sign-split Gauss-cycle certificate with domains `≤ 130` -/

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p == 0 then let r := stripPrime p fuel (n / p); (r.1 + 1, r.2) else (0, n)
private def factorByList : List ℕ → ℕ → List (ℕ × ℕ)
  | [], n => if 1 < n then [(n, 1)] else []
  | p :: ps, n =>
    let r := stripPrime p 14 n
    if 0 < r.1 then (p, r.1) :: factorByList ps r.2 else factorByList ps r.2
private def smallPrimes59 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
private def formEqL (f g : BinaryQuadraticForm ℤ) : Bool :=
  (f.a == g.a) && (f.b == g.b) && (f.c == g.c)
private def formListEqL : List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) → Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false
  | x :: xs, y :: ys => formEqL x y && formListEqL xs ys
private def validMiddleCoeffsL (D : ℤ) (s : ℕ) : List ℤ :=
  if D % 2 == 0 then (List.range (s / 2)).map fun k ↦ ((2 * (k + 1) : ℕ) : ℤ)
  else (List.range ((s + 1) / 2)).map fun k ↦ ((2 * k + 1 : ℕ) : ℤ)
private def divisorsFromPrimePowersL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | pe :: rest => (List.range (pe.2 + 1)).flatMap fun k ↦
      (divisorsFromPrimePowersL rest).map fun m ↦ pe.1 ^ k * m
private def validPrimePowersL (pes : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  pes.all (fun pe ↦ isPrimeBool pe.1) && ((pes.map fun pe ↦ pe.1 ^ pe.2).prod == n)
private def formLexLtL (f g : BinaryQuadraticForm ℤ) : Bool :=
  decide (f.a < g.a ∨ (f.a = g.a ∧ (f.b < g.b ∨ (f.b = g.b ∧ f.c < g.c))))
private def mergeFormsFuelL :
    ℕ → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ)
  | 0, xs, ys => xs ++ ys | _ + 1, [], ys => ys | _ + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
    if formLexLtL x y then x :: mergeFormsFuelL fuel xs (y :: ys)
    else y :: mergeFormsFuelL fuel (x :: xs) ys
private def splitEvensOddsL :
    List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) × List (BinaryQuadraticForm ℤ)
  | [] => ([], [])
  | x :: rest => match rest with
    | [] => ([x], []) | y :: tail => let p := splitEvensOddsL tail; (x :: p.1, y :: p.2)
private def mergeSortFormsL : ℕ → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ)
  | 0, xs => xs
  | fuel + 1, xs => match xs with
    | [] => [] | [x] => [x]
    | _ => let p := splitEvensOddsL xs
           mergeFormsFuelL 250 (mergeSortFormsL fuel p.1) (mergeSortFormsL fuel p.2)
private def isStrictlyIncreasingFormL : List (BinaryQuadraticForm ℤ) → Bool
  | [] => true
  | f :: rest =>
    match rest with | [] => true | g :: _ => formLexLtL f g && isStrictlyIncreasingFormL rest
private def stepWithSqrtL (s : ℤ) (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  ⟨f.c, s - (s + f.b) % (2 * f.c),
    f.c * ((s + f.b) / (2 * f.c)) ^ 2 - f.b * ((s + f.b) / (2 * f.c)) + f.a⟩
private def isCycleStepsL (s : ℤ) (first : BinaryQuadraticForm ℤ) :
    List (BinaryQuadraticForm ℤ) → Bool
  | [] => false
  | x :: rest => match rest with
    | [] => formEqL (stepWithSqrtL s x) first
    | y :: _ => formEqL (stepWithSqrtL s x) y && isCycleStepsL s first rest
private def isCycleClosedL (s : ℤ) : List (BinaryQuadraticForm ℤ) → Bool
  | [] => false | first :: rest => isCycleStepsL s first (first :: rest)
private def buildCycle (s : ℤ) (f : BinaryQuadraticForm ℤ) : ℕ → List (BinaryQuadraticForm ℤ)
  | 0 => [] | k + 1 => f :: buildCycle s (stepWithSqrtL s f) k
private def posFormsAtB (D b : ℤ) (pes : List (ℕ × ℕ)) : List (BinaryQuadraticForm ℤ) :=
  ((divisorsFromPrimePowersL pes).map fun m : ℕ ↦
    (⟨(m : ℤ), b, (b ^ 2 - D) / (4 * (m : ℤ))⟩ : BinaryQuadraticForm ℤ)).filter
    (isPrimitiveGaussReducedBool D)
private def negFormsAtB (D b : ℤ) (pes : List (ℕ × ℕ)) : List (BinaryQuadraticForm ℤ) :=
  ((divisorsFromPrimePowersL pes).map fun m : ℕ ↦
    (⟨-(m : ℤ), b, (b ^ 2 - D) / (4 * -(m : ℤ))⟩ : BinaryQuadraticForm ℤ)).filter
    (isPrimitiveGaussReducedBool D)
private def checkGhCompCell (d : ℕ) (ps : List ℕ) (s : ℕ)
    (seeds : List (ℤ × ℤ × ℕ)) (v : ℤ × ℤ × ℤ) : Bool :=
  let D := quadDiscExplicit d; let sZ : ℤ := s
  let bs := validMiddleCoeffsL D s
  let bFactors := bs.map fun b ↦ (b, factorByList smallPrimes59 ((D - b ^ 2) / 4).toNat)
  let b0 : ℤ := if sZ % 2 == D % 2 then sZ else sZ - 1
  let f0 : BinaryQuadraticForm ℤ := ⟨1, b0, (b0 ^ 2 - D) / 4⟩
  let g0 : BinaryQuadraticForm ℤ := ⟨-1, b0, -((b0 ^ 2 - D) / 4)⟩
  let cycles := seeds.map fun p ↦ buildCycle sZ ⟨p.1, p.2.1, (p.2.1 ^ 2 - D) / (4 * p.1)⟩ p.2.2
  let flat := cycles.flatten
  let posFlat := flat.filter fun f ↦ decide (0 < f.a)
  let negFlat := flat.filter fun f ↦ decide (f.a < 0)
  let posGen := bFactors.flatMap fun bp ↦ posFormsAtB D bp.1 bp.2
  let negGen := bFactors.flatMap fun bp ↦ negFormsAtB D bp.1 bp.2
  let sortedPos := mergeSortFormsL 8 posFlat; let sortedNeg := mergeSortFormsL 8 negFlat
  let hComp := match cycles with
    | [] => 0
    | c₀ :: _ => if c₀.any (formEqL g0) then cycles.length else cycles.length / 2
  decide (d ≤ 10545) && checkSquarefreeNat d ps && decide (sZ ^ 2 < D ∧ D < (sZ + 1) ^ 2) &&
    bFactors.all (fun bp ↦ validPrimePowersL bp.2 ((D - bp.1 ^ 2) / 4).toNat) &&
    (match cycles with | (first :: _) :: _ => formEqL first f0 | _ => false) &&
    cycles.all (isCycleClosedL sZ) &&
      cycles.all (fun c ↦ c.all (isPrimitiveGaussReducedBool D)) &&
    isStrictlyIncreasingFormL sortedPos && isStrictlyIncreasingFormL sortedNeg &&
    formListEqL sortedPos (mergeSortFormsL 8 posGen) &&
    formListEqL sortedNeg (mergeSortFormsL 8 negGen) &&
    (hComp == 4) && (zetaTriple60_7_11Explicit d == v)
private lemma not_isSquare_quadDisc' {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ¬ IsSquare (quadDisc d) := by
  have hnsd := not_isSquare_of_squarefree_gt_one hsf hd
  rw [quadDisc_def]; split_ifs; · exact hnsd
  rintro ⟨k, hk⟩; have hq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr
  · exact hnsd ⟨k / 2, by rw [hq, hr] at hk; linarith⟩
  · have : 4 * d = 4 * ((k / 2) * (k / 2) + k / 2) + 1 := by rw [hq, hr] at hk; linarith
    omega
private noncomputable def quadDiscFieldEquiv' (d : ℤ) :
    QuadraticAlgebra ℚ (quadDisc d : ℚ) 0 ≃ₐ[ℚ] QuadField d :=
  let u : ℚˣ := if d % 4 = 1 then 1 else Units.mk0 2 two_ne_zero
  QuadraticAlgebra.changeGeneratorEquiv (d : ℚ) 0 u 0
    (by dsimp only [u]; rw [quadDisc_def]
        split_ifs <;> simp only [Units.val_one, Units.val_mk0, mul_zero, sub_zero] <;>
          push_cast <;> ring) (by simp)
private lemma card_pic_and_pos_discr' {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    (hD : quadDisc d % 4 = 0 ∨ quadDisc d % 4 = 1) [Fact (¬ IsSquare (quadDisc d))] :
    Nat.card (Pic (numberFieldOrder (quadDisc d) hD)) = classNumberQuad d ∧
      0 < NumberField.discr (QuadraticAlgebra ℚ (quadDisc d : ℚ) 0) := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one hsf hd⟩
  set K := QuadraticAlgebra ℚ (quadDisc d : ℚ) 0
  have hmax :=
    (numberFieldOrder_eq_maximal_iff (quadDisc d) hD).mpr (isFundamentalDiscr_quadDisc hsf)
  refine ⟨by rw [hmax, Nat.card_congr (maximalOrderPicEquiv K).toEquiv, Nat.card_eq_fintype_card,
    classNumberQuad_eq]; exact RingEquiv.classNumber_eq (quadDiscFieldEquiv' d).toRingEquiv, ?_⟩
  rw [(((numberFieldOrder (quadDisc d) hD).discr_eq_discr_iff.mpr hmax).symm.trans
    (numberFieldOrder_discr (quadDisc d) hD))]; exact quadDisc_pos_of_pos (by omega)
private lemma formEqL_iff {f g : BinaryQuadraticForm ℤ} : formEqL f g = true ↔ f = g := by
  cases f; cases g; simp [formEqL, and_assoc]
private lemma formListEqL_iff {xs ys : List (BinaryQuadraticForm ℤ)} :
    formListEqL xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [formListEqL]
  | cons x xs ih => cases ys <;> simp [formListEqL, formEqL_iff, ih]
private lemma splitEvensOddsL_perm :
    ∀ xs : List (BinaryQuadraticForm ℤ),
      ((splitEvensOddsL xs).1 ++ (splitEvensOddsL xs).2).Perm xs
  | [] => .nil | [x] => .refl [x]
  | x :: y :: rest => (List.perm_middle.trans ((splitEvensOddsL_perm rest).cons y)).cons x
private lemma mergeSortFormsL_perm (fuel : ℕ) :
    ∀ xs : List (BinaryQuadraticForm ℤ), (mergeSortFormsL fuel xs).Perm xs := by
  have hmerge : ∀ k xs ys, (mergeFormsFuelL k xs ys).Perm (xs ++ ys) := by
    intro k; induction k with
    | zero => intro xs ys; exact .refl _
    | succ k ih =>
      intro xs ys; rcases xs with _ | ⟨x, xs⟩; · exact .refl _
      rcases ys with _ | ⟨y, ys⟩; · simp [mergeFormsFuelL]
      rw [mergeFormsFuelL]; split_ifs
      exacts [(ih xs (y :: ys)).cons x, ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm]
  induction fuel with
  | zero => intro xs; exact .refl xs
  | succ fuel ih =>
    intro xs; rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    exacts [.nil, .refl [x],
      (hmerge 250 _ _).trans
        (((ih _).append (ih _)).trans (splitEvensOddsL_perm (x :: y :: rest)))]
private lemma nodup_of_isStrictlyIncreasingFormL {l : List (BinaryQuadraticForm ℤ)}
    (h : isStrictlyIncreasingFormL l = true) : l.Nodup := by
  have hlt : ∀ {x : BinaryQuadraticForm ℤ} {xs : List (BinaryQuadraticForm ℤ)},
      isStrictlyIncreasingFormL (x :: xs) = true → ∀ y ∈ xs, formLexLtL x y = true := by
    intro x xs hxs; induction xs generalizing x with
    | nil => simp
    | cons z tail ih =>
      simp only [isStrictlyIncreasingFormL, Bool.and_eq_true] at hxs
      intro y hy; rcases List.mem_cons.mp hy with rfl | hyt; · exact hxs.1
      have h1 := hxs.1; have h2 := ih hxs.2 y hyt
      simp only [formLexLtL, decide_eq_true_eq] at h1 h2 ⊢; omega
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun hx ↦ by have := hlt h x hx; simp [formLexLtL] at this, ih ?_⟩
    cases xs with
    | nil => rfl
    | cons _ _ => simp only [isStrictlyIncreasingFormL, Bool.and_eq_true] at h; exact h.2
private lemma perm_pos_append_neg {l : List (BinaryQuadraticForm ℤ)} (ha : ∀ f ∈ l, f.a ≠ 0) :
    (l.filter (fun f ↦ decide (0 < f.a)) ++ l.filter (fun f ↦ decide (f.a < 0))).Perm l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    have hx := ha x List.mem_cons_self
    have ih' := ih fun f hf ↦ ha f (List.mem_cons_of_mem x hf)
    rcases lt_trichotomy 0 x.a with hpos | hzero | hneg
    · simp only [List.filter_cons, hpos, decide_true, ↓reduceIte, not_lt_of_gt hpos, decide_false,
        Bool.false_eq_true, List.cons_append]; exact ih'.cons x
    · exact absurd hzero.symm hx
    · simp only [List.filter_cons, not_lt_of_gt hneg, decide_false, Bool.false_eq_true,
        ↓reduceIte, hneg, decide_true]; exact List.perm_middle.trans (ih'.cons x)
private lemma sqrt_eq_of_sq_bounds' {D : ℤ} {s : ℕ}
    (h : (s : ℤ) ^ 2 < D ∧ D < ((s : ℤ) + 1) ^ 2) : Int.sqrt D = s := by
  have hD : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (by nlinarith)
  rw [Int.sqrt, (Nat.eq_sqrt.mpr ⟨by exact_mod_cast (show (s : ℤ) * s ≤ D.toNat by nlinarith),
    by exact_mod_cast (show (D.toNat : ℤ) < ((s + 1 : ℕ) : ℤ) * (s + 1 : ℕ) by
      push_cast; nlinarith)⟩).symm]
private lemma mem_validMiddleCoeffsL {D : ℤ} {s : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) {b : ℤ}
    (hb1 : 1 ≤ b) (hbs : b ≤ s) (hdiv4 : (D - b ^ 2) % 4 = 0) : b ∈ validMiddleCoeffsL D s := by
  have hqb : b = 2 * (b / 2) + b % 2 := (Int.mul_ediv_add_emod b 2).symm
  have hsq : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2) * (b % 2)) + (b % 2) ^ 2 := by
    nth_rw 1 [hqb]; ring
  rw [validMiddleCoeffsL]; rcases hD with h0 | h1
  · have hd2 : (D % 2 == 0) = true := by simp; omega
    have hb2 : b % 2 = 0 := (by omega : b % 2 = 0 ∨ b % 2 = 1).resolve_right
      fun ho ↦ by rw [hsq, ho] at hdiv4; omega
    simp only [hd2, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨(b / 2 - 1).toNat, by omega, by omega⟩
  · have hd2 : (D % 2 == 0) = false := by simp; omega
    have hb2 : b % 2 = 1 := (by omega : b % 2 = 0 ∨ b % 2 = 1).resolve_left
      fun he ↦ by rw [hsq, he] at hdiv4; omega
    simp only [hd2, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨(b / 2).toNat, by omega, by omega⟩
private lemma mem_divisorsFromPrimePowersL_of_dvd {pes : List (ℕ × ℕ)} {n m : ℕ}
    (hv : validPrimePowersL pes n = true) (hm : m ∣ n) : m ∈ divisorsFromPrimePowersL pes := by
  simp only [validPrimePowersL, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
  obtain ⟨hpr, rfl⟩ := hv
  induction pes generalizing m with
  | nil => simp [divisorsFromPrimePowersL, Nat.eq_one_of_dvd_one hm]
  | cons pe rest ih =>
    simp only [List.map_cons, List.prod_cons] at hm
    obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := Nat.dvd_mul.mp hm
    obtain ⟨k, hk, rfl⟩ :=
      (Nat.dvd_prime_pow (isPrimeBool_eq_true (hpr _ List.mem_cons_self))).mp hm₁
    simp only [divisorsFromPrimePowersL, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, by omega, m₂, ih (fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq)) hm₂, rfl⟩
private lemma mem_pos_or_negFormsAtB {D : ℤ} {pes : List (ℕ × ℕ)} {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ primitiveGaussReducedForms D)
    (hv : validPrimePowersL pes ((D - f.b ^ 2) / 4).toNat = true) :
    (0 < f.a ∧ f ∈ posFormsAtB D f.b pes) ∨ (f.a < 0 ∧ f ∈ negFormsAtB D f.b pes) := by
  obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
  have hac : f.a * f.c < 0 := (isGaussReduced_iff.mp hred).1
  have hDb : D - f.b ^ 2 = 4 * (-f.a * f.c) := by rw [← hd, discrim_def, discrim]; ring
  have hquot : (D - f.b ^ 2) / 4 = -f.a * f.c := by
    rw [hDb, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hdvd_nat : f.a.natAbs ∣ ((D - f.b ^ 2) / 4).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by nlinarith), hquot]
    exact dvd_mul_of_dvd_left (Int.dvd_neg.mpr (Int.natCast_dvd.mpr dvd_rfl)) f.c
  have hm_mem := mem_divisorsFromPrimePowersL_of_dvd hv hdvd_nat
  have hc_eq : (f.b ^ 2 - D) / (4 * f.a) = f.c := by
    have : f.b ^ 2 - D = 4 * f.a * f.c := by rw [← hd, discrim_def, discrim]; ring
    rw [this, Int.mul_ediv_cancel_left _ (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hac.ne))]
  have hbool := isPrimitiveGaussReducedBool_eq_true_iff.mpr hf
  rcases lt_trichotomy 0 f.a with hpos | hzero | hneg
  · exact Or.inl ⟨hpos, List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨f.a.natAbs, hm_mem, by rw [Int.natAbs_of_nonneg hpos.le, hc_eq]⟩, hbool⟩⟩
  · exfalso; rw [← hzero, zero_mul] at hac; exact lt_irrefl 0 hac
  · exact Or.inr ⟨hneg, List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨f.a.natAbs, hm_mem, by rw [show -(f.a.natAbs : ℤ) = f.a by omega, hc_eq]⟩, hbool⟩⟩
private lemma cycleStepsL_closed {s : ℤ} {first : BinaryQuadraticForm ℤ}
    {cyc l : List (BinaryQuadraticForm ℤ)} (hfirst : first ∈ cyc) (hsub : ∀ z ∈ l, z ∈ cyc)
    (hstep : isCycleStepsL s first l = true) : ∀ z ∈ l, stepWithSqrtL s z ∈ cyc := by
  induction l with
  | nil => simp [isCycleStepsL] at hstep
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [isCycleStepsL, formEqL_iff] at hstep
      intro z hz; rcases List.mem_singleton.mp hz with rfl; rwa [hstep]
    | cons b rest =>
      simp only [isCycleStepsL, Bool.and_eq_true, formEqL_iff] at hstep
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · rw [hstep.1]; exact hsub b (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ih (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw)) hstep.2 z hzt
private lemma cycleStepsL_reachable {s : ℤ} {first a : BinaryQuadraticForm ℤ}
    {tail : List (BinaryQuadraticForm ℤ)} (hstep : isCycleStepsL s first (a :: tail) = true) :
    ∀ y ∈ a :: tail, ∃ n : ℕ, (stepWithSqrtL s)^[n] a = y := by
  induction tail generalizing a with
  | nil => intro y hy; rcases List.mem_singleton.mp hy with rfl; exact ⟨0, rfl⟩
  | cons b rest ih =>
    simp only [isCycleStepsL, Bool.and_eq_true, formEqL_iff] at hstep
    intro y hy; rcases List.mem_cons.mp hy with rfl | hyt; · exact ⟨0, rfl⟩
    obtain ⟨n, hn⟩ := ih hstep.2 y hyt
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, hstep.1, hn]⟩
private lemma iterate_mem_of_closed_list' {D : ℤ} {cyc : List (BinaryQuadraticForm ℤ)}
    (hclosed : ∀ x ∈ cyc, reductionStepExplicit D x ∈ cyc)
    (hdisc : ∀ x ∈ cyc, x.discrim = D) {x : BinaryQuadraticForm ℤ} (hx : x ∈ cyc) (n : ℕ) :
    (reductionStep^[n]) x ∈ cyc := by
  rw [← reductionStepExplicit_iterate_eq (hdisc x hx) n]
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (hclosed x hx)
private lemma nodup_map_of_pairwise_disjoint' {α : Type*} {l : List (List α)}
    {f : List α → α} (hdisj : l.Pairwise List.Disjoint) (hmem : ∀ c ∈ l, f c ∈ c) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hdisj
    refine List.nodup_cons.mpr ⟨?_, ih hp fun c' hc' ↦ hmem c' (List.mem_cons_of_mem c hc')⟩
    rw [List.mem_map]; rintro ⟨c', hc', hfc⟩
    exact hd c' hc' (hmem c List.mem_cons_self) (hfc ▸ hmem c' (List.mem_cons_of_mem c hc'))
private lemma disjoint_of_pairwise_ne' {α : Type*} {l : List (List α)}
    (hdisj : l.Pairwise List.Disjoint) {c₁ c₂ : List α} (hc₁ : c₁ ∈ l) (hc₂ : c₂ ∈ l)
    (hne : c₁ ≠ c₂) : List.Disjoint c₁ c₂ := by
  induction l with
  | nil => cases hc₁
  | cons x xs ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp hc₁ with rfl | h1 <;> rcases List.mem_cons.mp hc₂ with rfl | h2
    exacts [absurd rfl hne, hd c₂ h2, (hd c₁ h1).symm, ih hp h1 h2]
private abbrev GhCell (d : ℕ) (v : ℤ × ℤ × ℤ) : Prop :=
  1 < d ∧ d ≤ 10545 ∧ Squarefree (d : ℤ) ∧ classNumberQuad d = 4 ∧ zetaTriple d 60 7 11 = v
private lemma ghCert (d : ℕ) (ps : List ℕ) (s : ℕ)
    (seeds : List (ℤ × ℤ × ℕ)) (v : ℤ × ℤ × ℤ)
    (hc : checkGhCompCell d ps s seeds v = true) : GhCell d v := by
  set D := quadDisc (d : ℤ); have hD_exp : quadDiscExplicit d = D := (quadDisc_eq_explicit d).symm
  simp only [checkGhCompCell, hD_exp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, formListEqL_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_le, hsq_chk⟩, hs_bnd⟩, hb_fac⟩, hc0_match⟩, hcyc_cl⟩, hcyc_red⟩,
    hinc_pos⟩, hinc_neg⟩, heq_pos⟩, heq_neg⟩, hh_eq⟩, hv_eq⟩ := hc
  have hsf := squarefree_intCast_of_checkSquarefreeNat hsq_chk
  have hd1Z := one_lt_intCast_of_checkSquarefreeNat hsq_chk
  refine ⟨by exact_mod_cast hd1Z, hd_le, hsf, ?_, (zetaTriple_60_7_11_eq_explicit d).trans hv_eq⟩
  have hD : D % 4 = 0 ∨ D % 4 = 1 := by
    dsimp only [D]; rw [quadDisc_def]; split_ifs with hm; exacts [Or.inr hm, Or.inl (by omega)]
  have hD5 : 5 ≤ D := by dsimp only [D]; rw [quadDisc_def]; split_ifs <;> omega
  have hns : ¬ IsSquare D := not_isSquare_quadDisc' hsf hd1Z
  have : Fact (¬ IsSquare D) := ⟨hns⟩
  have hs_eq : Int.sqrt D = (s : ℤ) := sqrt_eq_of_sq_bounds' hs_bnd
  have hstep_eq : stepWithSqrtL (s : ℤ) = reductionStepExplicit D := by
    ext f <;> simp [stepWithSqrtL, reductionStepExplicit_def, hs_eq]
  set cycles := seeds.map fun p ↦
    buildCycle (s : ℤ) ⟨p.1, p.2.1, (p.2.1 ^ 2 - D) / (4 * p.1)⟩ p.2.2
  set bFactors :=
    (validMiddleCoeffsL D s).map fun b ↦ (b, factorByList smallPrimes59 ((D - b ^ 2) / 4).toNat)
  obtain ⟨c₀, cs, hcycles_eq⟩ : ∃ c₀ cs, cycles = c₀ :: cs := by
    cases h : cycles with | nil => simp [h] at hc0_match | cons c₀ cs => exact ⟨c₀, cs, rfl⟩
  obtain ⟨f_head, c₀_tail, hc₀_eq⟩ : ∃ f_head c₀_tail, c₀ = f_head :: c₀_tail := by
    cases h : c₀ with | nil => simp [hcycles_eq, h] at hc0_match | cons a b => exact ⟨a, b, rfl⟩
  have hf_head_eq : f_head = principalReducedForm D := by
    rw [hcycles_eq, hc₀_eq, formEqL_iff] at hc0_match
    exact hc0_match.trans (by rw [principalReducedForm_def, principalFormB_def, hs_eq])
  have hflat_mem_red : ∀ f ∈ cycles.flatten, f ∈ primitiveGaussReducedForms D := fun f hf ↦ by
    obtain ⟨c, hc_mem, hfc⟩ := List.mem_flatten.mp hf
    exact isPrimitiveGaussReducedBool_eq_true_iff.mp (hcyc_red c hc_mem f hfc)
  have hflat_a_ne : ∀ f ∈ cycles.flatten, f.a ≠ 0 := fun f hf ↦
    left_ne_zero_of_mul (isGaussReduced_iff.mp (mem_primitiveGaussReducedForms.mp
      (hflat_mem_red f hf)).2.1).1.ne
  set posFlat := cycles.flatten.filter fun f ↦ decide (0 < f.a)
  set negFlat := cycles.flatten.filter fun f ↦ decide (f.a < 0)
  have hnd_pos : posFlat.Nodup :=
    (mergeSortFormsL_perm 8 posFlat).nodup_iff.mp (nodup_of_isStrictlyIncreasingFormL hinc_pos)
  have hnd_neg : negFlat.Nodup :=
    (mergeSortFormsL_perm 8 negFlat).nodup_iff.mp (nodup_of_isStrictlyIncreasingFormL hinc_neg)
  have hdisj_pn : ∀ a ∈ posFlat, ∀ b ∈ negFlat, a ≠ b := fun a ha b hb hab ↦ by
    subst hab; have hp := of_decide_eq_true (List.mem_filter.mp ha).2
    have hn := of_decide_eq_true (List.mem_filter.mp hb).2; omega
  have hpair_disj : cycles.Pairwise List.Disjoint :=
    (List.nodup_flatten.mp ((perm_pos_append_neg hflat_a_ne).nodup_iff.mp
      (List.nodup_append.mpr ⟨hnd_pos, hnd_neg, hdisj_pn⟩))).2
  have hcyc_disc : ∀ c ∈ cycles, ∀ x ∈ c, x.discrim = D := fun c hc x hx ↦
    (mem_primitiveGaussReducedForms.mp (hflat_mem_red x (List.mem_flatten.mpr ⟨c, hc, hx⟩))).1
  have hcyc_step_closed : ∀ c ∈ cycles, ∀ x ∈ c, reductionStepExplicit D x ∈ c := by
    intro c hc; have hcl := hcyc_cl c hc; rw [← hstep_eq]
    cases c with
    | nil => simp [isCycleClosedL] at hcl
    | cons _ _ => exact cycleStepsL_closed List.mem_cons_self (fun _ h ↦ h) hcl
  have hred_mem_flat : ∀ f ∈ primitiveGaussReducedForms D, f ∈ cycles.flatten := by
    intro f hf; obtain ⟨hfD, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb_le, -, -⟩ := (isGaussReduced_iff_le_sqrt (hfD ▸ hns)).mp hred
    rw [hfD, hs_eq] at hb_le
    have hdiv4 : (D - f.b ^ 2) % 4 = 0 := by
      have : D - f.b ^ 2 = 4 * (-f.a * f.c) := by rw [← hfD, discrim_def, discrim]; ring
      omega
    have hbp_mem : (f.b, factorByList smallPrimes59 ((D - f.b ^ 2) / 4).toNat) ∈ bFactors :=
      List.mem_map.mpr ⟨f.b, mem_validMiddleCoeffsL hD hred.b_pos hb_le hdiv4, rfl⟩
    set pes := factorByList smallPrimes59 ((D - f.b ^ 2) / 4).toNat
    rcases mem_pos_or_negFormsAtB hf (hb_fac (f.b, pes) hbp_mem) with ⟨_, hfp⟩ | ⟨_, hfn⟩
    · exact List.mem_of_mem_filter ((mergeSortFormsL_perm 8 posFlat).subset
        (heq_pos ▸ (mergeSortFormsL_perm 8 _).symm.subset
          (List.mem_flatMap.mpr ⟨(f.b, pes), hbp_mem, hfp⟩)))
    · exact List.mem_of_mem_filter ((mergeSortFormsL_perm 8 negFlat).subset
        (heq_neg ▸ (mergeSortFormsL_perm 8 _).symm.subset
          (List.mem_flatMap.mpr ⟨(f.b, pes), hbp_mem, hfn⟩)))
  let headFn : List (BinaryQuadraticForm ℤ) → BinaryQuadraticForm ℤ :=
    fun c ↦ c.headD (principalReducedForm D)
  have hhead_mem : ∀ c ∈ cycles, headFn c ∈ c := by
    intro c hc; have hcl := hcyc_cl c hc
    cases c with | nil => simp [isCycleClosedL] at hcl | cons _ _ => exact List.mem_cons_self
  have hnarrow : Nat.card (NarrowPic (numberFieldOrder D hD)) = cycles.length := by
    rw [← List.length_map (f := headFn),
      ← List.toFinset_card_of_nodup (nodup_map_of_pairwise_disjoint' hpair_disj hhead_mem)]
    refine natCard_narrowPic_eq_of_cycles hD (by omega) (cycles.map headFn).toFinset
      (fun r hr ↦ ?_) (fun f hf ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hne n hn ↦ ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact hflat_mem_red _ (List.mem_flatten.mpr ⟨c, hc, hhead_mem c hc⟩)
    · obtain ⟨c, hc, hfc⟩ := List.mem_flatten.mp (hred_mem_flat f hf)
      have hcl := hcyc_cl c hc
      cases c with
      | nil => simp [isCycleClosedL] at hcl
      | cons a tail =>
        obtain ⟨n, hn⟩ := cycleStepsL_reachable hcl f hfc
        have hd_a := hcyc_disc (a :: tail) hc a List.mem_cons_self
        rw [hstep_eq, reductionStepExplicit_iterate_eq hd_a n] at hn
        exact ⟨a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a :: tail, hc, rfl⟩), n, hn⟩
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr₁)
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr₂)
      exact disjoint_of_pairwise_ne' hpair_disj hc₁ hc₂ (fun h ↦ hne (congrArg headFn h))
        (iterate_mem_of_closed_list' (hcyc_step_closed c₁ hc₁) (hcyc_disc c₁ hc₁)
          (hhead_mem c₁ hc₁) n) (hn ▸ hhead_mem c₂ hc₂)
  have hc₀_mem : c₀ ∈ cycles := hcycles_eq ▸ List.mem_cons_self
  have hneg_iff : (numberFieldOrder D hD).HasNegOneNormUnit ↔ negPrincipalReducedForm D ∈ c₀ := by
    rw [hasNegOneNormUnit_numberFieldOrder_iff_exists_iterate hD hD5]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rw [← hn, ← hf_head_eq]
      exact iterate_mem_of_closed_list' (hcyc_step_closed c₀ hc₀_mem) (hcyc_disc c₀ hc₀_mem)
        (hc₀_eq ▸ List.mem_cons_self) n
    · have hcl₀ := hcyc_cl c₀ hc₀_mem; rw [hc₀_eq] at hcl₀ hmem
      obtain ⟨n, hn⟩ := cycleStepsL_reachable hcl₀ (negPrincipalReducedForm D) hmem
      rw [hstep_eq, reductionStepExplicit_iterate_eq
        (hcyc_disc c₀ hc₀_mem f_head (hc₀_eq ▸ List.mem_cons_self)) n, hf_head_eq] at hn
      exact ⟨n, hn⟩
  set g₀ : BinaryQuadraticForm ℤ := ⟨-1, if (s : ℤ) % 2 = D % 2 then (s : ℤ) else (s : ℤ) - 1,
    -(((if (s : ℤ) % 2 = D % 2 then (s : ℤ) else (s : ℤ) - 1) ^ 2 - D) / 4)⟩
  have hg₀_eq : g₀ = negPrincipalReducedForm D := by
    rw [negPrincipalReducedForm_def, principalFormB_def, hs_eq]
  have hany_iff : c₀.any (formEqL g₀) = true ↔ negPrincipalReducedForm D ∈ c₀ := by
    rw [hg₀_eq]; simp only [List.any_eq_true, formEqL_iff]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩
  obtain ⟨hpic, hpos⟩ := card_pic_and_pos_discr' hsf hd1Z hD
  rw [hcycles_eq] at hh_eq; dsimp only at hh_eq
  change (if c₀.any (formEqL g₀) = true then (c₀ :: cs).length else (c₀ :: cs).length / 2) = 4
    at hh_eq
  split_ifs at hh_eq with hany
  · have h1 := (NumberFieldOrder.card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit
      (QuadraticAlgebra.finrank_eq_two _ 0) hpos _).mpr (hneg_iff.mpr (hany_iff.mp hany))
    rw [hnarrow, hcycles_eq, hpic] at h1; omega
  · have h2 := NumberFieldOrder.card_narrowPic_eq_two_mul_card_pic
      (QuadraticAlgebra.finrank_eq_two _ 0) hpos _ (fun h ↦ hany (hany_iff.mpr (hneg_iff.mp h)))
    rw [hnarrow, hcycles_eq, hpic] at h2; omega

/-! ### Fifty-five concrete `h_d = 4` witnesses for `(a_{60}, a_7, a_{11})` -/

private abbrev GhCertRow : Type := ℕ × List ℕ × ℕ × List (ℤ × ℤ × ℕ) × (ℤ × ℤ × ℤ)
private def checkGhRow (r : GhCertRow) : Bool :=
  checkGhCompCell r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
private def ghB0 : List GhCertRow :=
  [(82, [2, 41], 18, [(1, 18, 2), (2, 16, 6), (3, 14, 6), (3, 16, 6)], (0, 0, 2)), (145, [5,
   29], 12, [(1, 11, 6), (2, 9, 6), (2, 11, 6), (4, 7, 10)], (6, 0, 0)), (170, [2, 5, 17], 26,
   [(1, 26, 2), (2, 24, 6), (5, 20, 10), (7, 20, 6)], (0, 2, 2)), (210, [2, 3, 5, 7], 28, [(1,
   28, 2), (2, 28, 2), (3, 24, 4), (6, 24, 4), (7, 28, 2), (11, 20, 4), (14, 28, 2), (22, 20,
   4)], (1, 1, 2)), (231, [3, 7, 11], 30, [(1, 30, 2), (2, 30, 2), (3, 30, 2), (5, 22, 4), (6,
   30, 2), (7, 28, 4), (10, 18, 8), (11, 22, 8)], (2, 1, 1)), (255, [3, 5, 17], 31, [(1, 30, 2),
   (2, 30, 2), (3, 30, 2), (5, 30, 2), (6, 30, 2), (10, 30, 2), (15, 30, 2), (30, 30, 2)], (1,
   0, 0)), (274, [2, 137], 33, [(1, 32, 14), (2, 32, 18), (3, 28, 14), (3, 32, 14)], (4, 2, 0)),
   (322, [2, 7, 23], 35, [(1, 34, 4), (3, 32, 6), (3, 34, 6), (7, 28, 8), (9, 26, 8), (11, 32,
   6), (11, 34, 6), (33, 32, 4)], (0, 1, 2))]
private lemma ghB0_ok : ghB0.all checkGhRow = true := by decide
private def ghB1 : List GhCertRow :=
  [(330, [2, 3, 5, 11], 36, [(1, 36, 2), (2, 36, 2), (3, 36, 2), (5, 30, 8), (6, 36, 2), (7, 26,
   6), (15, 30, 6), (19, 16, 8)], (1, 2, 1)), (370, [2, 5, 37], 38, [(1, 38, 6), (2, 36, 18),
   (3, 34, 10), (5, 30, 14)], (2, 0, 0)), (435, [3, 5, 29], 41, [(1, 40, 4), (2, 38, 4), (5, 40,
   4), (7, 30, 4), (10, 30, 8), (14, 26, 8), (35, 30, 4), (37, 36, 4)], (1, 2, 0)), (445, [5,
   89], 21, [(1, 21, 2), (3, 17, 6), (3, 19, 6), (5, 15, 10)], (2, 2, 2)), (462, [2, 3, 7, 11],
   42, [(1, 42, 2), (2, 40, 4), (3, 42, 2), (6, 36, 6), (7, 42, 2), (14, 28, 6), (21, 42, 2),
   (31, 22, 4)], (0, 1, 1)), (546, [2, 3, 7, 13], 46, [(1, 46, 6), (2, 44, 6), (3, 42, 8), (5,
   38, 6), (7, 42, 6), (14, 28, 6), (21, 42, 6), (29, 26, 8)], (2, 1, 0)), (555, [3, 5, 37], 47,
   [(1, 46, 8), (2, 46, 8), (3, 42, 8), (5, 40, 8), (11, 30, 8), (13, 32, 8), (19, 34, 8), (33,
   30, 8)], (1, 2, 2))]
private lemma ghB1_ok : ghB1.all checkGhRow = true := by decide
private def ghB2 : List GhCertRow :=
  [(626, [2, 313], 50, [(1, 50, 2), (2, 48, 6), (5, 42, 6), (5, 48, 6)], (0, 0, 0)), (777, [3,
   7, 37], 27, [(1, 27, 4), (2, 25, 6), (2, 27, 6), (3, 27, 4), (4, 21, 4), (6, 21, 6), (6, 27,
   6), (12, 21, 4)], (0, 1, 0)), (901, [17, 53], 30, [(1, 29, 6), (3, 25, 6), (3, 29, 6), (9,
   17, 14)], (4, 0, 0)), (970, [2, 5, 97], 62, [(1, 62, 18), (2, 60, 22), (5, 60, 30), (7, 52,
   26)], (2, 2, 0))]
private lemma ghB2_ok : ghB2.all checkGhRow = true := by decide
private def ghB3 : List GhCertRow :=
  [(979, [11, 89], 62, [(1, 62, 10), (2, 62, 10), (3, 58, 14), (3, 62, 14), (5, 54, 10), (6, 58,
   14), (6, 62, 14), (10, 46, 10)], (4, 0, 1)), (1015, [5, 7, 29], 63, [(1, 62, 8), (2, 62, 8),
   (3, 58, 8), (5, 60, 14), (6, 58, 8), (7, 56, 14), (10, 50, 14), (11, 54, 14)], (2, 1, 2)),
   (1045, [5, 11, 19], 32, [(1, 31, 4), (3, 29, 4), (3, 31, 4), (5, 25, 6), (7, 25, 4), (7, 31,
   4), (19, 19, 6), (21, 11, 4)], (2, 2, 1)), (1105, [5, 13, 17], 33, [(1, 33, 14), (2, 31, 22),
   (3, 29, 22), (5, 25, 22)], (6, 0, 2))]
private lemma ghB3_ok : ghB3.all checkGhRow = true := by decide
private def ghB4 : List GhCertRow :=
  [(1186, [2, 593], 68, [(1, 68, 12), (3, 64, 12), (3, 68, 12), (5, 62, 12), (5, 68, 12), (9,
   62, 18), (9, 64, 18), (15, 52, 12)], (4, 0, 2)), (1221, [3, 11, 37], 34, [(1, 33, 2), (3, 33,
   2), (5, 29, 4), (5, 31, 4), (11, 33, 2), (13, 21, 4), (13, 31, 4), (33, 33, 2)], (2, 0, 1)),
   (1230, [2, 3, 5, 41], 70, [(1, 70, 2), (2, 68, 6), (3, 66, 6), (5, 70, 2), (6, 60, 6), (10,
   60, 6), (15, 60, 6), (30, 60, 6)], (1, 0, 2)), (1243, [11, 113], 70, [(1, 70, 8), (2, 70, 8),
   (3, 68, 12), (3, 70, 12), (6, 62, 12), (6, 70, 12), (7, 60, 8), (9, 56, 8)], (0, 2, 1))]
private lemma ghB4_ok : ghB4.all checkGhRow = true := by decide
private def ghB5 : List GhCertRow :=
  [(2145, [3, 5, 11, 13], 46, [(1, 45, 10), (2, 43, 8), (3, 45, 10), (5, 45, 12), (6, 39, 12),
   (10, 35, 10), (15, 45, 8), (29, 17, 10)], (3, 0, 1)), (2289, [3, 7, 109], 47, [(1, 47, 18),
   (2, 45, 14), (2, 47, 14), (3, 45, 10), (4, 41, 10), (6, 39, 14), (6, 45, 14), (12, 33, 18)],
   (6, 1, 2)), (2314, [2, 13, 89], 96, [(1, 96, 42), (2, 96, 38), (3, 92, 54), (6, 88, 50)], (4,
   2, 2)), (2359, [7, 337], 97, [(1, 96, 18), (2, 94, 22), (3, 92, 18), (5, 94, 22), (5, 96,
   22), (6, 86, 22), (11, 80, 22), (11, 96, 22)], (4, 1, 2))]
private lemma ghB5_ok : ghB5.all checkGhRow = true := by decide
private def ghB6 : List GhCertRow :=
  [(2405, [5, 13, 37], 49, [(1, 49, 2), (5, 45, 6), (7, 37, 6), (13, 39, 10)], (0, 2, 0)),
   (2431, [11, 13, 17], 98, [(1, 98, 28), (2, 98, 24), (3, 94, 22), (5, 92, 22), (6, 94, 22),
   (10, 82, 22), (15, 82, 24), (30, 58, 28)], (4, 2, 1)), (2545, [5, 509], 50, [(1, 49, 50), (2,
   47, 38), (2, 49, 38), (4, 47, 30)], (6, 2, 2)), (2805, [3, 5, 11, 17], 52, [(1, 51, 2), (3,
   51, 2), (5, 45, 4), (13, 33, 4), (15, 45, 4), (17, 51, 2), (39, 33, 4), (51, 51, 2)], (1, 0,
   1))]
private lemma ghB6_ok : ghB6.all checkGhRow = true := by decide
private def ghB7 : List GhCertRow :=
  [(2827, [11, 257], 106, [(1, 106, 6), (2, 106, 6), (3, 104, 8), (3, 106, 8), (6, 98, 8), (6,
   106, 8), (9, 92, 6), (11, 88, 6)], (0, 0, 1)), (3145, [5, 17, 37], 56, [(1, 55, 46), (2, 53,
   38), (3, 53, 38), (5, 55, 42)], (6, 2, 0)), (3346, [2, 7, 239], 115, [(1, 114, 18), (2, 112,
   18), (3, 110, 18), (3, 112, 18), (7, 112, 18), (14, 112, 18), (21, 98, 18), (21, 112, 18)],
   (4, 1, 0)), (3705, [3, 5, 13, 19], 60, [(1, 59, 16), (2, 57, 14), (3, 57, 20), (5, 55, 22),
   (7, 53, 14), (14, 39, 16), (17, 47, 20), (19, 57, 22)], (3, 2, 2))]
private lemma ghB7_ok : ghB7.all checkGhRow = true := by decide
private def ghB8 : List GhCertRow :=
  [(3885, [3, 5, 7, 37], 62, [(1, 61, 4), (3, 57, 4), (5, 55, 6), (15, 45, 8), (19, 35, 8), (37,
   37, 6), (41, 21, 4), (53, 49, 4)], (1, 1, 0)), (4081, [7, 11, 53], 63, [(1, 63, 28), (2, 61,
   28), (2, 63, 28), (3, 59, 28), (3, 61, 28), (4, 57, 18), (6, 53, 28), (6, 59, 18)], (12, 1,
   1)), (4785, [3, 5, 11, 29], 69, [(1, 69, 18), (2, 67, 16), (3, 69, 16), (5, 65, 24), (6, 63,
   18), (7, 61, 24), (10, 55, 24), (11, 55, 24)], (3, 2, 1)), (6001, [17, 353], 77, [(1, 77,
   32), (2, 75, 36), (2, 77, 36), (3, 73, 30), (3, 77, 30), (4, 71, 32), (5, 69, 30), (5, 71,
   30)], (12, 2, 0))]
private lemma ghB8_ok : ghB8.all checkGhRow = true := by decide
private def ghB9 : List GhCertRow :=
  [(6649, [61, 109], 81, [(1, 81, 54), (2, 79, 62), (2, 81, 62), (4, 75, 58)], (12, 0, 2)),
   (7045, [5, 1409], 83, [(1, 83, 10), (3, 79, 18), (3, 83, 18), (5, 75, 18)], (2, 0, 2)),
   (7161, [3, 7, 11, 31], 84, [(1, 83, 18), (2, 81, 24), (3, 81, 24), (5, 79, 30), (6, 75, 18),
   (7, 77, 26), (11, 77, 26), (21, 63, 30)], (6, 1, 1)), (7905, [3, 5, 17, 31], 88, [(1, 87,
   20), (2, 85, 24), (3, 87, 20), (5, 85, 26), (6, 81, 26), (7, 81, 20), (13, 77, 24), (21, 81,
   20)], (3, 2, 0))]
private lemma ghB9_ok : ghB9.all checkGhRow = true := by decide
private def ghB10 : List GhCertRow :=
  [(8265, [3, 5, 19, 29], 90, [(1, 89, 18), (2, 87, 18), (5, 85, 24), (10, 75, 28), (11, 75,
   28), (13, 71, 24), (29, 87, 18), (43, 83, 18)], (3, 0, 2)), (8305, [5, 11, 151], 91, [(1, 91,
   28), (2, 89, 24), (2, 91, 24), (3, 89, 24), (3, 91, 24), (4, 87, 28), (6, 83, 28), (6, 89,
   28)], (6, 0, 1)), (8701, [7, 11, 113], 93, [(1, 93, 6), (3, 89, 14), (3, 91, 14), (7, 91, 6),
   (9, 77, 14), (21, 77, 14), (21, 91, 14), (41, 79, 14)], (4, 1, 1)), (8841, [3, 7, 421], 94,
   [(1, 93, 22), (2, 91, 30), (2, 93, 30), (3, 93, 22), (4, 91, 30), (6, 87, 30), (6, 93, 30),
   (12, 75, 30)], (6, 1, 0))]
private lemma ghB10_ok : ghB10.all checkGhRow = true := by decide
private def ghB11 : List GhCertRow :=
  [(9841, [13, 757], 99, [(1, 99, 26), (2, 97, 34), (2, 99, 34), (3, 95, 36), (3, 97, 36), (5,
   91, 34), (5, 99, 34), (9, 83, 26)], (12, 0, 0)), (10185, [3, 5, 7, 97], 100, [(1, 99, 14),
   (2, 97, 12), (3, 99, 12), (5, 95, 26), (6, 93, 14), (7, 91, 26), (10, 85, 26), (14, 77, 26)],
   (3, 1, 0)), (10329, [3, 11, 313], 101, [(1, 101, 18), (2, 99, 18), (3, 99, 30), (5, 93, 32),
   (5, 97, 32), (6, 93, 30), (7, 89, 32), (7, 93, 32)], (6, 2, 1)), (10545, [3, 5, 19, 37], 102,
   [(1, 101, 14), (2, 99, 14), (3, 99, 20), (5, 95, 14), (19, 95, 14), (38, 57, 20), (41, 75,
   14), (43, 71, 14)], (3, 0, 0))]
private lemma ghB11_ok : ghB11.all checkGhRow = true := by decide

/-- Fifty-five pairs `(d, (a_{60}, a_7, a_{11}))` of square-free real quadratic radicands
`1 < d ≤ 10545` with `h_d = 4` realizing pairwise distinct `(60, 7, 11)` zeta triples. -/
def ghCompEntries : List (ℕ × ℤ × ℤ × ℤ) :=
  [(82, (0, 0, 2)), (145, (6, 0, 0)), (170, (0, 2, 2)), (210, (1, 1, 2)), (231, (2, 1, 1)),
   (255, (1, 0, 0)), (274, (4, 2, 0)), (322, (0, 1, 2)), (330, (1, 2, 1)), (370, (2, 0, 0)),
   (435, (1, 2, 0)), (445, (2, 2, 2)), (462, (0, 1, 1)), (546, (2, 1, 0)), (555, (1, 2, 2)),
   (626, (0, 0, 0)), (777, (0, 1, 0)), (901, (4, 0, 0)), (970, (2, 2, 0)), (979, (4, 0, 1)),
   (1015, (2, 1, 2)), (1045, (2, 2, 1)), (1105, (6, 0, 2)), (1186, (4, 0, 2)), (1221, (2, 0,
   1)), (1230, (1, 0, 2)), (1243, (0, 2, 1)), (2145, (3, 0, 1)), (2289, (6, 1, 2)), (2314, (4,
   2, 2)), (2359, (4, 1, 2)), (2405, (0, 2, 0)), (2431, (4, 2, 1)), (2545, (6, 2, 2)), (2805,
   (1, 0, 1)), (2827, (0, 0, 1)), (3145, (6, 2, 0)), (3346, (4, 1, 0)), (3705, (3, 2, 2)),
   (3885, (1, 1, 0)), (4081, (12, 1, 1)), (4785, (3, 2, 1)), (6001, (12, 2, 0)), (6649, (12, 0,
   2)), (7045, (2, 0, 2)), (7161, (6, 1, 1)), (7905, (3, 2, 0)), (8265, (3, 0, 2)), (8305, (6,
   0, 1)), (8701, (4, 1, 1)), (8841, (6, 1, 0)), (9841, (12, 0, 0)), (10185, (3, 1, 0)), (10329,
   (6, 2, 1)), (10545, (3, 0, 0))]

/-- Unfolding equation for `ghCompEntries`. -/
theorem ghCompEntries_def :
    ghCompEntries =
      [(82, (0, 0, 2)), (145, (6, 0, 0)), (170, (0, 2, 2)), (210, (1, 1, 2)), (231, (2,
       1, 1)), (255, (1, 0, 0)), (274, (4, 2, 0)), (322, (0, 1, 2)), (330, (1, 2, 1)),
       (370, (2, 0, 0)), (435, (1, 2, 0)), (445, (2, 2, 2)), (462, (0, 1, 1)), (546, (2,
       1, 0)), (555, (1, 2, 2)), (626, (0, 0, 0)), (777, (0, 1, 0)), (901, (4, 0, 0)),
       (970, (2, 2, 0)), (979, (4, 0, 1)), (1015, (2, 1, 2)), (1045, (2, 2, 1)), (1105,
       (6, 0, 2)), (1186, (4, 0, 2)), (1221, (2, 0, 1)), (1230, (1, 0, 2)), (1243, (0,
       2, 1)), (2145, (3, 0, 1)), (2289, (6, 1, 2)), (2314, (4, 2, 2)), (2359, (4, 1,
       2)), (2405, (0, 2, 0)), (2431, (4, 2, 1)), (2545, (6, 2, 2)), (2805, (1, 0, 1)),
       (2827, (0, 0, 1)), (3145, (6, 2, 0)), (3346, (4, 1, 0)), (3705, (3, 2, 2)),
       (3885, (1, 1, 0)), (4081, (12, 1, 1)), (4785, (3, 2, 1)), (6001, (12, 2, 0)),
       (6649, (12, 0, 2)), (7045, (2, 0, 2)), (7161, (6, 1, 1)), (7905, (3, 2, 0)),
       (8265, (3, 0, 2)), (8305, (6, 0, 1)), (8701, (4, 1, 1)), (8841, (6, 1, 0)),
       (9841, (12, 0, 0)), (10185, (3, 1, 0)), (10329, (6, 2, 1)), (10545, (3, 0, 0))] := by rfl

private lemma ghRows_map_eq :
    (([ghB0, ghB1, ghB2, ghB3, ghB4, ghB5, ghB6, ghB7, ghB8, ghB9, ghB10, ghB11].flatten).map
      fun r ↦ (r.1, r.2.2.2.2)) = ghCompEntries := by
  rw [ghCompEntries_def]; decide

/-- `ghCompEntries` contains exactly `55` entries. -/
theorem ghCompEntries_length : ghCompEntries.length = 55 := by
  rw [ghCompEntries_def]; decide

/-- The `55` triples `(a_{60}, a_7, a_{11})` in `ghCompEntries` are pairwise distinct. -/
theorem ghCompEntries_snd_nodup : (ghCompEntries.map Prod.snd).Nodup := by
  rw [ghCompEntries_def]; decide

/-- Bundled verification that every `(d, v) ∈ ghCompEntries` satisfies `1 < d ≤ 10545`,
`Squarefree (d : ℤ)`, `classNumberQuad d = 4`, and `zetaTriple d 60 7 11 = v`. -/
theorem ghComp_witnesses :
    ∀ e ∈ ghCompEntries,
      1 < e.1 ∧ e.1 ≤ 10545 ∧ Squarefree (e.1 : ℤ) ∧ classNumberQuad e.1 = 4 ∧
        zetaTriple e.1 60 7 11 = e.2 := by
  intro e he; rw [← ghRows_map_eq, List.mem_map] at he; obtain ⟨r, hr, rfl⟩ := he
  obtain ⟨b, hb, hrb⟩ := List.mem_flatten.mp hr
  have hok : checkGhRow r = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [List.all_eq_true.mp ghB0_ok r hrb, List.all_eq_true.mp ghB1_ok r hrb,
      List.all_eq_true.mp ghB2_ok r hrb, List.all_eq_true.mp ghB3_ok r hrb, List.all_eq_true.mp
      ghB4_ok r hrb, List.all_eq_true.mp ghB5_ok r hrb, List.all_eq_true.mp ghB6_ok r hrb,
      List.all_eq_true.mp ghB7_ok r hrb, List.all_eq_true.mp ghB8_ok r hrb, List.all_eq_true.mp
      ghB9_ok r hrb, List.all_eq_true.mp ghB10_ok r hrb, List.all_eq_true.mp ghB11_ok r hrb]
  exact ghCert r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 hok

end Papers.arxiv_2209_09283
