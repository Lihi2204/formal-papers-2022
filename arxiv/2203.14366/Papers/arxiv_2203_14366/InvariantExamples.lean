module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2203_14366.WeightedInvariants
import Mathlib.Tactic.FinCases

/-!
# Classical Constant-Weight Remarks and Worked Examples 6.1 and 6.2

Constant-weight specializations of `weightedTGInv` and `weightedTutteInv` to the classical
Tutte-Grothendieck invariant and Tutte polynomial, together with the explicit non-isomorphic
matroid pair of Example 6.1 and the non-isomorphic graph pair of Example 6.2 under standard Lean
axioms (`arXiv:2203.14366`).

## Main declarations
- `classicalTGInv`, `weightedTGPoly_constOne_eq_classicalTGInv`,
  `weightedTGInv_constOne_eq_classicalTGInv`, `weightedTGInv_constOne_of_ncard_eq`,
  `weightedTutteInv_constOne_of_ncard_eq`: classical T-G and Tutte specialization remarks.
- `ex61Vec1`, `ex61Vec2`, `ex61Matroid1`, `ex61Matroid2`, `ex61Matroid1_isBinary`,
  `ex61Matroid2_not_isBinary`, `ex61Matroid1_not_isIso_ex61Matroid2`, `ex61Matroid1_tuttePoly_eq`,
  `ex61_weightedTutteInv_eq`: Example 6.1 (`\mathbb{F}_2` vs `\mathbb{F}_3` vector matroids).
- `ex62Graph1`, `ex62Graph2`, `ex62Graph1_not_iso_ex62Graph2`, `ex62Graph1_chromaticPoly`,
  `ex62Graph2_chromaticPoly`, `ex62Graph1_chromaticPoly_eq`,
  `ex62Graph1_weightedChromaticInv_four`, `ex62Graph2_weightedChromaticInv_four`,
  `ex62_weightedChromaticInv_ne`: Example 6.2 and Figure `Fig:NonIsoGraph`.

## Source correspondence (`main.tex`)
- Remark (L1477-1481): `classicalTGInv`, `weightedTGPoly_constOne_eq_classicalTGInv`,
  `weightedTGInv_constOne_eq_classicalTGInv`, `weightedTGInv_constOne_of_ncard_eq`.
- Remark (L1530-1533): `weightedTutteInv_constOne_of_ncard_eq`, `weightedTutteInv_constOne_fin`.
- Example 6.1 (L1561-1596): `ex61Vec1`, `ex61Vec2`, `ex61Matroid1`, `ex61Matroid2`,
  `ex61Matroid1_isBinary`, `ex61Matroid2_not_isBinary`, `ex61Matroid1_not_isIso_ex61Matroid2`,
  `ex61Matroid1_tuttePoly_eq`, `ex61_weightedTutteInv_eq`.
- Figure `\label{Fig:NonIsoGraph}` and Example 6.2 (L1672-1752): `ex62Graph1`, `ex62Graph2`,
  `ex62Graph1_not_iso_ex62Graph2`, `ex62Graph1_chromaticPoly`, `ex62Graph2_chromaticPoly`,
  `ex62Graph1_chromaticPoly_eq`, `ex62Graph1_weightedChromaticInv_four`,
  `ex62Graph2_weightedChromaticInv_four`, `ex62_weightedChromaticInv_ne`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid

/-! ### Classical constant-weight specialization remarks -/

section ClassicalSpecialization

variable {α α' β β' Ω : Type*} [Fintype Ω]

/-- Classical Tutte-Grothendieck invariant $\Phi(G; X, Y, a, b)$ of a multigraph `G`,
matching the specialization $f = 1$ (`constOne Ω`) of `weightedTGPoly`. -/
noncomputable def classicalTGInv (G : Graph α β) (X Y a b : ℝ) : ℝ :=
  ∑ᶠ A : {A : Set β // A ⊆ E(G)},
    a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
      b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
      (Y - a) ^ G.cycleMatroid.nullity (A : Set β)

/-- Definitional expansion of `classicalTGInv`. -/
theorem classicalTGInv_def (G : Graph α β) (X Y a b : ℝ) :
    classicalTGInv G X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
        b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
        (Y - a) ^ G.cycleMatroid.nullity (A : Set β) := by rfl

/-- At `constOne Ω`, `weightedTGPoly` equals `classicalTGInv` for every edge labeling `s`. -/
theorem weightedTGPoly_constOne_eq_classicalTGInv (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly (constOne Ω) G s X Y a b = classicalTGInv G X Y a b := by
  rw [weightedTGPoly_eq_finsum_rk, classicalTGInv_def]
  exact finsum_congr fun A ↦ by rw [upwardExt_constOne, mul_one]

/-- `classicalTGInv` is invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem classicalTGInv_congr_iso {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)]
    [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (X Y a b : ℝ) :
    classicalTGInv G X Y a b = classicalTGInv H X Y a b := by
  let _ : Fintype ↥E(H) := Fintype.ofFinite _
  let s : ↥E(H) → ↥E(H) := id
  rw [← weightedTGPoly_constOne_eq_classicalTGInv G (s ∘ ⇑φ.edgeEquiv) X Y a b,
    ← weightedTGPoly_constOne_eq_classicalTGInv H s X Y a b]
  exact weightedTGPoly_congr_iso (constOne ↥E(H)) φ s X Y a b

/-- Recipe relation expressing `classicalTGInv G X Y a b` via `G.cycleMatroid.tuttePoly` for
`a ≠ 0` and `b ≠ 0`. -/
theorem classicalTGInv_eq_tuttePoly_eval (G : Graph α β) [Finite V(G)] [Finite E(G)] {X Y a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    classicalTGInv G X Y a b =
      a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a]
          (MvPolynomial.map (Int.castRingHom ℝ) G.cycleMatroid.tuttePoly) := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  have h1 := weightedTGPoly_eq_harmonic_recipe (constOne_mem_harmonicSpace (Ω := ↥E(G))) G
    (Equiv.refl ↥E(G)) (X := X) (Y := Y) ha hb
  rw [weightedTGPoly_constOne_eq_classicalTGInv, pow_zero, one_mul, coe_cycleMatroidLabelEquiv,
    weightedTuttePoly_constOne] at h1
  exact h1

/-- Constant-weight remark for `weightedTGInv`: for any bijective edge labeling `s₀ : ↥E(G) ≃ Ω`,
`weightedTGInv (constOne Ω) G X Y a b = (Fintype.card Ω)! * classicalTGInv G X Y a b`. -/
theorem weightedTGInv_constOne_eq_classicalTGInv (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s₀ : ↥E(G) ≃ Ω) (X Y a b : ℝ) :
    weightedTGInv (constOne Ω) G X Y a b =
      ((Fintype.card Ω).factorial : ℝ) * classicalTGInv G X Y a b := by
  rw [weightedTGInv_constOne G s₀ X Y a b, weightedTGPoly_constOne_eq_classicalTGInv]

/-- When `E(G).ncard = Fintype.card Ω`, `weightedTGInv (constOne Ω) G` equals
`(Fintype.card Ω)! * classicalTGInv G` without fixing an explicit labeling. -/
theorem weightedTGInv_constOne_of_ncard_eq (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hcard : E(G).ncard = Fintype.card Ω) (X Y a b : ℝ) :
    weightedTGInv (constOne Ω) G X Y a b =
      ((Fintype.card Ω).factorial : ℝ) * classicalTGInv G X Y a b := by
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  have hc : Fintype.card ↥E(G) = Fintype.card Ω := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  exact weightedTGInv_constOne_eq_classicalTGInv G (Fintype.equivOfCardEq hc) X Y a b

/-- When `E(G).ncard ≠ Fintype.card Ω`, `weightedTGInv f G` vanishes because `↥E(G) ≃ Ω` is empty.
-/
theorem weightedTGInv_constOne_of_ncard_ne {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (hcard : E(G).ncard ≠ Fintype.card Ω) (X Y a b : ℝ) :
    weightedTGInv f G X Y a b = 0 := by
  have hempty : IsEmpty (↥E(G) ≃ Ω) := ⟨fun s ↦ hcard (by
    rw [← Nat.card_coe_set_eq, Nat.card_congr s, Nat.card_eq_fintype_card])⟩
  rw [weightedTGInv_def, finsum_of_isEmpty]

/-- Finite-type specialization on `Fin n` (`n = E(G).ncard`):
`weightedTGInv (constOne (Fin n)) G X Y a b = n! * classicalTGInv G X Y a b`. -/
theorem weightedTGInv_constOne_fin (G : Graph α β) [Finite V(G)] [Finite E(G)] (n : ℕ)
    (hn : E(G).ncard = n) (X Y a b : ℝ) :
    weightedTGInv (constOne (Fin n)) G X Y a b =
      (n.factorial : ℝ) * classicalTGInv G X Y a b := by
  simpa using weightedTGInv_constOne_of_ncard_eq (Ω := Fin n) G (by simpa using hn) X Y a b

/-- Constant-weight remark for `weightedTutteInv`: whenever `M.E.ncard = Fintype.card Ω`,
`weightedTutteInv (constOne Ω) M` equals `(Fintype.card Ω)! • M.tuttePoly` (cast to `ℝ`). -/
theorem weightedTutteInv_constOne_of_ncard_eq (M : Matroid β) [M.Finite]
    (hcard : M.E.ncard = Fintype.card Ω) :
    weightedTutteInv (constOne Ω) M =
      ((Fintype.card Ω).factorial : ℝ) • MvPolynomial.map (Int.castRingHom ℝ) M.tuttePoly := by
  have : Finite ↥M.E := M.ground_finite
  let _ : Fintype ↥M.E := Fintype.ofFinite _
  have hc : Fintype.card ↥M.E = Fintype.card Ω := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  exact weightedTutteInv_constOne M (Fintype.equivOfCardEq hc)

/-- When `M.E.ncard ≠ Fintype.card Ω`, `weightedTutteInv f M` vanishes. -/
theorem weightedTutteInv_constOne_of_ncard_ne {d : ℕ} (f : Space Ω d) (M : Matroid β) [M.Finite]
    (hcard : M.E.ncard ≠ Fintype.card Ω) : weightedTutteInv f M = 0 := by
  have : Finite ↥M.E := M.ground_finite
  have hempty : IsEmpty (↥M.E ≃ Ω) := ⟨fun s ↦ hcard (by
    rw [← Nat.card_coe_set_eq, Nat.card_congr s, Nat.card_eq_fintype_card])⟩
  rw [weightedTutteInv_def, finsum_of_isEmpty]

/-- Finite-type specialization on `Fin n` (`n = M.E.ncard`):
`weightedTutteInv (constOne (Fin n)) M = n! • M.tuttePoly` (cast to `ℝ`). -/
theorem weightedTutteInv_constOne_fin (M : Matroid β) [M.Finite] (n : ℕ) (hn : M.E.ncard = n) :
    weightedTutteInv (constOne (Fin n)) M =
      (n.factorial : ℝ) • MvPolynomial.map (Int.castRingHom ℝ) M.tuttePoly := by
  simpa using weightedTutteInv_constOne_of_ncard_eq (Ω := Fin n) M (by simpa using hn)

end ClassicalSpecialization

/-! ### Private bitmask powerset bijection -/

section BitmaskHelpers

private def maskToFinset (n : ℕ) (m : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ m.1.testBit i.1

private def foldMask (n : ℕ) (S : Finset (Fin n)) (init : ℕ) : List (Fin n) → ℕ
  | [] => init
  | i :: l => foldMask n S (if i ∈ S then init ||| 2 ^ i.1 else init) l

private lemma foldMask_lt {n : ℕ} {S : Finset (Fin n)} :
    ∀ (l : List (Fin n)) {init : ℕ}, init < 2 ^ n → foldMask n S init l < 2 ^ n
  | [], _, h => h
  | i :: l, _, h => by
    apply foldMask_lt l
    split_ifs
    · exact Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by omega) i.isLt)
    · exact h

private lemma testBit_foldMask {n : ℕ} {S : Finset (Fin n)} :
    ∀ (l : List (Fin n)) (init k : ℕ),
      (foldMask n S init l).testBit k = (init.testBit k || decide (∃ i ∈ l, i ∈ S ∧ i.1 = k))
  | [], init, k => by simp [foldMask]
  | i :: l, init, k => by
    rw [foldMask, testBit_foldMask l]
    split_ifs with hiS
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]
      congr 1
      by_cases hik : i.1 = k
      · simp [hik, hiS]
      · rw [decide_eq_false hik, Bool.false_or]
        exact decide_eq_decide.mpr
          ⟨fun ⟨j, hj, hjS, hjk⟩ ↦ ⟨j, List.mem_cons_of_mem _ hj, hjS, hjk⟩,
           fun ⟨j, hj, hjS, hjk⟩ ↦
             ⟨j, (List.mem_cons.mp hj).elim (fun h ↦ absurd (h ▸ hjk) hik) id, hjS, hjk⟩⟩
    · congr 1
      exact decide_eq_decide.mpr
        ⟨fun ⟨j, hj, hjS, hjk⟩ ↦ ⟨j, List.mem_cons_of_mem _ hj, hjS, hjk⟩,
         fun ⟨j, hj, hjS, hjk⟩ ↦
           ⟨j, (List.mem_cons.mp hj).elim (fun heq ↦ absurd (heq ▸ hjS) hiS) id, hjS, hjk⟩⟩

private def finsetToMask (n : ℕ) (S : Finset (Fin n)) : Fin (2 ^ n) :=
  ⟨foldMask n S 0 (List.finRange n), foldMask_lt _ (Nat.two_pow_pos n)⟩

private lemma testBit_finsetToMask (n : ℕ) (S : Finset (Fin n)) (k : ℕ) :
    (finsetToMask n S).1.testBit k =
      if hk : k < n then decide (⟨k, hk⟩ ∈ S) else false := by
  rw [finsetToMask, testBit_foldMask, Nat.zero_testBit, Bool.false_or]
  split_ifs with hk
  · refine decide_eq_decide.mpr ⟨?_, fun hmem ↦ ⟨⟨k, hk⟩, List.mem_finRange _, hmem, rfl⟩⟩
    rintro ⟨i, _, hiS, rfl⟩; exact hiS
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i _ _ hik; exact hk (hik ▸ i.isLt)

private def finPowEquiv (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) where
  toFun := maskToFinset n
  invFun := finsetToMask n
  left_inv m := Fin.ext <| Nat.eq_of_testBit_eq fun k ↦ by
    rw [testBit_finsetToMask]
    split_ifs with hk
    · simp [maskToFinset]
    · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)
      exact (Nat.testBit_lt_two_pow (m.isLt.trans_le hle)).symm
  right_inv S := by ext i; simp [maskToFinset, testBit_finsetToMask]

private lemma card_maskToFinset (n : ℕ) (m : Fin (2 ^ n)) :
    #(maskToFinset n m) = ∑ i : Fin n, if m.1.testBit i.1 then 1 else 0 := by
  rw [maskToFinset, Finset.card_filter]

private lemma mem_maskToFinset_iff (n : ℕ) (m : Fin (2 ^ n)) (i : Fin n) :
    i ∈ maskToFinset n m ↔ m.1.testBit i.1 = true := by
  simp [maskToFinset]

private lemma land_eq_self_iff_subset (n : ℕ) (j m : Fin (2 ^ n)) :
    (j.1 &&& m.1 == j.1) = true ↔ maskToFinset n j ⊆ maskToFinset n m := by
  simp only [beq_iff_eq, Finset.subset_iff, mem_maskToFinset_iff]
  constructor
  · intro hj i hi
    have hb := congrArg (fun x ↦ x.testBit i.1) hj
    simpa [Nat.testBit_and, hi] using hb.symm
  · intro hsub
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_and]
    by_cases hk : k < n
    · by_cases hjk : j.1.testBit k = true
      · rw [hjk, @hsub ⟨k, hk⟩ hjk]; rfl
      · simp [Bool.eq_false_iff.mpr hjk]
    · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)
      have hj0 := Nat.testBit_lt_two_pow (j.isLt.trans_le hle)
      simp [hj0]

end BitmaskHelpers

/-! ### Example 6.1: Non-isomorphic matroids over $\mathbb{F}_2$ and $\mathbb{F}_3$ -/

section Example61

/-- Columns of the $3 \times 7$ matrix $M_1$ over $\mathbb{F}_2$ (`ZMod 2`) in Example 6.1. -/
def ex61Vec1 (i : Fin 7) (j : Fin 3) : ZMod 2 :=
  match j, i with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 0 | 0, 6 => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 0 | 2, 6 => 1

/-- Definitional expansion of `ex61Vec1`. -/
theorem ex61Vec1_def : ex61Vec1 = fun i j ↦
    match j, i with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 0 | 0, 6 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 0 | 2, 6 => 1 := by
  rfl

/-- Pointwise evaluation of `ex61Vec1`. -/
@[simp] theorem ex61Vec1_apply (i : Fin 7) (j : Fin 3) :
    ex61Vec1 i j = match j, i with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 0 | 0, 6 => 0
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 0 | 2, 6 => 1 := by
  rfl

/-- Columns of the $3 \times 7$ matrix $M_2$ over $\mathbb{F}_3$ (`ZMod 3`) in Example 6.1. -/
def ex61Vec2 (i : Fin 7) (j : Fin 3) : ZMod 3 :=
  match j, i with
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 1 | 0, 6 => 2
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0 | 1, 6 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 2

/-- Definitional expansion of `ex61Vec2`. -/
theorem ex61Vec2_def : ex61Vec2 = fun i j ↦
    match j, i with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 1 | 0, 6 => 2
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0 | 1, 6 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 2 := by
  rfl

/-- Pointwise evaluation of `ex61Vec2`. -/
@[simp] theorem ex61Vec2_apply (i : Fin 7) (j : Fin 3) :
    ex61Vec2 i j = match j, i with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 1 | 0, 6 => 2
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0 | 1, 6 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 2 := by
  rfl

/-- Vector matroid $M_1$ over $\mathbb{F}_2$ on `Fin 7`. -/
def ex61Matroid1 : Matroid (Fin 7) := Matroid.vectorMatroid (ZMod 2) ex61Vec1 Set.univ

/-- Definitional expansion of `ex61Matroid1`. -/
theorem ex61Matroid1_def : ex61Matroid1 = Matroid.vectorMatroid (ZMod 2) ex61Vec1 Set.univ := by
  rfl

/-- Ground set of `ex61Matroid1`. -/
@[simp] theorem ex61Matroid1_ground : ex61Matroid1.E = Set.univ := by rfl

/-- `ex61Matroid1` is finite. -/
instance instFiniteEx61Matroid1 : ex61Matroid1.Finite := ⟨Set.finite_univ⟩

/-- Vector matroid $M_2$ over $\mathbb{F}_3$ on `Fin 7`. -/
def ex61Matroid2 : Matroid (Fin 7) := Matroid.vectorMatroid (ZMod 3) ex61Vec2 Set.univ

/-- Definitional expansion of `ex61Matroid2`. -/
theorem ex61Matroid2_def : ex61Matroid2 = Matroid.vectorMatroid (ZMod 3) ex61Vec2 Set.univ := by
  rfl

/-- Ground set of `ex61Matroid2`. -/
@[simp] theorem ex61Matroid2_ground : ex61Matroid2.E = Set.univ := by rfl

/-- `ex61Matroid2` is finite. -/
instance instFiniteEx61Matroid2 : ex61Matroid2.Finite := ⟨Set.finite_univ⟩

private def det3 {K : Type*} [Ring K] (u w z : Fin 3 → K) : K :=
  u 0 * (w 1 * z 2 - w 2 * z 1) - u 1 * (w 0 * z 2 - w 2 * z 0) + u 2 * (w 0 * z 1 - w 1 * z 0)

private def indepList3 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) :
    List (Fin 7) → Bool
  | [] => true
  | [a] => (v a 0 != 0) || (v a 1 != 0) || (v a 2 != 0)
  | [a, b] =>
      (v a 0 * v b 1 - v a 1 * v b 0 != 0) || (v a 0 * v b 2 - v a 2 * v b 0 != 0) ||
      (v a 1 * v b 2 - v a 2 * v b 1 != 0)
  | [a, b, c] => det3 (v a) (v b) (v c) != 0
  | _ => false

private lemma indepList3_length_le {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) :
    ∀ l : List (Fin 7), indepList3 v l = true → l.length ≤ 3
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => by simp
  | _ :: _ :: _ :: _ :: _, h => by simp [indepList3] at h

private def fin7List (S : Finset (Fin 7)) : List (Fin 7) := (List.finRange 7).filter (· ∈ S)

private def indepVec3Bool (K : Type*) [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (S : Finset (Fin 7)) : Bool :=
  indepList3 v (fin7List S)

private lemma linearIndependent_pair_iff {K : Type*} [Field K] (u w : Fin 3 → K) :
    LinearIndependent K ![u, w] ↔
      (u 0 * w 1 - u 1 * w 0 ≠ 0) ∨ (u 0 * w 2 - u 2 * w 0 ≠ 0) ∨
      (u 1 * w 2 - u 2 * w 1 ≠ 0) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨h01, h02, h12⟩
    by_cases hu : u = 0
    · have h0 := hli ![1, 0] (by ext j; simp [Fin.sum_univ_two, hu]) 0
      simp at h0
    · obtain ⟨k, hk⟩ : ∃ k : Fin 3, u k ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      have hcross : ∀ a b : Fin 3, w a * u b - u a * w b = 0 := fun a b ↦
        match a, b with
        | 0, 0 | 1, 1 | 2, 2 => by ring
        | 0, 1 => by linear_combination -h01
        | 1, 0 => by linear_combination h01
        | 0, 2 => by linear_combination -h02
        | 2, 0 => by linear_combination h02
        | 1, 2 => by linear_combination -h12
        | 2, 1 => by linear_combination h12
      have hcomb : (∑ i : Fin 2, ![w k, -u k] i • ![u, w] i) = 0 := by
        ext j
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Finset.sum_apply]
        simpa [sub_eq_add_neg, mul_comm] using hcross k j
      have h1 := hli ![w k, -u k] hcomb 1
      simp [hk] at h1
  · rintro hdet g hsum
    have h0 : g 0 * u 0 + g 1 * w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hsum 0
    have h1 : g 0 * u 1 + g 1 * w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hsum 1
    have h2 : g 0 * u 2 + g 1 * w 2 = 0 := by simpa [Fin.sum_univ_two] using congrFun hsum 2
    have hg0 : g 0 = 0 := by
      rcases hdet with hd | hd | hd
      · exact mul_right_cancel₀ hd (by linear_combination w 1 * h0 - w 0 * h1)
      · exact mul_right_cancel₀ hd (by linear_combination w 2 * h0 - w 0 * h2)
      · exact mul_right_cancel₀ hd (by linear_combination w 2 * h1 - w 1 * h2)
    have hg1 : g 1 = 0 := by
      rcases hdet with hd | hd | hd
      · exact mul_right_cancel₀ hd (by linear_combination u 0 * h1 - u 1 * h0)
      · exact mul_right_cancel₀ hd (by linear_combination u 0 * h2 - u 2 * h0)
      · exact mul_right_cancel₀ hd (by linear_combination u 1 * h2 - u 2 * h1)
    intro i; fin_cases i <;> assumption

private lemma linearIndependent_list_iff {K : Type*} [Field K] [DecidableEq K]
    [IsArtinianRing K] (v : Fin 7 → Fin 3 → K) (l : List (Fin 7)) :
    LinearIndependent K (fun i : Fin l.length ↦ v (l.get i)) ↔ indepList3 v l = true := by
  cases l with
  | nil => simp [indepList3]
  | cons a l1 =>
    cases l1 with
    | nil =>
      simp only [indepList3, List.length_singleton, Bool.or_eq_true, bne_iff_ne, ne_eq,
        linearIndependent_unique_iff]
      refine ⟨fun ha ↦ ?_, fun ha h0 ↦ by rcases ha with (h | h) | h <;> exact h (congrFun h0 _)⟩
      by_contra h0; push Not at h0
      exact ha (funext fun j ↦ by fin_cases j <;> simp [h0])
    | cons b l2 =>
      cases l2 with
      | nil =>
        simp only [indepList3, List.length_cons, List.length_nil, Bool.or_eq_true, bne_iff_ne,
          ne_eq]
        have hfun : (fun i : Fin 2 ↦ v ([a, b].get i)) = ![v a, v b] := by
          ext i j; fin_cases i <;> rfl
        rw [hfun, linearIndependent_pair_iff, or_assoc]
      | cons c l3 =>
        cases l3 with
        | nil =>
          simp only [indepList3, List.length_cons, List.length_nil, bne_iff_ne, ne_eq]
          let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![v a, v b, v c]
          have hrow : (fun i : Fin 3 ↦ v ([a, b, c].get i)) = M.row := by
            ext i j; fin_cases i <;> rfl
          have hdet : M.det = det3 (v a) (v b) (v c) := by
            rw [Matrix.det_fin_three]; simp [M, det3]; ring
          rw [hrow, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
            isUnit_iff_ne_zero, hdet]
        | cons d l4 =>
          simp only [indepList3, Bool.false_eq_true, iff_false]
          intro hli
          have hcard := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin, Module.finrank_fin_fun, List.length_cons] at hcard
          omega

private lemma vectorMatroid_indep_finset_iff {K : Type*} [Field K] [DecidableEq K]
    [IsArtinianRing K] (v : Fin 7 → Fin 3 → K) (S : Finset (Fin 7)) :
    (Matroid.vectorMatroid K v Set.univ).Indep (S : Set (Fin 7)) ↔
      indepVec3Bool K v S = true := by
  rw [Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)]
  let l := fin7List S
  have hnodup : l.Nodup := (List.nodup_finRange 7).filter _
  have hmem : ∀ x, x ∈ l ↔ x ∈ (S : Set (Fin 7)) := fun x ↦ by
    simp [l, fin7List, List.mem_finRange]
  let f : Fin l.length → ↥(S : Set (Fin 7)) := fun i ↦ ⟨l.get i, (hmem _).mp (List.get_mem _ _)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ hnodup.get_inj_iff.mp (congrArg Subtype.val hij), fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem x.1).mpr x.2)
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective f hbij
  have hcomp : (fun i : Fin l.length ↦ v (l.get i)) = (fun x : ↥(S : Set (Fin 7)) ↦ v x.1) ∘ e :=
    funext fun _ ↦ rfl
  rw [← linearIndependent_equiv e, ← hcomp]
  exact linearIndependent_list_iff v l

private lemma indepVec3Bool_card_le_three {K : Type*} [Field K] [DecidableEq K]
    [IsArtinianRing K] (v : Fin 7 → Fin 3 → K) (S : Finset (Fin 7))
    (h : indepVec3Bool K v S = true) : #S ≤ 3 := by
  have hind := (vectorMatroid_indep_finset_iff v S).mpr h
  rw [Matroid.vectorMatroid_indep_iff] at hind
  let _ : Fintype ↥(S : Set (Fin 7)) := Fintype.ofFinite _
  simpa [Module.finrank_fin_fun] using hind.2.fintype_card_le_finrank

/-- `ex61Matroid1` is a binary matroid. -/
theorem ex61Matroid1_isBinary : ex61Matroid1.IsBinary := by
  rw [ex61Matroid1_def, Matroid.isBinary_iff]
  exact Matroid.vectorMatroid_isRepresentableOver (ZMod 2) ex61Vec1 Set.univ

private def delSet61 : Set (Fin 7) := {4, 5, 6}

private def sub4List (b0 b1 b2 b3 : Bool) : List (Fin 7) :=
  let l3 : List (Fin 7) := if b3 then [3] else []
  let l2 := if b2 then 2 :: l3 else l3
  let l1 := if b1 then 1 :: l2 else l2
  if b0 then 0 :: l1 else l1

private lemma unif24_iso_ex61Matroid2_delete :
    (Matroid.unif 2 4).IsIso (ex61Matroid2 ＼ delSet61) := by
  have hgnd : (ex61Matroid2 ＼ delSet61).E = Set.univ \ delSet61 := by
    rw [Matroid.delete_ground, ex61Matroid2_ground]
  let f : ↥(Matroid.unif 2 4).E ≃ ↥(ex61Matroid2 ＼ delSet61).E :=
    { toFun i := ⟨i.1.castAdd 3, hgnd.symm.subset ⟨Set.mem_univ _, by
        rcases i with ⟨i, _⟩; fin_cases i <;> simp [delSet61]⟩⟩
      invFun y := ⟨⟨y.1.1, by
        rcases y with ⟨y, hy⟩
        have hy' : y ∉ delSet61 := (hgnd ▸ hy).2
        fin_cases y <;> simp_all [delSet61]⟩, Set.mem_univ _⟩
      left_inv _ := Subtype.ext (Fin.ext rfl)
      right_inv _ := Subtype.ext (Fin.ext rfl) }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  let S : Finset (Fin 4) := (Set.toFinite ((↑) '' I : Set (Fin 4))).toFinset
  have hI_eq : ((↑) '' I : Set (Fin 4)) = (S : Set (Fin 4)) := by ext x; simp [S]
  have hmap : ((↑) '' (f '' I) : Set (Fin 7)) =
      ((S.image (Fin.castAdd 3) : Finset (Fin 7)) : Set (Fin 7)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, S, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨⟨i, hiU⟩, hiI, rfl⟩, rfl⟩; exact ⟨i, ⟨⟨i, hiU⟩, hiI, rfl⟩, rfl⟩
    · rintro ⟨i, ⟨⟨j, hjU⟩, hjI, hij⟩, rfl⟩
      exact ⟨f ⟨j, hjU⟩, ⟨⟨j, hjU⟩, hjI, rfl⟩, by subst hij; rfl⟩
  have hdisj : Disjoint ((S.image (Fin.castAdd 3) : Finset (Fin 7)) : Set (Fin 7)) delSet61 := by
    rw [Set.disjoint_left]; rintro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩
    fin_cases i <;> simp [delSet61]
  have hM2 : ex61Matroid2.Indep ((S.image (Fin.castAdd 3) : Finset (Fin 7)) : Set (Fin 7)) ↔
      indepVec3Bool (ZMod 3) ex61Vec2 (S.image (Fin.castAdd 3)) = true := by
    rw [ex61Matroid2_def]; exact vectorMatroid_indep_finset_iff ex61Vec2 _
  rw [Matroid.unif_indep_iff, Matroid.delete_indep_iff, hI_eq, hmap, hM2, and_iff_left hdisj,
    ← (Set.toFinite (S : Set (Fin 4))).cast_ncard_eq, Set.ncard_coe_finset]
  have hmem_cast : ∀ k : Fin 4, (k.castAdd 3 ∈ S.image (Fin.castAdd 3)) ↔ k ∈ S := fun k ↦
    ⟨fun hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, hi, hik⟩
      exact Fin.ext (by simpa using congrArg Fin.val hik) ▸ hi,
     fun hk ↦ Finset.mem_image_of_mem _ hk⟩
  have hno : ∀ a : Fin 7, 4 ≤ a.1 → a ∉ S.image (Fin.castAdd 3) := fun a ha h ↦ by
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have := congrArg Fin.val hi; simp at this; omega
  have h7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  have hlist : fin7List (S.image (Fin.castAdd 3)) =
      sub4List (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
        (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) := by
    rw [fin7List, h7]
    simp only [List.filter_cons, List.filter_nil, hno 4 (by omega), hno 5 (by omega),
      hno 6 (by omega), decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show decide ((0 : Fin 7) ∈ S.image (Fin.castAdd 3)) = decide ((0 : Fin 4) ∈ S) from
        decide_eq_decide.mpr (hmem_cast 0),
      show decide ((1 : Fin 7) ∈ S.image (Fin.castAdd 3)) = decide ((1 : Fin 4) ∈ S) from
        decide_eq_decide.mpr (hmem_cast 1),
      show decide ((2 : Fin 7) ∈ S.image (Fin.castAdd 3)) = decide ((2 : Fin 4) ∈ S) from
        decide_eq_decide.mpr (hmem_cast 2),
      show decide ((3 : Fin 7) ∈ S.image (Fin.castAdd 3)) = decide ((3 : Fin 4) ∈ S) from
        decide_eq_decide.mpr (hmem_cast 3)]
    rfl
  have hbt : ∀ k : Fin 4, (if k ∈ S then 1 else 0) = (decide (k ∈ S)).toNat := fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk]
  have hflt : Finset.univ.filter (· ∈ S) = S := by ext x; simp
  have hcardS : #S = (decide ((0 : Fin 4) ∈ S)).toNat + (decide ((1 : Fin 4) ∈ S)).toNat +
      (decide ((2 : Fin 4) ∈ S)).toNat + (decide ((3 : Fin 4) ∈ S)).toNat := by
    conv_lhs => rw [← hflt]
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp only [Fin.isValue, hbt]
  have hdec : ∀ b0 b1 b2 b3 : Bool,
      ((b0.toNat + b1.toNat + b2.toNat + b3.toNat : ℕ∞) ≤ 2 ↔
        indepList3 ex61Vec2 (sub4List b0 b1 b2 b3) = true) := by decide
  rw [indepVec3Bool, hlist, hcardS]
  simpa using hdec (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
    (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S))

/-- `ex61Matroid2` is not binary because deleting `{4, 5, 6}` yields $U_{2,4}$. -/
theorem ex61Matroid2_not_isBinary : ¬ ex61Matroid2.IsBinary := by
  have hmin : (ex61Matroid2 ＼ delSet61) ≤m ex61Matroid2 := by
    simpa [Matroid.contract_empty] using ex61Matroid2.contract_delete_isMinor ∅ delSet61
  exact Matroid.not_isBinary_of_unif_two_four_minor hmin unif24_iso_ex61Matroid2_delete

/-- `ex61Matroid1` and `ex61Matroid2` are not isomorphic. -/
theorem ex61Matroid1_not_isIso_ex61Matroid2 : ¬ ex61Matroid1.IsIso ex61Matroid2 := fun hiso ↦
  ex61Matroid2_not_isBinary (hiso.isBinary_iff.mp ex61Matroid1_isBinary)

private def maskList7 (m : ℕ) : List (Fin 7) :=
  let l6 : List (Fin 7) := if m.testBit 6 then [6] else []
  let l5 := if m.testBit 5 then 5 :: l6 else l6
  let l4 := if m.testBit 4 then 4 :: l5 else l5
  let l3 := if m.testBit 3 then 3 :: l4 else l4
  let l2 := if m.testBit 2 then 2 :: l3 else l3
  let l1 := if m.testBit 1 then 1 :: l2 else l2
  if m.testBit 0 then 0 :: l1 else l1

private lemma maskList7_eq_fin7List (m : Fin (2 ^ 7)) :
    maskList7 m.1 = fin7List (maskToFinset 7 m) := by
  have h7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [fin7List, h7]
  have hmem : ∀ i : Fin 7, decide (i ∈ maskToFinset 7 m) = m.1.testBit i.1 := fun i ↦ by
    simp [maskToFinset]
  simp only [List.filter_cons, List.filter_nil, hmem]
  have hv : ∀ k : ℕ, k < 7 → (OfNat.ofNat k : Fin 7).1 = k := fun k hk ↦ Nat.mod_eq_of_lt hk
  simp only [Fin.val_zero, Fin.val_one, hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
    hv 5 (by omega), hv 6 (by omega)]
  rfl

private def popcount7 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0)

private lemma popcount7_eq_card (m : Fin (2 ^ 7)) : popcount7 m.1 = #(maskToFinset 7 m) := by
  rw [card_maskToFinset, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [popcount7]; omega

private lemma maskList7_length (m : ℕ) : (maskList7 m).length = popcount7 m := by
  have hl : ∀ (b : Bool) (x : Fin 7) (l : List (Fin 7)),
      (if b then x :: l else l).length = (if b then 1 else 0) + l.length := fun b _ _ ↦ by
    cases b <;> simp [Nat.add_comm]
  dsimp only [maskList7]
  rw [hl, hl, hl, hl, hl, hl]
  have h6 : (if m.testBit 6 then ([6] : List (Fin 7)) else []).length =
      if m.testBit 6 then 1 else 0 := by cases m.testBit 6 <;> simp
  rw [h6]; dsimp only [popcount7]; omega

private def indepMask7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (m : ℕ) : Bool :=
  indepList3 v (maskList7 m)

private lemma indepMask7_eq {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (m : Fin (2 ^ 7)) : indepMask7 v m.1 = indepVec3Bool K v (maskToFinset 7 m) := by
  rw [indepMask7, indepVec3Bool, maskList7_eq_fin7List]

private lemma indepMask7_popcount_le_three {K : Type*} [Field K] [DecidableEq K]
    (v : Fin 7 → Fin 3 → K) {m : ℕ} (h : indepMask7 v m = true) : popcount7 m ≤ 3 := by
  rw [← maskList7_length]; exact indepList3_length_le v _ h

private def rkTree7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) (m : ℕ) :
    ℕ → ℕ → ℕ
  | 0, start =>
    if popcount7 start ≤ 3 && (start &&& m == start) && indepMask7 v start then
      popcount7 start
    else 0
  | d + 1, start =>
    let r1 := rkTree7 v m d start
    if r1 == 3 then 3 else max r1 (rkTree7 v m d (start + 2 ^ d))

private def rkMask7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) (m : ℕ) : ℕ :=
  rkTree7 v m 7 0

private lemma rkTree7_eq_sup {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (m : ℕ) : ∀ d start : ℕ,
      rkTree7 v m d start =
        ((Finset.Ico start (start + 2 ^ d)).filter
          fun j ↦ (j &&& m == j) && indepMask7 v j).sup popcount7
  | 0, start => by
    simp only [rkTree7, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases hsub : (start &&& m == start) = true
    · by_cases hind : indepMask7 v start = true
      · have hle3 := indepMask7_popcount_le_three v hind
        simp [hsub, hind, hle3]
      · simp [hsub, hind]
    · simp [hsub]
  | d + 1, start => by
    have hsup_le : ∀ a b,
        (((Finset.Ico a b).filter fun j ↦ (j &&& m == j) && indepMask7 v j).sup popcount7) ≤ 3 :=
      fun a b ↦ Finset.sup_le fun j hj ↦
        indepMask7_popcount_le_three v (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hj).2).2
    have h1 := rkTree7_eq_sup v m d start
    have h2 := rkTree7_eq_sup v m d (start + 2 ^ d)
    have hrunion : Finset.Ico start (start + 2 ^ d) ∪
        Finset.Ico (start + 2 ^ d) (start + 2 ^ d + 2 ^ d) =
        Finset.Ico start (start + 2 ^ (d + 1)) := by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right start (2 ^ d)) (Nat.le_add_right _ _),
        add_assoc, ← two_mul, ← pow_succ']
    dsimp only [rkTree7]
    split_ifs with h3
    · have hr1 : rkTree7 v m d start = 3 := Nat.eq_of_beq_eq_true h3
      have h3le : 3 ≤ ((Finset.Ico start (start + 2 ^ (d + 1))).filter
          fun j ↦ (j &&& m == j) && indepMask7 v j).sup popcount7 := by
        rw [← hrunion, Finset.filter_union, Finset.sup_union, ← h1, hr1]
        exact le_max_left _ _
      exact (le_antisymm (hsup_le _ _) h3le).symm
    · rw [h1, h2, ← Finset.sup_union, ← Finset.filter_union, hrunion]

private def rkBool7 (indep : Finset (Fin 7) → Bool) (A : Finset (Fin 7)) : ℕ :=
  (A.powerset.filter (fun I ↦ indep I)).sup Finset.card

private lemma rkBool7_le_three {K : Type*} [Field K] [DecidableEq K] [IsArtinianRing K]
    (v : Fin 7 → Fin 3 → K) (A : Finset (Fin 7)) : rkBool7 (indepVec3Bool K v) A ≤ 3 :=
  Finset.sup_le fun J hJ ↦ indepVec3Bool_card_le_three v J (Finset.mem_filter.mp hJ).2

private lemma rkMask7_eq_rkBool7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (m : Fin (2 ^ 7)) : rkMask7 v m.1 = rkBool7 (indepVec3Bool K v) (maskToFinset 7 m) := by
  rw [rkMask7, rkTree7_eq_sup v m.1 7 0, zero_add]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hjIco, hjprop⟩
    let jm : Fin (2 ^ 7) := ⟨j, (Finset.mem_Ico.mp hjIco).2⟩
    rcases Bool.and_eq_true_iff.mp hjprop with ⟨hsub, hind⟩
    have hsub' : maskToFinset 7 jm ⊆ maskToFinset 7 m := (land_eq_self_iff_subset 7 jm m).mp hsub
    have hind' : indepVec3Bool K v (maskToFinset 7 jm) = true := by
      rw [← indepMask7_eq v jm]; exact hind
    rw [show popcount7 j = #(maskToFinset 7 jm) from popcount7_eq_card jm]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hind'⟩)
  · refine Finset.sup_le fun I hI ↦ ?_
    rcases Finset.mem_filter.mp hI with ⟨hIA, hIind⟩
    obtain ⟨j, hjI⟩ := (finPowEquiv 7).surjective I
    change maskToFinset 7 j = I at hjI
    have hsub : (j.1 &&& m.1 == j.1) = true :=
      (land_eq_self_iff_subset 7 j m).mpr (hjI ▸ Finset.mem_powerset.mp hIA)
    have hind : indepMask7 v j.1 = true := by rw [indepMask7_eq, hjI]; exact hIind
    have hmem : j.1 ∈ (Finset.Ico 0 (2 ^ 7)).filter
        fun k ↦ (k &&& m.1 == k) && indepMask7 v k :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩,
        Bool.and_eq_true_iff.mpr ⟨hsub, hind⟩⟩
    rw [← hjI, ← popcount7_eq_card j]
    exact Finset.le_sup (f := popcount7) hmem

private lemma rk_eq_rkBool7 {M : Matroid (Fin 7)} (hE : M.E = Set.univ)
    {indep : Finset (Fin 7) → Bool}
    (hindep : ∀ S : Finset (Fin 7), M.Indep (S : Set (Fin 7)) ↔ indep S = true)
    (A : Finset (Fin 7)) : M.rk (A : Set (Fin 7)) = rkBool7 indep A := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := M.exists_isBasis (A : Set (Fin 7)) (hE ▸ Set.subset_univ _)
    let Ifin : Finset (Fin 7) := I.toFinite.toFinset
    have hmem : Ifin ∈ A.powerset.filter (fun J ↦ indep J) := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun x hx ↦ hI.subset ((Set.Finite.mem_toFinset _).mp hx),
       (hindep Ifin).mp (by simpa [Ifin, Set.Finite.coe_toFinset] using hI.indep)⟩
    have hcard : I.ncard = #Ifin := by
      rw [← Set.ncard_coe_finset Ifin]; simp [Ifin, Set.Finite.coe_toFinset]
    rw [hI.rk_eq_ncard, hcard]
    exact Finset.le_sup (f := Finset.card) hmem
  · refine Finset.sup_le fun J hJ ↦ ?_
    rcases Finset.mem_filter.mp hJ with ⟨hJA, hJind⟩
    have hJM : M.Indep (J : Set (Fin 7)) := (hindep J).mpr hJind
    rw [← Set.ncard_coe_finset J, ← hJM.rk_eq_ncard]
    exact M.rk_mono (Finset.mem_powerset.mp hJA)

private def incAt : ℕ → List ℕ → List ℕ
  | 0, x :: xs => (x + 1) :: xs
  | k + 1, x :: xs => x :: incAt k xs
  | _, [] => []

private def addList : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: addList xs ys
  | _, _ => []

private lemma length_incAt (k : ℕ) (l : List ℕ) : (incAt k l).length = l.length := by
  induction l generalizing k with
  | nil => simp [incAt]
  | cons _ _ ih => cases k <;> simp [incAt, ih]

private lemma length_addList (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (addList l₁ l₂).length = l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [addList]
  | cons _ _ ih => cases l₂ <;> simp_all [addList]

private lemma getD_incAt (l : List ℕ) (i j : ℕ) (hi : i < l.length) :
    (incAt i l).getD j 0 = l.getD j 0 + if j = i then 1 else 0 := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => cases j <;> simp [incAt]
    | succ i =>
      cases j with
      | zero => simp [incAt]
      | succ j => simpa [incAt] using ih i j (Nat.lt_of_succ_lt_succ hi)

private lemma getD_addList (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) (j : ℕ) :
    (addList l₁ l₂).getD j 0 = l₁.getD j 0 + l₂.getD j 0 := by
  induction l₁ generalizing l₂ j with
  | nil => cases l₂ <;> simp_all [addList]
  | cons _ _ ih =>
    cases l₂ with
    | nil => simp at h
    | cons _ _ =>
      cases j with
      | zero => simp [addList]
      | succ j => simpa [addList] using ih _ (by simp_all) j

private lemma getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.replicate_succ, List.getD_cons_succ, ih]

private def histTree7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) :
    ℕ → ℕ → List ℕ
  | 0, start => incAt (8 * rkMask7 v start + popcount7 start) (List.replicate 32 0)
  | d + 1, start => addList (histTree7 v d start) (histTree7 v d (start + 2 ^ d))

private def hist7 {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) : List ℕ :=
  histTree7 v 7 0

private lemma histTree7_length {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K) :
    ∀ d start, (histTree7 v d start).length = 32
  | 0, _ => by simp [histTree7, length_incAt]
  | d + 1, start => by
    rw [histTree7, length_addList _ _ (by rw [histTree7_length, histTree7_length]),
      histTree7_length]

private lemma histTree7_get {K : Type*} [Field K] [DecidableEq K] (v : Fin 7 → Fin 3 → K)
    (hle3 : ∀ m : Fin (2 ^ 7), rkMask7 v m.1 ≤ 3) (r k : ℕ) (hr : r ≤ 3) (hk : k ≤ 7) :
    ∀ d start, start + 2 ^ d ≤ 128 →
      (histTree7 v d start).getD (8 * r + k) 0 =
        ((Finset.Ico start (start + 2 ^ d)).filter
          fun m ↦ rkMask7 v m = r ∧ popcount7 m = k).card
  | 0, start, hbound => by
    have hm : start < 128 := by omega
    have hrm : rkMask7 v start ≤ 3 := hle3 ⟨start, hm⟩
    have hkm : popcount7 start ≤ 7 := by
      rw [show popcount7 start = #(maskToFinset 7 ⟨start, hm⟩) from popcount7_eq_card ⟨start, hm⟩]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    have hidx : 8 * rkMask7 v start + popcount7 start < (List.replicate 32 0).length := by
      simp; omega
    rw [histTree7, getD_incAt _ _ _ hidx, getD_replicate_zero, zero_add, pow_zero,
      Nat.Ico_succ_singleton, Finset.filter_singleton]
    have heq : (8 * r + k = 8 * rkMask7 v start + popcount7 start) ↔
        (rkMask7 v start = r ∧ popcount7 start = k) := by omega
    by_cases h : rkMask7 v start = r ∧ popcount7 start = k
    · simp [h, heq.mpr h]
    · simp [h, mt heq.mp h]
  | d + 1, start, hbound => by
    have hb1 : start + 2 ^ d ≤ 128 := le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) start)
      (by simpa [pow_succ', two_mul, add_assoc] using hbound)
    have hb2 : start + 2 ^ d + 2 ^ d ≤ 128 := by
      simpa [pow_succ', two_mul, add_assoc] using hbound
    rw [histTree7, getD_addList _ _ (by rw [histTree7_length, histTree7_length]),
      histTree7_get v hle3 r k hr hk d start hb1,
      histTree7_get v hle3 r k hr hk d (start + 2 ^ d) hb2,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive start (start + 2 ^ d) (start + 2 ^ d + 2 ^ d))),
      ← Finset.filter_union,
      Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right start (2 ^ d)) (Nat.le_add_right _ _),
      add_assoc, ← two_mul, ← pow_succ']

private lemma ex61_hist_eq : hist7 ex61Vec1 = hist7 ex61Vec2 := by
  decide

private lemma ex61_rk_univ1 : rkMask7 ex61Vec1 127 = 3 := by
  decide

private lemma ex61_rk_univ2 : rkMask7 ex61Vec2 127 = 3 := by
  decide

private lemma filter_rkBool7_card_eq_hist7 {K : Type*} [Field K] [DecidableEq K]
    [IsArtinianRing K] (v : Fin 7 → Fin 3 → K) (r k : ℕ) (hr : r ≤ 3) (hk : k ≤ 7) :
    #(Finset.univ.filter fun A : Finset (Fin 7) ↦
        (rkBool7 (indepVec3Bool K v) A, #A) = (r, k)) = (hist7 v).getD (8 * r + k) 0 := by
  have hle3 : ∀ m : Fin (2 ^ 7), rkMask7 v m.1 ≤ 3 := fun m ↦ by
    rw [rkMask7_eq_rkBool7 v m]; exact rkBool7_le_three v _
  have hhist := histTree7_get v hle3 r k hr hk 7 0 (by norm_num)
  rw [← hist7, zero_add] at hhist
  rw [hhist, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun A := ⟨((finPowEquiv 7).symm A.1).1, by
        have hmem := (Finset.mem_filter.mp A.2).2
        have hright : maskToFinset 7 ((finPowEquiv 7).symm A.1) = A.1 :=
          (finPowEquiv 7).right_inv A.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.zero_le _, ((finPowEquiv 7).symm A.1).isLt⟩, ?_, ?_⟩
        · rw [rkMask7_eq_rkBool7 v _, hright]; exact congrArg Prod.fst hmem
        · rw [popcount7_eq_card _, hright]; exact congrArg Prod.snd hmem⟩
      invFun m := ⟨maskToFinset 7 ⟨m.1, (Finset.mem_Ico.mp (Finset.mem_filter.mp m.2).1).2⟩, by
        have hm := (Finset.mem_filter.mp m.2).2
        have hm128 : m.1 < 2 ^ 7 := (Finset.mem_Ico.mp (Finset.mem_filter.mp m.2).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · rw [← rkMask7_eq_rkBool7 v ⟨m.1, hm128⟩]; exact hm.1
        · rw [← popcount7_eq_card ⟨m.1, hm128⟩]; exact hm.2⟩
      left_inv A := Subtype.ext ((finPowEquiv 7).right_inv A.1)
      right_inv m := Subtype.ext <| congrArg Fin.val ((finPowEquiv 7).left_inv
        ⟨m.1, (Finset.mem_Ico.mp (Finset.mem_filter.mp m.2).1).2⟩) }

private lemma vectorMatroid_tuttePoly_eq_hist7 {K : Type*} [Field K] [DecidableEq K]
    [IsArtinianRing K] (v : Fin 7 → Fin 3 → K) (hrk3 : rkMask7 v 127 = 3) :
    (Matroid.vectorMatroid K v Set.univ).tuttePoly =
      ∑ p ∈ (Finset.range 4 ×ˢ Finset.range 8 : Finset (ℕ × ℕ)),
        (hist7 v).getD (8 * p.1 + p.2) 0 •
          ((MvPolynomial.X 0 - 1) ^ (3 - p.1) * (MvPolynomial.X 1 - 1) ^ (p.2 - p.1)) := by
  classical
  let M := Matroid.vectorMatroid K v Set.univ
  have hE : M.E = Set.univ := rfl
  have hi : ∀ S : Finset (Fin 7), M.Indep (S : Set (Fin 7)) ↔ indepVec3Bool K v S = true :=
    vectorMatroid_indep_finset_iff v
  have huniv127 : maskToFinset 7 127 = Finset.univ := by ext i; fin_cases i <;> decide
  have hrk : M.rank = 3 := by
    rw [← M.rk_ground, hE,
      show (Set.univ : Set (Fin 7)) = ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)) by simp,
      rk_eq_rkBool7 hE hi, ← huniv127, ← rkMask7_eq_rkBool7 v (127 : Fin (2 ^ 7))]
    exact hrk3
  let _ : Fintype {A : Set (Fin 7) // A ⊆ M.E} := Fintype.ofFinite _
  let eqv : Finset (Fin 7) ≃ {A : Set (Fin 7) // A ⊆ M.E} :=
    { toFun S := ⟨(S : Set (Fin 7)), hE.symm ▸ Set.subset_univ _⟩
      invFun A := A.1.toFinset
      left_inv S := by ext x; simp
      right_inv A := Subtype.ext (Set.coe_toFinset A.1) }
  let term : ℕ × ℕ → MvPolynomial (Fin 2) ℤ := fun p ↦
    (MvPolynomial.X 0 - 1) ^ (3 - p.1) * (MvPolynomial.X 1 - 1) ^ (p.2 - p.1)
  have hT : M.tuttePoly =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin 7))),
        term (rkBool7 (indepVec3Bool K v) A, #A) := by
    rw [M.tuttePoly_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hnul : M.nullity (A : Set (Fin 7)) = #A - M.rk (A : Set (Fin 7)) := by
      rw [Matroid.nullity_def, hE, Set.inter_univ, Set.ncard_coe_finset]
    simp only [eqv, Equiv.coe_fn_mk, Matroid.corank_def, hrk, hnul, rk_eq_rkBool7 hE hi, term]
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin 7))),
      (rkBool7 (indepVec3Bool K v) A, #A) ∈ (Finset.range 4 ×ˢ Finset.range 8) := fun A _ ↦ by
    have hr := rkBool7_le_three v A
    have hc : #A ≤ 7 := (Finset.card_le_univ A).trans_eq (by simp)
    simp [Finset.mem_product, Finset.mem_range]; omega
  rw [hT, ← Finset.sum_fiberwise_of_maps_to hmaps
    fun A ↦ term (rkBool7 (indepVec3Bool K v) A, #A)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨hr, hk⟩
  rw [Finset.mem_range] at hr hk
  rw [show (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 7) ↦
      (rkBool7 (indepVec3Bool K v) A, #A) = p),
        term (rkBool7 (indepVec3Bool K v) A, #A)) =
      #(Finset.univ.filter fun A : Finset (Fin 7) ↦
        (rkBool7 (indepVec3Bool K v) A, #A) = p) • term p from by
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2],
    show p = (p.1, p.2) from rfl, filter_rkBool7_card_eq_hist7 v p.1 p.2 (by omega) (by omega)]

/-- `ex61Matroid1` and `ex61Matroid2` have the exact same classical Tutte polynomial. -/
theorem ex61Matroid1_tuttePoly_eq : ex61Matroid1.tuttePoly = ex61Matroid2.tuttePoly := by
  rw [ex61Matroid1_def, ex61Matroid2_def,
    vectorMatroid_tuttePoly_eq_hist7 ex61Vec1 ex61_rk_univ1,
    vectorMatroid_tuttePoly_eq_hist7 ex61Vec2 ex61_rk_univ2, ex61_hist_eq]

/-- **Example 6.1**: for every `d : ℕ` (including `1 ≤ d ≤ 7`) and every `f : Space (Fin 7) d`,
`weightedTutteInv f ex61Matroid1 = weightedTutteInv f ex61Matroid2`. -/
theorem ex61_weightedTutteInv_eq (d : ℕ) (f : Space (Fin 7) d) :
    weightedTutteInv f ex61Matroid1 = weightedTutteInv f ex61Matroid2 :=
  tuttePoly_eq_implies_weightedTutteInv_eq f ex61Matroid1 ex61Matroid2 ex61Matroid1_tuttePoly_eq

/-- General label-alphabet version of Example 6.1: for any finite label set `Ω`, any `d : ℕ`, and
any `f : Space Ω d`, `weightedTutteInv f ex61Matroid1 = weightedTutteInv f ex61Matroid2`. -/
theorem ex61_weightedTutteInv_eq_of_fintype {Ω : Type*} [Fintype Ω] (d : ℕ) (f : Space Ω d) :
    weightedTutteInv f ex61Matroid1 = weightedTutteInv f ex61Matroid2 :=
  tuttePoly_eq_implies_weightedTutteInv_eq f ex61Matroid1 ex61Matroid2 ex61Matroid1_tuttePoly_eq

end Example61

/-! ### Example 6.2 and Figure `Fig:NonIsoGraph` -/

section Example62

private def ex62Edges1 : Fin 10 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4) | 4 => (4, 0)
  | 5 => (0, 5) | 6 => (1, 5) | 7 => (2, 5) | 8 => (3, 5) | 9 => (4, 5)

private def ex62Edges2 : Fin 10 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4) | 4 => (4, 0)
  | 5 => (0, 5) | 6 => (4, 5) | 7 => (0, 3) | 8 => (2, 5) | 9 => (3, 5)

private def mkEx62Graph (edges : Fin 10 → Fin 6 × Fin 6) : Graph (Fin 6) (Fin 10) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (edges e).1 ∧ y = (edges e).2) ∨ (x = (edges e).2 ∧ y = (edges e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink {e _ _ _ _} h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(edges e).1, (edges e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ x _ _ := Set.mem_univ x

/-- First 6-vertex, 10-edge graph $G_1$ ($W_5$) from Figure `Fig:NonIsoGraph`. -/
def ex62Graph1 : Graph (Fin 6) (Fin 10) := mkEx62Graph ex62Edges1

/-- Vertex set of `ex62Graph1`. -/
@[simp] theorem vertexSet_ex62Graph1 : V(ex62Graph1) = Set.univ := by rfl

/-- Edge set of `ex62Graph1`. -/
@[simp] theorem edgeSet_ex62Graph1 : E(ex62Graph1) = Set.univ := by rfl

/-- Incidence characterization of `ex62Graph1`. -/
theorem ex62Graph1_isLink (e : Fin 10) (x y : Fin 6) :
    ex62Graph1.IsLink e x y ↔
      match e with
      | 0 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      | 1 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      | 2 => (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      | 3 => (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
      | 4 => (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4)
      | 5 => (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)
      | 6 => (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1)
      | 7 => (x = 2 ∧ y = 5) ∨ (x = 5 ∧ y = 2)
      | 8 => (x = 3 ∧ y = 5) ∨ (x = 5 ∧ y = 3)
      | 9 => (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4) := by
  fin_cases e <;> rfl

/-- Second 6-vertex, 10-edge graph $G_2$ from Figure `Fig:NonIsoGraph`. -/
def ex62Graph2 : Graph (Fin 6) (Fin 10) := mkEx62Graph ex62Edges2

/-- Vertex set of `ex62Graph2`. -/
@[simp] theorem vertexSet_ex62Graph2 : V(ex62Graph2) = Set.univ := by rfl

/-- Edge set of `ex62Graph2`. -/
@[simp] theorem edgeSet_ex62Graph2 : E(ex62Graph2) = Set.univ := by rfl

/-- Incidence characterization of `ex62Graph2`. -/
theorem ex62Graph2_isLink (e : Fin 10) (x y : Fin 6) :
    ex62Graph2.IsLink e x y ↔
      match e with
      | 0 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      | 1 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      | 2 => (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      | 3 => (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
      | 4 => (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4)
      | 5 => (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)
      | 6 => (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)
      | 7 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
      | 8 => (x = 2 ∧ y = 5) ∨ (x = 5 ∧ y = 2)
      | 9 => (x = 3 ∧ y = 5) ∨ (x = 5 ∧ y = 3) := by
  fin_cases e <;> rfl

/-- `ex62Graph1` and `ex62Graph2` are not isomorphic: vertex `5` in `ex62Graph1` is adjacent to
all five other vertices, whereas every vertex in `ex62Graph2` has at least one non-adjacent
distinct vertex. -/
theorem ex62Graph1_not_iso_ex62Graph2 : ¬ Nonempty (ex62Graph1.Iso ex62Graph2) := by
  rintro ⟨φ⟩
  have hG1 : ∀ x : Fin 6, x ≠ 5 → ∃ e : Fin 10, ex62Graph1.IsLink e 5 x := fun x hx ↦ by
    fin_cases x
    exacts [⟨5, by simp [ex62Graph1_isLink]⟩, ⟨6, by simp [ex62Graph1_isLink]⟩,
      ⟨7, by simp [ex62Graph1_isLink]⟩, ⟨8, by simp [ex62Graph1_isLink]⟩,
      ⟨9, by simp [ex62Graph1_isLink]⟩, absurd rfl hx]
  have hG2 : ∀ y : Fin 6, ∃ z : Fin 6, z ≠ y ∧ ∀ e : Fin 10, ¬ ex62Graph2.IsLink e y z := by
    intro y
    fin_cases y
    · exact ⟨2, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
    · exact ⟨3, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
    · exact ⟨0, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
    · exact ⟨1, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
    · exact ⟨1, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
    · exact ⟨1, by decide, fun e h ↦ by fin_cases e <;> simp [ex62Graph2_isLink] at h⟩
  let y : ↥V(ex62Graph2) := φ.vertexEquiv ⟨5, Set.mem_univ 5⟩
  obtain ⟨z, hzy, hno⟩ := hG2 y.1
  let x : ↥V(ex62Graph1) := φ.vertexEquiv.symm ⟨z, Set.mem_univ z⟩
  have hx5 : x.1 ≠ 5 := fun hx ↦ hzy <| by
    have hz_eq := congrArg φ.vertexEquiv (Subtype.ext hx : x = ⟨5, Set.mem_univ 5⟩)
    simp only [x, Equiv.apply_symm_apply] at hz_eq; exact congrArg Subtype.val hz_eq
  obtain ⟨e, he⟩ := hG1 x.1 hx5
  have hlink := φ.map_isLink he
  have hz_eq : (φ.vertexEquiv ⟨x.1, he.right_mem⟩).1 = z := by
    change (φ.vertexEquiv x).1 = z; simp [x]
  rw [show (φ.vertexEquiv ⟨5, he.left_mem⟩).1 = y.1 from rfl, hz_eq] at hlink
  exact hno _ hlink

private structure Rep6 where
  r0 : Fin 6
  r1 : Fin 6
  r2 : Fin 6
  r3 : Fin 6
  r4 : Fin 6
  r5 : Fin 6
  deriving DecidableEq

private def Rep6.init : Rep6 := ⟨0, 1, 2, 3, 4, 5⟩

private def Rep6.get (r : Rep6) : Fin 6 → Fin 6
  | 0 => r.r0 | 1 => r.r1 | 2 => r.r2 | 3 => r.r3 | 4 => r.r4 | 5 => r.r5

private def Rep6.merge (r : Rep6) (u v : Fin 6) : Rep6 :=
  let fu := r.get u
  let fv := r.get v
  ⟨if r.r0 == fv then fu else r.r0, if r.r1 == fv then fu else r.r1,
   if r.r2 == fv then fu else r.r2, if r.r3 == fv then fu else r.r3,
   if r.r4 == fv then fu else r.r4, if r.r5 == fv then fu else r.r5⟩

private def Rep6.distinctCount (r : Rep6) : ℕ :=
  1 + (if r.r1 != r.r0 then 1 else 0) +
  (if r.r2 != r.r0 && r.r2 != r.r1 then 1 else 0) +
  (if r.r3 != r.r0 && r.r3 != r.r1 && r.r3 != r.r2 then 1 else 0) +
  (if r.r4 != r.r0 && r.r4 != r.r1 && r.r4 != r.r2 && r.r4 != r.r3 then 1 else 0) +
  (if r.r5 != r.r0 && r.r5 != r.r1 && r.r5 != r.r2 && r.r5 != r.r3 && r.r5 != r.r4 then 1 else 0)

private lemma Rep6.distinctCount_le_six (r : Rep6) : r.distinctCount ≤ 6 := by
  dsimp [Rep6.distinctCount]; repeat' split_ifs <;> omega

private lemma card_insert_bool {γ : Type*} [DecidableEq γ] (x : γ) (s : Finset γ) (b : Bool)
    (hb : b = true ↔ x ∉ s) : #(insert x s) = #s + (if b then 1 else 0) := by
  rw [Finset.card_insert_eq_ite]
  by_cases hmem : x ∈ s
  · simp [hmem, Bool.eq_false_iff.mpr fun h ↦ absurd hmem (hb.mp h)]
  · simp [hmem, hb.mpr hmem]

private lemma Rep6.distinctCount_eq_card_image (r : Rep6) :
    r.distinctCount = (Finset.univ.image r.get).card := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {5, 4, 3, 2, 1, 0} := by
    ext i; fin_cases i <;> decide
  rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton]
  simp only [Rep6.get]
  have h1 : #(insert r.r1 ({r.r0} : Finset (Fin 6))) = 1 + (if r.r1 != r.r0 then 1 else 0) := by
    rw [← Finset.card_singleton r.r0]
    exact card_insert_bool r.r1 {r.r0} _ (by simp [bne_iff_ne])
  have h2 := card_insert_bool r.r2 ({r.r1, r.r0} : Finset (Fin 6))
    (r.r2 != r.r0 && r.r2 != r.r1) (by simp [bne_iff_ne, not_or, and_comm])
  have h3 := card_insert_bool r.r3 ({r.r2, r.r1, r.r0} : Finset (Fin 6))
    (r.r3 != r.r0 && r.r3 != r.r1 && r.r3 != r.r2) (by simp [bne_iff_ne, not_or]; tauto)
  have h4 := card_insert_bool r.r4 ({r.r3, r.r2, r.r1, r.r0} : Finset (Fin 6))
    (r.r4 != r.r0 && r.r4 != r.r1 && r.r4 != r.r2 && r.r4 != r.r3)
    (by simp [bne_iff_ne, not_or]; tauto)
  have h5 := card_insert_bool r.r5 ({r.r4, r.r3, r.r2, r.r1, r.r0} : Finset (Fin 6))
    (r.r5 != r.r0 && r.r5 != r.r1 && r.r5 != r.r2 && r.r5 != r.r3 && r.r5 != r.r4)
    (by simp [bne_iff_ne, not_or]; tauto)
  change r.distinctCount = #(insert r.r5 ({r.r4, r.r3, r.r2, r.r1, r.r0} : Finset (Fin 6)))
  rw [h5, h4, h3, h2, h1, Rep6.distinctCount]

private lemma Rep6.get_merge (r : Rep6) (u v x : Fin 6) :
    (r.merge u v).get x = if r.get x = r.get v then r.get u else r.get x := by
  have hbeq : ∀ a b : Fin 6, (if (a == b) then r.get u else a) =
      if a = b then r.get u else a := fun a b ↦ by
    by_cases h : a = b <;> simp [h]
  fin_cases x <;> exact hbeq _ _

private def compRepAux (edges : Fin 10 → Fin 6 × Fin 6) (mask : ℕ) : ℕ → Rep6 → Rep6
  | 0, r => r
  | k + 1, r =>
    let r' := compRepAux edges mask k r
    if hk : k < 10 then
      if mask.testBit k then let uv := edges ⟨k, hk⟩; r'.merge uv.1 uv.2 else r'
    else r'

private def compRep (edges : Fin 10 → Fin 6 × Fin 6) (mask : ℕ) : Rep6 :=
  compRepAux edges mask 10 Rep6.init

private lemma compRepAux_spec (edges : Fin 10 → Fin 6 × Fin 6) (G : Graph (Fin 6) (Fin 10))
    (hV : V(G) = Set.univ)
    (hL : ∀ e x y, G.IsLink e x y ↔
      (x = (edges e).1 ∧ y = (edges e).2) ∨ (x = (edges e).2 ∧ y = (edges e).1))
    (m : Fin 1024) :
    ∀ k ≤ 10,
      let H := G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))
      (∀ x : Fin 6, H.Reachable x ((compRepAux edges m.1 k Rep6.init).get x)) ∧
        (∀ e : Fin 10, e.1 < k → m.1.testBit e.1 = true →
          (compRepAux edges m.1 k Rep6.init).get (edges e).1 =
            (compRepAux edges m.1 k Rep6.init).get (edges e).2) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun x ↦ ?_, fun _ hlt _ ↦ absurd hlt (Nat.not_lt_zero _)⟩
    have hxV : x ∈ V(G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))) := by
      simp [hV]
    have hinit : Rep6.init.get x = x := by fin_cases x <;> rfl
    rw [compRepAux, hinit]; exact Graph.Reachable.refl hxV
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨ihReach, ihLink⟩
    have hk10 : k < 10 := hk
    set r' := compRepAux edges m.1 k Rep6.init
    rw [show compRepAux edges m.1 (k + 1) Rep6.init =
      if m.1.testBit k then r'.merge (edges ⟨k, hk10⟩).1 (edges ⟨k, hk10⟩).2 else r'
      from by simp [compRepAux, hk10, r']]
    by_cases hbit : m.1.testBit k = true
    · simp only [hbit, ↓reduceIte]
      set u := (edges ⟨k, hk10⟩).1
      set v := (edges ⟨k, hk10⟩).2
      have huv : (G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))).IsLink
          ⟨k, hk10⟩ u v :=
        ⟨by simp [maskToFinset, hbit], (hL ⟨k, hk10⟩ u v).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      refine ⟨fun x ↦ ?_, fun e hek hebit ↦ ?_⟩
      · rw [Rep6.get_merge]
        split_ifs with hfx
        · exact ((ihReach x).trans (hfx ▸ (ihReach v).symm)).trans
            (huv.symm.reachable.trans (ihReach u))
        · exact ihReach x
      · rw [Rep6.get_merge, Rep6.get_merge]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hek with hlt | heq
        · rw [ihLink e hlt hebit]
        · have he_eq : e = ⟨k, hk10⟩ := Fin.ext heq; subst he_eq
          dsimp only [u, v]; split_ifs <;> simp_all
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ihReach, fun e hek hebit ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hek with hlt | heq
      · exact ihLink e hlt hebit
      · exact absurd (heq ▸ hebit) hbit

private lemma walk_rep_eq (edges : Fin 10 → Fin 6 × Fin 6) (G : Graph (Fin 6) (Fin 10))
    (hL : ∀ e x y, G.IsLink e x y ↔
      (x = (edges e).1 ∧ y = (edges e).2) ∨ (x = (edges e).2 ∧ y = (edges e).1))
    (m : Fin 1024)
    (hLink : ∀ e : Fin 10, e.1 < 10 → m.1.testBit e.1 = true →
      (compRep edges m.1).get (edges e).1 = (compRep edges m.1).get (edges e).2)
    {x y : Fin 6}
    (w : (G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))).Walk x y) :
    (compRep edges m.1).get x = (compRep edges m.1).get y := by
  induction w with
  | nil => rfl
  | @cons a b _ e he _ ih =>
    have he_bit : m.1.testBit e.1 = true := by
      have hmem : e ∈ maskToFinset 10 m := by simpa using he.1
      simpa [maskToFinset] using hmem
    have he_eq := hLink e e.isLt he_bit
    rcases (hL e a b).mp he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he_eq.trans ih
    · exact he_eq.symm.trans ih

private lemma componentCount_restrict_eq_distinctCount
    (edges : Fin 10 → Fin 6 × Fin 6) (G : Graph (Fin 6) (Fin 10))
    (hV : V(G) = Set.univ)
    (hL : ∀ e x y, G.IsLink e x y ↔
      (x = (edges e).1 ∧ y = (edges e).2) ∨ (x = (edges e).2 ∧ y = (edges e).1))
    (m : Fin 1024) :
    (G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))).componentCount =
      (compRep edges m.1).distinctCount := by
  let H := G.restrict ((maskToFinset 10 m : Finset (Fin 10)) : Set (Fin 10))
  rcases compRepAux_spec edges G hV hL m 10 le_rfl with ⟨hReach, hLink⟩
  change H.componentCount = (compRep edges m.1).distinctCount
  have hrep_walk : ∀ {x y : Fin 6}, H.Reachable x y →
      (compRep edges m.1).get x = (compRep edges m.1).get y := fun hr ↦ by
    obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; exact walk_rep_eq edges G hL m hLink w
  have hiff : ∀ x y : Fin 6, H.Reachable x y ↔
      (compRep edges m.1).get x = (compRep edges m.1).get y := fun x y ↦
    ⟨hrep_walk, fun hxy ↦ (hReach x).trans (hxy ▸ (hReach y).symm)⟩
  let S := Finset.univ.image (compRep edges m.1).get
  let f : H.toSimpleGraph.ConnectedComponent → ↥S :=
    SimpleGraph.ConnectedComponent.lift
      (fun x : V(H) ↦
        ⟨(compRep edges m.1).get x.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      (fun x y p _ ↦ Subtype.ext (hrep_walk (Graph.toSimpleGraph_reachable_iff.mp p.reachable)))
  have hbij : Function.Bijective f := by
    refine ⟨SimpleGraph.ConnectedComponent.ind₂ (β := fun c d ↦ f c = f d → c = d)
      (fun x y h ↦ ?_), fun z ↦ ?_⟩
    · exact Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((hiff x.1 y.1).mpr (congrArg Subtype.val h))
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.2
      exact ⟨H.toSimpleGraph.connectedComponentMk ⟨x, by simp [H, hV]⟩, Subtype.ext hx⟩
  rw [Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe, Rep6.distinctCount_eq_card_image]

private structure Coeff7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  deriving DecidableEq

private def Coeff7.zero : Coeff7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

private def Coeff7.add (p : Coeff7) (k : ℕ) (v : ℤ) : Coeff7 :=
  match k with
  | 0 => { p with c0 := p.c0 + v } | 1 => { p with c1 := p.c1 + v }
  | 2 => { p with c2 := p.c2 + v } | 3 => { p with c3 := p.c3 + v }
  | 4 => { p with c4 := p.c4 + v } | 5 => { p with c5 := p.c5 + v }
  | 6 => { p with c6 := p.c6 + v } | _ => p

private def Coeff7.addCoeff (p q : Coeff7) : Coeff7 :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3,
   p.c4 + q.c4, p.c5 + q.c5, p.c6 + q.c6⟩

private noncomputable def Coeff7.toPoly (p : Coeff7) : Polynomial ℤ :=
  Polynomial.C p.c0 + Polynomial.C p.c1 * Polynomial.X + Polynomial.C p.c2 * Polynomial.X ^ 2 +
    Polynomial.C p.c3 * Polynomial.X ^ 3 + Polynomial.C p.c4 * Polynomial.X ^ 4 +
    Polynomial.C p.c5 * Polynomial.X ^ 5 + Polynomial.C p.c6 * Polynomial.X ^ 6

private lemma Coeff7.toPoly_zero : Coeff7.zero.toPoly = 0 := by simp [Coeff7.zero, Coeff7.toPoly]

private lemma Coeff7.toPoly_add (p : Coeff7) {k : ℕ} (hk : k ≤ 6) (v : ℤ) :
    (p.add k v).toPoly = p.toPoly + Polynomial.C v * Polynomial.X ^ k := by
  interval_cases k <;> simp [Coeff7.add, Coeff7.toPoly] <;> ring

private lemma Coeff7.toPoly_addCoeff (p q : Coeff7) :
    (p.addCoeff q).toPoly = p.toPoly + q.toPoly := by
  simp [Coeff7.addCoeff, Coeff7.toPoly]; ring

private def popcount10 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
  (if m.testBit 8 then 1 else 0) + (if m.testBit 9 then 1 else 0)

private lemma popcount10_eq_card (m : Fin 1024) : popcount10 m.1 = #(maskToFinset 10 m) := by
  rw [card_maskToFinset, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [popcount10]; omega

private def sign10 (c : ℕ) : ℤ := if c % 2 == 0 then 1 else -1

private lemma sign10_eq (c : ℕ) : sign10 c = (-1 : ℤ) ^ c := by
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · simp [sign10, pow_mul]
  · simp [sign10, pow_add, pow_mul]

private def choose10_4 : ℕ → ℤ
  | 0 => 210 | 1 => 126 | 2 => 70 | 3 => 35 | 4 => 15 | 5 => 5 | 6 => 1 | _ => 0

private lemma choose10_4_eq {c : ℕ} (hc : c ≤ 10) :
    choose10_4 c = (((10 - c).choose 4 : ℕ) : ℤ) := by
  interval_cases c <;> decide

private def graphPolysPow (edges : Fin 10 → Fin 6 × Fin 6) : ℕ → ℕ → Coeff7 × Coeff7
  | 0, start =>
    let k := (compRep edges start).distinctCount
    let c := popcount10 start
    let sgn := sign10 c
    (Coeff7.zero.add k sgn, Coeff7.zero.add k (choose10_4 c * sgn))
  | d + 1, start =>
    let a := graphPolysPow edges d start
    let b := graphPolysPow edges d (start + 2 ^ d)
    (a.1.addCoeff b.1, a.2.addCoeff b.2)

private def graphPolys (edges : Fin 10 → Fin 6 × Fin 6) : Coeff7 × Coeff7 :=
  graphPolysPow edges 10 0

private lemma graphPolysPow_toPoly_fst (edges : Fin 10 → Fin 6 × Fin 6) :
    ∀ d start,
      (graphPolysPow edges d start).1.toPoly = ∑ i ∈ Finset.range (2 ^ d),
        Polynomial.C (sign10 (popcount10 (start + i))) *
          Polynomial.X ^ (compRep edges (start + i)).distinctCount
  | 0, start => by
    simp [graphPolysPow, Coeff7.toPoly_add _ (Rep6.distinctCount_le_six _), Coeff7.toPoly_zero]
  | d + 1, start => by
    rw [graphPolysPow, Coeff7.toPoly_addCoeff, graphPolysPow_toPoly_fst edges d,
      graphPolysPow_toPoly_fst edges d, pow_succ', two_mul, Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc]

private lemma graphPolysPow_toPoly_snd (edges : Fin 10 → Fin 6 × Fin 6) :
    ∀ d start,
      (graphPolysPow edges d start).2.toPoly = ∑ i ∈ Finset.range (2 ^ d),
        Polynomial.C (choose10_4 (popcount10 (start + i)) * sign10 (popcount10 (start + i))) *
          Polynomial.X ^ (compRep edges (start + i)).distinctCount
  | 0, start => by
    simp [graphPolysPow, Coeff7.toPoly_add _ (Rep6.distinctCount_le_six _), Coeff7.toPoly_zero]
  | d + 1, start => by
    rw [graphPolysPow, Coeff7.toPoly_addCoeff, graphPolysPow_toPoly_snd edges d,
      graphPolysPow_toPoly_snd edges d, pow_succ', two_mul, Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc]

private lemma sum_fin1024_eq_range (f : ℕ → Polynomial ℤ) :
    (∑ m : Fin 1024, f m.1) = ∑ i ∈ Finset.range 1024, f i :=
  Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ by simp)

private lemma graphPolys_eq (edges : Fin 10 → Fin 6 × Fin 6)
    (G : Graph (Fin 6) (Fin 10)) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hL : ∀ e x y, G.IsLink e x y ↔
      (x = (edges e).1 ∧ y = (edges e).2) ∨ (x = (edges e).2 ∧ y = (edges e).1)) :
    G.chromaticPolynomial = (graphPolys edges).1.toPoly ∧
      G.deletionChromaticSum 4 = (graphPolys edges).2.toPoly := by
  classical
  let _ : Fintype {A : Set (Fin 10) // A ⊆ E(G)} := Fintype.ofFinite _
  let eqv : Fin 1024 ≃ {A : Set (Fin 10) // A ⊆ E(G)} :=
    (finPowEquiv 10).trans
      { toFun S := ⟨(S : Set (Fin 10)), hE.symm ▸ Set.subset_univ _⟩
        invFun A := A.1.toFinset
        left_inv S := by ext x; simp
        right_inv A := Subtype.ext (Set.coe_toFinset A.1) }
  have hncardE : E(G).ncard = 10 := by rw [hE, Set.ncard_univ, Nat.card_fin]
  have hle10 : ∀ m : Fin 1024, popcount10 m.1 ≤ 10 := fun m ↦ by
    rw [popcount10_eq_card m]; exact (Finset.card_le_univ _).trans_eq (by simp)
  constructor
  · rw [G.chromaticPolynomial_def, finsum_eq_sum_of_fintype, ← Fintype.sum_equiv eqv
      (fun m ↦ Polynomial.C (sign10 (popcount10 m.1)) *
        Polynomial.X ^ (compRep edges m.1).distinctCount) _ fun m ↦ by
        dsimp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, finPowEquiv]
        rw [sign10_eq, popcount10_eq_card m, ← Set.ncard_coe_finset,
          componentCount_restrict_eq_distinctCount edges G hV hL m]
        simp only [map_pow, map_neg, map_one]]
    rw [graphPolys, graphPolysPow_toPoly_fst]
    simp_rw [zero_add]
    exact sum_fin1024_eq_range fun i ↦
      Polynomial.C (sign10 (popcount10 i)) * Polynomial.X ^ (compRep edges i).distinctCount
  · rw [G.deletionChromaticSum_eq_finsum_choose, finsum_eq_sum_of_fintype, ← Fintype.sum_equiv eqv
      (fun m ↦ Polynomial.C (choose10_4 (popcount10 m.1) * sign10 (popcount10 m.1)) *
        Polynomial.X ^ (compRep edges m.1).distinctCount) _ fun m ↦ by
        dsimp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, finPowEquiv]
        rw [choose10_4_eq (hle10 m), sign10_eq, popcount10_eq_card m, ← Set.ncard_coe_finset,
          hncardE, componentCount_restrict_eq_distinctCount edges G hV hL m]
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one]]
    rw [graphPolys, graphPolysPow_toPoly_snd]
    simp_rw [zero_add]
    exact sum_fin1024_eq_range fun i ↦
      Polynomial.C (choose10_4 (popcount10 i) * sign10 (popcount10 i)) *
        Polynomial.X ^ (compRep edges i).distinctCount

private lemma ex62Graph1_polys :
    graphPolys ex62Edges1 =
      (⟨0, -30, 79, -80, 40, -10, 1⟩, ⟨0, -435, 1960, -3450, 2975, -1260, 210⟩) := by
  decide

private lemma ex62Graph2_polys :
    graphPolys ex62Edges2 =
      (⟨0, -30, 79, -80, 40, -10, 1⟩, ⟨0, -416, 1925, -3434, 2975, -1260, 210⟩) := by
  decide

/-- Classical chromatic polynomial of `ex62Graph1` ($W_5$):
$\chi(G_1; \lambda) = \lambda^6 - 10\lambda^5 + 40\lambda^4 - 80\lambda^3 + 79\lambda^2
- 30\lambda$. -/
theorem ex62Graph1_chromaticPoly :
    ex62Graph1.chromaticPolynomial =
      Polynomial.X ^ 6 - 10 * Polynomial.X ^ 5 + 40 * Polynomial.X ^ 4 -
        80 * Polynomial.X ^ 3 + 79 * Polynomial.X ^ 2 - 30 * Polynomial.X := by
  have h := (graphPolys_eq ex62Edges1 ex62Graph1 vertexSet_ex62Graph1 edgeSet_ex62Graph1
    (fun _ _ _ ↦ Iff.rfl)).1
  rw [ex62Graph1_polys] at h; rw [h]; simp [Coeff7.toPoly]; ring

/-- Classical chromatic polynomial of `ex62Graph2`:
$\chi(G_2; \lambda) = \lambda^6 - 10\lambda^5 + 40\lambda^4 - 80\lambda^3 + 79\lambda^2
- 30\lambda$. -/
theorem ex62Graph2_chromaticPoly :
    ex62Graph2.chromaticPolynomial =
      Polynomial.X ^ 6 - 10 * Polynomial.X ^ 5 + 40 * Polynomial.X ^ 4 -
        80 * Polynomial.X ^ 3 + 79 * Polynomial.X ^ 2 - 30 * Polynomial.X := by
  have h := (graphPolys_eq ex62Edges2 ex62Graph2 vertexSet_ex62Graph2 edgeSet_ex62Graph2
    (fun _ _ _ ↦ Iff.rfl)).1
  rw [ex62Graph2_polys] at h; rw [h]; simp [Coeff7.toPoly]; ring

/-- `ex62Graph1` and `ex62Graph2` share the exact same classical chromatic polynomial. -/
theorem ex62Graph1_chromaticPoly_eq : ex62Graph1.chromaticPolynomial =
    ex62Graph2.chromaticPolynomial :=
  ex62Graph1_chromaticPoly.trans ex62Graph2_chromaticPoly.symm

private def ex62Label1 : ↥E(ex62Graph1) ≃ Fin 10 where
  toFun e := e.1
  invFun i := ⟨i, Set.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ex62Label2 : ↥E(ex62Graph2) ≃ Fin 10 where
  toFun e := e.1
  invFun i := ⟨i, Set.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact `d = 4` weighted chromatic invariant of `ex62Graph1`:
$\widehat{\chi}_f(G_1; \lambda) = 10! \cdot (210\lambda^6 - 1260\lambda^5 + 2975\lambda^4
- 3450\lambda^3 + 1960\lambda^2 - 435\lambda)$. -/
theorem ex62Graph1_weightedChromaticInv_four :
    weightedChromaticInv (constSlice (Fin 10) 4) ex62Graph1 =
      ((Nat.factorial 10 : ℝ) •
        (210 * Polynomial.X ^ 6 - 1260 * Polynomial.X ^ 5 + 2975 * Polynomial.X ^ 4 -
          3450 * Polynomial.X ^ 3 + 1960 * Polynomial.X ^ 2 - 435 * Polynomial.X)) := by
  have h1 := weightedChromaticInv_of_isPermInvariant (isPermInvariant_constSlice (Fin 10) 4)
    ex62Graph1 ex62Label1
  have hdel := (graphPolys_eq ex62Edges1 ex62Graph1 vertexSet_ex62Graph1 edgeSet_ex62Graph1
    (fun _ _ _ ↦ Iff.rfl)).2
  rw [ex62Graph1_polys] at hdel
  rw [Fintype.card_fin, weightedChromaticPoly_constSlice, hdel] at h1
  rw [h1]; congr 1; simp [Coeff7.toPoly]; ring

/-- Exact `d = 4` weighted chromatic invariant of `ex62Graph2`:
$\widehat{\chi}_f(G_2; \lambda) = 10! \cdot (210\lambda^6 - 1260\lambda^5 + 2975\lambda^4
- 3434\lambda^3 + 1925\lambda^2 - 416\lambda)$. -/
theorem ex62Graph2_weightedChromaticInv_four :
    weightedChromaticInv (constSlice (Fin 10) 4) ex62Graph2 =
      ((Nat.factorial 10 : ℝ) •
        (210 * Polynomial.X ^ 6 - 1260 * Polynomial.X ^ 5 + 2975 * Polynomial.X ^ 4 -
          3434 * Polynomial.X ^ 3 + 1925 * Polynomial.X ^ 2 - 416 * Polynomial.X)) := by
  have h2 := weightedChromaticInv_of_isPermInvariant (isPermInvariant_constSlice (Fin 10) 4)
    ex62Graph2 ex62Label2
  have hdel := (graphPolys_eq ex62Edges2 ex62Graph2 vertexSet_ex62Graph2 edgeSet_ex62Graph2
    (fun _ _ _ ↦ Iff.rfl)).2
  rw [ex62Graph2_polys] at hdel
  rw [Fintype.card_fin, weightedChromaticPoly_constSlice, hdel] at h2
  rw [h2]; congr 1; simp [Coeff7.toPoly]; ring

/-- **Example 6.2**: the `d = 4` weighted chromatic invariants of `ex62Graph1` and `ex62Graph2`
are distinct, even though their classical chromatic polynomials coincide. -/
theorem ex62_weightedChromaticInv_ne :
    weightedChromaticInv (constSlice (Fin 10) 4) ex62Graph1 ≠
      weightedChromaticInv (constSlice (Fin 10) 4) ex62Graph2 := by
  intro heq
  rw [ex62Graph1_weightedChromaticInv_four, ex62Graph2_weightedChromaticInv_four] at heq
  have heval := congrArg (Polynomial.eval (2 : ℝ)) heq
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat] at heval
  norm_num [Nat.factorial_ne_zero] at heval

end Example62

end Papers.arxiv_2203_14366
