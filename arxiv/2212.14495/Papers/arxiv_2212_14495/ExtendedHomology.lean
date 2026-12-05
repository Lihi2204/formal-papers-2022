module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.ExtendedSuper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Extended Superalgebra Homology (`wt = -2, -3`), 5-Class Separation, and Table 3 Refutations

Computes the exact weighted Chevalley–Eilenberg homology of the 20-dimensional extended
superalgebra `extendedSuper c hc` (`engel-like-w3.tex`, Section 4) in weights `-2` and `-3`:
1. Normalizes generic Type 4 (`c244 ≠ 0`) and Type 2 to the 1-parameter family `type4Struct α 0 1`
   (`type4_iso_zero_one`).
2. Computes exact weight `-2` `KerD`/`Bett` across all six Engel-like families, proves the 5-class
   separation (`extended_wtNeg2_five_classes`), and refutes Table 3's printed `m = 4, 5, 6` entries
   (`table3_wt2_printed_false`).
3. Proves symbolic weight `-3` homology (`KerD = [6, 22, 31, 23, 7, 1, 0]`,
   `Bett = [0, 0, 2, 2, 0, 0, 0]`) for generic Type 4 & Type 2 (`(2 : K) ≠ 0`, `(3 : K) ≠ 0`),
   refuting Table 3's printed weight `-3` rows (`table3_wt3_type{2,4}_printed_false`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

open Matrix

/-! ### One-Parameter Reduction of Type 4 -/

section Type4Reduction
variable {K : Type*} [Field K]
private lemma mulVec_stdVec (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    M.mulVec (stdVec j) = fun i ↦ M i j := by
  ext i; simp [Matrix.mulVec, dotProduct, stdVec_apply]
private def type4ZeroOneMat (c234 c244 : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![1, -c234 / c244, 0, 0], ![0, 1 / c244, 0, 0],
    ![0, 0, 1 / c244, 0], ![0, 0, 0, 1 / c244]]
private lemma type4ZeroOneMat_det (c234 c244 : K) (hc244 : c244 ≠ 0) :
    (type4ZeroOneMat c234 c244).det = 1 / c244 ^ 3 := by
  rw [Matrix.det_fin_four, type4ZeroOneMat]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; field_simp [hc244]; ring
private lemma type4ZeroOneMat_brackets (c231 c234 c244 : K) (hc244 : c244 ≠ 0)
    (i j : Fin 4) (hij : i < j) :
    (type4Struct c231 c234 c244).bracket ((type4ZeroOneMat c234 c244).mulVec (stdVec i))
        ((type4ZeroOneMat c234 c244).mulVec (stdVec j)) =
      (type4ZeroOneMat c234 c244).mulVec
        ((type4Struct (c231 / c244 ^ 2) 0 1).basisBracket i j) := by
  have hcol : ∀ k : Fin 4, (type4ZeroOneMat c234 c244).mulVec (stdVec k) =
      fun r ↦ type4ZeroOneMat c234 c244 r k := mulVec_stdVec _
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (rw [hcol, hcol, ← StructConst4.bracket_stdVec]; ext r; fin_cases r <;>
      simp [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        type4ZeroOneMat, stdVec_apply] <;> field_simp)
  ring

/-- One-parameter reduction of Type 4: shifting `y₂ ↦ y₂ - (c234 / c244) y₁` and rescaling
normalizes any `Type4Lie c231 c234 c244` with `c244 ≠ 0` to `Type4Lie (c231 / c244 ^ 2) 0 1`. -/
noncomputable def type4_iso_zero_one (c231 c234 c244 : K) (hc244 : c244 ≠ 0) :
    Type4Lie c231 c234 c244 ≃ₗ⁅K⁆ Type4Lie (c231 / c244 ^ 2) 0 1 :=
  (Lie4.equivOfMatrix (type4_isJacobi (c231 / c244 ^ 2) 0 1) (type4_isJacobi c231 c234 c244)
    (type4ZeroOneMat c234 c244)
    (by rw [type4ZeroOneMat_det c234 c244 hc244, isUnit_iff_ne_zero]
        exact div_ne_zero one_ne_zero (pow_ne_zero 3 hc244))
    (type4ZeroOneMat_brackets c231 c234 c244 hc244)).symm

/-- Cycle dimensions of generic Type 4 reduce to the 1-parameter family `type4Struct α 0 1`. -/
theorem extendedSuper_type4_kerDim_eq_zero_one (c231 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc244 : c244 ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim (extendedSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)) m w =
    kerDim (extendedSuper (type4Struct (c231 / c244 ^ 2) 0 1)
      (type4_isJacobi (c231 / c244 ^ 2) 0 1)) m w :=
  extendedSuper_kerDim_eq (type4_iso_zero_one c231 c234 c244 hc244) h2 m w

/-- Betti numbers of generic Type 4 reduce to the 1-parameter family `type4Struct α 0 1`. -/
theorem extendedSuper_type4_betti_eq_zero_one (c231 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc244 : c244 ≠ 0) (m : ℕ) (w : ℤ) :
    betti (extendedSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)) m w =
    betti (extendedSuper (type4Struct (c231 / c244 ^ 2) 0 1)
      (type4_isJacobi (c231 / c244 ^ 2) 0 1)) m w :=
  extendedSuper_betti_eq (type4_iso_zero_one c231 c234 c244 hc244) h2 m w

/-- Cycle dimensions of generic Type 2 reduce to the 1-parameter family `type4Struct α 0 1`. -/
theorem extendedSuper_type2_kerDim_eq_zero_one (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim (extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) m w =
    kerDim (extendedSuper (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) 0 1)
      (type4_isJacobi _ 0 1)) m w := by
  rw [extendedSuper_type2_kerDim_eq_type4 c143 c144 c234 c244 h2 hc144 hA m w,
    extendedSuper_type4_kerDim_eq_zero_one _ _ 1 h2 one_ne_zero m w]; simp only [one_pow, div_one]

/-- Betti numbers of generic Type 2 reduce to the 1-parameter family `type4Struct α 0 1`. -/
theorem extendedSuper_type2_betti_eq_zero_one (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) (m : ℕ) (w : ℤ) :
    betti (extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) m w =
    betti (extendedSuper (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) 0 1)
      (type4_isJacobi _ 0 1)) m w := by
  rw [extendedSuper_type2_betti_eq_type4 c143 c144 c234 c244 h2 hc144 hA m w,
    extendedSuper_type4_betti_eq_zero_one _ _ 1 h2 one_ne_zero m w]; simp only [one_pow, div_one]
end Type4Reduction

/-! ### Computable Polynomial-Matrix Certificate Engine -/

section SparseCertificateEngine
private abbrev ZPoly := List ℤ
private abbrev ZV := List (Nat × ZPoly)
private abbrev Cert := List Nat × List ZV × List Nat × List ZV
private def zpolyEval {K : Type*} [CommRing K] (α : K) : ZPoly → K
  | [] => 0 | a :: p => (a : K) + α * zpolyEval α p
private def zpolyIsZero : ZPoly → Bool
  | [] => true | a :: p => (a == 0) && zpolyIsZero p
private def zpolyTrim : ZPoly → ZPoly
  | [] => [] | a :: p => let q := zpolyTrim p; if q.isEmpty && a == 0 then [] else a :: q
private def zpolyAdd : ZPoly → ZPoly → ZPoly
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: zpolyAdd p q
private def zpolyNeg : ZPoly → ZPoly
  | [] => [] | a :: p => (-a) :: zpolyNeg p
private def zpolyScale (c : ℤ) : ZPoly → ZPoly
  | [] => [] | a :: p => (c * a) :: zpolyScale c p
private def zpolyMul : ZPoly → ZPoly → ZPoly
  | [], _ => [] | a :: p, q => zpolyAdd (zpolyScale a q) (0 :: zpolyMul p q)
private lemma zpolyEval_eq_zero_of_isZero {K : Type*} [CommRing K] (α : K) :
    ∀ {p : ZPoly}, zpolyIsZero p = true → zpolyEval α p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [zpolyIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [zpolyEval, h.1, zpolyEval_eq_zero_of_isZero α h.2]; simp
private lemma zpolyEval_trim {K : Type*} [CommRing K] (α : K) :
    ∀ p : ZPoly, zpolyEval α (zpolyTrim p) = zpolyEval α p
  | [] => rfl
  | a :: p => by
    dsimp [zpolyTrim]; have ih := zpolyEval_trim α p
    cases hq : zpolyTrim p with
    | nil => rw [hq] at ih; by_cases ha : a = 0 <;> simp [ha, beq_false_of_ne, zpolyEval, ← ih]
    | cons b bs => rw [hq] at ih; dsimp [zpolyEval]; rw [← ih]; rfl
private lemma zpolyEval_add {K : Type*} [CommRing K] (α : K) :
    ∀ p q : ZPoly, zpolyEval α (zpolyAdd p q) = zpolyEval α p + zpolyEval α q
  | [], _ => by simp [zpolyAdd, zpolyEval] | _ :: _, [] => by simp [zpolyAdd, zpolyEval]
  | _ :: p, _ :: q => by simp only [zpolyAdd, zpolyEval, zpolyEval_add α p q, Int.cast_add]; ring
private lemma zpolyEval_neg {K : Type*} [CommRing K] (α : K) :
    ∀ p : ZPoly, zpolyEval α (zpolyNeg p) = -zpolyEval α p
  | [] => by simp [zpolyNeg, zpolyEval]
  | _ :: p => by simp only [zpolyNeg, zpolyEval, zpolyEval_neg α p, Int.cast_neg]; ring
private lemma zpolyEval_scale {K : Type*} [CommRing K] (α : K) (c : ℤ) :
    ∀ p : ZPoly, zpolyEval α (zpolyScale c p) = (c : K) * zpolyEval α p
  | [] => by simp [zpolyScale, zpolyEval]
  | _ :: p => by simp only [zpolyScale, zpolyEval, zpolyEval_scale α c p, Int.cast_mul]; ring
private lemma zpolyEval_mul {K : Type*} [CommRing K] (α : K) :
    ∀ p q : ZPoly, zpolyEval α (zpolyMul p q) = zpolyEval α p * zpolyEval α q
  | [], _ => by simp [zpolyMul, zpolyEval]
  | _ :: p, q => by
    simp only [zpolyMul, zpolyEval_add, zpolyEval_scale, zpolyEval, zpolyEval_mul α p q,
      Int.cast_zero, zero_add]; ring
private def assocAdd (r : Nat) (v : ZPoly) : ZV → ZV
  | [] => if zpolyIsZero v then [] else [(r, v)]
  | (r', v') :: rest =>
    if r == r' then (r', zpolyAdd v' v) :: rest else (r', v') :: assocAdd r v rest
private def assocSum (r : Nat) : ZV → ZPoly
  | [] => []
  | (r', v') :: rest => if r == r' then zpolyAdd v' (assocSum r rest) else assocSum r rest
private lemma zpolyEval_assocSum_assocAdd {K : Type*} [CommRing K] (α : K) (r y : Nat) (v : ZPoly) :
    ∀ l : ZV,
      zpolyEval α (assocSum y (assocAdd r v l)) =
        zpolyEval α (assocSum y l) + (if y = r then zpolyEval α v else 0)
  | [] => by
    dsimp [assocAdd]; by_cases hz : zpolyIsZero v = true
    · by_cases hyr : y = r <;>
        simp [hz, hyr, assocSum, zpolyEval, zpolyEval_eq_zero_of_isZero α hz]
    · by_cases hyr : y = r
      · subst hyr; simp [hz, assocSum, zpolyEval_add, zpolyEval]
      · simp [hz, hyr, assocSum, zpolyEval]
  | (r', v') :: rest => by
    dsimp [assocAdd]; by_cases hrr' : r = r'
    · subst hrr'; by_cases hyr : y = r
      · subst hyr; simp only [beq_self_eq_true, ↓reduceIte, assocSum, zpolyEval_add]; ring
      · simp [beq_false_of_ne hyr, hyr, assocSum]
    · simp only [beq_false_of_ne hrr', Bool.false_eq_true, ↓reduceIte, assocSum]
      by_cases hyr' : y = r'
      · subst hyr'; simp [zpolyEval_add, zpolyEval_assocSum_assocAdd α r y v rest, add_assoc]
      · simp [beq_false_of_ne hyr', zpolyEval_assocSum_assocAdd α r y v rest]
private lemma zpolyEval_assocSum_zero_of_all {K : Type*} [CommRing K] (α : K) (y : Nat) :
    ∀ {l : List (Nat × ZPoly)}, l.all (fun p ↦ zpolyIsZero p.2) = true →
      zpolyEval α (assocSum y l) = 0
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h; dsimp [assocSum]; split_ifs
    · rw [zpolyEval_add, zpolyEval_eq_zero_of_isZero α h.1,
        zpolyEval_assocSum_zero_of_all α y h.2, add_zero]
    · exact zpolyEval_assocSum_zero_of_all α y h.2
private lemma getElemBang_eq {α : Type*} [Inhabited α] (l : List α) {i : Nat} (hi : i < l.length) :
    l[i]! = l[i]'hi := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
private lemma list_sum_pi_apply {ι R : Type*} [AddCommMonoid R] (u : ι) :
    ∀ (l : List (ι → R)), l.sum u = (l.map (fun f ↦ f u)).sum
  | [] => rfl | f :: fs => by simp [List.sum_cons, Pi.add_apply, list_sum_pi_apply u fs]
private lemma xor_lt_16 (a b : Fin 16) : a.1 ^^^ b.1 < 16 := Nat.xor_lt_two_pow (n := 4) a.2 b.2
private lemma or_bit_lt_16 (L : Fin 16) (p : Fin 4) : L.1 ||| (1 <<< p.1) < 16 :=
  Nat.or_lt_two_pow (n := 4) L.2 (by fin_cases p <;> decide)
private def fastCeDerivOne (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (k : Fin 4) (J : Fin 16) : ZPoly :=
  match J.1 with
  | 3 => zpolyNeg (bb 0 1 k) | 5 => zpolyNeg (bb 0 2 k) | 9 => zpolyNeg (bb 0 3 k)
  | 6 => zpolyNeg (bb 1 2 k) | 10 => zpolyNeg (bb 1 3 k) | 12 => zpolyNeg (bb 2 3 k) | _ => []
private def fastCeDeriv (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (I L : Fin 16) : ZPoly :=
  if extCard L != extCard I + 1 then []
  else (List.finRange 4).foldl (fun acc p ↦
    let s := extInteriorSign p I
    if s == 0 then acc else
      let rem := extInteriorRem p I
      if (rem.1 &&& L.1) != rem.1 then acc else
        let J : Fin 16 := ⟨L.1 ^^^ rem.1, xor_lt_16 L rem⟩; let ws := extWedgeSign J rem
        if ws == 0 then acc else zpolyAdd acc (zpolyScale (s * ws) (fastCeDerivOne bb p J))) []
private def fastLieDeriv (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (p : Fin 4) (I L : Fin 16) : ZPoly :=
  if extCard L != extCard I then []
  else
    let t1 := let s := extInteriorSign p I
      if s == 0 then [] else zpolyScale s (fastCeDeriv bb (extInteriorRem p I) L)
    let t2 := if extMem p L then [] else
      let M : Fin 16 := ⟨L.1 ||| (1 <<< p.1), or_bit_lt_16 L p⟩; let sm := extInteriorSign p M
      if sm == 0 then [] else zpolyScale sm (fastCeDeriv bb I M)
    zpolyAdd t1 t2
private def fastExtendedSc (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (i j k : Fin 20) : ZPoly :=
  if hi : i.1 < 4 then
    if hj : j.1 < 4 then if hk : k.1 < 4 then bb ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨k.1, hk⟩ else []
    else if hk : k.1 < 4 then []
      else fastLieDeriv bb ⟨i.1, hi⟩ ⟨j.1 - 4, by omega⟩ ⟨k.1 - 4, by omega⟩
  else if hj : j.1 < 4 then
    if hk : k.1 < 4 then []
    else zpolyNeg (fastLieDeriv bb ⟨j.1, hj⟩ ⟨i.1 - 4, by omega⟩ ⟨k.1 - 4, by omega⟩)
  else if hk : k.1 < 4 then []
  else
    let I : Fin 16 := ⟨i.1 - 4, by omega⟩; let J : Fin 16 := ⟨j.1 - 4, by omega⟩
    let L : Fin 16 := ⟨k.1 - 4, by omega⟩; let ws := extWedgeSign I J
    if ws == 0 then []
    else zpolyScale (((-1 : ℤ) ^ extCard I) * ws) (fastCeDeriv bb (extWedgeUnion I J) L)
private lemma extPair_val (i j : Fin 4) (J : Fin 16) :
    (if J = extWedgeUnion (extSingleton i) (extSingleton j) then
      extWedgeSign (extSingleton i) (extSingleton j) else 0) =
    if i.1 < j.1 ∧ J.1 = 2 ^ i.1 + 2 ^ j.1 then 1
    else if j.1 < i.1 ∧ J.1 = 2 ^ i.1 + 2 ^ j.1 then -1 else 0 := by
  revert i j J; decide
private lemma fastCeDerivOne_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r)) (k : Fin 4) (J : Fin 16) :
    ceDerivOne c k J = zpolyEval α (fastCeDerivOne bb k J) := by
  have hmul : ∀ i j : Fin 4,
      extMul (Pi.single (extSingleton i) (1 : K)) (Pi.single (extSingleton j) 1) J =
      ((if J = extWedgeUnion (extSingleton i) (extSingleton j) then
        extWedgeSign (extSingleton i) (extSingleton j) else 0 : ℤ) : K) := fun i j ↦ by
    rw [extMul_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> simp
  rw [ceDerivOne_def, Pi.neg_apply]
  simp only [Finset.sum_apply, apply_ite (fun f : Fin 16 → K ↦ f J), Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, hmul, extPair_val]
  simp only [Fin.sum_univ_four, Fin.lt_def]
  fin_cases J <;> simp [fastCeDerivOne, zpolyEval_neg, zpolyEval, hbb]
private lemma extWedge_unique_left (rem L : Fin 16) : ∀ J : Fin 16,
    (if L = extWedgeUnion J rem then extWedgeSign J rem else 0) =
    if (rem.1 &&& L.1) = rem.1 ∧ J.1 = (L.1 ^^^ rem.1) then extWedgeSign J rem else 0 := by
  revert rem L; decide
private lemma extInterior_unique_pre (p : Fin 4) (L : Fin 16) : ∀ M : Fin 16,
    (if L = extInteriorRem p M then extInteriorSign p M else 0) =
    if !extMem p L ∧ M.1 = (L.1 ||| (1 <<< p.1)) then extInteriorSign p M else 0 := by
  revert p L; decide
private lemma fastCeDeriv_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r)) (I L : Fin 16) :
    ceDeriv c (Pi.single I 1) L = zpolyEval α (fastCeDeriv bb I L) := by
  by_cases hcard : extCard L = extCard I + 1
  · unfold fastCeDeriv; simp only [hcard, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    let f (acc : ZPoly) (p : Fin 4) : ZPoly :=
      let s := extInteriorSign p I
      if s == 0 then acc else let rem := extInteriorRem p I
        if (rem.1 &&& L.1) != rem.1 then acc else
          let J : Fin 16 := ⟨L.1 ^^^ rem.1, xor_lt_16 L rem⟩; let ws := extWedgeSign J rem
          if ws == 0 then acc else zpolyAdd acc (zpolyScale (s * ws) (fastCeDerivOne bb p J))
    have hstep : ∀ (p : Fin 4) (acc : ZPoly), zpolyEval α (f acc p) = zpolyEval α acc +
        (extInteriorSign p I : K) * extMul (ceDerivOne c p) (Pi.single (extInteriorRem p I) 1) L :=
      fun p acc ↦ by
      let rem := extInteriorRem p I; let J₀ : Fin 16 := ⟨L.1 ^^^ rem.1, xor_lt_16 L rem⟩
      have hmul : extMul (ceDerivOne c p) (Pi.single rem 1) L =
          if rem.1 &&& L.1 = rem.1 then
            (extWedgeSign J₀ rem : K) * zpolyEval α (fastCeDerivOne bb p J₀) else 0 := by
        rw [extMul_apply, Finset.sum_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero]
        have hrew : ∀ J : Fin 16,
            (∑ x : Fin 16, if L = extWedgeUnion J x then
              (if x = rem then ceDerivOne c p J else 0) * (extWedgeSign J x : K) else 0) =
            ceDerivOne c p J *
              ((if L = extWedgeUnion J rem then extWedgeSign J rem else 0 : ℤ) : K) :=
          fun J ↦ by
            rw [Finset.sum_eq_single_of_mem rem (Finset.mem_univ _)]
            · split_ifs <;> simp_all
            · intro _ _ _; split_ifs <;> simp_all
        simp_rw [hrew, extWedge_unique_left]; split_ifs with hsub
        · rw [Finset.sum_eq_single J₀]
          · simp [J₀, hsub, fastCeDerivOne_correct α c bb hbb, mul_comm]
          · intro J _ hne; simp [show J.1 ≠ L.1 ^^^ rem.1 from fun h ↦ hne (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ J₀) h
        · exact Finset.sum_eq_zero fun J _ ↦ by simp [hsub]
      rw [hmul]; dsimp only [f]; by_cases hs : extInteriorSign p I = 0
      · simp [hs]
      · by_cases hsub : rem.1 &&& L.1 = rem.1
        · by_cases hws : extWedgeSign J₀ rem = 0
          · simp [hs, hsub, hws, rem, J₀]
          · simp only [hs, beq_iff_eq, ↓reduceIte, rem, hsub, bne_self_eq_false,
              Bool.false_eq_true, J₀, hws, zpolyEval_add, zpolyEval_scale, Int.cast_mul]; ring
        · simp [hs, hsub, rem]
    have hfold : ∀ (l : List (Fin 4)) (init : ZPoly), zpolyEval α (l.foldl f init) =
        zpolyEval α init + (l.map fun p ↦ (extInteriorSign p I : K) *
          extMul (ceDerivOne c p) (Pi.single (extInteriorRem p I) 1) L).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons p ps ih =>
        intro init; rw [List.foldl_cons, ih, hstep, List.map_cons, List.sum_cons, add_assoc]
    change _ = zpolyEval α ((List.finRange 4).foldl f [])
    rw [hfold, zpolyEval, zero_add, ceDeriv_single, Finset.sum_apply, Fin.sum_univ_def]
    simp only [Pi.smul_apply, smul_eq_mul]
  · unfold fastCeDeriv; simp only [bne_iff_ne.mpr hcard, ↓reduceIte, zpolyEval]
    by_contra hnz; exact hcard (ceDeriv_grade c hnz)
private lemma fastLieDeriv_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r)) (p : Fin 4) (I L : Fin 16) :
    lieDeriv c (stdVec p) (Pi.single I 1) L = zpolyEval α (fastLieDeriv bb p I L) := by
  by_cases hcard : extCard L = extCard I
  · unfold fastLieDeriv
    simp only [hcard, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zpolyEval_add]
    rw [lieDeriv_apply, Pi.add_apply]; congr 1
    · rw [extInterior_stdVec_single, map_smul, Pi.smul_apply, smul_eq_mul,
        fastCeDeriv_correct α c bb hbb]
      by_cases hs : extInteriorSign p I = 0 <;> simp [hs, zpolyEval, zpolyEval_scale]
    · rw [extInterior_apply, Finset.sum_apply]
      have hrew : ∀ M : Fin 16,
          (∑ q : Fin 4, ((ceDeriv c (Pi.single I 1) M * stdVec p q *
            (extInteriorSign q M : K)) • (Pi.single (extInteriorRem q M) (1 : K) : Fin 16 → K))) L =
          ceDeriv c (Pi.single I 1) M *
            ((if L = extInteriorRem p M then extInteriorSign p M else 0 : ℤ) : K) := fun M ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single p]
        · simp only [stdVec_apply, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]; split_ifs <;> simp
        · intro q _ hne; simp [stdVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ p) h
      simp_rw [hrew, extInterior_unique_pre]; by_cases hm : extMem p L = true
      · simp [hm, zpolyEval]
      · let M₀ : Fin 16 := ⟨L.1 ||| (1 <<< p.1), or_bit_lt_16 L p⟩
        rw [Finset.sum_eq_single M₀]
        · simp only [Bool.eq_false_iff.mpr hm, Bool.not_false, fastCeDeriv_correct α c bb hbb]
          by_cases hsm : extInteriorSign p M₀ = 0 <;>
            simp [M₀, hsm, zpolyEval, zpolyEval_scale, mul_comm]
        · intro M _ hne; simp [show M.1 ≠ L.1 ||| (1 <<< p.1) from fun h ↦ hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ M₀) h
  · unfold fastLieDeriv; simp only [bne_iff_ne.mpr hcard, ↓reduceIte, zpolyEval]
    by_contra hnz; exact hcard (lieDeriv_grade c (stdVec p) hnz)
private lemma vecIdx_val (p : Fin 4) : (vecIdx p).1 = p.1 := rfl
private lemma formIdx_val (I : Fin 16) : (formIdx I).1 = I.1 + 4 := rfl
private lemma fin20_cases (i : Fin 20) :
    (∃ p : Fin 4, i = vecIdx p) ∨ (∃ I : Fin 16, i = formIdx I) :=
  if h : i.1 < 4 then Or.inl ⟨⟨i.1, h⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨i.1 - 4, by omega⟩, Fin.ext (by rw [formIdx_val]; dsimp only; omega)⟩
private lemma fastExtendedSc_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r)) (i j k : Fin 20) :
    extendedSc c i j k = zpolyEval α (fastExtendedSc bb i j k) := by
  rcases fin20_cases i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;>
    rcases fin20_cases j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
    rcases fin20_cases k with ⟨r, rfl⟩ | ⟨L, rfl⟩
  · rw [extendedSc_vec_vec_vec]; simp [fastExtendedSc, vecIdx_val, p.2, q.2, r.2, hbb]
  · rw [extendedSc_vec_vec_form]
    simp [fastExtendedSc, vecIdx_val, formIdx_val, p.2, q.2, zpolyEval]
  · rw [extendedSc_vec_form_vec]
    simp [fastExtendedSc, vecIdx_val, formIdx_val, p.2, r.2, zpolyEval]
  · rw [extendedSc_vec_form_form]
    simpa [fastExtendedSc, vecIdx_val, formIdx_val, p.2] using fastLieDeriv_correct α c bb hbb p J L
  · rw [extendedSc_form_vec_vec]; simp [fastExtendedSc, vecIdx_val, formIdx_val, q.2, zpolyEval]
  · rw [extendedSc_form_vec_form]
    simpa [fastExtendedSc, vecIdx_val, formIdx_val, q.2, zpolyEval_neg] using
      congrArg Neg.neg (fastLieDeriv_correct α c bb hbb q I L)
  · rw [extendedSc_form_form_vec]; simp [fastExtendedSc, vecIdx_val, formIdx_val, r.2, zpolyEval]
  · rw [extendedSc_form_form_form, extMul_single, map_smul, Pi.smul_apply, smul_eq_mul,
      fastCeDeriv_correct α c bb hbb]
    simp only [fastExtendedSc, formIdx_val, Nat.not_lt.mpr (Nat.le_add_left 4 _), ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
    by_cases hws : extWedgeSign I J = 0
    · simp [hws, zpolyEval]
    · simp only [hws, beq_iff_eq, ↓reduceIte, zpolyEval_scale, Int.cast_mul]; ring
private def swapAdj {m : ℕ} (k : ℕ) (hk : k + 1 < m) (u : Fin m → Fin 20) : Fin m → Fin 20 :=
  fun i ↦ if i.1 == k then u ⟨k + 1, hk⟩ else if i.1 == k + 1 then u ⟨k, by omega⟩ else u i
private lemma swapAdj_eq_comp {m : ℕ} (k : ℕ) (hk : k + 1 < m) (u : Fin m → Fin 20) :
    swapAdj k hk u = u ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  ext i; unfold swapAdj; simp only [Function.comp_apply]
  by_cases h1 : i.1 = k
  · have hi : i = ⟨k, by omega⟩ := Fin.ext h1; rw [hi]; simp
  · by_cases h2 : i.1 = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
      rw [hi]; simp [beq_false_of_ne (show k + 1 ≠ k by omega)]
    · have ha : i ≠ ⟨k, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      have hb : i ≠ ⟨k + 1, hk⟩ := fun h ↦ h2 (congrArg Fin.val h)
      simp [beq_false_of_ne h1, beq_false_of_ne h2, Equiv.swap_apply_of_ne_of_ne ha hb]
private def bubbleFrom {m : ℕ} : ℕ → ℕ → (Fin m → Fin 20) → ℤ → Option ((Fin m → Fin 20) × ℤ)
  | 0, _, u, s => some (u, s)
  | fuel + 1, k, u, s =>
    if hk : k + 1 < m then
      let a := u ⟨k, by omega⟩; let b := u ⟨k + 1, hk⟩
      if b < a then bubbleFrom fuel (k + 1) (swapAdj k hk u)
        (s * chainSwapSign (extendedDeg a) (extendedDeg b))
      else if a = b ∧ shiftParity (extendedDeg a) = 1 then none else some (u, s)
    else some (u, s)
private def PairOk (a b : Fin 20) : Prop := a ≤ b ∧ (a = b → shiftParity (extendedDeg a) = 0)
private def AlmostValid {m : ℕ} (k : ℕ) (u : Fin m → Fin 20) : Prop :=
  (∀ i j : Fin m, i < j → i.1 ≠ k → j.1 ≠ k → PairOk (u i) (u j)) ∧
  (∀ i : Fin m, i.1 < k → ∀ hk : k < m, PairOk (u i) (u ⟨k, hk⟩))
private lemma almostValid_contractTuple {m : ℕ} (u : Fin (m + 1) → Fin 20)
    (hu : IsValidWord extendedDeg u) {a b : Fin (m + 1)} (hab : a < b) (k : Fin 20) :
    AlmostValid 0 (contractTuple u hab k) := by
  refine ⟨fun i j hij hi0 hj0 ↦ ?_, fun _ hi ↦ by omega⟩
  rw [contractTuple_apply, contractTuple_apply]; simp only [hi0, hj0, ↓reduceIte]
  split_ifs <;> first | (exfalso; have := Fin.lt_def.mp hij; omega) |
    exact ⟨hu.1 _ _ (Fin.lt_def.mpr (by dsimp; omega)), hu.2 _ _ (Fin.lt_def.mpr (by dsimp; omega))⟩
private lemma almostValid_isValid_of_ge {m k : ℕ} {u : Fin m → Fin 20} (hav : AlmostValid k u)
    (hstop : ∀ hk : k + 1 < m, PairOk (u ⟨k, by omega⟩) (u ⟨k + 1, hk⟩)) :
    IsValidWord extendedDeg u := by
  have hall : ∀ i j : Fin m, i < j → PairOk (u i) (u j) := fun i j hij ↦ by
    by_cases hi : i.1 = k
    · have hk1 : k + 1 < m := by have := Fin.lt_def.mp hij; omega
      rw [congrArg u (Fin.ext hi : i = ⟨k, by omega⟩)]
      by_cases hj : j.1 = k + 1
      · rw [congrArg u (Fin.ext hj : j = ⟨k + 1, hk1⟩)]; exact hstop hk1
      · have hlt : (⟨k + 1, hk1⟩ : Fin m) < j :=
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega)
        have hle := (hav.1 ⟨k + 1, hk1⟩ j hlt (by dsimp; omega)
          (by have := Fin.lt_def.mp hij; omega)).1
        exact ⟨le_trans (hstop hk1).1 hle,
          fun heq ↦ (hstop hk1).2 (le_antisymm (hstop hk1).1 (heq ▸ hle))⟩
    · by_cases hj : j.1 = k
      · rw [congrArg u (Fin.ext hj : j = ⟨k, by omega⟩)]
        exact hav.2 i (by have := Fin.lt_def.mp hij; omega) (by omega)
      · exact hav.1 i j hij hi hj
  exact ⟨fun i j h ↦ (hall i j h).1, fun i j h ↦ (hall i j h).2⟩
private lemma almostValid_swapAdj {m k : ℕ} (hk : k + 1 < m) {u : Fin m → Fin 20}
    (hav : AlmostValid k u) (hlt : u ⟨k + 1, hk⟩ < u ⟨k, by omega⟩) :
    AlmostValid (k + 1) (swapAdj k hk u) := by
  let a : Fin m := ⟨k, by omega⟩; let b : Fin m := ⟨k + 1, hk⟩
  have hsw_a : swapAdj k hk u a = u b := by simp [swapAdj, a, b]
  have hsw_b : swapAdj k hk u b = u a := by simp [swapAdj, a, b]
  have hsw_o : ∀ t : Fin m, t.1 ≠ k → t.1 ≠ k + 1 → swapAdj k hk u t = u t := fun t h1 h2 ↦ by
    simp [swapAdj, beq_false_of_ne h1, beq_false_of_ne h2]
  refine ⟨fun i j hij hi hj ↦ ?_, fun i hi hk' ↦ ?_⟩
  · by_cases hik : i.1 = k
    · have hjne : j.1 ≠ k := by have := Fin.lt_def.mp hij; omega
      rw [show i = a from Fin.ext hik, hsw_a, hsw_o j hjne hj]
      exact hav.1 b j (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp [b]; omega))
        (by dsimp [b]; omega) hjne
    · by_cases hjk : j.1 = k
      · rw [hsw_o i hik hi, show j = a from Fin.ext hjk, hsw_a]
        exact hav.1 i b (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp [b]; omega))
          hik (by dsimp [b]; omega)
      · rw [hsw_o i hik hi, hsw_o j hjk hj]; exact hav.1 i j hij hik hjk
  · rw [show (⟨k + 1, hk'⟩ : Fin m) = b from rfl, hsw_b]
    by_cases hik : i.1 = k
    · rw [show i = a from Fin.ext hik, hsw_a]
      exact ⟨le_of_lt hlt, fun heq ↦ absurd heq (ne_of_lt hlt)⟩
    · rw [hsw_o i hik (by omega)]; exact hav.2 i (by omega) (by omega)
private lemma chainSwapSign_sq (a b : ℤ) : chainSwapSign a b * chainSwapSign a b = 1 := by
  rw [chainSwapSign_eq_neg_one_pow, ← pow_add, ← two_mul, pow_mul]; norm_num
private lemma extendedSuper_deg_eq {K : Type*} [Field K] (c : StructConst4 K) (hc : c.IsJacobi) :
    (extendedSuper c hc).deg = extendedDeg := funext (extendedSuper_deg c hc)
private lemma almostValid_stop {m k : ℕ} {u : Fin m → Fin 20} (hav : AlmostValid k u)
    (hk : k + 1 < m) (hlt : ¬ u ⟨k + 1, hk⟩ < u ⟨k, by omega⟩)
    (hrep : ¬ (u ⟨k, by omega⟩ = u ⟨k + 1, hk⟩ ∧
      shiftParity (extendedDeg (u ⟨k, by omega⟩)) = 1)) : IsValidWord extendedDeg u :=
  almostValid_isValid_of_ge hav fun _ ↦ ⟨not_lt.mp hlt, fun heq ↦ by
    have := shiftParity_lt_two (extendedDeg (u ⟨k, by omega⟩))
    have : shiftParity (extendedDeg (u ⟨k, by omega⟩)) ≠ 1 := fun h1 ↦ hrep ⟨heq, h1⟩; omega⟩
private lemma sum_swapAdj {m k : ℕ} (hk : k + 1 < m) {u : Fin m → Fin 20} (f : Fin 20 → ℤ)
    {w : ℤ} (hw : ∑ r, f (u r) = w) : ∑ r, f (swapAdj k hk u r) = w := by
  simpa [swapAdj_eq_comp] using
    (Equiv.sum_comp (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) (fun r ↦ f (u r))).trans hw
private lemma bubbleFrom_valid {m : ℕ} {w : ℤ} :
    ∀ (fuel k : ℕ) (_ : m ≤ k + fuel) (t : Fin m → Fin 20) (_ : ∑ r, extendedDeg (t r) = w)
      (_ : AlmostValid k t) (s : ℤ) (v' : Fin m → Fin 20) (s' : ℤ),
      bubbleFrom fuel k t s = some (v', s') →
        IsValidWord extendedDeg v' ∧ ∑ r, extendedDeg (v' r) = w
  | 0, _, _, _, ht, hav, _, _, _, h => by
    simp only [bubbleFrom, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨almostValid_isValid_of_ge hav (fun _ ↦ by omega), ht⟩
  | fuel + 1, k, _, t, ht, hav, _, v', s', h => by
    dsimp [bubbleFrom] at h; split_ifs at h with hk hlt hrep
    · exact bubbleFrom_valid fuel (k + 1) (by omega) _ (sum_swapAdj hk extendedDeg ht)
        (almostValid_swapAdj hk hav hlt) _ v' s' h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
      exact ⟨almostValid_stop hav hk hlt hrep, ht⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
      exact ⟨almostValid_isValid_of_ge hav (fun hk' ↦ (hk hk').elim), ht⟩
private lemma wordEval_valid_eq {K : Type*} [Field K] (S : ZGradedLieSuper K 20) {m : ℕ} {w : ℤ}
    {u : Fin m → Fin 20} (hvalid : IsValidWord S.deg u) (hw : ∑ r, S.deg (u r) = w) (s : ℤ)
    (y : SuperWord S.deg m w) : (s : K) * wordEval S u hw y = if u = y.1 then (s : K) else 0 := by
  let uW : SuperWord S.deg m w := ⟨u, hvalid, hw⟩
  rw [show wordEval S u hw y = (Pi.single uW (1 : K) : _ → K) y from
    congrFun (wordEval_superWord S uW) y, Pi.single_apply]
  by_cases h : u = y.1
  · simp [h, show y = uW from Subtype.ext h.symm]
  · simp [h, show y ≠ uW from fun hy ↦ h (congrArg Subtype.val hy).symm]
private lemma wordEval_congr {K : Type*} [Field K] (S : ZGradedLieSuper K 20) {m : ℕ} {w : ℤ}
    {u v : Fin m → Fin 20} (h : u = v) (hu : ∑ r, S.deg (u r) = w) :
    wordEval S u hu = wordEval S v (h ▸ hu) := by subst h; rfl
private lemma bubbleFrom_correct {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    (hdeg : S.deg = extendedDeg) {m : ℕ} {w : ℤ} :
    ∀ (fuel k : ℕ) (_ : m ≤ k + fuel) (u : Fin m → Fin 20) (hw : ∑ r, S.deg (u r) = w)
      (_ : AlmostValid k u) (s : ℤ) (y : SuperWord S.deg m w),
      (s : K) * wordEval S u hw y =
        match bubbleFrom fuel k u s with
        | none => 0 | some (v, s') => if v = y.1 then (s' : K) else 0
  | 0, _, _, _, hw, hav, s, y =>
    wordEval_valid_eq S (by rw [hdeg]; exact almostValid_isValid_of_ge hav (fun _ ↦ by omega))
      hw s y
  | fuel + 1, k, _, u, hw, hav, s, y => by
    dsimp [bubbleFrom]; split_ifs with hk hlt hrep
    · have hw' := sum_swapAdj hk S.deg hw
      have hsw_y := congrFun (wordEval_comp_adjSwap S u ⟨k, by omega⟩ hk hw) y
      simp only [Pi.smul_apply, ← Int.cast_smul_eq_zsmul K, smul_eq_mul, hdeg] at hsw_y
      rw [← bubbleFrom_correct S hdeg fuel (k + 1) (by omega) (swapAdj k hk u) hw'
        (almostValid_swapAdj hk hav hlt)
        (s * chainSwapSign (extendedDeg (u ⟨k, by omega⟩)) (extendedDeg (u ⟨k + 1, hk⟩))) y]
      have hsq : (chainSwapSign (extendedDeg (u ⟨k, by omega⟩)) (extendedDeg (u ⟨k + 1, hk⟩)) : K)
          * (chainSwapSign (extendedDeg (u ⟨k, by omega⟩)) (extendedDeg (u ⟨k + 1, hk⟩)) : K) =
          1 := by rw [← Int.cast_mul, chainSwapSign_sq, Int.cast_one]
      rw [congrFun (wordEval_congr S (swapAdj_eq_comp k hk u) hw') y, hsw_y, Int.cast_mul]
      linear_combination (s : K) * wordEval S u hw y * hsq.symm
    · have hher : HasEvenRepeat S.deg u := by
        rw [hdeg]
        exact ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, Fin.lt_def.mpr (by dsimp; omega), hrep.1, hrep.2⟩
      rw [wordEval_eq_zero_of_hasEvenRepeat S hw hher, Pi.zero_apply, mul_zero]
    · exact wordEval_valid_eq S (by rw [hdeg]; exact almostValid_stop hav hk hlt hrep) hw s y
    · exact wordEval_valid_eq S
        (by rw [hdeg]; exact almostValid_isValid_of_ge hav fun hk' ↦ (hk hk').elim) hw s y
private def genWordList (start : ℕ) : (m : ℕ) → ℤ → List (Fin m → Fin 20)
  | 0, w => if w == 0 then [Fin.elim0] else []
  | m + 1, w =>
    if w > 0 ∨ w < -5 * ((m + 1 : ℕ) : ℤ) then []
    else ((List.finRange 20).filter (fun i ↦ start ≤ i.1)).flatMap fun i ↦
      let d := extendedDeg i; let nxt := if shiftParity d == 0 then i.1 else i.1 + 1
      (genWordList nxt m (w - d)).map fun t ↦ Fin.cons (α := fun _ ↦ Fin 20) i t
private def isValidWordBool {m : ℕ} (u : Fin m → Fin 20) : Bool :=
  (List.finRange m).all fun a ↦ (List.finRange m).all fun b ↦
    if a < b then decide (u a ≤ u b) &&
      (if u a == u b then shiftParity (extendedDeg (u a)) == 0 else true) else true
private def sumDegBool {m : ℕ} (u : Fin m → Fin 20) (w : ℤ) : Bool :=
  (List.finRange m).foldl (fun acc r ↦ acc + extendedDeg (u r)) 0 == w
private def tupleEqBool {m : ℕ} (u v : Fin m → Fin 20) : Bool :=
  (List.finRange m).all fun r ↦ u r == v r
private def allDistinctBool {m : ℕ} (l : List (Fin m → Fin 20)) : Bool :=
  (List.range l.length).all fun i ↦ (List.range l.length).all fun j ↦
    if i < j then !tupleEqBool (l[i]!) (l[j]!) else true
private def checkWords (m : ℕ) (w : ℤ) (d : ℕ) : Bool :=
  let ws := genWordList 0 m w
  (ws.length == d) && ws.all (fun u ↦ isValidWordBool u && sumDegBool u w) && allDistinctBool ws
private lemma tupleEqBool_iff {m : ℕ} (u v : Fin m → Fin 20) : tupleEqBool u v = true ↔ u = v := by
  simp only [tupleEqBool, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, funext_iff]
private lemma isValidWord_of_bool {m : ℕ} (u : Fin m → Fin 20) (h : isValidWordBool u = true) :
    IsValidWord extendedDeg u := by
  simp only [isValidWordBool, List.all_eq_true, List.mem_finRange, true_implies] at h
  refine ⟨fun a b hab ↦ ?_, fun a b hab heq ↦ ?_⟩
  · have h1 := h a b
    simp only [hab, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  · have h1 := h a b
    simp only [hab, ↓reduceIte, heq, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rw [heq]; exact h1.2
private lemma foldl_add_list {ι : Type*} (f : ι → ℤ) :
    ∀ (l : List ι) (init : ℤ), l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum
  | [], _ => by simp | _ :: xs, _ => by simp [List.foldl_cons, foldl_add_list f xs, add_assoc]
private lemma sumDeg_of_bool {m : ℕ} (u : Fin m → Fin 20) (w : ℤ) (h : sumDegBool u w = true) :
    ∑ r : Fin m, extendedDeg (u r) = w := by
  simp only [sumDegBool, beq_iff_eq, foldl_add_list, zero_add] at h; rw [← h, Fin.sum_univ_def]
private lemma list_getElem_inj_of_distinct {m d : ℕ} {l : List (Fin m → Fin 20)}
    (hlen : l.length = d) (hnd : allDistinctBool l = true) (i j : Fin d)
    (hij : l[i.1]'(hlen.symm ▸ i.2) = l[j.1]'(hlen.symm ▸ j.2)) : i = j := by
  by_contra hne; simp only [allDistinctBool, List.all_eq_true, List.mem_range] at hnd
  have hlt_abs : ∀ a b : Fin d, a.1 < b.1 →
      l[a.1]'(hlen.symm ▸ a.2) = l[b.1]'(hlen.symm ▸ b.2) → False := fun a b hlt hab ↦ by
    have ha' : a.1 < l.length := hlen.symm ▸ a.2; have hb' : b.1 < l.length := hlen.symm ▸ b.2
    have h1 := hnd a.1 ha' b.1 hb'
    simp only [hlt, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff,
      getElemBang_eq l ha', getElemBang_eq l hb'] at h1
    exact h1 ((tupleEqBool_iff _ _).mpr hab)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hlt_abs i j hlt hij
  · exact hlt_abs j i hlt hij.symm
private lemma checkWords_parts {m d : ℕ} {w : ℤ} (hw : checkWords m w d = true) :
    (genWordList 0 m w).length = d ∧
    (genWordList 0 m w).all (fun u ↦ isValidWordBool u && sumDegBool u w) = true ∧
    allDistinctBool (genWordList 0 m w) = true := by
  simp only [checkWords, Bool.and_eq_true, beq_iff_eq] at hw; exact ⟨hw.1.1, hw.1.2, hw.2⟩
private noncomputable def wordEquiv {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    (hdeg : S.deg = extendedDeg) {m d : ℕ} {w : ℤ} (hw : checkWords m w d = true)
    (hsp : spaceDim S m w = d) : Fin d ≃ SuperWord S.deg m w := by
  rcases checkWords_parts hw with ⟨hlen, hval, hnd⟩
  have hwf : ∀ i : Fin d, IsValidWord S.deg ((genWordList 0 m w)[i.1]'(hlen.symm ▸ i.2)) ∧
      ∑ r, S.deg (((genWordList 0 m w)[i.1]'(hlen.symm ▸ i.2)) r) = w := fun i ↦ by
    have hi' : i.1 < (genWordList 0 m w).length := hlen.symm ▸ i.2
    have h1 := List.all_eq_true.mp hval _ (List.getElem_mem hi')
    simp only [Bool.and_eq_true] at h1; rw [hdeg]
    exact ⟨isValidWord_of_bool _ h1.1, sumDeg_of_bool _ w h1.2⟩
  let f : Fin d → SuperWord S.deg m w := fun i ↦ ⟨_, (hwf i).1, (hwf i).2⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij ↦ list_getElem_inj_of_distinct hlen hnd i j (congrArg Subtype.val hij),
      by rw [Fintype.card_fin, ← spaceDim_eq_card, hsp]⟩)
private lemma wordEquiv_val {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    (hdeg : S.deg = extendedDeg) {m d : ℕ} {w : ℤ} (hw : checkWords m w d = true)
    (hsp : spaceDim S m w = d) (i : Fin d) :
    (wordEquiv S hdeg hw hsp i).1 = (genWordList 0 m w)[i.1]'((checkWords_parts hw).1.symm ▸ i.2) :=
  rfl
private def koszulPrefixFast {m : ℕ} (u : Fin (m + 1) → Fin 20) (a b : Fin (m + 1)) : ℤ :=
  ((List.finRange (m + 1)).filter (fun t ↦ decide (t < a))).foldl
    (fun acc t ↦ acc * chainSwapSign (extendedDeg (u t)) (extendedDeg (u a))) 1 *
  ((List.finRange (m + 1)).filter (fun t ↦ decide (t < b ∧ t ≠ a))).foldl
    (fun acc t ↦ acc * chainSwapSign (extendedDeg (u t)) (extendedDeg (u b))) 1
private def bracketSignInt (d : ℤ) : ℤ := if d % 2 ≠ 0 then -1 else 1
private def scPairs (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (i j : Fin 20) : List (Fin 20 × ZPoly) :=
  (List.finRange 20).filterMap fun k ↦
    if extendedDeg k == extendedDeg i + extendedDeg j then
      let v := fastExtendedSc bb i j k; if zpolyIsZero v then none else some (k, v)
    else none
private def mkScTab (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) : List (List (List (Fin 20 × ZPoly))) :=
  (List.finRange 20).map fun i ↦ (List.finRange 20).map fun j ↦ scPairs bb i j
private lemma mkScTab_get (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly) (i j : Fin 20) :
    ((mkScTab bb)[i.1]!)[j.1]! = scPairs bb i j := by
  rw [getElemBang_eq (mkScTab bb) (by simp [mkScTab])]
  simp only [mkScTab, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [getElemBang_eq _ (by simp)]; simp
private def contractTupleFast {m : ℕ} (u : Fin (m + 1) → Fin 20) {a b : Fin (m + 1)}
    (hab : a < b) (k : Fin 20) : Fin m → Fin 20 :=
  fun t ↦ if t.1 == 0 then k else if _ : t.1 ≤ a.1 then u ⟨t.1 - 1, by omega⟩
    else if _ : t.1 < b.1 then u ⟨t.1, by omega⟩
    else u ⟨t.1 + 1, by have := Fin.lt_def.mp hab; omega⟩
private lemma contractTupleFast_eq {m : ℕ} (u : Fin (m + 1) → Fin 20) {a b : Fin (m + 1)}
    (hab : a < b) (k : Fin 20) : contractTupleFast u hab k = contractTuple u hab k := by
  ext t; rw [contractTuple_apply]; unfold contractTupleFast; by_cases h0 : t.1 = 0
  · simp [h0]
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, h0]
    split_ifs <;> first | rfl | omega
private def findTupleIdx {m : ℕ} (codWords : List (Fin m → Fin 20)) (v : Fin m → Fin 20) : Nat :=
  codWords.findIdx (fun w ↦ tupleEqBool w v)
private def bdyColStep {m : ℕ} (scTab : List (List (List (Fin 20 × ZPoly))))
    (codWords : List (Fin m → Fin 20)) (u : Fin (m + 1) → Fin 20) (a b : Fin (m + 1))
    (acc : List (Nat × ZPoly)) : List (Nat × ZPoly) :=
  if hab : a < b then
    let kp := koszulPrefixFast u a b; let bs := bracketSignInt (extendedDeg (u a))
    ((scTab[(u a).1]!)[(u b).1]!).foldl (fun acc kv ↦
      match bubbleFrom m 0 (contractTupleFast u hab kv.1) 1 with
      | none => acc
      | some (v, sgn) =>
        assocAdd (findTupleIdx codWords v) (zpolyScale (kp * bs * sgn) kv.2) acc) acc
  else acc
private def bdyColAssoc {m : ℕ} (scTab : List (List (List (Fin 20 × ZPoly))))
    (codWords : List (Fin m → Fin 20)) (u : Fin (m + 1) → Fin 20) : List (Nat × ZPoly) :=
  (List.finRange (m + 1)).foldl (fun acc a ↦
    (List.finRange (m + 1)).foldl (fun acc b ↦ bdyColStep scTab codWords u a b acc) acc) []
private lemma foldl_mul_list {ι : Type*} (f : ι → ℤ) :
    ∀ (l : List ι) (init : ℤ), l.foldl (fun acc x ↦ acc * f x) init = init * (l.map f).prod
  | [], _ => by simp | _ :: xs, _ => by simp [List.foldl_cons, foldl_mul_list f xs, mul_assoc]
private lemma finset_prod_filter_eq_list {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → ℤ) : ∏ t ∈ Finset.univ.filter p, f t =
      (((List.finRange n).filter (fun t ↦ decide (p t))).map f).prod := by
  have hfs : Finset.univ.filter p =
      ⟨↑((List.finRange n).filter (fun t ↦ decide (p t))), (List.nodup_finRange n).filter _⟩ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change p t ↔ t ∈ (List.finRange n).filter (fun t ↦ decide (p t))
    simp [List.mem_filter, List.mem_finRange]
  rw [hfs]; rfl
private lemma koszulPrefixFast_correct {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    (hdeg : S.deg = extendedDeg) {m : ℕ} (u : Fin (m + 1) → Fin 20) (a b : Fin (m + 1)) :
    koszulPrefix S u a b = koszulPrefixFast u a b := by
  rw [koszulPrefix_def, hdeg]; unfold koszulPrefixFast
  rw [foldl_mul_list, foldl_mul_list, one_mul, one_mul,
    finset_prod_filter_eq_list, finset_prod_filter_eq_list]
private lemma foldl_additive {K : Type*} [CommRing K] (α : K) {ι : Type*}
    (step : ι → List (Nat × ZPoly) → List (Nat × ZPoly)) (g : ι → K) (y : Nat)
    (hstep : ∀ x acc, zpolyEval α (assocSum y (step x acc)) = zpolyEval α (assocSum y acc) + g x) :
    ∀ (l : List ι) (init : List (Nat × ZPoly)),
      zpolyEval α (assocSum y (l.foldl (fun acc x ↦ step x acc) init)) =
        zpolyEval α (assocSum y init) + (l.map g).sum
  | [], _ => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_additive α step g y hstep xs, hstep x init, List.map_cons,
      List.sum_cons, add_assoc]
private lemma foldl_assocAdd_eval {K : Type*} [CommRing K] (α : K) {ι : Type*}
    (idx : ι → Nat) (val : ι → ZPoly) (y : Nat) (l : List ι) (init : List (Nat × ZPoly)) :
    zpolyEval α (assocSum y (l.foldl (fun acc x ↦ assocAdd (idx x) (val x) acc) init)) =
      zpolyEval α (assocSum y init) +
        (l.map fun x ↦ if y = idx x then zpolyEval α (val x) else 0).sum :=
  foldl_additive α (fun x ↦ assocAdd (idx x) (val x)) _ y
    (fun x acc ↦ zpolyEval_assocSum_assocAdd α (idx x) y (val x) acc) l init
private lemma findTupleIdx_eq_iff {m d : ℕ} {l : List (Fin m → Fin 20)} (hlen : l.length = d)
    (hnd : allDistinctBool l = true) {v : Fin m → Fin 20}
    (hmem : ∃ r : Fin d, l[r.1]'(hlen.symm ▸ r.2) = v) (y : Fin d) :
    y.1 = findTupleIdx l v ↔ v = l[y.1]'(hlen.symm ▸ y.2) := by
  rcases hmem with ⟨r, hr⟩
  have hfind : findTupleIdx l v = r.1 := by
    unfold findTupleIdx; rw [List.findIdx_eq (hlen.symm ▸ r.2)]
    refine ⟨(tupleEqBool_iff _ _).mpr hr, fun j hj ↦ ?_⟩
    rw [Bool.eq_false_iff]; intro htr
    have : j = r.1 := congrArg Fin.val (list_getElem_inj_of_distinct hlen hnd ⟨j, lt_trans hj r.2⟩ r
      (((tupleEqBool_iff _ _).mp htr).trans hr.symm)); omega
  rw [hfind]; exact ⟨fun hy ↦ by rw [Fin.ext hy, hr],
    fun hv ↦ congrArg Fin.val (list_getElem_inj_of_distinct hlen hnd y r (hv.symm.trans hr.symm))⟩
private lemma bdyColAssoc_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (hc : c.IsJacobi) (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r))
    {m d₀ : ℕ} {w : ℤ} (hw₀ : checkWords m w d₀ = true)
    (hsp₀ : spaceDim (extendedSuper c hc) m w = d₀)
    (u : SuperWord (extendedSuper c hc).deg (m + 1) w) (y : Fin d₀) :
    let eCod := wordEquiv (extendedSuper c hc) (extendedSuper_deg_eq c hc) hw₀ hsp₀
    boundary (extendedSuper c hc) m w (Pi.single u 1) (eCod y) =
      zpolyEval α (assocSum y.1 (bdyColAssoc (mkScTab bb) (genWordList 0 m w) u.1)) := by
  intro eCod; let S := extendedSuper c hc; set codWords := genWordList 0 m w
  have hdeg : S.deg = extendedDeg := extendedSuper_deg_eq c hc
  rcases checkWords_parts hw₀ with ⟨hlen₀, _, hnd₀⟩
  rw [boundary_apply_single, boundaryTuple_apply_dec]
  have hev : ∀ r : Fin d₀, (eCod r).1 = codWords[r.1]'(hlen₀.symm ▸ r.2) :=
    wordEquiv_val S hdeg hw₀ hsp₀
  have hmem_v : ∀ (v : Fin m → Fin 20), IsValidWord extendedDeg v → ∑ r, extendedDeg (v r) = w →
      ∃ r : Fin d₀, codWords[r.1]'(hlen₀.symm ▸ r.2) = v := fun v hv hvw ↦ by
    let vW : SuperWord S.deg m w := ⟨v, by rw [hdeg]; exact hv, by simpa [hdeg] using hvw⟩
    exact ⟨eCod.symm vW, (hev _).symm.trans (congrArg Subtype.val (eCod.apply_symm_apply vW))⟩
  let term (a b : Fin (m + 1)) (hab : a < b) (k : Fin 20) (val : K) : K :=
    if hdk : S.deg k = S.deg (u.1 a) + S.deg (u.1 b) then
      (koszulPrefix S u.1 a b : K) * bracketSign (S.deg (u.1 a)) * val *
        wordEval S (contractTuple u.1 hab k)
          (sum_deg_contractTuple_of_deg S u.1 u.2.2 hab hdk) (eCod y) else 0
  have hstep_b : ∀ (a b : Fin (m + 1)) (acc : List (Nat × ZPoly)),
      zpolyEval α (assocSum y.1 (bdyColStep (mkScTab bb) codWords u.1 a b acc)) =
      zpolyEval α (assocSum y.1 acc) +
        if hab : a < b then ∑ k : Fin 20, term a b hab k (S.sc (u.1 a) (u.1 b) k) else 0 := by
    intro a b acc; unfold bdyColStep; split_ifs with hab
    · rw [mkScTab_get]; have hkp := koszulPrefixFast_correct S hdeg u.1 a b
      have hbs : bracketSign (K := K) (S.deg (u.1 a)) =
          (bracketSignInt (extendedDeg (u.1 a)) : K) := by
        simp only [S, bracketSign_def, bracketSignInt, extendedSuper_deg]; split_ifs <;> simp
      let step (acc' : ZV) (kv : Fin 20 × ZPoly) : ZV :=
        match bubbleFrom m 0 (contractTupleFast u.1 hab kv.1) 1 with
        | none => acc' | some (v, sgn) => assocAdd (findTupleIdx codWords v)
            (zpolyScale (koszulPrefixFast u.1 a b * bracketSignInt (extendedDeg (u.1 a)) * sgn)
              kv.2) acc'
      have hkv : ∀ (kv : Fin 20 × ZPoly) (acc' : ZV),
          extendedDeg kv.1 = extendedDeg (u.1 a) + extendedDeg (u.1 b) →
          zpolyEval α (assocSum y.1 (step acc' kv)) =
            zpolyEval α (assocSum y.1 acc') + term a b hab kv.1 (zpolyEval α kv.2) :=
        fun kv acc' hkvd ↦ by
        dsimp only [step, term]; rw [contractTupleFast_eq]
        have hdk : S.deg kv.1 = S.deg (u.1 a) + S.deg (u.1 b) := by
          simp only [S, extendedSuper_deg]; exact hkvd
        have hu_v : IsValidWord extendedDeg u.1 := by rw [← hdeg]; exact u.2.1
        have hct_d := sum_deg_contractTuple_of_deg S u.1 u.2.2 hab hdk
        have hbub := bubbleFrom_correct S hdeg m 0 (by omega) (contractTuple u.1 hab kv.1) hct_d
          (almostValid_contractTuple u.1 hu_v hab kv.1) 1 (eCod y)
        simp only [Int.cast_one, one_mul] at hbub; simp only [hdk, ↓reduceDIte]
        cases hbf : bubbleFrom m 0 (contractTuple u.1 hab kv.1) 1 with
        | none => rw [hbf] at hbub; rw [hbub, mul_zero, add_zero]
        | some vs =>
          rcases vs with ⟨v, sgn⟩; rw [hbf] at hbub; rw [zpolyEval_assocSum_assocAdd]; congr 1
          have hvp := bubbleFrom_valid m 0 (by omega) (contractTuple u.1 hab kv.1)
            (by simpa [hdeg] using hct_d) (almostValid_contractTuple u.1 hu_v hab kv.1) 1 v sgn hbf
          have hfi := findTupleIdx_eq_iff hlen₀ hnd₀ (hmem_v v hvp.1 hvp.2) y; rw [hbub, hkp, hbs]
          by_cases hveq : v = (eCod y).1
          · have hyf : y.1 = findTupleIdx codWords v := hfi.mpr (hveq.trans (hev y))
            simp only [hyf, hveq, ↓reduceIte, zpolyEval_scale, Int.cast_mul]; ring
          · have hyf : y.1 ≠ findTupleIdx codWords v := fun h ↦ hveq ((hfi.mp h).trans (hev y).symm)
            simp [hyf, hveq]
      have hfold_kv : ∀ (l : List (Fin 20 × ZPoly)) (acc0 : ZV),
          (∀ kv ∈ l, extendedDeg kv.1 = extendedDeg (u.1 a) + extendedDeg (u.1 b)) →
          zpolyEval α (assocSum y.1 (l.foldl step acc0)) =
            zpolyEval α (assocSum y.1 acc0) +
              (l.map fun kv ↦ term a b hab kv.1 (zpolyEval α kv.2)).sum := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons kv kvs ih =>
          intro acc0 hm; rw [List.foldl_cons, ih _ (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)),
            hkv kv acc0 (hm kv (List.mem_cons_self ..)), List.map_cons, List.sum_cons, add_assoc]
      change zpolyEval α (assocSum y.1 ((scPairs bb (u.1 a) (u.1 b)).foldl step acc)) = _
      rw [hfold_kv (scPairs bb (u.1 a) (u.1 b)) acc fun kv hmem ↦ by
        simp only [scPairs, List.mem_filterMap, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨k, hk⟩; split_ifs at hk with h1 _
        · simp only [Option.some.injEq] at hk; rw [← hk]; exact beq_iff_eq.mp h1]
      congr 1; conv_rhs => rw [Fin.sum_univ_def]
      have hfm : ∀ l : List (Fin 20),
          ((l.filterMap fun k ↦ if extendedDeg k == extendedDeg (u.1 a) + extendedDeg (u.1 b) then
              let v := fastExtendedSc bb (u.1 a) (u.1 b) k
              if zpolyIsZero v then none else some (k, v) else none).map fun kv ↦
            term a b hab kv.1 (zpolyEval α kv.2)).sum =
          (l.map fun k ↦ term a b hab k (S.sc (u.1 a) (u.1 b) k)).sum := by
        intro l; induction l with
        | nil => rfl
        | cons k ks ih =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases hdk : S.deg k = S.deg (u.1 a) + S.deg (u.1 b)
          · simp only [beq_iff_eq.mpr (by simpa [hdeg] using hdk), ↓reduceIte]
            by_cases hz : zpolyIsZero (fastExtendedSc bb (u.1 a) (u.1 b) k) = true
            · simp only [hz, ↓reduceIte, ih, term, hdk, ↓reduceDIte, S, extendedSuper_sc,
                fastExtendedSc_correct α c bb hbb, zpolyEval_eq_zero_of_isZero α hz,
                mul_zero, zero_mul, zero_add]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih,
                S, extendedSuper_sc, fastExtendedSc_correct α c bb hbb]
          · simp only [beq_false_of_ne (by simpa [hdeg] using hdk), Bool.false_eq_true, ↓reduceIte,
              ih, term, hdk, ↓reduceDIte, zero_add]
      exact hfm (List.finRange 20)
    · simp
  unfold bdyColAssoc
  rw [foldl_additive α (fun a acc ↦ (List.finRange (m + 1)).foldl
        (fun acc b ↦ bdyColStep (mkScTab bb) codWords u.1 a b acc) acc)
      (fun a ↦ ∑ b : Fin (m + 1), if hab : a < b then
        ∑ k : Fin 20, term a b hab k (S.sc (u.1 a) (u.1 b) k) else 0) y.1
      (fun a acc ↦ by rw [foldl_additive α (bdyColStep (mkScTab bb) codWords u.1 a) _ y.1
        (hstep_b a), ← Fin.sum_univ_def]), assocSum, zpolyEval, zero_add]
  exact (Fin.sum_univ_def _).symm
private def applySparseCols (cols : List ZV) (vec : ZV) : ZV :=
  vec.foldl (fun acc cv ↦
    (cols[cv.1]!).foldl (fun acc rv ↦ assocAdd rv.1 (zpolyMul cv.2 rv.2) acc) acc) []
private lemma applySparseCols_correct {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (hc : c.IsJacobi) (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r))
    {m d₀ d₁ : ℕ} {w : ℤ} (hw₀ : checkWords m w d₀ = true) (hw₁ : checkWords (m + 1) w d₁ = true)
    (hsp₀ : spaceDim (extendedSuper c hc) m w = d₀)
    (hsp₁ : spaceDim (extendedSuper c hc) (m + 1) w = d₁)
    (vec : ZV) (hvec : vec.all (fun cv ↦ decide (cv.1 < d₁)) = true) (y : Fin d₀) :
    let eCod := wordEquiv (extendedSuper c hc) (extendedSuper_deg_eq c hc) hw₀ hsp₀
    let eDom := wordEquiv (extendedSuper c hc) (extendedSuper_deg_eq c hc) hw₁ hsp₁
    let cols := (genWordList 0 (m + 1) w).map (bdyColAssoc (mkScTab bb) (genWordList 0 m w))
    boundary (extendedSuper c hc) m w
      (fun u ↦ zpolyEval α (assocSum (eDom.symm u).1 vec)) (eCod y) =
      zpolyEval α (assocSum y.1 (applySparseCols cols vec)) := by
  intro eCod eDom cols
  have hcol_eq : ∀ k : Fin d₁, zpolyEval α (assocSum y.1 (cols[k.1]!)) =
      boundary (extendedSuper c hc) m w (Pi.single (eDom k) 1) (eCod y) := fun k ↦ by
    rw [getElemBang_eq cols (by simp [cols, (checkWords_parts hw₁).1, k.2])]
    simp only [cols, List.getElem_map]
    rw [← wordEquiv_val (extendedSuper c hc) (extendedSuper_deg_eq c hc) hw₁ hsp₁ k]
    exact (bdyColAssoc_correct α c hc bb hbb hw₀ hsp₀ (eDom k) y).symm
  have hchain : (fun u ↦ zpolyEval α (assocSum (eDom.symm u).1 vec)) =
      (vec.map fun cv ↦ if h : cv.1 < d₁ then
        zpolyEval α cv.2 • Pi.single (eDom ⟨cv.1, h⟩) (1 : K) else 0).sum := by
    ext u; rw [list_sum_pi_apply, List.map_map]; clear hvec; induction vec with
    | nil => simp [assocSum, zpolyEval]
    | cons cv rest ih =>
      simp only [assocSum, List.map_cons, List.sum_cons, Function.comp_apply]; rw [← ih]
      by_cases hlt : cv.1 < d₁
      · simp only [hlt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases heq : (eDom.symm u).1 = cv.1
        · have hu : u = eDom ⟨cv.1, hlt⟩ := by
            rw [← eDom.apply_symm_apply u]; congr 1; exact Fin.ext heq
          simp [hu, zpolyEval_add]
        · have hne : u ≠ eDom ⟨cv.1, hlt⟩ :=
            fun hu ↦ heq (by simpa using congrArg (fun x ↦ (eDom.symm x).1) hu)
          simp [beq_false_of_ne heq, hne]
      · simp [hlt, beq_false_of_ne (show (eDom.symm u).1 ≠ cv.1 by have := (eDom.symm u).2; omega)]
  rw [hchain, map_list_sum, list_sum_pi_apply, List.map_map, List.map_map]
  have hfold_v : ∀ (l : ZV) (init : ZV), l.all (fun cv ↦ decide (cv.1 < d₁)) = true →
      zpolyEval α (assocSum y.1 (l.foldl (fun acc cv ↦
        (cols[cv.1]!).foldl (fun acc rv ↦ assocAdd rv.1 (zpolyMul cv.2 rv.2) acc) acc) init)) =
      zpolyEval α (assocSum y.1 init) + (l.map fun cv ↦ boundary (extendedSuper c hc) m w
        (if h : cv.1 < d₁ then zpolyEval α cv.2 • Pi.single (eDom ⟨cv.1, h⟩) 1 else 0)
          (eCod y)).sum := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons cv rest ih =>
      intro init hall; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rw [List.foldl_cons, ih _ hall.2, List.map_cons, List.sum_cons, ← add_assoc]
      simp only [hall.1, ↓reduceDIte]; congr 1; rw [foldl_assocAdd_eval]; congr 1
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hcol_eq ⟨cv.1, hall.1⟩]
      induction (cols[cv.1]!) with
      | nil => simp [assocSum, zpolyEval]
      | cons rv rvs ihr =>
        simp only [List.map_cons, List.sum_cons, ihr, assocSum]
        by_cases hy : y.1 = rv.1 <;> simp [hy, zpolyEval_add, zpolyEval_mul, mul_add]
  unfold applySparseCols; rw [hfold_v vec [] hvec, assocSum, zpolyEval, zero_add]; rfl
private def checkCert (m : ℕ) (w : ℤ) (d₀ d₁ r : ℕ) (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (okDiag : ZPoly → Bool) (cert : Cert) : Bool :=
  let (pivRows, pivCols, kerRows, kerVecs) := cert
  let codWords := genWordList 0 m w; let domWords := genWordList 0 (m + 1) w
  (pivRows.length == r) && (pivCols.length == r) && (kerRows.length == d₁ - r) &&
  (kerVecs.length == d₁ - r) && pivRows.all (fun row ↦ decide (row < d₀)) &&
  pivCols.all (fun v ↦ v.all (fun cv ↦ decide (cv.1 < d₁))) &&
  kerRows.all (fun row ↦ decide (row < d₁)) &&
  kerVecs.all (fun v ↦ v.all (fun cv ↦ decide (cv.1 < d₁))) &&
  let cols := domWords.map (bdyColAssoc (mkScTab bb) codWords)
  ((List.range r).all fun j ↦ let img := applySparseCols cols (pivCols[j]!)
    okDiag (assocSum (pivRows[j]!) img) &&
    ((List.range j).all fun i ↦ zpolyIsZero (assocSum (pivRows[i]!) img))) &&
  (kerVecs.all fun kv ↦ (applySparseCols cols kv).all (fun p ↦ zpolyIsZero p.2)) &&
  ((List.range (d₁ - r)).all fun j ↦ let kv := kerVecs[j]!
    okDiag (assocSum (kerRows[j]!) kv) &&
    ((List.range j).all fun i ↦ zpolyIsZero (assocSum (kerRows[i]!) kv)))
private lemma get_all_true {α : Type*} [Inhabited α] {l : List α} {p : α → Bool} {n : ℕ}
    (hlen : l.length = n) (hall : l.all p = true) (i : Fin n) : p (l[i.1]!) = true := by
  have hlt : i.1 < l.length := hlen.symm ▸ i.2; rw [getElemBang_eq l hlt]
  exact List.all_eq_true.mp hall _ (List.getElem_mem hlt)
private lemma tri_ok {n : ℕ} {rows : List Nat} {img : Nat → ZV} {okDiag : ZPoly → Bool}
    (h : ((List.range n).all fun j ↦ okDiag (assocSum (rows[j]!) (img j)) &&
      ((List.range j).all fun i ↦ zpolyIsZero (assocSum (rows[i]!) (img j)))) = true) (j : Fin n) :
    okDiag (assocSum (rows[j.1]!) (img j.1)) = true ∧
      ∀ i : Fin n, i < j → zpolyIsZero (assocSum (rows[i.1]!) (img j.1)) = true := by
  have hj := List.all_eq_true.mp h j.1 (List.mem_range.mpr j.2); simp only [Bool.and_eq_true] at hj
  exact ⟨hj.1, fun i hij ↦ List.all_eq_true.mp hj.2 i.1 (List.mem_range.mpr (Fin.lt_def.mp hij))⟩
private lemma kerDim_succ_of_cert {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (hc : c.IsJacobi) (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r))
    (okDiag : ZPoly → Bool) (hok : ∀ p, okDiag p = true → zpolyEval α p ≠ 0)
    (m : ℕ) (w : ℤ) (d₀ d₁ r : ℕ) (hsp₀ : spaceDim (extendedSuper c hc) m w = d₀)
    (hsp₁ : spaceDim (extendedSuper c hc) (m + 1) w = d₁)
    (hw₀ : checkWords m w d₀ = true) (hw₁ : checkWords (m + 1) w d₁ = true)
    (cert : Cert) (hcert : checkCert m w d₀ d₁ r bb okDiag cert = true) :
    kerDim (extendedSuper c hc) (m + 1) w = d₁ - r := by
  rcases cert with ⟨pivRows, pivCols, kerRows, kerVecs⟩
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hprl, hpcl⟩, hkrl⟩, hkvl⟩, hpr_lt⟩, hpc_lt⟩, hkr_lt⟩, hkv_lt⟩,
    ⟨⟨hpiv, hkmem⟩, hker⟩⟩
  let S := extendedSuper c hc
  have hcard₁ : Fintype.card (SuperWord S.deg (m + 1) w) = d₁ := spaceDim_eq_card S (m + 1) w ▸ hsp₁
  let eCod := wordEquiv S (extendedSuper_deg_eq c hc) hw₀ hsp₀
  let eDom := wordEquiv S (extendedSuper_deg_eq c hc) hw₁ hsp₁
  let cols := (genWordList 0 (m + 1) w).map (bdyColAssoc (mkScTab bb) (genWordList 0 m w))
  let mkVec (v : ZV) : ChainSpace S (m + 1) w := fun u ↦ zpolyEval α (assocSum (eDom.symm u).1 v)
  have happly : ∀ v, v.all (fun cv ↦ decide (cv.1 < d₁)) = true → ∀ y : Fin d₀,
      boundary S m w (mkVec v) (eCod y) = zpolyEval α (assocSum y.1 (applySparseCols cols v)) :=
    applySparseCols_correct α c hc bb hbb hw₀ hw₁ hsp₀ hsp₁
  have hpj := tri_ok (img := fun j ↦ applySparseCols cols (pivCols[j]!)) hpiv
  have hkj := tri_ok (img := fun j ↦ kerVecs[j]!) hker
  let fJ (j : Fin (Fintype.card (SuperWord S.deg (m + 1) w) - r)) : Fin (d₁ - r) :=
    ⟨j.1, hcard₁ ▸ j.2⟩
  have hres := finrank_range_and_ker_of_triangular (boundary S m w) r
    (fun i ↦ mkVec (pivCols[i.1]!))
    (fun i ↦ eCod ⟨pivRows[i.1]!, decide_eq_true_eq.mp (get_all_true hprl hpr_lt i)⟩)
    (fun i ↦ by rw [happly _ (get_all_true hpcl hpc_lt i)]; exact hok _ (hpj i).1)
    (fun i j hij ↦ by
      rw [happly _ (get_all_true hpcl hpc_lt j)]
      exact zpolyEval_eq_zero_of_isZero α ((hpj j).2 i hij))
    (fun j ↦ mkVec (kerVecs[j.1]!))
    (fun j ↦ by
      ext yW; rw [← eCod.apply_symm_apply yW, happly _ (get_all_true hkvl hkv_lt (fJ j))]
      exact zpolyEval_assocSum_zero_of_all α _ (get_all_true hkvl hkmem (fJ j)))
    (fun j ↦ eDom ⟨kerRows[j.1]!, decide_eq_true_eq.mp (get_all_true hkrl hkr_lt (fJ j))⟩)
    (fun j ↦ by dsimp [mkVec]; rw [eDom.symm_apply_apply]; exact hok _ (hkj (fJ j)).1)
    (fun i j hij ↦ by
      dsimp [mkVec]; rw [eDom.symm_apply_apply]
      exact zpolyEval_eq_zero_of_isZero α ((hkj (fJ j)).2 (fJ i) (Fin.lt_def.mpr hij)))
  rw [kerDim_succ, hres.2, hcard₁]
end SparseCertificateEngine

/-! ### Sparse Triangular Certificates and Basis-Bracket Tables -/

section CertificateData
private def u1 (i : Nat) : ZV := [(i, [1])]
private def decIV : List ℤ → ZV | k :: c :: r => (k.toNat, [c]) :: decIV r | _ => []
private def decPV (l : List (List ℤ)) : ZV :=
  l.filterMap fun | k :: p => some (k.toNat, p) | [] => none
private def mkIC (pr pu : List Nat) (pc : List (List ℤ)) (kr ku : List Nat)
    (kv : List (List ℤ)) : Cert := (pr, pu.map u1 ++ pc.map decIV, kr, ku.map u1 ++ kv.map decIV)
private def mkC (pr pu : List Nat) (pc : List (List (List ℤ))) (kr ku : List Nat)
    (kv : List (List (List ℤ))) : Cert :=
  (pr, pu.map u1 ++ pc.map decPV, kr, ku.map u1 ++ kv.map decPV)
private def skewBB (f : Nat → Nat → Nat → ZPoly) (p q r : Fin 4) : ZPoly :=
  if p.1 < q.1 then f p.1 q.1 r.1 else if q.1 < p.1 then zpolyNeg (f q.1 p.1 r.1) else []
private def bbT4 : Fin 4 → Fin 4 → Fin 4 → ZPoly := skewBB fun
  | 0, 1, 2 => [1] | 0, 2, 3 => [1] | 1, 2, 0 => [0, 1]
  | 1, 2, 2 => [1] | 1, 3, 3 => [1] | _, _, _ => []
private def bbT1 : Fin 4 → Fin 4 → Fin 4 → ZPoly := skewBB fun
  | 0, 1, 2 => [1] | 0, 2, 3 => [1] | 0, 3, 2 => [1] | 0, 3, 3 => [1]
  | 1, 2, 2 => [1] | 1, 2, 3 => [1] | 1, 3, 2 => [1] | 1, 3, 3 => [2] | _, _, _ => []
private def bbT3 : Fin 4 → Fin 4 → Fin 4 → ZPoly := skewBB fun
  | 0, 1, 2 => [1] | 0, 2, 3 => [1] | 0, 3, 0 => [-1] | 0, 3, 1 => [1] | 0, 3, 2 => [1]
  | 0, 3, 3 => [1] | 1, 2, 3 => [1] | 1, 3, 0 => [-1] | 1, 3, 1 => [1] | 1, 3, 2 => [1]
  | 1, 3, 3 => [1] | _, _, _ => []
private def bbT5 : Fin 4 → Fin 4 → Fin 4 → ZPoly := skewBB fun
  | 0, 1, 2 => [1] | 0, 2, 3 => [1] | 0, 3, 0 => [-1] | 0, 3, 1 => [1] | 0, 3, 2 => [1]
  | 1, 2, 3 => [1] | 1, 3, 0 => [-1] | 1, 3, 1 => [1] | 1, 3, 2 => [1] | _, _, _ => []
private def bbT6 : Fin 4 → Fin 4 → Fin 4 → ZPoly := skewBB fun
  | 0, 1, 2 => [1] | 0, 2, 3 => [1] | 0, 3, 2 => [1] | 1, 2, 0 => [1] | 1, 2, 1 => [1]
  | 1, 2, 3 => [1] | 1, 3, 2 => [2] | 2, 3, 0 => [-1] | 2, 3, 1 => [-1]
  | 2, 3, 3 => [1] | _, _, _ => []
private def okT4w2 (p : ZPoly) : Bool :=
  let q := zpolyTrim p
  q == [1] || q == [-1] || q == [2] || q == [-2] || q == [0, 1] || q == [0, -1] ||
    q == [0, 2] || q == [0, -2] || q == [2, 1] || q == [-2, -1]
private def okT4w3 (p : ZPoly) : Bool := okT4w2 p || zpolyTrim p == [0, -3]
private def okConst (p : ZPoly) : Bool :=
  match zpolyTrim p with | [c] => c != 0 | _ => false
private lemma okT4w2_ne {K : Type*} [Field K] {α : K} (h2 : (2 : K) ≠ 0) (hα : α ≠ 0)
    (hα2 : α + 2 ≠ 0) (p : ZPoly) (h : okT4w2 p = true) : zpolyEval α p ≠ 0 := by
  rw [← zpolyEval_trim]; unfold okT4w2 at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    rw [h] <;> simp only [zpolyEval, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
      mul_zero, add_zero, zero_add, mul_one, mul_neg] <;>
    first | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero | exact h2 |
      exact neg_ne_zero.mpr h2 | exact hα | exact neg_ne_zero.mpr hα | exact mul_ne_zero hα h2 |
      exact neg_ne_zero.mpr (mul_ne_zero hα h2) | (rw [add_comm]; exact hα2) |
      (intro heq; apply hα2; linear_combination -heq)
private lemma okT4w3_ne {K : Type*} [Field K] {α : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hα : α ≠ 0) (hα2 : α + 2 ≠ 0) (p : ZPoly) (h : okT4w3 p = true) : zpolyEval α p ≠ 0 := by
  unfold okT4w3 at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact okT4w2_ne h2 hα hα2 p h
  · rw [← zpolyEval_trim, h]
    simp only [zpolyEval, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, mul_zero, add_zero, zero_add]
    exact mul_ne_zero hα (neg_ne_zero.mpr h3)
private lemma okConst_ne {K : Type*} [Field K] [CharZero K] (p : ZPoly) (h : okConst p = true) :
    zpolyEval (0 : K) p ≠ 0 := by
  rw [← zpolyEval_trim]; unfold okConst at h
  cases hz : zpolyTrim p with
  | nil => simp [hz] at h
  | cons c cs => cases cs with
    | nil =>
      simp only [hz, bne_iff_ne, ne_eq] at h
      rw [zpolyEval, zero_mul, add_zero]; exact Int.cast_ne_zero.mpr h
    | cons _ _ => simp [hz] at h
private lemma skewBB_ok {K : Type*} [Field K] (α : K) (c : StructConst4 K)
    (f : Nat → Nat → Nat → ZPoly)
    (h : ∀ p q : Fin 4, p < q → ∀ r : Fin 4,
      c.bracket (stdVec p) (stdVec q) r = zpolyEval α (f p.1 q.1 r.1))
    (p q r : Fin 4) : c.basisBracket p q r = zpolyEval α (skewBB f p q r) := by
  unfold skewBB; split_ifs with h1 h2
  · rw [← c.bracket_stdVec]; exact h p q h1 r
  · rw [c.basisBracket_skew, Pi.neg_apply, zpolyEval_neg, ← c.bracket_stdVec, h q p h2 r]
  · have : p = q := Fin.ext (by omega); subst this; simp [c.basisBracket_self, zpolyEval]
private lemma bbT4_ok {K : Type*} [Field K] (α : K) (p q r : Fin 4) :
    (type4Struct α 0 1).basisBracket p q r = zpolyEval α (bbT4 p q r) := by
  refine skewBB_ok α _ _ (fun p q h r ↦ ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd h (by decide) |
    (fin_cases r <;> simp [StructConst4.bracket_apply, zpolyEval, stdVec_apply])
private lemma bbT1_ok {K : Type*} [Field K] (p q r : Fin 4) :
    (type1Struct (1 : K) 1 1 2).basisBracket p q r = zpolyEval (0 : K) (bbT1 p q r) := by
  refine skewBB_ok (0 : K) _ _ (fun p q h r ↦ ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd h (by decide) |
    (fin_cases r <;> simp [StructConst4.bracket_apply, zpolyEval, stdVec_apply])
  norm_num
private lemma bbT3_ok {K : Type*} [Field K] (p q r : Fin 4) :
    (type3Struct (1 : K) 1 1 1).basisBracket p q r = zpolyEval (0 : K) (bbT3 p q r) := by
  refine skewBB_ok (0 : K) _ _ (fun p q h r ↦ ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd h (by decide) |
    (fin_cases r <;> simp [StructConst4.bracket_apply, zpolyEval, stdVec_apply])
private lemma bbT5_ok {K : Type*} [Field K] (p q r : Fin 4) :
    (type5Struct (1 : K) 1 1).basisBracket p q r = zpolyEval (0 : K) (bbT5 p q r) := by
  refine skewBB_ok (0 : K) _ _ (fun p q h r ↦ ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd h (by decide) |
    (fin_cases r <;> simp [StructConst4.bracket_apply, zpolyEval, stdVec_apply])
private lemma bbT6_ok {K : Type*} [Field K] (p q r : Fin 4) :
    (type6Struct (1 : K) 1 1 1).basisBracket p q r = zpolyEval (0 : K) (bbT6 p q r) := by
  refine skewBB_ok (0 : K) _ _ (fun p q h r ↦ ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd h (by decide) |
    (fin_cases r <;> simp [StructConst4.bracket_apply, zpolyEval, stdVec_apply])
  norm_num
private lemma hw_w2 : checkWords 1 (-2) 4 = true ∧ checkWords 2 (-2) 17 = true ∧
    checkWords 3 (-2) 28 = true ∧ checkWords 4 (-2) 22 = true ∧
    checkWords 5 (-2) 8 = true ∧ checkWords 6 (-2) 1 = true := by decide
private lemma hw_w3 : checkWords 1 (-3) 6 = true ∧ checkWords 2 (-3) 28 = true ∧
    checkWords 3 (-3) 53 = true ∧ checkWords 4 (-3) 52 = true ∧ checkWords 5 (-3) 28 = true ∧
    checkWords 6 (-3) 8 = true ∧ checkWords 7 (-3) 1 = true := by decide
private lemma kerDim_cod_zero {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    {m : ℕ} {w : ℤ} (hcod : spaceDim S m w = 0) : kerDim S (m + 1) w = spaceDim S (m + 1) w := by
  have : IsEmpty (SuperWord S.deg m w) :=
    Fintype.card_eq_zero_iff.mp (spaceDim_eq_card S m w ▸ hcod)
  rw [kerDim_succ, spaceDim_eq_card,
    LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ ↦ funext isEmptyElim), finrank_top,
    Module.finrank_pi]
private lemma kerDim_dom_zero {K : Type*} [Field K] (S : ZGradedLieSuper K 20)
    {m : ℕ} {w : ℤ} (hdom : spaceDim S (m + 1) w = 0) : kerDim S (m + 1) w = 0 := by
  have : IsEmpty (SuperWord S.deg (m + 1) w) :=
    Fintype.card_eq_zero_iff.mp (spaceDim_eq_card S (m + 1) w ▸ hdom)
  rw [kerDim_succ]; exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
private lemma betti_of_ker {K : Type*} [Field K] (S : ZGradedLieSuper K 20) {m d k₀ k₁ : ℕ} {w : ℤ}
    (hk₀ : kerDim S m w = k₀) (hs₁ : spaceDim S (m + 1) w = d) (hk₁ : kerDim S (m + 1) w = k₁) :
    betti S m w = k₀ - (d - k₁) := by rw [betti_eq_sub_kerDim, hk₀, hs₁, hk₁]
private lemma wtNeg2_of_certs {K : Type*} [Field K] (α : K) (c : StructConst4 K) (hc : c.IsJacobi)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r))
    (okDiag : ZPoly → Bool) (hok : ∀ p, okDiag p = true → zpolyEval α p ≠ 0)
    {r₁ r₂ r₃ r₄ r₅ : ℕ} {c₁ c₂ c₃ c₄ c₅ : Cert}
    (h₁ : checkCert 1 (-2) 4 17 r₁ bb okDiag c₁ = true)
    (h₂ : checkCert 2 (-2) 17 28 r₂ bb okDiag c₂ = true)
    (h₃ : checkCert 3 (-2) 28 22 r₃ bb okDiag c₃ = true)
    (h₄ : checkCert 4 (-2) 22 8 r₄ bb okDiag c₄ = true)
    (h₅ : checkCert 5 (-2) 8 1 r₅ bb okDiag c₅ = true) :
    let S := extendedSuper c hc
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 17 - r₁ ∧ kerDim S 3 (-2) = 28 - r₂ ∧
      kerDim S 4 (-2) = 22 - r₃ ∧ kerDim S 5 (-2) = 8 - r₄ ∧ kerDim S 6 (-2) = 1 - r₅) ∧
    (betti S 1 (-2) = 4 - (17 - (17 - r₁)) ∧ betti S 2 (-2) = (17 - r₁) - (28 - (28 - r₂)) ∧
      betti S 3 (-2) = (28 - r₂) - (22 - (22 - r₃)) ∧ betti S 4 (-2) = (22 - r₃) - (8 - (8 - r₄)) ∧
      betti S 5 (-2) = (8 - r₄) - (1 - (1 - r₅)) ∧ betti S 6 (-2) = 1 - r₅) := by
  intro S; rcases extendedSuper_spaceDim_wtNeg2 c hc with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rcases hw_w2 with ⟨w1, w2, w3, w4, w5, w6⟩
  have kd := kerDim_succ_of_cert α c hc bb hbb okDiag hok
  have k1 := (kerDim_cod_zero S s0).trans s1; have k2 := kd 1 (-2) 4 17 r₁ s1 s2 w1 w2 c₁ h₁
  have k3 := kd 2 (-2) 17 28 r₂ s2 s3 w2 w3 c₂ h₂; have k4 := kd 3 (-2) 28 22 r₃ s3 s4 w3 w4 c₃ h₃
  have k5 := kd 4 (-2) 22 8 r₄ s4 s5 w4 w5 c₄ h₄; have k6 := kd 5 (-2) 8 1 r₅ s5 s6 w5 w6 c₅ h₅
  exact ⟨⟨k1, k2, k3, k4, k5, k6⟩, betti_of_ker S k1 s2 k2, betti_of_ker S k2 s3 k3,
    betti_of_ker S k3 s4 k4, betti_of_ker S k4 s5 k5, betti_of_ker S k5 s6 k6,
    betti_of_ker S k6 s7 (kerDim_dom_zero S s7)⟩
private lemma wtNeg3_of_certs {K : Type*} [Field K] (α : K) (c : StructConst4 K) (hc : c.IsJacobi)
    (bb : Fin 4 → Fin 4 → Fin 4 → ZPoly)
    (hbb : ∀ p q r, c.basisBracket p q r = zpolyEval α (bb p q r))
    (okDiag : ZPoly → Bool) (hok : ∀ p, okDiag p = true → zpolyEval α p ≠ 0)
    {r₁ r₂ r₃ r₄ r₅ r₆ : ℕ} {c₁ c₂ c₃ c₄ c₅ c₆ : Cert}
    (h₁ : checkCert 1 (-3) 6 28 r₁ bb okDiag c₁ = true)
    (h₂ : checkCert 2 (-3) 28 53 r₂ bb okDiag c₂ = true)
    (h₃ : checkCert 3 (-3) 53 52 r₃ bb okDiag c₃ = true)
    (h₄ : checkCert 4 (-3) 52 28 r₄ bb okDiag c₄ = true)
    (h₅ : checkCert 5 (-3) 28 8 r₅ bb okDiag c₅ = true)
    (h₆ : checkCert 6 (-3) 8 1 r₆ bb okDiag c₆ = true) :
    let S := extendedSuper c hc
    (kerDim S 1 (-3) = 6 ∧ kerDim S 2 (-3) = 28 - r₁ ∧ kerDim S 3 (-3) = 53 - r₂ ∧
      kerDim S 4 (-3) = 52 - r₃ ∧ kerDim S 5 (-3) = 28 - r₄ ∧ kerDim S 6 (-3) = 8 - r₅ ∧
      kerDim S 7 (-3) = 1 - r₆) ∧
    (betti S 1 (-3) = 6 - (28 - (28 - r₁)) ∧ betti S 2 (-3) = (28 - r₁) - (53 - (53 - r₂)) ∧
      betti S 3 (-3) = (53 - r₂) - (52 - (52 - r₃)) ∧
      betti S 4 (-3) = (52 - r₃) - (28 - (28 - r₄)) ∧
      betti S 5 (-3) = (28 - r₄) - (8 - (8 - r₅)) ∧ betti S 6 (-3) = (8 - r₅) - (1 - (1 - r₆)) ∧
      betti S 7 (-3) = 1 - r₆) := by
  intro S; rcases extendedSuper_spaceDim_wtNeg3 c hc with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩
  rcases hw_w3 with ⟨w1, w2, w3, w4, w5, w6, w7⟩
  have kd := kerDim_succ_of_cert α c hc bb hbb okDiag hok
  have k1 := (kerDim_cod_zero S s0).trans s1; have k2 := kd 1 (-3) 6 28 r₁ s1 s2 w1 w2 c₁ h₁
  have k3 := kd 2 (-3) 28 53 r₂ s2 s3 w2 w3 c₂ h₂; have k4 := kd 3 (-3) 53 52 r₃ s3 s4 w3 w4 c₃ h₃
  have k5 := kd 4 (-3) 52 28 r₄ s4 s5 w4 w5 c₄ h₄; have k6 := kd 5 (-3) 28 8 r₅ s5 s6 w5 w6 c₅ h₅
  have k7 := kd 6 (-3) 8 1 r₆ s6 s7 w6 w7 c₆ h₆
  exact ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, betti_of_ker S k1 s2 k2, betti_of_ker S k2 s3 k3,
    betti_of_ker S k3 s4 k4, betti_of_ker S k4 s5 k5, betti_of_ker S k5 s6 k6,
    betti_of_ker S k6 s7 k7, betti_of_ker S k7 s8 (kerDim_dom_zero S s8)⟩
private def c_t4_w2_m1 : Cert := mkC [3,0,2,1] [7,11,3,2] [] [0,1,5,9,12,13,14,16,4,8,10,2,3] [0,
  1,5,9,12,13,14,16] [[[3,0,-1],[4,1]],[[2,0,1],[8,1]],[[2,1],[10,1]],[[2,1],[15,1]],[[3,-1],[6,
  1],[11,-1]]]
private def c_t4_w2_m2 : Cert := mkC [4,3,15,0,5,8,14,9,12,13,1] [16,3,7,2,20,0,11,1,19,5] [[[1,
  1],[6,1],[11,1]]] [8,9,12,21,23,26,27,10,18,22,5,15,25,0,14,4,17] [8,9,12,21,23,26,27] [[[5,1],
  [10,1]],[[5,-1],[18,1]],[[5,0,-1],[22,1]],[[5,-1],[24,1]],[[0,-1],[15,1],[20,-1]],[[1,1],[19,
  -1],[25,1]],[[0,-1],[2,0,1],[13,1],[20,0,-2]],[[1,2,-1],[6,0,-1],[11,0,-1],[14,-2]],[[1,0,1],[4,
  -2],[6,0,1],[11,0,1],[19,2]],[[1,0,-1],[6,0,-1],[11,0,1],[17,-2],[19,2]]]
private def c_t4_w2_m3 : Cert := mkC [0,26,27,5,19,4,14,23,22,8,9,18,17,12,10] [3,8,13,1,7,0,18,5,
  4,6] [[[5,1],[11,1]],[[1,1],[6,-1],[12,1]],[[0,-1],[2,1],[7,1],[18,1]],[[8,-1],[19,1]],[[1,1,1],
  [4,-2],[6,1],[12,1,1],[15,1]]] [10,14,21,13,1,9,16] [10,14,21] [[[13,-1],[20,1]],[[1,1],[4,-1],
  [12,1],[17,1]],[[5,0,1],[9,-2],[11,0,1]],[[5,2,-1],[11,-2,-1],[16,-2]]]
private def c_t4_w2_m4 : Cert := mkC [13,1,16,14,10,9,21] [4,3,2,5,1,0] [[[5,0,1],[7,1]]] [6] [6]
  []
private def c_t4_w2_m5 : Cert := mkIC [6] [0] [] [] [] []
private def c_t4_w3_m1 : Cert := mkC [3,1,4,0,2,5] [9,3,5,1,4] [[[9,1],[11,1]]] [0,2,12,14,18,19,
  20,22,25,6,7,10,15,16,21,23,24,8,13,1,17,3] [0,2,12,14,18,19,20,22,25] [[[4,0,1],[6,1]],[[3,-1],
  [7,1]],[[5,-1],[10,1]],[[5,0,1],[15,1]],[[1,-1],[16,1]],[[1,1],[21,1]],[[4,-1],[23,1]],[[4,0,1],
  [24,1]],[[1,-1],[4,-1],[8,1]],[[1,1],[4,0,1],[13,1]],[[1,1],[4,1],[26,1]],[[3,-1],[5,1],[17,1]],
  [[3,1],[5,1],[27,1]]]
private def c_t4_w3_m2 : Cert := mkC [27,21,24,7,13,16,26,3,6,19,25,22,20,12,14,18,23,15,0,2,1,5]
  [37,9,47,3,1,4,21,5,26,15,20,17,8,0,2,6] [[[4,1],[11,1]],[[3,1],[5,1],[27,1]],[[0,1],[7,1],[15,
  1]],[[15,-1],[17,-1],[20,1],[51,1]],[[23,1],[26,1]],[[5,0,1],[25,1]]] [12,14,19,29,32,35,38,40,
  45,49,52,13,16,24,30,42,48,22,28,39,6,41,44,31,23,43,21,1,7,18,0] [12,14,19,29,32,35,38,40,45,
  49,52] [[[6,1],[13,1]],[[8,1],[16,1]],[[0,1],[24,1]],[[6,1],[30,1]],[[6,1],[42,1]],[[8,0,1],[48,
  1]],[[0,-1],[2,0,-1],[22,1]],[[6,-1],[8,0,-1],[28,1]],[[6,-1],[8,0,-1],[39,1]],[[6,1],[8,1],[50,
  1]],[[0,1],[17,0,1],[41,1]],[[2,0,1],[20,0,1],[44,1]],[[4,0,1],[11,0,1],[23,-1],[31,1]],[[21,0,
  -1],[23,-1],[26,-1],[34,1]],[[2,-1],[15,-1],[17,1],[43,1]],[[1,-1],[4,-1],[21,-1],[36,1],[47,
  -1]],[[1,-1],[4,1],[9,-1],[11,1],[26,-1],[33,1]],[[0,1],[2,1],[7,1],[10,1],[15,0,1],[17,0,1],
  [20,1,-1],[51,1,-1]],[[15,0,-1],[17,0,-1],[18,-2],[20,0,1],[51,0,1]],[[0,-2],[2,-2],[15,0,-1],
  [17,0,-1],[20,-2,1],[46,-2],[51,0,1]]]
private def c_t4_w3_m3 : Cert := mkC [31,23,7,21,1,15,18,35,44,13,22,41,50,39,0,48,45,49,6,42,38,
  40,14,28,12,29,8,19,32] [3,40,25,15,5,11,14,44,12,21,1,9,24,7,4,22,13,23,2,10,6,8] [[[23,1],[28,
  1]],[[0,1],[2,1]],[[8,1],[20,1]],[[4,-1],[9,-1],[36,1]],[[2,-1],[10,-1],[13,1],[21,-1],[24,1],
  [29,1]],[[13,-1],[38,1]],[[9,0,-1],[12,-1],[14,0,1],[36,0,1],[37,1],[44,0,-2]]] [16,18,27,30,45,
  47,50,51,42,33,39,41,17,31,43,22,46,26,6,32,35,0,1] [16,18,27,30,45,47,50,51] [[[23,-1],[42,1]],
  [[6,1],[20,1],[33,1]],[[1,1],[4,1],[12,-1],[39,1],[44,-1]],[[2,0,-1],[13,0,1],[22,-1],[24,0,1],
  [41,1]],[[6,1],[8,1,-1],[17,1],[20,1,-1],[23,0,2],[28,0,2]],[[6,-2],[8,-1],[20,-1,1],[23,0,-2],
  [28,0,-2],[31,1]],[[0,-1],[2,-1],[13,1],[22,-1],[38,-1],[43,1]],[[0,-1],[2,-1],[7,-1],[10,-1],
  [13,2],[22,-1],[38,-1],[49,1]],[[8,0,-1],[20,0,1],[23,0,-2],[46,2]],[[8,0,1],[20,0,1],[23,0,-2],
  [26,2],[28,0,-2]],[[6,-2],[8,-2,1],[20,0,1],[23,-2,-2],[28,0,-2],[48,2]],[[2,0,1],[7,-2],[10,0,
  -1],[13,2,-1],[21,0,-1],[24,0,-1],[29,0,-1],[32,2],[38,-2]],[[0,-2],[2,-2,1],[10,-2,1],[13,2,
  -1],[21,0,1],[24,0,-1],[29,0,-1],[35,2],[38,-2]],[[0,2],[2,0,-1],[7,2],[10,0,-1],[13,-2,1],[19,
  2],[21,0,-1],[24,0,1],[29,0,1],[38,2]],[[1,0,-3],[4,0,-3],[9,0,2,-2],[11,0,0,-3],[12,2,-2],[14,
  0,-2,2],[34,0,-3],[36,0,1,2],[37,-2,2],[44,0,4,-4]]]
private def c_t4_w3_m4 : Cert := mkC [1,50,51,23,20,17,6,0,7,22,31,32,16,47,26,2,18,41,30,33,27]
  [9,14,19,7,4,1,12,3,5,6,23,24,2,11,10] [[[5,-1],[13,1]],[[2,1],[11,1],[17,1]],[[3,-1],[5,1,-1],
  [6,-1],[8,1],[13,-1,1],[24,1]],[[14,-1],[25,1]],[[10,0,1],[21,1]],[[11,-2],[22,1]]] [16,20,27,
  19,1,15,0] [16,20,27] [[[19,-1],[26,1]],[[1,-1],[4,-1],[7,1],[10,-1],[18,1],[23,1]],[[2,0,1],
  [11,0,1],[15,-2],[17,0,1]],[[0,-2],[2,-2,1],[11,-2,1],[17,2,1],[22,2]]]
private def c_t4_w3_m5 : Cert := mkC [19,0,1,20,16,15,27] [4,2,3,5,1,0] [[[5,0,1],[7,1]]] [6] [6]
  []
private def c_t4_w3_m6 : Cert := mkIC [6] [0] [] [] [] []
private def c_t1_w2_m1 : Cert := mkIC [2,3,0,1] [3,2,11,10] [] [0,1,4,5,8,9,12,13,16,14,15,2,3]
  [0,1,4,5,8,9,12,13,16] [[11,-1,14,1],[10,-1,11,-1,15,1],[2,-1,3,-1,7,1,10,-1],[3,-1,6,1,10,1,11,
  -1]]
private def c_t1_w2_m2 : Cert := mkIC [6,2,0,1,4,5,12,13,8,9,10,11] [3,2,11,6,20,15,4,5,0,1] [[1,
  1,6,1,7,1,11,-1],[1,2,5,1,6,2,7,1,10,1,11,-2]] [12,21,22,23,26,27,8,9,13,14,17,18,24,25,7,0]
  [12,21,22,23,26,27] [[0,-1,4,-1,8,1],[1,-1,5,-1,9,1],[0,-1,4,-1,13,1],[1,-1,5,-1,14,1],[0,-1,4,
  -2,17,1],[1,-1,5,-2,18,1],[0,1,1,1,5,-1,24,1],[0,1,1,2,4,-1,5,-1,25,1],[0,-1,1,-1,6,-1,7,-1,11,
  1,15,1,16,1,20,-1],[0,-1,1,-1,4,-1,5,-1,6,-1,10,-1,11,1,15,1,19,1,20,-1]]
private def c_t1_w2_m3 : Cert := mkIC [6,0,1,17,13,22,23,26,27,5,4,9,8,7] [3,7,2,0,17,9,10,8,13,
  1] [[1,2,12,1],[1,-1,5,1,10,-1],[0,-1,4,1,17,-1],[0,3,1,10,2,2,3,1,4,-3,5,-6,6,1,7,-2,10,6,12,2,
  17,3]] [21,15,16,14,19,8,11,9] [21] [[9,-3,15,1],[10,-3,16,1],[8,-1,13,-1,14,1],[8,-1,13,-1,19,
  1],[8,-1,13,-2,20,1],[0,-1,1,-2,4,1,5,1,11,1,12,-1,17,-1],[0,3,1,5,4,-2,5,-3,9,1,10,3,12,1,17,1,
  18,1]]
private def c_t1_w2_m4 : Cert := mkIC [15,19,13,4,0,16,21] [0,5,4,3,2,1,6] [] [7] [] [[6,-3,7,1]]
private def c_t1_w2_m5 : Cert := mkIC [7] [0] [] [] [] []
private def c_t3_w2_m1 : Cert := mkIC [2,3,0,1] [3,0,11] [[0,1,2,1]] [8,9,10,16,1,3,4,0,12,13,14,
  15,2] [8,9,10,16] [[0,1,1,1],[3,-1,7,1],[0,-1,4,1],[0,1,5,1],[11,1,12,1],[11,-1,13,1],[11,-1,14,
  1],[11,-1,15,1],[2,-1,6,1,11,-1]]
private def c_t3_w2_m2 : Cert := mkIC [2,10,12,13,3,14,8,1,0,4] [3,2,4,5,0,6,22] [[5,-1,18,1],[5,
  1,9,1,18,-2],[0,-1,6,1,20,1,22,1]] [12,21,26,27,13,14,23,24,1,15,11,25,8,17,10,7,16,0] [12,21,
  26,27] [[4,-1,13,1],[5,-1,14,1],[22,1,23,1],[22,1,24,1],[0,1,1,1,22,-1],[6,-1,15,1,22,-1],[9,-1,
  11,1,18,1,20,-1],[4,-1,5,-1,22,1,25,1],[4,-1,5,-1,8,1,18,1,22,-1],[4,-1,5,-1,9,-1,17,1,18,2,22,
  -1],[0,-1,2,-1,3,1,5,2,10,1,18,-1,20,1,22,1],[0,4,2,1,5,-1,6,-3,7,1,9,-2,18,3,20,-3,22,-4],[0,4,
  2,1,5,-1,6,-3,9,-1,16,1,18,2,20,-3,22,-4],[0,-1,2,-1,3,1,4,-1,5,1,9,1,18,-2,19,1,20,1,22,1]]
private def c_t3_w2_m3 : Cert := mkIC [12,26,27,9,17,10,22,23,6,8,25,4,0,7,5] [14,8,13,1,0,2,9,16,
  3] [[1,-1,12,1],[2,1,7,1],[10,1,16,-1],[2,2,3,-1,7,2,10,1,11,1],[1,-1,2,-1,5,1,7,-1,10,-1],[1,
  -1,2,-7,3,3,5,2,6,1,7,-6,10,-4,11,-2,12,-1]] [21,13,14,15,11,12,0] [21] [[13,-1,19,1],[14,-1,20,
  1],[9,-1,10,-1,15,1,16,1],[9,-1,10,1,11,-1,16,-2,17,1],[0,1,1,1,10,1,12,-1,16,-1,18,1],[0,-1,1,
  -1,4,1,5,1,9,-1,10,1,16,-2]]
private def c_t3_w2_m4 : Cert := mkIC [4,10,15,0,14,13,21] [3,1,0,2,4,6] [[4,-1,5,1,6,1]] [6] []
  [[6,-1,7,1]]
private def c_t3_w2_m5 : Cert := mkIC [6] [0] [] [] [] []
private def c_t5_w2_m1 : Cert := mkIC [2,0,1,3] [3,6,2,0] [] [8,9,10,15,16,1,3,4,0,11,12,13,2] [8,
  9,10,15,16] [[0,1,1,1],[3,-1,7,1],[0,-1,4,1],[0,1,5,1],[2,1,6,-1,11,1],[2,-1,6,1,12,1],[2,1,6,
  -1,13,1],[2,1,6,-1,14,1]]
private def c_t5_w2_m2 : Cert := mkIC [2,12,13,11,3,0,1,4,8,10] [3,4,5,6,0,7,8,16,22] [[3,1,5,1,7,
  -1,10,1]] [12,21,26,27,13,14,23,24,1,15,18,25,11,6,17,9,4,7] [12,21,26,27] [[4,-1,13,1],[5,-1,
  14,1],[22,1,23,1],[22,1,24,1],[0,1,1,1,22,-1],[6,-1,15,1,22,-1],[8,1,18,1,22,-1],[4,-1,5,-1,25,
  1],[0,-1,6,1,11,1,22,1],[0,-1,6,1,20,1,22,1],[7,-1,8,-1,16,1,17,1],[7,-1,8,1,9,1,16,1,22,-1],[4,
  -1,5,-1,7,1,10,-1,16,-1,19,1],[0,2,2,2,3,-3,5,-3,7,1,8,-2,10,-3,16,-2]]
private def c_t5_w2_m3 : Cert := mkIC [27,12,26,9,17,7,22,23,5,8,4,0,13,6,11] [13,14,8,1,0,7,17,
  11,9,6,15,3] [[2,1,7,1,15,1],[1,-1,3,1,6,-1,12,1],[2,-1,3,1,4,1,7,-1,17,-1]] [21,13,14,16,10,0,
  4] [21] [[13,-1,19,1],[14,-1,20,1],[9,1,16,1],[9,2,10,1,15,-1],[0,1,1,1,12,-1,18,1],[4,1,5,1,11,
  1,17,-1]]
private def c_t5_w2_m4 : Cert := mkIC [14,21,4,9,13,0] [4,5,3,2,6,0] [] [0,6] [] [[0,1,1,1],[6,-1,
  7,1]]
private def c_t5_w2_m5 : Cert := mkIC [] [] [] [0] [0] []
private def c_t6_w2_m1 : Cert := mkIC [0,1,2] [6,2,3] [] [0,1,10,16,4,5,7,8,9,12,13,3,11,6] [0,1,
  10,16] [[3,-1,4,1],[3,-1,5,1],[3,-1,7,1],[2,1,8,1],[2,1,9,1],[3,-1,12,1],[3,-1,13,1],[3,1,15,1],
  [2,1,6,-1,11,1],[2,2,6,-1,14,1]]
private def c_t6_w2_m2 : Cert := mkIC [4,12,3,8,2,11,7,0,1,6,10,13] [19,4,5,0,1,6,14,10,23,18]
  [[5,1,7,1,10,-1],[10,-1,19,-1,22,1,23,2]] [12,21,26,27,8,9,11,20,24,25,3,15,17,2,13,4] [12,21,
  26,27] [[0,-1,8,1],[1,-1,9,1],[1,1,6,1,11,1],[6,2,18,1,20,1],[0,1,18,1,24,1],[4,-1,14,-1,25,1],
  [1,-1,3,1,6,1,18,1],[0,-1,6,-2,15,1,18,-1],[0,-2,1,2,17,1,18,-1],[2,1,5,2,10,-1,14,-1,23,-1],[4,
  -2,5,2,13,1,14,-1,22,1,23,-1],[4,1,5,-2,7,-2,10,2,14,2,16,1,19,-1,23,1]]
private def c_t6_w2_m3 : Cert := mkIC [12,27,13,23,2,17,26,3,9,15,4,24,1,18,0] [19,13,4,5,7,0,8,1,
  9,15] [[2,1,7,1],[1,-1,12,1],[9,-2,10,1],[6,1,9,4,10,-2,15,1],[1,1,3,1,6,1,9,4,10,-3,12,1]] [14,
  20,19,4,2,16,0] [] [[8,-1,14,1],[8,-2,20,1],[13,-2,19,1,21,1],[2,2,4,-1,7,2,17,1],[2,1,5,1,7,1,
  11,1],[9,-1,10,1,15,-1,16,1],[0,1,1,2,9,2,10,-1,12,-2,15,1,18,1]]
private def c_t6_w2_m4 : Cert := mkIC [19,20,0,4,8,2] [5,4,2,3,6,0] [] [0,6] [] [[0,-1,1,1],[6,1,
  7,1]]
private def c_t6_w2_m5 : Cert := mkIC [] [] [] [0] [0] []
end CertificateData

/-! ### Weight `-2` Homology, 5-Class Separation, and Table 3 Refutation -/

section WeightNeg2
variable {K : Type*} [Field K]
private lemma t4_nz {c231 c244 : K} (hc244 : c244 ≠ 0) (hc231 : c231 ≠ 0)
    (hα2 : c231 + 2 * c244 ^ 2 ≠ 0) : c231 / c244 ^ 2 ≠ 0 ∧ c231 / c244 ^ 2 + 2 ≠ 0 := by
  have hsq : c244 ^ 2 ≠ 0 := pow_ne_zero 2 hc244
  exact ⟨div_ne_zero hc231 hsq,
    by rw [div_add' _ _ _ hsq]; exact div_ne_zero (by simpa [mul_comm] using hα2) hsq⟩
private lemma t2_nz {c143 c144 : K} (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0)
    (hD2 : c144 ^ 2 - 4 * c143 ≠ 0) :
    -(c144 ^ 2 + 4 * c143) / c144 ^ 2 ≠ 0 ∧ -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 ≠ 0 := by
  have hsq : c144 ^ 2 ≠ 0 := pow_ne_zero 2 hc144
  exact ⟨div_ne_zero (neg_ne_zero.mpr hD) hsq,
    by rw [div_add' _ _ _ hsq]; exact div_ne_zero (by convert hD2 using 1; ring) hsq⟩

/-- Exact weight `-2` homology of `type4Struct α 0 1` (`(2 : K) ≠ 0`, `α ≠ 0`, `α + 2 ≠ 0`):
`KerD = [4, 13, 17, 7, 1, 0]`, `Bett = [0, 2, 2, 0, 0, 0]`. -/
theorem extendedSuper_wtNeg2_type4_zero_one (α : K) (h2 : (2 : K) ≠ 0) (hα : α ≠ 0)
    (hα2 : α + 2 ≠ 0) :
    let S := extendedSuper (type4Struct α 0 1) (type4_isJacobi α 0 1)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 17 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 1 ∧ kerDim S 6 (-2) = 0) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 2 ∧ betti S 3 (-2) = 2 ∧
      betti S 4 (-2) = 0 ∧ betti S 5 (-2) = 0 ∧ betti S 6 (-2) = 0) :=
  wtNeg2_of_certs α (type4Struct α 0 1) (type4_isJacobi α 0 1) bbT4 (bbT4_ok α) okT4w2
    (okT4w2_ne h2 hα hα2) (r₁ := 4) (r₂ := 11) (r₃ := 15) (r₄ := 7) (r₅ := 1)
    (c₁ := c_t4_w2_m1) (c₂ := c_t4_w2_m2) (c₃ := c_t4_w2_m3) (c₄ := c_t4_w2_m4) (c₅ := c_t4_w2_m5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact weight `-2` homology of generic Type 4 (`c244 ≠ 0`, `c231 ≠ 0`, `c231 + 2 * c244 ^ 2 ≠ 0`)
over any field `K` with `(2 : K) ≠ 0`. -/
theorem extendedSuper_wtNeg2_type4 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc244 : c244 ≠ 0) (hc231 : c231 ≠ 0) (hα2 : c231 + 2 * c244 ^ 2 ≠ 0) :
    let S := extendedSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 17 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 1 ∧ kerDim S 6 (-2) = 0) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 2 ∧ betti S 3 (-2) = 2 ∧
      betti S 4 (-2) = 0 ∧ betti S 5 (-2) = 0 ∧ betti S 6 (-2) = 0) := by
  have ⟨hα, hα2'⟩ := t4_nz hc244 hc231 hα2
  simpa only [extendedSuper_type4_kerDim_eq_zero_one c231 c234 c244 h2 hc244,
    extendedSuper_type4_betti_eq_zero_one c231 c234 c244 h2 hc244] using
    extendedSuper_wtNeg2_type4_zero_one (c231 / c244 ^ 2) h2 hα hα2'

/-- Exact weight `-2` homology of generic Type 2 over any field `K` with `(2 : K) ≠ 0`. -/
theorem extendedSuper_wtNeg2_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0)
    (hD2 : c144 ^ 2 - 4 * c143 ≠ 0) :
    let S := extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 17 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 1 ∧ kerDim S 6 (-2) = 0) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 2 ∧ betti S 3 (-2) = 2 ∧
      betti S 4 (-2) = 0 ∧ betti S 5 (-2) = 0 ∧ betti S 6 (-2) = 0) := by
  have ⟨hα, hα2⟩ := t2_nz hc144 hD hD2
  simpa only [extendedSuper_type2_kerDim_eq_zero_one c143 c144 c234 c244 h2 hc144 hA,
    extendedSuper_type2_betti_eq_zero_one c143 c144 c234 c244 h2 hc144 hA] using
    extendedSuper_wtNeg2_type4_zero_one (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) h2 hα hα2

/-- Exact weight `-2` homology of the generic Type 1 witness `(1, 1, 1, 2)` (`[CharZero K]`):
`KerD = [4, 13, 16, 8, 1, 0]`, `Bett = [0, 1, 2, 1, 0, 0]`. -/
theorem extendedSuper_wtNeg2_type1 [CharZero K] :
    let S := extendedSuper (type1Struct (1 : K) 1 1 2) (type1_isJacobi 1 1 1 2)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 16 ∧
      kerDim S 4 (-2) = 8 ∧ kerDim S 5 (-2) = 1 ∧ kerDim S 6 (-2) = 0) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 1 ∧ betti S 3 (-2) = 2 ∧
      betti S 4 (-2) = 1 ∧ betti S 5 (-2) = 0 ∧ betti S 6 (-2) = 0) :=
  wtNeg2_of_certs (0 : K) _ (type1_isJacobi 1 1 1 2) bbT1 bbT1_ok okConst okConst_ne
    (r₁ := 4) (r₂ := 12) (r₃ := 14) (r₄ := 7) (r₅ := 1)
    (c₁ := c_t1_w2_m1) (c₂ := c_t1_w2_m2) (c₃ := c_t1_w2_m3) (c₄ := c_t1_w2_m4) (c₅ := c_t1_w2_m5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact weight `-2` homology of the generic Type 3 witness `(1, 1, 1, 1)` (`[CharZero K]`):
`KerD = [4, 13, 18, 7, 1, 0]`, `Bett = [0, 3, 3, 0, 0, 0]`. -/
theorem extendedSuper_wtNeg2_type3 [CharZero K] :
    let S := extendedSuper (type3Struct (1 : K) 1 1 1) (type3_isJacobi 1 1 1 1 one_ne_zero)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 18 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 1 ∧ kerDim S 6 (-2) = 0) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 3 ∧ betti S 3 (-2) = 3 ∧
      betti S 4 (-2) = 0 ∧ betti S 5 (-2) = 0 ∧ betti S 6 (-2) = 0) :=
  wtNeg2_of_certs (0 : K) _ (type3_isJacobi 1 1 1 1 one_ne_zero) bbT3 bbT3_ok okConst okConst_ne
    (r₁ := 4) (r₂ := 10) (r₃ := 15) (r₄ := 7) (r₅ := 1)
    (c₁ := c_t3_w2_m1) (c₂ := c_t3_w2_m2) (c₃ := c_t3_w2_m3) (c₄ := c_t3_w2_m4) (c₅ := c_t3_w2_m5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact weight `-2` homology of the generic Type 5 witness `(1, 1, 1)` (`[CharZero K]`):
`KerD = [4, 13, 18, 7, 2, 1]`, `Bett = [0, 3, 3, 1, 2, 1]`. -/
theorem extendedSuper_wtNeg2_type5 [CharZero K] :
    let S := extendedSuper (type5Struct (1 : K) 1 1) (type5_isJacobi 1 1 1)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 13 ∧ kerDim S 3 (-2) = 18 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 2 ∧ kerDim S 6 (-2) = 1) ∧
    (betti S 1 (-2) = 0 ∧ betti S 2 (-2) = 3 ∧ betti S 3 (-2) = 3 ∧
      betti S 4 (-2) = 1 ∧ betti S 5 (-2) = 2 ∧ betti S 6 (-2) = 1) :=
  wtNeg2_of_certs (0 : K) _ (type5_isJacobi 1 1 1) bbT5 bbT5_ok okConst okConst_ne
    (r₁ := 4) (r₂ := 10) (r₃ := 15) (r₄ := 6) (r₅ := 0)
    (c₁ := c_t5_w2_m1) (c₂ := c_t5_w2_m2) (c₃ := c_t5_w2_m3) (c₄ := c_t5_w2_m4) (c₅ := c_t5_w2_m5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact weight `-2` homology of the generic Type 6 witness `(1, 1, 1, 1)` (`[CharZero K]`):
`KerD = [4, 14, 16, 7, 2, 1]`, `Bett = [1, 2, 1, 1, 2, 1]`. -/
theorem extendedSuper_wtNeg2_type6 [CharZero K] :
    let S := extendedSuper (type6Struct (1 : K) 1 1 1) (type6_isJacobi 1 1 1 1)
    (kerDim S 1 (-2) = 4 ∧ kerDim S 2 (-2) = 14 ∧ kerDim S 3 (-2) = 16 ∧
      kerDim S 4 (-2) = 7 ∧ kerDim S 5 (-2) = 2 ∧ kerDim S 6 (-2) = 1) ∧
    (betti S 1 (-2) = 1 ∧ betti S 2 (-2) = 2 ∧ betti S 3 (-2) = 1 ∧
      betti S 4 (-2) = 1 ∧ betti S 5 (-2) = 2 ∧ betti S 6 (-2) = 1) :=
  wtNeg2_of_certs (0 : K) _ (type6_isJacobi 1 1 1 1) bbT6 bbT6_ok okConst okConst_ne
    (r₁ := 3) (r₂ := 12) (r₃ := 15) (r₄ := 6) (r₅ := 0)
    (c₁ := c_t6_w2_m1) (c₂ := c_t6_w2_m2) (c₃ := c_t6_w2_m3) (c₄ := c_t6_w2_m4) (c₅ := c_t6_w2_m5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Five-class separation at weight `-2`: over any characteristic-zero field `K`, the weight `-2`
Betti numbers separate the six generic families into `{Type 1}`, `{Type 2, Type 4}`, `{Type 3}`,
`{Type 5}`, and `{Type 6}`, while Type 2 `(1, 1, 3, 1)` is isomorphic to Type 4 `(-5, 0, 1)`. -/
theorem extended_wtNeg2_five_classes [CharZero K] :
    let h2 : (2 : K) ≠ 0 := by norm_num
    let L1 := Type1Lie (1 : K) 1 1 2; let L2 := Type2Lie (1 : K) 1 3 1 h2 one_ne_zero
    let L3 := Type3Lie (1 : K) 1 1 1 one_ne_zero; let L4 := Type4Lie (-5 : K) 0 1
    let L5 := Type5Lie (1 : K) 1 1; let L6 := Type6Lie (1 : K) 1 1 1
    Nonempty (L2 ≃ₗ⁅K⁆ L4) ∧
    IsEmpty (L1 ≃ₗ⁅K⁆ L4) ∧ IsEmpty (L1 ≃ₗ⁅K⁆ L3) ∧ IsEmpty (L1 ≃ₗ⁅K⁆ L5) ∧
    IsEmpty (L1 ≃ₗ⁅K⁆ L6) ∧ IsEmpty (L4 ≃ₗ⁅K⁆ L3) ∧ IsEmpty (L4 ≃ₗ⁅K⁆ L5) ∧
    IsEmpty (L4 ≃ₗ⁅K⁆ L6) ∧ IsEmpty (L3 ≃ₗ⁅K⁆ L5) ∧ IsEmpty (L3 ≃ₗ⁅K⁆ L6) ∧
    IsEmpty (L5 ≃ₗ⁅K⁆ L6) := by
  intro h2 L1 L2 L3 L4 L5 L6
  have h1 := (extendedSuper_wtNeg2_type1 (K := K)).2
  have h4 := (extendedSuper_wtNeg2_type4_zero_one (-5 : K) h2 (by norm_num) (by norm_num)).2
  have h3 := (extendedSuper_wtNeg2_type3 (K := K)).2
  have h5 := (extendedSuper_wtNeg2_type5 (K := K)).2
  have h6 := (extendedSuper_wtNeg2_type6 (K := K)).2
  have h24 : L2 ≃ₗ⁅K⁆ L4 := by
    have e1 := type2_iso_type4 (1 : K) 1 3 1 h2 one_ne_zero (by norm_num)
    have e2 := type4_iso_zero_one (-(1 ^ 2 + 4 * 1) / (1 : K) ^ 2) (1 / (1 * 3 - 1)) 1 one_ne_zero
    rw [show (-(1 ^ 2 + 4 * 1) / (1 : K) ^ 2) / 1 ^ 2 = -5 by norm_num] at e2; exact e1.trans e2
  refine ⟨⟨h24⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨fun e ↦ by
      have := extendedSuper_betti_eq e h2 1 (-2); have := extendedSuper_betti_eq e h2 2 (-2)
      have := extendedSuper_betti_eq e h2 6 (-2); omega⟩

/-- Refutation of the printed weight `-2` upper-degree entries (`KerD_4 = 10` for all six types,
`KerD_6 = 1` for Types 1–4) in Table 3, witnessed over `ℚ` by generic representatives. -/
theorem table3_wt2_printed_false :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let S1 := extendedSuper (type1Struct (1 : ℚ) 1 1 2) (type1_isJacobi 1 1 1 2)
    let S2 := extendedSuper (type2Struct (1 : ℚ) 1 3 1) (type2_isJacobi 1 1 3 1 h2 one_ne_zero)
    let S3 := extendedSuper (type3Struct (1 : ℚ) 1 1 1) (type3_isJacobi 1 1 1 1 one_ne_zero)
    let S4 := extendedSuper (type4Struct (-5 : ℚ) 0 1) (type4_isJacobi (-5) 0 1)
    let S5 := extendedSuper (type5Struct (1 : ℚ) 1 1) (type5_isJacobi 1 1 1)
    let S6 := extendedSuper (type6Struct (1 : ℚ) 1 1 1) (type6_isJacobi 1 1 1 1)
    (kerDim S1 4 (-2) ≠ 10 ∧ kerDim S1 6 (-2) ≠ 1) ∧
    (kerDim S2 4 (-2) ≠ 10 ∧ kerDim S2 6 (-2) ≠ 1) ∧
    (kerDim S3 4 (-2) ≠ 10 ∧ kerDim S3 6 (-2) ≠ 1) ∧
    (kerDim S4 4 (-2) ≠ 10 ∧ kerDim S4 6 (-2) ≠ 1) ∧
    kerDim S5 4 (-2) ≠ 10 ∧ kerDim S6 4 (-2) ≠ 10 := by
  intro h2 S1 S2 S3 S4 S5 S6
  have h1 := (extendedSuper_wtNeg2_type1 (K := ℚ)).1
  have h2' := (extendedSuper_wtNeg2_type2 (1 : ℚ) 1 3 1 h2 one_ne_zero
    (by norm_num) (by norm_num) (by norm_num)).1
  have h3 := (extendedSuper_wtNeg2_type3 (K := ℚ)).1
  have h4 := (extendedSuper_wtNeg2_type4_zero_one (-5 : ℚ) h2 (by norm_num) (by norm_num)).1
  have h5 := (extendedSuper_wtNeg2_type5 (K := ℚ)).1
  have h6 := (extendedSuper_wtNeg2_type6 (K := ℚ)).1
  dsimp only [S1, S2, S3, S4, S5, S6]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, by omega, by omega⟩

/-! ### Weight `-3` Homology of Type 4 & Type 2 and Case 2 Refutations of Table 3 -/

/-- Exact weight `-3` homology of `type4Struct α 0 1` (`(2 : K) ≠ 0`, `(3 : K) ≠ 0`, `α ≠ 0`,
`α + 2 ≠ 0`): `KerD = [6, 22, 31, 23, 7, 1, 0]`, `Bett = [0, 0, 2, 2, 0, 0, 0]`. -/
theorem extendedSuper_wtNeg3_type4_zero_one (α : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hα : α ≠ 0) (hα2 : α + 2 ≠ 0) :
    let S := extendedSuper (type4Struct α 0 1) (type4_isJacobi α 0 1)
    (kerDim S 1 (-3) = 6 ∧ kerDim S 2 (-3) = 22 ∧ kerDim S 3 (-3) = 31 ∧ kerDim S 4 (-3) = 23 ∧
      kerDim S 5 (-3) = 7 ∧ kerDim S 6 (-3) = 1 ∧ kerDim S 7 (-3) = 0) ∧
    (betti S 1 (-3) = 0 ∧ betti S 2 (-3) = 0 ∧ betti S 3 (-3) = 2 ∧ betti S 4 (-3) = 2 ∧
      betti S 5 (-3) = 0 ∧ betti S 6 (-3) = 0 ∧ betti S 7 (-3) = 0) :=
  wtNeg3_of_certs α (type4Struct α 0 1) (type4_isJacobi α 0 1) bbT4 (bbT4_ok α) okT4w3
    (okT4w3_ne h2 h3 hα hα2) (r₁ := 6) (r₂ := 22) (r₃ := 29) (r₄ := 21) (r₅ := 7) (r₆ := 1)
    (c₁ := c_t4_w3_m1) (c₂ := c_t4_w3_m2) (c₃ := c_t4_w3_m3) (c₄ := c_t4_w3_m4) (c₅ := c_t4_w3_m5)
    (c₆ := c_t4_w3_m6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact weight `-3` homology of generic Type 4 (`(2 : K) ≠ 0`, `(3 : K) ≠ 0`). -/
theorem extendedSuper_wtNeg3_type4 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hc244 : c244 ≠ 0) (hc231 : c231 ≠ 0) (hα2 : c231 + 2 * c244 ^ 2 ≠ 0) :
    let S := extendedSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)
    (kerDim S 1 (-3) = 6 ∧ kerDim S 2 (-3) = 22 ∧ kerDim S 3 (-3) = 31 ∧ kerDim S 4 (-3) = 23 ∧
      kerDim S 5 (-3) = 7 ∧ kerDim S 6 (-3) = 1 ∧ kerDim S 7 (-3) = 0) ∧
    (betti S 1 (-3) = 0 ∧ betti S 2 (-3) = 0 ∧ betti S 3 (-3) = 2 ∧ betti S 4 (-3) = 2 ∧
      betti S 5 (-3) = 0 ∧ betti S 6 (-3) = 0 ∧ betti S 7 (-3) = 0) := by
  have ⟨hα, hα2'⟩ := t4_nz hc244 hc231 hα2
  simpa only [extendedSuper_type4_kerDim_eq_zero_one c231 c234 c244 h2 hc244,
    extendedSuper_type4_betti_eq_zero_one c231 c234 c244 h2 hc244] using
    extendedSuper_wtNeg3_type4_zero_one (c231 / c244 ^ 2) h2 h3 hα hα2'

/-- Exact weight `-3` homology of generic Type 2 (`(2 : K) ≠ 0`, `(3 : K) ≠ 0`). -/
theorem extendedSuper_wtNeg3_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0)
    (hD2 : c144 ^ 2 - 4 * c143 ≠ 0) :
    let S := extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    (kerDim S 1 (-3) = 6 ∧ kerDim S 2 (-3) = 22 ∧ kerDim S 3 (-3) = 31 ∧ kerDim S 4 (-3) = 23 ∧
      kerDim S 5 (-3) = 7 ∧ kerDim S 6 (-3) = 1 ∧ kerDim S 7 (-3) = 0) ∧
    (betti S 1 (-3) = 0 ∧ betti S 2 (-3) = 0 ∧ betti S 3 (-3) = 2 ∧ betti S 4 (-3) = 2 ∧
      betti S 5 (-3) = 0 ∧ betti S 6 (-3) = 0 ∧ betti S 7 (-3) = 0) := by
  have ⟨hα, hα2⟩ := t2_nz hc144 hD hD2
  simpa only [extendedSuper_type2_kerDim_eq_zero_one c143 c144 c234 c244 h2 hc144 hA,
    extendedSuper_type2_betti_eq_zero_one c143 c144 c234 c244 h2 hc144 hA] using
    extendedSuper_wtNeg3_type4_zero_one (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) h2 h3 hα hα2

/-- Exact Case 2 refutation of Table 3's printed weight `-3` Type 2 row over `ℚ` at `(1,1,3,1)`. -/
theorem table3_wt3_type2_printed_false :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let S := extendedSuper (type2Struct (1 : ℚ) 1 3 1) (type2_isJacobi 1 1 3 1 h2 one_ne_zero)
    kerDim S 2 (-3) ≠ 25 ∧ kerDim S 3 (-3) ≠ 28 ∧ kerDim S 7 (-3) ≠ 1 ∧
      betti S 1 (-3) ≠ 3 ∧ betti S 3 (-3) ≠ 1 := by
  intro h2 S
  have h := extendedSuper_wtNeg3_type2 (1 : ℚ) 1 3 1 h2 (by norm_num) one_ne_zero
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only [S]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Exact Case 2 refutation of Table 3's printed weight `-3` Type 4 row over `ℚ` at `(-5,0,1)`. -/
theorem table3_wt3_type4_printed_false :
    let S := extendedSuper (type4Struct (-5 : ℚ) 0 1) (type4_isJacobi (-5) 0 1)
    kerDim S 2 (-3) ≠ 25 ∧ kerDim S 3 (-3) ≠ 29 ∧ kerDim S 7 (-3) ≠ 1 ∧
      betti S 1 (-3) ≠ 3 ∧ betti S 2 (-3) ≠ 1 := by
  intro S
  have h := extendedSuper_wtNeg3_type4_zero_one (-5 : ℚ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only [S]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
end WeightNeg2
end Papers.arxiv_2212_14495
