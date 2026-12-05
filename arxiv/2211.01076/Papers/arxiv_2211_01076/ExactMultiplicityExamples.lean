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
# Exact Multiplicities and Divisibility Equivalences in Example 7.4(1)

Over `ZMod 3`, this module formalizes the exact-multiplicity and divisibility equivalences in
Subsection 7.4 (`Examples`, Example (1)) of Dinesh S. Thakur, *Fermat-Wilson Supercongruences,
arithmetic derivatives and strange factorizations*, Journal de Théorie des Nombres de Bordeaux
(2024), `arXiv:2211.01076` (v1), via computable modular polynomial certificates modulo `℘ ^ 2` and
`℘ ^ 3` over `List ℕ` from `RabinCertificates` and translation-orbit reduction `X ↦ X + c`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Covering Tables and Coefficient Bridges -/

section CoveringBridges

private abbrev IrrList := List (List ℕ × List (ℕ × List ℕ × List ℕ))

private def irrListThreeSixPosOne : IrrList :=
  [([2, 1, 0, 0, 0, 0, 1], []), ([2, 1, 0, 1, 0, 0, 1], []), ([1, 1, 0, 2, 0, 0, 1], [])]
private def irrListThreeSixNegOne : IrrList :=
  [([2, 2, 0, 0, 0, 0, 1], []), ([1, 2, 0, 1, 0, 0, 1], []), ([2, 2, 0, 2, 0, 0, 1], [])]
private def redCertsThreeSixWilson : List (List ℕ × List ℕ) := [
  ([1, 0, 0, 0, 0, 0, 1], [1, 0, 1]), ([2, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([2, 0, 0, 2, 0, 0, 1], [2, 2, 1]), ([2, 0, 0, 0, 1, 0, 1], [2, 1, 1, 1]),
  ([1, 1, 0, 0, 1, 0, 1], [2, 0, 1, 1]), ([1, 2, 0, 0, 1, 0, 1], [1, 2, 1, 1]),
  ([2, 0, 0, 0, 2, 0, 1], [1, 0, 1]), ([2, 2, 0, 1, 2, 0, 1], [2, 2, 1]),
  ([2, 1, 0, 2, 2, 0, 1], [2, 1, 1]) ]
private def irrListThreeSixWilson : IrrList :=
  irrListThreeSixPosOne ++ irrListThreeSixNegOne ++ [
    ([1, 0, 0, 1, 1, 0, 1], []), ([1, 1, 0, 1, 1, 0, 1], []), ([2, 2, 0, 1, 1, 0, 1], []),
    ([1, 0, 0, 2, 1, 0, 1], []), ([2, 1, 0, 2, 1, 0, 1], []), ([1, 2, 0, 2, 1, 0, 1], []),
    ([1, 0, 0, 0, 2, 0, 1], []), ([1, 2, 0, 1, 2, 0, 1], []), ([1, 1, 0, 2, 2, 0, 1], []) ]
private def redCertsThreeNineNegOne : List (List ℕ × List ℕ) := [
  ([1, 2, 0, 0, 0, 0, 0, 0, 0, 1], [2, 2, 0, 1]), ([2, 2, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 0, 1]),
  ([1, 2, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1]), ([2, 2, 0, 1, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 1, 0, 0, 1], [2, 2, 1]), ([2, 2, 0, 0, 0, 0, 2, 0, 0, 1], [1, 0, 1]),
  ([1, 2, 0, 1, 0, 0, 2, 0, 0, 1], [2, 2, 1]), ([1, 2, 0, 2, 0, 0, 2, 0, 0, 1], [2, 1, 1]) ]

private def cov3x2 (c : ℕ) (irrs : IrrList) : Bool :=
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
        irrListThreeSixWilson.any (fun e ↦ e.1 == f)
private def cov3x3Neg : Bool :=
  (List.range 3).all fun a0 ↦ (List.range 3).all fun a1 ↦ (List.range 3).all fun a2 ↦
    let f : List ℕ := [a0, 2, 0, a1, 0, 0, a2, 0, 0, 1]
    natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
      redCertsThreeNineNegOne.any (fun e ↦ e.1 == f)

private lemma redCertsThreeSixWilson_ok :
    redCertsThreeSixWilson.all (fun e ↦ natFactorCertValid 3 6 e.1 e.2) = true := by decide
private lemma redCertsThreeNineNegOne_ok :
    redCertsThreeNineNegOne.all (fun e ↦ natFactorCertValid 3 9 e.1 e.2) = true := by decide
private lemma cov3x2_1_ok : cov3x2 1 irrListThreeSixPosOne = true := by decide
private lemma cov3x2_2_ok : cov3x2 2 irrListThreeSixNegOne = true := by decide
private lemma threeSixWilsonCov_ok : threeSixWilsonCov = true := by decide
private lemma cov3x3Neg_ok : cov3x3Neg = true := by decide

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
  refine (mul_eq_zero.mp hc).resolve_right ?_
  rw [← Nat.cast_add_one]; exact (ZMod.natCast_eq_zero_iff (k + 1) p).not.mpr hndvd
private lemma coeff_add_two_eq_zero_of_der2 {℘ : (ZMod 3)[X]}
    (hder2 : derivative (derivative ℘) = 0) (k : ℕ) (hndvd : ¬ 3 ∣ (k + 1) * (k + 2)) :
    ℘.coeff (k + 2) = 0 := by
  have hc := congrArg (fun g : (ZMod 3)[X] ↦ g.coeff k) hder2
  rw [coeff_derivative, coeff_derivative, coeff_zero, mul_assoc] at hc
  refine (mul_eq_zero.mp hc).resolve_right ?_
  rw [← Nat.cast_add_one (k + 1), ← Nat.cast_add_one k, mul_comm, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_zero_iff ((k + 1) * (k + 2)) 3).not.mpr hndvd
private lemma cover_three_of_bool {d : ℕ} {f : (ZMod 3)[X]} {l : List ℕ}
    (hl : polyToNatList d f = l) {reds : List (List ℕ × List ℕ)} {irrs : IrrList}
    (h : (natPolyEval 3 l 0 == 0 || natPolyEval 3 l 1 == 0 || natPolyEval 3 l 2 == 0 ||
      reds.any (fun e ↦ e.1 == l) || irrs.any (fun e ↦ e.1 == l)) = true) :
    (∃ x : Fin 3, natPolyEval 3 (polyToNatList d f) x.val = 0) ∨
      reds.any (fun e ↦ e.1 == polyToNatList d f) = true ∨
      irrs.any (fun e ↦ e.1 == polyToNatList d f) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; rw [hl]
  rcases h with (((h0 | h1) | h2) | hr) | hi <;> [exact Or.inl ⟨0, h0⟩; exact Or.inl ⟨1, h1⟩;
    exact Or.inl ⟨2, h2⟩; exact Or.inr (Or.inl hr); exact Or.inr (Or.inr hi)]
private lemma polyToNatList_three_six {℘ : (ZMod 3)[X]} (hmon : ℘.Monic) (hdeg : ℘.natDegree = 6)
    (c : ZMod 3) (hder : derivative ℘ = C c) :
    polyToNatList 6 ℘ = [(℘.coeff 0).val, c.val, 0, (℘.coeff 3).val, 0, 0, 1] := by
  refine polyToNatList_eq_of_fin hdeg rfl (by simp [ZMod.val_lt]) fun i ↦ ?_
  match i.val, i.isLt with
  | 0, _ | 3, _ => exact (ZMod.natCast_zmod_val _).symm
  | 1, _ => exact (coeff_one_eq_of_derivative_eq_C hder).trans (ZMod.natCast_zmod_val c).symm
  | 6, _ => exact (hdeg ▸ hmon.coeff_natDegree).trans Nat.cast_one.symm
  | 2, _ | 4, _ | 5, _ =>
    exact (coeff_succ_eq_zero_of_derivative_eq_C hder (by omega) (by decide)).trans
      Nat.cast_zero.symm
  | _ + 7, hi => exact absurd hi (by omega)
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
      [(℘.coeff 0).val, c.val, 0, (℘.coeff 3).val, 0, 0, (℘.coeff 6).val, 0, 0, 1] := by
  refine polyToNatList_eq_of_fin hdeg rfl (by simp [ZMod.val_lt]) fun i ↦ ?_
  match i.val, i.isLt with
  | 0, _ | 3, _ | 6, _ => exact (ZMod.natCast_zmod_val _).symm
  | 1, _ => exact (coeff_one_eq_of_derivative_eq_C hder).trans (ZMod.natCast_zmod_val c).symm
  | 9, _ => exact (hdeg ▸ hmon.coeff_natDegree).trans Nat.cast_one.symm
  | 2, _ | 4, _ | 5, _ | 7, _ | 8, _ =>
    exact (coeff_succ_eq_zero_of_derivative_eq_C hder (by omega) (by decide)).trans
      Nat.cast_zero.symm
  | _ + 10, hi => exact absurd hi (by omega)
private lemma specialWilson_iff_deriv {p d : ℕ} [Fact p.Prime] (hd : 1 < d) {c c' : ZMod p}
    (hc : c ≠ 0) {℘ : (ZMod p)[X]} (hm : ℘.Monic) (hi : Irreducible ℘) (hdeg : ℘.natDegree = d)
    (hs : (-1 : (ZMod p)[X]) ^ (d - 1) * C c = C c') :
    ℘ ∣ carlitzL (ZMod p) (d - 1) - C c ↔ derivative ℘ = C c' := by
  have h := (specialWilson_tfae hd hc hm hi hdeg).out 1 3; rwa [hs] at h

end CoveringBridges

/-! ### 2. Modular Polynomial Arithmetic and Non-Divisibility Machinery -/

section ModularArithmetic

private lemma natPolyTrim_cons_eq (p a : ℕ) (l : List ℕ) :
    natPolyTrim p (a :: l) = match natPolyTrim p l with
      | [] => if a % p == 0 then [] else [a % p]
      | t => a % p :: t := rfl
private lemma toNatPoly_natPolyTrim {p : ℕ} :
    ∀ l : List ℕ, toNatPoly p (natPolyTrim p l) = toNatPoly p l
  | [] => rfl
  | a :: l => by
    have ih := toNatPoly_natPolyTrim (p := p) l; rw [natPolyTrim_cons_eq]
    cases h : natPolyTrim p l with
    | nil =>
      rw [h, toNatPoly_nil] at ih; split_ifs with hr
      · rw [toNatPoly_nil, toNatPoly_cons, ← ih, mul_zero, add_zero, ← ZMod.natCast_mod a p,
          beq_iff_eq.mp hr, Nat.cast_zero, map_zero]
      · simp [← ih, ZMod.natCast_mod]
    | cons _ _ => rw [h] at ih; simp [← ih, ZMod.natCast_mod]
private lemma toNatPoly_eq_of_natPolyTrim_eq {p : ℕ} {l₁ l₂ : List ℕ}
    (h : natPolyTrim p l₁ = natPolyTrim p l₂) : toNatPoly p l₁ = toNatPoly p l₂ := by
  rw [← toNatPoly_natPolyTrim l₁, h, toNatPoly_natPolyTrim l₂]
private lemma toNatPoly_ne_zero_of_natPolyTrim_ne_nil {p : ℕ} [NeZero p] :
    ∀ l : List ℕ, natPolyTrim p l ≠ [] → toNatPoly p l ≠ 0
  | [], h => absurd rfl h
  | a :: l, h => by
    rw [natPolyTrim_cons_eq] at h; cases ht : natPolyTrim p l with
    | nil =>
      rw [ht] at h; dsimp only at h; split_ifs at h with hr
      · exact absurd rfl h
      · intro hc; have h0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) hc
        have hl0 : toNatPoly p l = 0 := by rw [← toNatPoly_natPolyTrim l, ht, toNatPoly_nil]
        rw [toNatPoly_cons, hl0, mul_zero, add_zero, coeff_C_zero, coeff_zero,
          ← ZMod.natCast_mod a p] at h0
        exact hr (beq_iff_eq.mpr (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
          (Nat.mod_lt _ (NeZero.pos p))))
    | cons b t =>
      have ih := toNatPoly_ne_zero_of_natPolyTrim_ne_nil l (by rw [ht]; exact List.cons_ne_nil b t)
      intro hc; have hc' :=
        congrArg (fun q : (ZMod p)[X] ↦ q.coeff ((toNatPoly p l).natDegree + 1)) hc
      rw [toNatPoly_cons, coeff_add, coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_add,
        coeff_X_mul, coeff_zero] at hc'; exact ih (leadingCoeff_eq_zero.mp hc')
private lemma toNatPoly_natPolyAdd_eq {p : ℕ} :
    ∀ xs ys : List ℕ, toNatPoly p (natPolyAdd p xs ys) = toNatPoly p xs + toNatPoly p ys
  | [], [] => by change toNatPoly p [] = _; simp
  | [], y :: ys => by change toNatPoly p (y :: ys) = _; simp
  | x :: xs, [] => by change toNatPoly p (x :: xs) = _; simp
  | x :: xs, y :: ys => by
    change toNatPoly p (((x + y) % p) :: natPolyAdd p xs ys) = _
    simp [ZMod.natCast_mod, toNatPoly_natPolyAdd_eq xs ys]; ring
private lemma natCast_sub_mod_eq {p : ℕ} [NeZero p] (x y : ℕ) :
    (((x + (p - y % p)) % p : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have hle : y % p ≤ p := (Nat.mod_lt y (NeZero.pos p)).le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod]; ring
private lemma toNatPoly_natPolySub_eq {p : ℕ} [NeZero p] :
    ∀ xs ys : List ℕ, toNatPoly p (natPolySub p xs ys) = toNatPoly p xs - toNatPoly p ys
  | [], [] => by change toNatPoly p [] = _; simp
  | [], y :: ys => by
    have h0 : (((p - y % p) % p : ℕ) : ZMod p) = -(y : ZMod p) := by
      simpa using natCast_sub_mod_eq (p := p) 0 y
    have ih := toNatPoly_natPolySub_eq (p := p) [] ys
    have hnil : natPolySub p [] ys = ys.map fun b ↦ (p - b % p) % p := by cases ys <;> rfl
    rw [hnil, toNatPoly_nil, zero_sub] at ih
    change toNatPoly p (((p - y % p) % p) :: ys.map fun b ↦ (p - b % p) % p) = _
    rw [toNatPoly_cons, toNatPoly_nil, zero_sub, h0, ih, map_neg, toNatPoly_cons]; ring
  | x :: xs, [] => by change toNatPoly p (x :: xs) = _; simp
  | x :: xs, y :: ys => by
    change toNatPoly p (((x + (p - y % p)) % p) :: natPolySub p xs ys) = _
    simp only [toNatPoly_cons, natCast_sub_mod_eq, map_sub, toNatPoly_natPolySub_eq xs ys]; ring
private lemma toNatPoly_natPolyScale_eq {p : ℕ} (c : ℕ) :
    ∀ zs : List ℕ, toNatPoly p (natPolyScale p c zs) = C (c : ZMod p) * toNatPoly p zs
  | [] => by change toNatPoly p [] = _; simp
  | z :: zs => by
    change toNatPoly p (((c * z) % p) :: natPolyScale p c zs) = _
    rw [toNatPoly_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul,
      toNatPoly_natPolyScale_eq c zs, toNatPoly_cons]; ring
private lemma toNatPoly_natPolyMul_eq {p : ℕ} :
    ∀ xs ys : List ℕ, toNatPoly p (natPolyMul p xs ys) = toNatPoly p xs * toNatPoly p ys
  | [], _ => by change toNatPoly p [] = _; simp
  | x :: xs, ys => by
    change toNatPoly p (natPolyAdd p (natPolyScale p x ys) (0 :: natPolyMul p xs ys)) = _
    simp [toNatPoly_natPolyAdd_eq, toNatPoly_natPolyScale_eq, toNatPoly_natPolyMul_eq xs ys]; ring
private lemma getD_pred_of_getLast?_one {l : List ℕ} (hl : l.getLast? = some 1) :
    l.getD (l.length - 1) 0 = 1 := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hl]; rfl
private lemma natStepMod_eq (p m : ℕ) (g : List ℕ) (a : ℕ) (r : List ℕ) :
    natStepMod p m g a r = let ar := (a % p) :: r; if ar.length ≤ m then ar
      else (natPolySub p ar (natPolyScale p (ar.getLastD 0) g)).take m := rfl
private lemma natStepMod_spec_aux {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) (a : ℕ)
    {r : List ℕ} (hr_len : r.length ≤ m) :
    (natStepMod p m g a r).length ≤ m ∧ ∃ c : ZMod p,
      toNatPoly p (natStepMod p m g a r) =
        C (a : ZMod p) + X * toNatPoly p r - C c * toNatPoly p g := by
  let rec hlen_sub : ∀ xs ys : List ℕ, (natPolySub p xs ys).length = max xs.length ys.length
    | [], [] => rfl
    | [], y :: ys => by change ((y :: ys).map _).length = _; simp
    | x :: xs, [] => by change (x :: xs).length = _; simp
    | x :: xs, y :: ys => by
      change (_ :: natPolySub p xs ys).length = _; simp [hlen_sub xs ys, Nat.succ_max_succ]
  let rec hlt_sub : ∀ (xs ys : List ℕ) (i : ℕ), xs.length = ys.length → i < xs.length →
      (natPolySub p xs ys).getD i 0 < p
    | [], _, _, _, hi => absurd hi (by simp)
    | _ :: _, [], _, hlen, _ => absurd hlen (by simp)
    | _ :: _, _ :: _, 0, _, _ => Nat.mod_lt _ (NeZero.pos p)
    | _ :: xs, _ :: ys, i + 1, hlen, hi =>
      hlt_sub xs ys i (by simpa using hlen) (by simpa using hi)
  let rec hlastD : ∀ l : List ℕ, 0 < l.length → l.getLastD 0 = l.getD (l.length - 1) 0
    | [], h => absurd h (by simp)
    | [_], _ => by simp
    | _ :: b :: t, _ => by simpa using hlastD (b :: t) (by simp)
  rw [natStepMod_eq]; dsimp only; split_ifs with h
  · exact ⟨h, 0, by simp [ZMod.natCast_mod]⟩
  · set ar := (a % p) :: r
    have har_len : ar.length = m + 1 := by simp only [ar, List.length_cons] at h ⊢; omega
    set c := ar.getLastD 0; set diff := natPolySub p ar (natPolyScale p c g)
    have hscale_len : (natPolyScale p c g).length = g.length := List.length_map _
    have hdiff_len : diff.length = m + 1 := by rw [hlen_sub, har_len, hscale_len, hg_len, max_self]
    refine ⟨by simp, (c : ZMod p), ?_⟩
    have hdiff_poly :
        toNatPoly p diff = C (a : ZMod p) + X * toNatPoly p r - C (c : ZMod p) * toNatPoly p g := by
      simp [diff, toNatPoly_natPolySub_eq, toNatPoly_natPolyScale_eq, ar, ZMod.natCast_mod]
    have hdiff_cast : ((diff.getD m 0 : ℕ) : ZMod p) = 0 := by
      rw [← coeff_toNatPoly, hdiff_poly, coeff_sub, coeff_add, coeff_C_of_ne_zero (by omega),
        zero_add]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, coeff_X_mul, coeff_toNatPoly, coeff_C_mul, coeff_toNatPoly]
      have hc_eq : c = r.getD k 0 := by
        dsimp only [c]; rw [hlastD ar (by omega), har_len, hk, Nat.add_sub_cancel]; rfl
      have hg_m : g.getD (k + 1) 0 = 1 := by
        have h' := getD_pred_of_getLast?_one hg_last; rwa [hg_len, hk, Nat.add_sub_cancel] at h'
      rw [hc_eq, hg_m, Nat.cast_one, mul_one, sub_self]
    have hdiff_zero : diff.getD m 0 = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp hdiff_cast)
        (hlt_sub ar (natPolyScale p c g) m (by rw [har_len, hscale_len, hg_len]) (by omega))
    have htake : toNatPoly p (diff.take m) = toNatPoly p diff := by
      ext j; rw [coeff_toNatPoly, coeff_toNatPoly]
      rcases lt_trichotomy j m with hj | rfl | hj
      · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getD_eq_getElem?_getD]
      · rw [hdiff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp),
          Option.getD_none]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rw [htake, hdiff_poly]
private lemma natPolyMod_spec_aux {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) :
    ∀ xs : List ℕ, (natPolyMod p g xs).length ≤ m ∧
      ∃ q : (ZMod p)[X], toNatPoly p xs = q * toNatPoly p g + toNatPoly p (natPolyMod p g xs)
  | [] => ⟨Nat.zero_le m, 0, by change _ = _ + toNatPoly p []; simp⟩
  | a :: xs => by
    obtain ⟨hr_len, q, hq⟩ := natPolyMod_spec_aux (p := p) hm hg_len hg_last xs
    obtain ⟨hstep_len, c, hc⟩ := natStepMod_spec_aux (p := p) hm hg_len hg_last a hr_len
    have hm_eq : g.length - 1 = m := by omega
    refine ⟨by change (natStepMod p (g.length - 1) g a (natPolyMod p g xs)).length ≤ m; rwa [hm_eq],
      X * q + C c, ?_⟩
    change toNatPoly p (a :: xs) = (X * q + C c) * toNatPoly p g +
      toNatPoly p (natStepMod p (g.length - 1) g a (natPolyMod p g xs))
    rw [hm_eq, hc, toNatPoly_cons, hq]; ring
private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {g a a' b b' : R}
    (ha : g ∣ a - a') (hb : g ∣ b - b') : g ∣ a * b - a' * b' := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')
private def natPolySq (p : ℕ) (l : List ℕ) : List ℕ := natPolyMul p l l
private def natPolyCube (p : ℕ) (l : List ℕ) : List ℕ := natPolyMul p l (natPolySq p l)
private def natPolyCompXAdd (p : ℕ) (f : List ℕ) (c : ℕ) : List ℕ :=
  f.foldr (fun a acc ↦ natPolyAdd p [a] (natPolyMul p [c, 1] acc)) []
private lemma toNatPoly_natPolyCompXAdd (p : ℕ) :
    ∀ (f : List ℕ) (c : ℕ),
      toNatPoly p (natPolyCompXAdd p f c) = (toNatPoly p f).comp (X + C (c : ZMod p))
  | [], _ => by simp [natPolyCompXAdd]
  | a :: f, c => by
    change toNatPoly p (natPolyAdd p [a] (natPolyMul p [c, 1] (natPolyCompXAdd p f c))) =
      (C (a : ZMod p) + X * toNatPoly p f).comp (X + C (c : ZMod p))
    rw [toNatPoly_natPolyAdd_eq, toNatPoly_natPolyMul_eq, toNatPoly_natPolyCompXAdd p f c,
      add_comp, C_comp, mul_comp, X_comp]
    simp only [toNatPoly_cons, toNatPoly_nil, mul_zero, add_zero, Nat.cast_one, C_1, mul_one]; ring
private lemma not_pow_dvd_comp_X_add_C {R : Type*} [CommRing R] {f g : R[X]} (r : R) (m : ℕ)
    (hg : g.comp (X + C (-r)) = g) (hnot : ¬ (f ^ m ∣ g)) : ¬ ((f.comp (X + C r)) ^ m ∣ g) := by
  intro hdvd; apply hnot
  have hmap := map_dvd (compRingHom (X + C (-r))) hdvd
  simp only [coe_compRingHom, pow_comp, comp_assoc, add_comp, X_comp, C_comp,
    add_assoc, ← C_add, neg_add_cancel, C_0, add_zero, comp_X, hg] at hmap; exact hmap
private lemma dvd_sub_pow_three_mul_mod {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1)
    {x sx x' : List ℕ} {k : ℕ} (hx : toNatPoly p g ∣ toNatPoly p x - X ^ k)
    (hsx : sx = natPolyMod p g (natPolyMul p x x))
    (hx' : x' = natPolyMod p g (natPolyMul p x sx)) :
    toNatPoly p g ∣ toNatPoly p x' - X ^ (k * 3) := by
  obtain ⟨_, q1, hq1⟩ := natPolyMod_spec_aux (p := p) hm hg_len hg_last (natPolyMul p x x)
  rw [← hsx, toNatPoly_natPolyMul_eq] at hq1
  obtain ⟨_, q2, hq2⟩ := natPolyMod_spec_aux (p := p) hm hg_len hg_last (natPolyMul p x sx)
  rw [← hx', toNatPoly_natPolyMul_eq] at hq2
  have hpow_dvd : toNatPoly p g ∣ (toNatPoly p x) ^ 3 - toNatPoly p x' :=
    ⟨toNatPoly p x * q1 + q2, by linear_combination toNatPoly p x * hq1 + hq2⟩
  rw [show toNatPoly p x' - X ^ (k * 3) =
    ((toNatPoly p x) ^ 3 - X ^ (k * 3)) - ((toNatPoly p x) ^ 3 - toNatPoly p x') by ring]
  exact dvd_sub (by rw [pow_mul]; exact hx.trans (sub_dvd_pow_sub_pow (toNatPoly p x) (X ^ k) 3))
    hpow_dvd
private lemma dvd_bracket_of_frob {p : ℕ} [Fact p.Prime] {g x : List ℕ} {k : ℕ}
    (hx : toNatPoly p g ∣ toNatPoly p x - X ^ (p ^ k)) :
    toNatPoly p g ∣ toNatPoly p (natPolySub p x [0, 1]) - bracketPoly (ZMod p) k := by
  rwa [show toNatPoly p (natPolySub p x [0, 1]) - bracketPoly (ZMod p) k =
    toNatPoly p x - X ^ (p ^ k) by
      rw [toNatPoly_natPolySub_eq, bracketPoly_def, Nat.card_zmod]; simp]
private lemma dvd_carlitzL_step {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) {k : ℕ} {bk lk lk1 : List ℕ}
    (hbk : toNatPoly p g ∣ toNatPoly p bk - bracketPoly (ZMod p) (k + 1))
    (hlk : toNatPoly p g ∣ toNatPoly p lk - carlitzL (ZMod p) k)
    (hlk1 : lk1 = natPolyMod p g (natPolyMul p bk lk)) :
    toNatPoly p g ∣ toNatPoly p lk1 - carlitzL (ZMod p) (k + 1) := by
  obtain ⟨_, q, hq⟩ := natPolyMod_spec_aux (p := p) hm hg_len hg_last (natPolyMul p bk lk)
  rw [← hlk1, toNatPoly_natPolyMul_eq] at hq
  rw [carlitzL_succ, show toNatPoly p lk1 - bracketPoly (ZMod p) (k + 1) * carlitzL (ZMod p) k =
    (toNatPoly p lk1 - toNatPoly p bk * toNatPoly p lk) +
      (toNatPoly p bk * toNatPoly p lk - bracketPoly (ZMod p) (k + 1) * carlitzL (ZMod p) k) by
        ring]
  exact dvd_add ⟨-q, by linear_combination -hq⟩ (dvd_mul_sub_mul hbk hlk)
private lemma dvd_negDeriv_step {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) {k : ℕ} {lk bk1 ndk ndk1 : List ℕ}
    (hlk : toNatPoly p g ∣ toNatPoly p lk - carlitzL (ZMod p) k)
    (hbk1 : toNatPoly p g ∣ toNatPoly p bk1 - bracketPoly (ZMod p) (k + 1))
    (hndk : toNatPoly p g ∣ toNatPoly p ndk - (-derivative (carlitzL (ZMod p) k)))
    (hndk1 : ndk1 = natPolyMod p g (natPolyAdd p lk (natPolyMul p bk1 ndk))) :
    toNatPoly p g ∣ toNatPoly p ndk1 - (-derivative (carlitzL (ZMod p) (k + 1))) := by
  obtain ⟨_, q, hq⟩ :=
    natPolyMod_spec_aux (p := p) hm hg_len hg_last (natPolyAdd p lk (natPolyMul p bk1 ndk))
  rw [← hndk1, toNatPoly_natPolyAdd_eq, toNatPoly_natPolyMul_eq] at hq
  have hder_succ : -derivative (carlitzL (ZMod p) (k + 1)) =
      carlitzL (ZMod p) k + bracketPoly (ZMod p) (k + 1) * (-derivative (carlitzL (ZMod p) k)) := by
    rw [carlitzL_succ, derivative_mul, derivative_bracketPoly (ZMod p) (Nat.succ_pos k)]; ring
  rw [show toNatPoly p ndk1 - (-derivative (carlitzL (ZMod p) (k + 1))) =
    (toNatPoly p ndk1 - (toNatPoly p lk + toNatPoly p bk1 * toNatPoly p ndk)) +
      ((toNatPoly p lk + toNatPoly p bk1 * toNatPoly p ndk) -
        (-derivative (carlitzL (ZMod p) (k + 1)))) by ring]
  exact dvd_add ⟨-q, by linear_combination -hq⟩
    (by rw [hder_succ, add_sub_add_comm]; exact dvd_add hlk (dvd_mul_sub_mul hbk1 hndk))
private lemma not_dvd_of_mod_ne_zero {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) {g r : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) (hr_len : r.length ≤ m)
    (hr_ne : natPolyTrim p r ≠ []) {H : (ZMod p)[X]}
    (hcong : toNatPoly p g ∣ toNatPoly p r - H) : ¬ (toNatPoly p g ∣ H) := by
  intro hdiv
  have hr_dvd : toNatPoly p g ∣ toNatPoly p r := by
    simpa only [sub_add_cancel] using dvd_add hcong hdiv
  have hg_coeff : (toNatPoly p g).coeff m = 1 := by
    rw [coeff_toNatPoly, show g.getD m 0 = 1 by
      have h := getD_pred_of_getLast?_one hg_last; rwa [hg_len, Nat.add_sub_cancel] at h,
      Nat.cast_one]
  have hdeg_g : m ≤ (toNatPoly p g).natDegree := le_natDegree_of_ne_zero (by rw [hg_coeff]; simp)
  have hdeg_r : (toNatPoly p r).natDegree ≤ m - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [coeff_toNatPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none, Nat.cast_zero]
  have hle : (toNatPoly p g).natDegree ≤ (toNatPoly p r).natDegree :=
    natDegree_le_of_dvd hr_dvd (toNatPoly_ne_zero_of_natPolyTrim_ne_nil r hr_ne)
  omega

end ModularArithmetic

/-! ### 3. Modular Certificates and Exact-Multiplicity Theorems -/

section ExactMultiplicity

private abbrev Cert36CubeRow := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Cert36SqRow :=
  List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def threeSixPosOneBaseRow : Cert36CubeRow :=
  ([2, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0],
   [2, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1],
   [0, 2, 0, 0, 2, 1, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0],
   [0, 0, 1, 2, 0, 0, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1, 0])
private def threeSixNegOneBaseRow : Cert36CubeRow :=
  ([2, 2, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   [1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1],
   [0, 2, 0, 0, 1, 1, 2, 2, 0, 1, 0, 2, 0, 1, 1, 0, 2, 0],
   [0, 0, 1, 1, 0, 0, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 1, 0])
private def threeSixWilsonBaseRows : List Cert36SqRow := [
  ([2, 1, 0, 0, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1, 2, 0, 1, 0, 0],
   [0, 1, 1, 2, 0, 0, 0, 2, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0],
   [2, 2, 0, 0, 2, 0, 2, 1, 0, 0, 2, 0], [0, 1, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0],
   [1, 0, 2, 1, 2, 1, 2, 0, 0, 2, 2, 0], [2, 2, 2, 0, 2, 1, 2, 0, 2, 1, 1, 0],
   [1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 1, 0]),
  ([2, 2, 0, 0, 0, 0, 1], [2, 1, 2, 0, 0, 0, 2, 2, 0, 1, 0, 0],
   [0, 1, 2, 2, 0, 0, 0, 2, 0, 1, 0, 0], [2, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
   [2, 1, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0], [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0],
   [1, 0, 2, 2, 2, 2, 2, 0, 0, 1, 2, 0], [2, 1, 2, 0, 2, 2, 2, 0, 2, 2, 1, 0],
   [2, 0, 1, 2, 2, 1, 1, 1, 1, 2, 2, 0]),
  ([1, 0, 0, 1, 1, 0, 1], [1, 2, 0, 0, 1, 1, 1, 1, 1, 2, 2, 0],
   [0, 1, 0, 1, 0, 2, 0, 0, 1, 0, 2, 0], [1, 1, 0, 2, 0, 2, 0, 0, 1, 2, 2, 0],
   [2, 0, 1, 1, 0, 0, 0, 1, 2, 1, 0, 0], [2, 2, 0, 0, 2, 0, 0, 0, 2, 1, 1, 0],
   [0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2], [1, 2, 2, 2, 2, 0, 0, 2, 1, 2, 0, 2],
   [1, 2, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2]),
  ([1, 0, 0, 2, 1, 0, 1], [2, 2, 0, 0, 2, 1, 2, 1, 2, 2, 1, 0],
   [0, 1, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0], [2, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0],
   [2, 0, 1, 2, 0, 0, 0, 2, 2, 2, 0, 0], [1, 2, 0, 0, 1, 0, 0, 0, 1, 1, 2, 0],
   [0, 0, 0, 0, 2, 1, 2, 1, 2, 0, 0, 1], [1, 1, 2, 1, 2, 0, 0, 1, 1, 1, 0, 1],
   [2, 2, 0, 1, 2, 1, 2, 2, 2, 1, 2, 2]),
  ([1, 0, 0, 0, 2, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
   [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
   [2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2],
   [1, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0], [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0],
   [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1]) ]

private def checkCubeRow (c : ℕ) (r : Cert36CubeRow) : Bool :=
  let (f, x3, x4, x5, l2, l3, l4) := r; let g := natPolyCube 3 f
  let cubeMod := fun x ↦ natPolyMod 3 g (natPolyMul 3 x (natPolyMod 3 g (natPolyMul 3 x x)))
  let mulMod := fun a b ↦ natPolyMod 3 g (natPolyMul 3 a b)
  let x2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let b1 : List ℕ := [0, 2, 0, 1]; let b2 : List ℕ := [0, 2, 0, 0, 0, 0, 0, 0, 0, 1]
  let b3 := natPolySub 3 x3 [0, 1]; let b4 := natPolySub 3 x4 [0, 1]
  let b5 := natPolySub 3 x5 [0, 1]; let l5 := mulMod b5 l4
  decide (g.length = 19) && (g.getLast? == some 1) &&
    (x3 == cubeMod x2) && (x4 == cubeMod x3) && (x5 == cubeMod x4) &&
    (l2 == mulMod b2 b1) && (l3 == mulMod b3 l2) && (l4 == mulMod b4 l3) &&
    !(natPolyTrim 3 (natPolyMod 3 g (natPolySub 3 l5 [c])) == [])
private def checkSqRow (r : Cert36SqRow) : Bool :=
  let (f, x3, x4, x5, l2, l3, l4, nd3, nd4) := r; let g := natPolySq 3 f
  let cubeMod := fun x ↦ natPolyMod 3 g (natPolyMul 3 x (natPolyMod 3 g (natPolyMul 3 x x)))
  let mulMod := fun a b ↦ natPolyMod 3 g (natPolyMul 3 a b)
  let x2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let b1 : List ℕ := [0, 2, 0, 1]; let b2 : List ℕ := [0, 2, 0, 0, 0, 0, 0, 0, 0, 1]
  let b3 := natPolySub 3 x3 [0, 1]; let b4 := natPolySub 3 x4 [0, 1]
  let b5 := natPolySub 3 x5 [0, 1]; let nd2 := natPolyAdd 3 b1 b2
  let nd5 := natPolyMod 3 g (natPolyAdd 3 l4 (natPolyMul 3 b5 nd4))
  decide (g.length = 13) && (g.getLast? == some 1) &&
    (x3 == cubeMod x2) && (x4 == cubeMod x3) && (x5 == cubeMod x4) &&
    (l2 == mulMod b2 b1) && (l3 == mulMod b3 l2) && (l4 == mulMod b4 l3) &&
    (nd3 == natPolyMod 3 g (natPolyAdd 3 l2 (natPolyMul 3 b3 nd2))) &&
    (nd4 == natPolyMod 3 g (natPolyAdd 3 l3 (natPolyMul 3 b4 nd3))) &&
    !(natPolyTrim 3 nd5 == [])
private def inThreeOrbit (base l : List ℕ) : Bool :=
  (List.range 3).any fun c ↦ natPolyTrim 3 l == natPolyTrim 3 (natPolyCompXAdd 3 base c)

private lemma threeSixPosOneBaseRow_ok : checkCubeRow 2 threeSixPosOneBaseRow = true := by decide
private lemma threeSixNegOneBaseRow_ok : checkCubeRow 1 threeSixNegOneBaseRow = true := by decide
private lemma threeSixWilsonBaseRows_p0 :
    (threeSixWilsonBaseRows.take 3).all checkSqRow = true := by decide
private lemma threeSixWilsonBaseRows_p1 :
    (threeSixWilsonBaseRows.drop 3).all checkSqRow = true := by decide
private lemma threeSixWilsonBaseRows_ok :
    threeSixWilsonBaseRows.all checkSqRow = true := by
  rw [← List.take_append_drop 3 threeSixWilsonBaseRows, List.all_append,
    threeSixWilsonBaseRows_p0, threeSixWilsonBaseRows_p1, Bool.and_self]
private lemma irrListThreeSixPosOne_orbit_ok :
    irrListThreeSixPosOne.all (fun e ↦ inThreeOrbit threeSixPosOneBaseRow.1 e.1) = true := by
  decide
private lemma irrListThreeSixNegOne_orbit_ok :
    irrListThreeSixNegOne.all (fun e ↦ inThreeOrbit threeSixNegOneBaseRow.1 e.1) = true := by
  decide
private lemma irrListThreeSixWilson_orbit_ok :
    irrListThreeSixWilson.all
      (fun e ↦ threeSixWilsonBaseRows.any fun r ↦ inThreeOrbit r.1 e.1) = true := by
  decide

private lemma dvd_carlitzL_chain_zmod_three {m : ℕ} (hm : 1 ≤ m) {g x3 x4 x5 l2 l3 l4 : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1)
    (hx3 : x3 = natPolyMod 3 g (natPolyMul 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
      (natPolyMod 3 g (natPolyMul 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]))))
    (hx4 : x4 = natPolyMod 3 g (natPolyMul 3 x3 (natPolyMod 3 g (natPolyMul 3 x3 x3))))
    (hx5 : x5 = natPolyMod 3 g (natPolyMul 3 x4 (natPolyMod 3 g (natPolyMul 3 x4 x4))))
    (hl2 : l2 = natPolyMod 3 g (natPolyMul 3 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 0, 1]))
    (hl3 : l3 = natPolyMod 3 g (natPolyMul 3 (natPolySub 3 x3 [0, 1]) l2))
    (hl4 : l4 = natPolyMod 3 g (natPolyMul 3 (natPolySub 3 x4 [0, 1]) l3)) :
    (toNatPoly 3 g ∣ toNatPoly 3 [0, 2, 0, 1] - bracketPoly (ZMod 3) 1) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1] - bracketPoly (ZMod 3) 2) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 (natPolySub 3 x3 [0, 1]) - bracketPoly (ZMod 3) 3) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 (natPolySub 3 x4 [0, 1]) - bracketPoly (ZMod 3) 4) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 (natPolySub 3 x5 [0, 1]) - bracketPoly (ZMod 3) 5) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 l2 - carlitzL (ZMod 3) 2) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 l3 - carlitzL (ZMod 3) 3) ∧
    (toNatPoly 3 g ∣ toNatPoly 3 l4 - carlitzL (ZMod 3) 4) := by
  have h2neg : (2 : ZMod 3) = -1 := by decide
  have hb1 : toNatPoly 3 g ∣ toNatPoly 3 [0, 2, 0, 1] - bracketPoly (ZMod 3) 1 := by
    rw [show toNatPoly 3 [0, 2, 0, 1] = bracketPoly (ZMod 3) 1 by
      rw [bracketPoly_def, Nat.card_zmod]; simp [h2neg]; ring, sub_self]; exact dvd_zero _
  have hb2 : toNatPoly 3 g ∣
      toNatPoly 3 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1] - bracketPoly (ZMod 3) 2 := by
    rw [show toNatPoly 3 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1] = bracketPoly (ZMod 3) 2 by
      rw [bracketPoly_def, Nat.card_zmod]; simp [h2neg]; ring, sub_self]; exact dvd_zero _
  have hx3' : toNatPoly 3 g ∣ toNatPoly 3 x3 - X ^ (3 ^ 3) :=
    dvd_sub_pow_three_mul_mod hm hg_len hg_last (by
      rw [show toNatPoly 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = X ^ Nat.pow 3 2 by simp; ring,
        sub_self]; exact dvd_zero _) rfl hx3
  have hx4' : toNatPoly 3 g ∣ toNatPoly 3 x4 - X ^ (3 ^ 4) :=
    dvd_sub_pow_three_mul_mod hm hg_len hg_last hx3' rfl hx4
  have hx5' : toNatPoly 3 g ∣ toNatPoly 3 x5 - X ^ (3 ^ 5) :=
    dvd_sub_pow_three_mul_mod hm hg_len hg_last hx4' rfl hx5
  have hb3 := dvd_bracket_of_frob hx3'; have hb4 := dvd_bracket_of_frob hx4'
  have hl1 : toNatPoly 3 g ∣ toNatPoly 3 [0, 2, 0, 1] - carlitzL (ZMod 3) 1 := by
    rwa [carlitzL_succ, carlitzL_zero, mul_one]
  have hl2' := dvd_carlitzL_step hm hg_len hg_last hb2 hl1 hl2
  have hl3' := dvd_carlitzL_step hm hg_len hg_last hb3 hl2' hl3
  exact ⟨hb1, hb2, hb3, hb4, dvd_bracket_of_frob hx5', hl2', hl3',
    dvd_carlitzL_step hm hg_len hg_last hb4 hl3' hl4⟩

private lemma not_dvd_of_cubeRow (c : ℕ) (r : Cert36CubeRow) (hok : checkCubeRow c r = true) :
    ¬ ((toNatPoly 3 r.1) ^ 3 ∣ carlitzL (ZMod 3) 5 - C (c : ZMod 3)) := by
  rcases r with ⟨f, x3, x4, x5, l2, l3, l4⟩; dsimp only [checkCubeRow] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok
  obtain ⟨hlen, hlast, hx3, hx4, hx5, hl2, hl3, hl4, hne⟩ := hok
  set g := natPolyCube 3 f; set l5 := natPolyMod 3 g (natPolyMul 3 (natPolySub 3 x5 [0, 1]) l4)
  have hm : 1 ≤ 18 := by decide
  obtain ⟨_, _, _, _, hb5, _, _, hl4'⟩ :=
    dvd_carlitzL_chain_zmod_three hm hlen hlast hx3 hx4 hx5 hl2 hl3 hl4
  have hl5' := dvd_carlitzL_step hm hlen hlast hb5 hl4' (rfl : l5 = _)
  set rrem := natPolyMod 3 g (natPolySub 3 l5 [c])
  obtain ⟨hr_len, q, hq⟩ := natPolyMod_spec_aux (p := 3) hm hlen hlast (natPolySub 3 l5 [c])
  rw [toNatPoly_natPolySub_eq, show toNatPoly 3 [c] = C (c : ZMod 3) by simp] at hq
  have hr_mod : toNatPoly 3 g ∣ toNatPoly 3 rrem - (toNatPoly 3 l5 - C (c : ZMod 3)) :=
    ⟨-q, by linear_combination -hq⟩
  have hcong : toNatPoly 3 g ∣ toNatPoly 3 rrem - (carlitzL (ZMod 3) 5 - C (c : ZMod 3)) := by
    simpa only [sub_add_sub_cancel] using dvd_add hr_mod
      (by simpa only [sub_sub_sub_cancel_right] using hl5' :
        toNatPoly 3 g ∣ (toNatPoly 3 l5 - C (c : ZMod 3)) - (carlitzL (ZMod 3) 5 - C (c : ZMod 3)))
  have hg_eq : toNatPoly 3 g = (toNatPoly 3 f) ^ 3 := by
    dsimp only [g, natPolyCube, natPolySq]; rw [toNatPoly_natPolyMul_eq,
      toNatPoly_natPolyMul_eq]; ring
  change ¬ ((toNatPoly 3 f) ^ 3 ∣ carlitzL (ZMod 3) 5 - C (c : ZMod 3))
  rw [← hg_eq]; refine not_dvd_of_mod_ne_zero hm hlen hlast hr_len ?_ hcong
  intro h0; simp [rrem, h0] at hne

private lemma not_dvd_of_sqRow (r : Cert36SqRow) (hok : checkSqRow r = true) :
    ¬ ((toNatPoly 3 r.1) ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5)) := by
  rcases r with ⟨f, x3, x4, x5, l2, l3, l4, nd3, nd4⟩; dsimp only [checkSqRow] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok
  obtain ⟨hlen, hlast, hx3, hx4, hx5, hl2, hl3, hl4, hnd3, hnd4, hne⟩ := hok
  set g := natPolySq 3 f; set b5 := natPolySub 3 x5 [0, 1]
  set nd2 := natPolyAdd 3 [0, 2, 0, 1] [0, 2, 0, 0, 0, 0, 0, 0, 0, 1]
  set nd5 := natPolyMod 3 g (natPolyAdd 3 l4 (natPolyMul 3 b5 nd4)); have hm : 1 ≤ 12 := by decide
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hl2', hl3', hl4'⟩ :=
    dvd_carlitzL_chain_zmod_three hm hlen hlast hx3 hx4 hx5 hl2 hl3 hl4
  have hnd2' : toNatPoly 3 g ∣ toNatPoly 3 nd2 - (-derivative (carlitzL (ZMod 3) 2)) := by
    have hder2 : -derivative (carlitzL (ZMod 3) 2) =
        bracketPoly (ZMod 3) 1 + bracketPoly (ZMod 3) 2 := by
      rw [carlitzL_succ, carlitzL_succ, carlitzL_zero, mul_one, derivative_mul,
        derivative_bracketPoly (ZMod 3) (by decide), derivative_bracketPoly (ZMod 3) (by decide)]
      ring
    dsimp only [nd2]; rw [toNatPoly_natPolyAdd_eq, hder2, add_sub_add_comm]; exact dvd_add hb1 hb2
  have hnd3' := dvd_negDeriv_step hm hlen hlast hl2' hb3 hnd2' hnd3
  have hnd4' := dvd_negDeriv_step hm hlen hlast hl3' hb4 hnd3' hnd4
  have hnd5' := dvd_negDeriv_step hm hlen hlast hl4' hb5 hnd4' (rfl : nd5 = _)
  obtain ⟨hnd5_len, _, _⟩ :=
    natPolyMod_spec_aux (p := 3) hm hlen hlast (natPolyAdd 3 l4 (natPolyMul 3 b5 nd4))
  have hg_eq : toNatPoly 3 g = (toNatPoly 3 f) ^ 2 := by
    dsimp only [g, natPolySq]; rw [toNatPoly_natPolyMul_eq, sq]
  change ¬ ((toNatPoly 3 f) ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5))
  rw [← hg_eq]; refine not_dvd_of_mod_ne_zero hm hlen hlast hnd5_len ?_ hnd5'
  intro h0; simp [nd5, h0] at hne

private lemma mem_irrListThreeSix_of_deriv (c : ZMod 3) (certs : IrrList)
    (hcov : cov3x2 c.val certs = true) {℘ : (ZMod 3)[X]}
    (h℘ : ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6) (hder : derivative ℘ = C c) :
    ∃ e ∈ certs, ℘ = toNatPoly 3 e.1 := by
  classical
  refine forall_mem_filter_monicIrreduciblesFinset_of_certs 3 6 (by decide)
    (fun g ↦ derivative g = C c) certs [] (by decide) (fun g hg_mon hg_deg hg_der ↦ ?_) ℘
    (Finset.mem_filter.mpr ⟨h℘, hder⟩)
  simp only [cov3x2, List.all_eq_true, List.mem_range] at hcov
  exact cover_three_of_bool (polyToNatList_three_six hg_mon hg_deg c hg_der)
    (by simpa using hcov (g.coeff 0).val (ZMod.val_lt _) (g.coeff 3).val (ZMod.val_lt _))

private lemma mem_irrListThreeSixWilson_of_der2 {℘ : (ZMod 3)[X]}
    (h℘ : ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6) (hder2 : derivative (derivative ℘) = 0) :
    ∃ e ∈ irrListThreeSixWilson, ℘ = toNatPoly 3 e.1 := by
  classical
  refine forall_mem_filter_monicIrreduciblesFinset_of_certs 3 6 (by decide)
    (fun g ↦ derivative (derivative g) = 0) irrListThreeSixWilson redCertsThreeSixWilson
    redCertsThreeSixWilson_ok (fun g hg_mon hg_deg hg_der2 ↦ ?_) ℘
    (Finset.mem_filter.mpr ⟨h℘, hder2⟩)
  have h := threeSixWilsonCov_ok; simp only [threeSixWilsonCov, List.all_eq_true,
    List.mem_range] at h
  exact cover_three_of_bool (polyToNatList_three_six_wilson hg_mon hg_deg hg_der2)
    (h (g.coeff 0).val (ZMod.val_lt _) (g.coeff 1).val (ZMod.val_lt _)
      (g.coeff 3).val (ZMod.val_lt _) (g.coeff 4).val (ZMod.val_lt _))

/-- **Example 7.4(1) (`q = 3, d = 6`, exact divisibility and multiplicity `2`)**: over `ZMod 3`,
a monic irreducible `℘` of degree `6` divides `L_5 + 1` (resp. `L_5 - 1`) if and only if
`derivative ℘ = C 1` (resp. `C (-1)`), and whenever it divides it does so with exact multiplicity
`2` (`℘ ^ 2 ∣ L_5 ± 1` and `¬ (℘ ^ 3 ∣ L_5 ± 1)`). -/
theorem exact_deg_six_factor_carlitzL_five_zmod_three :
    (∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      (℘ ∣ carlitzL (ZMod 3) 5 + 1 ↔ derivative ℘ = C 1)) ∧
    (∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      ℘ ∣ carlitzL (ZMod 3) 5 + 1 →
        ℘ ^ 2 ∣ carlitzL (ZMod 3) 5 + 1 ∧ ¬ (℘ ^ 3 ∣ carlitzL (ZMod 3) 5 + 1)) ∧
    (∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      (℘ ∣ carlitzL (ZMod 3) 5 - 1 ↔ derivative ℘ = C (-1))) ∧
    (∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      ℘ ∣ carlitzL (ZMod 3) 5 - 1 →
        ℘ ^ 2 ∣ carlitzL (ZMod 3) 5 - 1 ∧ ¬ (℘ ^ 3 ∣ carlitzL (ZMod 3) 5 - 1)) := by
  have hiff : ∀ (c : ZMod 3), c ≠ 0 → ∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      (℘ ∣ carlitzL (ZMod 3) 5 - C c ↔ derivative ℘ = C (-c)) := fun c hc ℘ h℘ ↦ by
    obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp h℘
    have hs : (-1 : (ZMod 3)[X]) ^ (6 - 1) * C c = C (-c) := by
      rw [show (6 - 1 : ℕ) = 2 * 2 + 1 from rfl, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one, neg_one_mul, C_neg]
    exact specialWilson_iff_deriv (by decide : 1 < 6) hc hmon hirr hdeg hs
  have hiff_pos : ∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      (℘ ∣ carlitzL (ZMod 3) 5 + 1 ↔ derivative ℘ = C 1) := fun ℘ h℘ ↦ by
    simpa only [C_neg, C_1, sub_neg_eq_add, neg_neg] using hiff (-1) (by decide) ℘ h℘
  have hiff_neg : ∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      (℘ ∣ carlitzL (ZMod 3) 5 - 1 ↔ derivative ℘ = C (-1)) := fun ℘ h℘ ↦ by
    simpa only [C_1] using hiff 1 (by decide) ℘ h℘
  have horbit : ∀ (base : List ℕ) (certs : IrrList) (H : (ZMod 3)[X]),
      certs.all (fun e ↦ inThreeOrbit base e.1) = true →
      (∀ r : ZMod 3, H.comp (X + C r) = H) → ¬ ((toNatPoly 3 base) ^ 3 ∣ H) →
      ∀ e ∈ certs, ¬ ((toNatPoly 3 e.1) ^ 3 ∣ H) := by
    intro base certs H hall hH hnot e he
    have horb := (List.all_eq_true.mp hall) e he
    simp only [inThreeOrbit, List.any_eq_true, beq_iff_eq] at horb; obtain ⟨c, _, hc_eq⟩ := horb
    rw [toNatPoly_eq_of_natPolyTrim_eq hc_eq, toNatPoly_natPolyCompXAdd]
    exact not_pow_dvd_comp_X_add_C (c : ZMod 3) 3 (hH _) hnot
  refine ⟨hiff_pos, fun ℘ h℘ hdvd ↦ ?_, hiff_neg, fun ℘ h℘ hdvd ↦ ?_⟩
  · obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp h℘
    have hpow := pow_char_sub_one_dvd_carlitzL_sub_C (by decide : 1 < 6)
      (by decide : (-1 : ZMod 3) ≠ 0) hmon hirr hdeg
      (by simpa only [C_neg, C_1, sub_neg_eq_add] using hdvd)
    rw [ZMod.ringChar_zmod_n] at hpow; simp only [C_neg, C_1, sub_neg_eq_add] at hpow
    obtain ⟨e, he_mem, rfl⟩ := mem_irrListThreeSix_of_deriv 1 irrListThreeSixPosOne
      (by simpa [show (1 : ZMod 3).val = 1 from rfl] using cov3x2_1_ok) h℘ ((hiff_pos ℘ h℘).mp hdvd)
    have hnot := not_dvd_of_cubeRow 2 threeSixPosOneBaseRow threeSixPosOneBaseRow_ok
    rw [show (C ((2 : ℕ) : ZMod 3) : (ZMod 3)[X]) = -1 from by
      rw [← C_1, ← C_neg]; exact congrArg C (by decide), sub_neg_eq_add] at hnot
    exact ⟨hpow, horbit threeSixPosOneBaseRow.1 irrListThreeSixPosOne (carlitzL (ZMod 3) 5 + 1)
      irrListThreeSixPosOne_orbit_ok
      (fun r ↦ by rw [add_comp, carlitzL_comp_X_add_C, one_comp]) hnot e he_mem⟩
  · obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp h℘
    have hpow := pow_char_sub_one_dvd_carlitzL_sub_C (by decide : 1 < 6)
      (by decide : (1 : ZMod 3) ≠ 0) hmon hirr hdeg (by simpa only [C_1] using hdvd)
    rw [ZMod.ringChar_zmod_n] at hpow; simp only [C_1] at hpow
    obtain ⟨e, he_mem, rfl⟩ := mem_irrListThreeSix_of_deriv (-1) irrListThreeSixNegOne
      (by simpa [show (-1 : ZMod 3).val =
        2 from rfl] using cov3x2_2_ok) h℘ ((hiff_neg ℘ h℘).mp hdvd)
    have hnot := not_dvd_of_cubeRow 1 threeSixNegOneBaseRow threeSixNegOneBaseRow_ok
    rw [Nat.cast_one, C_1] at hnot
    exact ⟨hpow, horbit threeSixNegOneBaseRow.1 irrListThreeSixNegOne (carlitzL (ZMod 3) 5 - 1)
      irrListThreeSixNegOne_orbit_ok
      (fun r ↦ by rw [sub_comp, carlitzL_comp_X_add_C, one_comp]) hnot e he_mem⟩

/-- **Example 7.4(1) (`q = 3, d = 6`, exact multiplicity `1` in `-L_5'`)**: over `ZMod 3`, every
monic irreducible polynomial `℘` of degree `6` dividing `-derivative (carlitzL (ZMod 3) 5)` does so
with multiplicity at most `1` (`¬ (℘ ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5))`). -/
theorem exact_deg_six_multiplicity_neg_derivative_carlitzL_five_zmod_three :
    ∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 6,
      ℘ ∣ -derivative (carlitzL (ZMod 3) 5) → ¬ (℘ ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5)) := by
  intro ℘ h℘ hdvd; obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp h℘
  have hp3 : 2 < ringChar (ZMod 3) := by rw [ZMod.ringChar_zmod_n]; decide
  have hder2 : derivative (derivative ℘) = 0 :=
    ((wilson_tfae_carlitzHarmonic hp3 hmon hirr hdeg).out 3 2).mp
      (by simpa only [show (6 - 1 : ℕ) = 5 from rfl] using hdvd)
  obtain ⟨e, he_mem, rfl⟩ := mem_irrListThreeSixWilson_of_der2 h℘ hder2
  have horb := (List.all_eq_true.mp irrListThreeSixWilson_orbit_ok) e he_mem
  simp only [inThreeOrbit, List.any_eq_true, beq_iff_eq] at horb
  obtain ⟨r, hr_mem, c, _, hc_eq⟩ := horb
  have hnot_base := not_dvd_of_sqRow r ((List.all_eq_true.mp threeSixWilsonBaseRows_ok) r hr_mem)
  have hcomp : (-derivative (carlitzL (ZMod 3) 5)).comp (X + C (-(c : ZMod 3))) =
      -derivative (carlitzL (ZMod 3) 5) := by
    have hc := congrArg derivative (carlitzL_comp_X_add_C (ZMod 3) 5 (-(c : ZMod 3)))
    rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul] at hc
    rw [neg_comp, hc]
  rw [toNatPoly_eq_of_natPolyTrim_eq hc_eq, toNatPoly_natPolyCompXAdd]
  exact not_pow_dvd_comp_X_add_C (c : ZMod 3) 2 hcomp hnot_base

/-- **Example 7.4(1) (`q = 3, d = 9`, multiplicity at least `2` in `L_8 - 1`)**: over `ZMod 3`,
every monic irreducible polynomial `℘` of degree `9` dividing `carlitzL (ZMod 3) 8 ^ 2 - 1`
satisfies `℘ ^ 2 ∣ carlitzL (ZMod 3) 8 - 1`. -/
theorem pow_two_dvd_carlitzL_eight_sub_one_zmod_three :
    ∀ ℘ ∈ monicIrreduciblesFinset (ZMod 3) 9,
      ℘ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1 → ℘ ^ 2 ∣ carlitzL (ZMod 3) 8 - 1 := by
  classical
  intro ℘ h℘ hdvd; obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp h℘
  have hfac : carlitzL (ZMod 3) 8 ^ 2 - 1 =
      (carlitzL (ZMod 3) 8 - 1) * (carlitzL (ZMod 3) 8 + 1) := by ring
  have hdvd1 : ℘ ∣ carlitzL (ZMod 3) 8 - 1 := by
    rw [hfac] at hdvd; rcases hirr.prime.dvd_mul.mp hdvd with hsub | hadd
    · exact hsub
    · exfalso
      have hs : (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (-1 : ZMod 3) = C (-1) := by
        rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow, one_mul]
      have hder := (specialWilson_iff_deriv (by decide : 1 < 9) (by decide : (-1 : ZMod 3) ≠ 0)
        hmon hirr hdeg hs).mp (by simpa only [C_neg, C_1, sub_neg_eq_add] using hadd)
      obtain ⟨_, he, _⟩ := forall_mem_filter_monicIrreduciblesFinset_of_certs 3 9 (by decide)
        (fun g ↦ derivative g = C (-1)) [] redCertsThreeNineNegOne redCertsThreeNineNegOne_ok
        (fun g hg_mon hg_deg hg_der ↦ by
          have h := cov3x3Neg_ok; simp only [cov3x3Neg, List.all_eq_true, List.mem_range] at h
          exact cover_three_of_bool (polyToNatList_three_nine hg_mon hg_deg (-1) hg_der) (by
            simpa using h (g.coeff 0).val (ZMod.val_lt _) (g.coeff 3).val (ZMod.val_lt _)
              (g.coeff 6).val (ZMod.val_lt _)))
        ℘ (Finset.mem_filter.mpr ⟨h℘, hder⟩)
      exact List.not_mem_nil he
  have hpow := pow_char_sub_one_dvd_carlitzL_sub_C (by decide : 1 < 9)
    (by decide : (1 : ZMod 3) ≠ 0) hmon hirr hdeg (by simpa only [C_1] using hdvd1)
  rw [ZMod.ringChar_zmod_n] at hpow; simpa only [C_1] using hpow

end ExactMultiplicity

/-! ### 4. Joint Non-Vacuity Benchmark -/

section Benchmark

private lemma witness_cert1_ok : natRabinCertValid 3 6 [2, 1, 0, 0, 0, 0, 1]
    [(2, [2, 2, 0, 2], [0, 2, 1, 1, 2, 2]), (3, [2], [0, 2, 2])] = true := by decide
private lemma witness_cert2_ok : natRabinCertValid 3 6 [2, 2, 0, 0, 0, 0, 1]
    [(2, [2, 1, 0, 1], [0, 2, 2, 1, 1, 2]), (3, [2], [0, 2, 1])] = true := by decide
private lemma witness_cert3_ok : natRabinCertValid 3 6 [1, 0, 0, 1, 1, 0, 1]
    [(2, [2, 1, 2, 1], [2, 2, 1, 0, 2]), (3, [0, 2, 0, 2], [1, 0, 2, 1, 2])] = true := by decide
private lemma witness_cert4_ok : natRabinCertValid 3 9 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1]
    [(3, [0, 0, 1, 2, 0, 2, 1], [1, 0, 2, 0, 2, 0, 1, 2, 2])] = true := by decide

/-- Exact-multiplicity joint non-vacuity benchmark for Example 7.4(1), verifying exact
multiplicity `2` in `L_5 + 1` and `L_5 - 1`, exact multiplicity `1` in `-derivative (L_5)`, and
multiplicity at least `2` in `L_8 - 1` for explicit irreducible polynomial witnesses via
`toNatPoly`. -/
theorem factorizationExamples_exact_mult_nonvacuity :
    let ℘₁ : (ZMod 3)[X] := toNatPoly 3 [2, 1, 0, 0, 0, 0, 1]
    let ℘₂ : (ZMod 3)[X] := toNatPoly 3 [2, 2, 0, 0, 0, 0, 1]
    let ℘₃ : (ZMod 3)[X] := toNatPoly 3 [1, 0, 0, 1, 1, 0, 1]
    let ℘₄ : (ZMod 3)[X] := toNatPoly 3 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1]
    (℘₁ ∈ monicIrreduciblesFinset (ZMod 3) 6 ∧
      ℘₁ ^ 2 ∣ carlitzL (ZMod 3) 5 + 1 ∧ ¬ (℘₁ ^ 3 ∣ carlitzL (ZMod 3) 5 + 1)) ∧
    (℘₂ ∈ monicIrreduciblesFinset (ZMod 3) 6 ∧
      ℘₂ ^ 2 ∣ carlitzL (ZMod 3) 5 - 1 ∧ ¬ (℘₂ ^ 3 ∣ carlitzL (ZMod 3) 5 - 1)) ∧
    (℘₃ ∈ monicIrreduciblesFinset (ZMod 3) 6 ∧
      ℘₃ ∣ -derivative (carlitzL (ZMod 3) 5) ∧
      ¬ (℘₃ ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5))) ∧
    (℘₄ ∈ monicIrreduciblesFinset (ZMod 3) 9 ∧
      ℘₄ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1 ∧ ℘₄ ^ 2 ∣ carlitzL (ZMod 3) 8 - 1) := by
  intro ℘₁ ℘₂ ℘₃ ℘₄
  obtain ⟨hm1, hd1, hi1⟩ := irreducible_of_natRabinCertValid witness_cert1_ok
  obtain ⟨hm2, hd2, hi2⟩ := irreducible_of_natRabinCertValid witness_cert2_ok
  obtain ⟨hm3, hd3, hi3⟩ := irreducible_of_natRabinCertValid witness_cert3_ok
  obtain ⟨hm4, hd4, hi4⟩ := irreducible_of_natRabinCertValid witness_cert4_ok
  have h1 := mem_monicIrreduciblesFinset.mpr ⟨hm1, hi1, hd1⟩
  have h2 := mem_monicIrreduciblesFinset.mpr ⟨hm2, hi2, hd2⟩
  have h3 := mem_monicIrreduciblesFinset.mpr ⟨hm3, hi3, hd3⟩
  have h4 := mem_monicIrreduciblesFinset.mpr ⟨hm4, hi4, hd4⟩
  have hc : ∀ n : ZMod 3, n = -1 → (C n + 1 : (ZMod 3)[X]) = 0 := fun _ h ↦ by
    rw [h, C_neg, C_1, neg_add_cancel]
  have h1d : ℘₁ ∣ carlitzL (ZMod 3) 5 + 1 := (exact_deg_six_factor_carlitzL_five_zmod_three.1 ℘₁
    h1).mpr (by rw [show ℘₁ =
      C (2 : ZMod 3) + X + X ^ 6 by simp [℘₁]; ring]; simp [hc 5 (by decide)])
  have h2d : ℘₂ ∣ carlitzL (ZMod 3) 5 - 1 :=
    (exact_deg_six_factor_carlitzL_five_zmod_three.2.2.1 ℘₂ h2).mpr (by
      rw [show ℘₂ = C (2 : ZMod 3) + C (2 : ZMod 3) * X + X ^ 6 by simp [℘₂]; ring]
      simp [hc 5 (by decide), show (2 : ZMod 3) = -1 by decide])
  have h3d : ℘₃ ∣ -derivative (carlitzL (ZMod 3) 5) :=
    ((wilson_tfae_carlitzHarmonic (by rw [ZMod.ringChar_zmod_n]; decide) hm3 hi3 hd3).out 2 3).mp
      (by rw [show toNatPoly 3 [1, 0, 0, 1, 1, 0, 1] = 1 + X ^ 3 + X ^ 4 + X ^ 6 by simp; ring]
          simp [hc 2 (by decide), hc 5 (by decide)])
  have h4d1 : ℘₄ ∣ carlitzL (ZMod 3) 8 - 1 := by
    have hs : (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (1 : ZMod 3) = C 1 := by
      rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow, one_mul]
    simpa only [C_1] using (specialWilson_iff_deriv (by decide : 1 < 9)
      (by decide : (1 : ZMod 3) ≠ 0) hm4 hi4 hd4 hs).mpr (by
        rw [show toNatPoly 3 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1] = C (2 : ZMod 3) + X + X ^ 6 + X ^ 9
          by simp; ring]; simp [hc 5 (by decide), hc 8 (by decide)])
  have h4d2 : ℘₄ ∣ carlitzL (ZMod 3) 8 ^ 2 - 1 := by
    rw [show carlitzL (ZMod 3) 8 ^ 2 - 1 =
      (carlitzL (ZMod 3) 8 - 1) * (carlitzL (ZMod 3) 8 + 1) by ring]
    exact dvd_mul_of_dvd_left h4d1 _
  exact ⟨⟨h1, exact_deg_six_factor_carlitzL_five_zmod_three.2.1 ℘₁ h1 h1d⟩,
    ⟨h2, exact_deg_six_factor_carlitzL_five_zmod_three.2.2.2 ℘₂ h2 h2d⟩,
    ⟨h3, h3d, exact_deg_six_multiplicity_neg_derivative_carlitzL_five_zmod_three ℘₃ h3 h3d⟩,
    ⟨h4, h4d2, pow_two_dvd_carlitzL_eight_sub_one_zmod_three ℘₄ h4 h4d2⟩⟩

end Benchmark
end Papers.arxiv_2211_01076
end
