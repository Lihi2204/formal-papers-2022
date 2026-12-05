module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Basic.Sign.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_03602.HormanderSignTable
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Tarski's Transfer Principle and Computable Prenex Real-Arithmetic QE

This module exports the two main consequences of the Hörmander sign-table engine
(`Papers.arxiv_2209_03602.HormanderSignTable`):

1. `tarski_transfer_sign`: Tarski's Transfer Principle between `ℝ` and any real closed
   extension `f : ℝ →+* F`, used in the proofs of Theorem 4 (Real Nullstellensatz) and
   the Krivine–Stengle Positivstellensatz (for Theorem 3).
2. `decideSignPrenex` and `decideSignPrenex_eq_true_iff`: a fully computable (zero `Classical`)
   decision procedure for arbitrary prenex polynomial sign formulas with rational coefficients
   over `ℝ`, used for Section 4.1 (Decidability of TBSP).
-/

namespace Papers.arxiv_2209_03602

public section

open Polynomial Hormander

/-! ### Part 4: Tarski's Transfer Principle for Multivariate Real Polynomials -/

section TarskiTransfer

/-- Convert a univariate polynomial over `A` of degree `≤ D` to a fixed-length list of `D + 1`
coefficients. -/
private def polyToFixedList {A : Type*} [CommRing A] (D : ℕ) (p : Polynomial A) : List A :=
  List.ofFn fun i : Fin (D + 1) ↦ p.coeff i.1

private theorem evalPoly1_polyToFixedList {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (D : ℕ) (p : Polynomial A) (hp : p.natDegree ≤ D) :
    evalPoly1 φ (polyToFixedList D p) = p.map φ := by
  ext k
  rw [coeff_evalPoly1, Polynomial.coeff_map]
  simp only [polyToFixedList, List.length_ofFn, List.getElem_ofFn]
  by_cases h : k < D + 1
  · rw [dite_eq_left h]
  · rw [dite_eq_right h, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private theorem polyToFixedList_map {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (D : ℕ) (p : Polynomial A) :
    polyToFixedList D (p.map g) = (polyToFixedList D p).map g := by
  simp only [polyToFixedList, List.map_ofFn, Function.comp_def, Polynomial.coeff_map]

/-- **Tarski's Transfer Principle** for polynomial sign conditions: if a finite family of
multivariate polynomials `P : Fin k → MvPolynomial (Fin n) ℝ` realizes a sign vector `σ` at some
point `x ∈ Fⁿ` of a real closed extension `f : ℝ →+* F`, then it already realizes `σ` at some
point `y ∈ ℝⁿ`. -/
theorem tarski_transfer_sign {n k : ℕ}
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (f : ℝ →+* F)
    (P : Fin k → MvPolynomial (Fin n) ℝ) (σ : Fin k → SignType) :
    (∃ x : Fin n → F, ∀ i,
      SignType.sign (MvPolynomial.eval x (MvPolynomial.map f (P i))) = σ i) →
    ∃ y : Fin n → ℝ, ∀ i, SignType.sign (MvPolynomial.eval y (P i)) = σ i := by
  induction n generalizing k with
  | zero =>
    rintro ⟨x, hx⟩
    refine ⟨Fin.elim0, fun i ↦ ?_⟩
    have hf_mono : StrictMono f := RingHom.strictMono_of_isRealClosed f
    have hsign_f : ∀ r : ℝ, SignType.sign (f r) = SignType.sign r := fun r ↦ by
      rcases lt_trichotomy r 0 with h | rfl | h
      · rw [sign_neg h, sign_neg (by simpa [map_zero] using hf_mono h)]
      · simp
      · rw [sign_pos h, sign_pos (by simpa [map_zero] using hf_mono h)]
    have hev : MvPolynomial.eval x (MvPolynomial.map f (P i)) =
        f (MvPolynomial.eval Fin.elim0 (P i)) := by
      rw [MvPolynomial.eval_map]
      have hring : MvPolynomial.eval₂Hom f x = f.comp (MvPolynomial.eval Fin.elim0) := by
        apply MvPolynomial.ringHom_ext'
        · ext c; simp
        · intro j; exact Fin.elim0 j
      exact RingHom.congr_fun hring (P i)
    rw [← hsign_f, ← hev, hx i]
  | succ n ih =>
    rintro ⟨x, hx⟩
    let Q : Fin k → Polynomial (MvPolynomial (Fin n) ℝ) :=
      fun i ↦ MvPolynomial.finSuccEquiv ℝ n (P i)
    let D : ℕ := Finset.univ.sup fun i : Fin k ↦ (Q i).natDegree
    let init : List (List (MvPolynomial (Fin n) ℝ)) :=
      List.ofFn fun i : Fin k ↦ polyToFixedList D (Q i)
    let sysR := buildClosedSystem D init
    let sysF := mapClosedSystem (MvPolynomial.map f) sysR
    have hinit_deg : ∀ p ∈ init, p.length ≤ D + 1 := by
      intro p hp
      simp only [init, List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      simp [polyToFixedList]
    obtain ⟨hclosedR, hlenR, hprefR⟩ := isClosed_buildClosedSystem D init hinit_deg
    have hinitF_eq : init.map (List.map (MvPolynomial.map f)) =
        List.ofFn fun i : Fin k ↦
          polyToFixedList D (MvPolynomial.finSuccEquiv F n (MvPolynomial.map f (P i))) := by
      apply List.ext_getElem
      · simp [init]
      · intro i h1 h2
        simp only [init, List.getElem_map, List.getElem_ofFn,
          MvPolynomial.finSuccEquiv_map, polyToFixedList_map, Q]
    have hsysF_eq : sysF = buildClosedSystem D (init.map (List.map (MvPolynomial.map f))) :=
      (buildClosedSystem_map (MvPolynomial.map f) D init).symm
    have hinitF_deg : ∀ p ∈ init.map (List.map (MvPolynomial.map f)), p.length ≤ D + 1 := by
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      simpa using hinit_deg q hq
    obtain ⟨hclosedF, hlenF, hprefF⟩ := isClosed_buildClosedSystem D _ hinitF_deg
    rw [← hsysF_eq] at hclosedF hlenF hprefF
    -- Pull back the leading-coefficient sign vector at `x' = Fin.tail x` from `Fⁿ` to `ℝⁿ`!
    let N := sysR.polys.length
    let LC : Fin N → MvPolynomial (Fin n) ℝ :=
      fun j ↦ (sysR.polys.getD j.1 []).getLastD 0
    let x0 : F := x 0
    let x' : Fin n → F := Fin.tail x
    let τ : Fin N → SignType :=
      fun j ↦ SignType.sign (MvPolynomial.eval x' (MvPolynomial.map f (LC j)))
    obtain ⟨y', hy'⟩ := ih LC τ ⟨x', fun _ ↦ rfl⟩
    -- At `x'` in `F` and `y'` in `ℝ`, the `lcSign` vectors agree on every `j < N`!
    let lcSignF : ℕ → SignType := fun j ↦
      SignType.sign (MvPolynomial.eval x' ((sysF.polys.getD j []).getLastD 0))
    let lcSignR : ℕ → SignType := fun j ↦
      SignType.sign (MvPolynomial.eval y' ((sysR.polys.getD j []).getLastD 0))
    have hlc_eq : lcSignF = lcSignR := by
      funext j
      by_cases hj : j < N
      · have hgetF : sysF.polys.getD j [] = (sysR.polys.getD j []).map (MvPolynomial.map f) := by
          simp only [sysF, mapClosedSystem]
          rw [getD_eq_getElem _ _ (by simpa [N] using hj), List.getElem_map,
            getD_eq_getElem _ _ hj]
        simp only [lcSignF, lcSignR, hgetF, getLastD_map]
        exact (hy' ⟨j, hj⟩).symm
      · have h1 : sysF.polys.getD j [] = [] :=
          getD_eq_default _ _ (by simp [sysF, mapClosedSystem]; omega)
        have h2 : sysR.polys.getD j [] = [] := getD_eq_default _ _ (by omega)
        change SignType.sign ((MvPolynomial.eval x') ((sysF.polys.getD j []).getLastD 0)) =
          SignType.sign ((MvPolynomial.eval y') ((sysR.polys.getD j []).getLastD 0))
        rw [h1, h2]
        simp
    have hmeta_eq : sysF.toMeta = sysR.toMeta := toMeta_mapClosedSystem (MvPolynomial.map f) sysR
    -- Obtain the Hörmander sign tables in `F` (at `x'`) and `ℝ` (at `y'`).
    obtain ⟨rootsF, htF⟩ :=
      isSignTableFor_computeSignTable hclosedF (MvPolynomial.eval x') D (le_refl D)
    obtain ⟨rootsR, htR⟩ :=
      isSignTableFor_computeSignTable hclosedR (MvPolynomial.eval y') D (le_refl D)
    -- The evaluation at `x0 ∈ F` gives a column in `computeSignTable` over `F`...
    let fullSig : ℕ → SignType := fun j ↦
      SignType.sign ((evalPoly1 (MvPolynomial.eval x') (sysF.polys.getD j [])).eval x0)
    have hcol_mem : ∃ col ∈ computeSignTable sysF.toMeta lcSignF D,
        ∀ j < sysF.toMeta.size, col j = fullSig j :=
      (exists_sign_iff_mem_cols htF (fun j hj ↦ hclosedF.len_le j hj) fullSig).1
        ⟨x0, fun _ _ ↦ rfl⟩
    -- ...which is the EXACT SAME table over `ℝ`!
    rw [hmeta_eq, hlc_eq] at hcol_mem
    obtain ⟨y0, hy0⟩ :=
      (exists_sign_iff_mem_cols htR (fun j hj ↦ hclosedR.len_le j hj) fullSig).2 hcol_mem
    refine ⟨Fin.cons y0 y', fun i ↦ ?_⟩
    have hi_init : i.1 < init.length := by simp [init]
    have hi_size : i.1 < sysR.toMeta.size := lt_of_lt_of_le hi_init hlenR
    have hmatch := hy0 i.1 hi_size
    -- Identify `evalPoly1 (eval y') (sysR[i])` at `y0` with `eval (Fin.cons y0 y') (P i)`.
    have hR_eval : (evalPoly1 (MvPolynomial.eval y') (sysR.polys.getD i.1 [])).eval y0 =
        MvPolynomial.eval (Fin.cons y0 y') (P i) := by
      have hne_init : ¬ (init.getD i.1 []).isEmpty := by
        rw [getD_eq_getElem _ _ hi_init]
        simp [init, polyToFixedList]
      rw [hprefR i.1 hi_init, ite_eq_right hne_init, getD_eq_getElem _ _ hi_init]
      simp only [init, List.getElem_ofFn]
      have hdeg_i : (Q i).natDegree ≤ D := Finset.le_sup (f := fun j : Fin k ↦ (Q j).natDegree)
        (Finset.mem_univ i)
      rw [evalPoly1_polyToFixedList _ D (Q i) hdeg_i, MvPolynomial.eval_eq_eval_mv_eval']
    have hF_eval : (evalPoly1 (MvPolynomial.eval x') (sysF.polys.getD i.1 [])).eval x0 =
        MvPolynomial.eval x (MvPolynomial.map f (P i)) := by
      have hi_initF : i.1 < (init.map (List.map (MvPolynomial.map f))).length := by
        simp [init]
      have hne_initF : ¬ ((init.map (List.map (MvPolynomial.map f))).getD i.1 []).isEmpty := by
        rw [getD_eq_getElem _ _ hi_initF]
        simp [init, polyToFixedList]
      rw [hprefF i.1 hi_initF, ite_eq_right hne_initF, hinitF_eq,
        getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      have hdeg_i : (MvPolynomial.finSuccEquiv F n (MvPolynomial.map f (P i))).natDegree ≤ D := by
        rw [MvPolynomial.finSuccEquiv_map]
        exact le_trans Polynomial.natDegree_map_le
          (Finset.le_sup (f := fun j : Fin k ↦ (Q j).natDegree) (Finset.mem_univ i))
      rw [evalPoly1_polyToFixedList _ D _ hdeg_i, ← MvPolynomial.eval_eq_eval_mv_eval']
      simp [x0, x']
    rw [← hR_eval, hmatch, show fullSig i.1 =
      SignType.sign (MvPolynomial.eval x (MvPolynomial.map f (P i))) by rw [← hF_eval], hx i]

end TarskiTransfer

/-! ### Part 5: Computable Prenex Quantifier Elimination over `ℚ` -/

section ComputableQE

/-- First-order quantifier kind for computable prenex real arithmetic. -/
inductive Quantifier where
  | ex
  | all
  deriving DecidableEq, Repr

/-- Computable recursive representation of `n`-variable rational polynomials:
`RatPoly 0 = ℚ` and `RatPoly (n + 1) = List (RatPoly n)` (univariate in variable `0`). -/
abbrev RatPoly : ℕ → Type
  | 0 => ℚ
  | n + 1 => List (RatPoly n)

/-- Evaluate a `RatPoly n` at a point `x : Fin n → ℝ`. -/
@[expose] def evalRatPoly : {n : ℕ} → (Fin n → ℝ) → RatPoly n → ℝ
  | 0, _, q => (q : ℝ)
  | _ + 1, x, cs =>
    cs.foldr (fun c acc ↦ evalRatPoly (Fin.tail x) c + x 0 * acc) 0

/-- Coefficient-wise addition of dense polynomial coefficient lists. -/
@[expose] def listAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => add a b :: listAdd add as bs

/-- Cauchy-product multiplication of dense polynomial coefficient lists. -/
@[expose] def listMul {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => listAdd add (bs.map (mul a)) (zero :: listMul zero add mul as bs)

/-- Zero polynomial in `RatPoly n`. -/
@[expose] def ratPolyZero : (n : ℕ) → RatPoly n
  | 0 => 0
  | _ + 1 => []

/-- Addition of `RatPoly n`. -/
@[expose] def ratPolyAdd : {n : ℕ} → RatPoly n → RatPoly n → RatPoly n
  | 0, a, b => a + b
  | n + 1, as, bs => listAdd (ratPolyAdd (n := n)) as bs

/-- Negation of `RatPoly n`. -/
@[expose] def ratPolyNeg : {n : ℕ} → RatPoly n → RatPoly n
  | 0, a => -a
  | n + 1, as => as.map (ratPolyNeg (n := n))

/-- Constant `1` in `RatPoly n`. -/
@[expose] def ratPolyOne : (n : ℕ) → RatPoly n
  | 0 => 1
  | n + 1 => [ratPolyOne n]

/-- Constant `q : ℚ` in `RatPoly n`. -/
@[expose] def ratPolyConst : (n : ℕ) → ℚ → RatPoly n
  | 0, q => q
  | n + 1, q => [ratPolyConst n q]

/-- Variable `X i` in `RatPoly n`. -/
@[expose] def ratPolyVar : {n : ℕ} → Fin n → RatPoly n
  | n + 1, ⟨0, _⟩ => [ratPolyZero n, ratPolyOne n]
  | _ + 1, ⟨i + 1, hi⟩ => [ratPolyVar ⟨i, Nat.lt_of_succ_lt_succ hi⟩]

/-- Multiplication of `RatPoly n`. -/
@[expose] def ratPolyMul : {n : ℕ} → RatPoly n → RatPoly n → RatPoly n
  | 0, a, b => a * b
  | n + 1, as, bs =>
    listMul (ratPolyZero n) (ratPolyAdd (n := n)) (ratPolyMul (n := n)) as bs

/-- Subtraction of `RatPoly n`. -/
@[expose] def ratPolySub {n : ℕ} (a b : RatPoly n) : RatPoly n :=
  ratPolyAdd a (ratPolyNeg b)

/-- Computable variable renaming `RatPoly k → RatPoly K` along `f : Fin k → Fin K`. -/
@[expose] def ratPolyRename : {k K : ℕ} → (Fin k → Fin K) → RatPoly k → RatPoly K
  | 0, K, _, q => ratPolyConst K q
  | _ + 1, K, f, cs =>
    cs.foldr (fun c acc ↦
      ratPolyAdd (ratPolyRename (f ∘ Fin.succ) c) (ratPolyMul (ratPolyVar (f 0)) acc))
      (ratPolyZero K)

private def ratPolyNatCast : (n : ℕ) → ℕ → RatPoly n
  | 0, k => (k : ℚ)
  | n + 1, k => [ratPolyNatCast n k]

/-- Convert `RatPoly n` to `MvPolynomial (Fin n) ℚ` (purely for proving ring identities!). -/
private noncomputable def ratPolyToMv : {n : ℕ} → RatPoly n → MvPolynomial (Fin n) ℚ
  | 0, q => MvPolynomial.C q
  | _ + 1, cs =>
    cs.foldr (fun c acc ↦ MvPolynomial.rename Fin.succ (ratPolyToMv c) + MvPolynomial.X 0 * acc) 0

private theorem eval_ratPolyToMv :
    ∀ {n : ℕ} (x : Fin n → ℝ) (p : RatPoly n),
      MvPolynomial.eval x (MvPolynomial.map (Rat.castHom ℝ) (ratPolyToMv p)) =
        evalRatPoly x p
  | 0, _, q => by simp [ratPolyToMv, evalRatPoly]
  | n + 1, x, cs => by
    induction cs with
    | nil => simp [ratPolyToMv, evalRatPoly]
    | cons c cs ih =>
      simp only [ratPolyToMv, evalRatPoly, List.foldr_cons, map_add, map_mul, MvPolynomial.map_X,
        MvPolynomial.eval_X] at ih ⊢
      congr 1
      · rw [← eval_ratPolyToMv (Fin.tail x) c]
        have hring : (MvPolynomial.eval x).comp
            ((MvPolynomial.map (Rat.castHom ℝ)).comp (MvPolynomial.rename Fin.succ).toRingHom) =
            (MvPolynomial.eval (Fin.tail x)).comp (MvPolynomial.map (Rat.castHom ℝ)) := by
          apply MvPolynomial.ringHom_ext'
          · ext q; simp
          · intro j; simp [Fin.tail]
        exact RingHom.congr_fun hring (ratPolyToMv c)
      · congr 1

private theorem ratPolyToMv_zero : ∀ n, ratPolyToMv (ratPolyZero n) = 0
  | 0 => by simp [ratPolyZero, ratPolyToMv]
  | _ + 1 => rfl

private theorem ratPolyToMv_one : ∀ n, ratPolyToMv (ratPolyOne n) = 1
  | 0 => by simp [ratPolyOne, ratPolyToMv]
  | n + 1 => by simp [ratPolyOne, ratPolyToMv, ratPolyToMv_one n]

private theorem ratPolyToMv_natCast :
    ∀ n k, ratPolyToMv (ratPolyNatCast n k) = (k : MvPolynomial (Fin n) ℚ)
  | 0, k => by simp [ratPolyNatCast, ratPolyToMv]
  | n + 1, k => by simp [ratPolyNatCast, ratPolyToMv, ratPolyToMv_natCast n k]

private theorem ratPolyToMv_cons {n : ℕ} (c : RatPoly n) (cs : List (RatPoly n)) :
    ratPolyToMv (n := n + 1) (c :: cs) =
      MvPolynomial.rename Fin.succ (ratPolyToMv c) +
        MvPolynomial.X 0 * ratPolyToMv (n := n + 1) cs :=
  rfl

private theorem ratPolyToMv_add : ∀ {n} (a b : RatPoly n),
    ratPolyToMv (ratPolyAdd a b) = ratPolyToMv a + ratPolyToMv b
  | 0, a, b => by simp [ratPolyAdd, ratPolyToMv]
  | n + 1, a, b => by
    change ratPolyToMv (listAdd (ratPolyAdd (n := n)) a b) = ratPolyToMv a + ratPolyToMv b
    induction a generalizing b with
    | nil => simp [listAdd, ratPolyToMv]
    | cons a as ih =>
      cases b with
      | nil => simp [listAdd, ratPolyToMv]
      | cons b bs =>
        simp only [listAdd, ratPolyToMv_cons, ratPolyToMv_add a b, ih bs, map_add]
        ring

private theorem ratPolyToMv_neg : ∀ {n} (a : RatPoly n),
    ratPolyToMv (ratPolyNeg a) = -ratPolyToMv a
  | 0, a => by simp [ratPolyNeg, ratPolyToMv]
  | n + 1, a => by
    change ratPolyToMv (a.map (ratPolyNeg (n := n))) = -ratPolyToMv a
    induction a with
    | nil => simp [ratPolyToMv]
    | cons a as ih =>
      simp only [List.map_cons, ratPolyToMv_cons, ratPolyToMv_neg a, ih, map_neg]
      ring

private theorem ratPolyToMv_mul : ∀ {n : ℕ} (a b : RatPoly n),
    ratPolyToMv (ratPolyMul a b) = ratPolyToMv a * ratPolyToMv b
  | 0, a, b => by simp [ratPolyMul, ratPolyToMv]
  | n + 1, a, b => by
    change ratPolyToMv (listMul (ratPolyZero n) (ratPolyAdd (n := n))
      (ratPolyMul (n := n)) a b) = ratPolyToMv a * ratPolyToMv b
    induction a with
    | nil => simp [listMul, ratPolyToMv]
    | cons a as ih =>
      have hmap : ∀ cs : List (RatPoly n),
          ratPolyToMv (n := n + 1) (cs.map (fun c ↦ ratPolyMul (n := n) a c)) =
            MvPolynomial.rename Fin.succ (ratPolyToMv a) * ratPolyToMv (n := n + 1) cs := by
        intro cs
        induction cs with
        | nil => simp [ratPolyToMv]
        | cons c cs ihc =>
          simp only [List.map_cons, ratPolyToMv_cons, ratPolyToMv_mul a c, map_mul, ihc]
          ring
      simp only [listMul]
      have hadd := ratPolyToMv_add (n := n + 1) (b.map (ratPolyMul (n := n) a))
        (ratPolyZero n :: listMul (ratPolyZero n) (ratPolyAdd (n := n))
          (ratPolyMul (n := n)) as b)
      change ratPolyToMv (n := n + 1) (listAdd (ratPolyAdd (n := n)) _ _) = _ at hadd
      rw [hadd, hmap b]
      simp only [ratPolyToMv_cons, ratPolyToMv_zero, map_zero, zero_add, ih]
      ring

private theorem ratPolyToMv_sub {n : ℕ} (a b : RatPoly n) :
    ratPolyToMv (ratPolySub a b) = ratPolyToMv a - ratPolyToMv b := by
  simp [ratPolySub, ratPolyToMv_add, ratPolyToMv_neg, sub_eq_add_neg]

private def ratPolyOps (n : ℕ) : CompRingOps (RatPoly n) where
  zero := ratPolyZero n
  add := ratPolyAdd
  sub := ratPolySub
  mul := ratPolyMul
  natCast := ratPolyNatCast n

/-- Prenex quantification over `ℝ`, with `qs 0` as the innermost quantifier (variable `0`) and
`qs (n - 1)` as the outermost quantifier. -/
@[expose] def evalPrenex : {n : ℕ} → (Fin n → Quantifier) → ((Fin n → ℝ) → Prop) → Prop
  | 0, _, R => R Fin.elim0
  | _ + 1, qs, R =>
    evalPrenex (Fin.tail qs) fun x' ↦
      match qs 0 with
      | .ex => ∃ y : ℝ, R (Fin.cons y x')
      | .all => ∀ y : ℝ, R (Fin.cons y x')

/-- Truth of a prenex sign formula over `ℝ` with polynomial list `P : List (RatPoly n)` and
Boolean sign condition `φ : (ℕ → SignType) → Bool` (evaluated on indices `< P.length`). -/
@[expose] def evalSignPrenex {n : ℕ} (qs : Fin n → Quantifier) (P : List (RatPoly n))
    (φ : (ℕ → SignType) → Bool) : Prop :=
  evalPrenex qs fun x ↦
    φ (fun i ↦ if i < P.length then SignType.sign (evalRatPoly x (P.getD i (ratPolyZero n)))
      else 0) = true

/-- **Computable** (zero `Classical`) decision procedure for prenex first-order polynomial sign
sentences over `ℝ` with rational coefficients. -/
def decideSignPrenex : {n : ℕ} → (Fin n → Quantifier) → List (RatPoly n) →
    ((ℕ → SignType) → Bool) → Bool
  | 0, _, P, φ =>
    φ (fun i ↦ if i < P.length then SignType.sign (P.getD i 0) else 0)
  | n + 1, qs, P, φ =>
    let D := P.foldl (fun acc p ↦ max acc p.length) 1 - 1
    let sys := buildClosedSystemC (ratPolyOps n) D P
    let sysMeta := sys.toMeta
    let LCs : List (RatPoly n) := sys.polys.map (fun p ↦ p.getLastD (ratPolyZero n))
    let φMask : (ℕ → SignType) → Bool := fun col ↦
      φ (fun i ↦ if i < P.length then col i else 0)
    let φ' : (ℕ → SignType) → Bool := fun τ ↦
      let cols := computeSignTable sysMeta τ D
      match qs 0 with
      | .ex => cols.any φMask
      | .all => cols.all φMask
    decideSignPrenex (Fin.tail qs) LCs φ'

private theorem evalPrenex_congr {n : ℕ} (qs : Fin n → Quantifier)
    {R₁ R₂ : (Fin n → ℝ) → Prop} (h : ∀ x, R₁ x ↔ R₂ x) :
    evalPrenex qs R₁ ↔ evalPrenex qs R₂ := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [evalPrenex]
    apply ih (Fin.tail qs)
    intro x'
    cases qs 0 with
    | ex => exact exists_congr fun y ↦ h (Fin.cons y x')
    | all => exact forall_congr' fun y ↦ h (Fin.cons y x')

/-- Soundness and completeness of the computable Hörmander decision procedure `decideSignPrenex`:
`decideSignPrenex qs P φ = true ↔ evalSignPrenex qs P φ`. -/
theorem decideSignPrenex_eq_true_iff : ∀ {n : ℕ} (qs : Fin n → Quantifier)
    (P : List (RatPoly n)) (φ : (ℕ → SignType) → Bool),
    decideSignPrenex qs P φ = true ↔ evalSignPrenex qs P φ
  | 0, qs, P, φ => by
    simp only [decideSignPrenex, evalSignPrenex, evalPrenex, evalRatPoly, ratPolyZero]
    have hsign : ∀ q : ℚ, SignType.sign (q : ℝ) = SignType.sign q := fun q ↦ by
      rcases lt_trichotomy q 0 with h | rfl | h
      · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
      · simp
      · rw [sign_pos h, sign_pos (by exact_mod_cast h)]
    have hfun : (fun i ↦ if i < P.length then SignType.sign (P.getD i (0 : ℚ)) else 0) =
        (fun i ↦ if i < P.length then SignType.sign ((P.getD i (0 : ℚ) : ℚ) : ℝ) else 0) := by
      funext i; split_ifs <;> simp [hsign]
    rw [hfun]
  | n + 1, qs, P, φ => by
    simp only [decideSignPrenex, evalSignPrenex, evalPrenex]
    set D := P.foldl (fun acc p ↦ max acc p.length) 1 - 1
    set sys := buildClosedSystemC (ratPolyOps n) D P
    set LCs : List (RatPoly n) := sys.polys.map (fun p ↦ p.getLastD (ratPolyZero n))
    set φMask : (ℕ → SignType) → Bool := fun col ↦
      φ (fun i ↦ if i < P.length then col i else 0)
    set φ' : (ℕ → SignType) → Bool := fun τ ↦
      let cols := computeSignTable sys.toMeta τ D
      match qs 0 with
      | .ex => cols.any φMask
      | .all => cols.all φMask
    rw [decideSignPrenex_eq_true_iff (Fin.tail qs) LCs φ', evalSignPrenex]
    apply evalPrenex_congr (Fin.tail qs)
    intro x'
    -- Translate `sys` into `MvPolynomial (Fin n) ℚ` and evaluate at `x' : Fin n → ℝ`.
    let sysMv : ClosedSystem (MvPolynomial (Fin n) ℚ) :=
      buildClosedSystem D (P.map (List.map ratPolyToMv))
    have hsys_map : mapClosedSystemFn ratPolyToMv sys = sysMv :=
      buildClosedSystemC_map (ratPolyOps n) ratPolyToMv
        (ratPolyToMv_zero n) ratPolyToMv_sub ratPolyToMv_mul (ratPolyToMv_natCast n) D P
    have hP_deg : ∀ p ∈ P.map (List.map ratPolyToMv), p.length ≤ D + 1 := by
      have hfold : ∀ (l : List (RatPoly (n + 1))) (acc : ℕ),
          acc ≤ l.foldl (fun a p ↦ max a p.length) acc ∧
          ∀ q ∈ l, q.length ≤ l.foldl (fun a p ↦ max a p.length) acc := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨le_refl _, fun _ h ↦ by simp at h⟩
        | cons a l ih =>
          intro acc
          obtain ⟨h1, h2⟩ := ih (max acc a.length)
          refine ⟨le_trans (le_max_left _ _) h1, fun q hq ↦ ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 q hq'
      have hpos : 1 ≤ P.foldl (fun a p ↦ max a p.length) 1 := (hfold P 1).1
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      rw [List.length_map]
      have hqle := (hfold P 1).2 q hq
      omega
    obtain ⟨hclosed, hlenP, hprefP⟩ := isClosed_buildClosedSystem D _ hP_deg
    let ev : MvPolynomial (Fin n) ℚ →+* ℝ :=
      (MvPolynomial.eval x').comp (MvPolynomial.map (Rat.castHom ℝ))
    have hev_rat : ∀ q : RatPoly n, ev (ratPolyToMv q) = evalRatPoly x' q := fun q ↦
      eval_ratPolyToMv x' q
    have hmeta_eq : sysMv.toMeta = sys.toMeta := by
      rw [← hsys_map, toMeta_mapClosedSystemFn]
    let τ_x : ℕ → SignType := fun i ↦
      if i < LCs.length then SignType.sign (evalRatPoly x' (LCs.getD i (ratPolyZero n))) else 0
    let lcSignMv : ℕ → SignType := fun i ↦
      SignType.sign (ev ((sysMv.polys.getD i []).getLastD 0))
    have hτ_eq : τ_x = lcSignMv := by
      funext i
      by_cases hi : i < sys.polys.length
      · have hiLC : i < LCs.length := by simpa [LCs] using hi
        have hgetLC : LCs.getD i (ratPolyZero n) =
            (sys.polys.getD i []).getLastD (ratPolyZero n) := by
          simp only [LCs]
          rw [getD_eq_getElem _ _ hiLC, List.getElem_map, getD_eq_getElem _ _ hi]
        have hgetMv : sysMv.polys.getD i [] = (sys.polys.getD i []).map ratPolyToMv := by
          rw [← hsys_map]
          simp only [mapClosedSystemFn]
          rw [getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
            getD_eq_getElem _ _ hi]
        have hlastMv : (sysMv.polys.getD i []).getLastD 0 =
            ratPolyToMv ((sys.polys.getD i []).getLastD (ratPolyZero n)) := by
          rw [hgetMv]
          generalize sys.polys.getD i [] = cs
          cases cs with
          | nil => simp [ratPolyToMv_zero]
          | cons a t =>
            induction t generalizing a with
            | nil => simp
            | cons b t ih => exact ih b
        simp only [τ_x, ite_eq_left hiLC, hgetLC, lcSignMv, hlastMv, hev_rat]
      · have hiLC : ¬ i < LCs.length := by simpa [LCs] using hi
        have hiMv : ¬ i < sysMv.polys.length := by rw [← hsys_map]; simp [mapClosedSystemFn, hi]
        rw [show τ_x i = 0 by simp [τ_x, hiLC]]
        simp only [lcSignMv, getD_eq_default _ _ (Nat.le_of_not_lt hiMv), List.getLastD_nil,
          map_zero, sign_zero]
    obtain ⟨roots, ht⟩ := isSignTableFor_computeSignTable hclosed ev D (le_refl D)
    -- Match polynomial evaluation at `y : ℝ` on inputs `i < P.length`.
    have heval_input : ∀ (y : ℝ) (i : ℕ), i < P.length →
        (evalPoly1 ev (sysMv.polys.getD i [])).eval y =
          evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1))) := by
      intro y i hi
      have hi' : i < (P.map (List.map ratPolyToMv)).length := by simpa using hi
      rw [hprefP i hi']
      have hget : (P.map (List.map ratPolyToMv)).getD i [] =
          (P.getD i []).map ratPolyToMv := by
        rw [getD_eq_getElem _ _ hi', List.getElem_map, getD_eq_getElem _ _ hi]
      rw [hget]
      change (evalPoly1 ev (if ((P.getD i []).map ratPolyToMv).isEmpty then [0]
        else (P.getD i []).map ratPolyToMv)).eval y =
        evalRatPoly (Fin.cons y x') (P.getD i [])
      have hfold_eval : ∀ (cs : List (RatPoly n)),
          (evalPoly1 ev (cs.map ratPolyToMv)).eval y = evalRatPoly (Fin.cons y x') cs := by
        intro cs
        induction cs with
        | nil => simp [evalRatPoly]
        | cons c cs ih =>
          simp only [List.map_cons, evalPoly1_cons, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X, evalRatPoly, List.foldr_cons, Fin.cons_zero,
            Fin.tail_cons, hev_rat, ih]
      cases hcs : P.getD i [] with
      | nil => simp [evalRatPoly]
      | cons c cs =>
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact hfold_eval (c :: cs)
    have hcols_eq :
        computeSignTable sys.toMeta τ_x D = computeSignTable sysMv.toMeta lcSignMv D := by
      rw [hmeta_eq, hτ_eq]
    have hcol_iff : ∀ col ∈ computeSignTable sysMv.toMeta lcSignMv D,
        ∃ y : ℝ, ∀ i < P.length,
          col i =
            SignType.sign (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) := by
      intro col hcol
      obtain ⟨y, hy⟩ :=
        (exists_sign_iff_mem_cols ht (fun j hj ↦ hclosed.len_le j hj) col).2
          ⟨col, hcol, fun _ _ ↦ rfl⟩
      refine ⟨y, fun i hi ↦ ?_⟩
      have hi_sz : i < sysMv.toMeta.size := lt_of_lt_of_le (by simpa using hi) hlenP
      rw [← hy i hi_sz, heval_input y i hi]
    have hy_iff : ∀ y : ℝ, ∃ col ∈ computeSignTable sysMv.toMeta lcSignMv D,
        ∀ i < P.length,
          col i = SignType.sign (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) := by
      intro y
      let σ : ℕ → SignType := fun j ↦
        SignType.sign ((evalPoly1 ev (sysMv.polys.getD j [])).eval y)
      obtain ⟨col, hcol, hmatch⟩ :=
        (exists_sign_iff_mem_cols ht (fun j hj ↦ hclosed.len_le j hj) σ).1 ⟨y, fun _ _ ↦ rfl⟩
      refine ⟨col, hcol, fun i hi ↦ ?_⟩
      have hi_sz : i < sysMv.toMeta.size := lt_of_lt_of_le (by simpa using hi) hlenP
      rw [hmatch i hi_sz]
      exact congrArg SignType.sign (heval_input y i hi)
    change φ' τ_x = true ↔ _
    simp only [φ', hcols_eq]
    cases qs 0 with
    | ex =>
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨col, hcol, hφ⟩
        obtain ⟨y, hy⟩ := hcol_iff col hcol
        refine ⟨y, ?_⟩
        have hfun : (fun i ↦ if i < P.length then
            SignType.sign (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) else 0) =
            (fun i ↦ if i < P.length then col i else 0) := by
          funext i; split_ifs with hi
          · exact (hy i hi).symm
          · rfl
        rw [hfun]; exact hφ
      · rintro ⟨y, hy⟩
        obtain ⟨col, hcol, hmatch⟩ := hy_iff y
        refine ⟨col, hcol, ?_⟩
        have hfun : (fun i ↦ if i < P.length then col i else 0) =
            (fun i ↦ if i < P.length then SignType.sign
              (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) else 0) := by
          funext i; split_ifs with hi
          · exact hmatch i hi
          · rfl
        change φ (fun i ↦ if i < P.length then col i else 0) = true
        rw [hfun]; exact hy
    | all =>
      simp only [List.all_eq_true]
      constructor
      · intro hall y
        obtain ⟨col, hcol, hmatch⟩ := hy_iff y
        have hφ := hall col hcol
        have hfun : (fun i ↦ if i < P.length then
            SignType.sign (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) else 0) =
            (fun i ↦ if i < P.length then col i else 0) := by
          funext i; split_ifs with hi
          · exact (hmatch i hi).symm
          · rfl
        rw [hfun]; exact hφ
      · intro hall col hcol
        obtain ⟨y, hy⟩ := hcol_iff col hcol
        have hfun : (fun i ↦ if i < P.length then col i else 0) =
            (fun i ↦ if i < P.length then SignType.sign
              (evalRatPoly (Fin.cons y x') (P.getD i (ratPolyZero (n + 1)))) else 0) := by
          funext i; split_ifs with hi
          · exact hy i hi
          · rfl
        change φ (fun i ↦ if i < P.length then col i else 0) = true
        rw [hfun]; exact hall y

/-- Unfolded form of `decideSignPrenex_eq_true_iff` directly in terms of `evalPrenex`. -/
theorem decideSignPrenex_eq_true_iff_evalPrenex {n : ℕ} (qs : Fin n → Quantifier)
    (P : List (RatPoly n)) (φ : (ℕ → SignType) → Bool) :
    decideSignPrenex qs P φ = true ↔
      evalPrenex qs fun x ↦
        φ (fun i ↦
          if i < P.length then SignType.sign (evalRatPoly x (P.getD i (ratPolyZero n)))
          else 0) = true :=
  decideSignPrenex_eq_true_iff qs P φ

theorem evalRatPoly_zero {n : ℕ} (x : Fin n → ℝ) : evalRatPoly x (ratPolyZero n) = 0 := by
  rw [← eval_ratPolyToMv, ratPolyToMv_zero, map_zero, map_zero]

theorem evalRatPoly_one {n : ℕ} (x : Fin n → ℝ) : evalRatPoly x (ratPolyOne n) = 1 := by
  rw [← eval_ratPolyToMv, ratPolyToMv_one, map_one, map_one]

theorem evalRatPoly_const : ∀ {n : ℕ} (x : Fin n → ℝ) (q : ℚ),
    evalRatPoly x (ratPolyConst n q) = (q : ℝ)
  | 0, _, _ => rfl
  | _ + 1, x, q => by simp [ratPolyConst, evalRatPoly, evalRatPoly_const (Fin.tail x) q]

theorem evalRatPoly_var : ∀ {n : ℕ} (x : Fin n → ℝ) (i : Fin n),
    evalRatPoly x (ratPolyVar i) = x i
  | _ + 1, x, ⟨0, _⟩ => by
    simp [ratPolyVar, evalRatPoly, evalRatPoly_zero, evalRatPoly_one]
  | _ + 1, x, ⟨i + 1, hi⟩ => by
    simp [ratPolyVar, evalRatPoly, evalRatPoly_var (Fin.tail x) ⟨i, Nat.lt_of_succ_lt_succ hi⟩,
      Fin.tail]

theorem evalRatPoly_add {n : ℕ} (x : Fin n → ℝ) (a b : RatPoly n) :
    evalRatPoly x (ratPolyAdd a b) = evalRatPoly x a + evalRatPoly x b := by
  rw [← eval_ratPolyToMv, ratPolyToMv_add, map_add, map_add, eval_ratPolyToMv, eval_ratPolyToMv]

theorem evalRatPoly_mul {n : ℕ} (x : Fin n → ℝ) (a b : RatPoly n) :
    evalRatPoly x (ratPolyMul a b) = evalRatPoly x a * evalRatPoly x b := by
  rw [← eval_ratPolyToMv, ratPolyToMv_mul, map_mul, map_mul, eval_ratPolyToMv, eval_ratPolyToMv]

theorem evalRatPoly_rename : ∀ {k K : ℕ} (f : Fin k → Fin K) (p : RatPoly k) (x : Fin K → ℝ),
    evalRatPoly x (ratPolyRename f p) = evalRatPoly (x ∘ f) p
  | 0, _, _, q, x => evalRatPoly_const x q
  | _ + 1, K, f, cs, x => by
    induction cs with
    | nil => exact evalRatPoly_zero x
    | cons c rest ih =>
      change evalRatPoly x (ratPolyAdd (ratPolyRename (f ∘ Fin.succ) c)
          (ratPolyMul (ratPolyVar (f 0)) (ratPolyRename f rest))) =
        evalRatPoly (Fin.tail (x ∘ f)) c + (x ∘ f) 0 * evalRatPoly (x ∘ f) rest
      rw [evalRatPoly_add, evalRatPoly_mul, evalRatPoly_var, evalRatPoly_rename (f ∘ Fin.succ) c x,
        ih]
      rfl

theorem evalPrenex_all : ∀ {K : ℕ} (P : (Fin K → ℝ) → Prop),
    evalPrenex (fun _ : Fin K ↦ .all) P ↔ ∀ x : Fin K → ℝ, P x
  | 0, P => by
    simp only [evalPrenex]
    exact ⟨fun h x ↦ by convert h, fun h ↦ h Fin.elim0⟩
  | K + 1, P => by
    change evalPrenex (fun _ : Fin K ↦ .all) (fun x' ↦ ∀ y : ℝ, P (Fin.cons y x')) ↔ _
    rw [evalPrenex_all]
    constructor
    · intro h x
      have hx := h (Fin.tail x) (x 0)
      simpa [Fin.cons_self_tail] using hx
    · intro h x' y; exact h (Fin.cons y x')

theorem evalPrenex_ex : ∀ {m : ℕ} (Q : (Fin m → ℝ) → Prop),
    evalPrenex (fun _ : Fin m ↦ .ex) Q ↔ ∃ t : Fin m → ℝ, Q t
  | 0, Q => by
    simp only [evalPrenex]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨t, ht⟩ ↦ by convert ht⟩
  | m + 1, Q => by
    change evalPrenex (fun _ : Fin m ↦ .ex) (fun x' ↦ ∃ y : ℝ, Q (Fin.cons y x')) ↔ _
    rw [evalPrenex_ex]
    constructor
    · rintro ⟨x', y, h⟩; exact ⟨Fin.cons y x', h⟩
    · rintro ⟨t, ht⟩; exact ⟨Fin.tail t, t 0, by simpa [Fin.cons_self_tail] using ht⟩

private theorem evalPrenex_cast {a b : ℕ} (h : a = b) (qs : Fin a → Quantifier)
    (P : (Fin a → ℝ) → Prop) :
    evalPrenex qs P ↔ evalPrenex (qs ∘ (finCongr h).symm) (fun z ↦ P (z ∘ finCongr h)) := by
  subst h; rfl

theorem evalPrenex_append : ∀ {K m : ℕ} (qs₁ : Fin K → Quantifier) (qs₂ : Fin m → Quantifier)
    (R : (Fin (K + m) → ℝ) → Prop),
    evalPrenex (Fin.append qs₁ qs₂) R ↔
      evalPrenex qs₂ (fun x₂ ↦ evalPrenex qs₁ (fun x₁ ↦ R (Fin.append x₁ x₂)))
  | 0, m, qs₁, qs₂, R => by
    rw [evalPrenex_cast (Nat.zero_add m) (Fin.append qs₁ qs₂) R]
    have hq : Fin.append qs₁ qs₂ ∘ (finCongr (Nat.zero_add m)).symm = qs₂ := by
      ext j
      have hidx : (finCongr (Nat.zero_add m)).symm j = Fin.natAdd 0 j := by ext; simp
      rw [Function.comp_apply, hidx, Fin.append_right]
    rw [hq]
    refine evalPrenex_congr qs₂ fun x₂ ↦ ?_
    simp only [evalPrenex]
    have hx : x₂ ∘ finCongr (Nat.zero_add m) = Fin.append Fin.elim0 x₂ := by
      ext j
      have hidx : j = Fin.natAdd 0 (finCongr (Nat.zero_add m) j) := by ext; simp
      conv_rhs => rw [hidx]
      rw [Fin.append_right]; rfl
    rw [hx]
  | K + 1, m, qs₁, qs₂, R => by
    have hsucc : K + 1 + m = (K + m) + 1 := by omega
    let eqv : Fin (K + 1 + m) ≃ Fin ((K + m) + 1) := finCongr hsucc
    have hcons : ∀ (y : ℝ) (x₁ : Fin K → ℝ) (x₂ : Fin m → ℝ),
        Fin.cons y (Fin.append x₁ x₂) ∘ eqv = Fin.append (Fin.cons y x₁) x₂ := by
      intro y x₁ x₂
      ext ⟨i, hi⟩
      cases i with
      | zero =>
        have h1 : eqv ⟨0, hi⟩ = (0 : Fin ((K + m) + 1)) := by ext; rfl
        have h2 : (⟨0, hi⟩ : Fin (K + 1 + m)) = Fin.castAdd m (0 : Fin (K + 1)) := by ext; rfl
        rw [Function.comp_apply, h1, Fin.cons_zero, h2, Fin.append_left, Fin.cons_zero]
      | succ i =>
        have h1 : eqv ⟨i + 1, hi⟩ = Fin.succ ⟨i, by omega⟩ := by ext; rfl
        rw [Function.comp_apply, h1, Fin.cons_succ]
        by_cases hlt : i < K
        · have hL : (⟨i, by omega⟩ : Fin (K + m)) = Fin.castAdd m ⟨i, hlt⟩ := by ext; rfl
          have hR : (⟨i + 1, hi⟩ : Fin (K + 1 + m)) = Fin.castAdd m (Fin.succ ⟨i, hlt⟩) := by
            ext; rfl
          rw [hL, hR, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · have hL : (⟨i, by omega⟩ : Fin (K + m)) = Fin.natAdd K ⟨i - K, by omega⟩ := by
            ext; simp; omega
          have hR : (⟨i + 1, hi⟩ : Fin (K + 1 + m)) = Fin.natAdd (K + 1) ⟨i - K, by omega⟩ := by
            ext; simp; omega
          rw [hL, hR, Fin.append_right, Fin.append_right]
    have htail : Fin.tail (Fin.append qs₁ qs₂ ∘ eqv.symm) = Fin.append (Fin.tail qs₁) qs₂ := by
      ext ⟨i, hi⟩
      rw [Fin.tail, Function.comp_apply]
      by_cases hlt : i < K
      · have hL : eqv.symm (Fin.succ ⟨i, hi⟩) = Fin.castAdd m (Fin.succ ⟨i, hlt⟩) := by ext; rfl
        have hR : (⟨i, hi⟩ : Fin (K + m)) = Fin.castAdd m ⟨i, hlt⟩ := by ext; rfl
        rw [hL, hR, Fin.append_left, Fin.append_left]; rfl
      · have hL : eqv.symm (Fin.succ ⟨i, hi⟩) = Fin.natAdd (K + 1) ⟨i - K, by omega⟩ := by
          ext; simp [eqv]; omega
        have hR : (⟨i, hi⟩ : Fin (K + m)) = Fin.natAdd K ⟨i - K, by omega⟩ := by
          ext; simp; omega
        rw [hL, hR, Fin.append_right, Fin.append_right]
    have hhead : (Fin.append qs₁ qs₂ ∘ eqv.symm) 0 = qs₁ 0 := by
      have h0 : eqv.symm 0 = Fin.castAdd m (0 : Fin (K + 1)) := by ext; rfl
      rw [Function.comp_apply, h0, Fin.append_left]
    rw [evalPrenex_cast hsucc (Fin.append qs₁ qs₂) R, evalPrenex, htail, hhead,
      evalPrenex_append (Fin.tail qs₁) qs₂]
    refine evalPrenex_congr qs₂ fun x₂ ↦ ?_
    simp only [evalPrenex]
    refine evalPrenex_congr (Fin.tail qs₁) fun x₁ ↦ ?_
    cases qs₁ 0 with
    | ex => exact exists_congr fun y ↦ by rw [hcons y x₁ x₂]
    | all => exact forall_congr' fun y ↦ by rw [hcons y x₁ x₂]

/-- Special case `∃ t₁ … t_m, ∀ x₁ … x_K, R (Fin.append x t)` for `evalPrenex`. -/
theorem evalPrenex_all_ex {K m : ℕ} (R : (Fin (K + m) → ℝ) → Prop) :
    evalPrenex (Fin.append (fun _ : Fin K ↦ Quantifier.all) (fun _ : Fin m ↦ Quantifier.ex)) R ↔
      ∃ t : Fin m → ℝ, ∀ x : Fin K → ℝ, R (Fin.append x t) := by
  rw [evalPrenex_append, evalPrenex_ex]
  exact exists_congr fun t ↦ evalPrenex_all fun x ↦ R (Fin.append x t)

end ComputableQE

end

end Papers.arxiv_2209_03602
