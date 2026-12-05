module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.DelsarteLP

/-!
# Fast Krawtchouk Computation and LP Uniqueness / Face Certificate Checker

Computable $O(n^2)$ integer Krawtchouk table generator and exact rational-as-integer LP
certificate checkers used to verify uniqueness and 1-dimensional optimal-face characterization
for the `(n, d)` binary Delsarte linear program across small block lengths `n ≤ 23`.

## Main declarations

- `Papers.«arxiv-2204.06090».addShift`, `Papers.«arxiv-2204.06090».subShift`,
  `Papers.«arxiv-2204.06090».krawCol`, `Papers.«arxiv-2204.06090».krawTable`,
  `Papers.«arxiv-2204.06090».krawTable_getD`: fast $O(n^2)$ binary Krawtchouk matrix generator via
  `(1 + X)^{n - i} (1 - X)^i` polynomial shifts, proved equal to `TauCeti.krawtchouk 2 n j i`.
- `Papers.«arxiv-2204.06090».vecOfList`, `Papers.«arxiv-2204.06090».sumList`,
  `Papers.«arxiv-2204.06090».dotList`, `Papers.«arxiv-2204.06090».dotCol`,
  `Papers.«arxiv-2204.06090».matMulEntry`, `Papers.«arxiv-2204.06090».primalObj_vecOfList`:
  rational-as-integer vector and inner-product helpers.
- `Papers.«arxiv-2204.06090».checkUniqueCert`, `Papers.«arxiv-2204.06090».unique_primal_of_cert`:
  exact strict-complementarity and active-block invertibility checker certifying
  `HasUniquePrimalOptimum n d`.
- `Papers.«arxiv-2204.06090».checkSegmentCert`, `Papers.«arxiv-2204.06090».segment_of_cert`:
  exact certificate checker certifying non-uniqueness (`¬ HasUniquePrimalOptimum n d`) and the
  complete 1-dimensional optimal-face characterization `[A0, A1]`.

## Source correspondence

Supports the computational classification for $1 \le d \le n \le 23$ in Section 3.5
(`\label{subsection: non-unique primal}`) of Rupert Li, *Unique Optima of the Delsarte Linear
Program*, `arXiv:2204.06090` (`unique_optimum_LP.tex`).
-/

public section

namespace Papers.arxiv_2204_06090

open Finset Nat

/-! ### Fast O(n^2) Krawtchouk Table Generator -/

/-- Shifting step mapping the coefficient list of `P(X)` to that of `c + (1 + X) * P(X)`. -/
@[expose] def addShift (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: xs => (a + c) :: addShift a xs

/-- Shifting step mapping the coefficient list of `P(X)` to that of `-c + (1 - X) * P(X)`. -/
@[expose] def subShift (c : ℤ) : List ℤ → List ℤ
  | [] => [-c]
  | a :: xs => (a - c) :: subShift a xs

/-- Coefficient list of `(1 + X) ^ (n - i) * (1 - X) ^ i`, whose `j`-th entry is
`K_j(i; n)`. -/
@[expose] def krawCol (n i : ℕ) : List ℤ :=
  Nat.repeat (addShift 0) (n - i) (Nat.repeat (subShift 0) i [1])

/-- `(n + 1) × (n + 1)` integer matrix table whose `(j, i)` entry equals
`TauCeti.krawtchouk 2 n j i`. -/
@[expose] def krawTable (n : ℕ) : List (List ℤ) :=
  let cols := (List.range (n + 1)).map (krawCol n)
  (List.range (n + 1)).map fun j ↦ cols.map fun col ↦ col.getD j 0

private noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: xs => Polynomial.C a + Polynomial.X * toPoly xs

private lemma toPoly_coeff (xs : List ℤ) (j : ℕ) :
    (toPoly xs).coeff j = xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp [toPoly]
  | cons a xs ih =>
    cases j with
    | zero => simp [toPoly]
    | succ k =>
      simp only [toPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

private lemma toPoly_addShift (c : ℤ) (xs : List ℤ) :
    toPoly (addShift c xs) = Polynomial.C c + (1 + Polynomial.X) * toPoly xs := by
  induction xs generalizing c with
  | nil => simp [addShift, toPoly]
  | cons a xs ih =>
    simp only [addShift, toPoly, ih a, map_add]
    ring

private lemma toPoly_subShift (c : ℤ) (xs : List ℤ) :
    toPoly (subShift c xs) = -Polynomial.C c + (1 - Polynomial.X) * toPoly xs := by
  induction xs generalizing c with
  | nil => simp [subShift, toPoly]
  | cons a xs ih =>
    simp only [subShift, toPoly, ih a, map_sub]
    ring

private lemma toPoly_repeat_addShift (k : ℕ) (xs : List ℤ) :
    toPoly (Nat.repeat (addShift 0) k xs) = (1 + Polynomial.X) ^ k * toPoly xs := by
  induction k generalizing xs with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [Nat.repeat, toPoly_addShift, ih, map_zero, zero_add, pow_succ]
    ring

private lemma toPoly_repeat_subShift (k : ℕ) (xs : List ℤ) :
    toPoly (Nat.repeat (subShift 0) k xs) = (1 - Polynomial.X) ^ k * toPoly xs := by
  induction k generalizing xs with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [Nat.repeat, toPoly_subShift, ih, map_zero, neg_zero, zero_add, pow_succ]
    ring

private lemma toPoly_krawCol (n i : ℕ) :
    toPoly (krawCol n i) = (1 + Polynomial.X) ^ (n - i) * (1 - Polynomial.X) ^ i := by
  rw [krawCol, toPoly_repeat_addShift, toPoly_repeat_subShift]
  simp [toPoly]

private lemma coeff_krawtchouk_generating_two {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    (((1 + (Polynomial.X : Polynomial ℤ)) ^ (n - i) * (1 - Polynomial.X) ^ i).coeff k) =
      TauCeti.krawtchouk 2 n k i := by
  have hg := Krawtchouk.genFun_eq_sum (1 : Polynomial ℤ) 1 1 Polynomial.X hi
  simp only [Krawtchouk.genFun_def, one_mul] at hg
  rw [hg, Polynomial.finsetSum_coeff]
  have hterm (m : ℕ) :
      ((Polynomial.X : Polynomial ℤ) ^ m * Krawtchouk.coeff (1 : Polynomial ℤ) 1 1 m i n).coeff k =
        if m = k then TauCeti.krawtchouk 2 n k i else 0 := by
    rw [Krawtchouk.coeff_one_one_one_eq_tauCeti_two,
      ← eq_intCast (Polynomial.C : ℤ →+* Polynomial ℤ), mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  simp_rw [hterm]
  by_cases hk : k ≤ n
  · simp [Nat.lt_succ_of_le hk]
  · have hlt : n < k := by omega
    rw [Finset.sum_eq_zero, Krawtchouk.tauCeti_two_gt hi hlt]
    intro m hm
    have := Finset.mem_range.mp hm
    simp [show m ≠ k by omega]

/-- Every `(j, i)` entry with `j ≤ n` and `i ≤ n` of `krawTable n` equals
`TauCeti.krawtchouk 2 n j i`. -/
theorem krawTable_getD {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    ((krawTable n).getD j []).getD i 0 = TauCeti.krawtchouk 2 n j i := by
  dsimp only [krawTable]
  have hj_lt : j < n + 1 := Nat.lt_succ_of_le hj
  have hi_lt : i < n + 1 := Nat.lt_succ_of_le hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_lt,
    List.getElem?_range hi_lt, Option.map_some, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, ← toPoly_coeff, toPoly_krawCol,
    coeff_krawtchouk_generating_two hi j]

/-! ### Rational-as-Integer Vector and Certificate Checkers -/

/-- Converts an integer numerator list `num` and common denominator `D` into a vector
`Fin (n + 1) → ℝ`. -/
noncomputable def vecOfList (n D : ℕ) (num : List ℤ) : Fin (n + 1) → ℝ :=
  fun i : Fin (n + 1) ↦ (num.getD (i : ℕ) 0 : ℝ) / (D : ℝ)

lemma vecOfList_def (n D : ℕ) (num : List ℤ) :
    vecOfList n D num = fun i : Fin (n + 1) ↦ (num.getD (i : ℕ) 0 : ℝ) / (D : ℝ) := by rfl

@[simp, grind =]
lemma vecOfList_apply (n D : ℕ) (num : List ℤ) (i : Fin (n + 1)) :
    vecOfList n D num i = (num.getD (i : ℕ) 0 : ℝ) / (D : ℝ) := by rfl

/-- Sum of an integer list. -/
@[expose] def sumList : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + sumList xs

/-- Dot product of two integer lists. -/
@[expose] def dotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

/-- Dot product of an integer vector `c` with column `i` of `K`. -/
@[expose] def dotCol : List ℤ → List (List ℤ) → ℕ → ℤ
  | c :: cs, row :: rows, i => c * row.getD i 0 + dotCol cs rows i
  | _, _, _ => 0

/-- Computes `(M_row · K[J_sub, i])` by iterating over `M_row` and `J_sub`. -/
@[expose] def matMulEntry : List ℤ → List ℕ → List (List ℤ) → ℕ → ℤ
  | m :: ms, j :: js, K, i => m * (K.getD j []).getD i 0 + matMulEntry ms js K i
  | _, _, _, _ => 0

/-- Boolean universal check of `p` on `[start, start + len)`. -/
@[expose] def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 => p start && allFrom p (start + 1) len

/-- Boolean check that a list of natural numbers contains no duplicate elements. -/
@[expose] def hasNoDups : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDups xs

/-- Checks primal feasibility and matching dual objective for `A_num / DA`. -/
@[expose] def checkPrimalInt (K : List (List ℤ)) (n d DA Dc : ℕ) (A_num : List ℤ)
    (dualObjNum : ℤ) : Bool :=
  A_num.length == n + 1 &&
  A_num.getD 0 0 == (DA : ℤ) &&
  A_num.all (fun a ↦ decide (0 ≤ a)) &&
  allFrom (fun i ↦ A_num.getD i 0 == 0) 1 (d - 1) &&
  allFrom (fun j ↦ decide (0 ≤ dotList A_num (K.getD j []))) 1 n &&
  (Dc : ℤ) * sumList A_num == (DA : ℤ) * dualObjNum

/-- Checks dual feasibility of `c_num / Dc` and strict negativity of dual slack on `[d, n]` off
`I_act`. -/
@[expose] def checkDualInt (K : List (List ℤ)) (n d Dc : ℕ) (c_num : List ℤ) (I_act : List ℕ)
  : Bool :=
  c_num.length == n + 1 &&
  c_num.getD 0 0 == (Dc : ℤ) &&
  c_num.all (fun c ↦ decide (0 ≤ c)) &&
  hasNoDups I_act &&
  I_act.all (fun i ↦ decide (d ≤ i ∧ i ≤ n)) &&
  allFrom (fun i ↦
    let s := dotCol c_num K i
    if I_act.contains i then s == 0 else decide (s < 0)) d (n + 1 - d)

/-- Checks positive dual multipliers on `J_sub`, positive row denominators `D_rows`, and
`M_rows * K[J_sub, I_cols] = diag(D_rows)`. -/
@[expose] def checkInvBlock (K : List (List ℤ)) (n : ℕ) (c_num : List ℤ) (I_cols J_sub : List ℕ)
    (M_rows : List (List ℤ)) (D_rows : List ℤ) : Bool :=
  J_sub.length == I_cols.length &&
  M_rows.length == I_cols.length &&
  D_rows.length == I_cols.length &&
  J_sub.all (fun j ↦ decide (1 ≤ j ∧ j ≤ n) && decide (0 < c_num.getD j 0)) &&
  D_rows.all (fun dr ↦ decide (0 < dr)) &&
  M_rows.all (fun row ↦ row.length == J_sub.length) &&
  allFrom (fun r ↦
    let M_row := M_rows.getD r []
    let dr := D_rows.getD r 0
    allFrom (fun c ↦
      let i := I_cols.getD c 0
      matMulEntry M_row J_sub K i == (if r == c then dr else 0)) 0 I_cols.length)
    0 I_cols.length

/-- Evaluates either coordinate `idx` (`isCoord = true`) or Delsarte row `idx`
(`isCoord = false`) on `A_num`. -/
@[expose] def evalFeatInt (K : List (List ℤ)) (A_num : List ℤ) (isCoord : Bool) (idx : ℕ) : ℤ :=
  if isCoord then A_num.getD idx 0 else dotList A_num (K.getD idx [])

/-- Checks that `(isCoord, idx)` denotes an in-bounds coordinate or Delsarte row constraint. -/
@[expose] def isValidFeat (n : ℕ) (isCoord : Bool) (idx : ℕ) : Bool :=
  if isCoord then decide (idx ≤ n) else decide (1 ≤ idx ∧ idx ≤ n)

/-- Exact integer certificate checker for uniqueness of the primal `(n, d)` Delsarte LP optimum. -/
@[expose] def checkUniqueCert (K : List (List ℤ)) (n d DA Dc : ℕ) (A_num c_num : List ℤ)
    (I_act J_sub : List ℕ) (M_rows : List (List ℤ)) (D_rows : List ℤ) : Bool :=
  decide (1 ≤ d ∧ d ≤ n ∧ 0 < DA ∧ 0 < Dc) &&
  K.length == n + 1 &&
  K.all (fun row ↦ row.length == n + 1) &&
  checkPrimalInt K n d DA Dc A_num (dotCol c_num K 0) &&
  checkDualInt K n d Dc c_num I_act &&
  checkInvBlock K n c_num I_act J_sub M_rows D_rows

/-- Exact integer certificate checker for a 1-dimensional optimal primal face `[A0, A1]` of the
`(n, d)` Delsarte LP. -/
@[expose] def checkSegmentCert (K : List (List ℤ)) (n d DA Dc : ℕ) (A0_num A1_num c_num : List ℤ)
    (I_act : List ℕ) (ipiv : ℕ) (J_sub : List ℕ) (M_rows : List (List ℤ)) (D_rows : List ℤ)
    (loIsCoord : Bool) (loIdx : ℕ) (hiIsCoord : Bool) (hiIdx : ℕ) : Bool :=
  decide (1 ≤ d ∧ d ≤ n ∧ 0 < DA ∧ 0 < Dc) &&
  K.length == n + 1 &&
  K.all (fun row ↦ row.length == n + 1) &&
  checkPrimalInt K n d DA Dc A0_num (dotCol c_num K 0) &&
  checkPrimalInt K n d DA Dc A1_num (dotCol c_num K 0) &&
  checkDualInt K n d Dc c_num I_act &&
  I_act.contains ipiv &&
  (A0_num.getD ipiv 0 != A1_num.getD ipiv 0) &&
  checkInvBlock K n c_num (I_act.erase ipiv) J_sub M_rows D_rows &&
  isValidFeat n loIsCoord loIdx &&
  (evalFeatInt K A0_num loIsCoord loIdx == 0) &&
  decide (0 < evalFeatInt K A1_num loIsCoord loIdx) &&
  isValidFeat n hiIsCoord hiIdx &&
  decide (0 < evalFeatInt K A0_num hiIsCoord hiIdx) &&
  (evalFeatInt K A1_num hiIsCoord hiIdx == 0)

/-! ### Soundness of Certificate Checkers -/

private lemma allFrom_iff {p : ℕ → Bool} {start len : ℕ} :
    allFrom p start len = true ↔ ∀ k, start ≤ k → k < start + len → p k = true := by
  induction len generalizing start with
  | zero =>
    simp [allFrom]
    omega
  | succ len ih =>
    simp only [allFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hs, hrest⟩ k hsk hk
      rcases eq_or_lt_of_le hsk with rfl | hlt
      · exact hs
      · exact hrest k hlt (by omega)
    · intro h
      refine ⟨h start (le_refl _) (by omega), fun k hsk hk ↦ h k (by omega) (by omega)⟩

private lemma nodup_of_hasNoDups {xs : List ℕ} (h : hasNoDups xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [hasNoDups, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hm ↦
      Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr hm))
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private lemma getD_of_all {α : Type*} {xs : List α} {p : α → Bool} (h : xs.all p = true)
    {d : α} {k : ℕ} (hk : k < xs.length) : p (xs.getD k d) = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.all_eq_true.mp h xs[k] (List.getElem_mem hk)

private lemma sum_fin_getD_eq_sumList :
    ∀ (m : ℕ) (xs : List ℤ), xs.length = m →
      ∑ i : Fin m, (xs.getD (i : ℕ) 0 : ℝ) = (sumList xs : ℝ)
  | _, [], rfl => by simp [sumList]
  | _, a :: xs, hlen => by
    subst hlen
    rw [List.length_cons, Fin.sum_univ_succ, sumList]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Int.cast_add]
    congr 1
    exact sum_fin_getD_eq_sumList xs.length xs rfl

/-- Evaluates `primalObj (vecOfList n D num)` as `(sumList num : ℝ) / (D : ℝ)` whenever
`num.length = n + 1`. -/
theorem primalObj_vecOfList {n D : ℕ} {num : List ℤ} (hlen : num.length = n + 1) :
    primalObj (vecOfList n D num) = (sumList num : ℝ) / (D : ℝ) := by
  rw [primalObj_def]
  simp_rw [vecOfList_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_fin_getD_eq_sumList (n + 1) num hlen, ← div_eq_mul_inv]

private lemma sum_fin_mul_eq_dotList :
    ∀ (m : ℕ) (xs ys : List ℤ), xs.length = m → ys.length = m →
      ∑ i : Fin m, (xs.getD (i : ℕ) 0 : ℝ) * (ys.getD (i : ℕ) 0 : ℝ) = (dotList xs ys : ℝ)
  | _, [], [], rfl, _ => by simp [dotList]
  | _, a :: xs, b :: ys, hx, hy => by
    have hxy : xs.length = ys.length := Nat.succ.inj (by simpa using hx.trans hy.symm)
    subst hx
    rw [List.length_cons, Fin.sum_univ_succ, dotList]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Int.cast_add,
      Int.cast_mul]
    congr 1
    exact sum_fin_mul_eq_dotList xs.length xs ys rfl hxy.symm
  | _, [], _ :: _, hx, hy => by simp only [List.length_nil, List.length_cons] at hx hy; omega
  | _, _ :: _, [], hx, hy => by simp only [List.length_nil, List.length_cons] at hx hy; omega

private lemma sum_fin_mul_col_eq_dotCol :
    ∀ (m : ℕ) (c : List ℤ) (K : List (List ℤ)) (i : ℕ), c.length = m → K.length = m →
      ∑ j : Fin m, (c.getD (j : ℕ) 0 : ℝ) * ((K.getD (j : ℕ) []).getD i 0 : ℝ) =
        (dotCol c K i : ℝ)
  | _, [], [], _, rfl, _ => by simp [dotCol]
  | _, a :: cs, row :: rows, i, hc, hK => by
    have hck : cs.length = rows.length := Nat.succ.inj (by simpa using hc.trans hK.symm)
    subst hc
    rw [List.length_cons, Fin.sum_univ_succ, dotCol]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Int.cast_add,
      Int.cast_mul]
    congr 1
    exact sum_fin_mul_col_eq_dotCol cs.length cs rows i rfl hck.symm
  | _, [], _ :: _, _, hc, hK => by simp only [List.length_nil, List.length_cons] at hc hK; omega
  | _, _ :: _, [], _, hc, hK => by simp only [List.length_nil, List.length_cons] at hc hK; omega

private lemma sum_fin_mul_matMulEntry :
    ∀ (M_row : List ℤ) (J_sub : List ℕ) (K : List (List ℤ)) (i : ℕ),
      M_row.length = J_sub.length →
      ∑ k : Fin J_sub.length,
        (M_row.getD (k : ℕ) 0 : ℝ) * ((K.getD (J_sub.getD (k : ℕ) 0) []).getD i 0 : ℝ) =
        (matMulEntry M_row J_sub K i : ℝ)
  | [], [], _, _, _ => by simp [matMulEntry]
  | m :: ms, j :: js, K, i, hlen => by
    have hsub : ms.length = js.length := Nat.succ.inj (by simpa using hlen)
    rw [List.length_cons, Fin.sum_univ_succ, matMulEntry]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Int.cast_add,
      Int.cast_mul]
    congr 1
    exact sum_fin_mul_matMulEntry ms js K i hsub
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen

private lemma sum_toFinset_eq_sum_fin (f : ℕ → ℝ) (xs : List ℕ) (hnd : xs.Nodup) :
    ∑ x ∈ xs.toFinset, f x = ∑ c : Fin xs.length, f (xs.getD (c : ℕ) 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx), List.length_cons,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    congr 1
    exact ih hnd'

private lemma primal_of_checkPrimalInt {K : List (List ℤ)} {n d DA Dc : ℕ} {A_num : List ℤ}
    {dualObjNum : ℤ} (hd1 : 1 ≤ d) (hDA : 0 < DA) (hDc : 0 < Dc) (hK : K = krawTable n)
    (hKlen : K.length = n + 1) (hKrow : K.all (fun row ↦ row.length == n + 1) = true)
    (hp : checkPrimalInt K n d DA Dc A_num dualObjNum = true) :
    A_num.length = n + 1 ∧
      IsQuasicode n d (vecOfList n DA A_num) ∧
      primalObj (vecOfList n DA A_num) = (dualObjNum : ℝ) / (Dc : ℝ) := by
  simp only [checkPrimalInt, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨hlen, h0⟩, hnonneg⟩, hzero⟩, hdelsarte⟩, hobj⟩
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := Nat.cast_pos.mpr hDA
  have hDc_ne : (Dc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDc.ne'
  refine ⟨hlen, isQuasicode_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [vecOfList_apply, Fin.val_zero, h0, Int.cast_natCast, div_self hDA_pos.ne']
  · intro i
    rw [vecOfList_apply]
    have hi := getD_of_all hnonneg (d := (0 : ℤ)) (by rw [hlen]; exact i.isLt)
    simp only [decide_eq_true_eq] at hi
    exact div_nonneg (by exact_mod_cast hi) hDA_pos.le
  · intro i hi1 hid
    rw [vecOfList_apply]
    have hiz : A_num.getD (i : ℕ) 0 = 0 := by
      have hz := allFrom_iff.mp hzero (i : ℕ) hi1 (by omega)
      simpa using hz
    rw [hiz, Int.cast_zero, zero_div]
  · intro j hj1
    have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hj_dot : 0 ≤ dotList A_num (K.getD (j : ℕ) []) := by
      have h := allFrom_iff.mp hdelsarte (j : ℕ) hj1 (by omega)
      simpa using h
    have hrow_len : (K.getD (j : ℕ) []).length = n + 1 := by
      have h := getD_of_all hKrow (d := []) (by rw [hKlen]; exact j.isLt)
      simpa using h
    have hsum :
        ∑ i : Fin (n + 1),
          vecOfList n DA A_num i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          (dotList A_num (K.getD (j : ℕ) []) : ℝ) / (DA : ℝ) := by
      have hcongr :
          ∑ i : Fin (n + 1),
            vecOfList n DA A_num i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
            (∑ i : Fin (n + 1),
              (A_num.getD (i : ℕ) 0 : ℝ) * ((K.getD (j : ℕ) []).getD (i : ℕ) 0 : ℝ)) /
              (DA : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        rw [vecOfList_apply, div_mul_eq_mul_div, hK, krawTable_getD hj_le hi_le]
      rw [hcongr, sum_fin_mul_eq_dotList (n + 1) A_num (K.getD (j : ℕ) []) hlen hrow_len]
    rw [hsum]
    exact div_nonneg (by exact_mod_cast hj_dot) hDA_pos.le
  · rw [primalObj_vecOfList hlen]
    have hobjR : (Dc : ℝ) * (sumList A_num : ℝ) = (DA : ℝ) * (dualObjNum : ℝ) := by
      exact_mod_cast hobj
    field_simp [hDA_pos.ne', hDc_ne]
    linarith

private lemma dual_of_checkDualInt {K : List (List ℤ)} {n d Dc : ℕ} {c_num : List ℤ}
    {I_act : List ℕ} (hdn : d ≤ n) (hDc : 0 < Dc) (hK : K = krawTable n)
    (hKlen : K.length = n + 1) (hd : checkDualInt K n d Dc c_num I_act = true) :
    c_num.length = n + 1 ∧
      IsDelsarteDualFeasible n d (vecOfList n Dc c_num) ∧
      dualObj n (vecOfList n Dc c_num) = (dotCol c_num K 0 : ℝ) / (Dc : ℝ) ∧
      I_act.Nodup ∧
      (∀ i ∈ I_act, d ≤ i ∧ i ≤ n) ∧
      (∀ i : Fin (n + 1), d ≤ (i : ℕ) → (i : ℕ) ∉ I_act →
        ∑ j : Fin (n + 1),
          vecOfList n Dc c_num j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) < 0) := by
  simp only [checkDualInt, Bool.and_eq_true, beq_iff_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨hclen, hc0⟩, hc_nonneg⟩, hnd⟩, hI_bounds⟩, hslack⟩
  have hDc_pos : (0 : ℝ) < (Dc : ℝ) := Nat.cast_pos.mpr hDc
  have hnd' : I_act.Nodup := nodup_of_hasNoDups hnd
  have hI_b : ∀ i ∈ I_act, d ≤ i ∧ i ≤ n := by
    intro i hi
    simpa using List.all_eq_true.mp hI_bounds i hi
  have hslack_val : ∀ i : Fin (n + 1), d ≤ (i : ℕ) →
      ∑ j : Fin (n + 1),
        vecOfList n Dc c_num j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        (dotCol c_num K (i : ℕ) : ℝ) / (Dc : ℝ) := by
    intro i _
    have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hcongr :
        ∑ j : Fin (n + 1),
          vecOfList n Dc c_num j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          (∑ j : Fin (n + 1),
            (c_num.getD (j : ℕ) 0 : ℝ) * ((K.getD (j : ℕ) []).getD (i : ℕ) 0 : ℝ)) /
            (Dc : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      rw [vecOfList_apply, div_mul_eq_mul_div, hK, krawTable_getD hj_le hi_le]
    rw [hcongr, sum_fin_mul_col_eq_dotCol (n + 1) c_num K (i : ℕ) hclen hKlen]
  have hslack_pt : ∀ i : Fin (n + 1), d ≤ (i : ℕ) →
      (if I_act.contains (i : ℕ) then dotCol c_num K (i : ℕ) == 0
        else decide (dotCol c_num K (i : ℕ) < 0)) = true := fun i hid ↦
    allFrom_iff.mp hslack (i : ℕ) hid (by have := i.isLt; omega)
  refine ⟨hclen, isDelsarteDualFeasible_iff.mpr ⟨?_, ?_, ?_⟩, ?_, hnd', hI_b, ?_⟩
  · rw [vecOfList_apply, Fin.val_zero, hc0, Int.cast_natCast, div_self hDc_pos.ne']
  · intro j
    rw [vecOfList_apply]
    have hj := getD_of_all hc_nonneg (d := (0 : ℤ)) (by rw [hclen]; exact j.isLt)
    simp only [decide_eq_true_eq] at hj
    exact div_nonneg (by exact_mod_cast hj) hDc_pos.le
  · intro i hid
    rw [hslack_val i hid]
    have hs := hslack_pt i hid
    by_cases hmem : (i : ℕ) ∈ I_act
    · have hc : I_act.contains (i : ℕ) = true := List.contains_iff_mem.mpr hmem
      simp only [hc, ↓reduceIte, beq_iff_eq] at hs
      simp [hs]
    · have hc : I_act.contains (i : ℕ) = false := by
        simpa [List.contains_iff_mem] using hmem
      simp only [hc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs.le) hDc_pos.le
  · rw [dualObj_def]
    have hcongr :
        ∑ j : Fin (n + 1), vecOfList n Dc c_num j * (n.choose (j : ℕ) : ℝ) =
          (∑ j : Fin (n + 1),
            (c_num.getD (j : ℕ) 0 : ℝ) * ((K.getD (j : ℕ) []).getD 0 0 : ℝ)) / (Dc : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      rw [vecOfList_apply, div_mul_eq_mul_div, hK, krawTable_getD hj_le (Nat.zero_le n),
        Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast]
    rw [hcongr, sum_fin_mul_col_eq_dotCol (n + 1) c_num K 0 hclen hKlen]
  · intro i hid hnot
    rw [hslack_val i hid]
    have hs := hslack_pt i hid
    have hc : I_act.contains (i : ℕ) = false := by
      simpa [List.contains_iff_mem] using hnot
    simp only [hc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs
    exact div_neg_of_neg_of_pos (by exact_mod_cast hs) hDc_pos

private lemma vanish_on_I_cols_of_checkInvBlock {K : List (List ℤ)} {n : ℕ} {c_num : List ℤ}
    {I_cols J_sub : List ℕ} {M_rows : List (List ℤ)} {D_rows : List ℤ}
    (hK : K = krawTable n) (hI_nodup : I_cols.Nodup) (hI_le : ∀ i ∈ I_cols, i ≤ n)
    (hinv : checkInvBlock K n c_num I_cols J_sub M_rows D_rows = true)
    (δ : Fin (n + 1) → ℝ)
    (hδ_off : ∀ i : Fin (n + 1), (i : ℕ) ∉ I_cols → δ i = 0)
    (hδ_orth : ∀ j ∈ J_sub, 1 ≤ j → j ≤ n →
      ∑ i : Fin (n + 1), δ i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) = 0) :
    δ = 0 := by
  simp only [checkInvBlock, Bool.and_eq_true, beq_iff_eq] at hinv
  rcases hinv with ⟨⟨⟨⟨⟨⟨hJI, hMI⟩, hDI⟩, hJ_valid⟩, hD_pos⟩, hM_rows⟩, hprod⟩
  ext x
  by_cases hx : (x : ℕ) ∈ I_cols
  · obtain ⟨r_nat, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hx
    let r : Fin I_cols.length := ⟨r_nat, hr_lt⟩
    have hr_getD : I_cols.getD (r : ℕ) 0 = (x : ℕ) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some, hr_eq]
    let M_row : List ℤ := M_rows.getD (r : ℕ) []
    have hM_len : M_row.length = J_sub.length := by
      have h := getD_of_all hM_rows (d := []) (by rw [hMI]; exact hr_lt)
      simpa [M_row] using h
    let g : ℕ → ℝ := fun i ↦ if hi : i ≤ n then δ ⟨i, Nat.lt_succ_of_le hi⟩ else 0
    have hrow_zero : ∀ k : Fin J_sub.length,
        ∑ c : Fin I_cols.length,
          g (I_cols.getD (c : ℕ) 0) *
            (TauCeti.krawtchouk 2 n (J_sub.getD (k : ℕ) 0) (I_cols.getD (c : ℕ) 0) : ℝ) = 0 := by
      intro k
      let jk : ℕ := J_sub.getD (k : ℕ) 0
      have hjk_mem : jk ∈ J_sub := by
        rw [show jk = J_sub[k.1] by
          dsimp only [jk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]]
        exact List.getElem_mem _
      have hjk_v := List.all_eq_true.mp hJ_valid jk hjk_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hjk_v
      have h0 := hδ_orth jk hjk_mem hjk_v.1.1 hjk_v.1.2
      have hsub : I_cols.toFinset ⊆ Finset.range (n + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hI_le i (List.mem_toFinset.mp hi)))
      have hrange :
          (∑ i : Fin (n + 1), δ i * (TauCeti.krawtchouk 2 n jk (i : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range (n + 1), g i * (TauCeti.krawtchouk 2 n jk i : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hile : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        simp [g, hile]
      rw [hrange] at h0
      rw [← Finset.sum_subset hsub] at h0
      · rw [sum_toFinset_eq_sum_fin _ I_cols hI_nodup] at h0
        exact h0
      · intro i hi hnot
        have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnotI : i ∉ I_cols := fun h ↦ hnot (List.mem_toFinset.mpr h)
        have hdz : δ ⟨i, Nat.lt_succ_of_le hile⟩ = 0 := hδ_off _ hnotI
        simp [g, hile, hdz]
    have hcomb :
        ∑ k : Fin J_sub.length,
          (M_row.getD (k : ℕ) 0 : ℝ) *
            (∑ c : Fin I_cols.length,
              g (I_cols.getD (c : ℕ) 0) *
                (TauCeti.krawtchouk 2 n (J_sub.getD (k : ℕ) 0) (I_cols.getD (c : ℕ) 0) : ℝ)) =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hrow_zero k, mul_zero]
    simp_rw [Finset.mul_sum] at hcomb
    rw [Finset.sum_comm] at hcomb
    have hdiag : ∀ c : Fin I_cols.length,
        (∑ k : Fin J_sub.length,
          (M_row.getD (k : ℕ) 0 : ℝ) *
            (g (I_cols.getD (c : ℕ) 0) *
              (TauCeti.krawtchouk 2 n (J_sub.getD (k : ℕ) 0) (I_cols.getD (c : ℕ) 0) : ℝ))) =
          g (I_cols.getD (c : ℕ) 0) * (if r = c then (D_rows.getD (r : ℕ) 0 : ℝ) else 0) := by
      intro c
      have hcongr :
          (∑ k : Fin J_sub.length,
            (M_row.getD (k : ℕ) 0 : ℝ) *
              (g (I_cols.getD (c : ℕ) 0) *
                (TauCeti.krawtchouk 2 n (J_sub.getD (k : ℕ) 0) (I_cols.getD (c : ℕ) 0) : ℝ))) =
            g (I_cols.getD (c : ℕ) 0) *
              ∑ k : Fin J_sub.length,
                (M_row.getD (k : ℕ) 0 : ℝ) *
                  ((K.getD (J_sub.getD (k : ℕ) 0) []).getD (I_cols.getD (c : ℕ) 0) 0 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hjk_mem : J_sub.getD (k : ℕ) 0 ∈ J_sub := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
          exact List.getElem_mem _
        have hjk_v := List.all_eq_true.mp hJ_valid _ hjk_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjk_v
        have hic_mem : I_cols.getD (c : ℕ) 0 ∈ I_cols := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.isLt, Option.getD_some]
          exact List.getElem_mem _
        have hic_le : I_cols.getD (c : ℕ) 0 ≤ n := hI_le _ hic_mem
        rw [hK, krawTable_getD hjk_v.1.2 hic_le]
        ring
      rw [hcongr, sum_fin_mul_matMulEntry M_row J_sub K (I_cols.getD (c : ℕ) 0) hM_len]
      have hent := allFrom_iff.mp hprod (r : ℕ) (Nat.zero_le _) (by omega)
      have hent' := allFrom_iff.mp hent (c : ℕ) (Nat.zero_le _) (by omega)
      simp only [beq_iff_eq] at hent'
      by_cases hreq : r = c
      · have hval : (r : ℕ) = (c : ℕ) := congrArg Fin.val hreq
        rw [ite_eq_left hval] at hent'
        rw [ite_eq_left hreq,
          show matMulEntry M_row J_sub K (I_cols.getD (c : ℕ) 0) = D_rows.getD (r : ℕ) 0 from
            hent']
      · have hval : (r : ℕ) ≠ (c : ℕ) := Fin.val_ne_of_ne hreq
        rw [ite_eq_right hval] at hent'
        rw [ite_eq_right hreq,
          show matMulEntry M_row J_sub K (I_cols.getD (c : ℕ) 0) = 0 from hent',
          Int.cast_zero]
    simp_rw [hdiag] at hcomb
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcomb
    have hdr_pos : (0 : ℤ) < D_rows.getD (r : ℕ) 0 := by
      have h := getD_of_all hD_pos (d := (0 : ℤ)) (by rw [hDI]; exact hr_lt)
      simpa using h
    have hdr_ne : (D_rows.getD (r : ℕ) 0 : ℝ) ≠ 0 := by
      exact_mod_cast hdr_pos.ne'
    have hg0 : g (I_cols.getD (r : ℕ) 0) = 0 := (mul_eq_zero.mp hcomb).resolve_right hdr_ne
    have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.isLt
    rw [hr_getD] at hg0
    simp only [g, hxle, ↓reduceDIte] at hg0
    exact hg0
  · exact hδ_off x hx

private lemma eval_dual_eq_zero_of_checkInvBlock {K : List (List ℤ)} {n d Dc : ℕ}
    {c_num : List ℤ} {I_cols J_sub : List ℕ} {M_rows : List (List ℤ)} {D_rows : List ℤ}
    {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d (vecOfList n Dc c_num))
    (heq : primalObj A = dualObj n (vecOfList n Dc c_num))
    (hDc : 0 < Dc) (hinv : checkInvBlock K n c_num I_cols J_sub M_rows D_rows = true) :
    ∀ j ∈ J_sub, 1 ≤ j → j ≤ n →
      ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) = 0 := by
  simp only [checkInvBlock, Bool.and_eq_true, beq_iff_eq] at hinv
  have hJ_valid := hinv.1.1.1.2
  have hcs := (complementary_slackness_iff hA hc).mp heq
  intro j hj hj1 hjn
  have hv := List.all_eq_true.mp hJ_valid j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hcj_pos : 0 < vecOfList n Dc c_num ⟨j, Nat.lt_succ_of_le hjn⟩ := by
    rw [vecOfList_apply]
    exact div_pos (by exact_mod_cast hv.2) (Nat.cast_pos.mpr hDc)
  exact hcs.2 ⟨j, Nat.lt_succ_of_le hjn⟩ hj1 hcj_pos

private lemma zero_off_I_act_of_cs {n d Dc : ℕ} {c_num : List ℤ} {I_act : List ℕ}
    {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d (vecOfList n Dc c_num))
    (heq : primalObj A = dualObj n (vecOfList n Dc c_num))
    (hneg : ∀ i : Fin (n + 1), d ≤ (i : ℕ) → (i : ℕ) ∉ I_act →
      ∑ j : Fin (n + 1),
        vecOfList n Dc c_num j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) < 0)
    (i : Fin (n + 1)) (hnot : (i : ℕ) ∉ I_act) (hi0 : i ≠ 0) : A i = 0 := by
  rcases lt_or_ge (i : ℕ) d with hid | hid
  · have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    exact hA.eq_zero_of_lt hi1 hid
  · have hcs := ((complementary_slackness_iff hA hc).mp heq).1 i hid
    have hlt := hneg i hid hnot
    by_contra hne
    have hpos : 0 < A i := lt_of_le_of_ne (hA.nonneg i) (Ne.symm hne)
    linarith [hcs hpos]

/-- Soundness of `checkUniqueCert`: a verified certificate establishes
`HasUniquePrimalOptimum n d`. -/
theorem unique_primal_of_cert {n d : ℕ} {K : List (List ℤ)} {DA Dc : ℕ}
    {A_num c_num : List ℤ} {I_act J_sub : List ℕ} {M_rows : List (List ℤ)} {D_rows : List ℤ}
    (hK : K = krawTable n)
    (hok : checkUniqueCert K n d DA Dc A_num c_num I_act J_sub M_rows D_rows = true) :
    HasUniquePrimalOptimum n d := by
  simp only [checkUniqueCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc] at hok
  rcases hok with ⟨hd1, hdn, hDA, hDc, hKlen, hKrow, hp, hd, hinv⟩
  obtain ⟨_, hA_feas, hA_obj⟩ := primal_of_checkPrimalInt hd1 hDA hDc hK hKlen hKrow hp
  obtain ⟨_, hc_feas, hc_obj, hI_nd, hI_b, hneg⟩ :=
    dual_of_checkDualInt hdn hDc hK hKlen hd
  have heq : primalObj (vecOfList n DA A_num) = dualObj n (vecOfList n Dc c_num) :=
    hA_obj.trans hc_obj.symm
  have hA_opt : IsPrimalOptimal n d (vecOfList n DA A_num) :=
    isPrimalOptimal_of_dual hA_feas hc_feas heq
  rw [hasUniquePrimalOptimum_def]
  refine ⟨vecOfList n DA A_num, hA_opt, fun A' hA' ↦ ?_⟩
  have hA'_obj : primalObj A' = dualObj n (vecOfList n Dc c_num) := by
    have h1 := hA_opt.le_primalObj hA'.isQuasicode
    have h2 := hA'.le_primalObj hA_feas
    linarith
  have hcs_A' := eval_dual_eq_zero_of_checkInvBlock hA'.isQuasicode hc_feas hA'_obj hDc hinv
  have hcs_A := eval_dual_eq_zero_of_checkInvBlock hA_feas hc_feas heq hDc hinv
  have hδ_zero : A' - vecOfList n DA A_num = 0 := by
    refine vanish_on_I_cols_of_checkInvBlock hK hI_nd (fun i hi ↦ (hI_b i hi).2) hinv
      (A' - vecOfList n DA A_num) ?_ ?_
    · intro i hnot
      simp only [Pi.sub_apply]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hA'.isQuasicode.zero_eq, hA_feas.zero_eq, sub_self]
      · rw [zero_off_I_act_of_cs hA'.isQuasicode hc_feas hA'_obj hneg i hnot hi0,
          zero_off_I_act_of_cs hA_feas hc_feas heq hneg i hnot hi0, sub_self]
    · intro j hj hj1 hjn
      have h1 := hcs_A' j hj hj1 hjn
      have h2 := hcs_A j hj hj1 hjn
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
  exact sub_eq_zero.mp hδ_zero

private noncomputable def evalFeat (n : ℕ) (isCoord : Bool) (idx : ℕ)
    (v : Fin (n + 1) → ℝ) : ℝ :=
  if isCoord then
    if h : idx ≤ n then v ⟨idx, Nat.lt_succ_of_le h⟩ else 0
  else
    ∑ i : Fin (n + 1), v i * (TauCeti.krawtchouk 2 n idx (i : ℕ) : ℝ)

private lemma evalFeat_nonneg {n d : ℕ} {v : Fin (n + 1) → ℝ} (hv : IsQuasicode n d v)
    (isCoord : Bool) (idx : ℕ) (hval : isValidFeat n isCoord idx = true) :
    0 ≤ evalFeat n isCoord idx v := by
  cases isCoord with
  | true =>
    simp only [isValidFeat, ↓reduceIte, decide_eq_true_eq] at hval
    simp only [evalFeat, ↓reduceIte, hval, ↓reduceDIte]
    exact hv.nonneg _
  | false =>
    simp only [isValidFeat, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
    simp only [evalFeat, Bool.false_eq_true, ↓reduceIte]
    exact hv.krawtchouk_sum_nonneg ⟨idx, Nat.lt_succ_of_le hval.2⟩

private lemma evalFeat_affine {n : ℕ} (isCoord : Bool) (idx : ℕ) (t : ℝ)
    (A0 A1 : Fin (n + 1) → ℝ) :
    evalFeat n isCoord idx ((1 - t) • A0 + t • A1) =
      (1 - t) * evalFeat n isCoord idx A0 + t * evalFeat n isCoord idx A1 := by
  cases isCoord with
  | true =>
    simp only [evalFeat, ↓reduceIte]
    split_ifs with h
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · ring
  | false =>
    simp only [evalFeat, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma evalFeat_vecOfList {K : List (List ℤ)} {n D : ℕ} {A_num : List ℤ}
    {isCoord : Bool} {idx : ℕ} (hK : K = krawTable n) (hKrow : K.all (·.length == n + 1) = true)
    (hKlen : K.length = n + 1) (hlen : A_num.length = n + 1)
    (hval : isValidFeat n isCoord idx = true) :
    evalFeat n isCoord idx (vecOfList n D A_num) =
      (evalFeatInt K A_num isCoord idx : ℝ) / (D : ℝ) := by
  cases isCoord with
  | true =>
    simp only [isValidFeat, ↓reduceIte, decide_eq_true_eq] at hval
    simp only [evalFeat, evalFeatInt, ↓reduceIte, hval, ↓reduceDIte, vecOfList_apply]
  | false =>
    simp only [isValidFeat, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
    simp only [evalFeat, evalFeatInt, Bool.false_eq_true, ↓reduceIte]
    have hrow_len : (K.getD idx []).length = n + 1 := by
      have h := getD_of_all hKrow (d := []) (by rw [hKlen]; exact Nat.lt_succ_of_le hval.2)
      simpa using h
    have hcongr :
        ∑ i : Fin (n + 1),
          vecOfList n D A_num i * (TauCeti.krawtchouk 2 n idx (i : ℕ) : ℝ) =
          (∑ i : Fin (n + 1),
            (A_num.getD (i : ℕ) 0 : ℝ) * ((K.getD idx []).getD (i : ℕ) 0 : ℝ)) / (D : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
      rw [vecOfList_apply, div_mul_eq_mul_div, hK, krawTable_getD hval.2 hi_le]
    rw [hcongr, sum_fin_mul_eq_dotList (n + 1) A_num (K.getD idx []) hlen hrow_len]

/-- Soundness of `checkSegmentCert`: a verified certificate establishes that `(n, d)` fails
uniqueness and that the optimal primal solutions form precisely the line segment between
`vecOfList n DA A0_num` and `vecOfList n DA A1_num`. -/
theorem segment_of_cert {n d : ℕ} {K : List (List ℤ)} {DA Dc : ℕ}
    {A0_num A1_num c_num : List ℤ} {I_act : List ℕ} {ipiv : ℕ} {J_sub : List ℕ}
    {M_rows : List (List ℤ)} {D_rows : List ℤ}
    {loIsCoord : Bool} {loIdx : ℕ} {hiIsCoord : Bool} {hiIdx : ℕ}
    (hK : K = krawTable n)
    (hok : checkSegmentCert K n d DA Dc A0_num A1_num c_num I_act ipiv J_sub M_rows D_rows
      loIsCoord loIdx hiIsCoord hiIdx = true) :
    (¬ HasUniquePrimalOptimum n d) ∧
      ∀ A', IsPrimalOptimal n d A' ↔
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          A' = (1 - t) • vecOfList n DA A0_num + t • vecOfList n DA A1_num := by
  simp only [checkSegmentCert, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    and_assoc] at hok
  rcases hok with ⟨hd1, hdn, hDA, hDc, hKlen, hKrow, hp0, hp1, hd, hipiv, hne, hinv,
    hlo_v, hlo0, hlo1, hhi_v, hhi0, hhi1⟩
  obtain ⟨hA0_len, hA0_feas, hA0_obj⟩ := primal_of_checkPrimalInt hd1 hDA hDc hK hKlen hKrow hp0
  obtain ⟨hA1_len, hA1_feas, hA1_obj⟩ := primal_of_checkPrimalInt hd1 hDA hDc hK hKlen hKrow hp1
  obtain ⟨_, hc_feas, hc_obj, hI_nd, hI_b, hneg⟩ :=
    dual_of_checkDualInt hdn hDc hK hKlen hd
  let A0 : Fin (n + 1) → ℝ := vecOfList n DA A0_num
  let A1 : Fin (n + 1) → ℝ := vecOfList n DA A1_num
  let c : Fin (n + 1) → ℝ := vecOfList n Dc c_num
  change IsQuasicode n d A0 at hA0_feas
  change IsQuasicode n d A1 at hA1_feas
  have hA0_eq : primalObj A0 = dualObj n c := hA0_obj.trans hc_obj.symm
  have hA1_eq : primalObj A1 = dualObj n c := hA1_obj.trans hc_obj.symm
  have hA0_opt : IsPrimalOptimal n d A0 := isPrimalOptimal_of_dual hA0_feas hc_feas hA0_eq
  have hA1_opt : IsPrimalOptimal n d A1 := isPrimalOptimal_of_dual hA1_feas hc_feas hA1_eq
  have hipiv_mem : ipiv ∈ I_act := List.contains_iff_mem.mp hipiv
  have hipiv_le : ipiv ≤ n := (hI_b ipiv hipiv_mem).2
  let ipivFin : Fin (n + 1) := ⟨ipiv, Nat.lt_succ_of_le hipiv_le⟩
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := Nat.cast_pos.mpr hDA
  have hdiff_ne : A1 ipivFin - A0 ipivFin ≠ 0 := by
    have hneZ : A0_num.getD ipiv 0 ≠ A1_num.getD ipiv 0 := hne
    have hneR : (A1_num.getD ipiv 0 : ℝ) ≠ (A0_num.getD ipiv 0 : ℝ) := by
      exact_mod_cast hneZ.symm
    simp only [A1, A0, vecOfList_apply, ipivFin]
    intro heq
    apply hneR
    have heq' : ((A1_num.getD ipiv 0 : ℝ) - (A0_num.getD ipiv 0 : ℝ)) / (DA : ℝ) = 0 := by
      rw [sub_div]
      exact heq
    have := (div_eq_zero_iff.mp heq').resolve_right hDA_pos.ne'
    linarith
  have hseg_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPrimalOptimal n d ((1 - t) • A0 + t • A1) := by
    rintro t ⟨ht0, ht1⟩
    have hfeas : IsQuasicode n d ((1 - t) • A0 + t • A1) :=
      convex_isQuasicode n d hA0_feas hA1_feas (by linarith) ht0 (by ring)
    have hobj : primalObj ((1 - t) • A0 + t • A1) = dualObj n c := by
      rw [primalObj_add, primalObj_smul, primalObj_smul, hA0_eq, hA1_eq]
      ring
    exact isPrimalOptimal_of_dual hfeas hc_feas hobj
  have hiff : ∀ A', IsPrimalOptimal n d A' ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, A' = (1 - t) • A0 + t • A1 := by
    intro A'
    refine ⟨fun hA' ↦ ?_, fun ⟨t, ht, hAe⟩ ↦ hAe ▸ hseg_opt t ht⟩
    have hA'_obj : primalObj A' = dualObj n c := by
      have h1 := hA0_opt.le_primalObj hA'.isQuasicode
      have h2 := hA'.le_primalObj hA0_feas
      linarith [hA0_eq]
    let t : ℝ := (A' ipivFin - A0 ipivFin) / (A1 ipivFin - A0 ipivFin)
    let B : Fin (n + 1) → ℝ := (1 - t) • A0 + t • A1
    have hIrem_nd : (I_act.erase ipiv).Nodup := hI_nd.erase ipiv
    have hIrem_le : ∀ i ∈ I_act.erase ipiv, i ≤ n := fun i hi ↦
      (hI_b i (List.mem_of_mem_erase hi)).2
    have hcs_A' := eval_dual_eq_zero_of_checkInvBlock hA'.isQuasicode hc_feas hA'_obj hDc hinv
    have hcs_A0 := eval_dual_eq_zero_of_checkInvBlock hA0_feas hc_feas hA0_eq hDc hinv
    have hcs_A1 := eval_dual_eq_zero_of_checkInvBlock hA1_feas hc_feas hA1_eq hDc hinv
    have hδ_zero : A' - B = 0 := by
      refine vanish_on_I_cols_of_checkInvBlock hK hIrem_nd hIrem_le hinv (A' - B) ?_ ?_
      · intro i hnot
        simp only [Pi.sub_apply, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = 0
        · subst hi0
          rw [hA'.isQuasicode.zero_eq, hA0_feas.zero_eq, hA1_feas.zero_eq]
          ring
        · by_cases hi_piv : (i : ℕ) = ipiv
          · have hi_eq : i = ipivFin := Fin.ext hi_piv
            subst hi_eq
            have ht_eq : t * (A1 ipivFin - A0 ipivFin) = A' ipivFin - A0 ipivFin :=
              div_mul_cancel₀ _ hdiff_ne
            linarith
          · have hnot_act : (i : ℕ) ∉ I_act := fun hmem ↦
              hnot ((hI_nd.mem_erase_iff).mpr ⟨hi_piv, hmem⟩)
            rw [zero_off_I_act_of_cs hA'.isQuasicode hc_feas hA'_obj hneg i hnot_act hi0,
              zero_off_I_act_of_cs hA0_feas hc_feas hA0_eq hneg i hnot_act hi0,
              zero_off_I_act_of_cs hA1_feas hc_feas hA1_eq hneg i hnot_act hi0]
            ring
      · intro j hj hj1 hjn
        have h0' := hcs_A' j hj hj1 hjn
        have h00 := hcs_A0 j hj hj1 hjn
        have h01 := hcs_A1 j hj hj1 hjn
        have hB :
            ∑ i : Fin (n + 1), B i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) = 0 := by
          simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          have hs0 :
              ∑ i : Fin (n + 1),
                (1 - t) * A0 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) = 0 := by
            rw [show (∑ i : Fin (n + 1),
                (1 - t) * A0 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ)) =
                (1 - t) * ∑ i : Fin (n + 1), A0 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) from by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
            rw [h00, mul_zero]
          have hs1 :
              ∑ i : Fin (n + 1),
                t * A1 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) = 0 := by
            rw [show (∑ i : Fin (n + 1),
                t * A1 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ)) =
                t * ∑ i : Fin (n + 1), A1 i * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ) from by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
            rw [h01, mul_zero]
          rw [hs0, hs1, add_zero]
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h0', hB, sub_self]
    have hAeB : A' = B := sub_eq_zero.mp hδ_zero
    have hlo_nonneg : 0 ≤ evalFeat n loIsCoord loIdx A' :=
      evalFeat_nonneg hA'.isQuasicode loIsCoord loIdx hlo_v
    have hhi_nonneg : 0 ≤ evalFeat n hiIsCoord hiIdx A' :=
      evalFeat_nonneg hA'.isQuasicode hiIsCoord hiIdx hhi_v
    have hlo0' : evalFeat n loIsCoord loIdx A0 = 0 := by
      rw [evalFeat_vecOfList hK hKrow hKlen hA0_len hlo_v, hlo0, Int.cast_zero, zero_div]
    have hlo1_pos : 0 < evalFeat n loIsCoord loIdx A1 := by
      rw [evalFeat_vecOfList hK hKrow hKlen hA1_len hlo_v]
      exact div_pos (by exact_mod_cast hlo1) hDA_pos
    have hhi0_pos : 0 < evalFeat n hiIsCoord hiIdx A0 := by
      rw [evalFeat_vecOfList hK hKrow hKlen hA0_len hhi_v]
      exact div_pos (by exact_mod_cast hhi0) hDA_pos
    have hhi1' : evalFeat n hiIsCoord hiIdx A1 = 0 := by
      rw [evalFeat_vecOfList hK hKrow hKlen hA1_len hhi_v, hhi1, Int.cast_zero, zero_div]
    rw [hAeB, evalFeat_affine, hlo0', mul_zero, zero_add] at hlo_nonneg
    rw [hAeB, evalFeat_affine, hhi1', mul_zero, add_zero] at hhi_nonneg
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left hlo_nonneg hlo1_pos
    have h1mt : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left hhi_nonneg hhi0_pos
    exact ⟨t, ⟨ht0, by linarith⟩, hAeB⟩
  refine ⟨fun huniq ↦ ?_, hiff⟩
  rw [hasUniquePrimalOptimum_def] at huniq
  rcases huniq with ⟨A_u, -, hu⟩
  have heq01 : A0 = A1 := (hu A0 hA0_opt).trans (hu A1 hA1_opt).symm
  exact hdiff_ne (by rw [heq01, sub_self])

end Papers.arxiv_2204_06090
