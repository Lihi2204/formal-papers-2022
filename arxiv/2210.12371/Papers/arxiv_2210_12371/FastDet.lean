module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Tactic.FieldSimp

/-!
# Computable Rational Determinants and Total Unimodularity Pushforward

This module extracts the computable Gaussian-elimination determinant routines over `ℚ`
(`fastDet`, `pairListDet`) and the ring-homomorphism pushforward of total unimodularity used for
verifying explicit tournament matrices in the formalization of `arXiv:2210.12371v1`.

## Main declarations

- `fastDet`, `fastDet_zero`, `fastDet_eq_det`, `intDet_eq_fastDet_map`: computable determinant over
  `ℚ` via Gaussian elimination with column-0 pivoting and proof of equality with `Matrix.det`.
- `intMatRows`, `pairListDet`, `det_int_eq_of_pairListDet`, `det_map_intCast_of_det_eq`:
  list-of-reduced-pair Gaussian elimination for fast kernel verification of integer matrix
  determinants and pushforward to arbitrary commutative rings.
- `isTotallyUnimodular_map_ringHom`: ring-homomorphism pushforward of total unimodularity.

## Source correspondence

- Infrastructure supporting the matrix computations in `main.tex`
  (Section 2, lines 209–233; Section 3, lines 353–404).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Fast Computable Determinant over `ℚ` -/

/-- Computes the determinant of an `n × n` matrix over `ℚ` by Gaussian elimination, pivoting on
column `0`: finds the first row `i` with `M i 0 ≠ 0` (returning `0` if none exists), swaps row `0`
and row `i` (with factor `-1` if `i ≠ 0`, `1` if `i = 0`), eliminates column `0` from the remaining
rows via `row_k - (M k 0 / M 0 0) • row_0`, and recurses on the `m × m` minor. -/
def fastDet : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | m + 1, M =>
    match (List.finRange (m + 1)).find? (fun i ↦ decide (M i 0 ≠ 0)) with
    | none => 0
    | some i =>
      let sgn : ℚ := if i = 0 then 1 else -1
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        if i = 0 then M else M.submatrix (Equiv.swap 0 i) id
      let piv : ℚ := M₁ 0 0
      let minor : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun r c ↦
        let fac := M₁ r.succ 0 / piv
        if fac = 0 then M₁ r.succ c.succ else M₁ r.succ c.succ - fac * M₁ 0 c.succ
      sgn * piv * fastDet minor

/-- The `0 × 0` fast determinant is `1`. -/
@[simp]
theorem fastDet_zero (M : Matrix (Fin 0) (Fin 0) ℚ) : fastDet M = 1 := rfl

private lemma det_eq_mul_elim_minor {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (hpiv : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun r c : Fin m ↦
      M r.succ c.succ - (M r.succ 0 / M 0 0) * M 0 c.succ).det := by
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of (Fin.cons (M 0) fun r c ↦ M r.succ c - (M r.succ 0 / M 0 0) * M 0 c)
  have hdetM₂ : M.det = M₂.det := by
    refine det_eq_of_forall_row_eq_smul_add_const
      (Fin.cons 0 fun r ↦ M r.succ 0 / M 0 0) 0 rfl fun a b ↦ ?_
    refine Fin.cases ?_ (fun r ↦ ?_) a <;> simp [M₂]
  have hM₂_col0 : ∀ r : Fin m, M₂ r.succ 0 = 0 := fun r ↦ by simp [M₂, div_mul_cancel₀ _ hpiv]
  rw [hdetM₂, det_succ_column_zero M₂, Fin.sum_univ_succ]
  have htail : (∑ r : Fin m, (-1 : ℚ) ^ (r.succ : ℕ) * M₂ r.succ 0 *
      (M₂.submatrix r.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [hM₂_col0 r]
  have hsub0 : M₂.submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
      Matrix.of fun r c : Fin m ↦ M r.succ c.succ - (M r.succ 0 / M 0 0) * M 0 c.succ := by
    ext r c; simp [M₂, Fin.succAbove_zero]
  rw [htail, add_zero, show M₂ 0 0 = M 0 0 by simp [M₂], hsub0]; simp

/-- `fastDet` agrees with `Matrix.det` for every square matrix over `ℚ`. -/
theorem fastDet_eq_det : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ), fastDet M = M.det
  | 0, M => by simp [det_fin_zero]
  | m + 1, M => by
    rw [fastDet]
    cases hfind : (List.finRange (m + 1)).find? (fun i ↦ decide (M i 0 ≠ 0)) with
    | none =>
      exact (det_eq_zero_of_column_eq_zero 0 fun i ↦ by
        simpa using List.find?_eq_none.mp hfind i (List.mem_finRange i)).symm
    | some i =>
      have hi_ne : M i 0 ≠ 0 := by simpa using List.find?_some hfind
      let sgn : ℚ := if i = 0 then 1 else -1
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        if i = 0 then M else M.submatrix (Equiv.swap 0 i) id
      let piv : ℚ := M₁ 0 0
      let minor : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun r c ↦
        let fac := M₁ r.succ 0 / piv
        if fac = 0 then M₁ r.succ c.succ else M₁ r.succ c.succ - fac * M₁ 0 c.succ
      have hpiv : piv ≠ 0 := by
        by_cases hi0 : i = 0
        · subst hi0; simpa [piv, M₁] using hi_ne
        · simpa [piv, M₁, hi0] using hi_ne
      have hdetM₁ : M₁.det = sgn * M.det := by
        by_cases hi0 : i = 0
        · simp [M₁, sgn, hi0]
        · have hsw := det_permute (Equiv.swap (0 : Fin (m + 1)) i) M
          rw [Equiv.Perm.sign_swap (Ne.symm hi0)] at hsw
          simpa [M₁, sgn, hi0, Units.smul_def] using hsw
      have hsgn_sq : sgn * sgn = 1 := by by_cases hi0 : i = 0 <;> simp [sgn, hi0]
      have hminor_eq : minor =
          Matrix.of fun r c : Fin m ↦ M₁ r.succ c.succ - (M₁ r.succ 0 / piv) * M₁ 0 c.succ := by
        ext r c; dsimp [minor]; split_ifs with hfac <;> simp [hfac]
      have hdet_expand : M₁.det = piv * minor.det := by
        rw [hminor_eq]; exact det_eq_mul_elim_minor M₁ hpiv
      have hIH : fastDet minor = minor.det := fastDet_eq_det minor
      change sgn * piv * fastDet minor = M.det
      rw [hIH, mul_assoc, ← hdet_expand, hdetM₁, ← mul_assoc, hsgn_sq, one_mul]

/-- The rational cast of an integer matrix determinant equals `fastDet` applied to the mapped
matrix over `ℚ`. -/
theorem intDet_eq_fastDet_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.det : ℚ) = fastDet (M.map (Int.castRingHom ℚ)) := by
  rw [fastDet_eq_det, Int.cast_det]; rfl

/-- Pushing a totally unimodular matrix forward along a commutative ring homomorphism preserves
total unimodularity. -/
theorem isTotallyUnimodular_map_ringHom {m n R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {A : Matrix m n R₁} (hA : A.IsTotallyUnimodular) (φ : R₁ →+* R₂) :
    (A.map φ).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  have hdet : ((A.map φ).submatrix f g).det = φ (A.submatrix f g).det :=
    (φ.map_det (A.submatrix f g)).symm
  obtain ⟨s, hs⟩ := hA k f g
  refine ⟨s, ?_⟩; rw [hdet, ← hs]; cases s <;> simp

/-! ### 2. Reduced-Fraction List Determinant for Kernel Verification -/

private def qVal (p : ℤ × ℤ) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

/-- Normalizes a rational pair `(n, d)` by dividing by `Int.gcd n d` and forcing `d > 0`. -/
def pairQNorm (n d : ℤ) : ℤ × ℤ :=
  if d == 0 then (0, 1)
  else
    let g : ℤ := Int.gcd n d
    if d < 0 then (-n / g, -d / g) else (n / g, d / g)

/-- Subtracts two normalized rational pairs `a` and `b`. -/
def pairQSub (a b : ℤ × ℤ) : ℤ × ℤ := pairQNorm (a.1 * b.2 - b.1 * a.2) (a.2 * b.2)

/-- Multiplies two normalized rational pairs `a` and `b`. -/
def pairQMul (a b : ℤ × ℤ) : ℤ × ℤ := pairQNorm (a.1 * b.1) (a.2 * b.2)

/-- Divides two normalized rational pairs `a` and `b`. -/
def pairQDiv (a b : ℤ × ℤ) : ℤ × ℤ := pairQNorm (a.1 * b.2) (a.2 * b.1)

private lemma pairQNorm_den_ne_zero {n d : ℤ} (hd : d ≠ 0) : (pairQNorm n d).2 ≠ 0 := by
  have hdnz : (d == 0) = false := beq_false_of_ne hd
  have hgdvd : (Int.gcd n d : ℤ) ∣ d := Int.gcd_dvd_right n d
  simp only [pairQNorm, hdnz, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt <;> intro h0 <;> dsimp only at h0
  · have hmul := Int.ediv_mul_cancel (dvd_neg.mpr hgdvd)
    rw [h0, zero_mul] at hmul; exact hd (neg_eq_zero.mp hmul.symm)
  · have hmul := Int.ediv_mul_cancel hgdvd
    rw [h0, zero_mul] at hmul; exact hd hmul.symm

private lemma qVal_pairQNorm_div_aux {n d g : ℤ} (hd : d ≠ 0) (hg : g ≠ 0)
    (hgn : g ∣ n) (hgd : g ∣ d) :
    ((n / g : ℤ) : ℚ) / ((d / g : ℤ) : ℚ) = (n : ℚ) / (d : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hgq : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg
  have hn_mul : ((n / g : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel hgn
  have hd_mul : ((d / g : ℤ) : ℚ) * (g : ℚ) = (d : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel hgd
  have hden : ((d / g : ℤ) : ℚ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hd_mul; exact hdq hd_mul.symm
  rw [div_eq_div_iff hden hdq]
  apply mul_right_cancel₀ hgq
  calc ((n / g : ℤ) : ℚ) * (d : ℚ) * (g : ℚ)
      = ((n / g : ℤ) : ℚ) * (g : ℚ) * (d : ℚ) := by ring
    _ = (n : ℚ) * (((d / g : ℤ) : ℚ) * (g : ℚ)) := by rw [hn_mul, hd_mul]
    _ = (n : ℚ) * ((d / g : ℤ) : ℚ) * (g : ℚ) := by ring

private lemma qVal_pairQNorm {n d : ℤ} (hd : d ≠ 0) :
    qVal (pairQNorm n d) = (n : ℚ) / (d : ℚ) := by
  have hdnz : (d == 0) = false := beq_false_of_ne hd
  have hgne : (Int.gcd n d : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Int.gcd_pos_of_ne_zero_right n hd))
  simp only [pairQNorm, hdnz, Bool.false_eq_true, ↓reduceIte, qVal]
  split_ifs with hlt
  · rw [qVal_pairQNorm_div_aux (neg_ne_zero.mpr hd) hgne
      (dvd_neg.mpr (Int.gcd_dvd_left n d)) (dvd_neg.mpr (Int.gcd_dvd_right n d))]
    push_cast; ring
  · exact qVal_pairQNorm_div_aux hd hgne (Int.gcd_dvd_left n d) (Int.gcd_dvd_right n d)

private lemma pairQSub_den_ne_zero {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (pairQSub a b).2 ≠ 0 := pairQNorm_den_ne_zero (mul_ne_zero ha hb)

private lemma pairQMul_den_ne_zero {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (pairQMul a b).2 ≠ 0 := pairQNorm_den_ne_zero (mul_ne_zero ha hb)

private lemma pairQDiv_den_ne_zero {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb : b.1 ≠ 0) :
    (pairQDiv a b).2 ≠ 0 := pairQNorm_den_ne_zero (mul_ne_zero ha hb)

private lemma qVal_pairQSub {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qVal (pairQSub a b) = qVal a - qVal b := by
  rw [pairQSub, qVal_pairQNorm (mul_ne_zero ha hb), qVal, qVal]
  have : (a.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have : (b.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast; field_simp

private lemma qVal_pairQMul {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qVal (pairQMul a b) = qVal a * qVal b := by
  rw [pairQMul, qVal_pairQNorm (mul_ne_zero ha hb), qVal, qVal]
  have : (a.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have : (b.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast; field_simp

private lemma qVal_pairQDiv {a b : ℤ × ℤ} (ha : a.2 ≠ 0) (hb₁ : b.1 ≠ 0) (hb₂ : b.2 ≠ 0) :
    qVal (pairQDiv a b) = qVal a / qVal b := by
  rw [pairQDiv, qVal_pairQNorm (mul_ne_zero ha hb₁), qVal, qVal]
  have : (a.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₁
  have : (b.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₂
  push_cast; field_simp

/-- Finds the first row with a nonzero column-0 pivot, returning sign, pivot, tail, and
remaining rows. -/
def pairSplitPivot :
    List (List (ℤ × ℤ)) → Option (ℤ × (ℤ × ℤ) × List (ℤ × ℤ) × List (List (ℤ × ℤ)))
  | [] => none
  | [] :: _ => none
  | (x :: xs) :: rs =>
    if x.1 != 0 then some (1, x, xs, rs)
    else (pairSplitPivot rs).map fun (sgn, piv, pivRow, rest) ↦
      (-sgn, piv, pivRow, (x :: xs) :: rest)

/-- Eliminates column 0 across all rows in `rest` using pivot `(piv, pivRow)`. -/
def pairElimRows (piv : ℤ × ℤ) (pivRow : List (ℤ × ℤ)) :
    List (List (ℤ × ℤ)) → List (List (ℤ × ℤ))
  | [] => []
  | [] :: rs => pairElimRows piv pivRow rs
  | (x :: xs) :: rs =>
    (if x.1 == 0 then xs
      else List.zipWith (fun a b ↦ pairQSub a (pairQMul (pairQDiv x piv) b)) xs pivRow) ::
      pairElimRows piv pivRow rs

/-- Computes the determinant of an `n × n` matrix represented as a list of rows of reduced
integer numerator-denominator pairs `(num, den)`. -/
def pairListDet : ℕ → List (List (ℤ × ℤ)) → ℤ × ℤ
  | 0, _ => (1, 1)
  | n + 1, rows =>
    match pairSplitPivot rows with
    | none => (0, 1)
    | some (sgn, piv, pivRow, rest) =>
      pairQMul (sgn * piv.1, piv.2) (pairListDet n (pairElimRows piv pivRow rest))

/-- Converts an `n × n` integer matrix into a list of rows of pairs `(M i j, 1)` suitable for
`pairListDet`. -/
def intMatRows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List (ℤ × ℤ)) :=
  (List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ (M i j, 1)

private def RowMatch : ∀ (k : ℕ), List (ℤ × ℤ) → (Fin k → ℚ) → Prop
  | 0, r, _ => r = []
  | k + 1, r, v => ∃ x xs, r = x :: xs ∧ x.2 ≠ 0 ∧ qVal x = v 0 ∧ RowMatch k xs (v ∘ Fin.succ)

private def RowsMatch : ∀ {m k : ℕ}, List (List (ℤ × ℤ)) → Matrix (Fin m) (Fin k) ℚ → Prop
  | 0, _, rows, _ => rows = []
  | _ + 1, k, rows, M =>
    ∃ r rs, rows = r :: rs ∧ RowMatch k r (M 0) ∧ RowsMatch rs (M.submatrix Fin.succ id)

private lemma rowMatch_zipWith_elim {k : ℕ} {xs pivRow : List (ℤ × ℤ)} {v w : Fin k → ℚ}
    {fac : ℤ × ℤ} (hfac : fac.2 ≠ 0) (hxs : RowMatch k xs v) (hpiv : RowMatch k pivRow w) :
    RowMatch k (List.zipWith (fun a b ↦ pairQSub a (pairQMul fac b)) xs pivRow)
      (fun c ↦ v c - qVal fac * w c) := by
  induction k generalizing xs pivRow with
  | zero => rw [RowMatch] at hxs hpiv ⊢; subst hxs; subst hpiv; rfl
  | succ k ih =>
    obtain ⟨x, xs', rfl, hx2, hxval, hxs'⟩ := hxs
    obtain ⟨y, ys', rfl, hy2, hyval, hpiv'⟩ := hpiv
    refine ⟨pairQSub x (pairQMul fac y),
      List.zipWith (fun a b ↦ pairQSub a (pairQMul fac b)) xs' ys',
      rfl, pairQSub_den_ne_zero hx2 (pairQMul_den_ne_zero hfac hy2), ?_, ih hxs' hpiv'⟩
    rw [qVal_pairQSub hx2 (pairQMul_den_ne_zero hfac hy2), qVal_pairQMul hfac hy2, hxval, hyval]

private lemma rowsMatch_pairElimRows {m k : ℕ} {rest : List (List (ℤ × ℤ))}
    {M : Matrix (Fin m) (Fin (k + 1)) ℚ} {piv : ℤ × ℤ} {pivRow : List (ℤ × ℤ)}
    {w : Fin k → ℚ} (hpiv1 : piv.1 ≠ 0) (hpiv2 : piv.2 ≠ 0)
    (hpivRow : RowMatch k pivRow w) (hrest : RowsMatch rest M) :
    RowsMatch (pairElimRows piv pivRow rest)
      (Matrix.of fun r c ↦ M r c.succ - (M r 0 / qVal piv) * w c) := by
  induction m generalizing rest with
  | zero => rw [RowsMatch] at hrest; subst hrest; rfl
  | succ m ih =>
    obtain ⟨r, rs, rfl, hr, hrs⟩ := hrest
    obtain ⟨x, xs, rfl, hx2, hxval, hxs⟩ := hr
    refine ⟨_, pairElimRows piv pivRow rs, rfl, ?_, ?_⟩
    · change RowMatch k
        (if x.1 == 0 then xs
          else List.zipWith (fun a b ↦ pairQSub a (pairQMul (pairQDiv x piv) b)) xs pivRow)
        (fun c ↦ M 0 c.succ - (M 0 0 / qVal piv) * w c)
      by_cases hx1 : x.1 = 0
      · have hM0 : M 0 0 = 0 := by rw [← hxval, qVal, hx1]; simp
        split_ifs with htest
        · have heq :
              (fun c : Fin k ↦ M 0 c.succ - (M 0 0 / qVal piv) * w c) = (M 0 ∘ Fin.succ) := by
            ext c; simp [hM0]
          rw [heq]; exact hxs
        · simp [hx1] at htest
      · split_ifs with htest
        · simp [hx1] at htest
        · have hfac2 : (pairQDiv x piv).2 ≠ 0 := pairQDiv_den_ne_zero hx2 hpiv1
          have hfac_val : qVal (pairQDiv x piv) = M 0 0 / qVal piv := by
            rw [qVal_pairQDiv hx2 hpiv1 hpiv2, hxval]
          simpa [hfac_val] using rowMatch_zipWith_elim hfac2 hxs hpivRow
    · have hsub :
          (Matrix.of fun r c ↦ M r c.succ - (M r 0 / qVal piv) * w c).submatrix Fin.succ id =
          Matrix.of fun r c ↦ (M.submatrix Fin.succ id) r c.succ -
            ((M.submatrix Fin.succ id) r 0 / qVal piv) * w c := by ext r c; rfl
      rw [hsub]; exact ih hrs

private lemma pairSplitPivot_spec :
    ∀ {m k : ℕ} {rows : List (List (ℤ × ℤ))} {M : Matrix (Fin (m + 1)) (Fin (k + 1)) ℚ},
      RowsMatch rows M →
      match pairSplitPivot rows with
      | none => ∀ i : Fin (m + 1), M i 0 = 0
      | some (sgn, piv, pivRow, rest) =>
        (sgn = 1 ∨ sgn = -1) ∧ piv.1 ≠ 0 ∧ piv.2 ≠ 0 ∧
          ∃ σ : Equiv.Perm (Fin (m + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℚ) = (sgn : ℚ) ∧ qVal piv = M (σ 0) 0 ∧
            RowMatch k pivRow (fun c ↦ M (σ 0) c.succ) ∧
            RowsMatch rest (M.submatrix (σ ∘ Fin.succ) id)
  | 0, k, rows, M, hrows => by
    obtain ⟨r, rs, rfl, hr, hrs⟩ := hrows
    rw [RowsMatch] at hrs; subst hrs
    obtain ⟨x, xs, rfl, hx2, hxval, hxs⟩ := hr
    dsimp only [pairSplitPivot]
    by_cases hx1 : x.1 = 0
    · split_ifs with htest
      · simp [hx1] at htest
      · intro i; rw [Fin.eq_zero i, ← hxval, qVal, hx1]; simp
    · split_ifs with htest
      · exact ⟨.inl rfl, hx1, hx2, Equiv.refl _, by simp, hxval, hxs, rfl⟩
      · simp [hx1] at htest
  | m + 1, k, rows, M, hrows => by
    obtain ⟨r, rs, rfl, hr, hrs⟩ := hrows
    obtain ⟨x, xs, rfl, hx2, hxval, hxs⟩ := hr
    dsimp only [pairSplitPivot]
    by_cases hx1 : x.1 = 0
    · split_ifs with htest
      · simp [hx1] at htest
      · have hsub := pairSplitPivot_spec hrs
        cases hsp : pairSplitPivot rs with
        | none =>
          rw [hsp] at hsub; dsimp only [Option.map]
          exact Fin.cases (by rw [← hxval, qVal, hx1]; simp) hsub
        | some val =>
          rcases val with ⟨sgn', piv, pivRow, rest'⟩
          rw [hsp] at hsub; dsimp only [Option.map]
          obtain ⟨hsgn', hpiv1, hpiv2, σ', hsign', hpivVal, hpivRow, hrest'⟩ := hsub
          refine ⟨hsgn'.elim (fun h ↦ .inr (by simp [h])) (fun h ↦ .inl (by simp [h])),
            hpiv1, hpiv2, ?_⟩
          let τ : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin.symm (0, σ')
          let σ : Equiv.Perm (Fin (m + 2)) := (Equiv.swap (0 : Fin (m + 2)) 1).trans τ
          have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
          have hsignσ : ((Equiv.Perm.sign σ : ℤ) : ℚ) = (-sgn' : ℚ) := by
            have hτ : Equiv.Perm.sign τ = Equiv.Perm.sign σ' := by
              simp [τ, Equiv.Perm.decomposeFin.symm_sign]
            simp [σ, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap h01, hτ, hsign']
          have hσss : ∀ j : Fin m, σ j.succ.succ = (σ' j.succ).succ := fun j ↦ by
            have hne1 : j.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦
              Fin.succ_ne_zero _ (Fin.succ_injective _ h)
            simp [σ, τ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
          refine ⟨σ, hsignσ, by simpa [σ, τ] using hpivVal, by simpa [σ, τ] using hpivRow,
            ⟨x :: xs, rest', rfl, by simpa [σ, τ] using ⟨x, xs, rfl, hx2, hxval, hxs⟩, ?_⟩⟩
          have hsub_eq : (M.submatrix (σ ∘ Fin.succ) id).submatrix Fin.succ id =
              (M.submatrix Fin.succ id).submatrix (σ' ∘ Fin.succ) id := by
            ext j c; simp [submatrix_apply, hσss j]
          rw [hsub_eq]; exact hrest'
    · split_ifs with htest
      · exact ⟨.inl rfl, hx1, hx2, Equiv.refl _, by simp, hxval, hxs, hrs⟩
      · simp [hx1] at htest

private lemma pairListDet_spec :
    ∀ {n : ℕ} {rows : List (List (ℤ × ℤ))} {M : Matrix (Fin n) (Fin n) ℚ},
      RowsMatch rows M →
      (pairListDet n rows).2 ≠ 0 ∧ qVal (pairListDet n rows) = M.det
  | 0, rows, M, hrows => by
    rw [RowsMatch] at hrows; subst hrows
    exact ⟨one_ne_zero, by simp [pairListDet, qVal, det_fin_zero]⟩
  | n + 1, rows, M, hrows => by
    rw [pairListDet]
    have hsp := pairSplitPivot_spec hrows
    cases h : pairSplitPivot rows with
    | none =>
      rw [h] at hsp
      exact ⟨one_ne_zero, by simp [qVal, (det_eq_zero_of_column_eq_zero 0 hsp).symm]⟩
    | some val =>
      rcases val with ⟨sgn, piv, pivRow, rest⟩
      rw [h] at hsp
      obtain ⟨hsgn, hpiv1, hpiv2, σ, hsignσ, hpivVal, hpivRow, hrest⟩ := hsp
      let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M.submatrix σ id
      have hdetM₁ : M₁.det = (sgn : ℚ) * M.det := by rw [det_permute σ M, hsignσ]
      have hsgn_sq : (sgn : ℚ) * (sgn : ℚ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hM₁00 : M₁ 0 0 = qVal piv := by simp [M₁, hpivVal]
      have hM₁_ne : M₁ 0 0 ≠ 0 := by
        rw [hM₁00, qVal]
        exact div_ne_zero (Int.cast_ne_zero.mpr hpiv1) (Int.cast_ne_zero.mpr hpiv2)
      let minor : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun r c ↦
        M₁ r.succ c.succ - (M₁ r.succ 0 / M₁ 0 0) * M₁ 0 c.succ
      have hminor_match : RowsMatch (pairElimRows piv pivRow rest) minor := by
        have h' := rowsMatch_pairElimRows hpiv1 hpiv2 hpivRow hrest
        have heq : (Matrix.of fun r c ↦ M.submatrix (⇑σ ∘ Fin.succ) id r c.succ -
            (M.submatrix (⇑σ ∘ Fin.succ) id r 0 / qVal piv) * M (σ 0) c.succ) = minor := by
          ext r c; simp [minor, M₁, hpivVal]
        rwa [heq] at h'
      have hIH := pairListDet_spec hminor_match
      refine ⟨pairQMul_den_ne_zero hpiv2 hIH.1, ?_⟩
      dsimp only
      rw [qVal_pairQMul (a := (sgn * piv.1, piv.2)) hpiv2 hIH.1, hIH.2, qVal]
      push_cast
      have hprod : ((sgn : ℚ) * (piv.1 : ℚ)) / (piv.2 : ℚ) = (sgn : ℚ) * M₁ 0 0 := by
        rw [hM₁00, qVal, mul_div_assoc]
      rw [hprod, mul_assoc, ← det_eq_mul_elim_minor M₁ hM₁_ne, hdetM₁, ← mul_assoc, hsgn_sq,
        one_mul]

private lemma rowMatch_map_finRange {k : ℕ} (v : Fin k → ℤ) :
    RowMatch k ((List.finRange k).map fun j ↦ (v j, 1)) (fun j ↦ (v j : ℚ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons]
    refine ⟨(v 0, 1), ((List.finRange k).map Fin.succ).map fun j ↦ (v j, 1), rfl,
      one_ne_zero, by simp [qVal], ?_⟩
    simpa [List.map_map, Function.comp_def] using ih (v ∘ Fin.succ)

private lemma rowsMatch_intMatRows :
    ∀ {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ),
      RowsMatch ((List.finRange m).map fun i ↦ (List.finRange k).map fun j ↦ (M i j, 1))
        (M.map (Int.castRingHom ℚ))
  | 0, _, _ => rfl
  | _ + 1, k, M => by
    rw [List.finRange_succ, List.map_cons]
    refine ⟨_, _, rfl, rowMatch_map_finRange (M 0), ?_⟩
    have ih := rowsMatch_intMatRows (M.submatrix Fin.succ id)
    rw [← submatrix_map] at ih
    simpa [List.map_map, Function.comp_def, submatrix_apply] using ih

/-- If `pairListDet n (intMatRows M) = (d, 1)`, then `M.det = d`. -/
theorem det_int_eq_of_pairListDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (h : pairListDet n (intMatRows M) = (d, 1)) : M.det = d := by
  have hmatch : RowsMatch (intMatRows M) (M.map (Int.castRingHom ℚ)) := rowsMatch_intMatRows M
  have hspec := pairListDet_spec hmatch
  rw [h] at hspec
  have hq : ((M.det : ℤ) : ℚ) = (d : ℚ) := by
    rw [Int.cast_det]; simpa [qVal] using hspec.2.symm
  exact Int.cast_injective hq

/-- If an integer matrix `M` has `M.det = d`, then `M.map (Int.castRingHom R)` has determinant
`(d : R)` over every commutative ring `R`. -/
theorem det_map_intCast_of_det_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (hZ : M.det = d) (R : Type*) [CommRing R] : (M.map (Int.castRingHom R)).det = (d : R) := by
  rw [← (Int.castRingHom R).mapMatrix_apply, ← RingHom.map_det, hZ]; simp

end Papers.arxiv_2210_12371
