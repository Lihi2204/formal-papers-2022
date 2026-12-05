module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.TriangularJordan
public import Papers.arxiv_2204_00066.PartitionStats

/-!
# Explicit Formula for the Lowest Power of $q$ in $P_\lambda(q)$

This module formalizes Section 4 (`Theorem 4.1`, Eq. `(6)`) of
`main.tex` (`arXiv:2204.00066v1`), proving that the $q$-valuation
$d(\lambda)$ (`Polynomial.rootMultiplicity 0` and `Polynomial.natTrailingDegree`) of the Borodin
polynomial $P_\lambda(q) = \mathrm{Matrix.strictUpperJordanPoly}\ \lambda \in \mathbb{Z}[X]$
is given explicitly by `dStat lam`:
$$d(\lambda) = \binom{n(\lambda)}{2} - \binom{N(\lambda)}{2} -
  \sum_{i=1}^{N'-1} \lambda'_i \lambda'_{i+1}.$$

## Main declarations

- **Head-corner characterization**: `pos_of_isCorner`,
  `colLen_succ_eq_zero_iff_eq_largestPart`, `isCorner_eq_sortedCorners_head_iff`,
  `isCorner_head_iff`, `colLen_succ_pos_of_isCorner_ne_head`.
- **Corner-wise lowest-power factorization**: `strictUpperJordanPoly_succ_erasePartition`,
  `strictUpperJordanPoly_eq_X_pow_dStat_mul`, `X_pow_dStat_dvd_strictUpperJordanPoly`,
  `strictUpperJordanPoly_div_X_pow_dStat_eval_zero`,
  `strictUpperJordanPoly_div_X_pow_dStat_eval_zero_ne_zero`,
  `strictUpperJordanPoly_ne_zero_of_lowestPower`.
- **Explicit lowest-power valuation and witnesses**:
  `rootMultiplicity_zero_strictUpperJordanPoly`, `natTrailingDegree_strictUpperJordanPoly`,
  `coeff_dStat_strictUpperJordanPoly`, `dStat_indiscrete_two`, `dStat_ones_two`,
  `dStat_indiscrete_three`, `lowestPower_n_eq_two_witnesses`,
  `lowestPower_indiscrete_three_witness`.

## Source correspondence

Source file: `main.tex`:

- Theorem 4.1 / Eq. `(6)` (lines 375–388): `strictUpperJordanPoly_eq_X_pow_dStat_mul`,
  `X_pow_dStat_dvd_strictUpperJordanPoly`,
  `strictUpperJordanPoly_div_X_pow_dStat_eval_zero`,
  `strictUpperJordanPoly_ne_zero_of_lowestPower`,
  `rootMultiplicity_zero_strictUpperJordanPoly`, `natTrailingDegree_strictUpperJordanPoly`,
  `coeff_dStat_strictUpperJordanPoly`.
- $n = 2$ base-case verification (lines 380–382): `dStat_indiscrete_two`, `dStat_ones_two`,
  `lowestPower_n_eq_two_witnesses`.

## Formalization Notes

The proof of Theorem 4.1 relies on Eq. `(7)` (, line 386), whose two printed
typos (printing $N' - 1$ instead of $N - 1$ when $i'_s = 1$, and omitting the guard $i'_1 > 1$
on case $j = 1$) are documented and repaired in `PartitionStats.lean`
(`dStat_erasePartition_of_zero`, `dStat_erasePartition_of_pos`). Theorem 4.1 (Eq. `(6)`)
itself holds verbatim as stated.
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

/-! ### Section 1: Characterization of the First Removable Corner -/

section HeadCorner

/-- If the Young diagram of `lam : n.Partition` has a removable corner `c`, then `0 < n`. -/
theorem pos_of_isCorner {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) : 0 < n := by
  have hcard := hc.card_pos
  rwa [YoungDiagram.card_ofPartition] at hcard

/-- For any corner `c` of `lam`, column `c.2 + 1` is empty iff `c.2 + 1 = lam.largestPart`. -/
theorem colLen_succ_eq_zero_iff_eq_largestPart {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    colLen lam (c.2 + 1) = 0 ↔ c.2 + 1 = lam.largestPart := by
  have hcol_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hlt : c.2 < lam.largestPart := (colLen_pos_iff lam c.2).mp hcol_pos
  have hpos := colLen_pos_iff lam (c.2 + 1)
  constructor
  · intro h0
    have hnot : ¬ c.2 + 1 < lam.largestPart := fun h ↦ by
      have := hpos.mpr h
      omega
    omega
  · intro heq
    exact colLen_eq_zero_of_le lam (by omega)

/-- A corner `c` of `lam` equals `(sortedCorners lam)[0]` iff `c.2 + 1 = lam.largestPart`. -/
theorem isCorner_eq_sortedCorners_head_iff {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    c = (sortedCorners lam)[0]'(length_sortedCorners_pos lam (pos_of_isCorner hc)) ↔
      c.2 + 1 = lam.largestPart := by
  have hn := pos_of_isCorner hc
  have h0_snd := sortedCorners_getElem_zero_snd lam hn
  have hmax := lam.largestPart_pos hn
  constructor
  · intro heq
    rw [heq, h0_snd, Nat.sub_add_cancel hmax]
  · intro hsnd
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (mem_sortedCorners.mpr hc)
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rfl
    · have hanti :=
        sortedCorners_snd_strictAnti lam (length_sortedCorners_pos lam hn) hr hrpos
      omega

/-- A corner `c` of `lam` satisfies `c.2 + 1 = lam.largestPart` iff column `c.2 + 1` is empty
and `c` is the head corner `(sortedCorners lam)[0]`. -/
theorem isCorner_head_iff {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    c.2 + 1 = lam.largestPart ↔
      colLen lam (c.2 + 1) = 0 ∧
        c = (sortedCorners lam)[0]'(length_sortedCorners_pos lam (pos_of_isCorner hc)) :=
  ⟨fun h ↦ ⟨(colLen_succ_eq_zero_iff_eq_largestPart hc).mpr h,
    (isCorner_eq_sortedCorners_head_iff hc).mpr h⟩,
   fun h ↦ (isCorner_eq_sortedCorners_head_iff hc).mp h.2⟩

/-- Any corner `c` of `lam` distinct from the head corner `(sortedCorners lam)[0]` satisfies
`0 < colLen lam (c.2 + 1)`. -/
theorem colLen_succ_pos_of_isCorner_ne_head {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (hne : c ≠ (sortedCorners lam)[0]'(length_sortedCorners_pos lam (pos_of_isCorner hc))) :
    0 < colLen lam (c.2 + 1) := by
  by_contra! hle
  have h0 : colLen lam (c.2 + 1) = 0 := Nat.eq_zero_of_le_zero hle
  have hmax := (colLen_succ_eq_zero_iff_eq_largestPart hc).mp h0
  exact hne ((isCorner_eq_sortedCorners_head_iff hc).mpr hmax)

private theorem card_parts_eq_succ_of_head_snd_eq_zero {n : ℕ} {lam : (n + 1).Partition}
    (h0 : ((sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))).2 = 0) :
    lam.parts.card = n + 1 := by
  have hmax : lam.largestPart = 1 := by
    have hsnd := sortedCorners_getElem_zero_snd lam (Nat.succ_pos n)
    have hpos := lam.largestPart_pos (Nat.succ_pos n)
    omega
  have hsum := sum_colLen lam
  rw [hmax, Finset.sum_range_one, colLen_zero] at hsum
  exact hsum

end HeadCorner

/-! ### Section 2: Corner-Wise Lowest-Power Factorization -/

section Factorization

/-- Rewrites the recursive corner sum of `Matrix.strictUpperJordanPoly` at `n + 1` in terms of
`YoungDiagram.IsCorner.erasePartition`. -/
theorem strictUpperJordanPoly_succ_erasePartition {n : ℕ} (lam : (n + 1).Partition) :
    Matrix.strictUpperJordanPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        Matrix.borodinWeight lam c.1 *
          Matrix.strictUpperJordanPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  rw [Matrix.strictUpperJordanPoly_succ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact congrArg (Matrix.borodinWeight lam c.1 * Matrix.strictUpperJordanPoly ·)
    (YoungDiagram.IsCorner.erasePartition_def (YoungDiagram.mem_corners.mp c.2)).symm

private theorem borodinWeight_eq_X_pow_colLen_zero {n : ℕ} (lam : (n + 1).Partition) {c : ℕ × ℕ}
    (hc2 : c.2 = 0) :
    Matrix.borodinWeight lam c =
      (Polynomial.X : Polynomial ℤ) ^ ((n + 1) - colLen lam 0) := by
  rw [Matrix.borodinWeight_zero lam hc2, colLen_def]

private theorem borodinWeight_eq_X_pow_mul_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    Matrix.borodinWeight lam c =
      (Polynomial.X : Polynomial ℤ) ^ (n - colLen lam (c.2 - 1)) *
        ((Polynomial.X : Polynomial ℤ) ^ (colLen lam (c.2 - 1) - colLen lam c.2 + 1) - 1) := by
  have hcol_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hanti : colLen lam c.2 ≤ colLen lam (c.2 - 1) := colLen_anti lam (Nat.sub_le c.2 1)
  have hle : colLen lam (c.2 - 1) ≤ n := by
    have hsum := colLen_pred_add_colLen_succ_le hc hc2
    omega
  have hexp :
      n - colLen lam (c.2 - 1) + (colLen lam (c.2 - 1) - colLen lam c.2 + 1) =
        (n + 1) - colLen lam c.2 := by
    omega
  rw [Matrix.borodinWeight_of_ne_zero lam hc2.ne', ← colLen_def, ← colLen_def, mul_sub, mul_one,
    ← pow_add, hexp]

private theorem borodinWeight_mul_head_factor {n : ℕ} {lam : (n + 1).Partition}
    (Q : Polynomial ℤ)
    (hQ :
      let c0 := (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))
      let hc0 : (YoungDiagram.ofPartition lam).IsCorner c0 :=
        mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam (Nat.succ_pos n)))
      Matrix.strictUpperJordanPoly hc0.erasePartition =
        Polynomial.X ^ dStat hc0.erasePartition * Q ∧
        Q.eval 0 = (-1 : ℤ) ^ eStat hc0.erasePartition) :
    let c0 := (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))
    let hc0 : (YoungDiagram.ofPartition lam).IsCorner c0 :=
      mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam (Nat.succ_pos n)))
    ∃ Q0 : Polynomial ℤ,
      Matrix.borodinWeight lam c0 * Matrix.strictUpperJordanPoly hc0.erasePartition =
        Polynomial.X ^ dStat lam * Q0 ∧ Q0.eval 0 = (-1 : ℤ) ^ eStat lam := by
  intro c0 hc0
  obtain ⟨hP, hQ0⟩ := hQ
  have hsucc0 : colLen lam (c0.2 + 1) = 0 := colLen_head_succ_eq_zero lam (Nat.succ_pos n)
  rcases Nat.eq_zero_or_pos c0.2 with hc2 | hc2
  · have hcard : lam.parts.card = n + 1 := card_parts_eq_succ_of_head_snd_eq_zero hc2
    have hd : dStat hc0.erasePartition = dStat lam := by
      have hd0 := dStat_erasePartition_of_zero hc0 hc2
      rw [hc2, zero_add] at hsucc0
      omega
    have he : eStat hc0.erasePartition = eStat lam := eStat_erasePartition_of_zero hc0 hc2
    have hwt : Matrix.borodinWeight lam c0 = 1 := by
      rw [borodinWeight_eq_X_pow_colLen_zero lam hc2, colLen_zero, hcard, Nat.sub_self, pow_zero]
    refine ⟨Q, ?_, ?_⟩
    · rw [hwt, one_mul, hP, hd]
    · rw [hQ0, he]
  · have hd : (n - colLen lam (c0.2 - 1)) + dStat hc0.erasePartition = dStat lam := by
      have hd_pos := dStat_erasePartition_of_pos hc0 hc2
      have hle := colLen_pred_add_colLen_succ_le hc0 hc2
      omega
    have he : eStat hc0.erasePartition + 1 = eStat lam := eStat_erasePartition_of_pos hc0 hc2
    set k := colLen lam (c0.2 - 1) - colLen lam c0.2 + 1
    have hk_ne : k ≠ 0 := Nat.succ_ne_zero _
    refine ⟨((Polynomial.X : Polynomial ℤ) ^ k - 1) * Q, ?_, ?_⟩
    · rw [borodinWeight_eq_X_pow_mul_of_pos hc0 hc2, hP]
      calc
        (Polynomial.X ^ (n - colLen lam (c0.2 - 1)) * (Polynomial.X ^ k - 1)) *
            (Polynomial.X ^ dStat hc0.erasePartition * Q)
          = (Polynomial.X ^ (n - colLen lam (c0.2 - 1)) *
              Polynomial.X ^ dStat hc0.erasePartition) * ((Polynomial.X ^ k - 1) * Q) := by ring
        _ = Polynomial.X ^ dStat lam * ((Polynomial.X ^ k - 1) * Q) := by rw [← pow_add, hd]
    · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, zero_pow hk_ne, zero_sub, hQ0, ← he, pow_succ']

private theorem X_pow_succ_dvd_borodinWeight_mul_of_ne_head {n : ℕ} {lam : (n + 1).Partition}
    {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (hne : c ≠ (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n)))
    (hdvd : (Polynomial.X : Polynomial ℤ) ^ dStat hc.erasePartition ∣
      Matrix.strictUpperJordanPoly hc.erasePartition) :
    (Polynomial.X : Polynomial ℤ) ^ (dStat lam + 1) ∣
      Matrix.borodinWeight lam c * Matrix.strictUpperJordanPoly hc.erasePartition := by
  have hpos_succ : 0 < colLen lam (c.2 + 1) := colLen_succ_pos_of_isCorner_ne_head hc hne
  rcases Nat.eq_zero_or_pos c.2 with hc2 | hc2
  · have hcard_pos : 0 < lam.parts.card := by
      rw [← colLen_zero]
      simpa [hc2] using ((isCorner_iff_colLen lam c).mp hc).1
    have hle := card_parts_pred_add_colLen_one_le hc hc2
    have hd := dStat_erasePartition_of_zero hc hc2
    rw [hc2, zero_add] at hpos_succ
    have hexp : dStat lam + 1 ≤ ((n + 1) - lam.parts.card) + dStat hc.erasePartition := by
      omega
    have hwt :
        Matrix.borodinWeight lam c = (Polynomial.X : Polynomial ℤ) ^ ((n + 1) - lam.parts.card) :=
      by rw [borodinWeight_eq_X_pow_colLen_zero lam hc2, colLen_zero]
    rw [hwt]
    refine (pow_dvd_pow Polynomial.X hexp).trans ?_
    rw [pow_add]
    exact mul_dvd_mul dvd_rfl hdvd
  · have hle := colLen_pred_add_colLen_succ_le hc hc2
    have hd := dStat_erasePartition_of_pos hc hc2
    have hexp : dStat lam + 1 ≤ (n - colLen lam (c.2 - 1)) + dStat hc.erasePartition := by omega
    have hwt_dvd :
        (Polynomial.X : Polynomial ℤ) ^ (n - colLen lam (c.2 - 1)) ∣
          Matrix.borodinWeight lam c :=
      ⟨_, borodinWeight_eq_X_pow_mul_of_pos hc hc2⟩
    refine (pow_dvd_pow Polynomial.X hexp).trans ?_
    rw [pow_add]
    exact mul_dvd_mul hwt_dvd hdvd

/-- Every Borodin polynomial `Matrix.strictUpperJordanPoly lam` factors as
`Polynomial.X ^ dStat lam * Q` for a polynomial `Q : Polynomial ℤ` whose evaluation at `0`
equals `(-1 : ℤ) ^ eStat lam`. -/
theorem strictUpperJordanPoly_eq_X_pow_dStat_mul :
    ∀ {n : ℕ} (lam : n.Partition),
      ∃ Q : Polynomial ℤ,
        Matrix.strictUpperJordanPoly lam = Polynomial.X ^ dStat lam * Q ∧
          Q.eval 0 = (-1 : ℤ) ^ eStat lam
  | 0, lam => by
    have hd0 : dStat lam = 0 := by
      rw [dStat_def]
      simp
    have he0 : eStat lam = 0 := by
      rw [eStat_def]
      omega
    refine ⟨1, ?_, ?_⟩
    · rw [Matrix.strictUpperJordanPoly_zero, hd0, pow_zero, mul_one]
    · simp [he0]
  | n + 1, lam => by
    let c0 := (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))
    have hc0 : (YoungDiagram.ofPartition lam).IsCorner c0 :=
      mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam (Nat.succ_pos n)))
    let c0' : (YoungDiagram.ofPartition lam).corners := ⟨c0, YoungDiagram.mem_corners.mpr hc0⟩
    obtain ⟨Q, hhead_ih⟩ := strictUpperJordanPoly_eq_X_pow_dStat_mul hc0.erasePartition
    obtain ⟨Q0, hQ0_mul, hQ0_eval⟩ := borodinWeight_mul_head_factor Q hhead_ih
    have hrest_dvd :
        Polynomial.X ^ (dStat lam + 1) ∣
          ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach.erase c0',
            Matrix.borodinWeight lam c.1 *
              Matrix.strictUpperJordanPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by
      refine Finset.dvd_sum fun c hc_mem ↦ ?_
      have hne : c.1 ≠ c0 := fun h ↦ (Finset.mem_erase.mp hc_mem).1 (Subtype.ext h)
      obtain ⟨Qc, hQc, _⟩ :=
        strictUpperJordanPoly_eq_X_pow_dStat_mul (YoungDiagram.mem_corners.mp c.2).erasePartition
      exact X_pow_succ_dvd_borodinWeight_mul_of_ne_head
        (YoungDiagram.mem_corners.mp c.2) hne ⟨Qc, hQc⟩
    obtain ⟨R, hR⟩ := hrest_dvd
    refine ⟨Q0 + Polynomial.X * R, ?_, ?_⟩
    · rw [strictUpperJordanPoly_succ_erasePartition,
        ← Finset.add_sum_erase _ _ (Finset.mem_attach _ c0')]
      change Matrix.borodinWeight lam c0 * Matrix.strictUpperJordanPoly hc0.erasePartition +
          ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach.erase c0',
            Matrix.borodinWeight lam c.1 *
              Matrix.strictUpperJordanPoly (YoungDiagram.mem_corners.mp c.2).erasePartition = _
      rw [hQ0_mul, hR, pow_succ]
      ring
    · simp [hQ0_eval]

/-- `Polynomial.X ^ dStat lam` divides `Matrix.strictUpperJordanPoly lam`. -/
theorem X_pow_dStat_dvd_strictUpperJordanPoly {n : ℕ} (lam : n.Partition) :
    (Polynomial.X : Polynomial ℤ) ^ dStat lam ∣ Matrix.strictUpperJordanPoly lam :=
  let ⟨Q, hP, _⟩ := strictUpperJordanPoly_eq_X_pow_dStat_mul lam
  ⟨Q, hP⟩

/-- Dividing `Matrix.strictUpperJordanPoly lam` by `Polynomial.X ^ dStat lam` yields a
polynomial whose value at `0` is `(-1 : ℤ) ^ eStat lam`. -/
theorem strictUpperJordanPoly_div_X_pow_dStat_eval_zero {n : ℕ} (lam : n.Partition) :
    (Matrix.strictUpperJordanPoly lam /ₘ (Polynomial.X : Polynomial ℤ) ^ dStat lam).eval 0 =
      (-1 : ℤ) ^ eStat lam := by
  obtain ⟨Q, hP, hQ0⟩ := strictUpperJordanPoly_eq_X_pow_dStat_mul lam
  rw [hP, Polynomial.mul_divByMonic_cancel_left Q (Polynomial.monic_X_pow (dStat lam)), hQ0]

/-- Evaluating `Matrix.strictUpperJordanPoly lam /ₘ Polynomial.X ^ dStat lam` at `0` is nonzero. -/
theorem strictUpperJordanPoly_div_X_pow_dStat_eval_zero_ne_zero {n : ℕ} (lam : n.Partition) :
    (Matrix.strictUpperJordanPoly lam /ₘ
      (Polynomial.X : Polynomial ℤ) ^ dStat lam).eval 0 ≠ 0 := by
  rw [strictUpperJordanPoly_div_X_pow_dStat_eval_zero]
  exact pow_ne_zero _ (by decide)

/-- Every Borodin polynomial `Matrix.strictUpperJordanPoly lam` is nonzero. -/
theorem strictUpperJordanPoly_ne_zero_of_lowestPower {n : ℕ} (lam : n.Partition) :
    Matrix.strictUpperJordanPoly lam ≠ 0 := by
  intro h0
  have heval := strictUpperJordanPoly_div_X_pow_dStat_eval_zero_ne_zero lam
  rw [h0, Polynomial.zero_divByMonic, Polynomial.eval_zero] at heval
  exact heval rfl

end Factorization

/-! ### Section 3: Exact $q$-Valuation Formula and Low-Degree Witnesses -/

section LowestPower

/-- The multiplicity of `0` as a root of `Matrix.strictUpperJordanPoly lam` equals `dStat lam`. -/
theorem rootMultiplicity_zero_strictUpperJordanPoly {n : ℕ} (lam : n.Partition) :
    (Matrix.strictUpperJordanPoly lam).rootMultiplicity 0 = dStat lam := by
  obtain ⟨Q, hP, hQ0⟩ := strictUpperJordanPoly_eq_X_pow_dStat_mul lam
  have hQ_not_root : ¬ Q.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, hQ0]
    exact pow_ne_zero _ (by decide)
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ_not_root (by simp [h])
  have hP_rw :
      Matrix.strictUpperJordanPoly lam =
        Q * (Polynomial.X - Polynomial.C (0 : ℤ)) ^ dStat lam := by
    rw [hP, Polynomial.C_0, sub_zero, mul_comm]
  rw [hP_rw, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQ_ne,
    Polynomial.rootMultiplicity_eq_zero hQ_not_root, zero_add]

/-- The trailing degree of `Matrix.strictUpperJordanPoly lam` equals `dStat lam`. -/
theorem natTrailingDegree_strictUpperJordanPoly {n : ℕ} (lam : n.Partition) :
    (Matrix.strictUpperJordanPoly lam).natTrailingDegree = dStat lam := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    rootMultiplicity_zero_strictUpperJordanPoly]

/-- The coefficient of `Polynomial.X ^ dStat lam` in `Matrix.strictUpperJordanPoly lam` equals
`(-1 : ℤ) ^ eStat lam`. -/
theorem coeff_dStat_strictUpperJordanPoly {n : ℕ} (lam : n.Partition) :
    (Matrix.strictUpperJordanPoly lam).coeff (dStat lam) = (-1 : ℤ) ^ eStat lam := by
  obtain ⟨Q, hP, hQ0⟩ := strictUpperJordanPoly_eq_X_pow_dStat_mul lam
  have hcoeff := Polynomial.coeff_X_pow_mul Q (dStat lam) 0
  rw [zero_add] at hcoeff
  rw [hP, hcoeff, Polynomial.coeff_zero_eq_eval_zero, hQ0]

/-- Explicit value `dStat (Nat.Partition.indiscrete 2) = 0`. -/
theorem dStat_indiscrete_two : dStat (Nat.Partition.indiscrete 2) = 0 := by
  set lam : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
  have hcard : lam.parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts (by decide)]
    simp
  have hmax : lam.largestPart = 2 := Nat.Partition.largestPart_indiscrete 2
  have hcol1 : colLen lam 1 = 1 := by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, Nat.Partition.indiscrete_parts (by decide)]
    decide
  rw [dStat_def, hcard, hmax]
  norm_num [Finset.sum_range_one, colLen_zero, hcard, hcol1]

/-- Explicit value `dStat (TauCeti.Nat.Partition.ones 2) = 0`. -/
theorem dStat_ones_two : dStat (TauCeti.Nat.Partition.ones 2) = 0 := by
  set lam : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
  have hcard : lam.parts.card = 2 := by
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  have hmax : lam.largestPart = 1 := Nat.Partition.largestPart_ones (by decide)
  rw [dStat_def, hcard, hmax]
  decide

/-- Explicit value `dStat (Nat.Partition.indiscrete 3) = 1`, witnessing `0 < dStat lam`. -/
theorem dStat_indiscrete_three : dStat (Nat.Partition.indiscrete 3) = 1 := by
  set lam : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
  have hcard : lam.parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts (by decide)]
    simp
  have hmax : lam.largestPart = 3 := Nat.Partition.largestPart_indiscrete 3
  have hcol1 : colLen lam 1 = 1 := by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, Nat.Partition.indiscrete_parts (by decide)]
    decide
  have hcol2 : colLen lam 2 = 1 := by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, Nat.Partition.indiscrete_parts (by decide)]
    decide
  rw [dStat_def, hcard, hmax, Finset.sum_range_succ, Finset.sum_range_one, colLen_zero, hcard,
    hcol1, hcol2]
  decide

/-- Base-case $n = 2$ verification matching $P_{(2)} = X - 1$ and $P_{(1, 1)} = 1$, where both
`dStat` and `rootMultiplicity 0` vanish. -/
theorem lowestPower_n_eq_two_witnesses :
    let lam2 : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let lam11 : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    Matrix.strictUpperJordanPoly lam2 = Polynomial.X - 1 ∧
      Matrix.strictUpperJordanPoly lam11 = 1 ∧
      dStat lam2 = 0 ∧
      dStat lam11 = 0 ∧
      (Matrix.strictUpperJordanPoly lam2).rootMultiplicity 0 = 0 ∧
      (Matrix.strictUpperJordanPoly lam11).rootMultiplicity 0 = 0 ∧
      (Polynomial.X - 1 : Polynomial ℤ).rootMultiplicity 0 = 0 ∧
      (1 : Polynomial ℤ).rootMultiplicity 0 = 0 := by
  intro lam2 lam11
  refine ⟨Matrix.strictUpperJordanPoly_indiscrete_two,
    Matrix.strictUpperJordanPoly_ones 2,
    dStat_indiscrete_two,
    dStat_ones_two,
    ?_, ?_, ?_, ?_⟩
  · rw [rootMultiplicity_zero_strictUpperJordanPoly, dStat_indiscrete_two]
  · rw [rootMultiplicity_zero_strictUpperJordanPoly, dStat_ones_two]
  · exact Polynomial.rootMultiplicity_eq_zero (by simp)
  · exact Polynomial.rootMultiplicity_C 1 0

/-- Nontrivial $n = 3$ witness: for $\lambda = (3)$, both `dStat` and the $q$-valuation equal
`1 > 0`. -/
theorem lowestPower_indiscrete_three_witness :
    let lam3 : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
    dStat lam3 = 1 ∧
      (Matrix.strictUpperJordanPoly lam3).rootMultiplicity 0 = 1 ∧
      (Matrix.strictUpperJordanPoly lam3).natTrailingDegree = 1 := by
  intro lam3
  refine ⟨dStat_indiscrete_three, ?_, ?_⟩
  · rw [rootMultiplicity_zero_strictUpperJordanPoly, dStat_indiscrete_three]
  · rw [natTrailingDegree_strictUpperJordanPoly, dStat_indiscrete_three]

end LowestPower

end Papers.arxiv_2204_00066
