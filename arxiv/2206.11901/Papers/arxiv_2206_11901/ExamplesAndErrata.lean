module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11901.BatteryK3AndK4
public import Papers.arxiv_2206_11901.BatteryK5AndK6

/-!
# Concrete Examples and Theorem 5.11 Erratum Analysis

Formalizes all concrete numerical examples, explicit Young/skew/truncated/battery tableau witnesses,
and the Theorem 5.11 (`k = 6`, `t - 1` vs `-t - 1`) counterexample comparison from Amir
Shoan, *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`,
`main.tex`), under standard Lean axioms:

- **Small examples** (`main.tex:170-183, 225-234, 267-279, 300-310, 323-347, 1914-1925`):
  Example 1.3, `(5, 3, 1)` diagram, Example 2.3 (`hook_length_formula`), Example 2.5, Examples
  2.7–2.8 (`IsTruncatedShape` / `IsTruncatedSkewShape`), and Example 5.4 (`IsBulletCols`).
- **Large examples & Thm 5.11 erratum** (`main.tex:199-205, 2497-2521, 3022, 3699, 3751-3772`):
  Examples 5.7 and 5.12 (Buchanan), verified via `rectHookProd` and exact `ℤ × ℕ` summation, and
  Theorem 5.11 comparisons at `(6, 1, 1)` (`6` vs printed `3`) and `(11, 7, 1)`.

## Main declarations

- `hookLength_rectangle`, `example1_3_tableau`, `example1_3_tableau_entries`,
  `example1_3_rectBatteryCount_pos`, `partition531`, `cells_ofPartition_531`, `partition321`,
  `standardCount_321`, `example2_3_cellSYT`, `example2_3_tableau`, `example2_3_tableau_entries`.
- `partition432`, `partition21`, `partition21_le_partition432`, `example2_5_cellSYT`,
  `example2_5_skewTableau`, `example2_5_skewTableau_entries`, `truncatedShapeEx2_7`,
  `isTruncatedShape_ex2_7`, `truncatedSkewShapeEx2_8`, `isTruncatedSkewShape_ex2_8`.
- `example5_4_isBulletCols`, `example5_4_bulletDiagram_card`, `example5_4_circleDiagram_card`,
  `example5_4_tableau`, `example5_4_tableau_pivot`, `example5_7_rectBatteryCount`,
  `example5_12_buchanan_rectBatteryCount`.
- `thm5_11_exact_6_1_1`, `thm5_11_repaired_6_1_1_term`, `thm5_11_printed_6_1_1_term`,
  `thm5_11_printed_6_1_1_generalized`, `thm5_11_printed_6_1_1_ne`,
  `thm5_11_printed_6_1_1_generalized_ne`, `not_thm5_11_printed_generalized`,
  `thm5_11_printed_11_7_1_term`, `thm5_11_printed_11_7_1_generalized`, `thm5_11_printed_11_7_1_ne`,
  `thm5_11_printed_11_7_1_generalized_ne`.

## Source correspondence

- `main.tex:170-183` (Example 1.3): `example1_3_tableau`, `example1_3_tableau_entries`,
  `example1_3_rectBatteryCount_pos`.
- `main.tex:225-234` (`(5, 3, 1)` diagram): `partition531`, `cells_ofPartition_531`.
- `main.tex:267-279` (Example 2.3): `partition321`, `standardCount_321`, `example2_3_cellSYT`,
  `example2_3_tableau`, `example2_3_tableau_entries`.
- `main.tex:300-310` (Example 2.5): `partition432`, `partition21`, `partition21_le_partition432`,
  `example2_5_cellSYT`, `example2_5_skewTableau`, `example2_5_skewTableau_entries`.
- `main.tex:323-347` (Examples 2.7–2.8): `truncatedShapeEx2_7`, `isTruncatedShape_ex2_7`,
  `truncatedSkewShapeEx2_8`, `isTruncatedSkewShape_ex2_8`.
- `main.tex:1914-1925` (Example 5.4): `example5_4_isBulletCols`,
  `example5_4_bulletDiagram_card`, `example5_4_circleDiagram_card`, `example5_4_tableau`,
  `example5_4_tableau_pivot`.
- `main.tex:2497-2521` (Example 5.7): `example5_7_rectBatteryCount`.
- `main.tex:199-205, 3751-3772` (Example 5.12 / Buchanan's chess problem):
  `example5_12_buchanan_rectBatteryCount`.
- `main.tex:3008-3068, 3022, 3699` (Theorem 5.11 printed `t - 1` vs `-t - 1` comparison):
  `thm5_11_exact_6_1_1` through `thm5_11_printed_11_7_1_generalized_ne`.

## Formalization Notes

- **`main.tex:3022, 3699` (Theorem 5.11, `k = 6`)**: the literal printed fifth upper
  parameter `t - 1` in row `2` (`upperK6Printed`) evaluates to `3 ≠ 6` at `(6, 1, 1)`
  (`not_thm5_11_printed_generalized`) and fails at `(11, 7, 1)`, whereas replacing `t - 1` with
  `-t - 1` (`upperK6`) restores exact equality.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

/-! ### 1. Computable Hook-Length and Nested Hypergeometric Evaluators -/

private def prodUpTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | M + 1, f => prodUpTo M f * f M

private lemma prodUpTo_eq (M : ℕ) (f : ℕ → ℕ) : prodUpTo M f = ∏ i ∈ range M, f i := by
  induction M with
  | zero => simp [prodUpTo]
  | succ M ih => rw [prodUpTo, ih, Finset.prod_range_succ]

/-- Hook length of cell `c` in `YoungDiagram.rectangle n m`. -/
theorem hookLength_rectangle {n m : ℕ} {c : ℕ × ℕ} (hc : c ∈ (YoungDiagram.rectangle n m).cells) :
    (YoungDiagram.rectangle n m).hookLength c = n - c.1 + m - c.2 - 1 := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_rectangle_iff] at hc
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    YoungDiagram.rowLen_rectangle, YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]
  simp only [hc.1, hc.2, ↓reduceIte]; omega

private def rectHookProd (n m : ℕ) : ℕ :=
  prodUpTo n fun i ↦ prodUpTo m fun j ↦ n - i + m - j - 1

private lemma standardCount_rectangle_eq (n m : ℕ) :
    (TauCeti.standardCount (YoungDiagram.rectangle n m) : ℚ) =
      ((n * m)! : ℚ) / (rectHookProd n m : ℚ) := by
  rw [hook_length_formula_field (K := ℚ), YoungDiagram.card_rectangle]
  have hprod : ∏ c ∈ (YoungDiagram.rectangle n m).cells,
      (YoungDiagram.rectangle n m).hookLength c = rectHookProd n m := by
    rw [YoungDiagram.cells_rectangle, Finset.prod_product]
    simp only [rectHookProd, prodUpTo_eq]
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦
      hookLength_rectangle ?_
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_rectangle_iff]
    exact ⟨mem_range.mp hi, mem_range.mp hj⟩
  rw [← Nat.cast_prod, hprod]

private def pochInt (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => pochInt x k * (x + k)

private lemma ascPochhammer_eval_intCast (x : ℤ) (k : ℕ) :
    (ascPochhammer ℚ k).eval (x : ℚ) = (pochInt x k : ℚ) := by
  induction k with
  | zero => simp [pochInt]
  | succ k ih => rw [ascPochhammer_succ_eval, ih, pochInt]; push_cast; ring

private def listProdPoch : List ℤ → ℕ → ℤ
  | [], _ => 1
  | x :: xs, k => pochInt x k * listProdPoch xs k

private lemma listProdPoch_eq_prod_fin (u : List ℤ) (k : ℕ) :
    (listProdPoch u k : ℚ) = ∏ i : Fin u.length, (ascPochhammer ℚ k).eval (u[i] : ℚ) := by
  induction u with
  | nil => simp [listProdPoch]
  | cons x xs ih =>
    simp only [listProdPoch, Int.cast_mul, ← ascPochhammer_eval_intCast, ih, List.length_cons,
      Fin.prod_univ_succ]; rfl

private def qEval (q : ℤ × ℕ) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)

private def qNorm (n d : ℤ) : ℤ × ℕ :=
  if d = 0 then (0, 1)
  else let g := Int.gcd n d; ((if d < 0 then -n else n) / (g : ℤ), d.natAbs / g)

private lemma qNorm_den_ne_zero (n d : ℤ) : (qNorm n d).2 ≠ 0 := by
  by_cases hd : d = 0
  · simp [qNorm, hd]
  · simp only [qNorm, hd, ↓reduceIte]
    have hdabs : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have hg : Int.gcd n d ∣ d.natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right n d)
    exact (Nat.div_pos (Nat.le_of_dvd hdabs hg) (Nat.pos_of_dvd_of_pos hg hdabs)).ne'

private lemma qEval_qNorm (n d : ℤ) : qEval (qNorm n d) = (n : ℚ) / (d : ℚ) := by
  by_cases hd : d = 0
  · simp [qEval, qNorm, hd]
  · simp only [qEval, qNorm, hd, ↓reduceIte]
    have hdabs : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have hgdvd : Int.gcd n d ∣ d.natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right n d)
    have hgne : ((Int.gcd n d : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hgdvd hdabs).ne'
    have hden : ((d.natAbs / Int.gcd n d : ℕ) : ℚ) * (Int.gcd n d : ℚ) = (d.natAbs : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgdvd
    rw [← mul_div_mul_right _ _ hgne, hden]
    by_cases hneg : d < 0 <;> simp only [hneg, ↓reduceIte]
    · rw [show (((-n) / (Int.gcd n d : ℤ) : ℤ) : ℚ) * (Int.gcd n d : ℚ) = -(n : ℚ) by
        exact_mod_cast Int.ediv_mul_cancel (dvd_neg.mpr (Int.gcd_dvd_left n d)),
        show (d.natAbs : ℚ) = -(d : ℚ) by
          rw [← Int.cast_natCast, show (d.natAbs : ℤ) = -d by omega, Int.cast_neg],
        neg_div_neg_eq]
    · rw [show ((n / (Int.gcd n d : ℤ) : ℤ) : ℚ) * (Int.gcd n d : ℚ) = (n : ℚ) by
        exact_mod_cast Int.ediv_mul_cancel (Int.gcd_dvd_left n d),
        show (d.natAbs : ℚ) = (d : ℚ) by
          rw [← Int.cast_natCast, show (d.natAbs : ℤ) = d by omega]]

private def qAdd (x y : ℤ × ℕ) : ℤ × ℕ :=
  qNorm (x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ)) ((x.2 : ℤ) * (y.2 : ℤ))

private def qMul (x y : ℤ × ℕ) : ℤ × ℕ :=
  qNorm (x.1 * y.1) ((x.2 : ℤ) * (y.2 : ℤ))

private lemma qEval_qAdd {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qEval (qAdd x y) = qEval x + qEval y := by
  rw [qAdd, qEval_qNorm]; simp only [qEval, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  field_simp

private lemma qEval_qMul (x y : ℤ × ℕ) : qEval (qMul x y) = qEval x * qEval y := by
  rw [qMul, qEval_qNorm]; simp only [qEval, Int.cast_mul, Int.cast_natCast]; ring

private def qSum : ℕ → (ℕ → ℤ × ℕ) → ℤ × ℕ
  | 0, _ => (0, 1)
  | M + 1, f => qAdd (qSum M f) (f M)

private lemma qSum_den_ne_zero (M : ℕ) (f : ℕ → ℤ × ℕ) : (qSum M f).2 ≠ 0 := by
  cases M with
  | zero => simp [qSum]
  | succ M => exact qNorm_den_ne_zero _ _

private lemma qSum_congr {M : ℕ} {f : ℕ → ℤ × ℕ} {g : ℕ → ℚ} (hf : ∀ i < M, (f i).2 ≠ 0)
    (hfg : ∀ i < M, g i = qEval (f i)) : ∑ i ∈ range M, g i = qEval (qSum M f) := by
  refine (Finset.sum_congr rfl fun i hi ↦ hfg i (mem_range.mp hi)).trans ?_
  clear hfg
  induction M with
  | zero => simp [qSum, qEval]
  | succ M ih =>
    rw [Finset.sum_range_succ, qSum,
      qEval_qAdd (qSum_den_ne_zero M f) (hf M (Nat.lt_succ_self M)),
      ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))]

private def qGen (u v : List ℤ) (k : ℕ) : ℤ × ℕ :=
  qNorm (listProdPoch u k) ((k ! : ℤ) * listProdPoch v k)

private lemma generalizedCoeff_eq_qGen {u v : List ℤ}
    {a : Fin u.length → ℚ} {b : Fin v.length → ℚ}
    (ha : ∀ i, a i = (u[i] : ℚ)) (hb : ∀ j, b j = (v[j] : ℚ)) (k : ℕ) :
    Hypergeometric.generalizedCoeff a b 1 k = qEval (qGen u v k) := by
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one, qGen, qEval_qNorm]
  push_cast; rw [listProdPoch_eq_prod_fin u k, listProdPoch_eq_prod_fin v k]; simp_rw [ha, hb]

private lemma termMultipleHypergeom_three_eq {K : Type*} [Field K] (M : ℕ) (x y : Fin 3 → ℕ)
    (a : (i : Fin 3) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 3) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 3 → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          ∑ m₁ ∈ range (m₀ + 1),
            Hypergeometric.generalizedCoeff (a 1 ![m₀]) (b 1 ![m₀]) (z 1) m₁ *
              ∑ m₂ ∈ range (m₁ + 1),
                Hypergeometric.generalizedCoeff (a 2 ![m₀, m₁]) (b 2 ![m₀, m₁]) (z 2) m₂ := by
  refine (termMultipleHypergeom_succ M x y a b z).trans (Finset.sum_congr rfl fun m₀ _ ↦
    congrArg _ ((termMultipleHypergeom_succ m₀ _ _ _ _ _).trans (Finset.sum_congr rfl fun m₁ _ ↦
      congrArg _ ((termMultipleHypergeom_succ m₁ _ _ _ _ _).trans (Finset.sum_congr rfl fun m₂ _ ↦
        (congrArg (_ * ·) (termMultipleHypergeom_zero m₂ _ _ _ _ _)).trans
          (by rw [mul_one]; rfl))))))

private lemma termMultipleHypergeom_five_eq {K : Type*} [Field K] (M : ℕ) (x y : Fin 5 → ℕ)
    (a : (i : Fin 5) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 5) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 5 → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          ∑ m₁ ∈ range (m₀ + 1),
            Hypergeometric.generalizedCoeff (a 1 ![m₀]) (b 1 ![m₀]) (z 1) m₁ *
              ∑ m₂ ∈ range (m₁ + 1),
                Hypergeometric.generalizedCoeff (a 2 ![m₀, m₁]) (b 2 ![m₀, m₁]) (z 2) m₂ *
                  ∑ m₃ ∈ range (m₂ + 1), Hypergeometric.generalizedCoeff
                      (a 3 ![m₀, m₁, m₂]) (b 3 ![m₀, m₁, m₂]) (z 3) m₃ *
                    ∑ m₄ ∈ range (m₃ + 1), Hypergeometric.generalizedCoeff
                      (a 4 ![m₀, m₁, m₂, m₃]) (b 4 ![m₀, m₁, m₂, m₃]) (z 4) m₄ := by
  refine (termMultipleHypergeom_succ M x y a b z).trans (Finset.sum_congr rfl fun m₀ _ ↦
    congrArg _ ((termMultipleHypergeom_succ m₀ _ _ _ _ _).trans (Finset.sum_congr rfl fun m₁ _ ↦
      congrArg _ ((termMultipleHypergeom_succ m₁ _ _ _ _ _).trans (Finset.sum_congr rfl fun m₂ _ ↦
        congrArg _ ((termMultipleHypergeom_succ m₂ _ _ _ _ _).trans (Finset.sum_congr rfl fun m₃ _ ↦
          congrArg _ ((termMultipleHypergeom_succ m₃ _ _ _ _ _).trans
            (Finset.sum_congr rfl fun m₄ _ ↦ (congrArg (_ * ·)
              (termMultipleHypergeom_zero m₄ _ _ _ _ _)).trans (by rw [mul_one]; rfl))))))))))

private def k4SumQ (m n a : ℕ) : ℤ × ℕ :=
  let mz : ℤ := m; let nz : ℤ := n; let az : ℤ := a; let mnz : ℤ := m * n
  qSum (n + 1) fun t ↦ let tz : ℤ := t
    qMul (qGen [az, mz, -nz] [-mnz, 1] t)
      (qSum (t + 1) fun v ↦ let vz : ℤ := v
        qMul (qGen [az + tz, mz - 1, -nz - 1, -tz, -tz] [-mnz + tz, -tz - 1, -tz - 1, 1] v)
          (qSum (v + 1) fun w ↦
            qGen [az + tz + vz, mz - 2, -nz - 2, -tz - 1, -tz - 1, -vz, -vz]
              [-mnz + tz + vz, -tz - 2, -tz - 2, -vz - 1, -vz - 1, 1] w))

private lemma termMultipleHypergeom_k4_eq (m n a : ℕ) :
    termMultipleHypergeom n ![3, 5, 7] ![2, 4, 6]
        (upperK4 (K := ℚ) m n a) (lowerK4 (K := ℚ) m n) ![1, 1, 1] =
      qEval (k4SumQ m n a) := by
  rw [termMultipleHypergeom_three_eq]
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun t _ ↦ ?_
  rw [qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ), (m : ℤ), -(n : ℤ)]) (v := [-((m * n : ℕ) : ℤ), 1])
    (fun i ↦ by fin_cases i <;> simp) (fun j ↦ by fin_cases j <;> simp) t) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun v _ ↦ ?_
  rw [qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t, (m : ℤ) - 1, -(n : ℤ) - 1, -(t : ℤ), -(t : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t, -(t : ℤ) - 1, -(t : ℤ) - 1, 1])
    (fun i ↦ by fin_cases i <;> simp) (fun j ↦ by fin_cases j <;> simp) v) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun w _ ↦ generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t + v, (m : ℤ) - 2, -(n : ℤ) - 2,
      -(t : ℤ) - 1, -(t : ℤ) - 1, -(v : ℤ), -(v : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t + v,
      -(t : ℤ) - 2, -(t : ℤ) - 2, -(v : ℤ) - 1, -(v : ℤ) - 1, 1])
    (fun i ↦ by fin_cases i <;> simp) (fun j ↦ by fin_cases j <;> simp) w

private def k6Row2Q (az mz nz mnz tz vz s : ℤ) (w : ℕ) : ℤ × ℕ :=
  let wz : ℤ := w
  qMul (qGen [az + tz + vz, mz - 2, nz - 2, -tz - 1, s, -vz, -vz]
      [mnz + tz + vz, -tz - 2, -tz - 2, -vz - 1, -vz - 1, 1] w)
    (qSum (w + 1) fun r ↦ let rz : ℤ := r
      qMul (qGen [az + tz + vz + wz, mz - 3, nz - 3, -tz - 2, -tz - 2,
          -vz - 1, -vz - 1, -wz, -wz]
          [mnz + tz + vz + wz, -tz - 3, -tz - 3, -vz - 2, -vz - 2, -wz - 1, -wz - 1, 1] r)
        (qSum (r + 1) fun k ↦
          qGen [az + tz + vz + wz + rz, mz - 4, nz - 4, -tz - 3, -tz - 3,
              -vz - 2, -vz - 2, -wz - 1, -wz - 1, -rz, -rz]
            [mnz + tz + vz + wz + rz, -tz - 4, -tz - 4, -vz - 3, -vz - 3,
              -wz - 2, -wz - 2, -rz - 1, -rz - 1, 1] k))

private def k6SumQ (m n a : ℕ) (printed : Bool) : ℤ × ℕ :=
  let mz : ℤ := m; let nz : ℤ := n; let az : ℤ := a; let mnz : ℤ := m * n
  qSum (n + 1) fun t ↦ let tz : ℤ := t
    qMul (qGen [az, mz, -nz] [-mnz, 1] t)
      (qSum (t + 1) fun v ↦
        qMul (qGen [az + tz, mz - 1, -nz - 1, -tz, -tz] [-mnz + tz, -tz - 1, -tz - 1, 1] v)
          (qSum (v + 1) (k6Row2Q az mz (-nz) (-mnz) tz v (if printed then tz - 1 else -tz - 1))))

private lemma termMultipleHypergeom_k6_aux_eq (m n a : ℕ) (printed : Bool) :
    termMultipleHypergeom n ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (if printed then upperK6Printed (K := ℚ) m n a else upperK6 (K := ℚ) m n a)
        (lowerK6 (K := ℚ) m n) ![1, 1, 1, 1, 1] =
      qEval (k6SumQ m n a printed) := by
  rw [termMultipleHypergeom_five_eq]
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun t _ ↦ ?_
  rw [qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ), (m : ℤ), -(n : ℤ)]) (v := [-((m * n : ℕ) : ℤ), 1])
    (fun i ↦ by cases printed <;> (fin_cases i <;> simp))
    (fun j ↦ by fin_cases j <;> simp) t) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun v _ ↦ ?_
  rw [qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t, (m : ℤ) - 1, -(n : ℤ) - 1, -(t : ℤ), -(t : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t, -(t : ℤ) - 1, -(t : ℤ) - 1, 1])
    (fun i ↦ by cases printed <;> (fin_cases i <;> simp))
    (fun j ↦ by fin_cases j <;> simp) v) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun w _ ↦ ?_
  rw [k6Row2Q, qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t + v, (m : ℤ) - 2, -(n : ℤ) - 2, -(t : ℤ) - 1,
      (if printed then (t : ℤ) - 1 else -(t : ℤ) - 1), -(v : ℤ), -(v : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t + v, -(t : ℤ) - 2, -(t : ℤ) - 2,
      -(v : ℤ) - 1, -(v : ℤ) - 1, 1])
    (fun i ↦ by cases printed <;> (fin_cases i <;> simp))
    (fun j ↦ by fin_cases j <;> simp) w) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun r _ ↦ ?_
  rw [qEval_qMul]; refine congrArg₂ (· * ·) (generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t + v + w, (m : ℤ) - 3, -(n : ℤ) - 3, -(t : ℤ) - 2, -(t : ℤ) - 2,
      -(v : ℤ) - 1, -(v : ℤ) - 1, -(w : ℤ), -(w : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t + v + w, -(t : ℤ) - 3, -(t : ℤ) - 3,
      -(v : ℤ) - 2, -(v : ℤ) - 2, -(w : ℤ) - 1, -(w : ℤ) - 1, 1])
    (fun i ↦ by cases printed <;> (fin_cases i <;> simp))
    (fun j ↦ by fin_cases j <;> simp) r) ?_
  refine qSum_congr (fun _ _ ↦ qNorm_den_ne_zero _ _) fun k _ ↦ generalizedCoeff_eq_qGen
    (u := [(a : ℤ) + t + v + w + r, (m : ℤ) - 4, -(n : ℤ) - 4, -(t : ℤ) - 3, -(t : ℤ) - 3,
      -(v : ℤ) - 2, -(v : ℤ) - 2, -(w : ℤ) - 1, -(w : ℤ) - 1, -(r : ℤ), -(r : ℤ)])
    (v := [-((m * n : ℕ) : ℤ) + t + v + w + r, -(t : ℤ) - 4, -(t : ℤ) - 4,
      -(v : ℤ) - 3, -(v : ℤ) - 3, -(w : ℤ) - 2, -(w : ℤ) - 2, -(r : ℤ) - 1, -(r : ℤ) - 1, 1])
    (fun i ↦ by cases printed <;> (fin_cases i <;> simp))
    (fun j ↦ by fin_cases j <;> simp) k

private lemma termMultipleHypergeom_k6_eq (m n a : ℕ) :
    termMultipleHypergeom n ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6 (K := ℚ) m n a) (lowerK6 (K := ℚ) m n) ![1, 1, 1, 1, 1] =
      qEval (k6SumQ m n a false) :=
  termMultipleHypergeom_k6_aux_eq m n a false

private lemma termMultipleHypergeom_k6_printed_eq (m n a : ℕ) :
    termMultipleHypergeom n ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed (K := ℚ) m n a) (lowerK6 (K := ℚ) m n) ![1, 1, 1, 1, 1] =
      qEval (k6SumQ m n a true) :=
  termMultipleHypergeom_k6_aux_eq m n a true

private lemma eq_natCast_of_qMul {n m : ℕ} {q : ℤ × ℕ} {target : ℕ}
    (heq : qMul (((n * m)! : ℤ), rectHookProd n m) q = ((target : ℤ), 1)) :
    ((n * m)! : ℚ) / (rectHookProd n m : ℚ) * qEval q = (target : ℚ) := by
  have hm : qEval (qMul (((n * m)! : ℤ), rectHookProd n m) q) =
      ((n * m)! : ℚ) / (rectHookProd n m : ℚ) * qEval q := by rw [qEval_qMul]; rfl
  rw [← hm, heq, qEval]; simp

/-! ### 2. Concrete Diagram and Tableau Witnesses (Examples 1.3, 2.3, 2.5, 2.7, 2.8, 5.4) -/

private lemma mem_battery_rect_iff {n m a k : ℕ} {c : ℕ × ℕ} :
    c ∈ batteryCells (YoungDiagram.rectangle n m) a k ↔
      (c.1 < a ∧ c.2 = k - 1) ∨ (a ≤ c.1 ∧ c.1 - a < n ∧ c.2 < m) := by
  rw [mem_batteryCells_iff, YoungDiagram.mem_rectangle_iff]

private def mkCellSYT {D : Finset (ℕ × ℕ)} {N : ℕ} (toFun : ℕ × ℕ → ℕ) (invFun : ℕ → ℕ × ℕ)
    (hcard : D.card = N) (h_mem : ∀ i < N, invFun i ∈ D) (h_lt : ∀ c ∈ D, toFun c < N)
    (h_left : ∀ c ∈ D, invFun (toFun c) = c) (h_right : ∀ i < N, toFun (invFun i) = i)
    (h_row : ∀ i < N, ∀ j < N, (invFun i).1 = (invFun j).1 → (invFun i).2 < (invFun j).2 → i < j)
    (h_col : ∀ i < N, ∀ j < N,
      (invFun i).2 = (invFun j).2 → (invFun i).1 < (invFun j).1 → i < j) :
    CellSYT D where
  labeling :=
    { toFun := fun c ↦ ⟨toFun c.1, hcard ▸ h_lt c.1 c.2⟩
      invFun := fun i ↦ ⟨invFun i.1, h_mem i.1 (hcard ▸ i.2)⟩
      left_inv := fun c ↦ Subtype.ext (h_left c.1 c.2)
      right_inv := fun i ↦ Fin.ext (h_right i.1 (hcard ▸ i.2)) }
  row_strict' := fun {c₁ c₂} hr hc ↦ Fin.lt_def.mpr (h_row (toFun c₁.1) (h_lt _ c₁.2)
    (toFun c₂.1) (h_lt _ c₂.2) (by rwa [h_left _ c₁.2, h_left _ c₂.2])
    (by rwa [h_left _ c₁.2, h_left _ c₂.2]))
  col_strict' := fun {c₁ c₂} hc hr ↦ Fin.lt_def.mpr (h_col (toFun c₁.1) (h_lt _ c₁.2)
    (toFun c₂.1) (h_lt _ c₂.2) (by rwa [h_left _ c₁.2, h_left _ c₂.2])
    (by rwa [h_left _ c₁.2, h_left _ c₂.2]))

private lemma batteryCells_3_4_3_2_eq :
    batteryCells (YoungDiagram.rectangle 3 4) 3 2 =
      (Finset.range 3 ×ˢ {1}) ∪ (Finset.Ico 3 6 ×ˢ Finset.range 4) := by
  ext ⟨i, j⟩; rw [mem_battery_rect_iff]
  simp only [mem_union, mem_product, mem_range, mem_singleton, mem_Ico]; omega

private def ex1_3ToFun : ℕ × ℕ → ℕ
  | (0, 1) => 1 | (1, 1) => 3 | (2, 1) => 5
  | (3, 0) => 0 | (3, 1) => 6 | (3, 2) => 8 | (3, 3) => 9
  | (4, 0) => 2 | (4, 1) => 7 | (4, 2) => 10 | (4, 3) => 12
  | (5, 0) => 4 | (5, 1) => 11 | (5, 2) => 13 | (5, 3) => 14 | _ => 0

private def ex1_3InvFun : ℕ → ℕ × ℕ
  | 0 => (3, 0) | 1 => (0, 1) | 2 => (4, 0) | 3 => (1, 1) | 4 => (5, 0)
  | 5 => (2, 1) | 6 => (3, 1) | 7 => (4, 1) | 8 => (3, 2) | 9 => (3, 3)
  | 10 => (4, 2) | 11 => (5, 1) | 12 => (4, 3) | 13 => (5, 2) | 14 => (5, 3) | _ => (0, 1)

/-- Explicit standard Young tableau witness of battery shape `[(4^3), 3, 2]`. -/
def example1_3_tableau : BatterySYT (YoungDiagram.rectangle 3 4) 3 2 :=
  mkCellSYT ex1_3ToFun ex1_3InvFun
    (by rw [card_batteryCells, YoungDiagram.card_rectangle])
    (by rw [batteryCells_3_4_3_2_eq]; decide) (by rw [batteryCells_3_4_3_2_eq]; decide)
    (by rw [batteryCells_3_4_3_2_eq]; decide) (by decide) (by decide) (by decide)

/-- Exact 0-based entries of `example1_3_tableau` (`1`-based entries are `(T c).1 + 1`). -/
theorem example1_3_tableau_entries :
    (example1_3_tableau ⟨(0, 1), by simp⟩).1 = 1 ∧ (example1_3_tableau ⟨(1, 1), by simp⟩).1 = 3 ∧
    (example1_3_tableau ⟨(2, 1), by simp⟩).1 = 5 ∧ (example1_3_tableau ⟨(3, 0), by simp⟩).1 = 0 ∧
    (example1_3_tableau ⟨(3, 1), by simp⟩).1 = 6 ∧ (example1_3_tableau ⟨(3, 2), by simp⟩).1 = 8 ∧
    (example1_3_tableau ⟨(3, 3), by simp⟩).1 = 9 ∧ (example1_3_tableau ⟨(4, 0), by simp⟩).1 = 2 ∧
    (example1_3_tableau ⟨(4, 1), by simp⟩).1 = 7 ∧ (example1_3_tableau ⟨(4, 2), by simp⟩).1 = 10 ∧
    (example1_3_tableau ⟨(4, 3), by simp⟩).1 = 12 ∧ (example1_3_tableau ⟨(5, 0), by simp⟩).1 = 4 ∧
    (example1_3_tableau ⟨(5, 1), by simp⟩).1 = 11 ∧ (example1_3_tableau ⟨(5, 2), by simp⟩).1 = 13 ∧
    (example1_3_tableau ⟨(5, 3), by simp⟩).1 = 14 := by
  simp only [← CellSYT.labeling_apply]; decide

/-- Positivity of `rectBatteryCount 4 3 3 2` witnessed by `example1_3_tableau`. -/
theorem example1_3_rectBatteryCount_pos : 0 < rectBatteryCount 4 3 3 2 := by
  rw [rectBatteryCount_def, batteryCount_def, cellSYTCount_def]
  exact Fintype.card_pos_iff.mpr ⟨example1_3_tableau⟩

private lemma ofPartition_eq_ofRowLens {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x) :
    let p : Nat.Partition l.sum := ⟨(l : Multiset ℕ), fun hx ↦ hpos _ (by simpa using hx), by simp⟩
    YoungDiagram.ofPartition p = YoungDiagram.ofRowLens l hl := by
  intro p
  have hrow : (YoungDiagram.ofRowLens l hl).rowLens = l :=
    YoungDiagram.rowLens_ofRowLens_eq_self hpos
  have hpart : (YoungDiagram.ofRowLens l hl).toPartition
      (by rw [← YoungDiagram.sum_rowLens_eq_card, hrow]) = p := by
    ext : 1; exact congrArg (fun xs : List ℕ ↦ (xs : Multiset ℕ)) hrow
  have heq := YoungDiagram.ofPartition_toPartition
    (μ := YoungDiagram.ofRowLens l hl) (by rw [← YoungDiagram.sum_rowLens_eq_card, hrow])
  rwa [hpart] at heq

/-- The partition `(5, 3, 1)` of `9`. -/
def partition531 : Nat.Partition 9 := ⟨([5, 3, 1] : List ℕ), by simp, by decide⟩

/-- The cells of the Young diagram of `(5, 3, 1)`. -/
theorem cells_ofPartition_531 :
    (YoungDiagram.ofPartition partition531).cells =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0)} := by
  rw [show YoungDiagram.ofPartition partition531 = YoungDiagram.ofRowLens [5, 3, 1] (by decide)
    from ofPartition_eq_ofRowLens (l := [5, 3, 1]) (by decide) (by simp)]; decide

/-- The partition `(3, 2, 1)` of `6`. -/
def partition321 : Nat.Partition 6 := ⟨([3, 2, 1] : List ℕ), by simp, by decide⟩

private lemma ofPartition_321_eq :
    YoungDiagram.ofPartition partition321 = YoungDiagram.ofRowLens [3, 2, 1] (by decide) :=
  ofPartition_eq_ofRowLens (l := [3, 2, 1]) (by decide) (by simp)

private lemma cells_321_eq :
    (YoungDiagram.ofPartition partition321).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
  rw [ofPartition_321_eq]; decide

/-- Exact SYT count `f^{(3,2,1)} = 6! / (5·3·1·3·1·1) = 16` via the Hook-Length Formula. -/
theorem standardCount_321 :
    TauCeti.standardCount (YoungDiagram.ofPartition partition321) = 16 := by
  have hform := hook_length_formula (YoungDiagram.ofPartition partition321)
  have hhook : ∏ c ∈ (YoungDiagram.ofPartition partition321).cells,
      (YoungDiagram.ofPartition partition321).hookLength c = 5 * 3 * 1 * 3 * 1 * 1 := by
    rw [cells_321_eq, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      show (YoungDiagram.ofPartition partition321).rowLen 0 = 3 from
        ofPartition_321_eq ▸ YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩,
      show (YoungDiagram.ofPartition partition321).rowLen 1 = 2 from
        ofPartition_321_eq ▸ YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩,
      show (YoungDiagram.ofPartition partition321).rowLen 2 = 1 from
        ofPartition_321_eq ▸ YoungDiagram.rowLen_ofRowLens ⟨2, by decide⟩,
      show (YoungDiagram.ofPartition partition321).colLen 0 = 3 by
        rw [YoungDiagram.colLen_zero_ofPartition]; decide,
      show (YoungDiagram.ofPartition partition321).colLen 1 = 2 by
        rw [YoungDiagram.colLen_ofPartition]; decide,
      show (YoungDiagram.ofPartition partition321).colLen 2 = 1 by
        rw [YoungDiagram.colLen_ofPartition]; decide]
    norm_num
  rw [YoungDiagram.card_ofPartition partition321, hhook] at hform; norm_num at hform; omega

private def ex2_3ToFun : ℕ × ℕ → ℕ
  | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 4 | (1, 0) => 2 | (1, 1) => 3 | (2, 0) => 5 | _ => 0

private def ex2_3InvFun : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (0, 2) | 5 => (2, 0) | _ => (0, 0)

/-- Explicit `CellSYT` witness `[[1, 2, 5], [3, 4], [6]]` of shape `(3, 2, 1)`. -/
def example2_3_cellSYT : CellSYT (YoungDiagram.ofPartition partition321).cells :=
  mkCellSYT ex2_3ToFun ex2_3InvFun (by rw [cells_321_eq]) (by rw [cells_321_eq]; decide)
    (by rw [cells_321_eq]; decide) (by rw [cells_321_eq]; decide)
    (by decide) (by decide) (by decide)

/-- Explicit `TauCeti.StandardYoungTableau` witness `[[1, 2, 5], [3, 4], [6]]` of shape
`(3, 2, 1)`. -/
def example2_3_tableau : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition321) where
  toTableau := example2_3_cellSYT.labeling
  row_strict' := fun {i j₁ j₂} hj hcell ↦ example2_3_cellSYT.row_strict
    (c₁ := ⟨(i, j₁), (YoungDiagram.ofPartition partition321).up_left_mem le_rfl hj.le hcell⟩)
    (c₂ := ⟨(i, j₂), hcell⟩) rfl hj
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ example2_3_cellSYT.col_strict
    (c₁ := ⟨(i₁, j), (YoungDiagram.ofPartition partition321).up_left_mem hi.le le_rfl hcell⟩)
    (c₂ := ⟨(i₂, j), hcell⟩) rfl hi

/-- Exact 0-based entries of `example2_3_tableau` matching `[[1, 2, 5], [3, 4], [6]]`. -/
theorem example2_3_tableau_entries :
    (example2_3_tableau ⟨(0, 0), by rw [ofPartition_321_eq]; decide⟩).1 = 0 ∧
    (example2_3_tableau ⟨(0, 1), by rw [ofPartition_321_eq]; decide⟩).1 = 1 ∧
    (example2_3_tableau ⟨(0, 2), by rw [ofPartition_321_eq]; decide⟩).1 = 4 ∧
    (example2_3_tableau ⟨(1, 0), by rw [ofPartition_321_eq]; decide⟩).1 = 2 ∧
    (example2_3_tableau ⟨(1, 1), by rw [ofPartition_321_eq]; decide⟩).1 = 3 ∧
    (example2_3_tableau ⟨(2, 0), by rw [ofPartition_321_eq]; decide⟩).1 = 5 := by
  simp only [← TauCeti.StandardYoungTableau.toTableau_apply]; decide

/-- The partition `(4, 3, 2)` of `9`. -/
def partition432 : Nat.Partition 9 := ⟨([4, 3, 2] : List ℕ), by simp, by decide⟩

/-- The partition `(2, 1)` of `3`. -/
def partition21 : Nat.Partition 3 := ⟨([2, 1] : List ℕ), by simp, by decide⟩

private lemma ofPartition_432_eq :
    YoungDiagram.ofPartition partition432 = YoungDiagram.ofRowLens [4, 3, 2] (by decide) :=
  ofPartition_eq_ofRowLens (l := [4, 3, 2]) (by decide) (by simp)

private lemma ofPartition_21_eq :
    YoungDiagram.ofPartition partition21 = YoungDiagram.ofRowLens [2, 1] (by decide) :=
  ofPartition_eq_ofRowLens (l := [2, 1]) (by decide) (by simp)

/-- Containment `(2, 1) ≤ (4, 3, 2)` of Young diagrams. -/
theorem partition21_le_partition432 :
    YoungDiagram.ofPartition partition21 ≤ YoungDiagram.ofPartition partition432 := by
  rw [← YoungDiagram.cells_subset_iff, ofPartition_432_eq, ofPartition_21_eq]; decide

private lemma cells_skew_432_21_eq :
    (YoungDiagram.ofPartition partition432).cells \ (YoungDiagram.ofPartition partition21).cells =
      {(0, 2), (0, 3), (1, 1), (1, 2), (2, 0), (2, 1)} := by
  rw [ofPartition_432_eq, ofPartition_21_eq]; decide

private def ex2_5ToFun : ℕ × ℕ → ℕ
  | (0, 2) => 0 | (0, 3) => 5 | (1, 1) => 1 | (1, 2) => 2 | (2, 0) => 3 | (2, 1) => 4 | _ => 0

private def ex2_5InvFun : ℕ → ℕ × ℕ
  | 0 => (0, 2) | 1 => (1, 1) | 2 => (1, 2) | 3 => (2, 0) | 4 => (2, 1) | 5 => (0, 3) | _ => (0, 2)

/-- Explicit `CellSYT` witness of skew shape `(4, 3, 2) / (2, 1)`. -/
def example2_5_cellSYT :
    CellSYT ((YoungDiagram.ofPartition partition432).cells \
      (YoungDiagram.ofPartition partition21).cells) :=
  mkCellSYT ex2_5ToFun ex2_5InvFun (by rw [cells_skew_432_21_eq])
    (by rw [cells_skew_432_21_eq]; decide) (by rw [cells_skew_432_21_eq]; decide)
    (by rw [cells_skew_432_21_eq]; decide) (by decide) (by decide) (by decide)

/-- Explicit `TauCeti.SkewStandardYoungTableau` witness of skew shape `(4, 3, 2) / (2, 1)`. -/
def example2_5_skewTableau :
    TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition partition21) (YoungDiagram.ofPartition partition432) where
  le := partition21_le_partition432
  labeling := example2_5_cellSYT.labeling.trans (finCongr (Finset.card_sdiff_of_subset
    (YoungDiagram.cells_subset_iff.mpr partition21_le_partition432)))
  row_strict' := fun _ _ hr hc ↦ Fin.lt_def.mpr (example2_5_cellSYT.row_strict hr hc)
  col_strict' := fun _ _ hc hr ↦ Fin.lt_def.mpr (example2_5_cellSYT.col_strict hc hr)

/-- Exact 0-based entries of `example2_5_skewTableau`. -/
theorem example2_5_skewTableau_entries :
    (example2_5_skewTableau ⟨(0, 2), by rw [cells_skew_432_21_eq]; decide⟩).1 = 0 ∧
    (example2_5_skewTableau ⟨(0, 3), by rw [cells_skew_432_21_eq]; decide⟩).1 = 5 ∧
    (example2_5_skewTableau ⟨(1, 1), by rw [cells_skew_432_21_eq]; decide⟩).1 = 1 ∧
    (example2_5_skewTableau ⟨(1, 2), by rw [cells_skew_432_21_eq]; decide⟩).1 = 2 ∧
    (example2_5_skewTableau ⟨(2, 0), by rw [cells_skew_432_21_eq]; decide⟩).1 = 3 ∧
    (example2_5_skewTableau ⟨(2, 1), by rw [cells_skew_432_21_eq]; decide⟩).1 = 4 := by
  simp only [← TauCeti.SkewStandardYoungTableau.labeling_apply]; decide

/-- The partition `(5, 5, 2, 1)` of `13`. -/
def partition5521 : Nat.Partition 13 := ⟨([5, 5, 2, 1] : List ℕ), by simp, by decide⟩

/-- The partition `(2)` of `2`. -/
def partition2 : Nat.Partition 2 := ⟨([2] : List ℕ), by simp, by decide⟩

private lemma ofPartition_5521_eq :
    YoungDiagram.ofPartition partition5521 = YoungDiagram.ofRowLens [5, 5, 2, 1] (by decide) :=
  ofPartition_eq_ofRowLens (l := [5, 5, 2, 1]) (by decide) (by simp)

/-- The truncated ordinary shape `[(5, 5, 2, 1) \ (2)]`. -/
def truncatedShapeEx2_7 : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (3, 0)}

private lemma isLineConvex_of_del0304 {D A : Finset (ℕ × ℕ)} (hA : IsLineConvex A)
    (hsub : D ⊆ A) (hdiff : A \ D = {(0, 3), (0, 4)})
    (hrow0 : ∀ c ∈ D, c.1 = 0 → c.2 < 3) : IsLineConvex D := by
  rw [isLineConvex_iff] at hA ⊢
  refine ⟨fun i j₁ j₂ hj₁ hj₂ j h1 h2 ↦ ?_, fun j i₁ i₂ hi₁ hi₂ i h1 h2 ↦ ?_⟩ <;>
    by_contra hnot
  · have hc : (i, j) ∈ ({(0, 3), (0, 4)} : Finset (ℕ × ℕ)) :=
      hdiff ▸ mem_sdiff.mpr ⟨hA.1 i j₁ j₂ (hsub hj₁) (hsub hj₂) j h1 h2, hnot⟩
    rcases (by simpa using hc : (i, j) = (0, 3) ∨ (i, j) = (0, 4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hrow0 (0, j₂) hj₂ rfl) (by omega)
    · exact absurd (hrow0 (0, j₂) hj₂ rfl) (by omega)
  · have hc : (i, j) ∈ ({(0, 3), (0, 4)} : Finset (ℕ × ℕ)) :=
      hdiff ▸ mem_sdiff.mpr ⟨hA.2 j i₁ i₂ (hsub hi₁) (hsub hi₂) i h1 h2, hnot⟩
    rcases (by simpa using hc : (i, j) = (0, 3) ∨ (i, j) = (0, 4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hnot ((show i₁ = 0 by omega) ▸ hi₁)

private lemma ne_corner_0304 {A : Finset (ℕ × ℕ)}
    (h : ∀ d ∈ A, d.1 = 0 → 3 ≤ d.2 → d ∈ ({(0, 3), (0, 4)} : Finset (ℕ × ℕ)))
    {c d : ℕ × ℕ} (hc : c ∈ ({(0, 3), (0, 4)} : Finset (ℕ × ℕ))) (hd : d ∈ A)
    (hnorth : d.1 ≤ c.1) (heast : c.2 ≤ d.2) :
    d ∈ ({(0, 3), (0, 4)} : Finset (ℕ × ℕ)) := by
  rcases (by simpa using hc : c = (0, 3) ∨ c = (0, 4)) with rfl | rfl <;>
    exact h d hd (by omega) (by omega)

/-- Verification that `[(5, 5, 2, 1) \ (2)]` satisfies `IsTruncatedShape`. -/
theorem isTruncatedShape_ex2_7 : IsTruncatedShape truncatedShapeEx2_7 := by
  let μ := YoungDiagram.ofPartition partition5521
  have hcells : μ.cells = (YoungDiagram.ofRowLens [5, 5, 2, 1] (by decide)).cells :=
    congrArg YoungDiagram.cells ofPartition_5521_eq
  have hsub : truncatedShapeEx2_7 ⊆ μ.cells := by rw [hcells]; decide
  have hdiff : μ.cells \ truncatedShapeEx2_7 = {(0, 3), (0, 4)} := by rw [hcells]; decide
  rw [isTruncatedShape_def]
  refine ⟨μ, hsub, isLineConvex_of_del0304 (isLineConvex_youngDiagram μ) hsub hdiff (by decide),
    fun c hc d hd hnorth heast ↦ ?_⟩
  rw [hdiff] at hc ⊢; exact ne_corner_0304 (by rw [hcells]; decide) hc hd hnorth heast

/-- The truncated skew shape `[(5, 5, 2, 1) \ (2) / (2)]`. -/
def truncatedSkewShapeEx2_8 : Finset (ℕ × ℕ) :=
  {(0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (3, 0)}

/-- Verification that `[(5, 5, 2, 1) \ (2) / (2)]` satisfies `IsTruncatedSkewShape`. -/
theorem isTruncatedSkewShape_ex2_8 : IsTruncatedSkewShape truncatedSkewShapeEx2_8 := by
  let inner := YoungDiagram.ofPartition partition2
  let outer := YoungDiagram.ofPartition partition5521
  have hin : inner.cells = (YoungDiagram.ofRowLens [2] (by decide)).cells :=
    congrArg YoungDiagram.cells (ofPartition_eq_ofRowLens (l := [2]) (by decide) (by simp))
  have hout : outer.cells = (YoungDiagram.ofRowLens [5, 5, 2, 1] (by decide)).cells :=
    congrArg YoungDiagram.cells ofPartition_5521_eq
  have hle : inner ≤ outer := by rw [← YoungDiagram.cells_subset_iff, hin, hout]; decide
  have hsub : truncatedSkewShapeEx2_8 ⊆ outer.cells \ inner.cells := by rw [hin, hout]; decide
  have hdiff : (outer.cells \ inner.cells) \ truncatedSkewShapeEx2_8 = {(0, 3), (0, 4)} := by
    rw [hin, hout]; decide
  rw [isTruncatedSkewShape_def]
  refine ⟨inner, outer, hle, hsub,
    isLineConvex_of_del0304 (isLineConvex_skewDiagram inner outer) hsub hdiff (by decide),
    fun c hc d hd hnorth heast ↦ ?_⟩
  rw [hdiff] at hc ⊢; exact ne_corner_0304 (by rw [hin, hout]; decide) hc hd hnorth heast

/-- Bullet column profile `![2, 1]` inside `(4^3)`. -/
theorem example5_4_isBulletCols : IsBulletCols 3 2 ![2, 1] := by
  rw [isBulletCols_iff]
  exact ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
    fun i ↦ by fin_cases i <;> simp⟩

/-- The bullet diagram for column profile `![2, 1]` has `3` cells. -/
theorem example5_4_bulletDiagram_card :
    (bulletDiagram ![2, 1] example5_4_isBulletCols).card = 3 := by rw [card_bulletDiagram]; decide

/-- The circle diagram inside `(4^3)` for column profile `![2, 1]` has `9` cells. -/
theorem example5_4_circleDiagram_card :
    (circleDiagram 4 3 ![2, 1] example5_4_isBulletCols).card = 9 := by
  rw [card_circleDiagram 4 3 (by decide)]; decide

private lemma batteryCells_3_4_3_3_eq :
    batteryCells (YoungDiagram.rectangle 3 4) 3 3 =
      (Finset.range 3 ×ˢ {2}) ∪ (Finset.Ico 3 6 ×ˢ Finset.range 4) := by
  ext ⟨i, j⟩; rw [mem_battery_rect_iff]
  simp only [mem_union, mem_product, mem_range, mem_singleton, mem_Ico]; omega

private def ex5_4ToFun : ℕ × ℕ → ℕ
  | (0, 2) => 0 | (1, 2) => 1 | (2, 2) => 5
  | (3, 0) => 2 | (3, 1) => 3 | (3, 2) => 6 | (3, 3) => 7
  | (4, 0) => 4 | (4, 1) => 8 | (4, 2) => 9 | (4, 3) => 10
  | (5, 0) => 11 | (5, 1) => 12 | (5, 2) => 13 | (5, 3) => 14 | _ => 0

private def ex5_4InvFun : ℕ → ℕ × ℕ
  | 0 => (0, 2) | 1 => (1, 2) | 2 => (3, 0) | 3 => (3, 1) | 4 => (4, 0)
  | 5 => (2, 2) | 6 => (3, 2) | 7 => (3, 3) | 8 => (4, 1) | 9 => (4, 2)
  | 10 => (4, 3) | 11 => (5, 0) | 12 => (5, 1) | 13 => (5, 2) | 14 => (5, 3) | _ => (0, 2)

/-- Explicit `BatterySYT (YoungDiagram.rectangle 3 4) 3 3` witness realizing the bullet/circle
decomposition with column profile `![2, 1]`. -/
def example5_4_tableau : BatterySYT (YoungDiagram.rectangle 3 4) 3 3 :=
  mkCellSYT ex5_4ToFun ex5_4InvFun
    (by rw [card_batteryCells, YoungDiagram.card_rectangle])
    (by rw [batteryCells_3_4_3_3_eq]; decide) (by rw [batteryCells_3_4_3_3_eq]; decide)
    (by rw [batteryCells_3_4_3_3_eq]; decide) (by decide) (by decide) (by decide)

/-- The rectangle cells of `example5_4_tableau` smaller than the pivot `(2, 2)` form
`bulletDiagram ![2, 1]` (cardinality `3`) and those larger form the `180°` rotation of
`circleDiagram 4 3 ![2, 1]` (cardinality `9`). -/
theorem example5_4_tableau_pivot (r : Fin 3) (j : Fin 4) :
    (example5_4_tableau ⟨(r.1 + 3, j.1), by simp [r.2, j.2]⟩ <
        example5_4_tableau ⟨(2, 2), by simp⟩ ↔
      (r.1, j.1) ∈ bulletDiagram ![2, 1] example5_4_isBulletCols) ∧
    (example5_4_tableau ⟨(2, 2), by simp⟩ <
        example5_4_tableau ⟨(r.1 + 3, j.1), by simp [r.2, j.2]⟩ ↔
      (2 - r.1, 3 - j.1) ∈ circleDiagram 4 3 ![2, 1] example5_4_isBulletCols) := by
  simp only [← CellSYT.labeling_apply, Fin.lt_def, mem_bulletDiagram_iff, mem_circleDiagram_iff]
  fin_cases r <;> fin_cases j <;> constructor <;>
    first | exact iff_of_true (by decide) (by decide) | exact iff_of_false (by decide) (by decide)

/-! ### 3. Large Enumerative Examples and Theorem 5.11 Erratum (Examples 5.7, 5.12, Thm 5.11) -/

/-- Exact SYT count of `[(7^11), 1, 4]`. -/
theorem example5_7_rectBatteryCount :
    rectBatteryCount 7 11 1 4 =
      2 ^ 7 * 3 ^ 2 * 5 ^ 2 * 7 * 13 * 17 ^ 3 * 19 ^ 3 * 23 ^ 2 * 29 ^ 2 *
        31 ^ 2 * 37 ^ 2 * 41 * 43 * 59 * 61 * 67 * 71 * 73 * 2792843 := by
  apply Nat.cast_injective (R := ℚ)
  rw [rectBatteryCount_k4_term (K := ℚ) 7 11 1 (by decide) (by decide) (by decide),
    standardCount_rectangle_eq 11 7, termMultipleHypergeom_k4_eq 7 11 1]
  exact eq_natCast_of_qMul (by decide)

/-- Exact SYT count of `[(11^7), 1, 6]` (Buchanan's chess problem). -/
theorem example5_12_buchanan_rectBatteryCount :
    rectBatteryCount 11 7 1 6 =
      2 ^ 5 * 3 ^ 2 * 5 ^ 2 * 11 * 13 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 * 29 * 31 *
        37 ^ 2 * 41 * 3361178017 * 2839893182041 := by
  apply Nat.cast_injective (R := ℚ)
  rw [rectBatteryCount_k6_term (K := ℚ) 11 7 1 (by decide) (by decide) (by decide),
    standardCount_rectangle_eq 7 11, termMultipleHypergeom_k6_eq 11 7 1]
  exact eq_natCast_of_qMul (by decide)

/-- Exact SYT count `rectBatteryCount 6 1 1 6 = 6` at `(m, n, a) = (6, 1, 1)`. -/
theorem thm5_11_exact_6_1_1 : rectBatteryCount 6 1 1 6 = 6 := by
  apply Nat.cast_injective (R := ℚ)
  rw [rectBatteryCount_k6_term (K := ℚ) 6 1 1 (by decide) (by decide) (by decide),
    standardCount_rectangle_eq 1 6, termMultipleHypergeom_k6_eq 6 1 1]
  exact eq_natCast_of_qMul (by decide)

/-- At `(m, n, a) = (6, 1, 1)`, the repaired `upperK6` formula evaluates to `6`. -/
theorem thm5_11_repaired_6_1_1_term :
    (TauCeti.standardCount (YoungDiagram.rectangle 1 6) : ℚ) *
      termMultipleHypergeom 1 ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6 6 1 1) (lowerK6 6 1) ![1, 1, 1, 1, 1] = 6 := by
  rw [standardCount_rectangle_eq 1 6, termMultipleHypergeom_k6_eq 6 1 1]
  exact eq_natCast_of_qMul (target := 6) (by decide)

/-- At `(m, n, a) = (6, 1, 1)`, literal printed `upperK6Printed` terminating form is `3`. -/
theorem thm5_11_printed_6_1_1_term :
    (TauCeti.standardCount (YoungDiagram.rectangle 1 6) : ℚ) *
      termMultipleHypergeom 1 ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 6 1 1) (lowerK6 6 1) ![1, 1, 1, 1, 1] = 3 := by
  rw [standardCount_rectangle_eq 1 6, termMultipleHypergeom_k6_printed_eq 6 1 1]
  exact eq_natCast_of_qMul (target := 3) (by decide)

/-- At `(m, n, a) = (6, 1, 1)`, literal printed `upperK6Printed` `multipleHypergeom` is `3`. -/
theorem thm5_11_printed_6_1_1_generalized :
    (TauCeti.standardCount (YoungDiagram.rectangle 1 6) : ℚ) *
      multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 6 1 1) (lowerK6 6 1) ![1, 1, 1, 1, 1] = 3 := by
  rw [multipleHypergeom_eq_termMultipleHypergeom (K := ℚ) (M := 1) _ _
    (upperK6Printed 6 1 1) (lowerK6 6 1) _ (i₀ := (2 : Fin 3)) (by simp)]
  exact thm5_11_printed_6_1_1_term

/-- Counterexample at `(6, 1, 1)` for the terminating form of printed `upperK6Printed`: `3 ≠ 6`. -/
theorem thm5_11_printed_6_1_1_ne :
    (TauCeti.standardCount (YoungDiagram.rectangle 1 6) : ℚ) *
      termMultipleHypergeom 1 ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 6 1 1) (lowerK6 6 1) ![1, 1, 1, 1, 1] ≠
      (rectBatteryCount 6 1 1 6 : ℚ) := by
  rw [thm5_11_printed_6_1_1_term, thm5_11_exact_6_1_1]; norm_num

/-- Counterexample at `(6, 1, 1)` for the `multipleHypergeom` form of printed `upperK6Printed`. -/
theorem thm5_11_printed_6_1_1_generalized_ne :
    (TauCeti.standardCount (YoungDiagram.rectangle 1 6) : ℚ) *
      multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 6 1 1) (lowerK6 6 1) ![1, 1, 1, 1, 1] ≠
      (rectBatteryCount 6 1 1 6 : ℚ) := by
  rw [thm5_11_printed_6_1_1_generalized, thm5_11_exact_6_1_1]; norm_num

/-- Refutation of the literal printed `k = 6` formula (`upperK6Printed`, with fifth row-2
upper entry `t - 1` instead of `-t - 1`) in `multipleHypergeom` form. -/
theorem not_thm5_11_printed_generalized :
    ¬ ∀ m n a : ℕ, 6 ≤ m → 1 ≤ n → 1 ≤ a →
      (rectBatteryCount m n a 6 : ℚ) =
        (TauCeti.standardCount (YoungDiagram.rectangle n m) : ℚ) *
          multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
            (upperK6Printed m n a) (lowerK6 m n) ![1, 1, 1, 1, 1] :=
  fun h ↦ thm5_11_printed_6_1_1_generalized_ne (h 6 1 1 (by decide) (by decide) (by decide)).symm

/-- At `(11, 7, 1)`, literal printed `upperK6Printed` terminating form evaluates to
`135499168508384890925986669601839642302982350`. -/
theorem thm5_11_printed_11_7_1_term :
    (TauCeti.standardCount (YoungDiagram.rectangle 7 11) : ℚ) *
      termMultipleHypergeom 7 ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 11 7 1) (lowerK6 11 7) ![1, 1, 1, 1, 1] =
      135499168508384890925986669601839642302982350 := by
  rw [standardCount_rectangle_eq 7 11, termMultipleHypergeom_k6_printed_eq 11 7 1]
  exact eq_natCast_of_qMul (target := 135499168508384890925986669601839642302982350) (by decide)

/-- At `(11, 7, 1)`, literal printed `upperK6Printed` `multipleHypergeom` form evaluates to
`135499168508384890925986669601839642302982350`. -/
theorem thm5_11_printed_11_7_1_generalized :
    (TauCeti.standardCount (YoungDiagram.rectangle 7 11) : ℚ) *
      multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 11 7 1) (lowerK6 11 7) ![1, 1, 1, 1, 1] =
      135499168508384890925986669601839642302982350 := by
  rw [multipleHypergeom_eq_termMultipleHypergeom (K := ℚ) (M := 7) _ _
    (upperK6Printed 11 7 1) (lowerK6 11 7) _ (i₀ := (2 : Fin 3)) (by simp)]
  exact thm5_11_printed_11_7_1_term

/-- Counterexample at `(11, 7, 1)` for the terminating form of printed `upperK6Printed`. -/
theorem thm5_11_printed_11_7_1_ne :
    (TauCeti.standardCount (YoungDiagram.rectangle 7 11) : ℚ) *
      termMultipleHypergeom 7 ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 11 7 1) (lowerK6 11 7) ![1, 1, 1, 1, 1] ≠
      (rectBatteryCount 11 7 1 6 : ℚ) := by
  rw [thm5_11_printed_11_7_1_term, example5_12_buchanan_rectBatteryCount]; norm_num

/-- Counterexample at `(11, 7, 1)` for the `multipleHypergeom` form of printed `upperK6Printed`. -/
theorem thm5_11_printed_11_7_1_generalized_ne :
    (TauCeti.standardCount (YoungDiagram.rectangle 7 11) : ℚ) *
      multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
        (upperK6Printed 11 7 1) (lowerK6 11 7) ![1, 1, 1, 1, 1] ≠
      (rectBatteryCount 11 7 1 6 : ℚ) := by
  rw [thm5_11_printed_11_7_1_generalized, example5_12_buchanan_rectBatteryCount]; norm_num

end Papers.arxiv_2206_11901
