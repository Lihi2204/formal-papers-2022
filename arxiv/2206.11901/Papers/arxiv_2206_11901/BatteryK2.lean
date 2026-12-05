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

public import Papers.arxiv_2206_11901.HypergeometricIdentities
public import Papers.arxiv_2206_11901.PivotHookRatio

/-!
# Enumeration of Rectangular Battery Tableaux for `k = 2`

Formalizes Theorems 1.4 and 4.1 (`k = 2`), Remark 4.2, and Sections 4.3–4.5 of Amir Shoan,
*Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`,
`main.tex`), under standard Lean axioms:

1. **Main hypergeometric formula** (Theorems 1.4 and 4.1): `rectBatteryCount_k2_terminating` and
   `rectBatteryCount_k2_generalized` express the number of standard Young tableaux of rectangular
   battery shape `[(m^n), a, 2]` as `f^{(m^n)} * ₃F₂(a, m, -n; 1, -mn; 1)`.
2. **Binomial identity and fixed-`a` cases** (Remark 4.2, Section 4.3 Cases 1–3):
   `choose_add_div_choose_add_sub`, `rectBatteryCount_k2_a1`, `rectBatteryCount_k2_a2`, and
   `rectBatteryCount_k2_a3` derive closed binomial-rational formulas for `a = 1, 2, 3`.
3. **Fixed-`m` and fixed-`n` cases** (Sections 4.4 and 4.5): `rectBatteryCount_k2_m3`,
   `rectBatteryCount_k2_m4`, `rectBatteryCount_k2_n2`, and `rectBatteryCount_k2_n3` evaluate the
   cases `m = 3, 4` and `n = 2, 3`.

## Main declarations

- `rectBatteryCount_k2_terminating`, `rectBatteryCount_k2_generalized`: `₃F₂(a, m, -n; 1, -mn; 1)`
  formula for `rectBatteryCount m n a 2`.
- `choose_add_div_choose_add_sub`: Remark 4.2 binomial ratio identity.
- `rectBatteryCount_k2_a1`, `rectBatteryCount_k2_a2`, `rectBatteryCount_k2_a3`: Section 4.3
  explicit formulas for `a = 1, 2, 3`.
- `rectBatteryCount_k2_m3`, `rectBatteryCount_k2_m4`: Section 4.4 explicit formulas for `m = 3, 4`.
- `rectBatteryCount_k2_n2`, `rectBatteryCount_k2_n3`: Section 4.5 explicit formulas for `n = 2, 3`.

## Source correspondence

- `main.tex:189-194` (Theorem 1.4), `main.tex:1051-1190` (Theorem 4.1):
  `rectBatteryCount_k2_terminating`, `rectBatteryCount_k2_generalized`.
- `main.tex:1292-1310` (Remark 4.2): `choose_add_div_choose_add_sub`.
- `main.tex:1312-1552` (Section 4.3 Cases 1–3): `rectBatteryCount_k2_a1`, `rectBatteryCount_k2_a2`,
  `rectBatteryCount_k2_a3`.
- `main.tex:1554-1858` (Section 4.4 Cases 1–2): `rectBatteryCount_k2_m3`, `rectBatteryCount_k2_m4`.
- `main.tex:1860-1874` (Section 4.5 Cases 1–2): `rectBatteryCount_k2_n2`, `rectBatteryCount_k2_n3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

section Helpers

private lemma natCast_pos_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (n : K) ≠ 0 := by
  exact_mod_cast hn.ne'

private lemma natCast_add_one_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n : K) + 1 ≠ 0 := by
  simpa [Nat.cast_add, Nat.cast_one] using natCast_pos_ne_zero (K := K) (Nat.succ_pos n)

private lemma ascPochhammer_eval_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : (ascPochhammer K k).eval (d : K) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  have h1 : d + j = 0 := Nat.cast_eq_zero.mp (by push_cast; linear_combination hj)
  omega

private lemma two_one_swap_upper {K : Type*} [Field K] (N : ℕ) (a₀ a₁ b z : K) :
    Hypergeometric.terminatingGeneralized N ![a₀, a₁] ![b] z =
      Hypergeometric.terminatingGeneralized N ![a₁, a₀] ![b] z := by
  have hperm : ![a₁, a₀] = ![a₀, a₁] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [hperm, Hypergeometric.terminatingGeneralized_comp_perm_upper]

private lemma three_two_swap_fst_snd {K : Type*} [Field K] (N : ℕ) (a₀ a₁ a₂ b₀ b₁ z : K) :
    Hypergeometric.terminatingGeneralized N ![a₀, a₁, a₂] ![b₀, b₁] z =
      Hypergeometric.terminatingGeneralized N ![a₁, a₀, a₂] ![b₀, b₁] z := by
  have hperm : ![a₁, a₀, a₂] = ![a₀, a₁, a₂] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [hperm, Hypergeometric.terminatingGeneralized_comp_perm_upper]

private lemma three_two_cancel_fst {K : Type*} [Field K] [CharZero K]
    (N d : ℕ) (hd : 1 ≤ d) (b c e z : K) :
    Hypergeometric.terminatingGeneralized N ![(d : K), b, c] ![(d : K), e] z =
      Hypergeometric.terminatingGeneralized N ![b, c] ![e] z := by
  rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_ne := ascPochhammer_eval_natCast_ne_zero (K := K) hd k
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hd_ne]

private lemma three_two_eval_one {K : Type*} [Field K] [CharZero K]
    (A B : K) {D : ℕ} (hD : 1 ≤ D) :
    Hypergeometric.terminatingGeneralized 1
        ![A, B, -((1 : ℕ) : K)] ![(1 : K), -((D : ℕ) : K)] 1 =
      1 + A * B / (D : K) := by
  rw [Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
    Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    Nat.cast_one]
  have hD0 : (D : K) ≠ 0 := natCast_pos_ne_zero hD
  field_simp [hD0]

private lemma three_two_eval_two {K : Type*} [Field K] [CharZero K]
    (A B : K) {D : ℕ} (hD : 2 ≤ D) :
    Hypergeometric.terminatingGeneralized 2
        ![A, B, -((2 : ℕ) : K)] ![(1 : K), -((D : ℕ) : K)] 1 =
      1 + 2 * A * B / (D : K) +
        A * (A + 1) * B * (B + 1) / (2 * (D : K) * ((D : K) - 1)) := by
  rw [Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero,
    Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    ascPochhammer_succ_eval, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  have hD0 : (D : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have hD1 : (D : K) - 1 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < D - 1 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h0
  rw [show -((D : K)) + 1 = -((D : K) - 1) by ring]
  field_simp [hD0, hD1]
  ring

private lemma three_two_eval_three {K : Type*} [Field K] [CharZero K]
    (A B : K) {D : ℕ} (hD : 3 ≤ D) :
    Hypergeometric.terminatingGeneralized 3
        ![A, B, -((3 : ℕ) : K)] ![(1 : K), -((D : ℕ) : K)] 1 =
      1 + 3 * A * B / (D : K) +
        3 * A * (A + 1) * B * (B + 1) / (2 * (D : K) * ((D : K) - 1)) +
        A * (A + 1) * (A + 2) * B * (B + 1) * (B + 2) /
          (6 * (D : K) * ((D : K) - 1) * ((D : K) - 2)) := by
  rw [Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero,
    Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_three,
    Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    ascPochhammer_succ_eval, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  have hf3 : ((3 ! : ℕ) : K) = 6 := by norm_num
  have hD0 : (D : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have hD1 : (D : K) - 1 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < D - 1 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h0
  have hD2 : (D : K) - 2 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < D - 2 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at h0
  rw [hf3, show -((D : K)) + 1 = -((D : K) - 1) by ring,
    show -((D : K)) + 2 = -((D : K) - 2) by ring]
  field_simp [hD0, hD1, hD2]
  ring

private lemma choose_succ_right_div {K : Type*} [Field K] [CharZero K]
    {u r : ℕ} (hru : r ≤ u) :
    (u.choose (r + 1) : K) =
      (u.choose r : K) * ((u : K) - (r : K)) / ((r : K) + 1) := by
  have hcast : (u.choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
      (u.choose r : K) * ((u - r : ℕ) : K) := by
    exact_mod_cast Nat.choose_succ_right_eq u r
  rw [Nat.cast_sub hru, Nat.cast_add, Nat.cast_one] at hcast
  have hr1 : (r : K) + 1 ≠ 0 := natCast_add_one_ne_zero r
  field_simp [hr1]
  exact hcast

private lemma choose_succ_succ_div {K : Type*} [Field K] [CharZero K] (u r : ℕ) :
    ((u + 1).choose (r + 1) : K) =
      (u.choose r : K) * ((u : K) + 1) / ((r : K) + 1) := by
  have hcast : ((u + 1).choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
      (u.choose r : K) * ((u + 1 : ℕ) : K) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq u r).symm.trans (mul_comm (u + 1) (u.choose r))
  simp only [Nat.cast_add, Nat.cast_one] at hcast
  have hr1 : (r : K) + 1 ≠ 0 := natCast_add_one_ne_zero r
  field_simp [hr1]
  exact hcast

private lemma choose_add_one_left_div {K : Type*} [Field K] [CharZero K]
    {u r : ℕ} (hru : r ≤ u) :
    ((u + 1).choose r : K) =
      (u.choose r : K) * ((u : K) + 1) / ((u : K) + 1 - (r : K)) := by
  have hnat : (u + 1).choose r * (u + 1 - r) = u.choose r * (u + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ u + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial hru
    have hfac1 : (u + 1 - r)! = (u + 1 - r) * (u - r)! := by
      rw [show u + 1 - r = (u - r) + 1 by omega, Nat.factorial_succ]
    have hfac2 : (u + 1)! = (u + 1) * u ! := Nat.factorial_succ u
    have hpos : 0 < r ! * (u - r)! := by positivity
    apply Nat.mul_right_cancel hpos
    calc
      (u + 1).choose r * (u + 1 - r) * (r ! * (u - r)!)
        = (u + 1).choose r * r ! * ((u + 1 - r) * (u - r)!) := by ring
      _ = (u + 1)! := by rw [← hfac1]; exact h1
      _ = u.choose r * r ! * (u - r)! * (u + 1) := by rw [h2, hfac2]; ring
      _ = u.choose r * (u + 1) * (r ! * (u - r)!) := by ring
  have hden : (u : K) + 1 - (r : K) ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < u + 1 - r by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h0
  have hcast : ((u + 1).choose r : K) * ((u + 1 - r : ℕ) : K) =
      (u.choose r : K) * ((u + 1 : ℕ) : K) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
  field_simp [hden]
  exact hcast

private lemma choose_ne_zero_of_le {K : Type*} [Field K] [CharZero K] {u r : ℕ} (h : r ≤ u) :
    (u.choose r : K) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos h).ne'

end Helpers

/-! ### 1. Main Hypergeometric Formula for `k = 2` (Theorems 1.4 and 4.1) -/

section MainFormula

/-- **Hypergeometric formula for `[(m^n), a, 2]` (terminating form)**: over any
characteristic-zero field `K`, for `2 ≤ m`, `1 ≤ n`, and `1 ≤ a`, the number of standard Young
tableaux of rectangular battery shape `[(m^n), a, 2]` equals
`f^{(m^n)} * ₃F₂(a, m, -n; 1, -mn; 1)`. -/
theorem rectBatteryCount_k2_terminating {K : Type*} [Field K] [CharZero K]
    {m n a : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        Hypergeometric.terminatingGeneralized n
          ![(a : K), (m : K), -(n : K)] ![(1 : K), -((m * n : ℕ) : K)] 1 := by
  have hp : 1 < m := by omega
  have hf_ne : (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) ≠ 0 := by
    exact_mod_cast TauCeti.standardCount_ne_zero (YoungDiagram.rectangle n m)
  rw [← termMultipleHypergeom_one_row n 3 2
      ![(a : K), (m : K), -(n : K)] ![(1 : K), -((m * n : ℕ) : K)] 1,
    termMultipleHypergeom_eq_sum_subtype, rectBatteryCount_eq_sum_subtype m n a 1 hp hn ha,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hflt : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by
    ext j
    simp
  have hprod := pivot_summand_eq_prod (K := K) hp hn ha c.2
  dsimp only at hprod
  rw [div_eq_iff hf_ne] at hprod
  calc
    (((a + ∑ j : Fin 1, c.1 j - 1).choose (∑ j : Fin 1, c.1 j) *
        TauCeti.standardCount (bulletDiagram c.1 c.2) *
        TauCeti.standardCount (circleDiagram m n c.1 c.2) : ℕ) : K)
      = ((a + ∑ j : Fin 1, c.1 j - 1).choose (∑ j : Fin 1, c.1 j) : K) *
          (TauCeti.standardCount (bulletDiagram c.1 c.2) : K) *
          (TauCeti.standardCount (circleDiagram m n c.1 c.2) : K) := by
          rw [Nat.cast_mul, Nat.cast_mul]
    _ = (∏ i : Fin 1,
          (((ascPochhammer K (c.1 i)).eval
              ((a + ∑ j ∈ Finset.univ.filter (· < i), c.1 j : ℕ) : K) *
            (ascPochhammer K (c.1 i)).eval ((m - i.1 : ℕ) : K) *
            (ascPochhammer K (c.1 i)).eval (-((n + i.1 : ℕ) : K)) *
            ∏ j ∈ Finset.univ.filter (· < i),
              ((ascPochhammer K (c.1 i)).eval
                (-(c.1 j : K) - ((i.1 - j.1 - 1 : ℕ) : K))) ^ 2) /
          (((c.1 i)! : K) ^ 2 *
            (ascPochhammer K (c.1 i)).eval
              (-((m * n - ∑ j ∈ Finset.univ.filter (· < i), c.1 j : ℕ) : K)) *
            ∏ j ∈ Finset.univ.filter (· < i),
              ((ascPochhammer K (c.1 i)).eval
                (-(c.1 j : K) - ((i.1 - j.1 : ℕ) : K))) ^ 2))) *
          (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) := hprod
    _ = (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
          ∏ i : Fin 1,
            Hypergeometric.generalizedCoeff
              (singleRowParams ![(a : K), (m : K), -(n : K)] i fun j ↦
                c.1 ⟨j.1, lt_trans j.2 i.2⟩)
              (singleRowParams ![(1 : K), -((m * n : ℕ) : K)] i fun j ↦
                c.1 ⟨j.1, lt_trans j.2 i.2⟩)
              (![(1 : K)] i) (c.1 i) := by
        rw [mul_comm, Fin.prod_univ_one, Fin.prod_univ_one, hflt, Finset.sum_empty,
          Finset.prod_empty, Finset.prod_empty]
        simp only [Fin.val_zero, add_zero, Nat.sub_zero, mul_one, singleRowParams_zero,
          Matrix.cons_val_fin_one, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
        ring

/-- **Hypergeometric formula for `[(m^n), a, 2]` (infinite-series form)**: over any topological
characteristic-zero field `K`, for `2 ≤ m`, `1 ≤ n`, and `1 ≤ a`,
`rectBatteryCount m n a 2 = f^{(m^n)} * ₃F₂(a, m, -n; 1, -mn; 1)`. -/
theorem rectBatteryCount_k2_generalized {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {m n a : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        Hypergeometric.generalized
          ![(a : K), (m : K), -(n : K)] ![(1 : K), -((m * n : ℕ) : K)] 1 := by
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 2) rfl]
  exact rectBatteryCount_k2_terminating hm hn ha

end MainFormula

/-! ### 2. Remark 4.2 and Section 4.3 Cases 1–3 (`a = 1, 2, 3`) -/

section FixedA

/-- Binomial-coefficient ratio identity: for `a ≤ c`,
`binom(c + b, b) / binom(c + b - a, b) = binom(c + b, a) / binom(c, a)` over any
characteristic-zero field `K`. -/
theorem choose_add_div_choose_add_sub {K : Type*} [Field K] [CharZero K]
    {a b c : ℕ} (hac : a ≤ c) :
    ((c + b).choose b : K) / ((c + b - a).choose b : K) =
      ((c + b).choose a : K) / (c.choose a : K) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show b ≤ c + b by omega)
  rw [Nat.add_sub_cancel] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hac
  have h3 := Nat.choose_mul_factorial_mul_factorial (show a ≤ c + b by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show b ≤ c + b - a by omega)
  rw [show c + b - a - b = c - a by omega] at h4
  have hpos : 0 < a ! * b ! * (c - a)! * (c + b - a)! := by positivity
  have h12 : (c + b).choose b * c.choose a * (a ! * b ! * (c - a)! * (c + b - a)!) =
      (c + b)! * (c + b - a)! := by
    calc
      (c + b).choose b * c.choose a * (a ! * b ! * (c - a)! * (c + b - a)!)
        = ((c + b).choose b * b !) * (c.choose a * a ! * (c - a)!) * (c + b - a)! := by ring
      _ = ((c + b).choose b * b ! * c !) * (c + b - a)! := by rw [h2]
      _ = (c + b)! * (c + b - a)! := by rw [h1]
  have h34 : (c + b).choose a * (c + b - a).choose b * (a ! * b ! * (c - a)! * (c + b - a)!) =
      (c + b)! * (c + b - a)! := by
    calc
      (c + b).choose a * (c + b - a).choose b * (a ! * b ! * (c - a)! * (c + b - a)!)
        = ((c + b).choose a * a ! * (c + b - a)!) *
            ((c + b - a).choose b * b ! * (c - a)!) := by ring
      _ = (c + b)! * (c + b - a)! := by rw [h3, h4]
  have hnat : (c + b).choose b * c.choose a = (c + b).choose a * (c + b - a).choose b :=
    Nat.mul_right_cancel hpos (h12.trans h34.symm)
  have hd1 : ((c + b - a).choose b : K) ≠ 0 := choose_ne_zero_of_le (by omega)
  have hd2 : (c.choose a : K) ≠ 0 := choose_ne_zero_of_le hac
  have hcast : ((c + b).choose b : K) * (c.choose a : K) =
      ((c + b).choose a : K) * ((c + b - a).choose b : K) := by exact_mod_cast hnat
  field_simp [hd1, hd2]
  linear_combination hcast

private lemma two_one_nat_neg_natCast_one {K : Type*} [Field K] [CharZero K]
    (M B C : ℕ) (hB : 1 ≤ B) (hMC : M ≤ C) :
    Hypergeometric.terminatingGeneralized M ![(B : K), -(M : K)] ![-(C : K)] 1 =
      ((C + B).choose B : K) / ((C + B - M).choose B : K) := by
  rw [two_one_swap_upper, terminating_two_one_neg_natCast_one M B C hB hMC,
    choose_add_div_choose_add_sub hMC]

/-- **Closed formula for `[(m^n), 1, 2]`**: for `2 ≤ m` and `1 ≤ n`,
`rectBatteryCount m n 1 2 = f^{(m^n)} * binom(mn + m, m) / binom(mn + m - n, m)`. -/
theorem rectBatteryCount_k2_a1 {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (rectBatteryCount m n 1 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        (((m * n + m).choose m : K) / ((m * n + m - n).choose m : K)) := by
  have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : ![(1 : K), -((m * n : ℕ) : K)] = ![((1 : ℕ) : K), -((m * n : ℕ) : K)] := by simp
  rw [rectBatteryCount_k2_terminating hm hn (le_refl 1), hl,
    three_two_cancel_fst n 1 (le_refl 1) (m : K) (-(n : K)) (-((m * n : ℕ) : K)) 1,
    two_one_nat_neg_natCast_one n m (m * n) (by omega) hnm]

/-- **Closed formula for `[(m^n), 2, 2]`**: for `2 ≤ m` and `1 ≤ n`,
`rectBatteryCount m n 2 2 = f^{(m^n)} * (binom(mn + m, m) / binom(mn + m - n + 1, m + 1)) *`
`((2mn + m - n + 1) / (m + 1))`. -/
theorem rectBatteryCount_k2_a2 {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (rectBatteryCount m n 2 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        (((m * n + m).choose m : K) / ((m * n + m - n + 1).choose (m + 1) : K) *
          ((2 * (m : K) * (n : K) + (m : K) - (n : K) + 1) / ((m : K) + 1))) := by
  have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  rw [rectBatteryCount_k2_terminating hm hn (by omega)]
  congr 1
  have hl : ![(1 : K), -((m * n : ℕ) : K)] = ![((1 : ℕ) : K), -((m * n : ℕ) : K)] := by simp
  rw [hl, three_two_iter_one 2 (m : K) n 1 (m * n) hn (le_refl 1) hnm]
  have h12 : ((1 : ℕ) : K) + 1 = ((2 : ℕ) : K) := by norm_num
  rw [h12,
    three_two_cancel_fst (n - 1) 2 (by omega) ((m : K) + 1) (-((n - 1 : ℕ) : K))
      (-((m * n - 1 : ℕ) : K)) 1,
    three_two_cancel_fst n 2 (by omega) ((m : K) + 1) (-(n : K)) (-((m * n : ℕ) : K)) 1,
    show (m : K) + 1 = ((m + 1 : ℕ) : K) by rw [Nat.cast_add, Nat.cast_one],
    two_one_nat_neg_natCast_one (n - 1) (m + 1) (m * n - 1) (by omega) (by omega),
    two_one_nat_neg_natCast_one n (m + 1) (m * n) (by omega) hnm]
  rw [show m * n - 1 + (m + 1) = m * n + m by omega,
    show m * n + m - (n - 1) = m * n + m - n + 1 by omega,
    show m * n + (m + 1) = m * n + m + 1 by omega,
    show m * n + m + 1 - n = m * n + m - n + 1 by omega]
  have hs1 := choose_succ_right_div (K := K) (show m ≤ m * n + m by omega)
  simp only [Nat.cast_add, Nat.cast_mul] at hs1
  have hs2 := choose_succ_succ_div (K := K) (m * n + m) m
  simp only [Nat.cast_add, Nat.cast_mul] at hs2
  simp only [hs1, hs2, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hm1_ne : (m : K) + 1 ≠ 0 := natCast_add_one_ne_zero m
  have hm_ne : (m : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have hn_ne : (n : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have hch_ne : ((m * n + m - n + 1).choose (m + 1) : K) ≠ 0 := choose_ne_zero_of_le (by omega)
  field_simp [hm1_ne, hm_ne, hn_ne, hch_ne]
  ring

/-- **Closed formula for `[(m^n), 3, 2]`**: for `2 ≤ m` and `1 ≤ n`, evaluates
`rectBatteryCount m n 3 2` in closed binomial-rational form. -/
theorem rectBatteryCount_k2_a3 {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (rectBatteryCount m n 3 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        (((m * n + m).choose m : K) / ((m * n - n + m + 2).choose (m + 2) : K) *
          (((m : K) ^ 2 * (7 * (n : K) ^ 2 + 7 * (n : K) + 2) +
              (m : K) * (-7 * (n : K) ^ 2 + 9 * (n : K) + 6) +
              2 * ((n : K) ^ 2 - 3 * (n : K) + 2)) /
            (2 * ((m : K) + 2) * ((m : K) + 1)))) := by
  rw [rectBatteryCount_k2_terminating hm hn (by omega)]
  congr 1
  have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hden_ch : ((m * n - n + m + 2).choose (m + 2) : K) ≠ 0 := choose_ne_zero_of_le (by omega)
  have hm1_ne : (m : K) + 1 ≠ 0 := natCast_add_one_ne_zero m
  have hm2_ne : (m : K) + 2 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      natCast_pos_ne_zero (K := K) (show 0 < m + 2 by omega)
  have hm11 : (m : K) + 1 + 1 = (m : K) + 2 := by ring
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.mul_one, three_two_eval_one ((3 : ℕ) : K) (m : K) (by omega),
      show m - 1 + m + 2 = m + m + 1 by omega]
    have hch1 := choose_succ_succ_div (K := K) (m + m) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, hm11] at hch1
    rw [show (m : K) + (m : K) + 1 = 2 * (m : K) + 1 by ring] at hch1
    have hch2 := choose_succ_right_div (K := K) (show m ≤ m + m by omega)
    simp only [Nat.cast_add] at hch2
    rw [show (m : K) + (m : K) - (m : K) = (m : K) by ring] at hch2
    simp only [hch1, hch2, Nat.cast_one, Nat.cast_ofNat]
    have hm_ne : (m : K) ≠ 0 := natCast_pos_ne_zero (by omega)
    have h2m1 : 2 * (m : K) + 1 ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
    have h2m1' : (m : K) * 2 + 1 ≠ 0 := by exact_mod_cast (show m * 2 + 1 ≠ 0 by omega)
    have hm_ch : ((m + m).choose m : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    field_simp [hm_ne, hm1_ne, hm2_ne, h2m1, h2m1', hm_ch]
    ring
  · have hl : ![(1 : K), -((m * n : ℕ) : K)] = ![((1 : ℕ) : K), -((m * n : ℕ) : K)] := by simp
    rw [hl, three_two_iter_two 3 (m : K) n 1 (m * n) hn2 (le_refl 1) hnm]
    have h12 : ((1 : ℕ) : K) + 2 = ((3 : ℕ) : K) := by norm_num
    rw [h12,
      three_two_cancel_fst (n - 2) 3 (by omega) ((m : K) + 2) (-((n - 2 : ℕ) : K))
        (-((m * n - 2 : ℕ) : K)) 1,
      three_two_cancel_fst (n - 1) 3 (by omega) ((m : K) + 2) (-((n - 1 : ℕ) : K))
        (-((m * n - 1 : ℕ) : K)) 1,
      three_two_cancel_fst n 3 (by omega) ((m : K) + 2) (-(n : K)) (-((m * n : ℕ) : K)) 1,
      show (m : K) + 2 = ((m + 2 : ℕ) : K) by rw [Nat.cast_add, Nat.cast_ofNat],
      two_one_nat_neg_natCast_one (n - 2) (m + 2) (m * n - 2) (by omega) (by omega),
      two_one_nat_neg_natCast_one (n - 1) (m + 2) (m * n - 1) (by omega) (by omega),
      two_one_nat_neg_natCast_one n (m + 2) (m * n) (by omega) hnm]
    rw [show m * n - 2 + (m + 2) = m * n + m by omega,
      show m * n + m - (n - 2) = m * n - n + m + 2 by omega,
      show m * n - 1 + (m + 2) = m * n + m + 1 by omega,
      show m * n + m + 1 - (n - 1) = m * n - n + m + 2 by omega,
      show m * n + (m + 2) = m * n + m + 2 by omega,
      show m * n + m + 2 - n = m * n - n + m + 2 by omega]
    have h0 := choose_succ_right_div (K := K) (show m ≤ m * n + m by omega)
    simp only [Nat.cast_add, Nat.cast_mul] at h0
    have h1 := choose_succ_right_div (K := K) (show m + 1 ≤ m * n + m by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, h0, hm11] at h1
    have h2 := choose_succ_succ_div (K := K) (m * n + m) (m + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, h0, hm11] at h2
    have h3b := choose_succ_succ_div (K := K) (m * n + m) m
    simp only [Nat.cast_add, Nat.cast_mul] at h3b
    have h3a := choose_succ_succ_div (K := K) (m * n + m + 1) (m + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, h3b, hm11] at h3a
    simp only [h1, h2, h3a, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have hm_ne : (m : K) ≠ 0 := natCast_pos_ne_zero (by omega)
    have hn_ne : (n : K) ≠ 0 := natCast_pos_ne_zero (by omega)
    have hmn1_ne : (n : K) * (m : K) - 1 ≠ 0 := by
      have h4 : 4 ≤ n * m := by rw [Nat.mul_comm]; exact Nat.mul_le_mul hm hn2
      have h0 := natCast_pos_ne_zero (K := K) (show 0 < n * m - 1 by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at h0
    field_simp [hm1_ne, hm2_ne, hm_ne, hn_ne, hmn1_ne, hden_ch]
    ring

end FixedA

/-! ### 3. Section 4.4 Cases 1–2 (`m = 3, 4`) -/

section FixedM

/-- **Closed formula for `[(3^n), a, 2]`**: for `1 ≤ n` and `1 ≤ a`,
`rectBatteryCount 3 n a 2 = f^{(3^n)} * (binom(3n + a, a) / binom(2n + a + 2, a + 1)) *`
`((n + 1)(an + 2a + 8n + 4) / (2(2n + 1)))`. -/
theorem rectBatteryCount_k2_m3 {K : Type*} [Field K] [CharZero K]
    {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount 3 n a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n 3) : K) *
        (((3 * n + a).choose a : K) / ((2 * n + a + 2).choose (a + 1) : K) *
          (((n : K) + 1) * ((a : K) * (n : K) + 2 * (a : K) + 8 * (n : K) + 4) /
            (2 * (2 * (n : K) + 1)))) := by
  rw [rectBatteryCount_k2_terminating (by omega) hn ha, three_two_swap_fst_snd]
  congr 1
  have h2n1_ne : 2 * (n : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      natCast_pos_ne_zero (K := K) (show 0 < 2 * n + 1 by omega)
  have ha1_ne : (a : K) + 1 ≠ 0 := natCast_add_one_ne_zero a
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.mul_one, three_two_eval_one ((3 : ℕ) : K) (a : K) (by omega),
      show 2 * 1 + a + 2 = 3 + a + 1 by omega, choose_succ_succ_div (3 + a) a,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have h3a_ne : ((3 + a).choose a : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    have ha4_ne : 4 + (a : K) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using
        natCast_pos_ne_zero (K := K) (show 0 < 4 + a by omega)
    rw [show 3 + (a : K) + 1 = 4 + (a : K) by ring]
    field_simp [ha1_ne, h3a_ne, ha4_ne, h2n1_ne]
    ring
  · have h3n : n ≤ 3 * n := by omega
    have hl : ![(1 : K), -((3 * n : ℕ) : K)] = ![((1 : ℕ) : K), -((3 * n : ℕ) : K)] := by simp
    rw [hl, three_two_iter_two 3 (a : K) n 1 (3 * n) hn2 (le_refl 1) h3n]
    have h12 : ((1 : ℕ) : K) + 2 = ((3 : ℕ) : K) := by norm_num
    rw [h12,
      three_two_cancel_fst (n - 2) 3 (by omega) ((a : K) + 2) (-((n - 2 : ℕ) : K))
        (-((3 * n - 2 : ℕ) : K)) 1,
      three_two_cancel_fst (n - 1) 3 (by omega) ((a : K) + 2) (-((n - 1 : ℕ) : K))
        (-((3 * n - 1 : ℕ) : K)) 1,
      three_two_cancel_fst n 3 (by omega) ((a : K) + 2) (-(n : K)) (-((3 * n : ℕ) : K)) 1,
      show (a : K) + 2 = ((a + 2 : ℕ) : K) by rw [Nat.cast_add, Nat.cast_ofNat],
      two_one_nat_neg_natCast_one (n - 2) (a + 2) (3 * n - 2) (by omega) (by omega),
      two_one_nat_neg_natCast_one (n - 1) (a + 2) (3 * n - 1) (by omega) (by omega),
      two_one_nat_neg_natCast_one n (a + 2) (3 * n) (by omega) h3n]
    rw [show 3 * n - 2 + (a + 2) = 3 * n + a by omega,
      show 3 * n + a - (n - 2) = 2 * n + a + 2 by omega,
      show 3 * n - 1 + (a + 2) = 3 * n + a + 1 by omega,
      show 3 * n + a + 1 - (n - 1) = 2 * n + a + 2 by omega,
      show 3 * n + (a + 2) = 3 * n + a + 2 by omega,
      show 3 * n + a + 2 - n = 2 * n + a + 2 by omega]
    have ha11 : (a : K) + 1 + 1 = (a : K) + 2 := by ring
    have hden_rel := choose_succ_right_div (K := K) (show a + 1 ≤ 2 * n + a + 2 by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ha11] at hden_rel
    rw [show 2 * (n : K) + (a : K) + 2 - ((a : K) + 1) = 2 * (n : K) + 1 by ring] at hden_rel
    have h0 := choose_succ_right_div (K := K) (show a ≤ 3 * n + a by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h0
    have h1 := choose_succ_right_div (K := K) (show a + 1 ≤ 3 * n + a by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h0, ha11] at h1
    have h2 := choose_succ_succ_div (K := K) (3 * n + a) (a + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h0, ha11] at h2
    have h3b := choose_succ_succ_div (K := K) (3 * n + a) a
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h3b
    have h3a := choose_succ_succ_div (K := K) (3 * n + a + 1) (a + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h3b, ha11] at h3a
    simp only [hden_rel, h1, h2, h3a, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have ha2_ne : (a : K) + 2 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using
        natCast_pos_ne_zero (K := K) (show 0 < a + 2 by omega)
    have hn_ne : (n : K) ≠ 0 := natCast_pos_ne_zero (by omega)
    have h2n1' : (n : K) * 2 + 1 ≠ 0 := fun h ↦ h2n1_ne (by linear_combination h)
    have h3n1_ne : (n : K) * 3 - 1 ≠ 0 := by
      have h0 := natCast_pos_ne_zero (K := K) (show 0 < n * 3 - 1 by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h0
    have hch_ne : ((2 * n + a + 2).choose (a + 1) : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    field_simp [ha1_ne, ha2_ne, hn_ne, h2n1', h3n1_ne, hch_ne]
    ring

/-- **Closed formula for `[(4^n), a, 2]`**: for `1 ≤ n` and `1 ≤ a`, evaluates
`rectBatteryCount 4 n a 2` in closed binomial-rational form. -/
theorem rectBatteryCount_k2_m4 {K : Type*} [Field K] [CharZero K]
    {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount 4 n a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n 4) : K) *
        (((4 * n + a).choose a : K) / ((3 * n + a + 3).choose (a + 1) : K) *
          (((n : K) + 1) *
              ((a : K) ^ 2 * ((n : K) + 2) * ((n : K) + 3) +
                (a : K) * ((n : K) + 2) * (29 * (n : K) + 15) +
                18 * (3 * (n : K) + 1) * (3 * (n : K) + 2)) /
            (6 * (3 * (n : K) + 1) * (3 * (n : K) + 2)))) := by
  rw [rectBatteryCount_k2_terminating (by omega) hn ha, three_two_swap_fst_snd]
  congr 1
  have h3n1_ne : 3 * (n : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      natCast_pos_ne_zero (K := K) (show 0 < 3 * n + 1 by omega)
  have h3n2_ne : 3 * (n : K) + 2 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      natCast_pos_ne_zero (K := K) (show 0 < 3 * n + 2 by omega)
  have ha1_ne : (a : K) + 1 ≠ 0 := natCast_add_one_ne_zero a
  have hsplit : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  rcases hsplit with rfl | rfl | hn3
  · rw [Nat.mul_one, three_two_eval_one ((4 : ℕ) : K) (a : K) (by omega),
      show 3 * 1 + a + 3 = 5 + a + 1 by omega]
    have hch1 := choose_succ_succ_div (K := K) (5 + a) a
    have hch2 := choose_add_one_left_div (K := K) (show a ≤ 4 + a by omega)
    rw [show 4 + a + 1 = 5 + a by omega] at hch2
    simp only [Nat.cast_add, Nat.cast_ofNat] at hch1 hch2
    rw [show 4 + (a : K) + 1 - (a : K) = 5 by ring] at hch2
    simp only [hch1, hch2, Nat.cast_one, Nat.cast_ofNat]
    have h4a_ne : ((4 + a).choose a : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    have ha5_ne : 4 + (a : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        natCast_pos_ne_zero (K := K) (show 0 < 4 + a + 1 by omega)
    have ha6_ne : 5 + (a : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        natCast_pos_ne_zero (K := K) (show 0 < 5 + a + 1 by omega)
    field_simp [ha1_ne, h3n1_ne, h3n2_ne, h4a_ne, ha5_ne, ha6_ne]
    ring
  · rw [show 4 * 2 = 8 by norm_num, three_two_eval_two ((4 : ℕ) : K) (a : K) (by omega),
      show 3 * 2 + a + 3 = 8 + a + 1 by omega]
    have hch := choose_succ_succ_div (K := K) (8 + a) a
    rw [Nat.cast_add, Nat.cast_ofNat] at hch
    rw [hch, Nat.cast_ofNat]
    have h8a_ne : ((8 + a).choose a : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    have ha9_ne : 8 + (a : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        natCast_pos_ne_zero (K := K) (show 0 < 8 + a + 1 by omega)
    field_simp [ha1_ne, h3n1_ne, h3n2_ne, h8a_ne, ha9_ne]
    ring
  · have h4n : n ≤ 4 * n := by omega
    have hl : ![(1 : K), -((4 * n : ℕ) : K)] = ![((1 : ℕ) : K), -((4 * n : ℕ) : K)] := by simp
    rw [hl, three_two_iter_three 4 (a : K) n 1 (4 * n) hn3 (le_refl 1) h4n]
    have h13 : ((1 : ℕ) : K) + 3 = ((4 : ℕ) : K) := by norm_num
    rw [h13,
      three_two_cancel_fst (n - 3) 4 (by omega) ((a : K) + 3) (-((n - 3 : ℕ) : K))
        (-((4 * n - 3 : ℕ) : K)) 1,
      three_two_cancel_fst (n - 2) 4 (by omega) ((a : K) + 3) (-((n - 2 : ℕ) : K))
        (-((4 * n - 2 : ℕ) : K)) 1,
      three_two_cancel_fst (n - 1) 4 (by omega) ((a : K) + 3) (-((n - 1 : ℕ) : K))
        (-((4 * n - 1 : ℕ) : K)) 1,
      three_two_cancel_fst n 4 (by omega) ((a : K) + 3) (-(n : K)) (-((4 * n : ℕ) : K)) 1,
      show (a : K) + 3 = ((a + 3 : ℕ) : K) by rw [Nat.cast_add, Nat.cast_ofNat],
      two_one_nat_neg_natCast_one (n - 3) (a + 3) (4 * n - 3) (by omega) (by omega),
      two_one_nat_neg_natCast_one (n - 2) (a + 3) (4 * n - 2) (by omega) (by omega),
      two_one_nat_neg_natCast_one (n - 1) (a + 3) (4 * n - 1) (by omega) (by omega),
      two_one_nat_neg_natCast_one n (a + 3) (4 * n) (by omega) h4n]
    rw [show 4 * n - 3 + (a + 3) = 4 * n + a by omega,
      show 4 * n + a - (n - 3) = 3 * n + a + 3 by omega,
      show 4 * n - 2 + (a + 3) = 4 * n + a + 1 by omega,
      show 4 * n + a + 1 - (n - 2) = 3 * n + a + 3 by omega,
      show 4 * n - 1 + (a + 3) = 4 * n + a + 2 by omega,
      show 4 * n + a + 2 - (n - 1) = 3 * n + a + 3 by omega,
      show 4 * n + (a + 3) = 4 * n + a + 3 by omega,
      show 4 * n + a + 3 - n = 3 * n + a + 3 by omega]
    have ha11 : (a : K) + 1 + 1 = (a : K) + 2 := by ring
    have ha12 : (a : K) + 2 + 1 = (a : K) + 3 := by ring
    have hd1 := choose_succ_right_div (K := K) (show a + 1 ≤ 3 * n + a + 3 by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ha11] at hd1
    rw [show 3 * (n : K) + (a : K) + 3 - ((a : K) + 1) = 3 * (n : K) + 2 by ring] at hd1
    have hd2 := choose_succ_right_div (K := K) (show a + 2 ≤ 3 * n + a + 3 by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd1, ha12] at hd2
    rw [show 3 * (n : K) + (a : K) + 3 - ((a : K) + 2) = 3 * (n : K) + 1 by ring] at hd2
    have h0 := choose_succ_right_div (K := K) (show a ≤ 4 * n + a by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h0
    have h1 := choose_succ_right_div (K := K) (show a + 1 ≤ 4 * n + a by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h0, ha11] at h1
    have h2 := choose_succ_right_div (K := K) (show a + 2 ≤ 4 * n + a by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h1, ha12] at h2
    have h3a := choose_succ_succ_div (K := K) (4 * n + a) (a + 2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h1, ha12] at h3a
    have h3b' := choose_succ_succ_div (K := K) (4 * n + a) (a + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h0, ha11] at h3b'
    have h3b := choose_succ_succ_div (K := K) (4 * n + a + 1) (a + 2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h3b', ha12] at h3b
    have h3c'' := choose_succ_succ_div (K := K) (4 * n + a) a
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h3c''
    have h3c' := choose_succ_succ_div (K := K) (4 * n + a + 1) (a + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, h3c'', ha11] at h3c'
    have h3c := choose_succ_succ_div (K := K) (4 * n + a + 2) (a + 2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3c', ha12] at h3c
    simp only [hd2, h2, h3a, h3b, h3c, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have ha2_ne : (a : K) + 2 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using
        natCast_pos_ne_zero (K := K) (show 0 < a + 2 by omega)
    have ha3_ne : (a : K) + 3 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using
        natCast_pos_ne_zero (K := K) (show 0 < a + 3 by omega)
    have hn_ne : (n : K) ≠ 0 := natCast_pos_ne_zero (by omega)
    have h4n1_ne : (n : K) * 4 - 1 ≠ 0 := by
      have h0 := natCast_pos_ne_zero (K := K) (show 0 < n * 4 - 1 by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h0
    have h4n2_ne : (n : K) * 4 - 2 ≠ 0 := by
      have h0 := natCast_pos_ne_zero (K := K) (show 0 < n * 4 - 2 by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h0
    have h3n1' : (n : K) * 3 + 1 ≠ 0 := fun h ↦ h3n1_ne (by linear_combination h)
    have h3n2' : (n : K) * 3 + 2 ≠ 0 := fun h ↦ h3n2_ne (by linear_combination h)
    have hch_ne : ((3 * n + a + 3).choose (a + 1) : K) ≠ 0 := choose_ne_zero_of_le (by omega)
    field_simp [ha1_ne, ha2_ne, ha3_ne, hn_ne, h4n1_ne, h4n2_ne, h3n1', h3n2', hch_ne]
    ring

end FixedM

/-! ### 4. Section 4.5 Cases 1–2 (`n = 2, 3`) -/

section FixedN

/-- **Closed formula for `[(m^2), a, 2]`**: for `2 ≤ m` and `1 ≤ a`,
`rectBatteryCount m 2 a 2 = f^{(m^2)} * ((a + 1)(a(m + 1) + 4(2m - 1)) / (4(2m - 1)))`. -/
theorem rectBatteryCount_k2_n2 {K : Type*} [Field K] [CharZero K]
    {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 2 a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 2 m) : K) *
        (((a : K) + 1) * ((a : K) * ((m : K) + 1) + 4 * (2 * (m : K) - 1)) /
          (4 * (2 * (m : K) - 1))) := by
  rw [rectBatteryCount_k2_terminating hm (by omega) ha]
  congr 1
  have h2m : 2 ≤ m * 2 := by omega
  rw [three_two_eval_two (a : K) (m : K) h2m, Nat.cast_mul, Nat.cast_ofNat]
  have hm_ne : (m : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have h2m1_ne : 2 * (m : K) - 1 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < m * 2 - 1 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_comm] at h0
  rw [show (m : K) * 2 - 1 = 2 * (m : K) - 1 by ring]
  field_simp [hm_ne, h2m1_ne]
  ring

/-- **Closed formula for `[(m^3), a, 2]`**: for `2 ≤ m` and `1 ≤ a`,
`rectBatteryCount m 3 a 2 = f^{(m^3)} * ((a + 1)(a^2(m + 1)(m + 2) + a(29m - 14)(m + 1) +`
`18(3m - 1)(3m - 2)) / (18(3m - 1)(3m - 2)))`. -/
theorem rectBatteryCount_k2_n3 {K : Type*} [Field K] [CharZero K]
    {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 3 a 2 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 3 m) : K) *
        (((a : K) + 1) *
            ((a : K) ^ 2 * ((m : K) + 1) * ((m : K) + 2) +
              (a : K) * (29 * (m : K) - 14) * ((m : K) + 1) +
              18 * (3 * (m : K) - 1) * (3 * (m : K) - 2)) /
          (18 * (3 * (m : K) - 1) * (3 * (m : K) - 2))) := by
  rw [rectBatteryCount_k2_terminating hm (by omega) ha]
  congr 1
  have h3m : 3 ≤ m * 3 := by omega
  rw [three_two_eval_three (a : K) (m : K) h3m, Nat.cast_mul, Nat.cast_ofNat]
  have hm_ne : (m : K) ≠ 0 := natCast_pos_ne_zero (by omega)
  have h3m1_ne : 3 * (m : K) - 1 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < m * 3 - 1 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_comm] at h0
  have h3m2_ne : 3 * (m : K) - 2 ≠ 0 := by
    have h0 := natCast_pos_ne_zero (K := K) (show 0 < m * 3 - 2 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm] at h0
  rw [show (m : K) * 3 - 1 = 3 * (m : K) - 1 by ring,
    show (m : K) * 3 - 2 = 3 * (m : K) - 2 by ring]
  field_simp [hm_ne, h3m1_ne, h3m2_ne]
  ring

end FixedN

end Papers.arxiv_2206_11901
