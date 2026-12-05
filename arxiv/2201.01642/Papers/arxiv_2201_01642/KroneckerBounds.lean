module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.ModularPolynomials

/-!
# Degree/Norm Bounds and Bivariate Kronecker Identity Principle for `Poly1` and `Poly2`

This module establishes $\ell^1$-norm and $v$-degree bounds for `Poly1`, `Poly2`, and
`dissectPoly2`, together with the univariate and bivariate Kronecker identity principles
(`Poly1.eval_eq_zero_of_eval_pos`, `Poly2.eval_eq_zero_of_kronecker`) lifting a single integer
evaluation at $(B^D, B)$ to every commutative ring `R`.

## Main declarations

* `intPow`, `intPow_eq_pow`: bounded-depth binary squaring on `ℤ`.
* `poly1Norm1`, `poly2VLen`, `poly2Norm1`: $\ell^1$-norm and row-length bounds for `Poly1` and
  `Poly2`.
* `Poly1.eval_eq_zero_of_eval_pos`, `Poly2.eval_eq_zero_of_kronecker`: univariate and bivariate
  Kronecker identity lemmas.

## Source correspondence

Supports Section 2 (`\eqref{Mod-eq-CH}`, `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`, and
`\eqref{BB-gf-1}`–`\eqref{BB-gf-2}`) of Dazhao Tang, *A conjecture of Baruah and Begum on the
smallest parts function of restricted overpartitions*, `arXiv:2201.01642v1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

section KroneckerBounds

/-- Unary fallback for `intPowAux`. -/
def intPowUnary (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => x * intPowUnary x n

/-- Binary squaring on `ℤ` with structural fuel `fuel` (avoids `exponentiation.threshold` on high
exponents during kernel `decide`). -/
def intPowAux (fuel : ℕ) (x : ℤ) (n : ℕ) : ℤ :=
  match fuel with
  | 0 => intPowUnary x n
  | fuel + 1 =>
    if n == 0 then 1
    else if n == 1 then x
    else
      let h := intPowAux fuel x (n / 2)
      let sq := h * h
      if n % 2 == 0 then sq else x * sq
termination_by structural fuel

/-- Fast integer power `x ^ n` using `12` levels of binary squaring. -/
def intPow (x : ℤ) (n : ℕ) : ℤ :=
  intPowAux 12 x n

private lemma intPowUnary_eq_pow (x : ℤ) (n : ℕ) : intPowUnary x n = x ^ n := by
  induction n with
  | zero => simp [intPowUnary]
  | succ n ih => rw [intPowUnary, ih, pow_succ']

theorem intPowAux_eq_pow (fuel : ℕ) (x : ℤ) (n : ℕ) : intPowAux fuel x n = x ^ n := by
  induction fuel generalizing n with
  | zero => exact intPowUnary_eq_pow x n
  | succ fuel ih =>
    dsimp only [intPowAux]
    by_cases hn0 : (n == 0) = true
    · rw [ite_eq_left hn0]; simp [beq_iff_eq.mp hn0]
    · rw [ite_eq_right hn0]
      by_cases hn1 : (n == 1) = true
      · rw [ite_eq_left hn1]; simp [beq_iff_eq.mp hn1]
      · rw [ite_eq_right hn1, ih (n / 2), ← pow_add]
        by_cases hmod : (n % 2 == 0) = true
        · rw [ite_eq_left hmod]
          have hm : n % 2 = 0 := beq_iff_eq.mp hmod
          congr 1; omega
        · rw [ite_eq_right hmod, ← pow_succ']
          have hm : n % 2 = 1 := by
            have hne : n % 2 ≠ 0 := fun h ↦ hmod (beq_iff_eq.mpr h)
            omega
          congr 1; omega

@[simp] theorem intPow_eq_pow (x : ℤ) (n : ℕ) : intPow x n = x ^ n :=
  intPowAux_eq_pow 12 x n

/-- $\ell^1$-norm $\sum |a_i|$ of a univariate coefficient list `Poly1`. -/
def poly1Norm1 : Poly1 → ℕ
  | [] => 0
  | a :: as => a.natAbs + poly1Norm1 as

@[simp] theorem poly1Norm1_nil : poly1Norm1 [] = 0 := rfl

@[simp] theorem poly1Norm1_cons (a : ℤ) (as : Poly1) :
    poly1Norm1 (a :: as) = a.natAbs + poly1Norm1 as := rfl

/-- Maximum row length ($v$-length bound) of a bivariate `Poly2`. -/
def poly2VLen : Poly2 → ℕ
  | [] => 0
  | p :: ps => max p.length (poly2VLen ps)

@[simp] theorem poly2VLen_nil : poly2VLen [] = 0 := rfl

@[simp] theorem poly2VLen_cons (p : Poly1) (ps : Poly2) :
    poly2VLen (p :: ps) = max p.length (poly2VLen ps) := rfl

/-- $\ell^1$-norm $\sum_{i,j} |c_{i,j}|$ of a bivariate `Poly2`. -/
def poly2Norm1 : Poly2 → ℕ
  | [] => 0
  | p :: ps => poly1Norm1 p + poly2Norm1 ps

@[simp] theorem poly2Norm1_nil : poly2Norm1 [] = 0 := rfl

@[simp] theorem poly2Norm1_cons (p : Poly1) (ps : Poly2) :
    poly2Norm1 (p :: ps) = poly1Norm1 p + poly2Norm1 ps := rfl

theorem natAbs_le_poly1Norm1 {p : Poly1} {a : ℤ} (ha : a ∈ p) :
    a.natAbs ≤ poly1Norm1 p := by
  induction p with
  | nil => cases ha
  | cons b bs ih =>
    simp only [poly1Norm1_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · omega
    · have := ih hbs; omega

theorem mem_poly2_bounds {P : Poly2} {p : Poly1} (hp : p ∈ P) :
    p.length ≤ poly2VLen P ∧ ∀ a ∈ p, a.natAbs ≤ poly2Norm1 P := by
  induction P with
  | nil => cases hp
  | cons q qs ih =>
    simp only [poly2VLen_cons, poly2Norm1_cons]
    rcases List.mem_cons.mp hp with rfl | hqs
    · refine ⟨Nat.le_max_left _ _, fun a ha ↦ ?_⟩
      have := natAbs_le_poly1Norm1 ha; omega
    · obtain ⟨hlen, hnorm⟩ := ih hqs
      exact ⟨le_trans hlen (Nat.le_max_right _ _), fun a ha ↦ by have := hnorm a ha; omega⟩

theorem poly1_add_bounds (p q : Poly1) :
    (Poly1.add p q).length ≤ max p.length q.length ∧
    poly1Norm1 (Poly1.add p q) ≤ poly1Norm1 p + poly1Norm1 q := by
  induction p generalizing q with
  | nil => cases q <;> simp
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs =>
      obtain ⟨hlen, hnorm⟩ := ih bs
      simp only [Poly1.add_cons_cons, List.length_cons, poly1Norm1_cons]
      refine ⟨by omega, ?_⟩
      have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
      omega

theorem poly1_map_mul_bounds (a : ℤ) (q : Poly1) :
    (q.map (a * ·)).length = q.length ∧
    poly1Norm1 (q.map (a * ·)) = a.natAbs * poly1Norm1 q := by
  induction q with
  | nil => simp
  | cons b bs ih =>
    refine ⟨by simp [ih.1], ?_⟩
    simp only [List.map_cons, poly1Norm1_cons, Int.natAbs_mul, ih.2]
    ring

theorem poly1_mul_bounds (p q : Poly1) :
    (Poly1.mul p q).length ≤ p.length + q.length ∧
    poly1Norm1 (Poly1.mul p q) ≤ poly1Norm1 p * poly1Norm1 q := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [Poly1.mul_cons, List.length_cons, poly1Norm1_cons]
    obtain ⟨hl_add, hn_add⟩ := poly1_add_bounds (q.map (a * ·)) (0 :: Poly1.mul as q)
    obtain ⟨hl_map, hn_map⟩ := poly1_map_mul_bounds a q
    simp only [List.length_cons, poly1Norm1_cons, Int.natAbs_zero, zero_add] at hl_add hn_add
    refine ⟨by omega, ?_⟩
    have hrhs : (a.natAbs + poly1Norm1 as) * poly1Norm1 q =
        a.natAbs * poly1Norm1 q + poly1Norm1 as * poly1Norm1 q := Nat.add_mul _ _ _
    have hmul := ih.2
    omega

theorem poly1_pow_bounds (p : Poly1) (n : ℕ) :
    (Poly1.pow p n).length ≤ n * p.length + 1 ∧
    poly1Norm1 (Poly1.pow p n) ≤ poly1Norm1 p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Poly1.pow_succ]
    obtain ⟨hl, hn⟩ := poly1_mul_bounds p (Poly1.pow p n)
    refine ⟨?_, ?_⟩
    · calc (Poly1.mul p (Poly1.pow p n)).length
          ≤ p.length + (n * p.length + 1) := le_trans hl (Nat.add_le_add_left ih.1 _)
        _ = (n + 1) * p.length + 1 := by ring
    · calc poly1Norm1 (Poly1.mul p (Poly1.pow p n))
          ≤ poly1Norm1 p * poly1Norm1 p ^ n := le_trans hn (Nat.mul_le_mul_left _ ih.2)
        _ = poly1Norm1 p ^ (n + 1) := (pow_succ' _ _).symm

theorem poly2_add_bounds (P Q : Poly2) :
    poly2VLen (Poly2.add P Q) ≤ max (poly2VLen P) (poly2VLen Q) ∧
    poly2Norm1 (Poly2.add P Q) ≤ poly2Norm1 P + poly2Norm1 Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp
  | cons p ps ih =>
    cases Q with
    | nil => simp
    | cons q qs =>
      obtain ⟨hl_p, hn_p⟩ := poly1_add_bounds p q
      obtain ⟨hl_s, hn_s⟩ := ih qs
      simp only [Poly2.add_cons_cons, poly2VLen_cons, poly2Norm1_cons]
      exact ⟨by omega, by omega⟩

theorem poly2_neg_bounds (P : Poly2) :
    poly2VLen (Poly2.neg P) = poly2VLen P ∧ poly2Norm1 (Poly2.neg P) = poly2Norm1 P := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    have hp : (p.map (-·)).length = p.length ∧ poly1Norm1 (p.map (-·)) = poly1Norm1 p := by
      induction p with
      | nil => simp
      | cons a as iha => simp [iha.2]
    simp only [Poly2.neg_cons, poly2VLen_cons, poly2Norm1_cons, hp.1, hp.2]
    exact ⟨congrArg (max p.length) ih.1, congrArg (poly1Norm1 p + ·) ih.2⟩

theorem poly2_sub_bounds (P Q : Poly2) :
    poly2VLen (Poly2.sub P Q) ≤ max (poly2VLen P) (poly2VLen Q) ∧
    poly2Norm1 (Poly2.sub P Q) ≤ poly2Norm1 P + poly2Norm1 Q := by
  rw [Poly2.sub_def]
  obtain ⟨hl, hn⟩ := poly2_add_bounds P (Poly2.neg Q)
  obtain ⟨hnl, hnn⟩ := poly2_neg_bounds Q
  rw [hnl] at hl; rw [hnn] at hn
  exact ⟨hl, hn⟩

theorem poly2_smul_bounds (c : ℤ) (P : Poly2) :
    poly2VLen (Poly2.smul c P) ≤ poly2VLen P ∧
    poly2Norm1 (Poly2.smul c P) ≤ c.natAbs * poly2Norm1 P := by
  rw [Poly2.smul_def]
  split_ifs with hc
  · simp
  · induction P with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hl, hn⟩ := poly1_map_mul_bounds c p
      simp only [List.map_cons, poly2VLen_cons, poly2Norm1_cons, hl, hn]
      refine ⟨by have := ih.1; omega, ?_⟩
      calc c.natAbs * poly1Norm1 p + poly2Norm1 (ps.map fun p ↦ p.map (c * ·))
          ≤ c.natAbs * poly1Norm1 p + c.natAbs * poly2Norm1 ps := Nat.add_le_add_left ih.2 _
        _ = c.natAbs * (poly1Norm1 p + poly2Norm1 ps) := (Nat.mul_add _ _ _).symm

theorem poly2_map_mul_bounds (p : Poly1) (Q : Poly2) :
    poly2VLen (Q.map (Poly1.mul p)) ≤ p.length + poly2VLen Q ∧
    poly2Norm1 (Q.map (Poly1.mul p)) ≤ poly1Norm1 p * poly2Norm1 Q := by
  induction Q with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hl, hn⟩ := poly1_mul_bounds p q
    simp only [List.map_cons, poly2VLen_cons, poly2Norm1_cons]
    refine ⟨by omega, ?_⟩
    calc poly1Norm1 (Poly1.mul p q) + poly2Norm1 (qs.map (Poly1.mul p))
        ≤ poly1Norm1 p * poly1Norm1 q + poly1Norm1 p * poly2Norm1 qs := Nat.add_le_add hn ih.2
      _ = poly1Norm1 p * (poly1Norm1 q + poly2Norm1 qs) := (Nat.mul_add _ _ _).symm

theorem poly2_mul_bounds (P Q : Poly2) :
    poly2VLen (Poly2.mul P Q) ≤ poly2VLen P + poly2VLen Q ∧
    poly2Norm1 (Poly2.mul P Q) ≤ poly2Norm1 P * poly2Norm1 Q := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    simp only [Poly2.mul_cons, poly2VLen_cons, poly2Norm1_cons]
    obtain ⟨hl_add, hn_add⟩ := poly2_add_bounds (Q.map (Poly1.mul p)) ([] :: Poly2.mul ps Q)
    obtain ⟨hl_map, hn_map⟩ := poly2_map_mul_bounds p Q
    simp only [poly2VLen_cons, List.length_nil, zero_max, poly2Norm1_cons, poly1Norm1_nil,
      zero_add] at hl_add hn_add
    refine ⟨by omega, ?_⟩
    calc poly2Norm1 (Poly2.add (Q.map (Poly1.mul p)) ([] :: Poly2.mul ps Q))
        ≤ poly1Norm1 p * poly2Norm1 Q + poly2Norm1 ps * poly2Norm1 Q :=
          le_trans hn_add (Nat.add_le_add hn_map ih.2)
      _ = (poly1Norm1 p + poly2Norm1 ps) * poly2Norm1 Q := (Nat.add_mul _ _ _).symm

theorem poly2_pow_bounds (P : Poly2) (n : ℕ) :
    poly2VLen (Poly2.pow P n) ≤ n * poly2VLen P + 1 ∧
    poly2Norm1 (Poly2.pow P n) ≤ poly2Norm1 P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Poly2.pow_succ]
    obtain ⟨hl, hn⟩ := poly2_mul_bounds P (Poly2.pow P n)
    refine ⟨?_, ?_⟩
    · calc poly2VLen (Poly2.mul P (Poly2.pow P n))
          ≤ poly2VLen P + (n * poly2VLen P + 1) := le_trans hl (Nat.add_le_add_left ih.1 _)
        _ = (n + 1) * poly2VLen P + 1 := by ring
    · calc poly2Norm1 (Poly2.mul P (Poly2.pow P n))
          ≤ poly2Norm1 P * poly2Norm1 P ^ n := le_trans hn (Nat.mul_le_mul_left _ ih.2)
        _ = poly2Norm1 P ^ (n + 1) := (pow_succ' _ _).symm

theorem poly2_monomial_bounds (i j : ℕ) (c : ℤ) :
    poly2VLen (Poly2.monomial i j c) ≤ j + 1 ∧
    poly2Norm1 (Poly2.monomial i j c) ≤ c.natAbs := by
  have hv : (List.replicate j (0 : ℤ) ++ [c]).length = j + 1 ∧
      poly1Norm1 (List.replicate j (0 : ℤ) ++ [c]) = c.natAbs := by
    induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ, ih.2]
  induction i with
  | zero =>
    rw [Poly2.monomial_def]
    simp only [List.replicate_zero, List.nil_append, poly2VLen_cons, poly2VLen_nil,
      poly2Norm1_cons, poly2Norm1_nil, hv.1, hv.2]
    omega
  | succ i ih =>
    rw [Poly2.monomial_def, List.replicate_succ, List.cons_append, ← Poly2.monomial_def]
    simp only [poly2VLen_cons, List.length_nil, zero_max, poly2Norm1_cons, poly1Norm1_nil,
      zero_add]
    exact ih

private lemma poly1_getD_natAbs_le (P : Poly1) (i : ℕ) :
    (P.getD i 0).natAbs ≤ poly1Norm1 P := by
  induction P generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero, poly1Norm1_cons]; omega
    | succ i =>
      simp only [List.getD_cons_succ, poly1Norm1_cons]
      have := ih i; omega

private lemma foldl_poly2_bounds {α : Type*} (L : List α) (step : Poly2 → α → Poly2)
    (vBd nBd : ℕ)
    (hstep : ∀ acc x, x ∈ L → poly2VLen (step acc x) ≤ max (poly2VLen acc) vBd ∧
      poly2Norm1 (step acc x) ≤ poly2Norm1 acc + nBd) :
    ∀ init : Poly2,
      poly2VLen (L.foldl step init) ≤ max (poly2VLen init) vBd ∧
      poly2Norm1 (L.foldl step init) ≤ poly2Norm1 init + L.length * nBd := by
  induction L with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hv1, hn1⟩ := hstep init x (.head xs)
    obtain ⟨hv2, hn2⟩ := ih (fun acc y hy ↦ hstep acc y (.tail x hy)) (step init x)
    refine ⟨by omega, ?_⟩
    calc poly2Norm1 (xs.foldl step (step init x))
        ≤ poly2Norm1 (step init x) + xs.length * nBd := hn2
      _ ≤ (poly2Norm1 init + nBd) + xs.length * nBd := Nat.add_le_add_right hn1 _
      _ = poly2Norm1 init + (xs.length + 1) * nBd := by ring

theorem dissectSlice2_bounds (m r : ℕ) (P Q : Poly1) (q : ℕ) :
    poly2VLen (dissectSlice2 m r P Q q) ≤ Q.length ∧
    poly2Norm1 (dissectSlice2 m r P Q q) ≤
      P.length * (Q.length * (poly1Norm1 P * poly1Norm1 Q)) := by
  rw [dissectSlice2_def]
  have houter := foldl_poly2_bounds (List.range P.length) (fun accI i ↦
    let ci := P.getD i 0
    if ci == 0 then accI else
      (List.range Q.length).foldl (fun accJ j ↦
        let cj := Q.getD j 0
        if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
          Poly2.add accJ (Poly2.monomial i j (ci * cj))) accI)
    Q.length (Q.length * (poly1Norm1 P * poly1Norm1 Q))
    (fun accI i _ ↦ by
      dsimp only
      split_ifs with hci
      · exact ⟨Nat.le_max_left _ _, Nat.le_add_right _ _⟩
      · have hinner := foldl_poly2_bounds (List.range Q.length) (fun accJ j ↦
          let cj := Q.getD j 0
          if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
            Poly2.add accJ (Poly2.monomial i j (P.getD i 0 * cj)))
          Q.length (poly1Norm1 P * poly1Norm1 Q)
          (fun accJ j hj ↦ by
            rw [List.mem_range] at hj
            dsimp only
            split_ifs
            · exact ⟨Nat.le_max_left _ _, Nat.le_add_right _ _⟩
            · obtain ⟨hl_a, hn_a⟩ := poly2_add_bounds accJ
                (Poly2.monomial i j (P.getD i 0 * Q.getD j 0))
              obtain ⟨hl_m, hn_m⟩ := poly2_monomial_bounds i j (P.getD i 0 * Q.getD j 0)
              have hci_le := poly1_getD_natAbs_le P i
              have hcj_le := poly1_getD_natAbs_le Q j
              have hprod : (P.getD i 0 * Q.getD j 0).natAbs ≤ poly1Norm1 P * poly1Norm1 Q := by
                rw [Int.natAbs_mul]; exact Nat.mul_le_mul hci_le hcj_le
              exact ⟨by omega, by omega⟩) accI
        rw [List.length_range] at hinner
        exact hinner) []
  simpa using houter

theorem dissectPoly2_bounds (m r : ℕ) (P Q : Poly1) :
    let maxR := dissectMaxR m P Q
    poly2VLen (dissectPoly2 m r P Q) ≤ Q.length + 4 * maxR + 2 ∧
    poly2Norm1 (dissectPoly2 m r P Q) ≤
      (maxR + 1) * (P.length * (Q.length * (poly1Norm1 P * poly1Norm1 Q)) * 2 ^ maxR) := by
  intro maxR
  have hpNX : poly2VLen pNX = 2 ∧ poly2Norm1 pNX = 2 := by decide
  have hpDX : poly2VLen pDX = 4 ∧ poly2Norm1 pDX = 2 := by decide
  rw [dissectPoly2_def]
  have hfold := foldl_poly2_bounds (List.range (maxR + 1)) (fun acc q ↦
    Poly2.add acc (Poly2.mul (dissectSlice2 m r P Q q)
      (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q)))))
    (Q.length + 4 * maxR + 2) (P.length * (Q.length * (poly1Norm1 P * poly1Norm1 Q)) * 2 ^ maxR)
    (fun acc q hq ↦ by
      rw [List.mem_range] at hq
      obtain ⟨hl_s, hn_s⟩ := dissectSlice2_bounds m r P Q q
      obtain ⟨hl_nx, hn_nx⟩ := poly2_pow_bounds pNX q
      obtain ⟨hl_dx, hn_dx⟩ := poly2_pow_bounds pDX (maxR - q)
      rw [hpNX.1] at hl_nx; rw [hpNX.2] at hn_nx
      rw [hpDX.1] at hl_dx; rw [hpDX.2] at hn_dx
      obtain ⟨hl_m1, hn_m1⟩ := poly2_mul_bounds (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q))
      obtain ⟨hl_m2, hn_m2⟩ := poly2_mul_bounds (dissectSlice2 m r P Q q)
        (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q)))
      obtain ⟨hl_a, hn_a⟩ := poly2_add_bounds acc
        (Poly2.mul (dissectSlice2 m r P Q q)
          (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q))))
      have hpow2 : poly2Norm1 (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q))) ≤
          2 ^ maxR := by
        calc poly2Norm1 (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q)))
            ≤ 2 ^ q * 2 ^ (maxR - q) := le_trans hn_m1 (Nat.mul_le_mul hn_nx hn_dx)
          _ = 2 ^ (q + (maxR - q)) := (pow_add _ _ _).symm
          _ = 2 ^ maxR := by congr 1; omega
      have hterm_n : poly2Norm1 (Poly2.mul (dissectSlice2 m r P Q q)
          (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q)))) ≤
          P.length * (Q.length * (poly1Norm1 P * poly1Norm1 Q)) * 2 ^ maxR :=
        le_trans hn_m2 (Nat.mul_le_mul hn_s hpow2)
      refine ⟨by omega, by omega⟩) []
  simpa [poly2VLen, poly2Norm1] using hfold

private lemma linear_zero_of_abs_lt {a q B : ℤ} (hB : 0 < B) (ha : |a| < B)
    (heq : a + B * q = 0) : a = 0 ∧ q = 0 := by
  have ha' := abs_lt.mp ha
  have hq : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : q ≤ -1 := by omega
      have : B * q ≤ -B := by nlinarith
      omega
    · have hge : 1 ≤ q := by omega
      have : B ≤ B * q := by nlinarith
      omega
  subst hq
  exact ⟨by omega, rfl⟩

/-- **Univariate Kronecker lemma**: if `p : Poly1` has all coefficients `< B` in absolute value
(`B > 0`) and `p.eval B = 0` in `ℤ`, then `p.eval x = 0` in every commutative ring `R`. -/
theorem Poly1.eval_eq_zero_of_eval_pos :
    ∀ (p : Poly1) {B : ℤ}, 0 < B → (∀ a ∈ p, |a| < B) → Poly1.eval p B = 0 →
      ∀ {R : Type*} [CommRing R] (x : R), Poly1.eval p x = 0
  | [], _, _, _, _, _, _, _ => rfl
  | a :: as, B, hB, hbd, hev, R, _, x => by
    rw [Poly1.eval_cons] at hev ⊢
    obtain ⟨rfl, has0⟩ := linear_zero_of_abs_lt hB (hbd a (.head as)) hev
    rw [Int.cast_zero, zero_add,
      Poly1.eval_eq_zero_of_eval_pos as hB (fun b hb ↦ hbd b (.tail 0 hb)) has0 x, mul_zero]

private lemma poly1_abs_eval_le_pow_sub_one :
    ∀ (p : Poly1) {B : ℤ}, 0 < B → (∀ a ∈ p, |a| < B) →
      |Poly1.eval p B| ≤ B ^ p.length - 1
  | [], _, _, _ => by simp
  | a :: as, B, hB, hbd => by
    rw [Poly1.eval_cons, List.length_cons]
    have ha : |a| ≤ B - 1 := by have := hbd a (.head as); omega
    have has := poly1_abs_eval_le_pow_sub_one as hB (fun b hb ↦ hbd b (.tail a hb))
    have htri : |a + B * Poly1.eval as B| ≤ |a| + B * |Poly1.eval as B| := by
      calc |a + B * Poly1.eval as B|
          ≤ |a| + |B * Poly1.eval as B| := abs_add_le _ _
        _ = |a| + B * |Poly1.eval as B| := by rw [abs_mul, abs_of_pos hB]
    calc |a + B * Poly1.eval as B|
        ≤ (B - 1) + B * (B ^ as.length - 1) := by
          have : B * |Poly1.eval as B| ≤ B * (B ^ as.length - 1) :=
            mul_le_mul_of_nonneg_left has (le_of_lt hB)
          omega
      _ = B ^ (as.length + 1) - 1 := by rw [pow_succ']; ring

/-- **Bivariate Kronecker lemma**: if `P : Poly2` has `poly2VLen P ≤ D` and coefficients `< B`
(`B > 0`), and `P.eval (B ^ D) B = 0` in `ℤ`, then `P.eval u v = 0` in every commutative ring
`R`. -/
theorem Poly2.eval_eq_zero_of_kronecker :
    ∀ (P : Poly2) {B : ℤ} {D : ℕ}, 0 < B → poly2VLen P ≤ D →
      (∀ p ∈ P, ∀ a ∈ p, |a| < B) → Poly2.eval P (B ^ D) B = 0 →
      ∀ {R : Type*} [CommRing R] (u v : R), Poly2.eval P u v = 0
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | p :: ps, B, D, hB, hvlen, hbd, hev, R, _, u, v => by
    simp only [poly2VLen, max_le_iff] at hvlen
    rw [Poly2.eval_cons] at hev ⊢
    have hp_bd : ∀ a ∈ p, |a| < B := hbd p (.head ps)
    have hp_abs : |Poly1.eval p B| < B ^ D := by
      have h1 := poly1_abs_eval_le_pow_sub_one p hB hp_bd
      have h2 : B ^ p.length ≤ B ^ D := pow_le_pow_right₀ (by omega : 1 ≤ B) hvlen.1
      omega
    have hu0_pos : 0 < B ^ D := pow_pos hB D
    obtain ⟨hp0, hps0⟩ := linear_zero_of_abs_lt hu0_pos hp_abs hev
    rw [Poly1.eval_eq_zero_of_eval_pos p hB hp_bd hp0 v, zero_add,
      Poly2.eval_eq_zero_of_kronecker ps hB hvlen.2 (fun q hq ↦ hbd q (.tail p hq)) hps0 u v,
      mul_zero]

end KroneckerBounds

end Papers.arxiv_2201_01642
