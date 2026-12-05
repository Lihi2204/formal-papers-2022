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

public import Papers.arxiv_2201_01642.KroneckerPoly

/-!
# Polynomial Dissection Certificates for Initial Relations and Baruah–Begum Series

This module defines the univariate integer coefficient polynomials (`polyAlphaInit`, `polyBetaInit`,
`polyBB1`, `polyBB2`) for Tang's ten initial $5$-dissection identities (`\eqref{ini-val-alpha-1}`–
`\eqref{ini-val-beta-5}`) and Baruah–Begum's generating functions (`\eqref{BB-gf-1}`–
`\eqref{BB-gf-2}`), and establishes the cleared bivariate polynomial identities
(`alpha_init_poly_id`, `beta_init_poly_id`, `bb1_poly_id`) over every commutative ring `R` via
Kronecker specialization (`BivExpr.eval_eq_of_kroneckerCheck`).

## Main declarations

* `polyAlphaInit`, `polyBetaInit`, `polyBB1`, `polyBB2`: explicit integer coefficient lists for
  `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}` and `\eqref{BB-gf-1}`–`\eqref{BB-gf-2}`.
* `evalHomRing_eq_pow_pred_mul_eval`: homogeneous polynomial evaluation identity over any
  commutative ring.
* `alpha_init_poly_id`, `beta_init_poly_id`, `bb1_poly_id`: verified bivariate polynomial
  dissection identities over any commutative ring `R`.

## Source correspondence

Supports Section 1 (`\eqref{BB-gf-1}`–`\eqref{BB-gf-2}`, lines 134–153) and Section 2
(`\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`, lines 262–320) of Dazhao Tang, *A conjecture
of Baruah and Begum on the smallest parts function of restricted overpartitions*,
`arXiv:2201.01642v1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

section InitialDissectionCertificates

/-- Evaluate `evalHomRing P num den` as `den ^ (P.length - 1) * P.eval x` when `den * x = num`. -/
theorem evalHomRing_eq_pow_pred_mul_eval {R : Type*} [CommRing R] :
    ∀ (P : Poly1) {num den x : R}, den * x = num →
      evalHomRing P num den = den ^ (P.length - 1) * P.eval x
  | [], _, _, _, _ => by simp
  | [a], _, _, _, _ => by simp
  | a :: b :: bs, num, den, x, hx => by
    have ih := evalHomRing_eq_pow_pred_mul_eval (b :: bs) hx
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [evalHomRing_cons, List.length_cons, ih, ← hx]
    conv_rhs => rw [Poly1.eval_cons]
    rw [pow_succ' den bs.length]
    ring

/-- Initial polynomial coefficients of `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-alpha-5}`
for `k = i - 1 ∈ {0, 1, 2, 3, 4}`. -/
def polyAlphaInit : ℕ → Poly1
  | 0 => [-1]
  | 1 => [1, 5]
  | 2 => [1, 170, 4425, 48000, 262000, 720000, 800000]
  | 3 => [0, 385, 43950, 1723425, 35042500, 431860000, 3465200000, 18636000000,
      67040000000, 155520000000, 211200000000, 128000000000]
  | 4 => [0, 290, 121915, 12433000, 591679375, 16582130000, 306720700000, 3991780000000,
      37953252000000, 269282560000000, 1438912000000000, 5782272000000000,
      17248640000000000, 37120000000000000, 54579200000000000, 49152000000000000,
      20480000000000000]
  | _ => []

/-- Initial polynomial coefficients of `\eqref{ini-val-beta-1}`–`\eqref{ini-val-beta-5}`
for `k = i - 1 ∈ {0, 1, 2, 3, 4}`. -/
def polyBetaInit : ℕ → Poly1
  | 0 => [-1]
  | 1 => [3, 115, 1220, 5200, 8000]
  | 2 => [1, 626, 36185, 841800, 10558000, 79720000, 376000000, 1091200000,
      1792000000, 1280000000]
  | 3 => [0, 821, 170110, 11019925, 360515500, 7171870000, 95190600000, 886763200000,
      5954432000000, 29100480000000, 102944000000000, 257536000000000, 433152000000000,
      440320000000000, 204800000000000]
  | 4 => [0, 460, 322185, 49362850, 3387684625, 134585447500, 3514184550000,
      64876279000000, 886105520000000, 9218371600000000, 74395089600000000,
      470590086400000000, 2341722368000000000, 9141506560000000000,
      27718604800000000000, 64037888000000000000, 109035520000000000000,
      129105920000000000000, 95027200000000000000, 32768000000000000000]
  | _ => []

/-- Polynomial coefficients of Baruah–Begum's generating function `\eqref{BB-gf-1}`. -/
def polyBB1 : Poly1 := [18, 720, 7625, 32500, 50000]

/-- Polynomial coefficients of Baruah–Begum's generating function `\eqref{BB-gf-2}`. -/
def polyBB2 : Poly1 :=
  [8327, 28312350, 7557865625, 678027312500, 30724847750000, 843147440000000,
    15448660100000000, 200194670000000000, 1899841400000000000, 13469182400000000000,
    71952464000000000000, 289117760000000000000, 862432000000000000000,
    1856000000000000000000, 2728960000000000000000, 2457600000000000000000,
    1024000000000000000000]

@[simp] theorem polyAlphaInit_zero : polyAlphaInit 0 = [-1] := rfl
theorem polyAlphaInit_one : polyAlphaInit 1 = [1, 5] := rfl
theorem polyAlphaInit_two :
    polyAlphaInit 2 = [1, 170, 4425, 48000, 262000, 720000, 800000] := rfl
theorem polyAlphaInit_three :
    polyAlphaInit 3 = [0, 385, 43950, 1723425, 35042500, 431860000, 3465200000, 18636000000,
      67040000000, 155520000000, 211200000000, 128000000000] := rfl
theorem polyAlphaInit_four :
    polyAlphaInit 4 = [0, 290, 121915, 12433000, 591679375, 16582130000, 306720700000,
      3991780000000, 37953252000000, 269282560000000, 1438912000000000, 5782272000000000,
      17248640000000000, 37120000000000000, 54579200000000000, 49152000000000000,
      20480000000000000] := rfl

@[simp] theorem polyBetaInit_zero : polyBetaInit 0 = [-1] := rfl
theorem polyBetaInit_one : polyBetaInit 1 = [3, 115, 1220, 5200, 8000] := rfl
theorem polyBetaInit_two :
    polyBetaInit 2 = [1, 626, 36185, 841800, 10558000, 79720000, 376000000, 1091200000,
      1792000000, 1280000000] := rfl
theorem polyBetaInit_three :
    polyBetaInit 3 = [0, 821, 170110, 11019925, 360515500, 7171870000, 95190600000,
      886763200000, 5954432000000, 29100480000000, 102944000000000, 257536000000000,
      433152000000000, 440320000000000, 204800000000000] := rfl
theorem polyBetaInit_four :
    polyBetaInit 4 = [0, 460, 322185, 49362850, 3387684625, 134585447500, 3514184550000,
      64876279000000, 886105520000000, 9218371600000000, 74395089600000000,
      470590086400000000, 2341722368000000000, 9141506560000000000,
      27718604800000000000, 64037888000000000000, 109035520000000000000,
      129105920000000000000, 95027200000000000000, 32768000000000000000] := rfl

@[simp] theorem eval_polyBB1 {R : Type*} [CommRing R] (x : R) :
    Poly1.eval polyBB1 x = 18 + 720 * x + 7625 * x ^ 2 + 32500 * x ^ 3 + 50000 * x ^ 4 := by
  dsimp only [polyBB1]
  simp only [Poly1.eval_cons, Poly1.eval_nil, Int.cast_ofNat]
  ring

private lemma poly1_add_length (p q : Poly1) :
    (Poly1.add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => cases q <;> simp
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs => simp [ih bs, Nat.succ_max_succ]

private lemma poly1_mul_length_of_pos {p q : Poly1} (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) :
    (Poly1.mul p q).length = p.length + q.length - 1 := by
  induction p with
  | nil => simp at hp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [Poly1.mul_cons, Poly1.mul_nil, poly1_add_length, List.length_map,
        List.length_cons, List.length_nil]
      omega
    | cons a2 as2 =>
      have ih' := ih (by simp)
      rw [Poly1.mul_cons, poly1_add_length, List.length_map, List.length_cons, ih']
      simp only [List.length_cons] at ih' ⊢
      omega

private lemma poly1_pow_length_of_pos {p : Poly1} (hp : 1 ≤ p.length) (n : ℕ) :
    (Poly1.pow p n).length = n * (p.length - 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Poly1.pow_succ, poly1_mul_length_of_pos hp (by rw [ih]; omega), ih]
    calc p.length + (n * (p.length - 1) + 1) - 1
        = (p.length - 1) + n * (p.length - 1) + 1 := by omega
      _ = (n + 1) * (p.length - 1) + 1 := by ring

private def ePA (k : ℕ) : UniExpr :=
  .mul (.pow (.lit p2Poly1) 2) (.pow (.lit q1Poly1) (3 * k))

private def eQA (k : ℕ) : UniExpr := .pow (.lit p2Poly1) k

private def ePB (k : ℕ) : UniExpr := .pow (.lit q1Poly1) (3 * k)

private def eQB (k : ℕ) : UniExpr := .pow (.lit p2Poly1) (k + 1)

private def ePC : UniExpr := .pow (.lit q1Poly1) 6

private def eQC : UniExpr := .pow (.lit p2Poly1) 9

private def eFxiNum : BivExpr :=
  .mul (.mul (.mul (.const 4) .varU) (.pow .varV 10)) (.pow (.poly2 pVP) 6)

private def eFxiDen : BivExpr :=
  .mul (.pow (.poly2 pDxi) 2) (.pow (.poly2 pNA1) 2)

private def alphaLhsExpr (k : ℕ) : BivExpr :=
  .mul (.mul (.pow (.poly2 pDxi) ((polyAlphaInit k).length - 1)) (.pow eFxiNum k))
    (.dissect k 2 (ePA k) (eQA k))

private def alphaRhsExpr (k : ℕ) : BivExpr :=
  .mul (.mul (.mul (.pow (.poly2 pDX) ((29 * k + 7) / 5)) (.pow .varU 2)) (.pow eFxiDen k))
    (.evalHom (polyAlphaInit k) (.poly2 pNxi) (.poly2 pDxi))

private def betaLhsExpr (k : ℕ) : BivExpr :=
  .mul (.mul (.pow (.poly2 pDxi) ((polyBetaInit k).length - 1)) (.pow eFxiNum k))
    (.dissect k 2 (ePB k) (eQB k))

private def betaRhsExpr (k : ℕ) : BivExpr :=
  .mul (.mul (.mul (.pow (.poly2 pDX) ((29 * k + 7) / 5)) .varV) (.pow eFxiDen k))
    (.evalHom (polyBetaInit k) (.poly2 pNxi) (.poly2 pDxi))

private def bb1LhsExpr : BivExpr :=
  let eFBBNum : BivExpr :=
    .mul (.mul (.mul (.mul (.pow .varU 6) (.pow .varV 18)) (.pow (.poly2 pVP) 16))
      (.pow (.poly2 pDxi) 3)) (.pow (.poly2 pN15) 2)
  .mul (.mul (.pow (.poly2 pDxi) (polyBB1.length - 1)) eFBBNum) (.dissect 0 2 ePC eQC)

private def bb1RhsExpr : BivExpr :=
  .mul (.mul (.pow (.poly2 pDX) 17) (.mul (.const 1024) (.pow (.poly2 pNA1) 8)))
    (.evalHom polyBB1 (.poly2 pNxi) (.poly2 pDxi))

private lemma alpha_cert_0 : kroneckerCheck (alphaLhsExpr 0) (alphaRhsExpr 0) = true := by decide
private lemma alpha_cert_1 : kroneckerCheck (alphaLhsExpr 1) (alphaRhsExpr 1) = true := by decide
private lemma alpha_cert_2 : kroneckerCheck (alphaLhsExpr 2) (alphaRhsExpr 2) = true := by decide
private lemma alpha_cert_3 : kroneckerCheck (alphaLhsExpr 3) (alphaRhsExpr 3) = true := by decide
private lemma alpha_cert_4 : kroneckerCheck (alphaLhsExpr 4) (alphaRhsExpr 4) = true := by decide

private lemma beta_cert_0 : kroneckerCheck (betaLhsExpr 0) (betaRhsExpr 0) = true := by decide
private lemma beta_cert_1 : kroneckerCheck (betaLhsExpr 1) (betaRhsExpr 1) = true := by decide
private lemma beta_cert_2 : kroneckerCheck (betaLhsExpr 2) (betaRhsExpr 2) = true := by decide
private lemma beta_cert_3 : kroneckerCheck (betaLhsExpr 3) (betaRhsExpr 3) = true := by decide
private lemma beta_cert_4 : kroneckerCheck (betaLhsExpr 4) (betaRhsExpr 4) = true := by decide

private lemma bb1_cert : kroneckerCheck bb1LhsExpr bb1RhsExpr = true := by decide

/-- Cleared bivariate polynomial identity for `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-alpha-5}`
($0 \le k < 5$). -/
theorem alpha_init_poly_id {R : Type*} [CommRing R] {k : ℕ} (hk : k < 5) {u v x : R}
    (hx : Poly2.eval pDxi u v * x = Poly2.eval pNxi u v) :
    let PA := Poly1.mul (Poly1.pow p2Poly1 2) (Poly1.pow q1Poly1 (3 * k))
    let QA := Poly1.pow p2Poly1 k
    Poly2.eval pDxi u v ^ ((polyAlphaInit k).length - 1) *
        (4 * u * v ^ 10 * Poly2.eval pVP u v ^ 6) ^ k *
        Poly2.eval (dissectPoly2 k 2 PA QA) u v =
      Poly2.eval pDX u v ^ dissectMaxR k PA QA * u ^ 2 *
        (Poly2.eval pDxi u v ^ 2 * Poly2.eval pNA1 u v ^ 2) ^ k *
        Poly2.eval pDxi u v ^ ((polyAlphaInit k).length - 1) *
        (polyAlphaInit k).eval x := by
  dsimp only
  have hcert : kroneckerCheck (alphaLhsExpr k) (alphaRhsExpr k) = true := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact alpha_cert_0
    · exact alpha_cert_1
    · exact alpha_cert_2
    · exact alpha_cert_3
    · exact alpha_cert_4
  have hlen_p2 : p2Poly1.length = 3 := rfl
  have hlen_q1 : q1Poly1.length = 9 := rfl
  have hmaxR : (29 * k + 7) / 5 =
      dissectMaxR k (Poly1.mul (Poly1.pow p2Poly1 2) (Poly1.pow q1Poly1 (3 * k)))
        (Poly1.pow p2Poly1 k) := by
    rw [dissectMaxR_def, poly1_mul_length_of_pos
        (by rw [poly1_pow_length_of_pos (by omega)]; omega)
        (by rw [poly1_pow_length_of_pos (by omega)]; omega),
      poly1_pow_length_of_pos (by omega), poly1_pow_length_of_pos (by omega),
      poly1_pow_length_of_pos (by omega), hlen_p2, hlen_q1]
    omega
  have h := BivExpr.eval_eq_of_kroneckerCheck hcert u v
  dsimp only [alphaLhsExpr, alphaRhsExpr, eFxiNum, eFxiDen, ePA, eQA] at h
  simp only [BivExpr.eval_mul, BivExpr.eval_pow, BivExpr.eval_const, BivExpr.eval_varU,
    BivExpr.eval_varV, BivExpr.eval_poly2, BivExpr.eval_dissect, BivExpr.eval_evalHom,
    UniExpr.toPoly1_mul, UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [hmaxR, evalHomRing_eq_pow_pred_mul_eval (polyAlphaInit k) hx] at h
  linear_combination h

/-- Cleared bivariate polynomial identity for `\eqref{ini-val-beta-1}`–`\eqref{ini-val-beta-5}`
($0 \le k < 5$). -/
theorem beta_init_poly_id {R : Type*} [CommRing R] {k : ℕ} (hk : k < 5) {u v x : R}
    (hx : Poly2.eval pDxi u v * x = Poly2.eval pNxi u v) :
    let PB := Poly1.pow q1Poly1 (3 * k)
    let QB := Poly1.pow p2Poly1 (k + 1)
    Poly2.eval pDxi u v ^ ((polyBetaInit k).length - 1) *
        (4 * u * v ^ 10 * Poly2.eval pVP u v ^ 6) ^ k *
        Poly2.eval (dissectPoly2 k 2 PB QB) u v =
      Poly2.eval pDX u v ^ dissectMaxR k PB QB * v *
        (Poly2.eval pDxi u v ^ 2 * Poly2.eval pNA1 u v ^ 2) ^ k *
        Poly2.eval pDxi u v ^ ((polyBetaInit k).length - 1) *
        (polyBetaInit k).eval x := by
  dsimp only
  have hcert : kroneckerCheck (betaLhsExpr k) (betaRhsExpr k) = true := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact beta_cert_0
    · exact beta_cert_1
    · exact beta_cert_2
    · exact beta_cert_3
    · exact beta_cert_4
  have hlen_p2 : p2Poly1.length = 3 := rfl
  have hlen_q1 : q1Poly1.length = 9 := rfl
  have hmaxR : (29 * k + 7) / 5 =
      dissectMaxR k (Poly1.pow q1Poly1 (3 * k)) (Poly1.pow p2Poly1 (k + 1)) := by
    rw [dissectMaxR_def, poly1_pow_length_of_pos (by omega), poly1_pow_length_of_pos (by omega),
      hlen_p2, hlen_q1]
    omega
  have h := BivExpr.eval_eq_of_kroneckerCheck hcert u v
  dsimp only [betaLhsExpr, betaRhsExpr, eFxiNum, eFxiDen, ePB, eQB] at h
  simp only [BivExpr.eval_mul, BivExpr.eval_pow, BivExpr.eval_const, BivExpr.eval_varU,
    BivExpr.eval_varV, BivExpr.eval_poly2, BivExpr.eval_dissect, BivExpr.eval_evalHom,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [hmaxR, evalHomRing_eq_pow_pred_mul_eval (polyBetaInit k) hx] at h
  linear_combination h

/-- Cleared bivariate polynomial identity for Baruah–Begum's `\eqref{BB-gf-1}`. -/
theorem bb1_poly_id {R : Type*} [CommRing R] {u v x : R}
    (hx : Poly2.eval pDxi u v * x = Poly2.eval pNxi u v) :
    let PC := Poly1.pow q1Poly1 6
    let QC := Poly1.pow p2Poly1 9
    Poly2.eval pDxi u v ^ (polyBB1.length - 1) *
        (u ^ 6 * v ^ 18 * Poly2.eval pVP u v ^ 16 *
          Poly2.eval pDxi u v ^ 3 * Poly2.eval pN15 u v ^ 2) *
        Poly2.eval (dissectPoly2 0 2 PC QC) u v =
      Poly2.eval pDX u v ^ dissectMaxR 0 PC QC *
        (1024 * Poly2.eval pNA1 u v ^ 8) *
        Poly2.eval pDxi u v ^ (polyBB1.length - 1) *
        polyBB1.eval x := by
  dsimp only
  have hlen_p2 : p2Poly1.length = 3 := rfl
  have hlen_q1 : q1Poly1.length = 9 := rfl
  have hmaxR : 17 = dissectMaxR 0 (Poly1.pow q1Poly1 6) (Poly1.pow p2Poly1 9) := by
    rw [dissectMaxR_def, poly1_pow_length_of_pos (by omega), poly1_pow_length_of_pos (by omega),
      hlen_p2, hlen_q1]
  have h := BivExpr.eval_eq_of_kroneckerCheck bb1_cert u v
  dsimp only [bb1LhsExpr, bb1RhsExpr, ePC, eQC] at h
  simp only [BivExpr.eval_mul, BivExpr.eval_pow, BivExpr.eval_const, BivExpr.eval_varU,
    BivExpr.eval_varV, BivExpr.eval_poly2, BivExpr.eval_dissect, BivExpr.eval_evalHom,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [hmaxR, evalHomRing_eq_pow_pred_mul_eval polyBB1 hx] at h
  linear_combination h

end InitialDissectionCertificates

end Papers.arxiv_2201_01642
