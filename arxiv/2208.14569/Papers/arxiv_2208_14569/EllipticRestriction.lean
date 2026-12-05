module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.EllipticCodes
public import Papers.arxiv_2208_14569.MaximalCodes

/-!
# Nonlinear Codes via Elliptic Curves: Alphabet Restriction (`arXiv:2208.14569`)

Formalization of Subsection 4.2 (`Alphabet restriction`, Proposition 4.3 `\label{prop:4.3}` and
Remark 1, compiled lines 571--603) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new
construction of nonlinear codes via algebraic function fields* (`arXiv:2208.14569v1`), inside
`namespace Papers.arxiv_2208_14569` under standard Lean axioms: Proposition 4.3
(`elliptic_prop4_3_ineq_iff`, `exists_code_elliptic_shell_prop4_3`,
`exists_code_elliptic_gt_alphabetRestriction`, `exists_code_weierstrass_gt_alphabetRestriction`,
`exists_code_weierstrass_gt_alphabetRestriction_of_code`), Remark 1 (`elliptic_remark_ineq_iff`,
`exists_code_elliptic_gt_mds_alphabetRestriction`,
`exists_code_weierstrass_gt_mds_alphabetRestriction`,
`exists_code_elliptic_gt_rational_goppa_alphabetRestriction`,
`exists_code_elliptic_gt_rational_goppa_hasseWeil`), and concrete `ZMod 5` witness.

## Source correspondence

* `\label{prop:4.3}` (lines 576--592): `elliptic_prop4_3_ineq_iff`,
  `exists_code_elliptic_shell_prop4_3`, `exists_code_elliptic_gt_alphabetRestriction`,
  `exists_code_weierstrass_gt_alphabetRestriction`,
  `exists_code_weierstrass_gt_alphabetRestriction_of_code`.
* Remark 1 (lines 594--603): `elliptic_remark_ineq_iff`,
  `exists_code_elliptic_gt_mds_alphabetRestriction`,
  `exists_code_weierstrass_gt_mds_alphabetRestriction`,
  `exists_code_elliptic_gt_rational_goppa_alphabetRestriction`,
  `exists_code_elliptic_gt_rational_goppa_hasseWeil`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open Polynomial TauCeti Coding FunctionField TauCeti.AlgebraicGeometry

private lemma exists_option_alphabetRestriction
    (k : Type*) [Field k] [Finite k] [DecidableEq k] {n s d : ℕ}
    (hs : Nat.card k + 1 ≤ s) (C : Finset (Fin n → ZMod s))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ∃ (C_res : Finset (Fin n → Option k)) (d' : ℕ), d ≤ d' ∧
      (C.card : ℝ) * (((Nat.card k : ℝ) + 1) / (s : ℝ)) ^ n ≤ (C_res.card : ℝ) ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y) := by
  let _ : Fintype k := Fintype.ofFinite k
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  let _ : NeZero s := ⟨by omega⟩
  have hopt : Fintype.card (Option k) = Nat.card k + 1 := by
    rw [Fintype.card_option, Nat.card_eq_fintype_card]
  let emb : Option k ↪ ZMod s := (Fintype.equivFin (Option k)).toEmbedding.trans
    ((Fin.castLEEmb (by rw [hopt, ZMod.card]; exact hs)).trans
      (Fintype.equivFin (ZMod s)).symm.toEmbedding)
  obtain ⟨C_res, d', hd_le, _, hres_real, hres_dist, _⟩ := exists_code_alphabetRestriction
    (by omega : 1 < Fintype.card (Option k)) (by omega : Fintype.card (Option k) ≤ s) emb C d hd
  rw [Fintype.card_fin, hopt, Nat.cast_add, Nat.cast_one] at hres_real
  exact ⟨C_res, d', hd_le, hres_real, hres_dist⟩

/-! ### 1. Proposition 4.3 (`\label{prop:4.3}`): comparison with $(q + 2)$-ary restriction -/

/-- Algebraic equivalence in Proposition 4.3 (`\label{prop:4.3}`, line 583) for $q > 1, n \ge 1$. -/
theorem elliptic_prop4_3_ineq_iff {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    ((q + 1) ^ n / (q + 2) ^ d ≤ q ^ ((n : ℤ) - d - 2) * (1 + (q - 1) * (n : ℝ))) ↔
      ((q + 1) / q) ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ))) ≤ ((q + 2) / q) ^ d := by
  simpa only [add_sub_cancel_right, show (n : ℤ) - 1 - d - 1 = (n : ℤ) - d - 2 by ring] using
    maximal_prop5_2_ineq_iff hq hn 1 d

/-- **Explicit shell-construction step of Proposition 4.3 (`\label{prop:4.3}`, lines 580--586)**:
for $q + 1 \le n \le N_1(F / k)$, $2 \le d$, $d + 3 \le n$ ($m = n - d - 2 \ge 1, s = 1$), and
$d \ge n \cdot \ln(1 + 1/q) / \ln(1 + 2/q)$, constructs $C$ of exact distance $d$ with
$|C| \ge 1 + q^{n - d - 2}[1 + (q - 1)n] > (q + 1)^n / (q + 2)^d$. -/
theorem exists_code_elliptic_shell_prop4_3
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 2 ≤ d) (hd_shell : d + 3 ≤ n)
    (hd_log : (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
      Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ)) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      1 + ∑ i ∈ Finset.range 2, (Nat.card k - 1) ^ i * Nat.card k ^ (n - d - 2) *
          Divisor.effectiveDivisorCount k F i ≤ C.card ∧
      1 + Nat.card k ^ (n - d - 2) * (1 + (Nat.card k - 1) * n) ≤ C.card ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ d < (C.card : ℝ) := by
  obtain ⟨C, hC2, hCd, hC_nat, _, _, _⟩ := exists_code_construction_exact_dist hF hex hn_high
    le_rfl (by rw [hg]; norm_num) hd_low (by omega)
  let m' : ℤ := (n : ℤ) - (d : ℤ) - 2
  have hsum_le := hC_nat m' (by rw [Finset.mem_Icc, hg]; dsimp only [m']; omega)
    (m₀ := n - d - 2) (s₀ := 1) (by rw [hg]; dsimp only [m']; omega) (by dsimp only [m']; omega)
  have hexp_le : 1 + Nat.card k ^ (n - d - 2) * (1 + (Nat.card k - 1) * n) ≤ C.card := by
    refine le_trans ?_ hsum_le
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
      Divisor.effectiveDivisorCount_zero hF, mul_one, pow_one,
      effectiveDivisorCount_one_eq_closedPointCount hF]
    linarith [Nat.mul_le_mul_left ((Nat.card k - 1) * Nat.card k ^ (n - d - 2)) hn_high]
  let q : ℝ := (Nat.card k : ℝ)
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast hq2
  have hq_pos : 0 < q := by linarith
  have hlog2 := Real.log_pos (by linarith [div_pos two_pos hq_pos] : 1 < 1 + 2 / q)
  have hlog_mul : (n : ℝ) * Real.log (1 + 1 / q) ≤ (d : ℝ) * Real.log (1 + 2 / q) := by
    have hmul := mul_le_mul_of_nonneg_right hd_log hlog2.le
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
  rw [show 1 + 1 / q = (q + 1) / q by field_simp [hq_pos.ne'],
    show 1 + 2 / q = (q + 2) / q by field_simp [hq_pos.ne'],
    ← Real.log_pow, ← Real.log_pow] at hlog_mul
  have hpow_le : ((q + 1) / q) ^ n ≤ ((q + 2) / q) ^ d :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_mul
  have hn_ge_q1 : q + 1 ≤ (n : ℝ) := by dsimp only [q]; exact_mod_cast hn_low
  have hfrac_le : q ^ 2 / (1 + (q - 1) * (n : ℝ)) ≤ 1 :=
    (div_le_one (by nlinarith)).mpr (by nlinarith)
  have hrhs_le :
      ((q + 1) / q) ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ))) ≤ ((q + 2) / q) ^ (d : ℤ) := by
    rw [zpow_natCast]
    exact (mul_le_mul_of_nonneg_left hfrac_le (by positivity)).trans (by simpa using hpow_le)
  have hlhs_le := (elliptic_prop4_3_ineq_iff hq1 (by omega : 1 ≤ n) (d : ℤ)).mpr hrhs_le
  rw [zpow_natCast, show (n : ℤ) - (d : ℤ) - 2 = ((n - d - 2 : ℕ) : ℤ) by omega,
    zpow_natCast] at hlhs_le
  have hcast : ((1 + Nat.card k ^ (n - d - 2) * (1 + (Nat.card k - 1) * n) : ℕ) : ℝ) ≤ C.card := by
    exact_mod_cast hexp_le
  push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.card k)] at hcast
  exact ⟨C, hC2, hCd, hsum_le, hexp_le, by dsimp only [q] at hlhs_le; linarith⟩

/-- **Proposition 4.3 (`\label{prop:4.3}`, genus-one function field form)**: for $g = 1$,
$q + 1 \le n \le N_1(F / k)$, $d \le n$, and $d \ge n \cdot \ln(1 + 1/q) / \ln(1 + 2/q)$, there
exists a $(q + 1)$-ary code $C_E$ of exact distance $d$ with $|C_E| > (q + 1)^n / (q + 2)^d$. -/
theorem exists_code_elliptic_gt_alphabetRestriction
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1) (hd_high : d ≤ n)
    (hd_log : (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
      Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ)) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ d < (C.card : ℝ) := by
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by positivity
  have hlog1 := Real.log_pos (by linarith [div_pos one_pos hq_pos] : 1 < 1 + 1 / (Nat.card k : ℝ))
  have hlog2 := Real.log_pos (by linarith [div_pos two_pos hq_pos] : 1 < 1 + 2 / (Nat.card k : ℝ))
  have hd_posR : (0 : ℝ) < (d : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) (div_pos hlog1 hlog2)) hd_log
  obtain ⟨C, hC2, hCd, hCgt⟩ := exists_code_of_le_closedPointCount_gt_alphabetRestriction
    hF hex hn_low hn_high (Nat.succ_le_of_lt (Nat.cast_pos.mp hd_posR)) hd_high
    (by rw [hg, Nat.cast_one, sub_self, zero_add]; exact hd_log)
  rw [hg, Nat.add_sub_cancel] at hCgt; exact ⟨C, hC2, hCd, hCgt⟩

/-- **Proposition 4.3 (`\label{prop:4.3}`, Weierstrass curve form)**: specialization to `W`. -/
theorem exists_code_weierstrass_gt_alphabetRestriction
    {k : Type*} [Field k] [Finite k] [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ W.pointCount) (hd_high : d ≤ n)
    (hd_log : (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
      Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ)) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ d < (C.card : ℝ) := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [← closedPointCount_functionField_eq_pointCount W] at hn_high
  exact exists_code_elliptic_gt_alphabetRestriction W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
    hn_low hn_high hd_high hd_log

/-- **Direct comparison against `exists_code_alphabetRestriction` on $(q + 2)$-ary codes**:
restricting `C_base` over `ZMod (Nat.card k + 2)` with $|C_{\mathrm{base}}| \le (q + 2)^{n - d}$
gives `C_res` of size $\ge |C_{\mathrm{base}}| ((q + 1)/(q + 2))^n$, strictly beaten by `C_E`. -/
theorem exists_code_weierstrass_gt_alphabetRestriction_of_code
    {k : Type*} [Field k] [Finite k] [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ W.pointCount) (hd_high : d ≤ n)
    (hd_log : (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
      Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ))
    (C_base : Finset (Fin n → ZMod (Nat.card k + 2)))
    (hC_card : (C_base.card : ℝ) ≤ ((Nat.card k : ℝ) + 2) ^ (n - d))
    (hC_dist : ∀ x ∈ C_base, ∀ y ∈ C_base, x ≠ y → d ≤ hammingDist x y) :
    (∃ (C_res : Finset (Fin n → Option k)) (d' : ℕ), d ≤ d' ∧
      (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n ≤ C_res.card ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y)) ∧
    (∃ C_E : Finset (Fin n → Option k),
      2 ≤ C_E.card ∧ (C_E : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ d < (C_E.card : ℝ) ∧
      (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n < C_E.card) := by
  obtain ⟨C_res, d', hd_le, hres_real, hres_dist⟩ :=
    exists_option_alphabetRestriction k (by omega) C_base hC_dist
  push_cast at hres_real
  obtain ⟨C_E, hCE2, hCE_d, hCE_gt⟩ :=
    exists_code_weierstrass_gt_alphabetRestriction W hn_low hn_high hd_high hd_log
  have hq2_ne : ((Nat.card k : ℝ) + 2) ≠ 0 := by positivity
  have hbase_le : (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n ≤
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ d := by
    refine (mul_le_mul_of_nonneg_right hC_card (by positivity)).trans_eq ?_
    rw [div_pow, show ((Nat.card k : ℝ) + 2) ^ n =
        ((Nat.card k : ℝ) + 2) ^ (n - d) * ((Nat.card k : ℝ) + 2) ^ d by
      rw [← pow_add, Nat.sub_add_cancel hd_high]]
    field_simp [hq2_ne]
  exact ⟨⟨C_res, d', hd_le, hres_real, hres_dist⟩,
    ⟨C_E, hCE2, hCE_d, hCE_gt, hbase_le.trans_lt hCE_gt⟩⟩

/-! ### 2. Remark 1 (lines 590--603): comparison with restricted $(q + a)$-ary MDS codes -/

/-- Algebraic equivalence from Remark 1 (lines 598--600) for $q > 1, q + a > 0, n \ge 1$. -/
theorem elliptic_remark_ineq_iff {q a : ℝ} (hq : 1 < q) (ha : 0 < q + a) {n : ℕ} (hn : 1 ≤ n)
    (d : ℤ) :
    ((q + 1) ^ n / (q + a) ^ (d - 1) ≤ q ^ ((n : ℤ) - d - 2) * (1 + (q - 1) * (n : ℝ))) ↔
      (((q + 1) ^ n * (q + a)) / q ^ n) * (q ^ 2 / (1 + (q - 1) * (n : ℝ))) ≤
        ((q + a) / q) ^ d := by
  have hq_pos : 0 < q := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 1 + (q - 1) * (n : ℝ) := by nlinarith
  have hqd_pos : 0 < q ^ d := zpow_pos hq_pos d
  have hlhs_div : (q + 1) ^ n / (q + a) ^ (d - 1) = ((q + 1) ^ n * (q + a)) / (q + a) ^ d := by
    rw [show (q + a) ^ d = (q + a) ^ (d - 1) * (q + a) by
      rw [← zpow_add_one₀ ha.ne', sub_add_cancel]]
    field_simp [ha.ne']
  have hdecomp : q ^ ((n : ℤ) - d - 2) = q ^ n / (q ^ d * q ^ 2) := by
    rw [show (n : ℤ) - d - 2 = (n : ℤ) + (-d + (-2 : ℤ)) by ring, zpow_add₀ hq_pos.ne',
      zpow_add₀ hq_pos.ne', zpow_natCast, zpow_neg, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
  rw [hlhs_div, hdecomp, div_zpow, div_le_iff₀ (zpow_pos ha d), le_div_iff₀ hqd_pos]
  have hrhs_eq : (q ^ n / (q ^ d * q ^ 2)) * (1 + (q - 1) * (n : ℝ)) * (q + a) ^ d =
      ((q + a) ^ d * q ^ n * (1 + (q - 1) * (n : ℝ))) / (q ^ d * q ^ 2) := by ring
  have hlhs_eq : (((q + 1) ^ n * (q + a)) / q ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ)))) * q ^ d =
      ((q + 1) ^ n * (q + a) * q ^ 2 * q ^ d) / (q ^ n * (1 + (q - 1) * (n : ℝ))) := by
    field_simp [hq_pos.ne', hden_pos.ne']
  rw [hrhs_eq, le_div_iff₀ (mul_pos hqd_pos (pow_pos hq_pos 2)), hlhs_eq,
    div_le_iff₀ (mul_pos (pow_pos hq_pos n) hden_pos)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma two_le_d_and_two_le_a_of_remark_log
    {q : ℕ} (hq2 : 2 ≤ q) {n d a : ℕ} (ha : 1 ≤ a) (hn_low : q + 1 ≤ n) (hd_high : d ≤ n)
    (hd_log : ((n : ℝ) * Real.log (1 + 1 / (q : ℝ)) + Real.log ((q : ℝ) + (a : ℝ))) /
        Real.log (1 + (a : ℝ) / (q : ℝ)) ≤ (d : ℝ)) :
    2 ≤ d ∧ 2 ≤ a ∧ (((q : ℝ) + 1) / (q : ℝ)) ^ n * ((q : ℝ) + (a : ℝ)) ≤
        (((q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog1 := Real.log_pos (by linarith [div_pos one_pos hq_pos] : 1 < 1 + 1 / (q : ℝ))
  have hloga := Real.log_pos (by linarith [div_pos ha_pos hq_pos] : 1 < 1 + (a : ℝ) / (q : ℝ))
  have hlog_lt : Real.log (1 + (a : ℝ) / (q : ℝ)) < Real.log ((q : ℝ) + (a : ℝ)) :=
    Real.log_lt_log (by positivity) (by linarith [div_lt_self ha_pos hq1])
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := ((one_lt_div hloga).mpr
    (by linarith [mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hlog1])).trans_le hd_log
  have hd2 : 2 ≤ d := by exact_mod_cast (show 1 < d by exact_mod_cast hd_gt1)
  have ha2 : 2 ≤ a := by
    rcases eq_or_lt_of_le ha with rfl | ha_gt
    · rw [Nat.cast_one, add_div, mul_div_cancel_right₀ _ hlog1.ne'] at hd_log
      have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_high
      linarith [div_pos (Real.log_pos (by linarith : (1 : ℝ) < (q : ℝ) + 1)) hlog1]
    · exact ha_gt
  have hmul_log := (div_le_iff₀ hloga).mp hd_log
  rw [show 1 + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) by field_simp [hq_pos.ne'],
    show 1 + (a : ℝ) / (q : ℝ) = ((q : ℝ) + (a : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'],
    ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity), ← Real.log_pow] at hmul_log
  exact ⟨hd2, ha2, (Real.log_le_log_iff (by positivity) (by positivity)).mp hmul_log⟩

private lemma exists_ratFunc_goppa_mds {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {n d : ℕ} (hn_K : n ≤ Nat.card K + 1) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ (P : Fin n → Place K (RatFunc K)) (hP : ∀ i, (P i).degree = 1)
      (G : Divisor K (RatFunc K)) (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧ IsMDS (Divisor.goppaEvalCode hP hG) ∧
      Module.finrank K (Divisor.goppaEvalCode hP hG) = n + 1 - d ∧
      (Divisor.goppaEvalCode hP hG : Set (Fin n → K)).hammingMinDist = d := by
  have hF : IsFunctionField K (RatFunc K) := IsFunctionField.ratFunc K
  have hg : genus K (RatFunc K) = 0 := genus_ratFunc K
  have hcnt : closedPointCount K (RatFunc K) 1 = Nat.card K + 1 := by
    have hmax := (isMaximalFunctionField_iff K (RatFunc K)).mp (isMaximalFunctionField_ratFunc K)
    rw [hg, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hmax; exact_mod_cast hmax
  obtain ⟨P, hPinj, hP⟩ := exists_rationalPlaces_embedding hF (hcnt ▸ hn_K)
  obtain ⟨R₁, R₂, -, -, hGdeg, hGcoeff⟩ :=
    exists_constructionDivisor hF isIntegrallyClosedIn_ratFunc
      (le_refl (4 * genus K (RatFunc K) + 3)) ((n - d : ℕ) : ℤ)
  let G : Divisor K (RatFunc K) :=
    ((n - d : ℕ) : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
  have hG : ∀ i, G.coeff (P i) = 0 := fun i ↦ hGcoeff (P i) (hP i)
  have hhigh : Divisor.degree G < Fintype.card (Fin n) := by rw [hGdeg, Fintype.card_fin]; omega
  have hdimZ := Divisor.finrank_goppaEvalCode_of_nonspecial hF isIntegrallyClosedIn_ratFunc
    hPinj hP hG (by rw [hg, hGdeg]; omega) hhigh
  rw [hg, hGdeg] at hdimZ
  have hdim : Module.finrank K (Divisor.goppaEvalCode hP hG) = n + 1 - d := by omega
  have hne_bot : Divisor.goppaEvalCode hP hG ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  obtain ⟨hlow, hup⟩ := Divisor.goppaEvalCode_singleton_sandwich hF hPinj hP hG hne_bot hhigh
  rw [Fintype.card_fin, hg, Nat.cast_zero, sub_zero, hdim] at hlow
  rw [Fintype.card_fin, hdim] at hup
  have hdist : (Divisor.goppaEvalCode hP hG : Set (Fin n → K)).hammingMinDist = d := by omega
  exact ⟨P, hP, G, hG, hPinj,
    (TauCeti.isMDS_def _).mpr ⟨hne_bot, by rw [Fintype.card_fin, hdim, hdist]; omega⟩, hdim, hdist⟩

/-- **Remark 1 (lines 590--603, genus-one function field form)**: for $g = 1, a \ge 1$,
$q + 1 \le n \le N_1(F / k)$, $d \le n$, and
$d \ge [n \cdot \ln(1 + 1/q) + \ln(q + a)] / \ln(1 + a/q)$, constructs $C_E$ of exact distance $d$
with $|C_E| > (q + 1)^n / (q + a)^{d - 1}$. -/
theorem exists_code_elliptic_gt_mds_alphabetRestriction
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d a : ℕ} (ha : 1 ≤ a) (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : n ≤ closedPointCount k F 1) (hd_high : d ≤ n)
    (hd_log : ((n : ℝ) * Real.log (1 + 1 / (Nat.card k : ℝ)) +
      Real.log ((Nat.card k : ℝ) + (a : ℝ))) / Real.log (1 + (a : ℝ) / (Nat.card k : ℝ)) ≤ d) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) < (C.card : ℝ) := by
  obtain ⟨hd2, ha2, hpow_ineq⟩ :=
    two_le_d_and_two_le_a_of_remark_log Finite.one_lt_card ha hn_low hd_high hd_log
  let q : ℝ := (Nat.card k : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt Finite.one_lt_card)
  have hqa_pos : 0 < q + (a : ℝ) := add_pos_of_pos_of_nonneg hq_pos (Nat.cast_nonneg a)
  rcases lt_or_eq_of_le hd_high with hd_lt_n | rfl
  · obtain ⟨C, hC2, hCd, _, hCgtR⟩ := exists_code_of_le_closedPointCount_gt_pow
      hF hex hn_low hn_high hd2 (by rw [hg]; omega)
    rw [hg, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hCgtR
    have hmul := mul_le_mul_of_nonneg_right hpow_ineq
      (div_nonneg (pow_nonneg hq_pos.le n) (pow_nonneg hqa_pos.le d))
    have hlhs : ((q + 1) / q) ^ n * (q + (a : ℝ)) * (q ^ n / (q + (a : ℝ)) ^ d) =
        (q + 1) ^ n / (q + (a : ℝ)) ^ (d - 1) := by
      rw [div_pow, show (q + (a : ℝ)) ^ d = (q + (a : ℝ)) ^ (d - 1) * (q + (a : ℝ)) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
      field_simp [hq_pos.ne', hqa_pos.ne']
    have hrhs : ((q + (a : ℝ)) / q) ^ d * (q ^ n / (q + (a : ℝ)) ^ d) = q ^ (n - d) := by
      rw [div_pow, show q ^ n = q ^ (n - d) * q ^ d by rw [← pow_add, Nat.sub_add_cancel hd_high]]
      field_simp [hq_pos.ne', hqa_pos.ne']
    dsimp only [q] at hmul hlhs hrhs; rw [hlhs, hrhs] at hmul
    exact ⟨C, hC2, hCd, hmul.trans_lt hCgtR⟩
  · let _ : Fintype k := Fintype.ofFinite k
    let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let _ : Nontrivial (Option k) := ⟨none, some 0, by simp⟩
    let C : Finset (Fin d → Option k) := repetitionFinset (Fin d) (Option k)
    have hC_card : C.card = Nat.card k + 1 := by
      rw [card_repetitionFinset, Fintype.card_option, Nat.card_eq_fintype_card]
    have hC_R : (C.card : ℝ) = q + 1 := by dsimp only [q]; exact_mod_cast hC_card
    have ha_R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hpow_lt : ((q + 1) / (q + (a : ℝ))) ^ (d - 1) < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hqa_pos).mpr (by linarith)) (by omega)
    have hrew : (q + 1) ^ d / (q + (a : ℝ)) ^ (d - 1) =
        (q + 1) * ((q + 1) / (q + (a : ℝ))) ^ (d - 1) := by
      rw [show (q + 1) ^ d = (q + 1) * (q + 1) ^ (d - 1) by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)], div_pow, mul_div_assoc]
    refine ⟨C, by rw [hC_card]; linarith [Finite.one_lt_card (α := k)],
      by rw [hammingMinDist_repetitionFinset, Fintype.card_fin], ?_⟩
    dsimp only [q] at hrew hpow_lt hC_R ⊢; rw [hrew, hC_R]; nlinarith

/-- **Remark 1 (Weierstrass curve form)**: specialization to `W : WeierstrassCurve k`. -/
theorem exists_code_weierstrass_gt_mds_alphabetRestriction
    {k : Type*} [Field k] [Finite k] [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
    {n d a : ℕ} (ha : 1 ≤ a) (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ W.pointCount)
    (hd_high : d ≤ n)
    (hd_log : ((n : ℝ) * Real.log (1 + 1 / (Nat.card k : ℝ)) +
      Real.log ((Nat.card k : ℝ) + (a : ℝ))) / Real.log (1 + (a : ℝ) / (Nat.card k : ℝ)) ≤ d) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) < (C.card : ℝ) := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [← closedPointCount_functionField_eq_pointCount W] at hn_high
  exact exists_code_elliptic_gt_mds_alphabetRestriction W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
    ha hn_low hn_high hd_high hd_log

/-- **End-to-end Remark 1 pipeline (compiled lines 591--602)**: for $|K| = q + a$ ($a \ge 1$) and
$q + 1 \le n \le \min(N_1(F / k), |K| + 1)$, constructs an $[n, n + 1 - d, d]$ rational Goppa MDS
code over `RatFunc K`, its $(q + 1)$-ary restriction `C_res`, and an elliptic code `C_E` beating
$(q + 1)^n / (q + a)^{d - 1}$. -/
theorem exists_code_elliptic_gt_rational_goppa_alphabetRestriction
    {k F K : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    [Field K] [Finite K] [DecidableEq K]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d a : ℕ} (ha : 1 ≤ a) (hK : Nat.card K = Nat.card k + a)
    (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hn_K : n ≤ Nat.card K + 1) (hd_high : d ≤ n)
    (hd_log : ((n : ℝ) * Real.log (1 + 1 / (Nat.card k : ℝ)) +
      Real.log ((Nat.card k : ℝ) + (a : ℝ))) / Real.log (1 + (a : ℝ) / (Nat.card k : ℝ)) ≤ d) :
    (∃ (P : Fin n → Place K (RatFunc K)) (hP : ∀ i, (P i).degree = 1)
      (G : Divisor K (RatFunc K)) (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧ IsMDS (Divisor.goppaEvalCode hP hG) ∧
      Module.finrank K (Divisor.goppaEvalCode hP hG) = n + 1 - d ∧
      (Divisor.goppaEvalCode hP hG : Set (Fin n → K)).hammingMinDist = d) ∧
    (∃ (C_res : Finset (Fin n → Option k)) (d' : ℕ), d ≤ d' ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) ≤ (C_res.card : ℝ) ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y)) ∧
    (∃ C_E : Finset (Fin n → Option k),
      2 ≤ C_E.card ∧ (C_E : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) < (C_E.card : ℝ)) := by
  classical
  obtain ⟨hd2, -, -⟩ :=
    two_le_d_and_two_le_a_of_remark_log Finite.one_lt_card ha hn_low hd_high hd_log
  obtain ⟨P, hP, G, hG, hPinj, hMDS, hdim, hdist⟩ :=
    exists_ratFunc_goppa_mds hn_K (by omega) hd_high
  let C_MDS := Divisor.goppaEvalCode hP hG
  let _ : Fintype K := Fintype.ofFinite K
  let _ : NeZero (Nat.card K) := ⟨by linarith [Finite.one_lt_card (α := K)]⟩
  let eK : K ≃ ZMod (Nat.card K) :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Nat.card_eq_fintype_card])
  let C_K : Finset (Fin n → K) := (Set.toFinite (C_MDS : Set (Fin n → K))).toFinset
  let C_ZMod : Finset (Fin n → ZMod (Nat.card K)) := C_K.image (fun c i ↦ eK (c i))
  have hC_ZMod_card : C_ZMod.card = Nat.card K ^ (n + 1 - d) := by
    rw [Finset.card_image_comp_of_injective C_K eK.injective, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq]
    change Nat.card ↥C_MDS = Nat.card K ^ (n + 1 - d)
    rw [Module.natCard_eq_pow_finrank (K := K), hdim]
  have hC_ZMod_dist : ∀ x ∈ C_ZMod, ∀ y ∈ C_ZMod, x ≠ y → d ≤ hammingDist x y := by
    intro x hx y hy hxy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hammingDist_comp (fun _ ↦ eK) (fun _ ↦ eK.injective), ← hdist]
    exact Set.hammingMinDist_le ((Set.Finite.mem_toFinset _).mp hu)
      ((Set.Finite.mem_toFinset _).mp hv) fun h ↦ hxy (congrArg (fun c i ↦ eK (c i)) h)
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  obtain ⟨C_res, d', hd_le, hres_real, hres_dist⟩ :=
    exists_option_alphabetRestriction k (by omega) C_ZMod hC_ZMod_dist
  have hqa_ne : ((Nat.card k : ℝ) + (a : ℝ)) ≠ 0 := by positivity
  have hres_lhs : (C_ZMod.card : ℝ) * (((Nat.card k : ℝ) + 1) / (Nat.card K : ℝ)) ^ n =
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) := by
    rw [hC_ZMod_card, hK]; push_cast; rw [div_pow, show ((Nat.card k : ℝ) + (a : ℝ)) ^ n =
        ((Nat.card k : ℝ) + (a : ℝ)) ^ (n + 1 - d) * ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) by
      rw [← pow_add, show (n + 1 - d) + (d - 1) = n by omega]]; field_simp [hqa_ne]
  rw [hres_lhs] at hres_real
  exact ⟨⟨P, hP, G, hG, hPinj, hMDS, hdim, hdist⟩, ⟨C_res, d', hd_le, hres_real, hres_dist⟩,
    exists_code_elliptic_gt_mds_alphabetRestriction hF hex hg ha hn_low hn_high hd_high hd_log⟩

/-- **Hasse--Weil--Serre maximal-length specialization of Remark 1 (compiled line 595)**: at
$n = q + 1 + \lfloor 2\sqrt{q} \rfloor$ with $\lfloor 2\sqrt{q} \rfloor \le a$ and $|K| = q + a$. -/
theorem exists_code_elliptic_gt_rational_goppa_hasseWeil
    {k F K : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    [Field K] [Finite K] [DecidableEq K]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d a : ℕ} (hn : n = Nat.card k + 1 + Nat.sqrt (4 * Nat.card k))
    (hpts : n ≤ closedPointCount k F 1) (ha : Nat.sqrt (4 * Nat.card k) ≤ a)
    (hK : Nat.card K = Nat.card k + a) (hd_high : d ≤ n)
    (hd_log : ((n : ℝ) * Real.log (1 + 1 / (Nat.card k : ℝ)) +
      Real.log ((Nat.card k : ℝ) + (a : ℝ))) / Real.log (1 + (a : ℝ) / (Nat.card k : ℝ)) ≤ d) :
    Nat.sqrt (4 * Nat.card k) = ⌊2 * Real.sqrt (Nat.card k)⌋₊ ∧
    (∃ (P : Fin n → Place K (RatFunc K)) (hP : ∀ i, (P i).degree = 1)
      (G : Divisor K (RatFunc K)) (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧ IsMDS (Divisor.goppaEvalCode hP hG) ∧
      Module.finrank K (Divisor.goppaEvalCode hP hG) = n + 1 - d ∧
      (Divisor.goppaEvalCode hP hG : Set (Fin n → K)).hammingMinDist = d) ∧
    (∃ (C_res : Finset (Fin n → Option k)) (d' : ℕ), d ≤ d' ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) ≤ (C_res.card : ℝ) ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y)) ∧
    (∃ C_E : Finset (Fin n → Option k),
      2 ≤ C_E.card ∧ (C_E : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + (a : ℝ)) ^ (d - 1) < (C_E.card : ℝ)) := by
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hsqrt_pos : 1 ≤ Nat.sqrt (4 * Nat.card k) := Nat.le_sqrt.mpr (by omega)
  exact ⟨natSqrt_four_mul_eq_floor_two_sqrt (Nat.card k),
    exists_code_elliptic_gt_rational_goppa_alphabetRestriction hF hex hg
      (hsqrt_pos.trans ha) hK (by omega) hpts (by omega) hd_high hd_log⟩

/-! ### 3. Concrete non-vacuity witness on $Y^2 = X^3 + 3X$ over `ZMod 5` -/

section Witness
private abbrev witnessCurveFive : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 3, 0⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma isElliptic_witnessCurveFive : witnessCurveFive.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; decide

private lemma pointCount_witnessCurveFive : witnessCurveFive.pointCount = 10 := by
  rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun P : ZMod 5 × ZMod 5 ↦ P.2 ^ 2 = P.1 ^ 3 + 3 * P.1) fun P ↦ by
      rw [WeierstrassCurve.Affine.equation_iff]; simp), Nat.card_eq_fintype_card]; decide

/-- Concrete non-vacuity witness on `W : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 3, 0⟩`
($q = 5, N(W) = 10, n = 10, a = 4, q + a = 9$ over `GaloisField 3 2`) jointly realizing
Proposition 4.3 at $d = 6$ and Remark 1 (with `[10, 4, 7]` MDS Goppa code) at $d = 7$. -/
theorem exists_code_weierstrass_zmod_five_restriction_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let K₉ := GaloisField 3 2; let _ : DecidableEq K₉ := Classical.decEq _
    let W : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 3, 0⟩
    W.IsElliptic ∧ W.pointCount = 10 ∧
    (∃ C₆ : Finset (Fin 10 → Option (ZMod 5)),
      2 ≤ C₆.card ∧ (C₆ : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 6 ∧
      1 + 5 ^ 2 * (1 + 4 * 10) ≤ C₆.card ∧ (6 : ℝ) ^ 10 / (7 : ℝ) ^ 6 < (C₆.card : ℝ)) ∧
    (∃ (P : Fin 10 → Place K₉ (RatFunc K₉)) (hP : ∀ i, (P i).degree = 1)
      (G : Divisor K₉ (RatFunc K₉)) (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧ IsMDS (Divisor.goppaEvalCode hP hG) ∧
      Module.finrank K₉ (Divisor.goppaEvalCode hP hG) = 4 ∧
      (Divisor.goppaEvalCode hP hG : Set (Fin 10 → K₉)).hammingMinDist = 7) ∧
    (∃ (C_res C₇ : Finset (Fin 10 → Option (ZMod 5))) (d' : ℕ),
      7 ≤ d' ∧ (6 : ℝ) ^ 10 / (9 : ℝ) ^ 6 ≤ (C_res.card : ℝ) ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y) ∧
      2 ≤ C₇.card ∧ (C₇ : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 7 ∧
      (6 : ℝ) ^ 10 / (9 : ℝ) ^ 6 < (C₇.card : ℝ) ∧ (6 : ℝ) ^ 10 / (7 : ℝ) ^ 7 < (C₇.card : ℝ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  let _ : witnessCurveFive.IsElliptic := isElliptic_witnessCurveFive
  have hEll_aff : witnessCurveFive.toAffine.IsElliptic := inferInstance
  have hcard5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have hcard9 : Nat.card (GaloisField 3 2) = 9 := by rw [GaloisField.card 3 2 (by decide)]; norm_num
  have hpts10 : closedPointCount (ZMod 5) witnessCurveFive.toAffine.FunctionField 1 = 10 := by
    rw [closedPointCount_functionField_eq_pointCount, pointCount_witnessCurveFive]
  have hlog6 : (10 : ℝ) * (Real.log (1 + 1 / (Nat.card (ZMod 5) : ℝ)) /
      Real.log (1 + 2 / (Nat.card (ZMod 5) : ℝ))) ≤ (6 : ℝ) := by
    rw [hcard5, Nat.cast_ofNat]; have hpow := Real.log_le_log (by positivity)
      (by norm_num : (1 + 1 / (5 : ℝ)) ^ 10 ≤ (7 / 5) ^ 6)
    rw [Real.log_pow, Real.log_pow, show (7 / 5 : ℝ) = 1 + 2 / 5 by norm_num] at hpow
    rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num))]; simpa using hpow
  obtain ⟨C₆, hC₆_2, hC₆_d, -, hC₆_nat, hC₆_gt⟩ := exists_code_elliptic_shell_prop4_3
    witnessCurveFive.toAffine.isFunctionField
    witnessCurveFive.toAffine.isIntegrallyClosedIn_functionField
    witnessCurveFive.toAffine.genus_functionField (n := 10) (d := 6)
    (by rw [hcard5]; decide) (by rw [hpts10]) (by decide) (by decide) hlog6
  rw [hcard5] at hC₆_nat hC₆_gt
  have hsqrt20 : Nat.sqrt (4 * 5) = 4 := by
    have h4 : 4 ≤ Nat.sqrt (4 * 5) := Nat.le_sqrt.mpr (by decide)
    have h5 : ¬ 5 ≤ Nat.sqrt (4 * 5) := by rw [Nat.le_sqrt]; decide
    omega
  have hlog7 : ((10 : ℝ) * Real.log (1 + 1 / (Nat.card (ZMod 5) : ℝ)) +
      Real.log ((Nat.card (ZMod 5) : ℝ) + (4 : ℝ))) /
      Real.log (1 + (4 : ℝ) / (Nat.card (ZMod 5) : ℝ)) ≤ (7 : ℝ) := by
    rw [hcard5]; push_cast; have hpow := Real.log_le_log (by positivity)
      (by norm_num : (1 + 1 / (5 : ℝ)) ^ 10 * (5 + 4) ≤ (1 + 4 / (5 : ℝ)) ^ 7)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hpow
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; simpa using hpow
  obtain ⟨-, hMDS_ex, ⟨C_res, d', hd', hCres_ge, hCres_dist⟩, ⟨C₇, hC₇_2, hC₇_d, hC₇_gt9⟩⟩ :=
    exists_code_elliptic_gt_rational_goppa_hasseWeil (K := GaloisField 3 2)
      witnessCurveFive.toAffine.isFunctionField
      witnessCurveFive.toAffine.isIntegrallyClosedIn_functionField
      witnessCurveFive.toAffine.genus_functionField (n := 10) (d := 7) (a := 4)
      (by rw [hcard5, hsqrt20]) (by rw [hpts10]) (by rw [hcard5, hsqrt20])
      (by rw [hcard9, hcard5]) (by decide) hlog7
  rw [hcard5] at hCres_ge hC₇_gt9
  have h9 : (6 : ℝ) ^ 10 / (9 : ℝ) ^ 6 < (C₇.card : ℝ) := by convert hC₇_gt9 using 2 <;> norm_num
  exact ⟨isElliptic_witnessCurveFive, pointCount_witnessCurveFive,
    ⟨C₆, hC₆_2, hC₆_d, hC₆_nat, by convert hC₆_gt using 2 <;> norm_num⟩, hMDS_ex,
    ⟨C_res, C₇, d', hd', by convert hCres_ge using 2 <;> norm_num, hCres_dist, hC₇_2, hC₇_d, h9,
      by linarith [show (6 : ℝ) ^ 10 / (7 : ℝ) ^ 7 ≤ (6 : ℝ) ^ 10 / (9 : ℝ) ^ 6 by norm_num]⟩⟩

end Witness
end Papers.arxiv_2208_14569
