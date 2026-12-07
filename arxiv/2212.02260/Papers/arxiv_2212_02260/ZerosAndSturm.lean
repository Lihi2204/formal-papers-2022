module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2212_02260.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complementary Romanovski–Routh Polynomials: Real Zeros and Sturm–Liouville Form

This module establishes the real-zero, interlacing, and Sturm–Liouville properties of the
complementary Romanovski–Routh (CRR) polynomials $\mathcal{P}_n(b; x)$ and their $k$-th
associated counterparts $\mathcal{P}_n^{(k)}(b; x)$ for $b = \lambda + i\eta$ ($\lambda > 0$,
$\eta \in \mathbb{R}$):

1. **Real simple zeros and interlacing**: splitting over $\mathbb{R}$, simplicity of all zeros,
   ascending zero enumerations `assocCrrZero` and `crrZero`, strict interlacing between degrees
   $n$ and $n + 1$, and reflection symmetry under $\eta \mapsto -\eta$.
2. **Sturm–Liouville transformation**: angular zeros $\theta_{n,j}^{(\eta,\lambda)} = \arctan
   x_{n,j}^{(\eta,\lambda)} \in (-\pi/2, \pi/2)$, potential $\Lambda_n(\theta)$, and
   quasi-derivative solution $v_n(\theta) = e^{\eta\theta}\cos(\theta)^{n+\lambda}
   \mathcal{P}_n(b; \tan\theta)$ solving `ODE.IsSturmLiouvilleSolOn` on every compact subinterval
   of $(-\pi/2, \pi/2)$.

## Main declarations

* `splits_assocCrrPoly`, `nodup_roots_assocCrrPoly`, `card_roots_toFinset_assocCrrPoly`,
  `assocCrrZero`, `assocCrrZero_def`, `crrZero`, `crrZero_def`, `strictMono_assocCrrZero`,
  `eval_assocCrrZero`, `mem_roots_assocCrrPoly_iff_exists_assocCrrZero`,
  `derivative_eval_assocCrrZero_ne_zero`, `assocCrrZero_interlace`, `crrZero_neg_eta`.
* `crrThetaZero`, `crrThetaZero_def`, `neg_pi_div_two_lt_crrThetaZero`,
  `crrThetaZero_lt_pi_div_two`, `strictMono_crrThetaZero`, `tan_crrThetaZero`,
  `crrSturmPotential`, `crrSturmPotential_def`, `crrSturmSol`, `crrSturmSol_def`,
  `continuousOn_crrSturmPotential`, `hasDerivAt_crrSturmSol`, `hasDerivAt_deriv_crrSturmSol`,
  `isSturmLiouvilleSolOn_crrSturmSol`, `crrSturmSol_eq_zero_iff`, `crrSturmSol_nontrivial`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v3`):
  - Section 2: simple real zeros and interlacing of CRR polynomials
    (`crrZero`, `crrZero_interlace`).
  - Section 3, Eqs. (3.2)–(3.3): `crrThetaZero`, `crrSturmPotential`, `crrSturmSol`,
    `isSturmLiouvilleSolOn_crrSturmSol`.
  - Section 3, proof of Corollary 3.3.1: `assocCrrZero`,
    `assocCrrZero_interlace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Finset Polynomial
open scoped Nat Topology

/-! ### 6. Real Simple Zeros and Strict Interlacing -/

section RealZerosAndInterlacing

private lemma exists_gt_eval_pos_of_leadingCoeff_pos (p : ℝ[X]) (hdeg : 0 < p.natDegree)
    (hlead : 0 < p.leadingCoeff) (M : ℝ) : ∃ b > M, 0 < p.eval b := by
  set S : ℝ := ∑ k ∈ Finset.range p.natDegree, |p.coeff k|
  have hS_nonneg : 0 ≤ S / p.leadingCoeff :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hlead.le
  set b : ℝ := max (M + 1) (S / p.leadingCoeff + 1)
  have hbM : M < b := by linarith [le_max_left (M + 1) (S / p.leadingCoeff + 1)]
  have hb1 : 1 ≤ b := by linarith [le_max_right (M + 1) (S / p.leadingCoeff + 1)]
  have hb_gt : S / p.leadingCoeff < b := by
    linarith [le_max_right (M + 1) (S / p.leadingCoeff + 1)]
  refine ⟨b, hbM, ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ _ p.natDegree, coeff_natDegree]
  have hlow_le :
      |∑ k ∈ Finset.range p.natDegree, p.coeff k * b ^ k| ≤ S * b ^ (p.natDegree - 1) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : k ≤ p.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ b)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 hk_le) (abs_nonneg _)
  have hlow_ge : -(S * b ^ (p.natDegree - 1)) ≤ ∑ k ∈ Finset.range p.natDegree, p.coeff k * b ^ k :=
    (abs_le.mp hlow_le).1
  have hpow_pos : 0 < b ^ (p.natDegree - 1) := pow_pos (by linarith) _
  have hlead_mul : S < p.leadingCoeff * b := by linarith [(div_lt_iff₀ hlead).mp hb_gt]
  have htop_eq : p.leadingCoeff * b ^ p.natDegree =
      (p.leadingCoeff * b) * b ^ (p.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hdeg, pow_add, pow_one]
    ring
  nlinarith

private lemma exists_lt_eval_sign_of_leadingCoeff_pos (p : ℝ[X]) (hdeg : 0 < p.natDegree)
    (hlead : 0 < p.leadingCoeff) (M : ℝ) :
    ∃ a < M, 0 < (-1 : ℝ) ^ p.natDegree * p.eval a := by
  let q : ℝ[X] := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X)
  have hc_ne : (-1 : ℝ) ^ p.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq_deg : q.natDegree = p.natDegree := by
    rw [natDegree_mul (C_ne_zero.mpr hc_ne) (by
      intro h; have h' := congrArg natDegree h; rw [natDegree_comp, natDegree_neg, natDegree_X,
        mul_one, natDegree_zero] at h'; omega),
      natDegree_C, zero_add, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hq_lead : q.leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp), leadingCoeff_neg,
      leadingCoeff_X]
    have hsq : (-1 : ℝ) ^ p.natDegree * (-1 : ℝ) ^ p.natDegree = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, mul_comm _ p.leadingCoeff, mul_assoc, hsq, mul_one]
  obtain ⟨b, hb_gt, hqb⟩ := exists_gt_eval_pos_of_leadingCoeff_pos q
    (hq_deg ▸ hdeg) (hq_lead ▸ hlead) (-M)
  refine ⟨-b, by linarith, ?_⟩
  simpa [q] using hqb

private lemma sign_eval_of_interlace {P : ℝ[X]} {m : ℕ}
    (hP_splits : P.Splits) (hP_nodup : P.roots.Nodup) (hP_lead : 0 < P.leadingCoeff)
    (q : Fin m → ℝ) (hq_mono : StrictMono q) (hq_mem : ∀ i : Fin m, q i ∈ P.roots)
    (hq_card : P.roots.toFinset.card = m)
    (r : Fin (m + 1) → ℝ) (hr_mono : StrictMono r)
    (h_inter : ∀ i : Fin m, r i.castSucc < q i ∧ q i < r i.succ) :
    ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * P.eval (r j) := by
  have hroots_eq : P.roots.toFinset = Finset.univ.image q := by
    symm
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ ↦ Multiset.mem_toFinset.mpr (hq_mem i)) ?_
    rw [Finset.card_image_of_injective _ hq_mono.injective, Finset.card_fin, hq_card]
  have hprod_eq : (P.roots.map (fun a ↦ X - C a)).prod = ∏ i : Fin m, (X - C (q i)) := by
    have hval : P.roots = P.roots.toFinset.val :=
      ((Multiset.toFinset_val P.roots).trans hP_nodup.dedup).symm
    rw [hval, hroots_eq, ← Finset.prod_eq_multiset_prod,
      Finset.prod_image (fun a _ b _ hab ↦ hq_mono.injective hab)]
  intro j
  have heval : P.eval (r j) = P.leadingCoeff * ∏ i : Fin m, (r j - q i) := by
    conv_lhs => rw [hP_splits.eq_prod_roots, hprod_eq]
    rw [eval_mul, eval_C, eval_prod]; simp
  let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ j.val ≤ i.val)
  have hs_card : s.card = m - j.val := by
    have hbij : s = (Finset.Ico j.val m).attach.image
        (fun t ↦ (⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ : Fin m)) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
      exact ⟨fun hij ↦ ⟨i.val, ⟨hij, i.isLt⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨hjt, _⟩, hEq⟩ ↦ hEq ▸ hjt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)),
      Finset.card_attach, Nat.card_Ico]
  have hterm : ∀ i : Fin m, r j - q i = (if i ∈ s then (-1 : ℝ) else 1) * |r j - q i| := by
    intro i
    by_cases hi : i ∈ s
    · have hij : j.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hlt : r j < q i :=
        lt_of_le_of_lt (hr_mono.monotone (Fin.le_def.mpr hij)) (h_inter i).1
      rw [ite_eq_left hi, abs_of_neg (sub_neg.mpr hlt)]; ring
    · have hij : i.val < j.val :=
        Nat.lt_of_not_ge (fun h ↦ hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩))
      have hlt : q i < r j :=
        lt_of_lt_of_le (h_inter i).2 (hr_mono.monotone (Fin.le_def.mpr hij))
      rw [ite_eq_right hi, abs_of_pos (sub_pos.mpr hlt), one_mul]
  have hite : (∏ i : Fin m, if i ∈ s then (-1 : ℝ) else 1) = (-1 : ℝ) ^ s.card := by simp
  have hprod_sign :
      ∏ i : Fin m, (r j - q i) = (-1 : ℝ) ^ (m - j.val) * ∏ i : Fin m, |r j - q i| := by
    calc
      ∏ i : Fin m, (r j - q i)
        = ∏ i : Fin m, ((if i ∈ s then (-1 : ℝ) else 1) * |r j - q i|) :=
            Finset.prod_congr rfl fun i _ ↦ hterm i
      _ = (∏ i : Fin m, if i ∈ s then (-1 : ℝ) else 1) * (∏ i : Fin m, |r j - q i|) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (m - j.val) * ∏ i : Fin m, |r j - q i| := by rw [hite, hs_card]
  have habs_pos : 0 < ∏ i : Fin m, |r j - q i| := by
    refine Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
    rcases lt_or_ge i.val j.val with hij | hij
    · exact (lt_of_lt_of_le (h_inter i).2 (hr_mono.monotone (Fin.le_def.mpr hij))).ne'
    · exact (lt_of_le_of_lt (hr_mono.monotone (Fin.le_def.mpr hij)) (h_inter i).1).ne
  rw [heval, hprod_sign]
  have hsq : (-1 : ℝ) ^ (m - j.val) * (-1 : ℝ) ^ (m - j.val) = 1 := by
    rw [← mul_pow]; norm_num
  have hpos := mul_pos hP_lead habs_pos
  calc
    (-1 : ℝ) ^ (m - j.val) * (P.leadingCoeff * ((-1 : ℝ) ^ (m - j.val) * ∏ i : Fin m, |r j - q i|))
      = ((-1 : ℝ) ^ (m - j.val) * (-1 : ℝ) ^ (m - j.val)) *
          (P.leadingCoeff * ∏ i : Fin m, |r j - q i|) := by ring
    _ = P.leadingCoeff * ∏ i : Fin m, |r j - q i| := by rw [hsq, one_mul]
    _ > 0 := hpos

private lemma ivt_of_opposite_signed_signs {P : ℝ[X]} {a b : ℝ} (hab : a < b) {s : ℕ}
    (ha : 0 < (-1 : ℝ) ^ (s + 1) * P.eval a) (hb : 0 < (-1 : ℝ) ^ s * P.eval b) :
    ∃ c ∈ Set.Ioo a b, P.eval c = 0 := by
  rcases neg_one_pow_eq_or ℝ s with hs | hs
  · have ha_neg : P.eval a < 0 := by
      rw [pow_succ, hs, one_mul, neg_one_mul, neg_pos] at ha; exact ha
    have hb_pos : 0 < P.eval b := by rwa [hs, one_mul] at hb
    exact intermediate_value_Ioo hab.le P.continuous.continuousOn ⟨ha_neg, hb_pos⟩
  · have ha_pos : 0 < P.eval a := by
      rw [pow_succ, hs, neg_one_mul, neg_neg, one_mul] at ha; exact ha
    have hb_neg : P.eval b < 0 := by
      rw [hs, neg_one_mul, neg_pos] at hb; exact hb
    exact intermediate_value_Ioo' hab.le P.continuous.continuousOn ⟨hb_neg, ha_pos⟩

private lemma assocCrrPoly_roots_and_interlace_aux (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    (n : ℕ) :
    ((assocCrrPoly k lam eta n).Splits ∧
      (assocCrrPoly k lam eta n).roots.Nodup ∧
      (assocCrrPoly k lam eta n).roots.toFinset.card = n) ∧
    (∀ m : ℕ, n = m + 1 →
      ∀ (h1 : (assocCrrPoly k lam eta (m + 1)).roots.toFinset.card = m + 1)
        (h0 : (assocCrrPoly k lam eta m).roots.toFinset.card = m)
        (j : Fin m),
        (assocCrrPoly k lam eta (m + 1)).roots.toFinset.orderEmbOfFin h1 j.castSucc <
          (assocCrrPoly k lam eta m).roots.toFinset.orderEmbOfFin h0 j ∧
        (assocCrrPoly k lam eta m).roots.toFinset.orderEmbOfFin h0 j <
          (assocCrrPoly k lam eta (m + 1)).roots.toFinset.orderEmbOfFin h1 j.succ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨⟨Splits.one, ?_, by simp⟩, fun m hm ↦ by omega⟩
    simp [assocCrrPoly_zero]
  | one =>
    have h1 : (assocCrrPoly k lam eta 1).roots.toFinset.card = 1 := by simp
    have hnd1 : (assocCrrPoly k lam eta 1).roots.Nodup := by
      simp [assocCrrPoly_one, roots_X_sub_C]
    refine ⟨⟨Splits.X_sub_C _, hnd1, h1⟩, fun m hm _ _ j ↦ ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0; exact Fin.elim0 j
  | more m ih0 ih1 =>
    obtain ⟨⟨hsp0, hnd0, hcard0⟩, _⟩ := ih0
    obtain ⟨⟨hsp1, hnd1, hcard1⟩, hinter1⟩ := ih1
    let P0 := assocCrrPoly k lam eta m
    let P1 := assocCrrPoly k lam eta (m + 1)
    let P2 := assocCrrPoly k lam eta (m + 2)
    let r : Fin (m + 1) → ℝ := P1.roots.toFinset.orderEmbOfFin hcard1
    let q : Fin m → ℝ := P0.roots.toFinset.orderEmbOfFin hcard0
    have hinter_prev : ∀ i : Fin m, r i.castSucc < q i ∧ q i < r i.succ :=
      hinter1 m rfl hcard1 hcard0
    have hsign0 : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * P0.eval (r j) :=
      sign_eval_of_interlace hsp0 hnd0 (leadingCoeff_assocCrrPoly_pos k hlam eta m)
        q (P0.roots.toFinset.orderEmbOfFin hcard0).strictMono
        (fun i ↦ Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard0 i)) hcard0
        r (P1.roots.toFinset.orderEmbOfFin hcard1).strictMono hinter_prev
    have hr_root : ∀ j : Fin (m + 1), P1.eval (r j) = 0 := fun j ↦
      (mem_roots (assocCrrPoly_ne_zero k hlam eta (m + 1))).mp
        (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard1 j))
    have hsign2 : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m + 1 - j.val) * P2.eval (r j) := by
      intro j
      have hev : P2.eval (r j) =
          -(crrCoeffD lam (k + m + 1) * (r j ^ 2 + 1) * P0.eval (r j)) := by
        simp only [P2, P1, P0, assocCrrPoly_succ_succ, eval_sub, eval_mul, eval_C, eval_add,
          eval_pow, eval_X, eval_one, hr_root j]; ring
      have hd_pos : 0 < crrCoeffD lam (k + m + 1) := crrCoeffD_pos hlam (by omega)
      have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      rw [hev, show m + 1 - j.val = (m - j.val) + 1 by omega, pow_succ]
      have hpos := mul_pos (mul_pos hd_pos (by positivity : 0 < r j ^ 2 + 1)) (hsign0 j)
      linear_combination hpos
    have hP2_deg : P2.natDegree = m + 2 := natDegree_assocCrrPoly k hlam eta (m + 2)
    have hP2_lead : 0 < P2.leadingCoeff := leadingCoeff_assocCrrPoly_pos k hlam eta (m + 2)
    obtain ⟨al, hal_lt, hal_sign⟩ := exists_lt_eval_sign_of_leadingCoeff_pos P2
      (hP2_deg ▸ Nat.succ_pos _) hP2_lead (r 0)
    obtain ⟨cl, hcl_Ioo, hcl_root⟩ := ivt_of_opposite_signed_signs hal_lt
      (hP2_deg ▸ hal_sign) (hsign2 0)
    have hmid : ∀ i : Fin m, ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ), P2.eval c = 0 := by
      intro i
      have hi_lt : r i.castSucc < r i.succ :=
        (P1.roots.toFinset.orderEmbOfFin hcard1).strictMono i.castSucc_lt_succ
      have hi_le : i.val ≤ m := Nat.le_of_lt i.isLt
      have ha_s : 0 < (-1 : ℝ) ^ ((m - i.val) + 1) * P2.eval (r i.castSucc) := by
        have hidx : (m - i.val) + 1 = m + 1 - (i.castSucc : ℕ) := by simp; omega
        rw [hidx]; exact hsign2 i.castSucc
      have hb_s : 0 < (-1 : ℝ) ^ (m - i.val) * P2.eval (r i.succ) := by
        have hidx : m - i.val = m + 1 - (i.succ : ℕ) := by simp
        rw [hidx]; exact hsign2 i.succ
      exact ivt_of_opposite_signed_signs hi_lt ha_s hb_s
    choose cm hcm_Ioo hcm_root using hmid
    obtain ⟨br, hbr_gt, hbr_pos⟩ := exists_gt_eval_pos_of_leadingCoeff_pos P2
      (hP2_deg ▸ Nat.succ_pos _) hP2_lead (r (Fin.last m))
    have hlast_sign : 0 < (-1 : ℝ) ^ 1 * P2.eval (r (Fin.last m)) := by
      have hidx : (1 : ℕ) = m + 1 - (Fin.last m : ℕ) := by simp
      rw [hidx]; exact hsign2 (Fin.last m)
    have hbr_s : 0 < (-1 : ℝ) ^ 0 * P2.eval br := by rw [pow_zero, one_mul]; exact hbr_pos
    obtain ⟨cr, hcr_Ioo, hcr_root⟩ := ivt_of_opposite_signed_signs hbr_gt hlast_sign hbr_s
    let s : Fin (m + 2) → ℝ := Fin.cons cl (Fin.snoc cm cr)
    have hs_left : ∀ j : Fin (m + 1), s j.castSucc < r j := fun j ↦
      Fin.cases (by simpa [s] using hcl_Ioo.2)
        (fun i ↦ by rw [← Fin.succ_castSucc]; simpa [s] using (hcm_Ioo i).2) j
    have hs_right : ∀ j : Fin (m + 1), r j < s j.succ := fun j ↦
      Fin.lastCases (by simpa [s] using hcr_Ioo.1)
        (fun i ↦ by simpa [s] using (hcm_Ioo i).1) j
    have hs_mono : StrictMono s :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ lt_trans (hs_left j) (hs_right j)
    have hP2_ne : P2 ≠ 0 := assocCrrPoly_ne_zero k hlam eta (m + 2)
    have hs_mem : ∀ j : Fin (m + 2), s j ∈ P2.roots.toFinset := fun j ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP2_ne, IsRoot.def]
      exact Fin.cases (by simpa [s] using hcl_root)
        (Fin.lastCases (by simpa [s] using hcr_root) (fun i ↦ by simpa [s] using hcm_root i)) j
    have hcard_ge : m + 2 ≤ P2.roots.toFinset.card := by
      have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (m + 2)))) s
        (fun j _ ↦ hs_mem j) (fun _ _ _ _ hab ↦ hs_mono.injective hab)
      simpa only [Finset.card_univ, Fintype.card_fin] using hle
    have hcard_le1 : P2.roots.toFinset.card ≤ P2.roots.card := Multiset.toFinset_card_le _
    have hcard_le2 : P2.roots.card ≤ m + 2 := hP2_deg ▸ card_roots' P2
    have hcard2 : P2.roots.toFinset.card = m + 2 := by omega
    have hroots_card2 : P2.roots.card = m + 2 := by omega
    refine ⟨⟨splits_iff_card_roots.mpr (hroots_card2.trans hP2_deg.symm),
      Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard2.trans hroots_card2.symm), hcard2⟩, ?_⟩
    intro m' hm' h1' h0' j
    have hm_eq : m' = m + 1 := by omega
    subst hm_eq
    have hs_eq : ∀ idx : Fin (m + 2),
        s idx = P2.roots.toFinset.orderEmbOfFin h1' idx := fun idx ↦
      congrFun (Finset.orderEmbOfFin_unique h1' hs_mem hs_mono) idx
    have hr_eq : ∀ idx : Fin (m + 1),
        r idx = P1.roots.toFinset.orderEmbOfFin h0' idx := fun idx ↦
      congrFun (Finset.orderEmbOfFin_unique h0'
        (fun i ↦ Finset.orderEmbOfFin_mem P1.roots.toFinset hcard1 i)
        (P1.roots.toFinset.orderEmbOfFin hcard1).strictMono) idx
    rw [← hs_eq j.castSucc, ← hs_eq j.succ, ← hr_eq j]
    exact ⟨hs_left j, hs_right j⟩

/-- `assocCrrPoly k lam eta n` splits completely over `ℝ` for `0 < lam`. -/
theorem splits_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).Splits :=
  (assocCrrPoly_roots_and_interlace_aux k hlam eta n).1.1

/-- All real roots of `assocCrrPoly k lam eta n` are simple (`Nodup`) for `0 < lam`. -/
theorem nodup_roots_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).roots.Nodup :=
  (assocCrrPoly_roots_and_interlace_aux k hlam eta n).1.2.1

/-- `assocCrrPoly k lam eta n` has `n` distinct real roots for `0 < lam`. -/
theorem card_roots_toFinset_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).roots.toFinset.card = n :=
  (assocCrrPoly_roots_and_interlace_aux k hlam eta n).1.2.2

/-- Ascending enumeration of the $n$ real simple zeros of `assocCrrPoly k lam eta n` (defaulting
to `0` outside the $\lambda > 0$ regime). -/
def assocCrrZero (k : ℕ) (lam eta : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  if h : (assocCrrPoly k lam eta n).roots.toFinset.card = n then
    (assocCrrPoly k lam eta n).roots.toFinset.orderEmbOfFin h j
  else 0

/-- Definitional unfolding of `assocCrrZero`. -/
theorem assocCrrZero_def (k : ℕ) (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    assocCrrZero k lam eta n j =
      if h : (assocCrrPoly k lam eta n).roots.toFinset.card = n then
        (assocCrrPoly k lam eta n).roots.toFinset.orderEmbOfFin h j
      else 0 := rfl

/-- Ascending enumeration $x_{n, j+1}^{(\eta, \lambda)}$ ($0 \le j < n$) of the real simple zeros
of `crrPoly lam eta n`. -/
def crrZero (lam eta : ℝ) (n : ℕ) (j : Fin n) : ℝ := assocCrrZero 0 lam eta n j

/-- Definitional unfolding of `crrZero`. -/
theorem crrZero_def (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    crrZero lam eta n j = assocCrrZero 0 lam eta n j := rfl

private lemma assocCrrZero_eq_orderEmbOfFin (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) :
    assocCrrZero k lam eta n j =
      (assocCrrPoly k lam eta n).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_assocCrrPoly k hlam eta n) j := by
  have hcard := card_roots_toFinset_assocCrrPoly k hlam eta n
  rw [assocCrrZero_def]; split_ifs; rfl

/-- Strict monotonicity of `assocCrrZero k lam eta n` in `j : Fin n` for `0 < lam`. -/
theorem strictMono_assocCrrZero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    StrictMono (assocCrrZero k lam eta n) := by
  intro i j hij
  rw [assocCrrZero_eq_orderEmbOfFin k hlam eta n i, assocCrrZero_eq_orderEmbOfFin k hlam eta n j]
  exact ((assocCrrPoly k lam eta n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_assocCrrPoly k hlam eta n)).strictMono hij

/-- Every `assocCrrZero k lam eta n j` is a zero of `assocCrrPoly k lam eta n` for `0 < lam`. -/
@[simp]
theorem eval_assocCrrZero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (j : Fin n) :
    (assocCrrPoly k lam eta n).eval (assocCrrZero k lam eta n j) = 0 := by
  rw [assocCrrZero_eq_orderEmbOfFin k hlam eta n j]
  exact ((mem_roots (assocCrrPoly_ne_zero k hlam eta n)).mp
    (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ j))).eq_zero

/-- Characterization of `(assocCrrPoly k lam eta n).roots` via `assocCrrZero k lam eta n`. -/
theorem mem_roots_assocCrrPoly_iff_exists_assocCrrZero (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (eta : ℝ) {n : ℕ} {x : ℝ} :
    x ∈ (assocCrrPoly k lam eta n).roots ↔ ∃ j : Fin n, assocCrrZero k lam eta n j = x := by
  constructor
  · intro hx
    have hx' : x ∈ ((assocCrrPoly k lam eta n).roots.toFinset : Set ℝ) :=
      Multiset.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin _ (card_roots_toFinset_assocCrrPoly k hlam eta n)] at hx'
    rcases hx' with ⟨j, rfl⟩
    exact ⟨j, assocCrrZero_eq_orderEmbOfFin k hlam eta n j⟩
  · rintro ⟨j, rfl⟩
    rw [assocCrrZero_eq_orderEmbOfFin k hlam eta n j]
    exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ j)

/-- Simplicity of `assocCrrZero k lam eta n j`: the derivative does not vanish at any zero. -/
theorem derivative_eval_assocCrrZero_ne_zero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    (n : ℕ) (j : Fin n) :
    (assocCrrPoly k lam eta n).derivative.eval (assocCrrZero k lam eta n j) ≠ 0 := by
  have hsep : (assocCrrPoly k lam eta n).Separable :=
    (nodup_roots_iff_of_splits (assocCrrPoly_ne_zero k hlam eta n)
      (splits_assocCrrPoly k hlam eta n)).mp (nodup_roots_assocCrrPoly k hlam eta n)
  simpa using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ)
    (by simpa using eval_assocCrrZero k hlam eta n j)

/-- Strict interlacing of zeros between `assocCrrPoly k lam eta n` and
`assocCrrPoly k lam eta (n + 1)` for `0 < lam`. -/
theorem assocCrrZero_interlace (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) :
    assocCrrZero k lam eta (n + 1) j.castSucc < assocCrrZero k lam eta n j ∧
      assocCrrZero k lam eta n j < assocCrrZero k lam eta (n + 1) j.succ := by
  rw [assocCrrZero_eq_orderEmbOfFin k hlam eta (n + 1) j.castSucc,
    assocCrrZero_eq_orderEmbOfFin k hlam eta n j,
    assocCrrZero_eq_orderEmbOfFin k hlam eta (n + 1) j.succ]
  exact (assocCrrPoly_roots_and_interlace_aux k hlam eta (n + 1)).2 n rfl
    (card_roots_toFinset_assocCrrPoly k hlam eta (n + 1))
    (card_roots_toFinset_assocCrrPoly k hlam eta n) j

/-- Reflection symmetry of `assocCrrZero` under $\eta \mapsto -\eta$:
`assocCrrZero k lam (-eta) n j = -assocCrrZero k lam eta n (Fin.rev j)`. -/
theorem assocCrrZero_neg_eta (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) :
    assocCrrZero k lam (-eta) n j = -assocCrrZero k lam eta n (Fin.rev j) := by
  have hf_mem : ∀ i : Fin n,
      -assocCrrZero k lam eta n (Fin.rev i) ∈ (assocCrrPoly k lam (-eta) n).roots.toFinset := by
    intro i
    rw [Multiset.mem_toFinset, mem_roots (assocCrrPoly_ne_zero k hlam (-eta) n), IsRoot.def,
      assocCrrPoly_neg_eta, eval_smul, eval_comp, eval_neg, eval_X, neg_neg,
      eval_assocCrrZero k hlam eta n (Fin.rev i), smul_zero]
  have hf_mono : StrictMono (fun i : Fin n ↦ -assocCrrZero k lam eta n (Fin.rev i)) :=
    fun a b hab ↦ neg_lt_neg (strictMono_assocCrrZero k hlam eta n (Fin.rev_lt_rev.mpr hab))
  have huniq := Finset.orderEmbOfFin_unique
    (card_roots_toFinset_assocCrrPoly k hlam (-eta) n) hf_mem hf_mono
  rw [assocCrrZero_eq_orderEmbOfFin k hlam (-eta) n j]
  exact (congrFun huniq j).symm

/-- Reflection symmetry of `crrZero` under $\eta \mapsto -\eta$:
$x_{n, j+1}^{(-\eta, \lambda)} = -x_{n, n-j}^{(\eta, \lambda)}$. -/
theorem crrZero_neg_eta {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (j : Fin n) :
    crrZero lam (-eta) n j = -crrZero lam eta n (Fin.rev j) := assocCrrZero_neg_eta 0 hlam eta n j

/-- Strict monotonicity of `crrZero lam eta n` in `j : Fin n` for `0 < lam`. -/
theorem strictMono_crrZero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    StrictMono (crrZero lam eta n) := strictMono_assocCrrZero 0 hlam eta n

/-- Every `crrZero lam eta n j` is a root of `crrPoly lam eta n` for `0 < lam`. -/
@[simp]
theorem eval_crrZero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (j : Fin n) :
    (crrPoly lam eta n).eval (crrZero lam eta n j) = 0 := eval_assocCrrZero 0 hlam eta n j

/-- Characterization of `(crrPoly lam eta n).roots` via `crrZero lam eta n`. -/
theorem mem_roots_crrPoly_iff_exists_crrZero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} {x : ℝ} :
    x ∈ (crrPoly lam eta n).roots ↔ ∃ j : Fin n, crrZero lam eta n j = x :=
  mem_roots_assocCrrPoly_iff_exists_assocCrrZero 0 hlam eta

/-- Simplicity of `crrZero lam eta n j`: the derivative does not vanish at any zero. -/
theorem derivative_eval_crrZero_ne_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) :
    (crrPoly lam eta n).derivative.eval (crrZero lam eta n j) ≠ 0 :=
  derivative_eval_assocCrrZero_ne_zero 0 hlam eta n j

/-- Strict interlacing of zeros between `crrPoly lam eta n` and `crrPoly lam eta (n + 1)`. -/
theorem crrZero_interlace {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (j : Fin n) :
    crrZero lam eta (n + 1) j.castSucc < crrZero lam eta n j ∧
      crrZero lam eta n j < crrZero lam eta (n + 1) j.succ :=
  assocCrrZero_interlace 0 hlam eta n j

end RealZerosAndInterlacing

/-! ### 7. Sturm–Liouville Transformation on `(-π/2, π/2)` -/

section SturmLiouvilleTransformation

/-- Angular CRR zero $\theta_{n, j+1}^{(\eta, \lambda)} = \arctan x_{n, j+1}^{(\eta, \lambda)}
\in (-\pi/2, \pi/2)$. -/
def crrThetaZero (lam eta : ℝ) (n : ℕ) (j : Fin n) : ℝ := Real.arctan (crrZero lam eta n j)

/-- Definitional unfolding of `crrThetaZero`. -/
theorem crrThetaZero_def (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    crrThetaZero lam eta n j = Real.arctan (crrZero lam eta n j) := rfl

/-- Strict lower bound $-\pi / 2 < \theta_{n, j+1}^{(\eta, \lambda)}$. -/
theorem neg_pi_div_two_lt_crrThetaZero (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    -(Real.pi / 2) < crrThetaZero lam eta n j :=
  Real.neg_pi_div_two_lt_arctan (crrZero lam eta n j)

/-- Strict upper bound $\theta_{n, j+1}^{(\eta, \lambda)} < \pi / 2$. -/
theorem crrThetaZero_lt_pi_div_two (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    crrThetaZero lam eta n j < Real.pi / 2 := Real.arctan_lt_pi_div_two (crrZero lam eta n j)

/-- Strict monotonicity of `crrThetaZero lam eta n` in `j : Fin n` for `0 < lam`. -/
theorem strictMono_crrThetaZero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    StrictMono (crrThetaZero lam eta n) := fun _ _ hij ↦
  Real.arctan_strictMono (strictMono_crrZero hlam eta n hij)

/-- Tangent recovery $\tan \theta_{n, j+1}^{(\eta, \lambda)} = x_{n, j+1}^{(\eta, \lambda)}$. -/
@[simp]
theorem tan_crrThetaZero (lam eta : ℝ) (n : ℕ) (j : Fin n) :
    Real.tan (crrThetaZero lam eta n j) = crrZero lam eta n j :=
  Real.tan_arctan (crrZero lam eta n j)

/-- Parity reflection of angular CRR zeros under $\eta \mapsto -\eta$. -/
theorem crrThetaZero_neg_eta {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (j : Fin n) :
    crrThetaZero lam (-eta) n j = -crrThetaZero lam eta n (Fin.rev j) := by
  rw [crrThetaZero_def, crrZero_neg_eta hlam eta n j, Real.arctan_neg, ← crrThetaZero_def]

/-- Sturm–Liouville potential
$\Lambda_n(\theta) = \lambda(1 - \lambda)\tan^2\theta + 2\eta(n + \lambda)\tan\theta +
n^2 + 2n\lambda + \lambda - \eta^2$ on $(-\pi/2, \pi/2)$. -/
def crrSturmPotential (lam eta : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  lam * (1 - lam) * Real.tan θ ^ 2 + 2 * eta * (n + lam) * Real.tan θ +
    n ^ 2 + 2 * n * lam + lam - eta ^ 2

/-- Definitional unfolding of `crrSturmPotential`. -/
theorem crrSturmPotential_def (lam eta : ℝ) (n : ℕ) (θ : ℝ) :
    crrSturmPotential lam eta n θ =
      lam * (1 - lam) * Real.tan θ ^ 2 + 2 * eta * (n + lam) * Real.tan θ +
        n ^ 2 + 2 * n * lam + lam - eta ^ 2 := rfl

/-- Sturm–Liouville solution function
$v_n(\theta) = e^{\eta\theta}\cos(\theta)^{n + \lambda}\mathcal{P}_n(\lambda + i\eta;
\tan\theta)$ on $(-\pi/2, \pi/2)$. -/
def crrSturmSol (lam eta : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.exp (eta * θ) * Real.cos θ ^ ((n : ℝ) + lam) * (crrPoly lam eta n).eval (Real.tan θ)

/-- Definitional unfolding of `crrSturmSol`. -/
theorem crrSturmSol_def (lam eta : ℝ) (n : ℕ) (θ : ℝ) :
    crrSturmSol lam eta n θ =
      Real.exp (eta * θ) * Real.cos θ ^ ((n : ℝ) + lam) *
        (crrPoly lam eta n).eval (Real.tan θ) := rfl

/-- Continuity of `crrSturmPotential lam eta n` on $(-\pi/2, \pi/2)$. -/
theorem continuousOn_crrSturmPotential (lam eta : ℝ) (n : ℕ) :
    ContinuousOn (crrSturmPotential lam eta n) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have htan : ContinuousOn Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
      fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo hθ).ne').congr fun θ _ ↦ Real.tan_eq_sin_div_cos θ
  let f : ℝ → ℝ := fun θ ↦
    (lam * (1 - lam)) * Real.tan θ ^ 2 + (2 * eta * ((n : ℝ) + lam)) * Real.tan θ +
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) * lam + lam - eta ^ 2)
  have hf : ContinuousOn f (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ((continuousOn_const.mul (htan.pow 2)).add (continuousOn_const.mul htan)).add
      continuousOn_const
  exact hf.congr fun θ _ ↦ by rw [crrSturmPotential_def]; dsimp only [f]; ring

private lemma hasDerivAt_exp_mul_cos_rpow_mul_eval (eta p : ℝ) (F : ℝ[X]) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt
      (fun t ↦ Real.exp (eta * t) * Real.cos t ^ p * F.eval (Real.tan t))
      (Real.exp (eta * θ) * Real.cos θ ^ p *
        ((eta - p * Real.tan θ) * F.eval (Real.tan θ) +
          (Real.tan θ ^ 2 + 1) * F.derivative.eval (Real.tan θ))) θ := by
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hexp : HasDerivAt (fun t ↦ Real.exp (eta * t)) (Real.exp (eta * θ) * eta) θ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul eta).exp
  have hrpow : HasDerivAt (fun t ↦ Real.cos t ^ p) (-p * Real.tan θ * Real.cos θ ^ p) θ := by
    refine ((Real.hasDerivAt_cos θ).rpow_const (Or.inl hcos_ne)).congr_deriv ?_
    have hrpow_sub : Real.cos θ ^ (p - 1) * Real.cos θ = Real.cos θ ^ p := by
      rw [← Real.rpow_add_one hcos_ne, sub_add_cancel]
    rw [Real.tan_eq_sin_div_cos]
    calc
      -Real.sin θ * p * Real.cos θ ^ (p - 1)
        = -p * (Real.sin θ / Real.cos θ) * (Real.cos θ ^ (p - 1) * Real.cos θ) := by
            field_simp [hcos_ne]
      _ = -p * (Real.sin θ / Real.cos θ) * Real.cos θ ^ p := by rw [hrpow_sub]
  have htan : HasDerivAt Real.tan (Real.tan θ ^ 2 + 1) θ := by
    refine (Real.hasDerivAt_tan_of_mem_Ioo hθ).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_ne]; exact (Real.sin_sq_add_cos_sq θ).symm
  have heval : HasDerivAt (fun t ↦ F.eval (Real.tan t))
      (F.derivative.eval (Real.tan θ) * (Real.tan θ ^ 2 + 1)) θ :=
    (F.hasDerivAt (Real.tan θ)).comp θ htan
  refine ((hexp.mul hrpow).mul heval).congr_deriv ?_
  simp only [Pi.mul_apply]; ring

/-- First derivative of `crrSturmSol lam eta n` on $(-\pi/2, \pi/2)$. -/
theorem hasDerivAt_crrSturmSol (lam eta : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (crrSturmSol lam eta n)
      (Real.exp (eta * θ) * Real.cos θ ^ ((n : ℝ) + lam) *
        ((eta - ((n : ℝ) + lam) * Real.tan θ) * (crrPoly lam eta n).eval (Real.tan θ) +
          (Real.tan θ ^ 2 + 1) * (crrPoly lam eta n).derivative.eval (Real.tan θ))) θ :=
  (hasDerivAt_exp_mul_cos_rpow_mul_eval eta ((n : ℝ) + lam) (crrPoly lam eta n)
    hθ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (crrSturmSol_def lam eta n t).symm)

/-- Second-order Sturm–Liouville derivative identity
$(v_n')'(\theta) = -\Lambda_n(\theta) v_n(\theta)$ on $(-\pi/2, \pi/2)$ for `0 < lam`. -/
theorem hasDerivAt_deriv_crrSturmSol {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (deriv (crrSturmSol lam eta n))
      (-crrSturmPotential lam eta n θ * crrSturmSol lam eta n θ) θ := by
  set p : ℝ := (n : ℝ) + lam
  set P : ℝ[X] := crrPoly lam eta n
  set Q : ℝ[X] := (C eta - C p * X) * P + (X ^ 2 + 1) * derivative P
  have hQ_deriv : derivative Q =
      -C p * P + (C eta - C p * X) * derivative P + 2 * X * derivative P +
        (X ^ 2 + 1) * derivative (derivative P) := by
    apply Polynomial.funext; intro z; simp [Q]; ring
  have hPQ : (C eta - C p * X) * Q + (X ^ 2 + 1) * derivative Q =
      -(C (lam * (1 - lam)) * X ^ 2 + C (2 * eta * (n + lam)) * X +
        C (n ^ 2 + 2 * n * lam + lam - eta ^ 2)) * P := by
    have hode := crrPoly_ode_poly hlam eta n
    change (X ^ 2 + 1) * derivative (derivative P) -
        2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative P +
        C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * P = 0 at hode
    rw [hQ_deriv]
    have h_alg :
        (C eta - C p * X) * ((C eta - C p * X) * P + (X ^ 2 + 1) * derivative P) +
          (X ^ 2 + 1) * (-C p * P + (C eta - C p * X) * derivative P +
            2 * X * derivative P + (X ^ 2 + 1) * derivative (derivative P)) =
        (X ^ 2 + 1) * ((X ^ 2 + 1) * derivative (derivative P) -
            2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative P +
            C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * P) -
          (C (lam * (1 - lam)) * X ^ 2 + C (2 * eta * (n + lam)) * X +
            C (n ^ 2 + 2 * n * lam + lam - eta ^ 2)) * P := by
      apply Polynomial.funext; intro z
      simp only [p, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, eval_one,
        eval_ofNat]
      ring
    rw [h_alg, hode, mul_zero, zero_sub, neg_mul]
  let v₁ : ℝ → ℝ := fun t ↦ Real.exp (eta * t) * Real.cos t ^ p * Q.eval (Real.tan t)
  have hderiv_v₁ :
      HasDerivAt v₁ (-crrSturmPotential lam eta n θ * crrSturmSol lam eta n θ) θ := by
    refine (hasDerivAt_exp_mul_cos_rpow_mul_eval eta p Q hθ).congr_deriv ?_
    have hPQ_eval := congrArg (Polynomial.eval (Real.tan θ)) hPQ
    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, eval_one]
      at hPQ_eval
    rw [crrSturmSol_def, crrSturmPotential_def, hPQ_eval]; simp only [p]; ring
  have hev_eq : deriv (crrSturmSol lam eta n) =ᶠ[𝓝 θ] v₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [(hasDerivAt_crrSturmSol lam eta n ht).deriv]
    simp only [v₁, Q, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_one]; ring
  exact hderiv_v₁.congr_of_eventuallyEq hev_eq

/-- On any compact subinterval $[a, b] \subseteq (-\pi/2, \pi/2)$, the pair
`(crrSturmSol lam eta n, deriv (crrSturmSol lam eta n))` solves `ODE.IsSturmLiouvilleSolOn`
with unit weight $p \equiv 1$ and potential `crrSturmPotential lam eta n` when `0 < lam`. -/
theorem isSturmLiouvilleSolOn_crrSturmSol {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    {a b : ℝ} (hab : Set.Icc a b ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (crrSturmPotential lam eta n)
      (crrSturmSol lam eta n) (deriv (crrSturmSol lam eta n)) (Set.Icc a b) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro θ hθ'
  have hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := hab hθ'
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [div_one] using
      (hasDerivAt_crrSturmSol lam eta n hθ).differentiableAt.hasDerivAt.hasDerivWithinAt
  · simpa only [neg_mul] using (hasDerivAt_deriv_crrSturmSol hlam eta n hθ).hasDerivWithinAt

/-- Zero characterization of `crrSturmSol lam eta n` on $(-\pi/2, \pi/2)$ for `0 < lam`:
$v_n(\theta) = 0 \iff \exists j,\, \theta = \theta_{n, j+1}^{(\eta, \lambda)}$. -/
theorem crrSturmSol_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    crrSturmSol lam eta n θ = 0 ↔ ∃ j : Fin n, θ = crrThetaZero lam eta n j := by
  have hpref_ne : Real.exp (eta * θ) * Real.cos θ ^ ((n : ℝ) + lam) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo hθ) _).ne'
  rw [crrSturmSol_def, mul_eq_zero, or_iff_right hpref_ne, ← IsRoot.def,
    ← mem_roots (crrPoly_ne_zero hlam eta n), mem_roots_crrPoly_iff_exists_crrZero hlam eta]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [crrThetaZero_def, hj, Real.arctan_tan hθ.1 hθ.2]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, (tan_crrThetaZero lam eta n j).symm⟩

/-- Nontriviality of `crrSturmSol lam eta n` on every nondegenerate subinterval
$(a, b) \subseteq (-\pi/2, \pi/2)$ for `0 < lam`. -/
theorem exists_ne_zero_crrSturmSol_on_Ioo {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    {a b : ℝ} (hab : a < b) (ha : -(Real.pi / 2) ≤ a) (hb : b ≤ Real.pi / 2) :
    ∃ θ ∈ Set.Ioo a b, crrSturmSol lam eta n θ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hsub : Set.Ioo a b ⊆ Set.range (crrThetaZero lam eta n) := by
    intro θ hθ
    obtain ⟨j, hj⟩ :=
      (crrSturmSol_eq_zero_iff hlam eta n (Set.Ioo_subset_Ioo ha hb hθ)).mp (hzero θ hθ)
    exact ⟨j, hj.symm⟩
  exact (Set.Ioo_infinite hab) ((Set.finite_range (crrThetaZero lam eta n)).subset hsub)

/-- Nontriviality of `crrSturmSol lam eta n` on $(-\pi/2, \pi/2)$ for `0 < lam`. -/
theorem crrSturmSol_nontrivial {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), crrSturmSol lam eta n θ ≠ 0 :=
  exists_ne_zero_crrSturmSol_on_Ioo hlam eta n (by linarith [Real.pi_pos]) le_rfl le_rfl

end SturmLiouvilleTransformation

end Papers.arxiv_2212_02260

end
