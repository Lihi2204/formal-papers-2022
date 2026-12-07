module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
public import Papers.arxiv_2203_14745.RiccatiTower
import Mathlib.Tactic

/-!
# Appendices A–B: Closed-Form Riccati and Anomaly Expansion Coefficients

This module establishes the explicit closed-form expressions for the first six spatial Riccati
expansion coefficients `u_1, …, u_6` and the first five anomaly expansion coefficients
`χ_1, …, χ_5` of the modified AKNS system in `arXiv:2203.14745v2`.

## Main declarations

* `Papers.arxiv_2203_14745.uSeq_one_eq` – `Papers.arxiv_2203_14745.uSeq_six_eq`: closed-form
  expansions of `uSeq q qb n` for `n = 1, …, 6` in terms of `q`, `q̄`, and iterated spatial
  derivatives `partialX^[k]`.
* `Papers.arxiv_2203_14745.chiSeq_one_eq` – `Papers.arxiv_2203_14745.chiSeq_five_eq`:
  closed-form expansions of `chiSeq V' q qb n` for `n = 1, …, 5` in terms of `q`, `q̄`, the
  deformation anomaly `deformationAnomalyX V' q qb`, and iterated spatial derivatives.
* `Papers.arxiv_2203_14745.partialX2_mul_cd` – `Papers.arxiv_2203_14745.partialX4_mul_cd`,
  `Papers.arxiv_2203_14745.partialX_V'_eq_anomaly` –
  `Papers.arxiv_2203_14745.partialX3_V'_eq_anomaly`: iterated spatial Leibniz rules and
  spatial derivatives of `V'(q̄ q)` expressed via `deformationAnomalyX`.

## Source correspondence

* Appendix A (`fsca1`): explicit field-component formulas for `u_1, …, u_6`.
* Appendix B (`ap:chi`, `chis`): explicit field-component formulas for `χ_1, …, χ_5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spatial Derivative Helpers -/

private lemma cdX {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX f) := contDiff_partialX_infty hf

private lemma cdX_iter {f : ℝ × ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using cdX ih

private lemma cdX_succ {f : ℝ × ℝ → ℂ} {k : ℕ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ partialX^[k + 1] f z) := cdX_iter hf

private lemma diffX_cd {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma da_pow {F : ℝ → ℂ} {x : ℝ} {n : ℕ} (hf : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y ↦ F y ^ n) x := hf.pow n

private lemma px_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by
  rw [partialX_pow hf 2]; norm_num

private lemma px_iter (f : ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) :
    partialX (partialX^[k] f) p = partialX^[k + 1] f p :=
  congrFun (Function.iterate_succ_apply' partialX k f).symm p

private lemma px_px (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (partialX f) p = partialX^[2] f p := rfl

private lemma i_pow3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring

private lemma daC {c : ℂ} {x : ℝ} : DifferentiableAt ℝ (fun _ : ℝ ↦ c) x :=
  differentiableAt_const _
private lemma daA {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.fun_add hg
private lemma daS {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y - g y) x := hf.fun_sub hg
private lemma daN {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ -f y) x := hf.fun_neg
private lemma daCM {c : ℂ} {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ c * f y) x := hf.const_mul c
private lemma daM {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.fun_mul hg

/-! ### Explicit Closed Forms of `u_1, …, u_6` -/

/-- Closed-form expression for the first Riccati coefficient: `u_1 = -(i / 2) q`. -/
theorem uSeq_one_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uSeq q qb 1 p = -(1 / 2 : ℂ) * I * q p := uSeq_one q qb p

/-- Closed-form expression for the second Riccati coefficient: `u_2 = (1 / 4) ∂ₓ q`. -/
theorem uSeq_two_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uSeq q qb 2 p = (1 / 4 : ℂ) * partialX q p := by
  rw [uSeq_succ_succ, show uSeq q qb 1 = fun z ↦ -(1 / 2 : ℂ) * I * q z from
      funext (uSeq_one_eq q qb), partialX_const_mul]
  simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero, zero_add]
  ring_nf; rw [Complex.I_sq]; ring

/-- Closed-form expression for the third Riccati coefficient:
`u_3 = (i / 8) (q̄ q² + ∂ₓ² q)`. -/
theorem uSeq_three_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uSeq q qb 3 p = (1 / 8 : ℂ) * I * (qb p * q p * q p + partialX^[2] q p) := by
  rw [uSeq_succ_succ, show uSeq q qb 2 = fun z ↦ (1 / 4 : ℂ) * partialX q z from
      funext (uSeq_two_eq q qb), partialX_const_mul, Finset.Icc_self, Finset.sum_singleton,
    uSeq_one_eq, px_px]
  ring_nf; rw [i_pow3]; ring

/-- Closed-form expression for the fourth Riccati coefficient `u_4` for smooth fields `(q, q̄)`. -/
theorem uSeq_four_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    uSeq q qb 4 p =
      -(1 / 16 : ℂ) *
        (4 * qb p * q p * partialX q p + q p * q p * partialX qb p + partialX^[3] q p) := by
  rw [uSeq_succ_succ]
  have hsum : ∑ i ∈ Finset.Icc 1 2, uSeq q qb i p * uSeq q qb (3 - i) p =
      2 * (uSeq q qb 1 p * uSeq q qb 2 p) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]; ring
  rw [hsum, show uSeq q qb 3 = fun z ↦ (1 / 8 : ℂ) * I * (qb z * q z * q z + partialX^[2] q z)
    from funext (uSeq_three_eq q qb)]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_iter]
  rw [uSeq_one_eq, uSeq_two_eq]
  ring_nf; rw [Complex.I_sq]; ring

/-- Closed-form expression for the fifth Riccati coefficient `u_5` for smooth fields `(q, q̄)`. -/
theorem uSeq_five_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    uSeq q qb 5 p =
      -(1 / 32 : ℂ) * I *
        (2 * (qb p * q p) ^ 2 * q p + 5 * qb p * partialX q p ^ 2 +
          6 * q p * (partialX q p * partialX qb p + qb p * partialX^[2] q p) +
          q p ^ 2 * partialX^[2] qb p + partialX^[4] q p) := by
  rw [uSeq_succ_succ]
  have hsum : ∑ i ∈ Finset.Icc 1 3, uSeq q qb i p * uSeq q qb (4 - i) p =
      uSeq q qb 2 p ^ 2 + 2 * (uSeq q qb 1 p * uSeq q qb 3 p) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton]; ring
  rw [hsum, show uSeq q qb 4 = fun z ↦ -(1 / 16 : ℂ) *
      (4 * qb z * q z * partialX q z + q z * q z * partialX qb z + partialX^[3] q z)
    from funext (uSeq_four_eq hq hqb)]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_iter, px_px]
  rw [uSeq_one_eq, uSeq_two_eq, uSeq_three_eq]
  ring_nf; rw [i_pow3]; ring

/-- Closed-form expression for the sixth Riccati coefficient `u_6` for smooth fields `(q, q̄)`. -/
theorem uSeq_six_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    uSeq q qb 6 p =
      (1 / 64 : ℂ) *
        (6 * q p ^ 3 * qb p * partialX qb p + 11 * partialX qb p * partialX q p ^ 2 +
          18 * qb p * partialX q p * partialX^[2] q p +
          4 * q p * (3 * partialX^[2] q p * partialX qb p +
            2 * partialX q p * partialX^[2] qb p + 2 * qb p * partialX^[3] q p) +
          q p ^ 2 * (16 * qb p ^ 2 * partialX q p + partialX^[3] qb p) + partialX^[5] q p) := by
  rw [uSeq_succ_succ]
  have hsum : ∑ i ∈ Finset.Icc 1 4, uSeq q qb i p * uSeq q qb (5 - i) p =
      2 * (uSeq q qb 1 p * uSeq q qb 4 p + uSeq q qb 2 p * uSeq q qb 3 p) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]; ring
  rw [hsum, show uSeq q qb 5 = fun z ↦ -(1 / 32 : ℂ) * I *
      (2 * (qb z * q z) ^ 2 * q z + 5 * qb z * partialX q z ^ 2 +
        6 * q z * (partialX q z * partialX qb z + qb z * partialX^[2] q z) +
        q z ^ 2 * partialX^[2] qb z + partialX^[4] q z) from funext (uSeq_five_eq hq hqb)]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_sq, px_iter, px_px]
  rw [uSeq_one_eq, uSeq_two_eq, uSeq_three_eq, uSeq_four_eq hq hqb]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### Private Closed Forms of `τ_1, …, τ_5` and Public Closed Forms of `χ_1, …, χ_5` -/

private lemma tauSeq_one_eq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    tauSeq V' q qb 1 p = -(1 / 2 : ℂ) * q p * deformationAnomalyX V' q qb p := by
  rw [tauSeq_succ, show tauSeq V' q qb 0 = fun _ ↦ 0 from funext (tauSeq_zero V' q qb),
    partialX_const, uSeq_one_eq]
  simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero,
    sub_zero, add_zero]
  ring_nf; rw [Complex.I_sq]; ring

private lemma tauSeq_two_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    tauSeq V' q qb 2 p =
      -(1 / 4 : ℂ) * I *
        (2 * partialX q p * deformationAnomalyX V' q qb p +
          q p * partialX (deformationAnomalyX V' q qb) p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  rw [tauSeq_succ, show tauSeq V' q qb 1 = fun z ↦
      -(1 / 2 : ℂ) * q z * deformationAnomalyX V' q qb z from funext (tauSeq_one_eq V' q qb)]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_mul]
  rw [uSeq_two_eq, show (1 : ℕ) - 1 = 0 by rfl,
    Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
  ring

private lemma tauSeq_three_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    tauSeq V' q qb 3 p =
      (1 / 8 : ℂ) *
        (3 * partialX q p * partialX (deformationAnomalyX V' q qb) p +
          3 * deformationAnomalyX V' q qb p * (qb p * q p ^ 2 + partialX^[2] q p) +
          q p * partialX^[2] (deformationAnomalyX V' q qb) p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  rw [tauSeq_succ, show tauSeq V' q qb 2 = fun z ↦ -(1 / 4 : ℂ) * I *
      (2 * partialX q z * deformationAnomalyX V' q qb z +
        q z * partialX (deformationAnomalyX V' q qb) z) from funext (tauSeq_two_eq hq hqb hV')]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_px]
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    uSeq_three_eq, uSeq_one_eq, tauSeq_one_eq]
  ring_nf; rw [Complex.I_sq]; ring

private lemma tauSeq_four_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    tauSeq V' q qb 4 p =
      (I / 16 : ℂ) *
        (q p ^ 2 * (5 * qb p * partialX (deformationAnomalyX V' q qb) p +
            4 * deformationAnomalyX V' q qb p * partialX qb p) +
          6 * partialX^[2] q p * partialX (deformationAnomalyX V' q qb) p +
          4 * partialX q p * partialX^[2] (deformationAnomalyX V' q qb) p +
          4 * deformationAnomalyX V' q qb p * partialX^[3] q p +
          q p * (16 * deformationAnomalyX V' q qb p * qb p * partialX q p +
            partialX^[3] (deformationAnomalyX V' q qb) p)) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  rw [tauSeq_succ, show tauSeq V' q qb 3 = fun z ↦ (1 / 8 : ℂ) *
      (3 * partialX q z * partialX (deformationAnomalyX V' q qb) z +
        3 * deformationAnomalyX V' q qb z * (qb z * q z ^ 2 + partialX^[2] q z) +
        q z * partialX^[2] (deformationAnomalyX V' q qb) z)
    from funext (tauSeq_three_eq hq hqb hV')]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_sq, px_iter, px_px]
  have hsum : ∑ i ∈ Finset.Icc 1 2, uSeq q qb i p * tauSeq V' q qb (3 - i) p =
      uSeq q qb 1 p * tauSeq V' q qb 2 p + uSeq q qb 2 p * tauSeq V' q qb 1 p := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  rw [show (3 : ℕ) - 1 = 2 by rfl, hsum, uSeq_four_eq hq hqb, uSeq_one_eq, uSeq_two_eq,
    tauSeq_one_eq, tauSeq_two_eq hq hqb hV']
  ring_nf; rw [i_pow3]; ring

private lemma tauSeq_five_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    tauSeq V' q qb 5 p =
      -(1 / 32 : ℂ) *
        (10 * q p ^ 3 * qb p ^ 2 * deformationAnomalyX V' q qb p +
          q p ^ 2 *
            (9 * partialX (deformationAnomalyX V' q qb) p * partialX qb p +
              7 * qb p * partialX^[2] (deformationAnomalyX V' q qb) p +
              5 * deformationAnomalyX V' q qb p * partialX^[2] qb p) +
          5 * (2 * partialX^[2] q p * partialX^[2] (deformationAnomalyX V' q qb) p +
            2 * partialX^[3] q p * partialX (deformationAnomalyX V' q qb) p +
            partialX^[3] (deformationAnomalyX V' q qb) p * partialX q p +
            deformationAnomalyX V' q qb p *
              (5 * qb p * partialX q p ^ 2 + partialX^[4] q p)) +
          q p * (2 * partialX q p *
              (17 * qb p * partialX (deformationAnomalyX V' q qb) p +
                15 * deformationAnomalyX V' q qb p * partialX qb p) +
            30 * deformationAnomalyX V' q qb p * qb p * partialX^[2] q p +
            partialX^[4] (deformationAnomalyX V' q qb) p)) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  let X := deformationAnomalyX V' q qb
  rw [tauSeq_succ, show tauSeq V' q qb 4 = fun z ↦ (I / 16 : ℂ) *
      (q z ^ 2 * (5 * qb z * partialX X z + 4 * X z * partialX qb z) +
        6 * partialX^[2] q z * partialX X z + 4 * partialX q z * partialX^[2] X z +
        4 * X z * partialX^[3] q z +
        q z * (16 * X z * qb z * partialX q z + partialX^[3] X z))
    from funext (tauSeq_four_eq hq hqb hV')]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_const_mul, partialX_add, partialX_mul, px_sq, px_iter, px_px]
  have hsum : ∑ i ∈ Finset.Icc 1 3, uSeq q qb i p * tauSeq V' q qb (4 - i) p =
      uSeq q qb 1 p * tauSeq V' q qb 3 p + uSeq q qb 2 p * tauSeq V' q qb 2 p +
        uSeq q qb 3 p * tauSeq V' q qb 1 p := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton]
  rw [show (4 : ℕ) - 1 = 3 by rfl, hsum, uSeq_five_eq hq hqb, uSeq_one_eq, uSeq_two_eq,
    uSeq_three_eq, tauSeq_one_eq, tauSeq_two_eq hq hqb hV', tauSeq_three_eq hq hqb hV']
  dsimp only [X]
  ring_nf; rw [Complex.I_sq]; ring

/-- Closed-form expression for the first anomaly coefficient: `χ_1 = -(1 / 2) q̄ q X`. -/
theorem chiSeq_one_eq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    chiSeq V' q qb 1 p = -(1 / 2 : ℂ) * qb p * q p * deformationAnomalyX V' q qb p := by
  rw [chiSeq_apply, tauSeq_one_eq]; ring

/-- Closed-form expression for the second anomaly coefficient `χ_2` for smooth `q`, `q̄`, and
`V'(q̄ q)`. -/
theorem chiSeq_two_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    chiSeq V' q qb 2 p =
      -(1 / 4 : ℂ) * I *
        (2 * qb p * partialX q p * deformationAnomalyX V' q qb p +
          qb p * q p * partialX (deformationAnomalyX V' q qb) p) := by
  rw [chiSeq_apply, tauSeq_two_eq hq hqb hV']; ring

/-- Closed-form expression for the third anomaly coefficient `χ_3` for smooth `q`, `q̄`, and
`V'(q̄ q)`. -/
theorem chiSeq_three_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    chiSeq V' q qb 3 p =
      (1 / 8 : ℂ) *
        (3 * qb p * partialX q p * partialX (deformationAnomalyX V' q qb) p +
          3 * qb p * deformationAnomalyX V' q qb p * (qb p * q p ^ 2 + partialX^[2] q p) +
          qb p * q p * partialX^[2] (deformationAnomalyX V' q qb) p) := by
  rw [chiSeq_apply, tauSeq_three_eq hq hqb hV']; ring

/-- Closed-form expression for the fourth anomaly coefficient `χ_4` for smooth `q`, `q̄`, and
`V'(q̄ q)`. -/
theorem chiSeq_four_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    chiSeq V' q qb 4 p =
      (I / 16 : ℂ) *
        (qb p * q p ^ 2 * (5 * qb p * partialX (deformationAnomalyX V' q qb) p +
            4 * deformationAnomalyX V' q qb p * partialX qb p) +
          6 * qb p * partialX^[2] q p * partialX (deformationAnomalyX V' q qb) p +
          4 * qb p * partialX q p * partialX^[2] (deformationAnomalyX V' q qb) p +
          4 * qb p * deformationAnomalyX V' q qb p * partialX^[3] q p +
          qb p * q p * (16 * deformationAnomalyX V' q qb p * qb p * partialX q p +
            partialX^[3] (deformationAnomalyX V' q qb) p)) := by
  rw [chiSeq_apply, tauSeq_four_eq hq hqb hV']; ring

/-- Closed-form expression for the fifth anomaly coefficient `χ_5` for smooth `q`, `q̄`, and
`V'(q̄ q)`. -/
theorem chiSeq_five_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    chiSeq V' q qb 5 p =
      -(1 / 32 : ℂ) * qb p *
        (10 * q p ^ 3 * qb p ^ 2 * deformationAnomalyX V' q qb p +
          q p ^ 2 *
            (9 * partialX (deformationAnomalyX V' q qb) p * partialX qb p +
              7 * qb p * partialX^[2] (deformationAnomalyX V' q qb) p +
              5 * deformationAnomalyX V' q qb p * partialX^[2] qb p) +
          5 * (2 * partialX^[2] q p * partialX^[2] (deformationAnomalyX V' q qb) p +
            2 * partialX^[3] q p * partialX (deformationAnomalyX V' q qb) p +
            partialX^[3] (deformationAnomalyX V' q qb) p * partialX q p +
            deformationAnomalyX V' q qb p *
              (5 * qb p * partialX q p ^ 2 + partialX^[4] q p)) +
          q p * (2 * partialX q p *
              (17 * qb p * partialX (deformationAnomalyX V' q qb) p +
                15 * deformationAnomalyX V' q qb p * partialX qb p) +
            30 * deformationAnomalyX V' q qb p * qb p * partialX^[2] q p +
            partialX^[4] (deformationAnomalyX V' q qb) p)) := by
  rw [chiSeq_apply, tauSeq_five_eq hq hqb hV']; ring

/-! ### Iterated Spatial Leibniz Rules and Deformation-Anomaly Derivatives -/

/-- Linearity of iterated spatial derivatives `partialX^[k]` under left multiplication by a
complex constant. -/
theorem partialX_iter_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) :
    partialX^[k] (fun z ↦ c * f z) p = c * partialX^[k] f p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show partialX^[k] (fun z ↦ c * f z) = fun z ↦ c * partialX^[k] f z from funext (ih ·),
      partialX_const_mul]

/-- Linearity of iterated spatial derivatives `partialX^[k]` on differences of smooth fields. -/
theorem partialX_iter_sub {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (k : ℕ) (p : ℝ × ℝ) :
    partialX^[k] (fun z ↦ f z - g z) p = partialX^[k] f p - partialX^[k] g p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show partialX^[k] (fun z ↦ f z - g z) = fun z ↦ partialX^[k] f z - partialX^[k] g z
        from funext (ih ·),
      partialX_sub (diffX_cd (cdX_iter (k := k) hf)) (diffX_cd (cdX_iter (k := k) hg))]

/-- Second-order spatial Leibniz rule for smooth fields `f, g : ℝ × ℝ → ℂ`. -/
theorem partialX2_mul_cd {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (p : ℝ × ℝ) :
    partialX^[2] (fun z ↦ f z * g z) p =
      partialX^[2] f p * g p + 2 * partialX f p * partialX g p + f p * partialX^[2] g p := by
  have h1 : partialX (fun z ↦ f z * g z) = fun z ↦ partialX f z * g z + f z * partialX g z :=
    funext fun z ↦ partialX_mul (diffX_cd hf) (diffX_cd hg)
  rw [Function.iterate_succ_apply', Function.iterate_one, h1,
    partialX_add (diffX_cd ((cdX hf).mul hg)) (diffX_cd (hf.mul (cdX hg))),
    partialX_mul (diffX_cd (cdX hf)) (diffX_cd hg),
    partialX_mul (diffX_cd hf) (diffX_cd (cdX hg)), px_px, px_px]
  ring

/-- Third-order spatial Leibniz rule for smooth fields `f, g : ℝ × ℝ → ℂ`. -/
theorem partialX3_mul_cd {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (p : ℝ × ℝ) :
    partialX^[3] (fun z ↦ f z * g z) p =
      partialX^[3] f p * g p + 3 * partialX^[2] f p * partialX g p +
        3 * partialX f p * partialX^[2] g p + f p * partialX^[3] g p := by
  have h2 : partialX^[2] (fun z ↦ f z * g z) = fun z ↦
      partialX^[2] f z * g z + 2 * (partialX f z * partialX g z) + f z * partialX^[2] g z := by
    ext z; rw [partialX2_mul_cd hf hg z]; ring
  rw [Function.iterate_succ_apply', h2]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_add, partialX_const_mul, partialX_mul, px_iter, px_px]
  ring

/-- Fourth-order spatial Leibniz rule for smooth fields `f, g : ℝ × ℝ → ℂ`. -/
theorem partialX4_mul_cd {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (p : ℝ × ℝ) :
    partialX^[4] (fun z ↦ f z * g z) p =
      partialX^[4] f p * g p + 4 * partialX^[3] f p * partialX g p +
        6 * partialX^[2] f p * partialX^[2] g p + 4 * partialX f p * partialX^[3] g p +
        f p * partialX^[4] g p := by
  have h3 : partialX^[3] (fun z ↦ f z * g z) = fun z ↦
      partialX^[3] f z * g z + 3 * (partialX^[2] f z * partialX g z) +
        3 * (partialX f z * partialX^[2] g z) + f z * partialX^[3] g z := by
    ext z; rw [partialX3_mul_cd hf hg z]; ring
  rw [Function.iterate_succ_apply', h3]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_add, partialX_const_mul, partialX_mul, px_iter, px_px]
  ring

/-- First spatial derivative of `V'(q̄ q)` expressed in terms of `deformationAnomalyX`. -/
theorem partialX_V'_eq_anomaly {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    partialX (fun z ↦ V' (qb z * q z)) p =
      -2 * deformationAnomalyX V' q qb p - 2 * (partialX qb p * q p + qb p * partialX q p) := by
  have hX : deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply,
      partialX_add ((diffX_cd hV').const_mul _) ((diffX_cd hqb).fun_mul (diffX_cd hq)),
      partialX_const_mul, partialX_mul (diffX_cd hqb) (diffX_cd hq)]
    ring
  linear_combination 2 * hX

/-- Second spatial derivative of `V'(q̄ q)` expressed in terms of `deformationAnomalyX`. -/
theorem partialX2_V'_eq_anomaly {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    partialX^[2] (fun z ↦ V' (qb z * q z)) p =
      -2 * partialX (deformationAnomalyX V' q qb) p -
        2 * (partialX^[2] qb p * q p + 2 * partialX qb p * partialX q p +
          qb p * partialX^[2] q p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hfn : partialX (fun z ↦ V' (qb z * q z)) = fun z ↦
      -2 * deformationAnomalyX V' q qb z - 2 * (partialX qb z * q z + qb z * partialX q z) :=
    funext (partialX_V'_eq_anomaly hq hqb hV' ·)
  rw [← px_px, hfn]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply da_pow | apply diffX_cd | apply cdX_succ | apply cdX)) only
    [partialX_sub, partialX_add, partialX_const_mul, partialX_mul, px_px]
  ring

/-- Third spatial derivative of `V'(q̄ q)` expressed in terms of `deformationAnomalyX`. -/
theorem partialX3_V'_eq_anomaly {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    partialX^[3] (fun z ↦ V' (qb z * q z)) p =
      -2 * partialX^[2] (deformationAnomalyX V' q qb) p -
        2 * (partialX^[3] qb p * q p + 3 * partialX^[2] qb p * partialX q p +
          3 * partialX qb p * partialX^[2] q p + qb p * partialX^[3] q p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hfn : partialX (fun z ↦ V' (qb z * q z)) = fun z ↦
      -2 * deformationAnomalyX V' q qb z - 2 * partialX (fun w ↦ qb w * q w) z := by
    ext z; rw [partialX_V'_eq_anomaly hq hqb hV' z, partialX_mul (diffX_cd hqb) (diffX_cd hq)]
  rw [show partialX^[3] (fun z ↦ V' (qb z * q z)) p =
      partialX^[2] (partialX (fun z ↦ V' (qb z * q z))) p from rfl, hfn,
    partialX_iter_sub (contDiff_const.mul hX) (contDiff_const.mul (cdX (hqb.mul hq))) 2 p,
    partialX_iter_const_mul, partialX_iter_const_mul,
    show partialX^[2] (partialX (fun w ↦ qb w * q w)) p = partialX^[3] (fun w ↦ qb w * q w) p
      from rfl, partialX3_mul_cd hqb hq p]

end Papers.arxiv_2203_14745
