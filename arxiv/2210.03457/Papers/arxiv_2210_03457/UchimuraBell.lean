module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2210_03457.BressoudSubbarao
public import Papers.arxiv_2210_03457.CompleteBell

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Generalized Uchimura–Bell Generating Function Identities

This module formalizes under standard Lean axioms the one-variable generalization of Uchimura's
exponential generating function and Bell-polynomial identities for the generalized divisor function
$\sigma_{m,c}(n)$ from `arXiv:2210.03457v1`:

- **Definitions and convergence**: Defines `uchimuraM` ($M_{m,c}(q)$) and `uchimuraK`
  ($K_{m,c}(q)$), proves absolute summability for $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
  and establishes the Lambert-series representation `uchimuraK_succ_eq_tsum_lambert`.
- **Recurrence and Bell-polynomial identities**: Proves the finite $q$-Pochhammer identities
  `sum_pow_mul_qPochhammer_sub` and `sum_qPochhammer_div_one_sub_pow`, deduces the convolution
  recurrence `uchimuraM_succ_eq_sum_uchimuraK`, and proves `uchimuraM_eq_completeBellPoly` in terms
  of `completeBellMvPoly`.
- **Formal and analytic EGF identities**: Proves the formal power-series identity `uchimura_egf_eq`
  and the analytic exponential identity `uchimura_analytic_egf_eq` (for $\lVert q \rVert < 1$ and
  $\lVert c q \rVert e^{\lVert t \rVert} < 1$), together with their classical $c = 1$
  specializations.

## Main declarations

- `Papers.arxiv_2210_03457.uchimuraM`, `Papers.arxiv_2210_03457.uchimuraM_def`
- `Papers.arxiv_2210_03457.uchimuraK`, `Papers.arxiv_2210_03457.uchimuraK_def`,
  `Papers.arxiv_2210_03457.uchimuraK_zero`, `Papers.arxiv_2210_03457.uchimuraK_succ`
- `Papers.arxiv_2210_03457.summable_uchimuraM_term`,
  `Papers.arxiv_2210_03457.summable_uchimuraK_term`,
  `Papers.arxiv_2210_03457.uchimuraK_succ_eq_tsum_lambert`
- `Papers.arxiv_2210_03457.sum_pow_mul_qPochhammer_sub`,
  `Papers.arxiv_2210_03457.sum_qPochhammer_div_one_sub_pow`,
  `Papers.arxiv_2210_03457.uchimuraM_succ_eq_sum_uchimuraK`
- `Papers.arxiv_2210_03457.uchimuraM_eq_completeBellPoly`,
  `Papers.arxiv_2210_03457.uchimura_egf_eq`,
  `Papers.arxiv_2210_03457.uchimura_analytic_egf_eq`
- `Papers.arxiv_2210_03457.uchimura_egf_one_eq`,
  `Papers.arxiv_2210_03457.uchimura_analytic_egf_one_eq`,
  `Papers.arxiv_2210_03457.uchimuraM_one_eq_completeBellPoly`

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- , :
  `uchimura_egf_one_eq`, `uchimura_analytic_egf_one_eq`, `uchimuraM_one_eq_completeBellPoly`.
- `\label{M_{m,c}}`, , , :
  `uchimuraM`, `uchimuraK`, `uchimuraK_succ_eq_tsum_lambert`, `uchimura_egf_eq`,
  `uchimuraM_eq_completeBellPoly`, `uchimura_analytic_egf_eq`.

## Formalization Notes

Statement discrepancies and formalization notes:

- Theorem  (`main.tex:258`) states $|c q| < 1$ while tacitly keeping the
  standing $|q| < 1$ assumption needed for convergence of $(q^{n+1}; q)_\infty$ and $K_{m,c}(q)$.
  We pass `{q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)` (and `‖c * q‖ * Real.exp ‖t‖ < 1` for
  the analytic EGF) explicitly.
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset PowerSeries
open QCalculus

/-- Generalized Uchimura $q$-series
$M_{m,c}(q) = \sum_{n=1}^\infty n^m c^n q^n (q^{n+1}; q)_\infty$ for `m : ℕ` and `c, q : ℂ`. -/
noncomputable def uchimuraM (m : ℕ) (c q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * c ^ (n + 1) * q ^ (n + 1) *
    TauCeti.qPochhammerInf (q ^ (n + 2)) q

/-- Definitional unfolding of `uchimuraM`. -/
theorem uchimuraM_def (m : ℕ) (c q : ℂ) :
    uchimuraM m c q =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
  rfl

/-- Generalized divisor generating series $K_{m,c}(q)$: equal to `0` at `m = 0` and to
$\sum_{n=1}^\infty \sigma_{m-1,c}(n) q^n$ for `m ≥ 1`. -/
noncomputable def uchimuraK (m : ℕ) (c q : ℂ) : ℂ :=
  if m = 0 then 0
  else ∑' n : ℕ, generalizedDivisorSum ((m - 1 : ℕ) : ℂ) c (n + 1) * q ^ (n + 1)

/-- Definitional unfolding of `uchimuraK`. -/
theorem uchimuraK_def (m : ℕ) (c q : ℂ) :
    uchimuraK m c q =
      if m = 0 then 0
      else ∑' n : ℕ, generalizedDivisorSum ((m - 1 : ℕ) : ℂ) c (n + 1) * q ^ (n + 1) := by
  rfl

/-- At `m = 0`, `uchimuraK 0 c q` vanishes. -/
@[simp, grind =]
theorem uchimuraK_zero (c q : ℂ) : uchimuraK 0 c q = 0 := by
  rw [uchimuraK_def, ite_eq_left rfl]

/-- Evaluation of `uchimuraK` at `m + 1`:
$K_{m+1,c}(q) = \sum_{n=1}^\infty \sigma_{m,c}(n) q^n$. -/
theorem uchimuraK_succ (m : ℕ) (c q : ℂ) :
    uchimuraK (m + 1) c q =
      ∑' n : ℕ, generalizedDivisorSum (m : ℂ) c (n + 1) * q ^ (n + 1) := by
  rw [uchimuraK_def, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]

private lemma norm_qPochhammerInf_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (k + 1)) q‖ ≤ 2 * Real.exp (1 / (1 - ‖q‖)) := by
  have hqk : ‖q ^ (k + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖1 - q ^ (k + 1)‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (q ^ (k + 1)); rw [norm_one] at this; linarith
  have hexp : Real.exp (‖q‖ * ‖q ^ (k + 1)‖ / (1 - ‖q‖)) ≤ Real.exp (1 / (1 - ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have hmul : ‖q‖ * ‖q ^ (k + 1)‖ ≤ 1 := by
      simpa using mul_le_mul hq.le hqk (norm_nonneg _) zero_le_one
    exact div_le_div_of_nonneg_right hmul (by linarith)
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (k + 1))).trans
    (mul_le_mul h1 hexp (Real.exp_nonneg _) (by norm_num))

private lemma one_sub_norm_le_norm_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) (d : ℕ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (d + 1)‖ := by
  have h1 : ‖q ^ (d + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero d)
  have h2 := norm_sub_norm_le (1 : ℂ) (q ^ (d + 1)); rw [norm_one] at h2; linarith

private lemma summable_norm_uchimuraM_term (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖((n + 1 : ℕ) : ℂ) ^ m * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ := by
  have hbase : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (n + 1) :=
    (summable_pow_mul_geometric_of_norm_lt_one m (r := ‖c * q‖)
      (by simpa using hcq)).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hbase.mul_left (2 * Real.exp (1 / (1 - ‖q‖))))
  rw [mul_assoc (((n + 1 : ℕ) : ℂ) ^ m), norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    ← mul_pow, norm_pow]
  calc ((n + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (n + 1) * ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖
      ≤ ((n + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (n + 1) * (2 * Real.exp (1 / (1 - ‖q‖))) :=
        mul_le_mul_of_nonneg_left (norm_qPochhammerInf_pow_succ_le hq (n + 1)) (by positivity)
    _ = (2 * Real.exp (1 / (1 - ‖q‖))) * (((n + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (n + 1)) := by ring

/-- Summability of the defining series of `uchimuraM m c q` for `‖q‖ < 1` and `‖c * q‖ < 1`. -/
theorem summable_uchimuraM_term (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) ^ m * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q :=
  (summable_norm_uchimuraM_term m hq hcq).of_norm

private lemma summable_norm_lambert_double (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦ ‖(p.2 : ℂ) ^ m * c ^ (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ := by
  have hs1 : Summable fun k : ℕ+ ↦ ‖q‖ ^ ((k : ℕ) - 1) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective fun a b h ↦
      PNat.eq (by have ha : 1 ≤ (a : ℕ) := a.2; have hb : 1 ≤ (b : ℕ) := b.2; omega)
  have hs2 : Summable fun d : ℕ+ ↦ ((d : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (d : ℕ) :=
    (summable_pow_mul_geometric_of_norm_lt_one m (r := ‖c * q‖)
      (by simpa using hcq)).comp_injective PNat.coe_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (Summable.mul_of_nonneg hs1 hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hmul_eq : (p.1 : ℕ) * (p.2 : ℕ) = (p.2 : ℕ) + ((p.1 : ℕ) - 1) * (p.2 : ℕ) := by
    have hp1 : (p.1 : ℕ) - 1 + 1 = (p.1 : ℕ) := Nat.sub_add_cancel p.1.2
    calc (p.1 : ℕ) * (p.2 : ℕ) = (((p.1 : ℕ) - 1) + 1) * (p.2 : ℕ) := by rw [hp1]
      _ = (p.2 : ℕ) + ((p.1 : ℕ) - 1) * (p.2 : ℕ) := by ring
  have hq_pow : ‖q‖ ^ (((p.1 : ℕ) - 1) * (p.2 : ℕ)) ≤ ‖q‖ ^ ((p.1 : ℕ) - 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right _ p.2.2)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast, hmul_eq, pow_add,
    norm_mul, mul_pow]
  calc ((p.2 : ℕ) : ℝ) ^ m * ‖c‖ ^ (p.2 : ℕ) * (‖q‖ ^ (p.2 : ℕ) *
          ‖q‖ ^ (((p.1 : ℕ) - 1) * (p.2 : ℕ)))
      ≤ ((p.2 : ℕ) : ℝ) ^ m * ‖c‖ ^ (p.2 : ℕ) * (‖q‖ ^ (p.2 : ℕ) * ‖q‖ ^ ((p.1 : ℕ) - 1)) := by
        gcongr
    _ = ‖q‖ ^ ((p.1 : ℕ) - 1) * (((p.2 : ℕ) : ℝ) ^ m * (‖c‖ ^ (p.2 : ℕ) * ‖q‖ ^ (p.2 : ℕ))) := by
        ring

private lemma summable_norm_uchimuraK_term (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ ‖generalizedDivisorSum (m : ℂ) c (n + 1) * q ^ (n + 1)‖ := by
  have hd := (summable_norm_lambert_double m hq hcq).hasSum.sum_divisorsAntidiagonal
    (f := fun k d ↦ ‖(d : ℂ) ^ m * c ^ d * q ^ (k * d)‖)
  have hsucc := ((hasSum_pnat_iff_hasSum_succ
    (f := fun n ↦ ∑ x ∈ n.divisorsAntidiagonal,
      ‖(x.2 : ℂ) ^ m * c ^ x.2 * q ^ (x.1 * x.2)‖)).mp hd).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsucc
  rw [generalizedDivisorSum_def, Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal' (f := fun k d ↦ ‖(d : ℂ) ^ m * c ^ d * q ^ (k * d)‖)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd_mem ↦ ?_)
  rw [Complex.cpow_natCast, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd_mem)]

/-- Summability of the defining series of `uchimuraK (m + 1) c q` for `‖q‖ < 1` and
`‖c * q‖ < 1`. -/
theorem summable_uchimuraK_term (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ generalizedDivisorSum (m : ℂ) c (n + 1) * q ^ (n + 1) :=
  (summable_norm_uchimuraK_term m hq hcq).of_norm

/-- Lambert-series identity for `uchimuraK (m + 1) c q` when `‖q‖ < 1` and `‖c * q‖ < 1`:
$$K_{m+1,c}(q) = \sum_{d=1}^\infty \frac{d^m c^d q^d}{1 - q^d}.$$ -/
theorem uchimuraK_succ_eq_tsum_lambert (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    uchimuraK (m + 1) c q =
      ∑' d : ℕ, ((d + 1 : ℕ) : ℂ) ^ m * c ^ (d + 1) * q ^ (d + 1) / (1 - q ^ (d + 1)) := by
  have hs := (summable_norm_lambert_double m hq hcq).of_norm
  have hanti := hs.hasSum.sum_divisorsAntidiagonal
    (f := fun k d ↦ (d : ℂ) ^ m * c ^ d * q ^ (k * d))
  have h1 : uchimuraK (m + 1) c q =
      ∑' p : ℕ+ × ℕ+, (p.2 : ℂ) ^ m * c ^ (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
    rw [uchimuraK_succ]
    refine (((hasSum_pnat_iff_hasSum_succ
      (f := fun n ↦ ∑ x ∈ n.divisorsAntidiagonal,
        (x.2 : ℂ) ^ m * c ^ x.2 * q ^ (x.1 * x.2))).mp hanti).congr_fun fun n ↦ ?_).tsum_eq
    rw [Nat.sum_divisorsAntidiagonal' (f := fun k d ↦ (d : ℂ) ^ m * c ^ d * q ^ (k * d)),
      generalizedDivisorSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [Complex.cpow_natCast, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have hs_swap : Summable fun p : ℕ+ × ℕ+ ↦
      (p.1 : ℂ) ^ m * c ^ (p.1 : ℕ) * q ^ ((p.2 : ℕ) * (p.1 : ℕ)) :=
    (Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr hs
  have hswap :
      (∑' p : ℕ+ × ℕ+, (p.2 : ℂ) ^ m * c ^ (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ))) =
        ∑' p : ℕ+ × ℕ+, (p.1 : ℂ) ^ m * c ^ (p.1 : ℕ) * q ^ ((p.2 : ℕ) * (p.1 : ℕ)) :=
    (Equiv.prodComm ℕ+ ℕ+).tsum_eq
      (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℂ) ^ m * c ^ (p.1 : ℕ) * q ^ ((p.2 : ℕ) * (p.1 : ℕ)))
  rw [h1, hswap, hs_swap.tsum_prod,
    tsum_pnat_eq_tsum_succ (f := fun d ↦ ∑' k : ℕ+, (d : ℂ) ^ m * c ^ d * q ^ ((k : ℕ) * d))]
  refine tsum_congr fun d ↦ ?_
  rw [tsum_pnat_eq_tsum_succ (f := fun k ↦ ((d + 1 : ℕ) : ℂ) ^ m * c ^ (d + 1) *
    q ^ (k * (d + 1)))]
  have hgeom : (∑' k : ℕ, ((d + 1 : ℕ) : ℂ) ^ m * c ^ (d + 1) * q ^ ((k + 1) * (d + 1))) =
      (((d + 1 : ℕ) : ℂ) ^ m * c ^ (d + 1) * q ^ (d + 1)) * ∑' k : ℕ, (q ^ (d + 1)) ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
      rw [show (k + 1) * (d + 1) = (d + 1) + (d + 1) * k by ring, pow_add q, pow_mul q]; ring
  have hqd : ‖q ^ (d + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero d)
  rw [hgeom, tsum_geometric_of_norm_lt_one hqd, div_eq_mul_inv]

/-- Telescoping finite $q$-Pochhammer identity over any commutative ring `R`:
$$\sum_{j=0}^M q^j (q^{j+1}; q)_{M - j} = 1.$$ -/
theorem sum_pow_mul_qPochhammer_sub {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), q ^ j * TauCeti.qPochhammer (q ^ (j + 1)) q (M - j) = 1 := by
  let F : ℕ → R := fun j ↦ TauCeti.qPochhammer (q ^ (j + 1)) q (M - j)
  change ∑ j ∈ Finset.range (M + 1), q ^ j * F j = 1
  rw [Finset.sum_range_succ', pow_zero, one_mul]
  have htel : ∑ j ∈ Finset.range M, q ^ (j + 1) * F (j + 1) =
      ∑ j ∈ Finset.range M, (F (j + 1) - F j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjM : j < M := Finset.mem_range.mp hj
      have hstep : F j = (1 - q ^ (j + 1)) * F (j + 1) := by
        dsimp only [F]
        rw [show M - j = (M - (j + 1)) + 1 by omega, TauCeti.qPochhammer_succ_left, ← pow_succ]
      rw [hstep]; ring
  rw [htel, Finset.sum_range_sub, show F M = 1 by simp [F]]; ring

private lemma one_sub_pow_succ_ne_zero' {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    1 - q ^ (k + 1) ≠ 0 := fun hk ↦ by
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [(sub_eq_zero.mp hk).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Finite $q$-Pochhammer rational identity for `‖q‖ < 1`: for every `N : ℕ`,
$$\sum_{n=0}^{N-1} \frac{(q^{n+1}; q)_{N - n}}{1 - q^{N - n}} = N.$$ -/
theorem sum_qPochhammer_div_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        TauCeti.qPochhammer (q ^ (n + 1)) q (N - n) / (1 - q ^ (N - n)) = (N : ℂ) := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Nat.cast_succ, ← ih, Finset.sum_range_succ']
    have h0 : TauCeti.qPochhammer (q ^ (0 + 1)) q (M + 1 - 0) / (1 - q ^ (M + 1 - 0)) =
        q ^ 0 * TauCeti.qPochhammer (q ^ (0 + 1)) q (M - 0) := by
      simp only [zero_add, tsub_zero, pow_zero, pow_one, one_mul]
      rw [TauCeti.qPochhammer_succ q q M, ← pow_succ' q M,
        mul_div_cancel_right₀ _ (one_sub_pow_succ_ne_zero' hq M)]
    have hdiff :
        (∑ k ∈ Finset.range M,
            TauCeti.qPochhammer (q ^ (k + 1 + 1)) q (M + 1 - (k + 1)) /
              (1 - q ^ (M + 1 - (k + 1)))) -
          (∑ n ∈ Finset.range M,
            TauCeti.qPochhammer (q ^ (n + 1)) q (M - n) / (1 - q ^ (M - n))) =
          ∑ k ∈ Finset.range M,
            q ^ (k + 1) * TauCeti.qPochhammer (q ^ (k + 1 + 1)) q (M - (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [show M + 1 - (k + 1) = M - k by omega, ← sub_div,
        show M - k = (M - (k + 1)) + 1 by omega]
      have hpoch :
          TauCeti.qPochhammer (q ^ (k + 1 + 1)) q (M - (k + 1) + 1) -
              TauCeti.qPochhammer (q ^ (k + 1)) q (M - (k + 1) + 1) =
            (1 - q ^ (M - (k + 1) + 1)) *
              (q ^ (k + 1) * TauCeti.qPochhammer (q ^ (k + 1 + 1)) q (M - (k + 1))) := by
        have h := qPochhammer_sub_mul_succ (q ^ (k + 1)) q (M - (k + 1))
        rw [← pow_succ q (k + 1)] at h; linear_combination -h
      rw [hpoch, mul_div_cancel_left₀ _ (one_sub_pow_succ_ne_zero' hq (M - (k + 1)))]
    have hsum1 := sum_pow_mul_qPochhammer_sub q M
    rw [Finset.sum_range_succ'] at hsum1
    linear_combination h0 + hdiff + hsum1

private lemma tsum_pow_mul_qPochhammerInf_succ (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ, (w * q) ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (w * q) q := by
  have hterm : ∀ n : ℕ, (w * q) ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q =
      TauCeti.qPochhammerInf q q * ((w * q) ^ n / TauCeti.qPochhammer q q n) := fun n ↦ by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
    rw [← pow_succ' q n] at hfac
    rw [hfac]; field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq n]
  simp_rw [hterm]; rw [tsum_mul_left, tsum_inv_qPochhammer_mul_pow hq hwq, mul_one_div]

private lemma summable_norm_lambert_term (j : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖((d + 1 : ℕ) : ℂ) ^ j * c ^ (d + 1) * q ^ (d + 1) / (1 - q ^ (d + 1))‖ := by
  have hbase : Summable fun d : ℕ ↦
      (1 - ‖q‖)⁻¹ * (((d + 1 : ℕ) : ℝ) ^ j * ‖c * q‖ ^ (d + 1)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one j (r := ‖c * q‖)
      (by simpa using hcq)).comp_injective Nat.succ_injective).mul_left (1 - ‖q‖)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hbase
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
    norm_mul, mul_pow]
  calc ((d + 1 : ℕ) : ℝ) ^ j * ‖c‖ ^ (d + 1) * ‖q‖ ^ (d + 1) / ‖1 - q ^ (d + 1)‖
      ≤ ((d + 1 : ℕ) : ℝ) ^ j * ‖c‖ ^ (d + 1) * ‖q‖ ^ (d + 1) / (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq)
          (one_sub_norm_le_norm_one_sub_pow hq d)
    _ = (1 - ‖q‖)⁻¹ * (((d + 1 : ℕ) : ℝ) ^ j * (‖c‖ ^ (d + 1) * ‖q‖ ^ (d + 1))) := by ring

/-- Algebraic convolution recurrence expressing `uchimuraM (m + 1) c q` in terms of `uchimuraM` and
`uchimuraK` for `‖q‖ < 1` and `‖c * q‖ < 1`. -/
theorem uchimuraM_succ_eq_sum_uchimuraK (m : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    uchimuraM (m + 1) c q =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) *
          (if k = 0 then TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q
            else uchimuraM k c q) * uchimuraK (m - k + 1) c q := by
  let f : ℕ → ℕ → ℂ := fun k n ↦
    (n : ℂ) ^ k * c ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q
  let g : ℕ → ℕ → ℂ := fun j d ↦ if d = 0 then 0 else (d : ℂ) ^ j * c ^ d * q ^ d / (1 - q ^ d)
  have hsf : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖f k n‖ := fun k ↦ by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_uchimuraM_term k hq hcq).congr fun n ↦ by simp [f]
  have hsg : ∀ j : ℕ, Summable fun d : ℕ ↦ ‖g j d‖ := fun j ↦ by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_lambert_term j hq hcq).congr fun d ↦ by simp [g]
  have hf_tsum : ∀ k : ℕ, (∑' n : ℕ, f k n) =
      if k = 0 then TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q
      else uchimuraM k c q := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_left rfl, ← tsum_pow_mul_qPochhammerInf_succ c hq hcq]
      exact tsum_congr fun n ↦ by simp [f, mul_pow, mul_assoc]
    · rw [ite_eq_right hk.ne', (hsf k).of_norm.tsum_eq_zero_add,
        show f k 0 = 0 by simp [f, zero_pow hk.ne'], zero_add, uchimuraM_def]
  have hg_tsum : ∀ j : ℕ, (∑' d : ℕ, g j d) = uchimuraK (j + 1) c q := fun j ↦ by
    rw [(hsg j).of_norm.tsum_eq_zero_add, show g j 0 = 0 by simp [g], zero_add,
      uchimuraK_succ_eq_tsum_lambert j hq hcq]
    exact tsum_congr fun d ↦ by simp [g]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℂ) *
          (if k = 0 then TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q
            else uchimuraM k c q) * uchimuraK (m - k + 1) c q =
        ∑' N : ℕ, (m.choose k : ℂ) * ∑ n ∈ Finset.range (N + 1), f k n * g (m - k) (N - n) :=
    fun k _ ↦ by
      rw [← hf_tsum k, ← hg_tsum (m - k), mul_assoc,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsf k) (hsg (m - k)), tsum_mul_left]
  rw [Finset.sum_congr rfl hterm]
  have hs_range : ∀ k ∈ Finset.range (m + 1), Summable fun N : ℕ ↦
      (m.choose k : ℂ) * ∑ n ∈ Finset.range (N + 1), f k n * g (m - k) (N - n) := fun k _ ↦
    ((summable_norm_sum_mul_range_of_summable_norm (hsf k) (hsg (m - k))).of_norm).mul_left _
  rw [← Summable.tsum_finsetSum hs_range, (summable_sum hs_range).tsum_eq_zero_add,
    show (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℂ) * ∑ n ∈ Finset.range 1, f k n * g (m - k) (0 - n)) = 0 by simp [g],
    zero_add, uchimuraM_def]
  symm; refine tsum_congr fun M ↦ ?_
  set N := M + 1
  have hdrop : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℂ) * (∑ n ∈ Finset.range (N + 1), f k n * g (m - k) (N - n)) =
        ∑ n ∈ Finset.range N, (m.choose k : ℂ) * (f k n * g (m - k) (N - n)) := fun k _ ↦ by
    rw [Finset.sum_range_succ, tsub_self, show g (m - k) 0 = 0 by simp [g], mul_zero, add_zero,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hdrop, Finset.sum_comm]
  have hinner : ∀ n ∈ Finset.range N,
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (f k n * g (m - k) (N - n))) =
        ((N : ℂ) ^ m * c ^ N * q ^ N * TauCeti.qPochhammerInf (q ^ (N + 1)) q) *
          (TauCeti.qPochhammer (q ^ (n + 1)) q (N - n) / (1 - q ^ (N - n))) := fun n hn ↦ by
    have hnN : n < N := Finset.mem_range.mp hn
    have hpoch : TauCeti.qPochhammerInf (q ^ (n + 1)) q =
        TauCeti.qPochhammer (q ^ (n + 1)) q (N - n) * TauCeti.qPochhammerInf (q ^ (N + 1)) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (n + 1)) (N - n), ← pow_add,
        show n + 1 + (N - n) = N + 1 by omega]
    have hbinom : (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (n : ℂ) ^ k * ((N - n : ℕ) : ℂ) ^ (m - k)) = (N : ℂ) ^ m := by
      have hb := add_pow (n : ℂ) ((N - n : ℕ) : ℂ) m
      rw [show (n : ℂ) + ((N - n : ℕ) : ℂ) = (N : ℂ) by exact_mod_cast Nat.add_sub_of_le hnN.le]
        at hb
      rw [hb]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    set CN : ℂ := c ^ N * q ^ N * TauCeti.qPochhammerInf (q ^ (N + 1)) q *
      (TauCeti.qPochhammer (q ^ (n + 1)) q (N - n) / (1 - q ^ (N - n)))
    calc (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (f k n * g (m - k) (N - n)))
        = (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * (n : ℂ) ^ k * ((N - n : ℕ) : ℂ) ^ (m - k)) * CN := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [f, g, CN]; rw [ite_eq_right (by omega : N - n ≠ 0), hpoch]
          have hc_pow : c ^ n * c ^ (N - n) = c ^ N := by rw [← pow_add, Nat.add_sub_of_le hnN.le]
          have hq_pow : q ^ n * q ^ (N - n) = q ^ N := by rw [← pow_add, Nat.add_sub_of_le hnN.le]
          linear_combination
            (m.choose k : ℂ) * (n : ℂ) ^ k * ((N - n : ℕ) : ℂ) ^ (m - k) *
              TauCeti.qPochhammerInf (q ^ (N + 1)) q *
              (TauCeti.qPochhammer (q ^ (n + 1)) q (N - n) / (1 - q ^ (N - n))) *
              (q ^ N * hc_pow + c ^ n * c ^ (N - n) * hq_pow)
      _ = _ := by rw [hbinom]; dsimp only [CN]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_qPochhammer_div_one_sub_pow hq N]
  dsimp only [N]; rw [pow_succ]; ring

/-- Generalized Uchimura Bell-polynomial identity: for `1 ≤ m`, `‖q‖ < 1`, and `‖c * q‖ < 1`,
$$M_{m,c}(q) = \frac{(q; q)_\infty}{(c q; q)_\infty} Y_m(K_{1,c}(q), \dots, K_{m,c}(q)).$$ -/
theorem uchimuraM_eq_completeBellPoly {m : ℕ} (hm : 1 ≤ m) (c : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    uchimuraM m c q =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) *
        MvPolynomial.aeval (fun i : Fin m ↦ uchimuraK (i.val + 1) c q)
          (completeBellMvPoly m) := by
  set a₀ : ℂ := TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q
  have hall : ∀ n : ℕ, (if n = 0 then a₀ else uchimuraM n c q) =
      a₀ * MvPolynomial.aeval (fun i : Fin n ↦ uchimuraK (i.val + 1) c q)
        (completeBellMvPoly n) := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [ite_eq_right (Nat.succ_ne_zero k), uchimuraM_succ_eq_sum_uchimuraK k c hq hcq,
          aeval_completeBellMvPoly_succ k, Finset.mul_sum]
        refine Finset.sum_bij
          (fun i hi ↦ (⟨k - i, by have := Finset.mem_range.mp hi; omega⟩ : Fin (k + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := Finset.mem_range.mp hi₁
            have := Finset.mem_range.mp hi₂
            have hval := congrArg Fin.val h
            dsimp at hval; omega)
          (fun r _ ↦ ⟨k - r.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
          fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k - (k - j) = j := by omega
        have hlhs_eq : (if j = 0 then a₀ else uchimuraM j c q) =
            if k - (k - j) = 0 then a₀ else uchimuraM (k - (k - j)) c q := by
          rw [hsub]
        dsimp only
        rw [hlhs_eq, ih (k - (k - j)) (by omega), Nat.choose_symm hjk]
        ring
  have hm_eq := hall m
  rwa [ite_eq_right (by omega : m ≠ 0)] at hm_eq

/-- Formal exponential generating function identity for `uchimuraM` and `uchimuraK` when
`‖q‖ < 1` and `‖c * q‖ < 1`. -/
theorem uchimura_egf_eq (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    PowerSeries.C (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) *
        (PowerSeries.exp ℂ).subst
          (PowerSeries.mk fun m ↦ uchimuraK m c q / (m.factorial : ℂ)) =
      PowerSeries.C (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) +
        PowerSeries.mk fun m ↦ if m = 0 then 0 else uchimuraM m c q / (m.factorial : ℂ) := by
  have hsubst : (PowerSeries.mk fun k ↦ uchimuraK k c q / (k.factorial : ℂ)) =
      PowerSeries.mk fun k ↦
        if k = 0 then 0 else algebraMap ℚ ℂ (1 / (k.factorial : ℚ)) * uchimuraK k c q := by
    ext k; rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [hk.ne', div_eq_inv_mul]
  rw [hsubst, exp_subst_egf_eq_completeBellMvPoly, mul_add, mul_one]
  congr 1; ext m; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hm.ne', ↓reduceIte, map_div₀,
      map_one, map_natCast, uchimuraM_eq_completeBellPoly hm c hq hcq]; ring

private lemma fubini_of_norm_le {f : ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℝ}
    (hB0 : ∀ a b, 0 ≤ B a b) (hle : ∀ a b, ‖f a b‖ ≤ B a b)
    (hcol : ∀ b, Summable fun a ↦ B a b) (hsum : Summable fun b ↦ ∑' a, B a b) :
    (Summable fun a ↦ ∑' b, f a b) ∧ (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have hsB_swap : Summable fun p : ℕ × ℕ ↦ B p.2 p.1 :=
    (summable_prod_of_nonneg fun p ↦ hB0 p.2 p.1).mpr ⟨hcol, hsum⟩
  have hs_norm : Summable (Function.uncurry fun a b ↦ ‖f a b‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hle p.1 p.2)
      ((Equiv.prodComm ℕ ℕ).summable_iff.mp hsB_swap)
  obtain ⟨h1, h2⟩ := (summable_prod_of_nonneg (f := Function.uncurry fun a b ↦ ‖f a b‖)
    (fun _ ↦ norm_nonneg _)).mp hs_norm
  exact ⟨Summable.of_norm_bounded h2 fun a ↦ norm_tsum_le_tsum_norm (h1 a),
    hs_norm.of_norm.tsum_comm.symm⟩

private lemma tsum_pow_mul_exp_term_succ (z : ℂ) :
    (∑' m : ℕ, z ^ (m + 1) / ((m + 1).factorial : ℂ)) = Complex.exp z - 1 := by
  have hexp : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun k ↦ by simp [div_eq_inv_mul]
  simpa using ((hasSum_nat_add_iff' 1).mpr hexp).tsum_eq

private lemma tsum_egf_of_geom_bound {u : ℕ → ℂ} {C rcq : ℝ} {t : ℂ}
    (hC0 : 0 ≤ C) (hr0 : 0 ≤ rcq) (hrt : rcq * Real.exp ‖t‖ < 1)
    (hu : ∀ k : ℕ, ‖u k‖ ≤ C * rcq ^ (k + 1)) :
    (∑' m : ℕ, (∑' k : ℕ, u k * ((k + 1 : ℕ) : ℂ) ^ (m + 1)) *
        t ^ (m + 1) / ((m + 1).factorial : ℂ)) =
      ∑' k : ℕ, u k * ((Complex.exp t) ^ (k + 1) - 1) := by
  have hs_rexp : ∀ k : ℕ,
      Summable (fun m : ℕ ↦ (((k + 1 : ℕ) : ℝ) * ‖t‖) ^ (m + 1) / ((m + 1).factorial : ℝ)) ∧
        (∑' m : ℕ, (((k + 1 : ℕ) : ℝ) * ‖t‖) ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤
          (Real.exp ‖t‖) ^ (k + 1) := fun k ↦ by
    set x : ℝ := ((k + 1 : ℕ) : ℝ) * ‖t‖
    have hx : HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp x).congr_fun fun j ↦ by simp [div_eq_inv_mul]
    have hshift := (hasSum_nat_add_iff' 1).mpr hx
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at hshift
    refine ⟨hshift.summable, ?_⟩
    rw [hshift.tsum_eq, show x = ((k + 1 : ℕ) : ℝ) * ‖t‖ from rfl, Real.exp_nat_mul]; linarith
  let F : ℕ → ℕ → ℂ := fun m k ↦
    u k * ((((k + 1 : ℕ) : ℂ) * t) ^ (m + 1) / ((m + 1).factorial : ℂ))
  have hfub := (fubini_of_norm_le (f := F)
    (B := fun m k ↦ (C * rcq ^ (k + 1)) *
      ((((k + 1 : ℕ) : ℝ) * ‖t‖) ^ (m + 1) / ((m + 1).factorial : ℝ)))
    (fun _ _ ↦ by positivity) (fun m k ↦ ?_) (fun k ↦ (hs_rexp k).1.mul_left _) ?_).2
  · have hrow : ∀ m : ℕ, (∑' k : ℕ, u k * ((k + 1 : ℕ) : ℂ) ^ (m + 1)) *
        t ^ (m + 1) / ((m + 1).factorial : ℂ) = ∑' k : ℕ, F m k := fun m ↦ by
      rw [← tsum_mul_right, ← tsum_div_const]
      exact tsum_congr fun k ↦ by dsimp [F]; rw [mul_pow]; ring
    simp_rw [hrow]; rw [hfub]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]; rw [tsum_mul_left, tsum_pow_mul_exp_term_succ, Complex.exp_nat_mul]
  · dsimp only [F]; rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (hu k) (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) hrt).comp_injective
        Nat.succ_injective).mul_left C)
    rw [tsum_mul_left]
    calc (C * rcq ^ (k + 1)) * _ ≤ (C * rcq ^ (k + 1)) * (Real.exp ‖t‖) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (hs_rexp k).2 (by positivity)
      _ = C * (rcq * Real.exp ‖t‖) ^ (k + 1) := by rw [mul_pow]; ring

private lemma cexp_tsum_pow_div_lambert (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    Summable (fun d : ℕ ↦
        (w ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) * (q ^ (d + 1) / (1 - q ^ (d + 1)))) ∧
      Complex.exp (∑' d : ℕ,
        (w ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) * (q ^ (d + 1) / (1 - q ^ (d + 1)))) =
        (TauCeti.qPochhammerInf (w * q) q)⁻¹ := by
  let J : ℕ → ℕ → ℂ := fun d n ↦ (w * q ^ (n + 1)) ^ (d + 1) / ((d + 1 : ℕ) : ℂ)
  have hwqn_le : ∀ n : ℕ, ‖w * q ^ (n + 1)‖ ≤ ‖w * q‖ * ‖q‖ ^ n := fun n ↦ by
    rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
  have hsn_lt : ∀ n : ℕ, ‖w * q‖ * ‖q‖ ^ n < 1 := fun n ↦
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hwq
  have hwqn_lt : ∀ n : ℕ, ‖w * q ^ (n + 1)‖ < 1 := fun n ↦ (hwqn_le n).trans_lt (hsn_lt n)
  have hfub : (Summable fun d ↦ ∑' n, J d n) ∧ (∑' d, ∑' n, J d n) = ∑' n, ∑' d, J d n := by
    refine fubini_of_norm_le (B := fun d n ↦ (‖w * q‖ * ‖q‖ ^ n) ^ (d + 1))
      (fun _ _ ↦ by positivity) (fun d n ↦ ?_)
      (fun n ↦ (summable_geometric_of_lt_one (by positivity) (hsn_lt n)).comp_injective
        Nat.succ_injective) ?_
    · dsimp only [J]; rw [norm_div, norm_pow, Complex.norm_natCast]
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos d)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hwqn_le n) (d + 1))
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖w * q‖ / (1 - ‖w * q‖)))
      set sn : ℝ := ‖w * q‖ * ‖q‖ ^ n
      have hsn_le : sn ≤ ‖w * q‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (hsn_lt n), ← div_eq_mul_inv]
      calc sn / (1 - sn) ≤ sn / (1 - ‖w * q‖) :=
            div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hwq) (by linarith)
        _ = (‖w * q‖ / (1 - ‖w * q‖)) * ‖q‖ ^ n := by dsimp [sn]; ring
  have hrow : ∀ d : ℕ, (∑' n : ℕ, J d n) =
      (w ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) * (q ^ (d + 1) / (1 - q ^ (d + 1))) := fun d ↦ by
    have hterm : ∀ n : ℕ, J d n =
        (w ^ (d + 1) / ((d + 1 : ℕ) : ℂ) * q ^ (d + 1)) * (q ^ (d + 1)) ^ n := fun n ↦ by
      dsimp only [J]
      rw [mul_pow, ← pow_mul, show (n + 1) * (d + 1) = (d + 1) + (d + 1) * n by ring,
        pow_add q, pow_mul q]; ring
    simp_rw [hterm]
    have hqd : ‖q ^ (d + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero d)
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqd]; ring
  have hcol : ∀ n : ℕ, (∑' d : ℕ, J d n) = -Complex.log (1 - w * q ^ (n + 1)) := fun n ↦
    (((Complex.hasSum_taylorSeries_neg_log' (hwqn_lt n)).congr_fun fun d ↦ by
      dsimp [J]; push_cast; rfl)).tsum_eq
  refine ⟨hfub.1.congr hrow, ?_⟩
  have hswap := hfub.2; simp_rw [hrow, hcol] at hswap
  have hs_log : Summable fun n : ℕ ↦ Complex.log (1 - w * q ^ (n + 1)) := by
    have hs_pow : Summable fun n : ℕ ↦ -(w * q ^ (n + 1)) :=
      ((summable_geometric_of_norm_lt_one hq).mul_left (-(w * q))).congr fun n ↦ by
        rw [pow_succ']; ring
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs_pow
  have hfactor_ne : ∀ n : ℕ, 1 - w * q ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have := hwqn_lt n; rw [(sub_eq_zero.mp h0).symm, norm_one] at this; exact lt_irrefl 1 this
  rw [hswap, tsum_neg, Complex.exp_neg, Complex.cexp_tsum_eq_tprod hfactor_ne hs_log]
  have hmult : Multipliable fun n : ℕ ↦ 1 - w * q ^ (n + 1 + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (w * q)).congr fun n ↦ by rw [pow_succ q (n + 1)]; ring
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - w * q ^ (n + 1)) hmult, TauCeti.qPochhammerInf_def]
  simp only [zero_add, pow_one]; congr 2; exact tprod_congr fun n ↦ by rw [pow_succ q (n + 1)]; ring

/-- Analytic exponential generating function identity for `uchimuraM` and `uchimuraK` when
`‖q‖ < 1` and `‖c * q‖ * Real.exp ‖t‖ < 1`. -/
theorem uchimura_analytic_egf_eq (c t : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hcqt : ‖c * q‖ * Real.exp ‖t‖ < 1) :
    (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) *
        Complex.exp
          (∑' m : ℕ, uchimuraK (m + 1) c q * t ^ (m + 1) / ((m + 1).factorial : ℂ)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q +
        ∑' m : ℕ, uchimuraM (m + 1) c q * t ^ (m + 1) / ((m + 1).factorial : ℂ) := by
  have hcq : ‖c * q‖ < 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg t))).trans_lt hcqt
  have hcetq : ‖c * Complex.exp t * q‖ < 1 := by
    calc ‖c * Complex.exp t * q‖ = ‖c * q‖ * Real.exp t.re := by
          rw [show c * Complex.exp t * q = (c * q) * Complex.exp t by ring, norm_mul,
            Complex.norm_exp]
      _ ≤ ‖c * q‖ * Real.exp ‖t‖ :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Complex.re_le_norm t)) (norm_nonneg _)
      _ < 1 := hcqt
  have hrhs_eval :
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q +
          (∑' m : ℕ, uchimuraM (m + 1) c q * t ^ (m + 1) / ((m + 1).factorial : ℂ)) =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * Complex.exp t * q) q := by
    let uM : ℕ → ℂ := fun n ↦ c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q
    have hM_eq : ∀ m : ℕ, uchimuraM (m + 1) c q = ∑' n : ℕ, uM n * ((n + 1 : ℕ) : ℂ) ^ (m + 1) :=
      fun m ↦ by rw [uchimuraM_def]; exact tsum_congr fun n ↦ by dsimp [uM]; ring
    simp_rw [hM_eq]
    rw [tsum_egf_of_geom_bound (C := 2 * Real.exp (1 / (1 - ‖q‖))) (by positivity)
      (norm_nonneg (c * q)) hcqt fun n ↦ by
        dsimp [uM]; rw [← mul_pow, norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_qPochhammerInf_pow_succ_le hq (n + 1))
          (by positivity)]
    have hs_cet : Summable fun n : ℕ ↦
        (c * Complex.exp t * q) ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q :=
      (summable_uchimuraM_term 0 hq hcetq).congr fun n ↦ by simp [mul_pow, mul_assoc]
    have hs_c : Summable fun n : ℕ ↦
        (c * q) ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q :=
      (summable_uchimuraM_term 0 hq hcq).congr fun n ↦ by simp [mul_pow, mul_assoc]
    have hdiff : (∑' n : ℕ, uM n * ((Complex.exp t) ^ (n + 1) - 1)) =
        (∑' n : ℕ, (c * Complex.exp t * q) ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) -
          ∑' n : ℕ, (c * q) ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
      rw [← hs_cet.tsum_sub hs_c]; exact tsum_congr fun n ↦ by dsimp [uM]; simp only [mul_pow]; ring
    rw [hdiff]
    have h0_cet := tsum_pow_mul_qPochhammerInf_succ (c * Complex.exp t) hq hcetq
    have h0_c := tsum_pow_mul_qPochhammerInf_succ c hq hcq
    rw [((summable_nat_add_iff 1).mp hs_cet).tsum_eq_zero_add] at h0_cet
    rw [((summable_nat_add_iff 1).mp hs_c).tsum_eq_zero_add] at h0_c
    simp only [pow_zero, one_mul, Nat.add_assoc] at h0_cet h0_c
    linear_combination h0_cet - h0_c
  obtain ⟨hs_cet_l, hexp_cet⟩ := cexp_tsum_pow_div_lambert (c * Complex.exp t) hq hcetq
  obtain ⟨hs_c_l, hexp_c⟩ := cexp_tsum_pow_div_lambert c hq hcq
  have hlhs_sum :
      (∑' m : ℕ, uchimuraK (m + 1) c q * t ^ (m + 1) / ((m + 1).factorial : ℂ)) =
        (∑' d : ℕ, ((c * Complex.exp t) ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) *
            (q ^ (d + 1) / (1 - q ^ (d + 1)))) -
          (∑' d : ℕ, (c ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) * (q ^ (d + 1) / (1 - q ^ (d + 1)))) := by
    let uK : ℕ → ℂ := fun d ↦
      (c ^ (d + 1) / ((d + 1 : ℕ) : ℂ)) * (q ^ (d + 1) / (1 - q ^ (d + 1)))
    have hK_eq : ∀ m : ℕ,
        uchimuraK (m + 1) c q = ∑' d : ℕ, uK d * ((d + 1 : ℕ) : ℂ) ^ (m + 1) := fun m ↦ by
      rw [uchimuraK_succ_eq_tsum_lambert m hq hcq]; refine tsum_congr fun d ↦ ?_
      have hd_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      dsimp [uK]; rw [pow_succ ((d + 1 : ℕ) : ℂ) m]; field_simp [hd_ne]
    simp_rw [hK_eq]
    rw [tsum_egf_of_geom_bound (C := (1 - ‖q‖)⁻¹) (by positivity) (norm_nonneg (c * q)) hcqt
      fun d ↦ by
        dsimp [uK]; rw [norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
          norm_mul, mul_pow]
        have hd1 : ‖c‖ ^ (d + 1) / ((d + 1 : ℕ) : ℝ) ≤ ‖c‖ ^ (d + 1) :=
          div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos d)
        have hd2 : ‖q‖ ^ (d + 1) / ‖1 - q ^ (d + 1)‖ ≤ ‖q‖ ^ (d + 1) / (1 - ‖q‖) :=
          div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq)
            (one_sub_norm_le_norm_one_sub_pow hq d)
        calc (‖c‖ ^ (d + 1) / ((d + 1 : ℕ) : ℝ)) * (‖q‖ ^ (d + 1) / ‖1 - q ^ (d + 1)‖)
            ≤ ‖c‖ ^ (d + 1) * (‖q‖ ^ (d + 1) / (1 - ‖q‖)) :=
              mul_le_mul hd1 hd2 (by positivity) (by positivity)
          _ = (1 - ‖q‖)⁻¹ * (‖c‖ ^ (d + 1) * ‖q‖ ^ (d + 1)) := by ring,
      ← hs_cet_l.tsum_sub hs_c_l]
    exact tsum_congr fun d ↦ by dsimp [uK]; rw [mul_pow]; ring
  rw [hrhs_eval, hlhs_sum, Complex.exp_sub, hexp_cet, hexp_c]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcq]

/-- Classical Uchimura formal exponential generating function identity ($c = 1$) for `‖q‖ < 1`. -/
theorem uchimura_egf_one_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (PowerSeries.exp ℂ).subst
        (PowerSeries.mk fun m ↦ uchimuraK m 1 q / (m.factorial : ℂ)) =
      1 + PowerSeries.mk fun m ↦ if m = 0 then 0 else uchimuraM m 1 q / (m.factorial : ℂ) := by
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  simpa [div_self hqq_ne] using uchimura_egf_eq 1 hq (by simpa using hq)

/-- Classical Uchimura analytic exponential generating function identity ($c = 1$) for `‖q‖ < 1`
and `‖q‖ * Real.exp ‖t‖ < 1`. -/
theorem uchimura_analytic_egf_one_eq (t : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hqt : ‖q‖ * Real.exp ‖t‖ < 1) :
    Complex.exp
        (∑' m : ℕ, uchimuraK (m + 1) 1 q * t ^ (m + 1) / ((m + 1).factorial : ℂ)) =
      1 + ∑' m : ℕ, uchimuraM (m + 1) 1 q * t ^ (m + 1) / ((m + 1).factorial : ℂ) := by
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  simpa [div_self hqq_ne] using uchimura_analytic_egf_eq 1 t hq (by simpa using hqt)

/-- Classical Uchimura Bell-polynomial identity ($c = 1$): for `1 ≤ m` and `‖q‖ < 1`,
$$M_m(q) = Y_m(K_1(q), \dots, K_m(q)).$$ -/
theorem uchimuraM_one_eq_completeBellPoly {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraM m 1 q =
      MvPolynomial.aeval (fun i : Fin m ↦ uchimuraK (i.val + 1) 1 q)
        (completeBellMvPoly m) := by
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  simpa [div_self hqq_ne] using uchimuraM_eq_completeBellPoly hm 1 hq (by simpa using hq)

end Papers.arxiv_2210_03457
