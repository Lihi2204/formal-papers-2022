module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An elementary proof of the
   rationality of $\zeta(2n)/\pi^{2n}$", arXiv:2203.13930 (v2),
   https://arxiv.org/abs/2203.13930v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2203_13930.CotangentFactorization

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic

/-!
# Polynomial Representations and Asymptotics of Trigonometric Power Sums

This module formalizes parts (i) and (ii) of Tom Moshaiov's main theorem (`arXiv:2203.13930v2`):

* The rational sequence $(a_k)_{k \ge 1}$ defined recursively by
  $$a_k = (-1)^{k-1}\left(\frac{4^k k}{(2k)!} +
    \sum_{\ell=1}^{k-1} \frac{(-1)^\ell 4^{k-\ell}}{(2k-2\ell)!} a_\ell\right)$$
  with $a_1 = 2$ and $a_k > 0$ for all $k \ge 1$;
* Theorem (i): for every $k \ge 1$, the cotangent power sum
  $$P_k(n) = \sum_{\ell=1}^n \cot^{2k}\!\left(\frac{2\ell - 1}{4n}\pi\right)$$
  agrees for all $n \ge 1$ with a polynomial in $n$ of degree $2k$ and leading coefficient $a_k$;
* Theorem (ii): for every $k \ge 1$, the cosecant power sum
  $$Q_k(n) = \sum_{\ell=1}^n \sin^{-2k}\!\left(\frac{2\ell - 1}{4n}\pi\right)$$
  agrees for all $n \ge 1$ with a polynomial in $n$ of degree $2k$ and leading coefficient $a_k$;
* Asymptotic limits $P_k(n) / n^{2k} \to a_k$ and $Q_k(n) / n^{2k} \to a_k$ as $n \to \infty$.

## Main declarations

* `Papers.arxiv_2203_13930.zetaCoeffRat`: the rational sequence $a_k \in \mathbb{Q}$.
* `Papers.arxiv_2203_13930.zetaCoeff`: the real-cast sequence $(a_k : \mathbb{R})$.
* `Papers.arxiv_2203_13930.cotPowerSum`: $P_k(n) = \sum_{\ell=1}^n \cot^{2k}(\theta_\ell)$.
* `Papers.arxiv_2203_13930.sinInvPowerSum`: $Q_k(n) = \sum_{\ell=1}^n \sin^{-2k}(\theta_\ell)$.
* `Papers.arxiv_2203_13930.cotPowerSum_eq_poly`: Theorem (i).
* `Papers.arxiv_2203_13930.sinInvPowerSum_eq_poly`: Theorem (ii).
* `Papers.arxiv_2203_13930.tendsto_cotPowerSum_div_pow`: $P_k(n) / n^{2k} \to a_k$.
* `Papers.arxiv_2203_13930.tendsto_sinInvPowerSum_div_pow`: $Q_k(n) / n^{2k} \to a_k$.

## Source correspondence

* Recursive definition of $(a_k)_{k=1}^\infty$ and $a_1 = 2$
  (`main.tex`, lines 33–35).
* Theorem (i) (`main.tex`, line 37) and proof
  (`main.tex`, lines 57–60).
* Theorem (ii) (`main.tex`, line 38) and proof
  (`main.tex`, lines 63–66).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13930

open Filter Finset Polynomial
open scoped Topology

/-- The rational sequence `a_k ∈ ℚ` defined recursively for `k ≥ 1` (with `a_0 = 0`). -/
def zetaCoeffRat (k : ℕ) : ℚ :=
  if k = 0 then 0
  else
    (-1 : ℚ) ^ (k - 1) *
      ((4 : ℚ) ^ k * (k : ℚ) / ((2 * k).factorial : ℚ) +
        ∑ l ∈ (Ico 1 k).attach,
          have : l.1 < k := (mem_Ico.mp l.2).2
          (-1 : ℚ) ^ l.1 * (4 : ℚ) ^ (k - l.1) / ((2 * (k - l.1)).factorial : ℚ) *
            zetaCoeffRat l.1)
termination_by k

/-- Unfolding equation for `zetaCoeffRat` at `1 ≤ k`. -/
theorem zetaCoeffRat_eq {k : ℕ} (hk : 1 ≤ k) :
    zetaCoeffRat k =
      (-1 : ℚ) ^ (k - 1) *
        ((4 : ℚ) ^ k * (k : ℚ) / ((2 * k).factorial : ℚ) +
          ∑ l ∈ Ico 1 k,
            (-1 : ℚ) ^ l * (4 : ℚ) ^ (k - l) / ((2 * (k - l)).factorial : ℚ) *
              zetaCoeffRat l) := by
  conv_lhs => rw [zetaCoeffRat]
  rw [ite_eq_right (by omega),
    Finset.sum_attach (Ico 1 k)
      (fun l => (-1 : ℚ) ^ l * (4 : ℚ) ^ (k - l) / ((2 * (k - l)).factorial : ℚ) *
        zetaCoeffRat l)]

/-- Base case `a_1 = 2`. -/
theorem zetaCoeffRat_one : zetaCoeffRat 1 = 2 := by
  rw [zetaCoeffRat_eq le_rfl]
  norm_num

/-- Second coefficient `a_2 = 8 / 3`. -/
theorem zetaCoeffRat_two : zetaCoeffRat 2 = 8 / 3 := by
  rw [zetaCoeffRat_eq (by omega)]
  have hsum :
      (∑ l ∈ Ico 1 2,
        (-1 : ℚ) ^ l * (4 : ℚ) ^ (2 - l) / ((2 * (2 - l)).factorial : ℚ) * zetaCoeffRat l) =
      (-1 : ℚ) ^ 1 * (4 : ℚ) ^ 1 / ((2 * 1).factorial : ℚ) * zetaCoeffRat 1 := by
    rw [show Ico 1 2 = {1} by decide, sum_singleton]
  rw [hsum, zetaCoeffRat_one]
  norm_num

/-- The real-valued sequence `(a_k : ℝ)`. -/
noncomputable def zetaCoeff (k : ℕ) : ℝ :=
  (zetaCoeffRat k : ℝ)

/-- Unfolding formula for `zetaCoeff`. -/
lemma zetaCoeff_def (k : ℕ) : zetaCoeff k = (zetaCoeffRat k : ℝ) := by
  rfl

/-- Real-valued unfolding equation for `zetaCoeff` at `1 ≤ k`. -/
theorem zetaCoeff_eq {k : ℕ} (hk : 1 ≤ k) :
    zetaCoeff k =
      (-1 : ℝ) ^ (k - 1) *
        ((4 : ℝ) ^ k * (k : ℝ) / ((2 * k).factorial : ℝ) +
          ∑ l ∈ Ico 1 k,
            (-1 : ℝ) ^ l * (4 : ℝ) ^ (k - l) / ((2 * (k - l)).factorial : ℝ) *
              zetaCoeff l) := by
  rw [zetaCoeff_def, zetaCoeffRat_eq hk]
  push_cast
  simp only [zetaCoeff_def]

/-- The cotangent power sum `P_k(n) = ∑ l = 1..n, cot((2 * l - 1) / (4 * n) * π) ^ (2 * k)`. -/
noncomputable def cotPowerSum (k n : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 n, Real.cot (cotNodeAngle n l) ^ (2 * k)

/-- Unfolding formula for `cotPowerSum`. -/
lemma cotPowerSum_def (k n : ℕ) :
    cotPowerSum k n = ∑ l ∈ Icc 1 n, Real.cot (cotNodeAngle n l) ^ (2 * k) := by
  rfl

/-- The cosecant power sum `Q_k(n) = ∑ l = 1..n, sin((2 * l - 1) / (4 * n) * π)⁻¹ ^ (2 * k)`. -/
noncomputable def sinInvPowerSum (k n : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 n, (Real.sin (cotNodeAngle n l))⁻¹ ^ (2 * k)

/-- Unfolding formula for `sinInvPowerSum`. -/
lemma sinInvPowerSum_def (k n : ℕ) :
    sinInvPowerSum k n = ∑ l ∈ Icc 1 n, (Real.sin (cotNodeAngle n l))⁻¹ ^ (2 * k) := by
  rfl

private lemma natDegree_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine (natDegree_add_le _ _).trans (max_le (hf a (mem_insert_self a s)) ?_)
    exact ih fun i hi => hf i (mem_insert_of_mem hi)

private lemma coeff_mul_add_of_natDegree_le {p q : ℝ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hxa : a < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hxa), zero_mul]
    · have hxb : b < x.2 := by
        have : x.1 ≠ a ∨ x.2 ≠ b := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hxb), mul_zero]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_antidiagonal]

/-- Polynomial in `ℝ[X]` interpolating `n ↦ (2 * n).choose (2 * k)`. -/
noncomputable def chooseTwoMulPoly (k : ℕ) : ℝ[X] :=
  C (((2 * k).factorial : ℝ)⁻¹) * (descPochhammer ℝ (2 * k)).comp (C (2 : ℝ) * X)

private lemma chooseTwoMulPoly_eval (k n : ℕ) :
    (chooseTwoMulPoly k).eval (n : ℝ) = ((2 * n).choose (2 * k) : ℝ) := by
  rw [chooseTwoMulPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
  rw [Nat.cast_choose_eq_descPochhammer_div ℝ (2 * n) (2 * k), div_eq_inv_mul,
    Nat.cast_mul, Nat.cast_ofNat]

private lemma chooseTwoMulPoly_deg_and_coeff (k : ℕ) :
    (chooseTwoMulPoly k).natDegree = 2 * k ∧
      (chooseTwoMulPoly k).coeff (2 * k) = (4 : ℝ) ^ k / ((2 * k).factorial : ℝ) := by
  have hlin_deg : (C (2 : ℝ) * X).natDegree = 1 := by
    rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X]
  have hlin_lc : (C (2 : ℝ) * X).leadingCoeff = 2 := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have hcomp_deg : ((descPochhammer ℝ (2 * k)).comp (C (2 : ℝ) * X)).natDegree = 2 * k := by
    rw [natDegree_comp, descPochhammer_natDegree, hlin_deg, mul_one]
  have hcomp_lc :
      ((descPochhammer ℝ (2 * k)).comp (C (2 : ℝ) * X)).leadingCoeff = (4 : ℝ) ^ k := by
    rw [leadingCoeff_comp (by omega : (C (2 : ℝ) * X).natDegree ≠ 0),
      (monic_descPochhammer ℝ (2 * k)).leadingCoeff, one_mul, hlin_lc, descPochhammer_natDegree,
      pow_mul]
    norm_num
  have hfac_ne : (((2 * k).factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdeg : (chooseTwoMulPoly k).natDegree = 2 * k := by
    rw [chooseTwoMulPoly, natDegree_C_mul hfac_ne, hcomp_deg]
  have hlc :
      (chooseTwoMulPoly k).leadingCoeff = (4 : ℝ) ^ k / ((2 * k).factorial : ℝ) := by
    rw [chooseTwoMulPoly, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, div_eq_inv_mul]
  refine ⟨hdeg, ?_⟩
  rw [← hlc, leadingCoeff, hdeg]

/-- Polynomial in `ℝ[X]` interpolating `n ↦ (n - l).choose (k - l)` for `l ≤ k` and `l ≤ n`. -/
noncomputable def chooseSubPoly (l k : ℕ) : ℝ[X] :=
  C (((k - l).factorial : ℝ)⁻¹) * (descPochhammer ℝ (k - l)).comp (X - C (l : ℝ))

private lemma chooseSubPoly_eval {l k n : ℕ} (hlk : l ≤ k) (hln : l ≤ n) :
    (chooseSubPoly l k).eval (n : ℝ) = ((n - l).choose (k - l) : ℝ) := by
  have _ := hlk
  rw [chooseSubPoly, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C]
  rw [← Nat.cast_sub hln, ← div_eq_inv_mul,
    ← Nat.cast_choose_eq_descPochhammer_div ℝ (n - l) (k - l)]

private lemma chooseSubPoly_natDegree {l k : ℕ} (hlk : l ≤ k) :
    (chooseSubPoly l k).natDegree = k - l := by
  have _ := hlk
  have hlin_deg : (X - C (l : ℝ)).natDegree = 1 := natDegree_X_sub_C _
  have hfac_ne : (((k - l).factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [chooseSubPoly, natDegree_C_mul hfac_ne, natDegree_comp, descPochhammer_natDegree, hlin_deg,
    mul_one]

private lemma chooseSubPoly_self (k : ℕ) : chooseSubPoly k k = 1 := by
  simp [chooseSubPoly]

private lemma cotPowerSum_eq_psumEval (k n : ℕ) :
    cotPowerSum k n = psumEval (cotNodeSq n) k := by
  rw [cotPowerSum, psumEval_def]
  refine sum_bij (fun l hl => ⟨l - 1, by have := mem_Icc.mp hl; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_Icc] at hl₁ hl₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro i _
    refine ⟨i.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    simp
  · intro l hl
    rw [mem_Icc] at hl
    have hsub : l - 1 + 1 = l := Nat.sub_add_cancel hl.1
    rw [cotNodeSq_def]
    dsimp only
    rw [hsub, ← pow_mul]

private lemma sinInvPowerSum_eq_psumEval {k n : ℕ} (hn : 1 ≤ n) :
    sinInvPowerSum k n = psumEval (fun i => cotNodeSq n i + 1) k := by
  rw [sinInvPowerSum, psumEval_def]
  refine sum_bij (fun l hl => ⟨l - 1, by have := mem_Icc.mp hl; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_Icc] at hl₁ hl₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro i _
    refine ⟨i.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    simp
  · intro l hl
    rw [mem_Icc] at hl
    have hsub : l - 1 + 1 = l := Nat.sub_add_cancel hl.1
    obtain ⟨hθ0, hθπ⟩ := cotNodeAngle_pos_and_lt_pi hn hl.1 (by omega : l ≤ 2 * n)
    have hsin_ne : Real.sin (cotNodeAngle n l) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
    have hpyth : Real.cot (cotNodeAngle n l) ^ 2 + 1 = (Real.sin (cotNodeAngle n l))⁻¹ ^ 2 := by
      rw [Real.cot_eq_cos_div_sin]
      field_simp [hsin_ne]
      linarith [Real.cos_sq_add_sin_sq (cotNodeAngle n l)]
    rw [cotNodeSq_def]
    dsimp only
    rw [hsub, hpyth, ← pow_mul]

/-- Explicit polynomial interpolating `n ↦ cotPowerSum k n` for `1 ≤ k`. -/
noncomputable def cotPowerSumPoly (k : ℕ) : ℝ[X] :=
  if k = 0 then 0
  else
    C ((-1 : ℝ) ^ (k - 1)) *
      (C (k : ℝ) * chooseTwoMulPoly k +
        ∑ l ∈ (Ico 1 k).attach,
          have : l.1 < k := (mem_Ico.mp l.2).2
          C ((-1 : ℝ) ^ l.1) * cotPowerSumPoly l.1 * chooseTwoMulPoly (k - l.1))
termination_by k

private lemma cotPowerSumPoly_eq {k : ℕ} (hk : 1 ≤ k) :
    cotPowerSumPoly k =
      C ((-1 : ℝ) ^ (k - 1)) *
        (C (k : ℝ) * chooseTwoMulPoly k +
          ∑ l ∈ Ico 1 k, C ((-1 : ℝ) ^ l) * cotPowerSumPoly l * chooseTwoMulPoly (k - l)) := by
  conv_lhs => rw [cotPowerSumPoly]
  rw [ite_eq_right (by omega),
    Finset.sum_attach (Ico 1 k)
      (fun l => C ((-1 : ℝ) ^ l) * cotPowerSumPoly l * chooseTwoMulPoly (k - l))]

private lemma cotPowerSumPoly_eval {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    cotPowerSum k n = (cotPowerSumPoly k).eval (n : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [cotPowerSum_eq_psumEval, psumEval_eq_newtonGirard _ hk, cotPowerSumPoly_eq hk]
    rw [eval_mul, eval_C, eval_add, eval_mul, eval_C, chooseTwoMulPoly_eval,
      esymmEval_cotNodeSq hn k, eval_finsetSum]
    congr 2
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    rw [eval_mul, eval_mul, eval_C, chooseTwoMulPoly_eval, esymmEval_cotNodeSq hn (k - l),
      ← cotPowerSum_eq_psumEval, ih l hl.2 hl.1]

private lemma cotPowerSumPoly_deg_le_and_coeff (k : ℕ) (hk : 1 ≤ k) :
    (cotPowerSumPoly k).natDegree ≤ 2 * k ∧ (cotPowerSumPoly k).coeff (2 * k) = zetaCoeff k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [cotPowerSumPoly_eq hk, zetaCoeff_eq hk]
    obtain ⟨hdeg_k, hcoeff_k⟩ := chooseTwoMulPoly_deg_and_coeff k
    have hterm1_deg : (C (k : ℝ) * chooseTwoMulPoly k).natDegree ≤ 2 * k :=
      (natDegree_C_mul_le _ _).trans hdeg_k.le
    have hsum_deg :
        (∑ l ∈ Ico 1 k, C ((-1 : ℝ) ^ l) * cotPowerSumPoly l * chooseTwoMulPoly (k - l)).natDegree ≤
          2 * k := by
      refine natDegree_finsetSum_le _ _ _ fun l hl => ?_
      rw [mem_Ico] at hl
      obtain ⟨hdeg_l, _⟩ := ih l hl.2 hl.1
      obtain ⟨hdeg_kl, _⟩ := chooseTwoMulPoly_deg_and_coeff (k - l)
      calc
        (C ((-1 : ℝ) ^ l) * cotPowerSumPoly l * chooseTwoMulPoly (k - l)).natDegree ≤
            (C ((-1 : ℝ) ^ l) * cotPowerSumPoly l).natDegree +
              (chooseTwoMulPoly (k - l)).natDegree := natDegree_mul_le
        _ ≤ (cotPowerSumPoly l).natDegree + (chooseTwoMulPoly (k - l)).natDegree :=
            Nat.add_le_add_right (natDegree_C_mul_le _ _) _
        _ ≤ 2 * l + 2 * (k - l) := Nat.add_le_add hdeg_l hdeg_kl.le
        _ = 2 * k := by omega
    have hinner_deg :
        (C (k : ℝ) * chooseTwoMulPoly k +
          ∑ l ∈ Ico 1 k,
            C ((-1 : ℝ) ^ l) * cotPowerSumPoly l * chooseTwoMulPoly (k - l)).natDegree ≤ 2 * k :=
      (natDegree_add_le _ _).trans (max_le hterm1_deg hsum_deg)
    refine ⟨(natDegree_C_mul_le _ _).trans hinner_deg, ?_⟩
    rw [coeff_C_mul, coeff_add, coeff_C_mul, hcoeff_k, finsetSum_coeff]
    congr 1
    have hfirst : (k : ℝ) * ((4 : ℝ) ^ k / ((2 * k).factorial : ℝ)) =
        (4 : ℝ) ^ k * (k : ℝ) / ((2 * k).factorial : ℝ) := by ring
    rw [hfirst]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    obtain ⟨hdeg_l, hcoeff_l⟩ := ih l hl.2 hl.1
    obtain ⟨hdeg_kl, hcoeff_kl⟩ := chooseTwoMulPoly_deg_and_coeff (k - l)
    have hdeg_left : (C ((-1 : ℝ) ^ l) * cotPowerSumPoly l).natDegree ≤ 2 * l :=
      (natDegree_C_mul_le _ _).trans hdeg_l
    have hidx : 2 * k = 2 * l + 2 * (k - l) := by omega
    rw [hidx, coeff_mul_add_of_natDegree_le hdeg_left hdeg_kl.le, coeff_C_mul, hcoeff_l, hcoeff_kl]
    ring

/-- General asymptotic limit `P.eval (n : ℝ) / (n : ℝ) ^ d → P.coeff d` as `n → ∞` for any
polynomial `P` of degree at most `d`. -/
theorem tendsto_eval_div_pow_atTop (P : ℝ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    Tendsto (fun n : ℕ => P.eval (n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 (P.coeff d)) := by
  have hdecomp :
      ∀ᶠ n : ℕ in atTop,
        P.eval (n : ℝ) / (n : ℝ) ^ d =
          ∑ j ∈ range (d + 1), P.coeff j * ((n : ℝ) ^ j / (n : ℝ) ^ d) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [tendsto_congr' hdecomp]
  have htarget :
      P.coeff d = ∑ j ∈ range (d + 1), if j = d then P.coeff d else 0 := by
    simp
  rw [htarget]
  refine tendsto_finsetSum (range (d + 1)) fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  by_cases hjeq : j = d
  · subst hjeq
    simp only [↓reduceIte]
    have hev : ∀ᶠ n : ℕ in atTop, P.coeff j * ((n : ℝ) ^ j / (n : ℝ) ^ j) = P.coeff j := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_self (pow_ne_zero j hn_pos.ne'), mul_one]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · simp only [hjeq, ↓reduceIte]
    have hlt : j < d := Nat.lt_of_le_of_ne hjd hjeq
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ => P.coeff j * ((n : ℝ))⁻¹ ^ (d - j)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : d - j ≠ 0)] using
        (tendsto_const_nhds (x := P.coeff j)).mul (hinv.pow (d - j))
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : d = j + (d - j) := (Nat.add_sub_of_le hjd).symm
    conv_rhs => rw [hexp, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero j hn_ne), one_div, inv_pow]

/-- Polynomial in `ℝ[X]` interpolating `n ↦ e_k(sin⁻² θ_1, ..., sin⁻² θ_n)`. -/
noncomputable def sinInvEsymmPoly (k : ℕ) : ℝ[X] :=
  ∑ l ∈ range (k + 1), chooseSubPoly l k * chooseTwoMulPoly l

private lemma sinInvEsymmPoly_eval {k n : ℕ} (hn : 1 ≤ n) :
    esymmEval (fun i => cotNodeSq n i + 1) k = (sinInvEsymmPoly k).eval (n : ℝ) := by
  rw [esymmEval_add_one, sinInvEsymmPoly, eval_finsetSum]
  refine sum_congr rfl fun l hl => ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [eval_mul, chooseTwoMulPoly_eval, esymmEval_cotNodeSq hn l]
  by_cases hln : l ≤ n
  · rw [chooseSubPoly_eval hlk hln]
  · push Not at hln
    have hch2 : (2 * n).choose (2 * l) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hch2]

private lemma sinInvEsymmPoly_deg_and_coeff (k : ℕ) :
    (sinInvEsymmPoly k).natDegree ≤ 2 * k ∧
      (sinInvEsymmPoly k).coeff (2 * k) = (4 : ℝ) ^ k / ((2 * k).factorial : ℝ) := by
  have hterm_deg (l : ℕ) (hlk : l ≤ k) :
      (chooseSubPoly l k * chooseTwoMulPoly l).natDegree ≤ k + l := by
    calc
      (chooseSubPoly l k * chooseTwoMulPoly l).natDegree ≤
          (chooseSubPoly l k).natDegree + (chooseTwoMulPoly l).natDegree := natDegree_mul_le
      _ = (k - l) + 2 * l := by
          rw [chooseSubPoly_natDegree hlk, (chooseTwoMulPoly_deg_and_coeff l).1]
      _ = k + l := by omega
  refine ⟨?_, ?_⟩
  · rw [sinInvEsymmPoly]
    refine natDegree_finsetSum_le _ _ _ fun l hl => ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact (hterm_deg l hlk).trans (by omega)
  · rw [sinInvEsymmPoly, finsetSum_coeff, sum_range_succ, chooseSubPoly_self, one_mul,
      (chooseTwoMulPoly_deg_and_coeff k).2]
    have hlt_zero :
        (∑ l ∈ range k, (chooseSubPoly l k * chooseTwoMulPoly l).coeff (2 * k)) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have hlk : l < k := mem_range.mp hl
      exact coeff_eq_zero_of_natDegree_lt ((hterm_deg l hlk.le).trans_lt (by omega))
    rw [hlt_zero, zero_add]

/-- Explicit polynomial interpolating `n ↦ sinInvPowerSum k n` for `1 ≤ k`. -/
noncomputable def sinInvPowerSumPoly (k : ℕ) : ℝ[X] :=
  if k = 0 then 0
  else
    C ((-1 : ℝ) ^ (k - 1)) *
      (C (k : ℝ) * sinInvEsymmPoly k +
        ∑ l ∈ (Ico 1 k).attach,
          have : l.1 < k := (mem_Ico.mp l.2).2
          C ((-1 : ℝ) ^ l.1) * sinInvPowerSumPoly l.1 * sinInvEsymmPoly (k - l.1))
termination_by k

private lemma sinInvPowerSumPoly_eq {k : ℕ} (hk : 1 ≤ k) :
    sinInvPowerSumPoly k =
      C ((-1 : ℝ) ^ (k - 1)) *
        (C (k : ℝ) * sinInvEsymmPoly k +
          ∑ l ∈ Ico 1 k, C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l * sinInvEsymmPoly (k - l)) := by
  conv_lhs => rw [sinInvPowerSumPoly]
  rw [ite_eq_right (by omega),
    Finset.sum_attach (Ico 1 k)
      (fun l => C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l * sinInvEsymmPoly (k - l))]

private lemma sinInvPowerSumPoly_eval {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    sinInvPowerSum k n = (sinInvPowerSumPoly k).eval (n : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [sinInvPowerSum_eq_psumEval hn, psumEval_eq_newtonGirard _ hk, sinInvPowerSumPoly_eq hk]
    rw [eval_mul, eval_C, eval_add, eval_mul, eval_C, sinInvEsymmPoly_eval hn, eval_finsetSum]
    congr 2
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    rw [eval_mul, eval_mul, eval_C, sinInvEsymmPoly_eval hn, ← sinInvPowerSum_eq_psumEval hn,
      ih l hl.2 hl.1]

private lemma sinInvPowerSumPoly_deg_le_and_coeff (k : ℕ) (hk : 1 ≤ k) :
    (sinInvPowerSumPoly k).natDegree ≤ 2 * k ∧
      (sinInvPowerSumPoly k).coeff (2 * k) = zetaCoeff k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [sinInvPowerSumPoly_eq hk, zetaCoeff_eq hk]
    obtain ⟨hdeg_k, hcoeff_k⟩ := sinInvEsymmPoly_deg_and_coeff k
    have hterm1_deg : (C (k : ℝ) * sinInvEsymmPoly k).natDegree ≤ 2 * k :=
      (natDegree_C_mul_le _ _).trans hdeg_k
    have hsum_deg :
        (∑ l ∈ Ico 1 k,
          C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l * sinInvEsymmPoly (k - l)).natDegree ≤
          2 * k := by
      refine natDegree_finsetSum_le _ _ _ fun l hl => ?_
      rw [mem_Ico] at hl
      obtain ⟨hdeg_l, _⟩ := ih l hl.2 hl.1
      obtain ⟨hdeg_kl, _⟩ := sinInvEsymmPoly_deg_and_coeff (k - l)
      calc
        (C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l * sinInvEsymmPoly (k - l)).natDegree ≤
            (C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l).natDegree +
              (sinInvEsymmPoly (k - l)).natDegree := natDegree_mul_le
        _ ≤ (sinInvPowerSumPoly l).natDegree + (sinInvEsymmPoly (k - l)).natDegree :=
            Nat.add_le_add_right (natDegree_C_mul_le _ _) _
        _ ≤ 2 * l + 2 * (k - l) := Nat.add_le_add hdeg_l hdeg_kl
        _ = 2 * k := by omega
    have hinner_deg :
        (C (k : ℝ) * sinInvEsymmPoly k +
          ∑ l ∈ Ico 1 k,
            C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l * sinInvEsymmPoly (k - l)).natDegree ≤ 2 * k :=
      (natDegree_add_le _ _).trans (max_le hterm1_deg hsum_deg)
    refine ⟨(natDegree_C_mul_le _ _).trans hinner_deg, ?_⟩
    rw [coeff_C_mul, coeff_add, coeff_C_mul, hcoeff_k, finsetSum_coeff]
    congr 1
    have hfirst : (k : ℝ) * ((4 : ℝ) ^ k / ((2 * k).factorial : ℝ)) =
        (4 : ℝ) ^ k * (k : ℝ) / ((2 * k).factorial : ℝ) := by ring
    rw [hfirst]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    obtain ⟨hdeg_l, hcoeff_l⟩ := ih l hl.2 hl.1
    obtain ⟨hdeg_kl, hcoeff_kl⟩ := sinInvEsymmPoly_deg_and_coeff (k - l)
    have hdeg_left : (C ((-1 : ℝ) ^ l) * sinInvPowerSumPoly l).natDegree ≤ 2 * l :=
      (natDegree_C_mul_le _ _).trans hdeg_l
    have hidx : 2 * k = 2 * l + 2 * (k - l) := by omega
    rw [hidx, coeff_mul_add_of_natDegree_le hdeg_left hdeg_kl, coeff_C_mul, hcoeff_l, hcoeff_kl]
    ring

/-- Positivity of `a_k`: `0 < zetaCoeff k` for every `1 ≤ k`. -/
theorem zetaCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < zetaCoeff k := by
  obtain ⟨hdeg, hcoeff⟩ := sinInvPowerSumPoly_deg_le_and_coeff k hk
  have hlim : Tendsto (fun n : ℕ => sinInvPowerSum k n / (n : ℝ) ^ (2 * k)) atTop
      (𝓝 (zetaCoeff k)) := by
    rw [← hcoeff]
    refine (tendsto_eval_div_pow_atTop (sinInvPowerSumPoly k) (2 * k) hdeg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact congrArg (· / (n : ℝ) ^ (2 * k)) (sinInvPowerSumPoly_eval hk hn).symm
  have hlb :
      ∀ᶠ n : ℕ in atTop, (4 / Real.pi) ^ (2 * k) ≤ sinInvPowerSum k n / (n : ℝ) ^ (2 * k) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_pos : 0 < cotNodeAngle n 1 := by
      rw [cotNodeAngle_def]
      positivity
    have hθ_lt : cotNodeAngle n 1 < Real.pi := by
      exact (cotNodeAngle_pos_and_lt_pi hn le_rfl (by omega)).2
    have hsin_pos : 0 < Real.sin (cotNodeAngle n 1) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hsin_inv_ge : (4 / Real.pi) * (n : ℝ) ≤ (Real.sin (cotNodeAngle n 1))⁻¹ := by
      have hsin_lt : Real.sin (cotNodeAngle n 1) < cotNodeAngle n 1 := Real.sin_lt hθ_pos
      have hinv : (cotNodeAngle n 1)⁻¹ < (Real.sin (cotNodeAngle n 1))⁻¹ :=
        inv_strictAnti₀ hsin_pos hsin_lt
      have hang_inv : (cotNodeAngle n 1)⁻¹ = (4 / Real.pi) * (n : ℝ) := by
        rw [cotNodeAngle_def]
        field_simp [Real.pi_ne_zero, hn_pos.ne']
        ring
      linarith
    have hterm1 :
        ((4 / Real.pi) * (n : ℝ)) ^ (2 * k) ≤ (Real.sin (cotNodeAngle n 1))⁻¹ ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hsin_inv_ge (2 * k)
    have hsum_le : (Real.sin (cotNodeAngle n 1))⁻¹ ^ (2 * k) ≤ sinInvPowerSum k n := by
      rw [sinInvPowerSum]
      refine single_le_sum (f := fun l => (Real.sin (cotNodeAngle n l))⁻¹ ^ (2 * k))
        (fun l _ => Even.pow_nonneg ⟨k, by omega⟩ _) (mem_Icc.mpr ⟨le_rfl, hn⟩)
    rw [le_div_iff₀ (pow_pos hn_pos (2 * k)), ← mul_pow]
    exact hterm1.trans hsum_le
  have hge : (4 / Real.pi) ^ (2 * k) ≤ zetaCoeff k := ge_of_tendsto hlim hlb
  exact lt_of_lt_of_le (pow_pos (div_pos (by norm_num) Real.pi_pos) (2 * k)) hge

private lemma cotPowerSumPoly_deg_and_lc {k : ℕ} (hk : 1 ≤ k) :
    (cotPowerSumPoly k).natDegree = 2 * k ∧ (cotPowerSumPoly k).leadingCoeff = zetaCoeff k := by
  obtain ⟨hdeg_le, hcoeff⟩ := cotPowerSumPoly_deg_le_and_coeff k hk
  have hne : (cotPowerSumPoly k).coeff (2 * k) ≠ 0 := by
    rw [hcoeff]
    exact (zetaCoeff_pos hk).ne'
  have hdeg : (cotPowerSumPoly k).natDegree = 2 * k :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hne
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

/-- **Theorem (i)**: for every `1 ≤ k`, `cotPowerSum k n` equals a polynomial in `n` of degree
`2 * k` with leading coefficient `a_k`. -/
theorem cotPowerSum_eq_poly {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : ℝ[X], P.natDegree = 2 * k ∧ P.leadingCoeff = zetaCoeff k ∧
      ∀ {n : ℕ}, 1 ≤ n → cotPowerSum k n = P.eval (n : ℝ) :=
  ⟨cotPowerSumPoly k, (cotPowerSumPoly_deg_and_lc hk).1,
    (cotPowerSumPoly_deg_and_lc hk).2, fun hn => cotPowerSumPoly_eval hk hn⟩

/-- Asymptotic limit `P_k(n) / n ^ (2 * k) → a_k` as `n → ∞`. -/
theorem tendsto_cotPowerSum_div_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => cotPowerSum k n / (n : ℝ) ^ (2 * k)) atTop (𝓝 (zetaCoeff k)) := by
  obtain ⟨hdeg_le, hcoeff⟩ := cotPowerSumPoly_deg_le_and_coeff k hk
  rw [← hcoeff]
  refine (tendsto_eval_div_pow_atTop (cotPowerSumPoly k) (2 * k) hdeg_le).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact congrArg (· / (n : ℝ) ^ (2 * k)) (cotPowerSumPoly_eval hk hn).symm

private lemma sinInvPowerSumPoly_deg_and_lc {k : ℕ} (hk : 1 ≤ k) :
    (sinInvPowerSumPoly k).natDegree = 2 * k ∧
      (sinInvPowerSumPoly k).leadingCoeff = zetaCoeff k := by
  obtain ⟨hdeg_le, hcoeff⟩ := sinInvPowerSumPoly_deg_le_and_coeff k hk
  have hne : (sinInvPowerSumPoly k).coeff (2 * k) ≠ 0 := by
    rw [hcoeff]
    exact (zetaCoeff_pos hk).ne'
  have hdeg : (sinInvPowerSumPoly k).natDegree = 2 * k :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hne
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

/-- **Theorem (ii)**: for every `1 ≤ k`, `sinInvPowerSum k n` equals a polynomial in `n` of degree
`2 * k` with leading coefficient `a_k`. -/
theorem sinInvPowerSum_eq_poly {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : ℝ[X], Q.natDegree = 2 * k ∧ Q.leadingCoeff = zetaCoeff k ∧
      ∀ {n : ℕ}, 1 ≤ n → sinInvPowerSum k n = Q.eval (n : ℝ) :=
  ⟨sinInvPowerSumPoly k, (sinInvPowerSumPoly_deg_and_lc hk).1,
    (sinInvPowerSumPoly_deg_and_lc hk).2, fun hn => sinInvPowerSumPoly_eval hk hn⟩

/-- Asymptotic limit `Q_k(n) / n ^ (2 * k) → a_k` as `n → ∞`. -/
theorem tendsto_sinInvPowerSum_div_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => sinInvPowerSum k n / (n : ℝ) ^ (2 * k)) atTop (𝓝 (zetaCoeff k)) := by
  obtain ⟨hdeg_le, hcoeff⟩ := sinInvPowerSumPoly_deg_le_and_coeff k hk
  rw [← hcoeff]
  refine (tendsto_eval_div_pow_atTop (sinInvPowerSumPoly k) (2 * k) hdeg_le).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact congrArg (· / (n : ℝ) ^ (2 * k)) (sinInvPowerSumPoly_eval hk hn).symm

end Papers.arxiv_2203_13930
