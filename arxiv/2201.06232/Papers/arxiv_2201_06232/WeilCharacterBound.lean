module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import PaperLib.NumberTheory.FunctionField.PowerResidue
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Weil's Multiplicative Character Sum Bound and Quadratic Pattern Estimates

This module proves, under standard Lean axioms, the character-sum foundations from Section 2.3
and Appendix A of Hammonds, Kim, Miller, Nigam, Onghai, Saikia, and Sharma, *$k$-Diophantine
$m$-tuples in Finite Fields* (`arXiv:2201.06232v1`):

1. **Weil's multiplicative character sum bound over arbitrary finite fields**:
   for any finite field $F$, nontrivial multiplicative character $\chi : F \to \mathbb{C}$ of order
   $n = \mathrm{orderOf}(\chi)$, and $f \in F[X]$ not of the form $k \cdot g(X)^n$ ($k \in F$,
   $g \in F[X]$), $\|\sum_{x \in F} \chi(f(x))\| \le (\deg f - 1)\sqrt{|F|}$, proved via reduction
   to a coprime-exponent reduced monic $h_0$, norm-surjectivity polynomiality of the resultant
   monic $L$-series, the Kummer cover $K = F(X)[Y]/(Y^m - h_0(X))$, and the curve Riemann
   Hypothesis.
2. **Quadratic character sign-pattern identity and bound**:
   for odd $|F|$, distinct $a_1, \dots, a_k \in F$, and $\varepsilon_1, \dots, \varepsilon_k \in
   \{1, -1\}$, $N(\varepsilon_1, \dots, \varepsilon_k) = 2^{-k} \sum_{c \in F} \prod_{j=1}^k
   (1 + \varepsilon_j \eta(c + a_j)) - A$ for some $0 \le A \le k / 2$, and
   $|N(\varepsilon_1, \dots, \varepsilon_k) - |F| / 2^k| \le ((k - 2)/2 + 1/2^k)\sqrt{|F|} + k/2$.
3. **Monotonic finite-set pattern lower bound, $k = 1$ sharpness, and concrete witnesses**:
   `card_filter_quadraticChar_add_eq_ge` for nonempty $B \subseteq F$ with $|B| \le R$, exact
   evaluation $(|F| - 1)/2$ at $k = 1$, and witnesses over $\mathbb{Z}/5\mathbb{Z}$ and
   $\mathbb{Z}/7\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2201_06232.weil_mulChar_sum_bound`,
  `Papers.arxiv_2201_06232.odd_card_iff_ringChar_ne_two`,
  `Papers.arxiv_2201_06232.abs_sum_quadraticChar_eval_le`,
  `Papers.arxiv_2201_06232.abs_sum_quadraticChar_eval_le_of_odd_card`
- `Papers.arxiv_2201_06232.quadPatternCount`, `Papers.arxiv_2201_06232.quadPatternCount_def`,
  `Papers.arxiv_2201_06232.exists_quadPatternCount_eq_sum_sub`,
  `Papers.arxiv_2201_06232.abs_quadPatternCount_sub_le`
- `Papers.arxiv_2201_06232.abs_card_filter_quadraticChar_add_sub_le`,
  `Papers.arxiv_2201_06232.card_filter_quadraticChar_add_eq_ge`
- `Papers.arxiv_2201_06232.quadPatternCount_fin_one_eq`,
  `Papers.arxiv_2201_06232.nonvacuity_weil_order_four_mod_five`,
  `Papers.arxiv_2201_06232.counterexample_weil_trivial_char_mod_five`,
  `Papers.arxiv_2201_06232.counterexample_weil_pow_poly_mod_five`,
  `Papers.arxiv_2201_06232.nonvacuity_quadPatternCount_mod_seven`

## Source correspondence

`Diophantine_m_tuples_in_finite_fields10.tex.tex`
(`arXiv:2201.06232v1`):
- Section 2.3, Theorem 2.4: `weil_mulChar_sum_bound`,
  `abs_sum_quadraticChar_eval_le`, `abs_sum_quadraticChar_eval_le_of_odd_card`.
- Section 2.3, Lemma 2.5 and Appendix A, Lemma A.3:
  `quadPatternCount`, `exists_quadPatternCount_eq_sum_sub`.
- Section 2.3, Lemma 2.6 and Appendix A, Lemma A.4:
  `abs_quadPatternCount_sub_le`, `abs_card_filter_quadraticChar_add_sub_le`,
  `card_filter_quadraticChar_add_eq_ge`.

## Formalization Notes

None.
-/

public section

open Polynomial Finset TauCeti ExponentialSum
open scoped BigOperators IntermediateField PowerSeries

namespace Papers.arxiv_2201_06232

/-! ### 1. Resultant-twisted monic $L$-series and norm-vanishing polynomiality -/

section ResultantLSeries

variable {F : Type*} [Field F]

private noncomputable def resWeight (ψ' : MulChar F ℂ) (h₀ B : F[X]) : ℂ := ψ' (B.resultant h₀)

private lemma resWeight_one (ψ' : MulChar F ℂ) {h₀ : F[X]} (hh₀ : h₀.Monic) :
    resWeight ψ' h₀ 1 = 1 := by
  change ψ' ((1 : F[X]).resultant h₀ (1 : F[X]).natDegree h₀.natDegree) = 1
  rw [natDegree_one, Polynomial.resultant_one_left, zero_mul, pow_zero, one_mul,
    ← leadingCoeff, hh₀.leadingCoeff, one_pow, map_one]

private lemma resWeight_mul (ψ' : MulChar F ℂ) (h₀ : F[X]) {B₁ B₂ : F[X]}
    (hB₁ : B₁.Monic) (hB₂ : B₂.Monic) :
    resWeight ψ' h₀ (B₁ * B₂) = resWeight ψ' h₀ B₁ * resWeight ψ' h₀ B₂ := by
  change ψ' ((B₁ * B₂).resultant h₀) = ψ' (B₁.resultant h₀) * ψ' (B₂.resultant h₀)
  rw [hB₁.resultant_mul_left hB₂ h₀, map_mul]

private lemma resWeight_X_sub_C (ψ' : MulChar F ℂ) (h₀ : F[X]) (x : F) :
    resWeight ψ' h₀ (X - C x) = ψ' (h₀.eval x) := by
  change ψ' ((X - C x).resultant h₀ (X - C x).natDegree h₀.natDegree) = ψ' (h₀.eval x)
  rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left h₀ h₀.natDegree x le_rfl]

private lemma resWeight_eq_zero_of_dvd (ψ' : MulChar F ℂ) {h₀ q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hdvd : q ∣ h₀) : resWeight ψ' h₀ q = 0 :=
  ψ'.map_nonunit <| mt (Polynomial.isUnit_resultant_iff_isCoprime hqm).mp fun hcop ↦
    hqi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdvd)

private lemma monic_prod_pow {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) : (∏ q ∈ S₀, q ^ r q).Monic :=
  monic_prod_of_monic S₀ (fun q ↦ q ^ r q) fun q hq ↦ (hS₀ q hq).1.pow (r q)

private lemma natDegree_prod_pow {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) :
    (∏ q ∈ S₀, q ^ r q).natDegree = ∑ q ∈ S₀, r q * q.natDegree := by
  classical
  induction S₀ using Finset.induction with
  | empty => simp
  | insert q T hqnot ih =>
    have hqm := (hS₀ q (mem_insert_self q T)).1
    have hTm := monic_prod_pow (r := r) (fun q' hq' ↦ hS₀ q' (mem_insert_of_mem hq'))
    rw [prod_insert hqnot, sum_insert hqnot, (hqm.pow (r q)).natDegree_mul hTm,
      natDegree_pow, ih (fun q' hq' ↦ hS₀ q' (mem_insert_of_mem hq'))]

private lemma resultant_prod_pow_left {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) (B : F[X]) :
    (∏ q ∈ S₀, q ^ r q).resultant B = ∏ q ∈ S₀, (q.resultant B) ^ r q := by
  classical
  have hpow : ∀ {q : F[X]}, q.Monic → ∀ k : ℕ, (q ^ k).resultant B = (q.resultant B) ^ k :=
    fun {q} hqm k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero]
        change (1 : F[X]).resultant B (1 : F[X]).natDegree B.natDegree = 1; simp
      | succ k ih => rw [pow_succ, pow_succ, (hqm.pow k).resultant_mul_left hqm B, ih]
  induction S₀ using Finset.induction with
  | empty =>
    rw [prod_empty, prod_empty]
    change (1 : F[X]).resultant B (1 : F[X]).natDegree B.natDegree = 1; simp
  | insert q T hqnot ih =>
    have hqm := (hS₀ q (mem_insert_self q T)).1
    have hTm := monic_prod_pow (r := r) (fun q' hq' ↦ hS₀ q' (mem_insert_of_mem hq'))
    rw [prod_insert hqnot, prod_insert hqnot, (hqm.pow (r q)).resultant_mul_left hTm B,
      hpow hqm (r q), ih (fun q' hq' ↦ hS₀ q' (mem_insert_of_mem hq'))]

private lemma exists_coprime_resultant_ne_one [Finite F] {ψ' : MulChar F ℂ}
    {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) (hr : ∀ q ∈ S₀, 1 ≤ r q)
    {q₀ : F[X]} (hq₀ : q₀ ∈ S₀) (hndvd : ¬ orderOf ψ' ∣ r q₀) :
    ∃ B₀ : F[X], IsCoprime (∏ q ∈ S₀, q ^ r q) B₀ ∧
      ψ' ((∏ q ∈ S₀, q ^ r q).resultant B₀) ≠ 1 := by
  classical
  have hpow_ne : ψ' ^ r q₀ ≠ 1 := fun h1 ↦ hndvd (orderOf_dvd_of_pow_eq_one h1)
  have hex_u : ∃ u : Fˣ, (ψ' ^ r q₀) (u : F) ≠ 1 := by
    by_contra hall; push Not at hall
    exact hpow_ne (MulChar.ext fun u ↦ (hall u).trans (MulChar.one_apply_coe u).symm)
  obtain ⟨u, hu_ne1⟩ := hex_u; have ⟨hq₀m, hq₀i⟩ := hS₀ q₀ hq₀
  have _ : (Ideal.span {q₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq₀i
  let K₀ := F[X] ⧸ Ideal.span {q₀}; let _ : Field K₀ := Ideal.Quotient.field (Ideal.span {q₀})
  have hcardF : 0 < Nat.card F := Nat.card_pos
  have _ : Finite K₀ := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_of_monic hq₀m]; exact (pow_pos hcardF _).ne')
  obtain ⟨y₀, hy₀⟩ := FiniteField.norm_surjective F K₀ (u : F)
  obtain ⟨f₀, hf₀⟩ := Ideal.Quotient.mk_surjective y₀
  set H' : F[X] := ∏ q ∈ S₀.erase q₀, q ^ r q
  have hcop_qH : IsCoprime (q₀ ^ r q₀) H' := (IsCoprime.prod_right fun q hq ↦ by
    have hq_mem := mem_of_mem_erase hq
    exact (hq₀i.coprime_iff_not_dvd.mpr fun hd ↦ (ne_of_mem_erase hq).symm <|
      eq_of_monic_of_associated hq₀m (hS₀ q hq_mem).1
        (hq₀i.associated_of_dvd (hS₀ q hq_mem).2 hd)).pow_right).pow_left
  obtain ⟨u₁, u₂, hu12⟩ := hcop_qH
  set B₀ : F[X] := u₁ * q₀ ^ r q₀ + u₂ * H' * f₀
  have hres_q₀ : q₀.resultant B₀ = (u : F) := by
    rw [← norm_quotient_mk_eq_resultant hq₀m B₀]
    have hmk : Ideal.Quotient.mk (Ideal.span {q₀}) B₀ = y₀ := by
      rw [← hf₀, Ideal.Quotient.eq, Ideal.mem_span_singleton,
        show B₀ - f₀ = q₀ ^ r q₀ * (u₁ * (1 - f₀)) by linear_combination f₀ * hu12]
      exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by have := hr q₀ hq₀; omega)) _
    rw [hmk, hy₀]
  have hres_other : ∀ q ∈ S₀.erase q₀, q.resultant B₀ = 1 := fun q hq ↦ by
    have hq_mem := mem_of_mem_erase hq
    rw [← norm_quotient_mk_eq_resultant (hS₀ q hq_mem).1 B₀,
      show Ideal.Quotient.mk (Ideal.span {q}) B₀ = 1 by
        rw [← map_one (Ideal.Quotient.mk (Ideal.span {q})), Ideal.Quotient.eq,
          Ideal.mem_span_singleton, show B₀ - 1 = H' * (u₂ * (f₀ - 1)) by linear_combination hu12]
        exact dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self q (by have := hr q hq_mem; omega))
          (dvd_prod_of_mem (fun q' ↦ q' ^ r q') hq)) _, map_one]
  set h₀ := ∏ q ∈ S₀, q ^ r q
  have hres_h₀ : h₀.resultant B₀ = (u : F) ^ r q₀ := by
    rw [resultant_prod_pow_left hS₀ B₀, ← mul_prod_erase S₀ _ hq₀, hres_q₀,
      prod_eq_one fun q hq ↦ by rw [hres_other q hq, one_pow], mul_one]
  have hcop : IsCoprime h₀ B₀ := (Polynomial.isUnit_resultant_iff_isCoprime (monic_prod_pow hS₀)).mp
    (by rw [hres_h₀]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ u.ne_zero))
  exact ⟨B₀, hcop, by rw [hres_h₀, map_pow, ← MulChar.pow_apply_coe]; exact hu_ne1⟩

private lemma sum_quotient_norm_eq_zero {ψ' : MulChar F ℂ} {h₀ : F[X]} (hh₀ : h₀.Monic)
    {B₀ : F[X]} (hcop : IsCoprime h₀ B₀) (hne1 : ψ' (h₀.resultant B₀) ≠ 1)
    [Fintype (F[X] ⧸ Ideal.span {h₀})] :
    ∑ a : (F[X] ⧸ Ideal.span {h₀}), ψ' (Algebra.norm F a) = 0 := by
  obtain ⟨v₁, v₂, hv12⟩ := hcop
  set u₀ : F[X] ⧸ Ideal.span {h₀} := Ideal.Quotient.mk (Ideal.span {h₀}) B₀
  set v₀ : F[X] ⧸ Ideal.span {h₀} := Ideal.Quotient.mk (Ideal.span {h₀}) v₂
  have huv : u₀ * v₀ = 1 := by
    change Ideal.Quotient.mk (Ideal.span {h₀}) (B₀ * v₂) = 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {h₀})), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨-v₁, by linear_combination hv12⟩
  let perm : (F[X] ⧸ Ideal.span {h₀}) ≃ (F[X] ⧸ Ideal.span {h₀}) :=
    { toFun := (u₀ * ·), invFun := (v₀ * ·),
      left_inv := fun a ↦ by dsimp only; rw [← mul_assoc, mul_comm v₀ u₀, huv, one_mul],
      right_inv := fun a ↦ by dsimp only; rw [← mul_assoc, huv, one_mul] }
  have hre : (∑ a : (F[X] ⧸ Ideal.span {h₀}), ψ' (Algebra.norm F a)) =
      ψ' (h₀.resultant B₀) * ∑ a : (F[X] ⧸ Ideal.span {h₀}), ψ' (Algebra.norm F a) :=
    (Equiv.sum_comp perm _).symm.trans <| (sum_congr rfl fun a _ ↦ by
      change ψ' (Algebra.norm F (u₀ * a)) = _; rw [map_mul, map_mul]).trans <| by
        rw [← mul_sum, norm_quotient_mk_eq_resultant hh₀ B₀]
  have h0 : (1 - ψ' (h₀.resultant B₀)) * ∑ a : (F[X] ⧸ Ideal.span {h₀}), ψ' (Algebra.norm F a) =
      0 := by linear_combination hre
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1.symm)

variable [Fintype F]

private lemma coeff_monicLSeries_resWeight_eq_zero {ψ' : MulChar F ℂ}
    {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) (hr : ∀ q ∈ S₀, 1 ≤ r q)
    {q₀ : F[X]} (hq₀ : q₀ ∈ S₀) (hndvd : ¬ orderOf ψ' ∣ r q₀)
    {k : ℕ} (hk : (∏ q ∈ S₀, q ^ r q).natDegree ≤ k) :
    PowerSeries.coeff k (monicLSeries (resWeight ψ' (∏ q ∈ S₀, q ^ r q))) = 0 := by
  classical
  set h₀ := ∏ q ∈ S₀, q ^ r q; set D₀ := h₀.natDegree; have hh₀m : h₀.Monic := monic_prod_pow hS₀
  obtain ⟨B₀, hcop, hne1⟩ := exists_coprime_resultant_ne_one hS₀ hr hq₀ hndvd
  set A := F[X] ⧸ Ideal.span {h₀}
  have _ : Finite A := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_of_monic hh₀m]; exact (pow_pos Nat.card_pos _).ne')
  let _ : Fintype A := Fintype.ofFinite A
  have hsumA : ∑ a : A, ψ' (Algebra.norm F a) = 0 := sum_quotient_norm_eq_zero hh₀m hcop hne1
  rw [coeff_monicLSeries, sum_congr rfl fun B hB ↦ show resWeight ψ' h₀ B =
      ψ' ((-1 : F) ^ (k * D₀)) * ψ' (Algebra.norm F (Ideal.Quotient.mk (Ideal.span {h₀}) B)) by
    have ⟨_, hBdeg⟩ := mem_monicPolys.mp hB
    change ψ' (B.resultant h₀ B.natDegree D₀) = _
    rw [Polynomial.resultant_comm B h₀ B.natDegree D₀, map_mul,
      ← show h₀.resultant B = h₀.resultant B D₀ B.natDegree from rfl,
      ← norm_quotient_mk_eq_resultant hh₀m B, hBdeg], ← mul_sum]
  have hmk_mod : ∀ P : F[X], Ideal.Quotient.mk (Ideal.span {h₀}) (P %ₘ h₀) =
      Ideal.Quotient.mk (Ideal.span {h₀}) P := fun P ↦ by
    conv_rhs => rw [← modByMonic_add_div P h₀]
    rw [map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h₀)),
      zero_mul, add_zero]
  let liftRep : A → F[X] := fun a ↦ Quotient.out a %ₘ h₀
  have hlift_lt : ∀ a : A, (liftRep a).degree < h₀.degree := fun a ↦ degree_modByMonic_lt _ hh₀m
  have hlift_mk : ∀ a : A, Ideal.Quotient.mk (Ideal.span {h₀}) (liftRep a) = a := fun a ↦
    (hmk_mod (Quotient.out a)).trans (Quotient.out_eq a)
  have hbij : (∑ B ∈ monicPolys F k, ψ' (Algebra.norm F (Ideal.Quotient.mk (Ideal.span {h₀}) B))) =
      ∑ p ∈ monicPolys F (k - D₀) ×ˢ (univ : Finset A), ψ' (Algebra.norm F p.2) := by
    refine sum_nbij' (fun B ↦ (B /ₘ h₀, Ideal.Quotient.mk (Ideal.span {h₀}) B))
      (fun p ↦ p.1 * h₀ + liftRep p.2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro B hB; obtain ⟨hBm, hBdeg⟩ := mem_monicPolys.mp hB
      have hdeg_le : h₀.degree ≤ B.degree := by
        rw [degree_eq_natDegree hh₀m.ne_zero, degree_eq_natDegree hBm.ne_zero, hBdeg]
        exact_mod_cast hk
      refine mem_product.mpr ⟨mem_monicPolys.mpr ⟨?_,
        by rw [natDegree_divByMonic B hh₀m, hBdeg]⟩, mem_univ _⟩
      rw [Monic, leadingCoeff_divByMonic_of_monic hh₀m hdeg_le, hBm.leadingCoeff]
    · intro p hp; obtain ⟨hQm, hQdeg⟩ := mem_monicPolys.mp (mem_product.mp hp).1
      have hlt : (liftRep p.2).degree < (p.1 * h₀).degree := (hlift_lt p.2).trans_le <| by
        rw [degree_eq_natDegree (hQm.mul hh₀m).ne_zero, degree_eq_natDegree hh₀m.ne_zero,
          hQm.natDegree_mul hh₀m, hQdeg, Nat.sub_add_cancel hk]; exact_mod_cast hk
      exact mem_monicPolys.mpr ⟨(hQm.mul hh₀m).add_of_left hlt,
        by rw [natDegree_add_eq_left_of_degree_lt hlt, hQm.natDegree_mul hh₀m, hQdeg,
          Nat.sub_add_cancel hk]⟩
    · intro B _; dsimp only
      have hrem_eq : liftRep (Ideal.Quotient.mk (Ideal.span {h₀}) B) = B %ₘ h₀ := by
        have hdvd : h₀ ∣ liftRep (Ideal.Quotient.mk (Ideal.span {h₀}) B) - B %ₘ h₀ :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ((hlift_mk _).trans (hmk_mod B).symm))
        by_contra hne
        exact ((degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)).trans_lt
          ((degree_sub_le _ _).trans_lt (max_lt (hlift_lt _) (degree_modByMonic_lt B hh₀m)))).ne rfl
      rw [hrem_eq, mul_comm (B /ₘ h₀) h₀, add_comm, modByMonic_add_div B h₀]
    · intro p _; refine Prod.ext ?_ ?_
      · exact (div_modByMonic_unique p.1 (liftRep p.2) hh₀m
          ⟨by rw [add_comm, mul_comm h₀ p.1], hlift_lt p.2⟩).1
      · dsimp only; rw [map_add, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h₀)),
          mul_zero, zero_add, hlift_mk]
  rw [hbij, sum_product]; simp_rw [hsumA, sum_const_zero, mul_zero]

private noncomputable def resLPoly (ψ' : MulChar F ℂ) (h₀ : F[X]) : ℂ[X] :=
  ∑ k ∈ range h₀.natDegree, C (PowerSeries.coeff k (monicLSeries (resWeight ψ' h₀))) * X ^ k

private lemma coeff_resLPoly (ψ' : MulChar F ℂ) (h₀ : F[X]) (k : ℕ) :
    (resLPoly ψ' h₀).coeff k =
      if k < h₀.natDegree then PowerSeries.coeff k (monicLSeries (resWeight ψ' h₀)) else 0 := by
  simp only [resLPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [sum_eq_single k (fun i _ hi ↦ ite_eq_right hi.symm)
      (fun h ↦ absurd (mem_range.mpr hk) h), ite_eq_left rfl]
  · exact sum_eq_zero fun i hi ↦ ite_eq_right (by have := mem_range.mp hi; omega)

private lemma natDegree_resLPoly_le (ψ' : MulChar F ℂ) (h₀ : F[X]) :
    (resLPoly ψ' h₀).natDegree ≤ h₀.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by rw [coeff_resLPoly, ite_eq_right (by omega)]

private lemma coeff_zero_resLPoly (ψ' : MulChar F ℂ) {h₀ : F[X]} (hh₀ : h₀.Monic)
    (hpos : 1 ≤ h₀.natDegree) : (resLPoly ψ' h₀).coeff 0 = 1 := by
  rw [coeff_resLPoly, ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos),
    coeff_zero_monicLSeries, resWeight_one ψ' hh₀]

private lemma coe_resLPoly_eq {ψ' : MulChar F ℂ} {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) (hr : ∀ q ∈ S₀, 1 ≤ r q)
    {q₀ : F[X]} (hq₀ : q₀ ∈ S₀) (hndvd : ¬ orderOf ψ' ∣ r q₀) :
    ((resLPoly ψ' (∏ q ∈ S₀, q ^ r q) : ℂ[X]) : PowerSeries ℂ) =
      monicLSeries (resWeight ψ' (∏ q ∈ S₀, q ^ r q)) := by
  ext k; rw [Polynomial.coeff_coe, coeff_resLPoly]; split_ifs with hlt
  · rfl
  · exact (coeff_monicLSeries_resWeight_eq_zero hS₀ hr hq₀ hndvd (not_lt.mp hlt)).symm

private lemma coeff_one_monicLSeries_resWeight (ψ' : MulChar F ℂ) (h₀ : F[X]) :
    PowerSeries.coeff 1 (monicLSeries (resWeight ψ' h₀)) = ∑ x : F, ψ' (h₀.eval x) := by
  classical
  rw [coeff_monicLSeries, monicPolys_one,
    sum_image (fun _ _ _ _ h ↦ neg_injective (by simpa using congrArg (fun g ↦ g.coeff 0) h))]
  exact sum_congr rfl fun x _ ↦ resWeight_X_sub_C ψ' h₀ x

end ResultantLSeries

/-! ### 2. Kummer cover $K = F(X)[Y]/(Y^m - h_0(X))$ and curve-RH bound for reduced $h_0$ -/

section ReducedKummerBound

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

variable {F : Type*} [Field F]

private lemma map_zetaSeries_complex_eq_seqZeta [Finite F] {L : Type*} [Field L] [Algebra F L]
    (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma multiplicity_prod_pow_eq {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) {q₀ : F[X]} (hq₀ : q₀ ∈ S₀) :
    multiplicity q₀ (∏ q ∈ S₀, q ^ r q) = r q₀ := by
  classical
  have ⟨hq₀m, hq₀i⟩ := hS₀ q₀ hq₀; set H' := ∏ q ∈ S₀.erase q₀, q ^ r q
  have hHm : H'.Monic := monic_prod_pow (r := r) (fun q hq ↦ hS₀ q (mem_of_mem_erase hq))
  have hndvd : ¬ q₀ ∣ H' := fun hdvd ↦ by
    obtain ⟨q, hq, hqd⟩ := Prime.exists_mem_finset_dvd hq₀i.prime hdvd
    exact (ne_of_mem_erase hq) (eq_of_monic_of_associated hq₀m (hS₀ q (mem_of_mem_erase hq)).1
      (hq₀i.associated_of_dvd (hS₀ q (mem_of_mem_erase hq)).2
        (hq₀i.prime.dvd_of_dvd_pow hqd))).symm
  rw [show (∏ q ∈ S₀, q ^ r q) = q₀ ^ r q₀ * H' from (mul_prod_erase S₀ _ hq₀).symm]
  have hfin := FiniteMultiplicity.of_not_isUnit hq₀i.not_isUnit ((hq₀m.pow (r q₀)).mul hHm).ne_zero
  refine le_antisymm ?_ (hfin.le_multiplicity_of_pow_dvd ⟨H', rfl⟩)
  by_contra hgt
  have hd := dvd_trans (pow_dvd_pow q₀ (by omega : r q₀ + 1 ≤ _))
    (pow_multiplicity_dvd q₀ (q₀ ^ r q₀ * H'))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero (r q₀) hq₀i.ne_zero)] at hd; exact hndvd hd

private lemma exists_place_ord_not_dvd_h0 {m : ℕ} {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∃ q ∈ S₀, ¬ ℓ ∣ r q)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) :
    ∃ P : Place F (RatFunc F),
      ¬ (ℓ : ℤ) ∣ P.ord (algebraMap F[X] (RatFunc F) (∏ q ∈ S₀, q ^ r q)) := by
  obtain ⟨q₀, hq₀, hnd⟩ := hcop ℓ hℓ hℓm
  refine ⟨Place.adicOfIrreducible (hS₀ q₀ hq₀).2, ?_⟩
  rw [Place.ord_adicOfIrreducible_algebraMap (hS₀ q₀ hq₀).2, multiplicity_prod_pow_eq hS₀ hq₀]
  exact fun hd ↦ hnd (by exact_mod_cast hd)

private lemma norm_residue_poly_adicOfIrreducible {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (h₀ : F[X])
    (hmem : algebraMap F[X] (RatFunc F) h₀ ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      q.resultant h₀ := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ = algebraMap F[X] P.ResidueField h₀ by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q h₀) = q.resultant h₀
  rw [← quotientSpanAlgEquivAdjoinRoot_mk, Algebra.norm_eq_of_algEquiv,
    norm_quotient_mk_eq_resultant hqm h₀]

private noncomputable def h0BadPlaces {S₀ : Finset F[X]}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) : Finset (Place F (RatFunc F)) := by
  classical
  let _ := Classical.decEq (Place F (RatFunc F))
  exact insert (Place.infty F) (S₀.attach.image fun q ↦ Place.adicOfIrreducible (hS₀ q.1 q.2).2)

private lemma mem_h0BadPlaces_adicOfIrreducible_iff {S₀ : Finset F[X]}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    Place.adicOfIrreducible hqi ∈ h0BadPlaces hS₀ ↔ q ∈ S₀ := by
  classical
  let _ := Classical.decEq (Place F (RatFunc F))
  simp only [h0BadPlaces, mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
  refine ⟨?_, fun hqS ↦ Or.inr ⟨q, hqS, rfl⟩⟩
  rintro (hinf | ⟨q', hq'S, heq⟩)
  · exact absurd hinf (Place.adicOfIrreducible_ne_infty hqi)
  · rwa [← eq_of_monic_of_associated (hS₀ q' hq'S).1 hqm
      ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff (hS₀ q' hq'S).2 hqi).mp heq)]

private lemma placeDegreeDivSum_split {L : Type*} [Field L] [Algebra F L] [Finite F]
    (hL : IsFunctionField F L) (S : Finset (Place F L)) {n : ℕ} (hn : 0 < n) :
    let _ := Classical.decEq (Place F L)
    (placeDegreeDivSum F L n : ℂ) =
      (∑ P ∈ S, if P.degree ∣ n then (P.degree : ℂ) else 0) +
      (∑ P ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S),
        if P.degree ∣ n then (P.degree : ℂ) else 0) := by
  classical
  intro _
  have hsupp : (Function.support fun P : Place F L ↦ if P.degree ∣ n then P.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place F L)) := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]; rw [← sum_filter_add_sum_filter_not _ (· ∈ S)]; congr 1
  exact sum_subset (fun _ hP ↦ (mem_filter.mp hP).2) fun P hP hnot ↦ by
    by_cases hdvd : P.degree ∣ n
    · exact absurd (mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP⟩) hnot
    · simp [hdvd]

variable [Fintype F]

private lemma irreducible_X_pow_sub_C_h0 {m : ℕ} (hm_pos : 0 < m) (hm_dvd : m ∣ Fintype.card F - 1)
    {S₀ : Finset F[X]} {r : F[X] → ℕ} (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∃ q ∈ S₀, ¬ ℓ ∣ r q) :
    Irreducible
      (X ^ m - C (algebraMap F[X] (RatFunc F) (∏ q ∈ S₀, q ^ r q)) : (RatFunc F)[X]) := by
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hm_pos hm_dvd
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective) fun ℓ hℓ hℓm c hc ↦ ?_
  obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_h0 hS₀ hcop hℓ hℓm
  exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩

private lemma isIntegrallyClosedIn_adjoinRoot_h0 {m : ℕ} (hm_pos : 0 < m)
    (hm_dvd : m ∣ Fintype.card F - 1) {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∃ q ∈ S₀, ¬ ℓ ∣ r q)
    [Fact (Irreducible
      (X ^ m - C (algebraMap F[X] (RatFunc F) (∏ q ∈ S₀, q ^ r q)) : (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F (AdjoinRoot
      (X ^ m - C (algebraMap F[X] (RatFunc F) (∏ q ∈ S₀, q ^ r q)) : (RatFunc F)[X])) := by
  set u := algebraMap F[X] (RatFunc F) (∏ q ∈ S₀, q ^ r q)
  let K := AdjoinRoot (X ^ m - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ m - C u : (RatFunc F)[X])
  have _ : NeZero m := ⟨hm_pos.ne'⟩; have hF : IsFunctionField F (RatFunc F) := .ratFunc F
  have hmon : (X ^ m - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hm_pos.ne'
  have hy_pow : y ^ m = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ m - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = m := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hm_pos hm_dvd
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯; let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦
    (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (by rw [hgen]; trivial)
  have hζE : IsPrimitiveRoot (algebraMap (RatFunc F) E (algebraMap F (RatFunc F) ζ)) m :=
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE
    (show y ^ m = algebraMap E K (algebraMap (RatFunc F) E u) by
      rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]) hK_gen
  set dE := Module.finrank E K; set rE := Module.finrank (RatFunc F) E
  have hrm : rE * dE = m := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show m / dE = rE by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : rE = 1 := by
    by_contra hrne1; obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_h0 hS₀ hcop hℓ (hℓr.trans ⟨dE, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E)
      hF hF.finite_extension P
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp
          (Place.constantsEquiv F k' E Q_F)
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF; rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.natCast_dvd_natCast.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

private lemma norm_sum_mulChar_eval_reduced_le {ψ : MulChar F ℂ} (hm_ge2 : 2 ≤ orderOf ψ)
    {S₀ : Finset F[X]} {r : F[X] → ℕ}
    (hS₀_ne : S₀.Nonempty) (hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q) (hr : ∀ q ∈ S₀, 1 ≤ r q)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf ψ → ∃ q ∈ S₀, ¬ ℓ ∣ r q) :
    ‖∑ x : F, ψ ((∏ q ∈ S₀, q ^ r q).eval x)‖ ≤
      (((∏ q ∈ S₀, q ^ r q).natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set m := orderOf ψ; have hm_pos : 0 < m := by omega
  have hm_dvd := orderOf_mulChar_dvd_card_sub_one ψ
  set h₀ := ∏ q ∈ S₀, q ^ r q; have hh₀m : h₀.Monic := monic_prod_pow hS₀
  have hD₀_pos : 1 ≤ h₀.natDegree := by
    obtain ⟨q₁, hq₁⟩ := hS₀_ne; rw [natDegree_prod_pow hS₀]
    exact le_trans (Nat.mul_pos (hr q₁ hq₁)
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₀ q₁ hq₁).2)))
      (single_le_sum (f := fun q ↦ r q * q.natDegree) (fun _ _ ↦ Nat.zero_le _) hq₁)
  set u := algebraMap F[X] (RatFunc F) h₀
  have hu_ne : u ≠ 0 := RatFunc.algebraMap_ne_zero hh₀m.ne_zero
  have _ : Fact (Irreducible (X ^ m - C u : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_h0 hm_pos hm_dvd hS₀ hcop⟩
  let K := AdjoinRoot (X ^ m - C u : (RatFunc F)[X])
  have hmonK : (X ^ m - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hm_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K := isIntegrallyClosedIn_adjoinRoot_h0 hm_pos hm_dvd hS₀ hcop
  set y : K := AdjoinRoot.root (X ^ m - C u : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ m - C u :=
    (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  set S_F := h0BadPlaces hS₀
  set S_K : Finset (Place F K) :=
    S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SK : ∀ Q : Place F K, Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ S_F := fun Q ↦ by
    simp only [S_K, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  let toPolyF : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with | none => 0 | some q => q.1
  have htoPolyF : ∀ {P : Place F (RatFunc F)}, P ∉ S_F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPolyF P = q ∧ P = Place.adicOfIrreducible hqi := fun {P} hP ↦ by
    have hne : P ≠ Place.infty F := fun hinf ↦ hP (by rw [hinf]; simp [S_F, h0BadPlaces])
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPolyF, hopt], this⟩
  have hseq_eq : ∀ {n : ℕ}, 0 < n →
      (placeDegreeDivSum F K n : ℂ) + (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
      (placeDegreeDivSum F (RatFunc F) n : ℂ) +
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ∑ j ∈ Ico 1 m, monicTraceSum (resWeight (ψ ^ j) h₀) n := by
    intro n hn
    set goodF := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
    set goodK := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ S_K)
    have hgoodF_eq : (∑ P ∈ goodF, if P.degree ∣ n then (P.degree : ℂ) else 0) =
        ∑ q ∈ monicIrredsLe F n, if q ∉ S₀ ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0 := by
      rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPolyF) fun P hP ↦ by
        obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
        obtain ⟨q, hqm, hqi, hto, hPeq⟩ := htoPolyF hPnot
        exact hto ▸ mem_monicIrredsLe.mpr ⟨hqm, hqi,
          by rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
             exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
      refine sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
      set P := Place.adicOfIrreducible hqi
      by_cases hqS : q ∈ S₀
      · have hPbad := (mem_h0BadPlaces_adicOfIrreducible_iff hS₀ hqm hqi).mpr hqS
        have hempty : goodF.filter (fun P' ↦ toPolyF P' = q) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun P' hP' ↦ by
            obtain ⟨hP'g, hto⟩ := mem_filter.mp hP'
            obtain ⟨q', _, _, hto', hP'eq⟩ := htoPolyF (mem_filter.mp hP'g).2
            have heqq : q' = q := hto'.symm.trans hto; subst heqq
            exact (mem_filter.mp hP'g).2 (hP'eq ▸ hPbad)
        simp [hempty, hqS]
      · have hPgood := mt (mem_h0BadPlaces_adicOfIrreducible_iff hS₀ hqm hqi).mp hqS
        have hsing : goodF.filter (fun P' ↦ toPolyF P' = q) = {P} := by
          ext P'; simp only [mem_filter, mem_singleton, goodF, Set.Finite.mem_toFinset]
          refine ⟨fun ⟨⟨_, hP'not⟩, hto⟩ ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨q', _, _, hto', hP'eq⟩ := htoPolyF hP'not
            have heqq : q' = q := hto'.symm.trans hto; subst heqq; exact hP'eq
          · subst h; refine ⟨⟨?_, hPgood⟩, ?_⟩
            · change P.degree ≤ n; rwa [Place.degree_adicOfIrreducible hqi]
            · simp [toPolyF, P,
                Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        rw [hsing, sum_singleton, Place.degree_adicOfIrreducible hqi]; simp [hqS]
    let toPolyK : Place F K → F[X] := fun Q ↦ toPolyF (Q.restrict F (RatFunc F))
    have hgoodK_eq : (∑ Q ∈ goodK, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        (∑ q ∈ monicIrredsLe F n, if q ∉ S₀ ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
        ∑ j ∈ Ico 1 m, monicTraceSum (resWeight (ψ ^ j) h₀) n := by
      rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPolyK) fun Q hQ ↦ by
        obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
        obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPolyF (mt (hmem_SK Q).mpr hQnot)
        change toPolyF (Q.restrict F (RatFunc F)) ∈ _; rw [hto, mem_monicIrredsLe]
        have hle : q.natDegree ≤ Q.degree := by
          rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
            Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
          exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
        exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩]
      have hfibre : ∀ q ∈ monicIrredsLe F n,
          (∑ Q ∈ goodK.filter (fun Q ↦ toPolyK Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          (if q ∉ S₀ ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
          ∑ j ∈ Ico 1 m,
            if q.natDegree ∣ n then
              (q.natDegree : ℂ) * (resWeight (ψ ^ j) h₀ q) ^ (n / q.natDegree) else 0 := by
        intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
        set P := Place.adicOfIrreducible hqi
        have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
        have hq_pos : 0 < q.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
        by_cases hqS : q ∈ S₀
        · have hPbad := (mem_h0BadPlaces_adicOfIrreducible_iff hS₀ hqm hqi).mpr hqS
          have hempty : goodK.filter (fun Q ↦ toPolyK Q = q) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
              obtain ⟨hQg, hto⟩ := mem_filter.mp hQ
              have hPnot := mt (hmem_SK Q).mpr (mem_filter.mp hQg).2
              obtain ⟨q', _, _, hto', hQr⟩ := htoPolyF hPnot
              have heqq : q' = q := hto'.symm.trans hto; subst heqq
              exact hPnot (hQr ▸ hPbad)
          have hdvd_h₀ : q ∣ h₀ := dvd_trans (dvd_pow_self q (by have := hr q hqS; omega))
            (dvd_prod_of_mem (fun q' ↦ q' ^ r q') hqS)
          rw [hempty, sum_empty]
          by_cases hqn : q.natDegree ∣ n
          · simp [hqS, hqn, resWeight_eq_zero_of_dvd _ hqm hqi hdvd_h₀,
              zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
          · simp [hqS, hqn]
        · have hPgood := mt (mem_h0BadPlaces_adicOfIrreducible_iff hS₀ hqm hqi).mp hqS
          set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
          have hsub : goodK.filter (fun Q ↦ toPolyK Q = q) ⊆ fib := fun Q hQ ↦ by
            obtain ⟨hQg, hto⟩ := mem_filter.mp hQ
            obtain ⟨q', _, _, hto', hQr⟩ := htoPolyF (mt (hmem_SK Q).mpr (mem_filter.mp hQg).2)
            have heqq : q' = q := hto'.symm.trans hto; subst heqq
            exact (Set.Finite.mem_toFinset _).mpr hQr
          rw [show (∑ Q ∈ goodK.filter (fun Q ↦ toPolyK Q = q),
                if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
              ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0 by
            refine sum_subset hsub fun Q hQ hnot ↦ ?_
            by_cases hdvd : Q.degree ∣ n
            · exfalso; apply hnot
              have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
                (Nat.le_of_dvd hn hdvd), mt (hmem_SK Q).mp (hQr ▸ hPgood)⟩, ?_⟩
              simp [toPolyK, toPolyF, hQr, P,
                Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
            · simp [hdvd]]
          by_cases hqn : q.natDegree ∣ n
          · simp only [hqS, not_false_eq_true, hqn, and_self, ↓reduceIte]
            set k := n / q.natDegree
            have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
            have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
            rw [sum_congr rfl fun Q hQ ↦ show (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
                (q.natDegree : ℂ) * (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                  (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) by
              have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
              have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
                rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
              have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
                rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
              by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
              · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
              · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv, mul_zero], ← mul_sum]
            have hndvd_h₀ : ¬ q ∣ h₀ := fun hdvd ↦ by
              obtain ⟨q', hq'S, hqd⟩ := Prime.exists_mem_finset_dvd hqi.prime hdvd
              exact hqS ((eq_of_monic_of_associated hqm (hS₀ q' hq'S).1
                (hqi.associated_of_dvd (hS₀ q' hq'S).2 (hqi.prime.dvd_of_dvd_pow hqd))) ▸ hq'S)
            have hu_ord0 : P.ord u = 0 := by
              rw [show u = algebraMap F[X] (RatFunc F) h₀ from rfl,
                Place.ord_adicOfIrreducible_algebraMap hqi,
                multiplicity_eq_zero_of_not_dvd hndvd_h₀, Nat.cast_zero]
            have hu_mem : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
            set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
            have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
              have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
                ((IsLocalRing.residue_eq_zero_iff _).mp h0)
              change 0 < P.ord u at hpos; omega
            set φ : P.integers[X] := X ^ m - C ⟨u, hu_mem⟩
            have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
              rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
            have _ := P.finiteDimensional_residueField hF
            have _ : Finite P.ResidueField := Module.finite_of_finite F
            have hmL : (m : P.ResidueField) ≠ 0 := by
              rw [← map_natCast (algebraMap F P.ResidueField)]
              exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hm_dvd)
            have hsep := separable_X_pow_sub_C c₀ hmL hc₀_ne
            have hmonP : (X ^ m - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hm_pos.ne'
            set Sfac := (UniqueFactorizationMonoid.normalizedFactors
              (X ^ m - C c₀ : P.ResidueField[X])).toFinset
            have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
                φ.map (IsLocalRing.residue P.integers) := by
              rw [show φ.map (IsLocalRing.residue P.integers) = X ^ m - C c₀ by simp [φ, c₀],
                show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
                  prod_coe_sort Sfac (fun γ ↦ γ),
                prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
                  ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
                    hmonP.ne_zero).mp hsep.squarefree),
                Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
                hmonP.normalize_eq_self]
            obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F)
              (k' := F) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
              (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
                (Multiset.mem_toFinset.mp i.2)).2.1)
              (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
                (Multiset.mem_toFinset.mp i.2)).1) Subtype.val_injective hprod_fac
            have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
                (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
                ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
              (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
                (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
                (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
                (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).1,
                  (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).2, by simp⟩)
                fun γ hγ ↦ by simp only [he ⟨γ, hγ⟩]).symm
            rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C ψ hc₀_ne hk_pos, mul_add, mul_one,
              mul_sum]
            congr 1; refine sum_congr rfl fun j _ ↦ ?_
            rw [norm_residue_poly_adicOfIrreducible hqm hqi h₀ hu_mem]; rfl
          · simp only [hqn, and_false, ↓reduceIte, sum_const_zero, add_zero]
            exact sum_eq_zero fun Q hQ ↦ ite_eq_right fun hdvd ↦ hqn <| by
              rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
                (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
              exact dvd_trans (dvd_mul_right _ _) hdvd
      rw [sum_congr rfl hfibre, sum_add_distrib, sum_comm]; simp only [monicTraceSum_def]
    have hF_sp := placeDegreeDivSum_split hF S_F hn; have hK_sp := placeDegreeDivSum_split hK S_K hn
    change _ at hF_sp hK_sp; rw [hK_sp, hF_sp, hgoodF_eq, hgoodK_eq]; ring
  have hcoe_L : ∀ j ∈ Ico 1 m,
      ((resLPoly (ψ ^ j) h₀ : ℂ[X]) : PowerSeries ℂ) = monicLSeries (resWeight (ψ ^ j) h₀) := by
    intro j hj; have hj_mem := mem_Ico.mp hj
    have hψj_ne1 : ψ ^ j ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd hj_mem.1 (orderOf_dvd_of_pow_eq_one h1); omega
    obtain ⟨ℓ, hℓ, hℓd'⟩ := Nat.exists_prime_and_dvd
      (fun h ↦ hψj_ne1 (orderOf_eq_one_iff.mp h) : orderOf (ψ ^ j) ≠ 1)
    have hd'_dvd_m : orderOf (ψ ^ j) ∣ m := orderOf_dvd_of_pow_eq_one <| by
      rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    obtain ⟨q₀, hq₀, hndℓ⟩ := hcop ℓ hℓ (hℓd'.trans hd'_dvd_m)
    exact coe_resLPoly_eq hS₀ hr hq₀ fun hdvd ↦ hndℓ (hℓd'.trans hdvd)
  set Z_K := PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K)
  set Z_F := PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))
  set E_F := ∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree
  set E_K := ∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree
  have hZ_rel : Z_K * E_F = Z_F * E_K * ∏ j ∈ Ico 1 m, monicLSeries (resWeight (ψ ^ j) h₀) := by
    dsimp only [Z_K, Z_F, E_F, E_K]
    rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
      prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
      prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
    simp_rw [monicLSeries_eq_seqZeta (resWeight_one _ hh₀m)
      (fun _ _ h₁ h₂ ↦ resWeight_mul _ h₀ h₁ h₂)]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ hseq_eq (Nat.pos_of_ne_zero hn)
  set D_ps : PowerSeries ℂ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      D_ps * Z_K := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [D_ps, Z_K, map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]
  have hLF_coe : (1 : PowerSeries ℂ) = D_ps * Z_F := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
    rw [map_one, clearedZetaSeries_def] at h1
    simpa only [D_ps, Z_F, map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast] using h1.symm
  have hpoly_ps : (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 m, resLPoly (ψ ^ j) h₀ : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl hcoe_L, hLK_coe]
    set B_F := ∏ P ∈ S_F, (1 - (PowerSeries.X : PowerSeries ℂ) ^ P.degree)
    set B_K := ∏ Q ∈ S_K, (1 - (PowerSeries.X : PowerSeries ℂ) ^ Q.degree)
    have hmulF : E_F * B_F = 1 := PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos
    have hmulK : E_K * B_K = 1 := PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos
    calc D_ps * Z_K * B_K = D_ps * Z_K * (E_F * B_F) * B_K := by rw [hmulF, mul_one]
      _ = D_ps * (Z_K * E_F) * B_F * B_K := by ring
      _ = (D_ps * Z_F) * (E_K * B_K) * B_F *
            ∏ j ∈ Ico 1 m, monicLSeries (resWeight (ψ ^ j) h₀) := by rw [hZ_rel]; ring
      _ = _ := by rw [← hLF_coe, hmulK, one_mul, one_mul]
  set L₁ := resLPoly ψ h₀
  have hL₁_dvd : L₁ ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [Polynomial.coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem (fun j ↦ resLPoly (ψ ^ j) h₀) (mem_Ico.mpr ⟨le_rfl, hm_ge2⟩)
    rw [pow_one] at hdvd; exact hdvd.mul_left _
  have hL₁_c1 : L₁.coeff 1 = ∑ x : F, ψ (h₀.eval x) := by
    have h1 := congrArg (PowerSeries.coeff 1) (hcoe_L 1 (mem_Ico.mpr ⟨le_rfl, hm_ge2⟩))
    rwa [pow_one, Polynomial.coeff_coe, coeff_one_monicLSeries_resWeight] at h1
  rw [← hL₁_c1, show ((h₀.natDegree : ℝ) - 1) = ((h₀.natDegree - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hD₀_pos]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_resLPoly ψ hh₀m hD₀_pos) (natDegree_resLPoly_le ψ h₀) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hL₁_dvd
  have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hbad0
  · have haev : aeval ω⁻¹ (zetaPolynomial F K) = 0 := by rw [aeval_def, ← eval_map]; exact hLK0
    have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hexK haev
    rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hSK_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hSK_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

end ReducedKummerBound

/-! ### 3. General Weil multiplicative character sum bound and quadratic specialization -/

section WeilBound

private lemma norm_mulChar_le_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) (a : F) :
    ‖χ a‖ ≤ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rcases eq_or_ne a 0 with rfl | ha
  · rw [MulChar.map_nonunit χ not_isUnit_zero, norm_zero]; exact zero_le_one
  · have hpow : (χ a) ^ (Fintype.card F - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]
    have hn : ‖χ a‖ ^ (Fintype.card F - 1) = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt; push Not at hgt
    exact (one_lt_pow₀ hgt (Nat.sub_pos_of_lt Fintype.one_lt_card).ne').ne' hn

/-- **Weil's multiplicative character sum bound** over an arbitrary finite field $F$:
for any nontrivial multiplicative character $\chi : F \to \mathbb{C}$ of order
$n = \mathrm{orderOf}(\chi)$ and any polynomial $f \in F[X]$ not of the form $k \cdot g(X)^n$ for
$k \in F$ and $g \in F[X]$,
$\left\|\sum_{x \in F} \chi(f(x))\right\| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem weil_mulChar_sum_bound {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {f : F[X]}
    (hf : ∀ (k : F) (g : F[X]), f ≠ Polynomial.C k * g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set n := orderOf χ
  have hn_ge2 : 2 ≤ n := by
    have := orderOf_mulChar_pos χ
    have : n ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1)
    omega
  have hn_pos : 0 < n := by omega
  have hf_ne : f ≠ 0 := fun h0 ↦ hf 0 0 (by simp [h0])
  set M := UniqueFactorizationMonoid.normalizedFactors f; set S := M.toFinset
  let e : F[X] → ℕ := fun q ↦ M.count q
  have hS : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq ↦ by
    have hm := (Polynomial.mem_normalizedFactors_iff hf_ne).mp (Multiset.mem_toFinset.mp hq)
    exact ⟨hm.2.1, hm.1⟩
  have he_pos : ∀ q ∈ S, 1 ≤ e q := fun q hq ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
  have hf_eq : f = C f.leadingCoeff * ∏ q ∈ S, q ^ e q := by
    rw [show ∏ q ∈ S, q ^ e q = M.prod by simpa using (Finset.prod_multiset_map_count M id).symm,
      Polynomial.leadingCoeff_mul_prod_normalizedFactors f]
  have hf_deg : f.natDegree = ∑ q ∈ S, e q * q.natDegree := by
    conv_lhs => rw [hf_eq]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf_ne), natDegree_prod_pow hS]
  have hex_not_dvd : ∃ q₁ ∈ S, ¬ n ∣ e q₁ := by
    by_contra hall; push Not at hall
    refine hf f.leadingCoeff (∏ q ∈ S, q ^ (e q / n)) ?_
    conv_lhs => rw [hf_eq]
    rw [← prod_pow]
    exact congrArg (C f.leadingCoeff * ·) (prod_congr rfl fun q hq ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (hall q hq)])
  set ℓ := Nat.gcd n (S.gcd e); have hℓ_pos : 0 < ℓ := Nat.gcd_pos_of_pos_left _ hn_pos
  have hℓ_n : ℓ ∣ n := Nat.gcd_dvd_left _ _
  have hℓ_e : ∀ q ∈ S, ℓ ∣ e q := fun q hq ↦
    (Nat.gcd_dvd_right n (S.gcd e)).trans (Finset.gcd_dvd hq)
  set m := n / ℓ; have hℓm : ℓ * m = n := Nat.mul_div_cancel' hℓ_n
  have hm_ge2 : 2 ≤ m := by
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hℓ_n) hℓ_pos
    have hm_ne1 : m ≠ 1 := fun h1 ↦ by
      obtain ⟨q₁, hq₁, hnd⟩ := hex_not_dvd
      exact hnd ((show ℓ = n by rw [← hℓm, h1, mul_one]) ▸ hℓ_e q₁ hq₁)
    omega
  set ψ : MulChar F ℂ := χ ^ ℓ; have hψ_ord : orderOf ψ = m := by
    rw [orderOf_pow' χ hℓ_pos.ne', Nat.gcd_eq_right hℓ_n]
  let e' : F[X] → ℕ := fun q ↦ e q / ℓ
  have hℓe' : ∀ q ∈ S, ℓ * e' q = e q := fun q hq ↦ Nat.mul_div_cancel' (hℓ_e q hq)
  set S₀ := S.filter (fun q ↦ ¬ m ∣ e' q); let r : F[X] → ℕ := fun q ↦ e' q % m
  have hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q := fun q hq ↦ hS q (mem_filter.mp hq).1
  have hr_pos : ∀ q ∈ S₀, 1 ≤ r q := fun q hq ↦
    Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hq).2)
  have hcop : ∀ p : ℕ, p.Prime → p ∣ orderOf ψ → ∃ q ∈ S₀, ¬ p ∣ r q := by
    rw [hψ_ord]; intro p hp hpm; by_contra hall; push Not at hall
    have hall_S : ∀ q ∈ S, (ℓ * p) ∣ e q := fun q hq ↦ by
      rw [← hℓe' q hq]; refine mul_dvd_mul_left ℓ ?_
      by_cases hmq : m ∣ e' q
      · exact hpm.trans hmq
      · rw [← Nat.div_add_mod (e' q) m]
        exact dvd_add (hpm.trans (dvd_mul_right m _)) (hall q (mem_filter.mpr ⟨hq, hmq⟩))
    have := Nat.le_of_dvd hℓ_pos
      (Nat.dvd_gcd (hℓm ▸ mul_dvd_mul_left ℓ hpm) (Finset.dvd_gcd hall_S))
    nlinarith [hp.two_le]
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : orderOf ψ ≠ 1)
    obtain ⟨q, hq, _⟩ := hcop p hp hpm; exact ⟨q, hq⟩
  set h₀ := ∏ q ∈ S₀, q ^ r q
  have hred_bound := norm_sum_mulChar_eval_reduced_le (hψ_ord ▸ hm_ge2) hS₀_ne hS₀ hr_pos hcop
  set Z := univ.filter (fun x : F ↦ f.eval x = 0 ∧ h₀.eval x ≠ 0)
  have hagree : ∀ x : F, x ∉ Z → χ (f.eval x) = χ f.leadingCoeff * ψ (h₀.eval x) := by
    intro x hxZ; simp only [Z, mem_filter, mem_univ, true_and, not_and_or, not_not] at hxZ
    rcases hxZ with hfx_ne | hh₀x0
    · have hfx_eq : f.eval x = f.leadingCoeff * ∏ q ∈ S, (q.eval x) ^ e q := by
        conv_lhs => rw [hf_eq]
        simp [eval_mul, eval_prod, eval_pow]
      have hq_ne0 : ∀ q ∈ S, q.eval x ≠ 0 := fun q hq h0 ↦ hfx_ne <| by
        rw [hfx_eq, ← mul_prod_erase S _ hq, h0, zero_pow (by have := he_pos q hq; omega),
          zero_mul, mul_zero]
      have hχ_pow_n : ∀ {a : F}, a ≠ 0 → χ (a ^ n) = 1 := fun {a} ha ↦ by
        have h1 := congrArg (fun ξ : MulChar F ℂ ↦ ξ (Units.mk0 a ha : F)) (pow_orderOf_eq_one χ)
        rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow] at h1
      rw [hfx_eq, show h₀.eval x = ∏ q ∈ S₀, (q.eval x) ^ r q by simp [h₀, eval_prod, eval_pow],
        map_mul, map_prod, map_prod]; congr 1
      rw [← prod_filter_mul_prod_filter_not S (fun q ↦ ¬ m ∣ e' q)]
      have hprod1 : (∏ q ∈ S₀, χ ((q.eval x) ^ e q)) = ∏ q ∈ S₀, ψ ((q.eval x) ^ r q) :=
        prod_congr rfl fun q hqS₀ ↦ by
          have hqS := (mem_filter.mp hqS₀).1
          have he_d : e q = n * (e' q / m) + ℓ * r q := by
            calc e q = ℓ * (m * (e' q / m) + r q) := by rw [← hℓe' q hqS, Nat.div_add_mod]
              _ = n * (e' q / m) + ℓ * r q := by rw [← hℓm]; ring
          rw [he_d, pow_add, map_mul, pow_mul, map_pow, hχ_pow_n (hq_ne0 q hqS), one_pow,
            one_mul, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' χ hℓ_pos.ne', ← map_pow]
      have hprod2 : (∏ q ∈ S.filter (fun q ↦ ¬ ¬ m ∣ e' q), χ ((q.eval x) ^ e q)) = 1 :=
        prod_eq_one fun q hq ↦ by
          have hqS := (mem_filter.mp hq).1; obtain ⟨t, ht⟩ := not_not.mp (mem_filter.mp hq).2
          rw [show e q = n * t by rw [← hℓe' q hqS, ht, ← mul_assoc, hℓm],
            pow_mul, map_pow, hχ_pow_n (hq_ne0 q hqS), one_pow]
      rw [hprod1, hprod2, mul_one]
    · obtain ⟨q, hqS₀, hqp0⟩ := prod_eq_zero_iff.mp
        (show (∏ q ∈ S₀, (q.eval x) ^ r q) = 0 by simpa [h₀, eval_prod, eval_pow] using hh₀x0)
      have hqS := (mem_filter.mp hqS₀).1
      have hfx0 : f.eval x = 0 := by
        rw [hf_eq, eval_mul, eval_C, eval_prod, ← mul_prod_erase S _ hqS, eval_pow,
          eq_zero_of_pow_eq_zero hqp0, zero_pow (by have := he_pos q hqS; omega), zero_mul,
          mul_zero]
      rw [hfx0, hh₀x0, MulChar.map_nonunit χ not_isUnit_zero,
        MulChar.map_nonunit ψ not_isUnit_zero, mul_zero]
  have hZ_maps : ∀ x ∈ Z, X - C x ∈ S \ S₀ := fun x hx ↦ by
    obtain ⟨hfx0, hh₀x_ne⟩ := (mem_filter.mp hx).2
    obtain ⟨q, hqS, hqp0⟩ := prod_eq_zero_iff.mp (show (∏ q ∈ S, (q.eval x) ^ e q) = 0 by
      rw [hf_eq, eval_mul, eval_C, eval_prod] at hfx0
      simpa [eval_pow] using (mul_eq_zero.mp hfx0).resolve_left (leadingCoeff_ne_zero.mpr hf_ne))
    have hqx0 : q.eval x = 0 := eq_zero_of_pow_eq_zero hqp0
    have hq_not_S₀ : q ∉ S₀ := fun hqS₀ ↦ hh₀x_ne <| by
      rw [show h₀.eval x = ∏ q' ∈ S₀, (q'.eval x) ^ r q' by simp [h₀, eval_prod, eval_pow],
        ← mul_prod_erase S₀ _ hqS₀, hqx0, zero_pow (by have := hr_pos q hqS₀; omega), zero_mul]
    have hq_eq : X - C x = q := eq_of_monic_of_associated (monic_X_sub_C x) (hS q hqS).1
      ((irreducible_X_sub_C x).associated_of_dvd (hS q hqS).2 (dvd_iff_isRoot.mpr hqx0))
    exact mem_sdiff.mpr ⟨hq_eq ▸ hqS, hq_eq ▸ hq_not_S₀⟩
  have he_ge2_sdiff : ∀ q ∈ S \ S₀, 2 ≤ e q * q.natDegree := fun q hq ↦ by
    obtain ⟨hqS, hqnot⟩ := mem_sdiff.mp hq
    have hmdvd : m ∣ e' q := by by_contra hnd; exact hqnot (mem_filter.mpr ⟨hqS, hnd⟩)
    have he'_pos : 1 ≤ e' q := by have := he_pos q hqS; have := hℓe' q hqS; nlinarith
    have := Nat.le_of_dvd he'_pos hmdvd; have := hℓe' q hqS
    have : 1 ≤ q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS q hqS).2)
    nlinarith
  have hdeg_ineq : h₀.natDegree + 2 * Z.card ≤ f.natDegree := by
    rw [hf_deg, ← sum_sdiff (filter_subset (fun q ↦ ¬ m ∣ e' q) S), add_comm (∑ q ∈ S \ S₀, _)]
    refine add_le_add (by
      rw [natDegree_prod_pow hS₀]; refine sum_le_sum fun q hqS₀ ↦ Nat.mul_le_mul_right _ ?_
      exact (Nat.mod_le _ _).trans ((Nat.le_mul_of_pos_left _ hℓ_pos).trans_eq
        (hℓe' q (mem_filter.mp hqS₀).1))) ?_
    have himg_sub : Z.image (fun x ↦ X - C x) ⊆ S \ S₀ := image_subset_iff.mpr hZ_maps
    have hinj : Function.Injective (fun x : F ↦ X - C x) := fun _ _ h ↦
      neg_injective (by simpa using congrArg (fun g ↦ g.coeff 0) h)
    calc 2 * Z.card = ∑ _q ∈ Z.image (fun x ↦ X - C x), 2 := by
            rw [sum_const, card_image_of_injective Z hinj, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Z.image (fun x ↦ X - C x), e q * q.natDegree :=
            sum_le_sum fun q hq ↦ he_ge2_sdiff q (himg_sub hq)
      _ ≤ ∑ q ∈ S \ S₀, e q * q.natDegree :=
            sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ Nat.zero_le _)
  have hsum_decomp : (∑ x : F, χ (f.eval x)) =
      χ f.leadingCoeff * (∑ x : F, ψ (h₀.eval x)) -
        ∑ x ∈ Z, χ f.leadingCoeff * ψ (h₀.eval x) := by
    have h1 := (sum_sdiff (subset_univ Z) (f := fun x ↦ χ (f.eval x))).symm
    have h2 := (sum_sdiff (subset_univ Z) (f := fun x ↦ χ f.leadingCoeff * ψ (h₀.eval x))).symm
    have hZ0 : (∑ x ∈ Z, χ (f.eval x)) = 0 := sum_eq_zero fun x hx ↦ by
      rw [(mem_filter.mp hx).2.1, MulChar.map_nonunit χ not_isUnit_zero]
    rw [h1, mul_sum, h2, hZ0,
      sum_congr rfl fun x hx ↦ hagree x (mem_sdiff.mp hx).2]; ring
  have hZ_norm : ‖∑ x ∈ Z, χ f.leadingCoeff * ψ (h₀.eval x)‖ ≤ (Z.card : ℝ) :=
    (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ by
      rw [norm_mul]
      nlinarith [norm_mulChar_le_one χ f.leadingCoeff, norm_mulChar_le_one ψ (h₀.eval x),
        norm_nonneg (ψ (h₀.eval x))]).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hdeg_real : (h₀.natDegree : ℝ) + 2 * (Z.card : ℝ) ≤ (f.natDegree : ℝ) := by
    exact_mod_cast hdeg_ineq
  have hlead_le : ‖χ f.leadingCoeff * ∑ x : F, ψ (h₀.eval x)‖ ≤
      ((h₀.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_mulChar_le_one χ _) (norm_nonneg _)).trans
      (by simpa using hred_bound)
  rw [hsum_decomp]
  exact (norm_sub_le _ _).trans ((add_le_add hlead_le hZ_norm).trans (by nlinarith))

/-- Finite-field parity characterization: `Odd (Fintype.card F) ↔ ringChar F ≠ 2`. -/
theorem odd_card_iff_ringChar_ne_two {F : Type*} [Field F] [Fintype F] :
    Odd (Fintype.card F) ↔ ringChar F ≠ 2 := by
  rw [Nat.odd_iff, Ne, FiniteField.even_card_iff_char_two]; omega

/-- **Weil's bound for the quadratic character** of a finite field $F$ with
$\mathrm{ringChar}(F) \ne 2$: if $f \in F[X]$ is not of the form $k \cdot g(X)^2$, then
$\left|\sum_{x \in F} \eta(f(x))\right| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : ∀ (k : F) (g : F[X]), f ≠ Polynomial.C k * g ^ 2) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hF
    have hval := congrArg (fun ψ : MulChar F ℂ ↦ ψ (u : F)) h1
    simp only [χ, MulChar.ringHomComp_apply, hu, map_neg, map_one, MulChar.one_apply_coe] at hval
    norm_num at hval
  have hχ_sq : χ ^ 2 = 1 := MulChar.ext fun u ↦ by
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    simp only [χ, MulChar.ringHomComp_apply, ← map_pow, quadraticChar_sq_one u.ne_zero, map_one]
  have hord : orderOf χ = 2 := by
    have hdvd : orderOf χ ∣ 2 := orderOf_dvd_of_pow_eq_one hχ_sq
    have := orderOf_mulChar_pos χ; have := Nat.le_of_dvd (by decide) hdvd
    have : orderOf χ ≠ 1 := fun h1 ↦ hχ_ne1 (orderOf_eq_one_iff.mp h1); omega
  have hbound := weil_mulChar_sum_bound hχ_ne1 (f := f) (hord.symm ▸ hf)
  rwa [show (∑ x : F, χ (f.eval x)) = ((∑ x : F, (quadraticChar F (f.eval x) : ℝ) : ℝ) : ℂ) by
    push_cast; exact sum_congr rfl fun x _ ↦ by simp [χ], Complex.norm_real, Real.norm_eq_abs]
    at hbound

/-- **Weil's bound for the quadratic character** stated under `Odd (Fintype.card F)`. -/
theorem abs_sum_quadraticChar_eval_le_of_odd_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {f : F[X]}
    (hf : ∀ (k : F) (g : F[X]), f ≠ Polynomial.C k * g ^ 2) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  abs_sum_quadraticChar_eval_le (odd_card_iff_ringChar_ne_two.mp hF) hf

end WeilBound

/-! ### 4. Quadratic character sign-pattern estimates (Lidl–Niederreiter) -/

section QuadPattern

/-- The count $N(\varepsilon_1, \dots, \varepsilon_k)$ of elements $c \in F$ such that
$\mathrm{quadraticChar}\,F\,(c + a_j) = \varepsilon_j$ for every $j \in \mathrm{Fin}\,k$. -/
@[expose] def quadPatternCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (a : Fin k → F) (ε : Fin k → ℤ) : ℕ :=
  (univ.filter (fun c : F ↦ ∀ j : Fin k, quadraticChar F (c + a j) = ε j)).card

/-- Definitional unfolding of `quadPatternCount`. -/
theorem quadPatternCount_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (a : Fin k → F) (ε : Fin k → ℤ) :
    quadPatternCount a ε =
      (univ.filter (fun c : F ↦ ∀ j : Fin k, quadraticChar F (c + a j) = ε j)).card := rfl

/-- Exact decomposition of the quadratic sign-pattern count $N(\varepsilon_1, \dots, \varepsilon_k)$
over a finite field $F$ of odd cardinality: for injective $a : \mathrm{Fin}\,k \to F$ and signs
$\varepsilon_j \in \{1, -1\}$,
$N(\varepsilon_1, \dots, \varepsilon_k) = 2^{-k} \sum_{c \in F} \prod_{j=1}^k (1 + \varepsilon_j
\eta(c + a_j)) - A$ for some real $A$ satisfying $0 \le A \le k / 2$. -/
theorem exists_quadPatternCount_eq_sum_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {k : ℕ} {a : Fin k → F} (ha : Function.Injective a)
    {ε : Fin k → ℤ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∃ A : ℝ, (0 ≤ A ∧ A ≤ (k : ℝ) / 2) ∧
      (quadPatternCount a ε : ℝ) =
        (1 / (2 : ℝ) ^ k) *
          (∑ c : F, ∏ j : Fin k, (1 + (ε j : ℝ) * (quadraticChar F (c + a j) : ℝ))) - A := by
  let term : F → Fin k → ℝ := fun c j ↦ 1 + (ε j : ℝ) * (quadraticChar F (c + a j) : ℝ)
  let P : F → ℝ := fun c ↦ ∏ j : Fin k, term c j
  set S_good := univ.filter (fun c : F ↦ ∀ j : Fin k, quadraticChar F (c + a j) = ε j)
  set S_bad := univ.filter (fun c : F ↦ ¬ ∀ j : Fin k, quadraticChar F (c + a j) = ε j)
  have hterm_bounds : ∀ c : F, ∀ j : Fin k, 0 ≤ term c j ∧ term c j ≤ 2 := fun c j ↦ by
    dsimp only [term]; rcases eq_or_ne (c + a j) 0 with h0 | hne
    · rw [h0, quadraticChar_zero, Int.cast_zero, mul_zero, add_zero]; norm_num
    · rcases hε j with h1 | h1 <;> rcases quadraticChar_dichotomy hne with h2 | h2 <;>
        (rw [h1, h2]; norm_num)
  have hgood_eval : ∀ c ∈ S_good, (1 / (2 : ℝ) ^ k) * P c = 1 := fun c hc ↦ by
    have hc' := (mem_filter.mp hc).2
    have hP : P c = (2 : ℝ) ^ k := by
      dsimp only [P, term]
      rw [show (∏ j : Fin k, (1 + (ε j : ℝ) * (quadraticChar F (c + a j) : ℝ))) =
          ∏ _j : Fin k, (2 : ℝ) from prod_congr rfl fun j _ ↦ by
        rw [hc' j]; rcases hε j with h1 | h1 <;> (rw [h1]; norm_num),
        prod_const, card_univ, Fintype.card_fin]
    rw [hP, one_div_mul_cancel (by positivity)]
  have hbad_no_zero : ∀ c ∈ S_bad, (∀ i : Fin k, c + a i ≠ 0) → P c = 0 := fun c hc hnz ↦ by
    have hnot := (mem_filter.mp hc).2; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    refine prod_eq_zero (mem_univ j₀) ?_; dsimp only [term]
    rcases hε j₀ with h1 | h1 <;> rcases quadraticChar_dichotomy (hnz j₀) with h2 | h2
    · exact absurd (h2.trans h1.symm) hj₀
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h2.trans h1.symm) hj₀
  set S_zero := S_bad.filter (fun c : F ↦ ∃ i : Fin k, c + a i = 0)
  have hbad_zero_le : ∀ c ∈ S_zero, (1 / (2 : ℝ) ^ k) * P c ≤ 1 / 2 := fun c hc ↦ by
    obtain ⟨_, ⟨i₀, hi₀⟩⟩ := mem_filter.mp hc
    have hk_pos : 1 ≤ k := Nat.one_le_of_lt i₀.isLt
    have hi₀_term : term c i₀ = 1 := by dsimp only [term]; rw [hi₀, quadraticChar_zero]; norm_num
    have hP_le : P c ≤ (2 : ℝ) ^ (k - 1) := by
      dsimp only [P]; rw [← mul_prod_erase univ _ (mem_univ i₀), hi₀_term, one_mul]
      refine (prod_le_prod₀ (fun j _ ↦ (hterm_bounds c j).1)
        (fun j _ ↦ (hterm_bounds c j).2)).trans_eq ?_
      rw [prod_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    exact (mul_le_mul_of_nonneg_left hP_le (by positivity)).trans_eq (by rw [hpow_k]; field_simp)
  set A : ℝ := ∑ c ∈ S_bad, (1 / (2 : ℝ) ^ k) * P c
  have hA_nonneg : 0 ≤ A :=
    sum_nonneg fun c _ ↦ mul_nonneg (by positivity) (prod_nonneg fun j _ ↦ (hterm_bounds c j).1)
  have hA_eq_zero_part : A = ∑ c ∈ S_zero, (1 / (2 : ℝ) ^ k) * P c := by
    dsimp only [A]
    rw [← sum_filter_add_sum_filter_not S_bad (fun c : F ↦ ∃ i : Fin k, c + a i = 0)]
    have h2 : ∑ c ∈ S_bad.filter (fun c : F ↦ ¬ ∃ i : Fin k, c + a i = 0),
        (1 / (2 : ℝ) ^ k) * P c = 0 := sum_eq_zero fun c hc ↦ by
      obtain ⟨hc_bad, hno⟩ := mem_filter.mp hc
      rw [hbad_no_zero c hc_bad (not_exists.mp hno), mul_zero]
    rw [h2, add_zero]
  have hS_zero_card : S_zero.card ≤ k := by
    refine (card_le_card (t := univ.image (fun i : Fin k ↦ -a i)) fun c hc ↦ ?_).trans_eq
      ((card_image_of_injective _ (neg_injective.comp ha)).trans (by simp))
    obtain ⟨_, ⟨i, hi⟩⟩ := mem_filter.mp hc
    exact mem_image.mpr ⟨i, mem_univ i, by linear_combination -hi⟩
  have hA_le : A ≤ (k : ℝ) / 2 := by
    rw [hA_eq_zero_part]
    exact (sum_le_sum hbad_zero_le).trans <| (show (∑ _c ∈ S_zero, (1 / 2 : ℝ)) =
      (S_zero.card : ℝ) / 2 by rw [sum_const, nsmul_eq_mul]; ring).trans_le <|
      div_le_div_of_nonneg_right (by exact_mod_cast hS_zero_card) (by norm_num)
  have _ := odd_card_iff_ringChar_ne_two.mp hF
  refine ⟨A, ⟨hA_nonneg, hA_le⟩, ?_⟩
  have hsplit : (1 / (2 : ℝ) ^ k) * (∑ c : F, P c) =
      (∑ c ∈ S_good, (1 / (2 : ℝ) ^ k) * P c) + A := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ
      (fun c : F ↦ ∀ j : Fin k, quadraticChar F (c + a j) = ε j)]
  have hgood_sum : (∑ c ∈ S_good, (1 / (2 : ℝ) ^ k) * P c) = (quadPatternCount a ε : ℝ) := by
    rw [sum_congr rfl hgood_eval, sum_const, nsmul_eq_mul, mul_one, quadPatternCount_def]
  linarith

private lemma subset_linear_prod_ne_C_mul_sq {F : Type*} [Field F] {k : ℕ} {a : Fin k → F}
    (ha : Function.Injective a) {s : Finset (Fin k)} (hs : s.Nonempty) :
    ∀ (κ : F) (g : F[X]), (∏ j ∈ s, (X + C (a j))) ≠ C κ * g ^ 2 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hs; intro κ g heq
  have hmon : (∏ j ∈ s, (X + C (a j))).Monic :=
    monic_prod_of_monic s _ fun j _ ↦ monic_X_add_C (a j)
  have hκ_ne : κ ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [heq, h0, C_0, zero_mul])
  have hev0 : (∏ j ∈ s, (X + C (a j))).eval (-a j₀) = 0 := by
    rw [eval_prod, ← mul_prod_erase s _ hj₀]; simp
  have hg_ev0 : g.eval (-a j₀) = 0 := by
    rw [heq, eval_mul, eval_C, eval_pow] at hev0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev0).resolve_left hκ_ne)
  have hdvd_g : X + C (a j₀) ∣ g := by
    rw [show X + C (a j₀) = X - C (-a j₀) by simp]; exact dvd_iff_isRoot.mpr hg_ev0
  have hsq_dvd : (X + C (a j₀)) ^ 2 ∣ ∏ j ∈ s, (X + C (a j)) :=
    heq ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd_g 2) (C κ)
  rw [sq, ← mul_prod_erase s _ hj₀,
    mul_dvd_mul_iff_left (monic_X_add_C (a j₀)).ne_zero] at hsq_dvd
  obtain ⟨q, hq⟩ := hsq_dvd
  have herase_ev : (∏ j ∈ s.erase j₀, (X + C (a j))).eval (-a j₀) = 0 := by rw [hq, eval_mul]; simp
  rw [eval_prod, prod_eq_zero_iff] at herase_ev
  obtain ⟨j₁, hj₁, hj₁0⟩ := herase_ev; simp only [eval_add, eval_X, eval_C] at hj₁0
  exact (ne_of_mem_erase hj₁) (ha (by linear_combination hj₁0))

private lemma sum_subset_card_sub_one_eq (k : ℕ) :
    (∑ s ∈ (univ : Finset (Finset (Fin k))).erase ∅, ((s.card : ℝ) - 1)) =
      ((k : ℝ) - 2) * ((2 : ℝ) ^ k / 2) + 1 := by
  have hhalf : ∀ j : Fin k,
      ((univ.filter (fun s : Finset (Fin k) ↦ j ∈ s)).card : ℝ) = (2 : ℝ) ^ k / 2 := fun j ↦ by
    set Sj := univ.filter (fun s : Finset (Fin k) ↦ j ∈ s)
    set Nj := univ.filter (fun s : Finset (Fin k) ↦ j ∉ s)
    have hcard_eq : Nj.card = Sj.card := card_nbij (insert j)
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self j _⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simpa [erase_insert (mem_filter.mp ht₁).2, erase_insert (mem_filter.mp ht₂).2] using
          congrArg (erase · j) heq)
      (fun s hs ↦ ⟨s.erase j, mem_filter.mpr ⟨mem_univ _, notMem_erase j s⟩,
        insert_erase (mem_filter.mp hs).2⟩)
    have htot : Sj.card + Nj.card = 2 ^ k := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_finset, Fintype.card_fin]
    have h2 : 2 * (Sj.card : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 * Sj.card = 2 ^ k by omega)
    linarith
  have hsum_card : (∑ s : Finset (Fin k), (s.card : ℝ)) = (k : ℝ) * ((2 : ℝ) ^ k / 2) := by
    simp_rw [show ∀ s : Finset (Fin k), (s.card : ℝ) =
      ∑ j : Fin k, if j ∈ s then (1 : ℝ) else 0 from fun s ↦ by rw [← sum_filter]; simp]
    rw [sum_comm]; simp_rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hhalf]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have herase_card : (∑ s ∈ (univ : Finset (Finset (Fin k))).erase ∅, (s.card : ℝ)) =
      (k : ℝ) * ((2 : ℝ) ^ k / 2) := by
    have h := add_sum_erase (univ : Finset (Finset (Fin k))) (fun s ↦ (s.card : ℝ)) (mem_univ ∅)
    rw [card_empty, Nat.cast_zero, zero_add] at h; exact h.trans hsum_card
  have herase_one : (∑ _s ∈ (univ : Finset (Finset (Fin k))).erase ∅, (1 : ℝ)) =
      (2 : ℝ) ^ k - 1 := by
    rw [sum_const, card_erase_of_mem (mem_univ ∅), card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.one_le_pow k 2 (by decide))]; simp
  rw [sum_sub_distrib, herase_card, herase_one]; ring

/-- **Quadratic character sign-pattern estimate** over a finite field $F$ of odd cardinality:
for distinct $a_1, \dots, a_k \in F$ and signs $\varepsilon_1, \dots, \varepsilon_k \in \{1, -1\}$,
$\left|N(\varepsilon_1, \dots, \varepsilon_k) - |F| / 2^k\right| \le
\bigl((k - 2) / 2 + 1 / 2^k\bigr)\sqrt{|F|} + k / 2$. -/
theorem abs_quadPatternCount_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {k : ℕ} {a : Fin k → F} (ha : Function.Injective a)
    {ε : Fin k → ℤ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    |(quadPatternCount a ε : ℝ) - (Fintype.card F : ℝ) / (2 : ℝ) ^ k| ≤
      (((k : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ k) * Real.sqrt (Fintype.card F) + (k : ℝ) / 2 := by
  obtain ⟨A, ⟨hA0, hAk⟩, hN_eq⟩ := exists_quadPatternCount_eq_sum_sub hF ha hε
  let gTerm : Finset (Fin k) → ℝ := fun s ↦
    (∏ j ∈ s, (ε j : ℝ)) * ∑ c : F, (quadraticChar F (∏ j ∈ s, (c + a j)) : ℝ)
  have hexpand : ∀ c : F,
      (∏ j : Fin k, (1 + (ε j : ℝ) * (quadraticChar F (c + a j) : ℝ))) =
        ∑ s : Finset (Fin k),
          (∏ j ∈ s, (ε j : ℝ)) * (quadraticChar F (∏ j ∈ s, (c + a j)) : ℝ) := fun c ↦ by
    simp_rw [add_comm (1 : ℝ)]
    rw [prod_add]; simp only [powerset_univ, prod_const_one, mul_one]
    exact sum_congr rfl fun s _ ↦ by rw [prod_mul_distrib, map_prod, Int.cast_prod]
  set U := (univ : Finset (Finset (Fin k))).erase ∅; set S_rem : ℝ := ∑ s ∈ U, gTerm s
  have hsum_split :
      (∑ c : F, ∏ j : Fin k, (1 + (ε j : ℝ) * (quadraticChar F (c + a j) : ℝ))) =
        (Fintype.card F : ℝ) + S_rem := by
    simp_rw [hexpand]
    rw [sum_comm, ← add_sum_erase (univ : Finset (Finset (Fin k))) _ (mem_univ ∅)]
    congr 1; · simp
    exact sum_congr rfl fun s _ ↦ (mul_sum _ _ _).symm
  have hS_rem_le : |S_rem| ≤ (((k : ℝ) - 2) * ((2 : ℝ) ^ k / 2) + 1) *
      Real.sqrt (Fintype.card F) := by
    refine (abs_sum_le_sum_abs gTerm U).trans ((sum_le_sum
      (g := fun s ↦ ((s.card : ℝ) - 1) * Real.sqrt (Fintype.card F)) fun s hs ↦ ?_).trans_eq ?_)
    · have hs_ne : s.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
      dsimp only [gTerm]; rw [abs_mul, abs_prod,
        prod_eq_one (fun j _ ↦ by rcases hε j with h1 | h1 <;> (rw [h1]; norm_num)), one_mul,
        show (∑ c : F, (quadraticChar F (∏ j ∈ s, (c + a j)) : ℝ)) =
          ∑ c : F, (quadraticChar F ((∏ j ∈ s, (X + C (a j))).eval c) : ℝ) from
          sum_congr rfl fun c _ ↦ by simp [eval_prod]]
      have hdeg_s : (∏ j ∈ s, (X + C (a j))).natDegree = s.card := by
        rw [natDegree_prod_of_monic s _ (fun j _ ↦ monic_X_add_C (a j))]; simp
      have hb := abs_sum_quadraticChar_eval_le_of_odd_card hF
        (subset_linear_prod_ne_C_mul_sq ha hs_ne)
      rwa [hdeg_s] at hb
    · rw [← sum_mul, sum_subset_card_sub_one_eq]
  rw [show (quadPatternCount a ε : ℝ) - (Fintype.card F : ℝ) / (2 : ℝ) ^ k =
      (1 / (2 : ℝ) ^ k) * S_rem - A by rw [hN_eq, hsum_split]; ring]
  have hcoef : (1 / (2 : ℝ) ^ k) * (((k : ℝ) - 2) * ((2 : ℝ) ^ k / 2) + 1) =
      ((k : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ k := by field_simp
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hA0]
  exact (add_le_add (mul_le_mul_of_nonneg_left hS_rem_le (by positivity)) hAk).trans_eq
    (by rw [← mul_assoc, hcoef])

/-- `Finset`-indexed form of the quadratic sign-pattern estimate for any finite shift set
$B \subseteq F$ and sign assignment $\varepsilon : F \to \mathbb{Z}$ taking values in
$\{1, -1\}$ on $B$. -/
theorem abs_card_filter_quadraticChar_add_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) (B : Finset F) {ε : F → ℤ}
    (hε : ∀ b ∈ B, ε b = 1 ∨ ε b = -1) :
    |((univ.filter (fun c : F ↦ ∀ b ∈ B, quadraticChar F (c + b) = ε b)).card : ℝ) -
        (Fintype.card F : ℝ) / (2 : ℝ) ^ B.card| ≤
      (((B.card : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ B.card) * Real.sqrt (Fintype.card F) +
        (B.card : ℝ) / 2 := by
  let e : Fin B.card ≃ B := B.equivFin.symm
  let a : Fin B.card → F := fun j ↦ (e j).1; let ε' : Fin B.card → ℤ := fun j ↦ ε (e j).1
  rw [show (univ.filter (fun c : F ↦ ∀ b ∈ B, quadraticChar F (c + b) = ε b)).card =
      quadPatternCount a ε' by
    rw [quadPatternCount_def]; congr 1; ext c; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h j ↦ h (e j).1 (e j).2, fun h b hb ↦ ?_⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
    have hjb : (e j).1 = b := congrArg Subtype.val hj; simpa only [a, ε', hjb] using h j]
  exact abs_quadPatternCount_sub_le hF (Subtype.val_injective.comp e.injective)
    (fun j ↦ hε (e j).1 (e j).2)

/-- **Monotonic `Finset` quadratic pattern lower bound**: if $B \subseteq F$ is nonempty with
$|B| \le R$ and $\varepsilon(b) \in \{1, -1\}$ for all $b \in B$, then the count of $c \in F$
with $\mathrm{quadraticChar}\,F\,(c + b) = \varepsilon(b)$ for all $b \in B$ is bounded below by
$|F| / 2^R - \bigl((R - 2)/2 + 1 / 2^R\bigr)\sqrt{|F|} - R / 2$. -/
theorem card_filter_quadraticChar_add_eq_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) {B : Finset F} (hB : B.Nonempty) {R : ℕ} (hBR : B.card ≤ R)
    {ε : F → ℤ} (hε : ∀ b ∈ B, ε b = 1 ∨ ε b = -1) :
    (Fintype.card F : ℝ) / (2 : ℝ) ^ R -
        (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt (Fintype.card F) - (R : ℝ) / 2 ≤
      ((univ.filter (fun c : F ↦ ∀ b ∈ B, quadraticChar F (c + b) = ε b)).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  let L : ℕ → ℝ := fun m ↦
    q / (2 : ℝ) ^ m - (((m : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ m) * Real.sqrt q - (m : ℝ) / 2
  have hstep : ∀ m : ℕ, 1 ≤ m → L (m + 1) ≤ L m := fun m hm ↦ by
    have hdiff : L m - L (m + 1) =
        q / (2 : ℝ) ^ (m + 1) + (1 / 2 - 1 / (2 : ℝ) ^ (m + 1)) * Real.sqrt q + 1 / 2 := by
      dsimp only [L]; push_cast; rw [pow_succ]; field_simp; ring
    have hinv_le : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) <|
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpos_diff : 0 ≤ L m - L (m + 1) := hdiff ▸ add_nonneg (add_nonneg
      (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (sub_nonneg.mpr hinv_le) (Real.sqrt_nonneg q))) (by norm_num)
    linarith
  have hmono : L R ≤ L B.card :=
    Nat.le_induction le_rfl (fun m hm ih ↦ (hstep m (hB.card_pos.trans_le hm)).trans ih) R hBR
  have hlow := (abs_le.mp (abs_card_filter_quadraticChar_add_sub_le hF B hε)).1
  exact hmono.trans (by dsimp only [L, q]; linarith)

end QuadPattern

/-! ### 5. Exact $k = 1$ evaluation, non-vacuity witnesses, and hypothesis sharpness -/

section Witnesses

/-- **Exact evaluation and boundary sharpness at $k = 1$**: over every odd-cardinality finite
field $F$, for any shift $a_0 \in F$ and sign $\varepsilon_0 \in \{1, -1\}$,
`quadPatternCount (fun _ : Fin 1 ↦ a₀) (fun _ ↦ ε₀) = (Fintype.card F - 1) / 2`, attaining the
$+ k / 2 = 1 / 2$ term in `abs_quadPatternCount_sub_le`. -/
theorem quadPatternCount_fin_one_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Odd (Fintype.card F)) (a₀ : F) {ε₀ : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) :
    quadPatternCount (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ ε₀) = (Fintype.card F - 1) / 2 := by
  have hchar : ringChar F ≠ 2 := odd_card_iff_ringChar_ne_two.mp hF
  rw [show quadPatternCount (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ ε₀) =
      (univ.filter (fun x : F ↦ quadraticChar F x = ε₀)).card by
    rw [quadPatternCount_def]
    exact card_nbij (· + a₀) (fun _ hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 0⟩)
      (fun _ _ _ _ h ↦ add_left_injective a₀ h)
      (fun x hx ↦ ⟨x - a₀, mem_filter.mpr ⟨mem_univ _, fun _ ↦ by
        simpa [sub_add_cancel] using (mem_filter.mp hx).2⟩, sub_add_cancel x a₀⟩)]
  set P1 := univ.filter (fun x : F ↦ quadraticChar F x = 1)
  set Pm1 := univ.filter (fun x : F ↦ quadraticChar F x = -1)
  have hdisj : Disjoint P1 Pm1 := disjoint_filter.mpr fun _ _ h1 hm1 ↦ by omega
  have hunion : P1 ∪ Pm1 = univ.erase 0 := by
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, P1, Pm1, and_true]
    exact ⟨fun h h0 ↦ by rw [h0, quadraticChar_zero] at h; omega, quadraticChar_dichotomy⟩
  have hcard_sum : P1.card + Pm1.card = Fintype.card F - 1 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ 0), card_univ]
  have h1 : (0 : ℤ) = quadraticChar F 0 + ∑ x ∈ univ.erase 0, quadraticChar F x :=
    (quadraticChar_sum_zero hchar).symm.trans
      (add_sum_erase univ (quadraticChar F) (mem_univ 0)).symm
  rw [quadraticChar_zero, zero_add, ← hunion, sum_union hdisj,
    sum_congr rfl (fun _ hx ↦ (mem_filter.mp hx).2),
    sum_congr rfl (fun _ hx ↦ (mem_filter.mp hx).2),
    sum_const, sum_const, nsmul_one, nsmul_eq_mul, mul_neg_one, ← sub_eq_add_neg] at h1
  rcases hε₀ with rfl | rfl <;> (dsimp only [P1, Pm1] at hcard_sum h1; omega)

private def quarticExp5 : ZMod 5 → ℕ := ![0, 0, 1, 3, 2]

/-- **Non-vacuity witness for `weil_mulChar_sum_bound` at order $4$ over $\mathbb{Z}/5\mathbb{Z}$**:
constructs an explicit multiplicative character $\chi : \mathbb{Z}/5\mathbb{Z} \to \mathbb{C}$ of
order $4$ and verifies the Weil bound on the non-fourth-power cubic polynomial $X^3 + X$. -/
theorem nonvacuity_weil_order_four_mod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ) (f : (ZMod 5)[X]),
      orderOf χ = 4 ∧ f.natDegree = 3 ∧
      (∀ (k : ZMod 5) (g : (ZMod 5)[X]), f ≠ C k * g ^ orderOf χ) ∧
      ‖∑ x : ZMod 5, χ (f.eval x)‖ ≤ 2 * Real.sqrt 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hexp_mul : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
      quarticExp5 (a * b) % 4 = (quarticExp5 a + quarticExp5 b) % 4 := by decide
  let χ : MulChar (ZMod 5) ℂ :=
    { toFun := fun x ↦ if x = 0 then 0 else Complex.I ^ quarticExp5 x
      map_one' := by simp [quarticExp5]
      map_mul' := fun a b ↦ by
        rcases eq_or_ne a 0 with rfl | ha; · simp
        rcases eq_or_ne b 0 with rfl | hb; · simp
        simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte, ← pow_add]
        rw [← Nat.div_add_mod (quarticExp5 (a * b)) 4,
          ← Nat.div_add_mod (quarticExp5 a + quarticExp5 b) 4, hexp_mul a b ha hb,
          pow_add, pow_add, pow_mul, pow_mul, Complex.I_pow_four, one_pow, one_pow, one_mul]
      map_nonunit' := fun a ha ↦ by
        rcases eq_or_ne a 0 with rfl | ha0; · simp
        exact absurd (isUnit_iff_ne_zero.mpr ha0) ha }
  have h2_ne : (2 : ZMod 5) ≠ 0 := by decide
  have hχ_ne1 : χ ≠ 1 := fun h ↦ by
    have h2 := congrArg (fun ψ : MulChar (ZMod 5) ℂ ↦ ψ 2) h
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h2_ne)] at h2
    have him := congrArg Complex.im h2; simp [χ, quarticExp5, h2_ne] at him
  have hχ_sq_ne1 : χ ^ 2 ≠ 1 := fun h ↦ by
    have h2 := congrArg (fun ψ : MulChar (ZMod 5) ℂ ↦ ψ 2) h
    rw [MulChar.pow_apply' χ (by decide) 2, MulChar.one_apply (isUnit_iff_ne_zero.mpr h2_ne)] at h2
    have hre := congrArg Complex.re h2
    simp [χ, quarticExp5, h2_ne, Complex.I_sq] at hre; norm_num at hre
  have hord : orderOf χ = 4 := by
    have hdvd : orderOf χ ∣ 4 := orderOf_mulChar_dvd_card_sub_one χ
    have := orderOf_mulChar_pos χ; have := Nat.le_of_dvd (by decide) hdvd
    have : orderOf χ ≠ 1 := fun h ↦ hχ_ne1 (orderOf_eq_one_iff.mp h)
    have : orderOf χ ≠ 2 := fun h ↦ hχ_sq_ne1 (h ▸ pow_orderOf_eq_one χ)
    have : orderOf χ ≠ 3 := fun h ↦ absurd (h ▸ hdvd : 3 ∣ 4) (by decide); omega
  set f : (ZMod 5)[X] := X ^ 3 + X
  have hf_deg : f.natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hf_not_pow : ∀ (k : ZMod 5) (g : (ZMod 5)[X]), f ≠ C k * g ^ orderOf χ := by
    rw [hord]; intro k g heq; rcases eq_or_ne k 0 with rfl | hk
    · have := congrArg natDegree heq; simp [hf_deg] at this
    · have hdeg := congrArg natDegree heq
      rw [hf_deg, natDegree_C_mul hk, natDegree_pow] at hdeg; omega
  have hb := weil_mulChar_sum_bound hχ_ne1 hf_not_pow; rw [hf_deg, ZMod.card] at hb; norm_num at hb
  exact ⟨χ, f, hord, hf_deg, hf_not_pow, hb⟩

/-- **Necessity of $\chi \ne 1$ in `weil_mulChar_sum_bound`**: for $\chi = 1$ and $f = X$
($\deg f = 1$) over $\mathbb{Z}/5\mathbb{Z}$,
$\left\|\sum_{x \in \mathbb{Z}/5\mathbb{Z}} 1(x)\right\| = 4 > (1 - 1)\sqrt{5}$. -/
theorem counterexample_weil_trivial_char_mod_five :
    ‖∑ x : ZMod 5, (1 : MulChar (ZMod 5) ℂ) ((X : (ZMod 5)[X]).eval x)‖ >
      (((X : (ZMod 5)[X]).natDegree : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsum : (∑ x : ZMod 5, (1 : MulChar (ZMod 5) ℂ) ((X : (ZMod 5)[X]).eval x)) = 4 := by
    rw [← add_sum_erase univ _ (mem_univ (0 : ZMod 5))]; simp only [eval_X]
    rw [MulChar.map_nonunit (1 : MulChar (ZMod 5) ℂ) not_isUnit_zero, zero_add,
      sum_congr rfl fun _ hx ↦ MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1),
      sum_const, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  rw [hsum, natDegree_X]; norm_num

/-- **Necessity of $f \ne C(k) g^n$ in `weil_mulChar_sum_bound`**: for the nontrivial quadratic
character on $\mathbb{Z}/5\mathbb{Z}$ and $f = X^2 = 1 \cdot X^2$, the character sum equals $4$,
exceeding $(\deg(X^2) - 1)\sqrt{5} = \sqrt{5}$. -/
theorem counterexample_weil_pow_poly_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    |∑ x : ZMod 5, (quadraticChar (ZMod 5) ((X ^ 2 : (ZMod 5)[X]).eval x) : ℝ)| >
      (((X ^ 2 : (ZMod 5)[X]).natDegree : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod 5)) := by
  intro _; have hsum : (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 2)) = 4 := by decide
  rw [show (∑ x : ZMod 5, (quadraticChar (ZMod 5) ((X ^ 2 : (ZMod 5)[X]).eval x) : ℝ)) = 4 by
    simp only [eval_pow, eval_X]; exact_mod_cast hsum, natDegree_X_pow, ZMod.card]; norm_num
  rw [show (4 : ℝ) = Real.sqrt 16 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Concrete witness for `quadPatternCount` and `abs_quadPatternCount_sub_le` over
$\mathbb{Z}/7\mathbb{Z}$** ($k = 2$, $a = (0, 1)$, $\varepsilon = (1, 1)$). -/
theorem nonvacuity_quadPatternCount_mod_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let a : Fin 2 → ZMod 7 := ![0, 1]
    let ε : Fin 2 → ℤ := ![1, 1]
    quadPatternCount a ε = 1 ∧
      |(quadPatternCount a ε : ℝ) - 7 / 4| ≤ (1 / 4) * Real.sqrt 7 + 1 := by
  intro _ a ε; have hcnt : quadPatternCount a ε = 1 := by decide
  have hodd : Odd (Fintype.card (ZMod 7)) := by rw [ZMod.card]; decide
  have ha : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hε : ∀ j : Fin 2, ε j = 1 ∨ ε j = -1 := fun j ↦ by fin_cases j <;> simp [ε]
  have hb := abs_quadPatternCount_sub_le hodd ha hε; rw [ZMod.card, hcnt] at hb; norm_num at hb
  exact ⟨hcnt, by rw [hcnt]; norm_num; exact hb⟩

end Witnesses

end Papers.arxiv_2201_06232
