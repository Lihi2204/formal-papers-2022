module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Papers.arxiv_2211_04858.RandomMatrixWeights
public import Papers.arxiv_2211_04858.TypeI
public import Papers.arxiv_2211_04858.TypeII

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2211_04858.TypeIConvolution

/-!
# Biorthogonal Families `Q_l` and `P_k` for the Random Matrix Ensemble

Formalizes the biorthogonal proposition of Section 3.5 of Walter Van Assche and Thomas Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`),
proved under standard Lean axioms: defines `IsRMTBiorthQ` and `IsRMTBiorthP`, proves existence,
uniqueness, and identification of `Q_l` with `x^a * typeIFun` / `x^a * typeIConvFun`, proves
`IsRMTBiorthP a b n₂ k P ↔ IsTypeIIMOP a b (k - n₂) n₂ P` identifying `P_k` with
`typeIIMonicPoly a b (k - n₂) n₂`, and connects `IsRMTBiorthP` to the canonical
`Polynomial.IsMonicTypeIIOn` predicate on `(0, ∞)` with multi-index `(1, …, 1)`.

## Main declarations

* `IsRMTBiorthQ`, `IsRMTBiorthQ_def`, `IsRMTBiorthP`, `IsRMTBiorthP_def`,
  `exists_isRMTBiorthQ`, `eqOn_Ioi_of_isRMTBiorthQ`, `integrableOn_poly_mul_of_isRMTBiorthQ`,
  `integrableOn_mul_of_isRMTBiorthQ_pow`, `integral_mul_of_isRMTBiorthP_isRMTBiorthQ`,
  `eq_of_isRMTBiorthP`, `rmtBiorthQ_eq_const_mul_rpow_typeIFun`,
  `rmtBiorthQ_eq_const_mul_rpow_typeIConvFun`, `isTypeIIMOP_iff_isRMTBiorthP`,
  `rmtBiorthP_eq_typeIIMonicPoly`, `isRMTBiorthP_typeIIMonicPoly`,
  `isMonicTypeIIOn_iff_isRMTBiorthP`, `IsRMTBiorthP.isMonicTypeIIOn`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`), Section 3.5:
  - Biorthogonality conditions & uniqueness (lines 785–796): `IsRMTBiorthQ`, `IsRMTBiorthP`,
    `integrableOn_poly_mul_of_isRMTBiorthQ`, `integral_mul_of_isRMTBiorthP_isRMTBiorthQ`,
    `eq_of_isRMTBiorthP`, `isMonicTypeIIOn_iff_isRMTBiorthP`, `IsRMTBiorthP.isMonicTypeIIOn`.
  - Proposition (lines 801–815): `exists_isRMTBiorthQ`, `eqOn_Ioi_of_isRMTBiorthQ`,
    `rmtBiorthQ_eq_const_mul_rpow_typeIFun`, `rmtBiorthQ_eq_const_mul_rpow_typeIConvFun`,
    `isTypeIIMOP_iff_isRMTBiorthP`, `rmtBiorthP_eq_typeIIMonicPoly`,
    `isRMTBiorthP_typeIIMonicPoly`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 2. Polynomial Helpers and Biorthogonal Proposition (`Q_l` and `P_k`) -/

section BiorthogonalProposition

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma gamma_add_nat_eq_poch {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + (k : ℝ)) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

private lemma ascPochhammer_eval_neg_self (N : ℕ) :
    (ascPochhammer ℝ N).eval (-(N : ℝ)) = (-1 : ℝ) ^ N * (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      Nat.cast_succ, show -((N : ℝ) + 1) + 1 = -(N : ℝ) by ring, ih, pow_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

private lemma ascPochhammer_comp_sub_X (c : ℝ) (d : ℕ) :
    (ascPochhammer ℝ d).comp (C c - X) =
      C ((-1 : ℝ) ^ d) * ∏ k ∈ range d, (X - C (c + (k : ℝ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]
    have hlin : (X + (d : ℝ[X])).comp (C c - X) = C (-1 : ℝ) * (X - C (c + (d : ℝ))) := by
      simp only [add_comp, X_comp, natCast_comp, map_add, map_neg, map_one, map_natCast]; ring
    rw [hlin, pow_succ, map_mul]; ring

private lemma ascPochhammer_comp_add_C (ν : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).comp (X + C ν) = ∏ j ∈ range m, (X - C (-(ν + (j : ℝ)))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]; congr 1
    simp only [add_comp, X_comp, natCast_comp, map_add, map_natCast, map_neg]; ring

private lemma prod_linear_dvd_of_eval_zero {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hinj : Set.InjOn r s) (P : ℝ[X]) (hroot : ∀ i ∈ s, P.eval (r i) = 0) :
    (∏ i ∈ s, (X - C (r i))) ∣ P := by
  refine prod_dvd_of_coprime ?_ fun i hi ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i hi)
  intro i hi j hj hij
  have hne : r j - r i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hinj hi hj h.symm)
  refine ⟨C (r j - r i)⁻¹, -C (r j - r i)⁻¹, ?_⟩
  rw [show C (r j - r i)⁻¹ * (X - C (r i)) + -C (r j - r i)⁻¹ * (X - C (r j)) =
      C (r j - r i)⁻¹ * C (r j - r i) by rw [map_sub]; ring,
    ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma degree_C_mul_le' (c : ℝ) (P : ℝ[X]) : (C c * P).degree ≤ P.degree :=
  (Polynomial.degree_mul_le (C c) P).trans
    (by simpa using add_le_add (degree_C_le (a := c)) le_rfl)

private lemma exists_expand_ascPochhammer_add (c : ℝ) (n : ℕ) :
    ∀ U : ℝ[X], U.degree < (n : WithBot ℕ) →
      ∃ d : ℕ → ℝ, ∑ k ∈ range n, C (d k) * (ascPochhammer ℝ k).comp (X + C c) = U := by
  induction n with
  | zero =>
    intro U hU
    have hU0 : U = 0 := by
      ext m; exact (Polynomial.degree_lt_iff_coeff_zero U 0).mp hU m (Nat.zero_le m)
    exact ⟨fun _ ↦ 0, by simp [hU0]⟩
  | succ n ih =>
    intro U hU
    set Pn : ℝ[X] := (ascPochhammer ℝ n).comp (X + C c)
    have hPn_mon : Pn.Monic := (monic_ascPochhammer ℝ n).comp (monic_X_add_C c)
      (by rw [natDegree_X_add_C]; norm_num)
    have hPn_deg : Pn.natDegree = n := by
      rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
    have hPn_top : Pn.coeff n = 1 := by rw [← hPn_deg]; exact hPn_mon.leadingCoeff
    set U' : ℝ[X] := U - C (U.coeff n) * Pn
    have hU'_deg : U'.degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      simp only [U', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [hPn_top, mul_one, sub_self]
      · rw [(Polynomial.degree_lt_iff_coeff_zero U (n + 1)).mp hU m (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Pn.natDegree < m),
          mul_zero, sub_zero]
    obtain ⟨d', hd'⟩ := ih U' hU'_deg
    refine ⟨fun k ↦ if k = n then U.coeff n else d' k, ?_⟩
    dsimp only
    rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hhead : ∑ k ∈ range n,
        C (if k = n then U.coeff n else d' k) * (ascPochhammer ℝ k).comp (X + C c) = U' := by
      rw [← hd']
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hk).ne)]
    rw [hhead]
    simp [U', Pn]

/-- Biorthogonal function predicate for `Q_l`: `Q` lies in `span {w_0, ..., w_l}` and satisfies
`\int_0^\infty Q(x) x^j dx = \delta_{l,j}` for `j ≤ l`. -/
def IsRMTBiorthQ (a b : ℝ) (n₂ l : ℕ) (Q : ℝ → ℝ) : Prop :=
  (∃ c : Fin (l + 1) → ℝ, Q = fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) ∧
    ∀ j ≤ l, ∫ x in Ioi (0 : ℝ), Q x * x ^ j = if j = l then 1 else 0

/-- Definitional unfolding of `IsRMTBiorthQ`. -/
theorem IsRMTBiorthQ_def (a b : ℝ) (n₂ l : ℕ) (Q : ℝ → ℝ) :
    IsRMTBiorthQ a b n₂ l Q ↔
      (∃ c : Fin (l + 1) → ℝ, Q = fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) ∧
        ∀ j ≤ l, ∫ x in Ioi (0 : ℝ), Q x * x ^ j = if j = l then 1 else 0 :=
  Iff.rfl

/-- Biorthogonal polynomial predicate for `P_k`: `P` is monic of degree `k` and orthogonal to
`w_0, ..., w_{k-1}` on `(0, ∞)`. -/
def IsRMTBiorthP (a b : ℝ) (n₂ k : ℕ) (P : ℝ[X]) : Prop :=
  P.Monic ∧ P.natDegree = k ∧
    ∀ j < k, ∫ x in Ioi (0 : ℝ), P.eval x * rmtWeight a b n₂ j x = 0

/-- Definitional unfolding of `IsRMTBiorthP`. -/
theorem IsRMTBiorthP_def (a b : ℝ) (n₂ k : ℕ) (P : ℝ[X]) :
    IsRMTBiorthP a b n₂ k P ↔
      P.Monic ∧ P.natDegree = k ∧
        ∀ j < k, ∫ x in Ioi (0 : ℝ), P.eval x * rmtWeight a b n₂ j x = 0 :=
  Iff.rfl

private lemma rmtSpan_continuousOn (a b : ℝ) (n₂ l : ℕ) (c : Fin (l + 1) → ℝ) :
    ContinuousOn (fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) (Ioi 0) := by
  have hsum : ∀ s : Finset (Fin (l + 1)),
      ContinuousOn (fun x ↦ ∑ j ∈ s, c j * rmtWeight a b n₂ j.val x) (Ioi 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert j s hj ih =>
      have hjc : ContinuousOn (fun x ↦ c j * rmtWeight a b n₂ j.val x) (Ioi 0) :=
        continuousOn_const.mul (continuousOn_rmtWeight a b n₂ j.val)
      exact (hjc.add ih).congr fun x _ ↦ Finset.sum_insert hj
  exact hsum Finset.univ

private lemma rmtSpan_integrableOn_mul_rpow {a b : ℝ} {n₂ l : ℕ}
    (c : Fin (l + 1) → ℝ) {s : ℝ} (hsa : -a < s) (hsb : -a - b < s) :
    IntegrableOn (fun x : ℝ ↦
      (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ (s - 1)) (Ioi 0) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))),
      IntegrableOn (fun x : ℝ ↦ c j * (rmtWeight a b n₂ j.val x * x ^ (s - 1))) (Ioi 0) :=
    fun j _ ↦ (integrableOn_rmtWeight_mul_rpow a b n₂ j.val
      (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hsb).const_mul _
  refine IntegrableOn.congr_fun (integrable_finsetSum _ hterm) (fun x _ ↦ ?_) measurableSet_Ioi
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma realMellin_rmtSpan {a b : ℝ} {n₂ l : ℕ} (hn₂ : 1 ≤ n₂) (c : Fin (l + 1) → ℝ)
    {s : ℝ} (hsa : -a < s) (hsb : -a - b < s) :
    let R : ℝ[X] := C ((n₂ - 1)! : ℝ) *
      ∑ j : Fin (l + 1), C (c j) * (ascPochhammer ℝ j.val).comp (X + C a)
    realMellin (fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) s =
      Real.Gamma (s + a) / (ascPochhammer ℝ n₂).eval (s + a + b) * R.eval s := by
  intro R
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))),
      IntegrableOn (fun x : ℝ ↦ c j * (rmtWeight a b n₂ j.val x * x ^ (s - 1))) (Ioi 0) :=
    fun j _ ↦ (integrableOn_rmtWeight_mul_rpow a b n₂ j.val
      (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hsb).const_mul _
  have hsum_eq : ∫ x in Ioi (0 : ℝ),
      (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ (s - 1) =
      ∫ x in Ioi (0 : ℝ), ∑ j : Fin (l + 1), c j * (rmtWeight a b n₂ j.val x * x ^ (s - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [realMellin_def, hsum_eq, integral_finsetSum _ hterm]
  have hG : ∀ j : Fin (l + 1),
      ∫ x in Ioi (0 : ℝ), c j * (rmtWeight a b n₂ j.val x * x ^ (s - 1)) =
        c j * (Real.Gamma (s + a) / (ascPochhammer ℝ n₂).eval (s + a + b) *
          (((n₂ - 1)! : ℝ) * (ascPochhammer ℝ j.val).eval (s + a))) := fun j ↦ by
    rw [integral_const_mul, ← realMellin_def, realMellin_rmtWeight a b hn₂ j.val
      (max_lt (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hsb),
      gamma_add_nat_eq_poch (by linarith) j.val]
    ring
  simp_rw [hG]
  simp only [R, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma realMellin_rmtBiorthQ_eq {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ l : ℕ} (hn₂ : 1 ≤ n₂) {Q : ℝ → ℝ} (hQ : IsRMTBiorthQ a b n₂ l Q) :
    ∃ k₀ : ℝ, k₀ ≠ 0 ∧ ∀ {s : ℝ}, max (-a) (-a - b) < s →
      realMellin Q s = k₀ * (Real.Gamma (s + a) / (ascPochhammer ℝ n₂).eval (s + a + b) *
        (ascPochhammer ℝ l).eval (1 - s)) := by
  obtain ⟨⟨c, rfl⟩, horth⟩ := hQ
  set R : ℝ[X] := C ((n₂ - 1)! : ℝ) *
    ∑ j : Fin (l + 1), C (c j) * (ascPochhammer ℝ j.val).comp (X + C a)
  have hM : ∀ {s : ℝ}, max (-a) (-a - b) < s →
      realMellin (fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) s =
        Real.Gamma (s + a) / (ascPochhammer ℝ n₂).eval (s + a + b) * R.eval s :=
    fun hs ↦ realMellin_rmtSpan hn₂ c ((le_max_left _ _).trans_lt hs)
      ((le_max_right _ _).trans_lt hs)
  have hroots : ∀ r ∈ Finset.range l, R.eval (1 + (r : ℝ)) = 0 := by
    intro r hr
    have hr_lt : r < l := Finset.mem_range.mp hr
    have hs : max (-a) (-a - b) < 1 + (r : ℝ) :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hrm : realMellin (fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x)
        (1 + (r : ℝ)) = 0 := by
      rw [realMellin_def, show 1 + (r : ℝ) - 1 = (r : ℝ) by ring]
      have hcon : ∫ x in Ioi (0 : ℝ),
          (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ (r : ℝ) =
          ∫ x in Ioi (0 : ℝ),
            (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ r :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]
      rw [hcon, horth r hr_lt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_lt.ne)]
    rw [hM hs] at hrm
    have hfac : Real.Gamma (1 + (r : ℝ) + a) /
        (ascPochhammer ℝ n₂).eval (1 + (r : ℝ) + a + b) ≠ 0 :=
      div_ne_zero (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
        (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) n₂).ne'
    exact (mul_eq_zero.mp hrm).resolve_left hfac
  obtain ⟨W, hW⟩ := prod_linear_dvd_of_eval_zero (Finset.range l) (fun r : ℕ ↦ 1 + (r : ℝ))
    (fun i _ j _ h ↦ Nat.cast_injective (R := ℝ) (by dsimp only at h; linarith)) R hroots
  have hR_deg : R.degree ≤ (l : WithBot ℕ) := by
    refine (degree_C_mul_le' _ _).trans ((Polynomial.degree_sum_le _ _).trans ?_)
    refine Finset.sup_le fun j _ ↦ (degree_C_mul_le' _ _).trans ?_
    have hne : (ascPochhammer ℝ j.val).comp (X + C a) ≠ 0 :=
      ((monic_ascPochhammer ℝ j.val).comp (monic_X_add_C a)
        (by rw [natDegree_X_add_C]; norm_num)).ne_zero
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_comp, ascPochhammer_natDegree,
      natDegree_X_add_C, mul_one]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  have hW_deg : W.degree ≤ 0 := by
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hprod_deg : (∏ r ∈ Finset.range l, (X - C (1 + (r : ℝ)))).degree = (l : WithBot ℕ) := by
        rw [Polynomial.degree_prod, Finset.sum_congr rfl fun r _ ↦ Polynomial.degree_X_sub_C _]
        simp
      rw [hW, Polynomial.degree_mul, hprod_deg, Polynomial.degree_eq_natDegree hW0, ← Nat.cast_add]
        at hR_deg
      have hle : l + W.natDegree ≤ l := Nat.cast_le.mp hR_deg
      rw [Polynomial.degree_eq_natDegree hW0]
      exact_mod_cast (show W.natDegree ≤ 0 by omega)
  have hWC : W = C (W.coeff 0) := Polynomial.eq_C_of_degree_le_zero hW_deg
  have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set k₀ : ℝ := (-1 : ℝ) ^ l * W.coeff 0
  have hR_eq : R = C k₀ * (ascPochhammer ℝ l).comp (C 1 - X) := by
    rw [hW, ascPochhammer_comp_sub_X 1 l, ← mul_assoc, ← map_mul,
      show k₀ * (-1 : ℝ) ^ l = W.coeff 0 by linear_combination W.coeff 0 * hsign, mul_comm]
    conv_lhs => rw [hWC]
  have hk₀ : k₀ ≠ 0 := by
    intro hk0
    have hR0 : R = 0 := by rw [hR_eq, hk0, map_zero, zero_mul]
    have hs : max (-a) (-a - b) < 1 + (l : ℝ) :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    have h1 := hM hs
    rw [hR0, eval_zero, mul_zero, realMellin_def, show 1 + (l : ℝ) - 1 = (l : ℝ) by ring] at h1
    have hcon : ∫ x in Ioi (0 : ℝ),
        (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ (l : ℝ) =
        ∫ x in Ioi (0 : ℝ),
          (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ l :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]
    rw [hcon, horth l le_rfl, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at h1
    norm_num at h1
  refine ⟨k₀, hk₀, fun {s} hs ↦ ?_⟩
  rw [hM hs, hR_eq, eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X]
  ring

/-- Existence of a biorthogonal function `Q_l` satisfying `IsRMTBiorthQ a b n₂ l` whenever
`-1 < a`, `-1 < a + b`, and `1 ≤ n₂`. -/
theorem exists_isRMTBiorthQ {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) (l : ℕ) : ∃ Q : ℝ → ℝ, IsRMTBiorthQ a b n₂ l Q := by
  set den : ℝ := Real.Gamma ((l : ℝ) + 1 + a) * (ascPochhammer ℝ l).eval (-(l : ℝ))
  have hden : den ≠ 0 := mul_ne_zero
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    (by rw [ascPochhammer_eval_neg_self]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr l.factorial_ne_zero))
  set k₀ : ℝ := (ascPochhammer ℝ n₂).eval ((l : ℝ) + 1 + a + b) / den
  set U : ℝ[X] := C (k₀ * (((n₂ - 1)! : ℝ)⁻¹)) * (ascPochhammer ℝ l).comp (C 1 - X)
  have hU_deg : U.degree < ((l + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_C_mul_le' _ _).trans_lt ?_
    have hcomp : ((ascPochhammer ℝ l).comp (C 1 - X)).degree = (l : WithBot ℕ) := by
      rw [ascPochhammer_comp_sub_X,
        Polynomial.degree_C_mul (pow_ne_zero _ (by norm_num)), Polynomial.degree_prod,
        Finset.sum_congr rfl fun r _ ↦ Polynomial.degree_X_sub_C _]
      simp
    rw [hcomp]; exact Nat.cast_lt.mpr (Nat.lt_succ_self l)
  obtain ⟨d, hd⟩ := exists_expand_ascPochhammer_add a (l + 1) U hU_deg
  set c : Fin (l + 1) → ℝ := fun j ↦ d j.val
  refine ⟨fun x ↦ ∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x, ⟨c, rfl⟩, fun r hr ↦ ?_⟩
  have hR_eq : C ((n₂ - 1)! : ℝ) *
      (∑ j : Fin (l + 1), C (c j) * (ascPochhammer ℝ j.val).comp (X + C a)) =
      C k₀ * (ascPochhammer ℝ l).comp (C 1 - X) := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ C (d j) * (ascPochhammer ℝ j).comp (X + C a)),
      hd]
    dsimp only [U]
    rw [← mul_assoc, ← map_mul, mul_comm k₀ _,
      mul_inv_cancel_left₀
        (Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero : ((n₂ - 1)! : ℝ) ≠ 0)]
  have hs : max (-a) (-a - b) < (r : ℝ) + 1 :=
    max_lt (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hM := realMellin_rmtSpan hn₂ c ((le_max_left _ _).trans_lt hs)
    ((le_max_right _ _).trans_lt hs)
  rw [hR_eq, realMellin_def, show (r : ℝ) + 1 - 1 = (r : ℝ) by ring] at hM
  have hcon : ∫ x in Ioi (0 : ℝ),
      (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ r =
      ∫ x in Ioi (0 : ℝ),
        (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) * x ^ (r : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]
  rw [hcon, hM, eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X,
    show (1 : ℝ) - ((r : ℝ) + 1) = -(r : ℝ) by ring]
  split_ifs with hrl
  · subst hrl
    have hGp : Real.Gamma ((r : ℝ) + 1 + a) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
    have hP1 : (ascPochhammer ℝ n₂).eval ((r : ℝ) + 1 + a + b) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) n₂).ne'
    have hP2 : (ascPochhammer ℝ r).eval (-(r : ℝ)) ≠ 0 := by
      rw [ascPochhammer_eval_neg_self]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
    dsimp only [k₀, den]
    field_simp [hGp, hP1, hP2]
  · rw [ascPochhammer_eval_neg_natCast_of_lt (lt_of_le_of_ne hr hrl), mul_zero, mul_zero]

/-- Pointwise uniqueness on `(0, ∞)` of `IsRMTBiorthQ a b n₂ l` functions. -/
theorem eqOn_Ioi_of_isRMTBiorthQ {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b) {n₂ l : ℕ}
    (hn₂ : 1 ≤ n₂) {Q₁ Q₂ : ℝ → ℝ} (hQ₁ : IsRMTBiorthQ a b n₂ l Q₁)
    (hQ₂ : IsRMTBiorthQ a b n₂ l Q₂) : EqOn Q₁ Q₂ (Ioi 0) := by
  obtain ⟨k₁, -, hk₁⟩ := realMellin_rmtBiorthQ_eq ha hab hn₂ hQ₁
  obtain ⟨k₂, -, hk₂⟩ := realMellin_rmtBiorthQ_eq ha hab hn₂ hQ₂
  have hsl : max (-a) (-a - b) < (l : ℝ) + 1 :=
    max_lt (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hm_eq : ∀ {Q : ℝ → ℝ}, IsRMTBiorthQ a b n₂ l Q → realMellin Q ((l : ℝ) + 1) = 1 := by
    intro Q hQ
    rw [realMellin_def, show (l : ℝ) + 1 - 1 = (l : ℝ) by ring]
    have hcon : ∫ x in Ioi (0 : ℝ), Q x * x ^ (l : ℝ) = ∫ x in Ioi (0 : ℝ), Q x * x ^ l :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]
    rw [hcon, hQ.2 l le_rfl, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hfac : Real.Gamma ((l : ℝ) + 1 + a) /
      (ascPochhammer ℝ n₂).eval ((l : ℝ) + 1 + a + b) *
      (ascPochhammer ℝ l).eval (1 - ((l : ℝ) + 1)) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) n₂).ne') ?_
    rw [show 1 - ((l : ℝ) + 1) = -(l : ℝ) by ring, ascPochhammer_eval_neg_self]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
  have hk12 : k₁ = k₂ := by
    have h1 := hk₁ hsl; have h2 := hk₂ hsl
    rw [hm_eq hQ₁] at h1; rw [hm_eq hQ₂] at h2
    exact mul_right_cancel₀ hfac (h1.symm.trans h2)
  obtain ⟨c₁, rfl⟩ := hQ₁.1; obtain ⟨c₂, rfl⟩ := hQ₂.1
  exact eqOn_Ioi_of_realMellin_eq (rmtSpan_continuousOn a b n₂ l c₁)
    (rmtSpan_continuousOn a b n₂ l c₂)
    (fun s hs ↦ rmtSpan_integrableOn_mul_rpow c₁ ((le_max_left _ _).trans_lt hs)
      ((le_max_right _ _).trans_lt hs))
    (fun s hs ↦ rmtSpan_integrableOn_mul_rpow c₂ ((le_max_left _ _).trans_lt hs)
      ((le_max_right _ _).trans_lt hs))
    fun s hs ↦ by rw [hk₁ hs, hk₂ hs, hk12]

/-- Identification of `Q_l` with the normalized type I function: when `-1 < a`, `-1 < a + b`,
`1 ≤ n₂`, and `2 * n₂ - 2 ≤ l`, any `Q` satisfying `IsRMTBiorthQ a b n₂ l Q` agrees on `(0, ∞)`
with `c * (x ^ a * typeIFun b A B x)` for a nonzero constant `c`, where `(A, B)` is the
normalized type I MOP pair of multi-index `(l + 1 - n₂, n₂)` (note `l + 1 - n₂` is the
`ℕ`-safe form of `l - n₂ + 1`). -/
theorem rmtBiorthQ_eq_const_mul_rpow_typeIFun {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ l : ℕ} (hn₂ : 1 ≤ n₂) (hl : 2 * n₂ - 2 ≤ l) {Q : ℝ → ℝ}
    (hQ : IsRMTBiorthQ a b n₂ l Q) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP a b (l + 1 - n₂) n₂ A B) :
    ∃ c : ℝ, c ≠ 0 ∧ EqOn Q (fun x ↦ c * (x ^ a * typeIFun b A B x)) (Ioi 0) := by
  have hmn : n₂ ≤ (l + 1 - n₂) + 1 := by omega
  have hnm : 1 ≤ (l + 1 - n₂) + n₂ := by omega
  have hidx : (l + 1 - n₂) + n₂ - 1 = l := by omega
  obtain ⟨k₀, hk₀, hMQ⟩ := realMellin_rmtBiorthQ_eq ha hab hn₂ hQ
  have hFne : typeINormConst a b (l + 1 - n₂) n₂ ≠ 0 :=
    typeINormConst_ne_zero ha hab (l + 1 - n₂) n₂
  set c : ℝ := k₀ / typeINormConst a b (l + 1 - n₂) n₂
  refine ⟨c, div_ne_zero hk₀ hFne, ?_⟩
  obtain ⟨cQ, rfl⟩ := hQ.1
  have hcontR : ContinuousOn (fun x : ℝ ↦ c * (x ^ a * typeIFun b A B x)) (Ioi 0) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne').mul
      (continuousOn_typeIFun b A B))
  refine eqOn_Ioi_of_realMellin_eq (rmtSpan_continuousOn a b n₂ l cQ) hcontR
    (fun s hs ↦ rmtSpan_integrableOn_mul_rpow cQ ((le_max_left _ _).trans_lt hs)
      ((le_max_right _ _).trans_lt hs))
    (fun s hs ↦ IntegrableOn.congr_fun ((integrableOn_typeIFun_mul_rpow b A B (s := s + a)
      (max_lt (by linarith [(le_max_left _ _).trans_lt hs])
        (by linarith [(le_max_right _ _).trans_lt hs]))).const_mul c)
      (fun x (hx : 0 < x) ↦ by
        rw [show s + a - 1 = a + (s - 1) by ring, Real.rpow_add hx]; ring)
      measurableSet_Ioi)
    (fun s hs ↦ ?_)
  have hsa : max 0 (-b) < s + a := max_lt (by linarith [(le_max_left _ _).trans_lt hs])
    (by linarith [(le_max_right _ _).trans_lt hs])
  rw [hMQ hs, realMellin_const_mul, realMellin_mul_pow,
    realMellin_typeIFun_of_isNormalizedTypeIMOP ha hab hmn hnm hAB hsa,
    typeIMellin_def, hidx, show a + 1 - (s + a) = 1 - s by ring]
  dsimp only [c]; field_simp [hFne]

/-- Direct identification of `Q_l` with the type I convolution integral `\eqref{F}` (`typeIConvFun`)
without requiring `b ∉ ℤ_{≤ -1}`. -/
theorem rmtBiorthQ_eq_const_mul_rpow_typeIConvFun {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ l : ℕ} (hn₂ : 1 ≤ n₂) (hl : 2 * n₂ - 2 ≤ l) {Q : ℝ → ℝ}
    (hQ : IsRMTBiorthQ a b n₂ l Q) :
    ∃ c : ℝ, c ≠ 0 ∧
      EqOn Q (fun x ↦ c * (x ^ a * typeIConvFun a b (l + 1 - n₂) n₂ x)) (Ioi 0) := by
  have hidx : (l + 1 - n₂) + n₂ - 1 = l := by omega
  obtain ⟨k₀, hk₀, hMQ⟩ := realMellin_rmtBiorthQ_eq ha hab hn₂ hQ
  set c : ℝ := k₀ * (l ! : ℝ) / ((n₂ - 1)! : ℝ)
  refine ⟨c, div_ne_zero (mul_ne_zero hk₀ (Nat.cast_ne_zero.mpr l.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero), ?_⟩
  obtain ⟨cQ, rfl⟩ := hQ.1
  have hcontR : ContinuousOn
      (fun x : ℝ ↦ c * (x ^ a * typeIConvFun a b (l + 1 - n₂) n₂ x)) (Ioi 0) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne').mul
      (continuousOn_typeIConvFun a b (l + 1 - n₂) n₂))
  refine eqOn_Ioi_of_realMellin_eq (rmtSpan_continuousOn a b n₂ l cQ) hcontR
    (fun s hs ↦ rmtSpan_integrableOn_mul_rpow cQ ((le_max_left _ _).trans_lt hs)
      ((le_max_right _ _).trans_lt hs))
    (fun s hs ↦ IntegrableOn.congr_fun ((integrableOn_typeIConvFun_mul_rpow a b (l + 1 - n₂) hn₂
      (s := s + a) (max_lt (by linarith [(le_max_left _ _).trans_lt hs])
        (by linarith [(le_max_right _ _).trans_lt hs]))).const_mul c)
      (fun x (hx : 0 < x) ↦ by
        rw [show s + a - 1 = a + (s - 1) by ring, Real.rpow_add hx]; ring)
      measurableSet_Ioi)
    (fun s hs ↦ ?_)
  have hsa : max 0 (-b) < s + a := max_lt (by linarith [(le_max_left _ _).trans_lt hs])
    (by linarith [(le_max_right _ _).trans_lt hs])
  rw [hMQ hs, realMellin_const_mul, realMellin_mul_pow,
    realMellin_typeIConvFun a b (l + 1 - n₂) hn₂ hsa, typeIMellin_def, hidx,
    show a + 1 - (s + a) = 1 - s by ring]
  have hnf1 : ((n₂ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero
  have hnf2 : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  dsimp only [c]; field_simp [hnf1, hnf2]

private lemma functional_zero_of_pochhammer (a : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (N : ℕ)
    (hpoch : ∀ j < N, L ((ascPochhammer ℝ j).comp (X + C (a + 1))) = 0) :
    ∀ f : ℝ[X], f.degree < (N : WithBot ℕ) → L f = 0 := by
  intro f
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    intro hflt
    rcases eq_or_ne f 0 with rfl | hfne
    · simp
    · have hdl : d < N := WithBot.coe_lt_coe.mp (by rwa [degree_eq_natDegree hfne, hd] at hflt)
      let P : ℝ[X] := (ascPochhammer ℝ d).comp (X + C (a + 1))
      have hP_mon : P.Monic := (monic_ascPochhammer ℝ d).comp (monic_X_add_C (a + 1))
        (by rw [natDegree_X_add_C]; norm_num)
      have hP_deg : P.natDegree = d := by
        rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
      let R : ℝ[X] := f - C f.leadingCoeff * P
      have hR_zero : L R = 0 := by
        rcases eq_or_ne R 0 with hR0 | hRne
        · simp [hR0]
        · have hR_le : R.natDegree ≤ d :=
            (natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans hP_deg.le)).mpr hd.le
          have hR_lt : R.natDegree < d := by
            refine lt_of_le_of_ne hR_le fun hRd ↦ ?_
            have hRc : R.coeff d = 0 := by
              simp only [R, coeff_sub, coeff_C_mul]
              rw [← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff, mul_one, hP_deg, ← hd,
                ← leadingCoeff, sub_self]
            exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRd]; exact hRc)
          refine ih R.natDegree hR_lt R rfl ?_
          rw [degree_eq_natDegree hRne]; exact WithBot.coe_lt_coe.mpr (hR_lt.trans hdl)
      have hrew : f = R + f.leadingCoeff • P := by simp only [R, C_mul']; ring
      rw [hrew, map_add, map_smul, smul_eq_mul, hR_zero, hpoch d hdl, mul_zero, add_zero]

private lemma functional_zero_on_mul_of_pochhammer (a : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (W : ℝ[X]) (N : ℕ)
    (hpoch : ∀ j < N, L (((ascPochhammer ℝ j).comp (X + C (a + 1))) * W) = 0) :
    ∀ Q : ℝ[X], Q.degree < (N : WithBot ℕ) → L (Q * W) = 0 := by
  let L' : ℝ[X] →ₗ[ℝ] ℝ := L.comp (LinearMap.mulRight ℝ W)
  exact functional_zero_of_pochhammer a L' N hpoch

private lemma lagrange_decomp_range (x : ℕ → ℝ) (hx : Function.Injective x) (m : ℕ) (R : ℝ[X])
    (hR : R.degree < (m : WithBot ℕ)) :
    R = ∑ k ∈ range m, C (R.eval (x k) /
      (∏ j ∈ (range m).erase k, (x k - x j))) * ∏ j ∈ (range m).erase k, (X - C (x j)) := by
  let B : ℕ → ℝ[X] := fun k ↦ ∏ j ∈ (range m).erase k, (X - C (x j))
  let L : ℝ[X] := ∑ k ∈ range m, C (R.eval (x k) / (B k).eval (x k)) * B k
  have hB_eval : ∀ k, (B k).eval (x k) = ∏ j ∈ (range m).erase k, (x k - x j) := fun k ↦ by
    simp [B, eval_prod]
  suffices h : R = L from h.trans (sum_congr rfl fun k _ ↦ by rw [hB_eval k])
  have hB_mon : ∀ k ∈ range m, (B k).Monic := fun k _ ↦
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hB_deg : ∀ k ∈ range m, (B k).natDegree = m - 1 := fun k hk ↦ by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]
    simp [Finset.card_erase_of_mem hk]
  have hL_deg : L.degree < (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_)
    refine lt_of_le_of_lt ((degree_mul_le _ _).trans
      ((add_le_add_left (degree_C_le (a := _)) _).trans_eq (zero_add _))) ?_
    rw [degree_eq_natDegree (hB_mon k hk).ne_zero, hB_deg k hk]
    have hk_pos : 0 < m := Nat.pos_of_ne_zero (by have := Finset.mem_range.mp hk; omega)
    exact Nat.cast_lt.mpr (Nat.sub_lt hk_pos one_pos)
  by_contra hne
  have hsub : R - L ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_sub : (R - L).natDegree < m := by
    have hlt : ((R - L).natDegree : WithBot ℕ) < (m : WithBot ℕ) := by
      rw [← degree_eq_natDegree hsub]
      exact lt_of_le_of_lt (degree_sub_le R L) (max_lt hR hL_deg)
    exact_mod_cast hlt
  have hroots : (range m).image x ⊆ (R - L).roots.toFinset := by
    intro y hy; obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    simp only [L, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single k]
    · exact (div_mul_cancel₀ _ (by
        rw [hB_eval k]; exact prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (fun heq ↦ (mem_erase.mp hj).1 (hx heq.symm)))).symm
    · intro l _ hlk
      have hBk : (B l).eval (x k) = 0 := by
        simp only [B, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨hlk.symm, hk⟩) (sub_self _)
      rw [hBk, mul_zero]
    · intro hnot; exact absurd hk hnot
  have h1 := Finset.card_le_card hroots
  rw [Finset.card_image_of_injective _ hx, card_range] at h1
  have h2 := h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

private lemma integral_poly_exp_neg_rpow_poch {a : ℝ} (ha : -1 < a) {N : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ N) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + a) =
      ∑ r ∈ range (N + 1), P.coeff r * Real.Gamma ((r : ℝ) + a + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + a + 1) := by
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ m := Nat.cast_nonneg
  have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + a) =
      ∫ x in Ioi (0 : ℝ), ∑ r ∈ range (N + 1),
        P.coeff r * (x ^ (((r : ℝ) + k + a + 1) - 1) * Real.exp (-x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) x, sum_mul, sum_mul]
    exact sum_congr rfl fun r _ ↦ by
      simp only [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]; ring
  rw [hcongr, integral_finsetSum _ fun r _ ↦
    (integrableOn_rpow_mul_exp_neg (by linarith [hnn r, hnn k])).const_mul _]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_exp_neg (by linarith [hnn r, hnn k]),
    show (r : ℝ) + k + a + 1 = (r : ℝ) + a + 1 + (k : ℝ) by ring,
    gamma_add_nat_eq_poch (by linarith [hnn r]) k]; ring

private lemma integral_poly_expIntegral_rpow_poch {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {N : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ N) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (b + 1) x * x ^ ((k : ℝ) + a) =
      ∑ r ∈ range (N + 1), P.coeff r * Real.Gamma ((r : ℝ) + a + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + a + 1) / ((r : ℝ) + k + a + b + 1) := by
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ m := Nat.cast_nonneg
  have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (b + 1) x * x ^ ((k : ℝ) + a) =
      ∫ x in Ioi (0 : ℝ), ∑ r ∈ range (N + 1),
        P.coeff r * (x ^ (((r : ℝ) + k + a + 1) - 1) * expIntegral (b + 1) x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) x, sum_mul, sum_mul]
    exact sum_congr rfl fun r _ ↦ by
      simp only [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]; ring
  rw [hcongr, integral_finsetSum _ fun r _ ↦
    (integrableOn_rpow_mul_expIntegral (ν := b) (by linarith [hnn r, hnn k])
      (by linarith [hnn r, hnn k])).const_mul _]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul,
    integral_rpow_mul_expIntegral (by linarith [hnn r, hnn k]) (by linarith [hnn r, hnn k]),
    show (r : ℝ) + k + a + 1 = (r : ℝ) + a + 1 + (k : ℝ) by ring,
    gamma_add_nat_eq_poch (by linarith [hnn r]) k,
    show (r : ℝ) + a + 1 + (k : ℝ) + b = (r : ℝ) + k + a + b + 1 by ring]; ring

private lemma integral_poly_rmtWeight_poch {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ N : ℕ} (hn₂ : 1 ≤ n₂) {P : ℝ[X]} (hP : P.natDegree ≤ N) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * rmtWeight a b n₂ j x =
      ((n₂ - 1)! : ℝ) * ∑ d ∈ range (N + 1),
        P.coeff d * Real.Gamma ((d : ℝ) + a + 1) /
          (ascPochhammer ℝ n₂).eval ((d : ℝ) + a + b + 1) *
          (ascPochhammer ℝ j).eval ((d : ℝ) + a + 1) := by
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ m := Nat.cast_nonneg
  have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * rmtWeight a b n₂ j x =
      ∫ x in Ioi (0 : ℝ), ∑ d ∈ range (N + 1),
        P.coeff d * (rmtWeight a b n₂ j x * x ^ (((d : ℝ) + 1) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) x, sum_mul]
    exact sum_congr rfl fun d _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast]; ring
  have hint : ∀ d ∈ range (N + 1), IntegrableOn
      (fun x : ℝ ↦ P.coeff d * (rmtWeight a b n₂ j x * x ^ (((d : ℝ) + 1) - 1))) (Ioi 0) :=
    fun d _ ↦ (integrableOn_rmtWeight_mul_rpow a b n₂ j (s := (d : ℝ) + 1)
      (by linarith [hnn d, hnn j]) (by linarith [hnn d])).const_mul _
  rw [hcongr, integral_finsetSum _ hint, mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, ← realMellin_def,
    realMellin_rmtWeight a b hn₂ j (max_lt (by linarith [hnn d, hnn j]) (by linarith [hnn d])),
    show (d : ℝ) + 1 + a + (j : ℝ) = (d : ℝ) + a + 1 + (j : ℝ) by ring,
    gamma_add_nat_eq_poch (by linarith [hnn d]) j,
    show (d : ℝ) + 1 + a + b = (d : ℝ) + a + b + 1 by ring]; ring

private lemma functional_zero_of_typeII_orth (a b : ℝ)
    (hb : ∀ r : ℕ, b ≠ -((r + 1 : ℕ) : ℝ)) (n₁ n₂ : ℕ) (hmn : n₂ ≤ n₁ + 1)
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (h1 : ∀ r < n₁, L (((ascPochhammer ℝ r).comp (X + C (a + 1))) *
      ((ascPochhammer ℝ n₂).comp (X + C (a + b + 1)))) = 0)
    (h2 : ∀ r ∈ range n₂, L (((ascPochhammer ℝ r).comp (X + C (a + 1))) *
      ∏ j ∈ (range n₂).erase r, (X - C (-(a + b + 1 + (j : ℝ))))) = 0) :
    ∀ f : ℝ[X], f.degree < ((n₁ + n₂ : ℕ) : WithBot ℕ) → L f = 0 := by
  let x : ℕ → ℝ := fun j ↦ -(a + b + 1 + (j : ℝ))
  have hx_inj : Function.Injective x := fun i j h ↦ by
    dsimp [x] at h; exact Nat.cast_injective (by linarith : (i : ℝ) = j)
  let W : ℝ[X] := ∏ j ∈ range n₂, (X - C (x j))
  have hW_eq : W = (ascPochhammer ℝ n₂).comp (X + C (a + b + 1)) :=
    (ascPochhammer_comp_add_C (a + b + 1) n₂).symm
  have hW_mon : W.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hW_deg : W.natDegree = n₂ := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]; simp
  have hL_mul_W : ∀ R : ℝ[X], R.degree < (n₁ : WithBot ℕ) → L (R * W) = 0 :=
    functional_zero_on_mul_of_pochhammer a L W n₁ fun r hr ↦ by simpa only [← hW_eq] using h1 r hr
  have hL_Wk : ∀ k ∈ range n₂, L (∏ j ∈ (range n₂).erase k, (X - C (x j))) = 0 := by
    intro k hk
    let Wk : ℝ[X] := ∏ j ∈ (range n₂).erase k, (X - C (x j))
    let Pk : ℝ[X] := (ascPochhammer ℝ k).comp (X + C (a + 1))
    have hW_split : (X - C (x k)) * Wk = W := mul_prod_erase (range n₂) (fun j ↦ X - C (x j)) hk
    have hL_PkWk : L (Pk * Wk) = 0 := h2 k hk
    let Hk : ℝ[X] := Pk /ₘ (X - C (x k))
    have hdiv : Pk = (X - C (x k)) * Hk + C (Pk.eval (x k)) := by
      have h := modByMonic_add_div Pk (X - C (x k))
      rw [modByMonic_X_sub_C_eq_C_eval] at h; linear_combination -h
    have hHk_lt : Hk.degree < (n₁ : WithBot ℕ) := by
      rcases eq_or_ne Hk 0 with h0 | hne
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n₁
      · have hPk_deg : Pk.natDegree = k := by
          rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
        have hsub_eq : (X - C (x k)) * Hk = Pk - C (Pk.eval (x k)) := by linear_combination -hdiv
        have hdeg_le : 1 + Hk.natDegree ≤ k := by
          have hle := (natDegree_sub_le Pk (C (Pk.eval (x k)))).trans
            (max_le hPk_deg.le ((natDegree_C _).le.trans (Nat.zero_le k)))
          rwa [← hsub_eq, natDegree_mul (monic_X_sub_C (x k)).ne_zero hne, natDegree_X_sub_C] at hle
        rw [degree_eq_natDegree hne]
        have hk_lt : k < n₂ := Finset.mem_range.mp hk
        exact Nat.cast_lt.mpr (by omega)
    have hprod_eq : Pk * Wk = Hk * W + Pk.eval (x k) • Wk := by
      nth_rw 1 [hdiv]; rw [add_mul, mul_assoc, ← hW_split, C_mul']; ring_nf
    rw [hprod_eq, map_add, map_smul, smul_eq_mul, hL_mul_W Hk hHk_lt, zero_add] at hL_PkWk
    have hPk_ne : Pk.eval (x k) ≠ 0 := by
      rw [show Pk.eval (x k) = (ascPochhammer ℝ k).eval (-(b + (k : ℝ))) by
        simp only [Pk, x, eval_comp, eval_add, eval_X, eval_C]; congr 1; ring,
        ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hj, heq⟩
      exact hb (k - j - 1) (by
        have hsub : ((k - j - 1 + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hj.le]
        linarith)
    exact (mul_eq_zero.mp hL_PkWk).resolve_left hPk_ne
  intro f hf
  let Qdiv : ℝ[X] := f /ₘ W
  let Rrem : ℝ[X] := f %ₘ W
  have hdecomp : f = Qdiv * W + Rrem := by
    have h := modByMonic_add_div f W; linear_combination -h
  have hR_lt : Rrem.degree < (n₂ : WithBot ℕ) := by
    rcases eq_or_ne n₂ 0 with rfl | hn₂0
    · simp [Rrem, W]
    · have h1 := degree_modByMonic_lt f hW_mon
      rwa [degree_eq_natDegree hW_mon.ne_zero, hW_deg] at h1
  have hQ_lt : Qdiv.degree < (n₁ : WithBot ℕ) := by
    rcases eq_or_ne Qdiv 0 with hQ0 | hQne
    · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe n₁
    · have hQW_deg : (Qdiv * W).degree = ((Qdiv.natDegree + n₂ : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hQne hW_mon.ne_zero),
          natDegree_mul hQne hW_mon.ne_zero, hW_deg]
      have hR_lt' : Rrem.degree < (Qdiv * W).degree := by
        rw [hQW_deg]; exact hR_lt.trans_le (WithBot.coe_le_coe.mpr (Nat.le_add_left n₂ _))
      rw [hdecomp, degree_add_eq_left_of_degree_lt hR_lt', hQW_deg] at hf
      rw [degree_eq_natDegree hQne]
      have hlt_nat : Qdiv.natDegree + n₂ < n₁ + n₂ := by exact_mod_cast hf
      exact Nat.cast_lt.mpr (by omega)
  have hLR : L Rrem = 0 := by
    conv_lhs => rw [lagrange_decomp_range x hx_inj n₂ Rrem hR_lt]
    rw [map_sum]; refine sum_eq_zero fun k hk ↦ ?_
    rw [C_mul', map_smul, smul_eq_mul, hL_Wk k hk, mul_zero]
  rw [hdecomp, map_add, hL_mul_W Qdiv hQ_lt, hLR, add_zero]

/-- Characterization of the biorthogonal polynomials `P_k` (Section 3.5, Proposition): when
`-1 < a`, `-1 < a + b`, `b ∉ ℤ_{≤ -1}`, `1 ≤ n₂`, and `2 * n₂ - 1 ≤ k`, a monic polynomial `P`
of degree `k` satisfies `IsRMTBiorthP a b n₂ k P` if and only if it satisfies
`IsTypeIIMOP a b (k - n₂) n₂ P`. -/
theorem isTypeIIMOP_iff_isRMTBiorthP {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (hb : ∀ r : ℕ, b ≠ -((r + 1 : ℕ) : ℝ)) {n₂ k : ℕ} (hn₂ : 1 ≤ n₂) (hk : 2 * n₂ - 1 ≤ k)
    {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = k) :
    IsRMTBiorthP a b n₂ k P ↔ IsTypeIIMOP a b (k - n₂) n₂ P := by
  have hk_ge : n₂ ≤ k := by omega
  have hmn : n₂ ≤ (k - n₂) + 1 := by omega
  have hkn : (k - n₂) + n₂ = k := Nat.sub_add_cancel hk_ge
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ d ∈ range (k + 1),
        P.coeff d * Real.Gamma ((d : ℝ) + a + 1) /
          (ascPochhammer ℝ n₂).eval ((d : ℝ) + a + b + 1) * f.eval (d : ℝ)
      map_add' := fun f g ↦ by simp only [eval_add, mul_add, sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  have hL_w : ∀ j : ℕ, ∫ x in Ioi (0 : ℝ), P.eval x * rmtWeight a b n₂ j x =
      ((n₂ - 1)! : ℝ) * L ((ascPochhammer ℝ j).comp (X + C (a + 1))) := fun j ↦ by
    rw [integral_poly_rmtWeight_poch ha hab hn₂ hdeg.le j]
    congr 1; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    exact sum_congr rfl fun d _ ↦ by simp [eval_comp, add_assoc]
  have hL_1 : ∀ r : ℕ, ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((r : ℝ) + a) =
      L (((ascPochhammer ℝ r).comp (X + C (a + 1))) *
        ((ascPochhammer ℝ n₂).comp (X + C (a + b + 1)))) := fun r ↦ by
    rw [integral_poly_exp_neg_rpow_poch ha hdeg.le r]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    refine sum_congr rfl fun d _ ↦ ?_
    have hden : (ascPochhammer ℝ n₂).eval ((d : ℝ) + a + b + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) n₂).ne'
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C]
    rw [show (d : ℝ) + (a + b + 1) = (d : ℝ) + a + b + 1 by ring,
      show (d : ℝ) + (a + 1) = (d : ℝ) + a + 1 by ring]
    field_simp [hden]
  have hL_2 : ∀ r ∈ range n₂,
      ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (b + 1) x * x ^ ((r : ℝ) + a) =
      L (((ascPochhammer ℝ r).comp (X + C (a + 1))) *
        ∏ j ∈ (range n₂).erase r, (X - C (-(a + b + 1 + (j : ℝ))))) := fun r hr ↦ by
    rw [integral_poly_expIntegral_rpow_poch ha hab hdeg.le r]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    refine sum_congr rfl fun d _ ↦ ?_
    have hden1 : (d : ℝ) + r + a + b + 1 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) r]
    have hden2 : (ascPochhammer ℝ n₂).eval ((d : ℝ) + a + b + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) n₂).ne'
    have hsplit : ((ascPochhammer ℝ n₂).comp (X + C (a + b + 1))).eval (d : ℝ) =
        ((d : ℝ) - -(a + b + 1 + (r : ℝ))) *
          (∏ j ∈ (range n₂).erase r, (X - C (-(a + b + 1 + (j : ℝ))))).eval (d : ℝ) := by
      rw [ascPochhammer_comp_add_C, eval_prod, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      exact (Finset.mul_prod_erase (range n₂)
        (fun j ↦ (d : ℝ) - -(a + b + 1 + (j : ℝ))) hr).symm
    simp only [eval_comp, eval_add, eval_X, eval_C] at hsplit
    rw [show (d : ℝ) + (a + b + 1) = (d : ℝ) + a + b + 1 by ring,
      show (d : ℝ) - -(a + b + 1 + (r : ℝ)) = (d : ℝ) + r + a + b + 1 by ring] at hsplit
    rw [eval_mul, show ((ascPochhammer ℝ r).comp (X + C (a + 1))).eval (d : ℝ) =
        (ascPochhammer ℝ r).eval ((d : ℝ) + a + 1) by simp [eval_comp, add_assoc]]
    field_simp [hden1, hden2]
    linear_combination P.coeff d * Real.Gamma ((d : ℝ) + a + 1) *
      (ascPochhammer ℝ r).eval ((d : ℝ) + a + 1) * hsplit
  have hpoch_mon : ∀ (m : ℕ) (c : ℝ), ((ascPochhammer ℝ m).comp (X + C c)).Monic := fun m c ↦
    (monic_ascPochhammer ℝ m).comp (monic_X_add_C _) (by rw [natDegree_X_add_C]; norm_num)
  have hpoch_deg : ∀ (m : ℕ) (c : ℝ), ((ascPochhammer ℝ m).comp (X + C c)).natDegree = m :=
    fun m c ↦ by rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
  rw [IsTypeIIMOP_def, IsRMTBiorthP_def]
  constructor
  · rintro ⟨-, -, horth⟩
    have hL_all : ∀ f : ℝ[X], f.degree < (k : WithBot ℕ) → L f = 0 :=
      functional_zero_of_pochhammer a L k fun j hj ↦
        (mul_eq_zero.mp ((hL_w j).symm.trans (horth j hj))).resolve_left
          (Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero)
    refine ⟨by omega, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hL_1 r]; refine hL_all _ ?_
      rw [Polynomial.degree_eq_natDegree
          (mul_ne_zero (hpoch_mon r _).ne_zero (hpoch_mon n₂ _).ne_zero),
        Polynomial.natDegree_mul (hpoch_mon r _).ne_zero (hpoch_mon n₂ _).ne_zero,
        hpoch_deg, hpoch_deg]
      exact Nat.cast_lt.mpr (by omega)
    · rw [hL_2 r (Finset.mem_range.mpr hr)]; refine hL_all _ ?_
      have hWr_mon : (∏ j ∈ (range n₂).erase r, (X - C (-(a + b + 1 + (j : ℝ))))).Monic :=
        monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (hpoch_mon r _).ne_zero hWr_mon.ne_zero),
        Polynomial.natDegree_mul (hpoch_mon r _).ne_zero hWr_mon.ne_zero, hpoch_deg,
        natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range]
      exact Nat.cast_lt.mpr (by omega)
  · rintro ⟨-, horth1, horth2⟩
    have hL_all : ∀ f : ℝ[X], f.degree < (k : WithBot ℕ) → L f = 0 := by
      rw [← hkn]
      exact functional_zero_of_typeII_orth a b hb (k - n₂) n₂ hmn L
        (fun r hr ↦ by rw [← hL_1 r]; exact horth1 r hr)
        (fun r hr ↦ by rw [← hL_2 r hr]; exact horth2 r (Finset.mem_range.mp hr))
    refine ⟨hmon, hdeg, fun j hj ↦ ?_⟩
    rw [hL_w j, hL_all _ (by
      rw [Polynomial.degree_eq_natDegree (hpoch_mon j _).ne_zero, hpoch_deg]
      exact Nat.cast_lt.mpr hj), mul_zero]

/-- Identification of `P_k` with the monic type II polynomial `typeIIMonicPoly a b (k - n₂) n₂`
under `-1 < a`, `-1 < a + b`, `b ∉ ℤ_{≤ -1}`, `1 ≤ n₂`, and `2 * n₂ - 1 ≤ k`. -/
theorem rmtBiorthP_eq_typeIIMonicPoly {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (hb : ∀ r : ℕ, b ≠ -((r + 1 : ℕ) : ℝ)) {n₂ k : ℕ} (hn₂ : 1 ≤ n₂) (hk : 2 * n₂ - 1 ≤ k)
    {P : ℝ[X]} (hP : IsRMTBiorthP a b n₂ k P) :
    P = typeIIMonicPoly a b (k - n₂) n₂ :=
  eq_typeIIMonicPoly_of_isTypeIIMOP (by omega) ha hab hb
    ((isTypeIIMOP_iff_isRMTBiorthP ha hab hb hn₂ hk hP.1 hP.2.1).mp hP)
    hP.1 (hP.2.1.trans (Nat.sub_add_cancel (by omega)).symm)

/-- Existence witness for `IsRMTBiorthP`: `typeIIMonicPoly a b (k - n₂) n₂` satisfies
`IsRMTBiorthP a b n₂ k` when `-1 < a`, `-1 < a + b`, `b ∉ ℤ_{≤ -1}`, `1 ≤ n₂`, and
`2 * n₂ - 1 ≤ k`. -/
theorem isRMTBiorthP_typeIIMonicPoly {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (hb : ∀ r : ℕ, b ≠ -((r + 1 : ℕ) : ℝ)) {n₂ k : ℕ} (hn₂ : 1 ≤ n₂) (hk : 2 * n₂ - 1 ≤ k) :
    IsRMTBiorthP a b n₂ k (typeIIMonicPoly a b (k - n₂) n₂) :=
  (isTypeIIMOP_iff_isRMTBiorthP ha hab hb hn₂ hk (typeIIMonicPoly_monic hab (k - n₂) n₂)
    ((natDegree_typeIIMonicPoly hab (k - n₂) n₂).trans (Nat.sub_add_cancel (by omega)))).mpr
    (isTypeIIMOP_typeIIMonicPoly (by omega) ha hab)

private lemma integrableOn_poly_mul_rmtWeight {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (n₂ j : ℕ) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * rmtWeight a b n₂ j x) (Ioi 0) := by
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ m := Nat.cast_nonneg
  have hint : ∀ d ∈ range (P.natDegree + 1), IntegrableOn
      (fun x : ℝ ↦ P.coeff d * (rmtWeight a b n₂ j x * x ^ (((d : ℝ) + 1) - 1))) (Ioi 0) :=
    fun d _ ↦ (integrableOn_rmtWeight_mul_rpow a b n₂ j (s := (d : ℝ) + 1)
      (by linarith [hnn d, hnn j]) (by linarith [hnn d])).const_mul _
  refine IntegrableOn.congr_fun (integrable_finsetSum _ hint) (fun x _ ↦ ?_) measurableSet_Ioi
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le le_rfl) x, sum_mul]
  exact sum_congr rfl fun d _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast]; ring

/-- Integrability of `P(x) Q_l(x)` on `(0, ∞)` for any polynomial `P : ℝ[X]` and any
biorthogonal function `Q_l` satisfying `IsRMTBiorthQ a b n₂ l`. -/
theorem integrableOn_poly_mul_of_isRMTBiorthQ {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ l : ℕ} (P : ℝ[X]) {Q : ℝ → ℝ} (hQ : IsRMTBiorthQ a b n₂ l Q) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Q x) (Ioi 0) := by
  obtain ⟨⟨c, rfl⟩, -⟩ := hQ
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))),
      IntegrableOn (fun x : ℝ ↦ c j * (P.eval x * rmtWeight a b n₂ j.val x)) (Ioi 0) :=
    fun j _ ↦ (integrableOn_poly_mul_rmtWeight ha hab n₂ j.val P).const_mul _
  refine IntegrableOn.congr_fun (integrable_finsetSum _ hint) (fun x _ ↦ ?_) measurableSet_Ioi
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Integrability of `Q_l(x) x^d` on `(0, ∞)` for any `d : ℕ` and any biorthogonal function
`Q_l` satisfying `IsRMTBiorthQ a b n₂ l`. -/
theorem integrableOn_mul_of_isRMTBiorthQ_pow {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ l : ℕ} {Q : ℝ → ℝ} (hQ : IsRMTBiorthQ a b n₂ l Q) (d : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Q x * x ^ d) (Ioi 0) := by
  refine (integrableOn_poly_mul_of_isRMTBiorthQ ha hab (X ^ d) hQ).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

/-- **Biorthogonality relation (Section 3.5, line 787)**: for `-1 < a`, `-1 < a + b`,
`P` satisfying `IsRMTBiorthP a b n₂ k P`, and `Q` satisfying `IsRMTBiorthQ a b n₂ l Q`,
`\int_0^\infty P(x) Q(x) dx = \delta_{k, l}`. -/
theorem integral_mul_of_isRMTBiorthP_isRMTBiorthQ {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ k l : ℕ} {P : ℝ[X]} (hP : IsRMTBiorthP a b n₂ k P) {Q : ℝ → ℝ}
    (hQ : IsRMTBiorthQ a b n₂ l Q) :
    ∫ x in Ioi (0 : ℝ), P.eval x * Q x = if k = l then 1 else 0 := by
  rcases lt_or_ge l k with hlk | hkl
  · obtain ⟨⟨c, rfl⟩, -⟩ := hQ
    have hcongr : ∫ x in Ioi (0 : ℝ),
        P.eval x * (∑ j : Fin (l + 1), c j * rmtWeight a b n₂ j.val x) =
        ∫ x in Ioi (0 : ℝ), ∑ j : Fin (l + 1), c j * (P.eval x * rmtWeight a b n₂ j.val x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun j _ ↦
      (integrableOn_poly_mul_rmtWeight ha hab n₂ j.val P).const_mul _]
    rw [ite_eq_right_iff.mpr (by omega)]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hP.2.2 j.val (by omega), mul_zero]
  · have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * Q x =
        ∫ x in Ioi (0 : ℝ), ∑ d ∈ range (k + 1), P.coeff d * (Q x * x ^ d) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP.2.1.le) x, sum_mul]
      exact sum_congr rfl fun d _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun d _ ↦
      (integrableOn_mul_of_isRMTBiorthQ_pow ha hab hQ d).const_mul _]
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [sum_eq_single k]
      · rw [integral_const_mul, hQ.2 k le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          mul_one, ← hP.2.1, ← leadingCoeff, hP.1.leadingCoeff]
      · intro d hd hdk
        have hdk' : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [integral_const_mul, hQ.2 d hdk',
          ite_eq_right_iff.mpr (fun h ↦ absurd h hdk), mul_zero]
      · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
      refine sum_eq_zero fun d hd ↦ ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [integral_const_mul, hQ.2 d (by omega), ite_eq_right_iff.mpr (by omega), mul_zero]

/-- **Uniqueness of `P_k` (Section 3.5, line 796)**: for all `k : ℕ`, whenever `-1 < a`,
`-1 < a + b`, and `1 ≤ n₂`, any two polynomials `P₁, P₂` satisfying `IsRMTBiorthP a b n₂ k` are
equal. -/
theorem eq_of_isRMTBiorthP {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b) {n₂ k : ℕ}
    (hn₂ : 1 ≤ n₂) {P₁ P₂ : ℝ[X]} (hP₁ : IsRMTBiorthP a b n₂ k P₁)
    (hP₂ : IsRMTBiorthP a b n₂ k P₂) : P₁ = P₂ := by
  by_contra hne
  set D : ℝ[X] := P₁ - P₂
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg : D.natDegree < k := by
    by_contra hge
    push Not at hge
    have hcoeff0 : D.coeff D.natDegree = 0 := by
      simp only [D, coeff_sub]
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, ← hP₁.2.1, ← leadingCoeff, hP₁.1.leadingCoeff,
          hP₁.2.1, ← hP₂.2.1, ← leadingCoeff, hP₂.1.leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP₁.2.1 ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP₂.2.1 ▸ hgt), sub_self]
    exact leadingCoeff_ne_zero.mpr hD0 (by rw [leadingCoeff, hcoeff0])
  obtain ⟨Q, hQ⟩ := exists_isRMTBiorthQ ha hab hn₂ D.natDegree
  have hint1 : ∫ x in Ioi (0 : ℝ), D.eval x * Q x = 0 := by
    have hcongr : ∫ x in Ioi (0 : ℝ), D.eval x * Q x =
        ∫ x in Ioi (0 : ℝ), (P₁.eval x * Q x - P₂.eval x * Q x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [D, eval_sub]; ring
    rw [hcongr, integral_sub (integrableOn_poly_mul_of_isRMTBiorthQ ha hab P₁ hQ)
      (integrableOn_poly_mul_of_isRMTBiorthQ ha hab P₂ hQ),
      integral_mul_of_isRMTBiorthP_isRMTBiorthQ ha hab hP₁ hQ,
      integral_mul_of_isRMTBiorthP_isRMTBiorthQ ha hab hP₂ hQ, sub_self]
  have hint2 : ∫ x in Ioi (0 : ℝ), D.eval x * Q x = D.leadingCoeff := by
    have hcongr : ∫ x in Ioi (0 : ℝ), D.eval x * Q x =
        ∫ x in Ioi (0 : ℝ), ∑ j ∈ range (D.natDegree + 1), D.coeff j * (Q x * x ^ j) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [eval_eq_sum_range' (Nat.lt_succ_self D.natDegree) x, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun j _ ↦
      (integrableOn_mul_of_isRMTBiorthQ_pow ha hab hQ j).const_mul _,
      sum_eq_single D.natDegree]
    · rw [integral_const_mul, hQ.2 D.natDegree le_rfl,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, leadingCoeff]
    · intro j hj hjd
      have hj_le : j ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [integral_const_mul, hQ.2 j hj_le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D.natDegree)) hnot
  exact leadingCoeff_ne_zero.mpr hD0 (hint2.symm.trans hint1)

end BiorthogonalProposition

/-! ### 3. Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Canonical bridge identifying `IsRMTBiorthP a b n₂ k P` with monic Type-II multiple
orthogonality on `(0, ∞)` with respect to the weight vector `(w_0, …, w_{k-1})` and
multi-index `(1, …, 1)`. -/
theorem isMonicTypeIIOn_iff_isRMTBiorthP {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (n₂ k : ℕ) (P : ℝ[X]) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
        (fun j : Fin k ↦ rmtWeight a b n₂ j.val) (fun _ : Fin k ↦ 1) P ↔
      IsRMTBiorthP a b n₂ k P := by
  have hnorm : Polynomial.multiIndexNorm (fun _ : Fin k ↦ 1) = k := by
    simp [Polynomial.multiIndexNorm_def]
  rw [IsRMTBiorthP_def]
  constructor
  · intro h
    refine ⟨h.monic, h.natDegree.trans hnorm, fun j hj ↦ ?_⟩
    have horth := (h.ortho ⟨j, hj⟩ 0 Nat.one_pos).2
    simpa only [pow_zero, mul_one] using horth
  · rintro ⟨hmon, hdeg, horth⟩
    refine ⟨hmon, hdeg.trans hnorm.symm, fun j r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero, mul_one] using integrableOn_poly_mul_rmtWeight ha hab n₂ j.val P
    · simpa only [pow_zero, mul_one] using horth j.val j.isLt

/-- Dot-notation projection from `IsRMTBiorthP` to `Polynomial.IsMonicTypeIIOn`. -/
theorem IsRMTBiorthP.isMonicTypeIIOn {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    {n₂ k : ℕ} {P : ℝ[X]} (hP : IsRMTBiorthP a b n₂ k P) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      (fun j : Fin k ↦ rmtWeight a b n₂ j.val) (fun _ : Fin k ↦ 1) P :=
  (isMonicTypeIIOn_iff_isRMTBiorthP ha hab n₂ k P).mpr hP

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858

end
