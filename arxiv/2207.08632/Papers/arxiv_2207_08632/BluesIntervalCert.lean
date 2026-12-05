module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Papers.arxiv_2207_08632.ResidualOptimization

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Computable Fixed-Point Interval Engine and BLUES Optimization Certificates

Computable fixed-point (`S = 10 ^ 30`) interval enclosures using `ScaledInterval` and
`RatInterval` from `PaperLib.Data.Rat.Interval`, polynomial enclosures, and kernel-verified
certificates for optimal Mann, Ishikawa, and $n = 3$ Hybrid BLUES schemes at $T = 1, a = 2$ from
Jonas Berx (`arXiv:2207.08632`).
-/

public section

namespace Papers.arxiv_2207_08632

/-! ### 1. Fixed-Point (`S = 10 ^ 30`) `ScaledInterval` Wrappers -/

/-- Fixed-point scale denominator $S = 10^{30}$. -/
@[expose] def decScale : ℕ := 10 ^ 30
/-- Defining equality for `decScale`. -/
theorem decScale_def : decScale = 10 ^ 30 := rfl
/-- Positivity of `decScale` in `ℕ`. -/
theorem decScale_pos : 0 < decScale := by decide
/-- Positivity of `(decScale : ℝ)`. -/
theorem decScale_posR : (0 : ℝ) < (decScale : ℝ) := by norm_num [decScale]

/-- Shorthand constructor for `ScaledInterval`. -/
abbrev si (a b : ℤ) : ScaledInterval := ⟨a, b⟩
/-- Shorthand for an integer singleton `ScaledInterval` at scale `decScale`. -/
abbrev sc (n : ℤ) : ScaledInterval := ScaledInterval.ofInt decScale n
/-- Shorthand for an outward-rounded rational quotient `num / den` at scale `decScale`. -/
@[expose] def sod (num : ℤ) (den : ℕ) : ScaledInterval :=
  if den = 0 then sc 0
  else ⟨ScaledInterval.floorDiv (num * decScale) den,
    ScaledInterval.ceilDiv (num * decScale) den⟩

/-- Soundness of integer enclosure `sc n`. -/
theorem mem_sc (n : ℤ) : (sc n).mem decScale (n : ℝ) := ScaledInterval.mem_ofInt decScale_pos n
/-- Soundness of rational quotient enclosure `sod num den`. -/
theorem mem_sod (num : ℤ) (den : ℕ) : (sod num den).mem decScale ((num : ℝ) / den) := by
  by_cases hden : den = 0
  · subst hden; simpa [sod] using mem_sc 0
  · have hpos : 0 < den := Nat.pos_of_ne_zero hden
    have hlo := ScaledInterval.floorDiv_le_div (a := num * decScale) hpos
    have hhi := ScaledInterval.div_le_ceilDiv (a := num * decScale) hpos
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden
    have heq : ((num : ℤ) * (decScale : ℕ) : ℝ) / den = ((num : ℝ) / den) * decScale := by
      field_simp [hdenR]
    rw [sod, ite_eq_right_iff.mpr (fun h ↦ absurd h hden), ScaledInterval.mem_mk,
      div_le_iff₀ decScale_posR, le_div_iff₀ decScale_posR, ← heq]
    exact ⟨by push_cast at hlo; exact hlo, by push_cast at hhi; exact hhi⟩
/-- Soundness of `ScaledInterval.divPos decScale` when `0 < J.lo`. -/
theorem scaled_mem_divPos {I J : ScaledInterval} {x y : ℝ}
    (hJlo : 0 < J.lo) (hx : I.mem decScale x) (hy : J.mem decScale y) :
    (I.divPos decScale J).mem decScale (x / y) := by
  have hJhi : 0 < J.hi := by
    have hcast := (div_le_div_iff_of_pos_right decScale_posR).mp (hy.1.trans hy.2)
    exact lt_of_lt_of_le hJlo (Int.cast_le.mp hcast)
  refine ScaledInterval.mem_div? decScale_pos ?_ hx hy
  change (if 0 < J.lo then if 0 < J.hi then some (I.divPos decScale J) else none
    else if J.hi < 0 then if J.lo < 0 then some (ScaledInterval.divPos decScale I.neg J.neg)
      else none else none) = some (I.divPos decScale J)
  simp only [hJlo, hJhi, ↓reduceIte]
/-- Strict positivity `0 < x` deduced from `0 < A.lo`. -/
theorem scaled_pos {A : ScaledInterval} {x : ℝ} (hA : 0 < A.lo) (hx : A.mem decScale x) : 0 < x :=
  ScaledInterval.pos_of_isPos decScale_pos ((ScaledInterval.isPos_eq_true A).mpr hA) hx
/-- Strict negativity `x < 0` deduced from `A.hi < 0`. -/
theorem scaled_neg {A : ScaledInterval} {x : ℝ} (hA : A.hi < 0) (hx : A.mem decScale x) : x < 0 :=
  ScaledInterval.neg_of_isNeg decScale_pos ((ScaledInterval.isNeg_eq_true A).mpr hA) hx
/-- Strict order `x < y` deduced from `A.hi < B.lo`. -/
theorem scaled_lt {A B : ScaledInterval} {x y : ℝ} (hAB : A.hi < B.lo)
    (hx : A.mem decScale x) (hy : B.mem decScale y) : x < y :=
  ScaledInterval.lt_of_lt decScale_pos ((ScaledInterval.lt_eq_true A B).mpr hAB) hx hy
/-- Strict lower bound `q < x` from scaled endpoint comparison `q * 10^30 < A.lo`. -/
theorem dec_gt_rat {A : ScaledInterval} {x q : ℝ} (hx : A.mem decScale x)
    (hlo : q * (decScale : ℝ) < (A.lo : ℝ)) : q < x :=
  ((lt_div_iff₀ decScale_posR).mpr hlo).trans_le hx.1
/-- Strict upper bound `x < q` from scaled endpoint comparison `A.hi < q * 10^30`. -/
theorem dec_lt_rat {A : ScaledInterval} {x q : ℝ} (hx : A.mem decScale x)
    (hhi : (A.hi : ℝ) < q * (decScale : ℝ)) : x < q :=
  hx.2.trans_lt ((div_lt_iff₀ decScale_posR).mpr hhi)
/-- Tolerance check `|x - q| < tol` from strict integer bounds on a `ScaledInterval`. -/
theorem dec_approx_tol {x q tol : ℝ} (loB hiB : ℤ) {A : ScaledInterval}
    (hx : A.mem decScale x) (hloEq : (q - tol) * 10 ^ 30 = (loB : ℝ))
    (hhiEq : (q + tol) * 10 ^ 30 = (hiB : ℝ)) (h1 : loB < A.lo) (h2 : A.hi < hiB) :
    |x - q| < tol := by
  have hlo : (q - tol) * (decScale : ℝ) < (A.lo : ℝ) := by
    rw [show (decScale : ℝ) = 10 ^ 30 by norm_num [decScale], hloEq]; exact_mod_cast h1
  have hhi : (A.hi : ℝ) < (q + tol) * (decScale : ℝ) := by
    rw [show (decScale : ℝ) = 10 ^ 30 by norm_num [decScale], hhiEq]; exact_mod_cast h2
  exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2, (div_lt_iff₀ decScale_posR).mpr hhi],
    by linarith [hx.1, (lt_div_iff₀ decScale_posR).mpr hlo]⟩

/-! ### 2. Exponential Constant and Moment Certificates -/

/-- Degree-28 Taylor lower bound for `Real.exp (1 / 2)`. -/
@[expose] def halfExpLo : ℚ := ∑ k ∈ Finset.range 28, (1 / 2 : ℚ) ^ k / (k.factorial : ℚ)
/-- Defining equation for `halfExpLo`. -/
theorem halfExpLo_def :
    halfExpLo = ∑ k ∈ Finset.range 28, (1 / 2 : ℚ) ^ k / (k.factorial : ℚ) := rfl
/-- Degree-28 Taylor upper bound for `Real.exp (1 / 2)`. -/
@[expose] def halfExpHi : ℚ :=
  halfExpLo + (1 / 2 : ℚ) ^ 28 * (((28 : ℚ) + 1) / ((Nat.factorial 28 : ℚ) * 28))
/-- Defining equation for `halfExpHi`. -/
theorem halfExpHi_def :
    halfExpHi =
      halfExpLo + (1 / 2 : ℚ) ^ 28 * (((28 : ℚ) + 1) / ((Nat.factorial 28 : ℚ) * 28)) := rfl
/-- Positivity of `halfExpLo`. -/
theorem halfExpLo_pos : 0 < halfExpLo := by
  rw [halfExpLo, Finset.sum_range_succ']
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range 27, (1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
/-- Ordering `halfExpLo ≤ halfExpHi`. -/
theorem halfExpLo_le_halfExpHi : halfExpLo ≤ halfExpHi := by
  rw [halfExpHi, le_add_iff_nonneg_right]
  exact mul_nonneg (by positivity) (by positivity)
/-- High-precision (~36-digit) rational enclosure `e4TightIcc` for `Real.exp (-4)`. -/
@[expose] def e4TightIcc : RatInterval :=
  ⟨(halfExpHi ^ 8)⁻¹, (halfExpLo ^ 8)⁻¹,
    inv_anti₀ (pow_pos halfExpLo_pos 8)
      (pow_le_pow_left₀ halfExpLo_pos.le halfExpLo_le_halfExpHi 8)⟩
/-- Defining equation for `e4TightIcc`. -/
theorem e4TightIcc_def :
    e4TightIcc =
      ⟨(halfExpHi ^ 8)⁻¹, (halfExpLo ^ 8)⁻¹,
        inv_anti₀ (pow_pos halfExpLo_pos 8)
          (pow_le_pow_left₀ halfExpLo_pos.le halfExpLo_le_halfExpHi 8)⟩ := rfl
/-- Lower endpoint formula for `e4TightIcc`. -/
theorem e4TightIcc_lo : e4TightIcc.lo = (halfExpHi ^ 8)⁻¹ := rfl
/-- Upper endpoint formula for `e4TightIcc`. -/
theorem e4TightIcc_hi : e4TightIcc.hi = (halfExpLo ^ 8)⁻¹ := rfl
/-- `Real.exp (-4)` belongs to `e4TightIcc`. -/
theorem exp_neg_four_mem_tightIcc : e4TightIcc.mem (Real.exp (-4)) := by
  have hsum_lo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 28
  have hsum_eq : (∑ k ∈ Finset.range 28, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) =
      (halfExpLo : ℝ) := by rw [halfExpLo]; push_cast; rfl
  rw [hsum_eq] at hsum_lo
  have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 28) (by norm_num)
  rw [hsum_eq] at hb
  have hhalf_hi : Real.exp (1 / 2) ≤ (halfExpHi : ℝ) := by rw [halfExpHi]; push_cast; linarith
  have hloR : (0 : ℝ) < (halfExpLo : ℝ) := Rat.cast_pos.mpr halfExpLo_pos
  have h4_eq : Real.exp 4 = (Real.exp (1 / 2)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h4_lo : ((halfExpLo ^ 8 : ℚ) : ℝ) ≤ Real.exp 4 := by
    rw [h4_eq]; push_cast; exact pow_le_pow_left₀ hloR.le hsum_lo 8
  have h4_hi : Real.exp 4 ≤ ((halfExpHi ^ 8 : ℚ) : ℝ) := by
    rw [h4_eq]; push_cast; exact pow_le_pow_left₀ (Real.exp_pos (1 / 2)).le hhalf_hi 8
  have h4_pos : (0 : ℝ) < ((halfExpLo ^ 8 : ℚ) : ℝ) :=
    Rat.cast_pos.mpr (pow_pos halfExpLo_pos 8)
  rw [Real.exp_neg]; refine ⟨?_, ?_⟩ <;> simp only [e4TightIcc, Rat.cast_inv]
  · exact inv_anti₀ (h4_pos.trans_le h4_lo) h4_hi
  · exact inv_anti₀ h4_pos h4_lo
/-- Fixed-point enclosure of $\mathrm{e}^{-4}$ to precision $10^{-30}$. -/
@[expose] def decE4 : ScaledInterval :=
  si 18315638888734180293718021273 18315638888734180293718021274
/-- Membership `Real.exp (-4) ∈ decE4`. -/
theorem decE4_mem : decE4.mem decScale (Real.exp (-4)) := by
  have hlo : (18315638888734180293718021273 / (decScale : ℚ)) ≤ e4TightIcc.lo := by
    rw [e4TightIcc_lo, halfExpHi_def, halfExpLo_def, decScale_def]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi : e4TightIcc.hi ≤ (18315638888734180293718021274 / (decScale : ℚ)) := by
    rw [e4TightIcc_hi, halfExpLo_def, decScale_def]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hmem := exp_neg_four_mem_tightIcc; rw [RatInterval.mem_def] at hmem
  rw [decE4, ScaledInterval.mem_mk]
  have hloR : (18315638888734180293718021273 : ℝ) / (decScale : ℝ) ≤ (e4TightIcc.lo : ℝ) := by
    simpa using Rat.cast_le (K := ℝ) |>.mpr hlo
  have hhiR : (e4TightIcc.hi : ℝ) ≤ (18315638888734180293718021274 : ℝ) / (decScale : ℝ) := by
    simpa using Rat.cast_le (K := ℝ) |>.mpr hhi
  exact ⟨hloR.trans hmem.1, hmem.2.trans hhiR⟩

private def decInv4 : ScaledInterval := sod 1 4
private def decMomentsAux : ℕ → List ScaledInterval
  | 0 => [((sc 1).sub decE4).mul decScale decInv4]
  | k + 1 => let prev := decMomentsAux k
    ((decE4.neg.mul decScale decInv4).add
      ((sod ((k : ℤ) + 1) 4).mul decScale (prev.headD (sc 0)))) :: prev
/-- Precomputed fixed-point enclosures of exponential moments $M_0, \dots, M_{14}$. -/
@[expose] def decMomentsCert : List ScaledInterval :=
  [si 245421090277816454926570494681 245421090277816454926570494682,
   si 56776362847270568658213118351 56776362847270568658213118353,
   si 23809271701451739255677053856 23809271701451739255677053859,
   si 13278044053905259368328285073 13278044053905259368328285077,
   si 8699134331721714294898779754 8699134331721714294898779759,
   si 6295008192468597795193969373 6295008192468597795193969381,
   si 4863602566519351619361448740 4863602566519351619361448754,
   si 3932394769225320260453029976 3932394769225320260453030002,
   si 3285879816267095447476554633 3285879816267095447476554686,
   si 2814319864417419683392742605 2814319864417419683392742726,
   si 2456889938860004135052351193 2456889938860004135052351497,
   si 2177537609681466297964460461 2177537609681466297964461299,
   si 1953703106860853820463876064 1953703106860853820463878579,
   si 1770625375114229843078091889 1770625375114229843078100064,
   si 1618279090716259377343816292 1618279090716259377343844906]
private lemma decMomentsCert_eq : (decMomentsAux 14).reverse = decMomentsCert := by decide
private lemma decMomentsAux_len (k : ℕ) : (decMomentsAux k).length = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [decMomentsAux, ih]
private lemma decMomentsAux_mem (k : ℕ) :
    (∀ i ≤ k, ((decMomentsAux k).reverse.getD i (sc 0)).mem decScale (expNegFourMoment i)) ∧
      ((decMomentsAux k).headD (sc 0)).mem decScale (expNegFourMoment k) := by
  have hinv4 : decInv4.mem decScale ((4 : ℝ)⁻¹) := by
    simpa [decInv4, one_div] using mem_sod 1 4
  induction k with
  | zero =>
    have hm0 : (((sc 1).sub decE4).mul decScale decInv4).mem decScale (expNegFourMoment 0) := by
      rw [expNegFourMoment_zero, div_eq_mul_inv]
      exact ScaledInterval.mem_mul decScale_pos
        (ScaledInterval.mem_sub (by simpa using mem_sc 1) decE4_mem) hinv4
    exact ⟨fun i hi ↦ by obtain rfl := Nat.le_zero.mp hi; simpa [decMomentsAux] using hm0, hm0⟩
  | succ k ih =>
    have hk1 : (sod ((k : ℤ) + 1) 4).mem decScale (((k : ℝ) + 1) / 4) := by
      convert mem_sod ((k : ℤ) + 1) 4 using 1; push_cast; ring
    have hm : ((decE4.neg.mul decScale decInv4).add
        ((sod ((k : ℤ) + 1) 4).mul decScale ((decMomentsAux k).headD (sc 0)))).mem decScale
        (expNegFourMoment (k + 1)) := by
      rw [expNegFourMoment_succ, neg_div, div_eq_mul_inv (Real.exp (-4)), ← neg_mul]
      exact ScaledInterval.mem_add
        (ScaledInterval.mem_mul decScale_pos (ScaledInterval.mem_neg decE4_mem) hinv4)
        (ScaledInterval.mem_mul decScale_pos hk1 ih.2)
    refine ⟨fun i hi ↦ ?_, hm⟩
    simp only [decMomentsAux, List.reverse_cons]
    rcases Nat.le_succ_iff.mp hi with hik | rfl
    · have hlt : i < (decMomentsAux k).reverse.length := by simp [decMomentsAux_len]; omega
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using ih.1 i hik
    · have hlen : (decMomentsAux k).reverse.length = k + 1 := by simp [decMomentsAux_len]
      simpa [List.getD_eq_getElem?_getD, hlen] using hm

/-- Soundness of `decMomentsCert` for exponential moments $M_k$ ($k < 15$). -/
theorem decMomentsCert_mem {k : ℕ} (hk : k < 15) :
    (decMomentsCert.getD k (sc 0)).mem decScale (expNegFourMoment k) := by
  rw [← decMomentsCert_eq]; exact (decMomentsAux_mem 14).1 k (Nat.lt_succ_iff.mp hk)

/-! ### 3. Fixed-Point Polynomial Arithmetic and Inner Product -/

/-- Sum of a list of `ScaledInterval` intervals. -/
@[expose] def decListSum (xs : List ScaledInterval) : ScaledInterval :=
  xs.foldl ScaledInterval.add (sc 0)
/-- Interval list sum encloses the real sum of enclosed elements. -/
theorem mem_decListSum {xs : List ScaledInterval} {f : ℕ → ℝ}
    (hf : ∀ i, i < xs.length → (xs.getD i (sc 0)).mem decScale (f i)) :
    (decListSum xs).mem decScale (∑ i ∈ Finset.range xs.length, f i) := by
  induction xs using List.reverseRecOn generalizing f with
  | nil => simpa [decListSum] using mem_sc 0
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, decListSum,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ScaledInterval.mem_add (ih fun i hi ↦ ?_) ?_
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi] using
        hf i (by simp; omega)
    · simpa [List.getD_eq_getElem?_getD] using hf xs.length (by simp)

/-- Fixed-point coefficient list version of `bluesResPoly`. -/
@[expose] def decBResPoly (PI : List ScaledInterval) : List ScaledInterval :=
  (List.range PI.length).map fun i ↦
    ((PI.getD (i + 1) (sc 0)).mul decScale (sc ((i : ℤ) + 1))).sub (PI.getD i (sc 0))
/-- Fixed-point polynomial multiplication on coefficient interval lists. -/
@[expose] def decPolyMul (AI BI : List ScaledInterval) : List ScaledInterval :=
  (List.range (AI.length + BI.length)).map fun k ↦ decListSum
    ((List.range (k + 1)).map fun i ↦
      (AI.getD i (sc 0)).mul decScale (BI.getD (k - i) (sc 0)))
/-- Fixed-point evaluation of `bluesResInner` on coefficient interval lists. -/
@[expose] def decBInner (PI QI : List ScaledInterval) : ScaledInterval :=
  let RI := decPolyMul (decBResPoly PI) (decBResPoly QI)
  decListSum ((List.range RI.length).map fun k ↦
    (RI.getD k (sc 0)).mul decScale (decMomentsCert.getD k (sc 0)))
/-- Positivity of the lower endpoint of `sc (i + 1)`. -/
theorem sc_succ_pos (i : ℕ) : 0 < (sc ((i : ℤ) + 1)).lo := by
  simp only [sc, ScaledInterval.ofInt_lo, decScale]; positivity
/-- Fixed-point coefficient list version of `bluesPolyStep`. -/
@[expose] def decBStep (QI : List ScaledInterval) : List ScaledInterval :=
  sc 1 :: (List.range QI.length).map fun i ↦
    (QI.getD i (sc 0)).divPos decScale (sc ((i : ℤ) + 1))
/-- Pointwise zip of coefficient interval lists under a binary `ScaledInterval` operation. -/
@[expose] def decPolyZip (op : ScaledInterval → ScaledInterval → ScaledInterval)
    (AI BI : List ScaledInterval) : List ScaledInterval :=
  (List.range (max AI.length BI.length)).map fun i ↦ op (AI.getD i (sc 0)) (BI.getD i (sc 0))
/-- Fixed-point polynomial addition. -/
abbrev decPolyAdd := decPolyZip ScaledInterval.add
/-- Fixed-point polynomial subtraction. -/
abbrev decPolySub := decPolyZip ScaledInterval.sub
/-- Length of `decBStep QI`. -/
theorem decBStep_len (QI : List ScaledInterval) : (decBStep QI).length = QI.length + 1 := by
  simp [decBStep]
/-- Length of `decPolySub AI BI`. -/
theorem decPolySub_len (AI BI : List ScaledInterval) :
    (decPolySub AI BI).length = max AI.length BI.length := by simp [decPolySub, decPolyZip]
/-- Fixed-point scalar multiplication on a coefficient interval list. -/
@[expose] def decPolySmul (c : ScaledInterval) (AI : List ScaledInterval) : List ScaledInterval :=
  AI.map (c.mul decScale ·)
/-- Membership of a polynomial `P` in a coefficient interval list `PI`. -/
@[expose] def decPolyMem (P : Polynomial ℝ) (PI : List ScaledInterval) : Prop :=
  P.natDegree < PI.length ∧ ∀ i, i < PI.length → (PI.getD i (sc 0)).mem decScale (P.coeff i)
/-- Defining equivalence for `decPolyMem`. -/
theorem decPolyMem_iff (P : Polynomial ℝ) (PI : List ScaledInterval) :
    decPolyMem P PI ↔ P.natDegree < PI.length ∧
      ∀ i, i < PI.length → (PI.getD i (sc 0)).mem decScale (P.coeff i) :=
  Iff.rfl
private lemma getD_map_range {α : Type*} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by simp [List.getD_eq_getElem?_getD, hi]
private lemma decCoeff_mem {P : Polynomial ℝ} {PI : List ScaledInterval} (hP : decPolyMem P PI)
    (i : ℕ) : (PI.getD i (sc 0)).mem decScale (P.coeff i) := by
  by_cases hi : i < PI.length; · exact hP.2 i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP.1 (Nat.le_of_not_lt hi))]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none]; simpa using mem_sc 0
private lemma decPolyMem_bResPoly {P : Polynomial ℝ} {PI : List ScaledInterval}
    (hP : decPolyMem P PI) : decPolyMem (bluesResPoly P) (decBResPoly PI) := by
  have hlen : (decBResPoly PI).length = PI.length := by simp [decBResPoly]
  refine ⟨hlen ▸ (natDegree_bluesResPoly_le P).trans_lt hP.1, fun i hi ↦ ?_⟩; rw [hlen] at hi
  rw [decBResPoly, getD_map_range _ _ hi, bluesResPoly_coeff]
  exact ScaledInterval.mem_sub
    (ScaledInterval.mem_mul decScale_pos (decCoeff_mem hP (i + 1))
      (by simpa using mem_sc ((i : ℤ) + 1)))
    (decCoeff_mem hP i)
private lemma decPolyMem_polyMul {A B : Polynomial ℝ} {AI BI : List ScaledInterval}
    (hA : decPolyMem A AI) (hB : decPolyMem B BI) : decPolyMem (A * B) (decPolyMul AI BI) := by
  have hlen : (decPolyMul AI BI).length = AI.length + BI.length := by simp [decPolyMul]
  have hdegAB : (A * B).natDegree < AI.length + BI.length := by
    by_cases hAz : A = 0; · subst hAz; have := hA.1; simp; omega
    by_cases hBz : B = 0; · subst hBz; have := hB.1; simp; omega
    exact Polynomial.natDegree_mul_le.trans_lt (by have := hA.1; have := hB.1; omega)
  refine ⟨hlen ▸ hdegAB, fun k hk ↦ ?_⟩; rw [hlen] at hk
  rw [decPolyMul, getD_map_range _ _ hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * B.coeff j)]
  simpa using mem_decListSum (xs := (List.range (k + 1)).map fun i ↦
      (AI.getD i (sc 0)).mul decScale (BI.getD (k - i) (sc 0)))
    (f := fun i ↦ A.coeff i * B.coeff (k - i)) fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi; rw [getD_map_range _ _ hi]
      exact ScaledInterval.mem_mul decScale_pos (decCoeff_mem hA i) (decCoeff_mem hB (k - i))
/-- Soundness of `decBInner` for `bluesResInner P Q` when total length is at most `15`. -/
theorem decBInner_mem {P Q : Polynomial ℝ} {PI QI : List ScaledInterval}
    (hLen : PI.length + QI.length ≤ 15) (hP : decPolyMem P PI) (hQ : decPolyMem Q QI) :
    (decBInner PI QI).mem decScale (bluesResInner P Q) := by
  have hMul := decPolyMem_polyMul (decPolyMem_bResPoly hP) (decPolyMem_bResPoly hQ)
  rw [bluesResInner_eq_sum_range P Q hMul.1]; dsimp only [decBInner]
  set RI := decPolyMul (decBResPoly PI) (decBResPoly QI)
  have hRIlen : RI.length = PI.length + QI.length := by simp [RI, decPolyMul, decBResPoly]
  simpa using mem_decListSum (xs := (List.range RI.length).map fun k ↦
      (RI.getD k (sc 0)).mul decScale (decMomentsCert.getD k (sc 0)))
    (f := fun k ↦ ((bluesResPoly P) * (bluesResPoly Q)).coeff k * expNegFourMoment k)
    fun k hk ↦ by
      simp only [List.length_map, List.length_range] at hk; rw [getD_map_range _ _ hk]
      exact ScaledInterval.mem_mul decScale_pos (decCoeff_mem hMul k)
        (decMomentsCert_mem (by omega))
/-- Soundness of `decBStep` for `bluesPolyStep Q`. -/
theorem decPolyMem_bStep {Q : Polynomial ℝ} {QI : List ScaledInterval} (hQ : decPolyMem Q QI) :
    decPolyMem (bluesPolyStep Q) (decBStep QI) := by
  have hdeg : (bluesPolyStep Q).natDegree ≤ Q.natDegree + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; rintro (_ | n) hn; · omega
    · rw [bluesPolyStep_coeff_succ,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.succ_lt_succ_iff.mp hn), zero_div]
  refine ⟨(decBStep_len QI) ▸ hdeg.trans_lt (Nat.add_lt_add_right hQ.1 1), fun i hi ↦ ?_⟩
  rw [decBStep_len] at hi
  rcases i with _ | k
  · simp [bluesPolyStep_coeff_zero, decBStep]; simpa using mem_sc 1
  · have hk : k < QI.length := Nat.lt_of_succ_lt_succ hi
    simp only [bluesPolyStep_coeff_succ, decBStep, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.getD_some]
    exact scaled_mem_divPos (sc_succ_pos k) (hQ.2 k hk) (by simpa using mem_sc ((k : ℤ) + 1))
private lemma decPolyMem_zip {op : ScaledInterval → ScaledInterval → ScaledInterval}
    {rop : ℝ → ℝ → ℝ}
    (hop : ∀ x y A B, A.mem decScale x → B.mem decScale y → (op A B).mem decScale (rop x y))
    {A B C : Polynomial ℝ} (hCdeg : C.natDegree ≤ max A.natDegree B.natDegree)
    (hCc : ∀ i, C.coeff i = rop (A.coeff i) (B.coeff i)) {AI BI : List ScaledInterval}
    (hA : decPolyMem A AI) (hB : decPolyMem B BI) : decPolyMem C (decPolyZip op AI BI) := by
  have hlen : (decPolyZip op AI BI).length = max AI.length BI.length := by simp [decPolyZip]
  refine ⟨hlen ▸ hCdeg.trans_lt (by have := hA.1; have := hB.1; omega), fun i hi ↦ ?_⟩
  rw [hlen] at hi; rw [decPolyZip, getD_map_range _ _ hi, hCc]
  exact hop _ _ _ _ (decCoeff_mem hA i) (decCoeff_mem hB i)
/-- Soundness of `decPolyAdd`. -/
theorem decPolyMem_add {A B : Polynomial ℝ} {AI BI : List ScaledInterval}
    (hA : decPolyMem A AI) (hB : decPolyMem B BI) : decPolyMem (A + B) (decPolyAdd AI BI) :=
  decPolyMem_zip (fun _ _ _ _ ↦ ScaledInterval.mem_add) (Polynomial.natDegree_add_le A B)
    (Polynomial.coeff_add A B) hA hB
/-- Soundness of `decPolySub`. -/
theorem decPolyMem_sub {A B : Polynomial ℝ} {AI BI : List ScaledInterval}
    (hA : decPolyMem A AI) (hB : decPolyMem B BI) : decPolyMem (A - B) (decPolySub AI BI) :=
  decPolyMem_zip (fun _ _ _ _ ↦ ScaledInterval.mem_sub) (Polynomial.natDegree_sub_le A B)
    (Polynomial.coeff_sub A B) hA hB
/-- Soundness of `decPolySmul`. -/
theorem decPolyMem_smul {c : ℝ} {cI : ScaledInterval} (hc : cI.mem decScale c)
    {A : Polynomial ℝ} {AI : List ScaledInterval} (hA : decPolyMem A AI) :
    decPolyMem (c • A) (decPolySmul cI AI) := by
  have hlen : (decPolySmul cI AI).length = AI.length := by simp [decPolySmul]
  refine ⟨hlen ▸ (Polynomial.natDegree_smul_le c A).trans_lt hA.1, fun i hi ↦ ?_⟩; rw [hlen] at hi
  simp only [List.getD_eq_getElem?_getD, decPolySmul, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  simpa [List.getD_eq_getElem?_getD, hi] using ScaledInterval.mem_mul decScale_pos hc (hA.2 i hi)
/-- Enclosure of `Q.eval 1` by `decListSum QI`. -/
theorem decEvalOne_mem {Q : Polynomial ℝ} {QI : List ScaledInterval} (hQ : decPolyMem Q QI) :
    (decListSum QI).mem decScale (Q.eval 1) := by
  rw [show Q.eval 1 = ∑ i ∈ Finset.range QI.length, Q.coeff i by
    rw [Polynomial.eval_eq_sum_range' hQ.1]; simp]
  exact mem_decListSum hQ.2
/-- Coefficient enclosure list for constant polynomial `1`. -/
@[expose] def decQ0 : List ScaledInterval := [sc 1]
/-- Membership of `(1 : Polynomial ℝ)` in `decQ0`. -/
theorem decPolyMem_one : decPolyMem (1 : Polynomial ℝ) decQ0 := by
  refine ⟨by simp [decQ0], fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by simp [decQ0] at hi; omega
  simpa [decQ0] using mem_sc 1

/-! ### 4. Mann and Ishikawa Certificates ($n = 1, 2, 3$) -/

/-- One-step fixed-point Mann Gram pair `(num, den)` from polynomial enclosure `QI`. -/
@[expose] def decMannGram (QI : List ScaledInterval) : ScaledInterval × ScaledInterval :=
  let D := decPolySub (decBStep QI) QI; ((decBInner QI D).neg, decBInner D D)
/-- Defining formula for `decMannGram`. -/
theorem decMannGram_def (QI : List ScaledInterval) : decMannGram QI =
    let D := decPolySub (decBStep QI) QI; ((decBInner QI D).neg, decBInner D D) := rfl
/-- One-step fixed-point Mann polynomial update from `QI` and Gram pair `g`. -/
@[expose] def decMannUpdate (QI : List ScaledInterval) (g : ScaledInterval × ScaledInterval) :
    List ScaledInterval :=
  let D := decPolySub (decBStep QI) QI
  decPolyAdd QI (decPolySmul (g.1.divPos decScale g.2) D)
/-- Defining formula for `decMannUpdate`. -/
theorem decMannUpdate_def (QI : List ScaledInterval) (g : ScaledInterval × ScaledInterval) :
    decMannUpdate QI g = let D := decPolySub (decBStep QI) QI
      decPolyAdd QI (decPolySmul (g.1.divPos decScale g.2) D) := rfl

/-- Step-1 Mann Gram certificate. -/
@[expose] def mannGram1Cert : ScaledInterval × ScaledInterval :=
  (si 188644727430545886268357376328 188644727430545886268357376331,
   si 155677636284727056865821311831 155677636284727056865821311839)
/-- Step-1 Mann polynomial enclosure certificate. -/
@[expose] def mannQ1Cert : List ScaledInterval :=
  [sc 1, si 1211765105975296117878558036813 1211765105975296117878558036896]
/-- Step-2 Mann Gram certificate. -/
@[expose] def mannGram2Cert : ScaledInterval × ScaledInterval :=
  (si 13697845340945143085873335919 13697845340945143085873335968,
   si 11421536472932018010591628851 11421536472932018010591628919)
/-- Step-2 Mann polynomial enclosure certificate. -/
@[expose] def mannQ2Cert : List ScaledInterval :=
  [sc 1, si 957795276510327444096745073074 957795276510327444096745075678,
   si 726634768034085480664844388424 726634768034085480664844395401]
/-- Step-3 Mann Gram certificate. -/
@[expose] def mannGram3Cert : ScaledInterval × ScaledInterval :=
  (si 375113196704104473810928688 375113196704104473810930343,
   si 356424375379867610024360849 356424375379867610024362995)
/-- Step-3 Mann polynomial enclosure certificate. -/
@[expose] def mannQ3Cert : List ScaledInterval :=
  [sc 1, si 1002212970242275594114938935340 1002212970242275594114939404092,
   si 465907743978479900327595473732 465907743978479900327598209566,
   si 254911756416877188002996728389 254911756416877188002999390311]
/-- Positivity of step-1 Mann Gram denominator. -/
theorem mannGram1_den : 0 < mannGram1Cert.2.lo := by decide
/-- Positivity of step-2 Mann Gram denominator. -/
theorem mannGram2_den : 0 < mannGram2Cert.2.lo := by decide
/-- Positivity of step-3 Mann Gram denominator. -/
theorem mannGram3_den : 0 < mannGram3Cert.2.lo := by decide
/-- Kernel-verified chain of Mann Gram and polynomial certificates for $n = 1, 2, 3$. -/
theorem mann_certs_ok :
    decMannGram decQ0 = mannGram1Cert ∧ decMannUpdate decQ0 mannGram1Cert = mannQ1Cert ∧
    decMannGram mannQ1Cert = mannGram2Cert ∧
    decMannUpdate mannQ1Cert mannGram2Cert = mannQ2Cert ∧
    decMannGram mannQ2Cert = mannGram3Cert ∧
    decMannUpdate mannQ2Cert mannGram3Cert = mannQ3Cert := by decide

/-- Fixed-point 2×2 Ishikawa Gram system data `(a₁₁, a₁₂, a₂₂, b₁, b₂)`. -/
structure IshGram where
  /-- Diagonal entry $a_{11}$. -/
  a11 : ScaledInterval
  /-- Off-diagonal entry $a_{12}$. -/
  a12 : ScaledInterval
  /-- Diagonal entry $a_{22}$. -/
  a22 : ScaledInterval
  /-- Right-hand side entry $b_1$. -/
  b1 : ScaledInterval
  /-- Right-hand side entry $b_2$. -/
  b2 : ScaledInterval
  deriving DecidableEq

/-- Fixed-point Ishikawa Gram system computed from polynomial enclosure `QI`. -/
@[expose] def decIshGram (QI : List ScaledInterval) : IshGram :=
  let TQ := decBStep QI; let D1 := decPolySub TQ QI; let D2 := decPolySub (decBStep TQ) TQ
  ⟨decBInner D1 D1, decBInner D1 D2, decBInner D2 D2, (decBInner QI D1).neg, (decBInner QI D2).neg⟩
/-- Defining formula for `decIshGram`. -/
theorem decIshGram_def (QI : List ScaledInterval) : decIshGram QI =
    let TQ := decBStep QI; let D1 := decPolySub TQ QI; let D2 := decPolySub (decBStep TQ) TQ
    ⟨decBInner D1 D1, decBInner D1 D2, decBInner D2 D2,
      (decBInner QI D1).neg, (decBInner QI D2).neg⟩ := rfl
/-- Fixed-point determinant $a_{11} a_{22} - a_{12}^2$ of `IshGram`. -/
@[expose] def IshGram.det (g : IshGram) : ScaledInterval :=
  (g.a11.mul decScale g.a22).sub (g.a12.mul decScale g.a12)
/-- Fixed-point numerator $b_1 a_{22} - b_2 a_{12}$ for $\alpha$ in `IshGram`. -/
@[expose] def IshGram.numA (g : IshGram) : ScaledInterval :=
  (g.b1.mul decScale g.a22).sub (g.b2.mul decScale g.a12)
/-- Fixed-point numerator $a_{11} b_2 - a_{12} b_1$ for $\alpha \beta$ in `IshGram`. -/
@[expose] def IshGram.numAB (g : IshGram) : ScaledInterval :=
  (g.a11.mul decScale g.b2).sub (g.a12.mul decScale g.b1)
/-- One-step fixed-point Ishikawa polynomial update from `QI` and `IshGram` certificate `g`. -/
@[expose] def decIshUpdate (QI : List ScaledInterval) (g : IshGram) : List ScaledInterval :=
  let TQ := decBStep QI; let D1 := decPolySub TQ QI; let D2 := decPolySub (decBStep TQ) TQ
  decPolyAdd (decPolyAdd QI (decPolySmul (g.numA.divPos decScale g.det) D1))
    (decPolySmul (g.numAB.divPos decScale g.det) D2)
/-- Defining formula for `decIshUpdate`. -/
theorem decIshUpdate_def (QI : List ScaledInterval) (g : IshGram) :
    decIshUpdate QI g =
      let TQ := decBStep QI; let D1 := decPolySub TQ QI; let D2 := decPolySub (decBStep TQ) TQ
      decPolyAdd (decPolyAdd QI (decPolySmul (g.numA.divPos decScale g.det) D1))
        (decPolySmul (g.numAB.divPos decScale g.det) D2) := rfl

/-- Step-1 Ishikawa Gram certificate. -/
@[expose] def ishGram1Cert : IshGram :=
  ⟨si 155677636284727056865821311831 155677636284727056865821311839,
   si 27701477322045589458861680098 27701477322045589458861680108,
   si 12706011230476908461073463717 12706011230476908461073463726,
   si 188644727430545886268357376328 188644727430545886268357376331,
   si 44871726996544699030374591421 44871726996544699030374591425⟩
/-- Step-1 Ishikawa polynomial enclosure certificate. -/
@[expose] def ishQ1Cert : List ScaledInterval :=
  [sc 1, si 953115998561623755015199799208 953115998561623755015199805624,
   si 726782207338637176328185371292 726782207338637176328185376360]
/-- Step-2 Ishikawa Gram certificate. -/
@[expose] def ishGram2Cert : IshGram :=
  ⟨si 353127274246243780717018839 353127274246243780717021697,
   si 23281479053961375577927661 23281479053961375577928498,
   si 4916469755630696371703432 4916469755630696371703708,
   si 372321271690343086780277677 372321271690343086780279867,
   si 28334108938040199175374673 28334108938040199175375297⟩
/-- Step-2 Ishikawa polynomial enclosure certificate. -/
@[expose] def ishQ2Cert : List ScaledInterval :=
  [sc 1, si 999086515849868511263521150283 999086515849868511263676683572,
   si 507687426632225785743072988332 507687426632225785743986267872,
   si 144126932062175767344904100679 144126932062175767346003872961,
   si 67830520588390798515884590592 67830520588390798516099639023]
/-- Step-3 Ishikawa Gram certificate. -/
@[expose] def ishGram3Cert : IshGram :=
  ⟨si 32243672005192292829147 32243672005192350562565,
   si 1895921991805308091968 1895921991805322112137,
   si 589001623022492370731 589001623022495852255,
   si 34193692915464549702883 34193692915464595839406,
   si 2560541517293544655051 2560541517293555804362⟩
/-- Step-3 Ishikawa polynomial enclosure certificate. -/
@[expose] def ishQ3Cert : List ScaledInterval :=
  [sc 1, si 999993384795684504776819413371 999993384795684741231841314907,
   si 500128262614981246534605255191 500128262614983511969762287682,
   si 165920830384921149718039487923 165920830384928582473462387955,
   si 43489523603702669732672145280 43489523603713062388535495458,
   si 6143371358927230562515390516 6143371358932932704195543642,
   si 2603998748148890507000997236 2603998748149669295524235378]
/-- Positivity of step-1 Ishikawa Gram determinant. -/
theorem ishGram1_det : 0 < ishGram1Cert.det.lo := by decide
/-- Positivity of step-2 Ishikawa Gram determinant. -/
theorem ishGram2_det : 0 < ishGram2Cert.det.lo := by decide
/-- Positivity of step-3 Ishikawa Gram determinant. -/
theorem ishGram3_det : 0 < ishGram3Cert.det.lo := by decide
/-- Positivity of step-1 Ishikawa `numA` numerator. -/
theorem ishGram1_numA : 0 < ishGram1Cert.numA.lo := by decide
/-- Positivity of step-2 Ishikawa `numA` numerator. -/
theorem ishGram2_numA : 0 < ishGram2Cert.numA.lo := by decide
/-- Positivity of step-3 Ishikawa `numA` numerator. -/
theorem ishGram3_numA : 0 < ishGram3Cert.numA.lo := by decide
private lemma ishGram1_eq : decIshGram decQ0 = ishGram1Cert := by decide
private lemma ishQ1_eq : decIshUpdate decQ0 ishGram1Cert = ishQ1Cert := by decide
private lemma ishGram2_eq : decIshGram ishQ1Cert = ishGram2Cert := by decide
private lemma ishQ2_eq : decIshUpdate ishQ1Cert ishGram2Cert = ishQ2Cert := by decide
private lemma ishGram3_eq : decIshGram ishQ2Cert = ishGram3Cert := by decide
private lemma ishQ3_a : ishGram3Cert.numA.divPos decScale ishGram3Cert.det =
    si 992758271378279505692806033612 992758271378538354969968916213 := by decide
private lemma ishQ3_ab : ishGram3Cert.numAB.divPos decScale ishGram3Cert.det =
    si 1151693393575943686093095898444 1151693393576288127728613480484 := by decide
private lemma ishQ3_tq1 : decBStep ishQ2Cert =
    [sc 1, sc 1, si 499543257924934255631760575141 499543257924934255631838341786,
     si 169229142210741928581024329444 169229142210741928581328755958,
     si 36031733015543941836226025169 36031733015543941836500968241,
     si 13566104117678159703176918118 13566104117678159703219927805] := by decide
private lemma ishQ3_eq : decIshUpdate ishQ2Cert ishGram3Cert = ishQ3Cert := by
  rw [decIshUpdate_def, ishQ3_a, ishQ3_ab, ishQ3_tq1]; decide

/-- Kernel-verified chain of Ishikawa Gram and polynomial certificates for $n = 1, 2, 3$. -/
theorem ish_certs_ok :
    decIshGram decQ0 = ishGram1Cert ∧ 0 < ishGram1Cert.a11.lo ∧
    decIshUpdate decQ0 ishGram1Cert = ishQ1Cert ∧ decIshGram ishQ1Cert = ishGram2Cert ∧
    0 < ishGram2Cert.a11.lo ∧ decIshUpdate ishQ1Cert ishGram2Cert = ishQ2Cert ∧
    decIshGram ishQ2Cert = ishGram3Cert ∧ 0 < ishGram3Cert.a11.lo ∧
    decIshUpdate ishQ2Cert ishGram3Cert = ishQ3Cert :=
  ⟨ishGram1_eq, by decide, ishQ1_eq, ishGram2_eq, by decide,
    ishQ2_eq, ishGram3_eq, by decide, ishQ3_eq⟩

/-! ### 5. Hybrid $n = 3$ and Scheme Comparison Certificates -/

/-- Degree-0 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC0 : ScaledInterval := (sod 5 4096).sub ((sod 2185 36864).mul decScale decE4)
/-- Degree-1 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC1 : ScaledInterval :=
  ((sod 18641 98304).mul decScale decE4).sub (sod 135 32768)
/-- Degree-2 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC2 : ScaledInterval :=
  (sod 783 131072).sub ((sod 503213 1966080).mul decScale decE4)
/-- Degree-3 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC3 : ScaledInterval :=
  ((sod 6623453 35389440).mul decScale decE4).sub (sod 1255 262144)
/-- Degree-4 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC4 : ScaledInterval :=
  (sod 1179 524288).sub ((sod 9291967 117964800).mul decScale decE4)
/-- Degree-5 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC5 : ScaledInterval :=
  ((sod 17306767 943718400).mul decScale decE4).sub (sod 2475 4194304)
/-- Degree-6 coefficient enclosure for the $n = 3$ Hybrid residual polynomial. -/
@[expose] def decHybC6 : ScaledInterval :=
  (sod 1139 16777216).sub ((sod 12823523 6794772480).mul decScale decE4)

/-- Shifted Taylor coefficient enclosures of `bluesHybrid3Obj` around center `m`. -/
@[expose] def decHybShiftCoeffs (m : ScaledInterval) :
    ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval ×
      ScaledInterval × ScaledInterval × ScaledInterval :=
  let m2 := m.mul decScale m; let m3 := m2.mul decScale m; let m4 := m2.mul decScale m2
  let m5 := m4.mul decScale m; let m6 := m3.mul decScale m3
  let b0 := (((((decHybC0.add (decHybC1.mul decScale m)).add
    (decHybC2.mul decScale m2)).add (decHybC3.mul decScale m3)).add
    (decHybC4.mul decScale m4)).add (decHybC5.mul decScale m5)).add (decHybC6.mul decScale m6)
  let b1 := ((((decHybC1.add ((sc 2).mul decScale (decHybC2.mul decScale m))).add
    ((sc 3).mul decScale (decHybC3.mul decScale m2))).add
    ((sc 4).mul decScale (decHybC4.mul decScale m3))).add
    ((sc 5).mul decScale (decHybC5.mul decScale m4))).add
    ((sc 6).mul decScale (decHybC6.mul decScale m5))
  let b2 := (((decHybC2.add ((sc 3).mul decScale (decHybC3.mul decScale m))).add
    ((sc 6).mul decScale (decHybC4.mul decScale m2))).add
    ((sc 10).mul decScale (decHybC5.mul decScale m3))).add
    ((sc 15).mul decScale (decHybC6.mul decScale m4))
  let b3 := ((decHybC3.add ((sc 4).mul decScale (decHybC4.mul decScale m))).add
    ((sc 10).mul decScale (decHybC5.mul decScale m2))).add
    ((sc 20).mul decScale (decHybC6.mul decScale m3))
  let b4 := (decHybC4.add ((sc 5).mul decScale (decHybC5.mul decScale m))).add
    ((sc 15).mul decScale (decHybC6.mul decScale m2))
  (b0, b1, b2, b3, b4, decHybC5.add ((sc 6).mul decScale (decHybC6.mul decScale m)), decHybC6)

/-- Remainder bound on `[m - h, m + h]` for `bluesHybrid3Obj`. -/
@[expose] def decHybShiftRem (m h : ScaledInterval) : ScaledInterval :=
  let (_, b1, b2, b3, b4, b5, b6) := decHybShiftCoeffs m
  let h2 := h.mul decScale h; let h3 := h2.mul decScale h; let h4 := h2.mul decScale h2
  let h5 := h4.mul decScale h; let h6 := h3.mul decScale h3
  ((((((b1.abs.mul decScale h).add (b2.abs.mul decScale h2)).add
    (b3.abs.mul decScale h3)).add (b4.abs.mul decScale h4)).add
    (b5.abs.mul decScale h5)).add (b6.abs.mul decScale h6)).abs
/-- Defining formula for `decHybShiftRem`. -/
theorem decHybShiftRem_def (m h : ScaledInterval) : decHybShiftRem m h =
    let (_, b1, b2, b3, b4, b5, b6) := decHybShiftCoeffs m
    let h2 := h.mul decScale h; let h3 := h2.mul decScale h; let h4 := h2.mul decScale h2
    let h5 := h4.mul decScale h; let h6 := h3.mul decScale h3
    ((((((b1.abs.mul decScale h).add (b2.abs.mul decScale h2)).add
      (b3.abs.mul decScale h3)).add (b4.abs.mul decScale h4)).add
      (b5.abs.mul decScale h5)).add (b6.abs.mul decScale h6)).abs := rfl
/-- Rigorous lower bound enclosure for `bluesHybrid3Obj` on `[m - h, m + h]`. -/
@[expose] def decHybShiftLo (m h : ScaledInterval) : ScaledInterval :=
  (decHybShiftCoeffs m).1.sub (decHybShiftRem m h)
/-- Rigorous upper bound enclosure for `bluesHybrid3Obj` on `[m - h, m + h]`. -/
@[expose] def decHybShiftHi (m h : ScaledInterval) : ScaledInterval :=
  (decHybShiftCoeffs m).1.add (decHybShiftRem m h)
/-- Sign-flipped second-derivative Taylor coefficients for left-ray positivity. -/
@[expose] def decHybD2LeftCoeffs (m : ScaledInterval) :
    ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval :=
  let (_, _, b2, b3, b4, b5, b6) := decHybShiftCoeffs m
  ((sc 2).mul decScale b2, ((sc 6).mul decScale b3).neg, (sc 12).mul decScale b4,
    ((sc 20).mul decScale b5).neg, (sc 30).mul decScale b6)
/-- Lower bound on the second derivative of `bluesHybrid3Obj` on `[m - h, m + h]`. -/
@[expose] def decHybD2ShiftLo (m h : ScaledInterval) : ScaledInterval :=
  let (_, _, b2, b3, b4, b5, b6) := decHybShiftCoeffs m
  let h2 := h.mul decScale h; let h3 := h2.mul decScale h; let h4 := h2.mul decScale h2
  ((sc 2).mul decScale b2).sub ((((((sc 6).mul decScale b3).abs.mul decScale h).add
    (((sc 12).mul decScale b4).abs.mul decScale h2)).add
    (((sc 20).mul decScale b5).abs.mul decScale h3)).add
    (((sc 30).mul decScale b6).abs.mul decScale h4))
/-- Shifted first-derivative coefficients of `bluesHybrid3Obj` around `m`. -/
@[expose] def decHybD1RightCoeffs (m : ScaledInterval) :
    ScaledInterval × ScaledInterval × ScaledInterval ×
      ScaledInterval × ScaledInterval × ScaledInterval :=
  let (_, b1, b2, b3, b4, b5, b6) := decHybShiftCoeffs m
  (b1, (sc 2).mul decScale b2, (sc 3).mul decScale b3, (sc 4).mul decScale b4,
    (sc 5).mul decScale b5, (sc 6).mul decScale b6)
/-- Coefficient enclosure list for the $n = 3$ BLUES Picard polynomial. -/
@[expose] def picQ3Cert : List ScaledInterval := [sc 1, sc 1, sod 1 2, sod 1 6]
/-- Defining equality for `picQ3Cert`. -/
theorem picQ3Cert_def : picQ3Cert = [sc 1, sc 1, sod 1 2, sod 1 6] := rfl
/-- Nine covering intervals `(m * 1000, h * 1000)` spanning `[1.105, 1.275]`. -/
@[expose] def hyb9Boxes : List (ℤ × ℤ) :=
  [(1109, 4), (1121, 8), (1139, 10), (1161, 12), (1185, 12),
   (1207, 10), (1227, 10), (1247, 10), (1266, 9)]
/-- Defining equality for `hyb9Boxes`. -/
theorem hyb9Boxes_def : hyb9Boxes = [(1109, 4), (1121, 8), (1139, 10), (1161, 12), (1185, 12),
    (1207, 10), (1227, 10), (1247, 10), (1266, 9)] := rfl

/-- Certificate that `bluesHybrid3Obj` exceeds `6.322e-12` on all nine covering boxes. -/
theorem hyb9Boxes_check :
    hyb9Boxes.all (fun p ↦ decide (6322000000000000000 <
      (decHybShiftLo (sod p.1 1000) (sod p.2 1000)).lo)) = true := by decide
/-- Positivity of all alternating second-derivative coefficients at `m = 1.105`. -/
theorem hyb_d2_left_pos :
    let ks := decHybD2LeftCoeffs (sod 1105 1000)
    0 < ks.1.lo ∧ 0 < ks.2.1.lo ∧ 0 < ks.2.2.1.lo ∧
      0 < ks.2.2.2.1.lo ∧ 0 < ks.2.2.2.2.lo := by decide
/-- Positivity of `bluesHybrid3Obj''` on `[1.18, 1.19]`. -/
theorem hyb_d2_loc_pos : 0 < (decHybD2ShiftLo (sod 1185 1000) (sod 5 1000)).lo := by decide
/-- Positivity of `4 * a5` for the right-ray derivative polynomial at `m = 1.275`. -/
theorem hyb_d1_right_4a5_pos :
    0 < ((sc 4).mul decScale (decHybD1RightCoeffs (sod 1275 1000)).2.2.2.2.2).lo := by decide
/-- Positivity and discriminant certificate for `bluesHybrid3Obj'` on `[1.275, ∞)`. -/
theorem hyb_d1_right_pos :
    let as := decHybD1RightCoeffs (sod 1275 1000)
    let disc := as.2.1.sub ((as.2.2.2.1.mul decScale as.2.2.2.1).divPos decScale
      ((sc 4).mul decScale as.2.2.2.2.2))
    0 < as.1.lo ∧ 0 < as.2.2.1.lo ∧ 0 < as.2.2.2.2.1.lo ∧
      0 < as.2.2.2.2.2.lo ∧ 0 < disc.lo := by decide
/-- Global minimum and reported-branch objective comparison inequalities. -/
theorem hyb_global_min_checks :
    (decHybShiftHi (sod 10961235 10000000) (sod 5 10000000)).hi < 6322000000000000000 ∧
    6322000000000000000 < (decHybShiftCoeffs (sod 1275 1000)).1.lo ∧
    (decHybShiftCoeffs (sod 1183225 1000000)).1.hi <
      (decHybShiftCoeffs (sod 118323 100000)).1.lo ∧
    (decHybShiftCoeffs (sod 1183226 1000000)).1.hi <
      (decHybShiftCoeffs (sod 118323 100000)).1.lo := by decide
/-- Cross-scheme $n = 3$ residual and pointwise-evaluation certificate checks. -/
theorem n3_comp_checks :
    (decBInner ishQ3Cert ishQ3Cert).hi <
      (decHybShiftLo (sod 10961235 10000000) (sod 5 10000000)).lo ∧
    (decHybShiftHi (sod 10961235 10000000) (sod 5 10000000)).hi <
      (decHybShiftLo (sod 11832255 10000000) (sod 5 10000000)).lo ∧
    (decHybShiftCoeffs (sod 118323 100000)).1.hi < (decBInner mannQ3Cert mannQ3Cert).lo ∧
    (decBInner mannQ3Cert mannQ3Cert).hi < (decBInner picQ3Cert picQ3Cert).lo ∧
    27182793 * 10 ^ 23 < (decListSum ishQ3Cert).lo ∧
      (decListSum ishQ3Cert).hi < 27182794 * 10 ^ 23 ∧
    27230 * 10 ^ 26 < (decListSum mannQ3Cert).lo ∧
    (decListSum mannQ3Cert).hi < 27231 * 10 ^ 26 := by decide
/-- Sign-change certificates for stationary points of `bluesHybrid3Obj'`. -/
theorem hyb_stat_checks :
    (decHybShiftCoeffs (sod 1096123 1000000)).2.1.hi < 0 ∧
    0 < (decHybShiftCoeffs (sod 1096124 1000000)).2.1.lo ∧
    (decHybShiftCoeffs (sod 11832255 10000000)).2.1.hi < 0 ∧
    0 < (decHybShiftCoeffs (sod 11832260 10000000)).2.1.lo ∧
    (decHybShiftLo (sod 11832255 10000000) (sod 5 10000000)).lo <
      (decHybShiftCoeffs (sod 118323 100000)).1.lo := by decide
end Papers.arxiv_2207_08632
