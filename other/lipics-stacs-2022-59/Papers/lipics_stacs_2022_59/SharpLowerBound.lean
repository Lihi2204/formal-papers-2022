module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2022_59.MainBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Constant-1 Lower Bound (Theorem 2)

This module formalizes **Theorem 2** with literal constant $1$ and zero polynomial loss for every
$1 \le k < n$:
- `parityTest`: the $k$-bit parity statistical test $T(u) = \mathbb{1}[|u|\text{ odd}]$.
- `symmChiPoly`: the signed parity symmetrization polynomial
  $\chi_{n, k}(t) = \sum_{w=0}^k (-1)^w p_w(t)$ with leading coefficient $n^k (n - k)! / n!$.
- Explicit symmetric dual distributions built from the discrete Chebyshev polynomial $\phi_k$ on
  $D_{n+1}^{\text{in}}$, analyzed via Cauchy–Schwarz ($15 k \le 14 n$) and a discrete
  Carlson-type inequality ($14 n < 15 k$).
- `theorem2_lower_bound`, `theorem2_lower_bound_dist`, and the $k = 0$ boundary witness
  `theorem2_k_zero_counterexample`.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Polynomial
open Cslib Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF Nat NNReal

/-- The $k$-bit parity statistical test `T(u) = 1` iff `weight u` is odd. -/
@[expose] def parityTest (k : ℕ) (u : BitString k) : Bool :=
  decide (Odd (weight u))

/-- Signed parity symmetrization polynomial:
$$\chi_{n, k}(t) = \sum_{w = 0}^k (-1)^w p_w(t).$$ -/
noncomputable def symmChiPoly (n k : ℕ) : ℝ[X] :=
  ∑ w ∈ Finset.range (k + 1), C ((-1 : ℝ) ^ w) * symmWeightPoly n k w

private lemma coeff_finset_sum_slb {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma symmWeightPoly_coeff_k {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k) :
    (symmWeightPoly n k w).coeff k =
      (-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ k * ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ) := by
  have hdeg : (symmWeightPoly n k w).natDegree = k := by
    have ⟨S, hS⟩ : ∃ S : Finset (Fin n), S.card = k := by
      refine ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), ?_⟩
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = (Finset.range k).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ hij; exact Fin.ext hij
        · intro m hm
          have hmk : m < k := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact (fact13_symmWeightPoly hn hk hw S hS).1
  rw [show (symmWeightPoly n k w).coeff k = (symmWeightPoly n k w).leadingCoeff by
    rw [leadingCoeff, hdeg]]
  exact claim15_leadingCoeff hn hk hw

private lemma symmChiPoly_deg_and_coeff {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (symmChiPoly n k).natDegree ≤ k ∧
      (symmChiPoly n k).coeff k = (n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) := by
  have ⟨S, hS⟩ : ∃ S : Finset (Fin n), S.card = k := by
    refine ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), ?_⟩
    have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij; exact Fin.ext hij
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun w hw => ?_
    have hwk : w ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    exact (natDegree_C_mul_le _ _).trans
      (le_of_eq (fact13_symmWeightPoly hn hk hwk S hS).1)
  · rw [symmChiPoly, coeff_finset_sum_slb]
    have hterm : ∀ w ∈ Finset.range (k + 1),
        (C ((-1 : ℝ) ^ w) * symmWeightPoly n k w).coeff k =
          ((n : ℝ) / 2) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) * ((k.choose w : ℕ) : ℝ) := by
      intro w hw
      have hwk : w ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      rw [coeff_C_mul, symmWeightPoly_coeff_k hn hk hwk]
      have hsq : (-1 : ℝ) ^ w * (-1 : ℝ) ^ w = 1 := by rw [← mul_pow]; simp
      calc
        (-1 : ℝ) ^ w * ((-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ k *
            ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ))
          = ((-1 : ℝ) ^ w * (-1 : ℝ) ^ w) *
              (((n : ℝ) / 2) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) * ((k.choose w : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_ch : ∑ w ∈ Finset.range (k + 1), ((k.choose w : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [hsum_ch, div_pow]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp

private lemma pmfExpect_parityTest_eq_symmChiPoly {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (S : Finset (Fin n)) (e : Fin k ≃ S) {μ : PMF (BitString n)} (hμ : IsSymmetricPMF μ) :
    pmfExpect μ (fun x => bitVal ℝ (parityTest k (fun i => x (e i).1))) =
      (1 - pmfExpect μ (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x)))) / 2 := by
  have hwt : ∀ x : BitString n,
      weight (fun i : Fin k => x (e i).1) = weight (restrictBits S x) := by
    intro x
    change weight (restrictBits S x ∘ e) = weight (restrictBits S x)
    exact weight_comp_equiv (restrictBits S x) e
  have hpt : ∀ x : BitString n,
      bitVal ℝ (parityTest k (fun i => x (e i).1)) =
        (1 - ∑ w ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x)) / 2 := by
    intro x
    set m := weight (restrictBits S x) with hm_def
    have hmk : m ≤ k := by
      have hle := Finset.card_filter_le (Finset.univ : Finset S)
        (fun i : S => restrictBits S x i = true)
      have hS : S.card = k := by
        have := Fintype.card_congr e.symm
        simpa using this
      simpa [m, weight, hS] using hle
    have hsum : ∑ w ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x) = (-1 : ℝ) ^ m := by
      rw [Finset.sum_eq_single m]
      · simp [weightTestOn_apply, m, bitVal]
      · intro w _ hne; simp [weightTestOn_apply, m, Ne.symm hne, bitVal]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hsum, parityTest, hwt x, ← hm_def]
    by_cases hodd : Odd m
    · rw [hodd.neg_one_pow]; simp only [hodd, decide_true, bitVal, ↓reduceIte]; norm_num
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      rw [heven.neg_one_pow]; simp only [hodd, decide_false, bitVal, Bool.false_eq_true, ↓reduceIte]
      norm_num
  have hexp_sum :
      pmfExpect μ (fun x => ∑ w ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x)) =
        pmfExpect μ (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x))) := by
    have h1 :
        pmfExpect μ (fun x => ∑ w ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x)) =
          ∑ w ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ w * pmfExpect μ (fun x => bitVal ℝ (weightTestOn S w x)) := by
      simp only [pmfExpect_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact Finset.sum_congr rfl fun x _ => by ring
    have h2 :
        pmfExpect μ (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x))) =
          ∑ w ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ w *
              pmfExpect μ (fun x => (symmWeightPoly n k w).eval (weightToGrid n (weight x))) := by
      have heval_chi : ∀ t : ℝ,
          (symmChiPoly n k).eval t =
            ∑ w ∈ Finset.range (k + 1), (-1 : ℝ) ^ w * (symmWeightPoly n k w).eval t := by
        intro t
        simp only [symmChiPoly]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp
      simp_rw [heval_chi]
      simp only [pmfExpect_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1, h2]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwk : w ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hS : S.card = k := by
      have := Fintype.card_congr e; simpa using this.symm
    rw [pmfExpect_weightTestOn_eq_symmWeightPoly hn hk hwk S hS hμ]
  have hsum1 : ∑ x : BitString n, (μ x).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
  simp_rw [hpt]
  rw [← hexp_sum]
  simp only [pmfExpect_eq_sum]
  have halg :
      (∑ x : BitString n, (μ x).toReal -
          ∑ x : BitString n, (μ x).toReal *
            ∑ w ∈ Finset.range (k + 1), (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x)) / 2 =
      ∑ x : BitString n, (μ x).toReal *
        ((1 - ∑ w ∈ Finset.range (k + 1), (-1 : ℝ) ^ w * bitVal ℝ (weightTestOn S w x)) / 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← halg, hsum1]

/-- Helper: build a PMF on `BitString n` from nonnegative layer masses summing to `1`. -/
private noncomputable def symmetricPMFOfLayer {n : ℕ} (m : ℕ → ℝ) (hm0 : ∀ h ≤ n, 0 ≤ m h)
    (hmsum : ∑ h ∈ Finset.range (n + 1), m h = 1) : PMF (BitString n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (m (weight x) / ((n.choose (weight x) : ℕ) : ℝ))) <| by
    have hnn : ∀ x : BitString n, 0 ≤ m (weight x) / ((n.choose (weight x) : ℕ) : ℝ) := fun x =>
      div_nonneg (hm0 (weight x) (weight_le_length x)) (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x]
    have htot :
        ∑ x : BitString n, m (weight x) / ((n.choose (weight x) : ℕ) : ℝ) = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := weight)
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x)))]
      have hlayer : ∀ h ∈ Finset.range (n + 1),
          ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
            m (weight x) / ((n.choose (weight x) : ℕ) : ℝ) = m h := by
        intro h hh
        have hhn : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        have h1 :
            ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
              m (weight x) / ((n.choose (weight x) : ℕ) : ℝ) =
            ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
              m h / ((n.choose h : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [h1, Finset.sum_const, card_filter_weight_eq, Fintype.card_fin, nsmul_eq_mul]
        have hne : ((n.choose h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhn).ne'
        field_simp
      rw [Finset.sum_congr rfl hlayer, hmsum]
    rw [htot, ENNReal.ofReal_one]

private lemma isSymmetricPMF_symmetricPMFOfLayer {n : ℕ} (m : ℕ → ℝ) (hm0 : ∀ h ≤ n, 0 ≤ m h)
    (hmsum : ∑ h ∈ Finset.range (n + 1), m h = 1) :
    IsSymmetricPMF (symmetricPMFOfLayer m hm0 hmsum) := by
  intro x y hxy
  simp [symmetricPMFOfLayer, hxy]

private lemma pmfExpect_symmetricPMFOfLayer {n : ℕ} (m : ℕ → ℝ) (hm0 : ∀ h ≤ n, 0 ≤ m h)
    (hmsum : ∑ h ∈ Finset.range (n + 1), m h = 1) (f : BitString n → ℝ) :
    pmfExpect (symmetricPMFOfLayer m hm0 hmsum) f =
      ∑ h ∈ Finset.range (n + 1), m h * layerAverage f h := by
  classical
  rw [pmfExpect_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := weight)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x)))]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhn : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
        (symmetricPMFOfLayer m hm0 hmsum x).toReal * f x =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
        (m h / ((n.choose h : ℕ) : ℝ)) * f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxh : weight x = h := (Finset.mem_filter.mp hx).2
    simp only [symmetricPMFOfLayer, PMF.ofFintype_apply, hxh]
    rw [ENNReal.toReal_ofReal (div_nonneg (hm0 h hhn) (by positivity))]
  rw [h1, ← Finset.mul_sum, layerAverage, Finset.expect_eq_sum_div_card,
    card_filter_weight_eq, Fintype.card_fin]
  ring

/-- Mean-value bound on `arctan`: for any `a > 0` and `0 ≤ c ≤ b`,
`(b - c) / (a + b ^ 2) ≤ (Real.arctan (b / √a) - Real.arctan (c / √a)) / √a`. -/
private lemma div_add_sq_le_arctan_diff {a c b : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c ≤ b) :
    (b - c) / (a + b ^ 2) ≤
      (Real.arctan (b / Real.sqrt a) - Real.arctan (c / Real.sqrt a)) / Real.sqrt a := by
  rcases eq_or_lt_of_le hcb with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t => Real.arctan (t / Real.sqrt a) / Real.sqrt a
    have hderiv : ∀ t : ℝ, HasDerivAt g (1 / (a + t ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s / Real.sqrt a) (1 / Real.sqrt a) t :=
        (hasDerivAt_id t).div_const (Real.sqrt a)
      have h2 := (Real.hasDerivAt_arctan (t / Real.sqrt a)).comp t h1
      have h3 := h2.div_const (Real.sqrt a)
      have hval : 1 / (1 + (t / Real.sqrt a) ^ 2) * (1 / Real.sqrt a) / Real.sqrt a =
          1 / (a + t ^ 2) := by
        have hs : Real.sqrt a ≠ 0 := by positivity
        have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        rw [div_pow, hsq]
        field_simp
        exact hsq.symm
      rw [hval] at h3
      exact h3
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 / (a + t ^ 2)) hlt
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    have hξ_sq : ξ ^ 2 ≤ b ^ 2 := by
      have hξ0 : 0 ≤ ξ := le_trans hc hξ.1.le
      nlinarith [hξ.2]
    have hge : 1 / (a + b ^ 2) ≤ 1 / (a + ξ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsub : g b - g c = (b - c) * (1 / (a + ξ ^ 2)) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      linarith
    have hgoal : (b - c) / (a + b ^ 2) ≤ g b - g c := by
      rw [hsub, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hge (by linarith)
    simpa only [g, sub_div] using hgoal

/-- Elementary upper bound on the discrete sum of `1 / (a + x^2)` over `D_N^{in}`:
$$\frac{1}{N} \sum_{x \in D_N^{\text{in}}} \frac{1}{a + x^2}
  \le \frac{\pi}{2 \sqrt{a}} - \frac{1}{1 + a} + \frac{1}{N a}.$$ -/
private lemma gridIn_sum_inv_add_sq_le {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (1 / (N : ℝ)) * ∑ x ∈ gridIn N, (1 / (a + x ^ 2)) ≤
      Real.pi / (2 * Real.sqrt a) - 1 / (1 + a) + 1 / ((N : ℝ) * a) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_idx :
      ∑ x ∈ gridIn N, (1 / (a + x ^ 2)) =
        ∑ i ∈ Finset.range N, (1 / (a + (gridInPt N i) ^ 2)) := by
    rw [gridIn_eq_image, Finset.sum_image]
    intro i _ j _ hij
    exact gridInPt_injective (by omega) hij
  rw [hsum_idx]
  have harctan_le :
      Real.arctan (1 / Real.sqrt a) / Real.sqrt a ≤ Real.pi / (2 * Real.sqrt a) - 1 / (1 + a) := by
    have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hinv : Real.arctan (1 / Real.sqrt a) = Real.pi / 2 - Real.arctan (Real.sqrt a) := by
      rw [one_div, Real.arctan_inv_of_pos hs_pos]
    have hlow : Real.sqrt a / (1 + a) ≤ Real.arctan (Real.sqrt a) := by
      have h := div_add_sq_le_arctan_diff (a := 1) (c := 0) (b := Real.sqrt a)
        zero_lt_one le_rfl hs_pos.le
      simp only [sub_zero, Real.sqrt_one, div_one, Real.arctan_zero, Real.sq_sqrt ha.le] at h
      exact h
    rw [hinv, sub_div, div_div, mul_comm (2 : ℝ)]
    have hdiv : 1 / (1 + a) ≤ Real.arctan (Real.sqrt a) / Real.sqrt a := by
      rw [le_div_iff₀ hs_pos]
      calc
        1 / (1 + a) * Real.sqrt a = Real.sqrt a / (1 + a) := by ring
        _ ≤ Real.arctan (Real.sqrt a) := hlow
    linarith
  have hmain :
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, (1 / (a + (gridInPt N i) ^ 2)) ≤
        Real.arctan (1 / Real.sqrt a) / Real.sqrt a + 1 / ((N : ℝ) * a) := by
    let g : ℝ → ℝ := fun t => Real.arctan (t / Real.sqrt a) / Real.sqrt a
    have hg0 : g 0 = 0 := by simp [g]
    have hg_mono : Monotone g := fun x y hxy => by
      dsimp only [g]
      exact div_le_div_of_nonneg_right (Real.arctan_mono (div_le_div_of_nonneg_right hxy
        (Real.sqrt_nonneg a))) (Real.sqrt_nonneg a)
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- Even case: `N = m + m`
      have hN_eq : N = 2 * m := by omega
      have hsplit :
          ∑ i ∈ Finset.range N, (1 / (a + (gridInPt N i) ^ 2)) =
            2 * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + j)) ^ 2)) := by
        rw [hN_eq, two_mul, Finset.sum_range_add]
        have hsym :
            ∑ i ∈ Finset.range m, (1 / (a + (gridInPt (m + m) i) ^ 2)) =
              ∑ j ∈ Finset.range m, (1 / (a + (gridInPt (m + m) (m + j)) ^ 2)) := by
          refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_range] at hi
            have hidx : m + (m - 1 - i) = m + m - 1 - i := by omega
            rw [hidx, gridInPt_symm (by omega) (by omega), neg_sq]
        rw [hsym, two_mul]
      rw [hsplit]
      have hterm_pt : ∀ j < m, gridInPt N (m + j) = (2 * (j : ℝ) + 1) / (N : ℝ) := by
        intro j _
        simp only [gridInPt_apply]
        have hN_r : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hN_eq
        push_cast; field_simp [hNpos.ne']; linarith
      have hm1 : 1 ≤ m := by omega
      have hsum_pos :
          (2 / (N : ℝ)) * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + j)) ^ 2)) ≤
            g 1 + 1 / ((N : ℝ) * a) := by
        rw [Finset.mul_sum]
        have hstep : ∀ j ∈ Finset.range m,
            (2 / (N : ℝ)) * (1 / (a + (gridInPt N (m + j)) ^ 2)) ≤
              (if j = 0 then 1 / ((N : ℝ) * a) + (g (1 / (N : ℝ)) - g 0)
               else g ((2 * (j : ℝ) + 1) / (N : ℝ)) - g ((2 * (j : ℝ) - 1) / (N : ℝ))) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          rw [hterm_pt j hjm]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
            have h1 : (1 / (N : ℝ)) * (1 / (a + (1 / (N : ℝ)) ^ 2)) ≤ 1 / ((N : ℝ) * a) := by
              rw [one_div_mul_one_div]
              have hle : (N : ℝ) * a ≤ (N : ℝ) * (a + (1 / (N : ℝ)) ^ 2) := by
                nlinarith [sq_nonneg (1 / (N : ℝ))]
              exact one_div_le_one_div_of_le (by positivity) hle
            have h2 : (1 / (N : ℝ)) * (1 / (a + (1 / (N : ℝ)) ^ 2)) ≤ g (1 / (N : ℝ)) - g 0 := by
              have hmv := div_add_sq_le_arctan_diff (a := a) (c := 0) (b := 1 / (N : ℝ))
                ha le_rfl (by positivity)
              rw [sub_zero, div_eq_mul_one_div, sub_div] at hmv
              exact hmv
            have h2split : (2 / (N : ℝ)) * (1 / (a + (1 / (N : ℝ)) ^ 2)) =
                (1 / (N : ℝ)) * (1 / (a + (1 / (N : ℝ)) ^ 2)) +
                (1 / (N : ℝ)) * (1 / (a + (1 / (N : ℝ)) ^ 2)) := by ring
            linarith
          · simp only [hj0, ↓reduceIte]
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj0)
            have hc0 : (0 : ℝ) ≤ (2 * (j : ℝ) - 1) / (N : ℝ) :=
              div_nonneg (by linarith) hNpos.le
            have hcb : (2 * (j : ℝ) - 1) / (N : ℝ) ≤ (2 * (j : ℝ) + 1) / (N : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hNpos.le
            have hmv := div_add_sq_le_arctan_diff (a := a)
              (c := (2 * (j : ℝ) - 1) / (N : ℝ)) (b := (2 * (j : ℝ) + 1) / (N : ℝ)) ha hc0 hcb
            have hdiff : (2 * (j : ℝ) + 1) / (N : ℝ) - (2 * (j : ℝ) - 1) / (N : ℝ) =
                2 / (N : ℝ) := by ring
            rw [hdiff, div_eq_mul_one_div, sub_div] at hmv
            exact hmv
        have hle_sum := Finset.sum_le_sum hstep
        have htele : ∀ r : ℕ,
            ∑ j ∈ Finset.range (r + 1),
              (if j = 0 then 1 / ((N : ℝ) * a) + (g (1 / (N : ℝ)) - g 0)
               else g ((2 * (j : ℝ) + 1) / (N : ℝ)) - g ((2 * (j : ℝ) - 1) / (N : ℝ))) =
            1 / ((N : ℝ) * a) + g ((2 * (r : ℝ) + 1) / (N : ℝ)) := by
          intro r
          induction r with
          | zero => simp [hg0]
          | succ r ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            push_cast
            have h1 : (2 * ((r : ℝ) + 1) - 1) / (N : ℝ) = (2 * (r : ℝ) + 1) / (N : ℝ) := by ring
            rw [h1]; ring
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [htele r] at hle_sum
        refine hle_sum.trans ?_
        have hle1 : (2 * (r : ℝ) + 1) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hNpos]
          have : 2 * r + 1 ≤ N := by omega
          exact_mod_cast this
        linarith [hg_mono hle1]
      calc
        (1 / (N : ℝ)) * (2 * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + j)) ^ 2)))
          = (2 / (N : ℝ)) * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + j)) ^ 2)) := by ring
        _ ≤ g 1 + 1 / ((N : ℝ) * a) := hsum_pos
    · -- Odd case: `N = 2 * m + 1`
      have hmid0 : gridInPt N m = 0 := by
        simp only [gridInPt_apply]
        have hN_r : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        field_simp [hNpos.ne']; linarith
      have hsplit :
          ∑ i ∈ Finset.range N, (1 / (a + (gridInPt N i) ^ 2)) =
            1 / a + 2 * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + 1 + j)) ^ 2)) := by
        have hN_eq : N = (m + 1) + m := by omega
        rw [hN_eq, Finset.sum_range_add, Finset.sum_range_succ]
        have hsym :
            ∑ i ∈ Finset.range m, (1 / (a + (gridInPt ((m + 1) + m) i) ^ 2)) =
              ∑ j ∈ Finset.range m, (1 / (a + (gridInPt ((m + 1) + m) (m + 1 + j)) ^ 2)) := by
          refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_range] at hi
            have hidx : m + 1 + (m - 1 - i) = (m + 1) + m - 1 - i := by omega
            rw [hidx, gridInPt_symm (by omega) (by omega), neg_sq]
        rw [hsym, ← hN_eq, hmid0]; ring
      rw [hsplit]
      have hterm_pt : ∀ j < m, gridInPt N (m + 1 + j) = (2 * ((j : ℝ) + 1)) / (N : ℝ) := by
        intro j _
        simp only [gridInPt_apply]
        have hN_r : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        push_cast; field_simp [hNpos.ne']; linarith
      have hsum_pos :
          (2 / (N : ℝ)) * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + 1 + j)) ^ 2)) ≤ g 1 := by
        rw [Finset.mul_sum]
        have hstep : ∀ j ∈ Finset.range m,
            (2 / (N : ℝ)) * (1 / (a + (gridInPt N (m + 1 + j)) ^ 2)) ≤
              g ((2 * ((j : ℝ) + 1)) / (N : ℝ)) - g ((2 * (j : ℝ)) / (N : ℝ)) := by
          intro j hj
          rw [hterm_pt j (Finset.mem_range.mp hj)]
          have hc0 : (0 : ℝ) ≤ (2 * (j : ℝ)) / (N : ℝ) := by positivity
          have hcb : (2 * (j : ℝ)) / (N : ℝ) ≤ (2 * ((j : ℝ) + 1)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hNpos.le
          have hmv := div_add_sq_le_arctan_diff (a := a)
            (c := (2 * (j : ℝ)) / (N : ℝ)) (b := (2 * ((j : ℝ) + 1)) / (N : ℝ)) ha hc0 hcb
          have hdiff : (2 * ((j : ℝ) + 1)) / (N : ℝ) - (2 * (j : ℝ)) / (N : ℝ) =
              2 / (N : ℝ) := by ring
          rw [hdiff, div_eq_mul_one_div, sub_div] at hmv
          exact hmv
        have hle_sum := Finset.sum_le_sum hstep
        have htele :
            ∑ j ∈ Finset.range m,
              (g ((2 * ((j : ℝ) + 1)) / (N : ℝ)) - g ((2 * (j : ℝ)) / (N : ℝ))) =
            g ((2 * (m : ℝ)) / (N : ℝ)) := by
          have h := Finset.sum_range_sub (fun j : ℕ => g ((2 * (j : ℝ)) / (N : ℝ))) m
          simpa [hg0, Nat.cast_add, Nat.cast_one] using h
        rw [htele] at hle_sum
        refine hle_sum.trans (hg_mono ?_)
        rw [div_le_one hNpos]
        have : 2 * m ≤ N := by omega
        exact_mod_cast this
      calc
        (1 / (N : ℝ)) *
            (1 / a + 2 * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + 1 + j)) ^ 2)))
          = 1 / ((N : ℝ) * a) +
              (2 / (N : ℝ)) * ∑ j ∈ Finset.range m, (1 / (a + (gridInPt N (m + 1 + j)) ^ 2)) := by
            ring
        _ ≤ 1 / ((N : ℝ) * a) + g 1 := by gcongr
        _ = g 1 + 1 / ((N : ℝ) * a) := add_comm _ _
  linarith

/-- Discrete Carlson-type L1 bound on `gramPoly N k` for any weight parameter `a > 0`. -/
private lemma avgAbs_gramPoly_sq_le {N k : ℕ} (hN : 1 ≤ N) (hkn : k < N) {a : ℝ} (ha : 0 < a) :
    ((1 / (N : ℝ)) * ∑ x ∈ gridIn N, |(gramPoly N k).eval x|) ^ 2 ≤
      (Real.pi / (2 * Real.sqrt a) - 1 / (1 + a) + 1 / ((N : ℝ) * a)) *
        (a + gramInner N (X * gramPoly N k) (X * gramPoly N k)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (gridIn N)
    (fun x => 1 / Real.sqrt (a + x ^ 2))
    (fun x => Real.sqrt (a + x ^ 2) * |(gramPoly N k).eval x|)
  have hlhs :
      ∑ x ∈ gridIn N,
        (1 / Real.sqrt (a + x ^ 2)) * (Real.sqrt (a + x ^ 2) * |(gramPoly N k).eval x|) =
      ∑ x ∈ gridIn N, |(gramPoly N k).eval x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : Real.sqrt (a + x ^ 2) ≠ 0 := by positivity
    field_simp
  have hr1 :
      ∑ x ∈ gridIn N, (1 / Real.sqrt (a + x ^ 2)) ^ 2 =
        ∑ x ∈ gridIn N, (1 / (a + x ^ 2)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hr2 :
      (1 / (N : ℝ)) *
          ∑ x ∈ gridIn N, (Real.sqrt (a + x ^ 2) * |(gramPoly N k).eval x|) ^ 2 =
        a + gramInner N (X * gramPoly N k) (X * gramPoly N k) := by
    have hterm : ∀ x ∈ gridIn N,
        (Real.sqrt (a + x ^ 2) * |(gramPoly N k).eval x|) ^ 2 =
          a * ((gramPoly N k).eval x * (gramPoly N k).eval x) +
          (X * gramPoly N k).eval x * (X * gramPoly N k).eval x := by
      intro x _
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, eval_mul, eval_X]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have hnorm : gramInner N (gramPoly N k) (gramPoly N k) = 1 := by
      simpa using gramPoly_orthonormal hkn hkn
    have h1 : (1 / (N : ℝ)) * (a * ∑ x ∈ gridIn N,
        (gramPoly N k).eval x * (gramPoly N k).eval x) = a := by
      have : (1 / (N : ℝ)) * ∑ x ∈ gridIn N, (gramPoly N k).eval x * (gramPoly N k).eval x = 1 :=
        hnorm
      calc
        (1 / (N : ℝ)) * (a * ∑ x ∈ gridIn N, (gramPoly N k).eval x * (gramPoly N k).eval x)
          = a * ((1 / (N : ℝ)) * ∑ x ∈ gridIn N,
              (gramPoly N k).eval x * (gramPoly N k).eval x) := by ring
        _ = a := by rw [this, mul_one]
    rw [h1]
    rfl
  rw [hlhs, hr1] at hcs
  have hdiv :
      ((1 / (N : ℝ)) * ∑ x ∈ gridIn N, |(gramPoly N k).eval x|) ^ 2 ≤
        ((1 / (N : ℝ)) * ∑ x ∈ gridIn N, (1 / (a + x ^ 2))) *
        ((1 / (N : ℝ)) *
          ∑ x ∈ gridIn N, (Real.sqrt (a + x ^ 2) * |(gramPoly N k).eval x|) ^ 2) := by
    have hscale := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (1 / (N : ℝ)) ^ 2)
    refine le_trans (le_of_eq ?_) (hscale.trans (le_of_eq ?_)) <;> ring
  rw [hr2] at hdiv
  refine hdiv.trans ?_
  have h2_nonneg : 0 ≤ a + gramInner N (X * gramPoly N k) (X * gramPoly N k) := by
    have hgi : 0 ≤ gramInner N (X * gramPoly N k) (X * gramPoly N k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
    linarith
  exact mul_le_mul_of_nonneg_right (gridIn_sum_inv_add_sq_le hN ha) h2_nonneg

/-- Cauchy-Schwarz bound: the average absolute value of `gramPoly N k` on `D_N^{in}` is `≤ 1`. -/
private lemma avgAbs_gramPoly_le_one {N k : ℕ} (hN : 1 ≤ N) (hkn : k < N) :
    (1 / (N : ℝ)) * ∑ x ∈ gridIn N, |(gramPoly N k).eval x| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (gridIn N)
    (fun _ => (1 : ℝ)) (fun x => |(gramPoly N k).eval x|)
  simp only [one_mul, one_pow, Finset.sum_const, card_gridIn (by omega : 0 < N),
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnorm : ∑ x ∈ gridIn N, (gramPoly N k).eval x ^ 2 = (N : ℝ) := by
    have h := gramPoly_orthonormal hkn hkn
    simp only [↓reduceIte, gramInner_eq_avg] at h
    have hsq : ∑ x ∈ gridIn N, (gramPoly N k).eval x ^ 2 =
        ∑ x ∈ gridIn N, (gramPoly N k).eval x * (gramPoly N k).eval x :=
      Finset.sum_congr rfl fun x _ => sq _
    rw [hsq]
    field_simp [hNpos.ne'] at h
    linarith
  rw [hnorm] at hcs
  have hnn : 0 ≤ (1 / (N : ℝ)) * ∑ x ∈ gridIn N, |(gramPoly N k).eval x| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsq_le : ((1 / (N : ℝ)) * ∑ x ∈ gridIn N, |(gramPoly N k).eval x|) ^ 2 ≤ 1 := by
    rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    nlinarith
  nlinarith

/-- Case B (`14 * n < 15 * k`) of the analytic core inequality for Theorem 2, proved via the
discrete Carlson bound with weight parameter `a = (19 / 25) * (n^2 - k^2) / n^2`. -/
private lemma theorem2_analytic_caseB {n k : ℕ} (hkn : k < n) (hcase : 14 * n < 15 * k) :
    ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x|) ^ 2 ≤
      (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) *
        (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) := by
  have hN : 1 ≤ n + 1 := by omega
  have hkn1 : k < n + 1 := by omega
  have hk15 : 15 ≤ k := by omega
  have hn16 : 16 ≤ n := by omega
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set y2 : ℝ := ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2
  have hy2_pos : 0 < y2 := by
    have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    have : 0 < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
    dsimp only [y2]; positivity
  set a : ℝ := (19 / 25 : ℝ) * y2
  have ha_pos : 0 < a := by positivity
  have hcarl := avgAbs_gramPoly_sq_le hN hkn1 ha_pos
  have hEx2_le : gramInner (n + 1) (X * gramPoly (n + 1) k) (X * gramPoly (n + 1) k) ≤ a := by
    have hgi := gramInner_X_mul_gramPoly_sq (n := n + 1) (d := k) (by omega) (by omega)
    rw [hgi]
    have hterm_eq : ∀ d : ℕ, 1 ≤ d → d < n + 1 →
        (2 * gramAlpha (n + 1) (d - 1))⁻¹ ^ 2 =
          ((d : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2 - 1)) *
            ((((n + 1 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      intro d hd1 hdn
      rw [← one_div, gramAlpha_formula, Nat.sub_add_cancel hd1, div_pow, one_pow, mul_pow, mul_pow,
        div_pow]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have h1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 / 4 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith
      have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2 := by
        have : (d : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hdn
        nlinarith
      rw [Real.sq_sqrt (div_nonneg h1.le h2.le)]
      have hne1 : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : (4 : ℝ) * (d : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      have hne4 : ((n + 1 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2 ≠ 0 := h2.ne'
      have hne5 : (d : ℝ) ^ 2 - 1 / 4 ≠ 0 := h1.ne'
      field_simp
      ring
    have h1 : (2 * gramAlpha (n + 1) k)⁻¹ ^ 2 =
        (((k + 1 : ℕ) : ℝ) ^ 2 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) *
          ((((n + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simpa using hterm_eq (k + 1) (by omega) (by omega)
    have h2 : (2 * gramAlpha (n + 1) (k - 1))⁻¹ ^ 2 =
        ((k : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2 - 1)) *
          ((((n + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      hterm_eq k (by omega) (by omega)
    rw [h1, h2]
    have hcoeff_le : ∀ d : ℕ, 15 ≤ d →
        (d : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2 - 1) ≤ (101 : ℝ) / 400 := by
      intro d hd
      have hd' : (15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have hfac1 : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ n + 1)
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      positivity
    have hfac2 : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n + 1)
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
      positivity
    have hsum_le := add_le_add
      (mul_le_mul_of_nonneg_right (hcoeff_le (k + 1) (by omega)) hfac1)
      (mul_le_mul_of_nonneg_right (hcoeff_le k hk15) hfac2)
    refine hsum_le.trans ?_
    dsimp only [a, y2]
    rw [← mul_add, ← add_div, mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly :
        101 * (2 * ((n + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ 2 ≤
          304 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      set u : ℝ := (k : ℝ) - 15
      set v : ℝ := (n : ℝ) - (k : ℝ) - 1
      have hu : 0 ≤ u := by
        have : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk15
        linarith
      have hv : 0 ≤ v := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      have hk_eq : (k : ℝ) = u + 15 := by ring
      have hn_eq : (n : ℝ) = u + v + 16 := by ring
      push_cast
      rw [hk_eq, hn_eq]
      have hdiff :
          304 * ((u + v + 16) ^ 2 - (u + 15) ^ 2) * (u + v + 16 + 1) ^ 2 -
            101 * (2 * (u + v + 16 + 1) ^ 2 - (u + 15) ^ 2 - (u + 15 + 1) ^ 2) *
              (u + v + 16) ^ 2 =
          215504 + 1060096 * v + 146747 * v ^ 2 + 6732 * v ^ 3 + 102 * v ^ 4 +
            27488 * u + 183798 * u * v + 17338 * u * v ^ 2 + 408 * u * v ^ 3 +
            907 * u ^ 2 + 10608 * u ^ 2 * v + 510 * u ^ 2 * v ^ 2 +
            2 * u ^ 3 + 204 * u ^ 3 * v := by ring
      have hnonneg :
          0 ≤ 215504 + 1060096 * v + 146747 * v ^ 2 + 6732 * v ^ 3 + 102 * v ^ 4 +
            27488 * u + 183798 * u * v + 17338 * u * v ^ 2 + 408 * u * v ^ 3 +
            907 * u ^ 2 + 10608 * u ^ 2 * v + 510 * u ^ 2 * v ^ 2 +
            2 * u ^ 3 + 204 * u ^ 3 * v := by positivity
      linarith
    linarith
  have hfactor_nonneg :
      0 ≤ Real.pi / (2 * Real.sqrt a) - 1 / (1 + a) + 1 / (((n + 1 : ℕ) : ℝ) * a) := by
    have h1 : (0 : ℝ) < (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1), (1 / (a + x ^ 2)) :=
      mul_pos (by positivity) (Finset.sum_pos (fun _ _ => by positivity)
        (by rw [Finset.nonempty_iff_ne_empty]; intro h
            have := card_gridIn (by omega : 0 < n + 1); rw [h, Finset.card_empty] at this; omega))
    linarith [gridIn_sum_inv_add_sq_le hN ha_pos]
  have hcarl2 :
      ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x|) ^ 2 ≤
        Real.pi * Real.sqrt a - 2 * a / (1 + a) + 2 / ((n + 1 : ℕ) : ℝ) := by
    refine hcarl.trans ?_
    have hmul := mul_le_mul_of_nonneg_left (show a + gramInner (n + 1) (X * gramPoly (n + 1) k)
      (X * gramPoly (n + 1) k) ≤ 2 * a by linarith) hfactor_nonneg
    refine hmul.trans_eq ?_
    set sa : ℝ := Real.sqrt a
    have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hne1 : sa ≠ 0 := by positivity
    have hne2 : a ≠ 0 := ha_pos.ne'
    have hne3 : (1 + a) ≠ 0 := by positivity
    have hne4 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hterm1 : (Real.pi / (2 * sa)) * (2 * a) = Real.pi * sa := by
      rw [← hsa_sq]; field_simp
    have hterm2 : (1 / (1 + a)) * (2 * a) = 2 * a / (1 + a) := by ring
    have hterm3 : (1 / (((n + 1 : ℕ) : ℝ) * a)) * (2 * a) = 2 / ((n + 1 : ℕ) : ℝ) := by
      field_simp
    calc
      (Real.pi / (2 * sa) - 1 / (1 + a) + 1 / (((n + 1 : ℕ) : ℝ) * a)) * (2 * a)
        = (Real.pi / (2 * sa)) * (2 * a) - (1 / (1 + a)) * (2 * a) +
            (1 / (((n + 1 : ℕ) : ℝ) * a)) * (2 * a) := by ring
      _ = Real.pi * sa - 2 * a / (1 + a) + 2 / ((n + 1 : ℕ) : ℝ) := by
          rw [hterm1, hterm2, hterm3]
  have htail_le : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 * a / (1 + a) := by
    have hy2_lo : (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ y2 := by
      dsimp only [y2]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hkn1' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith
    have hy2_hi : y2 ≤ 29 / 225 := by
      dsimp only [y2]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h14 : 14 * (n : ℝ) < 15 * (k : ℝ) := by exact_mod_cast hcase
      nlinarith
    have ha_hi : a ≤ 1 / 10 := by dsimp only [a]; linarith
    have h1a : 1 + a ≤ 11 / 10 := by linarith
    have hstep1 : (2 * a) / (11 / 10 : ℝ) ≤ 2 * a / (1 + a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1a
    refine le_trans ?_ hstep1
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have hstep2 : (19 / 25 : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2) ≤ a :=
      mul_le_mul_of_nonneg_left hy2_lo (by norm_num)
    have hpoly2 : 2 * (11 / 10 : ℝ) ≤
        2 * ((19 / 25 : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) := by
      have hn16' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      push_cast
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [show 2 * ((19 / 25 : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2)) * ((n : ℝ) + 1) =
        (38 / 25 : ℝ) * (2 * (n : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ) ^ 2 by ring,
        le_div_iff₀ hn2_pos]
      nlinarith
    have hstep3 :
        2 * ((19 / 25 : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) ≤
          2 * a * ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep2 (by norm_num)) hN_pos.le
    linarith
  have hden_le : Real.pi * Real.sqrt a - 2 * a / (1 + a) + 2 / ((n + 1 : ℕ) : ℝ) ≤
      Real.pi * Real.sqrt (19 / 25 : ℝ) * Real.sqrt y2 := by
    have hsq_a : Real.sqrt a = Real.sqrt (19 / 25 : ℝ) * Real.sqrt y2 :=
      Real.sqrt_mul (by norm_num) y2
    rw [hsq_a]
    linarith
  refine (hcarl2.trans hden_le).trans ?_
  have hW61 : (61 : ℝ) / 62 ≤ (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk15
    linarith
  have hratio : (32 : ℝ) / 17 ≤ ((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hN_pos]
    have : 32 * (n + 1) ≤ (n + k + 1) * 17 := by omega
    exact_mod_cast this
  have hcoeff : Real.sqrt (19 / 25 : ℝ) ≤ (1 / 2 : ℝ) * ((61 : ℝ) / 62) * ((32 : ℝ) / 17) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hprod : (1 / 2 : ℝ) * ((61 : ℝ) / 62) * ((32 : ℝ) / 17) ≤
      (1 / 2 : ℝ) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) *
        (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hW61 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact mul_le_mul h1 hratio (by positivity) (by positivity)
  calc
    Real.pi * Real.sqrt (19 / 25 : ℝ) * Real.sqrt y2
      ≤ Real.pi * ((1 / 2 : ℝ) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) *
          (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) * Real.sqrt y2 := by
        gcongr; exact hcoeff.trans hprod
    _ = _ := by ring

/-- Core numeric inequality for Theorem 2 (`2 ≤ k < n`): the Gram-dual advantage beats
`boundFun n k` with literal constant `1`. -/
private lemma theorem2_analytic_core {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x|) ^ 2 ≤
      (1 / wallisInvProd k) * (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) := by
  have hN : 1 ≤ n + 1 := by omega
  have hkn1 : k < n + 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hv_inv : 1 / wallisInvProd k = Real.Wallis.W k := by
    rw [wallisInvProd_eq_inv_wallis, one_div, inv_inv]
  have hW_lb := wallis_W_ge_pi_div_two_mul (by omega : 1 ≤ k)
  have hy2_pos : 0 < ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    have : 0 < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
    positivity
  set y2 : ℝ := ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2
  set num_sq : ℝ :=
    (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) *
      (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * Real.sqrt y2
  have hnum_le : num_sq ≤
      (1 / wallisInvProd k) * (((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * Real.sqrt y2 := by
    rw [hv_inv]
    dsimp only [num_sq]
    gcongr
  refine le_trans ?_ hnum_le
  by_cases hcase : 15 * k ≤ 14 * n
  · -- Case A: `15 * k ≤ 14 * n` — Cauchy-Schwarz (`avgAbs ≤ 1`) suffices!
    have havg1 : ((1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x|) ^ 2 ≤ 1 := by
      have h1 := avgAbs_gramPoly_le_one hN hkn1
      have h0 : 0 ≤ (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x| :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      nlinarith
    refine havg1.trans ?_
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hW910 : (9 : ℝ) / 10 ≤ (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    by_cases hA1 : 2 * k ≤ n
    · have hratio : (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [one_le_div hN_pos]; exact_mod_cast (by omega : n + 1 ≤ n + k + 1)
      have hy2_ge : (3 : ℝ) / 4 ≤ y2 := by
        dsimp only [y2]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA1
        nlinarith
      have hsq : (8 : ℝ) / 10 ≤ Real.sqrt y2 := by
        rw [Real.le_sqrt (by norm_num) hy2_pos.le]; linarith
      have h1 : (3.1415 / 2) * ((9 : ℝ) / 10) * 1 * ((8 : ℝ) / 10) ≤ num_sq := by
        dsimp only [num_sq]
        have hpa : (3.1415 / 2 : ℝ) * ((9 : ℝ) / 10) ≤
            (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
          mul_le_mul (by linarith) hW910 (by positivity) (by positivity)
        have hpb := mul_le_mul hpa hratio (by positivity) (by positivity)
        exact mul_le_mul hpb hsq (by positivity) (by positivity)
      linarith
    · by_cases hA2 : 4 * k ≤ 3 * n
      · have hratio : (3 : ℝ) / 2 ≤ ((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hN_pos]
          have : 3 * (n + 1) ≤ (n + k + 1) * 2 := by omega
          exact_mod_cast this
        have hy2_ge : (7 : ℝ) / 16 ≤ y2 := by
          dsimp only [y2]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : 4 * (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hA2
          nlinarith
        have hsq : (6 : ℝ) / 10 ≤ Real.sqrt y2 := by
          rw [Real.le_sqrt (by norm_num) hy2_pos.le]; linarith
        have h1 : (3.1415 / 2) * ((9 : ℝ) / 10) * ((3 : ℝ) / 2) * ((6 : ℝ) / 10) ≤ num_sq := by
          dsimp only [num_sq]
          have hpa : (3.1415 / 2 : ℝ) * ((9 : ℝ) / 10) ≤
              (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
            mul_le_mul (by linarith) hW910 (by positivity) (by positivity)
          have hpb := mul_le_mul hpa hratio (by positivity) (by positivity)
          exact mul_le_mul hpb hsq (by positivity) (by positivity)
        linarith
      · by_cases hA3 : 10 * k ≤ 9 * n
        · have hratio : (5 : ℝ) / 3 ≤ ((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hN_pos]
            have : 5 * (n + 1) ≤ (n + k + 1) * 3 := by omega
            exact_mod_cast this
          have hy2_ge : (19 : ℝ) / 100 ≤ y2 := by
            dsimp only [y2]
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : 10 * (k : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hA3
            nlinarith
          have hsq : (43 : ℝ) / 100 ≤ Real.sqrt y2 := by
            rw [Real.le_sqrt (by norm_num) hy2_pos.le]; linarith
          have h1 : (3.1415 / 2) * ((9 : ℝ) / 10) * ((5 : ℝ) / 3) * ((43 : ℝ) / 100) ≤ num_sq := by
            dsimp only [num_sq]
            have hpa : (3.1415 / 2 : ℝ) * ((9 : ℝ) / 10) ≤
                (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
              mul_le_mul (by linarith) hW910 (by positivity) (by positivity)
            have hpb := mul_le_mul hpa hratio (by positivity) (by positivity)
            exact mul_le_mul hpb hsq (by positivity) (by positivity)
          linarith
        · have hW41 : (41 : ℝ) / 42 ≤ (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 10 ≤ k)
            linarith
          have hratio : (11 : ℝ) / 6 ≤ ((n + k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hN_pos]
            have : 11 * (n + 1) ≤ (n + k + 1) * 6 := by omega
            exact_mod_cast this
          have hy2_ge : (29 : ℝ) / 225 ≤ y2 := by
            dsimp only [y2]
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : 15 * (k : ℝ) ≤ 14 * (n : ℝ) := by exact_mod_cast hcase
            nlinarith
          have hsq : (359 : ℝ) / 1000 ≤ Real.sqrt y2 := by
            rw [Real.le_sqrt (by norm_num) hy2_pos.le]; linarith
          have h1 :
              (3.1415 / 2) * ((41 : ℝ) / 42) * ((11 : ℝ) / 6) * ((359 : ℝ) / 1000) ≤ num_sq := by
            dsimp only [num_sq]
            have hpa : (3.1415 / 2 : ℝ) * ((41 : ℝ) / 42) ≤
                (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
              mul_le_mul (by linarith) hW41 (by positivity) (by positivity)
            have hpb := mul_le_mul hpa hratio (by positivity) (by positivity)
            exact mul_le_mul hpb hsq (by positivity) (by positivity)
          linarith
  · exact theorem2_analytic_caseB hkn (by omega)

/-- **Theorem 2**: For every $1 \le k < n$, there exist a statistical test
$T : \{0, 1\}^k \to \{0, 1\}$ (namely $k$-bit parity) and a pair of symmetric $(k - 1)$-wise
indistinguishable distributions $\mu, \nu$ over $\{0, 1\}^n$ such that on every $k$-element
subset $S \subseteq [n]$ (with any indexing $e : \mathrm{Fin}\, k \simeq S$), the reconstruction
advantage of $T$ is at least $B(n, k)$ with literal constant $1$ and zero polynomial loss. -/
theorem theorem2_lower_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (T : BitString k → Bool) (μ ν : PMF (BitString n)),
      IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
      ∀ (S : Finset (Fin n)) (e : Fin k ≃ S),
        boundFun n k ≤
          boolAdvantage μ ν (fun x => T (fun i => x (e i).1)) := by
  have hn : 0 < n := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · -- Base case `k = 1`: point masses on all-ones and all-zeros give advantage `1 ≥ B(n, 1)`.
    refine ⟨parityTest 1, PMF.pure (fun _ => true), PMF.pure (fun _ => false),
      ?_, ?_, isIndistinguishable_zero _ _, ?_⟩
    · intro x y hxy
      have h1 : (x = fun _ => true) ↔ (y = fun _ => true) := by
        have hw : ∀ z : BitString n, (z = fun _ => true) ↔ weight z = n := fun z => by
          constructor
          · rintro rfl; simp [weight]
          · intro hz
            have hfilt : Finset.univ.filter (fun i : Fin n => z i = true) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa [weight] using hz)
            funext i
            have hi : i ∈ Finset.univ.filter (fun j : Fin n => z j = true) :=
              hfilt.symm ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
        rw [hw, hw, hxy]
      simp [PMF.pure_apply, h1]
    · intro x y hxy
      have h1 : (x = fun _ => false) ↔ (y = fun _ => false) := by
        have hw : ∀ z : BitString n, (z = fun _ => false) ↔ weight z = 0 := fun z => by
          constructor
          · rintro rfl; simp [weight]
          · intro hz
            rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
            funext i
            cases hzi : z i
            · rfl
            · exact (hz (Finset.mem_univ i) hzi).elim
        rw [hw, hw, hxy]
      simp [PMF.pure_apply, h1]
    · intro S e
      have hadv :
          boolAdvantage (PMF.pure (fun _ => true)) (PMF.pure (fun _ => false))
            (fun x => parityTest 1 (fun i => x (e i).1)) = 1 := by
        have h1 : pmfExpect (PMF.pure (fun _ : Fin n => true))
            (fun x => bitVal ℝ (parityTest 1 (fun i => x (e i).1))) = 1 := by
          rw [pmfExpect_eq_sum, Finset.sum_eq_single (fun _ : Fin n => true)]
          · simp [PMF.pure_apply, parityTest, weight, bitVal]
          · intro b _ hb; simp [PMF.pure_apply, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : pmfExpect (PMF.pure (fun _ : Fin n => false))
            (fun x => bitVal ℝ (parityTest 1 (fun i => x (e i).1))) = 0 := by
          rw [pmfExpect_eq_sum, Finset.sum_eq_single (fun _ : Fin n => false)]
          · simp [PMF.pure_apply, parityTest, weight, bitVal]
          · intro b _ hb; simp [PMF.pure_apply, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [boolAdvantage_eq_abs_sub, h1, h2]
        norm_num
      rw [hadv]
      have hsq : boundFun n 1 ^ 2 ≤ 1 := by
        rw [boundFun_formula]
        have hnk_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hnpk_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [div_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hnk_pos.le, ← Real.rpow_mul hnpk_pos.le]
        have he1 : ((n - 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) := by push_cast; ring
        have he2 : ((n + 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, div_le_one (by positivity)]
        have h1 : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) =
            (((n : ℝ) ^ 2 - 1) ^ (n - 1)) * ((n : ℝ) + 1) ^ 2 := by
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hadd : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
          rw [hsub, hadd, show n + 1 = (n - 1) + 2 by omega, pow_add, ← mul_assoc, ← mul_pow]
          congr 1; congr 1; ring
        have hnn_n2 : 0 ≤ (n : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          nlinarith
        have h2 : ((n : ℝ) ^ 2 - 1) ^ (n - 1) ≤ ((n : ℝ) ^ 2) ^ (n - 1) :=
          pow_le_pow_left₀ hnn_n2 (by linarith) _
        have h3 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have h4 :
            ((n : ℝ) ^ 2) ^ (n - 1) * (2 * (n : ℝ)) ^ 2 = ((2 : ℝ) ^ 1 * (n : ℝ) ^ n) ^ 2 := by
          rw [← pow_mul, mul_pow, mul_pow, pow_one, ← pow_mul]
          have hpow_n : (n : ℝ) ^ (2 * (n - 1)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (n * 2) := by
            rw [← pow_add]; congr 1; omega
          calc
            (n : ℝ) ^ (2 * (n - 1)) * (2 ^ 2 * (n : ℝ) ^ 2)
              = 2 ^ 2 * ((n : ℝ) ^ (2 * (n - 1)) * (n : ℝ) ^ 2) := by ring
            _ = 2 ^ 2 * (n : ℝ) ^ (n * 2) := by rw [hpow_n]
        calc
          ((n - 1 : ℕ) : ℝ) ^ (n - 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1)
            = ((n : ℝ) ^ 2 - 1) ^ (n - 1) * ((n : ℝ) + 1) ^ 2 := h1
          _ ≤ ((n : ℝ) ^ 2) ^ (n - 1) * (2 * (n : ℝ)) ^ 2 :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ 1 * (n : ℝ) ^ n) ^ 2 := h4
      nlinarith [boundFun_pos hkn]
  · -- General case `2 ≤ k < n`: explicit Gram-polynomial dual distributions tested by parity
    have hkn1 : k < n + 1 := by omega
    let d : ℕ → ℝ := fun h => (gramPoly (n + 1) k).eval (gridInPt (n + 1) (n - h))
    have hsum_d_zero : ∑ h ∈ Finset.range (n + 1), d h = 0 := by
      have horth := gramPoly_orthonormal (n := n + 1) (i := 0) (j := k) (by omega) hkn1
      have hk0 : (0 : ℕ) ≠ k := by omega
      rw [gramPoly_zero (by omega)] at horth
      simp only [hk0, ↓reduceIte, gramInner_eq_avg, eval_one, one_mul] at horth
      have hgrid :
          ∑ x ∈ gridIn (n + 1), (gramPoly (n + 1) k).eval x =
            ∑ h ∈ Finset.range (n + 1), d h := by
        rw [gridIn_eq_image,
          Finset.sum_image (fun i _ j _ hij => gridInPt_injective (by omega) hij)]
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
        · intro h hh; rw [Finset.mem_range] at hh
          exact ⟨n - h, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi
          simp only [d, Nat.sub_sub_self (by omega : i ≤ n)]
      rw [hgrid] at horth
      have hne : (1 / ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp horth).resolve_left hne
    have hsum_abs_eq :
        ∑ h ∈ Finset.range (n + 1), |d h| =
          ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x| := by
      rw [gridIn_eq_image, Finset.sum_image (fun i _ j _ hij => gridInPt_injective (by omega) hij)]
      refine Finset.sum_bij (fun h _ => n - h) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_range] at hh ⊢; omega
      · intro h1 hh1 h2 hh2 heq; rw [Finset.mem_range] at hh1 hh2; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro h _; rfl
    set Z : ℝ := (1 / 2) * ∑ h ∈ Finset.range (n + 1), |d h|
    have hZ_pos : 0 < Z := by
      have hsum_pos : 0 < ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x| := by
        by_contra hle
        push Not at hle
        have h0 : ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x| = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hall0 : ∀ x ∈ gridIn (n + 1), (gramPoly (n + 1) k).eval x = 0 := fun x hx =>
          abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h0 x hx)
        have hnorm := gramPoly_orthonormal hkn1 hkn1
        simp only [↓reduceIte, gramInner_eq_avg] at hnorm
        have hzero : (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1),
            (gramPoly (n + 1) k).eval x * (gramPoly (n + 1) k).eval x = 0 := by
          rw [Finset.sum_eq_zero fun x hx => by rw [hall0 x hx, mul_zero], mul_zero]
        linarith
      dsimp only [Z]
      rw [hsum_abs_eq]; positivity
    have hpos_sum : ∑ h ∈ Finset.range (n + 1), max (d h) 0 = Z := by
      have hdecomp : ∀ h, max (d h) 0 = (|d h| + d h) / 2 := fun h => by
        rcases le_total (d h) 0 with hle | hge
        · rw [max_eq_right hle, abs_of_nonpos hle]; ring
        · rw [max_eq_left hge, abs_of_nonneg hge]; ring
      simp_rw [hdecomp]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_d_zero, add_zero]
      dsimp only [Z]; ring
    have hneg_sum : ∑ h ∈ Finset.range (n + 1), max (-d h) 0 = Z := by
      have hdecomp : ∀ h, max (-d h) 0 = (|d h| - d h) / 2 := fun h => by
        rcases le_total (d h) 0 with hle | hge
        · rw [max_eq_left (by linarith), abs_of_nonpos hle]; ring
        · rw [max_eq_right (by linarith), abs_of_nonneg hge]; ring
      simp_rw [hdecomp]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum_d_zero, sub_zero]
      dsimp only [Z]; ring
    have hm1_sum : ∑ h ∈ Finset.range (n + 1), max (d h) 0 / Z = 1 := by
      rw [← Finset.sum_div, hpos_sum, div_self hZ_pos.ne']
    have hm2_sum : ∑ h ∈ Finset.range (n + 1), max (-d h) 0 / Z = 1 := by
      rw [← Finset.sum_div, hneg_sum, div_self hZ_pos.ne']
    let μ := symmetricPMFOfLayer (fun h => max (d h) 0 / Z)
      (fun h _ => div_nonneg (le_max_right _ _) hZ_pos.le) hm1_sum
    let ν := symmetricPMFOfLayer (fun h => max (-d h) 0 / Z)
      (fun h _ => div_nonneg (le_max_right _ _) hZ_pos.le) hm2_sum
    have hμsym : IsSymmetricPMF μ := isSymmetricPMF_symmetricPMFOfLayer _ _ _
    have hνsym : IsSymmetricPMF ν := isSymmetricPMF_symmetricPMFOfLayer _ _ _
    have hdiff_layer : ∀ f : BitString n → ℝ,
        signedAdvantage μ ν f =
          (∑ h ∈ Finset.range (n + 1), d h * layerAverage f h) / Z := by
      intro f
      rw [signedAdvantage_eq_sub, pmfExpect_symmetricPMFOfLayer, pmfExpect_symmetricPMFOfLayer,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hsub : max (d h) 0 - max (-d h) 0 = d h := by
        rcases le_total (d h) 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
      calc
        max (d h) 0 / Z * layerAverage f h - max (-d h) 0 / Z * layerAverage f h
          = (max (d h) 0 - max (-d h) 0) * layerAverage f h / Z := by ring
        _ = d h * layerAverage f h / Z := by rw [hsub]
    have hind : IsIndistinguishable (k - 1) μ ν := by
      rw [isIndistinguishable_iff_expect_lowDegree]
      intro p hp
      have hadv0 : signedAdvantage μ ν p = 0 := by
        rw [hdiff_layer]
        obtain ⟨r, hr_deg, hr_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hp
        let q : ℝ[X] := r.comp (C (((n + 1 : ℕ) : ℝ) / 2) * (1 - X) - C (1 / 2 : ℝ))
        have hq_deg : q.natDegree < k := by
          have hlin :
              (C (((n + 1 : ℕ) : ℝ) / 2) * (1 - X) - C (1 / 2 : ℝ) : ℝ[X]).natDegree = 1 := by
            have h : C (((n + 1 : ℕ) : ℝ) / 2) * (1 - X) - C (1 / 2 : ℝ) =
                C (-(((n + 1 : ℕ) : ℝ) / 2)) * X + C (((n + 1 : ℕ) : ℝ) / 2 - 1 / 2) := by
              simp [map_neg, map_sub]; ring
            rw [h]
            have h1 : (C (-(((n + 1 : ℕ) : ℝ) / 2)) * X : ℝ[X]).natDegree = 1 :=
              natDegree_C_mul_X _ (neg_ne_zero.mpr (by positivity))
            have hlt : (C (((n + 1 : ℕ) : ℝ) / 2 - 1 / 2) : ℝ[X]).natDegree <
                (C (-(((n + 1 : ℕ) : ℝ) / 2)) * X : ℝ[X]).natDegree := by
              rw [natDegree_C, h1]; exact zero_lt_one
            rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1]
          have hle : q.natDegree ≤ k - 1 := by rw [natDegree_comp, hlin, mul_one]; exact hr_deg
          omega
        have horth := gramInner_gramPoly_eq_zero_of_natDegree_lt hkn1 q hq_deg
        have hsum_eq :
            ∑ h ∈ Finset.range (n + 1), d h * layerAverage p h =
              ∑ x ∈ gridIn (n + 1), (gramPoly (n + 1) k).eval x * q.eval x := by
          rw [gridIn_eq_image,
            Finset.sum_image (fun i _ j _ hij => gridInPt_injective (by omega) hij)]
          refine Finset.sum_bij (fun h _ => n - h) ?_ ?_ ?_ ?_
          · intro h hh; rw [Finset.mem_range] at hh ⊢; omega
          · intro h1 hh1 h2 hh2 heq; rw [Finset.mem_range] at hh1 hh2; omega
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro h hh
            have hhn : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
            have harg : (((n + 1 : ℕ) : ℝ) / 2) * (1 - gridInPt (n + 1) (n - h)) - 1 / 2 =
                (h : ℝ) := by
              simp only [gridInPt_apply]
              rw [Nat.cast_sub hhn]
              have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast; field_simp; ring
            have hqeval : q.eval (gridInPt (n + 1) (n - h)) = layerAverage p h := by
              simp only [q, eval_comp, eval_sub, eval_mul, eval_C, eval_one, eval_X, harg]
              exact hr_avg h (by simpa using hhn)
            rw [hqeval]
        rw [hsum_eq]
        have hzero : ∑ x ∈ gridIn (n + 1), (gramPoly (n + 1) k).eval x * q.eval x = 0 := by
          simp only [gramInner_eq_avg] at horth
          exact (mul_eq_zero.mp horth).resolve_left (by positivity)
        rw [hzero, zero_div]
      exact sub_eq_zero.mp hadv0
    refine ⟨parityTest k, μ, ν, hμsym, hνsym, hind, ?_⟩
    intro S e
    have hadv_chi :
        boolAdvantage μ ν (fun x => parityTest k (fun i => x (e i).1)) =
          |signedAdvantage μ ν (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x)))| /
            2 := by
      rw [boolAdvantage_eq_abs_sub,
        pmfExpect_parityTest_eq_symmChiPoly hn hkn.le S e hμsym,
        pmfExpect_parityTest_eq_symmChiPoly hn hkn.le S e hνsym,
        signedAdvantage_eq_sub]
      have h1 :
          (1 - pmfExpect μ (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x)))) / 2 -
          (1 - pmfExpect ν (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x)))) / 2 =
          -(pmfExpect μ (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x))) -
            pmfExpect ν (fun x => (symmChiPoly n k).eval (weightToGrid n (weight x)))) / 2 := by
        ring
      rw [h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hadv_chi, hdiff_layer]
    set s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
    have hs_pos : 0 < s := by positivity
    let chi_sc : ℝ[X] := (symmChiPoly n k).comp (C s * X)
    have hchi_deg_coeff := symmChiPoly_deg_and_coeff hn hkn.le
    have hsum_chi :
        ∑ h ∈ Finset.range (n + 1),
          d h * layerAverage (fun x : BitString n =>
            (symmChiPoly n k).eval (weightToGrid n (weight x))) h =
        ((n + 1 : ℕ) : ℝ) * gramInner (n + 1) chi_sc (gramPoly (n + 1) k) := by
      have hlayer_chi : ∀ h ∈ Finset.range (n + 1),
          layerAverage (fun x : BitString n =>
            (symmChiPoly n k).eval (weightToGrid n (weight x))) h =
          chi_sc.eval (gridInPt (n + 1) (n - h)) := by
        intro h hh
        have hhn : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        have hne : (Finset.univ.filter (fun x : BitString n => weight x = h)).Nonempty := by
          rw [← Finset.card_pos, card_filter_weight_eq, Fintype.card_fin]
          exact Nat.choose_pos hhn
        rw [layerAverage, Finset.expect_eq_sum_div_card]
        have hconst :
            ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
              (symmChiPoly n k).eval (weightToGrid n (weight x)) =
            ((Finset.univ.filter (fun x : BitString n => weight x = h)).card : ℝ) *
              (symmChiPoly n k).eval (weightToGrid n h) := by
          have h1 :
              ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
                (symmChiPoly n k).eval (weightToGrid n (weight x)) =
              ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
                (symmChiPoly n k).eval (weightToGrid n h) :=
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
          rw [h1, Finset.sum_const, nsmul_eq_mul]
        rw [hconst, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
        simp only [chi_sc, eval_comp, eval_mul, eval_C, eval_X]
        congr 1
        rw [weightToGrid_eq_gridOutPt hn hhn]
        simp only [s, gridOutPt_apply, gridInPt_apply]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [Finset.sum_congr rfl fun h hh => by rw [hlayer_chi h hh]]
      rw [gramInner_eq_avg, gridIn_eq_image,
        Finset.sum_image (fun i _ j _ hij => gridInPt_injective (by omega) hij)]
      have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← mul_assoc, mul_one_div_cancel hN0, one_mul]
      refine Finset.sum_bij (fun h _ => n - h) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_range] at hh ⊢; omega
      · intro h1 hh1 h2 hh2 heq; rw [Finset.mem_range] at hh1 hh2; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro h _; dsimp only [d]; ring
    have hgi_val :
        gramInner (n + 1) chi_sc (gramPoly (n + 1) k) =
          (1 / ((2 : ℝ) ^ k * (n ! : ℝ))) *
            Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) := by
      have hchisc_deg : chi_sc.natDegree ≤ k := by
        rw [natDegree_comp, natDegree_C_mul_X s hs_pos.ne', mul_one]; exact hchi_deg_coeff.1
      have hchisc_coeff : chi_sc.coeff k =
          s ^ k * ((n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ)) := by
        have hsum : chi_sc =
            ∑ i ∈ Finset.range ((symmChiPoly n k).natDegree + 1),
              C ((symmChiPoly n k).coeff i * s ^ i) * X ^ i := by
          dsimp only [chi_sc]
          conv_lhs => rw [(symmChiPoly n k).as_sum_range_C_mul_X_pow]
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
        rw [hsum, coeff_finset_sum_slb]
        have hlin : ∀ i ∈ Finset.range ((symmChiPoly n k).natDegree + 1),
            (C ((symmChiPoly n k).coeff i * s ^ i) * X ^ i).coeff k =
              if i = k then (symmChiPoly n k).coeff k * s ^ k else 0 := by
          intro i _
          rw [coeff_C_mul, coeff_X_pow]
          by_cases hik : i = k
          · subst hik; simp
          · have hki : k ≠ i := Ne.symm hik
            simp [hik, hki]
        rw [Finset.sum_congr rfl hlin]
        have hdeg_eq : (symmChiPoly n k).natDegree = k := by
          refine le_antisymm hchi_deg_coeff.1 ?_
          refine le_natDegree_of_ne_zero ?_
          rw [hchi_deg_coeff.2]
          positivity
        rw [hdeg_eq, Finset.sum_ite_eq' _ k]
        simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte, hchi_deg_coeff.2]
        ring
      have hrem_deg : (chi_sc - C (chi_sc.coeff k) * X ^ k).natDegree < k := by
        have hle : (chi_sc - C (chi_sc.coeff k) * X ^ k).natDegree ≤ k - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro m hm
          have hmk : k ≤ m := by omega
          rw [coeff_sub, coeff_C_mul, coeff_X_pow]
          rcases eq_or_lt_of_le hmk with rfl | hlt
          · simp
          · simp only [hlt.ne', ↓reduceIte, mul_zero, sub_zero]
            exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hchisc_deg hlt)
        omega
      have horth_rem := gramInner_gramPoly_eq_zero_of_natDegree_lt hkn1
        (chi_sc - C (chi_sc.coeff k) * X ^ k) hrem_deg
      have hdecomp : chi_sc = C (chi_sc.coeff k) * X ^ k + (chi_sc - C (chi_sc.coeff k) * X ^ k) :=
        by ring
      have hgi1 : gramInner (n + 1) chi_sc (gramPoly (n + 1) k) =
          chi_sc.coeff k * monomialGramCoeff (n + 1) k := by
        conv_lhs => rw [hdecomp]
        rw [gramInner_add_left, gramInner_C_mul_left,
          gramInner_comm (n + 1) (chi_sc - C (chi_sc.coeff k) * X ^ k) (gramPoly (n + 1) k),
          horth_rem, add_zero, monomialGramCoeff_eq_gramInner]
      rw [hgi1, hchisc_coeff, lemma7_exact hkn1]
      have hsub1 : n + 1 - k = (n - k) + 1 := by omega
      have hadd1 : n + 1 + k = (n + k) + 1 := by omega
      have hfac_add : (((n + 1 + k)! : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) := by
        rw [hadd1, Nat.factorial_succ, Nat.cast_mul]
      have hfac_sub : (((n + 1 - k)! : ℕ) : ℝ) = ((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ) := by
        rw [hsub1, Nat.factorial_succ, Nat.cast_mul]
      rw [hfac_add, hfac_sub]
      have hnk_pos : (0 : ℝ) < ((n - k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hnpk_pos : (0 : ℝ) < ((n + k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hnk1_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n + 1 - k)
      have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
      have hsqrt_comb :
          ((n - k)! : ℝ) *
            (Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
              Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ)))) =
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        conv_lhs => arg 1; rw [← Real.sqrt_sq hnk_pos.le]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        have hne1 : ((n + 1 - k : ℕ) : ℝ) ≠ 0 := hnk1_pos.ne'
        have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne3 : wallisInvProd k ≠ 0 := hv_pos.ne'
        have hne4 : ((n - k)! : ℝ) ≠ 0 := hnk_pos.ne'
        field_simp
      have hs_pow : s ^ k * (n : ℝ) ^ k / (n ! : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) =
          1 / ((2 : ℝ) ^ k * (n ! : ℝ)) := by
        simp only [s, div_pow, mul_pow]
        have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      calc
        s ^ k * ((n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ)) *
            ((1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
              Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
              Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ))))
          = (s ^ k * (n : ℝ) ^ k / (n ! : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k)) *
              (((n - k)! : ℝ) *
                (Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
                  Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                    (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ))))) := by ring
        _ = (1 / ((2 : ℝ) ^ k * (n ! : ℝ))) *
              (Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
                Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ))) := by rw [hs_pow, hsqrt_comb]
        _ = _ := by ring
    set avgAbs : ℝ := (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x ∈ gridIn (n + 1), |(gramPoly (n + 1) k).eval x|
    have havg_pos : 0 < avgAbs := by
      have : avgAbs = (2 * Z) / ((n + 1 : ℕ) : ℝ) := by
        dsimp only [avgAbs, Z]; rw [hsum_abs_eq]; ring
      rw [this]; positivity
    have hsimp :
        |((∑ h ∈ Finset.range (n + 1),
            d h * layerAverage (fun x : BitString n =>
              (symmChiPoly n k).eval (weightToGrid n (weight x))) h) / Z)| / 2 =
          gramInner (n + 1) chi_sc (gramPoly (n + 1) k) / avgAbs := by
      rw [hsum_chi]
      have hgi_pos : 0 ≤ gramInner (n + 1) chi_sc (gramPoly (n + 1) k) := by
        rw [hgi_val]; have := wallisInvProd_pos k; positivity
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hgi_pos) hZ_pos.le)]
      have hZ_eq : Z = ((n + 1 : ℕ) : ℝ) * avgAbs / 2 := by
        dsimp only [Z, avgAbs]
        rw [hsum_abs_eq]
        have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hZ_eq]
      have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have ha0 : avgAbs ≠ 0 := havg_pos.ne'
      field_simp
    rw [hsimp, hgi_val, le_div_iff₀ havg_pos]
    have hstirl := boundFun_le_sqrt_factorial_ratio hk1 hkn
    have hcore := theorem2_analytic_core hk2 hkn
    have hcore_sqrt :
        avgAbs ≤
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            ((((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) := by
      have h1 := Real.sqrt_le_sqrt hcore
      rw [Real.sqrt_sq havg_pos.le] at h1
      refine h1.trans_eq ?_
      have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
      have hy2_nonneg : 0 ≤ ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
        have : 0 ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
        positivity
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      · congr 1
        field_simp [hv_pos.ne']
      · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy2_nonneg]
        norm_num
    calc
      boundFun n k * avgAbs
        ≤ boundFun n k *
            (Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
              ((((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hcore_sqrt (boundFun_pos hkn).le
      _ = Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            (((((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) * boundFun n k) := by
          ring
      _ ≤ Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            (Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ))) :=
          mul_le_mul_of_nonneg_left hstirl (Real.sqrt_nonneg _)
      _ = _ := by ring

/-- **Theorem 2 (statistical distance form)**: For every $1 \le k < n$, there exists a pair of
symmetric $(k - 1)$-wise indistinguishable distributions $\mu, \nu$ over $\{0, 1\}^n$ whose
$k$-wise marginals have statistical distance at least $B(n, k)$ on every $k$-element subset $S$. -/
theorem theorem2_lower_bound_dist {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ μ ν : PMF (BitString n),
      IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
      ∀ S : Finset (Fin n), S.card = k → boundFun n k ≤ dist (marginal μ S) (marginal ν S) := by
  obtain ⟨T, μ, ν, hμ, hν, hind, hadv⟩ := theorem2_lower_bound hk1 hkn
  refine ⟨μ, ν, hμ, hν, hind, fun S hS => ?_⟩
  have hcard : Fintype.card (Fin k) = Fintype.card S := by simp [hS]
  let e : Fin k ≃ S := Fintype.equivOfCardEq hcard
  have h1 := hadv S e
  let TS : (S → Bool) → Bool := fun u => T (fun i => u (e i))
  have h2 : boolAdvantage μ ν (fun x => T (fun i => x (e i).1)) =
      boolAdvantage (marginal μ S) (marginal ν S) TS := by
    simp only [boolAdvantage_eq_abs_sub, marginal_eq_map, pmfExpect_map]
    rfl
  rw [h2] at h1
  exact h1.trans (boolAdvantage_le_dist (marginal μ S) (marginal ν S) TS)

/-- Witness for `## Formalization Notes` (Theorem 2 at $k = 0$): for any $n \ge 1$,
$B(n, 0) = 1$, whereas every statistical test $T : \{0, 1\}^0 \to \{0, 1\}$ is constant and has
distinguishing advantage $0 < 1$ between any two distributions on $\{0, 1\}^n$. Thus Theorem 2
requires $1 \le k < n$. -/
theorem theorem2_k_zero_counterexample {n : ℕ} (hn : 0 < n) :
    boundFun n 0 = 1 ∧
      ∀ (T : BitString 0 → Bool) (μ ν : PMF (BitString n))
        (S : Finset (Fin n)) (e : Fin 0 ≃ S),
        boolAdvantage μ ν (fun x => T (fun i => x (e i).1)) = 0 := by
  refine ⟨boundFun_zero hn, fun T μ ν S e => ?_⟩
  have hconst : ∀ x : BitString n,
      (fun i : Fin 0 => x (e i).1) = (fun i : Fin 0 => false) := fun x =>
    funext fun i => i.elim0
  have hsum1 : ∀ ρ : PMF (BitString n), ∑ x : BitString n, (ρ x).toReal = 1 := fun ρ => by
    rw [← ENNReal.toReal_one, ← ρ.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => ρ.apply_ne_top a]
  simp only [boolAdvantage_eq_abs_sub, pmfExpect_eq_sum, hconst, ← Finset.sum_mul, hsum1,
    one_mul, sub_self, abs_zero]

end Papers.lipics_stacs_2022_59
