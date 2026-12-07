module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On Power
   Values of Sum of Divisors function in Arithmetic Progressions", arXiv:2201.06939 (v2),
   https://arxiv.org/abs/2201.06939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06939.GroupThresholds
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Subgroup Subsequence Representation for Finite Abelian Groups (Lemma 2)

This module proves the subgroup subsequence representation theorem from `arXiv:2201.06939v2` for
finite nontrivial commutative groups, formalized under standard Lean axioms. The proof combines
minimal dense subgroup selection, greedy and multiplicatively weighted generating-set covers,
integer $\ell^1$-ball counting, and Fourier/character estimates on finite abelian groups.

## Main declarations

- `Papers.arxiv_2201_06939.exists_nontrivial_subgroup_sublist_prod_eq`: for any list `A` of
  nonidentity elements in a finite nontrivial commutative group `G`, there exists a nontrivial
  subgroup `H ≤ G` such that if `matomakiSubseqThreshold G ≤ A.length`, every `h ∈ H` is the
  product of a nonempty sublist of `A` with entries in `H`.
- `Papers.arxiv_2201_06939.exists_nontrivial_subgroup_sublist_prod_eq_of_le`: convenience form
  assuming `matomakiSubseqThreshold G ≤ A.length` directly among the hypotheses.

## Source correspondence

- `main.tex`, lines 126–131 (`LemmaMatomaki2`, Lemma 2): subgroup
  subsequence representation above the threshold `matomakiSubseqThreshold G`, proved via
  `exists_nontrivial_subgroup_sublist_prod_eq` and
  `exists_nontrivial_subgroup_sublist_prod_eq_of_le`.

## Formalization Notes

In `arXiv:2201.06939v2` (`main.tex`, lines 126–131, `LemmaMatomaki2`
/ Lemma 2), the statement writes "For any multiplicative group $G$" without explicitly assuming
that $G$ is finite, nontrivial, and commutative (hypotheses present in the cited source, Lemma 6
of Matomäki). As shown by `Papers.arxiv_2201_06939.exists_nonabelian_counterexample_lemma2` in
`Papers.arxiv_2201_06939.GroupThresholds`, the statement does not hold for general finite
nontrivial non-abelian groups. Here Lemma 2 is formalized under `[CommGroup G] [Fintype G]
[Nontrivial G]`, strengthening the conclusion to provide nonempty subsequences (`L ≠ []`) as needed
downstream when representing the identity element of $H$.
-/

public section

namespace Papers.arxiv_2201_06939

open scoped BigOperators ArithmeticFunction.Omega

/-! ### Trigonometric, Root-of-Unity, and Combinatorial Helpers for Repaired Lemma 2 -/

private lemma sin_ge_mul_cos_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  have hderiv : ∀ x,
      HasDerivAt (fun y => Real.sin y - y * Real.cos y) (x * Real.sin x) x := fun x => by
    have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    change HasDerivAt (fun y => Real.sin y - y * Real.cos y) _ x at h1
    convert h1 using 1; simp only [id]; ring
  have hmono : MonotoneOn (fun x => Real.sin x - x * Real.cos x) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
      (by fun_prop) (fun x _ => (hderiv x).hasDerivWithinAt) fun x hx =>
      mul_nonneg (interior_subset hx).1 (Real.sin_nonneg_of_nonneg_of_le_pi
        (interior_subset hx).1 (by linarith [(interior_subset hx).2, Real.pi_pos]))
  have hg0 := hmono ⟨le_rfl, by positivity⟩ ⟨hu0, hupi⟩ hu0
  simp only [Real.sin_zero, zero_mul, sub_zero] at hg0; linarith

private lemma abs_cos_pi_mul_le_exp {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.cos (Real.pi * t)| ≤ Real.exp (-(9 / 2) * t ^ 2) := by
  wlog ht0 : 0 ≤ t
  · simpa [mul_neg, Real.cos_neg, neg_sq] using
      this (t := -t) (by simpa [abs_neg] using ht) (by linarith)
  have ht_half : t ≤ 1 / 2 := (abs_le.mp ht).2
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)]
  have hderiv : ∀ x, HasDerivAt (fun x => Real.cos (Real.pi * x) * Real.exp ((9 / 2) * x ^ 2))
      ((9 * x * Real.cos (Real.pi * x) - Real.pi * Real.sin (Real.pi * x)) *
        Real.exp ((9 / 2) * x ^ 2)) x := fun x => by
    have hcos : HasDerivAt (fun y => Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x := by
      convert (((hasDerivAt_id x).const_mul Real.pi).cos) using 1 <;> [ext y; skip] <;> simp [id]
    have hp : HasDerivAt (fun y : ℝ => (9 / 2 : ℝ) * y ^ 2) (9 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (9 / 2 : ℝ)) using 1; ring
    have hexp : HasDerivAt (fun y => Real.exp ((9 / 2) * y ^ 2))
        (Real.exp ((9 / 2) * x ^ 2) * (9 * x)) x := hp.exp
    convert hcos.mul hexp using 1; ring
  have hanti : AntitoneOn (fun x => Real.cos (Real.pi * x) * Real.exp ((9 / 2) * x ^ 2))
      (Set.Icc 0 (1 / 2 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 2))
      (by fun_prop) (fun x _ => (hderiv x).hasDerivWithinAt) fun x hx => ?_
    have hmem := interior_subset hx
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have h1 := sin_ge_mul_cos_of_nonneg (mul_nonneg Real.pi_pos.le hmem.1)
      (by nlinarith [hmem.2, Real.pi_pos])
    have hpi_sq : 9 ≤ Real.pi ^ 2 := by have := Real.pi_gt_three; nlinarith
    have hsin_le : Real.pi ^ 2 * x * Real.cos (Real.pi * x) ≤ Real.pi * Real.sin (Real.pi * x) := by
      nlinarith [Real.pi_pos]
    have hcos_x : 0 ≤ Real.cos (Real.pi * x) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [hmem.1, Real.pi_pos], by nlinarith [hmem.2, Real.pi_pos]⟩
    have h9x : 9 * x * Real.cos (Real.pi * x) ≤ Real.pi ^ 2 * x * Real.cos (Real.pi * x) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpi_sq (mul_nonneg hmem.1 hcos_x)
    linarith
  have hf_le := hanti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_half⟩ ht0
  simp only [mul_zero, Real.cos_zero] at hf_le
  have hf_le' : Real.cos (Real.pi * t) * Real.exp ((9 / 2) * t ^ 2) ≤ 1 := by simpa [sq] using hf_le
  calc Real.cos (Real.pi * t)
      = Real.cos (Real.pi * t) * Real.exp ((9 / 2) * t ^ 2) * Real.exp (-(9 / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp (-(9 / 2) * t ^ 2) := by gcongr
    _ = Real.exp (-(9 / 2) * t ^ 2) := one_mul _

private lemma norm_one_add_cexp_half (θ : ℝ) :
    ‖(1 + Complex.exp (2 * Real.pi * Complex.I * θ)) / 2‖ = |Real.cos (Real.pi * θ)| := by
  have hsplit : Complex.exp (2 * Real.pi * Complex.I * θ) =
      Complex.exp (Real.pi * Complex.I * θ) * Complex.exp (Real.pi * Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp (Real.pi * Complex.I * θ) *
      Complex.exp (-(Real.pi * Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : (1 + Complex.exp (2 * Real.pi * Complex.I * θ)) / 2 =
      Complex.exp (Real.pi * Complex.I * θ) * ((Complex.exp (Real.pi * Complex.I * θ) +
        Complex.exp (-(Real.pi * Complex.I * θ))) / 2) := by
    rw [hsplit]
    calc (1 + Complex.exp (Real.pi * Complex.I * θ) * Complex.exp (Real.pi * Complex.I * θ)) / 2
        = (Complex.exp (Real.pi * Complex.I * θ) * Complex.exp (-(Real.pi * Complex.I * θ)) +
            Complex.exp (Real.pi * Complex.I * θ) * Complex.exp (Real.pi * Complex.I * θ)) / 2 := by
          rw [hinv]
      _ = _ := by ring
  have hcos : (Complex.exp (Real.pi * Complex.I * θ) +
      Complex.exp (-(Real.pi * Complex.I * θ))) / 2 = (Real.cos (Real.pi * θ) : ℂ) := by
    have hpe : Complex.exp (Real.pi * Complex.I * θ) =
        Complex.cos ((Real.pi * θ : ℝ) : ℂ) + Complex.sin ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      convert Complex.exp_mul_I ((Real.pi * θ : ℝ) : ℂ) using 2; push_cast; ring
    have hme : Complex.exp (-(Real.pi * Complex.I * θ)) =
        Complex.cos ((-(Real.pi * θ) : ℝ) : ℂ) +
          Complex.sin ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      convert Complex.exp_mul_I ((-(Real.pi * θ) : ℝ) : ℂ) using 2; push_cast; ring
    rw [hpe, hme, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring
  have hnorm1 : ‖Complex.exp (Real.pi * Complex.I * θ)‖ = 1 := by
    rw [show Complex.exp (Real.pi * Complex.I * θ) =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [h1, hcos, norm_mul, hnorm1, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma exists_balanced_phase_int {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ^ n = 1) :
    ∃ a : ℤ, |2 * a| ≤ n ∧
      z = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) ∧ (a = 0 ↔ z = 1) := by
  have : NeZero n := ⟨by omega⟩
  have hmem : Units.mk0 z (fun h0 => by simp [h0, zero_pow (by omega : n ≠ 0)] at hz) ∈
      rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]; exact hz
  obtain ⟨i, hi_lt, hi_eq⟩ := (Complex.mem_rootsOfUnity n _).mp hmem
  change Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) / (n : ℂ))) = z at hi_eq
  have hi_zero_of_z : z = 1 → i = 0 := fun hz1 => by
    rw [← hi_eq] at hz1
    have hdvd : n ∣ i := by
      rw [← Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega : n ≠ 0)]
      convert hz1 using 2; ring
    exact Nat.eq_zero_of_dvd_of_lt hdvd hi_lt
  by_cases h2i : 2 * i ≤ n
  · refine ⟨(i : ℤ), by rw [abs_of_nonneg (by omega)]; omega,
      by rw [← hi_eq]; push_cast; congr 1; ring,
      ⟨fun ha => by rw [← hi_eq]; simp [show i = 0 by omega],
       fun hz1 => by have := hi_zero_of_z hz1; omega⟩⟩
  · refine ⟨(i : ℤ) - (n : ℤ), by rw [abs_of_nonpos (by omega)]; omega, ?_,
      ⟨fun ha => by omega, fun hz1 => by have := hi_zero_of_z hz1; omega⟩⟩
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - (n : ℤ) : ℤ) : ℂ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) / (n : ℂ)) - 2 * Real.pi * Complex.I) := by
      congr 1; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]; push_cast; ring
    rw [hexp_eq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hi_eq]

private def sublistOfChoice {α : Type*} : (xs : List α) → (Fin xs.length → Bool) → List α
  | [], _ => []
  | x :: xs, c =>
    if c 0 then x :: sublistOfChoice xs (fun i => c i.succ)
    else sublistOfChoice xs (fun i => c i.succ)

private lemma sublistOfChoice_sublist {α : Type*} (xs : List α) (c : Fin xs.length → Bool) :
    (sublistOfChoice xs c).Sublist xs := by
  induction xs with
  | nil => simp [sublistOfChoice]
  | cons x xs ih =>
    simp only [sublistOfChoice]; split_ifs <;> [exact (ih _).cons_cons x; exact (ih _).cons x]

private lemma sum_char_sublistOfChoice {H : Type*} [CommGroup H] [Finite H]
    (xs : List H) (ψ : AddChar (Additive H) ℂ) :
    (∑ c : Fin xs.length → Bool, ψ (Additive.ofMul (sublistOfChoice xs c).prod)) =
      ∏ i : Fin xs.length, (1 + ψ (Additive.ofMul (xs.get i))) := by
  classical
  have := Fintype.ofFinite H
  induction xs with
  | nil => simp [sublistOfChoice]
  | cons x xs ih =>
    let e : (Fin (x :: xs).length → Bool) ≃ Bool × (Fin xs.length → Bool) :=
      { toFun := fun c => (c 0, fun i => c i.succ), invFun := fun p => Fin.cons p.1 p.2,
        left_inv := fun c => by ext i; cases i using Fin.cases <;> rfl,
        right_inv := fun p => by ext <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have ht : (∑ f : Fin xs.length → Bool,
        ψ (Additive.ofMul (sublistOfChoice (x :: xs) (e.symm (true, f))).prod)) =
        ψ (Additive.ofMul x) *
          ∑ f : Fin xs.length → Bool, ψ (Additive.ofMul (sublistOfChoice xs f).prod) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
      simp only [e, Equiv.coe_fn_symm_mk, sublistOfChoice, Fin.cons_zero, ↓reduceIte,
        Fin.cons_succ, List.prod_cons]
      exact AddChar.map_add_eq_mul ψ (Additive.ofMul x) (Additive.ofMul (sublistOfChoice xs f).prod)
    have hf : (∑ f : Fin xs.length → Bool,
        ψ (Additive.ofMul (sublistOfChoice (x :: xs) (e.symm (false, f))).prod)) =
        ∑ f : Fin xs.length → Bool, ψ (Additive.ofMul (sublistOfChoice xs f).prod) :=
      Finset.sum_congr rfl fun f _ => by simp [e, sublistOfChoice]
    rw [ht, hf, ih]; dsimp only [List.length_cons]; rw [Fin.prod_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]; ring

private lemma exists_sublist_prod_eq_of_char_sum_lt {H : Type*} [CommGroup H] [Finite H]
    (xs : List H) (t : H)
    (hlt :
      let _ := Fintype.ofFinite H
      ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0,
        ∏ i : Fin xs.length, ‖(1 + ψ (Additive.ofMul (xs.get i))) / 2‖ < 1) :
    ∃ L : List H, L.Sublist xs ∧ L.prod = t := by
  classical
  have := Fintype.ofFinite H
  by_contra hnone; push Not at hnone
  have hzero : ∑ ψ : AddChar (Additive H) ℂ, ψ (Additive.ofMul t⁻¹) *
      (∑ c : Fin xs.length → Bool, ψ (Additive.ofMul (sublistOfChoice xs c).prod)) = 0 := by
    rw [Finset.sum_congr rfl fun ψ _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne := hnone _ (sublistOfChoice_sublist xs c)
    have hadd_ne : Additive.ofMul (t⁻¹ * (sublistOfChoice xs c).prod) ≠ 0 := fun h0 =>
      hne (inv_mul_eq_one.mp (Additive.ofMul.injective h0)).symm
    simp_rw [fun ψ : AddChar (Additive H) ℂ => (AddChar.map_add_eq_mul ψ (Additive.ofMul t⁻¹)
      (Additive.ofMul (sublistOfChoice xs c).prod)).symm]
    exact (AddChar.sum_apply_eq_zero_iff_ne_zero).mpr hadd_ne
  simp_rw [sum_char_sublistOfChoice] at hzero
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (AddChar (Additive H) ℂ))
    (fun ψ => ψ (Additive.ofMul t⁻¹) * ∏ i : Fin xs.length, (1 + ψ (Additive.ofMul (xs.get i))))
    (Finset.mem_univ (0 : AddChar (Additive H) ℂ))
  rw [hzero] at hsplit
  have htriv : (0 : AddChar (Additive H) ℂ) (Additive.ofMul t⁻¹) *
      ∏ i : Fin xs.length, (1 + (0 : AddChar (Additive H) ℂ) (Additive.ofMul (xs.get i))) =
      (2 ^ xs.length : ℂ) := by simp [Finset.prod_const]; norm_num
  rw [htriv] at hsplit
  have hnorm_eq : (2 ^ xs.length : ℝ) =
      ‖∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0,
        ψ (Additive.ofMul t⁻¹) * ∏ i : Fin xs.length, (1 + ψ (Additive.ofMul (xs.get i)))‖ := by
    rw [show (2 ^ xs.length : ℝ) = ‖(2 ^ xs.length : ℂ)‖ by simp,
      eq_neg_of_add_eq_zero_left hsplit, norm_neg]
  have hbound : (2 ^ xs.length : ℝ) ≤
      ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0,
        ∏ i : Fin xs.length, ‖1 + ψ (Additive.ofMul (xs.get i))‖ := by
    rw [hnorm_eq]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ψ _ => ?_)
    rw [norm_mul, norm_prod]
    have hpow : ψ (Additive.ofMul t⁻¹) ^ Fintype.card H = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show Fintype.card H • Additive.ofMul t⁻¹ = 0 by
        change t⁻¹ ^ Fintype.card H = 1; exact pow_card_eq_one, AddChar.map_zero_eq_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero, one_mul]
  have hdiv : (1 : ℝ) ≤ ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0,
      ∏ i : Fin xs.length, ‖(1 + ψ (Additive.ofMul (xs.get i))) / 2‖ := by
    have hprod_div : ∀ ψ : AddChar (Additive H) ℂ,
        ∏ i : Fin xs.length, ‖(1 + ψ (Additive.ofMul (xs.get i))) / 2‖ =
          (∏ i : Fin xs.length, ‖1 + ψ (Additive.ofMul (xs.get i))‖) / 2 ^ xs.length := fun ψ => by
      simp_rw [norm_div, Complex.norm_two, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_fin]
    simp_rw [hprod_div, ← Finset.sum_div]
    exact (one_le_div (by positivity : (0 : ℝ) < 2 ^ xs.length)).mpr hbound
  linarith

private def decodeWord (τ : ℕ) : ∀ M : ℕ, (Fin M → Option (Fin τ ⊕ Fin τ)) → (Fin τ → ℤ)
  | 0, _, _ => 0
  | M + 1, w, j =>
    let tail := decodeWord τ M (fun i => w i.succ) j
    match w 0 with
    | none => tail
    | some (Sum.inl j₀) => if j = j₀ then tail + 1 else tail
    | some (Sum.inr j₀) => if j = j₀ then tail - 1 else tail

private lemma decodeWord_surjective (τ M : ℕ) :
    ∀ v : Fin τ → ℤ, ∑ j : Fin τ, (v j).natAbs ≤ M →
      ∃ w : Fin M → Option (Fin τ ⊕ Fin τ), decodeWord τ M w = v := by
  induction M with
  | zero =>
    intro v hv; refine ⟨Fin.elim0, ?_⟩; ext j
    have hj0 : (v j).natAbs = 0 := by
      have := Finset.single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    exact (Int.natAbs_eq_zero.mp hj0).symm
  | succ M ih =>
    intro v hv; by_cases hv0 : ∀ j : Fin τ, v j = 0
    · obtain ⟨w, hw⟩ := ih 0 (by simp); refine ⟨Fin.cons none w, ?_⟩
      ext j; simp [decodeWord, hw, hv0 j]
    · push Not at hv0; obtain ⟨j₀, hj₀⟩ := hv0
      have hstep : ∀ (δ : ℤ) (op : Option (Fin τ ⊕ Fin τ)),
          (v j₀ - δ).natAbs + 1 = (v j₀).natAbs →
          (∀ (w : Fin M → Option (Fin τ ⊕ Fin τ)) j, decodeWord τ (M + 1) (Fin.cons op w) j =
            if j = j₀ then decodeWord τ M w j + δ else decodeWord τ M w j) →
          ∃ w : Fin (M + 1) → Option (Fin τ ⊕ Fin τ), decodeWord τ (M + 1) w = v := by
        intro δ op hv' hval; let v' : Fin τ → ℤ := fun j => if j = j₀ then v j₀ - δ else v j
        have hv'sum : ∑ j : Fin τ, (v' j).natAbs + 1 = ∑ j : Fin τ, (v j).natAbs := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin τ)) (fun j => (v' j).natAbs)
            (Finset.mem_univ j₀)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin τ)) (fun j => (v j).natAbs)
            (Finset.mem_univ j₀)
          have hc : ∑ j ∈ Finset.univ.erase j₀, (v' j).natAbs =
              ∑ j ∈ Finset.univ.erase j₀, (v j).natAbs :=
            Finset.sum_congr rfl fun j hj => by simp [v', (Finset.mem_erase.mp hj).1]
          have h0 : (v' j₀).natAbs + 1 = (v j₀).natAbs := by simpa [v'] using hv'
          omega
        obtain ⟨w, hw⟩ := ih v' (by omega); refine ⟨Fin.cons op w, ?_⟩
        ext j; rw [hval w j, hw]; by_cases hj : j = j₀ <;> simp [v', hj]
      by_cases hpos : 0 < v j₀
      · exact hstep 1 (some (Sum.inl j₀)) (by omega) fun w j => by simp [decodeWord]
      · have hneg : v j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₀
        exact hstep (-1) (some (Sum.inr j₀)) (by omega) fun w j => by
          simp [decodeWord, sub_eq_add_neg]

private lemma card_l1_ball_le (τ M : ℕ) {α : Type*} (S : Finset α)
    (f : α → (Fin τ → ℤ)) (hf_inj : Set.InjOn f S)
    (hf_bd : ∀ a ∈ S, ∑ j : Fin τ, (f a j).natAbs ≤ M) : S.card ≤ (2 * τ + 1) ^ M := by
  classical
  let W := Fin M → Option (Fin τ ⊕ Fin τ)
  have hWcard : Fintype.card W = (2 * τ + 1) ^ M := by
    simp only [W, Fintype.card_fun, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    congr 1; ring
  rw [← hWcard]
  choose g hg using fun a : S => decodeWord_surjective τ M (f a.1) (hf_bd a.1 a.2)
  have hg_inj : Function.Injective g := fun a₁ a₂ ha =>
    Subtype.ext (hf_inj a₁.2 a₂.2 (by rw [← hg a₁, ← hg a₂, ha]))
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card W := Fintype.card_le_of_injective g hg_inj

/-! ### Repaired Lemma 2 (Finite Nontrivial Commutative Groups) -/

private lemma cardFactors_lt_of_lt_subgroup {H : Type*} [Group H] [Finite H]
    {K₁ K₂ : Subgroup H} (hK : K₁ < K₂) :
    ArithmeticFunction.cardFactors (Nat.card K₁) <
      ArithmeticFunction.cardFactors (Nat.card K₂) := by
  rcases Subgroup.card_dvd_of_le (le_of_lt hK) with ⟨q, hq⟩
  have hpos1 : 0 < Nat.card K₁ := Nat.card_pos
  have hq_gt1 : 1 < q := by
    by_contra hqle; rcases eq_or_ne q 0 with rfl | hq0
    · have : 0 < Nat.card K₂ := Nat.card_pos; simp at hq; omega
    · have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq; exact hK.ne (Subgroup.eq_of_le_of_card_ge (le_of_lt hK) hq.le)
  rw [hq, ArithmeticFunction.cardFactors_mul hpos1.ne' (by omega)]
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hq_gt1; omega

private lemma exists_greedy_generating_set {H : Type*} [CommGroup H] [Finite H] [Nontrivial H]
    (B : List H) (hB_ne : ∀ b ∈ B, b ≠ 1) (L₀ : ℝ) (hL₀ : 20 ≤ L₀)
    (k : ℕ) (hk : k = ArithmeticFunction.cardFactors (Nat.card H))
    (hm : (k : ℝ) * L₀ ≤ (B.length : ℝ))
    (hmin : ∀ K : Subgroup H, K ≠ ⊥ → K < ⊤ →
      (Nat.card {i : Fin B.length // B.get i ∈ K} : ℝ) <
        (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) * L₀)
    (w : Fin B.length → ℝ) (hw_pos : ∀ i, 0 < w i) :
    ∃ T : Finset (Fin B.length),
      T.card ≤ k ∧ Subgroup.closure (B.get '' (T : Set (Fin B.length))) = ⊤ ∧
      ((⌊L₀⌋₊ : ℝ) * ∑ i ∈ T, w i ≤ ∑ i : Fin B.length, w i) := by
  classical
  let m := B.length
  have hk_pos : 1 ≤ k := hk ▸ ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Finite.one_lt_card
  have hm_pos : 0 < m := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    exact_mod_cast (by nlinarith : (0 : ℝ) < (m : ℝ))
  let σ : Equiv.Perm (Fin m) := Tuple.sort w
  have hw_mono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  let K_of : List (Fin m) → Subgroup H := fun qs =>
    Subgroup.closure ((qs.map (fun q => B.get (σ q))).toFinset : Set H)
  have hclosure_top : Subgroup.closure (Set.range (fun q : Fin m => B.get (σ q))) = ⊤ := by
    by_contra hne; let K := Subgroup.closure (Set.range (fun q : Fin m => B.get (σ q)))
    have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr hne
    have hK_cf : ArithmeticFunction.cardFactors (Nat.card K) < k := by
      have h1 := cardFactors_lt_of_lt_subgroup hK_lt; rwa [Subgroup.card_top, ← hk] at h1
    by_cases hbot : K = ⊥
    · have hmem : B.get (σ ⟨0, hm_pos⟩) ∈ K := Subgroup.subset_closure ⟨⟨0, hm_pos⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem; exact hB_ne _ (List.get_mem B (σ ⟨0, hm_pos⟩)) hmem
    · have hcard := hmin K hbot hK_lt
      have hall : Nat.card {i : Fin m // B.get i ∈ K} = m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hf : Finset.univ.filter (fun i : Fin m => B.get i ∈ K) = Finset.univ :=
          Finset.filter_eq_self.mpr fun i _ => Subgroup.subset_closure ⟨σ.symm i, by simp⟩
        rw [hf, Finset.card_fin]
      change (Nat.card {i : Fin m // B.get i ∈ K} : ℝ) < _ at hcard; rw [hall] at hcard
      have hcf_le : (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hK_cf.le
      nlinarith
  have hstep : ∀ qs : List (Fin m), K_of qs ≠ ⊤ → ∃ q : Fin m, B.get (σ q) ∉ K_of qs ∧
      ∀ t : Fin m, t < q → B.get (σ t) ∈ K_of qs := fun qs hne => by
    have hnonempty : (Finset.univ.filter fun q : Fin m => B.get (σ q) ∉ K_of qs).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hne
      rw [eq_top_iff, ← hclosure_top, Subgroup.closure_le]; rintro _ ⟨q, rfl⟩
      have hnq : q ∉ Finset.univ.filter (fun q : Fin m => B.get (σ q) ∉ K_of qs) := by
        rw [hem]; exact Finset.notMem_empty q
      simpa using hnq
    obtain ⟨q, hqmem, hqmin⟩ := Finset.exists_min_image _ (id : Fin m → Fin m) hnonempty
    refine ⟨q, (Finset.mem_filter.mp hqmem).2, fun t ht => ?_⟩
    by_contra htnot
    exact (not_lt.mpr (hqmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htnot⟩))) ht
  let R₀ := ⌊L₀⌋₊
  let block : ℕ → Finset (Fin m) := fun r =>
    Finset.univ.filter fun t : Fin m => ⌊(r : ℝ) * L₀⌋₊ ≤ t.1 ∧ t.1 < ⌊((r + 1 : ℕ) : ℝ) * L₀⌋₊
  have hblock_card : ∀ r : ℕ, r < k → R₀ ≤ (block r).card := fun r hr => by
    let a := ⌊(r : ℝ) * L₀⌋₊; let b := ⌊((r + 1 : ℕ) : ℝ) * L₀⌋₊
    have hb_le_m : b ≤ m := Nat.floor_le_of_le <| le_trans
      (by have : (r + 1 : ℕ) ≤ k := hr; gcongr) hm
    have hR₀_le_sub : R₀ ≤ b - a := by
      have ha_le : (a : ℝ) ≤ (r : ℝ) * L₀ := Nat.floor_le (by positivity)
      have hb_ge : ((r : ℝ) + 1) * L₀ < (b : ℝ) + 1 := by
        simpa [b] using Nat.lt_floor_add_one (((r + 1 : ℕ) : ℝ) * L₀)
      have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) :=
        Nat.cast_sub (Nat.floor_mono (by gcongr; norm_num))
      have hR₀_le : (R₀ : ℝ) ≤ L₀ := Nat.floor_le (by linarith)
      by_contra hnot
      have h1 : ((b - a : ℕ) : ℝ) + 1 ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : b - a + 1 ≤ R₀)
      linarith
    have hbij : (Finset.Ico a b).card ≤ (block r).card := by
      refine Finset.card_le_card_of_injOn (fun x => if h : x < m then ⟨x, h⟩ else ⟨0, hm_pos⟩)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · rw [Finset.mem_coe, Finset.mem_Ico] at hx
        have hxm : x < m := lt_of_lt_of_le hx.2 hb_le_m
        simp only [hxm, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          block]; exact ⟨hx.1, hx.2⟩
      · rw [Finset.mem_coe, Finset.mem_Ico] at hx₁ hx₂
        have h1 : x₁ < m := lt_of_lt_of_le hx₁.2 hb_le_m
        have h2 : x₂ < m := lt_of_lt_of_le hx₂.2 hb_le_m
        simp only [h1, ↓reduceDIte, h2, Fin.mk.injEq] at heq; exact heq
    rw [Nat.card_Ico] at hbij; exact le_trans hR₀_le_sub hbij
  have hbuild : ∀ n : ℕ, ∃ (qs : List (Fin m)) (U : Finset (Fin m)),
      qs.length ≤ n ∧ (K_of qs = ⊤ ∨ n ≤ ArithmeticFunction.cardFactors (Nat.card (K_of qs))) ∧
      ArithmeticFunction.cardFactors (Nat.card (K_of qs)) ≤ k ∧
      (∀ t ∈ U, ∀ r, r ≥ ArithmeticFunction.cardFactors (Nat.card (K_of qs)) → t ∉ block r) ∧
      (R₀ : ℝ) * ∑ q ∈ qs.toFinset, w (σ q) ≤ ∑ t ∈ U, w (σ t) := by
    intro n; induction n with
    | zero =>
      refine ⟨[], ∅, le_rfl, Or.inr (Nat.zero_le _), ?_, by simp, by simp⟩
      rw [show K_of [] = ⊥ by simp [K_of], Subgroup.card_bot, ArithmeticFunction.cardFactors_one]
      exact Nat.zero_le _
    | succ n ih =>
      rcases ih with ⟨qs, U, hlen, hdone, hle_k, hU_disj, hsum⟩
      by_cases htop : K_of qs = ⊤
      · refine ⟨qs, U, Nat.le_succ_of_le hlen, Or.inl htop, hle_k, fun t ht r hr => ?_, hsum⟩
        have hk_eq : ArithmeticFunction.cardFactors (Nat.card (K_of qs)) = k := by
          rw [htop, Subgroup.card_top, hk]
        exact hU_disj t ht r (hk_eq ▸ hr)
      · have hn_le_cf := hdone.resolve_left htop
        have hcf_lt_k : ArithmeticFunction.cardFactors (Nat.card (K_of qs)) < k := by
          have h1 := cardFactors_lt_of_lt_subgroup (lt_top_iff_ne_top.mpr htop)
          rwa [Subgroup.card_top, ← hk] at h1
        obtain ⟨q, hq_not_mem, hq_min⟩ := hstep qs htop
        let r := ArithmeticFunction.cardFactors (Nat.card (K_of qs))
        have hq_le_floor : q.1 ≤ ⌊(r : ℝ) * L₀⌋₊ := by
          by_cases hbot : K_of qs = ⊥
          · have hr0 : r = 0 := by
              change ArithmeticFunction.cardFactors (Nat.card (K_of qs)) = 0
              rw [hbot, Subgroup.card_bot, ArithmeticFunction.cardFactors_one]
            have hq0 : q.1 = 0 := by
              by_contra hqpos; have h0mem := hq_min ⟨0, hm_pos⟩ (by change 0 < q.1; omega)
              rw [hbot, Subgroup.mem_bot] at h0mem
              exact hB_ne _ (List.get_mem B (σ ⟨0, hm_pos⟩)) h0mem
            simp [hq0, hr0]
          · have hbound := hmin (K_of qs) hbot (lt_top_iff_ne_top.mpr htop)
            have hsub_card : q.1 ≤ Nat.card {i : Fin m // B.get i ∈ K_of qs} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have hinj' : Set.InjOn (fun t : Fin q.1 => σ ⟨t.1, lt_trans t.2 q.2⟩)
                  ((Finset.univ : Finset (Fin q.1)) : Set (Fin q.1)) :=
                fun _ _ _ _ hab => Fin.ext (Fin.mk.inj (σ.injective hab))
              calc q.1 = ((Finset.univ : Finset (Fin q.1)).image
                      (fun t : Fin q.1 => σ ⟨t.1, lt_trans t.2 q.2⟩)).card := by
                    rw [Finset.card_image_of_injOn hinj', Finset.card_fin]
                _ ≤ (Finset.univ.filter fun i : Fin m => B.get i ∈ K_of qs).card := by
                    refine Finset.card_le_card fun i hi => ?_
                    rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_min _ t.2⟩
            exact Nat.le_floor (lt_of_le_of_lt (by exact_mod_cast hsub_card) hbound).le
        have hq_notin_qs : q ∉ qs := fun hqmem =>
          hq_not_mem (Subgroup.subset_closure (List.mem_toFinset.mpr (List.mem_map_of_mem hqmem)))
        have hK_lt_new : K_of qs < K_of (q :: qs) := by
          rw [lt_iff_le_not_ge]
          refine ⟨Subgroup.closure_mono fun x hx => ?_,
            fun hle => hq_not_mem (hle (Subgroup.subset_closure (by simp)))⟩
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_cons] at hx ⊢
          rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, Or.inr hy, rfl⟩
        have hcf_new_gt := cardFactors_lt_of_lt_subgroup hK_lt_new
        have hcf_new_le_k : ArithmeticFunction.cardFactors (Nat.card (K_of (q :: qs))) ≤ k := by
          by_cases hntop : K_of (q :: qs) = ⊤
          · rw [hntop, Subgroup.card_top, hk]
          · have hlt := cardFactors_lt_of_lt_subgroup (lt_top_iff_ne_top.mpr hntop)
            rw [Subgroup.card_top, ← hk] at hlt; exact hlt.le
        have hdisj_U_block : Disjoint U (block r) :=
          Finset.disjoint_left.mpr fun t ht => hU_disj t ht r le_rfl
        have hblock_sum : (R₀ : ℝ) * w (σ q) ≤ ∑ t ∈ block r, w (σ t) := by
          have hcard_r : (R₀ : ℝ) ≤ ((block r).card : ℝ) := by exact_mod_cast hblock_card r hcf_lt_k
          calc (R₀ : ℝ) * w (σ q) ≤ ((block r).card : ℝ) * w (σ q) := by
                gcongr; exact (hw_pos _).le
            _ = ∑ _ ∈ block r, w (σ q) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ t ∈ block r, w (σ t) := Finset.sum_le_sum fun t ht =>
                hw_mono (Fin.le_def.mpr (le_trans hq_le_floor (Finset.mem_filter.mp ht).2.1))
        refine ⟨q :: qs, U ∪ block r, by simp [hlen], Or.inr (by omega), hcf_new_le_k, ?_, ?_⟩
        · intro t ht r' hr' htr'
          rcases Finset.mem_union.mp ht with htU | htB
          · exact hU_disj t htU r' (by omega) htr'
          · have h1 := (Finset.mem_filter.mp htB).2.2
            have h2 := (Finset.mem_filter.mp htr').2.1
            have hmono : ⌊((r + 1 : ℕ) : ℝ) * L₀⌋₊ ≤ ⌊(r' : ℝ) * L₀⌋₊ := Nat.floor_mono
              (by have : ((r + 1 : ℕ) : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r')
                  gcongr)
            omega
        · rw [List.toFinset_cons, Finset.sum_insert (by simp [hq_notin_qs]), mul_add,
            Finset.sum_union hdisj_U_block]; linarith
  obtain ⟨qs, U, hlen, hdone, _, _, hsum⟩ := hbuild k
  have htop : K_of qs = ⊤ := by
    rcases hdone with htop | hcf_ge
    · exact htop
    · by_contra hne
      have hlt := cardFactors_lt_of_lt_subgroup (lt_top_iff_ne_top.mpr hne)
      rw [Subgroup.card_top, ← hk] at hlt; omega
  let T : Finset (Fin m) := qs.toFinset.image σ
  refine ⟨T, le_trans Finset.card_image_le (le_trans (List.toFinset_card_le qs) hlen), ?_, ?_⟩
  · rw [← htop]; congr 1; ext x
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨i, hi, heq⟩ => let ⟨q, hq, hqi⟩ := Finset.mem_image.mp hi
      ⟨q, List.mem_toFinset.mp hq, hqi ▸ heq⟩,
      fun ⟨q, hq, heq⟩ => ⟨σ q, Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hq), heq⟩⟩
  · have hsum_T : ∑ i ∈ T, w i = ∑ q ∈ qs.toFinset, w (σ q) :=
      Finset.sum_image fun _ _ _ _ h => σ.injective h
    have hsum_U : ∑ t ∈ U, w (σ t) ≤ ∑ i : Fin m, w i := by
      have h1 := Finset.sum_le_univ_sum_of_nonneg (s := U) fun t => (hw_pos (σ t)).le
      have h2 : ∑ t : Fin m, w (σ t) = ∑ i : Fin m, w i := Equiv.sum_comp σ w
      linarith
    rw [hsum_T]; exact le_trans hsum hsum_U

private lemma exists_balanced_generating_tuples {H : Type*} [CommGroup H] [Finite H] [Nontrivial H]
    (B : List H) (hB_ne : ∀ b ∈ B, b ≠ 1) (L₀ : ℝ) (hL₀ : 20 ≤ L₀)
    (k : ℕ) (hk : k = ArithmeticFunction.cardFactors (Nat.card H))
    (hm : (k : ℝ) * L₀ ≤ (B.length : ℝ))
    (hmin : ∀ K : Subgroup H, K ≠ ⊥ → K < ⊤ →
      (Nat.card {i : Fin B.length // B.get i ∈ K} : ℝ) <
        (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) * L₀) :
    ∃ (N : ℕ) (T : Fin N → Finset (Fin B.length)),
      0 < N ∧ (∀ r, (T r).card ≤ k ∧ Subgroup.closure (B.get '' (T r : Set (Fin B.length))) = ⊤) ∧
      ∀ (f : Fin B.length → ℝ), (∀ i, 0 ≤ f i) →
        ((∑ r : Fin N, ∑ i ∈ T r, f i) / (N : ℝ) ≤ (2 / L₀) * ∑ i : Fin B.length, f i) := by
  classical
  let m := B.length; let R₀ := ⌊L₀⌋₊
  have hR₀_pos : 0 < R₀ := Nat.floor_pos.mpr (by linarith)
  have hk_pos : 1 ≤ k := hk ▸ ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Finite.one_lt_card
  have hm_pos : 0 < m := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    exact_mod_cast (by nlinarith : (0 : ℝ) < (m : ℝ))
  let K := ⌈Real.log (m : ℝ)⌉₊ + 1; let N := 18 * R₀ * K
  have hK_pos : 0 < K := Nat.succ_pos _; have hN_pos : 0 < N := by positivity
  have hbuild : ∀ r : ℕ, ∃ (u_r : Fin m → ℕ) (T_r : Fin r → Finset (Fin m)),
      (∀ s, (T_r s).card ≤ k ∧ Subgroup.closure (B.get '' (T_r s : Set (Fin m))) = ⊤) ∧
      (∀ i : Fin m, u_r i = (Finset.univ.filter fun s : Fin r => i ∈ T_r s).card) ∧
      (∑ i : Fin m, ((3 / 2 : ℝ) ^ (u_r i)) ≤ (m : ℝ) * Real.exp ((r : ℝ) / (2 * (R₀ : ℝ)))) := by
    intro r; induction r with
    | zero => refine ⟨fun _ => 0, Fin.elim0, fun s => Fin.elim0 s, fun _ => by simp, by simp⟩
    | succ r ih =>
      rcases ih with ⟨u, T_prev, hT_prev, hu_eq, hphi⟩
      let w : Fin m → ℝ := fun i => (3 / 2 : ℝ) ^ (u i)
      obtain ⟨T_last, hcard_last, htop_last, hsum_last⟩ :=
        exists_greedy_generating_set B hB_ne L₀ hL₀ k hk hm hmin w (fun _ => by positivity)
      let u' : Fin m → ℕ := fun i => if i ∈ T_last then u i + 1 else u i
      let T' : Fin (r + 1) → Finset (Fin m) := Fin.snoc T_prev T_last
      refine ⟨u', T', ?_, ?_, ?_⟩
      · intro s; cases s using Fin.lastCases with
        | last => simpa [T'] using ⟨hcard_last, htop_last⟩
        | cast s => simpa [T'] using hT_prev s
      · intro i; rw [Finset.card_filter, Fin.sum_univ_castSucc]
        have hp : (∑ s : Fin r, if i ∈ T' s.castSucc then 1 else 0) = u i := by
          rw [hu_eq i, Finset.card_filter]; exact Finset.sum_congr rfl fun s _ => by simp [T']
        have hl : (if i ∈ T' (Fin.last r) then 1 else 0) =
            if i ∈ T_last then 1 else 0 := by simp [T']
        rw [hp, hl]; by_cases hi : i ∈ T_last
        · simp [u', hi]
        · simp [u', hi]
      · let Φ : ℝ := ∑ i : Fin m, w i
        have hsplit : ∑ i : Fin m, (3 / 2 : ℝ) ^ (u' i) = Φ + (1 / 2 : ℝ) * ∑ i ∈ T_last, w i := by
          have hterm : ∀ i : Fin m, (3 / 2 : ℝ) ^ (u' i) =
              w i + if i ∈ T_last then (1 / 2 : ℝ) * w i else 0 := fun i => by
            by_cases hi : i ∈ T_last
            · simp [u', hi, w, pow_succ]; ring
            · simp [u', hi, w]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        have hR₀_r : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀_pos
        have hstep_le : (1 / 2 : ℝ) * ∑ i ∈ T_last, w i ≤ (1 / (2 * (R₀ : ℝ))) * Φ := by
          have := (le_div_iff₀' hR₀_r).mpr hsum_last
          calc (1 / 2 : ℝ) * ∑ i ∈ T_last, w i ≤ (1 / 2 : ℝ) * (Φ / (R₀ : ℝ)) := by gcongr
            _ = (1 / (2 * (R₀ : ℝ))) * Φ := by ring
        have hΦ' : ∑ i : Fin m, (3 / 2 : ℝ) ^ (u' i) ≤ (1 + 1 / (2 * (R₀ : ℝ))) * Φ := by linarith
        have hexp1 : 1 + 1 / (2 * (R₀ : ℝ)) ≤ Real.exp (1 / (2 * (R₀ : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (2 * (R₀ : ℝ)))]
        have hΦ_nn : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => by positivity
        calc ∑ i : Fin m, (3 / 2 : ℝ) ^ (u' i) ≤ Real.exp (1 / (2 * (R₀ : ℝ))) * Φ :=
              le_trans hΦ' (mul_le_mul_of_nonneg_right hexp1 hΦ_nn)
          _ ≤ Real.exp (1 / (2 * (R₀ : ℝ))) * ((m : ℝ) * Real.exp ((r : ℝ) / (2 * (R₀ : ℝ)))) :=
              by gcongr
          _ = (m : ℝ) * Real.exp (((r + 1 : ℕ) : ℝ) / (2 * (R₀ : ℝ))) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  obtain ⟨u_N, T_N, hT_N, hu_N, hphi_N⟩ := hbuild N
  refine ⟨N, T_N, hN_pos, hT_N, fun f hf_nn => ?_⟩
  have hu_bound : ∀ i : Fin m, u_N i ≤ 30 * K := fun i => by
    have h1 := le_trans (Finset.single_le_sum (f := fun j => (3 / 2 : ℝ) ^ (u_N j))
      (fun _ _ => by positivity) (Finset.mem_univ i)) hphi_N
    have hm_lt : (m : ℝ) < Real.exp (K : ℝ) := by
      have hceil := Nat.le_ceil (Real.log (m : ℝ))
      have : (⌈Real.log (m : ℝ)⌉₊ : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log (by exact_mod_cast hm_pos)).symm
        _ < Real.exp (K : ℝ) := Real.exp_lt_exp.mpr (by linarith)
    have hN_div : (N : ℝ) / (2 * (R₀ : ℝ)) = 9 * (K : ℝ) := by
      have hR₀_ne : (R₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR₀_pos.ne'
      simp only [N]; push_cast; field_simp [hR₀_ne]; ring
    have hexp_lt : Real.exp (10 * (K : ℝ)) < ((3 / 2 : ℝ) ^ 3) ^ (10 * K) := by
      have he1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by linarith [Real.exp_one_lt_d9]
      have h10K : 10 * K ≠ 0 := Nat.mul_ne_zero (by norm_num) hK_pos.ne'
      have hepow : (Real.exp 1) ^ (10 * K) < ((3 / 2 : ℝ) ^ 3) ^ (10 * K) :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le h10K
      have heeq : (Real.exp 1) ^ (10 * K) = Real.exp (10 * (K : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [heeq] at hepow
    have h10 : (m : ℝ) * Real.exp ((N : ℝ) / (2 * (R₀ : ℝ))) < Real.exp (10 * (K : ℝ)) := by
      rw [hN_div, show Real.exp (10 * (K : ℝ)) = Real.exp (K : ℝ) * Real.exp (9 * (K : ℝ)) by
        rw [← Real.exp_add]; congr 1; ring]
      exact mul_lt_mul_of_pos_right hm_lt (Real.exp_pos _)
    have h30 : ((3 / 2 : ℝ) ^ 3) ^ (10 * K) = (3 / 2 : ℝ) ^ (30 * K) := by rw [← pow_mul]; ring_nf
    exact ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3 / 2)).mp (by linarith)).le
  have hsum_swap : ∑ r : Fin N, ∑ i ∈ T_N r, f i = ∑ i : Fin m, (u_N i : ℝ) * f i := by
    have h1 : ∀ r : Fin N, ∑ i ∈ T_N r, f i = ∑ i : Fin m, (if i ∈ T_N r then f i else 0) :=
      fun r => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter, Finset.sum_const, hu_N i, nsmul_eq_mul]
  have hsum_le : ∑ i : Fin m, (u_N i : ℝ) * f i ≤ (30 * (K : ℝ)) * ∑ i : Fin m, f i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hu_bound i) (hf_nn i)
  rw [hsum_swap, div_le_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))]
  have hcoeff : (30 * (K : ℝ)) ≤ (2 / L₀) * (N : ℝ) := by
    have hR₀_ge : (19 / 20 : ℝ) * L₀ < (R₀ : ℝ) := by linarith [Nat.lt_floor_add_one L₀]
    have hL₀_pos : 0 < L₀ := by linarith
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have h15 : 15 * L₀ ≤ 18 * (R₀ : ℝ) := by linarith
    have hN_cast : (N : ℝ) = 18 * (R₀ : ℝ) * (K : ℝ) := by simp only [N]; push_cast; ring
    rw [hN_cast]
    calc 30 * (K : ℝ) = (2 * (K : ℝ) / L₀) * (15 * L₀) := by field_simp [hL₀_pos.ne']; ring
      _ ≤ (2 * (K : ℝ) / L₀) * (18 * (R₀ : ℝ)) := by gcongr
      _ = (2 / L₀) * (18 * (R₀ : ℝ) * (K : ℝ)) := by ring
  have hsum_f_nn : 0 ≤ ∑ i : Fin m, f i := Finset.sum_nonneg fun i _ => hf_nn i
  calc ∑ i : Fin m, (u_N i : ℝ) * f i ≤ (30 * (K : ℝ)) * ∑ i : Fin m, f i := hsum_le
    _ ≤ ((2 / L₀) * (N : ℝ)) * ∑ i : Fin m, f i := by gcongr
    _ = ((2 / L₀) * ∑ i : Fin m, f i) * (N : ℝ) := by ring

private lemma addChar_eq_of_eq_on_closure {H : Type*} [CommGroup H]
    (χ₁ χ₂ : AddChar (Additive H) ℂ) (S : Set H)
    (hS : Subgroup.closure S = ⊤) (heq : ∀ s ∈ S, χ₁ (Additive.ofMul s) = χ₂ (Additive.ofMul s)) :
    χ₁ = χ₂ := by
  let L : Subgroup H :=
    { carrier := {x : H | χ₁ (Additive.ofMul x) = χ₂ (Additive.ofMul x)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change χ₁ (Additive.ofMul a + Additive.ofMul b) = χ₂ (Additive.ofMul a + Additive.ofMul b)
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ha, hb]
      inv_mem' := fun {a} ha => by
        have h1 : χ₁ (Additive.ofMul a⁻¹) * χ₁ (Additive.ofMul a) = 1 := by
          rw [← AddChar.map_add_eq_mul, show Additive.ofMul a⁻¹ + Additive.ofMul a = 0 by
            change a⁻¹ * a = 1; simp, AddChar.map_zero_eq_one]
        have h2 : χ₂ (Additive.ofMul a⁻¹) * χ₂ (Additive.ofMul a) = 1 := by
          rw [← AddChar.map_add_eq_mul, show Additive.ofMul a⁻¹ + Additive.ofMul a = 0 by
            change a⁻¹ * a = 1; simp, AddChar.map_zero_eq_one]
        have hne : χ₂ (Additive.ofMul a) ≠ 0 := fun hz => by
          rw [hz, mul_zero] at h2; exact zero_ne_one h2
        apply mul_right_cancel₀ hne; rw [h2, ← ha, h1] }
  have htop : L = ⊤ := by rw [eq_top_iff, ← hS, Subgroup.closure_le]; exact heq
  ext x; have hx : Additive.toMul x ∈ L := by rw [htop]; trivial
  exact hx

private lemma filter_subgroup_card_eq {G : Type*} [CommGroup G]
    (A : List G) (H : Subgroup G) (A_H : List G)
    (hA_H : A_H = A.filter (fun g => @decide (g ∈ H) (Classical.propDecidable _)))
    (B : List H) (hB_map : B.map Subtype.val = A_H) (K : Subgroup H) :
    Nat.card {i : Fin B.length // B.get i ∈ K} =
      (A.filter (fun g => @decide (g ∈ K.map H.subtype) (Classical.propDecidable _))).length := by
  classical
  let K' : Subgroup G := K.map H.subtype
  have hK'le : K' ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_list : ∀ xs : List H,
      (Finset.univ.filter fun i : Fin xs.length => xs.get i ∈ K).card =
        (xs.filter (· ∈ K)).length := fun xs => by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [Finset.card_filter]; dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.filter_cons]
      have htail : (∑ i : Fin xs.length, if xs[i.1] ∈ K then 1 else 0) =
          (xs.filter (· ∈ K)).length := by rw [← ih, Finset.card_filter]; rfl
      rw [htail]; by_cases hx : x ∈ K <;> simp [hx, add_comm]
  have hfilt_eq : ∀ xs : List H,
      (xs.filter (· ∈ K)).map Subtype.val = (xs.map Subtype.val).filter (· ∈ K') := by
    have hK'sub : ∀ x : H, x ∈ K ↔ x.1 ∈ K' := fun x =>
      ⟨fun hx => Subgroup.mem_map.mpr ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
    intro xs; induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hb : b ∈ K
      · have hb' : b.1 ∈ K' := (hK'sub b).mp hb
        have h1 : decide (b ∈ K) = true := decide_eq_true (by simpa using hb)
        have h2 : decide (b.1 ∈ K') = true := decide_eq_true (by simpa using hb')
        rw [h1, h2]; simp [ih]
      · have hb' : b.1 ∉ K' := by rwa [← hK'sub b]
        have h1 : decide (b ∈ K) = false := decide_eq_false (by simpa using hb)
        have h2 : decide (b.1 ∈ K') = false := decide_eq_false (by simpa using hb')
        rw [h1, h2]; simp [ih]
  have hml : (List.map Subtype.val (B.filter (· ∈ K))).length = (B.filter (· ∈ K)).length :=
    List.length_map Subtype.val
  have hlen_eq : (B.filter (· ∈ K)).length = (A.filter (· ∈ K')).length := by
    rw [← hml, hfilt_eq B, hB_map, hA_H, List.filter_filter]
    congr 1; apply congrFun (congrArg List.filter (funext fun g => ?_)) A
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, hK'le h1⟩⟩
  rw [hcard_list B, hlen_eq]

private lemma addChar_ker_Q_ge {H : Type*} [CommGroup H] [Finite H]
    (B : List H) (hB_ne : ∀ b ∈ B, b ≠ 1) (L₀ Q₀ : ℝ) (hL₀_nn : 0 ≤ L₀) (lam k : ℕ)
    (hk_pos : 1 ≤ k) (hlam_pos : 1 ≤ lam) (hL₀_eq : L₀ = (lam : ℝ) ^ 2 * Q₀)
    (hm_ge : (k : ℝ) * L₀ ≤ (B.length : ℝ))
    (hmin : ∀ K : Subgroup H, K ≠ ⊥ → K < ⊤ →
      (Nat.card {i : Fin B.length // B.get i ∈ K} : ℝ) <
        (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) * L₀)
    (hk_eq : k = ArithmeticFunction.cardFactors (Nat.card H))
    (ψ : AddChar (Additive H) ℂ) (hψ : ψ ≠ 0)
    (phase : H → ℤ) (hphase_zero : ∀ g, phase g = 0 ↔ ψ (Additive.ofMul g) = 1) :
    Q₀ ≤ ∑ i : Fin B.length, ((phase (B.get i) : ℝ) / (lam : ℝ)) ^ 2 := by
  classical
  let Kker : Subgroup H :=
    { carrier := {g : H | ψ (Additive.ofMul g) = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change ψ (Additive.ofMul a + Additive.ofMul b) = 1
        rw [AddChar.map_add_eq_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha => by
        have h1 : ψ (Additive.ofMul a⁻¹) * ψ (Additive.ofMul a) = 1 := by
          rw [← AddChar.map_add_eq_mul, show Additive.ofMul a⁻¹ + Additive.ofMul a = 0 by
            change a⁻¹ * a = 1; simp, AddChar.map_zero_eq_one]
        rwa [ha, mul_one] at h1 }
  have hKker_lt : Kker < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop; apply hψ; ext x
    have hx : Additive.toMul x ∈ Kker := by rw [htop]; trivial
    exact hx
  have hcomp : Nat.card {i : Fin B.length // B.get i ∈ Kker} +
      Nat.card {i : Fin B.length // B.get i ∉ Kker} = B.length := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_fin]
    have hle := Fintype.card_subtype_le (fun i : Fin B.length => B.get i ∈ Kker)
    simp only [Fintype.card_fin] at hle; omega
  have hnot_ker_card : L₀ ≤ (Nat.card {i : Fin B.length // B.get i ∉ Kker} : ℝ) := by
    by_cases hbot : Kker = ⊥
    · have h0 : Nat.card {i : Fin B.length // B.get i ∈ Kker} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun i => hB_ne _ (List.get_mem B i.1) ?_⟩
        rw [← Subgroup.mem_bot, ← hbot]; exact i.2
      have h1 : Nat.card {i : Fin B.length // B.get i ∉ Kker} = B.length := by omega
      rw [h1]; have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      calc L₀ = 1 * L₀ := (one_mul L₀).symm
        _ ≤ (k : ℝ) * L₀ := by gcongr
        _ ≤ (B.length : ℝ) := hm_ge
    · have hcf_lt : ArithmeticFunction.cardFactors (Nat.card Kker) ≤ k - 1 := by
        have := cardFactors_lt_of_lt_subgroup hKker_lt
        rw [Subgroup.card_top, ← hk_eq] at this; omega
      have hmin_ker := hmin Kker hbot hKker_lt
      have hcomp_r : (Nat.card {i : Fin B.length // B.get i ∈ Kker} : ℝ) +
          (Nat.card {i : Fin B.length // B.get i ∉ Kker} : ℝ) = (B.length : ℝ) := by
        exact_mod_cast hcomp
      have hcf_r : (ArithmeticFunction.cardFactors (Nat.card Kker) : ℝ) ≤ (k : ℝ) - 1 := by
        simpa [Nat.cast_sub hk_pos] using (by exact_mod_cast hcf_lt :
          (ArithmeticFunction.cardFactors (Nat.card Kker) : ℝ) ≤ ((k - 1 : ℕ) : ℝ))
      have h1 : (Nat.card {i : Fin B.length // B.get i ∈ Kker} : ℝ) ≤ ((k : ℝ) - 1) * L₀ := by
        have : (ArithmeticFunction.cardFactors (Nat.card Kker) : ℝ) * L₀ ≤ ((k : ℝ) - 1) * L₀ := by
          gcongr
        linarith
      linarith
  have hlam_r : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam_pos
  have hterm_ge : ∀ i : Fin B.length, B.get i ∉ Kker →
      (1 / (lam : ℝ) ^ 2) ≤ ((phase (B.get i) : ℝ) / (lam : ℝ)) ^ 2 := fun i hi => by
    have hne0 : phase (B.get i) ≠ 0 := fun h0 => hi ((hphase_zero (B.get i)).mp h0)
    have hna : (1 : ℝ) ≤ ((phase (B.get i)).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hne0
    have hsq_eq : (phase (B.get i) : ℝ) ^ 2 = ((phase (B.get i)).natAbs : ℝ) ^ 2 := by
      rcases Int.natAbs_eq (phase (B.get i)) with h | h
      · have h' := congrArg (Int.cast : ℤ → ℝ) h; simp only [Int.cast_natCast] at h'; rw [h']
      · have h' := congrArg (Int.cast : ℤ → ℝ) h
        simp only [Int.cast_natCast, Int.cast_neg] at h'; rw [h']; ring
    have hsq : (1 : ℝ) ≤ (phase (B.get i) : ℝ) ^ 2 := by rw [hsq_eq]; nlinarith
    rw [div_pow]; exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hlam_r)).mpr hsq
  have hcard_f : Nat.card {i : Fin B.length // B.get i ∉ Kker} =
      (Finset.univ.filter fun i : Fin B.length => B.get i ∉ Kker).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_filt : (Nat.card {i : Fin B.length // B.get i ∉ Kker} : ℝ) * (1 / (lam : ℝ) ^ 2) ≤
      ∑ i : Fin B.length, ((phase (B.get i) : ℝ) / (lam : ℝ)) ^ 2 := by
    rw [hcard_f]
    calc ((Finset.univ.filter fun i : Fin B.length => B.get i ∉ Kker).card : ℝ) *
          (1 / (lam : ℝ) ^ 2)
        = ∑ _ ∈ Finset.univ.filter (fun i : Fin B.length => B.get i ∉ Kker),
            (1 / (lam : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin B.length => B.get i ∉ Kker),
            ((phase (B.get i) : ℝ) / (lam : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i hi => hterm_ge i (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          sq_nonneg _
  have hdiv_L₀ : Q₀ ≤ L₀ * (1 / (lam : ℝ) ^ 2) := by
    rw [hL₀_eq]; field_simp [hlam_r.ne']; rfl
  exact le_trans hdiv_L₀ (le_trans (by gcongr) hsum_filt)

private lemma slice_sum_le_geom {H : Type*} [CommGroup H] [Finite H]
    (B B' : List H) (hB'_len : B'.length + 1 = B.length)
    (hB'_get : ∀ i : Fin B'.length, B'.get i = B.get ⟨i.1, by omega⟩)
    (lam Om : ℕ) (hlam_ge : 2 ≤ lam) (hOm_ge : 1 ≤ Om)
    (D Q₀ L₀ : ℝ) (hD_eq : D = 3 * (lam : ℝ) * (Om : ℝ))
    (hlogD_gt1 : 1 < Real.log D) (hQ₀_eq : Q₀ = 5 * Real.log D)
    (hL₀_eq : L₀ = (lam : ℝ) ^ 2 * Q₀)
    (phaseInt : AddChar (Additive H) ℂ → H → ℤ)
    (hphase_abs : ∀ ψ g, |2 * phaseInt ψ g| ≤ lam)
    (hphase_exp : ∀ ψ g, ψ (Additive.ofMul g) =
      Complex.exp (2 * Real.pi * Complex.I * (phaseInt ψ g : ℂ) / (lam : ℂ)))
    (N : ℕ) (hN_pos : 0 < N) (T_N : Fin N → Finset (Fin B.length))
    (hT_N : ∀ r, (T_N r).card ≤ Om ∧ Subgroup.closure (B.get '' (T_N r : Set (Fin B.length))) = ⊤)
    (havg : ∀ (f : Fin B.length → ℝ), (∀ i, 0 ≤ f i) →
      (∑ r : Fin N, ∑ i ∈ T_N r, f i) / (N : ℝ) ≤ (2 / L₀) * ∑ i : Fin B.length, f i)
    (Q_fn : AddChar (Additive H) ℂ → ℝ)
    (hQ_def : ∀ ψ, Q_fn ψ = ∑ i : Fin B.length, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2)
    (S_u : ℕ → Finset (AddChar (Additive H) ℂ))
    (hS_u_def : ∀ u, S_u u =
      let _ := Fintype.ofFinite H
      ((Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0).filter
        (fun ψ => Q₀ + (u : ℝ) ≤ Q_fn ψ ∧ Q_fn ψ < Q₀ + ((u + 1 : ℕ) : ℝ)))
    (u : ℕ) :
    ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
      (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u := by
  classical
  have := Fintype.ofFinite H
  have hD_ge6 : 6 ≤ D := by
    have : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
    have : (1 : ℝ) ≤ (Om : ℝ) := by exact_mod_cast hOm_ge
    rw [hD_eq]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hQ₀_gt5 : 5 < Q₀ := by rw [hQ₀_eq]; linarith
  have hQ₀_ne : Q₀ ≠ 0 := by linarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  have hL₀_pos : 0 < L₀ := by rw [hL₀_eq]; exact mul_pos (sq_pos_of_pos hlam_pos) (by linarith)
  have hcard_bd : ((S_u u).card : ℝ) ≤ 3 * D ^ (⌊3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀⌋₊) := by
    by_cases hSu_empty : S_u u = ∅
    · rw [hSu_empty, Finset.card_empty, Nat.cast_zero]; positivity
    · let Q_hi : ℝ := Q₀ + ((u + 1 : ℕ) : ℝ)
      let f : Fin B.length → ℝ := fun i =>
        ∑ ψ ∈ S_u u, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2
      have havg_f := havg f (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_f_eq : ∑ i : Fin B.length, f i = ∑ ψ ∈ S_u u, Q_fn ψ := by
        simp_rw [f, hQ_def]; exact Finset.sum_comm
      have hsum_Q_le : ∑ ψ ∈ S_u u, Q_fn ψ ≤ ((S_u u).card : ℝ) * Q_hi := by
        calc ∑ ψ ∈ S_u u, Q_fn ψ ≤ ∑ _ ∈ S_u u, Q_hi := Finset.sum_le_sum fun ψ hψ => by
                rw [hS_u_def] at hψ; exact (Finset.mem_filter.mp hψ).2.2.le
          _ = ((S_u u).card : ℝ) * Q_hi := by rw [Finset.sum_const, nsmul_eq_mul]
      have havg_le : (∑ r : Fin N, ∑ ψ ∈ S_u u,
          ∑ i ∈ T_N r, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2) / (N : ℝ) ≤
          ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := by
        have hswap1 : ∑ r : Fin N, ∑ ψ ∈ S_u u, ∑ i ∈ T_N r,
              ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 = ∑ r : Fin N, ∑ i ∈ T_N r, f i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1]
        calc (∑ r : Fin N, ∑ i ∈ T_N r, f i) / (N : ℝ)
            ≤ (2 / L₀) * ∑ i : Fin B.length, f i := havg_f
          _ = (2 / L₀) * ∑ ψ ∈ S_u u, Q_fn ψ := by rw [hsum_f_eq]
          _ ≤ (2 / L₀) * (((S_u u).card : ℝ) * Q_hi) := by gcongr
          _ = ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := by ring
      have hex_r : ∃ r : Fin N, (∑ ψ ∈ S_u u, ∑ i ∈ T_N r,
          ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2) ≤ ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := by
        by_contra hnot; push Not at hnot
        have hgt : ((S_u u).card : ℝ) * (2 * Q_hi / L₀) * (N : ℝ) < ∑ r : Fin N, ∑ ψ ∈ S_u u,
            ∑ i ∈ T_N r, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 := by
          calc ((S_u u).card : ℝ) * (2 * Q_hi / L₀) * (N : ℝ)
              = ∑ _ : Fin N, ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ < _ := Finset.sum_lt_sum (fun r _ => (hnot r).le)
                ⟨⟨0, hN_pos⟩, Finset.mem_univ _, hnot ⟨0, hN_pos⟩⟩
        linarith [(div_le_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))).mp havg_le]
      obtain ⟨r₀, hr₀⟩ := hex_r
      let S' := (S_u u).filter fun ψ =>
        ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 ≤ 3 * Q_hi / L₀
      have hS'_card : (S_u u).card ≤ 3 * S'.card := by
        let Sbad := (S_u u).filter fun ψ =>
          3 * Q_hi / L₀ < ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2
        have hpart : S'.card + Sbad.card = (S_u u).card := by
          simp only [S', Sbad, Finset.card_filter, ← Finset.sum_add_distrib]
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_congr rfl fun ψ _ => by split_ifs <;> linarith
        have hbad_le : (Sbad.card : ℝ) * (3 * Q_hi / L₀) ≤
            ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := by
          calc (Sbad.card : ℝ) * (3 * Q_hi / L₀)
              = ∑ _ ∈ Sbad, (3 * Q_hi / L₀) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ ψ ∈ Sbad, ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun ψ hψ => (Finset.mem_filter.mp hψ).2.le
            _ ≤ ∑ ψ ∈ S_u u, ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ ≤ ((S_u u).card : ℝ) * (2 * Q_hi / L₀) := hr₀
        have h1 : (3 * (Sbad.card : ℝ)) * (Q_hi / L₀) ≤
            (2 * ((S_u u).card : ℝ)) * (Q_hi / L₀) := by
          linarith [show (3 * (Sbad.card : ℝ)) * (Q_hi / L₀) = (Sbad.card : ℝ) * (3 * Q_hi / L₀) by
              ring,
            show (2 * ((S_u u).card : ℝ)) * (Q_hi / L₀) = ((S_u u).card : ℝ) * (2 * Q_hi / L₀) by
              ring]
        have hbad_nat : 3 * Sbad.card ≤ 2 * (S_u u).card := by
          exact_mod_cast le_of_mul_le_mul_right h1 (by positivity : 0 < Q_hi / L₀)
        omega
      let M_u := ⌊3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀⌋₊
      have hM_u_eq : M_u = ⌊3 * (lam : ℝ) ^ 2 * Q_hi / L₀⌋₊ := by
        dsimp only [M_u, Q_hi]; congr 1; rw [hL₀_eq]; field_simp [hlam_pos.ne', hQ₀_ne]
      let eT : Fin (T_N r₀).card ≃ T_N r₀ := (T_N r₀).equivFin.symm
      let phaseVec : AddChar (Additive H) ℂ → (Fin (T_N r₀).card → ℤ) := fun ψ j =>
        phaseInt ψ (B.get (eT j).1)
      have hphaseVec_inj : Set.InjOn phaseVec S' := fun ψ₁ _ ψ₂ _ heq => by
        refine addChar_eq_of_eq_on_closure ψ₁ ψ₂
          (B.get '' (T_N r₀ : Set (Fin B.length))) (hT_N r₀).2 ?_
        rintro _ ⟨i, hiT, rfl⟩
        let j : Fin (T_N r₀).card := (T_N r₀).equivFin ⟨i, hiT⟩
        have hj_eq : (eT j).1 = i := by simp [eT, j]
        have hvec := congrFun heq j; dsimp [phaseVec] at hvec; rw [hj_eq] at hvec
        change phaseInt ψ₁ (B.get i) = phaseInt ψ₂ (B.get i) at hvec
        rw [hphase_exp ψ₁ (B.get i), hphase_exp ψ₂ (B.get i), hvec]
      have hphaseVec_bd : ∀ ψ ∈ S', ∑ j : Fin (T_N r₀).card, (phaseVec ψ j).natAbs ≤ M_u :=
        fun ψ hψ => by
        have hψ_bd := (Finset.mem_filter.mp hψ).2
        have h1 : ∀ j : Fin (T_N r₀).card,
            ((phaseVec ψ j).natAbs : ℝ) ≤ ((phaseInt ψ (B.get (eT j).1) : ℝ)) ^ 2 := fun j => by
          rcases eq_or_ne (phaseVec ψ j).natAbs 0 with hz | hnz
          · simp only [hz, Nat.cast_zero, sq_nonneg]
          · have hge1 : (1 : ℝ) ≤ ((phaseVec ψ j).natAbs : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hnz
            have hsq : ((phaseVec ψ j).natAbs : ℝ) ≤ ((phaseVec ψ j).natAbs : ℝ) ^ 2 := by nlinarith
            simpa [phaseVec] using hsq
        have hsum_eT : ∑ j : Fin (T_N r₀).card, ((phaseInt ψ (B.get (eT j).1) : ℝ)) ^ 2 =
            ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ)) ^ 2 := by
          rw [← Finset.sum_coe_sort (T_N r₀)]
          exact Equiv.sum_comp eT (fun x : T_N r₀ => ((phaseInt ψ (B.get x.1) : ℝ)) ^ 2)
        have hlam_sq_pos : (0 : ℝ) < (lam : ℝ) ^ 2 := by positivity
        have hsum_int : ((∑ j : Fin (T_N r₀).card, (phaseVec ψ j).natAbs : ℕ) : ℝ) ≤
            3 * (lam : ℝ) ^ 2 * Q_hi / L₀ := by
          calc ((∑ j : Fin (T_N r₀).card, (phaseVec ψ j).natAbs : ℕ) : ℝ)
              = ∑ j : Fin (T_N r₀).card, ((phaseVec ψ j).natAbs : ℝ) := by push_cast; rfl
            _ ≤ ∑ j : Fin (T_N r₀).card, ((phaseInt ψ (B.get (eT j).1) : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun j _ => h1 j
            _ = ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ)) ^ 2 := hsum_eT
            _ = (lam : ℝ) ^ 2 * ∑ i ∈ T_N r₀, ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
                  rw [div_pow, mul_div_cancel₀ _ hlam_sq_pos.ne']
            _ ≤ (lam : ℝ) ^ 2 * (3 * Q_hi / L₀) := by gcongr
            _ = 3 * (lam : ℝ) ^ 2 * Q_hi / L₀ := by ring
        rw [hM_u_eq]; exact Nat.le_floor hsum_int
      have hS'_le := card_l1_ball_le (T_N r₀).card M_u S' phaseVec hphaseVec_inj hphaseVec_bd
      have hbase_le : ((2 * (T_N r₀).card + 1 : ℕ) : ℝ) ≤ D := by
        have hτ : ((T_N r₀).card : ℝ) ≤ (Om : ℝ) := by exact_mod_cast (hT_N r₀).1
        have hOm1 : (1 : ℝ) ≤ (Om : ℝ) := by exact_mod_cast hOm_ge
        have hlam2 : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
        have h1 : ((2 * (T_N r₀).card + 1 : ℕ) : ℝ) ≤ 3 * (Om : ℝ) := by push_cast; linarith
        have h2 : 3 * (Om : ℝ) ≤ D := by rw [hD_eq]; nlinarith
        exact le_trans h1 h2
      have hS'_r : (S'.card : ℝ) ≤ D ^ M_u :=
        le_trans (by exact_mod_cast hS'_le) (pow_le_pow_left₀ (by positivity) hbase_le M_u)
      have hS_u_r : ((S_u u).card : ℝ) ≤ 3 * (S'.card : ℝ) := by exact_mod_cast hS'_card
      exact le_trans hS_u_r (by gcongr)
  have hprod_bound : ∀ ψ : AddChar (Additive H) ℂ,
      ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
        Real.exp (9 / 8 - (9 / 2) * Q_fn ψ) := fun ψ => by
    have hterm_le : ∀ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
        Real.exp (-(9 / 2) * ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) := fun i => by
      have hθ : 2 * Real.pi * Complex.I * ((phaseInt ψ (B'.get i) : ℂ) / (lam : ℂ)) =
          2 * Real.pi * Complex.I * (((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hphase_exp ψ (B'.get i), mul_div_assoc, hθ, norm_one_add_cexp_half]
      refine abs_cos_pi_mul_le_exp ?_
      have h2a : |2 * (phaseInt ψ (B'.get i) : ℝ)| ≤ (lam : ℝ) := by exact_mod_cast hphase_abs ψ _
      rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ (by positivity)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2a; linarith
    have hprod_exp : ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
        Real.exp (-(9 / 2) * ∑ i : Fin B'.length,
          ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) := by
      calc ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖
          ≤ ∏ i : Fin B'.length, Real.exp (-(9 / 2) *
              ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hterm_le i)
        _ = Real.exp (∑ i : Fin B'.length, -(9 / 2) *
              ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) := by rw [Real.exp_sum]
        _ = Real.exp (-(9 / 2) * ∑ i : Fin B'.length,
              ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) := by rw [Finset.mul_sum]
    have hQ_diff : Q_fn ψ - 1 / 4 ≤
        ∑ i : Fin B'.length, ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2 := by
      have hget_last : Q_fn ψ =
          (∑ i : Fin B'.length, ((phaseInt ψ (B'.get i) : ℝ) / (lam : ℝ)) ^ 2) +
          ((phaseInt ψ (B.get ⟨B'.length, by omega⟩) : ℝ) / (lam : ℝ)) ^ 2 := by
        rw [hQ_def]
        let e : Fin B.length ≃ Fin (B'.length + 1) := (Fin.castOrderIso hB'_len.symm).toEquiv
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hB'_get i]; congr 3
      have hlast_le : ((phaseInt ψ (B.get ⟨B'.length, by omega⟩) : ℝ) / (lam : ℝ)) ^ 2 ≤ 1 / 4 := by
        have h2a : |2 * (phaseInt ψ (B.get ⟨B'.length, by omega⟩) : ℝ)| ≤ (lam : ℝ) := by
          exact_mod_cast hphase_abs ψ _
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2a
        have habs : |(phaseInt ψ (B.get ⟨B'.length, by omega⟩) : ℝ) / (lam : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ (by positivity)]; linarith
        linarith [sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2]
      linarith
    exact le_trans hprod_exp (Real.exp_le_exp.mpr (by linarith))
  have hsum_le : ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
      ((S_u u).card : ℝ) * Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) := by
    calc ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖
        ≤ ∑ _ ∈ S_u u, Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) :=
          Finset.sum_le_sum fun ψ hψ => le_trans (hprod_bound ψ) (Real.exp_le_exp.mpr (by
            rw [hS_u_def] at hψ; linarith [(Finset.mem_filter.mp hψ).2.1]))
      _ = ((S_u u).card : ℝ) * Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let M_u := ⌊3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀⌋₊
  have hM_le : (M_u : ℝ) ≤ 3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀ :=
    Nat.floor_le (by positivity : 0 ≤ 3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀)
  have hD_pow : D ^ M_u ≤ Real.exp ((3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀) * Real.log D) := by
    calc D ^ M_u = (Real.exp (Real.log D)) ^ M_u := by rw [Real.exp_log hD_pos]
      _ = Real.exp ((M_u : ℝ) * Real.log D) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM_le (by linarith))
  have hexp_eval : Real.exp ((3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀) * Real.log D) *
      Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) ≤ Real.exp (-(17 : ℝ) - (u : ℝ)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlog_ne : Real.log D ≠ 0 := by linarith
    have hQ₀_eq' : 3 * ((u + 1 : ℕ) : ℝ) / Q₀ * Real.log D = (3 / 5 : ℝ) * ((u : ℝ) + 1) := by
      rw [hQ₀_eq]; push_cast; field_simp [hlog_ne]
    have h39 : (3 - (45 / 2 : ℝ)) * Real.log D ≤ (3 - (45 / 2 : ℝ)) * 1 := by nlinarith
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    calc (3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀) * Real.log D + (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ)))
        = (3 - 45 / 2) * Real.log D + (3 * ((u + 1 : ℕ) : ℝ) / Q₀ * Real.log D) +
            9 / 8 - (9 / 2) * (u : ℝ) := by rw [hQ₀_eq]; ring
      _ = (3 - 45 / 2) * Real.log D + (3 / 5) * ((u : ℝ) + 1) + 9 / 8 - (9 / 2) * (u : ℝ) := by
          rw [hQ₀_eq']
      _ ≤ -(17 : ℝ) - (u : ℝ) := by linarith
  have hexp_17 : 3 * Real.exp (-(17 : ℝ) - (u : ℝ)) ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u := by
    have h17 : 3 * Real.exp (-17 : ℝ) ≤ 1 / 100 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he8 : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
      rw [← Real.exp_nat_mul, mul_one] at he8
      have he8' : (256 : ℝ) < Real.exp 8 := by norm_num at he8; exact he8
      have he17 : (300 : ℝ) ≤ Real.exp 17 := by
        have h16 : (65536 : ℝ) < Real.exp 8 * Real.exp 8 := by nlinarith
        have h17_e : Real.exp 8 * Real.exp 8 * Real.exp 1 = Real.exp 17 := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        nlinarith
      rw [Real.exp_neg]
      calc 3 * (Real.exp 17)⁻¹ = 3 / Real.exp 17 := by ring
        _ ≤ 3 / 300 := by gcongr
        _ = 1 / 100 := by norm_num
    have hu_exp : Real.exp (-(u : ℝ)) ≤ (1 / 2 : ℝ) ^ u := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2e : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he.le
      rw [Real.exp_neg, show (u : ℝ) = (u : ℝ) * 1 by ring]
      have hexp_u : (Real.exp ((u : ℕ) * 1))⁻¹ = ((Real.exp 1)⁻¹) ^ u := by
        rw [Real.exp_nat_mul, inv_pow]
      rw [hexp_u]; exact pow_le_pow_left₀ (by positivity) h2e u
    rw [show -(17 : ℝ) - (u : ℝ) = -17 + -(u : ℝ) by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul h17 hu_exp (Real.exp_pos _).le (by positivity)
  calc ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖
      ≤ ((S_u u).card : ℝ) * Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) := hsum_le
    _ ≤ (3 * D ^ M_u) * Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) := by gcongr
    _ ≤ (3 * Real.exp ((3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀) * Real.log D)) *
          Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ))) := by gcongr
    _ = 3 * (Real.exp ((3 + 3 * ((u + 1 : ℕ) : ℝ) / Q₀) * Real.log D) *
          Real.exp (9 / 8 - (9 / 2) * (Q₀ + (u : ℝ)))) := by ring
    _ ≤ 3 * Real.exp (-(17 : ℝ) - (u : ℝ)) := by gcongr
    _ ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u := hexp_17

/-- For any list `A` of nonidentity elements in a finite nontrivial commutative group `G`, there
exists a nontrivial subgroup `H ≤ G` such that if `matomakiSubseqThreshold G ≤ A.length`, every
element `h ∈ H` is the product of a nonempty sublist of `A` whose entries all belong to `H`. -/
theorem exists_nontrivial_subgroup_sublist_prod_eq
    {G : Type*} [CommGroup G] [Fintype G] [Nontrivial G]
    (A : List G) (hA : ∀ g ∈ A, g ≠ 1) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧
      (matomakiSubseqThreshold G ≤ A.length →
        ∀ h ∈ H, ∃ L : List G, L ≠ [] ∧ L.Sublist A ∧ (∀ x ∈ L, x ∈ H) ∧ L.prod = h) := by
  classical
  by_cases hlen : matomakiSubseqThreshold G ≤ A.length
  · let lam := maxElementOrder G; let Om := ArithmeticFunction.cardFactors (Fintype.card G)
    have hlam_ge : 2 ≤ lam := two_le_maxElementOrder G
    have hOm_ge : 1 ≤ Om := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Fintype.one_lt_card
    let D : ℝ := 3 * (lam : ℝ) * (Om : ℝ)
    have hD_ge6 : 6 ≤ D := by
      have : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
      have : (1 : ℝ) ≤ (Om : ℝ) := by exact_mod_cast hOm_ge
      dsimp [D]; nlinarith
    have hlogD_gt1 : 1 < Real.log D := by
      have hexp1 : Real.exp 1 < D := by linarith [Real.exp_one_lt_d9, hD_ge6]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log D := Real.log_lt_log (Real.exp_pos 1) hexp1
    let Q₀ : ℝ := 5 * Real.log D; let L₀ : ℝ := (lam : ℝ) ^ 2 * Q₀
    have hQ₀_gt5 : 5 < Q₀ := by dsimp [Q₀]; linarith
    have hL₀_gt20 : 20 < L₀ := by
      have hlam2 : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
      have hlam4 : (4 : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
      dsimp [L₀]; nlinarith
    let good : Subgroup G → Prop := fun K =>
      K ≠ ⊥ ∧ (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) * L₀ ≤
        ((A.filter (· ∈ K)).length : ℝ)
    let S_good : Finset (Subgroup G) := Finset.univ.filter good
    have htop_good : (⊤ : Subgroup G) ∈ S_good := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, top_ne_bot, ?_⟩
      have hcard_top : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
        rw [Subgroup.card_top, Nat.card_eq_fintype_card]
      have hfilt : A.filter (· ∈ (⊤ : Subgroup G)) = A := by
        rw [List.filter_eq_self]; intro g _; simp
      rw [hcard_top, hfilt]
      have hceil : ((matomakiSubseqThreshold G : ℕ) : ℝ) ≤ (A.length : ℝ) := by exact_mod_cast hlen
      have hthresh : (Om : ℝ) * L₀ ≤ (matomakiSubseqThreshold G : ℝ) := by
        rw [matomakiSubseqThreshold_def]
        have : (Om : ℝ) * L₀ = (5 : ℝ) * (lam : ℝ) ^ 2 * (Om : ℝ) * Real.log D := by
          dsimp [L₀, Q₀, D]; ring
        rw [this]; exact Nat.le_ceil _
      exact le_trans hthresh hceil
    obtain ⟨H, hH_mem, hH_min⟩ :=
      Finset.exists_min_image S_good (fun K : Subgroup G => Nat.card K) ⟨⊤, htop_good⟩
    have hH_good : good H := (Finset.mem_filter.mp hH_mem).2
    have hH_ne : H ≠ ⊥ := hH_good.1
    have hH_nt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
    let A_H := A.filter (· ∈ H)
    let B : List H := A_H.pmap (fun g hg => ⟨g, hg⟩)
      (fun g hg => by simpa using (List.mem_filter.mp hg).2)
    have hB_map : B.map Subtype.val = A_H := by simp [B, List.map_pmap, List.pmap_eq_map]
    have hB_len : B.length = A_H.length := by rw [← hB_map, List.length_map]
    have hB_ne : ∀ b ∈ B, b ≠ 1 := fun b hb h1 => by
      have hval : b.1 ∈ A_H := by rw [← hB_map]; exact List.mem_map_of_mem hb
      exact hA b.1 (List.mem_filter.mp hval).1 (congrArg Subtype.val h1)
    let k := ArithmeticFunction.cardFactors (Nat.card H)
    have hk_pos : 1 ≤ k := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Finite.one_lt_card
    have hk_le_Om : k ≤ Om := by
      by_cases hHtop : H = ⊤
      · subst hHtop; simp [k, Om, Nat.card_eq_fintype_card]
      · exact (cardFactors_lt_of_lt_subgroup (lt_top_iff_ne_top.mpr hHtop)).le.trans (by
          simp [Om, Nat.card_eq_fintype_card])
    have hm_ge : (k : ℝ) * L₀ ≤ (B.length : ℝ) := by rw [hB_len]; exact hH_good.2
    have hm_ge21 : 21 ≤ B.length := by
      have : (20 : ℝ) < (B.length : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith
      by_contra hlt; have : (B.length : ℝ) ≤ 20 := by exact_mod_cast (by omega : B.length ≤ 20)
      linarith
    have hmin_sub : ∀ K : Subgroup H, K ≠ ⊥ → K < ⊤ →
        (Nat.card {i : Fin B.length // B.get i ∈ K} : ℝ) <
          (ArithmeticFunction.cardFactors (Nat.card K) : ℝ) * L₀ := fun K hK_ne hK_lt => by
      let K' : Subgroup G := K.map H.subtype
      have hK'_ne : K' ≠ ⊥ := fun hbot => hK_ne <| eq_bot_iff.mpr fun x hx => by
        have hx' : (x : G) ∈ K' := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hx'; exact Subtype.ext hx'
      have hK'_lt_H : K' < H := by
        rw [lt_iff_le_not_ge]
        refine ⟨by rintro _ ⟨x, _, rfl⟩; exact x.2,
          fun hle => hK_lt.ne <| eq_top_iff.mpr fun x _ => ?_⟩
        obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp (hle x.2); exact Subtype.ext hyx ▸ hyK
      have hcard_K' : Nat.card K' = Nat.card K :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : K => (⟨(x.1 : G), Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ : K'))
          ⟨fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z : K' => (z.1 : G)) hab)),
           fun y => by
            obtain ⟨x, hxK, hxy⟩ := Subgroup.mem_map.mp y.2
            exact ⟨⟨x, hxK⟩, Subtype.ext hxy⟩⟩).symm
      have hlt_card : Nat.card K' < Nat.card H := by
        rcases Subgroup.card_dvd_of_le hK'_lt_H.le with ⟨q, hq⟩
        have hpos : 0 < Nat.card K' := Nat.card_pos
        have hq1 : 1 < q := by
          by_contra hle; rcases eq_or_ne q 0 with rfl | hq0
          · have : 0 < Nat.card H := Nat.card_pos; rw [hq] at this; omega
          · have hqeq : q = 1 := by omega
            rw [hqeq, mul_one] at hq
            exact hK'_lt_H.ne (Subgroup.eq_of_le_of_card_ge hK'_lt_H.le hq.le)
        nlinarith
      have hK'_not_good : ¬ good K' := fun hg => by
        have := hH_min K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩); omega
      have hK'_lt_thresh : ((A.filter (· ∈ K')).length : ℝ) <
          (ArithmeticFunction.cardFactors (Nat.card K') : ℝ) * L₀ := by
        by_contra hge; push Not at hge; exact hK'_not_good ⟨hK'_ne, hge⟩
      rw [filter_subgroup_card_eq A H A_H rfl B hB_map K, ← hcard_K']; exact hK'_lt_thresh
    obtain ⟨N, T_N, hN_pos, hT_N, havg⟩ :=
      exists_balanced_generating_tuples B hB_ne L₀ hL₀_gt20.le k rfl hm_ge hmin_sub
    have hT_N' : ∀ r, (T_N r).card ≤ Om ∧
        Subgroup.closure (B.get '' (T_N r : Set (Fin B.length))) = ⊤ := fun r =>
      ⟨le_trans (hT_N r).1 hk_le_Om, (hT_N r).2⟩
    have hpow_lam : ∀ (ψ : AddChar (Additive H) ℂ) (g : H),
        ψ (Additive.ofMul g) ^ lam = 1 := fun ψ g => by
      have hgdvd : orderOf g ∣ lam := by
        have h1 : orderOf (g : G) = orderOf g :=
          orderOf_injective H.subtype Subtype.coe_injective g
        have hg_exp : (g : G) ^ lam = 1 := by
          change (g : G) ^ maxElementOrder G = 1
          rw [maxElementOrder_eq_exponent G]; exact Monoid.pow_exponent_eq_one _
        exact h1 ▸ orderOf_dvd_iff_pow_eq_one.mpr hg_exp
      rw [← AddChar.map_nsmul_eq_pow]
      have hzero : lam • Additive.ofMul g = 0 := by
        change g ^ lam = 1; exact orderOf_dvd_iff_pow_eq_one.mp hgdvd
      rw [hzero, AddChar.map_zero_eq_one]
    choose phaseInt hphase_abs hphase_exp hphase_zero using
      fun (ψ : AddChar (Additive H) ℂ) (g : H) =>
        exists_balanced_phase_int (by omega : 1 ≤ lam) (hpow_lam ψ g)
    let Q_fn : AddChar (Additive H) ℂ → ℝ := fun ψ =>
      ∑ i : Fin B.length, (((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2)
    have hQ_ge : ∀ ψ : AddChar (Additive H) ℂ, ψ ≠ 0 → Q₀ ≤ Q_fn ψ := fun ψ hψ =>
      addChar_ker_Q_ge B hB_ne L₀ Q₀ (by linarith) lam k hk_pos (by omega) rfl hm_ge hmin_sub rfl
        ψ hψ (phaseInt ψ) (hphase_zero ψ)
    have hQ_le : ∀ ψ : AddChar (Additive H) ℂ, Q_fn ψ ≤ (B.length : ℝ) / 4 := fun ψ => by
      have hterm : ∀ i : Fin B.length,
          ((phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)) ^ 2 ≤ 1 / 4 := fun i => by
        have h2a : |2 * (phaseInt ψ (B.get i) : ℝ)| ≤ (lam : ℝ) := by
          exact_mod_cast hphase_abs ψ (B.get i)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2a
        have habs : |(phaseInt ψ (B.get i) : ℝ) / (lam : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (lam : ℝ)),
            div_le_iff₀ (by positivity)]; linarith
        linarith [sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2]
      calc Q_fn ψ ≤ ∑ _ : Fin B.length, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = (B.length : ℝ) / 4 := by simp [Finset.sum_const]; ring
    let B' := B.dropLast
    have hB_split : B = B' ++ [B.getLast (List.ne_nil_of_length_pos (by omega))] :=
      (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm
    have hB'_len : B'.length + 1 = B.length := by simp [B', List.length_dropLast]; omega
    have hB'_get : ∀ i : Fin B'.length, B'.get i = B.get ⟨i.1, by omega⟩ := fun i => by
      simp only [List.get_eq_getElem, B', List.getElem_dropLast]
    let S_u : ℕ → Finset (AddChar (Additive H) ℂ) := fun u =>
      ((Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0).filter
        (fun ψ => Q₀ + (u : ℝ) ≤ Q_fn ψ ∧ Q_fn ψ < Q₀ + ((u + 1 : ℕ) : ℝ))
    have hslice : ∀ u,
        ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
          (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u := fun u =>
      slice_sum_le_geom B B' hB'_len hB'_get lam Om hlam_ge hOm_ge D Q₀ L₀
        rfl hlogD_gt1 rfl rfl phaseInt hphase_abs hphase_exp N hN_pos T_N hT_N' havg
        Q_fn (fun _ => rfl) S_u (fun _ => rfl) u
    have hcover : (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0 ⊆
        (Finset.range (B.length + 1)).biUnion S_u := fun ψ hψ => by
      have hlo := hQ_ge ψ (Finset.mem_erase.mp hψ).1; have hhi := hQ_le ψ
      let u := ⌊Q_fn ψ - Q₀⌋₊
      have hu_lt : u < B.length + 1 := by
        have h1 : (u : ℝ) ≤ Q_fn ψ - Q₀ := Nat.floor_le (by linarith)
        have hBnn : (0 : ℝ) ≤ (B.length : ℝ) := Nat.cast_nonneg _
        exact_mod_cast (by push_cast; linarith : (u : ℝ) < ((B.length + 1 : ℕ) : ℝ))
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu_lt, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hψ, by linarith [Nat.floor_le (by linarith : 0 ≤ Q_fn ψ - Q₀)],
        by have := Nat.lt_floor_add_one (Q_fn ψ - Q₀); push_cast; linarith⟩
    have htotal_lt :
        ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive H) ℂ)).erase 0,
          ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ < 1 := by
      have hdisj : (Finset.range (B.length + 1) : Set ℕ).PairwiseDisjoint S_u :=
        fun u₁ _ u₂ _ hne => by
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro ψ h₁ h₂
        rcases Finset.mem_filter.mp h₁ with ⟨_, h₁a, h₁b⟩
        rcases Finset.mem_filter.mp h₂ with ⟨_, h₂a, h₂b⟩
        push_cast at h₁b h₂b
        have ha : u₁ < u₂ + 1 := by exact_mod_cast (by linarith : (u₁ : ℝ) < (u₂ + 1 : ℝ))
        have hb : u₂ < u₁ + 1 := by exact_mod_cast (by linarith : (u₂ : ℝ) < (u₁ + 1 : ℝ))
        exact hne (by omega)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover
        (f := fun ψ => ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have h2 := Finset.sum_biUnion (f := fun ψ =>
        ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖) hdisj
      have h3 : ∑ u ∈ Finset.range (B.length + 1),
            ∑ ψ ∈ S_u u, ∏ i : Fin B'.length, ‖(1 + ψ (Additive.ofMul (B'.get i))) / 2‖ ≤
          ∑ u ∈ Finset.range (B.length + 1), (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u :=
        Finset.sum_le_sum fun u _ => hslice u
      have hgeom : ∑ u ∈ Finset.range (B.length + 1), (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ u < 1 := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpow_pos : 0 < (1 / 2 : ℝ) ^ (B.length + 1) := by positivity
        have heq : ((1 / 2 : ℝ) ^ (B.length + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (B.length + 1) := by ring
        rw [heq]; linarith
      linarith
    refine ⟨H, hH_ne, fun _ h hh => ?_⟩
    let b_last := B.getLast (List.ne_nil_of_length_pos (by omega))
    obtain ⟨L', hL'_sub, hL'_prod⟩ :=
      exists_sublist_prod_eq_of_char_sum_lt B' (⟨h, hh⟩ * b_last⁻¹) htotal_lt
    let L_H := L' ++ [b_last]
    have hL_H_sub : L_H.Sublist B := by
      rw [hB_split]; exact List.Sublist.append hL'_sub (List.Sublist.refl [b_last])
    have hL_H_prod : L_H.prod = ⟨h, hh⟩ := by
      simp only [L_H, List.prod_append, List.prod_singleton, hL'_prod, inv_mul_cancel_right]
    have hmap_prod : ∀ xs : List H, (xs.map Subtype.val).prod = (xs.prod : G) := fun xs => by
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.prod_cons, ih, Subgroup.coe_mul]
    refine ⟨L_H.map Subtype.val, by simp [L_H], ?_, ?_, by rw [hmap_prod L_H, hL_H_prod]⟩
    · have hsub_AH : (L_H.map Subtype.val).Sublist A_H := by
        rw [← hB_map]; exact hL_H_sub.map Subtype.val
      exact hsub_AH.trans List.filter_sublist
    · rintro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  · refine ⟨⊤, top_ne_bot, fun h => absurd h hlen⟩

/-- Given a list `A` of nonidentity elements in a finite nontrivial commutative group `G` with
`matomakiSubseqThreshold G ≤ A.length`, there exists a nontrivial subgroup `H ≤ G` such that every
element `h ∈ H` is the product of a nonempty sublist of `A` whose entries all belong to `H`. -/
theorem exists_nontrivial_subgroup_sublist_prod_eq_of_le
    {G : Type*} [CommGroup G] [Fintype G] [Nontrivial G]
    (A : List G) (hA : ∀ g ∈ A, g ≠ 1) (hA_len : matomakiSubseqThreshold G ≤ A.length) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧
      ∀ h ∈ H, ∃ L : List G, L ≠ [] ∧ L.Sublist A ∧ (∀ x ∈ L, x ∈ H) ∧ L.prod = h := by
  obtain ⟨H, hH_ne, hH⟩ := exists_nontrivial_subgroup_sublist_prod_eq A hA
  exact ⟨H, hH_ne, hH hA_len⟩

end Papers.arxiv_2201_06939
