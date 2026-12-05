module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.Equivalence
public import Papers.arxiv_2201_07113.TernaryWeights

/-!
# Odd-Dimension Ternary Linear Codes from $B_-(f)$ and Negation Equivalence

Formalizes odd-dimension Section 4 (`\label{SectionConstruction-}`, `main.tex:974-1059`) of Rumi
Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
(`arXiv:2201.07113v1`): Gauss evaluations, preimage sizes $|D_{f(0)+i}(f)|$, kernel and dimension
of $\mathcal{C}_{D_{f(0)+1}(f)}$, weights and distribution under `ConditionOddNegGen` /
`ConditionOddNeg`, 3-weight and boundary 2-weight regimes, and negation equivalence.

## Main declarations
- `pos_sub_neg_charSum_odd_neg`, `isBentTypeMinus_and_dual_of_negSubspace_odd`,
  `card_bentNegPreimage_odd`, `ker_and_finrank_negOddCode`,
  `card_nonzero_bentNegPreimage_gt_pow_iff_odd`, `ConditionOddNegGen`, `ConditionOddNeg`,
  `ConditionOddPosGen`, `ConditionOddNegGen.finrank_lt_and_bounds`,
  `negSubspaceCode_odd_weights_and_distribution`, `negSubspaceCode_odd_threeWeight`,
  `negSubspaceCode_odd_threeWeight_zero`, `negSubspaceCode_odd_boundary_twoWeight`,
  `neg_bent_correspondence_odd`, `posOdd_hypotheses_iff_conditionOddNegGen_neg`,
  `equivPosOddConditionOddNegGen`, `isPermutationEquivalent_posOdd_negOdd`.

## Source correspondence
- Section 4 (`\label{SectionConstruction-}`, `main.tex:974-1059`): `\eqref{oddsize-}`,
  `\eqref{car--}`, odd-$n$ kernel Proposition, Remark `\ref{rem6}`, Condition `\ref{odd-}`,
  Table `\ref{tabloo4}`, and negation Remark (`main.tex:1056-1058`).

## Formalization notes

Condition `\ref{odd-}` writes $f(0) = 0$ vs. $j_0$ (`ConditionOddNegGen` /
`ConditionOddNeg`); at $r = (n+1)/2$, $E_{2 \cdot 3^{r-2}} = 0$ gives 2 weights. -/

public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction TauCeti InformationTheory
open scoped BigOperators

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (φ : ZMod 3 → M) :
    (∑ i : ZMod 3, φ i) = φ 0 + φ 1 + φ 2 := Fin.sum_univ_three φ
private lemma zmod3_cases_odd (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
private lemma zmod3_shift_cases (i a : ZMod 3) : i = a ∨ i = a + 1 ∨ i = a + 2 := by
  rcases zmod3_cases_odd (i - a) with h | h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (Or.inl (by linear_combination h))
  · exact Or.inr (Or.inr (by linear_combination h))
private lemma add_one_ne_self_odd (a : ZMod 3) : a + 1 ≠ a :=
  fun h ↦ absurd (add_left_cancel (h.trans (add_zero a).symm)) (by decide)
private lemma add_two_ne_self_odd (a : ZMod 3) : a + 2 ≠ a :=
  fun h ↦ absurd (add_left_cancel (h.trans (add_zero a).symm)) (by decide)
private lemma three_pow_odd_mod_four {n : ℕ} (hn : Odd n) : 3 ^ n % 4 = 3 := by
  obtain ⟨m, hm⟩ := hn
  rw [hm, pow_add, pow_mul, show 3 ^ 2 = 9 from rfl, pow_one, Nat.mul_mod, Nat.pow_mod]; norm_num
private lemma mul_I_rpow_three_half_of_odd {n : ℕ} (hn : Odd n) (j : ZMod 3) :
    Complex.I * Complex.ofReal ((3 : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod 3 j =
      (((3 ^ ((n - 1) / 2) : ℕ) : ℤ) : ℂ) *
        (pRootOfUnityZMod 3 (j + 1) - pRootOfUnityZMod 3 (j + 2)) := by
  obtain ⟨m, hm⟩ := hn
  have hrpow : Complex.ofReal ((3 : ℝ) ^ ((n : ℝ) / 2)) =
      ((3 ^ m : ℕ) : ℂ) * Complex.ofReal (Real.sqrt 3) := by
    have hcast : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [show (n : ℝ) / 2 = (m : ℝ) + 1 / 2 by linarith, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Complex.ofReal_mul]; norm_cast
  have hgauss := sum_legendreSym_mul_pRootOfUnityZMod (p := 3) (by decide)
  rw [sum_zmod3, show legendreSym 3 (0 : ZMod 3).val = 0 by decide,
    show legendreSym 3 (1 : ZMod 3).val = 1 by decide,
    show legendreSym 3 (2 : ZMod 3).val = -1 by decide] at hgauss
  simp only [show ¬ (3 % 4 = 1) by decide, ↓reduceIte, Int.cast_zero, zero_mul, zero_add,
    Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg, Nat.cast_ofNat] at hgauss
  rw [show (n - 1) / 2 = m by omega, hrpow, Int.cast_natCast, pRootOfUnityZMod_add,
    pRootOfUnityZMod_add]; linear_combination -(((3 ^ m : ℕ) : ℂ) * pRootOfUnityZMod 3 j) * hgauss
private lemma three_mul_coeff_of_sum_eq_diff_shift (a : ZMod 3 → ℤ) {S M : ℤ} {j : ZMod 3}
    (hsum : a 0 + a 1 + a 2 = S) (hzeta : (∑ i : ZMod 3, (a i : ℂ) * pRootOfUnityZMod 3 i) =
      (M : ℂ) * (pRootOfUnityZMod 3 (j + 1) - pRootOfUnityZMod 3 (j + 2))) :
    3 * a j = S ∧ 3 * a (j + 1) = S + 3 * M ∧ 3 * a (j + 2) = S - 3 * M := by
  let c : ZMod 3 → ℤ := fun i ↦ if i = j + 1 then M else if i = j + 2 then -M else 0
  have hc_vals : c j = 0 ∧ c (j + 1) = M ∧ c (j + 2) = -M ∧ c 0 + c 1 + c 2 = 0 := by
    rcases zmod3_cases_odd j with rfl | rfl | rfl <;>
      simp [c, show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) + 2 = 2 from rfl,
        show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl,
        show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  have hc_zeta : (∑ i : ZMod 3, (c i : ℂ) * pRootOfUnityZMod 3 i) =
      (M : ℂ) * (pRootOfUnityZMod 3 (j + 1) - pRootOfUnityZMod 3 (j + 2)) := by
    rw [sum_zmod3]; obtain ⟨h0, h1, h2, _⟩ := hc_vals
    rcases zmod3_cases_odd j with rfl | rfl | rfl
    · simp only [zero_add] at h1 h2 ⊢; rw [h0, h1, h2]; push_cast; ring
    · rw [show (1 : ZMod 3) + 1 = 2 from rfl] at h1 ⊢
      rw [show (1 : ZMod 3) + 2 = 0 from rfl] at h2 ⊢; rw [h0, h1, h2]; push_cast; ring
    · rw [show (2 : ZMod 3) + 1 = 0 from rfl] at h1 ⊢
      rw [show (2 : ZMod 3) + 2 = 1 from rfl] at h2 ⊢; rw [h0, h1, h2]; push_cast; ring
  have hd := sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq a c (hzeta.trans hc_zeta.symm)
  have h1 := hd 1; have h2 := hd 2; have hcs := hc_vals.2.2.2
  have hj0 := hd j; have hj1 := hd (j + 1); have hj2 := hd (j + 2)
  rw [hc_vals.1] at hj0; rw [hc_vals.2.1] at hj1; rw [hc_vals.2.2.1] at hj2
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma nat_cards_of_sum_pow_three (c : ZMod 3 → ℕ) {r k : ℕ} {j : ZMod 3}
    (hsum : c 0 + c 1 + c 2 = 3 ^ r) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hzeta : (∑ i : ZMod 3, ((c i : ℤ) : ℂ) * pRootOfUnityZMod 3 i) =
      ((ε * (3 ^ k : ℕ) : ℤ) : ℂ) * (pRootOfUnityZMod 3 (j + 1) - pRootOfUnityZMod 3 (j + 2))) :
    1 ≤ r ∧ k ≤ r - 1 ∧ c j = 3 ^ (r - 1) ∧
    (ε = 1 → c (j + 1) = 3 ^ (r - 1) + 3 ^ k ∧ c (j + 2) = 3 ^ (r - 1) - 3 ^ k) ∧
    (ε = -1 → c (j + 2) = 3 ^ (r - 1) + 3 ^ k) := by
  obtain ⟨h0, h1, h2⟩ := three_mul_coeff_of_sum_eq_diff_shift (S := (3 : ℤ) ^ r)
    (fun i ↦ (c i : ℤ)) (by exact_mod_cast hsum) hzeta
  have hr1 : 1 ≤ r := by by_contra h; rw [show r = 0 by omega, pow_zero] at h0; omega
  have hpr : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, mul_comm]
  have hnn : (0 : ℤ) ≤ c (j + 1) ∧ (0 : ℤ) ≤ c (j + 2) := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  have hkleZ : (3 : ℤ) ^ k ≤ (3 : ℤ) ^ (r - 1) := by
    rcases hε with rfl | rfl <;> push_cast at h1 h2 <;> omega
  have hpow_le : 3 ^ k ≤ 3 ^ (r - 1) := by exact_mod_cast hkleZ
  have hkle : k ≤ r - 1 := by
    by_contra h; exact absurd hpow_le (not_le_of_gt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine ⟨hr1, hkle, Nat.cast_injective (R := ℤ) (by push_cast; omega), fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; push_cast at h1 h2
    exact ⟨Nat.cast_injective (R := ℤ) (by push_cast; omega),
      Nat.cast_injective (R := ℤ) (by rw [Nat.cast_sub hpow_le]; push_cast; omega)⟩
  · subst h; push_cast at h2; exact Nat.cast_injective (R := ℤ) (by push_cast; omega)
variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
private lemma bentPosCharSum_zero_eq (B : LinearMap.BilinForm (ZMod 3) V) (g : V → ZMod 3) :
    bentPosCharSum B g 0 = ∑ i : ZMod 3,
      (((bentPosPreimage B g i).toFinset.card : ℤ) : ℂ) * pRootOfUnityZMod 3 i := by
  rw [bentPosCharSum_eq_sum_bentPosPreimage]; simp [pRootOfUnityZMod_zero]
private lemma bentNegCharSum_zero_eq (B : LinearMap.BilinForm (ZMod 3) V) (g : V → ZMod 3) :
    bentNegCharSum B g 0 = ∑ i : ZMod 3,
      (((bentNegPreimage B g i).toFinset.card : ℤ) : ℂ) * pRootOfUnityZMod 3 i := by
  rw [bentNegCharSum_eq_sum_bentNegPreimage]; simp [pRootOfUnityZMod_zero]

/-- Generalized odd-dimension negative sign-set subspace hypothesis bundle (`f(0) = j₀`). -/
@[expose] def ConditionOddNegGen (B : LinearMap.BilinForm (ZMod 3) V) (f : V → ZMod 3)
    (W : Submodule (ZMod 3) V) (j₀ : ZMod 3) : Prop :=
  Odd (Module.finrank (ZMod 3) V) ∧ IsNonWeaklyRegularBent B f ∧ IsPAryDualBent B f ∧
    f 0 = j₀ ∧ (∀ x : V, f x = f (-x)) ∧ (W : Set V) = paryBentNegSet B f ∧
    IsNonDegenerateSubspace B W ∧ (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W

/-- Definitional unfolding of `ConditionOddNegGen`. -/
lemma conditionOddNegGen_def (B : LinearMap.BilinForm (ZMod 3) V) (f : V → ZMod 3)
    (W : Submodule (ZMod 3) V) (j₀ : ZMod 3) :
    ConditionOddNegGen B f W j₀ = (Odd (Module.finrank (ZMod 3) V) ∧ IsNonWeaklyRegularBent B f ∧
      IsPAryDualBent B f ∧ f 0 = j₀ ∧ (∀ x : V, f x = f (-x)) ∧ (W : Set V) = paryBentNegSet B f ∧
      IsNonDegenerateSubspace B W ∧
      (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W) := rfl

/-- Logical characterization of `ConditionOddNegGen`. -/
@[simp, grind =] lemma conditionOddNegGen_iff {B : LinearMap.BilinForm (ZMod 3) V} {f : V → ZMod 3}
    {W : Submodule (ZMod 3) V} {j₀ : ZMod 3} :
    ConditionOddNegGen B f W j₀ ↔ Odd (Module.finrank (ZMod 3) V) ∧ IsNonWeaklyRegularBent B f ∧
      IsPAryDualBent B f ∧ f 0 = j₀ ∧ (∀ x : V, f x = f (-x)) ∧ (W : Set V) = paryBentNegSet B f ∧
      IsNonDegenerateSubspace B W ∧
      (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W := Iff.rfl

/-- Odd-dimension negative sign-set subspace hypothesis bundle (`f(0) = 0`). -/
abbrev ConditionOddNeg (B : LinearMap.BilinForm (ZMod 3) V) (f : V → ZMod 3)
    (W : Submodule (ZMod 3) V) : Prop := ConditionOddNegGen B f W 0

/-- Generalized odd-dimension positive sign-set subspace hypothesis bundle (`f(0) = j₀`). -/
abbrev ConditionOddPosGen (B : LinearMap.BilinForm (ZMod 3) V) (f : V → ZMod 3)
    (W : Submodule (ZMod 3) V) (j₀ : ZMod 3) : Prop :=
  Odd (Module.finrank (ZMod 3) V) ∧ IsNonWeaklyRegularBent B f ∧ IsPAryDualBent B f ∧
    f 0 = j₀ ∧ (∀ x : V, f x = f (-x)) ∧ (W : Set V) = paryBentPosSet B f ∧
    IsNonDegenerateSubspace B W ∧ (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W

variable [FiniteDimensional (ZMod 3) V]
private lemma paryBentSign_dual_shift_eq_odd {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) {f : V → ZMod 3} (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (y : V) : paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 =
      paryBentSign B (paryBentDual B f) y := by
  have hdual_even := (paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven).1
  have hwalsh : paryWalshTransform B (fun α ↦ paryBentDual B f α + B α y) 0 =
      paryWalshTransform B (paryBentDual B f) y := by
    rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Equiv.neg_apply, ← hdual_even α, map_neg, LinearMap.neg_apply, map_zero,
      LinearMap.zero_apply, hB_symm.eq y α]; congr 1; ring
  exact (eq_paryBentSign_and_paryBentDual_of_eq (by decide)
    (hwalsh.trans (paryWalshTransform_eq_ksw (by decide) hf.2 y))).1

/-- Partial character-sum difference and quadratic Gauss evaluation in odd dimension $n$. -/
theorem pos_sub_neg_charSum_odd_neg {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hf : IsPAryBent B f) (u : V) : bentPosCharSum B f u - bentNegCharSum B f u =
      -Complex.I * Complex.ofReal ((3 : ℝ) ^ ((Module.finrank (ZMod 3) V : ℝ) / 2)) *
        pRootOfUnityZMod 3 (f u) ∧
    -Complex.I * Complex.ofReal ((3 : ℝ) ^ ((Module.finrank (ZMod 3) V : ℝ) / 2)) *
        pRootOfUnityZMod 3 (f u) = ((3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) : ℕ) : ℂ) *
        (pRootOfUnityZMod 3 (f u + 2) - pRootOfUnityZMod 3 (f u + 1)) := by
  have hsub := bentPosCharSum_sub_bentNegCharSum (by decide) hB_symm hB_nd hf u
  rw [show kswBaseFactor 3 (Module.finrank (ZMod 3) V) = Complex.I by
      simp [kswBaseFactor_def, three_pow_odd_mod_four hn_odd],
    show (Complex.I)⁻¹ = -Complex.I by simp, Nat.cast_ofNat] at hsub
  have hg := mul_I_rpow_three_half_of_odd hn_odd (f u)
  rw [Int.cast_natCast] at hg; exact ⟨hsub, by linear_combination -hg⟩

/-- If $n = \dim_{\mathbb{F}_3} V$ is odd, $f$ is even dual-bent, and $B_-(f) = W \le V$, then
$f$ is of type $(-)$ and $f^*$ is of type $(+)$. -/
theorem isBentTypeMinus_and_dual_of_negSubspace_odd {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    {W : Submodule (ZMod 3) V} (hW_eq : (W : Set V) = paryBentNegSet B f) :
    IsBentTypeMinus B f ∧ IsBentTypePlus B (paryBentDual B f) := by
  have hf_minus : IsBentTypeMinus B f := ⟨hf.1, mem_paryBentNegSet_iff.mp (hW_eq ▸ W.zero_mem)⟩
  have hmod : 3 ^ Module.finrank (ZMod 3) V % 4 ≠ 1 := by rw [three_pow_odd_mod_four hn_odd]; decide
  exact ⟨hf_minus, ((dual_type_of_even (by decide) hB_symm hB_nd hf heven).2 hmod).mpr hf_minus⟩

/-- Preimage cardinalities $|D_{f(0)+i}(f)|$ and $|D_{f(0)+1}(f)^\star|$ in odd dimension. -/
theorem card_bentNegPreimage_odd [DecidableEq V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (W : Submodule (ZMod 3) V) (hW_eq : (W : Set V) = paryBentNegSet B f) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    (∀ i : ZMod 3, (0 : V) ∈ bentNegPreimage B f i ↔ i = f 0) ∧ (n + 1) / 2 ≤ r ∧
    (bentNegPreimage B f (f 0)).toFinset.card = 3 ^ (r - 1) ∧
    (bentNegPreimage B f (f 0 + 1)).toFinset.card = 3 ^ (r - 1) + 3 ^ ((n - 1) / 2) ∧
    (bentNegPreimage B f (f 0 + 2)).toFinset.card = 3 ^ (r - 1) - 3 ^ ((n - 1) / 2) ∧
    (∀ i : ZMod 3, ((bentNegPreimage B f (f 0 + i)).toFinset.card : ℤ) =
      3 ^ (r - 1) + legendreSym 3 i.val * 3 ^ ((n - 1) / 2)) ∧
    (0 : V) ∉ bentNegPreimage B f (f 0 + 1) ∧
    Fintype.card (nonzeroSubset (bentNegPreimage B f (f 0 + 1))) =
      3 ^ (r - 1) + 3 ^ ((n - 1) / 2) := by
  have hmod3 := three_pow_odd_mod_four hn_odd; have hg := mul_I_rpow_three_half_of_odd hn_odd (f 0)
  set n := Module.finrank (ZMod 3) V; set r := Module.finrank (ZMod 3) W
  have h0_neg : (0 : V) ∈ paryBentNegSet B f := hW_eq ▸ W.zero_mem
  have hf_star0 := (paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven).2
  have hmem0 (i : ZMod 3) : (0 : V) ∈ bentNegPreimage B f i ↔ i = f 0 := by
    rw [mem_bentNegPreimage_iff, hf_star0]; exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h0_neg, h.symm⟩⟩
  have hS1 := bentNegCharSum_eq (by decide) hB_symm hB_nd hf 0
  rw [show 3 ^ Module.finrank (ZMod 3) V % 4 = 3 from hmod3,
    paryBentSign_dual_shift_eq_odd hB_symm hf heven 0,
    (isBentTypeMinus_and_dual_of_negSubspace_odd hB_symm hB_nd hn_odd hf heven hW_eq).2.2] at hS1
  simp only [show ¬ (3 = 1) by decide, ↓reduceIte, Nat.cast_ofNat] at hS1
  rw [bentNegCharSum_zero_eq, hg, ← one_mul ((3 ^ ((n - 1) / 2) : ℕ) : ℤ)] at hS1
  have hsum_card : (bentNegPreimage B f 0).toFinset.card +
      (bentNegPreimage B f 1).toFinset.card + (bentNegPreimage B f 2).toFinset.card = 3 ^ r := by
    classical
    have hu : (W : Set V).toFinset =
        Finset.univ.biUnion fun j : ZMod 3 ↦ (bentNegPreimage B f j).toFinset := by
      ext u; simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
        true_and, mem_bentNegPreimage_iff]
      refine ⟨fun hx ↦ ⟨_, hW_eq ▸ hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ?_⟩; change u ∈ (W : Set V)
      rwa [hW_eq]
    have hc := congrArg Finset.card hu
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, SetLike.coe_sort_coe,
      Nat.card_eq_fintype_card, card_eq_pow_finrank (p := 3), Finset.card_biUnion (fun _ _ _ _ h ↦
        Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B f h)), sum_zmod3] at hc
    exact hc.symm
  obtain ⟨_, hkle, hc0, hp1, _⟩ := nat_cards_of_sum_pow_three
    (fun i ↦ (bentNegPreimage B f i).toFinset.card) hsum_card (Or.inl rfl) hS1
  obtain ⟨hc1, hc2⟩ := hp1 rfl
  have hpow_le : 3 ^ ((n - 1) / 2) ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) hkle
  have hleg (i : ZMod 3) : ((bentNegPreimage B f (f 0 + i)).toFinset.card : ℤ) =
      3 ^ (r - 1) + legendreSym 3 i.val * 3 ^ ((n - 1) / 2) := by
    rcases zmod3_cases_odd i with rfl | rfl | rfl
    · rw [add_zero, hc0, show legendreSym 3 (0 : ZMod 3).val = 0 by decide]; push_cast; ring
    · rw [hc1, show legendreSym 3 (1 : ZMod 3).val = 1 by decide]; push_cast; ring
    · rw [hc2, Nat.cast_sub hpow_le, show legendreSym 3 (2 : ZMod 3).val = -1 by decide]
      push_cast; ring
  have h0_not_1 := mt (hmem0 (f 0 + 1)).mp (add_one_ne_self_odd (f 0))
  exact ⟨hmem0, by obtain ⟨m, hm⟩ := hn_odd; omega, hc0, hc1, hc2, hleg, h0_not_1,
    (fintype_card_nonzeroSubset_of_zero_notMem h0_not_1).trans hc1⟩

/-- Length, kernel, and dimension of $\mathcal{C}_{D_{f(0)+1}(f)}$ in odd dimension. -/
theorem ker_and_finrank_negOddCode [DecidableEq V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (W : Submodule (ZMod 3) V) (hW_eq : (W : Set V) = paryBentNegSet B f) :
    Fintype.card (nonzeroSubset (bentNegPreimage B f (f 0 + 1))) =
      3 ^ (Module.finrank (ZMod 3) W - 1) + 3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) ∧
    LinearMap.ker (genericEvalMap B (bentNegPreimage B f (f 0 + 1))) = B.orthogonal W ∧
    Module.finrank (ZMod 3) (genericEvalCode B (bentNegPreimage B f (f 0 + 1))) =
      Module.finrank (ZMod 3) W := by
  obtain ⟨_, _, _, _, _, _, _, hcard_nz⟩ :=
    card_bentNegPreimage_odd hB_symm hB_nd hn_odd hf heven W hW_eq
  have hSW : bentNegPreimage B f (f 0 + 1) ⊆ (W : Set V) := fun x hx ↦ hW_eq.symm ▸ hx.1
  have hr1 : 1 ≤ Module.finrank (ZMod 3) W := by obtain ⟨m, hm⟩ := hn_odd; omega
  have hgt : Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentNegPreimage B f (f 0 + 1))) := by
    rw [ZMod.card, hcard_nz]
    have := pow_pos (by norm_num : (0 : ℕ) < 3) ((Module.finrank (ZMod 3) V - 1) / 2); omega
  exact ⟨hcard_nz, ker_genericEvalMap_eq_orthogonal_of_subset hSW hr1 hB_symm.isRefl hgt,
    finrank_genericEvalCode_eq_of_subset hSW hr1 hB_symm.isRefl hB_nd hgt⟩

/-- Subspace-saturation threshold $3^{r - 1} < |D_i(f)^\star| \iff i = f(0) + 1$ for odd $n$. -/
theorem card_nonzero_bentNegPreimage_gt_pow_iff_odd [DecidableEq V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_odd : Odd (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) (i : ZMod 3) : 3 ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentNegPreimage B f i)) ↔ i = f 0 + 1 := by
  obtain ⟨hmem0, _, hc0, _, hc2, _, _, hcard_nz1⟩ :=
    card_bentNegPreimage_odd hB_symm hB_nd hn_odd hf heven W hW_eq
  have hb := pow_pos (by norm_num : (0 : ℕ) < 3) ((Module.finrank (ZMod 3) V - 1) / 2)
  rcases zmod3_shift_cases i (f 0) with rfl | rfl | rfl
  · rw [fintype_card_nonzeroSubset_of_zero_mem ((hmem0 (f 0)).mpr rfl), hc0]
    exact iff_of_false (by omega) (add_one_ne_self_odd (f 0)).symm
  · rw [hcard_nz1]; exact iff_of_true (by omega) rfl
  · rw [fintype_card_nonzeroSubset_of_zero_notMem
      (mt (hmem0 (f 0 + 2)).mp (add_two_ne_self_odd (f 0))), hc2]
    exact iff_of_false (by omega) fun heq ↦ absurd (add_left_cancel heq) (by decide)

/-- Dimension bounds implied by `ConditionOddNegGen`: $\dim W < \dim V$, $3 \le n$, $2 \le r$. -/
theorem ConditionOddNegGen.finrank_lt_and_bounds {B : LinearMap.BilinForm (ZMod 3) V}
    {f : V → ZMod 3} {W : Submodule (ZMod 3) V} {j₀ : ZMod 3} (h : ConditionOddNegGen B f W j₀) :
    Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) V ∧
      3 ≤ Module.finrank (ZMod 3) V ∧ 2 ≤ Module.finrank (ZMod 3) W := by
  obtain ⟨hn_odd, hnwr, _, _, _, hW_eq, _, hr⟩ := h
  obtain ⟨⟨x, hx_pos⟩, _⟩ := nonWeaklyRegular_posSet_negSet_nonempty hnwr
  have hx_not_neg := Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) hx_pos
  have hlt := Submodule.finrank_lt (s := W) fun htop ↦ hx_not_neg (hW_eq ▸ by rw [htop]; trivial)
  obtain ⟨m, hm⟩ := hn_odd; exact ⟨hlt, by omega, by omega⟩

/-- **Odd-dimension $B_-(f)$ codeword weights and weight distribution** under
`ConditionOddNegGen B f W j₀` (for every $r \ge (n + 1) / 2$). -/
theorem negSubspaceCode_odd_weights_and_distribution [DecidableEq V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod 3} {W : Submodule (ZMod 3) V} {j₀ : ZMod 3} (hc : ConditionOddNegGen B f W j₀) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    let S := bentNegPreimage B f (j₀ + 1); let C := genericEvalCode B S
    Fintype.card (nonzeroSubset S) = 3 ^ (r - 1) + 3 ^ ((n - 1) / 2) ∧
    Module.finrank (ZMod 3) C = r ∧ LinearMap.ker (genericEvalMap B S) = B.orthogonal W ∧
    (∀ u : V, hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W) ∧
    (∀ u : V, u ∉ B.orthogonal W → (u ∈ paryBentPosSet B (paryBentDual B f) → f u = j₀ →
        hammingNorm (genericEvalMap B S u) = 2 * 3 ^ (r - 2)) ∧
      ((u ∈ paryBentPosSet B (paryBentDual B f) ∧ f u = j₀ + 1) ∨
          u ∈ paryBentNegSet B (paryBentDual B f) →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))) ∧
      (u ∈ paryBentPosSet B (paryBentDual B f) → f u = j₀ + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)))) ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 0 = 1 ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) (2 * 3 ^ (r - 2)) =
      3 ^ (2 * r - n - 1) - 1 ∧ Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
        (2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))) =
      3 ^ r - 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - (n + 1) / 2) ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
        (2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))) = 3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2) ∧
    (∀ w : ℕ, w ≠ 0 → w ≠ 2 * 3 ^ (r - 2) → w ≠ 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) →
      w ≠ 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) →
      Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w = 0) := by
  classical
  obtain ⟨hr_lt, hn3, hr2⟩ := hc.finrank_lt_and_bounds
  obtain ⟨hn_odd, _, hf, hj₀, heven, hW_eq, hW_nd, hr⟩ := hc; subst hj₀
  obtain ⟨hlen, hker, hdim⟩ := ker_and_finrank_negOddCode hB_symm hB_nd hn_odd hf heven W hW_eq
  obtain ⟨_, _, _, _, _, _, h0_not_S, _⟩ :=
    card_bentNegPreimage_odd hB_symm hB_nd hn_odd hf heven W hW_eq
  have hmod3 := three_pow_odd_mod_four hn_odd
  have hmod_raw : 3 ^ Module.finrank (ZMod 3) V % 4 ≠ 1 := by rw [hmod3]; decide
  set n := Module.finrank (ZMod 3) V; set r := Module.finrank (ZMod 3) W
  set S := bentNegPreimage B f (f 0 + 1); set C := genericEvalCode B S
  have hS_sym (x : V) (hx : x ∈ S) : -x ∈ S := by
    rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hf.1 heven (f 0 + 1)]; exact hx
  have hwt0 (u : V) : hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W := by
    rw [hammingNorm_eq_zero, ← LinearMap.mem_ker, hker]
  have hpow_r1 : (3 : ℤ) ^ (r - 1) = 3 * (3 : ℤ) ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
  have hpow_n1 : (3 : ℤ) ^ ((n - 1) / 2) = 3 * (3 : ℤ) ^ ((n - 3) / 2) := by
    conv_lhs => rw [show (n - 1) / 2 = (n - 3) / 2 + 1 by obtain ⟨m, hm⟩ := hn_odd; omega,
      pow_succ, mul_comm]
  have hwt_piecewise : ∀ u : V, u ∉ B.orthogonal W →
      (u ∈ paryBentPosSet B (paryBentDual B f) → f u = f 0 →
        hammingNorm (genericEvalMap B S u) = 2 * 3 ^ (r - 2)) ∧
      ((u ∈ paryBentPosSet B (paryBentDual B f) ∧ f u = f 0 + 1) ∨
          u ∈ paryBentNegSet B (paryBentDual B f) →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))) ∧
      (u ∈ paryBentPosSet B (paryBentDual B f) → f u = f 0 + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))) := by
    intro u hu_not
    have hwt_base := three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset B hS_sym u
    rw [hlen] at hwt_base; simp only [h0_not_S, ↓reduceIte, sub_zero] at hwt_base
    have hsum_u : charSumInt B (bentNegPreimage B f 0) u +
        charSumInt B (bentNegPreimage B f 1) u + charSumInt B (bentNegPreimage B f 2) u = 0 := by
      simpa [hu_not] using sum_charSumInt_bentNegPreimage_eq hB_symm.isRefl hf.1 heven W hW_eq u
    have hS1_u := bentNegCharSum_eq (by decide) hB_symm hB_nd hf u
    rw [show 3 ^ Module.finrank (ZMod 3) V % 4 = 3 from hmod3,
      paryBentSign_dual_shift_eq_odd hB_symm hf heven u] at hS1_u
    simp only [show ¬ (3 = 1) by decide, ↓reduceIte, Nat.cast_ofNat] at hS1_u
    have hrel_u := sum_charSumInt_mul_pRootOfUnityZMod_neg hB_symm hf.1 heven u
    have hpos_coeff (hu_pos : u ∈ paryBentPosSet B (paryBentDual B f)) :
        charSumInt B (bentNegPreimage B f (f u)) u = 0 ∧
        charSumInt B (bentNegPreimage B f (f u + 1)) u = (3 : ℤ) ^ ((n - 1) / 2) ∧
        charSumInt B (bentNegPreimage B f (f u + 2)) u = -((3 : ℤ) ^ ((n - 1) / 2)) := by
      rw [mem_paryBentPosSet_iff] at hu_pos
      have hS1_pos := hS1_u; simp only [hu_pos, ↓reduceIte] at hS1_pos
      rw [mul_I_rpow_three_half_of_odd hn_odd (f u)] at hS1_pos
      obtain ⟨h0, h1, h2⟩ := three_mul_coeff_of_sum_eq_diff_shift
        (fun i ↦ charSumInt B (bentNegPreimage B f i) u) hsum_u (hrel_u.trans hS1_pos)
      push_cast at h1 h2; exact ⟨by omega, by omega, by omega⟩
    refine ⟨fun hp hf0 ↦ ?_, fun hor ↦ ?_, fun hp hf2 ↦ ?_⟩
    · have hc := (hpos_coeff hp).2.1; rw [hf0] at hc; change charSumInt B S u = _ at hc
      exact Nat.cast_injective (R := ℤ) (by rw [hc] at hwt_base; push_cast at hwt_base ⊢; omega)
    · rcases hor with ⟨hp, hf1⟩ | hneg
      · have hc := (hpos_coeff hp).1; rw [hf1] at hc; change charSumInt B S u = 0 at hc
        exact Nat.cast_injective (R := ℤ) (by rw [hc] at hwt_base; push_cast at hwt_base ⊢; omega)
      · rw [mem_paryBentNegSet_iff] at hneg
        simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hS1_u
        have hconst := eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero
          (fun i ↦ charSumInt B (bentNegPreimage B f i) u) (hrel_u.trans hS1_u)
        have hc0 : charSumInt B (bentNegPreimage B f 0) u = 0 := by
          have := hconst 1; have := hconst 2; linarith
        rw [(hconst (f 0 + 1)).trans hc0] at hwt_base
        exact Nat.cast_injective (R := ℤ) (by push_cast at hwt_base ⊢; omega)
    · have hc := (hpos_coeff hp).2.2; rw [hf2, add_assoc, show (2 : ZMod 3) + 2 = 1 by decide] at hc
      change charSumInt B S u = _ at hc
      exact Nat.cast_injective (R := ℤ) (by rw [hc] at hwt_base; push_cast at hwt_base ⊢; omega)
  obtain ⟨hf_minus, hdual_plus⟩ :=
    isBentTypeMinus_and_dual_of_negSubspace_odd hB_symm hB_nd hn_odd hf heven hW_eq
  have hcoset :=
    (dual_posSet_negSet_coset_decomp (by decide) hB_symm hB_nd hf heven).2 W hW_eq hW_nd
  have h0_I1_pos : (0 : V) ∈ paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
    ⟨hf_minus.2, hdual_plus.2⟩
  have horth_sub_pos (v : V) (hv : v ∈ B.orthogonal W) : v ∈ paryBentPosSet B (paryBentDual B f) :=
    hcoset.2.2.1 ▸ Set.mem_biUnion h0_I1_pos ⟨v, hv, (zero_add v).symm⟩
  have horth_f_eq (v : V) (hv : v ∈ B.orthogonal W) : f v = f 0 := by
    simpa using hcoset.2.2.2.2.2 hmod_raw 0 h0_I1_pos v hv
  have hcard_dpos : (paryBentPosSet B (paryBentDual B f)).toFinset.card = 3 ^ r :=
    ((card_dual_posSet_or_negSet_of_nondegenerate (by decide) hB_symm hB_nd hf heven).2
      W hW_eq hW_nd).2 hmod_raw
  have hddual : paryBentDual B (paryBentDual B f) = f := funext fun u ↦
    (congrArg (paryBentDual B (paryBentDual B f)) (neg_neg u).symm).trans
      ((paryBentDual_involutive (by decide) hB_symm hB_nd hf (-u)).trans (heven u).symm)
  have hfstar_db : IsPAryDualBent B (paryBentDual B f) := ⟨hf.2, by rw [hddual]; exact hf.1⟩
  obtain ⟨hfstar_even, hfstar0⟩ := paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven
  have hS0_fstar := bentPosCharSum_eq (by decide) hB_symm hB_nd hfstar_db 0
  rw [show 3 ^ Module.finrank (ZMod 3) V % 4 = 3 from hmod3,
    paryBentSign_dual_shift_eq_odd hB_symm hfstar_db hfstar_even 0, hddual, hf_minus.2,
    hfstar0] at hS0_fstar
  simp only [show ¬ (3 = 1) by decide, ↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat] at hS0_fstar
  have hzeta_fstar : (∑ j : ZMod 3, (((bentPosPreimage B (paryBentDual B f) j).toFinset.card :
      ℤ) : ℂ) * pRootOfUnityZMod 3 j) = (((-1 * (3 ^ ((n - 1) / 2) : ℕ)) : ℤ) : ℂ) *
        (pRootOfUnityZMod 3 (f 0 + 1) - pRootOfUnityZMod 3 (f 0 + 2)) := by
    rw [bentPosCharSum_zero_eq] at hS0_fstar; rw [Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination hS0_fstar - mul_I_rpow_three_half_of_odd hn_odd (f 0)
  have hsum_fstar : (bentPosPreimage B (paryBentDual B f) 0).toFinset.card +
      (bentPosPreimage B (paryBentDual B f) 1).toFinset.card +
      (bentPosPreimage B (paryBentDual B f) 2).toFinset.card = 3 ^ r := by
    have hu : (paryBentPosSet B (paryBentDual B f)).toFinset =
        Finset.univ.biUnion fun j : ZMod 3 ↦ (bentPosPreimage B (paryBentDual B f) j).toFinset := by
      ext u; simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentPosPreimage_iff]; exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [← hcard_dpos, hu, Finset.card_biUnion (fun _ _ _ _ h ↦ Set.disjoint_toFinset.mpr
      (disjoint_bentPosPreimage B (paryBentDual B f) h)), sum_zmod3]
  obtain ⟨_, _, hcard_cf0, _, hm1⟩ := nat_cards_of_sum_pow_three
    (fun j ↦ (bentPosPreimage B (paryBentDual B f) j).toFinset.card) hsum_fstar (Or.inr rfl)
    hzeta_fstar
  have hcard_cf2 := hm1 rfl
  let w₁ : ℕ := 2 * 3 ^ (r - 2); let w₂ : ℕ := 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))
  let w₃ : ℕ := 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))
  have hpow_r2 := pow_pos (by norm_num : (0 : ℕ) < 3) (r - 2)
  have hpow_n3 := pow_pos (by norm_num : (0 : ℕ) < 3) ((n - 3) / 2)
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 3 ^ (n - r) := by
    rw [hker, card_eq_pow_finrank (p := 3), LinearMap.BilinForm.finrank_orthogonal hB_nd W]
  have hu_pn (u : V) := (Set.ext_iff.mp (paryBentPosSet_union_negSet B (paryBentDual B f)) u).mpr
    trivial
  let P₁ (u : V) : Prop := u ∈ bentPosPreimage B (paryBentDual B f) (f 0) ∧ u ∉ B.orthogonal W
  let P₃ (u : V) : Prop := u ∈ bentPosPreimage B (paryBentDual B f) (f 0 + 2)
  have hpart (u : V) : hammingNorm (genericEvalMap B S u) = 0 ∨
      (P₁ u ∧ hammingNorm (genericEvalMap B S u) = w₁) ∨ hammingNorm (genericEvalMap B S u) = w₂ ∨
      (P₃ u ∧ hammingNorm (genericEvalMap B S u) = w₃) := by
    by_cases horth : u ∈ B.orthogonal W
    · exact Or.inl ((hwt0 u).mpr horth)
    · rcases hu_pn u with hu_pos | hu_neg
      · rcases zmod3_shift_cases (f u) (f 0) with h0 | h1 | h2
        · exact Or.inr (Or.inl ⟨⟨⟨hu_pos, by rwa [hddual]⟩, horth⟩,
            (hwt_piecewise u horth).1 hu_pos h0⟩)
        · exact Or.inr (Or.inr (Or.inl ((hwt_piecewise u horth).2.1 (Or.inl ⟨hu_pos, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hu_pos, by rwa [hddual]⟩,
            (hwt_piecewise u horth).2.2 hu_pos h2⟩))
      · exact Or.inr (Or.inr (Or.inl ((hwt_piecewise u horth).2.1 (Or.inr hu_neg))))
  let F (w : ℕ) : Finset V := Finset.univ.filter fun u : V ↦ hammingNorm (genericEvalMap B S u) = w
  have hF0_card : (F 0).card = 3 ^ (n - r) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
      hammingNorm_eq_zero.trans LinearMap.mem_ker.symm), hker_card]
  have hE0 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 0 = 1 := by
    rw [weightDistribution_genericEvalCode_eq_div B S 0, Fintype.card_subtype, hF0_card,
      hker_card, Nat.div_self (pow_pos (by norm_num) _)]
  have hF1_card : (F w₁).card = (3 ^ (2 * r - n - 1) - 1) * 3 ^ (n - r) := by
    have hiff_w1 (u : V) : hammingNorm (genericEvalMap B S u) = w₁ ↔ P₁ u :=
      ⟨fun _ ↦ by rcases hpart u with h | ⟨hp, _⟩ | h | ⟨_, h⟩ <;> first | exact hp | omega,
        fun ⟨⟨hp, hf0⟩, hnot⟩ ↦ (hwt_piecewise u hnot).1 hp (by rwa [hddual] at hf0)⟩
    have hK_sub : F 0 ⊆ (bentPosPreimage B (paryBentDual B f) (f 0)).toFinset := fun v hv ↦ by
      have hv' := (hwt0 v).mp (Finset.mem_filter.mp hv).2
      exact Set.mem_toFinset.mpr ⟨horth_sub_pos v hv', by rw [hddual]; exact horth_f_eq v hv'⟩
    rw [show F w₁ = (bentPosPreimage B (paryBentDual B f) (f 0)).toFinset \ F 0 by
        ext u; simp [F, hiff_w1, P₁, hwt0],
      Finset.card_sdiff_of_subset hK_sub, hcard_cf0, hF0_card]
    conv_lhs => arg 1; rw [show r - 1 = (2 * r - n - 1) + (n - r) by
      obtain ⟨m, hm⟩ := hn_odd; omega, pow_add]
    rw [Nat.sub_mul, one_mul]
  have hEw1 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₁ =
      3 ^ (2 * r - n - 1) - 1 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w₁, Fintype.card_subtype, hF1_card,
      hker_card, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
  have hF3_card : (F w₃).card = (3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) := by
    have hiff_w3 (u : V) : hammingNorm (genericEvalMap B S u) = w₃ ↔ P₃ u :=
      ⟨fun _ ↦ by rcases hpart u with h | ⟨_, h⟩ | h | ⟨hp, _⟩ <;> first | exact hp | omega,
        fun ⟨hp, hf2⟩ ↦ (hwt_piecewise u fun hu ↦ add_two_ne_self_odd (f 0)
          ((by rwa [hddual] at hf2 : f u = f 0 + 2).symm.trans (horth_f_eq u hu))).2.2 hp
          (by rwa [hddual] at hf2)⟩
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hiff_w3),
      ← Set.toFinset_card, hcard_cf2,
      show r - 1 = (2 * r - n - 1) + (n - r) by obtain ⟨m, hm⟩ := hn_odd; omega,
      show (n - 1) / 2 = (r - (n + 1) / 2) + (n - r) by obtain ⟨m, hm⟩ := hn_odd; omega,
      pow_add, pow_add, add_mul]
  have hEw3 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₃ =
      3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2) := by
    rw [weightDistribution_genericEvalCode_eq_div B S w₃, Fintype.card_subtype, hF3_card,
      hker_card, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
  have hEw2 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₂ =
      3 ^ r - 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - (n + 1) / 2) := by
    have huniv : (F 0 ∪ F w₁) ∪ (F w₂ ∪ F w₃) = Finset.univ := by
      ext u; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hpart u with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;> simp [h]
    have hdisj {a b : ℕ} (hne : a ≠ b) : Disjoint (F a) (F b) := Finset.disjoint_left.mpr
      fun u ha hb ↦ hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have hd_all : Disjoint (F 0 ∪ F w₁) (F w₂ ∪ F w₃) := by
      rw [Finset.disjoint_union_left]; exact ⟨Finset.disjoint_union_right.mpr
        ⟨hdisj (by omega), hdisj (by omega)⟩, Finset.disjoint_union_right.mpr
        ⟨hdisj (by omega), hdisj (by omega)⟩⟩
    have hcardV : (Finset.univ : Finset V).card = 3 ^ r * 3 ^ (n - r) := by
      rw [Finset.card_univ, card_eq_pow_finrank (p := 3),
        show Module.finrank (ZMod 3) V = r + (n - r) by omega, pow_add]
    have htot := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint (hdisj (by omega)),
      Finset.card_union_of_disjoint (hdisj (by omega)), hcardV, hF0_card, hF1_card, hF3_card]
      at htot
    have hpX := pow_pos (by norm_num : (0 : ℕ) < 3) (2 * r - n - 1)
    have hsum13 : 3 ^ (n - r) + (3 ^ (2 * r - n - 1) - 1) * 3 ^ (n - r) +
        (3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) =
        (2 * 3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) := by
      conv_lhs => arg 1; arg 1; rw [← one_mul (3 ^ (n - r))]
      rw [← add_mul, ← add_mul]; congr 1; omega
    have hF2_card : (F w₂).card = 3 ^ r * 3 ^ (n - r) -
        (2 * 3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) := by omega
    rw [weightDistribution_genericEvalCode_eq_div B S w₂, Fintype.card_subtype, hF2_card,
      hker_card, ← Nat.sub_mul, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]; omega
  have hE_other (w : ℕ) (hw0 : w ≠ 0) (hne1 : w ≠ w₁) (hne2 : w ≠ w₂) (hne3 : w ≠ w₃) :
      Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w = 0 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w]
    have : IsEmpty {u : V // hammingNorm (genericEvalMap B S u) = w} := ⟨fun ⟨u, hu⟩ ↦ by
      rcases hpart u with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;>
        first | exact hw0 (hu.symm.trans h) | exact hne1 (hu.symm.trans h) |
          exact hne2 (hu.symm.trans h) | exact hne3 (hu.symm.trans h)⟩
    rw [Fintype.card_eq_zero, Nat.zero_div]
  exact ⟨hlen, hdim, hker, hwt0, hwt_piecewise, hE0, hEw1, hEw2, hEw3, hE_other⟩

/-- **Odd-dimension $B_-(f)$ three-weight ternary linear code theorem** for $(n + 3) / 2 \le r$. -/
theorem negSubspaceCode_odd_threeWeight [DecidableEq V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod 3} {W : Submodule (ZMod 3) V}
    {j₀ : ZMod 3} (hcond : ConditionOddNegGen B f W j₀)
    (hr_strict : (Module.finrank (ZMod 3) V + 3) / 2 ≤ Module.finrank (ZMod 3) W) :
    let r := Module.finrank (ZMod 3) W; let C := genericEvalCode B (bentNegPreimage B f (j₀ + 1))
    IsTWeightCode C 3 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset (bentNegPreimage B f (j₀ + 1)) → ZMod 3)) =
        2 * 3 ^ (r - 2) := by
  obtain ⟨hr_lt, hn3, hr2⟩ := hcond.finrank_lt_and_bounds
  obtain ⟨_, _, _, _, _, _, hEw1, hEw2, hEw3, hE_other⟩ :=
    negSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hcond
  set n := Module.finrank (ZMod 3) V; set r := Module.finrank (ZMod 3) W
  set S := bentNegPreimage B f (j₀ + 1); set C := genericEvalCode B S
  have hpr := pow_pos (by norm_num : (0 : ℕ) < 3) (r - 2)
  have hpn := pow_pos (by norm_num : (0 : ℕ) < 3) ((n - 3) / 2)
  have he1 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) (2 * 3 ^ (r - 2)) ≠ 0 := by
    rw [hEw1]; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3)
      (show 2 ≤ 2 * r - n - 1 by obtain ⟨m, hm⟩ := hcond.1; omega); omega
  have he2 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
      (2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))) ≠ 0 := by
    rw [hEw2]; have hYX : 3 ^ (r - (n + 1) / 2) ≤ 3 ^ (2 * r - n - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by obtain ⟨m, hm⟩ := hcond.1; omega)
    have h3X : 3 * 3 ^ (2 * r - n - 1) = 3 ^ (2 * r - n) := by
      conv_rhs => rw [show 2 * r - n = (2 * r - n - 1) + 1 by obtain ⟨m, hm⟩ := hcond.1; omega,
        pow_succ, mul_comm]
    have hlt3 := Nat.pow_lt_pow_right (by norm_num : 1 < 3) (show 2 * r - n < r by omega); omega
  have he3 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
      (2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))) ≠ 0 := Nat.ne_of_gt (by rw [hEw3]; positivity)
  refine isTWeightCode_three_and_minDist_of_weightDistribution C ?_ ?_ ?_ he1 he2 he3 hE_other <;>
    omega

/-- Specialization of `negSubspaceCode_odd_threeWeight` to `ConditionOddNeg` ($f(0) = 0$). -/
theorem negSubspaceCode_odd_threeWeight_zero [DecidableEq V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod 3} {W : Submodule (ZMod 3) V}
    (hcond : ConditionOddNeg B f W)
    (hr_strict : (Module.finrank (ZMod 3) V + 3) / 2 ≤ Module.finrank (ZMod 3) W) :
    let r := Module.finrank (ZMod 3) W; let C := genericEvalCode B (bentNegPreimage B f 1)
    IsTWeightCode C 3 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset (bentNegPreimage B f 1) → ZMod 3)) =
        2 * 3 ^ (r - 2) := by
  have h := negSubspaceCode_odd_threeWeight hB_symm hB_nd hcond hr_strict
  dsimp only at h ⊢; rwa [zero_add] at h

/-- **Boundary two-weight regime at $r = (n + 1) / 2$** for $\mathcal{C}_{D_{j_0+1}(f)}$. -/
theorem negSubspaceCode_odd_boundary_twoWeight [DecidableEq V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod 3} {W : Submodule (ZMod 3) V}
    {j₀ : ZMod 3} (hcond : ConditionOddNegGen B f W j₀)
    (hr_eq : Module.finrank (ZMod 3) W = (Module.finrank (ZMod 3) V + 1) / 2) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    let C := genericEvalCode B (bentNegPreimage B f (j₀ + 1))
    IsTWeightCode C 2 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset (bentNegPreimage B f (j₀ + 1)) → ZMod 3)) =
        2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) := by
  obtain ⟨_, _, hr2⟩ := hcond.finrank_lt_and_bounds
  obtain ⟨_, _, _, _, _, _, hEw1, hEw2, hEw3, hE_other⟩ :=
    negSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hcond
  set n := Module.finrank (ZMod 3) V; set r := Module.finrank (ZMod 3) W
  set S := bentNegPreimage B f (j₀ + 1); set C := genericEvalCode B S
  have hexp0 : 2 * r - n - 1 = 0 := by obtain ⟨m, hm⟩ := hcond.1; omega
  have hpr := pow_pos (by norm_num : (0 : ℕ) < 3) (r - 2)
  have hpn := pow_pos (by norm_num : (0 : ℕ) < 3) ((n - 3) / 2)
  have he2 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
      (2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))) ≠ 0 := by
    rw [hEw2, hexp0, show r - (n + 1) / 2 = 0 by omega, pow_zero]
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hr2; omega
  have he3 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
      (2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))) ≠ 0 := Nat.ne_of_gt (by rw [hEw3]; positivity)
  refine isTWeightCode_two_and_minDist_of_weightDistribution C ?_ ?_ he2 he3
    (fun w hw0 h2 h3 ↦ ?_) <;> try omega
  by_cases hw1 : w = 2 * 3 ^ (r - 2)
  · rw [hw1, hEw1, hexp0, pow_zero, Nat.sub_self]
  · exact hE_other w hw0 hw1 h2 h3

/-- **Negation correspondence for ternary bent functions in odd dimension** ($g := -f$). -/
theorem neg_bent_correspondence_odd (B : LinearMap.BilinForm (ZMod 3) V)
    (hn_odd : Odd (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryBent B f) :
    (∀ α : V, paryWalshTransform B (-f) (-α) = star (paryWalshTransform B f α)) ∧
    IsPAryBent B (-f) ∧ (∀ α : V, paryBentSign B (-f) (-α) = !paryBentSign B f α) ∧
    (∀ α : V, paryBentDual B (-f) (-α) = -paryBentDual B f α) ∧
    ((∀ x : V, f x = f (-x)) → (∀ x : V, paryBentDual B (-f) x = -paryBentDual B f x) ∧
      paryBentNegSet B (-f) = paryBentPosSet B f ∧
      bentPosPreimage B f (f 0 + 2) = bentNegPreimage B (-f) ((-f) 0 + 1)) := by
  have hbase : kswBaseFactor 3 (Module.finrank (ZMod 3) V) = Complex.I := by
    simp [kswBaseFactor_def, three_pow_odd_mod_four hn_odd]
  have hwalsh (α : V) : paryWalshTransform B (-f) (-α) = star (paryWalshTransform B f α) := by
    rw [paryWalshTransform_def, paryWalshTransform_def, star_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [star_pRootOfUnityZMod_eq_neg]; congr 1
    simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply]; ring
  have hbent_neg : IsPAryBent B (-f) := fun β ↦ by
    rw [← neg_neg β, hwalsh (-β), norm_star]; exact hf (-β)
  have hsign_dual (α : V) : paryBentSign B (-f) (-α) = !paryBentSign B f α ∧
      paryBentDual B (-f) (-α) = -paryBentDual B f α := by
    have hksw := paryWalshTransform_eq_ksw (by decide) hf α
    have hstar_sign : star (if paryBentSign B f α then (1 : ℂ) else -1) =
        if paryBentSign B f α then 1 else -1 := by cases paryBentSign B f α <;> simp
    have hneg_sign : -(if paryBentSign B f α then (1 : ℂ) else -1) =
        if !paryBentSign B f α then 1 else -1 := by cases paryBentSign B f α <;> simp
    have heq : paryWalshTransform B (-f) (-α) =
        (if !paryBentSign B f α then 1 else -1) * kswBaseFactor 3 (Module.finrank (ZMod 3) V) *
          Complex.ofReal (((3 : ℕ) : ℝ) ^ ((Module.finrank (ZMod 3) V : ℝ) / 2)) *
          pRootOfUnityZMod 3 (-paryBentDual B f α) := by
      rw [hwalsh α, hksw, hbase, star_mul, star_mul, star_mul, star_pRootOfUnityZMod_eq_neg,
        hstar_sign, show star (Complex.I : ℂ) = -Complex.I by simp, Complex.star_def,
        Complex.conj_ofReal, ← hneg_sign]; ring
    exact eq_paryBentSign_and_paryBentDual_of_eq (by decide) heq
  refine ⟨hwalsh, hbent_neg, fun α ↦ (hsign_dual α).1, fun α ↦ (hsign_dual α).2, fun heven ↦ ?_⟩
  have hf_dual_even := (paryBentDual_neg_and_zero_of_even (by decide) hf rfl heven).1
  have hpos_sym := neg_posSet_eq_of_even (by decide) hf heven
  have hdual_x (x : V) : paryBentDual B (-f) x = -paryBentDual B f x :=
    (congrArg (paryBentDual B (-f)) (neg_neg x).symm).trans
      ((hsign_dual (-x)).2.trans (congrArg Neg.neg (hf_dual_even x).symm))
  have hset_eq : paryBentNegSet B (-f) = paryBentPosSet B f := by
    ext x; rw [mem_paryBentNegSet_iff, ← neg_neg x, (hsign_dual (-x)).1, neg_neg]
    rw [← (show -x ∈ paryBentPosSet B f ↔ x ∈ paryBentPosSet B f by rw [← Set.mem_neg, hpos_sym]),
      mem_paryBentPosSet_iff]; cases paryBentSign B f (-x) <;> simp
  refine ⟨hdual_x, hset_eq, Set.ext fun x ↦ ?_⟩
  rw [mem_bentPosPreimage_iff, mem_bentNegPreimage_iff, hset_eq, hdual_x x, Pi.neg_apply]
  refine ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, by rw [hd, neg_add, show -(2 : ZMod 3) = 1 by decide]⟩,
    fun ⟨hx, hd⟩ ↦ ⟨hx, ?_⟩⟩
  rw [show (1 : ZMod 3) = -2 by decide, ← neg_add] at hd; exact neg_injective hd

/-- Equivalence between `ConditionOddPosGen B f W j₀` and `ConditionOddNegGen B (-f) W (-j₀)`. -/
theorem posOdd_hypotheses_iff_conditionOddNegGen_neg (B : LinearMap.BilinForm (ZMod 3) V)
    (f : V → ZMod 3) (W : Submodule (ZMod 3) V) (j₀ : ZMod 3) :
    ConditionOddPosGen B f W j₀ ↔ ConditionOddNegGen B (-f) W (-j₀) := by
  have hswap (g : V → ZMod 3) (hn_odd : Odd (Module.finrank (ZMod 3) V))
      (hnwr : IsNonWeaklyRegularBent B g) (hg : IsPAryDualBent B g)
      (heven : ∀ x : V, g x = g (-x)) : IsNonWeaklyRegularBent B (-g) ∧ IsPAryDualBent B (-g) := by
    obtain ⟨_, hbent_ng, _, _, heven_props⟩ := neg_bent_correspondence_odd B hn_odd hg.1
    obtain ⟨hdual_x, hneg_eq_pos, _⟩ := heven_props heven
    have hpos_eq_neg : paryBentPosSet B (-g) = paryBentNegSet B g := by
      simpa [neg_neg] using ((neg_bent_correspondence_odd B hn_odd hbent_ng).2.2.2.2
        fun x ↦ congrArg Neg.neg (heven x)).2.1.symm
    obtain ⟨hpos_ne, hneg_ne⟩ := nonWeaklyRegular_posSet_negSet_nonempty hnwr
    exact ⟨isNonWeaklyRegularBent_iff_nonempty_pos_neg.mpr
        ⟨hbent_ng, hpos_eq_neg ▸ hneg_ne, hneg_eq_pos ▸ hpos_ne⟩,
      ⟨hbent_ng, by rw [funext hdual_x]; exact (neg_bent_correspondence_odd B hn_odd hg.2).2.1⟩⟩
  rw [conditionOddNegGen_iff]; refine ⟨fun ⟨hn_odd, hnwr, hf, hj₀, heven, hW_eq, hW_nd, hr⟩ ↦ ?_,
    fun ⟨hn_odd, hnwr_nf, hdb_nf, hf0_nf, hev_nf, hW_eq, hW_nd, hr⟩ ↦ ?_⟩
  · obtain ⟨hnwr_nf, hdb_nf⟩ := hswap f hn_odd hnwr hf heven
    exact ⟨hn_odd, hnwr_nf, hdb_nf, congrArg Neg.neg hj₀, fun x ↦ congrArg Neg.neg (heven x),
      hW_eq.trans ((neg_bent_correspondence_odd B hn_odd hf.1).2.2.2.2 heven).2.1.symm, hW_nd, hr⟩
  · obtain ⟨hnwr_f, hdb_f⟩ := hswap (-f) hn_odd hnwr_nf hdb_nf hev_nf; rw [neg_neg] at hnwr_f hdb_f
    have hev' (x : V) : f x = f (-x) := neg_injective (hev_nf x)
    exact ⟨hn_odd, hnwr_f, hdb_f, neg_injective hf0_nf, hev',
      hW_eq.trans ((neg_bent_correspondence_odd B hn_odd hdb_f.1).2.2.2.2 hev').2.1, hW_nd, hr⟩

/-- Involutive bijection $f \mapsto -f$ between `ConditionOddPosGen` and `ConditionOddNegGen`. -/
def equivPosOddConditionOddNegGen (B : LinearMap.BilinForm (ZMod 3) V)
    (W : Submodule (ZMod 3) V) (j₀ : ZMod 3) : {f : V → ZMod 3 // ConditionOddPosGen B f W j₀} ≃
      {g : V → ZMod 3 // ConditionOddNegGen B g W (-j₀)} where
  toFun f := ⟨-f.1, (posOdd_hypotheses_iff_conditionOddNegGen_neg B f.1 W j₀).mp f.2⟩
  invFun g := ⟨-g.1, (posOdd_hypotheses_iff_conditionOddNegGen_neg B (-g.1) W j₀).mpr
    (by simpa using g.2)⟩
  left_inv f := Subtype.ext (neg_neg f.1); right_inv g := Subtype.ext (neg_neg g.1)

/-- **Permutation equivalence** between $\mathcal{C}_{C_{f(0)+2}(f)}$ and
$\mathcal{C}_{D_{(-f)(0)+1}(-f)}$ in odd dimension. -/
theorem isPermutationEquivalent_posOdd_negOdd (B : LinearMap.BilinForm (ZMod 3) V)
    (hn_odd : Odd (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryBent B f) :
    TauCeti.IsPermutationEquivalent (genericEvalCode B (bentPosPreimage B f (f 0 + 2)))
      (genericEvalCode B (bentNegPreimage B (-f) ((-f) 0 + 1))) := by
  obtain ⟨_, _, hsign, hdual, _⟩ := neg_bent_correspondence_odd B hn_odd hf
  let S₁ := bentPosPreimage B f (f 0 + 2); let S₂ := bentNegPreimage B (-f) ((-f) 0 + 1)
  have hmem_iff (x : V) : x ∈ S₁ ↔ -x ∈ S₂ := by
    rw [mem_bentPosPreimage_iff, mem_paryBentPosSet_iff, mem_bentNegPreimage_iff,
      mem_paryBentNegSet_iff, hsign x, hdual x, Pi.neg_apply]
    refine ⟨fun ⟨hs, hd⟩ ↦ ⟨by simp [hs], by rw [hd, neg_add, show -(2 : ZMod 3) = 1 by decide]⟩,
      fun ⟨hs, hd⟩ ↦ ?_⟩
    have hs' : paryBentSign B f x = true := by cases h : paryBentSign B f x <;> simp_all
    rw [show (1 : ZMod 3) = -2 by decide, ← neg_add] at hd; exact ⟨hs', neg_injective hd⟩
  let e : nonzeroSubset S₁ ≃ nonzeroSubset S₂ :=
    { toFun := fun x ↦ ⟨-x.1, (hmem_iff x.1).mp x.2.1, neg_ne_zero.mpr x.2.2⟩
      invFun := fun y ↦ ⟨-y.1, (hmem_iff (-y.1)).mpr (by rw [neg_neg]; exact y.2.1),
        neg_ne_zero.mpr y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.1) }
  rw [TauCeti.isPermutationEquivalent_iff]; refine ⟨e, SetLike.ext fun c ↦ ?_⟩
  simp only [Submodule.mem_map, mem_genericEvalCode_iff, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply]; constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨-u, funext fun y ↦ by change B (-u) y.1 = B u (-y.1); rw [B.neg_left, B.neg_right]⟩
  · rintro ⟨u, rfl⟩; exact ⟨genericEvalMap B S₁ (-u), ⟨-u, rfl⟩, funext fun y ↦ by
      change B (-u) (-y.1) = B u y.1; rw [B.neg_left, B.neg_right, neg_neg]⟩

end Papers.arxiv_2201_07113
