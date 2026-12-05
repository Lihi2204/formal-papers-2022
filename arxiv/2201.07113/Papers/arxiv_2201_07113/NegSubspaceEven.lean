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

public import Papers.arxiv_2201_07113.TernaryWeights

/-!
# Even-Dimension Three-Weight Ternary Linear Codes from $B_-(f)$

This module formalizes the even-dimension part of Section 4 (`\label{SectionConstruction-}`,
`main.tex:862-955`) of Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly
Regular Bent Functions* (`arXiv:2201.07113v1`):

- Proper-subspace dimension bounds $r < n$, $n \ge 4$, $r \ge 3$ and type-$(-)$ preservation for
  $f$ and $f^*$ when $B_-(f) = W$ in even dimension $n$.
- Dual preimage cardinalities $|D_i(f)|$, evaluation kernel $W^\perp$ and dimension $r$ for
  $\mathcal{C}_{D_{f(0)+2}(f)}$ and $\mathcal{C}_{D_{f(0)+1}(f)}$, and the saturation equivalence
  $3^{r-1} < |D_i(f)^\star| \iff i \ne f(0)$.
- Piecewise codeword Hamming weights, exact weight distribution, three-weight property, and
  minimum Hamming distance $2 \cdot 3^{r-2}$ for $\mathcal{C}_{D_{f(0)+2}(f)}$ when $B_-(f)$ is an
  $r$-dimensional non-degenerate subspace with $r \ge n / 2 + 1$.

## Main declarations

- `finrank_negSubspace_lt`, `finrank_negSubspace_bounds_even`: dimension bounds for $B_-(f) = W$.
- `isBentTypeMinus_and_dual_of_negSubspace_even`: type-$(-)$ preservation for $f$ and $f^*$.
- `card_bentNegPreimage_even`: preimage cardinalities $|D_i(f)|$ and $|D_i(f)^\star|$ for even $n$.
- `ker_and_finrank_negEvenCode_of_ne`, `ker_and_finrank_negEvenCode`,
  `ker_and_finrank_negEvenCode_add_one`: kernel and dimension of $\mathcal{C}_{D_i(f)}$ ($i \ne
  f(0)$).
- `card_nonzero_bentNegPreimage_gt_pow_iff_even`: $3^{r-1} < |D_i(f)^\star| \iff i \ne f(0)$.
- `negSubspaceCode_even_threeWeight`: codeword weights, weight distribution, three-weight property,
  and minimum distance of $\mathcal{C}_{D_{f(0)+2}(f)}$ in even dimension.

## Source correspondence

- Section 4 (`\label{SectionConstruction-}`, `main.tex:862-955`):
  - `main.tex:862`: `finrank_negSubspace_lt`, `finrank_negSubspace_bounds_even`,
    `isBentTypeMinus_and_dual_of_negSubspace_even`, `card_bentNegPreimage_even` (`\eqref{car-}`).
  - Proposition `\ref{ker1}` (`main.tex:866-872`) & `main.tex:882`:
    `ker_and_finrank_negEvenCode_of_ne`, `ker_and_finrank_negEvenCode`,
    `ker_and_finrank_negEvenCode_add_one`.
  - Remark `\ref{rem5}` (`main.tex:878-880`): `card_nonzero_bentNegPreimage_gt_pow_iff_even`.
  - Theorem `\ref{even-}` & Table `\ref{tabloo3}` (`main.tex:887-952`):
    `negSubspaceCode_even_threeWeight`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction TauCeti InformationTheory
open scoped BigOperators

section NegSubspaceEven

private lemma zmod3_cases_even (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma add_one_ne_self_even (a : ZMod 3) : a + 1 ≠ a :=
  fun h ↦ absurd (add_left_cancel (h.trans (add_zero a).symm)) (by decide)

private lemma add_two_ne_self_even (a : ZMod 3) : a + 2 ≠ a :=
  fun h ↦ absurd (add_left_cancel (h.trans (add_zero a).symm)) (by decide)

private lemma three_pow_even_mod_four {n : ℕ} (hn : Even n) : 3 ^ n % 4 = 1 := by
  obtain ⟨m, hm⟩ := hn
  rw [show n = 2 * m by omega, pow_mul, show 3 ^ 2 = 9 from rfl, Nat.pow_mod]
  norm_num

private lemma rpow_three_half_of_even {n : ℕ} (hn : Even n) :
    Complex.ofReal (((3 : ℕ) : ℝ) ^ ((n : ℝ) / 2)) = (((3 ^ (n / 2) : ℕ) : ℤ) : ℂ) := by
  obtain ⟨m, hm⟩ := hn
  have hn_real : (n : ℝ) / 2 = (m : ℝ) := by
    have hcast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
    linarith
  rw [Nat.cast_ofNat, show n / 2 = m by omega, hn_real, Real.rpow_natCast]
  norm_cast

private lemma charSumInt_zero {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V} [Fintype S] (hS : ∀ x ∈ S, -x ∈ S) :
    charSumInt B S 0 = (S.toFinset.card : ℤ) := by
  have h := sum_pRootOfUnityZMod_eq_charSumInt B hS 0
  simp only [map_zero, LinearMap.zero_apply, pRootOfUnityZMod_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  exact Int.cast_injective h.symm

private lemma paryBentSign_dual_shift_eq_of_even {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (y : V) :
    paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 =
      paryBentSign B (paryBentDual B f) y := by
  have hdual_even := (paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven).1
  have hwalsh : paryWalshTransform B (fun α ↦ paryBentDual B f α + B α y) 0 =
      paryWalshTransform B (paryBentDual B f) y := by
    rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Equiv.neg_apply, ← hdual_even α, map_neg, LinearMap.neg_apply, map_zero,
      LinearMap.zero_apply, hB_symm.eq y α]
    congr 1; ring
  exact (eq_paryBentSign_and_paryBentDual_of_eq (by decide)
    (hwalsh.trans (paryWalshTransform_eq_ksw (by decide) hf.2 y))).1

private lemma three_mul_coeff_of_sum_eq_neg_single (a : ZMod 3 → ℤ) {S M : ℤ} {j : ZMod 3}
    (hsum : a 0 + a 1 + a 2 = S)
    (hzeta : (∑ i : ZMod 3, (a i : ℂ) * pRootOfUnityZMod 3 i) =
      -(M : ℂ) * pRootOfUnityZMod 3 j) :
    3 * a j = S - 2 * M ∧ ∀ i : ZMod 3, i ≠ j → 3 * a i = S + M := by
  let c : ZMod 3 → ℤ := fun i ↦ if i = j then -M else 0
  have hc_zeta : (∑ i : ZMod 3, (c i : ℂ) * pRootOfUnityZMod 3 i) =
      -(M : ℂ) * pRootOfUnityZMod 3 j := by
    rw [Finset.sum_eq_single j]
    · simp [c]
    · intro i _ hij; simp [c, hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hdiff := sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq a c (hzeta.trans hc_zeta.symm)
  have h1 := hdiff 1
  have h2 := hdiff 2
  have hc_sum : c 0 + c 1 + c 2 = -M := by
    rcases zmod3_cases_even j with rfl | rfl | rfl <;>
      simp [c, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
        show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
        show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  refine ⟨?_, fun i hij ↦ ?_⟩
  · have hj := hdiff j; have hcj : c j = -M := by simp [c]
    linarith
  · have hi := hdiff i; have hci : c i = 0 := by simp [c, hij]
    linarith

/-- If $f$ is non-weakly regular bent and $B_-(f) = W$ is a submodule of $V$, then $W \ne \top$
and $\dim_{\mathbb{F}_3} W < \dim_{\mathbb{F}_3} V$. -/
theorem finrank_negSubspace_lt {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V} {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentNegSet B f) :
    W ≠ ⊤ ∧ Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) V := by
  obtain ⟨⟨x, hx_pos⟩, _⟩ := nonWeaklyRegular_posSet_negSet_nonempty hnwr
  have hx_not_neg : x ∉ paryBentNegSet B f :=
    Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) hx_pos
  have hW_ne : W ≠ ⊤ := fun htop ↦ hx_not_neg (hW_eq ▸ by rw [htop]; trivial)
  exact ⟨hW_ne, Submodule.finrank_lt hW_ne⟩

/-- When $n = \dim_{\mathbb{F}_3} V$ is even, $f$ is non-weakly regular bent, $B_-(f) = W$, and
$n / 2 + 1 \le \dim_{\mathbb{F}_3} W$, we have $4 \le n$ and $3 \le \dim_{\mathbb{F}_3} W$. -/
theorem finrank_negSubspace_bounds_even {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentNegSet B f)
    (hr : Module.finrank (ZMod 3) V / 2 + 1 ≤ Module.finrank (ZMod 3) W) :
    4 ≤ Module.finrank (ZMod 3) V ∧ 3 ≤ Module.finrank (ZMod 3) W := by
  have hlt := (finrank_negSubspace_lt hnwr hW_eq).2
  obtain ⟨m, hm⟩ := hn_even
  omega

/-- If $n = \dim_{\mathbb{F}_3} V$ is even, $f$ is an even dual-bent function, and $B_-(f) = W$
is a submodule of $V$, then both $f$ and its dual $f^*$ are of type $(-)$. -/
theorem isBentTypeMinus_and_dual_of_negSubspace_even {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [Fintype V] [FiniteDimensional (ZMod 3) V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentNegSet B f) :
    IsBentTypeMinus B f ∧ IsBentTypeMinus B (paryBentDual B f) := by
  have h0_mem : (0 : V) ∈ paryBentNegSet B f := hW_eq ▸ W.zero_mem
  have hf_minus : IsBentTypeMinus B f := ⟨hf.1, mem_paryBentNegSet_iff.mp h0_mem⟩
  have hmod : 3 ^ Module.finrank (ZMod 3) V % 4 = 1 := three_pow_even_mod_four hn_even
  have hiff := (dual_type_of_even (by decide) hB_symm hB_nd hf heven).1 hmod
  have hnot_plus : ¬ IsBentTypePlus B f :=
    (isBentTypePlus_iff_not_isBentTypeMinus hf.1).not.mpr (not_not.mpr hf_minus)
  exact ⟨hf_minus, (isBentTypePlus_or_isBentTypeMinus hf.2).resolve_left (mt hiff.mp hnot_plus)⟩

private lemma card_bentNegPreimage_of_negSet_card {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {g : V → ZMod 3} (hg : IsPAryDualBent B g)
    (heven : ∀ x : V, g x = g (-x)) (hd_minus : IsBentTypeMinus B (paryBentDual B g))
    {r : ℕ} (hcard_neg : (paryBentNegSet B g).toFinset.card = 3 ^ r)
    (h0_mem : (0 : V) ∈ bentNegPreimage B g (g 0)) :
    let n := Module.finrank (ZMod 3) V
    n / 2 + 1 ≤ r ∧
    (bentNegPreimage B g (g 0)).toFinset.card = 3 ^ (r - 1) + 3 ^ (n / 2 - 1) - 3 ^ (n / 2) ∧
    ∀ i : ZMod 3, i ≠ g 0 →
      (bentNegPreimage B g i).toFinset.card = 3 ^ (r - 1) + 3 ^ (n / 2 - 1) := by
  classical
  have hmod_raw : 3 ^ Module.finrank (ZMod 3) V % 4 = 1 := three_pow_even_mod_four hn_even
  have hrpow_raw := rpow_three_half_of_even hn_even
  set n := Module.finrank (ZMod 3) V
  have hS1 := bentNegCharSum_eq (by decide) hB_symm hB_nd hg 0
  rw [show 3 ^ Module.finrank (ZMod 3) V % 4 = 1 from hmod_raw,
    paryBentSign_dual_shift_eq_of_even hB_symm hg heven 0, hd_minus.2] at hS1
  simp only [↓reduceIte, Bool.false_eq_true] at hS1
  rw [hrpow_raw] at hS1
  have hsym (i : ZMod 3) : ∀ x ∈ bentNegPreimage B g i, -x ∈ bentNegPreimage B g i := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hg.1 heven i]; exact hx
  have hzeta :
      (∑ i : ZMod 3, (((bentNegPreimage B g i).toFinset.card : ℤ) : ℂ) * pRootOfUnityZMod 3 i) =
        -(((3 ^ (n / 2) : ℕ) : ℤ) : ℂ) * pRootOfUnityZMod 3 (g 0) := by
    have hrel := sum_charSumInt_mul_pRootOfUnityZMod_neg hB_symm hg.1 heven 0
    have hcz : ∀ i : ZMod 3, charSumInt B (bentNegPreimage B g i) 0 =
        ((bentNegPreimage B g i).toFinset.card : ℤ) := fun i ↦ charSumInt_zero B (hsym i)
    simp_rw [hcz] at hrel
    exact hrel.trans hS1
  have hsum_card :
      ((bentNegPreimage B g 0).toFinset.card : ℤ) +
        ((bentNegPreimage B g 1).toFinset.card : ℤ) +
        ((bentNegPreimage B g 2).toFinset.card : ℤ) = (3 ^ r : ℤ) := by
    have hunion : (paryBentNegSet B g).toFinset =
        Finset.univ.biUnion (fun i : ZMod 3 ↦ (bentNegPreimage B g i).toFinset) := by
      ext u; simp [mem_bentNegPreimage_iff]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
        (fun i : ZMod 3 ↦ (bentNegPreimage B g i).toFinset) :=
      fun _ _ _ _ hij ↦ Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B g hij)
    have h3 : ∀ φ : ZMod 3 → ℕ, (∑ i : ZMod 3, φ i) = φ 0 + φ 1 + φ 2 := Fin.sum_univ_three
    have hc := congrArg Finset.card hunion
    rw [hcard_neg, Finset.card_biUnion hdisj, h3] at hc
    exact_mod_cast hc.symm
  obtain ⟨h3_j0, h3_ne⟩ := three_mul_coeff_of_sum_eq_neg_single
    (fun i ↦ ((bentNegPreimage B g i).toFinset.card : ℤ)) hsum_card hzeta
  have h3_1 := h3_ne (g 0 + 1) (add_one_ne_self_even (g 0))
  have hn_pos : 1 ≤ n / 2 := by
    by_contra h0
    rw [show n / 2 = 0 by omega, pow_zero, Nat.cast_one] at h3_1
    rcases eq_or_ne r 0 with rfl | hr_pos
    · rw [pow_zero] at h3_1; omega
    · obtain ⟨q, hq⟩ := dvd_pow_self (3 : ℤ) hr_pos; rw [hq] at h3_1; omega
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    obtain ⟨q, hq⟩ : (3 : ℤ) ∣ ((3 ^ (n / 2) : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self 3 (by omega)
    rw [show r = 0 by omega, pow_zero, hq] at h3_1; omega
  have hcard_j0_pos : 1 ≤ (bentNegPreimage B g (g 0)).toFinset.card :=
    Finset.card_pos.mpr ⟨0, Set.mem_toFinset.mpr h0_mem⟩
  have hr_bound : n / 2 + 1 ≤ r := by
    by_contra hlt
    have hpow_le : (3 : ℤ) ^ r ≤ (3 : ℤ) ^ (n / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hposZ : (1 : ℤ) ≤ ((bentNegPreimage B g (g 0)).toFinset.card : ℤ) := by
      exact_mod_cast hcard_j0_pos
    push_cast at h3_j0
    linarith [pow_pos (by norm_num : (0 : ℤ) < 3) (n / 2)]
  have hpow_r : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ, mul_comm]
  have hpow_n : (3 : ℤ) ^ (n / 2) = 3 * (3 : ℤ) ^ (n / 2 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ, mul_comm]
  have hsub_ge : 3 ^ (n / 2) ≤ 3 ^ (r - 1) + 3 ^ (n / 2 - 1) :=
    Nat.le_add_right_of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨hr_bound, ?_, fun i hi ↦ ?_⟩
  · refine Nat.cast_injective (R := ℤ) ?_
    rw [Nat.cast_sub hsub_ge]
    push_cast at h3_j0 ⊢
    omega
  · have h3i := h3_ne i hi
    refine Nat.cast_injective (R := ℤ) ?_
    push_cast at h3i ⊢
    omega

/-- Preimage cardinalities $|D_i(f)|$ and $|D_i(f)^\star|$ when $n = \dim_{\mathbb{F}_3} V$ is
even and $B_-(f) = W$ is an $r$-dimensional subspace: $0 \in D_i(f) \iff i = f(0)$,
$n / 2 + 1 \le r$, $|D_{f(0)}(f)| = 3^{r-1} + 3^{n/2 - 1} - 3^{n/2}$, and for $i \ne f(0)$,
$|D_i(f)| = |D_i(f)^\star| = 3^{r-1} + 3^{n/2 - 1}$. -/
theorem card_bentNegPreimage_even {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [DecidableEq V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) :
    let n := Module.finrank (ZMod 3) V
    let r := Module.finrank (ZMod 3) W
    (∀ i : ZMod 3, (0 : V) ∈ bentNegPreimage B f i ↔ i = f 0) ∧
    n / 2 + 1 ≤ r ∧
    (bentNegPreimage B f (f 0)).toFinset.card = 3 ^ (r - 1) + 3 ^ (n / 2 - 1) - 3 ^ (n / 2) ∧
    (∀ i : ZMod 3, i ≠ f 0 →
      (bentNegPreimage B f i).toFinset.card = 3 ^ (r - 1) + 3 ^ (n / 2 - 1)) ∧
    (∀ i : ZMod 3, i ≠ f 0 →
      Fintype.card (nonzeroSubset (bentNegPreimage B f i)) = 3 ^ (r - 1) + 3 ^ (n / 2 - 1)) := by
  classical
  have h0_neg : (0 : V) ∈ paryBentNegSet B f := hW_eq ▸ W.zero_mem
  have hf_star0 := (paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven).2
  have hmem0 : ∀ i : ZMod 3, (0 : V) ∈ bentNegPreimage B f i ↔ i = f 0 := fun i ↦ by
    rw [mem_bentNegPreimage_iff, hf_star0]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h0_neg, h.symm⟩⟩
  have hcard_W : (paryBentNegSet B f).toFinset.card = 3 ^ Module.finrank (ZMod 3) W := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, ← hW_eq, SetLike.coe_sort_coe,
      Nat.card_eq_fintype_card, card_eq_pow_finrank (p := 3)]
  have hd_minus :=
    (isBentTypeMinus_and_dual_of_negSubspace_even hB_symm hB_nd hn_even hf heven hW_eq).2
  obtain ⟨hr_bound, hc0, hc_ne⟩ := card_bentNegPreimage_of_negSet_card hB_symm hB_nd hn_even hf
    heven hd_minus hcard_W ((hmem0 (f 0)).mpr rfl)
  refine ⟨hmem0, hr_bound, hc0, hc_ne, fun i hi ↦ ?_⟩
  rw [fintype_card_nonzeroSubset_of_zero_notMem (mt (hmem0 i).mp hi), hc_ne i hi]

/-- Unified kernel and dimension theorem for $\mathcal{C}_{D_i(f)}$ when $n$ is even and
$i \ne f(0)$: the code has length $3^{r-1} + 3^{n/2 - 1}$, evaluation kernel $W^\perp$, and
dimension $r = \dim_{\mathbb{F}_3} W$. -/
theorem ker_and_finrank_negEvenCode_of_ne {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 3) V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) {i : ZMod 3} (hi : i ≠ f 0) :
    Fintype.card (nonzeroSubset (bentNegPreimage B f i)) =
      3 ^ (Module.finrank (ZMod 3) W - 1) +
        3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ∧
    LinearMap.ker (genericEvalMap B (bentNegPreimage B f i)) = B.orthogonal W ∧
    Module.finrank (ZMod 3) (genericEvalCode B (bentNegPreimage B f i)) =
      Module.finrank (ZMod 3) W := by
  obtain ⟨_, hr_bound, _, _, hcard_nz⟩ :=
    card_bentNegPreimage_even hB_symm hB_nd hn_even hf heven W hW_eq
  have hSW : bentNegPreimage B f i ⊆ (W : Set V) := fun x hx ↦ hW_eq.symm ▸ hx.1
  have hr1 : 1 ≤ Module.finrank (ZMod 3) W := by omega
  have hgt : Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentNegPreimage B f i)) := by
    rw [ZMod.card, hcard_nz i hi]
    have hpos : 0 < 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := pow_pos (by norm_num) _
    omega
  exact ⟨hcard_nz i hi,
    ker_genericEvalMap_eq_orthogonal_of_subset hSW hr1 hB_symm.isRefl hgt,
    finrank_genericEvalCode_eq_of_subset hSW hr1 hB_symm.isRefl hB_nd hgt⟩

/-- Length, kernel, and dimension of $\mathcal{C}_{D_{f(0)+2}(f)}$ when $n$ is even and
$B_-(f) = W$ is an $r$-dimensional subspace. -/
theorem ker_and_finrank_negEvenCode {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [DecidableEq V] [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) :
    Fintype.card (nonzeroSubset (bentNegPreimage B f (f 0 + 2))) =
      3 ^ (Module.finrank (ZMod 3) W - 1) +
        3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ∧
    LinearMap.ker (genericEvalMap B (bentNegPreimage B f (f 0 + 2))) = B.orthogonal W ∧
    Module.finrank (ZMod 3) (genericEvalCode B (bentNegPreimage B f (f 0 + 2))) =
      Module.finrank (ZMod 3) W :=
  ker_and_finrank_negEvenCode_of_ne hB_symm hB_nd hn_even hf heven W hW_eq
    (add_two_ne_self_even (f 0))

/-- Length, kernel, and dimension of $\mathcal{C}_{D_{f(0)+1}(f)}$ when $n$ is even and
$B_-(f) = W$ is an $r$-dimensional subspace. -/
theorem ker_and_finrank_negEvenCode_add_one {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 3) V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) :
    Fintype.card (nonzeroSubset (bentNegPreimage B f (f 0 + 1))) =
      3 ^ (Module.finrank (ZMod 3) W - 1) +
        3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ∧
    LinearMap.ker (genericEvalMap B (bentNegPreimage B f (f 0 + 1))) = B.orthogonal W ∧
    Module.finrank (ZMod 3) (genericEvalCode B (bentNegPreimage B f (f 0 + 1))) =
      Module.finrank (ZMod 3) W :=
  ker_and_finrank_negEvenCode_of_ne hB_symm hB_nd hn_even hf heven W hW_eq
    (add_one_ne_self_even (f 0))

/-- Subspace-saturation threshold for $D_i(f)$ in even dimension:
$3^{r - 1} < |D_i(f)^\star|$ holds if and only if $i \ne f(0)$. -/
theorem card_nonzero_bentNegPreimage_gt_pow_iff_even {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 3) V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3} (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) (i : ZMod 3) :
    3 ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentNegPreimage B f i)) ↔ i ≠ f 0 := by
  obtain ⟨hmem0, hr_bound, hcard_j0, _, hcard_nz⟩ :=
    card_bentNegPreimage_even hB_symm hB_nd hn_even hf heven W hW_eq
  by_cases hi : i = f 0
  · subst hi
    rw [fintype_card_nonzeroSubset_of_zero_mem ((hmem0 (f 0)).mpr rfl), hcard_j0]
    refine iff_of_false ?_ (by simp)
    have hbc : 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) ≤
        3 ^ (Module.finrank (ZMod 3) V / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ha : 0 < 3 ^ (Module.finrank (ZMod 3) W - 1) := pow_pos (by norm_num) _
    have hb : 0 < 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := pow_pos (by norm_num) _
    omega
  · rw [hcard_nz i hi]
    have ha : 0 < 3 ^ (Module.finrank (ZMod 3) W - 1) := pow_pos (by norm_num) _
    have hb : 0 < 3 ^ (Module.finrank (ZMod 3) V / 2 - 1) := pow_pos (by norm_num) _
    exact iff_of_true (by omega) hi

/-- **Even-dimension $B_-(f)$ three-weight ternary linear code theorem**: for even
$n = \dim_{\mathbb{F}_3} V$, non-weakly regular even dual-bent $f : V \to \mathbb{F}_3$, and an
$r$-dimensional non-degenerate subspace $W = B_-(f)$ with $n / 2 + 1 \le r$, the evaluation code
$\mathcal{C}_{D_{f(0)+2}(f)}$ is a $[3^{r-1} + 3^{n/2 - 1},\, r,\, 2 \cdot 3^{r-2}]_3$ three-weight
ternary linear code with the piecewise codeword Hamming weights and weight multiplicities of
Section 4. -/
theorem negSubspaceCode_even_threeWeight {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 3) V]
    {B : LinearMap.BilinForm (ZMod 3) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hn_even : Even (Module.finrank (ZMod 3) V)) {f : V → ZMod 3}
    (hnwr : IsNonWeaklyRegularBent B f) (hf : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentNegSet B f) (hW_nd : IsNonDegenerateSubspace B W)
    (hr : Module.finrank (ZMod 3) V / 2 + 1 ≤ Module.finrank (ZMod 3) W) :
    let n := Module.finrank (ZMod 3) V
    let r := Module.finrank (ZMod 3) W
    let S := bentNegPreimage B f (f 0 + 2)
    let C := genericEvalCode B S
    Fintype.card (nonzeroSubset S) = 3 ^ (r - 1) + 3 ^ (n / 2 - 1) ∧
    Module.finrank (ZMod 3) C = r ∧
    LinearMap.ker (genericEvalMap B S) = B.orthogonal W ∧
    (∀ u : V, hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W) ∧
    (∀ u : V, u ∉ B.orthogonal W →
      (u ∈ paryBentNegSet B (paryBentDual B f) → f u ≠ f 0 + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * 3 ^ (r - 2)) ∧
      (u ∈ paryBentNegSet B (paryBentDual B f) → f u = f 0 + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))) ∧
      (u ∈ paryBentPosSet B (paryBentDual B f) →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 2)))) ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 0 = 1 ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) (2 * 3 ^ (r - 2)) =
      2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) - 1 ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
        (2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))) =
      3 ^ (2 * r - n - 1) + 3 ^ (r - n / 2 - 1) ∧
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
        (2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 2))) =
      3 ^ r - 3 ^ (2 * r - n) ∧
    (∀ w : ℕ, w ≠ 0 → w ≠ 2 * 3 ^ (r - 2) →
      w ≠ 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1)) →
      w ≠ 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 2)) →
      Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w = 0) ∧
    IsTWeightCode C 3 ∧
    Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 2 * 3 ^ (r - 2) := by
  classical
  have hr_lt := (finrank_negSubspace_lt hnwr hW_eq).2
  obtain ⟨hn4, hr3⟩ := finrank_negSubspace_bounds_even hn_even hnwr hW_eq hr
  obtain ⟨hlen, hker, hdim⟩ := ker_and_finrank_negEvenCode hB_symm hB_nd hn_even hf heven W hW_eq
  obtain ⟨hmem0, _, _, _, _⟩ := card_bentNegPreimage_even hB_symm hB_nd hn_even hf heven W hW_eq
  have hmod_raw : 3 ^ Module.finrank (ZMod 3) V % 4 = 1 := three_pow_even_mod_four hn_even
  have hrpow_raw := rpow_three_half_of_even hn_even
  set n := Module.finrank (ZMod 3) V
  set r := Module.finrank (ZMod 3) W
  set S := bentNegPreimage B f (f 0 + 2)
  set C := genericEvalCode B S
  have h0_not_S : (0 : V) ∉ S := mt (hmem0 (f 0 + 2)).mp (add_two_ne_self_even (f 0))
  have hS_sym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hf.1 heven (f 0 + 2)]; exact hx
  have hwt0 : ∀ u : V, hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W := fun u ↦ by
    rw [hammingNorm_eq_zero, ← LinearMap.mem_ker, hker]
  have hpow_r1 : (3 : ℤ) ^ (r - 1) = 3 * (3 : ℤ) ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
  have hpow_n1 : (3 : ℤ) ^ (n / 2 - 1) = 3 * (3 : ℤ) ^ (n / 2 - 2) := by
    conv_lhs => rw [show n / 2 - 1 = (n / 2 - 2) + 1 by omega, pow_succ, mul_comm]
  have hpow_n0 : (3 : ℤ) ^ (n / 2) = 3 * (3 : ℤ) ^ (n / 2 - 1) := by
    conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ, mul_comm]
  have hwt_piecewise : ∀ u : V, u ∉ B.orthogonal W →
      (u ∈ paryBentNegSet B (paryBentDual B f) → f u ≠ f 0 + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * 3 ^ (r - 2)) ∧
      (u ∈ paryBentNegSet B (paryBentDual B f) → f u = f 0 + 2 →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))) ∧
      (u ∈ paryBentPosSet B (paryBentDual B f) →
        hammingNorm (genericEvalMap B S u) = 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 2))) := by
    intro u hu_not
    have hwt_base := three_mul_hammingNorm_genericEvalMap_eq_nonzeroSubset B hS_sym u
    rw [hlen] at hwt_base
    simp only [h0_not_S, ↓reduceIte, sub_zero] at hwt_base
    have hsum_u : charSumInt B (bentNegPreimage B f 0) u +
        charSumInt B (bentNegPreimage B f 1) u + charSumInt B (bentNegPreimage B f 2) u = 0 := by
      simpa [hu_not] using sum_charSumInt_bentNegPreimage_eq hB_symm.isRefl hf.1 heven W hW_eq u
    have hS1_u := bentNegCharSum_eq (by decide) hB_symm hB_nd hf u
    rw [show 3 ^ Module.finrank (ZMod 3) V % 4 = 1 from hmod_raw,
      paryBentSign_dual_shift_eq_of_even hB_symm hf heven u] at hS1_u
    simp only [↓reduceIte] at hS1_u
    have hrel_u := sum_charSumInt_mul_pRootOfUnityZMod_neg hB_symm hf.1 heven u
    refine ⟨fun hu_neg hfu_ne ↦ ?_, fun hu_neg hfu_eq ↦ ?_, fun hu_pos ↦ ?_⟩
    · rw [mem_paryBentNegSet_iff] at hu_neg
      simp only [hu_neg, Bool.false_eq_true, ↓reduceIte] at hS1_u
      rw [hrpow_raw] at hS1_u
      have h3_ne := (three_mul_coeff_of_sum_eq_neg_single
        (fun i ↦ charSumInt B (bentNegPreimage B f i) u) hsum_u (hrel_u.trans hS1_u)).2
        (f 0 + 2) hfu_ne.symm
      change 3 * charSumInt B S u = _ at h3_ne
      exact Nat.cast_injective (R := ℤ) (by push_cast at hwt_base h3_ne ⊢; omega)
    · rw [mem_paryBentNegSet_iff] at hu_neg
      simp only [hu_neg, Bool.false_eq_true, ↓reduceIte] at hS1_u
      rw [hrpow_raw] at hS1_u
      have h3_eq := (three_mul_coeff_of_sum_eq_neg_single
        (fun i ↦ charSumInt B (bentNegPreimage B f i) u) hsum_u (hrel_u.trans hS1_u)).1
      rw [hfu_eq] at h3_eq; change 3 * charSumInt B S u = _ at h3_eq
      exact Nat.cast_injective (R := ℤ) (by push_cast at hwt_base h3_eq ⊢; omega)
    · rw [mem_paryBentPosSet_iff] at hu_pos
      simp only [hu_pos, ↓reduceIte] at hS1_u
      have hconst := eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero
        (fun i ↦ charSumInt B (bentNegPreimage B f i) u) (hrel_u.trans hS1_u)
      have hc0 : charSumInt B (bentNegPreimage B f 0) u = 0 := by
        have h1 := hconst 1; have h2 := hconst 2; linarith
      have hcS : charSumInt B S u = 0 := (hconst (f 0 + 2)).trans hc0
      rw [hcS] at hwt_base
      exact Nat.cast_injective (R := ℤ) (by push_cast at hwt_base ⊢; omega)
  -- Orthogonal cosets and dual fiber cardinalities via `card_bentNegPreimage_of_negSet_card`
  obtain ⟨hf_minus, hdual_minus⟩ :=
    isBentTypeMinus_and_dual_of_negSubspace_even hB_symm hB_nd hn_even hf heven hW_eq
  have hcoset := (dual_posSet_negSet_coset_decomp (by decide) hB_symm hB_nd hf heven).2
    W hW_eq hW_nd
  have h0_I1_neg : (0 : V) ∈ paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
    ⟨hf_minus.2, hdual_minus.2⟩
  have horth_sub_neg : ∀ v ∈ B.orthogonal W, v ∈ paryBentNegSet B (paryBentDual B f) :=
    fun v hv ↦ hcoset.2.2.2.1 ▸ Set.mem_biUnion h0_I1_neg ⟨v, hv, (zero_add v).symm⟩
  have horth_f_eq : ∀ v ∈ B.orthogonal W, f v = f 0 :=
    fun v hv ↦ by simpa using hcoset.2.2.2.2.1 hmod_raw 0 h0_I1_neg v hv
  have hcard_dneg : (paryBentNegSet B (paryBentDual B f)).toFinset.card = 3 ^ r :=
    ((card_dual_posSet_or_negSet_of_nondegenerate (by decide) hB_symm hB_nd hf heven).2
      W hW_eq hW_nd).1 hmod_raw
  have hcard_dpos : (paryBentPosSet B (paryBentDual B f)).toFinset.card = 3 ^ n - 3 ^ r := by
    have hdisj := Set.disjoint_toFinset.mpr (disjoint_paryBentPosSet_negSet B (paryBentDual B f))
    have hunion : (paryBentPosSet B (paryBentDual B f)).toFinset ∪
        (paryBentNegSet B (paryBentDual B f)).toFinset = Finset.univ := by
      ext u; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact (Set.ext_iff.mp (paryBentPosSet_union_negSet B (paryBentDual B f)) u).mpr trivial
    have hsum := Finset.card_union_of_disjoint hdisj
    have hcardV : Fintype.card V = 3 ^ n := card_eq_pow_finrank (p := 3)
    rw [hunion, Finset.card_univ, hcardV, hcard_dneg] at hsum
    omega
  have hddual : paryBentDual B (paryBentDual B f) = f := funext fun u ↦ by
    calc paryBentDual B (paryBentDual B f) u
      _ = paryBentDual B (paryBentDual B f) (- -u) := by rw [neg_neg]
      _ = f (-u) := paryBentDual_involutive (by decide) hB_symm hB_nd hf (-u)
      _ = f u := (heven u).symm
  have hfstar_db : IsPAryDualBent B (paryBentDual B f) := ⟨hf.2, by rw [hddual]; exact hf.1⟩
  obtain ⟨hfstar_even, hfstar0⟩ :=
    paryBentDual_neg_and_zero_of_even (by decide) hf.1 rfl heven
  have h0_mem_df0 : (0 : V) ∈ bentNegPreimage B (paryBentDual B f) (paryBentDual B f 0) :=
    ⟨hdual_minus.2, by rw [hddual, hfstar0]⟩
  obtain ⟨_, hcard_df0, hcard_dfne⟩ := card_bentNegPreimage_of_negSet_card hB_symm hB_nd hn_even
    hfstar_db hfstar_even (by rw [hddual]; exact hf_minus) hcard_dneg h0_mem_df0
  rw [hfstar0] at hcard_df0
  -- Weights `0 < w₁ < w₃ < w₂` and fiber division by `|W^\perp| = 3 ^ (n - r)`
  let w₁ : ℕ := 2 * 3 ^ (r - 2)
  let w₂ : ℕ := 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 1))
  let w₃ : ℕ := 2 * (3 ^ (r - 2) + 3 ^ (n / 2 - 2))
  have hw1_pos : 0 < w₁ := by positivity
  have hw1_lt_w3 : w₁ < w₃ := by
    have : 0 < 3 ^ (n / 2 - 2) := by positivity
    omega
  have hw3_lt_w2 : w₃ < w₂ := by
    have : 3 ^ (n / 2 - 1) = 3 * 3 ^ (n / 2 - 2) := by
      conv_lhs => rw [show n / 2 - 1 = (n / 2 - 2) + 1 by omega, pow_succ, mul_comm]
    have : 0 < 3 ^ (n / 2 - 2) := by positivity
    omega
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 3 ^ (n - r) := by
    rw [hker, card_eq_pow_finrank (p := 3), LinearMap.BilinForm.finrank_orthogonal hB_nd W]
  have hu_pn : ∀ u : V,
      u ∈ paryBentNegSet B (paryBentDual B f) ∨ u ∈ paryBentPosSet B (paryBentDual B f) := by
    intro u
    exact ((Set.ext_iff.mp (paryBentPosSet_union_negSet B (paryBentDual B f)) u).mpr trivial).symm
  have hdisj_pn : ∀ u : V, u ∈ paryBentPosSet B (paryBentDual B f) →
      u ∉ paryBentNegSet B (paryBentDual B f) :=
    fun u hp hn' ↦ Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B (paryBentDual B f)) hp hn'
  have hE0 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 0 = 1 := by
    rw [weightDistribution_genericEvalCode_eq_div B S 0,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        hammingNorm_eq_zero.trans LinearMap.mem_ker.symm),
      Nat.div_self Fintype.card_pos]
  have hge_Ew1 : 3 ^ (r - n / 2 - 1) + 2 ≤ 2 * 3 ^ (2 * r - n - 1) := by
    have hle_exp : r - n / 2 ≤ 2 * r - n - 1 := by obtain ⟨m, hm⟩ := hn_even; omega
    have hpow_le : 3 ^ (r - n / 2) ≤ 3 ^ (2 * r - n - 1) :=
      Nat.pow_le_pow_right (by norm_num) hle_exp
    have hstep : 3 ^ (r - n / 2) = 3 * 3 ^ (r - n / 2 - 1) := by
      conv_lhs => rw [show r - n / 2 = (r - n / 2 - 1) + 1 by omega, pow_succ, mul_comm]
    have : 1 ≤ 3 ^ (r - n / 2 - 1) := Nat.one_le_pow (r - n / 2 - 1) 3 (by norm_num)
    have : 0 < 3 ^ (2 * r - n - 1) := by positivity
    omega
  have hEw1 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₁ =
      2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) - 1 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w₁, hker_card]
    have hiff_w1 : ∀ u : V, hammingNorm (genericEvalMap B S u) = w₁ ↔
        u ∉ B.orthogonal W ∧
          (u ∈ bentNegPreimage B (paryBentDual B f) (f 0) ∨
            u ∈ bentNegPreimage B (paryBentDual B f) (f 0 + 1)) := by
      intro u; constructor
      · intro hwu
        have hu_not : u ∉ B.orthogonal W := fun hu ↦ by rw [(hwt0 u).mpr hu] at hwu; omega
        rcases hu_pn u with hu_neg | hu_pos
        · by_cases hfu2 : f u = f 0 + 2
          · have := (hwt_piecewise u hu_not).2.1 hu_neg hfu2; omega
          · refine ⟨hu_not, ?_⟩
            rw [mem_bentNegPreimage_iff, mem_bentNegPreimage_iff, hddual]
            rcases zmod3_cases_even (f u - f 0) with h0 | h1 | h2
            · exact Or.inl ⟨hu_neg, sub_eq_zero.mp h0⟩
            · exact Or.inr ⟨hu_neg, by linear_combination h1⟩
            · exact absurd (by linear_combination h2) hfu2
        · have := (hwt_piecewise u hu_not).2.2 hu_pos; omega
      · rintro ⟨hu_not, ⟨hu_neg, hfu⟩ | ⟨hu_neg, hfu⟩⟩ <;> rw [hddual] at hfu
        · exact (hwt_piecewise u hu_not).1 hu_neg (hfu ▸ (add_two_ne_self_even (f 0)).symm)
        · have h12 : f 0 + 1 ≠ f 0 + 2 := fun h ↦ absurd (add_left_cancel h) (by decide)
          exact (hwt_piecewise u hu_not).1 hu_neg (hfu ▸ h12)
    let A0 := (bentNegPreimage B (paryBentDual B f) (f 0)).toFinset
    let A1 := (bentNegPreimage B (paryBentDual B f) (f 0 + 1)).toFinset
    let K := (B.orthogonal W : Set V).toFinset
    have hK_sub : K ⊆ A0 ∪ A1 := fun v hv ↦ Finset.mem_union_left _ (Set.mem_toFinset.mpr
      ⟨horth_sub_neg v (Set.mem_toFinset.mp hv),
        by rw [hddual]; exact horth_f_eq v (Set.mem_toFinset.mp hv)⟩)
    have hdisj_01 : Disjoint A0 A1 := Set.disjoint_toFinset.mpr
      (disjoint_bentNegPreimage B (paryBentDual B f) (add_one_ne_self_even (f 0)).symm)
    have hK_card : K.card = 3 ^ (n - r) := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, SetLike.coe_sort_coe,
        Nat.card_eq_fintype_card, card_eq_pow_finrank (p := 3),
        LinearMap.BilinForm.finrank_orthogonal hB_nd W]
    have hfib_eq : (Finset.univ.filter fun u : V ↦ hammingNorm (genericEvalMap B S u) = w₁) =
        (A0 ∪ A1) \ K := by
      ext u; simp [hiff_w1, A0, A1, K, and_comm]
    rw [Fintype.card_subtype, hfib_eq, Finset.card_sdiff_of_subset hK_sub,
      Finset.card_union_of_disjoint hdisj_01, hcard_df0,
      hcard_dfne (f 0 + 1) (by rw [hfstar0]; exact add_one_ne_self_even (f 0)), hK_card]
    have hexp1 : r - 1 = (2 * r - n - 1) + (n - r) := by omega
    have hexp2 : n / 2 - 1 = (r - n / 2 - 1) + (n - r) := by obtain ⟨m, hm⟩ := hn_even; omega
    have hmul_eq :
        3 ^ (r - 1) + 3 ^ (n / 2 - 1) - 3 ^ (n / 2) + (3 ^ (r - 1) + 3 ^ (n / 2 - 1)) -
          3 ^ (n - r) =
          (2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) - 1) * 3 ^ (n - r) := by
      have hp0 : 3 ^ (n / 2) ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnr_le : 3 ^ (n - r) ≤ 3 ^ (n / 2 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by obtain ⟨m, hm⟩ := hn_even; omega)
      have hge0 : 3 ^ (n / 2) ≤ 3 ^ (r - 1) + 3 ^ (n / 2 - 1) := Nat.le_add_right_of_le hp0
      have hge_tot : 3 ^ (n - r) ≤
          3 ^ (r - 1) + 3 ^ (n / 2 - 1) - 3 ^ (n / 2) + (3 ^ (r - 1) + 3 ^ (n / 2 - 1)) :=
        Nat.le_trans hnr_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
      have : 0 < 3 ^ (r - n / 2 - 1) := by positivity
      have : 0 < 3 ^ (2 * r - n - 1) := by positivity
      have hge_mid : 3 ^ (r - n / 2 - 1) ≤ 2 * 3 ^ (2 * r - n - 1) := by omega
      have hge_sub1 : 1 ≤ 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - n / 2 - 1) := by omega
      zify [hge0, hge_tot, hge_mid, hge_sub1]
      have h3Z : (3 : ℤ) ^ (n / 2) = 3 * (3 : ℤ) ^ (n / 2 - 1) := by
        conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h3Z, show (3 : ℤ) ^ (r - 1) = (3 : ℤ) ^ (2 * r - n - 1) * (3 : ℤ) ^ (n - r) by
        rw [hexp1, pow_add],
        show (3 : ℤ) ^ (n / 2 - 1) = (3 : ℤ) ^ (r - n / 2 - 1) * (3 : ℤ) ^ (n - r) by
        rw [hexp2, pow_add]]
      ring
    exact (congrArg (· / 3 ^ (n - r)) hmul_eq).trans
      (Nat.mul_div_cancel _ (pow_pos (by norm_num) _))
  have hEw2 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₂ =
      3 ^ (2 * r - n - 1) + 3 ^ (r - n / 2 - 1) := by
    rw [weightDistribution_genericEvalCode_eq_div B S w₂, hker_card]
    have hiff_w2 : ∀ u : V, hammingNorm (genericEvalMap B S u) = w₂ ↔
        u ∈ bentNegPreimage B (paryBentDual B f) (f 0 + 2) := by
      intro u; constructor
      · intro hwu
        have hu_not : u ∉ B.orthogonal W := fun hu ↦ by rw [(hwt0 u).mpr hu] at hwu; omega
        rcases hu_pn u with hu_neg | hu_pos
        · by_cases hfu2 : f u = f 0 + 2
          · exact ⟨hu_neg, by rwa [hddual]⟩
          · have := (hwt_piecewise u hu_not).1 hu_neg hfu2; omega
        · have := (hwt_piecewise u hu_not).2.2 hu_pos; omega
      · rintro ⟨hu_neg, hfu2⟩; rw [hddual] at hfu2
        have hu_not : u ∉ B.orthogonal W := fun hu ↦
          add_two_ne_self_even (f 0) (hfu2.symm.trans (horth_f_eq u hu))
        exact (hwt_piecewise u hu_not).2.1 hu_neg hfu2
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff_w2), ← Set.toFinset_card,
      hcard_dfne (f 0 + 2) (by rw [hfstar0]; exact add_two_ne_self_even (f 0)),
      show 3 ^ (r - 1) + 3 ^ (n / 2 - 1) =
        (3 ^ (2 * r - n - 1) + 3 ^ (r - n / 2 - 1)) * 3 ^ (n - r) by
        rw [show r - 1 = (2 * r - n - 1) + (n - r) by omega,
          show n / 2 - 1 = (r - n / 2 - 1) + (n - r) by obtain ⟨m, hm⟩ := hn_even; omega,
          pow_add, pow_add, add_mul],
      Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
  have hEw3 : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₃ =
      3 ^ r - 3 ^ (2 * r - n) := by
    rw [weightDistribution_genericEvalCode_eq_div B S w₃, hker_card]
    have hiff_w3 : ∀ u : V, hammingNorm (genericEvalMap B S u) = w₃ ↔
        u ∈ paryBentPosSet B (paryBentDual B f) := by
      intro u; constructor
      · intro hwu
        have hu_not : u ∉ B.orthogonal W := fun hu ↦ by rw [(hwt0 u).mpr hu] at hwu; omega
        rcases hu_pn u with hu_neg | hu_pos
        · by_cases hfu2 : f u = f 0 + 2
          · have := (hwt_piecewise u hu_not).2.1 hu_neg hfu2; omega
          · have := (hwt_piecewise u hu_not).1 hu_neg hfu2; omega
        · exact hu_pos
      · intro hu_pos
        exact (hwt_piecewise u (fun hu ↦ hdisj_pn u hu_pos (horth_sub_neg u hu))).2.2 hu_pos
    have hmul_eq : 3 ^ n - 3 ^ r = (3 ^ r - 3 ^ (2 * r - n)) * 3 ^ (n - r) := by
      conv_lhs =>
        rw [show n = r + (n - r) by omega, pow_add]
        arg 2; rw [show r = (2 * r - n) + (n - r) by omega, pow_add]
      rw [Nat.sub_mul]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff_w3), ← Set.toFinset_card,
      hcard_dpos, hmul_eq, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
  have hE_other : ∀ w : ℕ, w ≠ 0 → w ≠ w₁ → w ≠ w₂ → w ≠ w₃ →
      Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w = 0 := by
    intro w hw0 hne1 hne2 hne3
    rw [weightDistribution_genericEvalCode_eq_div B S w]
    have hempty : IsEmpty {u : V // hammingNorm (genericEvalMap B S u) = w} := ⟨fun ⟨u, hu⟩ ↦ by
      by_cases horth : u ∈ B.orthogonal W
      · exact hw0 (hu.symm.trans ((hwt0 u).mpr horth))
      · rcases hu_pn u with hu_neg | hu_pos
        · by_cases hfu2 : f u = f 0 + 2
          · exact hne2 (hu.symm.trans ((hwt_piecewise u horth).2.1 hu_neg hfu2))
          · exact hne1 (hu.symm.trans ((hwt_piecewise u horth).1 hu_neg hfu2))
        · exact hne3 (hu.symm.trans ((hwt_piecewise u horth).2.2 hu_pos))⟩
    rw [Fintype.card_eq_zero, Nat.zero_div]
  have he1_ne : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₁ ≠ 0 := by
    rw [hEw1]
    have : 0 < 3 ^ (r - n / 2 - 1) := by positivity
    have : 0 < 3 ^ (2 * r - n - 1) := by positivity
    omega
  have he2_ne : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₂ ≠ 0 :=
    Nat.ne_of_gt (by rw [hEw2]; positivity)
  have he3_ne : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w₃ ≠ 0 := by
    rw [hEw3]
    exact (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))).ne'
  obtain ⟨htwt, hmindist⟩ := isTWeightCode_three_and_minDist_of_weightDistribution C
    hw1_pos hw1_lt_w3 hw3_lt_w2 he1_ne he3_ne he2_ne
    (fun w hw0 h1 h3 h2 ↦ hE_other w hw0 h1 h2 h3)
  exact ⟨hlen, hdim, hker, hwt0, hwt_piecewise, hE0, hEw1, hEw2, hEw3, hE_other, htwt, hmindist⟩

end NegSubspaceEven

end Papers.arxiv_2201_07113
