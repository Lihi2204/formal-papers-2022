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
# Odd-Dimension Ternary Linear Codes on $B_+(f)$

Formalizes the odd-dimension preimage cardinalities, evaluation-code kernel and dimension,
defining-set selection criterion, codeword Hamming weights, weight distribution, three-weight
regime, and boundary two-weight regime on $B_+(f)$ from Section 3 (`\label{SectionConstruction}`,
`main.tex:730-815`) of Rumi Melih Pelen (`arXiv:2201.07113v1`).

## Main declarations
- `pos_sub_neg_charSum_odd`, `card_bentPosPreimage_odd`,
  `card_nonzero_bentPosPreimage_gt_pow_iff_odd`, `ker_and_finrank_posOddCode`,
  `posSubspaceCode_odd_weights_and_distribution`, `posSubspaceCode_odd_threeWeight`,
  `posSubspaceCode_odd_boundary_twoWeight`.

## Source correspondence
- Section 3 (`\label{SectionConstruction}`): `pos_sub_neg_charSum_odd` (`\eqref{oddsize}`),
  `card_bentPosPreimage_odd` (`\eqref{car++}`), `ker_and_finrank_posOddCode` (Proposition at
  `main.tex:739-745`), `card_nonzero_bentPosPreimage_gt_pow_iff_odd` (Remark `\ref{rem4}`), and
  `posSubspaceCode_odd_weights_and_distribution`, `posSubspaceCode_odd_threeWeight`,
  `posSubspaceCode_odd_boundary_twoWeight` (Theorem `\ref{odd}` and Table `\ref{tabloo2}`).

## Formalization notes
In Theorem `\ref{odd}` (`main.tex:753`) and Table `\ref{tabloo2}` (`main.tex:806`), the weight
distribution formula $E_{2 \cdot 3^{r-2}} = 3^{2r - n - 1} - 1$ holds for all $r \ge (n + 1) / 2$
(`posSubspaceCode_odd_weights_and_distribution`), but at $r = (n + 1) / 2$ one has $E_{2 \cdot
3^{r-2}} = 0$, giving a two-weight code of minimum distance $2 (3^{r-2} + 3^{(n-3)/2})$
(`posSubspaceCode_odd_boundary_twoWeight`), while the three-weight property and minimum distance
$2 \cdot 3^{r-2}$ hold for all $r \ge (n + 3) / 2$ (`posSubspaceCode_odd_threeWeight`).
-/

public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction InformationTheory
open scoped BigOperators

section OddCharSumHelpers
private lemma sum_zmod3_odd {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ i : ZMod 3, g i = g 0 + g 1 + g 2 := Fin.sum_univ_three g
private lemma three_pow_mod_four_of_odd {n : ℕ} (hn : Odd n) : 3 ^ n % 4 = 3 := by
  obtain ⟨m, rfl⟩ := hn; rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
private lemma three_pow_mod_four_ne_one_of_odd {n : ℕ} (hn : Odd n) : 3 ^ n % 4 ≠ 1 := by
  rw [three_pow_mod_four_of_odd hn]; decide
private lemma legendreSym_three_vals :
    legendreSym 3 0 = 0 ∧ legendreSym 3 1 = 1 ∧ legendreSym 3 2 = -1 := by
  have : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨legendreSym.at_zero 3, legendreSym.at_one 3, ?_⟩
  change legendreSym 3 ((2 : ℕ) : ℤ) = -1; rw [legendreSym.eq_neg_one_iff' 3]; decide
private lemma pRootOfUnityZMod_three_two_sub_one :
    pRootOfUnityZMod 3 2 - pRootOfUnityZMod 3 1 = -Complex.I * Real.sqrt 3 := by
  have hg := sum_legendreSym_mul_pRootOfUnityZMod (p := 3) (by decide)
  rw [sum_zmod3_odd] at hg
  simp only [show ¬ (3 % 4 = 1) by decide, ↓reduceIte, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hg
  obtain ⟨hl0, hl1, hl2⟩ := legendreSym_three_vals
  rw [show ((0 : ZMod 3).val : ℤ) = 0 from rfl, show ((1 : ZMod 3).val : ℤ) = 1 from rfl,
    show ((2 : ZMod 3).val : ℤ) = 2 from rfl, hl0, hl1, hl2] at hg
  push_cast at hg; linear_combination -hg
private lemma neg_I_mul_rpow_three_half_of_odd {n : ℕ} (hn : Odd n) (a : ZMod 3) :
    -Complex.I * Complex.ofReal (((3 : ℕ) : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod 3 a =
      ((3 ^ ((n - 1) / 2) : ℕ) : ℂ) *
        (pRootOfUnityZMod 3 (a + 2) - pRootOfUnityZMod 3 (a + 1)) := by
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
  obtain ⟨m, rfl⟩ := hn
  have hreal : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hrpow : Complex.ofReal ((3 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)) =
      ((3 ^ m : ℕ) : ℂ) * Real.sqrt 3 := by
    rw [hreal, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Complex.ofReal_mul]; norm_cast
  rw [show (2 * m + 1 - 1) / 2 = m by omega, hrpow, add_comm a 2, add_comm a 1,
    pRootOfUnityZMod_add 3 2 a, pRootOfUnityZMod_add 3 1 a]
  calc -Complex.I * (((3 ^ m : ℕ) : ℂ) * Real.sqrt 3) * pRootOfUnityZMod 3 a
    _ = ((3 ^ m : ℕ) : ℂ) * (-Complex.I * Real.sqrt 3) * pRootOfUnityZMod 3 a := by ring
    _ = ((3 ^ m : ℕ) : ℂ) * (pRootOfUnityZMod 3 2 - pRootOfUnityZMod 3 1) *
          pRootOfUnityZMod 3 a := by rw [← pRootOfUnityZMod_three_two_sub_one]
    _ = _ := by ring
/-- Partial character-sum difference identity for odd $n$:
$S_0(f, u) - S_1(f, u) = -i 3^{n/2} \zeta_3^{f(u)} =
3^{(n-1)/2} (\zeta_3^{f(u)+2} - \zeta_3^{f(u)+1})$. -/
theorem pos_sub_neg_charSum_odd {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [FiniteDimensional (ZMod 3) V] {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hf : IsPAryBent B f) (u : V) :
    bentPosCharSum B f u - bentNegCharSum B f u =
        -Complex.I * Complex.ofReal ((3 : ℝ) ^ ((Module.finrank (ZMod 3) V : ℝ) / 2)) *
          pRootOfUnityZMod 3 (f u) ∧
      bentPosCharSum B f u - bentNegCharSum B f u =
        ((3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) : ℕ) : ℂ) *
          (pRootOfUnityZMod 3 (f u + 2) - pRootOfUnityZMod 3 (f u + 1)) := by
  have hsub := bentPosCharSum_sub_bentNegCharSum (by decide) hB_symm hB_nd hf u
  have hkb : kswBaseFactor 3 (Module.finrank (ZMod 3) V) = Complex.I := by
    rw [kswBaseFactor_def]; simp [three_pow_mod_four_ne_one_of_odd hn_odd]
  have hIinv : (Complex.I)⁻¹ = -Complex.I := by apply mul_left_cancel₀ Complex.I_ne_zero; simp
  rw [hkb, hIinv] at hsub
  exact ⟨by simpa [show ((3 : ℕ) : ℝ) = 3 by norm_num] using hsub,
    hsub.trans (neg_I_mul_rpow_three_half_of_odd hn_odd (f u))⟩
private lemma zmod3_shifts_ne_odd (j : ZMod 3) : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 :=
  ⟨fun h ↦ absurd (add_left_cancel (h.trans (add_zero j).symm)) (by decide),
   fun h ↦ absurd (add_left_cancel (h.trans (add_zero j).symm)) (by decide),
   fun h ↦ absurd (add_left_cancel h) (by decide)⟩
private lemma zmod3_trichotomy_odd (x j : ZMod 3) : x = j ∨ x = j + 1 ∨ x = j + 2 := by
  have hlt : (x - j).val < 3 := ZMod.val_lt (x - j)
  have hval : ((x - j).val : ZMod 3) = x - j := ZMod.natCast_zmod_val (x - j)
  interval_cases (x - j).val <;> norm_num at hval
  · left; exact sub_eq_zero.mp hval.symm
  · right; left; linear_combination -hval
  · right; right; linear_combination -hval
private lemma pow_three_mul_eq_odd {a b c : ℕ} (h : a + b = c) : 3 ^ a * 3 ^ b = 3 ^ c := by
  rw [← pow_add, h]
private lemma odd_weights_lt (n r : ℕ) :
    0 < 2 * 3 ^ (r - 2) ∧ 2 * 3 ^ (r - 2) < 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) ∧
      2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) < 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) := by
  have : 0 < 3 ^ (r - 2) := Nat.pow_pos (by decide)
  have : 0 < 3 ^ ((n - 3) / 2) := Nat.pow_pos (by decide)
  omega
private lemma solve_odd_ternary_coeffs (c : ZMod 3 → ℤ) (s A : ℤ) (j₀ : ZMod 3)
    (hsum : c 0 + c 1 + c 2 = 3 * s)
    (hzeta : (∑ k : ZMod 3, (c k : ℂ) * pRootOfUnityZMod 3 k) =
      (A : ℂ) * (pRootOfUnityZMod 3 (j₀ + 2) - pRootOfUnityZMod 3 (j₀ + 1))) :
    (∀ i : ZMod 3, c (j₀ + i) = s - legendreSym 3 i.val * A) ∧
      c j₀ = s ∧ c (j₀ + 1) = s - A ∧ c (j₀ + 2) = s + A := by
  obtain ⟨hl0, hl1, hl2⟩ := legendreSym_three_vals
  let b : ZMod 3 → ℤ := fun k ↦ s - legendreSym 3 (k - j₀).val * A
  have hb_vals : b j₀ = s ∧ b (j₀ + 1) = s - A ∧ b (j₀ + 2) = s + A := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [b]; rw [sub_self, show ((0 : ZMod 3).val : ℤ) = 0 from rfl, hl0]; ring
    · dsimp only [b]; rw [add_sub_cancel_left, show ((1 : ZMod 3).val : ℤ) = 1 from rfl, hl1]; ring
    · dsimp only [b]; rw [add_sub_cancel_left, show ((2 : ZMod 3).val : ℤ) = 2 from rfl, hl2]; ring
  have hb_sum : b 0 + b 1 + b 2 = 3 * s := by
    have hrot : ∑ i : ZMod 3, b (j₀ + i) = ∑ k : ZMod 3, b k := Equiv.sum_comp (Equiv.addLeft j₀) b
    rw [← sum_zmod3_odd b, ← hrot, sum_zmod3_odd (fun i ↦ b (j₀ + i)), add_zero,
      hb_vals.1, hb_vals.2.1, hb_vals.2.2]; ring
  have hb_zeta : (∑ k : ZMod 3, (b k : ℂ) * pRootOfUnityZMod 3 k) =
      (A : ℂ) * (pRootOfUnityZMod 3 (j₀ + 2) - pRootOfUnityZMod 3 (j₀ + 1)) := by
    let g : ZMod 3 → ℂ := fun k ↦ (b k : ℂ) * pRootOfUnityZMod 3 k
    have hrot : ∑ i : ZMod 3, g (j₀ + i) = ∑ k : ZMod 3, g k := Equiv.sum_comp (Equiv.addLeft j₀) g
    have h3' := sum_zmod3_odd (fun i ↦ g (j₀ + i))
    have h0_rot : ∑ i : ZMod 3, pRootOfUnityZMod 3 (j₀ + i) = ∑ k : ZMod 3, pRootOfUnityZMod 3 k :=
      Equiv.sum_comp (Equiv.addLeft j₀) (pRootOfUnityZMod 3)
    have h0_3 := sum_zmod3_odd (fun i ↦ pRootOfUnityZMod 3 (j₀ + i)); rw [add_zero] at h0_3
    have h0_sum := h0_3.symm.trans (h0_rot.trans (sum_pRootOfUnityZMod 3 (by decide)))
    dsimp only [g] at hrot h3'; rw [add_zero] at h3'
    rw [← hrot, h3', hb_vals.1, hb_vals.2.1, hb_vals.2.2]
    push_cast; linear_combination (s : ℂ) * h0_sum
  have heq := ternary_coeff_eq_of_sum_eq c b (hzeta.trans hb_zeta.symm) (hsum.trans hb_sum.symm)
  refine ⟨fun i ↦ ?_, (heq j₀).trans hb_vals.1, (heq (j₀ + 1)).trans hb_vals.2.1,
    (heq (j₀ + 2)).trans hb_vals.2.2⟩
  rw [heq (j₀ + i)]; dsimp only [b]; rw [add_sub_cancel_left]
private lemma card_fiber_four_classes_odd {α : Type*} [Fintype α] (wt : α → ℕ)
    (U₀ U₁ U₂ U₃ : Finset α) {w₁ w₂ w₃ : ℕ} (hord : 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃)
    (hcov : ∀ u : α, u ∈ U₀ ∨ u ∈ U₁ ∨ u ∈ U₂ ∨ u ∈ U₃)
    (h0 : ∀ u ∈ U₀, wt u = 0) (h1 : ∀ u ∈ U₁, wt u = w₁)
    (h2 : ∀ u ∈ U₂, wt u = w₂) (h3 : ∀ u ∈ U₃, wt u = w₃) (w : ℕ) :
    Fintype.card {u : α // wt u = w} =
      if w = 0 then U₀.card else if w = w₁ then U₁.card
      else if w = w₂ then U₂.card else if w = w₃ then U₃.card else 0 := by
  classical
  rw [Fintype.card_subtype]
  have hval (u : α) : (u ∈ U₀ ∧ wt u = 0) ∨ (u ∈ U₁ ∧ wt u = w₁) ∨
      (u ∈ U₂ ∧ wt u = w₂) ∨ (u ∈ U₃ ∧ wt u = w₃) := by
    rcases hcov u with hu | hu | hu | hu <;>
      [exact Or.inl ⟨hu, h0 u hu⟩; exact Or.inr (Or.inl ⟨hu, h1 u hu⟩);
       exact Or.inr (Or.inr (Or.inl ⟨hu, h2 u hu⟩)); exact Or.inr (Or.inr (Or.inr ⟨hu, h3 u hu⟩))]
  have eq_fin {T : Finset α} {v : ℕ} (hv : ∀ u ∈ T, wt u = v) (hnot : ∀ u, wt u = v → u ∈ T) :
      (Finset.univ.filter fun u ↦ wt u = v).card = T.card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hnot u, hv u⟩
  by_cases c0 : w = 0
  · subst c0; simp only [↓reduceIte]; exact eq_fin h0 fun u hw ↦ by
      rcases hval u with ⟨hu, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> [exact hu; omega; omega; omega]
  · simp only [c0, ↓reduceIte]; by_cases c1 : w = w₁
    · subst c1; simp only [↓reduceIte]; exact eq_fin h1 fun u hw ↦ by
        rcases hval u with ⟨_, e⟩ | ⟨hu, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> [omega; exact hu; omega; omega]
    · simp only [c1, ↓reduceIte]; by_cases c2 : w = w₂
      · subst c2; simp only [↓reduceIte]; exact eq_fin h2 fun u hw ↦ by
          rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hu, _⟩ | ⟨_, e⟩ <;> [omega; omega; exact hu; omega]
      · simp only [c2, ↓reduceIte]; by_cases c3 : w = w₃
        · subst c3; simp only [↓reduceIte]; exact eq_fin h3 fun u hw ↦ by
            rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨hu, _⟩ <;>
              [omega; omega; omega; exact hu]
        · simp only [c3, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _; rcases hval u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
end OddCharSumHelpers

section OddPosSubspaceCodes
variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]
  [FiniteDimensional (ZMod 3) V]
omit [DecidableEq V] [FiniteDimensional (ZMod 3) V] in
private lemma charSumInt_zero_eq_card_odd (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V}
    [Fintype S] (hS : ∀ x ∈ S, -x ∈ S) : charSumInt B S 0 = (S.toFinset.card : ℤ) := by
  have hsum := sum_pRootOfUnityZMod_eq_charSumInt B hS 0
  simp only [B.zero_left, pRootOfUnityZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact Int.cast_injective hsum.symm
omit [DecidableEq V] in
private lemma finrank_lt_of_nonWeaklyRegular_odd {B : LinearMap.BilinForm (ZMod 3) V}
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) {W : Submodule (ZMod 3) V}
    (hW_eq : (W : Set V) = paryBentPosSet B f) :
    Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) V := by
  classical
  obtain ⟨_, ⟨y, hy⟩⟩ := nonWeaklyRegular_posSet_negSet_nonempty hnwr
  have hyW : y ∉ (W : Set V) := fun h ↦
    Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) (hW_eq ▸ h) hy
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ (W : Set V).toFinset,
     fun heq ↦ hyW (Set.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ y))⟩)
  rw [Set.toFinset_card, Finset.card_univ] at hlt; change Fintype.card W < Fintype.card V at hlt
  rw [card_eq_pow_finrank (p := 3), card_eq_pow_finrank (p := 3)] at hlt
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp hlt
omit [DecidableEq V] in
private lemma bentPosCharSum_odd_eq {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x)) (u : V)
    [Decidable (u ∈ paryBentPosSet B (paryBentDual B f))] :
    bentPosCharSum B f u =
      if u ∈ paryBentPosSet B (paryBentDual B f) then 0
      else ((3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) : ℕ) : ℂ) *
        (pRootOfUnityZMod 3 (f u + 2) - pRootOfUnityZMod 3 (f u + 1)) := by
  have hd_iff : paryBentSign B (fun α ↦ paryBentDual B f α + B α u) 0 = true ↔
      u ∈ paryBentPosSet B (paryBentDual B f) := by
    have hde := (paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven).1
    rw [paryBentSign_dual_add_bilin_iff_typePlus hB_symm hdual u,
      show (fun α ↦ paryBentDual B f α + B α u) = fun α ↦ paryBentDual B f α + B u α from
        funext fun α ↦ by rw [hB_symm.eq α u],
      ← mem_posSet_iff_add_bilin_typePlus (by decide) hdual.2 hde u]
  rw [bentPosCharSum_eq (by decide) hB_symm hB_nd hdual u]
  simp only [three_pow_mod_four_ne_one_of_odd hn_odd, ↓reduceIte,
    neg_I_mul_rpow_three_half_of_odd hn_odd (f u)]
  by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f)
  · simp [hu, hd_iff.mpr hu]
  · cases hs : paryBentSign B (fun α ↦ paryBentDual B f α + B α u) 0
    · simp [hu]
    · exact absurd (hd_iff.mp hs) hu
omit [DecidableEq V] in
private lemma odd_posSubspace_ge_and_types {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    {W : Submodule (ZMod 3) V} (hW_eq : (W : Set V) = paryBentPosSet B f) :
    (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W ∧
      1 ≤ Module.finrank (ZMod 3) W ∧ IsBentTypePlus B f ∧
      IsBentTypeMinus B (paryBentDual B f) := by
  classical
  have h0_pos : (0 : V) ∈ paryBentPosSet B f := by rw [← hW_eq]; exact W.zero_mem
  have hf_plus : IsBentTypePlus B f := ⟨hdual.1, h0_pos⟩
  have hnot_dplus : ¬ IsBentTypePlus B (paryBentDual B f) := fun hdp ↦ by
    have hfm := ((dual_type_of_even (by decide) hB_symm hB_nd hdual heven).2
      (three_pow_mod_four_ne_one_of_odd hn_odd)).mp hdp
    exact Bool.noConfusion (hf_plus.2.symm.trans hfm.2)
  have hd_minus : IsBentTypeMinus B (paryBentDual B f) :=
    (isBentTypePlus_or_isBentTypeMinus hdual.2).resolve_left hnot_dplus
  have hS0 := bentPosCharSum_odd_eq hB_symm hB_nd hn_odd hdual heven 0
  have h0_not_dpos : (0 : V) ∉ paryBentPosSet B (paryBentDual B f) :=
    fun h ↦ hnot_dplus ⟨hdual.2, h⟩
  simp only [h0_not_dpos, ↓reduceIte, ← neg_I_mul_rpow_three_half_of_odd hn_odd (f 0),
    show ((3 : ℕ) : ℝ) = 3 by norm_num] at hS0
  have hnorm_eq : ‖bentPosCharSum B f 0‖ = (3 : ℝ) ^ ((Module.finrank (ZMod 3) V : ℝ) / 2) := by
    rw [hS0, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), norm_pRootOfUnityZMod, mul_one]
  have hcard_pos : (paryBentPosSet B f).toFinset.card = 3 ^ Module.finrank (ZMod 3) W := by
    rw [show (paryBentPosSet B f).toFinset = (W : Set V).toFinset by ext x; simp [← hW_eq],
      Set.toFinset_card]; exact card_eq_pow_finrank (p := 3)
  have hnorm_le : ‖bentPosCharSum B f 0‖ ≤ (3 : ℝ) ^ (Module.finrank (ZMod 3) W : ℝ) := by
    rw [bentPosCharSum_def]; exact (norm_sum_le _ _).trans (by simp [hcard_pos, Real.rpow_natCast])
  rw [hnorm_eq] at hnorm_le
  have hexp_le := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hnorm_le
  have h2le : Module.finrank (ZMod 3) V ≤ 2 * Module.finrank (ZMod 3) W := by
    exact_mod_cast (show (Module.finrank (ZMod 3) V : ℝ) ≤ 2 * (Module.finrank (ZMod 3) W : ℝ) by
      linarith)
  have ⟨m, hm⟩ := hn_odd; exact ⟨by omega, by omega, hf_plus, hd_minus⟩

/-- Preimage cardinalities $|C_k(f)|$ and $|C_k(f)^\star|$ for odd $n$. -/
theorem card_bentPosPreimage_odd {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (W : Submodule (ZMod 3) V) (hW_eq : (W : Set V) = paryBentPosSet B f) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    (∀ k : ZMod 3, (0 : V) ∈ bentPosPreimage B f k ↔ k = f 0) ∧
      (∀ i : ZMod 3, ((bentPosPreimage B f (f 0 + i)).toFinset.card : ℤ) =
        (3 ^ (r - 1) : ℤ) - legendreSym 3 i.val * (3 ^ ((n - 1) / 2) : ℤ)) ∧
      (bentPosPreimage B f (f 0)).toFinset.card = 3 ^ (r - 1) ∧
      (bentPosPreimage B f (f 0 + 1)).toFinset.card = 3 ^ (r - 1) - 3 ^ ((n - 1) / 2) ∧
      (bentPosPreimage B f (f 0 + 2)).toFinset.card = 3 ^ (r - 1) + 3 ^ ((n - 1) / 2) ∧
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0 + 2))) =
        3 ^ (r - 1) + 3 ^ ((n - 1) / 2) ∧
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0))) = 3 ^ (r - 1) - 1 ∧
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0 + 1))) =
        3 ^ (r - 1) - 3 ^ ((n - 1) / 2) := by
  classical
  obtain ⟨hm_le_r, hr1, _, hd_minus⟩ :=
    odd_posSubspace_ge_and_types hB_symm hB_nd hn_odd hdual heven hW_eq
  have hf0_dual := (paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven).2
  have h0_mem (k : ZMod 3) : (0 : V) ∈ bentPosPreimage B f k ↔ k = f 0 := by
    rw [mem_bentPosPreimage_iff, ← hW_eq, hf0_dual]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨W.zero_mem, h.symm⟩⟩
  have hsym (k : ZMod 3) : ∀ x ∈ bentPosPreimage B f k, -x ∈ bentPosPreimage B f k := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hdual.1 heven k]; exact hx
  have hchar0 (k : ZMod 3) :
      charSumInt B (bentPosPreimage B f k) 0 = ((bentPosPreimage B f k).toFinset.card : ℤ) :=
    charSumInt_zero_eq_card_odd B (hsym k)
  have h3r : 3 ^ Module.finrank (ZMod 3) W = 3 * 3 ^ (Module.finrank (ZMod 3) W - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
  have hsum_Z := sum_charSumInt_bentPosPreimage_eq hB_symm.isRefl hdual.1 heven W hW_eq 0
  simp only [(B.orthogonal W).zero_mem, ↓reduceIte, hchar0] at hsum_Z
  have hsum_3 :
      ((bentPosPreimage B f 0).toFinset.card : ℤ) + ((bentPosPreimage B f 1).toFinset.card : ℤ) +
        ((bentPosPreimage B f 2).toFinset.card : ℤ) =
        3 * ((3 ^ (Module.finrank (ZMod 3) W - 1) : ℕ) : ℤ) := by
    have hZ : ((3 ^ Module.finrank (ZMod 3) W : ℕ) : ℤ) =
        3 * ((3 ^ (Module.finrank (ZMod 3) W - 1) : ℕ) : ℤ) := by exact_mod_cast h3r
    push_cast at hZ ⊢; exact hsum_Z.trans hZ
  have hzeta := sum_charSumInt_mul_pRootOfUnityZMod_pos hB_symm hdual.1 heven 0
  have h0_not_dpos : (0 : V) ∉ paryBentPosSet B (paryBentDual B f) :=
    fun h ↦ Bool.noConfusion (h.symm.trans hd_minus.2)
  rw [bentPosCharSum_odd_eq hB_symm hB_nd hn_odd hdual heven 0] at hzeta
  simp only [h0_not_dpos, ↓reduceIte, hchar0] at hzeta
  obtain ⟨hleg, hc0, hc1, hc2⟩ := solve_odd_ternary_coeffs
    (fun k ↦ ((bentPosPreimage B f k).toFinset.card : ℤ)) (3 ^ (Module.finrank (ZMod 3) W - 1) : ℕ)
    (3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) : ℕ) (f 0) hsum_3 (by simpa using hzeta)
  have ⟨m, hm_eq⟩ := hn_odd
  have hpow_le : 3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) ≤ 3 ^ (Module.finrank (ZMod 3) W - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hc0N : (bentPosPreimage B f (f 0)).toFinset.card = 3 ^ (Module.finrank (ZMod 3) W - 1) := by
    omega
  have hc1N : (bentPosPreimage B f (f 0 + 1)).toFinset.card =
      3 ^ (Module.finrank (ZMod 3) W - 1) - 3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) := by omega
  have hc2N : (bentPosPreimage B f (f 0 + 2)).toFinset.card =
      3 ^ (Module.finrank (ZMod 3) W - 1) + 3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) := by omega
  obtain ⟨hne1, hne2, _⟩ := zmod3_shifts_ne_odd (f 0)
  refine ⟨h0_mem, fun i ↦ by simpa using hleg i, hc0N, hc1N, hc2N, ?_, ?_, ?_⟩
  · rw [fintype_card_nonzeroSubset_of_zero_notMem (mt (h0_mem _).mp hne2), hc2N]
  · rw [fintype_card_nonzeroSubset_of_zero_mem ((h0_mem (f 0)).mpr rfl), hc0N]
  · rw [fintype_card_nonzeroSubset_of_zero_notMem (mt (h0_mem _).mp hne1), hc1N]

/-- Defining-set size threshold for odd $n$: $|C_k(f)^\star| > 3^{r-1} \iff k = f(0) + 2$. -/
theorem card_nonzero_bentPosPreimage_gt_pow_iff_odd {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (W : Submodule (ZMod 3) V) (hW_eq : (W : Set V) = paryBentPosSet B f) (k : ZMod 3) :
    3 ^ (Module.finrank (ZMod 3) W - 1) <
        Fintype.card (nonzeroSubset (bentPosPreimage B f k)) ↔ k = f 0 + 2 := by
  obtain ⟨_, _, _, _, _, hnz2, hnz0, hnz1⟩ :=
    card_bentPosPreimage_odd hB_symm hB_nd hn_odd hdual heven W hW_eq
  have : 1 ≤ 3 ^ ((Module.finrank (ZMod 3) V - 1) / 2) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨_, h20, h12⟩ := zmod3_shifts_ne_odd (f 0)
  rcases zmod3_trichotomy_odd k (f 0) with rfl | rfl | rfl
  · rw [hnz0]; exact iff_of_false (by omega) h20.symm
  · rw [hnz1]; exact iff_of_false (by omega) h12
  · rw [hnz2]; exact iff_of_true (by omega) rfl

omit [DecidableEq V] in
/-- Evaluation kernel and dimension of $\mathcal{C}_{C_{f(0)+2}(f)}$ for odd $n$. -/
theorem ker_and_finrank_posOddCode {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hdual : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x))
    (W : Submodule (ZMod 3) V) (hW_eq : (W : Set V) = paryBentPosSet B f) :
    LinearMap.ker (genericEvalMap B (bentPosPreimage B f (f 0 + 2))) = B.orthogonal W ∧
      Module.finrank (ZMod 3) (genericEvalCode B (bentPosPreimage B f (f 0 + 2))) =
        Module.finrank (ZMod 3) W := by
  classical
  obtain ⟨_, hr1, _, _⟩ := odd_posSubspace_ge_and_types hB_symm hB_nd hn_odd hdual heven hW_eq
  have hSW : bentPosPreimage B f (f 0 + 2) ⊆ (W : Set V) := fun _ hx ↦ hW_eq.symm ▸ hx.1
  have hgt : Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) W - 1) <
      Fintype.card (nonzeroSubset (bentPosPreimage B f (f 0 + 2))) := by
    rw [ZMod.card]; exact (card_nonzero_bentPosPreimage_gt_pow_iff_odd hB_symm hB_nd hn_odd hdual
      heven W hW_eq (f 0 + 2)).mpr rfl
  exact ⟨ker_genericEvalMap_eq_orthogonal_of_subset hSW hr1 hB_symm.isRefl hgt,
    finrank_genericEvalCode_eq_of_subset hSW hr1 hB_symm.isRefl hB_nd hgt⟩

/-- **Odd-dimension codeword Hamming weights and weight distribution on $B_+(f)$** for all
$r \ge (n + 1) / 2$. -/
theorem posSubspaceCode_odd_weights_and_distribution {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (hW_nd : IsNonDegenerateSubspace B W)
    (hr : (Module.finrank (ZMod 3) V + 1) / 2 ≤ Module.finrank (ZMod 3) W) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    let S := bentPosPreimage B f (f 0 + 2); let C := genericEvalCode B S
    let w₁ := 2 * 3 ^ (r - 2); let w₂ := 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))
    let w₃ := 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))
    Fintype.card (nonzeroSubset S) = 3 ^ (r - 1) + 3 ^ ((n - 1) / 2) ∧
      LinearMap.ker (genericEvalMap B S) = B.orthogonal W ∧ Module.finrank (ZMod 3) C = r ∧
      (∀ u : V, (hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W) ∧
        (u ∉ B.orthogonal W →
          (u ∈ paryBentNegSet B (paryBentDual B f) → f u = f 0 →
            hammingNorm (genericEvalMap B S u) = w₁) ∧
          (((u ∈ paryBentNegSet B (paryBentDual B f) ∧ f u = f 0 + 2) ∨
              u ∈ paryBentPosSet B (paryBentDual B f)) →
            hammingNorm (genericEvalMap B S u) = w₂) ∧
          (u ∈ paryBentNegSet B (paryBentDual B f) → f u = f 0 + 1 →
            hammingNorm (genericEvalMap B S u) = w₃))) ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = w₁ then 3 ^ (2 * r - n - 1) - 1
        else if w = w₂ then 3 ^ r - 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - (n + 1) / 2)
        else if w = w₃ then 3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2) else 0) := by
  classical
  let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
  have hn_def : Module.finrank (ZMod 3) V = n := rfl
  have hr_def : Module.finrank (ZMod 3) W = r := rfl
  let j₀ := f 0; let S := bentPosPreimage B f (j₀ + 2); let C := genericEvalCode B S
  let w₁ := 2 * 3 ^ (r - 2); let w₂ := 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2))
  let w₃ := 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2))
  have hr_lt := finrank_lt_of_nonWeaklyRegular_odd hnwr hW_eq
  obtain ⟨_, _, hf_plus, hd_minus⟩ :=
    odd_posSubspace_ge_and_types hB_symm hB_nd hn_odd hdual heven hW_eq
  obtain ⟨_, _, _, _, hcard_S, hlen_S, _, _⟩ :=
    card_bentPosPreimage_odd hB_symm hB_nd hn_odd hdual heven W hW_eq
  obtain ⟨hker, hdim⟩ := ker_and_finrank_posOddCode hB_symm hB_nd hn_odd hdual heven W hW_eq
  have hr_n : (n + 1) / 2 ≤ r := hr; rw [hn_def, hr_def] at hr_lt hcard_S
  have ⟨m, hm_eq⟩ := hn_odd; rw [hn_def] at hm_eq
  have hS_sym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [← Set.mem_neg, neg_bentPosPreimage_eq_of_even (by decide) hdual.1 heven (j₀ + 2)]; exact hx
  have h3r1 : 3 ^ (r - 1) = 3 * 3 ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
  have h3m1 : 3 ^ ((n - 1) / 2) = 3 * 3 ^ ((n - 3) / 2) := by
    conv_lhs => rw [show (n - 1) / 2 = (n - 3) / 2 + 1 by omega, pow_succ']
  have hwt_pos_Neg_iff (u : V) :
      u ∈ paryBentNegSet B (paryBentDual B f) ↔ u ∉ paryBentPosSet B (paryBentDual B f) := by
    rw [mem_paryBentNegSet_iff, mem_paryBentPosSet_iff]
    cases paryBentSign B (paryBentDual B f) u <;> simp
  have hw_ord : 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ := odd_weights_lt n r
  have hwt_u (u : V) : (hammingNorm (genericEvalMap B S u) = 0 ↔ u ∈ B.orthogonal W) ∧
      (u ∉ B.orthogonal W →
        (u ∈ paryBentNegSet B (paryBentDual B f) → f u = j₀ →
          hammingNorm (genericEvalMap B S u) = w₁) ∧
        (((u ∈ paryBentNegSet B (paryBentDual B f) ∧ f u = j₀ + 2) ∨
            u ∈ paryBentPosSet B (paryBentDual B f)) →
          hammingNorm (genericEvalMap B S u) = w₂) ∧
        (u ∈ paryBentNegSet B (paryBentDual B f) → f u = j₀ + 1 →
          hammingNorm (genericEvalMap B S u) = w₃)) := by
    by_cases hu_ort : u ∈ B.orthogonal W
    · rw [LinearMap.mem_ker.mp (hker ▸ hu_ort), hammingNorm_zero]
      exact ⟨iff_of_true rfl hu_ort, fun h ↦ absurd hu_ort h⟩
    · have h3wt := three_mul_hammingNorm_genericEvalMap_eq B hS_sym u
      change (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
        2 * ((bentPosPreimage B f (f 0 + 2)).toFinset.card : ℤ) - 2 * charSumInt B S u at h3wt
      rw [hcard_S] at h3wt
      have hsum0 := sum_charSumInt_bentPosPreimage_eq hB_symm.isRefl hdual.1 heven W hW_eq u
      simp only [hu_ort, ↓reduceIte] at hsum0
      have hzeta := sum_charSumInt_mul_pRootOfUnityZMod_pos hB_symm hdual.1 heven u
      rw [bentPosCharSum_odd_eq hB_symm hB_nd hn_odd hdual heven u, hn_def] at hzeta
      have hneg_chi (hu_neg : u ∈ paryBentNegSet B (paryBentDual B f)) :
          charSumInt B (bentPosPreimage B f (f u)) u = 0 ∧
            charSumInt B (bentPosPreimage B f (f u + 1)) u = -((3 ^ ((n - 1) / 2) : ℕ) : ℤ) ∧
            charSumInt B (bentPosPreimage B f (f u + 2)) u = ((3 ^ ((n - 1) / 2) : ℕ) : ℤ) := by
        have hz := hzeta; simp only [(hwt_pos_Neg_iff u).mp hu_neg, ↓reduceIte] at hz
        obtain ⟨_, hc0, hc1, hc2⟩ := solve_odd_ternary_coeffs
          (fun k ↦ charSumInt B (bentPosPreimage B f k) u) 0 (3 ^ ((n - 1) / 2) : ℕ) (f u)
          (by simpa using hsum0) (by simpa using hz)
        exact ⟨hc0, by simpa using hc1, by simpa using hc2⟩
      have hpos_chi (hu_pos : u ∈ paryBentPosSet B (paryBentDual B f)) : charSumInt B S u = 0 := by
        have hz := hzeta; simp only [hu_pos, ↓reduceIte] at hz
        have hconst := eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero
          (fun k ↦ charSumInt B (bentPosPreimage B f k) u) hz
        have h1 := hconst 1; have h2 := hconst 2; have hj := hconst (j₀ + 2)
        change charSumInt B S u = _ at hj; omega
      have hbranches :
          (u ∈ paryBentNegSet B (paryBentDual B f) → f u = j₀ →
            hammingNorm (genericEvalMap B S u) = w₁) ∧
          (((u ∈ paryBentNegSet B (paryBentDual B f) ∧ f u = j₀ + 2) ∨
              u ∈ paryBentPosSet B (paryBentDual B f)) →
            hammingNorm (genericEvalMap B S u) = w₂) ∧
          (u ∈ paryBentNegSet B (paryBentDual B f) → f u = j₀ + 1 →
            hammingNorm (genericEvalMap B S u) = w₃) := by
        refine ⟨fun hun hfu ↦ ?_, fun hor ↦ ?_, fun hun hfu ↦ ?_⟩
        · have hχ := (hneg_chi hun).2.2; rw [hfu] at hχ
          rw [show charSumInt B S u = ((3 ^ ((n - 1) / 2) : ℕ) : ℤ) from hχ] at h3wt
          dsimp only [w₁]; omega
        · have hχ : charSumInt B S u = 0 := by
            rcases hor with ⟨hun, hfu⟩ | hup
            · have hc := (hneg_chi hun).1; rwa [hfu] at hc
            · exact hpos_chi hup
          rw [hχ] at h3wt; dsimp only [w₂]; omega
        · have hχ := (hneg_chi hun).2.1
          rw [show f u + 1 = j₀ + 2 by rw [hfu]; ring] at hχ
          rw [show charSumInt B S u = -((3 ^ ((n - 1) / 2) : ℕ) : ℤ) from hχ] at h3wt
          dsimp only [w₃]; omega
      have hpos_wt : 0 < hammingNorm (genericEvalMap B S u) := by
        by_cases hup : u ∈ paryBentPosSet B (paryBentDual B f)
        · rw [hbranches.2.1 (Or.inr hup)]; exact hw_ord.1.trans hw_ord.2.1
        · have hun := (hwt_pos_Neg_iff u).mpr hup
          rcases zmod3_trichotomy_odd (f u) j₀ with h0 | h1 | h2
          · rw [hbranches.1 hun h0]; exact hw_ord.1
          · rw [hbranches.2.2 hun h1]; exact hw_ord.1.trans (hw_ord.2.1.trans hw_ord.2.2)
          · rw [hbranches.2.1 (Or.inl ⟨hun, h2⟩)]; exact hw_ord.1.trans hw_ord.2.1
      exact ⟨iff_of_false hpos_wt.ne' hu_ort, fun _ ↦ hbranches⟩
  have hddual_eq (u : V) : paryBentDual B (paryBentDual B f) u = f u := by
    simpa [← heven u] using paryBentDual_involutive (by decide) hB_symm hB_nd hdual (-u)
  have hd_dualBent : IsPAryDualBent B (paryBentDual B f) :=
    ⟨hdual.2, (funext hddual_eq : paryBentDual B (paryBentDual B f) = f).symm ▸ hdual.1⟩
  obtain ⟨hdual_even, hdual_0⟩ := paryBentDual_neg_and_zero_of_even (by decide) hdual.1 rfl heven
  have hd_neg_card : (paryBentNegSet B (paryBentDual B f)).toFinset.card = 3 ^ r :=
    ((card_dual_posSet_or_negSet_of_nondegenerate (by decide) hB_symm hB_nd hdual heven).1
      W hW_eq hW_nd).2 (three_pow_mod_four_ne_one_of_odd hn_odd)
  have hd_preim_sum :
      ((bentNegPreimage B (paryBentDual B f) 0).toFinset.card : ℤ) +
        ((bentNegPreimage B (paryBentDual B f) 1).toFinset.card : ℤ) +
        ((bentNegPreimage B (paryBentDual B f) 2).toFinset.card : ℤ) =
        3 * ((3 ^ (r - 1) : ℕ) : ℤ) := by
    have hunion : (paryBentNegSet B (paryBentDual B f)).toFinset = Finset.univ.biUnion
        (fun k : ZMod 3 ↦ (bentNegPreimage B (paryBentDual B f) k).toFinset) := by
      ext u; simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_bentNegPreimage_iff]; exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
        (fun k : ZMod 3 ↦ (bentNegPreimage B (paryBentDual B f) k).toFinset) :=
      fun _ _ _ _ hij ↦ Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B _ hij)
    have hsumN : (bentNegPreimage B (paryBentDual B f) 0).toFinset.card +
        (bentNegPreimage B (paryBentDual B f) 1).toFinset.card +
        (bentNegPreimage B (paryBentDual B f) 2).toFinset.card = 3 * 3 ^ (r - 1) := by
      have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [← h3r, ← hd_neg_card, hunion, Finset.card_biUnion hdisj, sum_zmod3_odd]
    exact_mod_cast hsumN
  have hd_preim_zeta :
      (∑ k : ZMod 3, (((bentNegPreimage B (paryBentDual B f) k).toFinset.card : ℤ) : ℂ) *
          pRootOfUnityZMod 3 k) = ((-((3 ^ ((n - 1) / 2) : ℕ) : ℤ) : ℤ) : ℂ) *
        (pRootOfUnityZMod 3 (j₀ + 2) - pRootOfUnityZMod 3 (j₀ + 1)) := by
    have h1 := sum_charSumInt_mul_pRootOfUnityZMod_neg hB_symm hdual.2 hdual_even 0
    have hsym_d (k : ZMod 3) : ∀ x ∈ bentNegPreimage B (paryBentDual B f) k,
        -x ∈ bentNegPreimage B (paryBentDual B f) k := fun x hx ↦ by
      rw [← Set.mem_neg, neg_bentNegPreimage_eq_of_even (by decide) hdual.2 hdual_even k]; exact hx
    simp only [charSumInt_zero_eq_card_odd B (hsym_d _)] at h1
    rw [h1, bentNegCharSum_eq (by decide) hB_symm hB_nd hd_dualBent 0]
    have hs_true :
        paryBentSign B (fun α ↦ paryBentDual B (paryBentDual B f) α + B α 0) 0 = true := by
      rw [show (fun α ↦ paryBentDual B (paryBentDual B f) α + B α 0) = f from by
        ext α; simp [hddual_eq α]]; exact hf_plus.2
    simp only [three_pow_mod_four_ne_one_of_odd hn_odd, hs_true, ↓reduceIte, hdual_0]
    have hneg_id := neg_I_mul_rpow_three_half_of_odd hn_odd j₀
    rw [hn_def] at hneg_id ⊢; push_cast at hneg_id ⊢; linear_combination -hneg_id
  obtain ⟨_, hd0Z, hd1Z, hd2Z⟩ := solve_odd_ternary_coeffs
    (fun k ↦ ((bentNegPreimage B (paryBentDual B f) k).toFinset.card : ℤ)) (3 ^ (r - 1) : ℕ)
    (-((3 ^ ((n - 1) / 2) : ℕ) : ℤ)) j₀ hd_preim_sum hd_preim_zeta
  have hpow_le_rm : 3 ^ ((n - 1) / 2) ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd_card_0 : (bentNegPreimage B (paryBentDual B f) j₀).toFinset.card = 3 ^ (r - 1) := by omega
  have hd_card_1 : (bentNegPreimage B (paryBentDual B f) (j₀ + 1)).toFinset.card =
      3 ^ (r - 1) + 3 ^ ((n - 1) / 2) := by omega
  have hd_card_2 : (bentNegPreimage B (paryBentDual B f) (j₀ + 2)).toFinset.card =
      3 ^ (r - 1) - 3 ^ ((n - 1) / 2) := by omega
  obtain ⟨_, _, _, hcos_neg, _, hconst_neg⟩ :=
    (dual_posSet_negSet_coset_decomp (by decide) hB_symm hB_nd hdual heven).1 W hW_eq hW_nd
  have h0_I0_neg : (0 : V) ∈ paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
    ⟨hf_plus.2, hd_minus.2⟩
  have hort_sub (v : V) (hv : v ∈ B.orthogonal W) :
      v ∈ paryBentNegSet B (paryBentDual B f) ∧ f v = j₀ := by
    refine ⟨hcos_neg ▸ Set.mem_biUnion h0_I0_neg ⟨v, hv, (zero_add v).symm⟩, ?_⟩
    simpa using hconst_neg (three_pow_mod_four_ne_one_of_odd hn_odd) 0 h0_I0_neg v hv
  have hort_card : (B.orthogonal W : Set V).toFinset.card = 3 ^ (n - r) := by
    rw [Set.toFinset_card]; change Fintype.card (B.orthogonal W) = 3 ^ (n - r)
    rw [card_eq_pow_finrank (p := 3), LinearMap.BilinForm.finrank_orthogonal hB_nd W, hn_def,
      hr_def]
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 3 ^ (n - r) := by
    rw [hker, card_eq_pow_finrank (p := 3), LinearMap.BilinForm.finrank_orthogonal hB_nd W,
      hn_def, hr_def]
  obtain ⟨h1_ne, h2_ne, _⟩ := zmod3_shifts_ne_odd j₀
  let U₀ := (B.orthogonal W : Set V).toFinset
  let U₁ := (bentNegPreimage B (paryBentDual B f) j₀).toFinset \ U₀
  let U₂ := (bentNegPreimage B (paryBentDual B f) (j₀ + 2)).toFinset ∪
    (paryBentPosSet B (paryBentDual B f)).toFinset
  let U₃ := (bentNegPreimage B (paryBentDual B f) (j₀ + 1)).toFinset
  have hcov (u : V) : u ∈ U₀ ∨ u ∈ U₁ ∨ u ∈ U₂ ∨ u ∈ U₃ := by
    by_cases ho : u ∈ B.orthogonal W
    · exact Or.inl (Set.mem_toFinset.mpr ho)
    · by_cases hup : u ∈ paryBentPosSet B (paryBentDual B f)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ (Set.mem_toFinset.mpr hup))))
      · have hun := (hwt_pos_Neg_iff u).mpr hup
        rcases zmod3_trichotomy_odd (f u) j₀ with h0 | h1 | h2
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Set.mem_toFinset.mpr ⟨hun, (hddual_eq u).trans h0⟩, by simpa [U₀] using ho⟩))
        · exact Or.inr (Or.inr (Or.inr (Set.mem_toFinset.mpr ⟨hun, (hddual_eq u).trans h1⟩)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
            (Set.mem_toFinset.mpr ⟨hun, (hddual_eq u).trans h2⟩))))
  have hU₁_card : U₁.card = 3 ^ (r - 1) - 3 ^ (n - r) := by
    have hsub : U₀ ⊆ (bentNegPreimage B (paryBentDual B f) j₀).toFinset := fun v hv ↦ by
      rw [Set.mem_toFinset] at hv ⊢; rw [mem_bentNegPreimage_iff, hddual_eq v]; exact hort_sub v hv
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hd_card_0, hort_card]
  have hd_pos_card : (paryBentPosSet B (paryBentDual B f)).toFinset.card = 3 ^ n - 3 ^ r := by
    have hu_pn : (paryBentPosSet B (paryBentDual B f)).toFinset ∪
        (paryBentNegSet B (paryBentDual B f)).toFinset = Finset.univ := by
      ext u; simp [Set.mem_toFinset]
    have htot := Finset.card_union_of_disjoint
      (Set.disjoint_toFinset.mpr (disjoint_paryBentPosSet_negSet B (paryBentDual B f)))
    rw [hu_pn, Finset.card_univ, card_eq_pow_finrank (p := 3), hn_def, hd_neg_card] at htot; omega
  have hU₂_card : U₂.card = (3 ^ (r - 1) - 3 ^ ((n - 1) / 2)) + (3 ^ n - 3 ^ r) := by
    have hdisj2 : Disjoint (bentNegPreimage B (paryBentDual B f) (j₀ + 2)).toFinset
        (paryBentPosSet B (paryBentDual B f)).toFinset :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Set.disjoint_left.mp
        (disjoint_paryBentPosSet_negSet B _) (Set.mem_toFinset.mp hu2) (Set.mem_toFinset.mp hu1).1
    rw [Finset.card_union_of_disjoint hdisj2, hd_card_2, hd_pos_card]
  have hw_dist (w : ℕ) : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
      if w = 0 then 1 else if w = w₁ then 3 ^ (2 * r - n - 1) - 1
      else if w = w₂ then 3 ^ r - 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - (n + 1) / 2)
      else if w = w₃ then 3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2) else 0 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w, hker_card,
      card_fiber_four_classes_odd (fun u ↦ hammingNorm (genericEvalMap B S u)) U₀ U₁ U₂ U₃ hw_ord
        hcov (fun u hu ↦ (hwt_u u).1.mpr (Set.mem_toFinset.mp hu))
        (fun u hu ↦ by
          obtain ⟨hmem, hno⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨hun, hfu⟩ := Set.mem_toFinset.mp hmem
          exact ((hwt_u u).2 (by simpa [U₀] using hno)).1 hun ((hddual_eq u).symm.trans hfu))
        (fun u hu ↦ by
          rcases Finset.mem_union.mp hu with hm2 | hup
          · obtain ⟨hun, hfu⟩ := Set.mem_toFinset.mp hm2
            have hfu' := (hddual_eq u).symm.trans hfu
            exact ((hwt_u u).2 (fun ho ↦ h2_ne (hfu'.symm.trans (hort_sub u ho).2))).2.1
              (Or.inl ⟨hun, hfu'⟩)
          · have hup' := Set.mem_toFinset.mp hup
            exact ((hwt_u u).2 (fun ho ↦ ((hwt_pos_Neg_iff u).mp (hort_sub u ho).1) hup')).2.1
              (Or.inr hup'))
        (fun u hu ↦ by
          obtain ⟨hun, hfu⟩ := Set.mem_toFinset.mp hu
          have hfu' := (hddual_eq u).symm.trans hfu
          exact ((hwt_u u).2 (fun ho ↦ h1_ne (hfu'.symm.trans (hort_sub u ho).2))).2.2 hun hfu') w,
      hort_card, hU₁_card, hU₂_card, show U₃.card = _ from hd_card_1]
    have hknr_pos : 0 < 3 ^ (n - r) := Nat.pow_pos (by decide)
    have hm1 : 3 ^ (r - 1) - 3 ^ (n - r) = (3 ^ (2 * r - n - 1) - 1) * 3 ^ (n - r) := by
      rw [Nat.sub_mul, one_mul, pow_three_mul_eq_odd (c := r - 1) (by omega)]
    have hm2 : (3 ^ (r - 1) - 3 ^ ((n - 1) / 2)) + (3 ^ n - 3 ^ r) =
        (3 ^ r - 2 * 3 ^ (2 * r - n - 1) - 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_assoc, pow_three_mul_eq_odd (c := n) (by omega),
        pow_three_mul_eq_odd (c := r - 1) (by omega),
        pow_three_mul_eq_odd (c := (n - 1) / 2) (by omega)]
      have : 3 ^ r = 3 * 3 ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have : 3 ^ r ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hr_lt.le
      omega
    have hm3 : 3 ^ (r - 1) + 3 ^ ((n - 1) / 2) =
        (3 ^ (2 * r - n - 1) + 3 ^ (r - (n + 1) / 2)) * 3 ^ (n - r) := by
      rw [Nat.add_mul, pow_three_mul_eq_odd (c := r - 1) (by omega),
        pow_three_mul_eq_odd (c := (n - 1) / 2) (by omega)]
    split_ifs
    · exact Nat.div_self hknr_pos
    · rw [hm1, Nat.mul_div_cancel _ hknr_pos]
    · rw [hm2, Nat.mul_div_cancel _ hknr_pos]
    · rw [hm3, Nat.mul_div_cancel _ hknr_pos]
    · exact Nat.zero_div _
  exact ⟨hlen_S, hker, hdim, hwt_u, hw_dist⟩

/-- **Odd-dimension three-weight ternary code on $B_+(f)$** in the sharp range
$r \ge (n + 3) / 2$. -/
theorem posSubspaceCode_odd_threeWeight {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (hW_nd : IsNonDegenerateSubspace B W)
    (hr : (Module.finrank (ZMod 3) V + 3) / 2 ≤ Module.finrank (ZMod 3) W) :
    let r := Module.finrank (ZMod 3) W; let C := genericEvalCode B (bentPosPreimage B f (f 0 + 2))
    IsTWeightCode C 3 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset (bentPosPreimage B f (f 0 + 2)) → ZMod 3)) =
        2 * 3 ^ (r - 2) := by
  let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
  have hn_def : Module.finrank (ZMod 3) V = n := rfl
  have hr_def : Module.finrank (ZMod 3) W = r := rfl
  have hr_lt := finrank_lt_of_nonWeaklyRegular_odd hnwr hW_eq; have hr_n : (n + 3) / 2 ≤ r := hr
  have ⟨m, hm_eq⟩ := hn_odd; rw [hn_def] at hm_eq; rw [hn_def, hr_def] at hr_lt
  obtain ⟨_, _, _, _, hw_dist⟩ := posSubspaceCode_odd_weights_and_distribution
    hB_symm hB_nd hn_odd hnwr hdual heven W hW_eq hW_nd (by omega)
  rw [hn_def, hr_def] at hw_dist; have hw_ord := odd_weights_lt n r
  dsimp only; rw [hr_def]
  refine isTWeightCode_three_and_minDist_of_weightDistribution _
    hw_ord.1 hw_ord.2.1 hw_ord.2.2 ?_ ?_ ?_
    (fun w hw0 h1 h2 h3 ↦ by rw [hw_dist w]; simp [hw0, h1, h2, h3])
  · rw [hw_dist]; simp only [hw_ord.1.ne', ↓reduceIte]
    have : 3 ^ 1 ≤ 3 ^ (2 * r - n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [hw_dist]; simp only [show 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) ≠ 0 by omega,
      hw_ord.2.1.ne', ↓reduceIte]
    have : 3 ^ (2 * r - n - 1) ≤ 3 ^ (r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 3 ^ (r - (n + 1) / 2) ≤ 3 ^ (r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 3 ^ (r - 2) * 3 ^ 2 = 3 ^ r := pow_three_mul_eq_odd (by omega)
    have : 1 ≤ 3 ^ (r - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  · rw [hw_dist]; simp only [show 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) ≠ 0 by omega,
      show 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) ≠ 2 * 3 ^ (r - 2) by omega,
      hw_ord.2.2.ne', ↓reduceIte]
    have : 1 ≤ 3 ^ (2 * r - n - 1) := Nat.one_le_pow _ _ (by decide)
    have : 1 ≤ 3 ^ (r - (n + 1) / 2) := Nat.one_le_pow _ _ (by decide)
    omega

/-- **Boundary two-weight specialization on $B_+(f)$ for odd $n$**: when $r = (n + 1) / 2$,
$E_{2 \cdot 3^{r-2}} = 0$ and $\mathcal{C}_{C_{f(0)+2}(f)}$ is a two-weight code with minimum
distance $2 (3^{r-2} + 3^{(n-3)/2})$. -/
theorem posSubspaceCode_odd_boundary_twoWeight {B : LinearMap.BilinForm (ZMod 3) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (hn_odd : Odd (Module.finrank (ZMod 3) V))
    {f : V → ZMod 3} (hnwr : IsNonWeaklyRegularBent B f) (hdual : IsPAryDualBent B f)
    (heven : ∀ x : V, f x = f (-x)) (W : Submodule (ZMod 3) V)
    (hW_eq : (W : Set V) = paryBentPosSet B f) (hW_nd : IsNonDegenerateSubspace B W)
    (hr : Module.finrank (ZMod 3) W = (Module.finrank (ZMod 3) V + 1) / 2) :
    let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
    let S := bentPosPreimage B f (f 0 + 2); let C := genericEvalCode B S
    Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) (2 * 3 ^ (r - 2)) = 0 ∧
      IsTWeightCode C 2 ∧ Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) =
        2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) := by
  let n := Module.finrank (ZMod 3) V; let r := Module.finrank (ZMod 3) W
  let S := bentPosPreimage B f (f 0 + 2); let C := genericEvalCode B S
  have hn_def : Module.finrank (ZMod 3) V = n := rfl
  have hr_def : Module.finrank (ZMod 3) W = r := rfl
  have hr_lt := finrank_lt_of_nonWeaklyRegular_odd hnwr hW_eq; have hr_n : r = (n + 1) / 2 := hr
  have ⟨m, hm_eq⟩ := hn_odd; rw [hn_def] at hm_eq; rw [hn_def, hr_def] at hr_lt
  obtain ⟨_, _, _, _, hw_dist⟩ := posSubspaceCode_odd_weights_and_distribution
    hB_symm hB_nd hn_odd hnwr hdual heven W hW_eq hW_nd hr.ge
  rw [hn_def, hr_def] at hw_dist; have hw_ord := odd_weights_lt n r
  have he1_zero : Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3))
      (2 * 3 ^ (r - 2)) = 0 := by
    rw [hw_dist]; simp only [hw_ord.1.ne', ↓reduceIte, show 2 * r - n - 1 = 0 by omega, pow_zero]
    rfl
  dsimp only; rw [hn_def, hr_def]
  refine ⟨he1_zero, isTWeightCode_two_and_minDist_of_weightDistribution C
    (hw_ord.1.trans hw_ord.2.1) hw_ord.2.2 ?_ ?_ (fun w hw0 h2 h3 ↦ ?_)⟩
  · rw [hw_dist]; simp only [show 2 * (3 ^ (r - 2) + 3 ^ ((n - 3) / 2)) ≠ 0 by omega,
      hw_ord.2.1.ne', ↓reduceIte, show 2 * r - n - 1 = 0 by omega,
      show r - (n + 1) / 2 = 0 by omega, pow_zero]
    have : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [hw_dist]; simp only [show 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) ≠ 0 by omega,
      show 2 * (3 ^ (r - 2) + 2 * 3 ^ ((n - 3) / 2)) ≠ 2 * 3 ^ (r - 2) by omega,
      hw_ord.2.2.ne', ↓reduceIte]
    have : 1 ≤ 3 ^ (2 * r - n - 1) := Nat.one_le_pow _ _ (by decide)
    have : 1 ≤ 3 ^ (r - (n + 1) / 2) := Nat.one_le_pow _ _ (by decide)
    omega
  · by_cases h1 : w = 2 * 3 ^ (r - 2)
    · subst h1; exact he1_zero
    · rw [hw_dist w]; simp [hw0, h1, h2, h3]

end OddPosSubspaceCodes

end Papers.arxiv_2201_07113
