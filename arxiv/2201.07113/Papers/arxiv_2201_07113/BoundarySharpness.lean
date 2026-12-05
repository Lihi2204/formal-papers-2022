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

public import Papers.arxiv_2201_07113.GMMFBent
public import Papers.arxiv_2201_07113.PosSubspaceEven
public import Papers.arxiv_2201_07113.PosSubspaceOdd
public import Papers.arxiv_2201_07113.NegSubspaceOdd

/-!
# Source Discrepancy Counterexamples and Boundary Sharpness

Genuine-carrier counterexamples and boundary sharpness witnesses for the five discrepancies
in Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
(`arXiv:2201.07113v1`):

1. **Non-even linear-shift sign flip** (`nonEvenGMMFFibers`, `nonEvenGMMFFun`,
   `exists_bent_mem_posSet_not_add_bilin_typePlus`).
2. **Unit-indexed vs. integer-indexed $t$-weight count** (`card_units_weightDistribution_lt_three`,
   `exists_ternary_isTWeightCode_three`).
3. **Even-dimension $E_{w_1}$ multiplicity mismatch** at $(n, r) = (6, 5)$
   (`exists_posEvenCode_table1_printed_multiplicity_ne`).
4. **Odd-dimension boundary $r = (n + 1) / 2$** at $(n, r) = (3, 2)$
   (`exists_posOddCode_boundary_not_threeWeight`, `exists_negOddCode_boundary_not_threeWeight`).
5. **Lagrange interpolation polynomial coefficients** (`ex13Fibers`, `ex13Fun`,
   `ex13DualPrintedPoly`, `ex13_dual_printed_poly_ne`, `ex7ErrFibers`, `ex7ErrFun`,
   `ex7PrintedPoly`, `ex7DualPrintedPoly`, `ex7_printed_poly_ne`).

## Source correspondence

- Remark `\ref{type}` (`main.tex:269-271`): `exists_bent_mem_posSet_not_add_bilin_typePlus`.
- Section 2.5 (`main.tex:561`): `card_units_weightDistribution_lt_three`,
  `exists_ternary_isTWeightCode_three`.
- Theorem `\ref{even}` and Table `\ref{tabloo1}` (`main.tex:674, 691`):
  `exists_posEvenCode_table1_printed_multiplicity_ne`.
- Theorem `\ref{odd}` (`main.tex:753`) and Condition `\ref{odd-}` (`main.tex:997, 1012`):
  `exists_posOddCode_boundary_not_threeWeight`, `exists_negOddCode_boundary_not_threeWeight`.
- Example `\ref{ex13}` (`main.tex:840-843`) and Example `\ref{ex6}` (`main.tex:1076-1077`):
  `ex13_dual_printed_poly_ne`, `ex7_printed_poly_ne`.

## Formalization notes

Verifies the five source discrepancies: (1) `+ \alpha \cdot x` vs. `- \alpha \cdot x` in Remark
`\ref{type}` for non-even bent functions; (2) $\mathbb{F}_p^\star$ indexing in Section 2.5;
(3) $3^{2r-n-1} + 3^{r - n/2 - 1}$ vs. $3^{2r-n-1} - 3^{r - n/2 - 1} + 3^{r - n/2} - 1$ in Table
`\ref{tabloo1}`; (4) two-weight collapse $E_{2 \cdot 3^{r-2}} = 0$ at $r = (n + 1) / 2$ in Theorem
`\ref{odd}` and Condition `\ref{odd-}`; (5) printed $+2 x_2^2 x_4 x_5$ vs. $+x_2^2 x_4 x_5$ in
Example `\ref{ex13}` $F^*$ and omitted $+2$ / printed $+2 x_6^2 + 2$ in Example `\ref{ex6}`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction TauCeti InformationTheory
open scoped BigOperators

/-! ### Shared Bilinear-Form and Quadratic-Bent Helpers -/

/-- Canonical product dot-product bilinear form on
$(\mathbb{F}_3^m) \times (\mathbb{F}_3^s) \times (\mathbb{F}_3^s)$. -/
abbrev gmmfBilin (m s : ℕ) :
    LinearMap.BilinForm (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) :=
  LinearMap.BilinForm.prod (dotProductBilin (ZMod 3) (ZMod 3))
    (LinearMap.BilinForm.prod (dotProductBilin (ZMod 3) (ZMod 3))
      (dotProductBilin (ZMod 3) (ZMod 3)))

private lemma gmmfBilin_symm_and_nondegenerate (m s : ℕ) :
    (gmmfBilin m s).IsSymm ∧ (gmmfBilin m s).Nondegenerate := by
  have hs₁ : LinearMap.BilinForm.IsSymm
      (dotProductBilin (ZMod 3) (ZMod 3) :
        LinearMap.BilinForm (ZMod 3) (Fin m → ZMod 3)) := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hs₂ : LinearMap.BilinForm.IsSymm
      (dotProductBilin (ZMod 3) (ZMod 3) :
        LinearMap.BilinForm (ZMod 3) (Fin s → ZMod 3)) := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hnd₁ := nondegenerate_dotProductBilin 3 (Fin m)
  have hnd₂ := nondegenerate_dotProductBilin 3 (Fin s)
  exact ⟨LinearMap.BilinForm.isSymm_prod_iff.mpr
      ⟨hs₁, LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨hs₂, hs₂⟩⟩,
    LinearMap.BilinForm.nondegenerate_prod_iff.mpr
      ⟨hnd₁, LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨hnd₂, hnd₂⟩⟩⟩

private lemma finrank_gmmfSpace (m s : ℕ) :
    Module.finrank (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) = m + 2 * s := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin]; omega

private lemma zmod3_neg_four_mul_inv {a : ZMod 3} (ha : a ≠ 0) : -(4 * a)⁻¹ = 2 * a := by
  have h1 : (4 * (1 : ZMod 3))⁻¹ = 1 := by rw [show (4 : ZMod 3) * 1 = 1 by decide, inv_one]
  have h2 : (4 * (2 : ZMod 3))⁻¹ = 2 := by
    rw [show (4 : ZMod 3) * 2 = 2 by decide]; exact inv_eq_of_mul_eq_one_left (by decide)
  fin_cases a
  · exact absurd rfl ha
  · change -(4 * (1 : ZMod 3))⁻¹ = 2 * 1; rw [h1]; decide
  · change -(4 * (2 : ZMod 3))⁻¹ = 2 * 2; rw [h2]; decide

private lemma quadForm_sign_and_dual_three {n : ℕ} {d : Fin n → ZMod 3} (hd : ∀ i, d i ≠ 0) :
    let B₁ : LinearMap.BilinForm (ZMod 3) (Fin n → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
    IsWeaklyRegularBent B₁ (quadForm d) ∧
      (∀ α : Fin n → ZMod 3,
        paryBentSign B₁ (quadForm d) α =
          (decide ((∏ i : Fin n, legendreSym 3 (d i).val) = 1) == decide (Even (n / 2)))) ∧
      (∀ α : Fin n → ZMod 3,
        paryBentDual B₁ (quadForm d) α = ∑ i : Fin n, 2 * d i * α i ^ 2) := by
  let B₁ : LinearMap.BilinForm (ZMod 3) (Fin n → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  refine ⟨isWeaklyRegularBent_quadForm (by decide) hd, fun α ↦ ?_, fun α ↦ ?_⟩
  · have hfin : Module.finrank (ZMod 3) (Fin n → ZMod 3) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    let s_prod : ℤ := ∏ i : Fin n, legendreSym 3 (d i).val
    let bProd : Bool := decide (s_prod = 1); let bFlip : Bool := decide (Even (n / 2))
    have hs_pm : s_prod = 1 ∨ s_prod = -1 := by
      have heach (i : Fin n) : legendreSym 3 (d i).val = 1 ∨ legendreSym 3 (d i).val = -1 :=
        legendreSym.eq_one_or_neg_one 3
          (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hd i)
      suffices ∀ s : Finset (Fin n),
          (∏ i ∈ s, legendreSym 3 (d i).val) = 1 ∨ (∏ i ∈ s, legendreSym 3 (d i).val) = -1 from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => exact Or.inl rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases heach a with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hcomb : (s_prod : ℂ) * (-1 : ℂ) ^ (((3 - 1) / 2) * (n / 2)) =
        if (bProd == bFlip) then 1 else -1 := by
      rw [show (3 - 1) / 2 * (n / 2) = n / 2 by omega]
      have hbF : (-1 : ℂ) ^ (n / 2) = if bFlip then 1 else -1 := by
        dsimp only [bFlip]; by_cases hev : Even (n / 2) <;>
          [simp [hev, hev.neg_one_pow]; simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]]
      have hbP : (s_prod : ℂ) = if bProd then 1 else -1 := by
        dsimp only [bProd]; rcases hs_pm with h1 | hneg <;> [simp [h1]; simp [hneg]]
      rw [hbP, hbF]; cases bProd <;> cases bFlip <;> norm_num
    have hw := paryWalshTransform_quadForm (p := 3) (by decide) hd α
    have hksw : paryWalshTransform B₁ (quadForm d) α =
        (if (bProd == bFlip) then 1 else -1) *
          kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin n → ZMod 3)) *
          Complex.ofReal ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (Fin n → ZMod 3) : ℝ) / 2)) *
          pRootOfUnityZMod 3 (∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2) := by
      rw [hw, hfin]; change (s_prod : ℂ) * (-1 : ℂ) ^ (((3 - 1) / 2) * (n / 2)) *
          kswBaseFactor 3 n * Complex.ofReal (((3 : ℕ) : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod 3 (∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2) = _
      rw [hcomb]; norm_num
    exact (eq_paryBentSign_and_paryBentDual_of_eq (p := 3) (by decide) hksw).1
  · rw [paryBentDual_quadForm (by decide) hd α]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zmod3_neg_four_mul_inv (hd i)]

/-! ### 1. Non-Even Ternary Bent Counterexample for Linear-Shift Sign Sets -/

/-- Asymmetric quadratic fiber family on `(Fin 1 → ZMod 3)` mapping `z` with `z 0 = 1` to
$2 x_0^2$ and `z` with `z 0 ≠ 1` to $x_0^2$. -/
def nonEvenGMMFFibers (z : Fin 1 → ZMod 3) : (Fin 1 → ZMod 3) → ZMod 3 :=
  if z 0 = 1 then quadForm ![2] else quadForm ![1]

lemma nonEvenGMMFFibers_def (z : Fin 1 → ZMod 3) :
    nonEvenGMMFFibers z = if z 0 = 1 then quadForm ![2] else quadForm ![1] := rfl

/-- Concrete non-even ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z_0 y_0$ on
$(\mathbb{F}_3)^1 \times (\mathbb{F}_3)^1 \times (\mathbb{F}_3)^1$. -/
def nonEvenGMMFFun : ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) nonEvenGMMFFibers

lemma nonEvenGMMFFun_def :
    nonEvenGMMFFun = pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) nonEvenGMMFFibers := rfl

/-- **Counterexample to the unnegated linear-shift sign-set biconditional for non-even bent
functions**: for `F = nonEvenGMMFFun` and $\alpha = (0, (2), 0)$, $\alpha \in B_+(F)$ yet
$x \mapsto F(x) + B(\alpha, x)$ has type $(-)$ and not $(+)$. -/
theorem exists_bent_mem_posSet_not_add_bilin_typePlus :
    let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 1 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
    let B := B₁.prod (B₁.prod B₁)
    let α : (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) := (![0], ![2], ![0])
    IsPAryBent B nonEvenGMMFFun ∧
      IsNonWeaklyRegularBent B nonEvenGMMFFun ∧
      (∃ v, nonEvenGMMFFun v ≠ nonEvenGMMFFun (-v)) ∧
      α ∈ paryBentPosSet B nonEvenGMMFFun ∧
      IsBentTypeMinus B (fun x ↦ nonEvenGMMFFun x + B α x) ∧
      ¬ IsBentTypePlus B (fun x ↦ nonEvenGMMFFun x + B α x) := by
  let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 1 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  let B := B₁.prod (B₁.prod B₁)
  let α : (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) := (![0], ![2], ![0])
  obtain ⟨hwr1, hsign1, _⟩ := quadForm_sign_and_dual_three (d := ![1]) (by decide)
  obtain ⟨hwr2, hsign2, _⟩ := quadForm_sign_and_dual_three (d := ![2]) (by decide)
  have hs1 : paryBentSign B₁ (quadForm ![1]) ![0] = true := by rw [hsign1 ![0]]; decide
  have hs2 : paryBentSign B₁ (quadForm ![2]) ![0] = false := by rw [hsign2 ![0]]; decide
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 1)
  have hf_bent (z : Fin 1 → ZMod 3) : IsPAryBent B₁ (nonEvenGMMFFibers z) := by
    rw [nonEvenGMMFFibers_def]; split_ifs <;> [exact hwr2.1; exact hwr1.1]
  obtain ⟨hbent, hsign, _⟩ := pelenGMMF_bent_and_dual (p := 3) (by decide) hB₁_symm hB₁_nd hf_bent
  have hα_pos : α ∈ paryBentPosSet B nonEvenGMMFFun := by
    rw [mem_paryBentPosSet_iff, nonEvenGMMFFun_def, hsign ![0] ![2] ![0], nonEvenGMMFFibers_def]
    simp only [Matrix.cons_val_zero, show (2 : ZMod 3) = 1 ↔ False by decide, ↓reduceIte]; exact hs1
  have hneg_eq : (-α).2.1 0 = 1 := by decide
  have hnα_neg : -α ∈ paryBentNegSet B nonEvenGMMFFun := by
    rw [mem_paryBentNegSet_iff, nonEvenGMMFFun_def, hsign (-α).1 (-α).2.1 (-α).2.2,
      nonEvenGMMFFibers_def, ite_eq_left_iff.mpr (fun h ↦ absurd hneg_eq h)]
    have h0 : (-α).1 = ![0] := by ext i; fin_cases i; decide
    rw [h0, hs2]
  have hnwr : IsNonWeaklyRegularBent B nonEvenGMMFFun :=
    isNonWeaklyRegularBent_iff_nonempty_pos_neg.mpr ⟨hbent, ⟨α, hα_pos⟩, ⟨-α, hnα_neg⟩⟩
  have hnot_even : ∃ v, nonEvenGMMFFun v ≠ nonEvenGMMFFun (-v) := by
    refine ⟨(![1], ![0], ![1]), ?_⟩
    change pelenGMMF B₁ nonEvenGMMFFibers (![1], ![0], ![1]) ≠
      pelenGMMF B₁ nonEvenGMMFFibers (-![1], -![0], -![1])
    rw [pelenGMMF_def, pelenGMMF_def, nonEvenGMMFFibers_def, nonEvenGMMFFibers_def]
    have hpos : (![1] : Fin 1 → ZMod 3) 0 = 1 := rfl
    have hneg : (-![1] : Fin 1 → ZMod 3) 0 ≠ 1 := by decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), ite_eq_right_iff.mpr (fun h ↦ absurd h hneg),
      quadForm_def, quadForm_def]
    dsimp only [B₁]; simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_one]; decide
  have hminus : IsBentTypeMinus B (fun x ↦ nonEvenGMMFFun x + B α x) := by
    have hsub := (mem_negSet_iff_sub_bilin_typeMinus (p := 3) (by decide) hbent (-α)).mp hnα_neg
    have hfun : (fun x ↦ pelenGMMF B₁ nonEvenGMMFFibers x - B (-α) x) =
        (fun x ↦ nonEvenGMMFFun x + B α x) := by
      ext x; rw [← nonEvenGMMFFun_def, B.neg_left, sub_neg_eq_add]
    exact hfun ▸ hsub
  exact ⟨hbent, hnwr, hnot_even, hα_pos, hminus,
    fun hplus ↦ Bool.noConfusion (hminus.2.symm.trans hplus.2)⟩

/-! ### 2. Unit-Indexed vs. Integer-Indexed Weight Counts over $\mathbb{F}_3$ -/

/-- Indexing nonzero weight counts over units `a : (ZMod 3)ˣ` yields at most $2$ weights. -/
theorem card_units_weightDistribution_lt_three {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 3) ι) :
    ({a : (ZMod 3)ˣ | Set.weightDistribution (C : Set (ι → ZMod 3)) a.val.val ≠ 0}).ncard ≤ 2 ∧
      ({a : (ZMod 3)ˣ |
        Set.weightDistribution (C : Set (ι → ZMod 3)) a.val.val ≠ 0}).ncard ≠ 3 := by
  have hle :
      ({a : (ZMod 3)ˣ | Set.weightDistribution (C : Set (ι → ZMod 3)) a.val.val ≠ 0}).ncard ≤
        (Set.univ : Set (ZMod 3)ˣ).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have huniv : (Set.univ : Set (ZMod 3)ˣ).ncard = 2 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  rw [huniv] at hle; exact ⟨hle, by omega⟩

/-! ### 3. Even-Dimension $E_{w_1}$ Multiplicity Mismatch at $(n, r) = (6, 5)$ -/

/-- **Table multiplicity counterexample in even dimension**: at $(n, r) = (6, 5)$ with $F(0) = 0$,
$\mathcal{C}_{C_0(F)}$ is a $3$-weight code with $E_{54} = 32$, whereas
$3^{2r-n-1} + 3^{r-n/2-1} = 30 \ne 32$. -/
theorem exists_posEvenCode_table1_printed_multiplicity_ne :
    let V := (Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)
    let B : LinearMap.BilinForm (ZMod 3) V := gmmfBilin 4 1
    ∃ (F : V → ZMod 3) (W : Submodule (ZMod 3) V),
      let n := Module.finrank (ZMod 3) V
      let r := Module.finrank (ZMod 3) W
      let S := bentPosPreimage B F 0
      let C := genericEvalCode B S
      n = 6 ∧ r = 5 ∧ IsNonWeaklyRegularBent B F ∧ IsPAryDualBent B F ∧
        (∀ v, F v = F (-v)) ∧ F 0 = 0 ∧ (W : Set V) = paryBentPosSet B F ∧
        IsNonDegenerateSubspace B W ∧ IsTWeightCode C 3 ∧
        Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 54 = 32 ∧
        3 ^ (2 * r - n - 1) + 3 ^ (r - n / 2 - 1) = 30 ∧
        Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) (2 * 3 ^ (r - 2)) ≠
          3 ^ (2 * r - n - 1) + 3 ^ (r - n / 2 - 1) := by
  obtain ⟨hB_symm, hB_nd⟩ := gmmfBilin_symm_and_nondegenerate 4 1
  have hn : Module.finrank (ZMod 3)
      ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) = 6 := finrank_gmmfSpace 4 1
  obtain ⟨fFam, W, hnwr, hdual, heven, hF0, hW_eq, hW_nd, hr⟩ :=
    exists_even_pelenGMMF_posSet_subspace (p := 3) (by decide) (m := 4) (s := 1) (s₁ := 0)
      (by omega) (by omega) 0
  let F := pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) fFam
  have hr5 : Module.finrank (ZMod 3) W = 5 := hr
  have hn_even : Even (Module.finrank (ZMod 3)
      ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hn]; decide
  obtain ⟨_, _, _, _, hw_dist, htwt, _⟩ :=
    posSubspaceCode_even_threeWeight hB_symm hB_nd hn_even hnwr hdual heven W hW_eq hW_nd
      (by omega)
  rw [hF0] at hw_dist htwt
  have hw54 :
      Set.weightDistribution
        (genericEvalCode (gmmfBilin 4 1) (bentPosPreimage (gmmfBilin 4 1) F 0) :
          Set (nonzeroSubset (bentPosPreimage (gmmfBilin 4 1) F 0) → ZMod 3)) 54 = 32 := by
    have h := hw_dist 54; rw [hn, hr5] at h; norm_num at h; exact h
  have h30 : 3 ^ (2 * Module.finrank (ZMod 3) W -
      Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) - 1) +
      3 ^ (Module.finrank (ZMod 3) W -
        Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) / 2 - 1) =
      30 := by rw [hn, hr5]; norm_num
  have hne :
      Set.weightDistribution
        (genericEvalCode (gmmfBilin 4 1) (bentPosPreimage (gmmfBilin 4 1) F 0) :
          Set (nonzeroSubset (bentPosPreimage (gmmfBilin 4 1) F 0) → ZMod 3))
        (2 * 3 ^ (Module.finrank (ZMod 3) W - 2)) ≠
        3 ^ (2 * Module.finrank (ZMod 3) W -
          Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) - 1) +
        3 ^ (Module.finrank (ZMod 3) W -
          Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) / 2 -
            1) := by
    rw [h30, show 2 * 3 ^ (Module.finrank (ZMod 3) W - 2) = 54 by rw [hr5]; norm_num, hw54]; decide
  exact ⟨F, W, hn, hr5, hnwr, hdual, heven, hF0, hW_eq, hW_nd, htwt, hw54, h30, hne⟩

/-- Non-vacuous satisfiability of `IsTWeightCode C 3` on a finite ternary evaluation code,
contrasted with `card_units_weightDistribution_lt_three`. -/
theorem exists_ternary_isTWeightCode_three :
    ∃ (ι : Type) (_ : Fintype ι) (C : TauCeti.LinearCode (ZMod 3) ι),
      IsTWeightCode C 3 ∧
        ({a : (ZMod 3)ˣ | Set.weightDistribution (C : Set (ι → ZMod 3)) a.val.val ≠ 0}).ncard ≠
          3 := by
  obtain ⟨F, _, _, _, _, _, _, _, _, _, htwt, _, _, _⟩ :=
    exists_posEvenCode_table1_printed_multiplicity_ne
  let S := bentPosPreimage (gmmfBilin 4 1) F 0
  exact ⟨nonzeroSubset S, inferInstance, genericEvalCode (gmmfBilin 4 1) S, htwt,
    (card_units_weightDistribution_lt_three _).2⟩

/-! ### 4. Odd-Dimension Boundary Collapse at $r = (n + 1) / 2$ -/

/-- **Boundary counterexample on $B_+(F)$ at $r = (n + 1) / 2$**: at $(n, r) = (3, 2)$ with
$F(0) = 0$, $\mathcal{C}_{C_2(F)}$ is a $[6, 2, 4]_3$ two-weight (not three-weight) code with
$E_2 = 0$. -/
theorem exists_posOddCode_boundary_not_threeWeight :
    let V := (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)
    let B : LinearMap.BilinForm (ZMod 3) V := gmmfBilin 1 1
    ∃ (F : V → ZMod 3) (W : Submodule (ZMod 3) V),
      let S := bentPosPreimage B F (F 0 + 2)
      let C := genericEvalCode B S
      ConditionOddPosGen B F W 0 ∧
        Module.finrank (ZMod 3) V = 3 ∧
        Module.finrank (ZMod 3) W = 2 ∧
        Fintype.card (nonzeroSubset S) = 6 ∧
        Module.finrank (ZMod 3) C = 2 ∧
        Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 2 = 0 ∧
        IsTWeightCode C 2 ∧
        ¬ IsTWeightCode C 3 ∧
        Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 4 := by
  obtain ⟨hB_symm, hB_nd⟩ := gmmfBilin_symm_and_nondegenerate 1 1
  have hn : Module.finrank (ZMod 3)
      ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) = 3 := finrank_gmmfSpace 1 1
  have hn_odd : Odd (Module.finrank (ZMod 3)
      ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hn]; decide
  obtain ⟨fFam, W, hnwr, hdual, heven, hF0, hW_eq, hW_nd, hr⟩ :=
    exists_even_pelenGMMF_posSet_subspace (p := 3) (by decide) (m := 1) (s := 1) (s₁ := 0)
      (by omega) (by omega) 0
  let F := pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) fFam
  have hr2 : Module.finrank (ZMod 3) W = 2 := hr
  have hcond : ConditionOddPosGen (gmmfBilin 1 1) F W 0 :=
    ⟨hn_odd, hnwr, hdual, hF0, heven, hW_eq, hW_nd, by omega⟩
  obtain ⟨hlen, _, hdim, _, _⟩ := posSubspaceCode_odd_weights_and_distribution
    hB_symm hB_nd hn_odd hnwr hdual heven W hW_eq hW_nd (by omega)
  obtain ⟨he0, htw2, hmin⟩ := posSubspaceCode_odd_boundary_twoWeight
    hB_symm hB_nd hn_odd hnwr hdual heven W hW_eq hW_nd (by omega)
  have hlen6 : Fintype.card (nonzeroSubset (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2))) = 6 := by
    change Fintype.card (nonzeroSubset (bentPosPreimage (gmmfBilin 1 1)
      (pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) fFam)
      (pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) fFam 0 + 2))) = 6
    rw [hlen, hr2, hn]; norm_num
  have hdim2 : Module.finrank (ZMod 3)
      (genericEvalCode (gmmfBilin 1 1) (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2))) = 2 :=
    hdim.trans hr2
  have he0' : Set.weightDistribution
      (genericEvalCode (gmmfBilin 1 1) (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2)) :
        Set (nonzeroSubset (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2)) → ZMod 3)) 2 = 0 := by
    rw [show 2 * 3 ^ (Module.finrank (ZMod 3) W - 2) = 2 by rw [hr2]; norm_num] at he0; exact he0
  have hmin4 : Set.hammingMinDist
      (genericEvalCode (gmmfBilin 1 1) (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2)) :
        Set (nonzeroSubset (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2)) → ZMod 3)) = 4 := by
    rw [hmin, hr2, hn]; norm_num
  have hnot3 : ¬ IsTWeightCode
      (genericEvalCode (gmmfBilin 1 1) (bentPosPreimage (gmmfBilin 1 1) F (F 0 + 2))) 3 := by
    intro h3; rw [isTWeightCode_iff] at htw2 h3; exact absurd (htw2.symm.trans h3) (by decide)
  exact ⟨F, W, hcond, hn, hr2, hlen6, hdim2, he0', htw2, hnot3, hmin4⟩

/-- **Boundary counterexample on $B_-(F)$ at $r = (n + 1) / 2$**: at $(n, r) = (3, 2)$ with
$F(0) = 0$, $\mathcal{C}_{D_1(F)}$ is a $[6, 2, 4]_3$ two-weight (not three-weight) code with
$E_2 = 0$. -/
theorem exists_negOddCode_boundary_not_threeWeight :
    let V := (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)
    let B : LinearMap.BilinForm (ZMod 3) V := gmmfBilin 1 1
    ∃ (F : V → ZMod 3) (W : Submodule (ZMod 3) V),
      let S := bentNegPreimage B F 1
      let C := genericEvalCode B S
      ConditionOddNeg B F W ∧
        Module.finrank (ZMod 3) V = 3 ∧
        Module.finrank (ZMod 3) W = 2 ∧
        Fintype.card (nonzeroSubset S) = 6 ∧
        Module.finrank (ZMod 3) C = 2 ∧
        Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) 2 = 0 ∧
        IsTWeightCode C 2 ∧
        ¬ IsTWeightCode C 3 ∧
        Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 4 := by
  obtain ⟨hB_symm, hB_nd⟩ := gmmfBilin_symm_and_nondegenerate 1 1
  have hn : Module.finrank (ZMod 3)
      ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) = 3 := finrank_gmmfSpace 1 1
  have hn_odd : Odd (Module.finrank (ZMod 3)
      ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hn]; decide
  obtain ⟨fFam, W, hnwr, hdual, heven, hF0, hW_eq, hW_nd, hr⟩ :=
    exists_even_pelenGMMF_negSet_subspace (p := 3) (by decide) (m := 1) (s := 1) (s₁ := 0)
      (by omega) (by omega) 0
  let F := pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) fFam
  have hr2 : Module.finrank (ZMod 3) W = 2 := hr
  have hcond : ConditionOddNeg (gmmfBilin 1 1) F W :=
    ⟨hn_odd, hnwr, hdual, hF0, heven, hW_eq, hW_nd, by omega⟩
  obtain ⟨hlen, hdim, _, _, _, _, hEw1, _, _, _⟩ :=
    negSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hcond
  obtain ⟨htw2, hmin⟩ := negSubspaceCode_odd_boundary_twoWeight hB_symm hB_nd hcond (by omega)
  rw [zero_add] at hlen hdim hEw1 htw2 hmin
  have hlen6 : Fintype.card (nonzeroSubset (bentNegPreimage (gmmfBilin 1 1) F 1)) = 6 := by
    rw [hlen, hr2, hn]; norm_num
  have hdim2 : Module.finrank (ZMod 3)
      (genericEvalCode (gmmfBilin 1 1) (bentNegPreimage (gmmfBilin 1 1) F 1)) = 2 := hdim.trans hr2
  have he0' : Set.weightDistribution
      (genericEvalCode (gmmfBilin 1 1) (bentNegPreimage (gmmfBilin 1 1) F 1) :
        Set (nonzeroSubset (bentNegPreimage (gmmfBilin 1 1) F 1) → ZMod 3)) 2 = 0 := by
    rw [show 2 * 3 ^ (Module.finrank (ZMod 3) W - 2) = 2 by rw [hr2]; norm_num] at hEw1
    rw [hEw1, hr2, hn]; norm_num
  have hmin4 : Set.hammingMinDist
      (genericEvalCode (gmmfBilin 1 1) (bentNegPreimage (gmmfBilin 1 1) F 1) :
        Set (nonzeroSubset (bentNegPreimage (gmmfBilin 1 1) F 1) → ZMod 3)) = 4 := by
    rw [hmin, hr2, hn]; norm_num
  have hnot3 : ¬ IsTWeightCode
      (genericEvalCode (gmmfBilin 1 1) (bentNegPreimage (gmmfBilin 1 1) F 1)) 3 := by
    intro h3; rw [isTWeightCode_iff] at htw2 h3; exact absurd (htw2.symm.trans h3) (by decide)
  exact ⟨F, W, hcond, hn, hr2, hlen6, hdim2, he0', htw2, hnot3, hmin4⟩

/-! ### 5. Lagrange Interpolation Polynomial Discrepancies in $(m, s) = (3, 2)$ and $(5, 1)$ -/

/-- Quadratic fiber family on $\mathbb{F}_3^3$ indexed by $z \in \mathbb{F}_3^2$ for the $(m, s) =
(3, 2)$ 7-variable GMMF example. -/
def ex13Fibers (z : Fin 2 → ZMod 3) : (Fin 3 → ZMod 3) → ZMod 3 :=
  if z 0 = 0 ∧ z 1 = 0 then fun x ↦ quadForm ![2, 1, 1] x + 2
  else if z 0 = z 1 then quadForm ![1, 2, 1]
  else if z 0 = 0 then quadForm ![1, 1, 1]
  else if z 1 = 0 then quadForm ![2, 2, 1] else quadForm ![2, 1, 2]

lemma ex13Fibers_def (z : Fin 2 → ZMod 3) :
    ex13Fibers z =
      if z 0 = 0 ∧ z 1 = 0 then fun x ↦ quadForm ![2, 1, 1] x + 2
      else if z 0 = z 1 then quadForm ![1, 2, 1]
      else if z 0 = 0 then quadForm ![1, 1, 1]
      else if z 1 = 0 then quadForm ![2, 2, 1] else quadForm ![2, 1, 2] := rfl

/-- Seven-variable ternary GMMF function associated with `ex13Fibers`. -/
def ex13Fun : ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) ex13Fibers

lemma ex13Fun_def : ex13Fun = pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) ex13Fibers := rfl

/-- Printed Lagrange-interpolated dual polynomial carrying $+2 x_1^2 y_0 y_1$. -/
def ex13DualPrintedPoly
    (xyz : (Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) : ZMod 3 :=
  let x := xyz.1; let y := xyz.2.1; let z := xyz.2.2
  x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
    2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 1 ^ 2 * y 0 * y 1 +
    2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
    2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
    2 * y 1 * z 1 + 2

lemma ex13DualPrintedPoly_def (x : Fin 3 → ZMod 3) (y z : Fin 2 → ZMod 3) :
    ex13DualPrintedPoly (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
        2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 1 ^ 2 * y 0 * y 1 +
        2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
        2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
        2 * y 1 * z 1 + 2 := rfl

private lemma ex13_dual_poly_coeffs (a b : ZMod 3) :
    (a ^ 2 * b ^ 2 + 2 * a * b + b ^ 2 + 1 =
        if a = 0 ∧ b = 0 then 1 else if a = b then 2 else if a = 0 then 2 else 1) ∧
      (2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 + a * b + 2 =
        if a = 0 ∧ b = 0 then 2 else if a = b then 1 else if a = 0 then 2
        else if b = 0 then 1 else 2) ∧
      (a ^ 2 * b ^ 2 + 2 * a * b + 2 =
        if a = 0 ∧ b = 0 then 2 else if a = b then 2 else if a = 0 then 2
        else if b = 0 then 2 else 1) ∧
      (2 * a ^ 2 * b ^ 2 + a ^ 2 + b ^ 2 + 2 = if a = 0 ∧ b = 0 then 2 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Dual polynomial coefficient counterexample for `ex13Fun`**: at
$v_0 = ((0, 1, 0), (1, 1), (0, 0))$, the KSW dual evaluates to $1 \ne 2$, and subtracting
$x_1^2 y_0 y_1$ from `ex13DualPrintedPoly` yields the exact KSW dual everywhere. -/
theorem ex13_dual_printed_poly_ne :
    let B : LinearMap.BilinForm (ZMod 3)
      ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) := gmmfBilin 3 2
    let v₀ : (Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) :=
      (![0, 1, 0], ![1, 1], ![0, 0])
    IsNonWeaklyRegularBent B ex13Fun ∧
      IsPAryDualBent B ex13Fun ∧
      paryBentDual B ex13Fun v₀ = 1 ∧
      ex13DualPrintedPoly v₀ = 2 ∧
      paryBentDual B ex13Fun v₀ ≠ ex13DualPrintedPoly v₀ ∧
      (∀ v, paryBentDual B ex13Fun v =
        ex13DualPrintedPoly v - v.1 1 ^ 2 * v.2.1 0 * v.2.1 1) := by
  let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 3 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  let B₂ : LinearMap.BilinForm (ZMod 3) (Fin 2 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  obtain ⟨hwr211, hs211, hdu211⟩ := quadForm_sign_and_dual_three (d := ![2, 1, 1]) (by decide)
  obtain ⟨hwr121, _, hdu121⟩ := quadForm_sign_and_dual_three (d := ![1, 2, 1]) (by decide)
  obtain ⟨hwr111, hs111, hdu111⟩ := quadForm_sign_and_dual_three (d := ![1, 1, 1]) (by decide)
  obtain ⟨hwr221, _, hdu221⟩ := quadForm_sign_and_dual_three (d := ![2, 2, 1]) (by decide)
  obtain ⟨hwr212, _, hdu212⟩ := quadForm_sign_and_dual_three (d := ![2, 1, 2]) (by decide)
  have hshift := isPAryBent_add_const (p := 3) (by decide) hwr211.1 2
  have hwr00 : IsWeaklyRegularBent B₁ (fun x ↦ quadForm ![2, 1, 1] x + 2) := by
    obtain ⟨_, s, hs⟩ := hwr211; exact ⟨hshift.1, s, fun α ↦ (hshift.2.1 α).trans (hs α)⟩
  have hf_wr (z : Fin 2 → ZMod 3) : IsWeaklyRegularBent B₁ (ex13Fibers z) := by
    rw [ex13Fibers_def]
    split_ifs <;> [exact hwr00; exact hwr121; exact hwr111; exact hwr221; exact hwr212]
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 3)
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 2)
  have hnwr : IsNonWeaklyRegularBent (gmmfBilin 3 2) ex13Fun := by
    rw [ex13Fun_def, pelenGMMF_nonWeaklyRegular_iff (p := 3) (by decide) hB₂_symm hB₂_nd
      (fun z ↦ (hf_wr z).1)]
    right; refine ⟨![0, 0], ![0, 1], 0, 0, ?_⟩
    have h00 : ex13Fibers ![0, 0] = fun x ↦ quadForm ![2, 1, 1] x + 2 := by
      rw [ex13Fibers_def]; simp
    have h01 : ex13Fibers ![0, 1] = quadForm ![1, 1, 1] := by
      rw [ex13Fibers_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        show (1 : ZMod 3) = 0 ↔ False by decide, and_false, ↓reduceIte,
        show (0 : ZMod 3) = 1 ↔ False by decide]
    rw [h00, h01, hshift.2.1 0, hs211 0, hs111 0]; decide
  have hdual : IsPAryDualBent (gmmfBilin 3 2) ex13Fun := by
    rw [ex13Fun_def]
    exact pelenGMMF_dualBent_of_weaklyRegular (p := 3) (by decide) hB₁_symm hB₁_nd hB₂_symm hB₂_nd
      hf_wr
  obtain ⟨_, _, hdual_eq⟩ :=
    pelenGMMF_bent_and_dual (p := 3) (by decide) hB₂_symm hB₂_nd (fun z ↦ (hf_wr z).1)
  have hall : ∀ v : (Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      paryBentDual (gmmfBilin 3 2) ex13Fun v =
        ex13DualPrintedPoly v - v.1 1 ^ 2 * v.2.1 0 * v.2.1 1 := by
    rintro ⟨x, y, z⟩
    change paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ ex13Fibers) (x, y, z) = _
    rw [hdual_eq x y z, ex13DualPrintedPoly_def, ex13Fibers_def]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := ex13_dual_poly_coeffs (y 0) (y 1)
    have hpoly :
        x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
            2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 1 ^ 2 * y 0 * y 1 +
            2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
            2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
            2 * y 1 * z 1 + 2 - x 1 ^ 2 * y 0 * y 1 =
          (y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2 + 1) * x 0 ^ 2 +
            (2 * y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 ^ 2 + y 0 * y 1 + 2) * x 1 ^ 2 +
            (y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 * y 1 + 2) * x 2 ^ 2 +
            (2 * y 0 ^ 2 * y 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 + 2) - B₂ y z := by
      have hdot : B₂ y z = y 0 * z 0 + y 1 * z 1 := by
        dsimp only [B₂]; simp [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two]
      rw [hdot]; apply sub_eq_zero.mp; ring_nf
      simp [show (3 : ZMod 3) = 0 by decide]
    rw [hpoly, hc0, hc1, hc2, hc3]; dsimp only [B₁]
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    have hvec : ∀ a b c : ZMod 3, ∑ i : Fin 3, 2 * ![a, b, c] i * x i ^ 2 =
        2 * a * x 0 ^ 2 + 2 * b * x 1 ^ 2 + 2 * c * x 2 ^ 2 := fun a b c ↦ by
      simp [Fin.sum_univ_three]
    split_ifs <;>
      [rw [hshift.2.2 x, hdu211 x, hvec, h22]; rw [hdu121 x, hvec, h22];
       rw [hdu111 x, hvec]; rw [hdu221 x, hvec, h22]; rw [hdu212 x, hvec, h22]] <;> ring
  have hv_print : ex13DualPrintedPoly (![0, 1, 0], ![1, 1], ![0, 0]) = 2 := by
    rw [ex13DualPrintedPoly_def]; decide
  have hv_dual : paryBentDual (gmmfBilin 3 2) ex13Fun (![0, 1, 0], ![1, 1], ![0, 0]) = 1 := by
    rw [hall (![0, 1, 0], ![1, 1], ![0, 0]), hv_print]; decide
  exact ⟨hnwr, hdual, hv_dual, hv_print, by rw [hv_dual, hv_print]; decide, hall⟩

/-- Quadratic fiber family on $\mathbb{F}_3^5$ indexed by $z \in \mathbb{F}_3^1$ for the $(m, s) =
(5, 1)$ 7-variable GMMF example. -/
def ex7ErrFibers (z : Fin 1 → ZMod 3) : (Fin 5 → ZMod 3) → ZMod 3 :=
  if z 0 = 0 then fun x ↦ quadForm ![2, 1, 1, 1, 1] x + 2 else quadForm ![1, 1, 1, 1, 1]

lemma ex7ErrFibers_def (z : Fin 1 → ZMod 3) :
    ex7ErrFibers z =
      if z 0 = 0 then fun x ↦ quadForm ![2, 1, 1, 1, 1] x + 2 else quadForm ![1, 1, 1, 1, 1] := rfl

/-- Seven-variable ternary GMMF function associated with `ex7ErrFibers`. -/
def ex7ErrFun : ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) ex7ErrFibers

lemma ex7ErrFun_def :
    ex7ErrFun = pelenGMMF (dotProductBilin (ZMod 3) (ZMod 3)) ex7ErrFibers := rfl

/-- Printed Lagrange-interpolated polynomial $2x_0^2 z_0^2 + 2x_0^2 + x_1^2 + x_2^2 + x_3^2 +
z_0^2 + x_4^2 + y_0 z_0 + 2$. -/
def ex7PrintedPoly
    (xyz : (Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) : ZMod 3 :=
  let x := xyz.1; let y := xyz.2.1; let z := xyz.2.2
  2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + z 0 ^ 2 +
    x 4 ^ 2 + y 0 * z 0 + 2

lemma ex7PrintedPoly_def (x : Fin 5 → ZMod 3) (y z : Fin 1 → ZMod 3) :
    ex7PrintedPoly (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + z 0 ^ 2 +
        x 4 ^ 2 + y 0 * z 0 + 2 := rfl

/-- Printed Lagrange-interpolated dual polynomial carrying $+ 2 y_0^2 + 2$ rather than
$+ y_0^2 + 2$. -/
def ex7DualPrintedPoly
    (xyz : (Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) : ZMod 3 :=
  let x := xyz.1; let y := xyz.2.1; let z := xyz.2.2
  x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 ^ 2 +
    2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2

lemma ex7DualPrintedPoly_def (x : Fin 5 → ZMod 3) (y z : Fin 1 → ZMod 3) :
    ex7DualPrintedPoly (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 ^ 2 +
        2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2 := rfl

private lemma ex7_poly_coeffs (a : ZMod 3) :
    (2 * a ^ 2 + 2 = if a = 0 then 2 else 1) ∧
      (a ^ 2 + 2 = if a = 0 then 2 else 0) ∧
      (a ^ 2 + 1 = if a = 0 then 1 else 2) := by
  fin_cases a <;> decide

/-- **Origin-constant and dual-polynomial counterexample for `ex7ErrFun`**: without $+2$,
$Q_{(2,1,1,1,1)}(0) = 0 \ne 2$; with $+2$, `ex7ErrFun` matches `ex7PrintedPoly` everywhere, while at
$v_0 = (0, (1), 0)$ its KSW dual evaluates to $0 \ne 1$, and subtracting $y_0^2$ yields the exact
KSW dual everywhere. -/
theorem ex7_printed_poly_ne :
    let B : LinearMap.BilinForm (ZMod 3)
      ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) := gmmfBilin 5 1
    let v₀ : (Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) := (0, ![1], 0)
    quadForm (![2, 1, 1, 1, 1] : Fin 5 → ZMod 3) 0 ≠ 2 ∧
      IsNonWeaklyRegularBent B ex7ErrFun ∧
      IsPAryDualBent B ex7ErrFun ∧
      (∀ v, ex7ErrFun v = ex7PrintedPoly v) ∧
      paryBentDual B ex7ErrFun v₀ = 0 ∧
      ex7DualPrintedPoly v₀ = 1 ∧
      (∀ v, paryBentDual B ex7ErrFun v = ex7DualPrintedPoly v - v.2.1 0 ^ 2) := by
  let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 5 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  let B₂ : LinearMap.BilinForm (ZMod 3) (Fin 1 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  obtain ⟨hwr2, hs2, hdu2⟩ := quadForm_sign_and_dual_three (d := ![2, 1, 1, 1, 1]) (by decide)
  obtain ⟨hwr1, hs1, hdu1⟩ := quadForm_sign_and_dual_three (d := ![1, 1, 1, 1, 1]) (by decide)
  have hshift := isPAryBent_add_const (p := 3) (by decide) hwr2.1 2
  have hwr0 : IsWeaklyRegularBent B₁ (fun x ↦ quadForm ![2, 1, 1, 1, 1] x + 2) := by
    obtain ⟨_, s, hs⟩ := hwr2; exact ⟨hshift.1, s, fun α ↦ (hshift.2.1 α).trans (hs α)⟩
  have hf_wr (z : Fin 1 → ZMod 3) : IsWeaklyRegularBent B₁ (ex7ErrFibers z) := by
    rw [ex7ErrFibers_def]; split_ifs <;> [exact hwr0; exact hwr1]
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 5)
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 1)
  have hnwr : IsNonWeaklyRegularBent (gmmfBilin 5 1) ex7ErrFun := by
    rw [ex7ErrFun_def, pelenGMMF_nonWeaklyRegular_iff (p := 3) (by decide) hB₂_symm hB₂_nd
      (fun z ↦ (hf_wr z).1)]
    right; refine ⟨![0], ![1], 0, 0, ?_⟩
    have h0 : ex7ErrFibers ![0] = fun x ↦ quadForm ![2, 1, 1, 1, 1] x + 2 := by
      rw [ex7ErrFibers_def]; simp
    have h1 : ex7ErrFibers ![1] = quadForm ![1, 1, 1, 1, 1] := by
      rw [ex7ErrFibers_def]
      simp only [Matrix.cons_val_zero, show (1 : ZMod 3) = 0 ↔ False by decide, ↓reduceIte]
    rw [h0, h1, hshift.2.1 0, hs2 0, hs1 0]; decide
  have hdual : IsPAryDualBent (gmmfBilin 5 1) ex7ErrFun := by
    rw [ex7ErrFun_def]
    exact pelenGMMF_dualBent_of_weaklyRegular (p := 3) (by decide) hB₁_symm hB₁_nd hB₂_symm hB₂_nd
      hf_wr
  have hF_eq : ∀ v : (Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3),
      ex7ErrFun v = ex7PrintedPoly v := by
    rintro ⟨x, y, z⟩
    rw [ex7ErrFun_def, pelenGMMF_def, ex7PrintedPoly_def, ex7ErrFibers_def]
    obtain ⟨hc2, hc0, _⟩ := ex7_poly_coeffs (z 0)
    have hpoly :
        2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + z 0 ^ 2 +
            x 4 ^ 2 + y 0 * z 0 + 2 =
          (2 * z 0 ^ 2 + 2) * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 +
            (z 0 ^ 2 + 2) + B₂ z y := by
      have hdot : B₂ z y = z 0 * y 0 := by
        dsimp only [B₂]; simp [dotProductBilin_apply_apply, dotProduct]
      rw [hdot]; ring
    rw [hpoly, hc2, hc0]
    split_ifs <;> simp only [quadForm_def, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul] <;> ring
  obtain ⟨_, _, hdual_eq⟩ :=
    pelenGMMF_bent_and_dual (p := 3) (by decide) hB₂_symm hB₂_nd (fun z ↦ (hf_wr z).1)
  have hdual_poly : ∀ v : (Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3),
      paryBentDual (gmmfBilin 5 1) ex7ErrFun v = ex7DualPrintedPoly v - v.2.1 0 ^ 2 := by
    rintro ⟨x, y, z⟩
    change paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ ex7ErrFibers) (x, y, z) = _
    rw [hdual_eq x y z, ex7DualPrintedPoly_def, ex7ErrFibers_def]
    obtain ⟨_, hc0, hc1⟩ := ex7_poly_coeffs (y 0)
    have hpoly :
        x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 ^ 2 +
            2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2 - y 0 ^ 2 =
          (y 0 ^ 2 + 1) * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
            (y 0 ^ 2 + 2) - B₂ y z := by
      have hdot : B₂ y z = y 0 * z 0 := by
        dsimp only [B₂]; simp [dotProductBilin_apply_apply, dotProduct]
      rw [hdot]; apply sub_eq_zero.mp; ring_nf
      simp [show (3 : ZMod 3) = 0 by decide]
    rw [hpoly, hc0, hc1]; dsimp only [B₁]
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    have hvec5 : ∀ a b : ZMod 3,
        ∑ i : Fin 5, 2 * ![a, b, b, b, b] i * x i ^ 2 =
          2 * a * x 0 ^ 2 + 2 * b * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := fun a b ↦ by
      simp [Fin.sum_univ_five]; ring
    split_ifs <;> [rw [hshift.2.2 x, hdu2 x, hvec5, h22]; rw [hdu1 x, hvec5]] <;> ring
  have hv_print : ex7DualPrintedPoly (0, ![1], 0) = 1 := by rw [ex7DualPrintedPoly_def]; decide
  have hv_dual : paryBentDual (gmmfBilin 5 1) ex7ErrFun (0, ![1], 0) = 0 := by
    rw [hdual_poly (0, ![1], 0), hv_print]; decide
  exact ⟨by rw [quadForm_zero]; decide, hnwr, hdual, hF_eq, hv_dual, hv_print, hdual_poly⟩

end Papers.arxiv_2201_07113
