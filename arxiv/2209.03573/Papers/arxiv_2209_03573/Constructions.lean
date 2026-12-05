module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2209_03573.QuasiRandomProperties
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Code Constructions of Quasi-Random Boolean Functions and Rank Separation

This module formalizes the linear-code parity-check constructions of quasi-random Boolean
functions, the strict rank-separation hierarchy for balanced directional influences, the binary
Hamming and extended Hamming code examples, and the solutions to the code-autocorrelation
questions from `arXiv:2209.03573v1` (*Quasi-Random Influences of Boolean Functions* by Fan Chung
and Nicholas Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.lt_hammingNorm_of_isParityCheckMatrix`,
  `Papers.arxiv_2209_03573.lt_hammingMinDist_iff_forall_mulVec_eq_zero`: parity-check kernel
  minimum-weight bound and equivalence on `TauCeti.LinearCode`.
- `Papers.arxiv_2209_03573.extendedHamming4x8Matrix`,
  `Papers.arxiv_2209_03573.extendedHamming4x8Code`,
  `Papers.arxiv_2209_03573.surjective_extendedHamming4x8Matrix`,
  `Papers.arxiv_2209_03573.finrank_extendedHamming4x8Code`,
  `Papers.arxiv_2209_03573.hammingMinDist_extendedHamming4x8Code`: the $4 \times 8$ extended
  binary Hamming parity-check matrix and its $[8, 4, 4]$ kernel code.
- `Papers.arxiv_2209_03573.expect_comp_surjective_linearMap`,
  `Papers.arxiv_2209_03573.compParityCheck`, `Papers.arxiv_2209_03573.boolConv_compParityCheck`,
  `Papers.arxiv_2209_03573.dirInfluence_compParityCheck`,
  `Papers.arxiv_2209_03573.hasExactBalancedInfluences_compParityCheck`,
  `Papers.arxiv_2209_03573.not_hasBalancedInfluences_compParityCheck`: general composition of a
  bent Boolean function with a surjective parity-check matrix.
- `Papers.arxiv_2209_03573.finBinaryHammingCode`,
  `Papers.arxiv_2209_03573.finHammingParityMatrix`,
  `Papers.arxiv_2209_03573.hammingInnerProdFun`,
  `Papers.arxiv_2209_03573.hasExactBalancedInfluences_hammingInnerProdFun`: inner-product bent
  composition with `TauCeti.binaryHammingCode` on `Fin (2 ^ (2 * m) - 1)`.
- `Papers.arxiv_2209_03573.towerHalfCodim`, `Papers.arxiv_2209_03573.towerDim`,
  `Papers.arxiv_2209_03573.towerGenVec`, `Papers.arxiv_2209_03573.towerParityMatrix`,
  `Papers.arxiv_2209_03573.towerCode`, `Papers.arxiv_2209_03573.towerBoolFun`,
  `Papers.arxiv_2209_03573.hasExactBalancedInfluences_towerBoolFun`,
  `Papers.arxiv_2209_03573.not_hasBalancedInfluences_succ_towerBoolFun`,
  `Papers.arxiv_2209_03573.exists_quasirandom_rank_separation`: explicit rank-$d$ vs.
  rank-$(d + 1)$ separation family for every $d \ge 1$.
- `Papers.arxiv_2209_03573.HasCodeAutocorrelation`,
  `Papers.arxiv_2209_03573.mem_of_hasCodeAutocorrelation_iff`,
  `Papers.arxiv_2209_03573.exists_linearCode_of_hasCodeAutocorrelation`,
  `Papers.arxiv_2209_03573.hasCodeAutocorrelation_iff_exists_bent`: characterization of Boolean
  functions whose self-convolution is the indicator of a binary code.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{thm tower theorem}` (L527–533, L1019–1057): `expect_comp_surjective_linearMap`,
  `compParityCheck`, `boolConv_compParityCheck`, `dirInfluence_compParityCheck`,
  `fourierCoeff_compParityCheck_zero`, `abs_fourierCoeff_compParityCheck_zero`,
  `hasExactBalancedInfluences_compParityCheck`, `not_hasBalancedInfluences_compParityCheck`,
  `towerHalfCodim`, `towerDim`, `towerGenVec`, `towerParityMatrix`, `towerCode`, `towerBoolFun`,
  `hasExactBalancedInfluences_towerBoolFun`, `not_hasBalancedInfluences_succ_towerBoolFun`,
  `exists_quasirandom_rank_separation`, `not_quasiRandomImplies_succ_balancedInfluences`.
- `\label{lem property of linear codes}` (L1001–1003): `lt_hammingNorm_of_isParityCheckMatrix`,
  `lt_hammingMinDist_iff_forall_mulVec_eq_zero`.
- `\label{ex Hamming code}` (L1004–1014): `extendedHamming4x8Matrix`, `extendedHamming4x8Code`,
  `surjective_extendedHamming4x8Matrix`, `isParityCheckMatrix_extendedHamming4x8Code`,
  `finrank_extendedHamming4x8Code`, `not_hammingNorm_le_three_of_mulVec_extendedHamming4x8Matrix`,
  `hammingMinDist_extendedHamming4x8Code`.
- `\label{ex IP and Hamming}` (L1058–1063): `finBinaryHammingCode`, `finHammingParityMatrix`,
  `hammingInnerProdFun`, `boolConv_hammingInnerProdFun`,
  `hasExactBalancedInfluences_hammingInnerProdFun`,
  `not_hasBalancedInfluences_three_hammingInnerProdFun`.
- `\label{ques nonlinear codes}` and `\label{ques classification}` (L1200–1212):
  `HasCodeAutocorrelation`, `mem_of_hasCodeAutocorrelation_iff`,
  `exists_linearCode_of_hasCodeAutocorrelation`, `not_hasCodeAutocorrelation_of_nonlinear`,
  `hasCodeAutocorrelation_iff_exists_bent`.

## Formalization Notes

- `\label{ex Hamming code}` (L1005–1013): the prose names the $[7, 4]$-Hamming code, while the
  displayed $4 \times 8$ matrix $H$ is a parity-check matrix of the $[8, 4, 4]$ extended binary
  Hamming code (`extendedHamming4x8Code`, `hammingMinDist_extendedHamming4x8Code`; meanwhile
  `TauCeti.binaryHammingCode 3` realizes the $[7, 4, 3]$ code).
- Proof of `\label{thm tower theorem}` (L1020, L1053–1054): `HasBalancedInfluences` requires
  $|\widehat{f}(0)| < 1 / 2$, whereas $n - k$ even and $n \ge k + 2$ permits $n - k = 2$ ($m = 1$)
  with $|\widehat{f}(0)| = 1 / 2$, refuted on the $[3, 1, 3]$ Hamming code in
  `abs_fourierCoeff_hammingInnerProdFun_one_zero` and
  `not_hasBalancedInfluences_hammingInnerProdFun_one`; the sharp condition is $n - k \ge 4$ even
  ($2 \le m$).
- `\label{ex IP and Hamming}` (L1059–1062): the prose writes $[2^r, 2^r - r - 1, 3]$ before
  $H \in \mathbb{F}_2^{r \times (2^r - 1)}$ (actual length $2^r - 1$), and prints $(f * f)(x) = -1$
  on $\mathcal{C}$ and $1$ outside $\mathcal{C}$. Since $(f * f)(0) = 1 \ne -1$
  (`not_boolConv_self_eq_neg_one_ite`), $(f * f)(x) = [x \in \mathcal{C}] \in \{1, 0\}$ (consistent
  with L1203 and L1209; see `boolConv_compParityCheck` and `boolConv_hammingInnerProdFun`).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators Matrix
open TauCeti (LinearCode)

private lemma zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma toAddSubgroup_ne_bot {ι : Type*} {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) :
    C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)

/-! ### 1. Parity-Check Minimum-Distance Bound -/

/-- If `M` is a parity-check matrix of `C` with `d < hammingMinDist C`, every nonzero `x` with
`M *ᵥ x = 0` satisfies `d < hammingNorm x`. -/
theorem lt_hammingNorm_of_isParityCheckMatrix {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {M : Matrix ρ ι (ZMod 2)} {d : ℕ} (hM : C.IsParityCheckMatrix M)
    (hd : d < (C : Set (ι → ZMod 2)).hammingMinDist) {x : ι → ZMod 2} (hx0 : x ≠ 0)
    (hxM : M.mulVec x = 0) : d < hammingNorm x :=
  hd.trans_le (Set.hammingMinDist_le_hammingNorm C.zero_mem
    ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hM x).mpr hxM) hx0)

/-- Characterization of `d < hammingMinDist C` for a nontrivial binary linear code `C` with
parity-check matrix `M` in terms of Hamming weights of nonzero kernel vectors. -/
theorem lt_hammingMinDist_iff_forall_mulVec_eq_zero {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {M : Matrix ρ ι (ZMod 2)} (hM : C.IsParityCheckMatrix M)
    (hC : C ≠ ⊥) (d : ℕ) :
    d < (C : Set (ι → ZMod 2)).hammingMinDist ↔
      ∀ x : ι → ZMod 2, x ≠ 0 → M.mulVec x = 0 → d < hammingNorm x := by
  change d < (C.toAddSubgroup : Set (ι → ZMod 2)).hammingMinDist ↔ _
  rw [Nat.lt_iff_add_one_le, Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hC)]
  exact ⟨fun h x hx0 hxM ↦ h x ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hM x).mpr hxM)
    hx0, fun h x hxC hx0 ↦ h x hx0
      ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hM x).mp hxC)⟩

/-! ### 2. Explicit $4 \times 8$ Extended Binary Hamming Parity-Check Matrix -/

/-- The $4 \times 8$ binary matrix `[J₄ - I₄ | I₄]` over `ZMod 2`, with rows `[0,1,1,1,1,0,0,0]`,
`[1,0,1,1,0,1,0,0]`, `[1,1,0,1,0,0,1,0]`, and `[1,1,1,0,0,0,0,1]`. -/
def extendedHamming4x8Matrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun (i : Fin 4) (j : Fin 8) ↦
    if j.val < 4 then (if j.val = i.val then 0 else 1) else (if j.val = i.val + 4 then 1 else 0)
theorem extendedHamming4x8Matrix_def : extendedHamming4x8Matrix =
    Matrix.of fun (i : Fin 4) (j : Fin 8) ↦
      if j.val < 4 then (if j.val = i.val then 0 else 1)
      else (if j.val = i.val + 4 then 1 else 0) := by rfl
@[simp, grind =] theorem extendedHamming4x8Matrix_apply (i : Fin 4) (j : Fin 8) :
    extendedHamming4x8Matrix i j = if j.val < 4 then (if j.val = i.val then 0 else 1)
      else (if j.val = i.val + 4 then 1 else 0) := by rfl

private lemma mulVec_extendedHamming4x8Matrix_apply (x : Fin 8 → ZMod 2) (i : Fin 4) :
    extendedHamming4x8Matrix.mulVec x i =
      (∑ k : Fin 4, if k = i then 0 else x ⟨k.val, by omega⟩) + x ⟨i.val + 4, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four]
  fin_cases i <;> simp [extendedHamming4x8Matrix_apply]

/-- Multiplication by `extendedHamming4x8Matrix` is surjective onto `Fin 4 → ZMod 2`. -/
theorem surjective_extendedHamming4x8Matrix :
    Function.Surjective extendedHamming4x8Matrix.mulVecLin := fun y ↦ by
  refine ⟨fun j ↦ if hj : 4 ≤ j.val then y ⟨j.val - 4, by omega⟩ else 0, ?_⟩
  ext i; fin_cases i <;> simp [mulVec_extendedHamming4x8Matrix_apply, Fin.sum_univ_four]

/-- The `[8, 4, 4]` extended binary Hamming linear code `ker(extendedHamming4x8Matrix)`. -/
def extendedHamming4x8Code : LinearCode (ZMod 2) (Fin 8) :=
  LinearMap.ker extendedHamming4x8Matrix.mulVecLin
theorem extendedHamming4x8Code_def :
    extendedHamming4x8Code = LinearMap.ker extendedHamming4x8Matrix.mulVecLin := by rfl
@[simp, grind =] theorem mem_extendedHamming4x8Code_iff {x : Fin 8 → ZMod 2} :
    x ∈ extendedHamming4x8Code ↔ extendedHamming4x8Matrix.mulVec x = 0 := by exact Iff.rfl

/-- `extendedHamming4x8Matrix` is a parity-check matrix for `extendedHamming4x8Code`. -/
theorem isParityCheckMatrix_extendedHamming4x8Code :
    extendedHamming4x8Code.IsParityCheckMatrix extendedHamming4x8Matrix := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def, extendedHamming4x8Code_def]

/-- `extendedHamming4x8Code` has `ZMod 2`-dimension `4`. -/
theorem finrank_extendedHamming4x8Code : Module.finrank (ZMod 2) extendedHamming4x8Code = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker extendedHamming4x8Matrix.mulVecLin
  rw [LinearMap.range_eq_top.mpr surjective_extendedHamming4x8Matrix, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin, ← extendedHamming4x8Code_def] at hrn
  omega

/-- `extendedHamming4x8Code` is nontrivial (`≠ ⊥`). -/
theorem extendedHamming4x8Code_ne_bot : extendedHamming4x8Code ≠ ⊥ := fun hbot ↦ by
  have h := finrank_extendedHamming4x8Code; rw [hbot, finrank_bot] at h; omega

private def encodeExtendedHamming4x8 (u : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 :=
  fun j ↦ if hj : j.val < 4 then u ⟨j.val, hj⟩
    else ∑ k : Fin 4, if k.val = j.val - 4 then 0 else u k

private lemma eq_encodeExtendedHamming4x8_of_mulVec_eq_zero {x : Fin 8 → ZMod 2}
    (hx : extendedHamming4x8Matrix.mulVec x = 0) :
    x = encodeExtendedHamming4x8 (fun i : Fin 4 ↦ x ⟨i.val, by omega⟩) := by
  ext j; simp only [encodeExtendedHamming4x8]
  by_cases hj : j.val < 4
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    let i : Fin 4 := ⟨j.val - 4, by omega⟩
    have hrow : extendedHamming4x8Matrix.mulVec x i = 0 := congrFun hx i
    rw [mulVec_extendedHamming4x8Matrix_apply,
      show (⟨i.val + 4, by omega⟩ : Fin 8) = j by ext; simp [i]; omega] at hrow
    have hsum_eq : (∑ k : Fin 4, if k = i then (0 : ZMod 2) else x ⟨k.val, by omega⟩) =
        ∑ k : Fin 4, if k.val = j.val - 4 then 0 else x ⟨k.val, by omega⟩ :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [i]
        · simp [hki, show k.val ≠ j.val - 4 from fun hv ↦ hki (Fin.ext hv)]
    rw [hsum_eq, add_comm] at hrow; exact zmod2_add_eq_zero_iff.mp hrow

private lemma four_le_hammingNorm_encodeExtendedHamming4x8 :
    ∀ u : Fin 4 → ZMod 2, u ≠ 0 → 4 ≤ hammingNorm (encodeExtendedHamming4x8 u) := by decide

/-- Every nonzero vector in the kernel of `extendedHamming4x8Matrix` has Hamming weight `≥ 4`. -/
theorem four_le_hammingNorm_of_mulVec_extendedHamming4x8Matrix {x : Fin 8 → ZMod 2}
    (hx0 : x ≠ 0) (hx : extendedHamming4x8Matrix.mulVec x = 0) : 4 ≤ hammingNorm x := by
  let u : Fin 4 → ZMod 2 := fun i ↦ x ⟨i.val, by omega⟩
  have hxe := eq_encodeExtendedHamming4x8_of_mulVec_eq_zero hx
  have hu0 : u ≠ 0 := fun hu ↦ hx0 <| by
    rw [hxe]; change encodeExtendedHamming4x8 u = 0; rw [hu]; ext j; fin_cases j <;> decide
  exact hxe ▸ four_le_hammingNorm_encodeExtendedHamming4x8 u hu0

/-- No nonzero vector in `ker(extendedHamming4x8Matrix)` has Hamming weight `3` or less. -/
theorem not_hammingNorm_le_three_of_mulVec_extendedHamming4x8Matrix {x : Fin 8 → ZMod 2}
    (hx0 : x ≠ 0) (hx : extendedHamming4x8Matrix.mulVec x = 0) : ¬ hammingNorm x ≤ 3 := by
  have := four_le_hammingNorm_of_mulVec_extendedHamming4x8Matrix hx0 hx; omega

/-- `extendedHamming4x8Code` has exact minimum Hamming distance `4`. -/
theorem hammingMinDist_extendedHamming4x8Code :
    (extendedHamming4x8Code : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
  refine le_antisymm ?_ ?_
  · let w : Fin 8 → ZMod 2 := encodeExtendedHamming4x8 (Pi.single 0 1)
    have hw_mem : w ∈ extendedHamming4x8Code := by
      rw [mem_extendedHamming4x8Code_iff]; ext i; fin_cases i <;> decide
    have hw_ne : w ≠ 0 := fun h0 ↦ by have : w 0 = 0 := congrFun h0 0; revert this; decide
    exact (Set.hammingMinDist_le_hammingNorm extendedHamming4x8Code.zero_mem hw_mem hw_ne).trans_eq
      (by decide : hammingNorm w = 4)
  · rw [← Nat.lt_iff_add_one_le, lt_hammingMinDist_iff_forall_mulVec_eq_zero
      isParityCheckMatrix_extendedHamming4x8Code extendedHamming4x8Code_ne_bot 3]
    exact fun _ hx0 hxM ↦ four_le_hammingNorm_of_mulVec_extendedHamming4x8Matrix hx0 hxM

/-! ### 3. Surjective Linear Pushforward & Bent-by-Parity-Check Composition -/

private lemma card_fiber_surjective_linearMap {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (L : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2)) {y : J → ZMod 2}
    {x₀ : I → ZMod 2} (hx₀ : L x₀ = y) :
    (Finset.univ.filter (fun x : I → ZMod 2 ↦ L x = y)).card =
      (Finset.univ.filter (fun x : I → ZMod 2 ↦ L x = 0)).card := by
  refine Finset.card_bij (fun x _ ↦ x + x₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_add, hx, hx₀, pi_zmod2_add_self]
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨z + x₀, by simp [map_add, hz, hx₀], by rw [add_assoc, pi_zmod2_add_self, add_zero]⟩

private lemma sum_comp_surjective_linearMap {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (L : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2))
    (hL : Function.Surjective L) (h : (J → ZMod 2) → ℝ) :
    (∑ x : I → ZMod 2, h (L x)) =
      ((Finset.univ.filter (fun x : I → ZMod 2 ↦ L x = 0)).card : ℝ) * ∑ y : J → ZMod 2, h y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hL y
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
    Finset.sum_const, nsmul_eq_mul, card_fiber_surjective_linearMap L hx₀]

/-- Uniform expectation on `I → ZMod 2` pushes forward under any surjective `ZMod 2`-linear map
onto `J → ZMod 2` to uniform expectation on `J → ZMod 2`. -/
theorem expect_comp_surjective_linearMap {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (L : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2))
    (hL : Function.Surjective L) (h : (J → ZMod 2) → ℝ) :
    (𝔼 x : I → ZMod 2, h (L x)) = 𝔼 y : J → ZMod 2, h y := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    sum_comp_surjective_linearMap L hL h]
  have h1 := sum_comp_surjective_linearMap L hL (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have hker_pos : 0 < (Finset.univ.filter (fun x : I → ZMod 2 ↦ L x = 0)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero L⟩⟩
  rw [h1, mul_div_mul_left _ _ (by positivity)]

/-- Composition `x ↦ g (H *ᵥ x)` of `g : (ρ → ZMod 2) → ℝ` with `H : Matrix ρ ι (ZMod 2)`. -/
def compParityCheck {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (g : (ρ → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ := g (H.mulVec x)
theorem compParityCheck_def {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (g : (ρ → ZMod 2) → ℝ) : compParityCheck H g = fun x ↦ g (H.mulVec x) := by rfl
@[simp, grind =] theorem compParityCheck_apply {ρ ι : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (g : (ρ → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    compParityCheck H g x = g (H.mulVec x) := by rfl

/-- Composing a `{1, -1}`-valued function with a matrix preserves `{1, -1}`-valuedness. -/
theorem isBoolPM_compParityCheck {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    {g : (ρ → ZMod 2) → ℝ} (hg : IsBoolPM g) : IsBoolPM (compParityCheck H g) :=
  isBoolPM_iff.mpr fun x ↦ isBoolPM_iff.mp hg (H.mulVec x)

/-- Self-convolution of `compParityCheck H g` for a bent function `g` and surjective parity-check
matrix `H` of `C` equals the `[x ∈ C]` indicator (`1` on `C`, `0` outside `C`). -/
theorem boolConv_compParityCheck {r n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) {g : (Fin r → ZMod 2) → ℝ} (hg : IsBent g)
    (x : Fin n → ZMod 2) : boolConv (compParityCheck H g) (compParityCheck H g) x =
      (by classical exact if x ∈ C then 1 else 0) := by
  classical
  rw [boolConv_apply]
  have hpush : (𝔼 y : Fin n → ZMod 2, compParityCheck H g (x + y) * compParityCheck H g y) =
      𝔼 η : Fin r → ZMod 2, g (H.mulVec x + η) * g η := by
    simp_rw [compParityCheck_apply, Matrix.mulVec_add]
    exact expect_comp_surjective_linearMap H.mulVecLin hsurj (fun η ↦ g (H.mulVec x + η) * g η)
  rw [hpush, ← boolConv_apply, hg.boolConv_self]
  have hmem := TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH x
  by_cases hx : x ∈ C
  · simp [hx, hmem.mp hx]
  · simp [hx, show H.mulVec x ≠ 0 from fun h0 ↦ hx (hmem.mpr h0)]

/-- Directional influence of `compParityCheck H g` for bent `g` and surjective parity-check matrix
`H` of `C` equals `0` on `C` and `1 / 2` outside `C`. -/
theorem dirInfluence_compParityCheck {r n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) {g : (Fin r → ZMod 2) → ℝ} (hg : IsBent g)
    (γ : Fin n → ZMod 2) : dirInfluence γ (compParityCheck H g) =
      (by classical exact if γ ∈ C then 0 else 1 / 2) := by
  classical
  rw [(isBoolPM_compParityCheck H hg.isBoolPM).dirInfluence_eq_one_sub_boolConv_self_div_two,
    boolConv_compParityCheck hH hsurj hg]; split_ifs <;> norm_num

/-- Zero-frequency Walsh–Fourier coefficient of `compParityCheck H g` equals `fourierCoeff g 0`
whenever `H.mulVecLin` is surjective. -/
theorem fourierCoeff_compParityCheck_zero {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hsurj : Function.Surjective H.mulVecLin) (g : (Fin r → ZMod 2) → ℝ) :
    fourierCoeff (compParityCheck H g) 0 = fourierCoeff g 0 := by
  rw [fourierCoeff_zero_right, fourierCoeff_zero_right]
  exact expect_comp_surjective_linearMap H.mulVecLin hsurj g

/-- Magnitude `|fourierCoeff (compParityCheck H g) 0| = 2 ^ (-m)` for bent `g` on `Fin (2 * m)` and
surjective `H`. -/
theorem abs_fourierCoeff_compParityCheck_zero {m n : ℕ}
    {H : Matrix (Fin (2 * m)) (Fin n) (ZMod 2)} (hsurj : Function.Surjective H.mulVecLin)
    {g : (Fin (2 * m) → ZMod 2) → ℝ} (hg : IsBent g) :
    |fourierCoeff (compParityCheck H g) 0| = ((2 : ℝ) ^ m)⁻¹ := by
  rw [fourierCoeff_compParityCheck_zero hsurj, (isBent_iff.mp hg).2.2 0]
  have hexp : -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]

private lemma abs_fourierCoeff_compParityCheck_zero_lt_half {m n : ℕ} (hm : 2 ≤ m)
    {H : Matrix (Fin (2 * m)) (Fin n) (ZMod 2)} (hsurj : Function.Surjective H.mulVecLin)
    {g : (Fin (2 * m) → ZMod 2) → ℝ} (hg : IsBent g) :
    |fourierCoeff (compParityCheck H g) 0| < 1 / 2 := by
  rw [abs_fourierCoeff_compParityCheck_zero hsurj hg]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ m :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hm)
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) hpow]

/-- Whenever `2 ≤ m` and `d < hammingMinDist C`, `compParityCheck H g` satisfies
`HasExactBalancedInfluences d` for any bent `g` and surjective parity-check matrix `H` of `C`. -/
theorem hasExactBalancedInfluences_compParityCheck {m n d : ℕ} (hm : 2 ≤ m)
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin (2 * m)) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin)
    {g : (Fin (2 * m) → ZMod 2) → ℝ} (hg : IsBent g)
    (hd : d < (C : Set (Fin n → ZMod 2)).hammingMinDist) :
    HasExactBalancedInfluences d (compParityCheck H g) := by
  classical
  rw [hasExactBalancedInfluences_iff]
  refine ⟨isBoolPM_compParityCheck H hg.isBoolPM,
    abs_fourierCoeff_compParityCheck_zero_lt_half hm hsurj hg, fun γ hγ0 hγd ↦ ?_⟩
  have hnotMem : γ ∉ C := fun hγC ↦
    (lt_hammingNorm_of_isParityCheckMatrix hH hd hγ0
      ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH γ).mp hγC)).not_ge hγd
  rw [dirInfluence_compParityCheck hH hsurj hg,
    ite_eq_right_iff.mpr fun hγC ↦ (hnotMem hγC).elim]

/-- Whenever `hammingMinDist C = d + 1`, `compParityCheck H g` fails
`HasBalancedInfluences (d + 1) ε` for every bound `ε ≤ 1 / 2`. -/
theorem not_hasBalancedInfluences_compParityCheck {r n d : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin)
    {g : (Fin r → ZMod 2) → ℝ} (hg : IsBent g)
    (hdist : (C : Set (Fin n → ZMod 2)).hammingMinDist = d + 1) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ HasBalancedInfluences (d + 1) ε (compParityCheck H g) := by
  classical
  have hC : C ≠ ⊥ := by
    rintro rfl; rw [Set.hammingMinDist_eq_zero_of_subsingleton (by simp)] at hdist; omega
  obtain ⟨γ, hγC, hγ0, hγwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hC)
  have hγC' : γ ∈ C := hγC
  change hammingNorm γ = (C : Set (Fin n → ZMod 2)).hammingMinDist at hγwt; rw [hdist] at hγwt
  intro hbal
  have hlt := (hasBalancedInfluences_iff.mp hbal).2.2 γ hγ0 hγwt.le
  rw [dirInfluence_compParityCheck hH hsurj hg,
    ite_eq_left_iff.mpr fun hn ↦ (hn hγC').elim] at hlt
  norm_num at hlt; linarith

/-! ### 4. Binary Hamming Code Instantiation & Errata Counterexamples -/

/-- Canonical coordinate equivalence `Fin (2 ^ r - 1) ≃ TauCeti.NonzeroBitVec r`. -/
noncomputable def finNonzeroBitVecEquiv (r : ℕ) : Fin (2 ^ r - 1) ≃ TauCeti.NonzeroBitVec r :=
  (Fintype.equivFinOfCardEq (TauCeti.card_nonzeroBitVec r)).symm

/-- `TauCeti.binaryHammingCode r` reindexed onto `Fin (2 ^ r - 1)`. -/
noncomputable def finBinaryHammingCode (r : ℕ) : LinearCode (ZMod 2) (Fin (2 ^ r - 1)) :=
  TauCeti.reindex (TauCeti.binaryHammingCode r) (finNonzeroBitVecEquiv r)

/-- Parity-check matrix of `finBinaryHammingCode r` reindexed onto `Fin (2 ^ r - 1)`. -/
noncomputable def finHammingParityMatrix (r : ℕ) : Matrix (Fin r) (Fin (2 ^ r - 1)) (ZMod 2) :=
  (TauCeti.hammingParityCheckMatrix r).submatrix id (finNonzeroBitVecEquiv r)

/-- `finHammingParityMatrix r` is a parity-check matrix for `finBinaryHammingCode r`. -/
theorem isParityCheckMatrix_finBinaryHammingCode (r : ℕ) :
    (finBinaryHammingCode r).IsParityCheckMatrix (finHammingParityMatrix r) := by
  have hchk := (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp
    (TauCeti.isParityCheckMatrix_binaryHammingCode r)
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, finHammingParityMatrix,
    Matrix.checkedBy_submatrix_equiv, hchk, ← TauCeti.reindex_def, finBinaryHammingCode]

/-- Multiplication by `finHammingParityMatrix r` is surjective onto `Fin r → ZMod 2`. -/
theorem surjective_finHammingParityMatrix (r : ℕ) :
    Function.Surjective (finHammingParityMatrix r).mulVecLin := fun y ↦ by
  obtain ⟨x, hx⟩ := TauCeti.hammingParityCheck_surjective r y
  refine ⟨x ∘ finNonzeroBitVecEquiv r, ?_⟩
  rw [Matrix.mulVecLin_apply, finHammingParityMatrix,
    show x ∘ finNonzeroBitVecEquiv r = x ∘ (finNonzeroBitVecEquiv r).symm.symm from rfl,
    Matrix.submatrix_mulVec_equiv, Function.comp_id, ← Matrix.mulVecLin_apply,
    TauCeti.mulVecLin_hammingParityCheckMatrix,
    show (x ∘ (finNonzeroBitVecEquiv r).symm.symm) ∘ (finNonzeroBitVecEquiv r).symm = x
      by ext; simp, hx]

/-- Dimension of `finBinaryHammingCode r` equals `2 ^ r - 1 - r`. -/
theorem finrank_finBinaryHammingCode (r : ℕ) :
    Module.finrank (ZMod 2) (finBinaryHammingCode r) = 2 ^ r - 1 - r := by
  rw [finBinaryHammingCode, TauCeti.finrank_reindex, TauCeti.finrank_binaryHammingCode]

/-- Minimum Hamming distance of `finBinaryHammingCode r` equals `3` for `2 ≤ r`. -/
theorem hammingMinDist_finBinaryHammingCode {r : ℕ} (hr : 2 ≤ r) :
    (finBinaryHammingCode r : Set (Fin (2 ^ r - 1) → ZMod 2)).hammingMinDist = 3 := by
  rw [finBinaryHammingCode, TauCeti.hammingMinDist_reindex,
    TauCeti.hammingMinDist_binaryHammingCode hr]

/-- Composition of `innerProdBool m` with `finHammingParityMatrix (2 * m)`. -/
noncomputable def hammingInnerProdFun (m : ℕ) : (Fin (2 ^ (2 * m) - 1) → ZMod 2) → ℝ :=
  compParityCheck (finHammingParityMatrix (2 * m)) (innerProdBool m)
theorem hammingInnerProdFun_def (m : ℕ) :
    hammingInnerProdFun m =
      compParityCheck (finHammingParityMatrix (2 * m)) (innerProdBool m) := by rfl

/-- Self-convolution of `hammingInnerProdFun m` equals the `[x ∈ finBinaryHammingCode (2 * m)]`
indicator. -/
theorem boolConv_hammingInnerProdFun (m : ℕ) (x : Fin (2 ^ (2 * m) - 1) → ZMod 2) :
    boolConv (hammingInnerProdFun m) (hammingInnerProdFun m) x =
      (by classical exact if x ∈ finBinaryHammingCode (2 * m) then 1 else 0) :=
  boolConv_compParityCheck (isParityCheckMatrix_finBinaryHammingCode (2 * m))
    (surjective_finHammingParityMatrix (2 * m)) (isBent_innerProdBool m) x

/-- For `2 ≤ m`, `hammingInnerProdFun m` satisfies `HasExactBalancedInfluences 2`. -/
theorem hasExactBalancedInfluences_hammingInnerProdFun {m : ℕ} (hm : 2 ≤ m) :
    HasExactBalancedInfluences 2 (hammingInnerProdFun m) := by
  refine hasExactBalancedInfluences_compParityCheck hm
    (isParityCheckMatrix_finBinaryHammingCode (2 * m))
    (surjective_finHammingParityMatrix (2 * m)) (isBent_innerProdBool m) ?_
  rw [hammingMinDist_finBinaryHammingCode (by omega)]; omega

/-- For `1 ≤ m`, `hammingInnerProdFun m` fails `HasBalancedInfluences 3 ε` for all `ε ≤ 1 / 2`. -/
theorem not_hasBalancedInfluences_three_hammingInnerProdFun {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : ε ≤ 1 / 2) : ¬ HasBalancedInfluences 3 ε (hammingInnerProdFun m) :=
  not_hasBalancedInfluences_compParityCheck (isParityCheckMatrix_finBinaryHammingCode (2 * m))
    (surjective_finHammingParityMatrix (2 * m)) (isBent_innerProdBool m)
    (hammingMinDist_finBinaryHammingCode (by omega)) hε

/-- Refutation of the literal `-1 / 1` self-convolution formula whenever `0 ∈ C` and `IsBoolPM f`.
-/
theorem not_boolConv_self_eq_neg_one_ite {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolPM f) :
    ¬ ∀ x : Fin n → ZMod 2, boolConv f f x = (by classical exact if x ∈ C then -1 else 1) := by
  classical
  intro h; have h1 := h 0
  rw [hf.boolConv_self_zero, ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim] at h1; norm_num at h1

/-- At `m = 1` (codimension `2`, on the `[3, 1, 3]` Hamming code),
`|fourierCoeff (hammingInnerProdFun 1) 0| = 1 / 2`. -/
theorem abs_fourierCoeff_hammingInnerProdFun_one_zero :
    |fourierCoeff (hammingInnerProdFun 1) 0| = 1 / 2 := by
  rw [hammingInnerProdFun_def, abs_fourierCoeff_compParityCheck_zero
    (surjective_finHammingParityMatrix 2) (isBent_innerProdBool 1)]; norm_num

/-- Counterexample at codimension `n - k = 2` (`m = 1`): `hammingInnerProdFun 1` violates
`|fourierCoeff f 0| < 1 / 2` and fails `HasBalancedInfluences d ε` for all `d` and `ε`. -/
theorem not_hasBalancedInfluences_hammingInnerProdFun_one (d : ℕ) (ε : ℝ) :
    ¬ HasBalancedInfluences d ε (hammingInnerProdFun 1) := fun h ↦ by
  have hlt := (hasBalancedInfluences_iff.mp h).2.1
  rw [abs_fourierCoeff_hammingInnerProdFun_one_zero] at hlt; linarith

/-! ### 5. Explicit Rank-Separation Family -/

/-- Half-codimension `(d + 3) / 2` of the rank-`d` separation code (`2 ≤ towerHalfCodim d` iff
`1 ≤ d`, and `d + 2 ≤ 2 * towerHalfCodim d` for all `d`). -/
def towerHalfCodim (d : ℕ) : ℕ := (d + 3) / 2
theorem towerHalfCodim_def (d : ℕ) : towerHalfCodim d = (d + 3) / 2 := by rfl

/-- Ambient hypercube dimension `2 * towerHalfCodim d + 1` of the rank-`d` separation family. -/
def towerDim (d : ℕ) : ℕ := 2 * towerHalfCodim d + 1
theorem towerDim_def (d : ℕ) : towerDim d = 2 * towerHalfCodim d + 1 := by rfl

private lemma le_towerDim (d : ℕ) : d + 1 ≤ towerDim d := by
  rw [towerDim_def, towerHalfCodim_def]; omega
private lemma two_le_towerHalfCodim {d : ℕ} (hd : 1 ≤ d) : 2 ≤ towerHalfCodim d := by
  rw [towerHalfCodim_def]; omega

/-- Generator codeword of the rank-`d` repetition-padded code, equal to `1` on `0, ..., d`. -/
def towerGenVec (d : ℕ) : Fin (towerDim d) → ZMod 2 := fun j ↦ if j.val ≤ d then 1 else 0
theorem towerGenVec_def (d : ℕ) :
    towerGenVec d = fun j : Fin (towerDim d) ↦ if j.val ≤ d then 1 else 0 := by rfl
@[simp, grind =] theorem towerGenVec_apply (d : ℕ) (j : Fin (towerDim d)) :
    towerGenVec d j = if j.val ≤ d then 1 else 0 := by rfl

/-- `towerGenVec d` is nonzero for every `d`. -/
theorem towerGenVec_ne_zero (d : ℕ) : towerGenVec d ≠ 0 := fun h ↦ by
  have h0 : towerGenVec d ⟨0, by have := le_towerDim d; omega⟩ = 0 := congrFun h _; simp at h0

/-- `towerGenVec d` has exact Hamming weight `d + 1`. -/
theorem hammingNorm_towerGenVec (d : ℕ) : hammingNorm (towerGenVec d) = d + 1 := by
  rw [hammingNorm]; have hd_le := le_towerDim d
  have hcard : (Finset.univ.filter (fun j : Fin (towerDim d) ↦ towerGenVec d j ≠ 0)).card =
      (Finset.univ : Finset (Fin (d + 1))).card := by
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun k _ ↦
      ⟨⟨k.val, by omega⟩, by simp [Nat.lt_succ_iff.mp k.isLt], rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, towerGenVec_apply] at hj
    by_cases hle : j.val ≤ d <;> [omega; simp [hle] at hj]
  rw [hcard, Finset.card_fin]

/-- Explicit `(2 * towerHalfCodim d) × towerDim d` parity-check matrix whose columns `1..r` form
the identity matrix and whose column `0` enforces `x_1 = ... = x_d = x_0` and
`x_{d+1} = ... = x_r = 0`. -/
def towerParityMatrix (d : ℕ) :
    Matrix (Fin (2 * towerHalfCodim d)) (Fin (towerDim d)) (ZMod 2) :=
  Matrix.of fun (i : Fin (2 * towerHalfCodim d)) (j : Fin (towerDim d)) ↦
    (if j.val = i.val + 1 then 1 else 0) + (if i.val < d ∧ j.val = 0 then 1 else 0)
theorem towerParityMatrix_def (d : ℕ) :
    towerParityMatrix d = Matrix.of fun (i : Fin (2 * towerHalfCodim d)) (j : Fin (towerDim d)) ↦
      (if j.val = i.val + 1 then 1 else 0) + (if i.val < d ∧ j.val = 0 then 1 else 0) := by rfl
@[simp, grind =] theorem towerParityMatrix_apply (d : ℕ) (i : Fin (2 * towerHalfCodim d))
    (j : Fin (towerDim d)) : towerParityMatrix d i j =
      (if j.val = i.val + 1 then 1 else 0) + (if i.val < d ∧ j.val = 0 then 1 else 0) := by rfl

private lemma mulVec_towerParityMatrix_apply (d : ℕ) (x : Fin (towerDim d) → ZMod 2)
    (i : Fin (2 * towerHalfCodim d)) :
    (towerParityMatrix d).mulVec x i = x ⟨i.val + 1, by rw [towerDim_def]; omega⟩ +
      if i.val < d then x ⟨0, by have := le_towerDim d; omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [towerParityMatrix_apply, add_mul]
  rw [Finset.sum_add_distrib]; congr 1
  · let j₁ : Fin (towerDim d) := ⟨i.val + 1, by rw [towerDim_def]; omega⟩
    rw [Fintype.sum_eq_single j₁]; · simp [j₁]
    · exact fun j hj ↦ by simp [show j.val ≠ i.val + 1 from fun hv ↦ hj (Fin.ext hv)]
  · let j₀ : Fin (towerDim d) := ⟨0, by have := le_towerDim d; omega⟩
    rw [Fintype.sum_eq_single j₀]; · by_cases hi : i.val < d <;> simp [j₀, hi]
    · exact fun j hj ↦ by simp [show j.val ≠ 0 from fun hv ↦ hj (Fin.ext hv)]

/-- Multiplication by `towerParityMatrix d` is surjective onto `Fin (2 * towerHalfCodim d) → ZMod 2`
for every `d`. -/
theorem surjective_towerParityMatrix (d : ℕ) :
    Function.Surjective (towerParityMatrix d).mulVecLin := fun y ↦ by
  refine ⟨fun j ↦ if hj : j.val = 0 then 0 else
    y ⟨j.val - 1, by have hj_lt : j.val < 2 * towerHalfCodim d + 1 := j.isLt; omega⟩, ?_⟩
  ext i; rw [Matrix.mulVecLin_apply, mulVec_towerParityMatrix_apply]; simp

/-- The `[towerDim d, 1, d + 1]` binary linear code `ker(towerParityMatrix d)`. -/
def towerCode (d : ℕ) : LinearCode (ZMod 2) (Fin (towerDim d)) :=
  LinearMap.ker (towerParityMatrix d).mulVecLin
theorem towerCode_def (d : ℕ) :
    towerCode d = LinearMap.ker (towerParityMatrix d).mulVecLin := by rfl

/-- `towerParityMatrix d` is a parity-check matrix for `towerCode d`. -/
theorem isParityCheckMatrix_towerCode (d : ℕ) :
    (towerCode d).IsParityCheckMatrix (towerParityMatrix d) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def, towerCode_def]

/-- Membership in `towerCode d` holds iff `x = 0` or `x = towerGenVec d`. -/
theorem mem_towerCode_iff (d : ℕ) {x : Fin (towerDim d) → ZMod 2} :
    x ∈ towerCode d ↔ x = 0 ∨ x = towerGenVec d := by
  let j₀ : Fin (towerDim d) := ⟨0, by have := le_towerDim d; omega⟩
  rw [towerCode_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    have hcoord : ∀ j : Fin (towerDim d), x j = if j.val ≤ d then x j₀ else 0 := fun j ↦ by
      by_cases hj0 : j.val = 0
      · have hjeq : j = j₀ := Fin.ext hj0; subst hjeq; simp [j₀]
      · let i : Fin (2 * towerHalfCodim d) :=
          ⟨j.val - 1, by have hj_lt : j.val < 2 * towerHalfCodim d + 1 := j.isLt; omega⟩
        have hrow : (towerParityMatrix d).mulVec x i = 0 := congrFun hx i
        rw [mulVec_towerParityMatrix_apply,
          show (⟨i.val + 1, by rw [towerDim_def]; omega⟩ : Fin (towerDim d)) = j
            by ext; simp [i]; omega] at hrow
        rw [zmod2_add_eq_zero_iff.mp hrow]
        by_cases hle : j.val ≤ d
        · simp [hle, j₀, show i.val < d by simp [i]; omega]
        · simp [hle, show ¬ (i.val < d) by simp [i]; omega]
    rcases zmod2_eq_zero_or_one (x j₀) with h0 | h1
    · left; ext j; rw [hcoord j, h0]; split_ifs <;> rfl
    · right; ext j; rw [hcoord j, h1, towerGenVec_apply]
  · rintro (rfl | rfl)
    · exact Matrix.mulVec_zero _
    · ext i; rw [mulVec_towerParityMatrix_apply]; simp only [Pi.zero_apply, towerGenVec_apply]
      by_cases hi : i.val < d <;>
        [simp [hi, show i.val + 1 ≤ d by omega]; simp [hi, show ¬ (i.val + 1 ≤ d) by omega]]

/-- `towerCode d` is nontrivial (`≠ ⊥`) for every `d`. -/
theorem towerCode_ne_bot (d : ℕ) : towerCode d ≠ ⊥ := fun hbot ↦ by
  have hmem : towerGenVec d ∈ towerCode d := (mem_towerCode_iff d).mpr (Or.inr rfl)
  rw [hbot, Submodule.mem_bot] at hmem; exact towerGenVec_ne_zero d hmem

/-- `towerCode d` has exact minimum Hamming distance `d + 1` for every `d`. -/
theorem hammingMinDist_towerCode (d : ℕ) :
    (towerCode d : Set (Fin (towerDim d) → ZMod 2)).hammingMinDist = d + 1 := by
  refine le_antisymm ?_ ?_
  · exact (Set.hammingMinDist_le_hammingNorm (towerCode d).zero_mem
      ((mem_towerCode_iff d).mpr (Or.inr rfl)) (towerGenVec_ne_zero d)).trans_eq
      (hammingNorm_towerGenVec d)
  · change d + 1 ≤ ((towerCode d).toAddSubgroup : Set (Fin (towerDim d) → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot (towerCode_ne_bot d))]
    intro x hx hx0
    rcases (mem_towerCode_iff d).mp hx with rfl | rfl <;>
      [exact (hx0 rfl).elim; exact (hammingNorm_towerGenVec d).ge]

/-- Explicit Boolean function `f_d(x) = IP(towerParityMatrix d *ᵥ x)` on `Fin (towerDim d) → ZMod 2`
separating rank-`d` and rank-`(d + 1)` balanced directional influences. -/
def towerBoolFun (d : ℕ) : (Fin (towerDim d) → ZMod 2) → ℝ :=
  compParityCheck (towerParityMatrix d) (innerProdBool (towerHalfCodim d))
theorem towerBoolFun_def (d : ℕ) :
    towerBoolFun d = compParityCheck (towerParityMatrix d) (innerProdBool (towerHalfCodim d)) := by
  rfl

/-- For every `d ≥ 1`, `towerBoolFun d` satisfies `HasExactBalancedInfluences d`. -/
theorem hasExactBalancedInfluences_towerBoolFun {d : ℕ} (hd : 1 ≤ d) :
    HasExactBalancedInfluences d (towerBoolFun d) := by
  refine hasExactBalancedInfluences_compParityCheck (two_le_towerHalfCodim hd)
    (isParityCheckMatrix_towerCode d) (surjective_towerParityMatrix d)
    (isBent_innerProdBool (towerHalfCodim d)) ?_
  rw [hammingMinDist_towerCode d]; omega

/-- For every `d : ℕ` and `ε ≤ 1 / 2`, `towerBoolFun d` fails `HasBalancedInfluences (d + 1) ε`. -/
theorem not_hasBalancedInfluences_succ_towerBoolFun {d : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ HasBalancedInfluences (d + 1) ε (towerBoolFun d) :=
  not_hasBalancedInfluences_compParityCheck (isParityCheckMatrix_towerCode d)
    (surjective_towerParityMatrix d) (isBent_innerProdBool (towerHalfCodim d))
    (hammingMinDist_towerCode d) hε

/-- Strict rank-separation hierarchy: for every `d ≥ 1`, there exists an explicit Boolean function
`f : (Fin n → ZMod 2) → ℝ` satisfying `HasExactBalancedInfluences d f` (`|fourierCoeff f 0| < 1/2`
and rank-`d` error `0`) that fails `HasBalancedInfluences (d + 1) ε f` for every `ε < 1 / 2`. -/
theorem exists_quasirandom_rank_separation (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ),
      HasExactBalancedInfluences d f ∧ ∀ ε < 1 / 2, ¬ HasBalancedInfluences (d + 1) ε f :=
  ⟨towerDim d, towerBoolFun d, hasExactBalancedInfluences_towerBoolFun hd,
    fun _ hε ↦ not_hasBalancedInfluences_succ_towerBoolFun hε.le⟩

/-- Rank-`d` balanced influences cannot uniformly imply rank-`(d + 1)` balanced influences at any
error bound `ε ≤ 1 / 2` for `d ≥ 1`. -/
theorem not_quasiRandomImplies_succ_balancedInfluences {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : ε ≤ 1 / 2) : ¬ ∃ δ > 0, ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℝ),
      HasBalancedInfluences d δ f → HasBalancedInfluences (d + 1) ε f :=
  fun ⟨δ, hδ, himp⟩ ↦ not_hasBalancedInfluences_succ_towerBoolFun hε <| himp (towerBoolFun d) <|
    (hasExactBalancedInfluences_iff_forall_pos.mp (hasExactBalancedInfluences_towerBoolFun hd)) δ hδ

/-! ### 6. Code-Autocorrelation Characterization -/

/-- Predicate asserting that `f : (Fin n → ZMod 2) → ℝ` is `{1, -1}`-valued and its normalized
self-convolution `boolConv f f` equals the indicator `[x ∈ C]` (`1` on `C` and `0` outside `C`). -/
def HasCodeAutocorrelation {n : ℕ} (C : Set (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  by classical exact (IsBoolPM f ∧ ∀ x : Fin n → ZMod 2, boolConv f f x = if x ∈ C then 1 else 0)
theorem hasCodeAutocorrelation_def {n : ℕ} (C : Set (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) : HasCodeAutocorrelation C f =
      (by classical exact (IsBoolPM f ∧
        ∀ x : Fin n → ZMod 2, boolConv f f x = if x ∈ C then 1 else 0)) := by rfl
@[simp, grind =] theorem hasCodeAutocorrelation_iff {n : ℕ} {C : Set (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} : HasCodeAutocorrelation C f ↔
      (by classical exact (IsBoolPM f ∧
        ∀ x : Fin n → ZMod 2, boolConv f f x = if x ∈ C then 1 else 0)) := by exact Iff.rfl

/-- If `HasCodeAutocorrelation C f` holds, then `C` coincides with the translation-period subgroup
`{x | ∀ y, f (y + x) = f y}` of `f`. -/
theorem mem_of_hasCodeAutocorrelation_iff {n : ℕ} {C : Set (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} (hfC : HasCodeAutocorrelation C f) (x : Fin n → ZMod 2) :
    x ∈ C ↔ ∀ y : Fin n → ZMod 2, f (y + x) = f y := by
  classical
  rcases hasCodeAutocorrelation_iff.mp hfC with ⟨hf, hconv⟩
  constructor
  · intro hx y
    have h1 : boolConv f f x = 1 := by rw [hconv x, ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim]
    rw [boolConv_apply, Fintype.expect_eq_sum_div_card] at h1
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := by positivity
    have hsum : (∑ z : Fin n → ZMod 2, f (x + z) * f z) = ∑ _z : Fin n → ZMod 2, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact (div_eq_one_iff_eq hcard_pos.ne').mp h1
    have hzero : (∑ z : Fin n → ZMod 2, (1 - f (x + z) * f z)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have hnn : ∀ z ∈ (Finset.univ : Finset (Fin n → ZMod 2)), 0 ≤ 1 - f (x + z) * f z :=
      fun z _ ↦ by rcases isBoolPM_iff.mp hf (x + z) with hxz | hxz <;>
        rcases isBoolPM_iff.mp hf z with hz | hz <;> simp [hxz, hz]
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero y (Finset.mem_univ y)
    rw [add_comm y x]
    rcases isBoolPM_iff.mp hf (x + y) with hxy | hxy <;>
      rcases isBoolPM_iff.mp hf y with hy | hy <;> simp_all
  · intro hper
    have h1 : boolConv f f x = 1 := by
      rw [boolConv_apply]
      simp_rw [show ∀ y : Fin n → ZMod 2, f (x + y) * f y = 1 from fun y ↦ by
        rw [add_comm x y, hper y, hf.mul_self y], Fintype.expect_one]
    rw [hconv x] at h1
    by_contra hx; rw [ite_eq_right_iff.mpr fun hp ↦ (hx hp).elim] at h1; norm_num at h1

/-- Every binary code `C ⊆ Fin n → ZMod 2` admitting a `{1, -1}`-valued Boolean function `f` with
`boolConv f f x = [x ∈ C]` is necessarily a `ZMod 2`-linear subspace (`TauCeti.LinearCode`). -/
theorem exists_linearCode_of_hasCodeAutocorrelation {n : ℕ} {C : Set (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} (hfC : HasCodeAutocorrelation C f) :
    ∃ L : LinearCode (ZMod 2) (Fin n), (L : Set (Fin n → ZMod 2)) = C :=
  ⟨{ carrier := C
     zero_mem' := (mem_of_hasCodeAutocorrelation_iff hfC 0).mpr fun y ↦ by rw [add_zero]
     add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ (mem_of_hasCodeAutocorrelation_iff hfC (x₁ + x₂)).mpr
       fun y ↦ by rw [← add_assoc, (mem_of_hasCodeAutocorrelation_iff hfC x₂).mp hx₂ (y + x₁),
         (mem_of_hasCodeAutocorrelation_iff hfC x₁).mp hx₁ y]
     smul_mem' := fun c {x} hx ↦ by
       rcases zmod2_eq_zero_or_one c with rfl | rfl
       · simpa using (mem_of_hasCodeAutocorrelation_iff hfC 0).mpr fun y ↦ by rw [add_zero]
       · simpa using hx }, rfl⟩

/-- No nonlinear binary code `C ⊆ Fin n → ZMod 2` admits a `{1, -1}`-valued function `f` satisfying
`HasCodeAutocorrelation C f`. -/
theorem not_hasCodeAutocorrelation_of_nonlinear {n : ℕ} {C : Set (Fin n → ZMod 2)}
    (hnonlin : ¬ ∃ L : LinearCode (ZMod 2) (Fin n), (L : Set (Fin n → ZMod 2)) = C) :
    ¬ ∃ f : (Fin n → ZMod 2) → ℝ, HasCodeAutocorrelation C f :=
  fun ⟨_, hfC⟩ ↦ hnonlin (exists_linearCode_of_hasCodeAutocorrelation hfC)

/-- Classification of Boolean functions with code autocorrelation: for a binary linear code `C`
with surjective `r × n` parity-check matrix `H`, `HasCodeAutocorrelation C f` holds iff `f` factors
as `x ↦ g (H *ᵥ x)` for a bent Boolean function `g : (Fin r → ZMod 2) → ℝ`. -/
theorem hasCodeAutocorrelation_iff_exists_bent {n r : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin)
    (f : (Fin n → ZMod 2) → ℝ) :
    HasCodeAutocorrelation (C : Set (Fin n → ZMod 2)) f ↔
      ∃ g : (Fin r → ZMod 2) → ℝ, IsBent g ∧ ∀ x : Fin n → ZMod 2, f x = g (H.mulVec x) := by
  classical
  constructor
  · intro hfC
    let s : (Fin r → ZMod 2) → (Fin n → ZMod 2) := fun z ↦ Classical.choose (hsurj z)
    have hs : ∀ z : Fin r → ZMod 2, H.mulVec (s z) = z := fun z ↦ Classical.choose_spec (hsurj z)
    let g : (Fin r → ZMod 2) → ℝ := fun z ↦ f (s z)
    have hfg : ∀ x : Fin n → ZMod 2, f x = g (H.mulVec x) := fun x ↦ by
      have hker : H.mulVec (x + s (H.mulVec x)) = 0 := by
        rw [Matrix.mulVec_add, hs (H.mulVec x), pi_zmod2_add_self]
      have hmem : x + s (H.mulVec x) ∈ (C : Set (Fin n → ZMod 2)) :=
        (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH _).mpr hker
      have hper := (mem_of_hasCodeAutocorrelation_iff hfC _).mp hmem (s (H.mulVec x))
      have hcancel : s (H.mulVec x) + (x + s (H.mulVec x)) = x := by
        rw [add_comm x (s (H.mulVec x)), ← add_assoc, pi_zmod2_add_self, zero_add]
      rw [hcancel] at hper; exact hper
    have hf_eq : f = compParityCheck H g := funext hfg
    have hg_pm : IsBoolPM g :=
      isBoolPM_iff.mpr fun z ↦ isBoolPM_iff.mp (hasCodeAutocorrelation_iff.mp hfC).1 (s z)
    have hg_conv : ∀ z : Fin r → ZMod 2, boolConv g g z = if z = 0 then 1 else 0 := fun z ↦ by
      have hpush : boolConv f f (s z) = boolConv g g z := by
        rw [hf_eq, boolConv_apply, boolConv_apply]
        simp_rw [compParityCheck_apply, Matrix.mulVec_add, hs z]
        exact expect_comp_surjective_linearMap H.mulVecLin hsurj (fun η ↦ g (z + η) * g η)
      rw [← hpush, (hasCodeAutocorrelation_iff.mp hfC).2 (s z)]
      have hiff : s z ∈ C ↔ z = 0 := by
        rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH (s z), hs z]
      by_cases hz : z = 0
      · subst hz; simp [hiff.mpr rfl]
      · simp [hz, show s z ∉ C from mt hiff.mp hz]
    exact ⟨g, isBent_iff_boolConv_self.mpr ⟨hg_pm, hg_conv⟩, hfg⟩
  · rintro ⟨g, hg, hfg⟩
    rw [funext hfg, hasCodeAutocorrelation_iff]
    exact ⟨isBoolPM_compParityCheck H hg.isBoolPM,
      fun x ↦ boolConv_compParityCheck hH hsurj hg x⟩

end Papers.arxiv_2209_03573
