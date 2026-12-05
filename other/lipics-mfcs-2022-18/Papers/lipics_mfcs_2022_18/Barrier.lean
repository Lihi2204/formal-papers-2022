/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. S. Bhargav, Sagnik Dutta, Nitin Saxena,
   "Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits",
   lipics-mfcs-2022-18, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_18.MatchedPoly
public import Papers.lipics_mfcs_2022_18.FractionalCost

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof Barrier for Constant-Depth Set-Multilinear Circuits (MFCS 2022 §1, §5)

Formalization of the Section 5 barrier construction of Bhargav–Dutta–Saxena (MFCS 2022):
counterexample to literal Claim 12 without size bounds, repaired Claim 12 (formula and
sum-of-products versions for two-weight words), Lemma 11, Claim 15 (both multi-weight
constructions), and Theorem 3 with a concrete non-vacuity witness.

## Main results

- `Papers.«lipics-mfcs-2022-18».claim12_counterexample`: disproof of literal Claim 12 without
  the size bounds `|S_+| ≤ p_δ`, `|S_-| ≤ n_δ`.
- `Papers.«lipics-mfcs-2022-18».claim12_two_weight_sumOfProd`,
  `Papers.«lipics-mfcs-2022-18».claim12_two_weight_formula`,
  `Papers.«lipics-mfcs-2022-18».claim12_two_weight_general_sumOfProd`,
  `Papers.«lipics-mfcs-2022-18».claim12_two_weight_general`: repaired Claim 12.
- `Papers.«lipics-mfcs-2022-18».lemma11_two_weight_barrier`: Section 5 Lemma 11.
- `Papers.«lipics-mfcs-2022-18».claim15_multiweight_formulas`: Section 5 Claim 15.
- `Papers.«lipics-mfcs-2022-18».theorem3_barrier`,
  `Papers.«lipics-mfcs-2022-18».theorem3_nonvacuity`: Theorem 3 and concrete witness.
-/

public section

namespace Papers.lipics_mfcs_2022_18

open MvPolynomial Cslib.Circuits.Arithmetic

private theorem posWeight_eq {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    posWeight w S = ∑ i ∈ wordPos w ∩ S, (w i).natAbs := rfl
private theorem negWeight_eq {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    negWeight w S = ∑ i ∈ wordNeg w ∩ S, (w i).natAbs := rfl
private theorem effDenom_eq (α R : ℝ) (Δ pΔ δ : ℕ) :
    effDenom α R Δ pΔ δ = if δ = stopDepth α R Δ pΔ + 1 then pΔ else bestDenom α R δ := rfl
private theorem effNum_eq (α R : ℝ) (Δ pΔ nΔ δ : ℕ) :
    effNum α R Δ pΔ nΔ δ = if δ = stopDepth α R Δ pΔ + 1 then nΔ else bestNum α R δ := rfl

/-! ### Claim 12 Counterexample (Missing Size Bounds) -/

section Claim12Counterexample

private theorem relRank_depth_one_unit_word (K : Type*) [Field K] {d N : ℕ}
    (w : Fin d → ℤ) (hw : ∀ i, (w i).natAbs = 1)
    (f : WordVar w ≃ Fin N) {F : SPFormula K N} {S : Finset (Fin d)}
    (hF : F.IsSetMultilinear (fun j => (f.symm j).1) S) (hF1 : F.productDepth ≤ 1) :
    relRank (fun j => (f.symm j).1) (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((S.card : ℝ) / 2)) := by
  have hblk : ∀ i : Fin d, Fintype.card {x : Fin N // (f.symm x).1 = i} = 2 ^ (w i).natAbs := by
    intro i
    have e : {x : Fin N // (f.symm x).1 = i} ≃ {y : WordVar w // y.1 = i} :=
      ⟨fun x => ⟨f.symm x.1, x.2⟩, fun y => ⟨f y.1, by simpa using y.2⟩,
        fun x => Subtype.ext (f.apply_symm_apply x.1),
          fun y => Subtype.ext (f.symm_apply_apply y.1)⟩
    rw [Fintype.card_congr e, Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  have hsmall : ∀ U : Finset (Fin d), U.card ≤ 1 → ∀ g : MvPolynomial (Fin N) K,
      relRank (fun j => (f.symm j).1) (wordPos w ∩ U) (wordNeg w ∩ U) g ≤
        (2 : ℝ) ^ (-((U.card : ℝ) / 2)) := by
    intro U hU g
    rcases U.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa using relRank_le_one (fun j => (f.symm j).1) _ _ g
    · have hUeq : U = {i} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun x hx => Finset.card_le_one.mp hU x hx i hi⟩
      subst hUeq
      refine (relRank_le_two_rpow_abs_sum w hblk {i} g).trans_eq ?_
      have hwi : |(w i : ℝ)| = 1 := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, hw i]; norm_num
      simp [hwi]
  refine SPFormula.relRank_polynomial_le_nodeCount_mul (wordPos w) (wordNeg w) 1
    (fun U => (2 : ℝ) ^ (-((U.card : ℝ) / 2))) (fun _ => by positivity) hsmall ?_ hF hF1
  intro m G T hT hG hGΔ
  rw [SPFormula.polynomial_mul]
  by_cases hzero : ∃ j : Fin m, (G j).polynomial = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, relRank_zero]; positivity
  · push Not at hzero
    have hcard : ∀ j : Fin m, (T j).card ≤ 1 := fun j =>
      ((hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hGΔ j))).resolve_right (hzero j)
    refine (relRank_prod_le_two_rpow (wordPos w) (wordNeg w) Finset.univ T _
      (hT.set_pairwise _) (fun j _ => (hG j).isSetMultilinear_polynomial) (1 / 2 : ℝ)
      fun j _ => (hsmall (T j) (hcard j) _).trans_eq (by congr 1; ring)).trans ?_
    have h1 : (1 : ℝ) ≤ ((SPFormula.mul G).nodeCount : ℝ) := by
      exact_mod_cast Cslib.Circuits.Formula.nodeCount_pos (SPFormula.mul G)
    rw [show -(((Finset.univ.biUnion T).card : ℝ) * (1 / 2)) =
        -(((Finset.univ.biUnion T).card : ℝ) / 2) by ring]
    exact le_mul_of_one_le_left (by positivity) h1

/-- Counterexample showing that the literal statement of Claim 12 (omitting the size bounds
`|S_+| ≤ p_δ` and `|S_-| ≤ n_δ`) fails at `δ = 1`, `S = Finset.univ`. -/
theorem claim12_counterexample (K : Type*) [Field K] :
    ∃ (d Δ k a : ℕ) (w : Fin d → ℤ) (R α : ℝ) (pΔ nΔ δ : ℕ) (S : Finset (Fin d)),
      1 ≤ k ∧ a ≤ k ∧ 2 ≤ Δ ∧ 1 ≤ d ∧ R = (d : ℝ) ^ muExp Δ ∧ 1 < R ∧
      (∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ)) ∧ α = (a : ℝ) / k ∧
      pΔ = (wordPos w).card ∧ nΔ = (wordNeg w).card ∧ (∑ i, w i).natAbs ≤ k ∧
      1 ≤ δ ∧ δ ≤ stopDepth α R Δ pΔ + 1 ∧ (∑ i ∈ S, w i).natAbs ≤ k ∧
      ∀ (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
        (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
        (F : SPFormula K (Fintype.card (WordVar w))),
        F.IsSetMultilinear (fun j => (f.symm j).1) S →
        F.productDepth ≤ δ →
        F.polynomial = rename f (matchedPoly K w S M τ) →
        (S.card : ℝ) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) < (F.nodeCount : ℝ) := by
  let w : Fin 256 → ℤ := fun i => if i.1 < 128 then 1 else -1
  let R : ℝ := (256 : ℝ) ^ muExp 3
  have hmu3 : muExp 3 = (1 : ℝ) / 4 := by
    rw [show muExp 3 = 1 / (fibGap 3 : ℝ) from rfl, fibGap_three]; norm_num
  have hR4 : R = 4 := by
    dsimp [R]; rw [hmu3, show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hw_vals : ∀ i : Fin 256, w i = ((1 : ℕ) : ℤ) ∨ w i = -((1 : ℕ) : ℤ) := fun i => by
    dsimp [w]; split_ifs <;> simp
  have hw_abs : ∀ i : Fin 256, (w i).natAbs = 1 := fun i => by dsimp [w]; split_ifs <;> decide
  have hw_sum : ∑ i : Fin 256, w i = 0 := by
    let w' : Fin (128 + 128) → ℤ := w
    have h1 : ∑ i : Fin 128, w' (Fin.castAdd 128 i) = 128 :=
      (Finset.sum_eq_card_nsmul (b := (1 : ℤ)) fun i _ => by simp [w', w, i.isLt]).trans (by simp)
    have h2 : ∑ i : Fin 128, w' (Fin.natAdd 128 i) = -128 :=
      (Finset.sum_eq_card_nsmul (b := (-1 : ℤ)) fun i _ => by simp [w', w]).trans (by simp)
    change ∑ i : Fin (128 + 128), w' i = 0; rw [Fin.sum_univ_add w', h1, h2]; ring
  refine ⟨256, 3, 1, 1, w, R, 1, (wordPos w).card, (wordNeg w).card, 1, Finset.univ,
    le_rfl, le_rfl, by omega, by omega, rfl, by rw [hR4]; norm_num, hw_vals, by norm_num,
    rfl, rfl, by rw [hw_sum]; norm_num, le_rfl, by omega, by rw [hw_sum]; norm_num, ?_⟩
  intro M τ f F hF hF1 hFP
  have hrel_ub := relRank_depth_one_unit_word K w hw_abs f hF hF1
  have hrel_eq : relRank (fun j => (f.symm j).1) (wordPos w ∩ Finset.univ)
      (wordNeg w ∩ Finset.univ) F.polynomial = 1 := by
    rw [hFP, relRank_rename (blk := Sigma.fst) f (fun x => by simp), relRank_matchedPoly, hw_sum]
    simp
  rw [hrel_eq, Finset.card_univ, Fintype.card_fin] at hrel_ub
  have hpow : (2 : ℝ) ^ (128 : ℕ) ≤ (F.nodeCount : ℝ) := by
    have h128 : ((2 : ℝ) ^ (128 : ℕ)) * (2 : ℝ) ^ (-((256 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
    exact le_of_mul_le_mul_right (h128.trans_le hrel_ub) (Real.rpow_pos_of_pos two_pos _)
  have hlt : ((Finset.univ : Finset (Fin 256)).card : ℝ) ^ 1 *
      (2 : ℝ) ^ (5 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * R) < (2 : ℝ) ^ (128 : ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, hR4,
      show 5 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 4 = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact hlt.trans_le hpow

end Claim12Counterexample

/-! ### Transport Helpers for `SumOfProdDecomp`, Subwords, and Negation -/

section TransportHelpers

private def SumOfProdDecomp.weakenDepth {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ δ' k B : ℕ} {p : MvPolynomial (Fin N) K}
    (hδ : δ ≤ δ') (D : SumOfProdDecomp blk S δ k B p) : SumOfProdDecomp blk S δ' k B p :=
  { D with depth_le := fun a l => (D.depth_le a l).trans hδ }

private theorem image_biUnion_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (t : α → Finset β) (f : β → γ) :
    (s.biUnion t).image f = s.biUnion (fun a => (t a).image f) := by
  ext c; simp only [Finset.mem_image, Finset.mem_biUnion]
  exact ⟨fun ⟨b, ⟨a, ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨b, ⟨a, ha, hb⟩, h⟩⟩

private theorem isSetMultilinear_subst_image {K : Type*} {n m d' d : ℕ}
    {blk' : Fin n → Fin d'} {blk : Fin m → Fin d} (emb : Fin d' ↪ Fin d)
    {g : Fin n → Fin m} (hg : ∀ i, blk (g i) = emb (blk' i))
    {F : SPFormula K n} {U : Finset (Fin d')} (hF : F.IsSetMultilinear blk' U) :
    (SPFormula.subst (fun i => some (g i)) F).IsSetMultilinear blk (U.image emb) := by
  induction hF with
  | input i =>
    rw [SPFormula.subst_input, Option.elim_some, Finset.image_singleton, ← hg i]; exact .input (g i)
  | const a =>
    have hc : SPFormula.subst (fun i => some (g i)) (SPFormula.const a : SPFormula K n) =
        SPFormula.const a :=
      congrArg (Cslib.Circuits.Formula.gate _) (funext fun j : Fin 0 => j.elim0)
    rw [hc, Finset.image_empty]; exact .const a
  | add c F S _ ih => rw [SPFormula.subst_gate]; exact .add c _ _ ih
  | mul F T hT _ ih =>
    rw [SPFormula.subst_gate, image_biUnion_eq]
    exact .mul _ (fun j => (T j).image emb)
      (fun i j hij => (Finset.disjoint_image emb.injective).mpr (hT hij)) ih

private noncomputable def SumOfProdDecomp.mapEmbedding {K : Type*} [CommSemiring K]
    {n m d' d : ℕ} {blk' : Fin n → Fin d'} {blk : Fin m → Fin d} (emb : Fin d' ↪ Fin d)
    (g : Fin n → Fin m) (hg : ∀ i, blk (g i) = emb (blk' i))
    {U : Finset (Fin d')} {δ k B : ℕ} {p : MvPolynomial (Fin n) K}
    (D : SumOfProdDecomp blk' U δ k B p) :
    SumOfProdDecomp blk (U.image emb) δ k B (MvPolynomial.rename g p) where
  arity := D.arity; coeff := D.coeff; parts a l := (D.parts a l).image emb
  factors a l := SPFormula.subst (fun i => some (g i)) (D.factors a l)
  disj a i j hij := (Finset.disjoint_image emb.injective).mpr (D.disj a hij)
  union_eq a := by rw [← image_biUnion_eq, D.union_eq a]
  isSetMultilinear a l := isSetMultilinear_subst_image emb hg (D.isSetMultilinear a l)
  depth_le a l := by rw [SPFormula.productDepth_subst]; exact D.depth_le a l
  nodeCount_sum_le a := by simp only [SPFormula.nodeCount_subst]; exact D.nodeCount_sum_le a
  poly_eq := by
    conv_rhs => rw [← D.poly_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, rename_C, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by
      rw [SPFormula.polynomial_subst, show MvPolynomial.aeval
        (fun i => ((some (g i)).elim 0 X : MvPolynomial (Fin m) K)) = MvPolynomial.rename g from
        MvPolynomial.algHom_ext fun i => by simp]

private theorem matchedPoly_eq_sum_prod (K : Type*) [CommSemiring K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    [DecidablePred (MatchesAssignment M τ)] :
    matchedPoly K w S M τ =
      ∑ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
        if MatchesAssignment M τ c then
          ∏ i : S, (X (c i).1 : MvPolynomial (WordVar w) K)
        else 0 := by
  rw [matchedPoly_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [blockMonomial, MvPolynomial.monomial_sum_one]; rfl
  · rfl

private def finsetMapEquiv {α β : Type*} (e : α ≃ β) (s : Finset α) :
    {x : β // x ∈ s.map e.toEmbedding} ≃ {a : α // a ∈ s} where
  toFun x := ⟨e.symm x.1, by obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp x.2; simpa [← hae] using ha⟩
  invFun a := ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.1)
  right_inv a := Subtype.ext (e.symm_apply_apply a.1)

private def finsetMapComplEquiv {α β : Type*} (e : α ≃ β) (s : Finset α) :
    {a : α // a ∉ s} ≃ {x : β // x ∉ s.map e.toEmbedding} where
  toFun a := ⟨e a.1, fun h => by
    obtain ⟨a', ha', hae⟩ := Finset.mem_map.mp h; exact a.2 (e.injective hae ▸ ha')⟩
  invFun x := ⟨e.symm x.1, fun h =>
    x.2 (Finset.mem_map.mpr ⟨e.symm x.1, h, e.apply_symm_apply x.1⟩)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)

private theorem choiceBit_congr_idx {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) {p q : WordBitIndex w T} (h : p = q) :
    choiceBit hTS c p = choiceBit hTS c q := by subst h; rfl

private theorem blockChoice_val_congr {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) {i j : S} (h : i = j) :
    (c i).1.2.val = (c j).1.2.val := by subst h; rfl

private theorem sum_subword_blocks {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d))
    (eT : Fin T.card ≃ T) (p : ℤ → Prop) [DecidablePred p] :
    ∑ j ∈ wordBlocks (fun j => w (eT j).1) p ∩ Finset.univ, (w (eT j).1).natAbs =
      ∑ i ∈ wordBlocks w p ∩ T, (w i).natAbs := by
  refine Finset.sum_bij (fun j _ => (eT j).1) ?_ (fun _ _ _ _ h => eT.injective (Subtype.ext h))
    ?_ (fun _ _ => rfl)
  · intro j hj; rw [Finset.mem_inter, mem_wordBlocks] at hj ⊢; exact ⟨hj.1, (eT j).2⟩
  · intro i hi; rw [Finset.mem_inter, mem_wordBlocks] at hi
    refine ⟨eT.symm ⟨i, hi.2⟩, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (by simpa using hi.1),
      Finset.mem_univ _⟩, congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi.2⟩)⟩

private noncomputable def bitSubwordEquiv {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d))
    (eT : Fin T.card ≃ T) (p : ℤ → Prop) [DecidablePred p] :
    WordBitIndex (fun j => w (eT j).1) (wordBlocks (fun j => w (eT j).1) p ∩ Finset.univ) ≃
      WordBitIndex w (wordBlocks w p ∩ T) where
  toFun x := ⟨⟨(eT x.1.1).1, Finset.mem_inter.mpr
    ⟨by simpa [mem_wordBlocks] using (Finset.mem_inter.mp x.1.2).1, (eT x.1.1).2⟩⟩, x.2⟩
  invFun y := ⟨⟨eT.symm ⟨y.1.1, (Finset.mem_inter.mp y.1.2).2⟩, Finset.mem_inter.mpr
    ⟨mem_wordBlocks.mpr (by simpa using mem_wordBlocks.mp (Finset.mem_inter.mp y.1.2).1),
      Finset.mem_univ _⟩⟩,
    y.2.cast (congrArg (fun z : T => (w z.1).natAbs)
      (eT.apply_symm_apply ⟨y.1.1, (Finset.mem_inter.mp y.1.2).2⟩).symm)⟩
  left_inv := fun ⟨⟨j, _⟩, _⟩ => by
    have hj' : eT.symm (eT j) = j := eT.symm_apply_apply j
    exact Sigma.ext (Subtype.ext hj') ((Fin.heq_ext_iff (by simp [hj'])).mpr rfl)
  right_inv := fun ⟨⟨i, hi⟩, _⟩ => by
    have hi' : (eT (eT.symm ⟨i, (Finset.mem_inter.mp hi).2⟩)).1 = i :=
      congrArg Subtype.val (eT.apply_symm_apply ⟨i, (Finset.mem_inter.mp hi).2⟩)
    exact Sigma.ext (Subtype.ext hi') ((Fin.heq_ext_iff (by simp)).mpr rfl)

private noncomputable def validMatchingOfSubword {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d))
    (eT : Fin T.card ≃ T) (M' : ValidMatching (fun j => w (eT j).1) Finset.univ) :
    ValidMatching w T :=
  let eP := bitSubwordEquiv w T eT (0 ≤ ·)
  let eN := bitSubwordEquiv w T eT (· < 0)
  { JPos := M'.JPos.map eP.toEmbedding
    JNeg := M'.JNeg.map eN.toEmbedding
    bij := (finsetMapEquiv eP M'.JPos).trans (M'.bij.trans (finsetMapEquiv eN M'.JNeg).symm)
    card_JPos := by
      rw [Finset.card_map, M'.card_JPos]
      exact congrArg₂ min (sum_subword_blocks w T eT (0 ≤ ·)) (sum_subword_blocks w T eT (· < 0)) }

private noncomputable def unmBitsSubwordEquiv {d : ℕ} {w : Fin d → ℤ} {T : Finset (Fin d)}
    (eT : Fin T.card ≃ T) (M' : ValidMatching (fun j => w (eT j).1) Finset.univ) :
    UnmatchedBits M' ≃ UnmatchedBits (validMatchingOfSubword w T eT M') :=
  Equiv.sumCongr (finsetMapComplEquiv (bitSubwordEquiv w T eT (0 ≤ ·)) M'.JPos)
    (finsetMapComplEquiv (bitSubwordEquiv w T eT (· < 0)) M'.JNeg)

private theorem rename_matchedPoly_subword (K : Type*) [CommSemiring K] {d : ℕ}
    (w : Fin d → ℤ) (T : Finset (Fin d)) (eT : Fin T.card ≃ T)
    (M' : ValidMatching (fun j => w (eT j).1) Finset.univ)
    (τ : UnmatchedBits (validMatchingOfSubword w T eT M') → Bool) :
    let w' := fun j => w (eT j).1
    let ι : WordVar w' → WordVar w := fun ⟨j, b⟩ => ⟨(eT j).1, b⟩
    MvPolynomial.rename ι (matchedPoly K w' Finset.univ M' (τ ∘ unmBitsSubwordEquiv eT M')) =
      matchedPoly K w T (validMatchingOfSubword w T eT M') τ := by
  classical
  intro w' ι
  let M := validMatchingOfSubword w T eT M'; let τ' := τ ∘ unmBitsSubwordEquiv eT M'
  let eP := bitSubwordEquiv w T eT (0 ≤ ·); let eN := bitSubwordEquiv w T eT (· < 0)
  let eC : BlockChoice (Sigma.fst : WordVar w' → Fin T.card) Finset.univ ≃
      BlockChoice (Sigma.fst : WordVar w → Fin d) T :=
    { toFun := fun c i => ⟨ι (c ⟨eT.symm i, Finset.mem_univ _⟩).1, by
        have h1 := (c ⟨eT.symm i, Finset.mem_univ _⟩).2
        dsimp [ι]; rw [h1]; exact congrArg Subtype.val (eT.apply_symm_apply i)⟩
      invFun := fun c j => ⟨⟨j.1, (c (eT j.1)).1.2.cast (by rw [(c (eT j.1)).2])⟩, rfl⟩
      left_inv := fun c => by
        funext j; apply Subtype.ext; rcases hcj : (c j).1 with ⟨j1, b1⟩
        have h1' : j1 = j.1 := by simpa [hcj] using (c j).2
        subst h1'; refine Sigma.ext rfl ?_
        have hval : (c ⟨eT.symm (eT j.1), Finset.mem_univ _⟩).1.2.val = b1.val := by
          rw [blockChoice_val_congr c (Subtype.ext (eT.symm_apply_apply j.1)), hcj]
        exact (Fin.heq_ext_iff rfl).mpr (by simpa [ι] using hval)
      right_inv := fun c => by
        funext i; apply Subtype.ext; rcases hci : (c i).1 with ⟨i1, b1⟩
        have hi : i1 = i.1 := by simpa [hci] using (c i).2
        subst hi; have h1 : (eT (eT.symm i)).1 = i.1 := congrArg Subtype.val (eT.apply_symm_apply i)
        refine Sigma.ext h1 ?_
        have hval : (c (eT (eT.symm i))).1.2.val = b1.val := by
          rw [blockChoice_val_congr c (eT.apply_symm_apply i), hci]
        exact (Fin.heq_ext_iff (by dsimp [ι]; rw [h1])).mpr (by simpa [ι] using hval) }
  have hpos : ∀ c (x : WordBitIndex w' (wordPos w' ∩ Finset.univ)),
      choiceBit Finset.inter_subset_right c x = choiceBit Finset.inter_subset_right (eC c) (eP x) :=
    fun c x => congrArg (fun v => Nat.testBit v x.2.val)
      (blockChoice_val_congr c (Subtype.ext (eT.symm_apply_apply x.1.1))).symm
  have hneg : ∀ c (y : WordBitIndex w' (wordNeg w' ∩ Finset.univ)),
      choiceBit Finset.inter_subset_right c y = choiceBit Finset.inter_subset_right (eC c) (eN y) :=
    fun c y => congrArg (fun v => Nat.testBit v y.2.val)
      (blockChoice_val_congr c (Subtype.ext (eT.symm_apply_apply y.1.1))).symm
  have hmatch : ∀ c, MatchesAssignment M' τ' c ↔ MatchesAssignment M τ (eC c) := fun c => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · have h1' := h1 (finsetMapEquiv eP M'.JPos x); rw [hpos, hneg] at h1'
        have hx : eP (finsetMapEquiv eP M'.JPos x).1 = x.1 := eP.apply_symm_apply x.1
        rwa [choiceBit_congr_idx _ _ hx] at h1'
      · have h2' := h2 ((finsetMapComplEquiv eP M'.JPos).symm x); rw [hpos] at h2'
        have hx : eP ((finsetMapComplEquiv eP M'.JPos).symm x).1 = x.1 := eP.apply_symm_apply x.1
        rw [choiceBit_congr_idx _ _ hx] at h2'
        exact h2'.trans (congrArg (fun z => τ (Sum.inl z)) (Subtype.ext (eP.apply_symm_apply x.1)))
      · have h3' := h3 ((finsetMapComplEquiv eN M'.JNeg).symm y); rw [hneg] at h3'
        have hy : eN ((finsetMapComplEquiv eN M'.JNeg).symm y).1 = y.1 := eN.apply_symm_apply y.1
        rw [choiceBit_congr_idx _ _ hy] at h3'
        exact h3'.trans (congrArg (fun z => τ (Sum.inr z)) (Subtype.ext (eN.apply_symm_apply y.1)))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · have h1' := h1 ((finsetMapEquiv eP M'.JPos).symm x); rw [hpos, hneg]
        refine h1'.trans (choiceBit_congr_idx _ _ ?_)
        change eN (M'.bij ((finsetMapEquiv eP M'.JPos) ((finsetMapEquiv eP M'.JPos).symm x))).1 =
          eN (M'.bij x).1; rw [Equiv.apply_symm_apply]
      · rw [hpos]; exact h2 (finsetMapComplEquiv eP M'.JPos x)
      · rw [hneg]; exact h3 (finsetMapComplEquiv eN M'.JNeg y)
  rw [matchedPoly_eq_sum_prod, matchedPoly_eq_sum_prod, map_sum]
  refine Fintype.sum_equiv eC _ _ fun c => ?_
  by_cases hc : MatchesAssignment M' τ' c
  · have hc' : MatchesAssignment M τ (eC c) := (hmatch c).mp hc
    rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd hc' h),
      map_prod]; simp only [rename_X]
    refine Fintype.prod_equiv ((Equiv.subtypeUnivEquiv Finset.mem_univ).trans eT) _ _ fun j => ?_
    exact congrArg (fun k => X (ι (c k).1)) (Subtype.ext (eT.symm_apply_apply j.1).symm)
  · have hc' : ¬ MatchesAssignment M τ (eC c) := fun h => hc ((hmatch c).mpr h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hc'),
      map_zero]

private theorem posWeight_neg_of_ne_zero {d : ℕ} {w : Fin d → ℤ} (hw0 : ∀ i, w i ≠ 0) :
    posWeight (-w) Finset.univ = negWeight w Finset.univ ∧
      negWeight (-w) Finset.univ = posWeight w Finset.univ := by
  constructor <;> (
    rw [posWeight_eq, negWeight_eq]
    refine Finset.sum_congr ?_ (fun i _ => Int.natAbs_neg (w i))
    ext i; simp only [Finset.mem_inter, Finset.mem_univ, and_true, mem_wordBlocks, Pi.neg_apply]
    have := hw0 i; omega)

private def bitPosNegEquiv {d : ℕ} {w : Fin d → ℤ} (hw0 : ∀ i, w i ≠ 0) :
    WordBitIndex (-w) (wordPos (-w) ∩ Finset.univ) ≃ WordBitIndex w (wordNeg w ∩ Finset.univ) where
  toFun x := ⟨⟨x.1.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (by
    have h1 : 0 ≤ -w x.1.1 := mem_wordBlocks.mp (Finset.mem_inter.mp x.1.2).1
    have h2 := hw0 x.1.1; omega), Finset.mem_univ _⟩⟩, x.2.cast (Int.natAbs_neg (w x.1.1))⟩
  invFun y := ⟨⟨y.1.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (by
    have h1 : w y.1.1 < 0 := mem_wordBlocks.mp (Finset.mem_inter.mp y.1.2).1
    change 0 ≤ -w y.1.1; omega), Finset.mem_univ _⟩⟩, y.2.cast (Int.natAbs_neg (w y.1.1)).symm⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => Sigma.ext rfl (by simp)
  right_inv := fun ⟨⟨_, _⟩, _⟩ => Sigma.ext rfl (by simp)

private def bitNegPosEquiv {d : ℕ} {w : Fin d → ℤ} (hw0 : ∀ i, w i ≠ 0) :
    WordBitIndex (-w) (wordNeg (-w) ∩ Finset.univ) ≃ WordBitIndex w (wordPos w ∩ Finset.univ) where
  toFun x := ⟨⟨x.1.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (by
    have h1 : -w x.1.1 < 0 := mem_wordBlocks.mp (Finset.mem_inter.mp x.1.2).1; omega),
    Finset.mem_univ _⟩⟩, x.2.cast (Int.natAbs_neg (w x.1.1))⟩
  invFun y := ⟨⟨y.1.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (by
    have h1 : 0 ≤ w y.1.1 := mem_wordBlocks.mp (Finset.mem_inter.mp y.1.2).1
    have h2 := hw0 y.1.1; change -w y.1.1 < 0; omega), Finset.mem_univ _⟩⟩,
    y.2.cast (Int.natAbs_neg (w y.1.1)).symm⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => Sigma.ext rfl (by simp)
  right_inv := fun ⟨⟨_, _⟩, _⟩ => Sigma.ext rfl (by simp)

private noncomputable def validMatchingOfNeg {d : ℕ} {w : Fin d → ℤ} (hw0 : ∀ i, w i ≠ 0)
    (M' : ValidMatching (-w) Finset.univ) : ValidMatching w Finset.univ :=
  let eP := bitNegPosEquiv hw0; let eN := bitPosNegEquiv hw0
  { JPos := M'.JNeg.map eP.toEmbedding
    JNeg := M'.JPos.map eN.toEmbedding
    bij := (finsetMapEquiv eP M'.JNeg).trans (M'.bij.symm.trans (finsetMapEquiv eN M'.JPos).symm)
    card_JPos := by
      rw [Finset.card_map, M'.card_JNeg, (posWeight_neg_of_ne_zero hw0).1,
        (posWeight_neg_of_ne_zero hw0).2, min_comm] }

private noncomputable def unmBitsNegEquiv {d : ℕ} {w : Fin d → ℤ} (hw0 : ∀ i, w i ≠ 0)
    (M' : ValidMatching (-w) Finset.univ) :
    UnmatchedBits M' ≃ UnmatchedBits (validMatchingOfNeg hw0 M') :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (finsetMapComplEquiv (bitNegPosEquiv hw0) M'.JNeg)
    (finsetMapComplEquiv (bitPosNegEquiv hw0) M'.JPos))

private def wordVarNegEquiv {d : ℕ} (w : Fin d → ℤ) : WordVar (-w) ≃ WordVar w where
  toFun x := ⟨x.1, x.2.cast (by simp [Int.natAbs_neg])⟩
  invFun y := ⟨y.1, y.2.cast (by simp [Int.natAbs_neg])⟩
  left_inv := fun ⟨_, _⟩ => Sigma.ext rfl (by simp)
  right_inv := fun ⟨_, _⟩ => Sigma.ext rfl (by simp)

private theorem rename_matchedPoly_neg (K : Type*) [CommSemiring K] {d : ℕ} {w : Fin d → ℤ}
    (hw0 : ∀ i, w i ≠ 0) (M' : ValidMatching (-w) Finset.univ)
    (τ : UnmatchedBits (validMatchingOfNeg hw0 M') → Bool) :
    MvPolynomial.rename (wordVarNegEquiv w)
      (matchedPoly K (-w) Finset.univ M' (τ ∘ unmBitsNegEquiv hw0 M')) =
      matchedPoly K w Finset.univ (validMatchingOfNeg hw0 M') τ := by
  classical
  let M := validMatchingOfNeg hw0 M'; let τ' := τ ∘ unmBitsNegEquiv hw0 M'
  let ePN := bitPosNegEquiv hw0; let eNP := bitNegPosEquiv hw0
  let eC : BlockChoice (Sigma.fst : WordVar (-w) → Fin d) Finset.univ ≃
      BlockChoice (Sigma.fst : WordVar w → Fin d) Finset.univ :=
    ⟨fun c i => ⟨wordVarNegEquiv w (c i).1, (c i).2⟩,
      fun c i => ⟨(wordVarNegEquiv w).symm (c i).1, (c i).2⟩,
      fun c => by funext i; exact Subtype.ext ((wordVarNegEquiv w).symm_apply_apply _),
      fun c => by funext i; exact Subtype.ext ((wordVarNegEquiv w).apply_symm_apply _)⟩
  have hpos : ∀ c (x : WordBitIndex (-w) (wordPos (-w) ∩ Finset.univ)),
      choiceBit Finset.inter_subset_right c x =
        choiceBit Finset.inter_subset_right (eC c) (ePN x) :=
    fun _ _ => rfl
  have hneg : ∀ c (y : WordBitIndex (-w) (wordNeg (-w) ∩ Finset.univ)),
      choiceBit Finset.inter_subset_right c y =
        choiceBit Finset.inter_subset_right (eC c) (eNP y) :=
    fun _ _ => rfl
  have hmatch : ∀ c, MatchesAssignment M' τ' c ↔ MatchesAssignment M τ (eC c) := fun c => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · let y' := finsetMapEquiv eNP M'.JNeg x
        have h1' := h1 (M'.bij.symm y'); rw [hpos, hneg] at h1'
        have hx1 : eNP (M'.bij (M'.bij.symm y')).1 = x.1 := by
          rw [Equiv.apply_symm_apply]; exact eNP.apply_symm_apply x.1
        rw [choiceBit_congr_idx _ _ hx1] at h1'; exact h1'.symm
      · have h3' := h3 ((finsetMapComplEquiv eNP M'.JNeg).symm x); rw [hneg] at h3'
        have hx : eNP ((finsetMapComplEquiv eNP M'.JNeg).symm x).1 = x.1 := eNP.apply_symm_apply x.1
        rw [choiceBit_congr_idx _ _ hx] at h3'
        exact h3'.trans (congrArg (fun z => τ (Sum.inl z)) (Subtype.ext (eNP.apply_symm_apply x.1)))
      · have h2' := h2 ((finsetMapComplEquiv ePN M'.JPos).symm y); rw [hpos] at h2'
        have hy : ePN ((finsetMapComplEquiv ePN M'.JPos).symm y).1 = y.1 := ePN.apply_symm_apply y.1
        rw [choiceBit_congr_idx _ _ hy] at h2'
        exact h2'.trans (congrArg (fun z => τ (Sum.inr z)) (Subtype.ext (ePN.apply_symm_apply y.1)))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · have h1' := h1 ((finsetMapEquiv eNP M'.JNeg).symm (M'.bij x)); rw [hpos, hneg]
        refine (choiceBit_congr_idx _ _ ?_).trans h1'.symm
        change ePN x.1 = ePN (M'.bij.symm ((finsetMapEquiv eNP M'.JNeg)
          ((finsetMapEquiv eNP M'.JNeg).symm (M'.bij x)))).1
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      · rw [hpos]; exact h3 (finsetMapComplEquiv ePN M'.JPos x)
      · rw [hneg]; exact h2 (finsetMapComplEquiv eNP M'.JNeg y)
  rw [matchedPoly_eq_sum_prod, matchedPoly_eq_sum_prod, map_sum]
  refine Fintype.sum_equiv eC _ _ fun c => ?_
  by_cases hc : MatchesAssignment M' τ' c
  · have hc' : MatchesAssignment M τ (eC c) := (hmatch c).mp hc
    rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd hc' h),
      map_prod]; simp only [rename_X]; rfl
  · have hc' : ¬ MatchesAssignment M τ (eC c) := fun h => hc ((hmatch c).mpr h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hc'),
      map_zero]

end TransportHelpers

/-! ### Section 5: Repaired Claim 12 (Two-Weight Barrier Formulas) -/

section Claim12

private theorem sum_pow_le_pow_sum {r e : ℕ} (he : 1 ≤ e) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i : Fin r, (a i) ^ e ≤ (∑ i : Fin r, a i) ^ e := by
  have hle : ∀ i : Fin r, a i ≤ ∑ j : Fin r, a j := fun i =>
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  calc ∑ i : Fin r, (a i) ^ e
      = ∑ i : Fin r, a i * (a i) ^ (e - 1) := Finset.sum_congr rfl fun i _ => by
          rw [← pow_succ', Nat.sub_add_cancel he]
    _ ≤ ∑ i : Fin r, a i * (∑ j : Fin r, a j) ^ (e - 1) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha i) (hle i) _) (ha i)
    _ = (∑ i : Fin r, a i) * (∑ j : Fin r, a j) ^ (e - 1) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin r, a i) ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]

private theorem sop_nodeCount_bound {s k δ t B : ℕ} {R : ℝ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (hR : 1 ≤ R) (hδ : 1 ≤ δ)
    (ht : (t : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R))
    (hB : (B : ℝ) ≤ (s : ℝ) ^ (max (δ - 1) 1) *
      (2 : ℝ) ^ (5 * (k : ℝ) * ((δ - 1 : ℕ) : ℝ) * R)) :
    (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ)) ≤ (s : ℝ) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) * R := by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) := Real.one_le_rpow one_le_two (by positivity)
  have hstep1 : (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ)) ≤
      (2 : ℝ) ^ (4 * (k : ℝ) * R) * (2 + (B : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ 1 + (B : ℝ) by positivity]
  by_cases hδ1 : δ = 1
  · subst hδ1
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one,
      max_eq_right (Nat.zero_le 1), pow_one, Nat.cast_one] at hB ⊢
    calc (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ))
        ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) * (2 * (s : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = (s : ℝ) * (2 : ℝ) ^ (4 * (k : ℝ) * R + 1) := by
          rw [Real.rpow_add two_pos, Real.rpow_one]; ring
      _ ≤ (s : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) * R) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
  · rw [max_eq_left (by omega : 1 ≤ δ - 1)] at hB
    set M := (s : ℝ) ^ (δ - 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((δ - 1 : ℕ) : ℝ) * R)
    have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_rpow one_le_two (by positivity))
    have hδ_cast : ((δ : ℕ) : ℝ) = ((δ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show δ = δ - 1 + 1 by omega)
    calc (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ))
        ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) * (2 * (s : ℝ) * M) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      _ = ((s : ℝ) * (s : ℝ) ^ (δ - 1)) *
          ((2 : ℝ) ^ (4 * (k : ℝ) * R + 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((δ - 1 : ℕ) : ℝ) * R)) := by
          rw [Real.rpow_add two_pos, Real.rpow_one]; dsimp [M]; ring
      _ = (s : ℝ) ^ δ * (2 : ℝ) ^ (4 * (k : ℝ) * R + 1 + 5 * (k : ℝ) * ((δ - 1 : ℕ) : ℝ) * R) := by
          rw [show (s : ℝ) * (s : ℝ) ^ (δ - 1) = (s : ℝ) ^ δ by
                conv_rhs => rw [show δ = 1 + (δ - 1) by omega, pow_add, pow_one],
            ← Real.rpow_add two_pos]
      _ ≤ (s : ℝ) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [hδ_cast]; linarith)) (by positivity)

private theorem one_le_R_of_muExp {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) :
    (1 : ℝ) ≤ (d : ℝ) ^ muExp Δ :=
  Real.one_le_rpow (by exact_mod_cast hd) (muExp_pos hΔ).le

private theorem min_weight_le_of_not_big {d Δ k : ℕ} {w : Fin d → ℤ} {R : ℝ}
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hRdef : R = (d : ℝ) ^ muExp Δ)
    (hwi : ∀ i, (w i).natAbs ≤ k) (S : Finset (Fin d)) (hnot : ¬(2 ≤ Δ ∧ 1 < R)) :
    ((min (posWeight w S) (negWeight w S) : ℕ) : ℝ) ≤ 4 * (k : ℝ) * R := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hR1 : (1 : ℝ) ≤ R := hRdef ▸ one_le_R_of_muExp hd hΔ
  have hpos_le : (posWeight w S : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    have hnat : posWeight w S ≤ d * k := by
      rw [posWeight_eq]
      calc ∑ i ∈ wordPos w ∩ S, (w i).natAbs
          ≤ ∑ _i ∈ wordPos w ∩ S, k := Finset.sum_le_sum fun i _ => hwi i
        _ ≤ d * k := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right k
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
    exact_mod_cast hnat
  have hmin_le : ((min (posWeight w S) (negWeight w S) : ℕ) : ℝ) ≤ (posWeight w S : ℝ) := by
    exact_mod_cast min_le_left _ _
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    have hmu1 : muExp 1 = 1 := by
      rw [show muExp 1 = 1 / (fibGap 1 : ℝ) from rfl, fibGap_one]; norm_num
    have hRd : R = (d : ℝ) := by rw [hRdef, hmu1, Real.rpow_one]
    nlinarith
  · have hd1 : d = 1 := by
      by_contra hne
      exact hnot ⟨by omega, hRdef ▸ Real.one_lt_rpow (by exact_mod_cast (show 1 < d by omega))
        (muExp_pos hΔ)⟩
    have hS1 : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (by simp [hd1])
    have hmin0 : min (posWeight w S) (negWeight w S) = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp [posWeight_eq]
      · have hsub : ∀ j ∈ S, j = i := fun j hj => Finset.card_le_one.mp hS1 j hj i hi
        by_cases hw0 : 0 ≤ w i
        · have hneg : wordNeg w ∩ S = ∅ := by
            ext j; simp only [Finset.mem_inter, mem_wordBlocks, Finset.notMem_empty, iff_false,
              not_and]; intro hj hjS; rw [hsub j hjS] at hj; omega
          rw [negWeight_eq, hneg, Finset.sum_empty, Nat.min_zero]
        · have hpos : wordPos w ∩ S = ∅ := by
            ext j; simp only [Finset.mem_inter, mem_wordBlocks, Finset.notMem_empty, iff_false,
              not_and]; intro hj hjS; rw [hsub j hjS] at hj; omega
          rw [posWeight_eq, hpos, Finset.sum_empty, Nat.zero_min]
    rw [hmin0, Nat.cast_zero]; positivity

private theorem base_min_weight_le {d Δ k a pΔ : ℕ} {w : Fin d → ℤ} {R α : ℝ}
    (hk : 1 ≤ k) (ha : a ≤ k) (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hRdef : R = (d : ℝ) ^ muExp Δ) (hpΔ : pΔ = (wordPos w).card)
    {S : Finset (Fin d)} (hSpos : (wordPos w ∩ S).card ≤ effDenom α R Δ pΔ 1) :
    ((min (posWeight w S) (negWeight w S) : ℕ) : ℝ) ≤ 4 * (k : ℝ) * R := by
  by_cases hbig : 2 ≤ Δ ∧ 1 < R
  · have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hR1 : (1 : ℝ) ≤ R := hRdef ▸ one_le_R_of_muExp hd hΔ
    have hpos_le : (posWeight w S : ℝ) ≤ ((wordPos w ∩ S).card : ℝ) * (k : ℝ) := by
      have hnat : posWeight w S ≤ (wordPos w ∩ S).card * k := by
        rw [posWeight_eq]
        calc ∑ i ∈ wordPos w ∩ S, (w i).natAbs
            ≤ ∑ _i ∈ wordPos w ∩ S, k := Finset.sum_le_sum fun i hi => by
                have h0 : 0 ≤ w i := mem_wordBlocks.mp (Finset.mem_inter.mp hi).1
                rcases hw i with h | h <;> [simpa [h] using ha; omega]
          _ = (wordPos w ∩ S).card * k := by simp
      exact_mod_cast hnat
    have hmin_le : ((min (posWeight w S) (negWeight w S) : ℕ) : ℝ) ≤ (posWeight w S : ℝ) := by
      exact_mod_cast min_le_left (posWeight w S) (negWeight w S)
    have hpΔ_le : pΔ ≤ d := hpΔ ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have htop := fracCost_top_le (α := α) hd hbig.1 hRdef hbig.2 hpΔ_le
    by_cases hstop0 : stopDepth α R Δ pΔ = 0
    · have heff : effDenom α R Δ pΔ 1 = pΔ := by simp [effDenom_eq, hstop0]
      have hp_le : (pΔ : ℝ) ≤ 2 * R := by
        have := htop.2.2; rw [hstop0, fracCost_zero, one_mul] at this; exact this
      have hSpos' : ((wordPos w ∩ S).card : ℝ) ≤ (pΔ : ℝ) := by exact_mod_cast (heff ▸ hSpos)
      nlinarith
    · have heff : effDenom α R Δ pΔ 1 = bestDenom α R 1 := by
        simp only [effDenom_eq, ite_eq_right_iff]; intro h; omega
      have hbd : (bestDenom α R 1 : ℝ) < R := by
        simpa [fracCost_zero] using
          bestDenom_lt_div (α := α) hbig.2 (δ := 0) (by rw [fracCost_zero]; exact one_pos)
      have hSpos' : ((wordPos w ∩ S).card : ℝ) ≤ (bestDenom α R 1 : ℝ) := by
        exact_mod_cast (heff ▸ hSpos)
      nlinarith
  · exact min_weight_le_of_not_big hΔ hd hRdef
      (fun i => by rcases hw i with h | h <;> [simpa [h] using ha; simp [h]]) S hbig

/-- **Repaired Claim 12 (sum-of-products form)**: for every valid depth `1 ≤ δ ≤ Δ' + 1` and every
subset `S` respecting `|w_S| ≤ k`, `|S_+| ≤ p_δ`, `|S_-| ≤ n_δ`, there is a valid matching `M`
whose matched polynomials admit a `SumOfProdDecomp` of depth `δ - 1` with at most `2^{4 k R}`
summands and child-sum at most `max(|S|, 1)^{max(δ-1, 1)} · 2^{5 k (δ - 1) R}`. -/
theorem claim12_two_weight_sumOfProd (K : Type*) [Field K] {d Δ k a : ℕ} {w : Fin d → ℤ}
    (hk : 1 ≤ k) (ha : a ≤ k) (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    {R α : ℝ} (hRdef : R = (d : ℝ) ^ muExp Δ) (hα : α = (a : ℝ) / k)
    {pΔ nΔ : ℕ} (hpΔ : pΔ = (wordPos w).card)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδ2 : (2 ≤ Δ ∧ 1 < R ∧ δ ≤ stopDepth α R Δ pΔ + 1) ∨ δ = 1)
    {S : Finset (Fin d)} (hSsum : (∑ i ∈ S, w i).natAbs ≤ k)
    (hSpos : (wordPos w ∩ S).card ≤ effDenom α R Δ pΔ δ)
    (hSneg : (wordNeg w ∩ S).card ≤ effNum α R Δ pΔ nΔ δ) :
    ∃ (M : ValidMatching w S) (t B : ℕ),
      (t : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) ∧
      (B : ℝ) ≤ (max (S.card : ℝ) 1) ^ (max (δ - 1) 1) *
        (2 : ℝ) ^ (5 * (k : ℝ) * ((δ - 1 : ℕ) : ℝ) * R) ∧
      ∀ τ : UnmatchedBits M → Bool,
        Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) S (δ - 1) t B
          (rename f (matchedPoly K w S M τ))) := by
  classical
  have hR1 : (1 : ℝ) ≤ R := hRdef ▸ one_le_R_of_muExp hd hΔ
  induction δ, hδ1 using Nat.le_induction generalizing S with
  | base =>
    let M : ValidMatching w S := Classical.choice (ValidMatching.nonempty w S)
    refine ⟨M, 2 ^ min (posWeight w S) (negWeight w S), S.card, ?_, ?_,
      fun τ => sumOfProdDecomp_depth_one K w S M τ f⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (base_min_weight_le (α := α) hk ha hw hΔ hd hRdef hpΔ hSpos)
    · simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one,
        max_eq_right (Nat.zero_le 1), pow_one]
      exact le_max_left (S.card : ℝ) 1
  | succ δ hδ1 ih =>
    have hbig : 2 ≤ Δ ∧ 1 < R ∧ δ + 1 ≤ stopDepth α R Δ pΔ + 1 := by
      rcases hδ2 with h | h <;> [exact h; omega]
    by_cases hS1 : S.card ≤ 1
    · let M : ValidMatching w S := Classical.choice (ValidMatching.nonempty w S)
      refine ⟨M, 1, 1, ?_, ?_, fun τ => ?_⟩
      · simpa using Real.one_le_rpow one_le_two (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) * R)
      · simp only [Nat.add_sub_cancel, Nat.cast_one]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
          (Real.one_le_rpow one_le_two (by positivity))
      · obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := exists_formula_matchedPoly_card_le_one K w S M τ f hS1
        rw [Nat.add_sub_cancel, ← hFp]
        exact ⟨SumOfProdDecomp.ofFormula F hFsm (hFd ▸ Nat.zero_le δ) hFn.le⟩
    · obtain ⟨r, P, hdisj, hunion, hne, hbd, hsumP, hwt7, _⟩ :=
        claim13_partition hk ha hw hbig.1 hd hRdef hbig.2.1 hα hpΔ (nΔ := nΔ)
          (by omega) hbig.2.2 hSsum hSpos
      have hsub_ex : ∀ i : Fin r, ∃ (Mi : ValidMatching w (P i)) (Bi : ℕ),
          (Bi : ℝ) ≤ ((P i).card : ℝ) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) ∧
          ∀ τi : UnmatchedBits Mi → Bool, ∃ G : SPFormula K (Fintype.card (WordVar w)),
            G.IsSetMultilinear (fun j => (f.symm j).1) (P i) ∧ G.productDepth ≤ δ ∧
            G.nodeCount ≤ Bi ∧ G.polynomial = rename f (matchedPoly K w (P i) Mi τi) := by
        intro i
        have hPi1 : 1 ≤ (P i).card := (hne i).card_pos
        by_cases hcard1 : (P i).card ≤ 1
        · let Mi : ValidMatching w (P i) := Classical.choice (ValidMatching.nonempty w (P i))
          refine ⟨Mi, 1, ?_, fun τi => ?_⟩
          · rw [Nat.cast_one]
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hPi1))
              (Real.one_le_rpow one_le_two (by positivity))
          · obtain ⟨G, hGsm, hGd, hGn, hGp⟩ :=
              exists_formula_matchedPoly_card_le_one K w (P i) Mi τi f hcard1
            exact ⟨G, hGsm, hGd ▸ Nat.zero_le δ, hGn.le, hGp⟩
        · have hPbd : (wordPos w ∩ P i).card ≤ effDenom α R Δ pΔ δ ∧
              (wordNeg w ∩ P i).card ≤ effNum α R Δ pΔ nΔ δ := by
            rcases hbd i with h | h <;> [simpa using h; omega]
          obtain ⟨Mi, ti, Bi', hti, hBi', hDi⟩ := ih
            (Or.inl ⟨hbig.1, hbig.2.1, by omega⟩) (hsumP i) hPbd.1 hPbd.2
          refine ⟨Mi, 1 + ti * (1 + Bi'), ?_, fun τi => ?_⟩
          · rw [max_eq_left (by exact_mod_cast hPi1 : (1 : ℝ) ≤ ((P i).card : ℝ))] at hBi'
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
              sop_nodeCount_bound (by omega) hk hR1 hδ1 hti hBi'
          · obtain ⟨D⟩ := hDi τi
            exact ⟨D.toSPFormula, D.isSetMultilinear_toSPFormula,
              by have := D.productDepth_toSPFormula_le; omega,
              D.nodeCount_toSPFormula_le, D.polynomial_toSPFormula⟩
      choose Ms Bs hBs hsub using hsub_ex
      obtain ⟨M, m, hm, hD⟩ := sumOfProdDecomp_combine K w S P hdisj hunion Ms f Bs hsub
      refine ⟨M, 2 ^ m, ∑ i : Fin r, Bs i, ?_, ?_, by simpa using hD⟩
      · have hm' : 2 * (m : ℝ) ≤ ∑ i : Fin r, ((∑ j ∈ P i, w j).natAbs : ℝ) := by exact_mod_cast hm
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) * R by positivity])
      · simp only [Nat.add_sub_cancel, max_eq_left hδ1,
          max_eq_left (by exact_mod_cast (by omega : 1 ≤ S.card) : (1 : ℝ) ≤ (S.card : ℝ))]
        have hsum_card : ∑ i : Fin r, ((P i).card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion (hdisj.set_pairwise _)).symm.trans
            (congrArg Finset.card hunion)
        calc ((∑ i : Fin r, Bs i : ℕ) : ℝ)
            = ∑ i : Fin r, (Bs i : ℝ) := by push_cast; rfl
          _ ≤ (∑ i : Fin r, ((P i).card : ℝ) ^ δ) * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hBs i
          _ ≤ (S.card : ℝ) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) := mul_le_mul_of_nonneg_right
              (hsum_card ▸ sum_pow_le_pow_sum hδ1 (fun i => ((P i).card : ℝ))
                (fun _ => Nat.cast_nonneg _)) (by positivity)

/-- **Repaired Claim 12 (formula form)**: for every `1 ≤ δ ≤ Δ' + 1` (or `δ = 1` when `Δ = 1`
or `R ≤ 1`) and every subset `S` with `|w_S| ≤ k`, `|S_+| ≤ p_δ`, `|S_-| ≤ n_δ`, there is a
valid matching `M` whose matched polynomials have set-multilinear formulas of product-depth `≤ δ`
and node count at most `max(|S|, 1)^δ · 2^{5 k δ R}`. -/
theorem claim12_two_weight_formula (K : Type*) [Field K] {d Δ k a : ℕ} {w : Fin d → ℤ}
    (hk : 1 ≤ k) (ha : a ≤ k) (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    {R α : ℝ} (hRdef : R = (d : ℝ) ^ muExp Δ) (hα : α = (a : ℝ) / k)
    {pΔ nΔ : ℕ} (hpΔ : pΔ = (wordPos w).card)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδ2 : (2 ≤ Δ ∧ 1 < R ∧ δ ≤ stopDepth α R Δ pΔ + 1) ∨ δ = 1)
    {S : Finset (Fin d)} (hSsum : (∑ i ∈ S, w i).natAbs ≤ k)
    (hSpos : (wordPos w ∩ S).card ≤ effDenom α R Δ pΔ δ)
    (hSneg : (wordNeg w ∩ S).card ≤ effNum α R Δ pΔ nΔ δ) :
    ∃ M : ValidMatching w S, ∀ τ : UnmatchedBits M → Bool,
      ∃ F : SPFormula K (Fintype.card (WordVar w)),
        F.IsSetMultilinear (fun j => (f.symm j).1) S ∧ F.productDepth ≤ δ ∧
        (F.nodeCount : ℝ) ≤ (max (S.card : ℝ) 1) ^ δ * (2 : ℝ) ^ (5 * (k : ℝ) * (δ : ℝ) * R) ∧
        F.polynomial = rename f (matchedPoly K w S M τ) := by
  have hR1 : (1 : ℝ) ≤ R := hRdef ▸ one_le_R_of_muExp hd hΔ
  by_cases hS1 : S.card ≤ 1
  · let M : ValidMatching w S := Classical.choice (ValidMatching.nonempty w S)
    refine ⟨M, fun τ => ?_⟩
    obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := exists_formula_matchedPoly_card_le_one K w S M τ f hS1
    refine ⟨F, hFsm, hFd ▸ Nat.zero_le δ, ?_, hFp⟩
    rw [hFn, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
      (Real.one_le_rpow one_le_two (by positivity))
  · obtain ⟨M, t, B, ht, hB, hD⟩ := claim12_two_weight_sumOfProd K hk ha hw hΔ hd hRdef hα hpΔ
      f hδ1 hδ2 hSsum hSpos hSneg
    refine ⟨M, fun τ => ?_⟩
    obtain ⟨D⟩ := hD τ
    refine ⟨D.toSPFormula, D.isSetMultilinear_toSPFormula, ?_, ?_, D.polynomial_toSPFormula⟩
    · have := D.productDepth_toSPFormula_le; omega
    · rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ S.card) : (1 : ℝ) ≤ (S.card : ℝ))] at hB ⊢
      exact (by exact_mod_cast D.nodeCount_toSPFormula_le :
        (D.toSPFormula.nodeCount : ℝ) ≤ (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ))).trans
        (sop_nodeCount_bound (by omega) hk hR1 hδ1 ht hB)

private theorem claim12_two_weight_le_sumOfProd (K : Type*) [Field K] {d Δ k a b : ℕ}
    {w : Fin d → ℤ} (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hab : a ≤ b) (hb : b ≤ k)
    (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(b : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hwsum : (∑ i, w i).natAbs ≤ b)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    let R := (d : ℝ) ^ muExp Δ
    ∃ (M : ValidMatching w Finset.univ) (t B : ℕ),
      (t : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) ∧
      (B : ℝ) ≤ (d : ℝ) ^ (max (Δ - 1) 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) ∧
      ∀ τ : UnmatchedBits M → Bool,
        Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) Finset.univ (Δ - 1) t B
          (rename f (matchedPoly K w Finset.univ M τ))) := by
  intro R
  have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
  by_cases hbig : 2 ≤ Δ ∧ 1 < R
  · let α : ℝ := (a : ℝ) / b; let pΔ := (wordPos w).card; let nΔ := (wordNeg w).card
    have hpΔ_le : pΔ ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    let δ : ℕ := stopDepth α R Δ pΔ + 1
    have hδΔ : δ ≤ Δ := by
      have hlt := (stopDepth_lt (α := α) hd hbig.1 (R := R) rfl hbig.2 hpΔ_le).1
      dsimp [δ]; omega
    have hSpos : (wordPos w ∩ Finset.univ).card ≤ effDenom α R Δ pΔ δ := by
      rw [effDenom_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.inter_univ]
    have hSneg : (wordNeg w ∩ Finset.univ).card ≤ effNum α R Δ pΔ nΔ δ := by
      rw [effNum_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.inter_univ]
    obtain ⟨M, t, B, ht, hB, hD⟩ :=
      claim12_two_weight_sumOfProd K hb1 hab hw hΔ hd (R := R) (α := α) rfl rfl (pΔ := pΔ)
        (nΔ := nΔ) rfl f (by omega) (Or.inl ⟨hbig.1, hbig.2, le_rfl⟩) hwsum hSpos hSneg
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    have hbk : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb
    refine ⟨M, t, B, ht.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)),
      ?_, fun τ => ⟨(Classical.choice (hD τ)).weakenDepth (by omega)⟩⟩
    rw [Finset.card_univ, Fintype.card_fin,
      max_eq_left (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))] at hB
    refine hB.trans (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hd) (by omega))
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity) (by positivity))
    have hδ' : ((δ - 1 : ℕ) : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show δ - 1 ≤ Δ - 1 by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hδ' (Nat.cast_nonneg _) (by positivity)) hR0
  · let M : ValidMatching w Finset.univ := Classical.choice (ValidMatching.nonempty w Finset.univ)
    refine ⟨M, 2 ^ min (posWeight w Finset.univ) (negWeight w Finset.univ), d, ?_, ?_, fun τ => ?_⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (min_weight_le_of_not_big hΔ hd rfl
          (fun i => by rcases hw i with h | h <;> [simpa [h] using hab.trans hb; simpa [h]])
          Finset.univ hbig)
    · calc (d : ℝ) = (d : ℝ) ^ 1 * 1 := by ring
        _ ≤ (d : ℝ) ^ max (Δ - 1) 1 * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) :=
            mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hd) (le_max_right _ _))
              (Real.one_le_rpow one_le_two (by positivity)) zero_le_one (by positivity)
    · obtain ⟨D⟩ := sumOfProdDecomp_depth_one K w Finset.univ M τ f
      rw [Finset.card_univ, Fintype.card_fin] at D
      exact ⟨D.weakenDepth (Nat.zero_le _)⟩

/-- Symmetric Claim 12 (sum-of-products form) for any two-weight word over `{a, -b}` with
`0 ≤ a, b ≤ k` and `|∑ w_i| ≤ max a b`. -/
theorem claim12_two_weight_general_sumOfProd (K : Type*) [Field K] {d Δ k a b : ℕ}
    {w : Fin d → ℤ} (hk : 1 ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(b : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hwsum : (∑ i, w i).natAbs ≤ max a b)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    let R := (d : ℝ) ^ muExp Δ
    ∃ (M : ValidMatching w Finset.univ) (t B : ℕ),
      (t : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) ∧
      (B : ℝ) ≤ (d : ℝ) ^ (max (Δ - 1) 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) ∧
      ∀ τ : UnmatchedBits M → Bool,
        Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) Finset.univ (Δ - 1) t B
          (rename f (matchedPoly K w Finset.univ M τ))) := by
  classical
  intro R
  have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
  by_cases hab0 : a = 0 ∨ b = 0
  · let M : ValidMatching w Finset.univ := Classical.choice (ValidMatching.nonempty w Finset.univ)
    have hmin0 : min (posWeight w Finset.univ) (negWeight w Finset.univ) = 0 := by
      rcases hab0 with rfl | rfl
      · have hpos : posWeight w Finset.univ = 0 := Finset.sum_eq_zero fun i hi => by
          have h0 : 0 ≤ w i := mem_wordBlocks.mp (Finset.mem_inter.mp hi).1
          rcases hw i with h | h <;> [simp [h]; omega]
        simp [hpos]
      · have hneg : negWeight w Finset.univ = 0 := Finset.sum_eq_zero fun i hi => by
          have h0 : w i < 0 := mem_wordBlocks.mp (Finset.mem_inter.mp hi).1
          rcases hw i with h | h <;> omega
        simp [hneg]
    refine ⟨M, 1, d, ?_, ?_, fun τ => ?_⟩
    · simpa using Real.one_le_rpow one_le_two (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) * R)
    · calc (d : ℝ) = (d : ℝ) ^ 1 * 1 := by ring
        _ ≤ (d : ℝ) ^ max (Δ - 1) 1 * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) :=
            mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hd) (le_max_right _ _))
              (Real.one_le_rpow one_le_two (by positivity)) zero_le_one (by positivity)
    · obtain ⟨D⟩ := sumOfProdDecomp_depth_one K w Finset.univ M τ f
      rw [hmin0, pow_zero, Finset.card_univ, Fintype.card_fin] at D
      exact ⟨D.weakenDepth (Nat.zero_le _)⟩
  · push Not at hab0
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hab0.1; have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hab0.2
    by_cases hle : a ≤ b
    · rw [max_eq_right hle] at hwsum
      exact claim12_two_weight_le_sumOfProd K hk hb1 hle hb hw hΔ hd hwsum f
    · have hba : b ≤ a := by omega
      rw [max_eq_left hba] at hwsum
      have hw0 : ∀ i, w i ≠ 0 := fun i => by rcases hw i with h | h <;> omega
      have hwn : ∀ i, (-w) i = (b : ℤ) ∨ (-w) i = -(a : ℤ) := fun i => by
        rcases hw i with h | h <;> simp [h]
      have hwnsum : (∑ i, (-w) i).natAbs ≤ a := by
        simpa [Finset.sum_neg_distrib, Int.natAbs_neg] using hwsum
      let f' := Fintype.equivFin (WordVar (-w))
      obtain ⟨M', t, B, ht, hB, hD⟩ :=
        claim12_two_weight_le_sumOfProd K hk ha1 hba ha hwn hΔ hd hwnsum f'
      let g : Fin (Fintype.card (WordVar (-w))) → Fin (Fintype.card (WordVar w)) :=
        fun u => f (wordVarNegEquiv w (f'.symm u))
      have hg : ∀ u, (f.symm (g u)).1 = (Function.Embedding.refl (Fin d)) (f'.symm u).1 :=
        fun u => by simp [g, wordVarNegEquiv]
      refine ⟨validMatchingOfNeg hw0 M', t, B, ht, hB, fun τ => ?_⟩
      obtain ⟨D⟩ := hD (τ ∘ unmBitsNegEquiv hw0 M')
      have hD' := D.mapEmbedding (blk :=
        fun j => (f.symm j).1) (Function.Embedding.refl (Fin d)) g hg
      have huniv : (Finset.univ : Finset (Fin d)).image (Function.Embedding.refl (Fin d)) =
          Finset.univ := by ext x; simp
      have hpoly : MvPolynomial.rename g
            (MvPolynomial.rename f' (matchedPoly K (-w) Finset.univ M'
              (τ ∘ unmBitsNegEquiv hw0 M'))) =
          MvPolynomial.rename f (matchedPoly K w Finset.univ (validMatchingOfNeg hw0 M') τ) := by
        rw [← rename_matchedPoly_neg K hw0 M' τ, rename_rename, rename_rename]
        congr 1; congr 1; funext x; simp [g]
      rw [huniv, hpoly] at hD'; exact ⟨hD'⟩

/-- Symmetric Claim 12 (formula form) for any two-weight word over `{a, -b}` with `0 ≤ a, b ≤ k`
and `|∑ w_i| ≤ max a b`. -/
theorem claim12_two_weight_general (K : Type*) [Field K] {d Δ k a b : ℕ} {w : Fin d → ℤ}
    (hk : 1 ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(b : ℤ))
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hwsum : (∑ i, w i).natAbs ≤ max a b)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    let R := (d : ℝ) ^ muExp Δ
    ∃ M : ValidMatching w Finset.univ, ∀ τ : UnmatchedBits M → Bool,
      ∃ F : SPFormula K (Fintype.card (WordVar w)),
        F.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧ F.productDepth ≤ Δ ∧
        (F.nodeCount : ℝ) ≤ (d : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * R) ∧
        F.polynomial = rename f (matchedPoly K w Finset.univ M τ) := by
  intro R
  have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
  by_cases hd1 : d ≤ 1
  · let M : ValidMatching w Finset.univ := Classical.choice (ValidMatching.nonempty w Finset.univ)
    refine ⟨M, fun τ => ?_⟩
    obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := exists_formula_matchedPoly_card_le_one K w Finset.univ M τ f
      (by simpa using hd1)
    refine ⟨F, hFsm, hFd ▸ Nat.zero_le Δ, ?_, hFp⟩
    rw [hFn, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd))
      (Real.one_le_rpow one_le_two (by positivity))
  · obtain ⟨M, t, B, ht, hB, hD⟩ :=
      claim12_two_weight_general_sumOfProd K hk ha hb hw hΔ hd hwsum f
    refine ⟨M, fun τ => ?_⟩
    obtain ⟨D⟩ := hD τ
    refine ⟨D.toSPFormula, D.isSetMultilinear_toSPFormula, ?_, ?_, D.polynomial_toSPFormula⟩
    · have := D.productDepth_toSPFormula_le; omega
    · exact (by exact_mod_cast D.nodeCount_toSPFormula_le :
        (D.toSPFormula.nodeCount : ℝ) ≤ (1 : ℝ) + (t : ℝ) * (1 + (B : ℝ))).trans
        (sop_nodeCount_bound (by omega) hk hR1 hΔ ht hB)

end Claim12

/-! ### Section 5: Lemma 11 and Claim 15 -/

section Lemma11AndClaim15

private theorem pow_mul_two_rpow_le_rpow {d n k Δ : ℕ} {a b : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (h2k : 2 ^ k ≤ n) (ha : (Δ : ℝ) ≤ a) (hb : 0 ≤ b) :
    (d : ℝ) ^ Δ * (2 : ℝ) ^ (b * (k : ℝ)) ≤ (n : ℝ) ^ (a + b) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hd.trans hdn)
  have hd_le : (d : ℝ) ^ Δ ≤ (n : ℝ) ^ a := by
    calc (d : ℝ) ^ Δ ≤ (n : ℝ) ^ Δ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdn) _
      _ = (n : ℝ) ^ (Δ : ℝ) := (Real.rpow_natCast (n : ℝ) Δ).symm
      _ ≤ (n : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hn1 ha
  have h2k' : (2 : ℝ) ^ (k : ℕ) ≤ (n : ℝ) := by exact_mod_cast h2k
  have h2_le : (2 : ℝ) ^ (b * (k : ℝ)) ≤ (n : ℝ) ^ b := by
    calc (2 : ℝ) ^ (b * (k : ℝ)) = ((2 : ℝ) ^ (k : ℝ)) ^ b := by
            rw [← Real.rpow_mul zero_le_two, mul_comm]
      _ = ((2 : ℝ) ^ (k : ℕ)) ^ b := by rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ b := Real.rpow_le_rpow (by positivity) h2k' hb
  calc (d : ℝ) ^ Δ * (2 : ℝ) ^ (b * (k : ℝ))
      ≤ (n : ℝ) ^ a * (n : ℝ) ^ b := mul_le_mul hd_le h2_le (by positivity) (by positivity)
    _ = (n : ℝ) ^ (a + b) := (Real.rpow_add (by linarith) a b).symm

/-- **Lemma 11** (Section 5): for any two-weight word `w` over `{a, -k}` (`0 ≤ a ≤ k`, `1 ≤ k`,
`1 ≤ d`, `1 ≤ Δ`) with `|∑ w_i| ≤ k`, there exists a set-multilinear polynomial `P` achieving the
maximum possible relative rank and computable by a set-multilinear formula `F` of product-depth
at most `Δ` and size at most `d^Δ · 2^{5 k Δ d^{μ(Δ)}}` (and at most `n^{6 Δ d^{μ(Δ)}}` when
`d ≤ n` and `2^k ≤ n`). -/
theorem lemma11_two_weight_barrier (K : Type*) [Field K] {d k a Δ : ℕ} {w : Fin d → ℤ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (ha : a ≤ k) (hΔ : 1 ≤ Δ)
    (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ)) (hwsum : (∑ i, w i).natAbs ≤ k)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    ∃ (P : MvPolynomial (WordVar w) K) (F : SPFormula K (Fintype.card (WordVar w))),
      MvPolynomial.IsSetMultilinear (Sigma.fst : WordVar w → Fin d) Finset.univ P ∧
      F.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      F.polynomial = rename f P ∧ F.productDepth ≤ Δ ∧
      (F.nodeCount : ℝ) ≤
        (d : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp Δ) ∧
      (∀ n : ℕ, d ≤ n → 2 ^ k ≤ n →
        (F.nodeCount : ℝ) ≤ (n : ℝ) ^ (6 * (Δ : ℝ) * (d : ℝ) ^ muExp Δ)) ∧
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) P =
        (2 : ℝ) ^ (-(((∑ i, w i).natAbs : ℝ) / 2)) ∧
      ∀ g : MvPolynomial (WordVar w) K,
        relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) g ≤
          relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) P := by
  obtain ⟨M, hM⟩ := claim12_two_weight_general K hk ha le_rfl hw hΔ hd (by rwa [max_eq_right ha]) f
  let τ : UnmatchedBits M → Bool := fun _ => false
  obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := hM τ
  refine ⟨matchedPoly K w Finset.univ M τ, F, isSetMultilinear_matchedPoly K w Finset.univ M τ,
    hFsm, hFp, hFd, hFn, ?_, ?_, ?_⟩
  · intro n hdn h2k
    have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ muExp Δ := one_le_R_of_muExp hd hΔ
    refine hFn.trans ?_
    simpa only [show 5 * (Δ : ℝ) * (d : ℝ) ^ muExp Δ * (k : ℝ) =
        5 * (k : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp Δ by ring,
      show (Δ : ℝ) * (d : ℝ) ^ muExp Δ + 5 * (Δ : ℝ) * (d : ℝ) ^ muExp Δ =
        6 * (Δ : ℝ) * (d : ℝ) ^ muExp Δ by ring] using
      pow_mul_two_rpow_le_rpow hd hdn h2k
        (le_mul_of_one_le_right (Nat.cast_nonneg Δ) hR1)
        (by positivity : (0 : ℝ) ≤ 5 * (Δ : ℝ) * (d : ℝ) ^ muExp Δ)
  · simpa [Finset.inter_univ] using relRank_matchedPoly K w Finset.univ M τ
  · intro g; simpa [Finset.inter_univ] using relRank_matchedPoly_isMax K w Finset.univ M τ g

private theorem partition_subset_lemma14 {d k : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d))
    (hwi : ∀ i, (w i).natAbs ≤ k) (hsum : (∑ i ∈ S, w i).natAbs ≤ k) :
    ∃ (η : ℕ) (P : Fin η → Finset (Fin d)),
      η ≤ 6 * (S.image w).card ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = S ∧
      (∀ t, (P t).Nonempty) ∧ (∀ t, ((P t).image w).card ≤ 2) ∧
      (∀ t, (∑ i ∈ P t, w i).natAbs ≤ k) ∧
      (∀ t, (∃ i ∈ P t, 0 < w i) → (∃ j ∈ P t, w j < 0) →
        (∑ i ∈ P t, w i).natAbs ≤ (P t).sup (fun i => (w i).natAbs)) := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let wS : Fin S.card → ℤ := fun j => w (eS j).1
  have hsumS : (∑ j : Fin S.card, wS j).natAbs ≤ k := by
    rwa [show ∑ j : Fin S.card, wS j = ∑ i ∈ S, w i from
      (Fintype.sum_equiv eS _ _ fun _ => rfl).trans (Finset.sum_attach S w)]
  obtain ⟨η, P', hη, hdP', huP', hneP', himgP', hsumP', hmixP'⟩ :=
    lemma14_multiweight_partition wS (fun j => hwi (eS j).1) hsumS
  let emb : Fin S.card ↪ Fin d := ⟨fun j => (eS j).1, fun a b h => eS.injective (Subtype.ext h)⟩
  let P : Fin η → Finset (Fin d) := fun t => (P' t).image emb
  have himg_eq : Finset.univ.image wS = S.image w := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, wS]
    exact ⟨fun ⟨j, hj⟩ => ⟨(eS j).1, (eS j).2, hj⟩,
      fun ⟨i, hi, hwi'⟩ => ⟨eS.symm ⟨i, hi⟩, by simpa using hwi'⟩⟩
  have hsum_P : ∀ t, ∑ i ∈ P t, w i = ∑ j ∈ P' t, wS j := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]; rfl
  have himg_P : ∀ t, (P t).image w = (P' t).image wS := fun t => by
    dsimp [P]; rw [Finset.image_image]; rfl
  refine ⟨η, P, himg_eq ▸ hη, fun a b hab => (Finset.disjoint_image emb.injective).mpr (hdP' hab),
    ?_, fun t => (hneP' t).image emb, fun t => himg_P t ▸ himgP' t,
    fun t => hsum_P t ▸ hsumP' t, ?_⟩
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_image]
    refine ⟨fun ⟨_, j, _, h⟩ => h ▸ (eS j).2, fun hx => ?_⟩
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (huP'.symm ▸ Finset.mem_univ (eS.symm ⟨x, hx⟩))
    exact ⟨t, eS.symm ⟨x, hx⟩, ht, congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)⟩
  · intro t ⟨i, hi, hwi'⟩ ⟨j, hj, hwj'⟩
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi; obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    rw [hsum_P t, show (P t).sup (fun u => (w u).natAbs) = (P' t).sup (fun u => (wS u).natAbs) from
      by dsimp [P]; rw [Finset.sup_image]; rfl]
    exact hmixP' t ⟨i', hi', hwi'⟩ ⟨j', hj', hwj'⟩

private theorem two_weight_part_params {d k : ℕ} {w : Fin d → ℤ} {T : Finset (Fin d)}
    (hwi : ∀ i, (w i).natAbs ≤ k) (himg : (T.image w).card ≤ 2)
    (hpos : ∃ i ∈ T, 0 < w i) (hneg : ∃ j ∈ T, w j < 0)
    (hmix : (∑ i ∈ T, w i).natAbs ≤ T.sup (fun i => (w i).natAbs)) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
      (∀ i ∈ T, w i = (a : ℤ) ∨ w i = -(b : ℤ)) ∧ (∑ i ∈ T, w i).natAbs ≤ max a b := by
  obtain ⟨i₀, hi₀, hw0⟩ := hpos; obtain ⟨j₀, hj₀, hw1⟩ := hneg
  let a := (w i₀).natAbs; let b := (w j₀).natAbs
  have hwa : w i₀ = (a : ℤ) := by dsimp [a]; omega
  have hwb : w j₀ = -(b : ℤ) := by dsimp [b]; omega
  have hpair : ({w i₀, w j₀} : Finset ℤ) ⊆ T.image w := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_image_of_mem w hi₀
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_image_of_mem w hj₀
  have hcard2 : ({w i₀, w j₀} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have heq : T.image w = {w i₀, w j₀} := (Finset.eq_of_subset_of_card_le hpair (by omega)).symm
  have hall : ∀ i ∈ T, w i = (a : ℤ) ∨ w i = -(b : ℤ) := fun i hi => by
    rcases Finset.mem_insert.mp (heq ▸ Finset.mem_image_of_mem w hi) with h | h
    · exact Or.inl (h.trans hwa)
    · exact Or.inr ((Finset.mem_singleton.mp h).trans hwb)
  have hsup : T.sup (fun i => (w i).natAbs) ≤ max a b := Finset.sup_le fun i hi => by
    rcases hall i hi with h | h
    · rw [h, Int.natAbs_natCast]; exact le_max_left a b
    · rw [h, Int.natAbs_neg, Int.natAbs_natCast]; exact le_max_right a b
  exact ⟨a, b, Int.natAbs_pos.mpr (by omega), hwi i₀, Int.natAbs_pos.mpr (by omega), hwi j₀,
    hall, hmix.trans hsup⟩

private theorem lift_two_weight_part_sumOfProd (K : Type*) [Field K] {d Δ k : ℕ}
    {w : Fin d → ℤ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hwi : ∀ i, (w i).natAbs ≤ k)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    {T : Finset (Fin d)} (hTne : T.Nonempty) (himg : (T.image w).card ≤ 2)
    (hmix : (∃ i ∈ T, 0 < w i) → (∃ j ∈ T, w j < 0) →
      (∑ i ∈ T, w i).natAbs ≤ T.sup (fun i => (w i).natAbs)) :
    let R := (d : ℝ) ^ muExp Δ
    ∃ (M : ValidMatching w T) (K_bd B : ℕ),
      (K_bd : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ) * R) ∧
      (B : ℝ) ≤ (T.card : ℝ) ^ (max (Δ - 1) 1) *
        (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) ∧
      ∀ τ : UnmatchedBits M → Bool, ∃ t ≤ K_bd,
        Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) T (Δ - 1) t B
          (rename f (matchedPoly K w T M τ))) := by
  classical
  intro R
  have hT1 : 1 ≤ T.card := hTne.card_pos
  have hTd : T.card ≤ d := (Finset.card_le_univ T).trans_eq (Fintype.card_fin d)
  have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
  by_cases hboth : (∃ i ∈ T, 0 < w i) ∧ (∃ j ∈ T, w j < 0)
  · obtain ⟨a, b, _, ha, _, hb, hall, hsumT⟩ :=
      two_weight_part_params hwi himg hboth.1 hboth.2 (hmix hboth.1 hboth.2)
    let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let wT : Fin T.card → ℤ := fun j => w (eT j).1
    let fT := Fintype.equivFin (WordVar wT)
    have hsumT' : (∑ j : Fin T.card, wT j).natAbs ≤ max a b := by
      rwa [show ∑ j : Fin T.card, wT j = ∑ i ∈ T, w i from
        (Fintype.sum_equiv eT _ _ fun _ => rfl).trans (Finset.sum_attach T w)]
    obtain ⟨M', t, B, ht, hB, hD⟩ :=
      claim12_two_weight_general_sumOfProd K hk ha hb (fun j => hall (eT j).1 (eT j).2)
        hΔ hT1 hsumT' fT
    have hRT_le : (T.card : ℝ) ^ muExp Δ ≤ R :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hTd) (muExp_pos hΔ).le
    let emb : Fin T.card ↪ Fin d := ⟨fun j => (eT j).1, fun x y h => eT.injective (Subtype.ext h)⟩
    let ι : WordVar wT → WordVar w := fun ⟨j, b⟩ => ⟨(eT j).1, b⟩
    let g : Fin (Fintype.card (WordVar wT)) → Fin (Fintype.card (WordVar w)) :=
      fun u => f (ι (fT.symm u))
    have hg : ∀ u, (f.symm (g u)).1 = emb (fT.symm u).1 := fun u => by simp [g, ι]; rfl
    have himgT : (Finset.univ : Finset (Fin T.card)).image emb = T := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, emb]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (eT j).2,
        fun hx => ⟨eT.symm ⟨x, hx⟩, congrArg Subtype.val (eT.apply_symm_apply ⟨x, hx⟩)⟩⟩
    refine ⟨validMatchingOfSubword w T eT M', t, B,
      ht.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hRT_le (by positivity))),
      hB.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hRT_le (by positivity))) (by positivity)),
      fun τ => ⟨t, le_rfl, ?_⟩⟩
    obtain ⟨D⟩ := hD (τ ∘ unmBitsSubwordEquiv eT M')
    have hD' := D.mapEmbedding (blk := fun j => (f.symm j).1) emb g hg
    have hpoly : MvPolynomial.rename g
          (MvPolynomial.rename fT (matchedPoly K wT Finset.univ M'
            (τ ∘ unmBitsSubwordEquiv eT M'))) =
        MvPolynomial.rename f (matchedPoly K w T (validMatchingOfSubword w T eT M') τ) := by
      rw [← rename_matchedPoly_subword K w T eT M' τ, rename_rename, rename_rename]
      congr 1; congr 1; funext x; dsimp [g]; rw [Equiv.symm_apply_apply]
    rw [himgT, hpoly] at hD'; exact ⟨hD'⟩
  · have hmin0 : min (posWeight w T) (negWeight w T) = 0 := by
      by_cases hpos : ∃ i ∈ T, 0 < w i
      · have hnw : negWeight w T = 0 := Finset.sum_eq_zero fun j hj =>
          absurd ⟨hpos, ⟨j, (Finset.mem_inter.mp hj).2,
            mem_wordBlocks.mp (Finset.mem_inter.mp hj).1⟩⟩ hboth
        simp [hnw]
      · push Not at hpos
        have hpw : posWeight w T = 0 := Finset.sum_eq_zero fun i hi => by
          have h1 : 0 ≤ w i := mem_wordBlocks.mp (Finset.mem_inter.mp hi).1
          have h2 := hpos i (Finset.mem_inter.mp hi).2
          have h0 : w i = 0 := by omega
          simp [h0]
        simp [hpw]
    let M : ValidMatching w T := Classical.choice (ValidMatching.nonempty w T)
    refine ⟨M, 1, T.card, ?_, ?_, fun τ => ⟨1, le_rfl, ?_⟩⟩
    · simpa using Real.one_le_rpow one_le_two (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) * R)
    · calc (T.card : ℝ) = (T.card : ℝ) ^ 1 * 1 := by ring
        _ ≤ (T.card : ℝ) ^ max (Δ - 1) 1 * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) :=
            mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hT1) (le_max_right _ _))
              (Real.one_le_rpow one_le_two (by positivity)) zero_le_one (by positivity)
    · obtain ⟨D⟩ := sumOfProdDecomp_depth_one K w T M τ f
      rw [hmin0, pow_zero] at D; exact ⟨D.weakenDepth (Nat.zero_le _)⟩

private theorem lift_two_weight_part_formula (K : Type*) [Field K] {d Δ k : ℕ}
    {w : Fin d → ℤ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hwi : ∀ i, (w i).natAbs ≤ k)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    {T : Finset (Fin d)} (hTne : T.Nonempty) (himg : (T.image w).card ≤ 2)
    (hmix : (∃ i ∈ T, 0 < w i) → (∃ j ∈ T, w j < 0) →
      (∑ i ∈ T, w i).natAbs ≤ T.sup (fun i => (w i).natAbs)) :
    let R := (d : ℝ) ^ muExp Δ
    ∃ (M : ValidMatching w T) (B : ℕ),
      (B : ℝ) ≤ (T.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * R) ∧
      ∀ τ : UnmatchedBits M → Bool, ∃ F : SPFormula K (Fintype.card (WordVar w)),
        F.IsSetMultilinear (fun j => (f.symm j).1) T ∧ F.productDepth ≤ Δ ∧
        F.nodeCount ≤ B ∧ F.polynomial = rename f (matchedPoly K w T M τ) := by
  intro R
  have hT1 : 1 ≤ T.card := hTne.card_pos; have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
  by_cases hT2 : T.card ≤ 1
  · let M : ValidMatching w T := Classical.choice (ValidMatching.nonempty w T)
    refine ⟨M, 1, ?_, fun τ => ?_⟩
    · rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hT1))
        (Real.one_le_rpow one_le_two (by positivity))
    · obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := exists_formula_matchedPoly_card_le_one K w T M τ f hT2
      exact ⟨F, hFsm, hFd ▸ Nat.zero_le Δ, hFn.le, hFp⟩
  · obtain ⟨M, K_bd, B', hK, hB', hD⟩ :=
      lift_two_weight_part_sumOfProd K hk hΔ hd hwi f hTne himg hmix
    refine ⟨M, 1 + K_bd * (1 + B'), ?_, fun τ => ?_⟩
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        sop_nodeCount_bound (by omega) hk hR1 hΔ hK hB'
    · obtain ⟨t, ht, ⟨D⟩⟩ := hD τ
      exact ⟨D.toSPFormula, D.isSetMultilinear_toSPFormula,
        by have := D.productDepth_toSPFormula_le; omega,
        D.nodeCount_toSPFormula_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1),
        D.polynomial_toSPFormula⟩

/-- **Claim 15** (Section 5): for any multi-weight word `w` with `|w_i| ≤ k`, subset `S` with
`|w_S| ≤ k`, and `(S.image w).card ≤ γ`, both barrier constructions hold:
1. For every `1 ≤ Δ`, a matching `M` with depth-`Δ` formulas of size
   `≤ max(|S|, 1)^Δ · 2^{30 k γ Δ d^{μ(Δ)}}`.
2. For every `2 ≤ Δ`, a matching `M'` with depth-`Δ` formulas of size
   `≤ max(|S|, 1)^Δ · 2^{5 k Δ d^{μ(Δ - 1)} + 6 γ k}`. -/
theorem claim15_multiweight_formulas (K : Type*) [Field K] {d k Δ γ : ℕ} {w : Fin d → ℤ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hwi : ∀ i, (w i).natAbs ≤ k)
    {S : Finset (Fin d)} (hSsum : (∑ i ∈ S, w i).natAbs ≤ k) (hγ : (S.image w).card ≤ γ)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    (∃ M : ValidMatching w S, ∀ τ : UnmatchedBits M → Bool,
      ∃ F : SPFormula K (Fintype.card (WordVar w)),
        F.IsSetMultilinear (fun j => (f.symm j).1) S ∧ F.productDepth ≤ Δ ∧
        (F.nodeCount : ℝ) ≤ (max (S.card : ℝ) 1) ^ Δ *
          (2 : ℝ) ^ (30 * (k : ℝ) * (γ : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp Δ) ∧
        F.polynomial = rename f (matchedPoly K w S M τ)) ∧
    (2 ≤ Δ → ∃ M' : ValidMatching w S, ∀ τ : UnmatchedBits M' → Bool,
      ∃ F' : SPFormula K (Fintype.card (WordVar w)),
        F'.IsSetMultilinear (fun j => (f.symm j).1) S ∧ F'.productDepth ≤ Δ ∧
        (F'.nodeCount : ℝ) ≤ (max (S.card : ℝ) 1) ^ Δ *
          (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ) * (k : ℝ)) ∧
        F'.polynomial = rename f (matchedPoly K w S M' τ)) := by
  classical
  by_cases hSe : S = ∅
  · subst hSe
    let M : ValidMatching w ∅ := Classical.choice (ValidMatching.nonempty w ∅)
    have h0 : ∀ {E : ℝ}, 0 ≤ E → ∀ τ : UnmatchedBits M → Bool,
        ∃ F : SPFormula K (Fintype.card (WordVar w)),
          F.IsSetMultilinear (fun j => (f.symm j).1) ∅ ∧ F.productDepth ≤ Δ ∧
          (F.nodeCount : ℝ) ≤ (max ((∅ : Finset (Fin d)).card : ℝ) 1) ^ Δ * (2 : ℝ) ^ E ∧
          F.polynomial = rename f (matchedPoly K w ∅ M τ) := fun hE τ => by
      obtain ⟨F, h1, h2, h3, h4⟩ := exists_formula_matchedPoly_card_le_one K w ∅ M τ f (by simp)
      exact ⟨F, h1, h2 ▸ Nat.zero_le Δ, by simpa [h3] using Real.one_le_rpow one_le_two hE, h4⟩
    exact ⟨⟨M, h0 (by positivity)⟩, fun _ => ⟨M, h0 (by positivity)⟩⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    have hS1 : 1 ≤ S.card := hSne.card_pos
    have hγ1 : 1 ≤ γ := (Nat.succ_le_of_lt (hSne.image w).card_pos).trans hγ
    have hγR : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ1
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    obtain ⟨η, P, hη, hdisj, hunion, hneP, himgP, hsumP, hmixP⟩ :=
      partition_subset_lemma14 w S hwi hSsum
    have hη_le : η ≤ 6 * γ := hη.trans (Nat.mul_le_mul_left 6 hγ)
    have hsum_card : ∑ t : Fin η, ((P t).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion (hdisj.set_pairwise _)).symm.trans
        (congrArg Finset.card hunion)
    have hm_bound : ∀ m : ℕ, 2 * m ≤ ∑ i : Fin η, (∑ j ∈ P i, w j).natAbs →
        (m : ℝ) ≤ 3 * (γ : ℝ) * (k : ℝ) := fun m hm => by
      have h2 : 2 * m ≤ 6 * γ * k := (hm.trans ((Finset.sum_le_sum fun t _ => hsumP t).trans_eq
        (by simp [Finset.sum_const]))).trans (Nat.mul_le_mul_right k hη_le)
      have h3 : (2 : ℝ) * (m : ℝ) ≤ 6 * (γ : ℝ) * (k : ℝ) := by exact_mod_cast h2
      linarith
    constructor
    · set R := (d : ℝ) ^ muExp Δ
      have hR1 : (1 : ℝ) ≤ R := one_le_R_of_muExp hd hΔ
      choose Ms K_bd Bs hK_bd hBs hsub using fun t : Fin η =>
        lift_two_weight_part_sumOfProd K hk hΔ hd hwi f (hneP t) (himgP t) (hmixP t)
      obtain ⟨M, m, hm, hF⟩ :=
        exists_formula_combine_same_depth K w S P hdisj hunion Ms f K_bd Bs hsub
      refine ⟨M, fun τ => ?_⟩
      obtain ⟨F, hFsm, hFd, hFn, hFp⟩ := hF τ
      refine ⟨F, hFsm, by omega, ?_, hFp⟩
      rw [max_eq_left (by exact_mod_cast hS1 : (1 : ℝ) ≤ (S.card : ℝ))]
      have hprodK : (∏ t : Fin η, (K_bd t : ℝ)) ≤ (2 : ℝ) ^ (24 * (k : ℝ) * (γ : ℝ) * R) := by
        calc ∏ t : Fin η, (K_bd t : ℝ)
            ≤ ∏ _t : Fin η, (2 : ℝ) ^ (4 * (k : ℝ) * R) :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun t _ => hK_bd t)
          _ = (2 : ℝ) ^ (4 * (k : ℝ) * R * (η : ℝ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
                ← Real.rpow_mul zero_le_two]
          _ ≤ (2 : ℝ) ^ (24 * (k : ℝ) * (γ : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le one_le_two
              (by have hηR : (η : ℝ) ≤ 6 * (γ : ℝ) := by exact_mod_cast hη_le
                  nlinarith [show (0 : ℝ) ≤ (k : ℝ) * R by positivity])
      set X := (S.card : ℝ) ^ (max (Δ - 1) 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R)
      have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast hS1)) (Real.one_le_rpow one_le_two (by positivity))
      have hsumB : (∑ t : Fin η, (Bs t : ℝ)) ≤ X :=
        (Finset.sum_le_sum fun t _ => hBs t).trans_eq (Finset.sum_mul _ _ _).symm |>.trans
          (mul_le_mul_of_nonneg_right (hsum_card ▸ sum_pow_le_pow_sum (le_max_right _ _)
            (fun t => ((P t).card : ℝ)) (fun _ => Nat.cast_nonneg _)) (by positivity))
      have hX_le : X ≤ (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hS1) (by omega))
          (by positivity)
      have h2m : (2 : ℝ) ^ (m : ℕ) ≤ (2 : ℝ) ^ (3 * (γ : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (hm_bound m hm)
      set E₁ := 3 * (γ : ℝ) * (k : ℝ) + 24 * (k : ℝ) * (γ : ℝ) * R
      have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ E₁ := Real.one_le_rpow one_le_two (by positivity)
      have hFnR : (F.nodeCount : ℝ) ≤
          1 + (2 : ℝ) ^ (m : ℕ) * (∏ t : Fin η, (K_bd t : ℝ)) * (1 + ∑ t : Fin η, (Bs t : ℝ)) :=
        by exact_mod_cast hFn
      have hprod_le : (2 : ℝ) ^ (m : ℕ) * (∏ t : Fin η, (K_bd t : ℝ)) ≤ (2 : ℝ) ^ E₁ := by
        rw [show E₁ = 3 * (γ : ℝ) * (k : ℝ) + 24 * (k : ℝ) * (γ : ℝ) * R from rfl,
          Real.rpow_add two_pos]
        exact mul_le_mul h2m hprodK (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (by positivity)
      have hcomb : (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ E₁ * (4 * X) := by
        nlinarith [show (0 : ℝ) ≤ 1 + ∑ t : Fin η, (Bs t : ℝ) by positivity]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      calc (F.nodeCount : ℝ)
          ≤ (2 : ℝ) ^ E₁ * ((2 : ℝ) ^ (2 : ℝ) *
              ((S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R))) :=
            hcomb.trans (mul_le_mul_of_nonneg_left (by rw [← h4]; linarith) (by positivity))
        _ = (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (E₁ + (2 + 5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R)) := by
            conv_rhs => rw [Real.rpow_add two_pos E₁, Real.rpow_add two_pos 2]
            ring
        _ ≤ (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (30 * (k : ℝ) * (γ : ℝ) * (Δ : ℝ) * R) := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
            have hΔ_cast : ((Δ : ℕ) : ℝ) = ((Δ - 1 : ℕ) : ℝ) + 1 :=
              by exact_mod_cast (show Δ = Δ - 1 + 1 by omega)
            have h1 : (1 : ℝ) ≤ (k : ℝ) * (γ : ℝ) * R :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hkR hγR) hR1
            have h2 : (γ : ℝ) * (k : ℝ) ≤ (k : ℝ) * (γ : ℝ) * R := by nlinarith
            have h3 : (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R ≤
                (k : ℝ) * (γ : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R :=
              by nlinarith [show (0 : ℝ) ≤ (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R by positivity]
            dsimp [E₁]; rw [hΔ_cast]; nlinarith
    · intro hΔ2
      have hΔ1 : 1 ≤ Δ - 1 := by omega
      set R' := (d : ℝ) ^ muExp (Δ - 1)
      have hR'1 : (1 : ℝ) ≤ R' := one_le_R_of_muExp hd hΔ1
      choose Ms Bs hBs hsub using fun t : Fin η =>
        lift_two_weight_part_formula K hk hΔ1 hd hwi f (hneP t) (himgP t) (hmixP t)
      obtain ⟨M', m, hm, hF'⟩ := exists_formula_combine K w S P hdisj hunion Ms f Bs hsub
      refine ⟨M', fun τ => ?_⟩
      obtain ⟨F', hFsm, hFd, hFn, hFp⟩ := hF' τ
      refine ⟨F', hFsm, by omega, ?_, hFp⟩
      rw [max_eq_left (by exact_mod_cast hS1 : (1 : ℝ) ≤ (S.card : ℝ))]
      set X := (S.card : ℝ) ^ (Δ - 1) * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R')
      have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast hS1)) (Real.one_le_rpow one_le_two (by positivity))
      have hsumB : (∑ t : Fin η, (Bs t : ℝ)) ≤ X :=
        (Finset.sum_le_sum fun t _ => hBs t).trans_eq (Finset.sum_mul _ _ _).symm |>.trans
          (mul_le_mul_of_nonneg_right (hsum_card ▸ sum_pow_le_pow_sum hΔ1
            (fun t => ((P t).card : ℝ)) (fun _ => Nat.cast_nonneg _)) (by positivity))
      have hX_le : X ≤ (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R') :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hS1) (Nat.sub_le Δ 1))
          (by positivity)
      have hFnR : (F'.nodeCount : ℝ) ≤ 1 + (2 : ℝ) ^ (m : ℕ) * (1 + ∑ t : Fin η, (Bs t : ℝ)) :=
        by exact_mod_cast hFn
      have h2m : (2 : ℝ) ^ (m : ℕ) ≤ (2 : ℝ) ^ (3 * (γ : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (hm_bound m hm)
      have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (γ : ℝ) * (k : ℝ)) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hcomb : (F'.nodeCount : ℝ) ≤ (2 : ℝ) ^ (3 * (γ : ℝ) * (k : ℝ)) * (4 * X) := by
        nlinarith [show (0 : ℝ) ≤ 1 + ∑ t : Fin η, (Bs t : ℝ) by positivity]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      calc (F'.nodeCount : ℝ)
          ≤ (2 : ℝ) ^ (3 * (γ : ℝ) * (k : ℝ)) * ((2 : ℝ) ^ (2 : ℝ) *
              ((S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R'))) :=
            hcomb.trans (mul_le_mul_of_nonneg_left (by rw [← h4]; linarith) (by positivity))
        _ = (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * ((Δ - 1 : ℕ) : ℝ) * R' +
              (3 * (γ : ℝ) * (k : ℝ) + 2)) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
        _ ≤ (S.card : ℝ) ^ Δ * (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * R' + 6 * (γ : ℝ) * (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
            have hΔ_le : ((Δ - 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.sub_le Δ 1
            nlinarith [show (0 : ℝ) ≤ (k : ℝ) * R' by positivity]

end Lemma11AndClaim15

/-! ### Section 1 & Section 5: Theorem 3 (Proof Barrier) and Non-Vacuity Witness -/

section Theorem3

/-- **Theorem 3** (Bhargav–Dutta–Saxena, MFCS 2022 §1, §5): for any field `K`, parameters
`1 ≤ d ≤ n`, `1 ≤ k`, `2 ^ k ≤ n`, `2 ≤ Δ`, and any word `w : Fin d → ℤ` with `|w_i| ≤ k`,
`|∑ w_i| ≤ k`, and at most `γ` distinct weights, there exist set-multilinear polynomials `PΔ, QΔ`
achieving maximum possible relative rank `2 ^ (-|∑ w_i| / 2)`, computed by syntactically
set-multilinear formulas `FP, FQ` (and corresponding circuits `FP.toCircuit, FQ.toCircuit`) of
product-depth at most `Δ` and sizes bounded by
`d^Δ · 2^{30 k γ Δ d^{μ(Δ)}} ≤ n^{31 Δ γ d^{μ(Δ)}}` and
`d^Δ · 2^{5 k Δ d^{μ(Δ-1)} + 6 γ k} ≤ n^{6 Δ d^{μ(Δ-1)} + 6 γ}` respectively. -/
theorem theorem3_barrier (K : Type*) [Field K] {d n k Δ γ : ℕ} {w : Fin d → ℤ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hΔ : 2 ≤ Δ)
    (hwi : ∀ i, (w i).natAbs ≤ k) (hwsum : (∑ i, w i).natAbs ≤ k)
    (hγ : (Finset.univ.image w).card ≤ γ)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) :
    ∃ (PΔ QΔ : MvPolynomial (WordVar w) K)
      (FP FQ : SPFormula K (Fintype.card (WordVar w))),
      MvPolynomial.IsSetMultilinear (Sigma.fst : WordVar w → Fin d) Finset.univ PΔ ∧
      MvPolynomial.IsSetMultilinear (Sigma.fst : WordVar w → Fin d) Finset.univ QΔ ∧
      FP.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      FQ.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      FP.polynomial = rename f PΔ ∧ FQ.polynomial = rename f QΔ ∧
      SPCircuit.polynomial FP.toCircuit = rename f PΔ ∧
      SPCircuit.polynomial FQ.toCircuit = rename f QΔ ∧
      FP.productDepth ≤ Δ ∧ FQ.productDepth ≤ Δ ∧
      SPCircuit.productDepth FP.toCircuit ≤ Δ ∧ SPCircuit.productDepth FQ.toCircuit ≤ Δ ∧
      FP.toCircuit.size ≤ FP.nodeCount ∧ FQ.toCircuit.size ≤ FQ.nodeCount ∧
      (FP.nodeCount : ℝ) ≤
        (d : ℝ) ^ Δ * (2 : ℝ) ^ (30 * (k : ℝ) * (γ : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp Δ) ∧
      (FP.nodeCount : ℝ) ≤ (n : ℝ) ^ (31 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ) ∧
      (FQ.nodeCount : ℝ) ≤
        (d : ℝ) ^ Δ *
          (2 : ℝ) ^ (5 * (k : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ) * (k : ℝ)) ∧
      (FQ.nodeCount : ℝ) ≤ (n : ℝ) ^ (6 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ)) ∧
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) PΔ =
        (2 : ℝ) ^ (-(((∑ i, w i).natAbs : ℝ) / 2)) ∧
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) QΔ =
        (2 : ℝ) ^ (-(((∑ i, w i).natAbs : ℝ) / 2)) ∧
      (∀ g : MvPolynomial (WordVar w) K,
        relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) g ≤
          relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) PΔ) ∧
      (∀ g : MvPolynomial (WordVar w) K,
        relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) g ≤
          relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) QΔ) := by
  have h15 := claim15_multiweight_formulas K (Δ := Δ) hd hk (by omega) hwi
    (S := Finset.univ) hwsum hγ f
  obtain ⟨MP, hMP⟩ := h15.1; obtain ⟨MQ, hMQ⟩ := h15.2 hΔ
  let τP : UnmatchedBits MP → Bool := fun _ => false
  let τQ : UnmatchedBits MQ → Bool := fun _ => false
  obtain ⟨FP, hFPsm, hFPd, hFPn, hFPp⟩ := hMP τP
  obtain ⟨FQ, hFQsm, hFQd, hFQn, hFQp⟩ := hMQ τQ
  rw [Finset.card_univ, Fintype.card_fin,
    max_eq_left (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))] at hFPn hFQn
  have hγ1 : 1 ≤ γ :=
    (Nat.succ_le_of_lt ((Finset.card_pos.mp (by simp; omega) :
      (Finset.univ : Finset (Fin d)).Nonempty).image w).card_pos).trans hγ
  have hγR : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ1
  have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ muExp Δ := one_le_R_of_muExp hd (by omega)
  have hR'1 : (1 : ℝ) ≤ (d : ℝ) ^ muExp (Δ - 1) := one_le_R_of_muExp hd (by omega)
  have hFP_n : (FP.nodeCount : ℝ) ≤ (n : ℝ) ^ (31 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ) := by
    have hha : (Δ : ℝ) ≤ (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (Nat.cast_nonneg Δ) (one_le_mul_of_one_le_of_one_le hγR hR1)
    refine hFPn.trans ?_
    simpa only [show 30 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ * (k : ℝ) =
        30 * (k : ℝ) * (γ : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp Δ by ring,
      show (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ +
        30 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ =
        31 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ by ring] using
      pow_mul_two_rpow_le_rpow hd hdn h2k hha
        (by positivity : (0 : ℝ) ≤ 30 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ)
  have hFQ_n : (FQ.nodeCount : ℝ) ≤
      (n : ℝ) ^ (6 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ)) := by
    refine hFQn.trans ?_
    simpa only [show (5 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ)) * (k : ℝ) =
        5 * (k : ℝ) * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ) * (k : ℝ) by ring,
      show (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) +
        (5 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ)) =
        6 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ) by ring] using
      pow_mul_two_rpow_le_rpow hd hdn h2k
        (le_mul_of_one_le_right (Nat.cast_nonneg Δ) hR'1)
        (by positivity : (0 : ℝ) ≤ 5 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ))
  refine ⟨matchedPoly K w Finset.univ MP τP, matchedPoly K w Finset.univ MQ τQ, FP, FQ,
    isSetMultilinear_matchedPoly K w Finset.univ MP τP,
    isSetMultilinear_matchedPoly K w Finset.univ MQ τQ,
    hFPsm, hFQsm, hFPp, hFQp,
    by rw [SPCircuit.polynomial_toCircuit, hFPp], by rw [SPCircuit.polynomial_toCircuit, hFQp],
    hFPd, hFQd, (SPCircuit.productDepth_toCircuit_le FP).trans hFPd,
    (SPCircuit.productDepth_toCircuit_le FQ).trans hFQd,
    by rw [Cslib.Circuits.Formula.size_toCircuit]; exact Nat.le_add_right _ _,
    by rw [Cslib.Circuits.Formula.size_toCircuit]; exact Nat.le_add_right _ _,
    hFPn, hFP_n, hFQn, hFQ_n,
    by simpa [Finset.inter_univ] using relRank_matchedPoly K w Finset.univ MP τP,
    by simpa [Finset.inter_univ] using relRank_matchedPoly K w Finset.univ MQ τQ,
    fun g => by simpa [Finset.inter_univ] using relRank_matchedPoly_isMax K w Finset.univ MP τP g,
    fun g => by simpa [Finset.inter_univ] using relRank_matchedPoly_isMax K w Finset.univ MQ τQ g⟩

/-- Concrete non-vacuity witness for `theorem3_barrier` over `ℚ` with `Δ = 2`, `d = n = 4`,
`k = 2`, `γ = 3`, and word `w = ![2, -1, -2, 2]`. -/
theorem theorem3_nonvacuity :
    ∃ (d n k Δ γ : ℕ) (w : Fin d → ℤ) (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
      (PΔ QΔ : MvPolynomial (WordVar w) ℚ) (FP FQ : SPFormula ℚ (Fintype.card (WordVar w))),
      1 ≤ d ∧ d ≤ n ∧ 1 ≤ k ∧ 2 ^ k ≤ n ∧ 2 ≤ Δ ∧
      (∀ i, (w i).natAbs ≤ k) ∧ (∑ i, w i).natAbs ≤ k ∧ (Finset.univ.image w).card ≤ γ ∧
      FP.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      FQ.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      FP.polynomial = rename f PΔ ∧ FQ.polynomial = rename f QΔ ∧
      FP.productDepth ≤ Δ ∧ FQ.productDepth ≤ Δ ∧
      (FP.nodeCount : ℝ) ≤ (n : ℝ) ^ (31 * (Δ : ℝ) * (γ : ℝ) * (d : ℝ) ^ muExp Δ) ∧
      (FQ.nodeCount : ℝ) ≤ (n : ℝ) ^ (6 * (Δ : ℝ) * (d : ℝ) ^ muExp (Δ - 1) + 6 * (γ : ℝ)) ∧
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) PΔ =
        (2 : ℝ) ^ (-(((∑ i, w i).natAbs : ℝ) / 2)) ∧
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) QΔ =
        (2 : ℝ) ^ (-(((∑ i, w i).natAbs : ℝ) / 2)) := by
  classical
  let w : Fin 4 → ℤ := ![2, -1, -2, 2]
  let f : WordVar w ≃ Fin (Fintype.card (WordVar w)) := Fintype.equivFin (WordVar w)
  obtain ⟨PΔ, QΔ, FP, FQ, _, _, hFPsm, hFQsm, hFPp, hFQp, _, _, hFPd, hFQd, _, _, _, _,
    _, hFPn, _, hFQn, hrP, hrQ, _, _⟩ :=
    theorem3_barrier ℚ (d := 4) (n := 4) (k := 2) (Δ := 2) (γ := 3)
      (by omega) le_rfl (by omega) (by decide) le_rfl (by decide) (by decide) (by decide) f
  exact ⟨4, 4, 2, 2, 3, w, f, PΔ, QΔ, FP, FQ, by omega, le_rfl, by omega, by decide, le_rfl,
    by decide, by decide, by decide, hFPsm, hFQsm, hFPp, hFQp, hFPd, hFQd, hFPn, hFQn, hrP, hrQ⟩

end Theorem3

end Papers.lipics_mfcs_2022_18
