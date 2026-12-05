module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongzhong Xiao, "Monochromatic quotients,
   products and polynomial sums in the rationals", arXiv:2212.09244,
   https://arxiv.org/abs/2212.09244, DOI: https://doi.org/10.1016/j.disc.2023.113795. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.RationalPowerSum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2212_09244.Defs
public import Papers.arxiv_2212_09244.PolynomialRecurrence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Monochromatic Quotient, Product, and Polynomial-Sum Theorems on $\mathbb{Q}$

Formalization of the main theorem (Theorem 1.2, ), the single-witness abstract
corollary, and Proposition 3.1 from Sections 1 and 3 of Rongzhong Xiao, *Monochromatic quotients,
products and polynomial sums in the rationals* (`arXiv:2212.09244`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2212_09244.exists_mono_infinite_inv_pow_poly_sum`,
  `Papers.arxiv_2212_09244.exists_mono_infinite_pow_poly_sum`,
  `Papers.arxiv_2212_09244.theorem_1_2`: Theorem 1.2 parts (1), (2), and combined
  statement for finite colorings of `ℚ`.
- `Papers.arxiv_2212_09244.exists_mono_rat_inv_pow_and_pow_poly_sum`: single-witness corollary
  stated in the paper's Abstract.
- `Papers.arxiv_2212_09244.arithProgRatMap`, `Papers.arxiv_2212_09244.arithProgRatFamily`,
  `Papers.arxiv_2212_09244.powArithProgRatFamily`,
  `Papers.arxiv_2212_09244.invPowArithProgRatFamily`,
  `Papers.arxiv_2212_09244.isRatRamseyFamily_powArithProgRatFamily`,
  `Papers.arxiv_2212_09244.isRatRamseyFamily_invPowArithProgRatFamily`,
  `Papers.arxiv_2212_09244.isRatRamseyFamily_pow_and_invPowArithProgRatFamily`:
  Proposition 3.1 establishing that `{x, y, x * y ^ n, x + y, ..., x + k * y}` and
  `{x, y, x * y ^ (-n), x + y, ..., x + k * y}` are Ramsey families on `ℚ`.
- `Papers.arxiv_2212_09244.witness_theorem_1_2_floorParityColoring`,
  `Papers.arxiv_2212_09244.witness_prop_3_1_floorParityColoring`,
  `Papers.arxiv_2212_09244.not_mono_floorParityColoring_const_one`: concrete joint non-vacuity
  and zero-constant sharpness witnesses on `ℚ`.

## Source correspondence

- `pattern.tex` (`arXiv:2212.09244`), Abstract (line 93):
  `exists_mono_rat_inv_pow_poly_sum_single`, `exists_mono_rat_pow_poly_sum_single`,
  `exists_mono_rat_inv_pow_and_pow_poly_sum`.
- Theorem 1.2 (, lines 107–113) & Section 3 (lines 197–230):
  `exists_mono_rat_zpow_poly_sum`, `exists_mono_infinite_inv_pow_poly_sum`,
  `exists_mono_infinite_pow_poly_sum`, `theorem_1_2`.
- Proposition 3.1 (lines 233–235): `arithProgRatMap`, `arithProgRatMap_def`,
  `arithProgRatMap_injective`, `arithProgRatFamily`, `mem_arithProgRatFamily_iff`,
  `powArithProgRatFamily`, `powArithProgRatFamily_def`,
  `mem_powArithProgRatFamily_iff`, `invPowArithProgRatFamily`, `invPowArithProgRatFamily_def`,
  `mem_invPowArithProgRatFamily_iff`, `isRatRamseyFamily_powArithProgRatFamily`,
  `isRatRamseyFamily_invPowArithProgRatFamily`,
  `isRatRamseyFamily_pow_and_invPowArithProgRatFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09244

open scoped Pointwise

/-! ### 1. Proof of Theorem 1.2 and Abstract Corollary -/

private lemma three_mul_add_three_lt_pow36 {K : ℕ} (hK : 1 ≤ K) :
    3 * K + 3 < 36 ^ (100 * K) := by
  have hlt1 : 3 * K + 3 < 2 ^ (4 * K) := by
    have hpow : K < 2 ^ K := Nat.lt_two_pow_self
    have h4 : 2 ^ (K + 3) ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow8 : 2 ^ (K + 3) = 8 * 2 ^ K := by rw [pow_add]; ring
    omega
  have hlt2 : 2 ^ (4 * K) ≤ 2 ^ (100 * K) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt3 : 2 ^ (100 * K) ≤ 36 ^ (100 * K) := Nat.pow_le_pow_left (by omega) _
  exact hlt1.trans_le (hlt2.trans hlt3)

private lemma mul_le_pow36_mul {W k : ℕ} : W * k ≤ 36 ^ (100 * W) * k := by
  have h1 : W < 2 ^ W := Nat.lt_two_pow_self
  have h2 : 2 ^ W ≤ 2 ^ (100 * W) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (100 * W) ≤ 36 ^ (100 * W) := Nat.pow_le_pow_left (by omega) _
  exact Nat.mul_le_mul_right k (h1.le.trans (h2.trans h3))

private theorem exists_mono_rat_zpow_poly_sum {κ : Type*} [Finite κ] (k : ℕ) (z : ℤ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    ∃ (y : ℚ) (A : Set ℚ) (col : κ), y ≠ 0 ∧ A.Infinite ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ w ∈ A ∪ (y ^ z • A) ∪ (A + Set.range fun i : Fin k ↦ (p i).eval y), c w = col := by
  classical
  let d : ℕ := Finset.univ.sup fun i : Fin k ↦ (p i).natDegree
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let C : Fin n → Set ℚ := fun m ↦ {q : ℚ | q ≠ 0 ∧ e (c q) = m}
  have hcover : (⋃ m : Fin n, C m) = {q : ℚ | q ≠ 0} := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C]
    exact ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ⟨e (c q), hq, rfl⟩⟩
  obtain ⟨M, hM, Y, H, hHne, hH0, hYthick, hloc⟩ :=
    exists_multiplicative_thick_localization_rat C hcover
  have hYne : ∀ l : Fin M, (Y l).Nonempty := by
    intro l
    by_contra hl
    rw [Finset.not_nonempty_iff_eq_empty] at hl
    have hmt := hYthick l
    rw [hl, isMultiplicativelyThickRat_iff] at hmt
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.preimage_empty] at hmt
    obtain ⟨u, hu⟩ := Set.isThickSet_iff.mp hmt {1}
    exact hu 1 (Finset.mem_singleton_self 1)
  let s : ℚ := min (H.min' hHne) 0 - 1
  have hs_ne : s ≠ 0 := by
    have hs_neg : s < 0 := by linarith [min_le_right (H.min' hHne) 0]
    exact hs_neg.ne
  let F : Finset ℚ := insert s H
  have hF0 : ∀ f ∈ F, f ≠ 0 := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfH
    · exact hs_ne
    · exact hH0 f hfH
  have hFcard : 1 ≤ F.card := Finset.card_pos.mpr ⟨s, Finset.mem_insert_self s H⟩
  let AuxColor := Fin M × (Fin n → ↥F)
  let lSet : ℚ → Finset (Fin M) := fun x ↦
    Finset.univ.filter fun l : Fin M ↦ ∀ m ∈ Y l, x ∈ (H : Set ℚ) * C m
  have hlSet_ne : ∀ {x : ℚ}, x ≠ 0 → (lSet x).Nonempty := fun {x} hx ↦
    let ⟨l, hl⟩ := hloc x hx; ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
  let lOf : ℚ → Fin M := fun x ↦
    if hx : x ≠ 0 then (lSet x).min' (hlSet_ne hx) else ⟨0, hM⟩
  have hlOf_mem : ∀ {x : ℚ}, x ≠ 0 → lOf x ∈ lSet x := fun {x} hx ↦ by
    dsimp only [lOf]; split_ifs; exact Finset.min'_mem (lSet x) (hlSet_ne hx)
  have hlOf_spec : ∀ {x : ℚ}, x ≠ 0 → ∀ m ∈ Y (lOf x), x ∈ (H : Set ℚ) * C m :=
    fun {x} hx m hm ↦ (Finset.mem_filter.mp (hlOf_mem hx)).2 m hm
  let fSet : ℚ → Fin n → Finset ℚ := fun x m ↦ H.filter fun f ↦ f⁻¹ * x ∈ C m
  have hfSet_ne : ∀ {x : ℚ}, x ≠ 0 → ∀ m ∈ Y (lOf x), (fSet x m).Nonempty := by
    intro x hx m hm
    obtain ⟨f, hfH, q, hqC, hfq⟩ := hlOf_spec hx m hm
    have hf0 : f ≠ 0 := hH0 f (Finset.mem_coe.mp hfH)
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hfH, ?_⟩⟩
    rwa [← hfq, inv_mul_cancel_left₀ hf0]
  let fOf : ℚ → Fin n → ↥F := fun x m ↦
    if hx : x ≠ 0 then
      if hm : m ∈ Y (lOf x) then
        ⟨(fSet x m).min' (hfSet_ne hx m hm),
          Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1⟩
      else ⟨s, Finset.mem_insert_self s H⟩
    else ⟨s, Finset.mem_insert_self s H⟩
  let auxCol : ℚ → AuxColor := fun x ↦ (lOf x, fOf x)
  have hauxCol_spec : ∀ {x : ℚ}, x ≠ 0 → ∀ m ∈ Y (auxCol x).1,
      ((auxCol x).2 m : ℚ)⁻¹ * x ∈ C m := by
    intro x hx m hm
    have hmem : (fSet x m).min' (hfSet_ne hx m hm) ∈ fSet x m :=
      Finset.min'_mem (fSet x m) (hfSet_ne hx m hm)
    have hf_eq : ((auxCol x).2 m : ℚ) = (fSet x m).min' (hfSet_ne hx m hm) := by
      dsimp only [auxCol, fOf]
      split_ifs
      rfl
    rw [hf_eq]
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨col₁, hA₁⟩ := exists_isAddPiecewiseSyndeticSet_inter_fiber
    isAddPiecewiseSyndeticSet_ne_zero_rat auxCol
  let N : ℕ := 36 ^ (100 * M * F.card ^ n)
  let T : ℕ := 36 ^ (100 * N * F.card) * k
  have hN_bound : 3 * (M * F.card ^ n) + 3 < N := by
    have hK : 1 ≤ M * F.card ^ n := Nat.mul_pos hM (Nat.pow_pos hFcard)
    simpa only [N, mul_assoc] using three_mul_add_three_lt_pow36 hK
  have hStep : ∀ t ≤ N, ∃ (y : ℕ → ℚ) (colSeq : ℕ → AuxColor) (A : ℕ → Set ℚ),
      (∀ b < t, y b ≠ 0) ∧
      (∀ s ≤ t, Set.IsAddPiecewiseSyndeticSet (A s)) ∧
      (∀ x ∈ A 0, x ≠ 0) ∧
      (∀ s ≤ t, ∀ x ∈ A s, auxCol (x * (∏ b ∈ Finset.range s, y b) ^ z) = colSeq s) ∧
      (∀ s < t, A (s + 1) ⊆ A s) ∧
      (∀ s < t, ∀ x ∈ A (s + 1), ∀ cIdx ≤ s, ∀ f ∈ F, ∀ i : Fin k,
        x + (∏ b ∈ Finset.range cIdx, y b) ^ (-z) * f *
          (p i).eval (∏ b ∈ Finset.Ico cIdx (s + 1), y b) ∈ A s) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 1, fun _ ↦ col₁, fun _ ↦ {x ∈ {q : ℚ | q ≠ 0} | auxCol x = col₁}, ?_⟩
      refine ⟨fun _ hb ↦ absurd hb (Nat.not_lt_zero _), fun s hs ↦ ?_,
        fun _ hx ↦ hx.1, fun s hs x hx ↦ ?_,
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
      · exact hA₁
      · rw [Nat.le_zero.mp hs, Finset.range_zero, Finset.prod_empty, one_zpow, mul_one]
        exact hx.2
    | succ t ih =>
      intro htN
      obtain ⟨y, colSeq, A, hy0, hA_ps, hA0_ne0, hA_col, hA_sub, hA_shift⟩ :=
        ih (Nat.le_of_succ_le htN)
      let Q : Finset (Polynomial ℚ) :=
        ((Finset.range (t + 1)) ×ˢ (F ×ˢ (Finset.univ : Finset (Fin k)))).image
          fun ⟨cIdx, f, i⟩ ↦
            Polynomial.C ((∏ b ∈ Finset.range cIdx, y b) ^ (-z) * f) *
              (p i).comp (Polynomial.C (∏ b ∈ Finset.Ico cIdx t, y b) * Polynomial.X)
      have hQcard : Q.card ≤ T := by
        have h1 : Q.card ≤
            ((Finset.range (t + 1)) ×ˢ (F ×ˢ (Finset.univ : Finset (Fin k)))).card :=
          Finset.card_image_le
        have h2 : ((Finset.range (t + 1)) ×ˢ (F ×ˢ (Finset.univ : Finset (Fin k)))).card =
            (t + 1) * F.card * k := by
          rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_fin,
            mul_assoc]
        have h3 : (t + 1) * F.card * k ≤ N * F.card * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_right F.card htN)
        exact (h1.trans h2.le).trans
          (h3.trans (by simpa only [T, mul_assoc] using
            mul_le_pow36_mul (W := N * F.card) (k := k)))
      have hQ_deg0 : ∀ q ∈ Q, q.natDegree ≤ d ∧ q.eval 0 = 0 := by
        rintro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨cIdx, f, i⟩, _, rfl⟩
        refine ⟨?_, ?_⟩
        · have hdeg_in : (Polynomial.C (∏ b ∈ Finset.Ico cIdx t, y b) *
              Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
          exact (Polynomial.natDegree_C_mul_le _ _).trans <|
            Polynomial.natDegree_comp_le.trans <|
              (Nat.mul_le_mul_left _ hdeg_in).trans <| by
                simpa only [mul_one] using
                  Finset.le_sup (f := fun j : Fin k ↦ (p j).natDegree) (Finset.mem_univ i)
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_X, mul_zero, hp i, mul_zero]
      obtain ⟨r, _, hIPStar⟩ :=
        isIPrStar_addPiecewiseSyndetic_finset_polynomial_eval_rat (hA_ps t le_rfl) T d
      obtain ⟨S, hSIP, hSsub⟩ := (hYthick (colSeq t).1).exists_isIPrSet r
      obtain ⟨y₀, hy₀_ret, hy₀_S⟩ := (hIPStar Q hQcard hQ_deg0) hSIP
      have hy₀_ne : y₀ ≠ 0 := (hSsub hy₀_S).2
      have hy₀_ps : Set.IsAddPiecewiseSyndeticSet (A t ∩ ⋂ q ∈ Q, (-q.eval y₀) +ᵥ A t) :=
        hy₀_ret
      let y' : ℕ → ℚ := Function.update y t y₀
      have hprod_range_eq : ∀ s ≤ t,
          (∏ b ∈ Finset.range s, y' b) = ∏ b ∈ Finset.range s, y b := by
        intro s hs
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        exact Function.update_of_ne ((Finset.mem_range.mp hb).trans_le hs).ne y₀ y
      have hprod_Ico_eq : ∀ cIdx s, s ≤ t →
          (∏ b ∈ Finset.Ico cIdx s, y' b) = ∏ b ∈ Finset.Ico cIdx s, y b := by
        intro cIdx s hs
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        exact Function.update_of_ne ((Finset.mem_Ico.mp hb).2.trans_le hs).ne y₀ y
      obtain ⟨colNext, hANext_ps⟩ := exists_isAddPiecewiseSyndeticSet_inter_fiber hy₀_ps
        (fun x ↦ auxCol (x * (∏ b ∈ Finset.range (t + 1), y' b) ^ z))
      let ANext : Set ℚ :=
        {x ∈ A t ∩ ⋂ q ∈ Q, (-q.eval y₀) +ᵥ A t |
          auxCol (x * (∏ b ∈ Finset.range (t + 1), y' b) ^ z) = colNext}
      let colSeq' : ℕ → AuxColor := Function.update colSeq (t + 1) colNext
      let A' : ℕ → Set ℚ := Function.update A (t + 1) ANext
      refine ⟨y', colSeq', A', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbt | rfl
        · simpa only [y', Function.update_of_ne hbt.ne] using hy0 b hbt
        · simpa only [y', Function.update_self] using hy₀_ne
      · intro s hs
        rcases Nat.le_succ_iff_eq_or_le.mp hs with rfl | hst
        · simpa only [A', Function.update_self] using hANext_ps
        · simpa only [A', Function.update_of_ne (Nat.lt_succ_of_le hst).ne] using hA_ps s hst
      · intro x hx
        rw [show A' 0 = A 0 from Function.update_of_ne (Nat.zero_ne_add_one t) ANext A] at hx
        exact hA0_ne0 x hx
      · intro s hs x hx
        rcases Nat.le_succ_iff_eq_or_le.mp hs with rfl | hst
        · simp only [A', Function.update_self] at hx
          simp only [colSeq', Function.update_self]
          exact hx.2
        · have hne : s ≠ t + 1 := (Nat.lt_succ_of_le hst).ne
          simp only [A', Function.update_of_ne hne] at hx
          simp only [colSeq', Function.update_of_ne hne, hprod_range_eq s hst]
          exact hA_col s hst x hx
      · intro s hs x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hst | hst
        · simp only [A', Function.update_of_ne (by omega : s + 1 ≠ t + 1)] at hx
          simp only [A', Function.update_of_ne (by omega : s ≠ t + 1)]
          exact hA_sub s hst hx
        · subst hst
          simp only [A', Function.update_self] at hx
          simp only [A', Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self s))]
          exact hx.1.1
      · intro s hs x hx cIdx hc f hf i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hst | hst
        · have hs1_ne : s + 1 ≠ t + 1 := by omega
          have hs_ne : s ≠ t + 1 := by omega
          simp only [A', Function.update_of_ne hs1_ne] at hx
          simp only [A', Function.update_of_ne hs_ne]
          rw [hprod_range_eq cIdx (hc.trans hst.le), hprod_Ico_eq cIdx (s + 1) hst]
          exact hA_shift s hst x hx cIdx hc f hf i
        · subst hst
          simp only [A', Function.update_self] at hx
          simp only [A', Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self s))]
          have hmem : (Polynomial.C ((∏ b ∈ Finset.range cIdx, y b) ^ (-z) * f) *
              (p i).comp (Polynomial.C (∏ b ∈ Finset.Ico cIdx s, y b) * Polynomial.X)) ∈ Q :=
            Finset.mem_image.mpr ⟨⟨cIdx, f, i⟩, Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc),
                Finset.mem_product.mpr ⟨hf, Finset.mem_univ i⟩⟩, rfl⟩
          have hxret : x + (Polynomial.C ((∏ b ∈ Finset.range cIdx, y b) ^ (-z) * f) *
              (p i).comp (Polynomial.C (∏ b ∈ Finset.Ico cIdx s, y b) *
                Polynomial.X)).eval y₀ ∈ A s := by
            have hv := Set.mem_iInter₂.mp hx.1.2 _ hmem
            rw [← Set.leftAddPreimageSet_eq_neg_vadd, Set.mem_leftAddPreimageSet_iff, add_comm]
              at hv
            exact hv
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_X] at hxret
          rw [hprod_range_eq cIdx hc, Finset.prod_Ico_succ_top hc,
            hprod_Ico_eq cIdx s le_rfl, show y' s = y₀ from Function.update_self s y₀ y]
          exact hxret
  obtain ⟨ySeq, colSeq, ASeq, hy0, hA_ps, hA0_ne0, hA_col, hA_sub, hA_shift⟩ := hStep N le_rfl
  have hA_sub_le : ∀ {s t : ℕ}, t ≤ N → s ≤ t → ASeq t ⊆ ASeq s := by
    intro s t ht hst
    induction hst with
    | refl => exact Set.Subset.rfl
    | @step m _ ih =>
      exact (hA_sub m (Nat.lt_of_succ_le ht)).trans (ih (Nat.le_of_succ_le ht))
  let idxMap : Fin (Fintype.card AuxColor + 1) → AuxColor := fun t ↦ colSeq (3 * t.1 + 3)
  obtain ⟨t₁, t₂, htne, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt idxMap (by simp)
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ htne.symm hteq.symm (lt_of_le_of_ne (not_lt.mp hlt) htne.symm)
  let η : ℕ := 3 * t₁.1 + 3
  let j : ℕ := 3 * t₂.1 + 3
  have hηj3 : η + 3 ≤ j := by
    have : t₁.1 + 1 ≤ t₂.1 := hlt
    dsimp only [η, j]; omega
  have hj_lt : j < N := by
    have ht₂_le : t₂.1 ≤ Fintype.card AuxColor := Nat.le_of_lt_succ t₂.isLt
    have hcard_eq : Fintype.card AuxColor = M * F.card ^ n := by
      simp only [AuxColor, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin]
    have hj_le : j ≤ 3 * (M * F.card ^ n) + 3 := by dsimp only [j]; omega
    exact hj_le.trans_lt hN_bound
  have hη_lt : η < N := by omega
  have hη_le_j : η ≤ j := by omega
  have hcol_eq : colSeq η = colSeq j := hteq
  let col₀ : AuxColor := colSeq j
  obtain ⟨m, hmY⟩ := hYne col₀.1
  let f_m : ℚ := (col₀.2 m : ℚ)
  have hf_mF : f_m ∈ F := (col₀.2 m).2
  have hf_m0 : f_m ≠ 0 := hF0 f_m hf_mF
  let pyEta : ℚ := ∏ b ∈ Finset.range η, ySeq b
  let pyJ : ℚ := ∏ b ∈ Finset.range j, ySeq b
  let yProd : ℚ := ∏ b ∈ Finset.Ico η j, ySeq b
  have hpyEta0 : pyEta ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ hy0 b ((Finset.mem_range.mp hb).trans hη_lt)
  have hpyJ0 : pyJ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ hy0 b ((Finset.mem_range.mp hb).trans hj_lt)
  have hyProd0 : yProd ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ hy0 b ((Finset.mem_Ico.mp hb).2.trans hj_lt)
  have hprod_split : pyEta * yProd = pyJ := Finset.prod_range_mul_prod_Ico ySeq hη_le_j
  let A_out : Set ℚ := (fun x' : ℚ ↦ f_m⁻¹ * x' * pyEta ^ z) '' ASeq j
  have hinj : Function.Injective (fun x' : ℚ ↦ f_m⁻¹ * x' * pyEta ^ z) := by
    intro a b hab
    have hcanc : (f_m⁻¹ * pyEta ^ z) * a = (f_m⁻¹ * pyEta ^ z) * b := by linarith
    exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hf_m0) (zpow_ne_zero z hpyEta0)) hcanc
  have hA_out_inf : A_out.Infinite := (hA_ps j hj_lt.le).infinite.image hinj.injOn
  refine ⟨yProd, A_out, e.symm m, hyProd0, hA_out_inf, ?_, ?_⟩
  · rintro _ ⟨x', hx', rfl⟩
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hf_m0)
      (hA0_ne0 x' (hA_sub_le hj_lt.le (Nat.zero_le j) hx'))) (zpow_ne_zero z hpyEta0)
  · intro w hw
    rcases hw with (⟨x', hx', rfl⟩ | ⟨x, ⟨x', hx', rfl⟩, rfl⟩) |
        ⟨x, ⟨x', hx', rfl⟩, d, ⟨i, rfl⟩, rfl⟩
    · have hx'_eta : x' ∈ ASeq η := hA_sub_le hj_lt.le hη_le_j hx'
      have hx'_ne : x' ≠ 0 := hA0_ne0 x' (hA_sub_le hj_lt.le (Nat.zero_le j) hx')
      have harg_ne : x' * pyEta ^ z ≠ 0 := mul_ne_zero hx'_ne (zpow_ne_zero z hpyEta0)
      have hcol : auxCol (x' * pyEta ^ z) = col₀ :=
        (hA_col η hη_lt.le x' hx'_eta).trans hcol_eq
      have hC := hauxCol_spec harg_ne m (hcol ▸ hmY)
      rw [hcol] at hC
      change f_m⁻¹ * (x' * pyEta ^ z) ∈ C m at hC
      rw [← mul_assoc] at hC
      simpa only [Equiv.symm_apply_apply] using congrArg e.symm hC.2
    · have hx'_ne : x' ≠ 0 := hA0_ne0 x' (hA_sub_le hj_lt.le (Nat.zero_le j) hx')
      have harg_ne : x' * pyJ ^ z ≠ 0 := mul_ne_zero hx'_ne (zpow_ne_zero z hpyJ0)
      have hcol : auxCol (x' * pyJ ^ z) = col₀ := hA_col j hj_lt.le x' hx'
      have hC := hauxCol_spec harg_ne m (hcol ▸ hmY)
      rw [hcol] at hC
      change f_m⁻¹ * (x' * pyJ ^ z) ∈ C m at hC
      have hrew : yProd ^ z • (f_m⁻¹ * x' * pyEta ^ z) = f_m⁻¹ * (x' * pyJ ^ z) := by
        rw [smul_eq_mul]
        calc
          yProd ^ z * (f_m⁻¹ * x' * pyEta ^ z)
              = f_m⁻¹ * (x' * (pyEta ^ z * yProd ^ z)) := by ring
          _ = f_m⁻¹ * (x' * (pyEta * yProd) ^ z) := by rw [mul_zpow]
          _ = f_m⁻¹ * (x' * pyJ ^ z) := by rw [hprod_split]
      rw [← hrew] at hC
      simpa only [Equiv.symm_apply_apply] using congrArg e.symm hC.2
    · have hj_pred_lt : j - 1 < N := by omega
      have hj_eq : j - 1 + 1 = j := by omega
      have hη_le_pred : η ≤ j - 1 := by omega
      have hx'_pred : x' ∈ ASeq (j - 1 + 1) := hj_eq.symm ▸ hx'
      have hw_pred : x' + pyEta ^ (-z) * f_m * (p i).eval yProd ∈ ASeq (j - 1) := by
        have hs := hA_shift (j - 1) hj_pred_lt x' hx'_pred η hη_le_pred f_m hf_mF i
        simpa only [hj_eq] using hs
      have hw_eta : x' + pyEta ^ (-z) * f_m * (p i).eval yProd ∈ ASeq η :=
        hA_sub_le hj_pred_lt.le hη_le_pred hw_pred
      have hw_ne : x' + pyEta ^ (-z) * f_m * (p i).eval yProd ≠ 0 :=
        hA0_ne0 _ (hA_sub_le hη_lt.le (Nat.zero_le η) hw_eta)
      have harg_ne : (x' + pyEta ^ (-z) * f_m * (p i).eval yProd) * pyEta ^ z ≠ 0 :=
        mul_ne_zero hw_ne (zpow_ne_zero z hpyEta0)
      have hcol : auxCol ((x' + pyEta ^ (-z) * f_m * (p i).eval yProd) * pyEta ^ z) = col₀ :=
        (hA_col η hη_lt.le _ hw_eta).trans hcol_eq
      have hC := hauxCol_spec harg_ne m (hcol ▸ hmY)
      rw [hcol] at hC
      change f_m⁻¹ * ((x' + pyEta ^ (-z) * f_m * (p i).eval yProd) * pyEta ^ z) ∈ C m at hC
      have hzpow_inv : pyEta ^ (-z) * pyEta ^ z = 1 := by
        rw [← zpow_add₀ hpyEta0, neg_add_cancel, zpow_zero]
      have hrew : f_m⁻¹ * ((x' + pyEta ^ (-z) * f_m * (p i).eval yProd) * pyEta ^ z) =
          f_m⁻¹ * x' * pyEta ^ z + (p i).eval yProd := by
        calc
          f_m⁻¹ * ((x' + pyEta ^ (-z) * f_m * (p i).eval yProd) * pyEta ^ z)
              = f_m⁻¹ * x' * pyEta ^ z +
                  (f_m⁻¹ * f_m) * (pyEta ^ (-z) * pyEta ^ z) * (p i).eval yProd := by ring
          _ = f_m⁻¹ * x' * pyEta ^ z + 1 * 1 * (p i).eval yProd := by
              rw [inv_mul_cancel₀ hf_m0, hzpow_inv]
          _ = f_m⁻¹ * x' * pyEta ^ z + (p i).eval yProd := by ring
      rw [hrew] at hC
      simpa only [Equiv.symm_apply_apply] using congrArg e.symm hC.2

/-- **Theorem 1.2 (part 1)**: for `k a : ℕ`, zero-constant polynomials `p : Fin k → Polynomial ℚ`,
and any finite coloring `c : ℚ → κ`, there exist a nonzero `y : ℚ`, an infinite subset
`A ⊆ ℚ \ {0}`, and a color `col : κ` such that
`A ∪ ((y ^ a)⁻¹ • A) ∪ (A + Set.range fun i ↦ (p i).eval y)` is monochromatic of color `col`. -/
theorem exists_mono_infinite_inv_pow_poly_sum {κ : Type*} [Finite κ] (k a : ℕ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    ∃ (y : ℚ) (A : Set ℚ) (col : κ), y ≠ 0 ∧ A.Infinite ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ w ∈ A ∪ ((y ^ a)⁻¹ • A) ∪ (A + Set.range fun i : Fin k ↦ (p i).eval y), c w = col := by
  obtain ⟨y, A, col, hy0, hAinf, hAne0, hmono⟩ := exists_mono_rat_zpow_poly_sum k (-(a : ℤ)) p hp c
  refine ⟨y, A, col, hy0, hAinf, hAne0, ?_⟩
  simpa only [zpow_neg, zpow_natCast] using hmono

/-- **Theorem 1.2 (part 2)**: for `k a : ℕ`, zero-constant polynomials `p : Fin k → Polynomial ℚ`,
and any finite coloring `c : ℚ → κ`, there exist a nonzero `u : ℚ`, an infinite subset
`B ⊆ ℚ \ {0}`, and a color `col : κ` such that
`B ∪ (u ^ a • B) ∪ (B + Set.range fun i ↦ (p i).eval u)` is monochromatic of color `col`. -/
theorem exists_mono_infinite_pow_poly_sum {κ : Type*} [Finite κ] (k a : ℕ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    ∃ (u : ℚ) (B : Set ℚ) (col : κ), u ≠ 0 ∧ B.Infinite ∧ (∀ v ∈ B, v ≠ 0) ∧
      ∀ w ∈ B ∪ (u ^ a • B) ∪ (B + Set.range fun i : Fin k ↦ (p i).eval u), c w = col := by
  obtain ⟨u, B, col, hu0, hBinf, hBne0, hmono⟩ := exists_mono_rat_zpow_poly_sum k (a : ℤ) p hp c
  refine ⟨u, B, col, hu0, hBinf, hBne0, ?_⟩
  simpa only [zpow_natCast] using hmono

/-- **Theorem 1.2**: combined statement of parts (1) and (2) for any finite
coloring of `ℚ`. -/
theorem theorem_1_2 {κ : Type*} [Finite κ] (k a : ℕ) (p : Fin k → Polynomial ℚ)
    (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    (∃ (y : ℚ) (A : Set ℚ) (col : κ), y ≠ 0 ∧ A.Infinite ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ w ∈ A ∪ ((y ^ a)⁻¹ • A) ∪ (A + Set.range fun i : Fin k ↦ (p i).eval y), c w = col) ∧
    (∃ (u : ℚ) (B : Set ℚ) (col : κ), u ≠ 0 ∧ B.Infinite ∧ (∀ v ∈ B, v ≠ 0) ∧
      ∀ w ∈ B ∪ (u ^ a • B) ∪ (B + Set.range fun i : Fin k ↦ (p i).eval u), c w = col) :=
  ⟨exists_mono_infinite_inv_pow_poly_sum k a p hp c,
    exists_mono_infinite_pow_poly_sum k a p hp c⟩

/-- Single-witness quotient part of the Abstract corollary: nonzero `x, y : ℚ` with
`{x, x / y ^ a, x + p_i(y)}` monochromatic. -/
theorem exists_mono_rat_inv_pow_poly_sum_single {κ : Type*} [Finite κ] (k a : ℕ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), x ≠ 0 ∧ y ≠ 0 ∧ c x = col ∧ c (x / y ^ a) = col ∧
      ∀ i : Fin k, c (x + (p i).eval y) = col := by
  obtain ⟨y, A, col, hy0, hAinf, hAne0, hmono⟩ := exists_mono_infinite_inv_pow_poly_sum k a p hp c
  obtain ⟨x, hxA⟩ := hAinf.nonempty
  refine ⟨x, y, col, hAne0 x hxA, hy0, ?_, ?_, ?_⟩
  · exact hmono x (Or.inl (Or.inl hxA))
  · rw [div_eq_inv_mul]
    exact hmono ((y ^ a)⁻¹ * x) (Or.inl (Or.inr ⟨x, hxA, rfl⟩))
  · intro i
    exact hmono (x + (p i).eval y) (Or.inr ⟨x, hxA, (p i).eval y, ⟨i, rfl⟩, rfl⟩)

/-- Single-witness product part of the Abstract corollary: nonzero `v, u : ℚ` with
`{v, v * u ^ a, v + p_i(u)}` monochromatic. -/
theorem exists_mono_rat_pow_poly_sum_single {κ : Type*} [Finite κ] (k a : ℕ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    ∃ (v u : ℚ) (col : κ), v ≠ 0 ∧ u ≠ 0 ∧ c v = col ∧ c (v * u ^ a) = col ∧
      ∀ i : Fin k, c (v + (p i).eval u) = col := by
  obtain ⟨u, B, col, hu0, hBinf, hBne0, hmono⟩ := exists_mono_infinite_pow_poly_sum k a p hp c
  obtain ⟨v, hvB⟩ := hBinf.nonempty
  refine ⟨v, u, col, hBne0 v hvB, hu0, ?_, ?_, ?_⟩
  · exact hmono v (Or.inl (Or.inl hvB))
  · rw [mul_comm]
    exact hmono (u ^ a * v) (Or.inl (Or.inr ⟨v, hvB, rfl⟩))
  · intro i
    exact hmono (v + (p i).eval u) (Or.inr ⟨v, hvB, (p i).eval u, ⟨i, rfl⟩, rfl⟩)

/-- **Abstract Corollary**: for `k a : ℕ`, zero-constant `p : Fin k → Polynomial ℚ`, and any
finite coloring `c : ℚ → κ`, there exist nonzero `x, y : ℚ` with `{x, x / y ^ a, x + p_i(y)}`
monochromatic and nonzero `v, u : ℚ` with `{v, v * u ^ a, v + p_i(u)}` monochromatic. -/
theorem exists_mono_rat_inv_pow_and_pow_poly_sum {κ : Type*} [Finite κ] (k a : ℕ)
    (p : Fin k → Polynomial ℚ) (hp : ∀ i : Fin k, (p i).eval 0 = 0) (c : ℚ → κ) :
    (∃ (x y : ℚ) (col : κ), x ≠ 0 ∧ y ≠ 0 ∧ c x = col ∧ c (x / y ^ a) = col ∧
      ∀ i : Fin k, c (x + (p i).eval y) = col) ∧
    (∃ (v u : ℚ) (col : κ), v ≠ 0 ∧ u ≠ 0 ∧ c v = col ∧ c (v * u ^ a) = col ∧
      ∀ i : Fin k, c (v + (p i).eval u) = col) :=
  ⟨exists_mono_rat_inv_pow_poly_sum_single k a p hp c,
    exists_mono_rat_pow_poly_sum_single k a p hp c⟩

/-! ### 2. Proposition 3.1: Power-Product and Quotient Arithmetic-Progression Ramsey Families -/

/-- The linear arithmetic-progression map `(x, y) ↦ x + j * y` on `ℚ`. -/
def arithProgRatMap (j : ℕ) (x : Fin 2 → ℚ) : ℚ := x 0 + (j : ℚ) * x 1

/-- Definitional unfolding of `arithProgRatMap`. -/
theorem arithProgRatMap_def (j : ℕ) :
    arithProgRatMap j = fun x : Fin 2 → ℚ ↦ x 0 + (j : ℚ) * x 1 := by rfl

/-- Injectivity of `arithProgRatMap`. -/
theorem arithProgRatMap_injective : Function.Injective arithProgRatMap := by
  intro a b h
  have h01 := congrFun h ![0, 1]
  simp only [arithProgRatMap, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, mul_one,
    Nat.cast_inj] at h01
  exact h01

/-- The base arithmetic-progression family `{(x, y) ↦ x, y, x + y, ..., x + k * y}` on `ℚ`. -/
def arithProgRatFamily (k : ℕ) : Finset ((Fin 2 → ℚ) → ℚ) :=
  (((Finset.Icc 1 k).map ⟨arithProgRatMap, arithProgRatMap_injective⟩).cons
    (fun x : Fin 2 → ℚ ↦ x 0) (by
      simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro j hj h
      have h01 := congrFun h ![0, 1]
      simp only [arithProgRatMap, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
        mul_one] at h01
      exact Nat.cast_ne_zero.mpr (by omega) h01)).cons
    (fun x : Fin 2 → ℚ ↦ x 1) (by
      simp only [Finset.mem_cons, Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk,
        not_or, not_exists, not_and]
      refine ⟨fun h ↦ by simpa using congrFun h ![1, 0], fun j _ h ↦ ?_⟩
      have h10 := congrFun h ![1, 0]
      simp only [arithProgRatMap, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        add_zero] at h10
      exact one_ne_zero h10)

/-- Membership characterization for `arithProgRatFamily`. -/
@[simp, grind =]
theorem mem_arithProgRatFamily_iff {k : ℕ} {f : (Fin 2 → ℚ) → ℚ} :
    f ∈ arithProgRatFamily k ↔
      f = (fun x ↦ x 0) ∨ f = (fun x ↦ x 1) ∨
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ f = (fun x ↦ x 0 + (j : ℚ) * x 1) := by
  simp only [arithProgRatFamily, Finset.mem_cons, Finset.mem_map, Finset.mem_Icc,
    Function.Embedding.coeFn_mk, arithProgRatMap_def]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, hj1, hjk, rfl⟩)
  · rintro (rfl | rfl | ⟨j, hj1, hjk, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, ⟨hj1, hjk⟩, rfl⟩)

/-- The family `{(x, y) ↦ x, y, x * y ^ n, x + y, ..., x + k * y}` on `ℚ`. -/
def powArithProgRatFamily (k n : ℕ) : Finset ((Fin 2 → ℚ) → ℚ) :=
  if hn : n = 0 then arithProgRatFamily k
  else (arithProgRatFamily k).cons (fun x : Fin 2 → ℚ ↦ x 0 * x 1 ^ n) (by
    rw [mem_arithProgRatFamily_iff]
    rintro (h | h | ⟨j, _, _, h⟩)
    · have h10 := congrFun h ![1, 0]; simp [zero_pow hn] at h10
    · have h21 := congrFun h ![2, 1]; simp at h21
    · have h10 := congrFun h ![1, 0]; simp [zero_pow hn] at h10)

/-- Definitional unfolding of `powArithProgRatFamily`. -/
theorem powArithProgRatFamily_def (k n : ℕ) :
    powArithProgRatFamily k n =
      if hn : n = 0 then arithProgRatFamily k
      else (arithProgRatFamily k).cons (fun x : Fin 2 → ℚ ↦ x 0 * x 1 ^ n) (by
        rw [mem_arithProgRatFamily_iff]
        rintro (h | h | ⟨j, _, _, h⟩)
        · have h10 := congrFun h ![1, 0]; simp [zero_pow hn] at h10
        · have h21 := congrFun h ![2, 1]; simp at h21
        · have h10 := congrFun h ![1, 0]; simp [zero_pow hn] at h10) := by
  rfl

/-- Membership characterization for `powArithProgRatFamily`. -/
@[simp, grind =]
theorem mem_powArithProgRatFamily_iff {k n : ℕ} {f : (Fin 2 → ℚ) → ℚ} :
    f ∈ powArithProgRatFamily k n ↔
      f = (fun x ↦ x 0) ∨ f = (fun x ↦ x 1) ∨ f = (fun x ↦ x 0 * x 1 ^ n) ∨
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ f = (fun x ↦ x 0 + (j : ℚ) * x 1) := by
  by_cases hn : n = 0
  · subst hn
    simp only [powArithProgRatFamily, ↓reduceDIte, mem_arithProgRatFamily_iff, pow_zero, mul_one]
    tauto
  · simp only [powArithProgRatFamily, hn, ↓reduceDIte, Finset.mem_cons,
      mem_arithProgRatFamily_iff]
    tauto

/-- The family `{(x, y) ↦ x, y, x * y ^ (-n), x + y, ..., x + k * y}` on `ℚ`. -/
def invPowArithProgRatFamily (k n : ℕ) : Finset ((Fin 2 → ℚ) → ℚ) :=
  if hn : n = 0 then arithProgRatFamily k
  else (arithProgRatFamily k).cons (fun x : Fin 2 → ℚ ↦ x 0 * x 1 ^ (-(n : ℤ))) (by
    rw [mem_arithProgRatFamily_iff]
    have hnz : (-(n : ℤ)) ≠ 0 := Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)
    rintro (h | h | ⟨j, _, _, h⟩)
    · have h10 := congrFun h ![1, 0]; simp [zero_zpow _ hnz] at h10
    · have h21 := congrFun h ![2, 1]; simp at h21
    · have h10 := congrFun h ![1, 0]; simp [zero_zpow _ hnz] at h10)

/-- Definitional unfolding of `invPowArithProgRatFamily`. -/
theorem invPowArithProgRatFamily_def (k n : ℕ) :
    invPowArithProgRatFamily k n =
      if hn : n = 0 then arithProgRatFamily k
      else (arithProgRatFamily k).cons (fun x : Fin 2 → ℚ ↦ x 0 * x 1 ^ (-(n : ℤ))) (by
        rw [mem_arithProgRatFamily_iff]
        have hnz : (-(n : ℤ)) ≠ 0 := Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)
        rintro (h | h | ⟨j, _, _, h⟩)
        · have h10 := congrFun h ![1, 0]; simp [zero_zpow _ hnz] at h10
        · have h21 := congrFun h ![2, 1]; simp at h21
        · have h10 := congrFun h ![1, 0]; simp [zero_zpow _ hnz] at h10) := by
  rfl

/-- Membership characterization for `invPowArithProgRatFamily`. -/
@[simp, grind =]
theorem mem_invPowArithProgRatFamily_iff {k n : ℕ} {f : (Fin 2 → ℚ) → ℚ} :
    f ∈ invPowArithProgRatFamily k n ↔
      f = (fun x ↦ x 0) ∨ f = (fun x ↦ x 1) ∨ f = (fun x ↦ x 0 * x 1 ^ (-(n : ℤ))) ∨
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ f = (fun x ↦ x 0 + (j : ℚ) * x 1) := by
  by_cases hn : n = 0
  · subst hn
    simp only [invPowArithProgRatFamily, ↓reduceDIte, mem_arithProgRatFamily_iff,
      Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    tauto
  · simp only [invPowArithProgRatFamily, hn, ↓reduceDIte, Finset.mem_cons,
      mem_arithProgRatFamily_iff]
    tauto

/-- **Proposition 3.1 (product part)**: `powArithProgRatFamily k n` is a Ramsey family on `ℚ`. -/
theorem isRatRamseyFamily_powArithProgRatFamily (k n : ℕ) :
    IsRatRamseyFamily (powArithProgRatFamily k n) := by
  rw [isRatRamseyFamily_iff]
  intro κ _ c
  obtain ⟨x, y, col, hy1, hyx, hcx, hcy, hcxy, hap⟩ :=
    Combinatorics.exists_mono_rat_pow_and_arithProg k n c
  let z : Fin 2 → ℚ := ![x, y]
  have hx0 : z 0 ≠ 0 := ((zero_lt_one.trans hy1).trans hyx).ne'
  have hy0 : z 1 ≠ 0 := (zero_lt_one.trans hy1).ne'
  refine ⟨z, col, fun j ↦ by fin_cases j <;> assumption, fun f hf ↦ ?_⟩
  rcases mem_powArithProgRatFamily_iff.mp hf with rfl | rfl | rfl | ⟨j, hj1, hjk, rfl⟩
  · exact hcx
  · exact hcy
  · exact hcxy
  · exact hap j hj1 hjk

/-- **Proposition 3.1 (quotient part)**: `invPowArithProgRatFamily k n` is a Ramsey family on `ℚ`.
-/
theorem isRatRamseyFamily_invPowArithProgRatFamily (k n : ℕ) :
    IsRatRamseyFamily (invPowArithProgRatFamily k n) := by
  rw [isRatRamseyFamily_iff]
  intro κ _ c
  obtain ⟨x, y, col, hy1, hyx, hcx, hcy, hcxy, hap⟩ :=
    Combinatorics.exists_mono_rat_inv_pow_and_arithProg k n c
  let z : Fin 2 → ℚ := ![x, y]
  have hx0 : z 0 ≠ 0 := ((zero_lt_one.trans hy1).trans hyx).ne'
  have hy0 : z 1 ≠ 0 := (zero_lt_one.trans hy1).ne'
  refine ⟨z, col, fun j ↦ by fin_cases j <;> assumption, fun f hf ↦ ?_⟩
  rcases mem_invPowArithProgRatFamily_iff.mp hf with rfl | rfl | rfl | ⟨j, hj1, hjk, rfl⟩
  · exact hcx
  · exact hcy
  · simpa only [z, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast] using hcxy
  · exact hap j hj1 hjk

/-- **Proposition 3.1**: for all `k n : ℕ`, both `powArithProgRatFamily k n` and
`invPowArithProgRatFamily k n` are Ramsey families on `ℚ`. -/
theorem isRatRamseyFamily_pow_and_invPowArithProgRatFamily (k n : ℕ) :
    IsRatRamseyFamily (powArithProgRatFamily k n) ∧
      IsRatRamseyFamily (invPowArithProgRatFamily k n) :=
  ⟨isRatRamseyFamily_powArithProgRatFamily k n,
    isRatRamseyFamily_invPowArithProgRatFamily k n⟩

/-! ### 3. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses on $\mathbb{Q}$ -/

/-- Non-vacuity witness for Theorem 1.2 on the surjective 2-coloring
`Combinatorics.floorParityColoring : ℚ → Fin 2`, with `a = 2` and non-constant polynomials
`t` and `t ^ 2` having zero constant term. -/
theorem witness_theorem_1_2_floorParityColoring :
    Function.Surjective Combinatorics.floorParityColoring ∧
      (∀ i : Fin 2, (![Polynomial.X, Polynomial.X ^ 2] i : Polynomial ℚ).eval 0 = 0) ∧
      (∃ (y : ℚ) (A : Set ℚ) (col : Fin 2), y ≠ 0 ∧ A.Infinite ∧ (∀ x ∈ A, x ≠ 0) ∧
        ∀ w ∈ A ∪ ((y ^ 2)⁻¹ • A) ∪
          (A + Set.range fun i : Fin 2 ↦ (![Polynomial.X, Polynomial.X ^ 2] i).eval y),
          Combinatorics.floorParityColoring w = col) ∧
      (∃ (u : ℚ) (B : Set ℚ) (col : Fin 2), u ≠ 0 ∧ B.Infinite ∧ (∀ v ∈ B, v ≠ 0) ∧
        ∀ w ∈ B ∪ (u ^ 2 • B) ∪
          (B + Set.range fun i : Fin 2 ↦ (![Polynomial.X, Polynomial.X ^ 2] i).eval u),
          Combinatorics.floorParityColoring w = col) := by
  have hp : ∀ i : Fin 2, (![Polynomial.X, Polynomial.X ^ 2] i : Polynomial ℚ).eval 0 = 0 := by
    intro i; fin_cases i <;> simp
  exact ⟨Combinatorics.surjective_floorParityColoring, hp,
    theorem_1_2 2 2 ![Polynomial.X, Polynomial.X ^ 2] hp Combinatorics.floorParityColoring⟩

/-- Non-vacuity witness for Proposition 3.1 evaluated on `Combinatorics.floorParityColoring` at
`k = 2, n = 2`. -/
theorem witness_prop_3_1_floorParityColoring :
    (∃ (z : Fin 2 → ℚ) (col : Fin 2), (∀ j : Fin 2, z j ≠ 0) ∧
      ∀ f ∈ powArithProgRatFamily 2 2, Combinatorics.floorParityColoring (f z) = col) ∧
    (∃ (z : Fin 2 → ℚ) (col : Fin 2), (∀ j : Fin 2, z j ≠ 0) ∧
      ∀ f ∈ invPowArithProgRatFamily 2 2, Combinatorics.floorParityColoring (f z) = col) :=
  ⟨(isRatRamseyFamily_powArithProgRatFamily 2 2).exists_mono Combinatorics.floorParityColoring,
    (isRatRamseyFamily_invPowArithProgRatFamily 2 2).exists_mono Combinatorics.floorParityColoring⟩

/-- Sharpness witness for the zero-constant-term hypothesis in Theorem 1.2: for the constant
polynomial `1 : Polynomial ℚ` (`(1 : Polynomial ℚ).eval 0 = 1 ≠ 0`), no `x, y : ℚ` make `x` and
`x + (1 : Polynomial ℚ).eval y` share the same color under `Combinatorics.floorParityColoring`. -/
theorem not_mono_floorParityColoring_const_one :
    (1 : Polynomial ℚ).eval 0 ≠ 0 ∧
      ∀ (x y : ℚ) (col : Fin 2),
        ¬ (Combinatorics.floorParityColoring x = col ∧
          Combinatorics.floorParityColoring (x + (1 : Polynomial ℚ).eval y) = col) := by
  refine ⟨by simp, fun x y col ⟨hx, hxy⟩ ↦ ?_⟩
  exact (Combinatorics.floorParityColoring_add_eval_one_ne x y).2 (hxy.trans hx.symm)

end Papers.arxiv_2212_09244
