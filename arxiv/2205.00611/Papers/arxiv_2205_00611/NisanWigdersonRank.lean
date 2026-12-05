module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", arXiv:2205.00611,
   https://arxiv.org/abs/2205.00611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Papers.arxiv_2205_00611.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange

/-!
# Full Relative Rank of Nisan–Wigderson Polynomials and Appendix A Word Polynomials

Proves Claim 2 (`clm:NW-full-rk`, `main.tex:213-219`) showing that the symmetric relative-rank
matrix of `NW_{n, d}` has full rank (and extends it uniformly to odd `d` with near-balanced words),
and formalizes Appendix A (`main.tex:428-456`) showing that balanced symmetric word polynomials
`P_w` have relative rank `1` yet factor into small depth-3 (`productDepth ≤ 2`) set-multilinear
formulas.

## Main results

* `Papers.arxiv_2205_00611.rank_relMatrix_nwPoly_of_card`: full-rank theorem for
  `relMatrix Prod.fst A B (nwPoly K emb)` whenever `A` and `B` partition `Fin d` with
  `A.card = (d + 1) / 2`.
* `Papers.arxiv_2205_00611.relRank_nwPoly_of_card`: `relRank = n ^ (-(d % 2) / 2)` for
  balanced / near-balanced partitions.
* `Papers.arxiv_2205_00611.claim_nw_full_rank`: Claim 2 (`clm:NW-full-rk`, `main.tex:213-219`).
* `Papers.arxiv_2205_00611.relRank_wordPolyAllSinks_balanced`: `relrk_w(P_w) = 1` for balanced
  words (Appendix A, `main.tex:448-449`).
* `Papers.arxiv_2205_00611.wordPolyAllSinks_eq_prod_sum_of_balanced`: exact `ΠΣΠ` factorization
  of `P_w` for symmetric balanced words (Appendix A, `main.tex:453`).
* `Papers.arxiv_2205_00611.exists_depthThree_formula_wordPolyAllSinks`: explicit polynomial-size
  product-depth-2 (depth-3) set-multilinear formula computing `P_w` (Appendix A, `main.tex:455`).
-/

public section

namespace Papers.arxiv_2205_00611

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

/-! ### Full Rank of Nisan–Wigderson Polynomials (Claim 2, `clm:NW-full-rk`) -/

section NwFullRank

/-- Helper: combining a row choice on `A` and column choice on `B` (for a partition `A ⊔ B = univ`)
yields the monomial of the combined evaluation function `y : Fin d → E`. -/
private theorem blockMonomial_add_eq_ofProd {E : Type*} {d : ℕ} {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (r : BlockChoice (Prod.fst : Fin d × E → Fin d) A)
    (c : BlockChoice (Prod.fst : Fin d × E → Fin d) B) :
    blockMonomial Prod.fst A r + blockMonomial Prod.fst B c =
      blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ fun j =>
        if hA : j ∈ A then (r ⟨j, hA⟩).1.2
        else (c ⟨j, (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA⟩).1.2) := by
  classical
  ext ⟨j, x⟩
  rw [Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply, blockMonomial_apply]
  simp only [Finset.mem_univ, dite_true, BlockChoice.ofProd]
  by_cases hA : j ∈ A
  · have hB : j ∉ B := Finset.disjoint_left.mp hAB hA
    rw [dite_eq_left hA, dite_eq_right hB, add_zero]
    have hr1 : (r ⟨j, hA⟩).1.1 = j := (r ⟨j, hA⟩).2
    have hpair : (r ⟨j, hA⟩ : Fin d × E) = (j, (r ⟨j, hA⟩).1.2) := Prod.ext hr1 rfl
    rw [dite_eq_left hA]
    conv_lhs => rw [hpair]
  · have hB : j ∈ B := (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA
    rw [dite_eq_right hA, dite_eq_left hB, zero_add]
    have hc1 : (c ⟨j, hB⟩).1.1 = j := (c ⟨j, hB⟩).2
    have hpair : (c ⟨j, hB⟩ : Fin d × E) = (j, (c ⟨j, hB⟩).1.2) := Prod.ext hc1 rfl
    rw [dite_eq_right hA]
    conv_lhs => rw [hpair]

variable {K E : Type*} [Field K] [Field E] [Fintype E]

/-- **Full rank of `NW_{n, d}` for balanced / near-balanced partitions**: if `A` and `B` partition
`Fin d` with `A.card = (d + 1) / 2` (so `B.card = d / 2`), then the relative-rank matrix
`relMatrix Prod.fst A B (nwPoly K emb)` has full column rank `|E| ^ (d / 2)`. -/
theorem rank_relMatrix_nwPoly_of_card {d : ℕ} (emb : Fin d ↪ E) {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ) (hAcard : A.card = (d + 1) / 2) :
    (relMatrix Prod.fst A B (nwPoly K emb)).rank = Fintype.card E ^ (d / 2) := by
  classical
  have hBcard : B.card = d / 2 := by
    have htot := Finset.card_union_of_disjoint hAB
    rw [hU, Finset.card_univ, Fintype.card_fin, hAcard] at htot
    omega
  have hcardB_choice :
      Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B) = Fintype.card E ^ (d / 2) := by
    rw [card_blockChoice, ← hBcard]
    have hfib : ∀ i : Fin d, Fintype.card {x : Fin d × E // x.1 = i} = Fintype.card E := fun i =>
      Fintype.card_congr
        { toFun := fun x => x.1.2
          invFun := fun e => ⟨(i, e), rfl⟩
          left_inv := fun ⟨⟨j, e⟩, hj⟩ => by subst hj; rfl
          right_inv := fun _ => rfl }
    simp [hfib]
  refine le_antisymm ((Matrix.rank_le_card_width _).trans hcardB_choice.le) ?_
  rw [← hcardB_choice]
  have hexS : ∃ S : Finset (Fin d), B ⊆ S ∧ S.card = (d + 1) / 2 := by
    by_cases he : d % 2 = 0
    · exact ⟨B, Finset.Subset.refl B, by omega⟩
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hAne
      have hj₀B : j₀ ∉ B := Finset.disjoint_left.mp hAB hj₀
      refine ⟨insert j₀ B, Finset.subset_insert j₀ B, ?_⟩
      rw [Finset.card_insert_of_notMem hj₀B, hBcard]
      omega
  obtain ⟨S, hBS, hScard⟩ := hexS
  have hemb_inj : ∀ T : Finset (Fin d), Set.InjOn emb (T : Set (Fin d)) :=
    fun _ _ _ _ _ h => emb.injective h
  let val : BlockChoice (Prod.fst : Fin d × E → Fin d) B → Fin d → E :=
    fun c j => if hj : j ∈ B then (c ⟨j, hj⟩).1.2 else 0
  let interpPoly : BlockChoice (Prod.fst : Fin d × E → Fin d) B → Polynomial E :=
    fun c => Lagrange.interpolate S emb (val c)
  let ρ : BlockChoice (Prod.fst : Fin d × E → Fin d) B →
      BlockChoice (Prod.fst : Fin d × E → Fin d) A :=
    fun c i => ⟨(i.1, (interpPoly c).eval (emb i.1)), rfl⟩
  have hsub : (relMatrix Prod.fst A B (nwPoly K emb)).submatrix ρ id = 1 := by
    ext c c'
    rw [Matrix.submatrix_apply, id, relMatrix_apply, blockMonomial_add_eq_ofProd hAB hU,
      Matrix.one_apply]
    by_cases hcc' : c = c'
    · subst hcc'
      rw [ite_eq_left rfl]
      refine coeff_nwPoly_blockMonomial_eq_one emb _ ⟨interpPoly c, ?_, fun j => ?_⟩
      · rw [← hScard]
        exact Lagrange.degree_interpolate_lt (val c) (hemb_inj S)
      · by_cases hA : j ∈ A
        · simp [hA, ρ]
        · have hB : j ∈ B := (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA
          simp only [dite_eq_right hA]
          rw [Lagrange.eval_interpolate_at_node (val c) (hemb_inj S) (hBS hB)]
          simp [val, hB]
    · rw [ite_eq_right hcc']
      refine coeff_nwPoly_blockMonomial_eq_zero emb _ ?_
      rintro ⟨f, hfdeg, hfeval⟩
      apply hcc'
      have hdeg_f : f.degree < A.card := by rwa [hAcard]
      have hdeg_fc : (interpPoly c).degree < A.card := by
        rw [hAcard, ← hScard]
        exact Lagrange.degree_interpolate_lt (val c) (hemb_inj S)
      have hagreeA : ∀ j ∈ A, f.eval (emb j) = (interpPoly c).eval (emb j) := fun j hj => by
        simpa [hj, ρ] using hfeval j
      have hfeq : f = interpPoly c :=
        Polynomial.eq_of_degrees_lt_of_eval_index_eq A (hemb_inj A) hdeg_f hdeg_fc hagreeA
      funext ⟨j, hjB⟩
      have hjA : j ∉ A := Finset.disjoint_right.mp hAB hjB
      have h1 : f.eval (emb j) = (c' ⟨j, hjB⟩).1.2 := by simpa [hjA] using hfeval j
      have h2 : (interpPoly c).eval (emb j) = (c ⟨j, hjB⟩).1.2 := by
        rw [Lagrange.eval_interpolate_at_node (val c) (hemb_inj S) (hBS hjB)]
        simp [val, hjB]
      apply Subtype.ext
      apply Prod.ext
      · exact (c ⟨j, hjB⟩).2.trans (c' ⟨j, hjB⟩).2.symm
      · rw [← h2, ← hfeq, h1]
  calc Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B)
      = (1 : Matrix (BlockChoice (Prod.fst : Fin d × E → Fin d) B) _ K).rank := by
          rw [Matrix.rank_one]
    _ = ((relMatrix Prod.fst A B (nwPoly K emb)).submatrix ρ id).rank := by rw [hsub]
    _ ≤ (relMatrix Prod.fst A B (nwPoly K emb)).rank := Matrix.rank_submatrix_le _ _ _

/-- **Relative rank of `NW_{n, d}` for balanced / near-balanced partitions**:
`relRank Prod.fst A B (nwPoly K emb) = |E| ^ (-(d % 2) / 2)`. For even `d` this is `1`, and for
all `d` it is at least `|E| ^ (-1 / 2)`. -/
theorem relRank_nwPoly_of_card {d : ℕ} (emb : Fin d ↪ E) {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ) (hAcard : A.card = (d + 1) / 2) :
    relRank Prod.fst A B (nwPoly K emb) =
      (Fintype.card E : ℝ) ^ (-((d % 2 : ℕ) : ℝ) / 2) := by
  have hBcard : B.card = d / 2 := by
    have htot := Finset.card_union_of_disjoint hAB
    rw [hU, Finset.card_univ, Fintype.card_fin, hAcard] at htot
    omega
  have hfib : ∀ i : Fin d, Fintype.card {x : Fin d × E // x.1 = i} = Fintype.card E := fun i =>
    Fintype.card_congr
      { toFun := fun x => x.1.2
        invFun := fun e => ⟨(i, e), rfl⟩
        left_inv := fun ⟨⟨j, e⟩, hj⟩ => by subst hj; rfl
        right_inv := fun _ => rfl }
  have hcardA : Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) A) =
      Fintype.card E ^ ((d + 1) / 2) := by
    rw [card_blockChoice, ← hAcard]
    simp [hfib]
  have hcardB : Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B) =
      Fintype.card E ^ (d / 2) := by
    rw [card_blockChoice, ← hBcard]
    simp [hfib]
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  rw [relRank, rank_relMatrix_nwPoly_of_card emb hAB hU hAcard, hcardA, hcardB,
    ← pow_add, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hEpos.le, ← Real.rpow_sub hEpos]
  congr 1
  have hdiv : (d + 1) / 2 = d / 2 + d % 2 := by omega
  rw [hdiv]
  push_cast
  ring

/-- **Claim 2 (`clm:NW-full-rk`, `main.tex:213-219`)**: for `n = 2 ^ k` (`k ≥ 1`), `d ≤ n`,
a finite field `E` of size `n`, and a balanced word `w ∈ {k, -k}^d` with `∑ i, w i = 0`, we have
`relrk_w(NW_{n, d}) = 1` and `rank(M_w(NW_{n, d})) = n ^ (d / 2)`. -/
theorem claim_nw_full_rank {k d : ℕ} (hk : 1 ≤ k) (hE : Fintype.card E = 2 ^ k)
    (emb : Fin d ↪ E) (w : Fin d → ℤ)
    (hw : ∀ i, w i = (k : ℤ) ∨ w i = -(k : ℤ)) (hsum : ∑ i, w i = 0) :
    relRank Prod.fst (wordPos w) (wordNeg w) (nwPoly K emb) = 1 ∧
      (relMatrix Prod.fst (wordPos w) (wordNeg w) (nwPoly K emb)).rank = (2 ^ k) ^ (d / 2) := by
  have hdisj : Disjoint (wordPos w) (wordNeg w) := by
    rw [← compl_wordPos]
    exact disjoint_compl_right
  have hunion : wordPos w ∪ wordNeg w = Finset.univ := by
    rw [← compl_wordPos]
    exact Finset.union_compl (wordPos w)
  have hsum_eq : ∑ i : Fin d, w i =
      (k : ℤ) * ((wordPos w).card : ℤ) - (k : ℤ) * ((wordNeg w).card : ℤ) := by
    have hP : ∑ i ∈ wordPos w, w i = (k : ℤ) * ((wordPos w).card : ℤ) := by
      have hval : ∀ i ∈ wordPos w, w i = (k : ℤ) := fun i hi => by
        have h0 : 0 ≤ w i := mem_wordBlocks.mp hi
        rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hN : ∑ i ∈ wordNeg w, w i = -((k : ℤ) * ((wordNeg w).card : ℤ)) := by
      have hval : ∀ i ∈ wordNeg w, w i = -(k : ℤ) := fun i hi => by
        have h0 : w i < 0 := mem_wordBlocks.mp hi
        rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← hunion, Finset.sum_union hdisj, hP, hN, sub_eq_add_neg]
  have hcard_eq : (wordPos w).card = (wordNeg w).card := by
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hdiff : (k : ℤ) * (((wordPos w).card : ℤ) - ((wordNeg w).card : ℤ)) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hk0
    omega
  have htot : (wordPos w).card + (wordNeg w).card = d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hAcard : (wordPos w).card = (d + 1) / 2 := by omega
  have hmod : d % 2 = 0 := by omega
  constructor
  · rw [relRank_nwPoly_of_card emb hdisj hunion hAcard, hmod]
    simp
  · rw [rank_relMatrix_nwPoly_of_card emb hdisj hunion hAcard, hE]

/-- Relative rank of `nwPolyFin K hk hd` on any balanced/near-balanced sign vector `σ` with
`|{i | σ i = true}| = (d + 1) / 2` is at least `2 ^ (-(k : ℝ) / 2)`. -/
theorem relRank_nwPolyFin_ge_of_balanced {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k)
    (σ : Fin d → Bool)
    (hbal : (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2) :
    (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
      relRank Prod.fst (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
        (nwPolyFin K hk hd) := by
  let _ := galoisField2Fintype k
  have hdisj : Disjoint (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) := by
    rw [← compl_wordPos]
    exact disjoint_compl_right
  have hunion : wordPos (wordOfSign k σ) ∪ wordNeg (wordOfSign k σ) = Finset.univ := by
    rw [← compl_wordPos]
    exact Finset.union_compl _
  have hAcard : (wordPos (wordOfSign k σ)).card = (d + 1) / 2 := by
    rw [wordPos_wordOfSign hk σ]
    exact hbal
  rw [relRank_nwPolyFin_eq,
    relRank_nwPoly_of_card (galoisField2Emb hk hd) hdisj hunion hAcard,
    card_galoisField2 hk, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hmod : ((d % 2 : ℕ) : ℝ) ≤ 1 := by
    have : d % 2 ≤ 1 := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

end NwFullRank

/-! ### Appendix A: Word Polynomials under Symmetric Balanced Words (`main.tex:428-456`) -/

section AppendixWordPoly

variable {K : Type*}

/-- **Appendix A full rank (`main.tex:448-449`)**: for any balanced word `w` (`∑ i, w i = 0`),
LST's word polynomial `P_w` (`wordPolyAllSinks K w`) equals `wordPoly K w 0` and has relative rank
`1`. -/
theorem relRank_wordPolyAllSinks_balanced [Field K] {d : ℕ} (w : Fin d → ℤ)
    (hsum : ∑ i, w i = 0) :
    wordPolyAllSinks K w = wordPoly K w 0 ∧
      relRank Sigma.fst (wordPos w) (wordNeg w) (wordPolyAllSinks K w) = 1 := by
  have h0 : wordPolyAllSinks K w = wordPoly K w 0 := by
    rw [← sum_wordPoly (K := K) (w := w), hsum]
    simp
  refine ⟨h0, ?_⟩
  rw [h0, relRank_wordPoly (hτ := by rw [hsum]; simp), hsum]
  simp

/-- Uniqueness of base-`B` (`B ≥ 1`) positional expansion for length-`m` digit vectors. -/
private theorem sum_pow_mul_inj {B : ℕ} (hB : 0 < B) :
    ∀ {m : ℕ} {a b : Fin m → ℕ},
      (∀ r, a r < B) → (∀ r, b r < B) →
      (∑ r : Fin m, B ^ (r : ℕ) * a r = ∑ r : Fin m, B ^ (r : ℕ) * b r) → a = b := by
  intro m
  induction m with
  | zero => intro a b _ _ _; exact Subsingleton.elim a b
  | succ m ih =>
    intro a b ha hb hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum] at hsum
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % B) hsum
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0),
        Nat.mod_eq_of_lt (hb 0)] at hmod
      exact hmod
    have hdiv := congrArg (· / B) hsum
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (ha 0),
      Nat.div_eq_of_lt (hb 0), zero_add] at hdiv
    have htail := ih (fun r => ha r.succ) (fun r => hb r.succ) hdiv
    funext r
    cases r using Fin.cases with
    | zero => exact h0
    | succ r => exact congrFun htail r

/-- Helper: `wordStringLen` for a uniform-magnitude word `|w i| = k`. -/
private theorem wordStringLen_of_natAbs_eq {d k : ℕ} {w : Fin d → ℤ}
    (habs : ∀ i, (w i).natAbs = k) (p : ℤ → Prop) [DecidablePred p] (r : ℕ) (hr : r ≤ d) :
    wordStringLen p (wordSeq w) r =
      k * ((Finset.univ.filter fun j : Fin d => (j : ℕ) < r ∧ p (w j)).card) := by
  classical
  induction r with
  | zero => simp [wordStringLen]
  | succ r ih =>
    have hrd : r < d := by omega
    rw [wordStringLen, Finset.sum_range_succ, ← wordStringLen, ih (by omega)]
    have hfilt : (Finset.univ.filter fun j : Fin d => (j : ℕ) < r + 1 ∧ p (w j)) =
        if p (w ⟨r, hrd⟩) then
          insert ⟨r, hrd⟩ (Finset.univ.filter fun j : Fin d => (j : ℕ) < r ∧ p (w j))
        else Finset.univ.filter fun j : Fin d => (j : ℕ) < r ∧ p (w j) := by
      ext j
      by_cases hp : p (w ⟨r, hrd⟩)
      · simp only [hp, ite_true, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | heq
          · exact Or.inr ⟨hlt, h2⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self r, hp⟩
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · simp only [hp, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | heq
          · exact ⟨hlt, h2⟩
          · have hjeq : j = ⟨r, hrd⟩ := Fin.ext heq
            exact absurd (hjeq ▸ h2) hp
        · intro ⟨h1, h2⟩
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    have hseq : wordSeq w r = w ⟨r, hrd⟩ := wordSeq_val w ⟨r, hrd⟩
    rw [hfilt, hseq, habs ⟨r, hrd⟩]
    split_ifs with hp
    · have hnot : (⟨r, hrd⟩ : Fin d) ∉
          Finset.univ.filter fun j : Fin d => (j : ℕ) < r ∧ p (w j) := by simp
      rw [Finset.card_insert_of_notMem hnot]
      ring
    · simp

/-- Helper: `wordStringVal` for a uniform-magnitude word `|w i| = k` expressed via the order
isomorphism `orderIsoOfFin` on the matching block subset. -/
private theorem wordStringVal_of_natAbs_eq {d k m : ℕ} {w : Fin d → ℤ}
    (habs : ∀ i, (w i).natAbs = k) (p : ℤ → Prop) [DecidablePred p]
    (hcard : (wordBlocks w p).card = m) (x : WordChoice w) :
    wordStringVal p (wordSeq w) x.digits d =
      ∑ r : Fin m, (2 ^ k) ^ (r : ℕ) * (x ((wordBlocks w p).orderIsoOfFin hcard r).1 : ℕ) := by
  classical
  let e : Fin m ≃o wordBlocks w p := (wordBlocks w p).orderIsoOfFin hcard
  rw [wordStringVal, ← Fin.sum_univ_eq_sum_range]
  have hfilt : ∑ j : Fin d,
      (if p (wordSeq w j) then 2 ^ wordStringLen p (wordSeq w) j * x.digits j else 0) =
      ∑ j ∈ wordBlocks w p, 2 ^ wordStringLen p (wordSeq w) j * (x j : ℕ) := by
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun j : Fin d => p (wordSeq w j)) = wordBlocks w p := by
      ext j
      simp [wordSeq_val]
    rw [hset]
    refine Finset.sum_congr rfl fun j _ => by simp [WordChoice.digits_val]
  rw [hfilt, ← Finset.sum_coe_sort (wordBlocks w p)
    (fun j => 2 ^ wordStringLen p (wordSeq w) j * (x j : ℕ))]
  refine (Fintype.sum_equiv e _ _ fun r => ?_).symm
  change (2 ^ k) ^ (r : ℕ) * (x (e r).1 : ℕ) =
    2 ^ wordStringLen p (wordSeq w) (e r).1.1 * (x (e r).1 : ℕ)
  rw [wordStringLen_of_natAbs_eq habs p (e r).1.1 (e r).1.2.le, pow_mul]
  congr 2
  -- The number of elements of `wordBlocks w p` strictly less than `e r` is `r`.
  have hcnt : (Finset.univ.filter fun j : Fin d => (j : ℕ) < (e r).1.1 ∧ p (w j)).card = r := by
    have hbij : (Finset.univ.filter fun j : Fin d => (j : ℕ) < (e r).1.1 ∧ p (w j)).card =
        (Finset.univ.filter fun t : Fin m => t < r).card := by
      refine Finset.card_bij
        (fun j hj => e.symm ⟨j, mem_wordBlocks.mpr (Finset.mem_filter.mp hj).2.2⟩)
        ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2.1
      · intro j₁ _ j₂ _ heq
        exact congrArg Subtype.val (e.symm.injective heq)
      · intro t ht
        have htr : t < r := (Finset.mem_filter.mp ht).2
        refine ⟨(e t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, mem_wordBlocks.mp (e t).2⟩,
          ?_⟩
        · exact e.strictMono htr
        · simp
    rw [hbij]
    have hfin : (Finset.univ.filter fun t : Fin m => t < r) =
        (Finset.range r.1).attach.map
          ⟨fun a => ⟨a.1, lt_trans (Finset.mem_range.mp a.2) r.2⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro htr
        exact ⟨t.1, htr, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [hcnt]

/-- Upper bound on a base-`B` positional sum of `n` digits strictly below `B`. -/
private theorem sum_base_pow_mul_lt {B : ℕ} :
    ∀ {n : ℕ} (f : Fin n → ℕ), (∀ r, f r < B) →
      ∑ r : Fin n, B ^ (r : ℕ) * f r < B ^ n := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ]
    simp only [Fin.val_castSucc]
    have hrec := ih (fun r => f r.castSucc) (fun r => hf r.castSucc)
    have hlast : f (Fin.last n) + 1 ≤ B := hf (Fin.last n)
    calc (∑ r : Fin n, B ^ (r : ℕ) * f r.castSucc) + B ^ n * f (Fin.last n)
        < B ^ n + B ^ n * f (Fin.last n) := Nat.add_lt_add_right hrec _
      _ = B ^ n * (f (Fin.last n) + 1) := by ring
      _ ≤ B ^ n * B := Nat.mul_le_mul_left _ hlast

/-- **Appendix A exact `ΠΣΠ` factorization (`main.tex:453`)**: for `k ≥ 1` and a balanced
symmetric word `w : Fin d → ℤ` with `w_i ∈ {k, -k}` and `∑ i, w i = 0`, letting `m = |P_w| = |N_w|`
and pairing the `r`-th positive block `ePos r` with the `r`-th negative block `eNeg r`, we have
`P_w = ∏_{r < m} ∑_{β < 2^k} X_{(ePos r, β)} * X_{(eNeg r, β)}`. -/
theorem wordPolyAllSinks_eq_prod_sum_of_balanced [CommSemiring K] {d k : ℕ} (hk : 1 ≤ k)
    (w : Fin d → ℤ) (hw : ∀ i, w i = (k : ℤ) ∨ w i = -(k : ℤ)) (hsum : ∑ i, w i = 0) :
    let m := (wordPos w).card
    have hNcard : (wordNeg w).card = m := by
      have hdisj : Disjoint (wordPos w) (wordNeg w) := by
        rw [← compl_wordPos]; exact disjoint_compl_right
      have hunion : wordPos w ∪ wordNeg w = Finset.univ := by
        rw [← compl_wordPos]; exact Finset.union_compl _
      have hP : ∑ i ∈ wordPos w, w i = (k : ℤ) * ((wordPos w).card : ℤ) := by
        have hv : ∀ i ∈ wordPos w, w i = (k : ℤ) := fun i hi => by
          have := mem_wordBlocks.mp hi; rcases hw i with h | h <;> omega
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hN : ∑ i ∈ wordNeg w, w i = -((k : ℤ) * ((wordNeg w).card : ℤ)) := by
        have hv : ∀ i ∈ wordNeg w, w i = -(k : ℤ) := fun i hi => by
          have := mem_wordBlocks.mp hi; rcases hw i with h | h <;> omega
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]; ring
      have htot : (k : ℤ) * (((wordPos w).card : ℤ) - ((wordNeg w).card : ℤ)) = 0 := by
        have := (Finset.sum_union hdisj).symm.trans (hunion.symm ▸ hsum)
        linarith
      have h0 := (mul_eq_zero.mp htot).resolve_left (by omega : (k : ℤ) ≠ 0)
      omega
    let ePos := (wordPos w).orderIsoOfFin (rfl : (wordPos w).card = m)
    let eNeg := (wordNeg w).orderIsoOfFin hNcard
    wordPolyAllSinks K w =
      ∏ r : Fin m, ∑ β : Fin (2 ^ k),
        (MvPolynomial.X ⟨(ePos r).1, Fin.cast (by
          rcases hw (ePos r).1 with h | h <;> simp [h]) β⟩ : MvPolynomial (WordVar w) K) *
        MvPolynomial.X ⟨(eNeg r).1, Fin.cast (by
          rcases hw (eNeg r).1 with h | h <;> simp [h]) β⟩ := by
  classical
  intro m hNcard ePos eNeg
  have habs : ∀ i : Fin d, (w i).natAbs = k := fun i => by
    rcases hw i with h | h <;> simp [h]
  have hdisj : Disjoint (wordPos w) (wordNeg w) := by
    rw [← compl_wordPos]; exact disjoint_compl_right
  have hunion : wordPos w ∪ wordNeg w = Finset.univ := by
    rw [← compl_wordPos]; exact Finset.union_compl _
  have hlenP : wordStringLen (0 ≤ ·) (wordSeq w) d = k * m := by
    rw [wordStringLen_of_natAbs_eq habs _ d le_rfl]
    congr 1
    have : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d ∧ 0 ≤ w j) = wordPos w := by
      ext j; simp
    rw [this]
  have hlenN : wordStringLen (· < 0) (wordSeq w) d = k * m := by
    rw [wordStringLen_of_natAbs_eq habs _ d le_rfl, ← hNcard]
    congr 1
    have : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d ∧ w j < 0) = wordNeg w := by
      ext j; simp
    rw [this]
  -- Characterize `(wordRest w x).isSome` as pointwise equality on matched positive/negative blocks.
  have hrest_iff : ∀ x : WordChoice w,
      (wordRest w x).isSome ↔
        ∀ r : Fin m, (x (ePos r).1 : ℕ) = (x (eNeg r).1 : ℕ) := fun x => by
    have hvalP := wordStringVal_of_natAbs_eq habs (0 ≤ ·) (rfl : (wordPos w).card = m) x
    have hvalN := wordStringVal_of_natAbs_eq habs (· < 0) hNcard x
    have hP_lt : wordStringVal (0 ≤ ·) (wordSeq w) x.digits d < 2 ^ (k * m) := by
      rw [hvalP, pow_mul]
      exact sum_base_pow_mul_lt (B := 2 ^ k) _ fun r => by
        rw [← habs (ePos r).1]; exact (x _).2
    rw [wordRest, wordRestAt, hlenP, hlenN, prefixRest, ite_eq_left le_rfl, Nat.mod_eq_of_lt hP_lt]
    constructor
    · intro hsome
      have heqVal : wordStringVal (0 ≤ ·) (wordSeq w) x.digits d =
          wordStringVal (· < 0) (wordSeq w) x.digits d := by
        by_contra hne
        simp [hne] at hsome
      rw [hvalP, hvalN] at heqVal
      have hfun := sum_pow_mul_inj (Nat.two_pow_pos k)
        (fun r => by rw [← habs (ePos r).1]; exact (x _).2)
        (fun r => by rw [← habs (eNeg r).1]; exact (x _).2) heqVal
      exact fun r => congrFun hfun r
    · intro hdigits
      have heqVal : wordStringVal (0 ≤ ·) (wordSeq w) x.digits d =
          wordStringVal (· < 0) (wordSeq w) x.digits d := by
        rw [hvalP, hvalN]
        exact Finset.sum_congr rfl fun r _ => by rw [hdigits r]
      simp [heqVal]
  -- Expand the RHS via `Fintype.prod_sum` and match bijectively with matching `WordChoice w`.
  rw [Fintype.prod_sum, wordPolyAllSinks, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun x hx => fun r : Fin m => Fin.cast (congrArg (2 ^ ·) (habs (ePos r).1)) (x (ePos r).1))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (hrest_iff x₁).mp (Finset.mem_filter.mp hx₁).2
    have h2 := (hrest_iff x₂).mp (Finset.mem_filter.mp hx₂).2
    funext i
    by_cases hiP : i ∈ wordPos w
    · set r := ePos.symm ⟨i, hiP⟩
      have hval := congrArg Fin.val (congrFun heq r)
      simp only [Fin.val_cast] at hval
      have hr : (ePos r).1 = i := congrArg Subtype.val (ePos.apply_symm_apply ⟨i, hiP⟩)
      have harg : ∀ (x : WordChoice w) {a b : Fin d}, a = b → (x a : ℕ) = (x b : ℕ) := by
        rintro x _ _ rfl
        rfl
      exact Fin.ext ((harg x₁ hr).symm.trans (hval.trans (harg x₂ hr)))
    · have hiN : i ∈ wordNeg w :=
        (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hiP
      set r := eNeg.symm ⟨i, hiN⟩
      have hval := congrArg Fin.val (congrFun heq r)
      simp only [Fin.val_cast] at hval
      have hr1 := h1 r
      have hr2 := h2 r
      have hr : (eNeg r).1 = i := congrArg Subtype.val (eNeg.apply_symm_apply ⟨i, hiN⟩)
      rw [hr] at hr1 hr2
      exact Fin.ext (by omega)
  · intro f _
    let x : WordChoice w := fun i =>
      if h : i ∈ wordPos w then
        Fin.cast (congrArg (2 ^ ·) (habs i)).symm (f (ePos.symm ⟨i, h⟩))
      else
        let hN : i ∈ wordNeg w :=
          (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left h
        Fin.cast (congrArg (2 ^ ·) (habs i)).symm (f (eNeg.symm ⟨i, hN⟩))
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrest_iff x).mpr fun r => ?_⟩, ?_⟩
    · have hP : (ePos r).1 ∈ wordPos w := (ePos r).2
      have hN : (eNeg r).1 ∉ wordPos w := Finset.disjoint_right.mp hdisj (eNeg r).2
      dsimp only [x]
      rw [dite_eq_left hP, dite_eq_right hN]
      simp
    · funext r
      have hP : (ePos r).1 ∈ wordPos w := (ePos r).2
      ext
      dsimp only [x]
      rw [dite_eq_left hP]
      simp
  · intro x hx
    have hmatch := (hrest_iff x).mp (Finset.mem_filter.mp hx).2
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_coe_sort (wordPos w) (fun i => (MvPolynomial.X ⟨i, x i⟩ :
        MvPolynomial (WordVar w) K))]
      exact (Fintype.prod_equiv ePos _ _ fun _ => by congr 1).symm
    · rw [← Finset.prod_coe_sort (wordNeg w) (fun i => (MvPolynomial.X ⟨i, x i⟩ :
        MvPolynomial (WordVar w) K))]
      exact (Fintype.prod_equiv eNeg _ _ fun r => by
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext
        simpa using hmatch r).symm

/-- **Appendix A depth-3 set-multilinear formula for `P_w` (`main.tex:455`)**: for `k ≥ 1` and a
balanced symmetric word `w ∈ {k, -k}^d` with `∑ i, w i = 0`, `wordPolyAllSinks K w` is computed by
a syntactically set-multilinear `SPFormula` of product-depth at most `2` (depth-3 `ΠΣΠ`) and size
`≤ 1 + (d / 2) * (1 + 3 * 2 ^ k)`. -/
theorem exists_depthThree_formula_wordPolyAllSinks [CommSemiring K] {d k : ℕ} (hk : 1 ≤ k)
    (w : Fin d → ℤ) (hw : ∀ i, w i = (k : ℤ) ∨ w i = -(k : ℤ)) (hsum : ∑ i, w i = 0) :
    ∃ (e : Fin (Fintype.card (WordVar w)) ≃ WordVar w)
      (F : SPFormula K (Fintype.card (WordVar w))),
      F.IsSetMultilinear (fun v => (e v).1) Finset.univ ∧
      F.productDepth ≤ 2 ∧
      F.nodeCount ≤ 1 + (d / 2) * (1 + 3 * 2 ^ k) ∧
      MvPolynomial.rename e F.polynomial = wordPolyAllSinks K w := by
  classical
  have habs : ∀ i : Fin d, (w i).natAbs = k := fun i => by
    rcases hw i with h | h <;> simp [h]
  have hdisj : Disjoint (wordPos w) (wordNeg w) := by
    rw [← compl_wordPos]; exact disjoint_compl_right
  have hunion : wordPos w ∪ wordNeg w = Finset.univ := by
    rw [← compl_wordPos]; exact Finset.union_compl _
  set m := (wordPos w).card
  have hNcard : (wordNeg w).card = m := by
    have hP : ∑ i ∈ wordPos w, w i = (k : ℤ) * ((wordPos w).card : ℤ) := by
      have hv : ∀ i ∈ wordPos w, w i = (k : ℤ) := fun i hi => by
        have := mem_wordBlocks.mp hi; rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hN : ∑ i ∈ wordNeg w, w i = -((k : ℤ) * ((wordNeg w).card : ℤ)) := by
      have hv : ∀ i ∈ wordNeg w, w i = -(k : ℤ) := fun i hi => by
        have := mem_wordBlocks.mp hi; rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]; ring
    have htot : (k : ℤ) * (((wordPos w).card : ℤ) - ((wordNeg w).card : ℤ)) = 0 := by
      have := (Finset.sum_union hdisj).symm.trans (hunion.symm ▸ hsum)
      linarith
    have h0 := (mul_eq_zero.mp htot).resolve_left (by omega : (k : ℤ) ≠ 0)
    omega
  have hm_eq : m = d / 2 := by
    have htot : (wordPos w).card + (wordNeg w).card = d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let ePos := (wordPos w).orderIsoOfFin (rfl : (wordPos w).card = m)
  let eNeg := (wordNeg w).orderIsoOfFin hNcard
  let e : Fin (Fintype.card (WordVar w)) ≃ WordVar w := (Fintype.equivFin (WordVar w)).symm
  let F : SPFormula K (Fintype.card (WordVar w)) :=
    SPFormula.mul fun r : Fin m =>
      SPFormula.add (fun _ => (1 : K)) fun β : Fin (2 ^ k) =>
        SPFormula.mul fun b : Fin 2 =>
          if b = 0 then
            .input (e.symm ⟨(ePos r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩)
          else
            .input (e.symm ⟨(eNeg r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩)
  refine ⟨e, F, ?_, ?_, ?_, ?_⟩
  · -- Syntactic set-multilinearity on `Finset.univ`.
    have hUeq : (Finset.univ : Finset (Fin d)) =
        Finset.univ.biUnion fun r : Fin m => ({(ePos r).1, (eNeg r).1} : Finset (Fin d)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        true_and, true_iff]
      by_cases hiP : i ∈ wordPos w
      · exact ⟨ePos.symm ⟨i, hiP⟩, Or.inl (by simp)⟩
      · have hiN : i ∈ wordNeg w :=
          (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hiP
        exact ⟨eNeg.symm ⟨i, hiN⟩, Or.inr (by simp)⟩
    rw [hUeq]
    refine SPFormula.IsSetMultilinear.mul _ (fun r => {(ePos r).1, (eNeg r).1}) ?_ fun r => ?_
    · intro r₁ r₂ hne
      change Disjoint {(ePos r₁).1, (eNeg r₁).1} {(ePos r₂).1, (eNeg r₂).1}
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hPN : ∀ a b : Fin m, (ePos a).1 ≠ (eNeg b).1 := fun a b h =>
        Finset.disjoint_left.mp hdisj (ePos a).2 (h ▸ (eNeg b).2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
      rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h
      · exact hne (ePos.injective (Subtype.ext h))
      · exact hPN r₁ r₂ h
      · exact hPN r₂ r₁ h.symm
      · exact hne (eNeg.injective (Subtype.ext h))
    · refine SPFormula.IsSetMultilinear.add _ _ _ fun β => ?_
      have hpair : ({(ePos r).1, (eNeg r).1} : Finset (Fin d)) =
          Finset.univ.biUnion fun b : Fin 2 =>
            if b = 0 then {(ePos r).1} else {(eNeg r).1} := by
        ext i
        simp [Fin.exists_fin_two]
      rw [hpair]
      refine SPFormula.IsSetMultilinear.mul _
        (fun b : Fin 2 => if b = 0 then {(ePos r).1} else {(eNeg r).1}) ?_ fun b => ?_
      · intro b₁ b₂ hne
        have hPN : (ePos r).1 ≠ (eNeg r).1 := fun h =>
          Finset.disjoint_left.mp hdisj (ePos r).2 (h ▸ (eNeg r).2)
        fin_cases b₁ <;> fin_cases b₂
        · exact absurd rfl hne
        · change Disjoint _ _; simpa using hPN
        · change Disjoint _ _; simpa using hPN.symm
        · exact absurd rfl hne
      · fin_cases b
        · simpa using SPFormula.isSetMultilinear_input_iff (blk := fun v => (e v).1)
            (K := K) |>.mpr (by simp)
        · simpa using SPFormula.isSetMultilinear_input_iff (blk := fun v => (e v).1)
            (K := K) |>.mpr (by simp)
  · -- Product-depth ≤ 2.
    simp only [F, SPFormula.productDepth_mul, SPFormula.productDepth_add]
    have hinner : ∀ (r : Fin m) (β : Fin (2 ^ k)),
        (Finset.univ.sup fun b : Fin 2 =>
          SPFormula.productDepth
            (if b = 0 then
              (.input (e.symm ⟨(ePos r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩) :
                SPFormula K (Fintype.card (WordVar w)))
             else
              .input (e.symm ⟨(eNeg r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩))) =
          0 := by
      intro r β
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun b _ => by fin_cases b <;> simp)
    simp only [hinner, zero_add]
    have hmid : (Finset.univ.sup fun r : Fin m =>
        Finset.univ.sup fun _ : Fin (2 ^ k) => (1 : ℕ)) ≤ 1 :=
      Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => le_rfl
    omega
  · -- Node count `≤ 1 + (d / 2) * (1 + 3 * 2 ^ k)`.
    simp only [F, Formula.nodeCount_gate]
    have hinner : ∀ (r : Fin m) (β : Fin (2 ^ k)),
        (∑ b : Fin 2,
          (if b = 0 then
            (.input (e.symm ⟨(ePos r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩) :
              SPFormula K (Fintype.card (WordVar w)))
           else
            .input (e.symm ⟨(eNeg r).1, Fin.cast (congrArg (2 ^ ·) (habs _)).symm β⟩)).nodeCount)
          + 1 = 3 := by
      intro r β
      rw [Fin.sum_univ_two]
      simp
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm_eq,
      SigmaPiOp.arity]
    exact le_of_eq (by ring)
  · -- Computes `wordPolyAllSinks K w`.
    rw [wordPolyAllSinks_eq_prod_sum_of_balanced hk w hw hsum]
    simp only [F, SPFormula.polynomial_mul, SPFormula.polynomial_add, map_prod, map_sum,
      map_one, one_mul]
    refine Finset.prod_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Fin.prod_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_true, ite_eq_right h10, SPFormula.polynomial_input, MvPolynomial.rename_X,
      Equiv.apply_symm_apply]
    rfl

end AppendixWordPoly

end Papers.arxiv_2205_00611
