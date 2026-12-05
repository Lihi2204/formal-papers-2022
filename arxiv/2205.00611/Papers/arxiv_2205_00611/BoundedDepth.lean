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

public import Papers.arxiv_2205_00611.NisanWigdersonRank
public import Papers.arxiv_2205_00611.ProbBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounded-Depth Set-Multilinear Formula Lower Bounds (Lemma 5 and Theorem 4)

Formalizes Lemma 5 (`lem:rk-bd-depth`, `main.tex:234-311`), Theorem 4 (`thm:main-bd-depth`,
`main.tex:225-230`), and Remark 1 (`rem:true-bd`, `main.tex:120-122`) of Kush and Saraf
(`arXiv:2205.00611`), for both syntactically and semantically set-multilinear formulas over any
field `K`.

## Main results

* `Papers.arxiv_2205_00611.lemma_rk_bd_depth`: high-probability upper bound on the symmetric
  relative rank of a product-depth-`Δ` set-multilinear formula (`lem:rk-bd-depth`).
* `Papers.arxiv_2205_00611.thm_main_bd_depth_explicit`: explicit non-asymptotic size lower bound
  `d ^ (d ^ (1 / Δ) / (24 * Δ))` for product-depth-`Δ` set-multilinear formulas computing
  `NW_{2^k, d}` whenever `512 ≤ d ^ (1 / Δ)` and `48 * Δ ≤ d ^ (1 / Δ)`.
* `Papers.arxiv_2205_00611.thm_main_bd_depth`: Theorem 4 (`thm:main-bd-depth`) for all
  sufficiently large `d ≤ 2 ^ k` and `1 ≤ Δ ≤ log d / log log d`, for both syntactic and semantic
  set-multilinear formulas.
-/

public section

namespace Papers.arxiv_2205_00611

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

/-! ### Lemma 5 (`lem:rk-bd-depth`, `main.tex:234-311`) -/

section BoundedDepthRank

variable {K : Type*} [Field K] {N d : ℕ}

/-- Base case `Δ = 1` of Lemma 5: every product-depth-`≤ 1` syntactically set-multilinear formula
on `S` satisfies `relrk_{w|_S}(F) ≤ nodeCount F * 2 ^ (-(k * |S| / 20))` deterministically for
every sign vector `σ : Fin d → Bool`. -/
private theorem relRank_bd_depth_one {k : ℕ} {blk : Fin N → Fin d}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ k)
    (σ : Fin d → Bool) {F : SPFormula K N} {S : Finset (Fin d)}
    (hF : F.IsSetMultilinear blk S) (hFΔ : F.productDepth ≤ 1) :
    relRank blk (wordPos (wordOfSign k σ) ∩ S) (wordNeg (wordOfSign k σ) ∩ S) F.polynomial ≤
      F.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) / 20)) := by
  have hblk_w : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (wordOfSign k σ i).natAbs := by
    intro i
    rw [natAbs_wordOfSign]
    exact hblk i
  have hsmall : ∀ U : Finset (Fin d), U.card ≤ 1 → ∀ f : MvPolynomial (Fin N) K,
      relRank blk (wordPos (wordOfSign k σ) ∩ U) (wordNeg (wordOfSign k σ) ∩ U) f ≤
        (2 : ℝ) ^ (-((k : ℝ) * (U.card : ℝ) / 20)) := by
    intro U hU f
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simpa using relRank_le_one blk _ _ f
    · have hU1 : U.card = 1 := le_antisymm hU hne.card_pos
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hU1
      refine (relRank_le_two_rpow_abs_sum (wordOfSign k σ) hblk_w {i₀} f).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
      have habs : |(wordOfSign k σ i₀ : ℝ)| = (k : ℝ) := abs_wordOfSign_eq k σ i₀
      rw [habs]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  refine SPFormula.relRank_polynomial_le_nodeCount_mul
    (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) 1
    (fun U => (2 : ℝ) ^ (-((k : ℝ) * (U.card : ℝ) / 20))) (fun _ => by positivity)
    hsmall ?_ hF hFΔ
  intro m G T hT hG hGΔ
  rw [SPFormula.polynomial_mul]
  refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
    (fun j _ => (hG j).isSetMultilinear_polynomial) ((k : ℝ) / 20) fun j _ => ?_).trans ?_
  · rcases (hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hGΔ j)) with h | h
    · exact (hsmall (T j) h _).trans_eq (by ring_nf)
    · rw [h, relRank_zero]
      positivity
  · have hnode : (1 : ℝ) ≤ (SPFormula.mul G).nodeCount := by
      exact_mod_cast Formula.nodeCount_pos (SPFormula.mul G)
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (by positivity) hnode)
    congr 1
    ring

/-- Helper: monotonicity of `x ↦ x ^ (-(x ^ (1 / Δ) / (12 * Δ)))` on `[1, ∞)` for `Δ ≥ 1`. -/
private theorem rpow_neg_rpow_div_antitone {Δ : ℕ} (hΔ : 1 ≤ Δ) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    y ^ (-(y ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) ≤
      x ^ (-(x ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  rw [Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hx0]
  refine Real.exp_le_exp.mpr ?_
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hpow_le : x ^ (1 / (Δ : ℝ)) ≤ y ^ (1 / (Δ : ℝ)) :=
    Real.rpow_le_rpow hx0.le hxy (by positivity)
  have hdiv_le : x ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)) ≤ y ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)) :=
    div_le_div_of_nonneg_right hpow_le (by positivity)
  have hdiv_nn : 0 ≤ x ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)) := by positivity
  nlinarith

/-- Core failure-probability bound for Lemma 5 on an arbitrary block subset `S : Finset (Fin d)`,
under the induction-invariant threshold `512 ≤ |S| ^ (1 / Δ)`. -/
theorem probUniform_relRank_bd_depth_bad_le {k Δ : ℕ} (hΔ : 1 ≤ Δ) {blk : Fin N → Fin d}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ k)
    {F : SPFormula K N} {S : Finset (Fin d)}
    (hF : F.IsSetMultilinear blk S) (hFΔ : F.productDepth ≤ Δ)
    (hS : (512 : ℝ) ≤ (S.card : ℝ) ^ (1 / (Δ : ℝ))) :
    probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S) (wordNeg (wordOfSign k σ) ∩ S) F.polynomial ≤
          F.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ (1 / (Δ : ℝ)) / 20)))) ≤
      F.nodeCount * (S.card : ℝ) ^ (-((S.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) := by
  induction Δ, hΔ using Nat.le_induction generalizing F S with
  | base =>
    have hempty : ∀ σ : Fin d → Bool,
        ¬ ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S) (wordNeg (wordOfSign k σ) ∩ S)
            F.polynomial ≤
          F.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20))) := by
      intro σ hnot
      apply hnot
      have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
      exact relRank_bd_depth_one hblk σ hF hFΔ
    have hzero : probUniform (fun σ : Fin d → Bool =>
        ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S) (wordNeg (wordOfSign k σ) ∩ S) F.polynomial ≤
          F.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20)))) = 0 := by
      classical
      rw [probUniform_eq_card_div]
      have hf : (Finset.univ.filter fun σ : Fin d → Bool =>
          ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S) (wordNeg (wordOfSign k σ) ∩ S)
            F.polynomial ≤
            F.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20)))) =
          ∅ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact hempty σ
      rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    positivity
  | succ Δ hΔ ih =>
    -- From `512 ≤ |S| ^ (1 / (Δ + 1))` and `Δ ≥ 1`, deduce `2 ^ 17 ≤ S.card`.
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hΔ1pos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
    have hScard_ge : 2 ^ 17 ≤ S.card := by
      have hSpos : (0 : ℝ) < S.card := by
        by_contra h0
        have hSc0 : S.card = 0 := by
          have : (S.card : ℝ) ≤ 0 := not_lt.mp h0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        rw [hSc0, Nat.cast_zero, Real.zero_rpow (by positivity)] at hS
        norm_num at hS
      have hpow : (512 : ℝ) ^ ((Δ : ℝ) + 1) ≤ (S.card : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hS hΔ1pos.le
        have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
        rw [hcast, ← Real.rpow_mul hSpos.le, one_div_mul_cancel hΔ1pos.ne', Real.rpow_one] at h1
        exact h1
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      have h512 : (2 : ℝ) ^ 17 ≤ (512 : ℝ) ^ ((Δ : ℝ) + 1) := by
        calc (2 : ℝ) ^ 17 ≤ (512 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (512 : ℝ) ^ ((Δ : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hleR : ((2 ^ 17 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact h512.trans hpow
      exact_mod_cast hleR
    have hS1 : (1 : ℝ) ≤ S.card := by
      have : 1 ≤ S.card := le_trans (by norm_num) hScard_ge
      exact_mod_cast this
    have hSpos : (0 : ℝ) < S.card := by linarith
    -- Structural induction on `hF` for fixed `Δ + 1`.
    induction hF with
    | input i =>
      rw [Finset.card_singleton] at hScard_ge
      omega
    | const a =>
      rw [Finset.card_empty] at hScard_ge
      omega
    | add c G S' hG ihG =>
      rw [SPFormula.productDepth_add, Finset.sup_le_iff] at hFΔ
      set β : ℝ := (2 : ℝ) ^ (-((k : ℝ) * (S'.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) / 20))
      have hβ0 : 0 ≤ β := by positivity
      have hsub : ∀ σ : Fin d → Bool,
          ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
              (SPFormula.add c G).polynomial ≤ (SPFormula.add c G).nodeCount * β) →
          ∃ j ∈ (Finset.univ : Finset (Fin _)),
            ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
                (G j).polynomial ≤ (G j).nodeCount * β) := by
        intro σ hbad
        by_contra hall
        push Not at hall
        apply hbad
        rw [SPFormula.polynomial_add, Formula.nodeCount_gate]
        calc relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
              (∑ j, MvPolynomial.C (c j) * (G j).polynomial)
            ≤ ∑ j, relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
                (MvPolynomial.C (c j) * (G j).polynomial) := relRank_sum_le _ _ _ _
          _ ≤ ∑ j, ((G j).nodeCount : ℝ) * β := Finset.sum_le_sum fun j _ => by
              rw [MvPolynomial.C_mul']
              exact (relRank_smul_le _ _ _ _ _).trans (hall j (Finset.mem_univ j))
          _ ≤ (((∑ j, (G j).nodeCount) + 1 : ℕ) : ℝ) * β := by
              rw [← Finset.sum_mul]
              push_cast
              nlinarith
      calc probUniform (fun σ : Fin d → Bool =>
              ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
                (SPFormula.add c G).polynomial ≤ (SPFormula.add c G).nodeCount * β))
          ≤ probUniform (fun σ : Fin d → Bool =>
              ∃ j ∈ (Finset.univ : Finset (Fin _)),
                ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
                  (G j).polynomial ≤ (G j).nodeCount * β)) := probUniform_mono hsub
        _ ≤ ∑ j : Fin _,
              probUniform (fun σ : Fin d → Bool =>
                ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ S') (wordNeg (wordOfSign k σ) ∩ S')
                  (G j).polynomial ≤ (G j).nodeCount * β)) := probUniform_exists_le _ _
        _ ≤ ∑ j : Fin _, ((G j).nodeCount : ℝ) *
              (S'.card : ℝ) ^ (-((S'.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) /
                (12 * ((Δ + 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun j _ =>
              ihG j (hFΔ j (Finset.mem_univ j)) hS hScard_ge hS1 hSpos
        _ ≤ ((SPFormula.add c G).nodeCount : ℝ) *
              (S'.card : ℝ) ^ (-((S'.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) /
                (12 * ((Δ + 1 : ℕ) : ℝ)))) := by
            rw [← Finset.sum_mul, Formula.nodeCount_gate]
            push_cast
            have hrpos : 0 ≤ (S'.card : ℝ) ^
                (-((S'.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / (12 * ((Δ : ℝ) + 1)))) := by positivity
            nlinarith
    | mul G T hT hG _ =>
      rw [SPFormula.productDepth_mul] at hFΔ
      have hGΔ : ∀ j, (G j).productDepth ≤ Δ := fun j => by
        have hle := Finset.le_sup (f := fun j => (G j).productDepth) (Finset.mem_univ j)
        omega
      set U : Finset (Fin d) := Finset.univ.biUnion T
      set TΔ : ℝ := (U.card : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))
      have hTΔ1 : 1 ≤ TΔ := Real.one_le_rpow hS1 (by positivity)
      have hTΔ_rpow : TΔ ^ (1 / (Δ : ℝ)) = (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) := by
        rw [← Real.rpow_mul hSpos.le]
        congr 1
        field_simp
      by_cases htype1 : ∃ j, TΔ ≤ ((T j).card : ℝ)
      · -- Type 1: some factor `G j` has degree `≥ TΔ`; apply outer IH to `G j`.
        obtain ⟨j₀, hj₀⟩ := htype1
        have hTj_inv : (512 : ℝ) ≤ ((T j₀).card : ℝ) ^ (1 / (Δ : ℝ)) := by
          have h1 : TΔ ^ (1 / (Δ : ℝ)) ≤ ((T j₀).card : ℝ) ^ (1 / (Δ : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hj₀ (by positivity)
          rw [hTΔ_rpow] at h1
          have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hS
          exact hS.trans h1
        have hnode_le : ((G j₀).nodeCount : ℝ) ≤ ((SPFormula.mul G).nodeCount : ℝ) := by
          exact_mod_cast SPFormula.nodeCount_le_nodeCount_mul G j₀
        have hsub : ∀ σ : Fin d → Bool,
            ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ U) (wordNeg (wordOfSign k σ) ∩ U)
                (SPFormula.mul G).polynomial ≤
              (SPFormula.mul G).nodeCount *
                (2 : ℝ) ^ (-((k : ℝ) * (U.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) / 20))) →
            ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ T j₀) (wordNeg (wordOfSign k σ) ∩ T j₀)
                (G j₀).polynomial ≤
              (G j₀).nodeCount *
                (2 : ℝ) ^ (-((k : ℝ) * ((T j₀).card : ℝ) ^ (1 / (Δ : ℝ)) / 20))) := by
          intro σ hbad hgood
          apply hbad
          rw [SPFormula.polynomial_mul]
          refine (relRank_prod_le_of_mem _ _ T _ (hT.set_pairwise _)
            (fun j _ => (hG j).isSetMultilinear_polynomial) (Finset.mem_univ j₀)).trans ?_
          refine hgood.trans ?_
          refine mul_le_mul hnode_le (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            (by positivity) (by positivity)
          have h1 : (U.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) ≤ ((T j₀).card : ℝ) ^ (1 / (Δ : ℝ)) := by
            have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
            rw [hcast, ← hTΔ_rpow]
            exact Real.rpow_le_rpow (by positivity) hj₀ (by positivity)
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        refine (probUniform_mono hsub).trans ((ih (hG j₀) (hGΔ j₀) hTj_inv).trans ?_)
        refine mul_le_mul hnode_le ?_ (by positivity) (by positivity)
        refine (rpow_neg_rpow_div_antitone hΔ hTΔ1 hj₀).trans_eq ?_
        rw [hTΔ_rpow, ← Real.rpow_mul hSpos.le]
        congr 1
        have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp
      · -- Type 2: every factor has degree `< TΔ`; apply Claim 6 (`claim_sum_lb_subset`).
        push Not at htype1
        have hsub : ∀ σ : Fin d → Bool,
            ¬ (relRank blk (wordPos (wordOfSign k σ) ∩ U) (wordNeg (wordOfSign k σ) ∩ U)
                (SPFormula.mul G).polynomial ≤
              (SPFormula.mul G).nodeCount *
                (2 : ℝ) ^ (-((k : ℝ) * (U.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) / 20))) →
            (∑ j, |∑ i ∈ T j, signVal (σ i)| : ℝ) <
              (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10 := by
          intro σ hbad
          by_contra hge
          push Not at hge
          apply hbad
          have hblk_w : ∀ i, Fintype.card {x : Fin N // blk x = i} =
              2 ^ (wordOfSign k σ i).natAbs := fun i => by
            rw [natAbs_wordOfSign]; exact hblk i
          rw [SPFormula.polynomial_mul]
          have hmul_le : relRank blk (wordPos (wordOfSign k σ) ∩ U)
              (wordNeg (wordOfSign k σ) ∩ U) (∏ j, (G j).polynomial) ≤
              ∏ j, (2 : ℝ) ^ (-(|∑ i ∈ T j, (wordOfSign k σ i : ℝ)| / 2)) := by
            refine (relRank_inter_biUnion_prod_le _ _ Finset.univ T _ (hT.set_pairwise _)
              (fun j _ => (hG j).isSetMultilinear_polynomial)).trans ?_
            exact Finset.prod_le_prod₀ (fun _ _ => relRank_nonneg _ _ _ _)
              fun j _ => relRank_le_two_rpow_abs_sum (wordOfSign k σ) hblk_w (T j) _
          refine hmul_le.trans ?_
          rw [← Real.rpow_sum_of_pos two_pos]
          have hsum_eq : ∑ j, -(|∑ i ∈ T j, (wordOfSign k σ i : ℝ)| / 2) =
              -((k : ℝ) * (∑ j, |∑ i ∈ T j, signVal (σ i)| : ℝ) / 2) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun j _ => ?_
            have hfac : ∑ i ∈ T j, (wordOfSign k σ i : ℝ) =
                (k : ℝ) * ∑ i ∈ T j, (signVal (σ i) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              exact_mod_cast wordOfSign_eq_mul_signVal k σ i
            rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          rw [hsum_eq]
          have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
          have hnode : (1 : ℝ) ≤ (SPFormula.mul G).nodeCount := by
            exact_mod_cast Formula.nodeCount_pos (SPFormula.mul G)
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
            (le_mul_of_one_le_left (by positivity) hnode)
          rw [hcast]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        refine (probUniform_mono hsub).trans ?_
        refine (claim_sum_lb_subset hΔ hScard_ge T hT rfl htype1).trans ?_
        have hnode : (1 : ℝ) ≤ (SPFormula.mul G).nodeCount := by
          exact_mod_cast Formula.nodeCount_pos (SPFormula.mul G)
        have hcast : ((Δ + 1 : ℕ) : ℝ) = (Δ : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        refine (Real.rpow_le_rpow_of_exponent_le hS1 ?_).trans
          (le_mul_of_one_le_left (by positivity) hnode)
        have hnum : 0 ≤ (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) := by positivity
        have hden : (12 : ℝ) ≤ 12 * ((Δ : ℝ) + 1) := by linarith
        have hdiv : (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / (12 * ((Δ : ℝ) + 1)) ≤
            (U.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12 :=
          div_le_div_of_nonneg_left hnum (by positivity) hden
        linarith

/-- **Lemma 5 (`lem:rk-bd-depth`, `main.tex:234-240`)**: for a set-multilinear formula `F`
(syntactic or semantic) of product-depth `≤ Δ` (`Δ ≥ 1`) and size `≤ s` on `d` blocks of size
`2 ^ k` with `512 ≤ d ^ (1 / Δ)`, under uniform `w ∈ {k, -k}^d`:
`Pr[relrk_w(F) ≤ s * 2 ^ (-(k * d ^ (1 / Δ) / 20))] ≥ 1 - s * d ^ (-(d ^ (1 / Δ) / (12 * Δ)))`. -/
theorem lemma_rk_bd_depth {k Δ s : ℕ} (hΔ : 1 ≤ Δ) {blk : Fin N → Fin d}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ k)
    {F : SPFormula K N} (hsem : IsSemSetMultilinear blk F)
    (hFsm : MvPolynomial.IsSetMultilinear blk Finset.univ F.polynomial)
    (hFΔ : F.productDepth ≤ Δ) (hFs : F.nodeCount ≤ s)
    (hd : (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ))) :
    1 - (s : ℝ) * (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) ≤
      probUniform (fun σ : Fin d → Bool =>
        relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
          (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))) := by
  obtain ⟨F', hF'sm, hF'poly, hF'node, -, hF'Δ⟩ :=
    exists_isSetMultilinear_of_isSemSetMultilinear hsem hFsm
  have hF's : (F'.nodeCount : ℝ) ≤ (s : ℝ) := by exact_mod_cast hF'node.trans hFs
  have hbad := probUniform_relRank_bd_depth_bad_le hΔ hblk hF'sm (hF'Δ.trans hFΔ)
    (by simpa using hd)
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hF'poly] at hbad
  have hnot := probUniform_not (fun σ : Fin d → Bool =>
    relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
      (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20)))
  have hmono : probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
        (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20)))) ≤
      probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
        (F'.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20)))) := by
    refine probUniform_mono fun σ hnot_s hF'le => hnot_s (hF'le.trans ?_)
    gcongr
  have hle : probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
        (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20)))) ≤
      (s : ℝ) * (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) :=
    (hmono.trans hbad).trans (mul_le_mul_of_nonneg_right hF's (by positivity))
  linarith

end BoundedDepthRank

/-! ### Theorem 4 (`thm:main-bd-depth`, `main.tex:225-230`) -/

section TheoremBoundedDepth

variable {K : Type*} [Field K]

/-- **Explicit non-asymptotic form of Theorem 4 (`thm:main-bd-depth`)**: for `k ≥ 1`, `d ≤ 2 ^ k`,
`Δ ≥ 1` with `512 ≤ d ^ (1 / Δ)` and `48 * Δ ≤ d ^ (1 / Δ)`, any semantically set-multilinear
formula `F` of product-depth `≤ Δ` computing `NW_{2^k, d}` (up to variable renaming `e`) has size
at least `d ^ (d ^ (1 / Δ) / (24 * Δ))`. -/
theorem thm_main_bd_depth_explicit {k d Δ N : ℕ} (hk : 1 ≤ k) (hdn : d ≤ 2 ^ k) (hΔ : 1 ≤ Δ)
    (h512 : (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)))
    (h48 : 48 * (Δ : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)))
    (e : Fin N ≃ Fin d × Fin (2 ^ k)) {F : SPFormula K N}
    (hsem : IsSemSetMultilinear (fun v => (e v).1) F)
    (hFΔ : F.productDepth ≤ Δ)
    (hFP : MvPolynomial.rename e F.polynomial = nwPolyFin K hk hdn) :
    (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) ≤ (F.nodeCount : ℝ) := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d ≤ 1 := by omega
    interval_cases d
    · rw [Nat.cast_zero, Real.zero_rpow (by positivity)] at h512; norm_num at h512
    · rw [Nat.cast_one, Real.one_rpow] at h512; norm_num at h512
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd_ge2
  set M : ℝ := (d : ℝ) ^ (1 / (Δ : ℝ))
  -- Verify every block has size `2 ^ k`.
  have hblk : ∀ i : Fin d, Fintype.card {x : Fin N // (e x).1 = i} = 2 ^ k := fun i => by
    have heq : {x : Fin N // (e x).1 = i} ≃ Fin (2 ^ k) :=
      { toFun := fun x => (e x.1).2
        invFun := fun y => ⟨e.symm (i, y), by simp⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          apply e.injective
          simp [← hx]
        right_inv := fun y => by simp }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  -- `F.polynomial` is set-multilinear on `Finset.univ`.
  have hFsm : MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
    have hnw := isSetMultilinear_nwPolyFin (K := K) hk hdn
    rw [← hFP] at hnw
    intro m hm
    have hm' : Finsupp.mapDomain e m ∈ (MvPolynomial.rename e F.polynomial).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain e e.injective]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨x, hx⟩ := hnw _ hm'
    refine ⟨blockChoiceCongr (blk := Prod.fst) (blk' := fun v => (e v).1) e.symm
      (fun _ => by simp) Finset.univ x, ?_⟩
    rw [blockMonomial_blockChoiceCongr, hx, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
      Finsupp.mapDomain_id]
  by_contra hlt
  push Not at hlt
  -- Apply Lemma 5 with `s = F.nodeCount`.
  have hlem := lemma_rk_bd_depth hΔ hblk hsem hFsm hFΔ le_rfl h512
  have hbad_lt : probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank (fun v => (e v).1) (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
          F.polynomial ≤
        (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * M / 20)))) <
      (d : ℝ) ^ (-(M / (24 * (Δ : ℝ)))) := by
    rw [probUniform_not]
    have hmul : (F.nodeCount : ℝ) * (d : ℝ) ^ (-(M / (12 * (Δ : ℝ)))) <
        (d : ℝ) ^ (-(M / (24 * (Δ : ℝ)))) := by
      calc (F.nodeCount : ℝ) * (d : ℝ) ^ (-(M / (12 * (Δ : ℝ))))
          < (d : ℝ) ^ (M / (24 * (Δ : ℝ))) * (d : ℝ) ^ (-(M / (12 * (Δ : ℝ)))) :=
            mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hd_pos _)
        _ = (d : ℝ) ^ (-(M / (24 * (Δ : ℝ)))) := by
            rw [← Real.rpow_add hd_pos]
            congr 1
            ring
    linarith
  -- Show `d ^ (-(M / (24 * Δ))) ≤ 1 / (d + 1) ≤ Pr[balanced]`.
  have hbal_gt : (d : ℝ) ^ (-(M / (24 * (Δ : ℝ)))) ≤
      probUniform (fun σ : Fin d → Bool =>
        (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2) := by
    refine le_trans ?_ (probUniform_balanced_ge d)
    have h2le : (2 : ℝ) ≤ M / (24 * (Δ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hdp : (d : ℝ) + 1 ≤ (d : ℝ) ^ (2 : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      have : (d : ℝ) ^ (2 : ℝ) = (d : ℝ) * d := by norm_cast; ring
      rw [this]
      nlinarith
    have hpow : (d : ℝ) + 1 ≤ (d : ℝ) ^ (M / (24 * (Δ : ℝ))) :=
      hdp.trans (Real.rpow_le_rpow_of_exponent_le hd1.le h2le)
    rw [Real.rpow_neg hd_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  -- Extract a balanced `σ` satisfying the relative-rank upper bound.
  obtain ⟨σ, hgood, hbal⟩ := exists_and_of_probUniform_lt (hbad_lt.trans_le hbal_gt)
  rw [← relRank_rename (blk' := Prod.fst) e (fun _ => rfl), hFP] at hgood
  have hlow := relRank_nwPolyFin_ge_of_balanced (K := K) hk hdn σ hbal
  have hcomb := hlow.trans hgood
  -- Deduce `F.nodeCount ≥ 2 ^ (k * (M / 20 - 1 / 2)) ≥ d ^ (M / (24 * Δ))`, contradicting `hlt`.
  have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * M / 20)) := by positivity
  have hlower_node : (2 : ℝ) ^ ((k : ℝ) * (M / 20 - 1 / 2)) ≤ (F.nodeCount : ℝ) := by
    have hsplit : (2 : ℝ) ^ ((k : ℝ) * (M / 20 - 1 / 2)) *
        (2 : ℝ) ^ (-((k : ℝ) * M / 20)) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    exact le_of_mul_le_mul_right (hsplit.trans_le hcomb) hpos_rpow
  have hexp_ge : M / (24 * (Δ : ℝ)) ≤ M / 20 - 1 / 2 := by
    have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    have h1 : M / (24 * (Δ : ℝ)) ≤ M / 24 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have hd_le_2k : (d : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hdn
  have hfinal : (d : ℝ) ^ (M / (24 * (Δ : ℝ))) ≤ (F.nodeCount : ℝ) := by
    calc (d : ℝ) ^ (M / (24 * (Δ : ℝ)))
        ≤ ((2 : ℝ) ^ (k : ℝ)) ^ (M / (24 * (Δ : ℝ))) :=
          Real.rpow_le_rpow hd_pos.le hd_le_2k (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) * (M / (24 * (Δ : ℝ)))) := by
          rw [← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (M / 20 - 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg k))
      _ ≤ (F.nodeCount : ℝ) := hlower_node
  linarith

/-- Helper: when `d ≥ ⌈exp (exp 48)⌉` and `1 ≤ Δ ≤ log d / log log d`, both explicit threshold
conditions `512 ≤ d ^ (1 / Δ)` and `48 * Δ ≤ d ^ (1 / Δ)` hold. -/
theorem bd_depth_thresholds_of_le_log_div_log_log {d Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hd : Real.exp (Real.exp 48) ≤ (d : ℝ))
    (hΔ_le : (Δ : ℝ) ≤ Real.log d / Real.log (Real.log d)) :
    (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) ∧ 48 * (Δ : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) := by
  have h48_pos : (0 : ℝ) < Real.exp 48 := Real.exp_pos 48
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (Real.exp_pos _) hd
  have hlogd : Real.exp 48 ≤ Real.log d := by
    have := Real.log_le_log (Real.exp_pos _) hd
    rwa [Real.log_exp] at this
  have hloglogd : (48 : ℝ) ≤ Real.log (Real.log d) := by
    have := Real.log_le_log h48_pos hlogd
    rwa [Real.log_exp] at this
  have hloglog_pos : 0 < Real.log (Real.log d) := by linarith
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hΔ_bound : Real.log (Real.log d) ≤ Real.log d / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔpos]
    rw [le_div_iff₀ hloglog_pos] at hΔ_le
    linarith
  have hM_ge_log : Real.log d ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) := by
    rw [Real.rpow_def_of_pos hd_pos, mul_one_div]
    calc Real.log d = Real.exp (Real.log (Real.log d)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log d / (Δ : ℝ)) := Real.exp_le_exp.mpr hΔ_bound
  have hexp48_ge : (512 : ℝ) ≤ Real.exp 48 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    calc (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ zero_le_two h2e 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 48 := Real.exp_le_exp.mpr (by norm_num)
  refine ⟨hexp48_ge.trans (hlogd.trans hM_ge_log), ?_⟩
  have h1 : 48 * (Δ : ℝ) ≤ Real.log d := by
    rw [le_div_iff₀ hloglog_pos] at hΔ_le
    nlinarith
  exact h1.trans hM_ge_log

/-- **Theorem 4 (`thm:main-bd-depth`, `main.tex:225-230`) & Remark 1 (`rem:true-bd`)**:
there exists an absolute constant `D₀` such that for all `k ≥ 1`, `d ≤ 2 ^ k` with `D₀ ≤ d`, and
`1 ≤ Δ ≤ log d / log log d`, every semantically (or syntactically) set-multilinear formula `F` over
any field `K` of product-depth `≤ Δ` computing `NW_{2^k, d}` has size at least
`d ^ (d ^ (1 / Δ) / (24 * Δ))`. -/
theorem thm_main_bd_depth :
    ∃ D₀ : ℕ, ∀ {k d Δ N : ℕ} (hk : 1 ≤ k) (hdn : d ≤ 2 ^ k),
      D₀ ≤ d → 1 ≤ Δ → (Δ : ℝ) ≤ Real.log d / Real.log (Real.log d) →
      ∀ (e : Fin N ≃ Fin d × Fin (2 ^ k)) (F : SPFormula K N),
        IsSemSetMultilinear (fun v => (e v).1) F →
        F.productDepth ≤ Δ →
        MvPolynomial.rename e F.polynomial = nwPolyFin K hk hdn →
        (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) ≤ (F.nodeCount : ℝ) := by
  refine ⟨Nat.ceil (Real.exp (Real.exp 48)), fun {k d Δ N} hk hdn hd hΔ hΔle e F hsem hFΔ hFP => ?_⟩
  have hdR : Real.exp (Real.exp 48) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  obtain ⟨h512, h48⟩ := bd_depth_thresholds_of_le_log_div_log_log hΔ hdR hΔle
  exact thm_main_bd_depth_explicit hk hdn hΔ h512 h48 e hsem hFΔ hFP

end TheoremBoundedDepth

end Papers.arxiv_2205_00611
