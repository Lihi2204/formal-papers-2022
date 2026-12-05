module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.Preliminaries

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Weight Filter and Graded Threshold Polynomials (`arXiv:2202.04982`, Section 2.2)

Constructs the two randomized polynomial primitives used in `UpperBounds.lean` to prove
**Theorem 2.5 (`thm:ubd-STV`, `main.tex:298–316`)** under standard Lean axioms:
* `exists_charP_lowWeight_filter`: characteristic-`p` subsampled bucket-hashing low-weight filter
  of degree `O_p(log(1 / δ))` separating `{|x| ≤ B₀}` from `{|x| > 32 B₀}`.
* `exists_graded_threshold_probPoly`: recursively subsampled, Alman–Williams-interpolated, and
  `Maj_{25}`-amplified graded probabilistic thresholds of degree `O(√(B K))` on `{|x| ≤ 2 B}`.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
  PaperLib.Probability
open scoped BigOperators

/-! ### Part 1: Characteristic-`p` subsampled bucket-hashing low-weight filter -/

private lemma card_map_filter_lt_eq_binomial {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset α) {D T : ℕ} (hTD : T ≤ D) (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k ≤ #W) :
    (#((univ : Finset (α → Fin D)).filter
        (fun h ↦ #(W.filter (fun i ↦ (h i : ℕ) < T)) ∈ S)) : ℝ) / ((D : ℝ) ^ Fintype.card α) =
      let q := (T : ℝ) / (D : ℝ)
      ∑ k ∈ S, ((#W).choose k : ℝ) * q ^ k * (1 - q) ^ (#W - k) := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set q := (T : ℝ) / (D : ℝ)
  -- Restrict from `α → Fin D` to `W → Fin D`; the `Fintype.card α - #W` outside coordinates cancel
  have hrestrict :
      (#((univ : Finset (α → Fin D)).filter
          (fun h ↦ #(W.filter (fun i ↦ (h i : ℕ) < T)) ∈ S)) : ℝ) / ((D : ℝ) ^ Fintype.card α) =
        (#((univ : Finset (W → Fin D)).filter
            (fun h ↦ #(univ.filter (fun i : W ↦ (h i : ℕ) < T)) ∈ S)) : ℝ) / ((D : ℝ) ^ #W) := by
    let e : (α → Fin D) ≃ (W → Fin D) × ({i : α // i ∉ W} → Fin D) :=
      { toFun := fun h ↦ (fun i ↦ h i.1, fun j ↦ h j.1)
        invFun := fun p i ↦ if hi : i ∈ W then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun h ↦ funext fun i ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.2])
          (funext fun j ↦ by simp [j.2]) }
    have hwt : ∀ h : α → Fin D,
        #(W.filter (fun i ↦ (h i : ℕ) < T)) =
          #(univ.filter (fun i : W ↦ ((e h).1 i : ℕ) < T)) := fun h ↦ by
      refine card_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).1⟩)
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h' ↦ congrArg Subtype.val h')
        (fun j hj ↦ ⟨j.1, mem_filter.mpr ⟨j.2, (mem_filter.mp hj).2⟩, Subtype.ext rfl⟩)
    set A := (univ : Finset (W → Fin D)).filter
      (fun h ↦ #(univ.filter (fun i : W ↦ (h i : ℕ) < T)) ∈ S)
    have hcard_eq : #((univ : Finset (α → Fin D)).filter
        (fun h ↦ #(W.filter (fun i ↦ (h i : ℕ) < T)) ∈ S)) =
        #A * D ^ Fintype.card {i : α // i ∉ W} := by
      have hbij : #((univ : Finset (α → Fin D)).filter
          (fun h ↦ #(W.filter (fun i ↦ (h i : ℕ) < T)) ∈ S)) =
          #(A ×ˢ (univ : Finset ({i : α // i ∉ W} → Fin D))) :=
        card_bij (fun h _ ↦ e h)
          (fun h hh ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            hwt h ▸ (mem_filter.mp hh).2⟩, mem_univ _⟩)
          (fun _ _ _ _ h' ↦ e.injective h')
          (fun p hp ↦ ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, by
            rw [hwt, e.apply_symm_apply]; exact (mem_filter.mp (mem_product.mp hp).1).2⟩,
            e.apply_symm_apply p⟩)
      rw [hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
    have hsum_card : Fintype.card α = #W + Fintype.card {i : α // i ∉ W} := by
      have hc : Fintype.card {i : α // i ∉ W} = #(univ \ W) := by
        convert Fintype.card_ofFinset (p := {i : α | i ∉ W}) (univ \ W) fun i ↦ by simp
      rw [hc, card_sdiff_of_subset (subset_univ W), card_univ]
      have : #W ≤ Fintype.card α := by simpa using card_le_card (subset_univ W)
      omega
    rw [hcard_eq, hsum_card, pow_add, Nat.cast_mul, Nat.cast_pow,
      mul_div_mul_right _ _ (by positivity)]
  rw [hrestrict]
  -- Decompose `W → Fin D` by the exact subset `A ⊆ W` mapping into `{0, …, T - 1}`
  have hpart : #((univ : Finset (W → Fin D)).filter
      (fun h ↦ #(univ.filter (fun i : W ↦ (h i : ℕ) < T)) ∈ S)) =
      ∑ k ∈ S, (#W).choose k * T ^ k * (D - T) ^ (#W - k) := by
    have hbiu : (univ : Finset (W → Fin D)).filter
        (fun h ↦ #(univ.filter (fun i : W ↦ (h i : ℕ) < T)) ∈ S) =
        S.biUnion (fun k ↦ ((univ : Finset W).powersetCard k).biUnion (fun A ↦
          univ.filter (fun h : W → Fin D ↦ univ.filter (fun i : W ↦ (h i : ℕ) < T) = A))) := by
      ext h
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
      exact ⟨fun hs ↦ ⟨_, hs, _, rfl, rfl⟩, fun ⟨k, hk, A, hAk, hA⟩ ↦ hA ▸ hAk ▸ hk⟩
    have hfib : ∀ A : Finset W,
        #(univ.filter (fun h : W → Fin D ↦ univ.filter (fun i : W ↦ (h i : ℕ) < T) = A)) =
          T ^ #A * (D - T) ^ (#W - #A) := by
      intro A
      have hpi : univ.filter (fun h : W → Fin D ↦ univ.filter (fun i : W ↦ (h i : ℕ) < T) = A) =
          Fintype.piFinset (fun i : W ↦
            if i ∈ A then univ.filter (fun d : Fin D ↦ (d : ℕ) < T)
            else univ.filter (fun d : Fin D ↦ ¬((d : ℕ) < T))) := by
        ext h; simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, Finset.ext_iff]
        constructor
        · intro hall i; split_ifs with hi
          · exact mem_filter.mpr ⟨mem_univ _, (hall i).mpr hi⟩
          · exact mem_filter.mpr ⟨mem_univ _, fun hlt ↦ hi ((hall i).mp hlt)⟩
        · intro hall i; specialize hall i; by_cases hi : i ∈ A <;> simp_all
      have hcT : #(univ.filter (fun d : Fin D ↦ (d : ℕ) < T)) = T := by
        have : univ.filter (fun d : Fin D ↦ (d : ℕ) < T) =
            (range T).attach.image (fun x ↦ ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) hTD⟩) := by
          ext d; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            mem_range]
          exact ⟨fun h ↦ ⟨d.1, h, Fin.ext rfl⟩, fun ⟨k, hk, hd⟩ ↦ hd ▸ hk⟩
        rw [this, card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
          card_attach, card_range]
      have hcDT : #(univ.filter (fun d : Fin D ↦ ¬((d : ℕ) < T))) = D - T := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
          (fun d ↦ (d : ℕ) < T)
        rw [hcT, card_univ, Fintype.card_fin] at this; omega
      rw [hpi, Fintype.card_piFinset]
      calc
        ∏ i : W, #(if i ∈ A then filter (fun d : Fin D ↦ (d : ℕ) < T) univ
            else filter (fun d : Fin D ↦ ¬(d : ℕ) < T) univ)
          = (∏ i ∈ A, T) * (∏ i ∈ univ \ A, (D - T)) := by
            rw [← prod_filter_mul_prod_filter_not univ (fun i : W ↦ i ∈ A)]
            congr 1
            · rw [show filter (fun i : W ↦ i ∈ A) univ = A by ext i; simp]
              exact prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte, hcT]
            · rw [show filter (fun i : W ↦ i ∉ A) univ = univ \ A by ext i; simp]
              exact prod_congr rfl fun i hi ↦ by
                have hni : i ∉ A := (mem_sdiff.mp hi).2
                simp only [hni, ↓reduceIte, hcDT]
        _ = T ^ #A * (D - T) ^ (#W - #A) := by
            rw [prod_const, prod_const, card_sdiff_of_subset (subset_univ A), card_univ,
              Fintype.card_coe]
    rw [hbiu, card_biUnion]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [card_biUnion]
      · calc
          ∑ A ∈ (univ : Finset W).powersetCard k,
              #(filter (fun h : W → Fin D ↦ filter (fun i : W ↦ (h i : ℕ) < T) univ = A) univ)
            = ∑ A ∈ (univ : Finset W).powersetCard k, T ^ k * (D - T) ^ (#W - k) :=
              sum_congr rfl fun A hA ↦ by rw [hfib A, (mem_powersetCard.mp hA).2]
          _ = (#W).choose k * T ^ k * (D - T) ^ (#W - k) := by
              rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_coe, mul_assoc]
      · intro A₁ _ A₂ _ hne
        exact Finset.disjoint_left.mpr fun h h₁ h₂ ↦
          hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun h h₁ h₂ ↦ hne ?_
      obtain ⟨A₁, hA₁, hh₁⟩ := mem_biUnion.mp h₁
      obtain ⟨A₂, hA₂, hh₂⟩ := mem_biUnion.mp h₂
      have heq : A₁ = A₂ := (mem_filter.mp hh₁).2.symm.trans (mem_filter.mp hh₂).2
      rw [← (mem_powersetCard.mp hA₁).2, heq, (mem_powersetCard.mp hA₂).2]
  dsimp only
  rw [hpart, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have h1q : 1 - q = ((D - T : ℕ) : ℝ) / (D : ℝ) := by
    dsimp [q]; rw [one_sub_div (ne_of_gt hD_pos), Nat.cast_sub hTD]
  rw [h1q, div_pow, div_pow, show (D : ℝ) ^ #W = (D : ℝ) ^ k * (D : ℝ) ^ (#W - k) by
    rw [← pow_add, Nat.add_sub_of_le (hS k hk)]]
  push_cast; field_simp

/-- Characteristic-`p` low-weight filter separating `{|x| ≤ B₀}` from `{|x| > 32 B₀}` with error
at most `δ`, `{0, 1}`-valued on the entire Boolean cube, and degree at most
`400 p ⌈ln (16 / δ)⌉`. -/
theorem exists_charP_lowWeight_filter {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    [CharP F p] (n B₀ : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hB₀ : 20 * Nat.ceil (Real.log (16 / δ)) ≤ B₀) :
    ∃ Φ : ProbPoly F n,
      Φ.degree ≤ 400 * p * Nat.ceil (Real.log (16 / δ)) ∧
      (∀ Q ∈ Φ.dist.support, ∀ x : BitString n,
        evalBitString Q x = 0 ∨ evalBitString Q x = 1) ∧
      (∀ x : BitString n, weight x ≤ B₀ →
        Φ.prob (fun P ↦ evalBitString P x ≠ 1) ≤ δ) ∧
      (∀ x : BitString n, 32 * B₀ < weight x →
        Φ.prob (fun P ↦ evalBitString P x ≠ 0) ≤ δ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  set L := Nat.ceil (Real.log (16 / δ))
  have hlog_ge : Real.log 32 < Real.log (16 / δ) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
  have hL_ge_log : Real.log (16 / δ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_ge3 : 3 ≤ L := by
    have : 2 < Real.log 32 := by
      have he2 : Real.exp 2 < 32 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have := mul_lt_mul' h1.le h1 (Real.exp_nonneg 1) (by norm_num)
        rw [← Real.exp_add] at this; norm_num at this ⊢; linarith
      simpa using Real.log_lt_log (Real.exp_pos 2) he2
    have h2 : (2 : ℝ) < (L : ℝ) := by linarith
    have : 2 < L := by exact_mod_cast h2
    omega
  set m := 20 * L
  have hm_ge : 60 ≤ m := by omega
  have hB₀_pos : 1 ≤ B₀ := by omega
  set D := 8 * B₀
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let H := Fin n → Fin D
  let M := Fin 5 → Fin n → Bool
  let Ω := H × M
  -- Exact Alman-Williams polynomial for `decide (weight y ≤ m)` on `Fin (4 * m)`
  obtain ⟨G, _, hG_deg, hG_eval⟩ :=
    exists_multilinear_interp_interval F (4 * m) 0 (4 * m) (fun w ↦ decide (w ≤ m))
  let bucketSum (h : H) (mask : M) (u : Fin (4 * m)) (v : Fin 5) : MvPolynomial (Fin n) F :=
    ∑ i : Fin n, if (h i : ℕ) = u.1 ∧ mask v i = true then X i else 0
  let bucketPoly (ω : Ω) (u : Fin (4 * m)) : MvPolynomial (Fin n) F :=
    1 - ∏ v : Fin 5, (1 - (bucketSum ω.1 ω.2 u v) ^ (p - 1))
  let polyFn (ω : Ω) : MvPolynomial (Fin n) F := bind₁ (bucketPoly ω) G
  have hbp_deg : ∀ (ω : Ω) (u : Fin (4 * m)), (bucketPoly ω u).totalDegree ≤ 5 * p := by
    intro ω u
    dsimp [bucketPoly]; rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [totalDegree_neg]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ v : Fin 5, ((1 : MvPolynomial (Fin n) F) - bucketSum ω.1 ω.2 u v ^ (p - 1)).totalDegree
        ≤ ∑ _v : Fin 5, p := sum_le_sum fun v _ ↦ by
          rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [totalDegree_neg]
          refine (totalDegree_pow _ _).trans ?_
          have hbs : (bucketSum ω.1 ω.2 u v).totalDegree ≤ 1 :=
            (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ by split_ifs <;> simp)
          calc
            (p - 1) * (bucketSum ω.1 ω.2 u v).totalDegree ≤ (p - 1) * 1 :=
              Nat.mul_le_mul_left _ hbs
            _ ≤ p := by omega
      _ = 5 * p := by simp
  let bucketCnt (h : H) (mask : M) (x : BitString n) (u : Fin (4 * m)) (v : Fin 5) : ℕ :=
    #(univ.filter (fun i : Fin n ↦ x i = true ∧ (h i : ℕ) = u.1 ∧ mask v i = true))
  let fired (ω : Ω) (x : BitString n) : BitString (4 * m) := fun u ↦
    decide (∃ v : Fin 5, (bucketCnt ω.1 ω.2 x u v : ZMod p) ≠ 0)
  have hbp_eval : ∀ (ω : Ω) (x : BitString n) (u : Fin (4 * m)),
      evalBitString (bucketPoly ω u) x = if fired ω x u then 1 else 0 := by
    intro ω x u
    let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    have hbs : ∀ v : Fin 5,
        evalBitString (bucketSum ω.1 ω.2 u v) x = φ (bucketCnt ω.1 ω.2 x u v : ZMod p) := by
      intro v
      dsimp [bucketSum, bucketCnt]
      rw [evalBitString_sum, map_natCast, ← nsmul_one, ← sum_const, sum_filter]
      exact sum_congr rfl fun i _ ↦ by
        by_cases h1 : x i = true <;> by_cases h2 : (ω.1 i : ℕ) = u.1 <;>
          by_cases h3 : ω.2 v i = true <;>
          (try (have : x i = false := Bool.eq_false_iff.mpr h1)) <;> simp_all
    have hterm : ∀ v : Fin 5,
        (1 : F) - evalBitString (bucketSum ω.1 ω.2 u v) x ^ (p - 1) =
          if (bucketCnt ω.1 ω.2 x u v : ZMod p) = 0 then 1 else 0 := by
      intro v; rw [hbs v, ← map_pow]
      by_cases hz : (bucketCnt ω.1 ω.2 x u v : ZMod p) = 0
      · have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
        simp [hz, zero_pow hp1]
      · simp [hz, ZMod.pow_card_sub_one_eq_one hz]
    simp only [bucketPoly, evalBitString_sub, evalBitString_one, evalBitString_prod,
      evalBitString_pow, hterm, fired]
    by_cases hex : ∃ v : Fin 5, (bucketCnt ω.1 ω.2 x u v : ZMod p) ≠ 0
    · obtain ⟨v₀, hv₀⟩ := hex
      have h0 : (∏ v : Fin 5, if (bucketCnt ω.1 ω.2 x u v : ZMod p) = 0 then (1 : F) else 0) = 0 :=
        prod_eq_zero (mem_univ v₀) (by simp [hv₀])
      have ht : decide (∃ v : Fin 5, (bucketCnt ω.1 ω.2 x u v : ZMod p) ≠ 0) = true :=
        decide_eq_true ⟨v₀, hv₀⟩
      simp only [h0, ht, sub_zero, ↓reduceIte]
    · push Not at hex
      have h1 : (∏ v : Fin 5, if (bucketCnt ω.1 ω.2 x u v : ZMod p) = 0 then (1 : F) else 0) = 1 :=
        prod_eq_one fun v _ ↦ by simp [hex v]
      have hf : decide (∃ v : Fin 5, (bucketCnt ω.1 ω.2 x u v : ZMod p) ≠ 0) = false :=
        decide_eq_false (by push Not; exact hex)
      simp only [h1, hf, sub_self, Bool.false_eq_true, ↓reduceIte]
  have hpoly_eval : ∀ (ω : Ω) (x : BitString n),
      evalBitString (polyFn ω) x = if weight (fired ω x) ≤ m then 1 else 0 := by
    intro ω x
    have hle : weight (fired ω x) ≤ 4 * m := by
      simpa [weight] using card_filter_le (univ : Finset (Fin (4 * m))) _
    have hG := hG_eval (fired ω x) (Nat.zero_le _) (by simpa using hle)
    dsimp [polyFn]; rw [evalBitString_bind₁]
    have hpt : (fun u : Fin (4 * m) ↦ evalBitString (bucketPoly ω u) x) =
        bitPoint (R := F) (fired ω x) := funext fun u ↦ by
      rw [hbp_eval]; cases hf : fired ω x u <;> simp [bitPoint, bitVal, hf]
    change MvPolynomial.eval (fun u ↦ evalBitString (bucketPoly ω u) x) G = _
    rw [hpt, show MvPolynomial.eval (bitPoint (R := F) (fired ω x)) G =
      evalBitString G (fired ω x) from rfl, hG]
    simp [bitVal]
  set Φ := ProbPoly.ofUniform polyFn
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · -- Degree `≤ 400 * p * L`
    refine ProbPoly.degree_ofUniform_le polyFn fun ω ↦ ?_
    calc
      (bind₁ (bucketPoly ω) G).totalDegree
        ≤ (5 * p) * G.totalDegree := by
          conv_lhs => rw [G.as_sum]
          rw [map_sum]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
          rw [bind₁_monomial]; refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]; refine (totalDegree_finsetProd _ _).trans ?_
          calc
            ∑ u ∈ d.support, (bucketPoly ω u ^ d u).totalDegree
              ≤ ∑ u ∈ d.support, d u * (5 * p) := sum_le_sum fun u _ ↦
                (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hbp_deg ω u))
            _ = (5 * p) * d.sum (fun _ e ↦ e) := by rw [← sum_mul, mul_comm]; rfl
            _ ≤ (5 * p) * G.totalDegree := Nat.mul_le_mul_left _
                (Finset.le_sup (f := fun s : Fin (4 * m) →₀ ℕ ↦ s.sum fun _ e ↦ e) hd)
      _ ≤ (5 * p) * (4 * m) := Nat.mul_le_mul_left _ hG_deg
      _ = 400 * p * L := by dsimp [m]; ring
  · -- Always `{0, 1}`-valued
    intro Q hQ x
    obtain ⟨ω, rfl⟩ := ProbPoly.mem_support_ofUniform hQ
    rw [hpoly_eval]; split_ifs <;> simp
  · -- Low-weight accuracy: `weight x ≤ B₀ → Pr[Φ(x) ≠ 1] ≤ δ`
    intro x hx
    rw [ProbPoly.prob_ofUniform]
    set Wx := (univ : Finset (Fin n)).filter (fun i ↦ x i = true)
    have hWx : #Wx = weight x := rfl
    have hbad_imp : ∀ ω : Ω, evalBitString (polyFn ω) x ≠ 1 →
        m < #(Wx.filter (fun i ↦ (ω.1 i : ℕ) < 4 * m)) := by
      intro ω hne
      rw [hpoly_eval] at hne
      have hgt : m < weight (fired ω x) := by
        by_cases h : weight (fired ω x) ≤ m
        · simp [h] at hne
        · omega
      refine lt_of_lt_of_le hgt ?_
      -- Each fired bucket `u` has at least one `i ∈ Wx` with `ω.1 i = u`
      have hsub : (univ : Finset (Fin (4 * m))).filter (fun u ↦ fired ω x u = true) ⊆
          (Wx.filter (fun i : Fin n ↦ (ω.1 i : ℕ) < 4 * m)).attach.image
            (fun i : {j : Fin n // j ∈ Wx.filter (fun j : Fin n ↦ (ω.1 j : ℕ) < 4 * m)} ↦
              (⟨(ω.1 i.1 : ℕ), (mem_filter.mp i.2).2⟩ : Fin (4 * m))) := by
        intro u hu
        have hf : fired ω x u = true := (mem_filter.mp hu).2
        simp only [fired, decide_eq_true_iff] at hf
        obtain ⟨v, hv⟩ := hf
        have hne_cnt : (univ.filter (fun i : Fin n ↦
            x i = true ∧ (ω.1 i : ℕ) = u.1 ∧ ω.2 v i = true)).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          exact hv (by simp [bucketCnt, hemp])
        obtain ⟨i, hi⟩ := hne_cnt
        obtain ⟨hxi, hui, _⟩ := (mem_filter.mp hi).2
        exact mem_image.mpr ⟨⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i, hxi⟩,
          by rw [hui]; exact u.2⟩⟩, mem_attach _ _, Fin.ext hui⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
    set Hbad := (univ : Finset H).filter (fun h ↦ m < #(Wx.filter (fun i ↦ (h i : ℕ) < 4 * m)))
    have hprod_le : (#(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 1)) : ℝ) /
        (Fintype.card Ω : ℝ) ≤ (#Hbad : ℝ) / ((D : ℝ) ^ n) := by
      have hsub : univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 1) ⊆
          Hbad ×ˢ (univ : Finset M) := fun ω hω ↦
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbad_imp ω (mem_filter.mp hω).2⟩, mem_univ _⟩
      have hc : (#(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 1)) : ℝ) ≤
          (#Hbad : ℝ) * (Fintype.card M : ℝ) := by
        have hc0 : #(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 1)) ≤
            #Hbad * Fintype.card M :=
          (card_le_card hsub).trans (by rw [card_product, card_univ])
        exact_mod_cast hc0
      have hM : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hΩ : (Fintype.card Ω : ℝ) = ((D : ℝ) ^ n) * (Fintype.card M : ℝ) := by
        simp [Ω, H]
      rw [hΩ]; exact (div_le_div_of_nonneg_right hc (by positivity)).trans
        (le_of_eq (mul_div_mul_right _ _ (ne_of_gt hM)))
    refine hprod_le.trans ?_
    set q : ℝ := (4 * m : ℕ) / (D : ℝ)
    have hq_eq : q = (m : ℝ) / (2 * (B₀ : ℝ)) := by dsimp [q, D]; push_cast; field_simp; ring
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      rw [hq_eq]
      refine (div_le_one (by positivity)).mpr ?_
      have : (m : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
      linarith
    set S := (range (#Wx + 1)).filter (fun k : ℕ ↦ (m : ℝ) / 2 < (k : ℝ) - (#Wx : ℝ) * q)
    have hHbad_sub : Hbad ⊆ univ.filter (fun h : H ↦
        #(Wx.filter (fun i ↦ (h i : ℕ) < 4 * m)) ∈ S) := by
      intro h hh
      have hgt : m < #(Wx.filter (fun i ↦ (h i : ℕ) < 4 * m)) := (mem_filter.mp hh).2
      have hle : #(Wx.filter (fun i ↦ (h i : ℕ) < 4 * m)) ≤ #Wx := card_filter_le _ _
      have hwq : (#Wx : ℝ) * q ≤ (m : ℝ) / 2 := by
        rw [hq_eq, hWx]
        have : (weight x : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hx
        calc
          (weight x : ℝ) * ((m : ℝ) / (2 * (B₀ : ℝ)))
            ≤ (B₀ : ℝ) * ((m : ℝ) / (2 * (B₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (m : ℝ) / 2 := by field_simp
      refine mem_filter.mpr ⟨mem_univ h, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
      have : (m : ℝ) < (#(Wx.filter (fun i ↦ (h i : ℕ) < 4 * m)) : ℝ) := by exact_mod_cast hgt
      linarith
    have hbin := card_map_filter_lt_eq_binomial Wx (show 4 * m ≤ D by omega) (by omega) S
      (fun k hk ↦ by have := mem_range.mp (mem_filter.mp hk).1; omega)
    rw [Fintype.card_fin] at hbin
    have hbern := PaperLib.Probability.sum_choose_bernstein_upper #Wx hq0 hq1
      (θ := (m : ℝ) / 2) (by positivity)
    have hexp_le : Real.exp (-((m : ℝ) / 2) ^ 2 /
        (2 * (#Wx : ℝ) * q * (1 - q) + 2 * ((m : ℝ) / 2) / 3)) ≤ δ := by
      have hwq : (#Wx : ℝ) * q ≤ (m : ℝ) / 2 := by
        rw [hq_eq, hWx]
        calc
          (weight x : ℝ) * ((m : ℝ) / (2 * (B₀ : ℝ)))
            ≤ (B₀ : ℝ) * ((m : ℝ) / (2 * (B₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)
          _ = (m : ℝ) / 2 := by field_simp
      have h1q : 1 - q ≤ 1 := by linarith
      have hden_pos : 0 < 2 * (#Wx : ℝ) * q * (1 - q) + 2 * ((m : ℝ) / 2) / 3 := by
        have : 0 ≤ 2 * (#Wx : ℝ) * q * (1 - q) := mul_nonneg (by positivity) (by linarith)
        linarith [show (0 : ℝ) < (m : ℝ) by positivity]
      have hden_le : 2 * (#Wx : ℝ) * q * (1 - q) + 2 * ((m : ℝ) / 2) / 3 ≤ (4 / 3) * (m : ℝ) := by
        have : (#Wx : ℝ) * q * (1 - q) ≤ (m : ℝ) / 2 := by
          nlinarith [show 0 ≤ (#Wx : ℝ) * q by positivity]
        linarith
      have hrat : (L : ℝ) ≤ ((m : ℝ) / 2) ^ 2 /
          (2 * (#Wx : ℝ) * q * (1 - q) + 2 * ((m : ℝ) / 2) / 3) := by
        have hm_eq : (m : ℝ) = 20 * (L : ℝ) := by dsimp [m]; push_cast; ring
        have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        calc
          (L : ℝ) ≤ (3 / 16) * (m : ℝ) := by rw [hm_eq]; linarith
          _ = ((m : ℝ) / 2) ^ 2 / ((4 / 3) * (m : ℝ)) := by
              have : (m : ℝ) ≠ 0 := by positivity
              field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      calc
        Real.exp (-((m : ℝ) / 2) ^ 2 /
            (2 * (#Wx : ℝ) * q * (1 - q) + 2 * ((m : ℝ) / 2) / 3))
          ≤ Real.exp (-Real.log (16 / δ)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        _ = δ / 16 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
        _ ≤ δ := by linarith
    exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hHbad_sub)
      (by positivity)).trans (hbin.le.trans (hbern.trans hexp_le))
  · -- High-weight accuracy: `32 * B₀ < weight x → Pr[Φ(x) ≠ 0] ≤ δ`
    intro x hx
    rw [ProbPoly.prob_ofUniform]
    set Wx := (univ : Finset (Fin n)).filter (fun i ↦ x i = true)
    obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := exists_subset_card_eq (s := Wx) (show 32 * B₀ ≤ #Wx by
      change 32 * B₀ ≤ weight x; omega)
    let occ (h : H) : Finset (Fin (4 * m)) :=
      univ.filter (fun u ↦ ∃ i ∈ Wx, (h i : ℕ) = u.1)
    set Hsparse := (univ : Finset H).filter (fun h ↦ #(occ h) < 2 * m)
    -- Step A: `Pr_h[#(occ h) < 2 * m] ≤ exp (-4 * m) ≤ δ / 2`
    have hsparse_le : (#Hsparse : ℝ) / ((D : ℝ) ^ n) ≤ δ / 2 := by
      have hcov : Hsparse ⊆ ((univ : Finset (Fin (4 * m))).powersetCard (2 * m)).biUnion
          (fun U ↦ univ.filter (fun h : H ↦
            ∀ i ∈ W₀, ∀ (hlt : (h i : ℕ) < 4 * m), (⟨(h i : ℕ), hlt⟩ : Fin (4 * m)) ∈ U)) := by
        intro h hh
        have hlt : #(occ h) < 2 * m := (mem_filter.mp hh).2
        obtain ⟨U, hocc_U, hU_card⟩ := exists_superset_card_eq (s := occ h) (n := 2 * m)
          (by omega) (by rw [Fintype.card_fin]; omega)
        refine mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨subset_univ U, hU_card⟩,
          mem_filter.mpr ⟨mem_univ h, fun i hi hlt4 ↦
            hocc_U (mem_filter.mpr ⟨mem_univ _, i, hW₀_sub hi, rfl⟩)⟩⟩
      have hU_prob : ∀ U ∈ (univ : Finset (Fin (4 * m))).powersetCard (2 * m),
          (#(univ.filter (fun h : H ↦
            ∀ i ∈ W₀, ∀ (hlt : (h i : ℕ) < 4 * m), (⟨(h i : ℕ), hlt⟩ : Fin (4 * m)) ∈ U)) : ℝ) /
            ((D : ℝ) ^ n) ≤ Real.exp (-8 * (m : ℝ)) := by
        intro U hU
        have hUc : #U = 2 * m := (mem_powersetCard.mp hU).2
        set goodD : Finset (Fin D) :=
          univ.filter (fun d ↦ ∀ (hlt : (d : ℕ) < 4 * m), (⟨(d : ℕ), hlt⟩ : Fin (4 * m)) ∈ U)
        have hgood_card : #goodD = D - 2 * m := by
          have hbad : #(univ.filter (fun d : Fin D ↦ d ∉ goodD)) = 2 * m := by
            rw [show 2 * m = #(univ \ U) by
              rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hUc]; omega]
            refine card_bij (fun d hd ↦ by
                have hng : d ∉ goodD := (mem_filter.mp hd).2
                simp only [goodD, mem_filter, mem_univ, true_and, not_forall] at hng
                exact ⟨d.1, hng.choose⟩)
              (fun d hd ↦ by
                have hng : d ∉ goodD := (mem_filter.mp hd).2
                simp only [goodD, mem_filter, mem_univ, true_and, not_forall] at hng
                exact mem_sdiff.mpr ⟨mem_univ _, hng.choose_spec⟩)
              (fun d₁ _ d₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun u hu ↦ ⟨⟨u.1, lt_of_lt_of_le u.2 (by omega)⟩,
                mem_filter.mpr ⟨mem_univ _, fun hg ↦ (mem_sdiff.mp hu).2
                  ((mem_filter.mp hg).2 u.2)⟩, Fin.ext rfl⟩)
          have hp' := card_filter_add_card_filter_not (s := (univ : Finset (Fin D))) (· ∈ goodD)
          rw [hbad, card_univ, Fintype.card_fin,
            show filter (· ∈ goodD) univ = goodD by ext d; simp] at hp'
          omega
        have hpi : univ.filter (fun h : H ↦
            ∀ i ∈ W₀, ∀ (hlt : (h i : ℕ) < 4 * m), (⟨(h i : ℕ), hlt⟩ : Fin (4 * m)) ∈ U) =
            Fintype.piFinset (fun i : Fin n ↦ if i ∈ W₀ then goodD else univ) := by
          ext h; simp only [mem_filter, mem_univ, true_and]; rw [Fintype.mem_piFinset]
          constructor
          · intro hh i; split_ifs with hi
            · exact mem_filter.mpr ⟨mem_univ _, hh i hi⟩
            · exact mem_univ _
          · intro hh i hi; have := hh i; simp only [hi, ↓reduceIte, goodD, mem_filter] at this
            exact this.2
        have hcard_pi : #(Fintype.piFinset (fun i : Fin n ↦ if i ∈ W₀ then goodD else univ)) =
            (D - 2 * m) ^ #W₀ * D ^ (n - #W₀) := by
          rw [Fintype.card_piFinset, ← prod_filter_mul_prod_filter_not univ (· ∈ W₀)]
          congr 1
          · rw [show filter (· ∈ W₀) univ = W₀ by ext i; simp]
            calc ∏ i ∈ W₀, #(if i ∈ W₀ then goodD else univ)
                = ∏ _i ∈ W₀, (D - 2 * m) := prod_congr rfl fun i hi ↦ by simp [hi, hgood_card]
              _ = (D - 2 * m) ^ #W₀ := by simp
          · rw [show filter (· ∉ W₀) univ = univ \ W₀ by ext i; simp]
            calc ∏ i ∈ univ \ W₀, #(if i ∈ W₀ then goodD else (univ : Finset (Fin D)))
                = ∏ _i ∈ univ \ W₀, D := prod_congr rfl fun i hi ↦ by
                  simp [(mem_sdiff.mp hi).2]
              _ = D ^ (n - #W₀) := by simp [card_sdiff_of_subset (subset_univ W₀)]
        have hW₀_n : #W₀ ≤ n := by simpa using card_le_card (subset_univ W₀)
        rw [hpi, hcard_pi, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          show (D : ℝ) ^ n = (D : ℝ) ^ #W₀ * (D : ℝ) ^ (n - #W₀) by
            rw [← pow_add, Nat.add_sub_of_le hW₀_n],
          mul_div_mul_right _ _ (by positivity), ← div_pow, hW₀_card]
        have hstep : ((D - 2 * m : ℕ) : ℝ) / (D : ℝ) ≤ Real.exp (-(m : ℝ) / (4 * (B₀ : ℝ))) := by
          have heq : ((D - 2 * m : ℕ) : ℝ) / (D : ℝ) = 1 - (m : ℝ) / (4 * (B₀ : ℝ)) := by
            rw [Nat.cast_sub (by omega), sub_div, div_self (by positivity)]
            congr 1; dsimp [D]; push_cast; field_simp; ring
          rw [heq, neg_div]
          have hexp1 := Real.add_one_le_exp (-((m : ℝ) / (4 * (B₀ : ℝ))))
          linarith only [hexp1]
        calc
          (((D - 2 * m : ℕ) : ℝ) / (D : ℝ)) ^ (32 * B₀)
            ≤ (Real.exp (-(m : ℝ) / (4 * (B₀ : ℝ)))) ^ (32 * B₀) :=
              pow_le_pow_left₀ (by positivity) hstep _
          _ = Real.exp (-8 * (m : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
      have hbinom : ((4 * m).choose (2 * m) : ℝ) ≤ Real.exp (4 * (m : ℝ)) := by
        have h2 : ((4 * m).choose (2 * m) : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by
          rw [← show (∑ k ∈ range (4 * m + 1), ((4 * m).choose k : ℝ)) = (2 : ℝ) ^ (4 * m) from
            by exact_mod_cast Nat.sum_range_choose (4 * m)]
          exact single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_range.mpr (by omega))
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((pow_le_pow_left₀ (by norm_num) h2e _).trans
          (by rw [← Real.exp_nat_mul]; push_cast; simp))
      calc
        (#Hsparse : ℝ) / ((D : ℝ) ^ n)
          ≤ ∑ U ∈ (univ : Finset (Fin (4 * m))).powersetCard (2 * m),
              (#(univ.filter (fun h : H ↦
                ∀ i ∈ W₀, ∀ (hlt : (h i : ℕ) < 4 * m),
                  (⟨(h i : ℕ), hlt⟩ : Fin (4 * m)) ∈ U)) : ℝ) / ((D : ℝ) ^ n) := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast (card_le_card hcov).trans card_biUnion_le) (by positivity)
        _ ≤ ((4 * m).choose (2 * m) : ℝ) * Real.exp (-8 * (m : ℝ)) := by
            calc _ ≤ ∑ _U ∈ (univ : Finset (Fin (4 * m))).powersetCard (2 * m),
                    Real.exp (-8 * (m : ℝ)) := sum_le_sum hU_prob
              _ = _ := by simp [card_powersetCard]
        _ ≤ Real.exp (4 * (m : ℝ)) * Real.exp (-8 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hbinom (Real.exp_nonneg _)
        _ = Real.exp (-4 * (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-Real.log (16 / δ)) := Real.exp_le_exp.mpr (by
            have hm_r : (m : ℝ) = 20 * (L : ℝ) := by dsimp [m]; push_cast; ring
            have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            linarith)
        _ = δ / 16 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
        _ ≤ δ / 2 := by linarith
    -- Step B: For any fixed `h` with `2 * m ≤ #(occ h)`, `Pr_{mask}[weight(fired) ≤ m] ≤ δ / 2`
    have hmask_le : ∀ h : H, 2 * m ≤ #(occ h) →
        (#((univ : Finset M).filter (fun mask ↦ weight (fired (h, mask) x) ≤ m)) : ℝ) /
          (Fintype.card M : ℝ) ≤ δ / 2 := by
      intro h hocc
      obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := exists_subset_card_eq hocc
      have hwit_ex : ∀ u : Fin (4 * m), u ∈ U₀ → ∃ i ∈ Wx, (h i : ℕ) = u.1 :=
        fun u hu ↦ (mem_filter.mp (hU₀_sub hu)).2
      let wit (u : Fin (4 * m)) : Fin n :=
        if hu : u ∈ U₀ then (hwit_ex u hu).choose else ⟨0, by
          have : W₀.Nonempty := card_pos.mp (by rw [hW₀_card]; omega)
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) this.choose.2⟩
      have hwit_spec : ∀ u ∈ U₀, wit u ∈ Wx ∧ (h (wit u) : ℕ) = u.1 := fun u hu ↦ by
        simp only [wit, hu, ↓reduceDIte]; exact (hwit_ex u hu).choose_spec
      have hwit_inj : Set.InjOn wit (U₀ : Set (Fin (4 * m))) := fun u₁ h₁ u₂ h₂ heq ↦
        Fin.ext ((hwit_spec u₁ h₁).2.symm.trans (heq ▸ (hwit_spec u₂ h₂).2))
      have hcov_M : (univ : Finset M).filter (fun mask ↦ weight (fired (h, mask) x) ≤ m) ⊆
          (U₀.powersetCard m).biUnion (fun V ↦
            univ.filter (fun mask : M ↦ ∀ u ∈ V, fired (h, mask) x u = false)) := by
        intro mask hmk
        have hle : #(U₀.filter (fun u ↦ fired (h, mask) x u = true)) ≤ m :=
          (card_le_card (filter_subset_filter _ (subset_univ U₀))).trans (mem_filter.mp hmk).2
        have hge : m ≤ #(U₀.filter (fun u ↦ fired (h, mask) x u = false)) := by
          have hp' := card_filter_add_card_filter_not (s := U₀)
            (fun u ↦ fired (h, mask) x u = true)
          have hc : U₀.filter (fun u ↦ ¬(fired (h, mask) x u = true)) =
              U₀.filter (fun u ↦ fired (h, mask) x u = false) := by
            ext u; cases fired (h, mask) x u <;> simp
          rw [hc, hU₀_card] at hp'; omega
        obtain ⟨V, hV_sub, hV_card⟩ := exists_subset_card_eq hge
        exact mem_biUnion.mpr ⟨V, mem_powersetCard.mpr
          ⟨hV_sub.trans (filter_subset _ _), hV_card⟩,
          mem_filter.mpr ⟨mem_univ mask, fun u hu ↦ (mem_filter.mp (hV_sub hu)).2⟩⟩
      -- For fixed `V ⊆ U₀` of size `m`, pivoting on `(mask v (wit u))` leaves `≤ 1` bad fiber
      have hV_card : ∀ V ∈ U₀.powersetCard m,
          (#((univ : Finset M).filter (fun mask ↦ ∀ u ∈ V, fired (h, mask) x u = false)) : ℝ) ≤
            (Fintype.card M : ℝ) / ((2 : ℝ) ^ (5 * m)) := by
        intro V hV
        obtain ⟨hVU, hVc⟩ := mem_powersetCard.mp hV
        set S_piv : Finset (Fin n) := V.image wit
        have hSpiv_c : #S_piv = m := by
          rw [card_image_of_injOn (hwit_inj.mono (coe_subset.mpr hVU)), hVc]
        let rest (mask : M) : Fin 5 → {i : Fin n // i ∉ S_piv} → Bool := fun v j ↦ mask v j.1
        set Bad := (univ : Finset M).filter (fun mask ↦ ∀ u ∈ V, fired (h, mask) x u = false)
        have hsubsingleton : ∀ r : Fin 5 → {i : Fin n // i ∉ S_piv} → Bool,
            #(Bad.filter (fun mask ↦ rest mask = r)) ≤ 1 := by
          intro r
          refine card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
          obtain ⟨hm₁B, hr₁⟩ := mem_filter.mp hm₁
          obtain ⟨hm₂B, hr₂⟩ := mem_filter.mp hm₂
          funext v i
          by_cases hi : i ∈ S_piv
          · obtain ⟨u, huV, rfl⟩ := mem_image.mp hi
            have hf₁ : (bucketCnt h m₁ x u v : ZMod p) = 0 := by
              have := (mem_filter.mp hm₁B).2 u huV
              simp only [fired, decide_eq_false_iff_not, not_exists, not_not] at this
              exact this v
            have hf₂ : (bucketCnt h m₂ x u v : ZMod p) = 0 := by
              have := (mem_filter.mp hm₂B).2 u huV
              simp only [fired, decide_eq_false_iff_not, not_exists, not_not] at this
              exact this v
            -- Outside `wit u`, every `j` with `h j = u` has `j ∉ S_piv`, so `m₁ v j = m₂ v j`
            have hrest_eq : ∀ j : Fin n, j ≠ wit u → (h j : ℕ) = u.1 → m₁ v j = m₂ v j := by
              intro j hjne hju
              have hjn : j ∉ S_piv := by
                intro hmem; obtain ⟨u', hu'V, rfl⟩ := mem_image.mp hmem
                have huu' : u' = u := Fin.ext ((hwit_spec u' (hVU hu'V)).2.symm.trans hju)
                exact hjne (congrArg wit huu')
              have h1 := congrFun (congrFun hr₁ v) ⟨j, hjn⟩
              have h2 := congrFun (congrFun hr₂ v) ⟨j, hjn⟩
              exact h1.trans h2.symm
            set base := #(univ.filter (fun j : Fin n ↦
              j ≠ wit u ∧ x j = true ∧ (h j : ℕ) = u.1 ∧ m₁ v j = true))
            have hcnt_split : ∀ mk : M, (∀ j, j ≠ wit u → (h j : ℕ) = u.1 → mk v j = m₁ v j) →
                bucketCnt h mk x u v = base + (if mk v (wit u) then 1 else 0) := by
              intro mk hmk
              obtain ⟨hwx, hwu⟩ := hwit_spec u (hVU huV)
              have hx1 : x (wit u) = true := (mem_filter.mp hwx).2
              dsimp [bucketCnt]
              rw [← card_filter_add_card_filter_not
                (s := univ.filter (fun j : Fin n ↦ x j = true ∧ (h j : ℕ) = u.1 ∧ mk v j = true))
                (fun j ↦ j ≠ wit u)]
              congr 1
              · congr 1; ext j
                simp only [mem_filter, mem_univ, true_and]
                constructor
                · rintro ⟨⟨hxj, hhj, hmj⟩, hne⟩
                  exact ⟨hne, hxj, hhj, hmk j hne hhj ▸ hmj⟩
                · rintro ⟨hne, hxj, hhj, hmj⟩
                  exact ⟨⟨hxj, hhj, (hmk j hne hhj).symm ▸ hmj⟩, hne⟩
              · by_cases hb : mk v (wit u) = true
                · have : filter (fun j ↦ ¬j ≠ wit u)
                      (filter (fun j ↦ x j = true ∧ (h j : ℕ) = u.1 ∧ mk v j = true) univ) =
                      {wit u} := by ext j; simp only [mem_filter, mem_univ, true_and, not_not,
                        mem_singleton]; exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ ⟨hx1, hwu, hb⟩, h'⟩⟩
                  rw [this]; simp [hb]
                · have : filter (fun j ↦ ¬j ≠ wit u)
                      (filter (fun j ↦ x j = true ∧ (h j : ℕ) = u.1 ∧ mk v j = true) univ) = ∅ := by
                    ext j; simp only [mem_filter, mem_univ, true_and, not_not, notMem_empty,
                      iff_false, not_and]; intro h1 h2; subst h2; exact hb h1.2.2
                  rw [this]; simp [hb]
            have hc₁ := hcnt_split m₁ fun _ _ _ ↦ rfl
            have hc₂ := hcnt_split m₂ fun j h1 h2 ↦ (hrest_eq j h1 h2).symm
            rw [hc₁] at hf₁; rw [hc₂] at hf₂
            cases hb₁ : m₁ v (wit u) <;> cases hb₂ : m₂ v (wit u)
            · rfl
            · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, add_zero,
                Nat.cast_add, Nat.cast_one] at hf₁ hf₂
              rw [hf₁, zero_add] at hf₂; exact (one_ne_zero hf₂).elim
            · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, add_zero,
                Nat.cast_add, Nat.cast_one] at hf₁ hf₂
              rw [hf₂, zero_add] at hf₁; exact (one_ne_zero hf₁).elim
            · rfl
          · exact (congrFun (congrFun hr₁ v) ⟨i, hi⟩).trans
              (congrFun (congrFun hr₂ v) ⟨i, hi⟩).symm
        have hBad_le : #Bad ≤ Fintype.card (Fin 5 → {i : Fin n // i ∉ S_piv} → Bool) := by
          rw [card_eq_sum_card_fiberwise (f := rest) (t := univ) (fun _ _ ↦ mem_univ _)]
          exact (sum_le_sum fun r _ ↦ hsubsingleton r).trans (by simp)
        have hcard_rest : Fintype.card M =
            Fintype.card (Fin 5 → {i : Fin n // i ∉ S_piv} → Bool) * 2 ^ (5 * m) := by
          have hc : Fintype.card {i : Fin n // i ∉ S_piv} = n - m := by
            have hc0 : Fintype.card {i : Fin n // i ∉ S_piv} = #(univ \ S_piv) := by
              convert Fintype.card_ofFinset (p := {i : Fin n | i ∉ S_piv}) (univ \ S_piv)
                fun i ↦ by simp
            rw [hc0, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSpiv_c]
          have hmn : m ≤ n := by rw [← hSpiv_c]; simpa using card_le_card (subset_univ S_piv)
          simp only [M, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hc, ← pow_mul,
            ← pow_add]
          congr 1; omega
        rw [hcard_rest, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_div_cancel_right₀ _ (by positivity)]
        exact_mod_cast hBad_le
      have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      calc
        (#((univ : Finset M).filter (fun mask ↦ weight (fired (h, mask) x) ≤ m)) : ℝ) /
            (Fintype.card M : ℝ)
          ≤ (∑ V ∈ U₀.powersetCard m,
              (#((univ : Finset M).filter
                (fun mask ↦ ∀ u ∈ V, fired (h, mask) x u = false)) : ℝ)) /
              (Fintype.card M : ℝ) :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast (card_le_card hcov_M).trans card_biUnion_le) hM_pos.le
        _ ≤ (((2 * m).choose m : ℝ) * ((Fintype.card M : ℝ) / ((2 : ℝ) ^ (5 * m)))) /
              (Fintype.card M : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hM_pos.le
            calc _ ≤ ∑ _V ∈ U₀.powersetCard m, (Fintype.card M : ℝ) / ((2 : ℝ) ^ (5 * m)) :=
                    sum_le_sum hV_card
              _ = _ := by simp [card_powersetCard, hU₀_card]
        _ = ((2 * m).choose m : ℝ) / ((2 : ℝ) ^ (5 * m)) := by field_simp
        _ ≤ (2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ (5 * m)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [← show (∑ k ∈ range (2 * m + 1), ((2 * m).choose k : ℝ)) = (2 : ℝ) ^ (2 * m) from
              by exact_mod_cast Nat.sum_range_choose (2 * m)]
            exact single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_range.mpr (by omega))
        _ = 1 / ((2 : ℝ) ^ (3 * m)) := by
            rw [show 5 * m = 2 * m + 3 * m by omega, pow_add,
              div_mul_eq_div_div, div_self (by positivity)]
        _ ≤ Real.exp (-Real.log (16 / δ)) := by
            rw [Real.exp_neg, inv_eq_one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            calc
              Real.exp (Real.log (16 / δ)) ≤ Real.exp (L : ℝ) := Real.exp_le_exp.mpr hL_ge_log
              _ ≤ (4 : ℝ) ^ L := by
                  rw [show Real.exp (L : ℝ) = (Real.exp 1) ^ L by
                    rw [← Real.exp_nat_mul, mul_one]]
                  exact pow_le_pow_left₀ (Real.exp_nonneg 1)
                    (Real.exp_one_lt_d9.le.trans (by norm_num)) L
              _ = (2 : ℝ) ^ (2 * L) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
              _ ≤ (2 : ℝ) ^ (3 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; linarith
    -- Combine Step A and Step B
    have hΩ : (Fintype.card Ω : ℝ) = ((D : ℝ) ^ n) * (Fintype.card M : ℝ) := by simp [Ω, H]
    have hsplit : (#(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 0)) : ℝ) ≤
        (#Hsparse : ℝ) * (Fintype.card M : ℝ) +
          ((D : ℝ) ^ n) * ((δ / 2) * (Fintype.card M : ℝ)) := by
      have hbad : ∀ ω : Ω, evalBitString (polyFn ω) x ≠ 0 → weight (fired ω x) ≤ m := by
        intro ω hne; rw [hpoly_eval] at hne
        by_cases h : weight (fired ω x) ≤ m
        · exact h
        · simp [h] at hne
      calc
        (#(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 0)) : ℝ)
          ≤ ∑ h : H, (#((univ : Finset M).filter
              (fun mask ↦ weight (fired (h, mask) x) ≤ m)) : ℝ) := by
            have h1 : #(univ.filter (fun ω : Ω ↦ weight (fired ω x) ≤ m)) =
                ∑ h : H, #((univ : Finset M).filter (fun mask ↦ weight (fired (h, mask) x) ≤
                  m)) := by
              rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
              exact sum_congr rfl fun h _ ↦ by rw [← sum_filter, card_eq_sum_ones]
            exact_mod_cast (card_le_card fun ω hω ↦
              mem_filter.mpr ⟨mem_univ ω, hbad ω (mem_filter.mp hω).2⟩).trans h1.le
        _ = (∑ h ∈ Hsparse, (#((univ : Finset M).filter
              (fun mask ↦ weight (fired (h, mask) x) ≤ m)) : ℝ)) +
            (∑ h ∈ univ.filter (fun h : H ↦ ¬(#(occ h) < 2 * m)),
              (#((univ : Finset M).filter (fun mask ↦ weight (fired (h, mask) x) ≤ m)) : ℝ)) :=
            (sum_filter_add_sum_filter_not univ (fun h : H ↦ #(occ h) < 2 * m) _).symm
        _ ≤ (#Hsparse : ℝ) * (Fintype.card M : ℝ) +
            ((D : ℝ) ^ n) * ((δ / 2) * (Fintype.card M : ℝ)) := by
            refine add_le_add ?_ ?_
            · calc _ ≤ ∑ _h ∈ Hsparse, (Fintype.card M : ℝ) := sum_le_sum fun h _ ↦ by
                      exact_mod_cast (card_filter_le (univ : Finset M) _).trans (by simp)
                _ = _ := by simp
            · calc _ ≤ ∑ _h ∈ univ.filter (fun h : H ↦ ¬(#(occ h) < 2 * m)),
                      (δ / 2) * (Fintype.card M : ℝ) := sum_le_sum fun h hh ↦
                      (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp
                        (hmask_le h (not_lt.mp (mem_filter.mp hh).2))
                _ ≤ ((D : ℝ) ^ n) * ((δ / 2) * (Fintype.card M : ℝ)) := by
                    simp only [sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast (card_filter_le (univ : Finset H) _).trans (by simp [H])
    have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hDn_pos : (0 : ℝ) < (D : ℝ) ^ n := by positivity
    rw [hΩ]
    calc
      (#(univ.filter (fun ω : Ω ↦ evalBitString (polyFn ω) x ≠ 0)) : ℝ) /
          (((D : ℝ) ^ n) * (Fintype.card M : ℝ))
        ≤ (#Hsparse : ℝ) / ((D : ℝ) ^ n) + δ / 2 := by
          refine (div_le_div_of_nonneg_right hsplit (by positivity)).trans (le_of_eq ?_)
          field_simp
      _ ≤ δ := by linarith

/-! ### Part 2: Graded recursive threshold family and low-weight symmetric approximation -/

/-- Graded error exponent `K^{7/8} (max(Δ, √(B K)) / √B)^{1/4}` for recursive thresholds. -/
@[expose] noncomputable def gradedPsi (K : ℝ) (B : ℕ) (Δ : ℝ) : ℝ :=
  K ^ (7 / 8 : ℝ) * (max Δ (Real.sqrt ((B : ℝ) * K)) / Real.sqrt (B : ℝ)) ^ (1 / 4 : ℝ)

/-- Graded pointwise error bound `(1 / 200) exp (-gradedPsi K B Δ)`. -/
@[expose] noncomputable def gradedErr (K : ℝ) (B : ℕ) (Δ : ℝ) : ℝ :=
  (1 / 200) * Real.exp (-gradedPsi K B Δ)

/-- Uniform lower bound `K ≤ gradedPsi K B Δ` for every gap `Δ`. -/
theorem gradedPsi_ge_K {K : ℝ} (hK : 0 < K) {B : ℕ} (hB : 1 ≤ B) (Δ : ℝ) :
    K ≤ gradedPsi K B Δ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold gradedPsi
  have h1 : Real.sqrt K ≤ max Δ (Real.sqrt ((B : ℝ) * K)) / Real.sqrt (B : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hB_pos), ← Real.sqrt_mul hK.le, mul_comm]
    exact le_max_right _ _
  calc
    K = K ^ (7 / 8 : ℝ) * (K ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hK.le, ← Real.rpow_add hK]; norm_num
    _ = K ^ (7 / 8 : ℝ) * (Real.sqrt K) ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.sqrt_nonneg K) h1 (by norm_num)) (by positivity)

theorem gradedPsi_ge_of_le {K : ℝ} (hK : 0 ≤ K) {B : ℕ} {Δ u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Δ) :
    K ^ (7 / 8 : ℝ) * (u / Real.sqrt (B : ℝ)) ^ (1 / 4 : ℝ) ≤ gradedPsi K B Δ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hu0 (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right (hu.trans (le_max_left _ _)) (Real.sqrt_nonneg _)) (by norm_num))
    (Real.rpow_nonneg hK _)

theorem gradedErr_le_of_le_gradedPsi {K : ℝ} {B : ℕ} {Δ u : ℝ} (hu : u ≤ gradedPsi K B Δ) :
    gradedErr K B Δ ≤ (1 / 200) * Real.exp (-u) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu)) (by norm_num)

/-- Subsampling recurrence and Bernstein domination for `gradedPsi` in the far-gap regime. -/
private lemma gradedPsi_far_bounds {K Δ ρ θ : ℝ} {B B' : ℕ}
    (hK : 1000 ≤ K) (hB : 1 ≤ B) (hB'_pos : 1 ≤ B') (hB'_hi : (B' : ℝ) ≤ (B : ℝ) / 961)
    (hΔ_S : 16384 * Real.sqrt ((B : ℝ) * K) < Δ) (hρ_lo : 1 / 2048 ≤ ρ)
    (hθ : θ = ρ * Δ / 4) :
    gradedPsi K B Δ / 5 ≤ gradedPsi K B' (Δ / 10240) ∧
      gradedPsi K B Δ ≤ 300 * θ ^ 2 / (B : ℝ) := by
  have hK_pos : 0 < K := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set S := Real.sqrt ((B : ℝ) * K)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ_S
  have hmax1 : max Δ S = Δ := max_eq_left (by linarith only [hΔ_S, hS_nn])
  refine ⟨?_, ?_⟩
  · unfold gradedPsi; rw [hmax1, mul_div_assoc]
    have hsB' : Real.sqrt (B' : ℝ) ≤ Real.sqrt (B : ℝ) / 31 := by
      rw [show Real.sqrt (B : ℝ) / 31 = Real.sqrt ((B : ℝ) / 961) by
        rw [Real.sqrt_div hB_pos.le, show Real.sqrt 961 = 31 by
          rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
      exact Real.sqrt_le_sqrt hB'_hi
    have hrat : (1 / 625 : ℝ) * (Δ / Real.sqrt (B : ℝ)) ≤
        max (Δ / 10240) (Real.sqrt ((B' : ℝ) * K)) / Real.sqrt (B' : ℝ) :=
      calc (1 / 625 : ℝ) * (Δ / Real.sqrt (B : ℝ))
          ≤ (31 / 10240) * (Δ / Real.sqrt (B : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (Δ / 10240) / (Real.sqrt (B : ℝ) / 31) := by ring
        _ ≤ (Δ / 10240) / Real.sqrt (B' : ℝ) := div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB'_pos)) hsB'
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h15 : (1 / 625 : ℝ) ^ (1 / 4 : ℝ) = 1 / 5 := by
      rw [show (1 / 625 : ℝ) = (1 / 5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc (Δ / Real.sqrt (B : ℝ)) ^ (1 / 4 : ℝ) / 5
        = ((1 / 625 : ℝ) * (Δ / Real.sqrt (B : ℝ))) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), h15]; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hrat (by norm_num)
  · unfold gradedPsi; rw [hmax1]
    set X := Δ / Real.sqrt (B : ℝ)
    have hX_ge : 16384 * Real.sqrt K ≤ X := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hB_pos), show 16384 * Real.sqrt K * Real.sqrt (B : ℝ) =
        16384 * S by dsimp [S]; rw [Real.sqrt_mul hB_pos.le]; ring]; exact hΔ_S.le
    have hθ_lo : Δ / 8192 ≤ θ := by rw [hθ]; nlinarith
    have hθ_X : (1 / 230000 : ℝ) * X ^ 2 ≤ 300 * θ ^ 2 / (B : ℝ) := by
      rw [show X ^ 2 = Δ ^ 2 / (B : ℝ) by dsimp [X]; rw [div_pow, Real.sq_sqrt hB_pos.le],
        ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hB_pos.le
      have hθ2 : (Δ / 8192) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) hθ_lo 2
      linarith [show (1 / 230000 : ℝ) * Δ ^ 2 ≤ 300 * (Δ / 8192) ^ 2 by nlinarith [sq_nonneg Δ]]
    refine le_trans ?_ hθ_X
    have hX7 : (230000 : ℝ) ^ 4 * K ^ (7 / 2 : ℝ) ≤ X ^ 7 :=
      calc (230000 : ℝ) ^ 4 * K ^ (7 / 2 : ℝ) ≤ (16384 : ℝ) ^ 7 * (Real.sqrt K) ^ 7 :=
            mul_le_mul (by norm_num) (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul hK_pos.le]; norm_num) (by positivity) (by norm_num)
        _ ≤ X ^ 7 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hX_ge 7
    have hpow4 : (230000 * K ^ (7 / 8 : ℝ) * X ^ (1 / 4 : ℝ)) ^ 4 ≤ (X ^ 2) ^ 4 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK_pos.le,
        ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul (by positivity),
        show (7 / 8 : ℝ) * (4 : ℕ) = 7 / 2 by norm_num,
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
        show (X ^ 2) ^ 4 = X ^ 7 * X by ring]
      exact mul_le_mul_of_nonneg_right hX7 (by positivity)
    linarith [le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) hpow4]

/-- Bernstein tail bound for subsampling `m` coordinates from a vector of weight `w ≤ 2 B`. -/
private lemma subsample_weight_tail {n m B : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hρ_hi : (m : ℝ) / (n : ℝ) ≤ 1 / 2047) {x : BitString n} (hx : weight x ≤ 2 * B)
    (hθ0 : 0 < θ) (hθB : θ ≤ (B : ℝ) / 4000) :
    (#((univ : Finset (Fin m → Fin n)).filter
        (fun σ ↦ θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ((m : ℝ) / n) * (weight x : ℝ)|)) : ℝ) /
      ((n : ℝ) ^ m) ≤ 2 * Real.exp (-300 * θ ^ 2 / (B : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hraw := PaperLib.Probability.card_sample_abs_weight_sub_gt_le x m hθ0
  simp only [Fintype.card_fin,
    show (m : ℝ) * ((weight x : ℝ) / (n : ℝ)) = ((m : ℝ) / n) * (weight x : ℝ) by ring] at hraw
  refine hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  set qx : ℝ := (weight x : ℝ) / (n : ℝ)
  have hqx1 : qx ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast weight_le_dim x)
  have hmq : (m : ℝ) * qx ≤ (B : ℝ) / 1000 :=
    calc (m : ℝ) * qx = ((m : ℝ) / n) * (weight x : ℝ) := by dsimp [qx]; ring
      _ ≤ (1 / 2047) * (2 * (B : ℝ)) := mul_le_mul hρ_hi (by exact_mod_cast hx)
          (Nat.cast_nonneg _) (by norm_num)
      _ ≤ (B : ℝ) / 1000 := by linarith
  have hden_pos : 0 < 2 * (m : ℝ) * qx * (1 - qx) + 2 * θ / 3 := by
    have : 0 ≤ 2 * (m : ℝ) * qx * (1 - qx) := mul_nonneg (by positivity) (by linarith); linarith
  have hden_le : 2 * (m : ℝ) * qx * (1 - qx) + 2 * θ / 3 ≤ (B : ℝ) / 300 := by
    have hqx0 : 0 ≤ qx := by positivity
    have h1 : 2 * (m : ℝ) * qx * (1 - qx) ≤ 2 * ((m : ℝ) * qx) := by
      rw [mul_assoc 2]; exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  rw [neg_div, show -300 * θ ^ 2 / (B : ℝ) = -(θ ^ 2 / ((B : ℝ) / 300)) by field_simp,
    neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg θ) hden_pos hden_le

/-- Recursive subsampling + Alman–Williams interpolation + `Maj_{25}` amplification constructing
graded probabilistic thresholds of degree `≤ 5 · 10^6 · √(B K)` on `{x ∈ {0, 1}^n | |x| ≤ 2 B}`. -/
theorem exists_graded_threshold_probPoly (F : Type*) [Field F] {K : ℝ} (hK : 1000 ≤ K) :
    ∀ B : ℕ, 1 ≤ B → ∀ (n k : ℕ), k ≤ 2 * B →
      ∃ T : ProbPoly F n,
        (T.degree : ℝ) ≤ 5000000 * Real.sqrt ((B : ℝ) * K) ∧
        ∀ x : BitString n, weight x ≤ 2 * B →
          T.prob (fun P ↦ evalBitString P x ≠ if k ≤ weight x then 1 else 0) ≤
            gradedErr K B |(weight x : ℝ) - (k : ℝ)| := by
  classical
  have hK_pos : 0 < K := by linarith
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro hB n k hk
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    set S := Real.sqrt ((B : ℝ) * K)
    have hS_ge31 : (31 : ℝ) ≤ S := by
      rw [show (31 : ℝ) = Real.sqrt 961 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      have h1B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      exact Real.sqrt_le_sqrt (by nlinarith)
    -- Base case 1: `(B : ℝ) ≤ 10^{10} * K` (deterministic Alman-Williams on `[0, 2 B]`)
    by_cases hB_small : (B : ℝ) ≤ 10000000000 * K
    · obtain ⟨Q, _, hQd, hQev⟩ :=
        exists_multilinear_interp_interval F n 0 (2 * B) (fun w ↦ decide (k ≤ w))
      have hdeg : (Q.totalDegree : ℝ) ≤ 5000000 * S := by
        have h2B : (2 * (B : ℝ)) ≤ 200000 * S := by
          rw [show 200000 * S = Real.sqrt (40000000000 * ((B : ℝ) * K)) by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 40000000000 = 200000 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (B : ℝ))]
          exact Real.sqrt_le_sqrt (by nlinarith)
        calc (Q.totalDegree : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hQd
          _ ≤ 5000000 * S := by linarith
      refine ⟨ProbPoly.ofUniform (fun _ : Unit ↦ Q),
        (by exact_mod_cast ProbPoly.degree_ofUniform_le _ fun _ ↦ le_rfl :
          _ ≤ (Q.totalDegree : ℝ)).trans hdeg, fun x hx ↦ ?_⟩
      have hev : evalBitString Q x = if k ≤ weight x then 1 else 0 := by
        simpa [bitVal] using hQev x (Nat.zero_le _) (by simpa using hx)
      simpa [ProbPoly.prob_ofUniform, hev] using
        (show 0 ≤ gradedErr K B |(weight x : ℝ) - (k : ℝ)| by unfold gradedErr; positivity)
    -- Base case 2: `n ≤ 5,000,000` (deterministic multilinear extension)
    by_cases hn_small : n ≤ 5000000
    · obtain ⟨P, hPd, hPapp⟩ := exists_exact_probPoly (R := F) (thr n k) (ε := 0) le_rfl
      refine ⟨P, (by exact_mod_cast hPd.trans hn_small : (P.degree : ℝ) ≤ 5000000).trans
        (by linarith), fun x _ ↦ ?_⟩
      have h0 : P.prob (fun Q ↦ evalBitString Q x ≠ bitVal F (thr n k x)) ≤ 0 := hPapp x
      rw [bitVal_thr] at h0
      exact h0.trans (by unfold gradedErr; positivity)
    -- Inductive step: `B > 10^{10} K ≥ 10^{13}` and `n > 5,000,000`
    have hB_gt : 10000000000 * K < (B : ℝ) := not_le.mp hB_small
    have hn_gt : 5000000 < n := not_le.mp hn_small
    have hS_lt_B : 100000 * S < (B : ℝ) := by
      have : (100000 * S) ^ 2 < (B : ℝ) ^ 2 := by
        rw [mul_pow, show S ^ 2 = (B : ℝ) * K from Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((B : ℝ) * K)]
    have hB_big : 100000000000 < B := by
      exact_mod_cast (show (100000000000 : ℝ) < (B : ℝ) by nlinarith)
    set m := (n + 2047) / 2048
    have hm_pos : 1 ≤ m := by omega
    set ρ : ℝ := (m : ℝ) / (n : ℝ)
    have hρ_lo : 1 / 2048 ≤ ρ := by
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega)), one_mul]
      exact_mod_cast (show n ≤ m * 2048 by omega)
    have hρ_hi : ρ ≤ 1 / 2047 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num), one_mul]
      exact_mod_cast (show m * 2047 ≤ n by omega)
    set B' := (B + 1023) / 1024
    have hB'_pos : 1 ≤ B' := by omega
    have hB'_lt : B' < B := by omega
    have hB'_lo : (B : ℝ) / 1024 ≤ (B' : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show B ≤ B' * 1024 by omega)
    have hB'_hi : (B' : ℝ) ≤ (B : ℝ) / 961 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (show B' * 961 ≤ B by omega)
    set h := Nat.ceil (8192 * S)
    have hh_lo : 8192 * S ≤ (h : ℝ) := Nat.le_ceil _
    have hh_hi : (h : ℝ) < 8192 * S + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh_hi' : (h : ℝ) ≤ 8193 * S := by linarith
    have hh_B : 10 * (h : ℝ) ≤ (B : ℝ) := by linarith
    set km := if h ≤ k then Nat.floor (ρ * ((k - h : ℕ) : ℝ)) else 0
    set kp := Nat.ceil (ρ * ((k + h : ℕ) : ℝ))
    have hkp_le : kp ≤ 2 * B' := by
      have h1 : ρ * ((k + h : ℕ) : ℝ) < (2 * B' : ℕ) := by
        have hk_r : (k : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hk
        push_cast
        calc ρ * ((k : ℝ) + (h : ℝ)) ≤ (1 / 2047) * (21 / 10 * (B : ℝ)) :=
              mul_le_mul hρ_hi (by linarith) (by positivity) (by norm_num)
          _ < 2 * ((B : ℝ) / 1024) := by linarith
          _ ≤ 2 * (B' : ℝ) := by linarith
      exact Nat.ceil_le.mpr h1.le
    have hkm_le_kp : km ≤ kp := by
      dsimp [km]; split_ifs with hhk
      · have hle : ρ * ((k - h : ℕ) : ℝ) ≤ ρ * ((k + h : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (show k - h ≤ k + h by omega))
            (by positivity)
        exact_mod_cast (Nat.floor_le (by positivity)).trans (hle.trans (Nat.le_ceil _))
      · exact Nat.zero_le _
    obtain ⟨Tm, hTm_deg, hTm_err⟩ := ih B' hB'_lt hB'_pos m km (hkm_le_kp.trans hkp_le)
    obtain ⟨Tp, hTp_deg, hTp_err⟩ := ih B' hB'_lt hB'_pos m kp hkp_le
    obtain ⟨Ak, _, hAk_deg, hAk_eval⟩ :=
      exists_multilinear_interp_interval F n (k - 2 * h) (4 * h) (fun w ↦ decide (k ≤ w))
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let SuppPair := Tm.dist.support × Tp.dist.support
    let Ω := (Fin m → Fin n) × SuppPair
    let wΩ (ω : Ω) : ℝ := (Tm.dist ω.2.1.1 * Tp.dist ω.2.2.1) / ((n : ℝ) ^ m)
    have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (by omega)) m
    have hwΩ : ∀ ω : Ω, 0 ≤ wΩ ω := fun ω ↦
      div_nonneg (mul_nonneg (Tm.weight_nonneg _) (Tp.weight_nonneg _)) hnm_pos.le
    have hm1_sum : ∑ q₁ : Tm.dist.support, Tm.dist q₁.1 = 1 :=
      (sum_attach Tm.dist.support (fun Q ↦ Tm.dist Q)).trans Tm.sum_eq_one
    have hp1_sum : ∑ q₂ : Tp.dist.support, Tp.dist q₂.1 = 1 :=
      (sum_attach Tp.dist.support (fun Q ↦ Tp.dist Q)).trans Tp.sum_eq_one
    have hpair_sum : ∑ p : SuppPair, Tm.dist p.1.1 * Tp.dist p.2.1 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, hp1_sum, mul_one]
      exact hm1_sum
    have hsumΩ : ∑ ω : Ω, wΩ ω = 1 := by
      dsimp [wΩ]
      rw [Fintype.sum_prod_type]
      simp [← Finset.sum_div, hpair_sum, hnm_pos.ne']
    let trialPoly (ω : Ω) : MvPolynomial (Fin n) F :=
      rename ω.1 ω.2.2.1 + (rename ω.1 ω.2.1.1 - rename ω.1 ω.2.2.1) * Ak
    set P₀ := ProbPoly.ofFinDist wΩ hwΩ hsumΩ trialPoly
    set T := P₀.majorityAmplify 12
    -- Degree bound: `25 * (5000000 / 31 + 4 * 8193) = 4,851,558 ≤ 5,000,000`
    have hT_deg : (T.degree : ℝ) ≤ 5000000 * S := by
      have hSB' : Real.sqrt ((B' : ℝ) * K) ≤ S / 31 := by
        rw [show S / 31 = Real.sqrt (((B : ℝ) / 961) * K) by
          dsimp [S]; rw [div_mul_eq_mul_div, Real.sqrt_div (by positivity),
            show Real.sqrt 961 = 31 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hB'_hi hK_pos.le)
      have htrial_d : ∀ ω : Ω, ((trialPoly ω).totalDegree : ℝ) ≤
          (5000000 / 31 + 32772) * S := by
        intro ω
        have hdm : ((rename ω.1 ω.2.1.1).totalDegree : ℝ) ≤ (5000000 / 31) * S := by
          calc ((rename ω.1 ω.2.1.1).totalDegree : ℝ)
              ≤ (Tm.degree : ℝ) := by
                exact_mod_cast (totalDegree_rename_le _ _).trans
                  (Tm.totalDegree_le_degree ω.2.1.2)
            _ ≤ 5000000 * (S / 31) := hTm_deg.trans (mul_le_mul_of_nonneg_left hSB' (by norm_num))
            _ = (5000000 / 31) * S := by ring
        have hdp : ((rename ω.1 ω.2.2.1).totalDegree : ℝ) ≤ (5000000 / 31) * S := by
          calc ((rename ω.1 ω.2.2.1).totalDegree : ℝ)
              ≤ (Tp.degree : ℝ) := by
                exact_mod_cast (totalDegree_rename_le _ _).trans
                  (Tp.totalDegree_le_degree ω.2.2.2)
            _ ≤ 5000000 * (S / 31) := hTp_deg.trans (mul_le_mul_of_nonneg_left hSB' (by norm_num))
            _ = (5000000 / 31) * S := by ring
        have hda : (Ak.totalDegree : ℝ) ≤ 32772 * S := by
          calc (Ak.totalDegree : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast hAk_deg
            _ ≤ 32772 * S := by linarith
        have hnat : (trialPoly ω).totalDegree ≤
            max (rename ω.1 ω.2.2.1).totalDegree
              (max (rename ω.1 ω.2.1.1).totalDegree
                (rename ω.1 ω.2.2.1).totalDegree + Ak.totalDegree) := by
          dsimp [trialPoly]
          refine (totalDegree_add _ _).trans (max_le_max_left _ ((totalDegree_mul _ _).trans
            (Nat.add_le_add_right ?_ _)))
          rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le_max_left _ ?_)
          rw [totalDegree_neg]
        have hr : ((trialPoly ω).totalDegree : ℝ) ≤
            max ((rename ω.1 ω.2.1.1).totalDegree : ℝ)
              ((rename ω.1 ω.2.2.1).totalDegree : ℝ) + (Ak.totalDegree : ℝ) := by
          have h1 : ((trialPoly ω).totalDegree : ℝ) ≤
              max ((rename ω.1 ω.2.2.1).totalDegree : ℝ)
                (max ((rename ω.1 ω.2.1.1).totalDegree : ℝ)
                  ((rename ω.1 ω.2.2.1).totalDegree : ℝ) + (Ak.totalDegree : ℝ)) := by
            exact_mod_cast hnat
          exact h1.trans (max_le (le_add_of_le_of_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
            le_rfl)
        exact hr.trans (by linarith [max_le hdm hdp])
      have hP₀_d : (P₀.degree : ℝ) ≤ (5000000 / 31 + 32772) * S := by
        have hd : P₀.degree ≤ Nat.floor ((5000000 / 31 + 32772) * S) :=
          ProbPoly.degree_ofFinDist_le fun ω _ ↦ Nat.le_floor (htrial_d ω)
        exact (show (P₀.degree : ℝ) ≤ _ from by exact_mod_cast hd).trans
          (Nat.floor_le (by positivity))
      calc (T.degree : ℝ) ≤ 25 * (P₀.degree : ℝ) := by
            exact_mod_cast P₀.degree_majorityAmplify_le 12
        _ ≤ 25 * ((5000000 / 31 + 32772) * S) := mul_le_mul_of_nonneg_left hP₀_d (by norm_num)
        _ ≤ 5000000 * S := by linarith
    refine ⟨T, hT_deg, fun x hx ↦ ?_⟩
    set w := weight x
    set Δ := |(w : ℝ) - (k : ℝ)|
    set f_k : BooleanFunction n := fun y ↦ decide (k ≤ weight y)
    -- `Maj_{25}` error is at most `2^{25} · (P₀.errorProb f_k x)^{13}`
    have hmaj25 : T.prob (fun P ↦ evalBitString P x ≠ if k ≤ w then 1 else 0) ≤
        (2 : ℝ) ^ 25 * (P₀.errorProb f_k x) ^ 13 := by
      have heq : T.prob (fun P ↦ evalBitString P x ≠ if k ≤ w then 1 else 0) =
          T.errorProb f_k x := by
        change _ = T.prob (fun P ↦ evalBitString P x ≠ bitVal F (f_k x))
        congr 1; ext P; simp [f_k, w, bitVal]
      rw [heq]; exact P₀.errorProb_majorityAmplify_le_pow 12 f_k x
    have hsample_tail : ∀ θ : ℝ, 0 < θ → θ ≤ (B : ℝ) / 4000 →
        (#((univ : Finset (Fin m → Fin n)).filter
            (fun σ ↦ θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|)) : ℝ) /
          ((n : ℝ) ^ m) ≤ 2 * Real.exp (-300 * θ ^ 2 / (B : ℝ)) := fun θ hθ0 hθB ↦
      subsample_weight_tail (by omega) hρ_hi hx hθ0 hθB
    -- Conditioning helper on `Ω = (Fin m → Fin n) × Tm.dist.support × Tp.dist.support`
    have hcond_bound : ∀ (θ q_rec : ℝ) (hq_nn : 0 ≤ q_rec)
        (Sgood : Finset (Fin m → Fin n)),
        (∀ σ, |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)| ≤ θ → σ ∈ Sgood) →
        (∀ σ ∈ Sgood,
          ∑ p ∈ (univ : Finset SuppPair).filter
              (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
            Tm.dist p.1.1 * Tp.dist p.2.1 ≤ q_rec) →
        0 < θ → θ ≤ (B : ℝ) / 4000 →
        P₀.errorProb f_k x ≤ 2 * Real.exp (-300 * θ ^ 2 / (B : ℝ)) + q_rec := by
      intro θ q_rec hq_nn Sgood hSg hrec hθ0 hθB
      change P₀.prob (fun Q ↦ evalBitString Q x ≠ bitVal F (f_k x)) ≤ _
      rw [ProbPoly.prob_ofFinDist]
      set Sbad := (univ : Finset (Fin m → Fin n)).filter
        (fun σ ↦ θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|)
      have hbit : bitVal F (f_k x) = if k ≤ w then 1 else 0 := by simp [f_k, w, bitVal]
      simp only [hbit]
      have hfib : ∑ ω ∈ (univ : Finset Ω).filter
          (fun ω ↦ evalBitString (trialPoly ω) x ≠ if k ≤ w then 1 else 0), wΩ ω =
          (∑ σ : Fin m → Fin n,
            ∑ p ∈ (univ : Finset SuppPair).filter
                (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
              Tm.dist p.1.1 * Tp.dist p.2.1) / ((n : ℝ) ^ m) := by
        simp only [wΩ, ← Finset.sum_div]
        congr 1; rw [sum_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun σ _ ↦ (sum_filter _ _).symm
      rw [hfib, ← sum_filter_add_sum_filter_not univ
        (fun σ : Fin m → Fin n ↦ θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|)]
      have h1 : ∑ σ ∈ Sbad,
          ∑ p ∈ (univ : Finset SuppPair).filter
              (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
            Tm.dist p.1.1 * Tp.dist p.2.1 ≤ (#Sbad : ℝ) := by
        calc _ ≤ ∑ _σ ∈ Sbad, (1 : ℝ) := sum_le_sum fun σ _ ↦
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun p _ _ ↦ mul_nonneg (Tm.weight_nonneg _) (Tp.weight_nonneg _)).trans hpair_sum.le
          _ = (#Sbad : ℝ) := by simp
      have h2 : ∑ σ ∈ univ.filter
            (fun σ : Fin m → Fin n ↦ ¬(θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|)),
          ∑ p ∈ (univ : Finset SuppPair).filter
              (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
            Tm.dist p.1.1 * Tp.dist p.2.1 ≤ ((n : ℝ) ^ m) * q_rec := by
        calc _ ≤ ∑ _σ ∈ univ.filter
                (fun σ : Fin m → Fin n ↦ ¬(θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|)),
              q_rec := sum_le_sum fun σ hσ ↦ hrec σ (hSg σ (not_lt.mp (mem_filter.mp hσ).2))
          _ ≤ ((n : ℝ) ^ m) * q_rec := by
              simp only [sum_const, nsmul_eq_mul]
              have hcf : (#(univ.filter (fun σ : Fin m → Fin n ↦
                  ¬(θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|))) : ℝ) ≤
                  (n : ℝ) ^ m := by
                have h0 : #(univ.filter (fun σ : Fin m → Fin n ↦
                    ¬(θ < |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)|))) ≤ n ^ m := by
                  simpa using card_filter_le (univ : Finset (Fin m → Fin n)) _
                exact_mod_cast h0
              exact mul_le_mul_of_nonneg_right hcf hq_nn
      calc _ ≤ ((#Sbad : ℝ) + ((n : ℝ) ^ m) * q_rec) / ((n : ℝ) ^ m) :=
            div_le_div_of_nonneg_right (add_le_add h1 h2) hnm_pos.le
        _ = (#Sbad : ℝ) / ((n : ℝ) ^ m) + q_rec := by
          rw [add_div, mul_div_cancel_left₀ _ hnm_pos.ne']
        _ ≤ _ := by linarith [hsample_tail θ hθ0 hθB]
    have hpair_marg1 : ∀ ev : MvPolynomial (Fin m) F → Prop,
        ∑ p ∈ (univ : Finset SuppPair).filter (fun p ↦ ev p.1.1),
          Tm.dist p.1.1 * Tp.dist p.2.1 = Tm.prob ev := fun ev ↦ by
      have hset : (univ : Finset SuppPair).filter (fun p ↦ ev p.1.1) =
          (univ.filter (fun q₁ : Tm.dist.support ↦ ev q₁.1)) ×ˢ univ := by
        ext ⟨q₁, q₂⟩; rw [mem_filter, mem_product, mem_filter]; simp
      rw [hset, sum_product, ProbPoly.prob_eq_expect]; simp_rw [← mul_sum, hp1_sum, mul_one]
      change _ = ∑ Q ∈ Tm.dist.support, Tm.dist Q * (if ev Q then 1 else 0)
      simp_rw [mul_ite, mul_one, mul_zero]; rw [← sum_filter]
      exact sum_bij (fun q₁ _ ↦ q₁.1) (fun q₁ hq ↦ mem_filter.mpr ⟨q₁.2, (mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h' ↦ Subtype.ext h') (fun Q hQ ↦ ⟨⟨Q, (mem_filter.mp hQ).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ).2⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hpair_marg2 : ∀ ev : MvPolynomial (Fin m) F → Prop,
        ∑ p ∈ (univ : Finset SuppPair).filter (fun p ↦ ev p.2.1),
          Tm.dist p.1.1 * Tp.dist p.2.1 = Tp.prob ev := fun ev ↦ by
      have hset : (univ : Finset SuppPair).filter (fun p ↦ ev p.2.1) =
          univ ×ˢ (univ.filter (fun q₂ : Tp.dist.support ↦ ev q₂.1)) := by
        ext ⟨q₁, q₂⟩; rw [mem_filter, mem_product, mem_filter]; simp
      rw [hset, sum_product_right, ProbPoly.prob_eq_expect]; simp_rw [← sum_mul, hm1_sum, one_mul]
      change _ = ∑ Q ∈ Tp.dist.support, Tp.dist Q * (if ev Q then 1 else 0)
      simp_rw [mul_ite, mul_one, mul_zero]; rw [← sum_filter]
      exact sum_bij (fun q₂ _ ↦ q₂.1) (fun q₂ hq ↦ mem_filter.mpr ⟨q₂.2, (mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h' ↦ Subtype.ext h') (fun Q hQ ↦ ⟨⟨Q, (mem_filter.mp hQ).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ).2⟩, rfl⟩) (fun _ _ ↦ rfl)
    -- Case split: Case A (`Δ ≤ 2 h`, exact `Ak`) vs Case B (`Δ > 2 h`, cancelling `Ak`)
    by_cases hcaseA : Δ ≤ 2 * (h : ℝ)
    · have hw_lo : k - 2 * h ≤ w := by
        have := (abs_le.mp hcaseA).1
        by_cases h2 : 2 * h ≤ k
        · exact_mod_cast (show ((k - 2 * h : ℕ) : ℝ) ≤ (w : ℝ) by
            rw [Nat.cast_sub h2]; push_cast; linarith)
        · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.zero_le w
      have hw_hi : w ≤ k - 2 * h + 4 * h := by
        have : (w : ℝ) ≤ (k : ℝ) + 2 * (h : ℝ) := by linarith [(abs_le.mp hcaseA).2]
        have : w ≤ k + 2 * h := by exact_mod_cast this
        omega
      have hAk_x : evalBitString Ak x = if k ≤ w then 1 else 0 := by
        simpa [w, bitVal] using hAk_eval x hw_lo hw_hi
      set θ := 3 * S
      set Sgood := (univ : Finset (Fin m → Fin n)).filter
        (fun σ ↦ |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)| ≤ θ)
      have hq_le : P₀.errorProb f_k x ≤ (1 / 100) * Real.exp (-K) := by
        have hc := hcond_bound θ ((1 / 200) * Real.exp (-K)) (by positivity) Sgood
          (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ σ, hσ⟩) (fun σ hσ ↦ ?_)
          (by positivity) (by linarith)
        · have hb : 2 * Real.exp (-300 * θ ^ 2 / (B : ℝ)) ≤ (1 / 200) * Real.exp (-K) := by
            have heq : -300 * θ ^ 2 / (B : ℝ) = -2700 * K := by
              dsimp [θ]; rw [mul_pow, show S ^ 2 = (B : ℝ) * K from Real.sq_sqrt (by positivity)]
              field_simp; ring
            rw [heq]
            have h400 : (400 : ℝ) ≤ Real.exp (2699 * K) := by
              linarith [Real.add_one_le_exp (2699 * K)]
            calc 2 * Real.exp (-2700 * K) = (2 * Real.exp (-2699 * K)) * Real.exp (-K) := by
                  rw [mul_assoc, ← Real.exp_add]; ring_nf
              _ ≤ (1 / 200) * Real.exp (-K) := mul_le_mul_of_nonneg_right (by
                  rw [show -2699 * K = -(2699 * K) by ring, Real.exp_neg]
                  exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith))
                  (Real.exp_nonneg _)
          linarith
        · have hdev := abs_le.mp (mem_filter.mp hσ).2
          set y : BitString m := fun j ↦ x (σ j)
          have hwy_2B' : weight y ≤ 2 * B' := by
            have : (weight y : ℝ) ≤ 2 * (B' : ℝ) := by
              have hρw : ρ * (w : ℝ) ≤ 2 * (B : ℝ) / 2047 := by
                have := mul_le_mul hρ_hi (show (w : ℝ) ≤ 2 * B by exact_mod_cast hx)
                  (Nat.cast_nonneg w) (by norm_num)
                linarith
              linarith
            exact_mod_cast this
          by_cases hkw : k ≤ w
          · have hkm_wy : km ≤ weight y := by
              dsimp [km]; split_ifs with hhk
              · have hfl : (Nat.floor (ρ * ((k - h : ℕ) : ℝ)) : ℝ) ≤ ρ * ((k : ℝ) - (h : ℝ)) := by
                  rw [← Nat.cast_sub hhk]; exact Nat.floor_le (by positivity)
                have hρh : 4 * S ≤ ρ * (h : ℝ) := by
                  calc 4 * S = (1 / 2048) * (8192 * S) := by ring
                    _ ≤ ρ * (h : ℝ) := mul_le_mul hρ_lo hh_lo (by positivity) (by positivity)
                have hρkw : ρ * (k : ℝ) ≤ ρ * (w : ℝ) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hkw) (by positivity)
                have hdev1 : -3 * S ≤ (weight y : ℝ) - ρ * (w : ℝ) := by
                  simpa only [θ, neg_mul] using hdev.1
                rw [mul_sub] at hfl
                exact_mod_cast (show (Nat.floor (ρ * ((k - h : ℕ) : ℝ)) : ℝ) ≤ (weight y : ℝ) by
                  linarith only [hfl, hρh, hρkw, hdev1, hS_ge31])
              · exact Nat.zero_le _
            have htr : ∀ p : SuppPair,
                evalBitString (trialPoly (σ, p)) x = evalBitString p.1.1 y := fun p ↦ by
              simp only [trialPoly, evalBitString_add, evalBitString_mul, evalBitString_sub,
                hAk_x, hkw, ↓reduceIte, mul_one, add_sub_cancel, evalBitString_rename]; rfl
            have hprod : ∑ p ∈ (univ : Finset SuppPair).filter
                (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
                Tm.dist p.1.1 * Tp.dist p.2.1 =
                Tm.prob (fun P ↦ evalBitString P y ≠ if km ≤ weight y then 1 else 0) := by
              simp only [hkm_wy, ↓reduceIte]
              rw [← hpair_marg1 (fun P ↦ evalBitString P y ≠ 1)]
              exact sum_congr (by ext p; simp [htr p, hkw]) fun _ _ ↦ rfl
            rw [hprod]
            exact (hTm_err y hwy_2B').trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (neg_le_neg (gradedPsi_ge_K hK_pos hB'_pos _))) (by norm_num))
          · have hwy_kp : weight y < kp := by
              have hcl : ρ * ((k : ℝ) + (h : ℝ)) ≤ (kp : ℝ) := by
                have hc0 : ρ * ((k + h : ℕ) : ℝ) ≤ (kp : ℝ) := Nat.le_ceil _
                rwa [Nat.cast_add] at hc0
              have hρh : 4 * S ≤ ρ * (h : ℝ) := by
                calc 4 * S = (1 / 2048) * (8192 * S) := by ring
                  _ ≤ ρ * (h : ℝ) := mul_le_mul hρ_lo hh_lo (by positivity) (by positivity)
              have hρwk : ρ * (w : ℝ) ≤ ρ * (k : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast (not_le.mp hkw).le) (by positivity)
              have hdev2 : (weight y : ℝ) - ρ * (w : ℝ) ≤ 3 * S := hdev.2
              rw [mul_add] at hcl
              exact_mod_cast (show (weight y : ℝ) < (kp : ℝ) by
                linarith only [hcl, hρh, hρwk, hdev2, hS_ge31])
            have htr : ∀ p : SuppPair,
                evalBitString (trialPoly (σ, p)) x = evalBitString p.2.1 y := fun p ↦ by
              simp only [trialPoly, evalBitString_add, evalBitString_mul, evalBitString_sub,
                hAk_x, hkw, ↓reduceIte, mul_zero, add_zero, evalBitString_rename]; rfl
            have hprod : ∑ p ∈ (univ : Finset SuppPair).filter
                (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ if k ≤ w then 1 else 0),
                Tm.dist p.1.1 * Tp.dist p.2.1 =
                Tp.prob (fun P ↦ evalBitString P y ≠ if kp ≤ weight y then 1 else 0) := by
              simp only [not_le.mpr hwy_kp, ↓reduceIte]
              rw [← hpair_marg2 (fun P ↦ evalBitString P y ≠ 0)]
              exact sum_congr (by ext p; simp [htr p, hkw]) fun _ _ ↦ rfl
            rw [hprod]
            exact (hTp_err y hwy_2B').trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (neg_le_neg (gradedPsi_ge_K hK_pos hB'_pos _))) (by norm_num))
      have hψ_le : gradedPsi K B Δ ≤ 12 * K := by
        unfold gradedPsi
        have hmax : max Δ S / Real.sqrt (B : ℝ) ≤ 12 ^ 4 * Real.sqrt K := by
          have hΔ : max Δ S ≤ 12 ^ 4 * S := max_le (by linarith) (by linarith)
          calc max Δ S / Real.sqrt (B : ℝ) ≤ (12 ^ 4 * S) / Real.sqrt (B : ℝ) :=
                div_le_div_of_nonneg_right hΔ (Real.sqrt_nonneg _)
            _ = 12 ^ 4 * Real.sqrt K := by
                have hsB : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
                dsimp [S]; rw [Real.sqrt_mul hB_pos.le]; field_simp
        calc
          K ^ (7 / 8 : ℝ) * (max Δ S / Real.sqrt (B : ℝ)) ^ (1 / 4 : ℝ)
            ≤ K ^ (7 / 8 : ℝ) * (12 ^ 4 * Real.sqrt K) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmax (by norm_num))
                (by positivity)
          _ = 12 * K := by
              rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg K),
                show ((12 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = ((12 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hK_pos.le,
                mul_left_comm, ← Real.rpow_add hK_pos]
              norm_num
      refine hmaj25.trans ?_
      have h25_100 : (2 : ℝ) ^ 25 / (100 : ℝ) ^ 13 ≤ 1 / 200 := by
        have h25 : (25 : ℝ) ^ 2 ≤ (25 : ℝ) ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [show (100 : ℝ) = 4 * 25 by norm_num, mul_pow, show (4 : ℝ) ^ 13 = (2 : ℝ) ^ 25 * 2 by
          ring, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        have hp25 : 0 < (2 : ℝ) ^ 25 := by positivity
        calc (2 : ℝ) ^ 25 * 200 ≤ (2 : ℝ) ^ 25 * (2 * (25 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (by norm_num) hp25.le
          _ ≤ (2 : ℝ) ^ 25 * 2 * (25 : ℝ) ^ 13 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [h25]) hp25.le
      calc (2 : ℝ) ^ 25 * (P₀.errorProb f_k x) ^ 13
          ≤ (2 : ℝ) ^ 25 * ((1 / 100) * Real.exp (-K)) ^ 13 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P₀.prob_nonneg _) hq_le 13) (by positivity)
        _ = ((2 : ℝ) ^ 25 / (100 : ℝ) ^ 13) * Real.exp (-13 * K) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 / 200) * Real.exp (-12 * K) := mul_le_mul h25_100
            (Real.exp_le_exp.mpr (by linarith only [hK_pos])) (Real.exp_nonneg _) (by norm_num)
        _ ≤ gradedErr K B Δ := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hψ_le])) (by norm_num)
    · -- Case B: `Δ > 2 h ≥ 16384 S`
      have hΔ_gt := not_le.mp hcaseA
      have hΔ_S : 16384 * S < Δ := by linarith
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hw2 : (w : ℝ) ≤ 2 * B := by exact_mod_cast hx
      have hk2 : (k : ℝ) ≤ 2 * B := by exact_mod_cast hk
      have hΔ_2B : Δ ≤ 2 * B :=
        abs_le.mpr ⟨by linarith only [hk2, hw0], by linarith only [hw2, hk0]⟩
      set ψ := gradedPsi K B Δ
      have hψ_ge : K ≤ ψ := gradedPsi_ge_K hK_pos hB Δ
      set θ := ρ * Δ / 4
      have hΔ_pos : 0 < Δ := by linarith only [hΔ_S, hS_ge31]
      have ⟨hψ_rec, hbern_ψ⟩ := gradedPsi_far_bounds hK hB hB'_pos hB'_hi hΔ_S hρ_lo rfl
      have hθ_hi : θ ≤ (B : ℝ) / 4000 :=
        (div_le_div_of_nonneg_right (mul_le_mul hρ_hi hΔ_2B hΔ_pos.le (by norm_num))
          (by norm_num)).trans (by linarith only [hB_pos])
      set Sgood := (univ : Finset (Fin m → Fin n)).filter
        (fun σ ↦ |(weight (fun j ↦ x (σ j)) : ℝ) - ρ * (w : ℝ)| ≤ θ)
      have hq_le : P₀.errorProb f_k x ≤ (1 / 50) * Real.exp (-ψ / 5) := by
        have hc := hcond_bound θ ((1 / 100) * Real.exp (-ψ / 5)) (by positivity) Sgood
          (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ σ, hσ⟩) (fun σ hσ ↦ ?_)
          (by positivity) hθ_hi
        · have he : (200 : ℝ) ≤ Real.exp ((4 / 5) * ψ) := by
            have h0 := Real.add_one_le_exp ((4 / 5) * ψ); linarith only [h0, hψ_ge, hK]
          have h1 : 2 * Real.exp (-300 * θ ^ 2 / B) ≤ 2 * Real.exp (-ψ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              rw [show -300 * θ ^ 2 / (B : ℝ) = -(300 * θ ^ 2 / B) by ring]
              linarith only [hbern_ψ])) (by norm_num)
          have h2 : 2 * Real.exp (-ψ) ≤ (1 / 100) * Real.exp (-ψ / 5) := by
            rw [show 2 * Real.exp (-ψ) = (2 * Real.exp (-(4 / 5 * ψ))) * Real.exp (-ψ / 5) by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring, Real.exp_neg]
            exact mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (Real.exp_pos _)).mpr
              (by linarith only [he])) (Real.exp_nonneg _)
          linarith only [hc, h1, h2]
        · have hdev := abs_le.mp (mem_filter.mp hσ).2
          set y : BitString m := fun j ↦ x (σ j)
          have hwy_2B' : weight y ≤ 2 * B' := by
            have h0 := mul_le_mul hρ_hi hw2 hw0 (by norm_num)
            exact_mod_cast (show (weight y : ℝ) ≤ 2 * B' by
              linarith only [h0, hdev.2, hθ_hi, hB'_lo, hB_pos])
          have hρΔ_20 : 20 ≤ ρ * Δ := by
            have h0 : (1 / 2048) * (16384 * S) ≤ ρ * Δ :=
              mul_le_mul hρ_lo hΔ_S.le (by positivity) (by positivity)
            linarith only [h0, hS_ge31]
          have hgap : (Δ / 10240 ≤ |(weight y : ℝ) - (km : ℝ)| ∧
              Δ / 10240 ≤ |(weight y : ℝ) - (kp : ℝ)|) ∧
              ((km ≤ weight y ↔ k ≤ w) ∧ (kp ≤ weight y ↔ k ≤ w)) := by
            have hkm_kp_r : (km : ℝ) ≤ (kp : ℝ) := by exact_mod_cast hkm_le_kp
            have hsub : Δ / 10240 ≤ ρ * Δ / 4 - 1 := by
              have h0 := mul_le_mul_of_nonneg_right hρ_lo hΔ_pos.le
              linarith only [h0, hρΔ_20]
            by_cases hkw : k ≤ w
            · have hΔ_eq : Δ = (w : ℝ) - (k : ℝ) :=
                abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkw))
              have hkp_hi : (kp : ℝ) < ρ * ((k : ℝ) + (h : ℝ)) + 1 := by
                have hc0 : (kp : ℝ) < ρ * ((k + h : ℕ) : ℝ) + 1 :=
                  Nat.ceil_lt_add_one (by positivity)
                rwa [Nat.cast_add] at hc0
              have hwy_sub_kp : Δ / 10240 ≤ (weight y : ℝ) - (kp : ℝ) := by
                have h1 : ρ * (Δ / 4) - 1 ≤ (weight y : ℝ) - (kp : ℝ) := by
                  have h34 : ρ * (Δ / 4) ≤ ρ * (3 * Δ / 4 - (h : ℝ)) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hΔ_gt]) (by positivity)
                  have hd1 : -(ρ * Δ / 4) ≤ (weight y : ℝ) - ρ * (w : ℝ) := hdev.1
                  have hid : ρ * (3 * Δ / 4 - (h : ℝ)) =
                      ρ * (w : ℝ) - ρ * Δ / 4 - ρ * ((k : ℝ) + (h : ℝ)) := by
                    rw [hΔ_eq]; ring
                  linarith only [h34, hd1, hkp_hi, hid]
                rw [← mul_div_assoc] at h1; exact hsub.trans h1
              have hkp_wy : kp ≤ weight y := by
                exact_mod_cast (show (kp : ℝ) ≤ (weight y : ℝ) by linarith)
              refine ⟨⟨by rw [abs_of_nonneg (by linarith)]; linarith,
                by rw [abs_of_nonneg (by linarith)]; exact hwy_sub_kp⟩,
                ⟨by simp [hkm_le_kp.trans hkp_wy, hkw], by simp [hkp_wy, hkw]⟩⟩
            · have hwk : w < k := not_le.mp hkw
              have hwk_r : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hwk.le
              have hΔ_eq : Δ = (k : ℝ) - (w : ℝ) := by
                rw [show Δ = |(w : ℝ) - (k : ℝ)| from rfl,
                  abs_of_nonpos (sub_nonpos.mpr hwk_r), neg_sub]
              have hhk : h ≤ k := by
                have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
                exact_mod_cast (show (h : ℝ) ≤ (k : ℝ) by linarith)
              have hkm_lo : ρ * ((k : ℝ) - (h : ℝ)) - 1 < (km : ℝ) := by
                have hkm_eq : km = Nat.floor (ρ * ((k - h : ℕ) : ℝ)) :=
                  ite_eq_left_iff.mpr (absurd hhk)
                have hfl := Nat.lt_floor_add_one (ρ * ((k - h : ℕ) : ℝ))
                have hcast : ((k - h : ℕ) : ℝ) = (k : ℝ) - (h : ℝ) := Nat.cast_sub hhk
                rw [hkm_eq]; rw [← hcast]; linarith only [hfl]
              have hkm_sub_wy : Δ / 10240 ≤ (km : ℝ) - (weight y : ℝ) := by
                have h1 : ρ * (Δ / 4) - 1 ≤ (km : ℝ) - (weight y : ℝ) := by
                  have h34 : ρ * (Δ / 4) ≤ ρ * (3 * Δ / 4 - (h : ℝ)) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hΔ_gt]) (by positivity)
                  have hd2 : (weight y : ℝ) - ρ * (w : ℝ) ≤ ρ * Δ / 4 := hdev.2
                  have hid : ρ * (3 * Δ / 4 - (h : ℝ)) =
                      ρ * ((k : ℝ) - (h : ℝ)) - (ρ * (w : ℝ) + ρ * Δ / 4) := by
                    rw [hΔ_eq]; ring
                  linarith only [h34, hd2, hkm_lo, hid]
                rw [← mul_div_assoc] at h1; exact hsub.trans h1
              have hwy_lt_km : weight y < km := by
                exact_mod_cast (show (weight y : ℝ) < (km : ℝ) by
                  linarith only [hkm_sub_wy, hΔ_pos])
              refine ⟨⟨by rw [abs_of_nonpos (by linarith only [hkm_sub_wy, hΔ_pos])]
                          linarith only [hkm_sub_wy],
                by rw [abs_of_nonpos (by linarith only [hkm_sub_wy, hΔ_pos, hkm_kp_r])]
                   linarith only [hkm_sub_wy, hkm_kp_r]⟩,
                ⟨by simp [not_le.mpr hwy_lt_km, hkw],
                  by simp [not_le.mpr (lt_of_lt_of_le hwy_lt_km hkm_le_kp), hkw]⟩⟩
          set c : F := if k ≤ w then 1 else 0
          have hunion : (univ : Finset SuppPair).filter
              (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ c) ⊆
              (univ.filter (fun p : SuppPair ↦ evalBitString p.1.1 y ≠ c)) ∪
                (univ.filter (fun p : SuppPair ↦ evalBitString p.2.1 y ≠ c)) := by
            rintro ⟨q₁, q₂⟩ hq
            have hne := (mem_filter.mp hq).2
            rw [mem_union, mem_filter, mem_filter]
            by_contra hboth; push Not at hboth
            have hm_c : evalBitString q₁.1 y = c := hboth.1 (mem_univ _)
            have hp_c : evalBitString q₂.1 y = c := hboth.2 (mem_univ _)
            apply hne
            change evalBitString (rename σ q₂.1 + (rename σ q₁.1 - rename σ q₂.1) * Ak) x = c
            rw [evalBitString_add, evalBitString_mul, evalBitString_sub,
              evalBitString_rename, evalBitString_rename,
              show (x ∘ σ) = y from rfl, hm_c, hp_c]; ring
          have hprob_sum : ∑ p ∈ (univ : Finset SuppPair).filter
              (fun p ↦ evalBitString (trialPoly (σ, p)) x ≠ c),
              Tm.dist p.1.1 * Tp.dist p.2.1 ≤
              Tm.prob (fun P ↦ evalBitString P y ≠ if km ≤ weight y then 1 else 0) +
                Tp.prob (fun P ↦ evalBitString P y ≠ if kp ≤ weight y then 1 else 0) := by
            have hcm : (if km ≤ weight y then (1 : F) else 0) = c := by
              dsimp [c]; by_cases h' : k ≤ w <;> simp [hgap.2.1, h']
            have hcp : (if kp ≤ weight y then (1 : F) else 0) = c := by
              dsimp [c]; by_cases h' : k ≤ w <;> simp [hgap.2.2, h']
            rw [hcm, hcp, ← hpair_marg1 (fun P ↦ evalBitString P y ≠ c),
              ← hpair_marg2 (fun P ↦ evalBitString P y ≠ c)]
            refine (sum_le_sum_of_subset_of_nonneg hunion fun p _ _ ↦
              mul_nonneg (Tm.weight_nonneg p.1.1) (Tp.weight_nonneg p.2.1)).trans ?_
            have hu := sum_union_inter
              (s₁ := univ.filter (fun p : SuppPair ↦ evalBitString p.1.1 y ≠ c))
              (s₂ := univ.filter (fun p : SuppPair ↦ evalBitString p.2.1 y ≠ c))
              (f := fun p : SuppPair ↦ Tm.dist p.1.1 * Tp.dist p.2.1)
            exact ((le_add_of_nonneg_right (sum_nonneg fun p _ ↦
              mul_nonneg (Tm.weight_nonneg p.1.1) (Tp.weight_nonneg p.2.1))).trans hu.le).trans_eq
              (congrArg₂ (· + ·) (sum_congr (by ext; simp) fun _ _ ↦ rfl)
                (sum_congr (by ext; simp) fun _ _ ↦ rfl))
          have hmono : ∀ a b : ℝ, a ≤ b → gradedErr K B' b ≤ gradedErr K B' a := fun a b hab ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity)
                (div_le_div_of_nonneg_right (max_le_max_right _ hab)
                (Real.sqrt_nonneg _)) (by norm_num)) (by positivity)))) (by norm_num)
          have hrec_le : gradedErr K B' (Δ / 10240) ≤ (1 / 200) * Real.exp (-ψ / 5) := by
            rw [neg_div]; exact gradedErr_le_of_le_gradedPsi hψ_rec
          have h1 := (hTm_err y hwy_2B').trans ((hmono _ _ hgap.1.1).trans hrec_le)
          have h2 := (hTp_err y hwy_2B').trans ((hmono _ _ hgap.1.2).trans hrec_le)
          linarith only [hprob_sum, h1, h2]
      have h25_50 : (2 : ℝ) ^ 25 / (50 : ℝ) ^ 13 ≤ 1 / 200 := by norm_num
      refine hmaj25.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (P₀.prob_nonneg _) hq_le 13) (by positivity)).trans ?_)
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℝ) ^ 25 * ((1 / 50 : ℝ) ^ 13 *
        Real.exp ((13 : ℕ) * (-ψ / 5))) = ((2 : ℝ) ^ 25 / (50 : ℝ) ^ 13) *
        Real.exp (-13 * ψ / 5) by
          rw [show ((13 : ℕ) : ℝ) * (-ψ / 5) = -13 * ψ / 5 by push_cast; ring]; ring]
      exact mul_le_mul h25_50 (Real.exp_le_exp.mpr (by linarith only [hψ_ge, hK_pos]))
        (Real.exp_nonneg _) (by norm_num)

end Papers.arxiv_2202_04982
