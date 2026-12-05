module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2210_08534.StageOneChebyshev

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stage 2 Minimal Remainder Counting and Sample Success Lemma

Stage 2 double-counting of bad pairs `\eqref{badpairs1}`, unified geometric overlap bounds on the
well-behaved rainbow sub-hypergraph $\mathcal{H}^{**}(c)$, binomial ratio inequalities, and the
Stage 2 sample-success bound (`Lemma \ref{clt2020a}`) from Section 2.2 of Bell and Frieze
(`arXiv:2210.08534`), proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2210.08534».card_badPairs_le_sum`
- `Papers.«arxiv-2210.08534».overlapCount_wellBehaved_le_geometric`
- `Papers.«arxiv-2210.08534».lemma_clt2020a_wellBehaved`
- `Papers.«arxiv-2210.08534».coloringMeasure_real_goodColoring_ge`
- `Papers.«arxiv-2210.08534».lemma_clt2020a`
- `Papers.«arxiv-2210.08534».lemma_clt2020a_rainbowEdges`

## Source correspondence
Section 2.2 (`Random sample from X`, `Lemma \ref{clt2020a}`,
`\eqref{badpairs1}`–`\eqref{badpairs4}`, lines 320–370) of
`main.tex` (`arXiv:2210.08534v2`).
-/

public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Minimal Remainder Monotonicity and Size Bounds -/

/-- Classical decidability instance for `IsBadPair`. -/
noncomputable instance instDecidableIsBadPair {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (ω : ℕ) (A W₀ : Finset X) : Decidable (IsBadPair ℋ' ω A W₀) :=
  decidable_of_iff (ω ≤ (minRemainder ℋ' A W₀).card) isBadPair_iff.symm

/-- In an `r`-uniform hypergraph `ℋ'`, every `A ∈ ℋ'` has `(minRemainder ℋ' A W₀).card ≤ r`. -/
theorem card_minRemainder_le_of_sized {X : Type*} [DecidableEq X] {ℋ' : Finset (Finset X)}
    {r : ℕ} (hsz : (ℋ' : Set (Finset X)).Sized r) {A : Finset X} (hA : A ∈ ℋ') (W₀ : Finset X) :
    (minRemainder ℋ' A W₀).card ≤ r :=
  (card_le_card ((minRemainder_subset_sdiff hA W₀).trans sdiff_subset)).trans_eq (hsz hA)

/-- Sub-hypergraph monotonicity of minimal remainders: enlarging `ℋ₁ ⊆ ℋ₂` can only decrease
`(minRemainder · A W₀).card` for `A ∈ ℋ₁`. -/
theorem card_minRemainder_le_of_subset {X : Type*} [DecidableEq X]
    {ℋ₁ ℋ₂ : Finset (Finset X)} (hsub : ℋ₁ ⊆ ℋ₂) {A : Finset X} (hA : A ∈ ℋ₁) (W₀ : Finset X) :
    (minRemainder ℋ₂ A W₀).card ≤ (minRemainder ℋ₁ A W₀).card := by
  obtain ⟨B, hB₁, hBAW, hBW⟩ := exists_mem_subset_union_sdiff_eq_minRemainder hA W₀
  simpa [minRemainder_def, hBW] using
    (minRemainderWitness_spec (hsub hA) W₀).2.2 B (hsub hB₁) hBAW

/-- If `ℋ₁ ⊆ ℋ₂`, `A ∈ ℋ₁`, and `(A, W₀)` is bad in `ℋ₂`, then `(A, W₀)` is bad in `ℋ₁`. -/
theorem IsBadPair.of_subset {X : Type*} [DecidableEq X] {ℋ₁ ℋ₂ : Finset (Finset X)} {ω : ℕ}
    {A W₀ : Finset X} (hsub : ℋ₁ ⊆ ℋ₂) (hA : A ∈ ℋ₁) (hbad : IsBadPair ℋ₂ ω A W₀) :
    IsBadPair ℋ₁ ω A W₀ :=
  isBadPair_iff.mpr ((isBadPair_iff.mp hbad).trans (card_minRemainder_le_of_subset hsub hA W₀))

/-! ### 2. Deterministic Double-Counting Bound `\eqref{badpairs1}` -/

/-- Deterministic double-counting upper bound on the number of bad pairs `(A, W₀)` for an
`r`-uniform hypergraph `ℋ'` and `m`-element subsets `W₀ ⊆ X`. -/
theorem card_badPairs_le_sum {X : Type*} [Fintype X] [DecidableEq X]
    {ℋ' : Finset (Finset X)} {r : ℕ} (hsz : (ℋ' : Set (Finset X)).Sized r) (m ω : ℕ)
    (φ : Finset X → Finset X) (hφ : ∀ Z : Finset X, (∃ B ∈ ℋ', B ⊆ Z) → φ Z ∈ ℋ' ∧ φ Z ⊆ Z)
    [DecidablePred (fun p : Finset X × Finset X ↦ IsBadPair ℋ' ω p.1 p.2)] :
    ((ℋ' ×ˢ (univ : Finset X).powersetCard m).filter (fun p ↦ IsBadPair ℋ' ω p.1 p.2)).card ≤
      ∑ t ∈ Icc ω r,
        ∑ Z ∈ ((univ : Finset X).powersetCard (m + t)).filter (fun Z ↦ ∃ B ∈ ℋ', B ⊆ Z),
          ∑ t' ∈ Icc t r, 2 ^ t' * overlapCount ℋ' (φ Z) t' := by
  let Bad := (ℋ' ×ˢ (univ : Finset X).powersetCard m).filter (fun p ↦ IsBadPair ℋ' ω p.1 p.2)
  have hmaps : ∀ p ∈ Bad, (minRemainder ℋ' p.1 p.2).card ∈ Icc ω r := fun p hp ↦
    mem_Icc.mpr ⟨isBadPair_iff.mp (mem_filter.mp hp).2,
      card_minRemainder_le_of_sized hsz (mem_product.mp (mem_filter.mp hp).1).1 p.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]; refine sum_le_sum fun t _ ↦ ?_
  let Bad_t := Bad.filter (fun p ↦ (minRemainder ℋ' p.1 p.2).card = t)
  let Zs := ((univ : Finset X).powersetCard (m + t)).filter (fun Z ↦ ∃ B ∈ ℋ', B ⊆ Z)
  let enc : Finset X × Finset X → Finset X × Finset X × Finset X :=
    fun p ↦ (minRemainder ℋ' p.1 p.2 ∪ p.2, p.1, minRemainder ℋ' p.1 p.2)
  have hsdiff_cancel : ∀ (T W : Finset X), Disjoint T W → (T ∪ W) \ T = W := fun T W hdisj ↦ by
    ext x; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hTW, hnT⟩ ↦ hTW.resolve_left hnT,
      fun hW ↦ ⟨Or.inr hW, disjoint_right.mp hdisj hW⟩⟩
  have hinj : Set.InjOn enc (Bad_t : Set (Finset X × Finset X)) := fun p₁ _ p₂ _ heq ↦ by
    have hZ : minRemainder ℋ' p₁.1 p₁.2 ∪ p₁.2 = minRemainder ℋ' p₂.1 p₂.2 ∪ p₂.2 :=
      congrArg (fun q ↦ q.1) heq
    have hT : minRemainder ℋ' p₁.1 p₁.2 = minRemainder ℋ' p₂.1 p₂.2 :=
      congrArg (fun q ↦ q.2.2) heq
    refine Prod.ext (congrArg (fun q ↦ q.2.1) heq) ?_
    rw [← hsdiff_cancel _ _ (disjoint_minRemainder ℋ' p₁.1 p₁.2),
      ← hsdiff_cancel _ _ (disjoint_minRemainder ℋ' p₂.1 p₂.2), hZ, hT]
  let Target := Zs.biUnion fun Z ↦ (Icc t r).biUnion fun t' ↦
    (ℋ'.filter (fun A ↦ (A ∩ φ Z).card = t')).biUnion fun A ↦
      ((φ Z ∩ A).powerset).image fun T ↦ (Z, A, T)
  have hsub : Bad_t.image enc ⊆ Target := fun q_tr hq ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; rcases p with ⟨A, W₀⟩; dsimp only [enc]
    obtain ⟨hp_bad, hT_card⟩ := mem_filter.mp hp; dsimp only at hT_card
    obtain ⟨hA, hW₀⟩ := mem_product.mp (mem_filter.mp hp_bad).1
    let T := minRemainder ℋ' A W₀; let Z := T ∪ W₀
    have hexB : ∃ B ∈ ℋ', B ⊆ Z := by
      obtain ⟨B, hB, -, hBW⟩ := exists_mem_subset_union_sdiff_eq_minRemainder hA W₀
      refine ⟨B, hB, fun x hxB ↦ ?_⟩; by_cases hxW : x ∈ W₀
      · exact mem_union_right T hxW
      · refine mem_union_left W₀ ?_; rw [show T = B \ W₀ from hBW.symm]
        exact mem_sdiff.mpr ⟨hxB, hxW⟩
    have hZ_mem : Z ∈ Zs := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ Z, by
      rw [card_union_of_disjoint (disjoint_minRemainder ℋ' A W₀), hT_card,
        (mem_powersetCard.mp hW₀).2, Nat.add_comm]⟩, hexB⟩
    obtain ⟨hφ_mem, hφ_sub⟩ := hφ Z hexB
    have hT_sub : T ⊆ φ Z ∩ A := minRemainder_subset_inter_of_mem hA hφ_mem hφ_sub
    have ht'_ge : t ≤ (A ∩ φ Z).card := by
      rw [← hT_card]; exact (card_le_card hT_sub).trans_eq (by rw [inter_comm])
    have ht'_le : (A ∩ φ Z).card ≤ r := (card_le_card inter_subset_left).trans_eq (hsz hA)
    exact mem_biUnion.mpr ⟨Z, hZ_mem, mem_biUnion.mpr ⟨(A ∩ φ Z).card,
      mem_Icc.mpr ⟨ht'_ge, ht'_le⟩, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, rfl⟩,
        mem_image.mpr ⟨T, mem_powerset.mpr hT_sub, rfl⟩⟩⟩⟩
  rw [show (Bad.filter (fun p ↦ (minRemainder ℋ' p.1 p.2).card = t)).card =
    (Bad_t.image enc).card from (card_image_of_injOn hinj).symm]
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun Z _ ↦ ?_))
  refine card_biUnion_le.trans (sum_le_sum fun t' _ ↦ ?_)
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ 2 ^ t') fun A hA ↦ ?_).trans_eq ?_)
  · exact card_image_le.trans_eq (by rw [card_powerset, inter_comm, (mem_filter.mp hA).2])
  · rw [sum_const, smul_eq_mul, ← overlapCount_def, Nat.mul_comm]

/-! ### 3. Unified Geometric Overlap Bound on `wellBehavedRainbowEdges` -/

/-- Unified geometric overlap bound on `wellBehavedRainbowEdges`: when `ℋ**(c)` has size at least
`(1 / 2) * |ℋ| * (q)_r / q^r`, all internal overlap counts of `ℋ**(c)` obey a pure geometric
decay in `1 / κ` across both `t' ≤ α r` and `t' > α r`. -/
theorem overlapCount_wellBehaved_le_geometric {X : Type*} [DecidableEq X] {q r : ℕ}
    {κ α K₀ M : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hκ : 0 < κ) (hM : 0 ≤ M) (hrq : r ≤ q)
    {ℋ : Finset (Finset X)} {c : X → Fin q}
    (hcard : (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
      ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ))
    {B : Finset X} (hB : B ∈ wellBehavedRainbowEdges ℋ c r κ α K₀ M)
    {t' : ℕ} (ht₁ : 1 ≤ t') (htr : t' ≤ r) :
    (overlapCount (wellBehavedRainbowEdges ℋ c r κ α K₀ M) B t' : ℝ) ≤
      2 * M * ((4 * Real.exp 1 * max 1 (max K₀ (Real.exp (Real.log 2 / α)))) / κ) ^ t' *
        ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) := by
  let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α)))
  let pR : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r
  let qFac : ℝ := ((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')
  let g : ℝ := if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t'
  have hover := overlapCount_wellBehavedRainbowEdges_le hB ht₁ htr
  have hqf_le : qFac ≤ (Real.exp 1) ^ t' * pR :=
    (descFactorial_sub_div_pow_le_exp_mul htr hrq).trans_eq
      (by rw [← Real.exp_nat_mul]; simp [pR])
  have hg_nn : 0 ≤ g := by
    dsimp only [g]; split_ifs
    · exact pow_nonneg (div_nonneg hK₀ hκ.le) t'
    · exact div_nonneg (by positivity) (pow_nonneg hκ.le t')
  have hg_le : g ≤ (L / κ) ^ t' := by
    dsimp only [g]; split_ifs with hαt
    · have hKL : K₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
      exact pow_le_pow_left₀ (div_nonneg hK₀ hκ.le) (div_le_div_of_nonneg_right hKL hκ.le) t'
    · have hr_le : (r : ℝ) ≤ (t' : ℝ) / α := (le_div_iff₀ hα).mpr (by linarith)
      have h2r_le : (2 : ℝ) ^ r ≤ L ^ t' := by
        rw [show (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) by
          conv_lhs => rw [← Real.exp_log zero_lt_two, ← Real.exp_nat_mul]]
        refine (show Real.exp ((r : ℝ) * Real.log 2) ≤ (Real.exp (Real.log 2 / α)) ^ t' by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hr_le
            (Real.log_nonneg one_le_two)).trans_eq (by ring))).trans ?_
        exact pow_le_pow_left₀ (Real.exp_nonneg _)
          ((le_max_right _ _).trans (le_max_right _ _)) t'
      exact (div_le_div_of_nonneg_right h2r_le (pow_nonneg hκ.le t')).trans_eq
        (div_pow _ _ _).symm
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpR_nn : 0 ≤ pR := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hhc_le : (ℋ.card : ℝ) * pR ≤
      2 * ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) := by linarith
  have hcomb : ∀ (qf pr gv lk hc hcc : ℝ),
      0 ≤ pr → 0 ≤ gv → 0 ≤ lk → 0 ≤ hc →
      qf ≤ (Real.exp 1) ^ t' * pr → gv ≤ lk → hc * pr ≤ 2 * hcc →
      M * (4 : ℝ) ^ t' * qf * gv * hc ≤
        2 * M * ((4 : ℝ) ^ t' * (Real.exp 1) ^ t' * lk) * hcc := by
    intro qf pr gv lk hc hcc _ hgv _ hhc hqfle hgle hhcle
    calc M * (4 : ℝ) ^ t' * qf * gv * hc = M * (4 : ℝ) ^ t' * (qf * gv) * hc := by ring
      _ ≤ M * (4 : ℝ) ^ t' * (((Real.exp 1) ^ t' * pr) * lk) * hc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hqfle hgle hgv (by positivity)) (by positivity)) hhc
      _ = M * (4 : ℝ) ^ t' * ((Real.exp 1) ^ t' * lk) * (hc * pr) := by ring
      _ ≤ M * (4 : ℝ) ^ t' * ((Real.exp 1) ^ t' * lk) * (2 * hcc) :=
          mul_le_mul_of_nonneg_left hhcle (by positivity)
      _ = 2 * M * ((4 : ℝ) ^ t' * (Real.exp 1) ^ t' * lk) * hcc := by ring
  refine hover.trans ((hcomb qFac pR g ((L / κ) ^ t') (ℋ.card : ℝ)
    ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) hpR_nn hg_nn (by positivity)
    (Nat.cast_nonneg _) hqf_le hg_le hhc_le).trans_eq ?_)
  rw [div_pow, div_pow, ← mul_pow, ← mul_div_assoc, ← mul_pow]

/-! ### 4. Binomial Ratio Bounds -/

/-- Exact multiplicative binomial bound `(m + 1) ^ t * N.choose (m + t) ≤ N ^ t * N.choose m`. -/
theorem pow_succ_mul_choose_add_le (N m t : ℕ) :
    (m + 1) ^ t * N.choose (m + t) ≤ N ^ t * N.choose m := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hstep : (m + 1) * N.choose (m + s + 1) ≤ N * N.choose (m + s) := calc
      (m + 1) * N.choose (m + s + 1) ≤ N.choose (m + s + 1) * (m + s + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ = N.choose (m + s) * (N - (m + s)) := Nat.choose_succ_right_eq N (m + s)
      _ ≤ N * N.choose (m + s) := by
        rw [Nat.mul_comm N]; exact Nat.mul_le_mul_left _ (Nat.sub_le N (m + s))
    calc (m + 1) ^ (s + 1) * N.choose (m + (s + 1))
        = (m + 1) ^ s * ((m + 1) * N.choose (m + s + 1)) := by
            rw [pow_succ, ← Nat.add_assoc]; ring
      _ ≤ (m + 1) ^ s * (N * N.choose (m + s)) := Nat.mul_le_mul_left _ hstep
      _ = N * ((m + 1) ^ s * N.choose (m + s)) := by ring
      _ ≤ N * (N ^ s * N.choose m) := Nat.mul_le_mul_left N ih
      _ = N ^ (s + 1) * N.choose m := by rw [pow_succ]; ring

/-- Real binomial ratio bound: if `C₀ * N / κ ≤ m` (`0 < C₀`, `0 < κ`), then
`N.choose (m + t) ≤ (κ / C₀) ^ t * N.choose m`. -/
theorem choose_add_le_pow_mul_choose {N m t : ℕ} {C₀ κ : ℝ}
    (hC₀ : 0 < C₀) (hκ : 0 < κ) (hm : C₀ * (N : ℝ) / κ ≤ (m : ℝ)) :
    (N.choose (m + t) : ℝ) ≤ (κ / C₀) ^ t * (N.choose m : ℝ) := by
  have hN_le : (N : ℝ) ≤ (κ / C₀) * ((m + 1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hC₀]
    linarith [(div_le_iff₀ hκ).mp hm,
      mul_le_mul_of_nonneg_right (by push_cast; linarith : (m : ℝ) ≤ (m + 1 : ℕ)) hκ.le]
  have hpow : (N : ℝ) ^ t ≤ (κ / C₀) ^ t * ((m + 1 : ℕ) : ℝ) ^ t :=
    (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le t).trans_eq (mul_pow _ _ _)
  have hnat : ((m + 1 : ℕ) : ℝ) ^ t * (N.choose (m + t) : ℝ) ≤
      (N : ℝ) ^ t * (N.choose m : ℝ) := by exact_mod_cast pow_succ_mul_choose_add_le N m t
  refine le_of_mul_le_mul_left (hnat.trans ?_) (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ t)
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans_eq (by ring)

/-! ### 5. Stage 2 Sample Success Lemma (`Lemma \ref{clt2020a}`) -/

private lemma sum_Icc_pow_le_two_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (a b : ℕ) :
    ∑ k ∈ Icc a b, u ^ k ≤ 2 * u ^ a := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    have htele : (1 - u) * ∑ k ∈ Icc a (a + d), u ^ k = u ^ a - u ^ (a + d + 1) := by
      induction d with
      | zero => simp; ring
      | succ n ih =>
        rw [show a + (n + 1) = (a + n) + 1 by omega, sum_Icc_succ_top (by omega), mul_add, ih]
        ring
    linarith [pow_nonneg hu0 (a + d + 1), mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - u)
      (sum_nonneg fun k (_ : k ∈ Icc a (a + d)) ↦ pow_nonneg hu0 k)]
  · rw [Icc_eq_empty hab, sum_empty]; positivity

private lemma sum_Icc_quarter_pow_le_third (m : ℕ) : ∑ t' ∈ Icc 1 m, (4⁻¹ : ℝ) ^ t' ≤ 1 / 3 := by
  have hex : ∑ t' ∈ Icc 1 m, (4⁻¹ : ℝ) ^ t' = (1 - (4⁻¹ : ℝ) ^ m) / 3 := by
    induction m with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; ring
  rw [hex]; linarith [show (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ m by positivity]

private lemma integral_coloringMeasure_sum {X ι : Type*} [Fintype X] [DecidableEq X]
    (q : ℕ) (s : Finset ι) (f : ι → (X → Fin q) → ℝ) :
    ∫ c, (∑ i ∈ s, f i c) ∂(coloringMeasure X q) =
      ∑ i ∈ s, ∫ c, f i c ∂(coloringMeasure X q) := by
  simp_rw [coloringMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, coe_univ,
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, mul_sum]; rw [sum_comm]

private lemma measureReal_gt_le_of_integral_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {a B : ℝ} (ha : 0 < a) (hint : ∫ x, f x ∂μ ≤ B) :
    μ.real {x | f x > a} ≤ B / a := by
  have hmono : μ.real {x | f x > a} ≤ μ.real {x | a ≤ f x} :=
    measureReal_mono fun _ (hx : f _ > a) ↦ le_of_lt hx
  exact (le_div_iff₀' ha).mpr ((mul_le_mul_of_nonneg_left hmono ha.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf)
      Integrable.of_finite a).trans hint))

private lemma measureReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S T : Set Ω} (hsub : Sᶜ ⊆ T) {δ : ℝ} (hT : μ.real T ≤ δ) : 1 - δ ≤ μ.real S := by
  have hcompl : μ.real Sᶜ ≤ δ := (measureReal_mono hsub).trans hT
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := S) MeasurableSet.of_discrete
  rw [probReal_univ] at hsum; linarith

private lemma subsetCardMeasure_bad_wellBehaved_gt_le {X : Type*} [Fintype X] [DecidableEq X]
    {r q m ω : ℕ} {κ α K₀ M : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hM : 1 ≤ M) (hr : 1 ≤ r)
    (hω : 1 ≤ ω) {ℋ : Finset (Finset X)} {c : X → Fin q}
    (hκ : max 1 (2 * (8 * Real.exp 1 * max 1 (max K₀ (Real.exp (Real.log 2 / α))))) ≤ κ)
    (hrq : r ≤ q) (hm_ge : (96 * M * (8 * Real.exp 1 *
      max 1 (max K₀ (Real.exp (Real.log 2 / α))))) * (Fintype.card X : ℝ) / κ ≤ (m : ℝ))
    (hm_le : m ≤ Fintype.card X) (hsz : (ℋ : Set (Finset X)).Sized r) (hspread : ℋ.IsRSpread κ)
    (hwb : (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
      ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)) :
    (subsetCardMeasure X m).real {W₀ : Finset X |
      ((wellBehavedRainbowEdges ℋ c r κ α K₀ M |>.filter
        (fun A ↦ IsBadPair (wellBehavedRainbowEdges ℋ c r κ α K₀ M) ω A W₀)).card : ℝ) >
        (1 / 6 : ℝ) * ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)} ≤ (1 / 2 : ℝ) ^ ω := by
  classical
  have hq : 0 < q := lt_of_lt_of_le hr hrq; have := isProbabilityMeasure_subsetCardMeasure X hm_le
  obtain ⟨hκ_pos, ⟨A₀, hA₀⟩, -⟩ := Finset.isRSpread_iff.mp hspread
  let ℋ'' := wellBehavedRainbowEdges ℋ c r κ α K₀ M
  let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α)))
  let K₁ : ℝ := 8 * Real.exp 1 * L; let C₀ : ℝ := 96 * M * K₁
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₁_pos : 0 < K₁ := by positivity
  have hC₀_pos : 0 < C₀ := by positivity
  have h2K₁_le : 2 * K₁ ≤ κ := (le_max_right _ _).trans hκ
  have hu_le : K₁ / κ ≤ 1 / 2 := (div_le_iff₀ hκ_pos).mpr (by linarith)
  have hsz'' : (ℋ'' : Set (Finset X)).Sized r := fun B hB ↦
    hsz (rainbowEdges_subset ℋ c (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M hB))
  have hℋ''_pos : 0 < (ℋ''.card : ℝ) := by
    have hpR_pos : 0 < (q.descFactorial r : ℝ) / (q : ℝ) ^ r :=
      div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrq)) (pow_pos (Nat.cast_pos.mpr hq) r)
    linarith [mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)) hpR_pos]
  let φ : Finset X → Finset X := fun Z ↦ if h : ∃ B ∈ ℋ'', B ⊆ Z then h.choose else ∅
  have hφ : ∀ Z : Finset X, (∃ B ∈ ℋ'', B ⊆ Z) → φ Z ∈ ℋ'' ∧ φ Z ⊆ Z := fun Z hZ ↦ by
    dsimp only [φ]; split_ifs; exact Exists.choose_spec hZ
  let νBad : ℕ := ((ℋ'' ×ˢ (univ : Finset X).powersetCard m).filter
    (fun p ↦ IsBadPair ℋ'' ω p.1 p.2)).card
  have hν_real : (νBad : ℝ) ≤ ∑ t ∈ Icc ω r,
      ∑ Z ∈ ((univ : Finset X).powersetCard (m + t)).filter (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z),
        ∑ t' ∈ Icc t r, (2 : ℝ) ^ t' * (overlapCount ℋ'' (φ Z) t' : ℝ) := by
    exact_mod_cast card_badPairs_le_sum hsz'' m ω φ hφ
  let v : ℝ := K₁ / C₀
  have hv_eq : v = 1 / (96 * M) := by
    dsimp only [v, C₀]; have := hK₁_pos.ne'; have : M ≠ 0 := by linarith
    field_simp
  have hv_nn : 0 ≤ v := by positivity
  have hv_half : v ≤ 1 / 2 := by
    rw [hv_eq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hν_bound : (νBad : ℝ) ≤
      8 * M * ((Fintype.card X).choose m : ℝ) * (ℋ''.card : ℝ) * v ^ ω := by
    have ht_bound : ∀ t ∈ Icc ω r,
        ∑ Z ∈ ((univ : Finset X).powersetCard (m + t)).filter (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z),
          ∑ t' ∈ Icc t r, (2 : ℝ) ^ t' * (overlapCount ℋ'' (φ Z) t' : ℝ) ≤
        4 * M * ((Fintype.card X).choose m : ℝ) * (ℋ''.card : ℝ) * v ^ t := fun t ht ↦ by
      have ht_ge : ω ≤ t := (mem_Icc.mp ht).1
      have hinner : ∀ Z ∈ ((univ : Finset X).powersetCard (m + t)).filter
            (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z),
          ∑ t' ∈ Icc t r, (2 : ℝ) ^ t' * (overlapCount ℋ'' (φ Z) t' : ℝ) ≤
            4 * M * (ℋ''.card : ℝ) * (K₁ / κ) ^ t := fun Z hZ ↦ by
        have hφZ : φ Z ∈ ℋ'' := (hφ Z (mem_filter.mp hZ).2).1
        have hterm : ∀ t' ∈ Icc t r, (2 : ℝ) ^ t' * (overlapCount ℋ'' (φ Z) t' : ℝ) ≤
            2 * M * (ℋ''.card : ℝ) * (K₁ / κ) ^ t' := fun t' ht' ↦ by
          obtain ⟨htt', ht'r⟩ := mem_Icc.mp ht'
          have hgeo := overlapCount_wellBehaved_le_geometric hα hK₀ hκ_pos (by linarith) hrq
            hwb hφZ ((hω.trans ht_ge).trans htt') ht'r
          refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq ?_
          have hpow_eq : (2 : ℝ) ^ t' * ((4 * Real.exp 1 * L) / κ) ^ t' = (K₁ / κ) ^ t' := by
            rw [← mul_pow]; congr 1; dsimp only [K₁]; ring
          linarith [show (2 : ℝ) ^ t' *
              (2 * M * ((4 * Real.exp 1 * L) / κ) ^ t' * (ℋ''.card : ℝ)) =
            2 * M * (ℋ''.card : ℝ) * ((2 : ℝ) ^ t' * ((4 * Real.exp 1 * L) / κ) ^ t') by ring,
            congrArg (2 * M * (ℋ''.card : ℝ) * ·) hpow_eq]
        refine ((sum_le_sum hterm).trans_eq (mul_sum _ _ _).symm).trans ?_
        exact (mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul_pow (by positivity) hu_le t r)
          (by positivity)).trans_eq (by ring)
      have hZ_card : (((((univ : Finset X).powersetCard (m + t)).filter
          (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z)).card : ℕ) : ℝ) ≤
          (κ / C₀) ^ t * ((Fintype.card X).choose m : ℝ) := by
        have h1 : (((univ : Finset X).powersetCard (m + t)).filter
            (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z)).card ≤ (Fintype.card X).choose (m + t) := by
          simpa [card_powersetCard] using card_filter_le
            ((univ : Finset X).powersetCard (m + t)) (fun Z ↦ ∃ B ∈ ℋ'', B ⊆ Z)
        exact (Nat.cast_le.mpr h1).trans (choose_add_le_pow_mul_choose hC₀_pos hκ_pos hm_ge)
      have hcancel_κ : (κ / C₀) ^ t * (K₁ / κ) ^ t = v ^ t := by
        rw [← mul_pow]; congr 1; dsimp only [v]
        have := hκ_pos.ne'; have := hC₀_pos.ne'; field_simp
      refine ((sum_le_sum hinner).trans (by rw [sum_const, nsmul_eq_mul])).trans ?_
      refine (mul_le_mul_of_nonneg_right hZ_card (by positivity)).trans_eq ?_
      linarith [show (κ / C₀) ^ t * ((Fintype.card X).choose m : ℝ) *
          (4 * M * (ℋ''.card : ℝ) * (K₁ / κ) ^ t) = 4 * M * ((Fintype.card X).choose m : ℝ) *
          (ℋ''.card : ℝ) * ((κ / C₀) ^ t * (K₁ / κ) ^ t) by ring,
        congrArg (4 * M * ((Fintype.card X).choose m : ℝ) * (ℋ''.card : ℝ) * ·) hcancel_κ]
    exact ((hν_real.trans ((sum_le_sum ht_bound).trans_eq (mul_sum _ _ _).symm)).trans
      (mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul_pow hv_nn hv_half ω r)
        (by positivity))).trans_eq (by ring)
  let badCnt : Finset X → ℝ := fun W₀ ↦ ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ)
  have hsum_bad : ∑ W₀ ∈ (univ : Finset X).powersetCard m, badCnt W₀ = (νBad : ℝ) := by
    have hnat_sum : ∑ W₀ ∈ (univ : Finset X).powersetCard m,
        (ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card = νBad := by
      simp only [νBad, card_eq_sum_ones, sum_filter]; rw [sum_product_right]
    dsimp only [badCnt]; exact_mod_cast hnat_sum
  have hchoose_pos : 0 < ((Fintype.card X).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm_le)
  have hint_le : ∫ W₀, badCnt W₀ ∂(subsetCardMeasure X m) ≤ 8 * M * (ℋ''.card : ℝ) * v ^ ω := by
    rw [subsetCardMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.integral_uniformOn_finset, card_powersetCard, card_univ, smul_eq_mul, hsum_bad]
    refine (mul_le_mul_of_nonneg_left hν_bound (by positivity)).trans_eq ?_
    have halg : ∀ (a b c0 : ℝ), a ≠ 0 → a⁻¹ * (b * a * c0) = b * c0 := fun _ _ _ ha ↦ by
      field_simp [ha]
    simpa [mul_assoc] using halg _ (8 * M) ((ℋ''.card : ℝ) * v ^ ω) hchoose_pos.ne'
  have h48 : (subsetCardMeasure X m).real {W₀ | badCnt W₀ > (1 / 6 : ℝ) * (ℋ''.card : ℝ)} ≤
      48 * M * v ^ ω := by
    refine (measureReal_gt_le_of_integral_le (fun _ ↦ Nat.cast_nonneg _) (by positivity)
      hint_le).trans_eq ?_
    have hne := hℋ''_pos.ne'; field_simp [hne]; ring
  refine h48.trans ?_; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hω
  rw [Nat.add_comm 1 d, pow_succ', pow_succ', show 48 * M * (v * v ^ d) = (48 * M * v) * v ^ d by
      ring, show (48 * M * v : ℝ) = 1 / 2 by
      rw [hv_eq, one_div]; have : M ≠ 0 := by linarith
      field_simp; norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_nn hv_half d) (by norm_num)

/-- Stage 2 sample-success bound on `wellBehavedRainbowEdges`: for any coloring `c` satisfying
`(1 / 2) * μZ ≤ |ℋ**(c)|`, a uniform `m`-subset `W₀` is a success sample for `ℋ**(c)` with
probability at least `1 - c₀ ^ ω`. -/
theorem lemma_clt2020a_wellBehaved.{u} {α K₀ M : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hM : 1 ≤ M) :
    ∃ c₀ : ℝ, (0 < c₀ ∧ c₀ < 1) ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q m ω : ℕ} {κ : ℝ}
        {ℋ : Finset (Finset X)} {c : X → Fin q},
        1 ≤ r → κ₀ ≤ κ → r ≤ q → C₀ * (Fintype.card X : ℝ) / κ ≤ (m : ℝ) → m ≤ Fintype.card X →
        (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ → ConditionP1 ℋ r κ α K₀ →
        (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
          ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) →
        (subsetCardMeasure X m).real
          {W₀ : Finset X | IsSuccessSample (wellBehavedRainbowEdges ℋ c r κ α K₀ M) ω W₀} ≥
          1 - c₀ ^ ω := by
  let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α))); let K₁ : ℝ := 8 * Real.exp 1 * L
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 96 * M * K₁, by positivity, max 1 (2 * K₁),
    le_max_left _ _, fun {X} _ _ {r q m ω κ ℋ c} hr hκ hrq hm_ge hm_le hsz hspread _ hwb ↦ ?_⟩
  classical
  have := isProbabilityMeasure_subsetCardMeasure X hm_le
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · simp only [pow_zero, sub_self, ge_iff_le, measureReal_nonneg]
  · let ℋ'' := wellBehavedRainbowEdges ℋ c r κ α K₀ M
    refine measureReal_ge_one_sub_of_compl_le (fun W₀ hW₀ ↦ ?_)
      (subsetCardMeasure_bad_wellBehaved_gt_le hα hK₀ hM hr hω hκ hrq hm_ge hm_le hsz hspread hwb)
    change ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ) > (1 / 6 : ℝ) * (ℋ''.card : ℝ)
    by_contra hle
    exact hW₀ (isSuccessSample_iff_of_decidable.mpr
      ((not_lt.mp hle).trans (by linarith [Nat.cast_nonneg (α := ℝ) ℋ''.card])))

/-- Joint Stage 1 good-coloring concentration for `M = ⌈32 / ε⌉₊`: with probability at least
`1 - ε / 2`, `|ℋ*(c)|` concentrates within `1 / 4` of its mean,
`|ℋ*(c) \ ℋ**(c)| ≤ (1 / 4) * μZ`, and `|ℋ**(c)| ≥ (1 / 2) * μZ`. -/
theorem coloringMeasure_real_goodColoring_ge.{u} {ε α K₀ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hK₀ : 0 ≤ K₀) :
    ∃ r₀ : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q : ℕ} {κ : ℝ} {ℋ : Finset (Finset X)},
        r₀ ≤ r → κ₀ ≤ κ → r ≤ q → (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ →
        IsEdgeTransitive ℋ → ConditionP1 ℋ r κ α K₀ → (coloringMeasure X q).real
          {c | |((rainbowEdges ℋ c).card : ℝ) -
                (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| ≤
              (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ∧
            ((rainbowEdges ℋ c \
                wellBehavedRainbowEdges ℋ c r κ α K₀ (Nat.ceil (32 / ε) : ℝ)).card : ℝ) ≤
              (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ∧
            (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
              ((wellBehavedRainbowEdges ℋ c r κ α K₀ (Nat.ceil (32 / ε) : ℝ)).card : ℝ)} ≥
          1 - ε / 2 := by
  obtain ⟨r₀, κ₀, hκ₀, hcheb⟩ := stageOne_chebyshev_concentration.{u} hε hα hK₀
  refine ⟨max 1 r₀, κ₀, hκ₀, fun {X} _ _ {r q κ ℋ} hr hκ hrq hsz hspread htrans hp1 ↦ ?_⟩
  classical
  have hr1 : 1 ≤ r := (le_max_left 1 r₀).trans hr; have hq : 0 < q := lt_of_lt_of_le hr1 hrq
  have := isProbabilityMeasure_coloringMeasure X hq
  obtain ⟨hκ_pos, ⟨A₀, hA₀⟩, -⟩ := Finset.isRSpread_iff.mp hspread
  let M : ℝ := (Nat.ceil (32 / ε) : ℝ); have hM : 32 / ε ≤ M := Nat.le_ceil (32 / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let pR : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r; let μZ : ℝ := (ℋ.card : ℝ) * pR
  have hpR_pos : 0 < pR := div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrq))
    (pow_pos (Nat.cast_pos.mpr hq) r)
  have hμZ_pos : 0 < μZ := mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)) hpR_pos
  let g (t' : ℕ) : ℝ := if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t'
  let qFac (t' : ℕ) : ℝ := ((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')
  let θ (t' : ℕ) : ℝ := M * (4 : ℝ) ^ t' * qFac t' * g t' * (ℋ.card : ℝ)
  have hg_nn (t' : ℕ) : 0 ≤ g t' := by
    dsimp only [g]; split_ifs
    · exact pow_nonneg (div_nonneg hK₀ hκ_pos.le) t'
    · exact div_nonneg (by positivity) (pow_nonneg hκ_pos.le t')
  have hqFac_nn (t' : ℕ) : 0 ≤ qFac t' :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hθ_nn (t' : ℕ) : 0 ≤ θ t' := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg hM_pos.le (by positivity)) (hqFac_nn t')) (hg_nn t')) (Nat.cast_nonneg _)
  have hover_pw : ∀ B ∈ ℋ, ∀ t' : ℕ, 1 ≤ t' → (overlapCount ℋ B t' : ℝ) ≤ g t' * (ℋ.card : ℝ) :=
    fun B hB t' ht1 ↦ by
      dsimp only [g]; split_ifs with hαt
      · exact conditionP1_iff.mp hp1 B hB t' ht1 hαt
      · exact overlapCount_le_two_pow_div_pow_of_isRSpread hspread hsz hB t'
  let badFun (c : X → Fin q) : ℝ :=
    ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)
  let Φ (c : X → Fin q) : ℝ := ∑ t' ∈ Icc 1 r,
    (θ t')⁻¹ * ∑ B ∈ ℋ, if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ) else 0
  have hpointwise (c : X → Fin q) : badFun c ≤ Φ c := by
    let term (B : Finset X) (s : ℕ) : ℝ := (θ s)⁻¹ * (overlapCountRainbow ℋ c B s : ℝ)
    have hterm_nn (B : Finset X) (s : ℕ) : 0 ≤ term B s :=
      mul_nonneg (inv_nonneg.mpr (hθ_nn s)) (Nat.cast_nonneg _)
    have hbad_le : badFun c ≤ ∑ B ∈ rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M,
        ∑ s ∈ Icc 1 r, term B s := by
      rw [show badFun c = ∑ _B ∈ rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M,
        (1 : ℝ) by simp [badFun]]
      refine sum_le_sum fun B hB ↦ ?_; obtain ⟨hBrain, hBnot⟩ := mem_sdiff.mp hB
      have hnot_all : ¬ ∀ t' : ℕ, 1 ≤ t' → t' ≤ r → (overlapCountRainbow ℋ c B t' : ℝ) ≤ θ t' :=
        fun hall ↦ hBnot (mem_wellBehavedRainbowEdges_iff.mpr ⟨hBrain, hall⟩)
      push Not at hnot_all; obtain ⟨t', ht1, htr', hgt⟩ := hnot_all
      have hg_pos : 0 < g t' * (ℋ.card : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (hθ_nn t') hgt)
        ((Nat.cast_le.mpr (overlapCountRainbow_le_overlapCount ℋ c B t')).trans
          (hover_pw B (mem_rainbowEdges_iff.mp hBrain).1 t' ht1))
      have hfac_pos : 0 < M * (4 : ℝ) ^ t' * qFac t' := mul_pos (mul_pos hM_pos (by positivity))
        (div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hrq t')))
          (pow_pos (Nat.cast_pos.mpr hq) _))
      have hθ_pos : 0 < θ t' := by
        rw [show θ t' = (M * (4 : ℝ) ^ t' * qFac t') * (g t' * (ℋ.card : ℝ)) by dsimp [θ]; ring]
        exact mul_pos hfac_pos hg_pos
      exact ((le_inv_mul_iff₀ hθ_pos).mpr (by linarith)).trans
        (single_le_sum (fun s _ ↦ hterm_nn B s) (mem_Icc.mpr ⟨ht1, htr'⟩))
    refine hbad_le.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun B _ _ ↦ sum_nonneg fun s _ ↦ hterm_nn B s).trans (le_of_eq ?_))
    rw [sum_comm]; refine sum_congr rfl fun t' _ ↦ ?_
    simp only [term, ← mul_sum]; rw [rainbowEdges_def, sum_filter]
  have hint_Φ : ∫ c, Φ c ∂(coloringMeasure X q) ≤ μZ / (3 * M) := by
    dsimp only [Φ]; rw [integral_coloringMeasure_sum]
    have hterm_int : ∀ t' ∈ Icc 1 r, ∫ c, ((θ t')⁻¹ * ∑ B ∈ ℋ,
        if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ)
        else 0) ∂(coloringMeasure X q) ≤ μZ / M * (4⁻¹ : ℝ) ^ t' := fun t' ht' ↦ by
      by_cases hθ0 : θ t' = 0
      · simp only [hθ0, inv_zero, zero_mul, integral_zero]; positivity
      · have hθ_pos : 0 < θ t' := lt_of_le_of_ne (hθ_nn t') (Ne.symm hθ0)
        rw [integral_const_mul, integral_coloringMeasure_sum]
        have hsum_B : ∑ B ∈ ℋ, ∫ c, (if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ)
              else 0) ∂(coloringMeasure X q) ≤ μZ * (qFac t' * g t' * (ℋ.card : ℝ)) := by
          rw [sum_congr rfl fun B hB ↦ integral_indicator_overlapCountRainbow hq hsz hB t']
          refine (sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hover_pw B hB t' (mem_Icc.mp ht').1)
              hpR_pos.le) (hqFac_nn t')).trans ?_
          simp only [sum_const, nsmul_eq_mul, μZ]; exact le_of_eq (by ring)
        have hθ_eq : θ t' = (M * (4 : ℝ) ^ t') * (qFac t' * g t' * (ℋ.card : ℝ)) := by
          dsimp only [θ]; ring
        have hb_ne : qFac t' * g t' * (ℋ.card : ℝ) ≠ 0 := right_ne_zero_of_mul (hθ_eq ▸ hθ0)
        have halg : ∀ (a b : ℝ), b ≠ 0 →
            ((M * (4 : ℝ) ^ t') * b)⁻¹ * (a * b) ≤ a / M * (4⁻¹ : ℝ) ^ t' := fun _ b hb ↦ by
          rw [inv_pow]; have hM_ne : M ≠ 0 := hM_pos.ne'; field_simp [hb, hM_ne]; exact le_rfl
        exact (mul_le_mul_of_nonneg_left hsum_B (inv_nonneg.mpr hθ_pos.le)).trans
          (hθ_eq ▸ halg μZ _ hb_ne)
    exact ((sum_le_sum hterm_int).trans (le_of_eq (mul_sum _ _ _).symm)).trans
      ((mul_le_mul_of_nonneg_left (sum_Icc_quarter_pow_le_third r) (by positivity)).trans
        (le_of_eq (by ring)))
  have hint_le : ∫ c, badFun c ∂(coloringMeasure X q) ≤ μZ / (3 * M) := by
    refine (?_ : ∫ c, badFun c ∂(coloringMeasure X q) ≤ ∫ c, Φ c ∂(coloringMeasure X q)).trans
      hint_Φ
    simp_rw [coloringMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, coe_univ,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hpointwise c) (by positivity)
  have hE₂ : (coloringMeasure X q).real {c | badFun c > (1 / 4 : ℝ) * μZ} ≤ ε / 4 := by
    have h43M : (coloringMeasure X q).real {c | badFun c > (1 / 4 : ℝ) * μZ} ≤ 4 / (3 * M) := by
      refine (measureReal_gt_le_of_integral_le (fun _ ↦ Nat.cast_nonneg _) (by positivity)
        hint_le).trans_eq ?_
      have := hμZ_pos.ne'; have := hM_pos.ne'; field_simp
    refine h43M.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith : 3 * (32 / ε) ≤ 3 * M)).trans ?_)
    have h32_eq : 4 / (3 * (32 / ε)) = ε / 24 := by have := hε.ne'; field_simp; ring
    linarith
  let E₁ : Set (X → Fin q) := {c | |((rainbowEdges ℋ c).card : ℝ) - μZ| > (1 / 4 : ℝ) * μZ}
  let E₂ : Set (X → Fin q) := {c | badFun c > (1 / 4 : ℝ) * μZ}
  have hE₁ : (coloringMeasure X q).real E₁ ≤ ε / 4 :=
    hcheb ((le_max_right 1 r₀).trans hr) hκ hrq hsz hspread htrans hp1
  refine measureReal_ge_one_sub_of_compl_le (T := E₁ ∪ E₂) (fun c hc ↦ ?_)
    ((measureReal_union_le E₁ E₂).trans (by linarith))
  by_cases hc1 : |((rainbowEdges ℋ c).card : ℝ) - μZ| ≤ (1 / 4 : ℝ) * μZ
  · by_cases hc2 : badFun c ≤ (1 / 4 : ℝ) * μZ
    · exfalso; refine hc ⟨hc1, hc2, ?_⟩
      have hpart : badFun c + ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) =
          ((rainbowEdges ℋ c).card : ℝ) := by
        dsimp only [badFun]
        exact_mod_cast card_sdiff_add_card_eq_card (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M)
      linarith [(abs_le.mp hc1).1]
    · exact Or.inr (lt_of_not_ge hc2)
  · exact Or.inl (lt_of_not_ge hc1)

/-- Stage 2 sample-success bound: on any Stage 1 good coloring `c` where
`|ℋ*(c) - μZ| ≤ (1 / 4) * μZ` and `|ℋ*(c) \ ℋ**(c)| ≤ (1 / 4) * μZ`, a uniform `m`-subset `W₀`
is simultaneously a success sample for `rainbowEdges ℋ c` (`ℋ*(c)`) and for
`wellBehavedRainbowEdges ℋ c r κ α K₀ M` (`ℋ**(c)`) with probability at least `1 - c₀ ^ ω`. -/
theorem lemma_clt2020a.{u} {α K₀ M : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hM : 1 ≤ M) :
    ∃ c₀ : ℝ, (0 < c₀ ∧ c₀ < 1) ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q m ω : ℕ} {κ : ℝ}
        {ℋ : Finset (Finset X)} {c : X → Fin q},
        1 ≤ r → κ₀ ≤ κ → r ≤ q → C₀ * (Fintype.card X : ℝ) / κ ≤ (m : ℝ) → m ≤ Fintype.card X →
        (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ → ConditionP1 ℋ r κ α K₀ →
        |((rainbowEdges ℋ c).card : ℝ) -
            (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| ≤
          (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) →
        ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) ≤
          (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) →
        (subsetCardMeasure X m).real
          {W₀ : Finset X | IsSuccessSample (rainbowEdges ℋ c) ω W₀ ∧
            IsSuccessSample (wellBehavedRainbowEdges ℋ c r κ α K₀ M) ω W₀} ≥ 1 - c₀ ^ ω := by
  let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α))); let K₁ : ℝ := 8 * Real.exp 1 * L
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 96 * M * K₁, by positivity, max 1 (2 * K₁),
    le_max_left _ _,
    fun {X} _ _ {r q m ω κ ℋ c} hr hκ hrq hm_ge hm_le hsz hspread _ hconc hsdiff ↦ ?_⟩
  classical
  have := isProbabilityMeasure_subsetCardMeasure X hm_le
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · simp only [pow_zero, sub_self, ge_iff_le, measureReal_nonneg]
  · let ℋstar := rainbowEdges ℋ c; let ℋ'' := wellBehavedRainbowEdges ℋ c r κ α K₀ M
    let μZ : ℝ := (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)
    have hpart : ((ℋstar \ ℋ'').card : ℝ) + (ℋ''.card : ℝ) = (ℋstar.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M)
    have hwb : (1 / 2 : ℝ) * μZ ≤ (ℋ''.card : ℝ) := by linarith [(abs_le.mp hconc).1]
    refine measureReal_ge_one_sub_of_compl_le (fun W₀ hW₀ ↦ ?_)
      (subsetCardMeasure_bad_wellBehaved_gt_le hα hK₀ hM hr hω hκ hrq hm_ge hm_le hsz hspread hwb)
    change ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ) > (1 / 6 : ℝ) * (ℋ''.card : ℝ)
    by_contra hle; have hbad''_le := not_lt.mp hle
    have hsucc'' : IsSuccessSample ℋ'' ω W₀ := isSuccessSample_iff_of_decidable.mpr
      (hbad''_le.trans (by linarith [Nat.cast_nonneg (α := ℝ) ℋ''.card]))
    have hbad_sub : ℋstar.filter (fun A ↦ IsBadPair ℋstar ω A W₀) ⊆
        (ℋstar \ ℋ'') ∪ ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀) := fun A hA ↦ by
      obtain ⟨hA_mem, hA_bad⟩ := mem_filter.mp hA
      by_cases hA'' : A ∈ ℋ''
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hA'', hA_bad.of_subset (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M) hA''⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hA_mem, hA''⟩)
    have hbadStar_le : ((ℋstar.filter (fun A ↦ IsBadPair ℋstar ω A W₀)).card : ℝ) ≤
        ((ℋstar \ ℋ'').card : ℝ) + ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ) := by
      exact_mod_cast (card_le_card hbad_sub).trans (card_union_le _ _)
    have hℋ''_le : (ℋ''.card : ℝ) ≤ (ℋstar.card : ℝ) := by
      exact_mod_cast card_le_card (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M)
    have hsuccStar : IsSuccessSample ℋstar ω W₀ := isSuccessSample_iff_of_decidable.mpr
      (by linarith [(abs_le.mp hconc).1])
    exact hW₀ ⟨hsuccStar, hsucc''⟩

/-- Projection corollary of `lemma_clt2020a` to `IsSuccessSample (rainbowEdges ℋ c) ω W₀`. -/
theorem lemma_clt2020a_rainbowEdges.{u} {α K₀ M : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hM : 1 ≤ M) :
    ∃ c₀ : ℝ, (0 < c₀ ∧ c₀ < 1) ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q m ω : ℕ} {κ : ℝ}
        {ℋ : Finset (Finset X)} {c : X → Fin q},
        1 ≤ r → κ₀ ≤ κ → r ≤ q → C₀ * (Fintype.card X : ℝ) / κ ≤ (m : ℝ) → m ≤ Fintype.card X →
        (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ → ConditionP1 ℋ r κ α K₀ →
        |((rainbowEdges ℋ c).card : ℝ) -
            (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| ≤
          (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) →
        ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) ≤
          (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) →
        (subsetCardMeasure X m).real
          {W₀ : Finset X | IsSuccessSample (rainbowEdges ℋ c) ω W₀} ≥ 1 - c₀ ^ ω := by
  obtain ⟨c₀, hc₀, C₀, hC₀, κ₀, hκ₀, hmain⟩ := lemma_clt2020a.{u} hα hK₀ hM
  refine ⟨c₀, hc₀, C₀, hC₀, κ₀, hκ₀,
    fun hr hκ hrq hm_ge hm_le hsz hspread hp1 hconc hsdiff ↦ ?_⟩
  have := isProbabilityMeasure_subsetCardMeasure _ hm_le
  exact (hmain hr hκ hrq hm_ge hm_le hsz hspread hp1 hconc hsdiff).trans
    (measureReal_mono fun _ hW₀ ↦ hW₀.1)

end Papers.arxiv_2210_08534
