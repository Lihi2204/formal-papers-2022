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

public import Papers.arxiv_2210_08534.StageTwoLemma
public import Papers.arxiv_2210_08534.StageThreeCoupling

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance

/-!
# Stage 3 Remainder Chebyshev Concentration

Stage 3 second-moment concentration on minimal remainders (Section 2.3, `\label{fin}`) for Bell
and Frieze (`arXiv:2210.08534`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.08534».stageThree_setBernoulli_ge`: Stage 3 remainder completion bound on a
  fixed good `(c, W₀)` pair via Chebyshev's inequality with auxiliary Bernoulli balancing coins.

## Source correspondence
Section 2.3 (`\label{fin}`, lines 371–420) of `main.tex`
(`arXiv:2210.08534v2`).
-/

public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Stage 3 Auxiliary Coin Expectations and Second-Moment Bound -/

section StageThreeChebyshev

private lemma measurableSet_superset_finset {X : Type*} (T : Finset X) :
    MeasurableSet {W₁ : Set X | (T : Set X) ⊆ W₁} := by
  have heq : {W₁ : Set X | (T : Set X) ⊆ W₁} =
      MeasurableEquiv.setOfPred.symm ⁻¹' (Set.pi (T : Set X) (fun _ ↦ ({True} : Set Prop))) := by
    ext W₁
    change (T : Set X) ⊆ W₁ ↔
      ∀ i ∈ (T : Set X), MeasurableEquiv.setOfPred.symm W₁ i ∈ ({True} : Set Prop)
    simp [Set.subset_def]
  rw [heq]
  exact (MeasurableSet.pi T.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete).preimage
    MeasurableEquiv.setOfPred.symm.measurable

private lemma integral_setBernoulli_superset_indicator {X : Type*}
    {U T : Finset X} (hTU : T ⊆ U) (p₁ : unitInterval) :
    ∫ W₁ : Set X,
        Set.indicator {W₁ : Set X | (T : Set X) ⊆ W₁} (1 : Set X → ℝ) W₁
        ∂setBer((U : Set X), p₁) =
      (p₁ : ℝ) ^ T.card := by
  rw [integral_indicator_one (measurableSet_superset_finset T),
    setBernoulli_real_superset hTU p₁]

private lemma integral_pi_bernoulli_eval {ι : Type*} [Fintype ι]
    (q : ι → unitInterval) (i : ι) :
    ∫ y : ι → Bool, (if y i = true then (1 : ℝ) else 0) ∂(Measure.pi fun a ↦ Ber(true, false, q a))
      = (q i : ℝ) := by
  have hmp := MeasureTheory.measurePreserving_eval (fun a ↦ Ber(true, false, q a)) i
  let f : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  change ∫ y : ι → Bool, f (Function.eval i y) ∂(Measure.pi fun a ↦ Ber(true, false, q a)) =
    (q i : ℝ)
  rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply i)
    StronglyMeasurable.of_discrete, hmp.map_eq, integral_bernoulliMeasure]
  simp [f]

private lemma integral_pi_bernoulli_mul_ne {ι : Type*} [Fintype ι]
    (q : ι → unitInterval) {i j : ι} (hij : i ≠ j) :
    ∫ y : ι → Bool,
        (if y i = true then (1 : ℝ) else 0) * (if y j = true then (1 : ℝ) else 0)
      ∂(Measure.pi fun a ↦ Ber(true, false, q a)) = (q i : ℝ) * (q j : ℝ) := by
  classical
  let S : Set (ι → Bool) := Set.univ.pi (fun a ↦
    if a = i then ({true} : Set Bool) else if a = j then ({true} : Set Bool) else Set.univ)
  have hind : (fun y : ι → Bool ↦
        (if y i = true then (1 : ℝ) else 0) * (if y j = true then (1 : ℝ) else 0)) =
      S.indicator (1 : (ι → Bool) → ℝ) := by
    ext y
    by_cases hyi : y i = true <;> by_cases hyj : y j = true
    · have hyS : y ∈ S := by
        intro a _; dsimp only; split_ifs with hai haj
        · subst hai; exact hyi
        · subst haj; exact hyj
        · trivial
      simp [hyi, hyj, Set.indicator_of_mem hyS]
    · have hyS : y ∉ S := fun h ↦ hyj (by simpa [S, hij.symm] using h j (Set.mem_univ j))
      simp [hyi, hyj, Set.indicator_of_notMem hyS]
    · have hyS : y ∉ S := fun h ↦ hyi (by simpa [S] using h i (Set.mem_univ i))
      simp [hyi, hyj, Set.indicator_of_notMem hyS]
    · have hyS : y ∉ S := fun h ↦ hyi (by simpa [S] using h i (Set.mem_univ i))
      simp [hyi, hyj, Set.indicator_of_notMem hyS]
  rw [hind, integral_indicator_one MeasurableSet.of_discrete, measureReal_def, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  have hji : j ∈ (univ.erase i : Finset ι) := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ hji]
  have hrest : ∏ a ∈ (univ.erase i).erase j,
      (Ber(true, false, q a) (if a = i then {true} else if a = j then {true} else Set.univ)).toReal
      = 1 := by
    refine prod_eq_one fun a ha ↦ ?_
    have haj : a ≠ j := (mem_erase.mp ha).1
    have hai : a ≠ i := (mem_erase.mp (mem_erase.mp ha).2).1
    simp [hai, haj]
  rw [hrest, one_mul]
  have h1 : (Ber(true, false, q i) ({true} : Set Bool)).toReal = (q i : ℝ) := by
    rw [← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem (q i) MeasurableSet.of_discrete rfl (by simp)
  have h2 : (Ber(true, false, q j) ({true} : Set Bool)).toReal = (q j : ℝ) := by
    rw [← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem (q j) MeasurableSet.of_discrete rfl (by simp)
  simp only [↓reduceIte, hij.symm, h1, h2]
  ring

private lemma sum_Icc_pow_le_two_mul_pow' {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (a b : ℕ) :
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

/-- Stage 3 completion bound on a fixed Stage 1/Stage 2 good pair `(c, W₀)`: if `ℋ**(c)` has size
at least `(1 / 2) * |ℋ| * (q)_r / q^r` and `W₀` is an `ω`-success sample for `ℋ**(c)`, then a
`setBernoulli` sample `W₁ ⊆ univ \ W₀` at density `p₁ = m₀ / |X|` completes a rainbow hyperedge
`B ∈ ℋ**(c)` inside `W₀ ∪ W₁` with probability at least `1 - δ` whenever `r` and `m₀` are
sufficiently large. -/
theorem stageThree_setBernoulli_ge {X : Type*} [Fintype X] [DecidableEq X]
    {r q m₀ ω : ℕ} {δ κ α K₀ M : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hM : 1 ≤ M)
    (hr : 1 ≤ r) (hω : 1 ≤ ω) (hrq : r ≤ q)
    (hκ : max 1 (2 * (4 * Real.exp 1 * max 1 (max K₀ (Real.exp (Real.log 2 / α))))) ≤ κ)
    (hm₀_ge : (max 1 (32 * M / δ *
      (4 * Real.exp 1 * max 1 (max K₀ (Real.exp (Real.log 2 / α)))))) *
        (Fintype.card X : ℝ) / κ ≤ (m₀ : ℝ))
    (hr_large : (κ / (max 1 (32 * M / δ *
      (4 * Real.exp 1 * max 1 (max K₀ (Real.exp (Real.log 2 / α))))))) ^ ω * (8 / δ) ≤
        (κ / Real.exp 1) ^ r)
    {ℋ : Finset (Finset X)} (hsz : (ℋ : Set (Finset X)).Sized r) (hspread : ℋ.IsRSpread κ)
    {c : X → Fin q} {W₀ : Finset X}
    (hwb : (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
      ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ))
    (hsucc : IsSuccessSample (wellBehavedRainbowEdges ℋ c r κ α K₀ M) ω W₀)
    (p₁ : unitInterval) (hp₁ : (p₁ : ℝ) = (m₀ : ℝ) / (Fintype.card X : ℝ)) :
    setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
      {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
        ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧
          ∃ B ∈ rainbowEdges ℋ c, B ⊆ W₀ ∪ W₁f} ≥ 1 - δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · linarith [measureReal_nonneg (μ := setBer(((univ \ W₀ : Finset X) : Set X), p₁))
      (s := {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
        ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ ∃ B ∈ rainbowEdges ℋ c, B ⊆ W₀ ∪ W₁f})]
  push Not at hδ1
  obtain ⟨hκ_pos, -, -⟩ := Finset.isRSpread_iff.mp hspread
  have hX_pos_nat : 0 < Fintype.card X := by
    have := le_card_of_isRSpread_sized hspread hsz hr
    have : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_lt_of_le hκ_pos this
    exact_mod_cast this
  let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α)))
  let K₂ : ℝ := 4 * Real.exp 1 * L
  let C₁ : ℝ := max 1 (32 * M / δ * K₂)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₂_pos : 0 < K₂ := by positivity
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₁_ge_bound : 32 * M / δ * K₂ ≤ C₁ := le_max_right _ _
  have hp₁_pos : 0 < (p₁ : ℝ) := by
    rw [hp₁]
    have hm₀_pos_R : 0 < (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hm₀_ge
    exact div_pos hm₀_pos_R (Nat.cast_pos.mpr hX_pos_nat)
  have hp₁_ge : C₁ / κ ≤ (p₁ : ℝ) := by
    rw [hp₁, le_div_iff₀ (Nat.cast_pos.mpr hX_pos_nat), div_mul_eq_mul_div]
    exact hm₀_ge
  let ℋ'' := wellBehavedRainbowEdges ℋ c r κ α K₀ M
  have hsz'' : (ℋ'' : Set (Finset X)).Sized r := fun B hB ↦
    hsz (rainbowEdges_subset ℋ c (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M hB))
  have hℋ''_card_ge : (1 / 2 : ℝ) * (κ / Real.exp 1) ^ r ≤ (ℋ''.card : ℝ) := by
    have h1 : κ ^ r ≤ (ℋ.card : ℝ) := card_ge_pow_of_isRSpread hspread hsz
    have h2 : (Real.exp 1)⁻¹ ^ r ≤ (q.descFactorial r : ℝ) / (q : ℝ) ^ r := by
      rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      exact descFactorial_div_pow_ge_exp_neg hrq
    have hprod : (κ / Real.exp 1) ^ r ≤
        (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) := by
      rw [div_eq_mul_inv, mul_pow]
      exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    linarith
  have hℋ''_pos : 0 < (ℋ''.card : ℝ) := lt_of_lt_of_le (by positivity) hℋ''_card_ge
  let goodA := ℋ''.filter (fun A ↦ ¬ IsBadPair ℋ'' ω A W₀)
  have hgoodA_card : (1 / 2 : ℝ) * (ℋ''.card : ℝ) ≤ (goodA.card : ℝ) := by
    have hbad : ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ) ≤ (ℋ''.card : ℝ) / 2 :=
      isSuccessSample_iff_of_decidable.mp hsucc
    have hpart_nat :
        (ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card + goodA.card = ℋ''.card :=
      card_filter_add_card_filter_not (s := ℋ'') (fun A ↦ IsBadPair ℋ'' ω A W₀)
    have hpart :
        ((ℋ''.filter (fun A ↦ IsBadPair ℋ'' ω A W₀)).card : ℝ) + (goodA.card : ℝ) =
          (ℋ''.card : ℝ) := by exact_mod_cast hpart_nat
    linarith
  have hgoodA_pos : 0 < (goodA.card : ℝ) := lt_of_lt_of_le (by positivity) hgoodA_card
  let U : Finset X := univ \ W₀
  let SuccSet : Set (Set X) := {W₁ : Set X | W₁ ⊆ (U : Set X) ∧
    ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ ∃ B ∈ rainbowEdges ℋ c, B ⊆ W₀ ∪ W₁f}
  by_cases hex0 : ∃ A ∈ goodA, minRemainder ℋ'' A W₀ = ∅
  · obtain ⟨A, hAg, hrem0⟩ := hex0
    have hA'' : A ∈ ℋ'' := (mem_filter.mp hAg).1
    obtain ⟨B, hB'', _, hBsdiff⟩ := exists_mem_subset_union_sdiff_eq_minRemainder hA'' W₀
    have hBW₀ : B ⊆ W₀ := sdiff_eq_empty_iff_subset.mp (hBsdiff.trans hrem0)
    have hBrain : B ∈ rainbowEdges ℋ c := wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M hB''
    have hae : ∀ᵐ W₁ ∂setBer((U : Set X), p₁), W₁ ∈ SuccSet := by
      filter_upwards [setBernoulli_ae_subset (u := (U : Set X)) (p := p₁)] with W₁ hWU
      have hfin : W₁.Finite := U.finite_toSet.subset hWU
      refine ⟨hWU, hfin.toFinset, hfin.coe_toFinset, B, hBrain, hBW₀.trans subset_union_left⟩
    have hprob1 : setBer((U : Set X), p₁).real SuccSet = 1 := by
      have hcongr : SuccSet =ᵐ[setBer((U : Set X), p₁)] Set.univ :=
        Filter.Eventually.mono hae fun _ h ↦ ⟨fun _ ↦ trivial, fun _ ↦ h⟩
      rw [measureReal_congr hcongr, probReal_univ]
    linarith
  · push Not at hex0
    have hrem_bounds : ∀ A ∈ goodA,
        1 ≤ (minRemainder ℋ'' A W₀).card ∧ (minRemainder ℋ'' A W₀).card < ω := fun A hA ↦
      ⟨card_pos.mpr (hex0 A hA),
        lt_of_not_ge (mt isBadPair_iff.mpr (mem_filter.mp hA).2)⟩
    have hrem_sub_U : ∀ A ∈ goodA, minRemainder ℋ'' A W₀ ⊆ U := fun A _ x hx ↦
      mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp (disjoint_minRemainder ℋ'' A W₀) hx⟩
    let qA (a : goodA) : unitInterval :=
      ⟨(p₁ : ℝ) ^ (ω - (minRemainder ℋ'' a.1 W₀).card),
        ⟨pow_nonneg p₁.2.1 _, pow_le_one₀ p₁.2.1 p₁.2.2⟩⟩
    let νCoin : Measure (goodA → Bool) := Measure.pi fun a : goodA ↦ Ber(true, false, qA a)
    let μ₃ : Measure (Set X × (goodA → Bool)) := setBer((U : Set X), p₁).prod νCoin
    let indW (a : goodA) (W₁ : Set X) : ℝ :=
      Set.indicator {W₁ : Set X | (minRemainder ℋ'' a.1 W₀ : Set X) ⊆ W₁}
        (1 : Set X → ℝ) W₁
    let indY (a : goodA) (y : goodA → Bool) : ℝ := if y a = true then 1 else 0
    let ZA (a : goodA) (z : Set X × (goodA → Bool)) : ℝ := indW a z.1 * indY a z.2
    let sumZ (z : Set X × (goodA → Bool)) : ℝ := ∑ a : goodA, ZA a z
    have hmeasW (a : goodA) : Measurable (indW a) :=
      measurable_const.indicator (measurableSet_superset_finset _)
    have hmeasY (a : goodA) : Measurable (indY a) := Measurable.of_discrete
    have hmeasZ (a : goodA) : Measurable (ZA a) :=
      (hmeasW a).comp measurable_fst |>.mul ((hmeasY a).comp measurable_snd)
    have hZA_bdd (a : goodA) (z : Set X × (goodA → Bool)) : ‖ZA a z‖ ≤ 1 := by
      dsimp only [ZA, indW, indY]
      by_cases h1 : (minRemainder ℋ'' a.1 W₀ : Set X) ⊆ z.1 <;>
        by_cases h2 : z.2 a = true <;>
        simp [Set.indicator, Set.mem_ofPred_eq, h1, h2]
    have hMemLp (a : goodA) : MemLp (ZA a) 2 μ₃ :=
      MemLp.of_bound (hmeasZ a).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hZA_bdd a))
    have hmeanA (a : goodA) : μ₃[ZA a] = (p₁ : ℝ) ^ ω := by
      dsimp only [ZA, μ₃]
      rw [integral_prod_mul (indW a) (indY a),
        integral_setBernoulli_superset_indicator (hrem_sub_U a.1 a.2) p₁,
        integral_pi_bernoulli_eval qA a]
      change (p₁ : ℝ) ^ (minRemainder ℋ'' a.1 W₀).card *
        (p₁ : ℝ) ^ (ω - (minRemainder ℋ'' a.1 W₀).card) = (p₁ : ℝ) ^ ω
      rw [← pow_add, Nat.add_sub_of_le (hrem_bounds a.1 a.2).2.le]
    have hmeanSum : μ₃[sumZ] = (goodA.card : ℝ) * (p₁ : ℝ) ^ ω := by
      dsimp only [sumZ]
      rw [integral_finsetSum univ fun a _ ↦ (hMemLp a).integrable one_le_two]
      simp_rw [hmeanA, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hZA_sq (a : goodA) (z : Set X × (goodA → Bool)) : (ZA a z) * (ZA a z) = ZA a z := by
      dsimp only [ZA, indW, indY]
      by_cases h1 : (minRemainder ℋ'' a.1 W₀ : Set X) ⊆ z.1 <;>
        by_cases h2 : z.2 a = true <;>
        simp [Set.indicator, Set.mem_ofPred_eq, h1, h2]
    have hcov_self (a : goodA) : cov[ZA a, ZA a; μ₃] ≤ (p₁ : ℝ) ^ ω := by
      rw [covariance_eq_sub (hMemLp a) (hMemLp a)]
      have hmul : ZA a * ZA a = ZA a := funext (hZA_sq a)
      rw [hmul, hmeanA a]
      linarith [sq_nonneg ((p₁ : ℝ) ^ ω)]
    have hcov_ne {a₁ a₂ : goodA} (hne : a₁ ≠ a₂) :
        cov[ZA a₁, ZA a₂; μ₃] =
          (p₁ : ℝ) ^ (2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card) -
            (p₁ : ℝ) ^ (2 * ω) := by
      rw [covariance_eq_sub (hMemLp a₁) (hMemLp a₂), hmeanA a₁, hmeanA a₂]
      have hprod_fn : (ZA a₁ * ZA a₂ : Set X × (goodA → Bool) → ℝ) =
          fun z ↦ (indW a₁ z.1 * indW a₂ z.1) * (indY a₁ z.2 * indY a₂ z.2) := by
        ext z; dsimp [ZA]; ring
      rw [hprod_fn]
      change (∫ z, (indW a₁ z.1 * indW a₂ z.1) * (indY a₁ z.2 * indY a₂ z.2)
          ∂(setBer((U : Set X), p₁).prod νCoin)) -
        (p₁ : ℝ) ^ ω * (p₁ : ℝ) ^ ω = _
      rw [integral_prod_mul (fun W₁ ↦ indW a₁ W₁ * indW a₂ W₁)
        (fun y ↦ indY a₁ y * indY a₂ y)]
      have hindW_mul : (fun W₁ : Set X ↦ indW a₁ W₁ * indW a₂ W₁) =
          Set.indicator
            {W₁ : Set X | ((minRemainder ℋ'' a₁.1 W₀ ∪ minRemainder ℋ'' a₂.1 W₀ : Finset X) :
              Set X) ⊆ W₁}
            (1 : Set X → ℝ) := by
        ext W₁
        dsimp only [indW]
        by_cases h1 : (minRemainder ℋ'' a₁.1 W₀ : Set X) ⊆ W₁ <;>
          by_cases h2 : (minRemainder ℋ'' a₂.1 W₀ : Set X) ⊆ W₁ <;>
          simp [Set.indicator, Set.mem_ofPred_eq, h1, h2, coe_union, Set.union_subset_iff]
      rw [hindW_mul, integral_setBernoulli_superset_indicator
        (union_subset (hrem_sub_U a₁.1 a₁.2) (hrem_sub_U a₂.1 a₂.2)) p₁,
        integral_pi_bernoulli_mul_ne qA hne]
      have hcard_u : (minRemainder ℋ'' a₁.1 W₀ ∪ minRemainder ℋ'' a₂.1 W₀).card +
          (ω - (minRemainder ℋ'' a₁.1 W₀).card) + (ω - (minRemainder ℋ'' a₂.1 W₀).card) =
          2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card := by
        have hiu := card_union_add_card_inter
          (minRemainder ℋ'' a₁.1 W₀) (minRemainder ℋ'' a₂.1 W₀)
        have hle1 := (hrem_bounds a₁.1 a₁.2).2.le
        have hle2 := (hrem_bounds a₂.1 a₂.2).2.le
        have hinter_le : (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card ≤
            (minRemainder ℋ'' a₁.1 W₀).card := card_le_card inter_subset_left
        omega
      change (p₁ : ℝ) ^ (minRemainder ℋ'' a₁.1 W₀ ∪ minRemainder ℋ'' a₂.1 W₀).card *
          ((p₁ : ℝ) ^ (ω - (minRemainder ℋ'' a₁.1 W₀).card) *
            (p₁ : ℝ) ^ (ω - (minRemainder ℋ'' a₂.1 W₀).card)) -
          (p₁ : ℝ) ^ ω * (p₁ : ℝ) ^ ω = _
      rw [← pow_add, ← pow_add, ← Nat.add_assoc, hcard_u, ← pow_add, ← two_mul]
    have hcov_disj {a₁ a₂ : goodA}
        (hdisj : (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = 0) :
        cov[ZA a₁, ZA a₂; μ₃] = 0 := by
      have hne : a₁ ≠ a₂ := by
        intro heq; subst heq
        have h1 := (hrem_bounds a₁.1 a₁.2).1
        rw [inter_self] at hdisj; omega
      rw [hcov_ne hne, hdisj, Nat.sub_zero, sub_self]
    have hcov_pos_le {a₁ a₂ : goodA} (hne : a₁ ≠ a₂) :
        cov[ZA a₁, ZA a₂; μ₃] ≤
          if (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = 0 then 0
          else (p₁ : ℝ) ^ (2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card) := by
      split_ifs with h0
      · exact (hcov_disj h0).le
      · rw [hcov_ne hne]; linarith [pow_nonneg p₁.2.1 (2 * ω)]
    have hrow_cov (a₁ : goodA) :
        ∑ a₂ ∈ univ.erase a₁, cov[ZA a₁, ZA a₂; μ₃] ≤
          (δ / 2) * (goodA.card : ℝ) * (p₁ : ℝ) ^ (2 * ω) := by
      have ha₁'' : a₁.1 ∈ ℋ'' := (mem_filter.mp a₁.2).1
      let B₁ := minRemainderWitness ℋ'' a₁.1 W₀
      have hB₁_mem : B₁ ∈ ℋ'' := (minRemainderWitness_spec ha₁'' W₀).1
      have hR₁_sub_B₁ : minRemainder ℋ'' a₁.1 W₀ ⊆ B₁ := sdiff_subset
      have hstep_pt : ∑ a₂ ∈ univ.erase a₁, cov[ZA a₁, ZA a₂; μ₃] ≤
          ∑ t ∈ Icc 1 ω,
            (((goodA.filter (fun A₂ ↦
              (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card : ℕ) : ℝ) *
              (p₁ : ℝ) ^ (2 * ω - t) := by
        have hle1 : ∑ a₂ ∈ univ.erase a₁, cov[ZA a₁, ZA a₂; μ₃] ≤
            ∑ a₂ ∈ univ.erase a₁,
              (if (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = 0 then (0 : ℝ)
               else (p₁ : ℝ) ^
                 (2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card)) :=
          sum_le_sum fun a₂ ha₂ ↦ hcov_pos_le (ne_of_mem_erase ha₂).symm
        refine hle1.trans ?_
        rw [← sum_filter_ne_zero]
        let S_nz := (univ.erase a₁).filter fun a₂ : goodA ↦
          (if (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = 0 then (0 : ℝ)
           else (p₁ : ℝ) ^ (2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card))
            ≠ 0
        have hmaps : ∀ a₂ ∈ S_nz,
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card ∈ Icc 1 ω := by
          intro a₂ ha₂
          have hnz := (mem_filter.mp ha₂).2
          have hcard_ne0 : (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card ≠ 0 := by
            intro h0; simp [h0] at hnz
          have hcard_lt : (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card < ω :=
            (card_le_card inter_subset_left).trans_lt (hrem_bounds a₁.1 a₁.2).2
          exact mem_Icc.mpr ⟨by omega, hcard_lt.le⟩
        rw [← sum_fiberwise_of_maps_to hmaps]
        refine sum_le_sum fun t ht ↦ ?_
        have ht_ne0 : t ≠ 0 := by have := (mem_Icc.mp ht).1; omega
        have hterm_eq : ∀ a₂ ∈ S_nz.filter (fun a₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = t),
            (if (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = 0 then (0 : ℝ)
             else (p₁ : ℝ) ^
               (2 * ω - (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card)) =
              (p₁ : ℝ) ^ (2 * ω - t) := fun a₂ ha₂ ↦ by
          rw [(mem_filter.mp ha₂).2, ite_eq_right_iff.mpr fun h ↦ absurd h ht_ne0]
        rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p₁.2.1 _)
        have hinj_nat : (S_nz.filter (fun a₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' a₂.1 W₀).card = t)).card ≤
            (goodA.filter (fun A₂ ↦
              (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card :=
          card_le_card_of_injOn (t := goodA.filter (fun A₂ ↦
              (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t))
            Subtype.val
            (fun a₂ ha₂ ↦ mem_coe.mpr (mem_filter.mpr ⟨a₂.2, (mem_filter.mp ha₂).2⟩))
            (fun _ _ _ _ h ↦ Subtype.ext h)
        exact_mod_cast hinj_nat
      have hcount_t : ∀ t ∈ Icc 1 ω,
          (((goodA.filter (fun A₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card : ℕ) : ℝ) ≤
            4 * M * (K₂ / κ) ^ t * (ℋ''.card : ℝ) := fun t ht ↦ by
        have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
        have hsub_ov : goodA.filter (fun A₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t) ⊆
            (Icc t r).biUnion (fun s ↦ ℋ''.filter (fun A₂ ↦ (A₂ ∩ B₁).card = s)) := by
          intro A₂ hA₂
          obtain ⟨hA₂g, hcard_t⟩ := mem_filter.mp hA₂
          have hA₂'' : A₂ ∈ ℋ'' := (mem_filter.mp hA₂g).1
          have hsub_inter : minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀ ⊆ A₂ ∩ B₁ := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
            exact mem_inter.mpr ⟨(minRemainder_subset_sdiff hA₂'' W₀ hx2 |> mem_sdiff.mp).1,
              hR₁_sub_B₁ hx1⟩
          have hs_ge : t ≤ (A₂ ∩ B₁).card := hcard_t ▸ card_le_card hsub_inter
          have hs_le : (A₂ ∩ B₁).card ≤ r := (card_le_card inter_subset_left).trans_eq (hsz'' hA₂'')
          exact mem_biUnion.mpr ⟨(A₂ ∩ B₁).card, mem_Icc.mpr ⟨hs_ge, hs_le⟩,
            mem_filter.mpr ⟨hA₂'', rfl⟩⟩
        have hnat_le : (goodA.filter (fun A₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card ≤
            ∑ s ∈ Icc t r, overlapCount ℋ'' B₁ s :=
          (card_le_card hsub_ov).trans card_biUnion_le
        have hreal_sum : (((goodA.filter (fun A₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card : ℕ) : ℝ) ≤
            ∑ s ∈ Icc t r, (overlapCount ℋ'' B₁ s : ℝ) := by exact_mod_cast hnat_le
        have hu_le : K₂ / κ ≤ 1 / 2 := by
          rw [div_le_iff₀ hκ_pos]
          have h2K₂ : 2 * K₂ ≤ κ := (le_max_right _ _).trans hκ
          linarith
        have hs_bound : ∀ s ∈ Icc t r,
            (overlapCount ℋ'' B₁ s : ℝ) ≤ 2 * M * (ℋ''.card : ℝ) * (K₂ / κ) ^ s := fun s hs ↦ by
          obtain ⟨hts, hsr⟩ := mem_Icc.mp hs
          exact (overlapCount_wellBehaved_le_geometric hα hK₀ hκ_pos (by linarith) hrq hwb hB₁_mem
            (ht1.trans hts) hsr).trans_eq (by dsimp [K₂, L]; ring)
        refine hreal_sum.trans (((sum_le_sum hs_bound).trans_eq (mul_sum _ _ _).symm).trans ?_)
        refine (mul_le_mul_of_nonneg_left
          (sum_Icc_pow_le_two_mul_pow' (by positivity) hu_le t r) (by positivity)).trans_eq ?_
        ring
      have hsum_t : ∑ t ∈ Icc 1 ω,
          (((goodA.filter (fun A₂ ↦
            (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card : ℕ) : ℝ) *
            (p₁ : ℝ) ^ (2 * ω - t) ≤
          8 * M * (goodA.card : ℝ) * (p₁ : ℝ) ^ (2 * ω) *
            ∑ t ∈ Icc 1 ω, (K₂ / (κ * (p₁ : ℝ))) ^ t := by
        rw [mul_sum]
        refine sum_le_sum fun t ht ↦ ?_
        have ht_le_2ω : t ≤ 2 * ω := (mem_Icc.mp ht).2.trans (by omega)
        have hp_split : (p₁ : ℝ) ^ (2 * ω - t) = (p₁ : ℝ) ^ (2 * ω) * ((p₁ : ℝ) ^ t)⁻¹ := by
          have hp_ne : (p₁ : ℝ) ^ t ≠ 0 := pow_ne_zero t hp₁_pos.ne'
          rw [eq_mul_inv_iff_mul_eq₀ hp_ne, ← pow_add, Nat.sub_add_cancel ht_le_2ω]
        have hcard2 : (ℋ''.card : ℝ) ≤ 2 * (goodA.card : ℝ) := by linarith
        calc (((goodA.filter (fun A₂ ↦
                (minRemainder ℋ'' a₁.1 W₀ ∩ minRemainder ℋ'' A₂ W₀).card = t)).card : ℕ) : ℝ) *
              (p₁ : ℝ) ^ (2 * ω - t)
            ≤ (4 * M * (K₂ / κ) ^ t * (ℋ''.card : ℝ)) * (p₁ : ℝ) ^ (2 * ω - t) :=
              mul_le_mul_of_nonneg_right (hcount_t t ht) (pow_nonneg p₁.2.1 _)
          _ ≤ (4 * M * (K₂ / κ) ^ t * (2 * (goodA.card : ℝ))) * (p₁ : ℝ) ^ (2 * ω - t) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard2 (by positivity)) (pow_nonneg p₁.2.1 _)
          _ = 8 * M * (goodA.card : ℝ) * (p₁ : ℝ) ^ (2 * ω) *
                ((K₂ / κ) ^ t * ((p₁ : ℝ) ^ t)⁻¹) := by rw [hp_split]; ring
          _ = 8 * M * (goodA.card : ℝ) * (p₁ : ℝ) ^ (2 * ω) * (K₂ / (κ * (p₁ : ℝ))) ^ t := by
              congr 1
              rw [← inv_pow, ← mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      have hratio_le : K₂ / (κ * (p₁ : ℝ)) ≤ δ / (32 * M) := by
        have hkp_ge : C₁ ≤ κ * (p₁ : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hκ_pos).mp hp₁_ge
        calc K₂ / (κ * (p₁ : ℝ)) ≤ K₂ / C₁ :=
              div_le_div_of_nonneg_left hK₂_pos.le hC₁_pos hkp_ge
          _ ≤ K₂ / (32 * M / δ * K₂) :=
              div_le_div_of_nonneg_left hK₂_pos.le (by positivity) hC₁_ge_bound
          _ = δ / (32 * M) := by
              have hK₂_ne := hK₂_pos.ne'
              have hδ_ne := hδ.ne'
              have hM_ne : M ≠ 0 := by linarith
              field_simp [hK₂_ne, hδ_ne, hM_ne]
      have hratio_half : K₂ / (κ * (p₁ : ℝ)) ≤ 1 / 2 :=
        hratio_le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
      have hgeo_sum : ∑ t ∈ Icc 1 ω, (K₂ / (κ * (p₁ : ℝ))) ^ t ≤ δ / (16 * M) := by
        refine (sum_Icc_pow_le_two_mul_pow' (by positivity) hratio_half 1 ω).trans ?_
        rw [pow_one]
        calc 2 * (K₂ / (κ * (p₁ : ℝ))) ≤ 2 * (δ / (32 * M)) :=
              mul_le_mul_of_nonneg_left hratio_le zero_le_two
          _ = δ / (16 * M) := by ring
      refine hstep_pt.trans (hsum_t.trans ?_)
      refine (mul_le_mul_of_nonneg_left hgeo_sum (by positivity)).trans_eq ?_
      have hM_ne : M ≠ 0 := by linarith
      field_simp [hM_ne]
      ring
    have hvar_le : Var[sumZ; μ₃] ≤ δ * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) ^ 2 := by
      have hsum_fn : sumZ = ∑ a : goodA, ZA a := by ext z; simp [sumZ]
      rw [hsum_fn, variance_sum hMemLp]
      have hsplit : ∑ a₁ : goodA, ∑ a₂ : goodA, cov[ZA a₁, ZA a₂; μ₃] =
          ∑ a₁ : goodA, (cov[ZA a₁, ZA a₁; μ₃] +
            ∑ a₂ ∈ univ.erase a₁, cov[ZA a₁, ZA a₂; μ₃]) :=
        sum_congr rfl fun a₁ _ ↦ (add_sum_erase univ (fun a₂ ↦ cov[ZA a₁, ZA a₂; μ₃])
          (mem_univ a₁)).symm
      rw [hsplit, sum_add_distrib]
      have hdiag : ∑ a₁ : goodA, cov[ZA a₁, ZA a₁; μ₃] ≤
          (δ / 2) * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) ^ 2 := by
        have hd1 : ∑ a₁ : goodA, cov[ZA a₁, ZA a₁; μ₃] ≤
            (goodA.card : ℝ) * (p₁ : ℝ) ^ ω :=
          (sum_le_sum fun a₁ _ ↦ hcov_self a₁).trans_eq
            (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul])
        have hgp_ge : 2 / δ ≤ (goodA.card : ℝ) * (p₁ : ℝ) ^ ω := by
          have hg_ge : (1 / 4 : ℝ) * (κ / Real.exp 1) ^ r ≤ (goodA.card : ℝ) := by linarith
          have hp_pow : (C₁ / κ) ^ ω ≤ (p₁ : ℝ) ^ ω :=
            pow_le_pow_left₀ (by positivity) hp₁_ge ω
          have hprod1 : (1 / 4 : ℝ) * ((κ / Real.exp 1) ^ r * (C₁ / κ) ^ ω) ≤
              (goodA.card : ℝ) * (p₁ : ℝ) ^ ω := by
            calc (1 / 4 : ℝ) * ((κ / Real.exp 1) ^ r * (C₁ / κ) ^ ω)
                = ((1 / 4 : ℝ) * (κ / Real.exp 1) ^ r) * (C₁ / κ) ^ ω := by ring
              _ ≤ (goodA.card : ℝ) * (p₁ : ℝ) ^ ω :=
                mul_le_mul hg_ge hp_pow (by positivity) (by positivity)
          have hprod2 : 2 / δ ≤ (1 / 4 : ℝ) * ((κ / Real.exp 1) ^ r * (C₁ / κ) ^ ω) := by
            have hinv : (κ / C₁) ^ ω * (C₁ / κ) ^ ω = 1 := by
              rw [← mul_pow]
              have h1 : κ / C₁ * (C₁ / κ) = 1 := by
                have := hκ_pos.ne'; have := hC₁_pos.ne'; field_simp
              rw [h1, one_pow]
            have hrl : (κ / C₁) ^ ω * (8 / δ) ≤ (κ / Real.exp 1) ^ r := hr_large
            have hmul := mul_le_mul_of_nonneg_right hrl (show (0 : ℝ) ≤ (C₁ / κ) ^ ω by positivity)
            have hlhs : (κ / C₁) ^ ω * (8 / δ) * (C₁ / κ) ^ ω = 8 / δ := by
              calc (κ / C₁) ^ ω * (8 / δ) * (C₁ / κ) ^ ω
                  = ((κ / C₁) ^ ω * (C₁ / κ) ^ ω) * (8 / δ) := by ring
                _ = 8 / δ := by rw [hinv, one_mul]
            rw [hlhs] at hmul
            calc 2 / δ = (1 / 4 : ℝ) * (8 / δ) := by ring
              _ ≤ (1 / 4 : ℝ) * ((κ / Real.exp 1) ^ r * (C₁ / κ) ^ ω) :=
                  mul_le_mul_of_nonneg_left hmul (by norm_num)
          exact hprod2.trans hprod1
        have hmul_gp : 1 ≤ (δ / 2) * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) := by
          have := mul_le_mul_of_nonneg_left hgp_ge (show (0 : ℝ) ≤ δ / 2 by positivity)
          have hcancel : (δ / 2) * (2 / δ) = 1 := by have := hδ.ne'; field_simp
          linarith
        calc ∑ a₁ : goodA, cov[ZA a₁, ZA a₁; μ₃]
            ≤ 1 * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) := by linarith
          _ ≤ ((δ / 2) * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω)) *
                ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) :=
              mul_le_mul_of_nonneg_right hmul_gp (by positivity)
          _ = (δ / 2) * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) ^ 2 := by ring
      have hoff : ∑ a₁ : goodA, ∑ a₂ ∈ univ.erase a₁, cov[ZA a₁, ZA a₂; μ₃] ≤
          (δ / 2) * ((goodA.card : ℝ) * (p₁ : ℝ) ^ ω) ^ 2 := by
        refine (sum_le_sum fun a₁ _ ↦ hrow_cov a₁).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, two_mul, pow_add]
        ring
      linarith
    let μsum : ℝ := (goodA.card : ℝ) * (p₁ : ℝ) ^ ω
    have hμsum_pos : 0 < μsum := mul_pos hgoodA_pos (pow_pos hp₁_pos ω)
    have hMemLpSum : MemLp sumZ 2 μ₃ := by
      have hfn : sumZ = ∑ a : goodA, ZA a := by ext z; simp [sumZ]
      rw [hfn]
      exact memLp_finsetSum' univ fun a _ ↦ hMemLp a
    have hcheb := meas_ge_le_variance_div_sq (μ := μ₃) hMemLpSum hμsum_pos
    let FailW : Set (Set X) := {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ W₁ ∉ SuccSet}
    have hprod_sub : FailW ×ˢ (Set.univ : Set (goodA → Bool)) ⊆
        {z : Set X × (goodA → Bool) | μsum ≤ |sumZ z - μ₃[sumZ]|} := by
      rintro ⟨W₁, y⟩ ⟨⟨hWU, hnSucc⟩, _⟩
      have hZ0 : sumZ (W₁, y) = 0 := by
        dsimp only [sumZ]
        refine sum_eq_zero fun a _ ↦ ?_
        have hnSub : ¬ (minRemainder ℋ'' a.1 W₀ : Set X) ⊆ W₁ := by
          intro hsub
          apply hnSucc
          have hfin : W₁.Finite := U.finite_toSet.subset hWU
          refine ⟨hWU, hfin.toFinset, hfin.coe_toFinset, ?_⟩
          have ha'' : a.1 ∈ ℋ'' := (mem_filter.mp a.2).1
          obtain ⟨B, hB'', _, hBsdiff⟩ := exists_mem_subset_union_sdiff_eq_minRemainder ha'' W₀
          refine ⟨B, wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M hB'', fun x hxB ↦ ?_⟩
          by_cases hxW₀ : x ∈ W₀
          · exact mem_union_left _ hxW₀
          · refine mem_union_right _ (hfin.mem_toFinset.mpr (hsub ?_))
            rw [← hBsdiff]
            exact mem_sdiff.mpr ⟨hxB, hxW₀⟩
        have hind0 : indW a W₁ = 0 :=
          Set.indicator_of_notMem hnSub _
        simp [ZA, hind0]
      change μsum ≤ |sumZ (W₁, y) - μ₃[sumZ]|
      rw [hZ0, hmeanSum, zero_sub, abs_neg, abs_of_pos hμsum_pos]
    have hfail_le : setBer((U : Set X), p₁).real FailW ≤ δ := by
      have h1 : setBer((U : Set X), p₁) FailW =
          μ₃ (FailW ×ˢ (Set.univ : Set (goodA → Bool))) := by
        dsimp only [μ₃]
        rw [Measure.prod_prod, measure_univ, mul_one]
      have h2 : setBer((U : Set X), p₁).real FailW ≤
          Var[sumZ; μ₃] / μsum ^ 2 := by
        rw [measureReal_def, h1]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((measure_mono hprod_sub).trans hcheb)).trans_eq
          (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
      refine h2.trans ?_
      rw [div_le_iff₀ (sq_pos_of_pos hμsum_pos)]
      exact hvar_le
    have hmeasSucc : MeasurableSet SuccSet := by
      have hfin_pred : (MeasurableEquiv.setOfPred.symm '' SuccSet).Finite :=
        (Set.toFinite (Set.univ : Set (X → Prop))).subset (Set.subset_univ _)
      have hmeas_img : MeasurableSet (MeasurableEquiv.setOfPred.symm '' SuccSet) :=
        hfin_pred.measurableSet
      rw [← Set.preimage_image_eq SuccSet MeasurableEquiv.setOfPred.symm.injective]
      exact hmeas_img.preimage MeasurableEquiv.setOfPred.symm.measurable
    have hae_compl : SuccSetᶜ =ᵐ[setBer((U : Set X), p₁)] FailW := by
      filter_upwards [setBernoulli_ae_subset (u := (U : Set X)) (p := p₁)] with W₁ hWU
      exact ⟨fun h ↦ ⟨hWU, h⟩, fun h ↦ h.2⟩
    have hsum := measureReal_add_measureReal_compl (μ := setBer((U : Set X), p₁)) hmeasSucc
    rw [probReal_univ, measureReal_congr hae_compl] at hsum
    linarith

end StageThreeChebyshev

end Papers.arxiv_2210_08534
