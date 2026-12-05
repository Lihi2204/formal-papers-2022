module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.Cylinders
public import Papers.arxiv_2212_01753.CylinderCalculus
public import Papers.arxiv_2212_01753.PolynomialRegions

/-!
# Weight Functions for the Boundary Case `q = 0, p > p₀`

Weight functions `w₀` through `w₅` for the envelope GPCA `Ê_{p,0}` when `q = 0`, establishing
that no symmetric stationary distribution of `Ê_{p,0}` assigns positive probability to `?` for
`p ∈ (1/2, 1]` (via `w₂`) and for `p ∈ (p₀, p₁)` (via `w₅`), and hence for all `p ∈ (p₀, 1]`.

## Main declarations

- `Papers.arxiv_2212_01753.w0ZeroQ`–`Papers.arxiv_2212_01753.w5ZeroQ`: sequence of weight
  functionals `w₀`–`w₅` for `q = 0`.
- `Papers.arxiv_2212_01753.w2ZeroQ_diff_ge`: positive-drift inequality for `w₂` covering
  `p ∈ (1/2, 1]`.
- `Papers.arxiv_2212_01753.w5ZeroQ_diff_ge`: positive-drift inequality (`coeff_poly`) for `w₅`
  covering `p ∈ (p₀, p₁)`.
- `Papers.arxiv_2212_01753.no_stationary_qmark_of_q_eq_zero`: no symmetric stationary
  distribution of `Ê_{p,0}` assigns positive probability to `?` when `p₀ < p ≤ 1`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 4.1, lines 574–884):
  - Weight functions `w₀`–`w₅`: `w0ZeroQ`–`w5ZeroQ`.
  - Case `q = 0, p > 1/2`: `w2ZeroQ_diff_ge`, `qmark_zero_of_q_eq_zero_half_lt`.
  - Case `q = 0, p ∈ (p₀, p₁)`: `w5ZeroQ_diff_ge`, `qmark_zero_of_q_eq_zero_Ioo`.
  - Combined Part (i) result: `no_stationary_qmark_of_q_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2212_01753

/-! ### Nullity of Odd `(1, ?)` and `(?, 1)` Pairs and Pair-Block Expansions -/

section ZeroQHelpers

private lemma cylProb_envPush_odd2_one_qmark_zero {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.qmark] = 0 := by
  rw [hμ.envPush_cylProb_odd2 hp le_rfl (by linarith)]
  simp

private lemma cylProb_envPush_odd2_qmark_one_zero {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.qmark, EnvSymbol.one] = 0 := by
  rw [hμ.envPush_cylProb_odd2 hp le_rfl (by linarith)]
  simp

theorem stationary_q_zero_odd_one_qmark {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p 0 hp le_rfl (by linarith)) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0 := by
  have h := cylProb_envPush_odd2_one_qmark_zero hp hp1 hsym
  rwa [hstat] at h

theorem stationary_q_zero_odd_qmark_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p 0 hp le_rfl (by linarith)) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0 := by
  have h := cylProb_envPush_odd2_qmark_one_zero hp hp1 hsym
  rwa [hstat] at h

private lemma cylProb_eq_zero_of_odd_pair {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) {c₀ c₁ : EnvSymbol}
    (hc : cylProb μ 1 ![c₀, c₁] = 0) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol)
    (m : ℤ) (j : ℕ) (hj : j + 1 < k) (hij : i + j = 1 + 2 * m)
    (hb0 : b ⟨j, by omega⟩ = c₀) (hb1 : b ⟨j + 1, hj⟩ = c₁) :
    cylProb μ i b = 0 := by
  have hle : cylProb μ i b ≤ cylProb μ (1 + 2 * m) ![c₀, c₁] := by
    refine cylProb_mono μ fun η hη t ↦ ?_
    match t with
    | ⟨0, _⟩ =>
      have h := hη ⟨j, by omega⟩
      rw [hb0] at h
      simp only [Nat.cast_zero, add_zero] at h ⊢
      rw [show (1 + 2 * m : ℤ) = i + (j : ℤ) by linarith]
      exact h
    | ⟨1, _⟩ =>
      have h := hη ⟨j + 1, hj⟩
      rw [hb1] at h
      simp only [Nat.cast_one] at h ⊢
      rw [show (1 + 2 * m + 1 : ℤ) = i + ((j + 1 : ℕ) : ℤ) by push_cast; linarith]
      exact h
  have hshift : cylProb μ (1 + 2 * m) ![c₀, c₁] = cylProb μ 1 ![c₀, c₁] := by
    simp only [cylProb_def, hsym.shift_two_int 1 m ![c₀, c₁]]
  linarith [cylProb_nonneg μ i b]

private lemma cylProb_extend_left_symm {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cylProb μ i b = cylProb μ (i + 1) (Fin.cons EnvSymbol.zero b) +
      cylProb μ (i + 1) (Fin.cons EnvSymbol.qmark b) +
      cylProb μ (i + 1) (Fin.cons EnvSymbol.one b) := by
  have h := cylProb_extend_left μ i b
  rw [show i - 1 = (i + 1) - 2 by ring, hsym.cylProb_shift_two_neg (i + 1),
    hsym.cylProb_shift_two_neg (i + 1), hsym.cylProb_shift_two_neg (i + 1)] at h
  exact h

private lemma cylProb_starStar_eq (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) :
    pairCylProb μ i ![PairClass.starStar] =
      cylProb μ i ![EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ i ![EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ i ![EnvSymbol.qmark, EnvSymbol.qmark] := by
  have hset : pairCyl i ![PairClass.starStar] =
      cyl i ![EnvSymbol.zero, EnvSymbol.qmark] ∪
      (cyl i ![EnvSymbol.qmark, EnvSymbol.zero] ∪ cyl i ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    ext η
    simp only [mem_pairCyl_iff, Fin.forall_fin_one, Set.mem_union, mem_cyl_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, add_zero]
    rcases h0 : η i with _ | _ | _ <;> rcases h1 : η (i + 1) with _ | _ | _ <;>
      simp [PairClass.ofPair_def]
  have hd1 : Disjoint (cyl i ![EnvSymbol.zero, EnvSymbol.qmark])
      (cyl i ![EnvSymbol.qmark, EnvSymbol.zero] ∪ cyl i ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    rw [Set.disjoint_left]; intro η h1 h2
    have e1 := h1 0
    rcases h2 with h2 | h2
    · exact absurd (e1.symm.trans (h2 0)) (by decide)
    · exact absurd (e1.symm.trans (h2 0)) (by decide)
  have hd2 : Disjoint (cyl i ![EnvSymbol.qmark, EnvSymbol.zero])
      (cyl i ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    rw [Set.disjoint_left]; intro η h1 h2
    exact absurd ((h1 1).symm.trans (h2 1)) (by decide)
  rw [pairCylProb_def, hset,
    measure_union hd1 ((measurableSet_cyl i _).union (measurableSet_cyl i _)),
    measure_union hd2 (measurableSet_cyl i _),
    ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← cylProb_def, ← cylProb_def, ← cylProb_def, add_assoc]

private lemma pairCylProb_starStar_symm {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) :
    pairCylProb μ 0 ![PairClass.starStar] =
      2 * cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark] := by
  rw [cylProb_starStar_eq,
    show cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.zero] =
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] from by
      simp only [cylProb_def, hsym.cyl2_swap 0 EnvSymbol.qmark EnvSymbol.zero]]
  ring

private def fin4PairEquiv :
    (Fin (2 * 2) → EnvSymbol) ≃ (EnvSymbol × EnvSymbol) × (EnvSymbol × EnvSymbol) where
  toFun a := ((a 0, a 1), (a 2, a 3))
  invFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  left_inv a := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

private def fin6PairEquiv :
    (Fin (2 * 3) → EnvSymbol) ≃
      (EnvSymbol × EnvSymbol) × (EnvSymbol × EnvSymbol) × (EnvSymbol × EnvSymbol) where
  toFun a := ((a 0, a 1), (a 2, a 3), (a 4, a 5))
  invFun x := ![x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2]
  left_inv a := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

private lemma sum_pair2_zeroZero {M : Type*} [AddCommMonoid M] (g : EnvSymbol → EnvSymbol → M) :
    (∑ z : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z.1 z.2 = PairClass.zeroZero then g z.1 z.2 else 0) =
      g EnvSymbol.zero EnvSymbol.zero := by
  rw [Fintype.sum_prod_type, sum_envSymbol, sum_envSymbol, sum_envSymbol, sum_envSymbol]
  simp [PairClass.ofPair_def]

private lemma sum_pair2_starStar {M : Type*} [AddCommMonoid M] (g : EnvSymbol → EnvSymbol → M) :
    (∑ z : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z.1 z.2 = PairClass.starStar then g z.1 z.2 else 0) =
      g EnvSymbol.zero EnvSymbol.qmark + g EnvSymbol.qmark EnvSymbol.zero +
      g EnvSymbol.qmark EnvSymbol.qmark := by
  rw [Fintype.sum_prod_type, sum_envSymbol, sum_envSymbol, sum_envSymbol, sum_envSymbol]
  simp [PairClass.ofPair_def, add_assoc]

private lemma sum_pair2_oneStar {M : Type*} [AddCommMonoid M] (g : EnvSymbol → EnvSymbol → M) :
    (∑ z : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z.1 z.2 = PairClass.oneStar then g z.1 z.2 else 0) =
      g EnvSymbol.one EnvSymbol.zero + g EnvSymbol.one EnvSymbol.qmark +
      g EnvSymbol.one EnvSymbol.one + g EnvSymbol.zero EnvSymbol.one +
      g EnvSymbol.qmark EnvSymbol.one := by
  rw [Fintype.sum_prod_type, sum_envSymbol, sum_envSymbol, sum_envSymbol, sum_envSymbol]
  simp [PairClass.ofPair_def]
  abel

private lemma pairCylProb_two_eq_sum_ite (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ)
    (c₀ c₁ : PairClass) :
    pairCylProb μ i ![c₀, c₁] =
      ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = c₀ then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = c₁ then
          cylProb μ i ![z₀.1, z₀.2, z₁.1, z₁.2]
        else 0 else 0 := by
  rw [pairCylProb_eq_sum_cylProb, Finset.sum_filter]
  rw [Fintype.sum_equiv fin4PairEquiv _
    (fun x ↦ if PairClass.ofPair x.1.1 x.1.2 = c₀ ∧ PairClass.ofPair x.2.1 x.2.2 = c₁ then
      cylProb μ i ![x.1.1, x.1.2, x.2.1, x.2.2] else 0)
    (fun a ↦ by
      have heq : blockPairClass a = ![c₀, c₁] ↔
          PairClass.ofPair (a 0) (a 1) = c₀ ∧ PairClass.ofPair (a 2) (a 3) = c₁ := by
        simp only [funext_iff, Fin.forall_fin_two, blockPairClass_apply]
        rfl
      have h0 : (fin4PairEquiv a).1.1 = a 0 := rfl
      have h1 : (fin4PairEquiv a).1.2 = a 1 := rfl
      have h2 : (fin4PairEquiv a).2.1 = a 2 := rfl
      have h3 : (fin4PairEquiv a).2.2 = a 3 := rfl
      have ha : ![a 0, a 1, a 2, a 3] = a := by ext j; fin_cases j <;> rfl
      rw [h0, h1, h2, h3]
      simp only [heq, ha]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  by_cases h0 : PairClass.ofPair z₀.1 z₀.2 = c₀ <;> simp [h0]

private lemma pairCylProb_three_eq_sum_ite (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ)
    (c₀ c₁ c₂ : PairClass) :
    pairCylProb μ i ![c₀, c₁, c₂] =
      ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = c₀ then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = c₁ then
          ∑ z₂ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₂.1 z₂.2 = c₂ then
            cylProb μ i ![z₀.1, z₀.2, z₁.1, z₁.2, z₂.1, z₂.2]
          else 0 else 0 else 0 := by
  rw [pairCylProb_eq_sum_cylProb, Finset.sum_filter]
  rw [Fintype.sum_equiv fin6PairEquiv _
    (fun x ↦ if PairClass.ofPair x.1.1 x.1.2 = c₀ ∧ PairClass.ofPair x.2.1.1 x.2.1.2 = c₁ ∧
        PairClass.ofPair x.2.2.1 x.2.2.2 = c₂ then
      cylProb μ i ![x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2] else 0)
    (fun a ↦ by
      have heq : blockPairClass a = ![c₀, c₁, c₂] ↔
          PairClass.ofPair (a 0) (a 1) = c₀ ∧ PairClass.ofPair (a 2) (a 3) = c₁ ∧
          PairClass.ofPair (a 4) (a 5) = c₂ := by
        constructor
        · intro h
          exact ⟨by simpa [blockPairClass_apply] using congrFun h 0,
            by simpa [blockPairClass_apply] using congrFun h 1,
            by simpa [blockPairClass_apply] using congrFun h 2⟩
        · rintro ⟨h0, h1, h2⟩
          ext t; fin_cases t <;> simp [blockPairClass_apply, h0, h1, h2]
      have h0 : (fin6PairEquiv a).1.1 = a 0 := rfl
      have h1 : (fin6PairEquiv a).1.2 = a 1 := rfl
      have h2 : (fin6PairEquiv a).2.1.1 = a 2 := rfl
      have h3 : (fin6PairEquiv a).2.1.2 = a 3 := rfl
      have h4 : (fin6PairEquiv a).2.2.1 = a 4 := rfl
      have h5 : (fin6PairEquiv a).2.2.2 = a 5 := rfl
      have ha : ![a 0, a 1, a 2, a 3, a 4, a 5] = a := by ext j; fin_cases j <;> rfl
      rw [h0, h1, h2, h3, h4, h5]
      simp only [heq, ha]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases h0 : PairClass.ofPair z₀.1 z₀.2 = c₀
  · simp only [h0, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    by_cases h1 : PairClass.ofPair z₁.1 z₁.2 = c₁ <;> simp [h1]
  · simp [h0]

end ZeroQHelpers

/-! ### Weight Functions `w₀`–`w₂` and Case `q = 0, p > 1/2` -/

section WeightW0ToW2

/-- Initial weight function `w₀(μ) = 2 μ(?0)₁ + μ(??)₁` for `q = 0`. -/
noncomputable def w0ZeroQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  2 * cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero] +
    cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark]

theorem w0ZeroQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w0ZeroQ μ = 2 * cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark] := by rfl

/-- First updated weight function `w₁(μ) = w₀(μ) + μ(0??)₀` for `q = 0`. -/
noncomputable def w1ZeroQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w0ZeroQ μ + cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark]

theorem w1ZeroQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w1ZeroQ μ = w0ZeroQ μ + cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] := by
  rfl

/-- Second updated weight function `w₂(μ) = w₁(μ) - μ(1?0)₀ - μ(??0)₀` for `q = 0`. -/
noncomputable def w2ZeroQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w1ZeroQ μ - cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] -
    cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero]

theorem w2ZeroQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w2ZeroQ μ = w1ZeroQ μ - cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] -
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] := by rfl

theorem envPush_w0ZeroQ {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    w0ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) =
      (1 - p ^ 2) * pairCylProb μ 0 ![PairClass.starStar] := by
  rw [w0ZeroQ_def, hsym.envPush_cylProb_odd2 hp le_rfl (by linarith),
    hsym.envPush_cylProb_odd2 hp le_rfl (by linarith)]
  simp only [PairClass.rule_def]; ring

private lemma cylProb_qmark_one_zero_of_odd {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0)
    (c : EnvSymbol) :
    cylProb μ 0 ![c, EnvSymbol.qmark, EnvSymbol.one] = 0 :=
  cylProb_eq_zero_of_odd_pair hsym hq1 0 ![c, EnvSymbol.qmark, EnvSymbol.one] 0 1
    (by decide) rfl rfl rfl

private lemma w0ZeroQ_decomp {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    w0ZeroQ μ = pairCylProb μ 0 ![PairClass.starStar] +
      2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] -
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] := by
  rw [w0ZeroQ_def]
  have he1 := cylProb_extend_left μ 1 ![EnvSymbol.qmark, EnvSymbol.zero]
  have he2 := cylProb_extend_left μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark]
  have hr0 := cylProb_extend_right μ 0 ![EnvSymbol.zero, EnvSymbol.qmark]
  have hrq := cylProb_extend_right μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark]
  have hz1 := cylProb_qmark_one_zero_of_odd hsym hq1 EnvSymbol.zero
  have hz2 := cylProb_qmark_one_zero_of_odd hsym hq1 EnvSymbol.qmark
  have hss := pairCylProb_starStar_symm hsym
  simp only [show (1 : ℤ) - 1 = 0 by ring] at he1 he2
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl] at he1
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl] at he2
  rw [show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.zero =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.qmark =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.one =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hr0
  rw [show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.zero =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.qmark =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.one =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hrq
  linarith

theorem envPush_0qq_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      p * (1 - p) ^ 2 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar]) +
      (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem w1ZeroQ_diff {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    w1ZeroQ μ - w1ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) =
      p ^ 2 * pairCylProb μ 0 ![PairClass.starStar] +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero]) +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]) +
      p * (2 - p) * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark]) -
      p * (1 - p) ^ 2 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar]) -
      (1 - p) ^ 2 * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) := by
  have hw0 := w0ZeroQ_decomp hsym hq1
  have hew0 := envPush_w0ZeroQ hp hp1 hsym
  have he0qq := envPush_0qq_0 hp hp1 μ
  have h1s_ss : pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] =
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] := by
    rw [pairCylProb_two_eq_sum_ite]
    have hs : ∀ z₀ : EnvSymbol × EnvSymbol,
        (∑ z₁ : EnvSymbol × EnvSymbol,
          if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 0 ![z₀.1, z₀.2, z₁.1, z₁.2] else 0) =
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.zero, EnvSymbol.qmark] +
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.zero] +
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.qmark] := fun z₀ ↦
      sum_pair2_starStar (fun a b ↦ cylProb μ 0 ![z₀.1, z₀.2, a, b])
    simp_rw [hs]
    rw [sum_pair2_oneStar (fun a b ↦
      cylProb μ 0 ![a, b, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![a, b, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![a, b, EnvSymbol.qmark, EnvSymbol.qmark])]
    have z1 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z2 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z3 : cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z4 : cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z5 : cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z6 : cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    linarith
  have h1q0 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] =
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] := by
    have h := cylProb_extend_right μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero]
    simpa [show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] EnvSymbol.zero =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.zero] from by
          ext j; fin_cases j <;> rfl,
      show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] EnvSymbol.qmark =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] from by
          ext j; fin_cases j <;> rfl,
      show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] EnvSymbol.one =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] from by
          ext j; fin_cases j <;> rfl] using h
  have h1qq : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] := by
    have h := cylProb_extend_right μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark]
    simpa [show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.zero =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by
          ext j; fin_cases j <;> rfl,
      show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.qmark =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by
          ext j; fin_cases j <;> rfl,
      show Fin.snoc ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.one =
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by
          ext j; fin_cases j <;> rfl] using h
  have hswap : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.zero] =
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] := by
    have h := hsym.cylProb_swap_adj 0 1 (by decide) (by decide)
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.zero]
    rw [show (![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.zero] : Fin 4 → _) ∘
        Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ =
        ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by
          ext j; fin_cases j <;> rfl] at h
    exact h.symm
  rw [h1s_ss] at he0qq
  rw [w1ZeroQ_def, w1ZeroQ_def]
  linarith

theorem envPush_1q0_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] =
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem envPush_qq0_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] =
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem w2ZeroQ_diff {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    w2ZeroQ μ - w2ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) =
      p ^ 2 * pairCylProb μ 0 ![PairClass.starStar] +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]) +
      p * (2 - p) * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark]) -
      (1 - p) ^ 2 * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) := by
  have hw1 := w1ZeroQ_diff hp hp1 hsym h1q hq1
  have he1q0 := envPush_1q0_0 hp hp1 μ
  have heqq0 := envPush_qq0_0 hp hp1 μ
  have hext := cylProb_extend_left μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]
  simp only [show (1 : ℤ) - 1 = 0 by ring] at hext
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl] at hext
  rw [w2ZeroQ_def, w2ZeroQ_def]
  linear_combination hw1 + he1q0 + heqq0 + (1 - p) ^ 2 * hext

theorem w2ZeroQ_diff_part_half {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    w2ZeroQ μ - w2ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) =
      p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
        (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
          cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
          cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark])) +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]) +
      p * (2 - p) * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark]) +
      (2 * p - 1) * (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) := by
  rw [w2ZeroQ_diff hp hp1 hsym h1q hq1]; ring

private lemma starStar_ge_three_10_terms {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) :
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] ≤
      pairCylProb μ 0 ![PairClass.starStar] := by
  have h1 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] ≤
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] := by
    have hsub1 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] ≤
        cylProb μ 2 ![EnvSymbol.zero, EnvSymbol.qmark] := cylProb_mono μ fun η hη j ↦ by
      fin_cases j
      · simpa using hη 2
      · simpa using hη 3
    have hsub2 : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] ≤
        cylProb μ 2 ![EnvSymbol.zero, EnvSymbol.qmark] := cylProb_mono μ fun η hη j ↦ by
      fin_cases j
      · simpa using hη 1
      · simpa using hη 2
    have hdisj : Disjoint
        (cyl 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark])
        (cyl 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) := by
      rw [Set.disjoint_left]; intro η h1 h2
      have a := h1 1; have b := h2 0
      change η (0 + 1) = EnvSymbol.zero at a; change η (1 + 0) = EnvSymbol.one at b
      rw [show (0 : ℤ) + 1 = 1 + 0 by ring] at a
      exact absurd (a.symm.trans b) (by decide)
    have hunion : cyl 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] ∪
        cyl 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] ⊆
        cyl 2 ![EnvSymbol.zero, EnvSymbol.qmark] := by
      rintro η (h | h) j <;> fin_cases j
      · simpa using h 2
      · simpa using h 3
      · simpa using h 1
      · simpa using h 2
    have hm : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] ≤
        cylProb μ 2 ![EnvSymbol.zero, EnvSymbol.qmark] := by
      rw [cylProb_def, cylProb_def, cylProb_def,
        ← ENNReal.toReal_add (measure_ne_top (μ : Measure (ℤ → EnvSymbol)) _)
          (measure_ne_top (μ : Measure (ℤ → EnvSymbol)) _),
        ← measure_union hdisj (measurableSet_cyl 1 _)]
      exact ENNReal.toReal_mono (measure_ne_top (μ : Measure (ℤ → EnvSymbol)) _)
        (measure_mono hunion)
    rwa [show (2 : ℤ) = 0 + 2 by ring,
      hsym.cylProb_shift_two 0 ![EnvSymbol.zero, EnvSymbol.qmark]] at hm
  have h2 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] ≤
      cylProb μ 2 ![EnvSymbol.qmark, EnvSymbol.qmark] := by
    refine cylProb_mono μ fun η hη j ↦ ?_
    fin_cases j
    · simpa [show (2 : ℤ) + 0 = 0 + 2 by ring] using hη 2
    · simpa [show (2 : ℤ) + 1 = 0 + 3 by ring] using hη 3
  have hm2 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] ≤
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark] := by
    rwa [show (2 : ℤ) = 0 + 2 by ring,
      hsym.cylProb_shift_two 0 ![EnvSymbol.qmark, EnvSymbol.qmark]] at h2
  have hss : pairCylProb μ 0 ![PairClass.starStar] =
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark] := cylProb_starStar_eq μ 0
  have h0q := cylProb_nonneg μ 0 ![EnvSymbol.qmark, EnvSymbol.zero]
  linarith

theorem qmark_zero_of_q_eq_zero_half_lt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p 0 (by linarith) le_rfl (by linarith)) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  have hp0 : 0 ≤ p := by linarith
  have h1q := stationary_q_zero_odd_one_qmark hp0 hp1 hstat hsym
  have hq1 := stationary_q_zero_odd_qmark_one hp0 hp1 hstat hsym
  have hdiff := w2ZeroQ_diff_part_half hp0 hp1 hsym h1q hq1
  rw [hstat, sub_self] at hdiff
  have hss_le := starStar_ge_three_10_terms hsym
  have hrem_nonneg : 0 ≤ pairCylProb μ 0 ![PairClass.starStar] -
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) := by linarith
  have hterm1 : 0 ≤ p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark])) :=
    mul_nonneg (sq_nonneg p) hrem_nonneg
  have hterm2 : 0 ≤ cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] :=
    add_nonneg (cylProb_nonneg _ _ _) (cylProb_nonneg _ _ _)
  have hterm3 : 0 ≤ p * (2 - p) *
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark]) :=
    mul_nonneg (mul_nonneg hp0 (by linarith))
      (add_nonneg (add_nonneg (add_nonneg (cylProb_nonneg _ _ _) (cylProb_nonneg _ _ _))
        (cylProb_nonneg _ _ _)) (cylProb_nonneg _ _ _))
  have hsum_nonneg :
      0 ≤ cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] :=
    add_nonneg (add_nonneg (cylProb_nonneg _ _ _) (cylProb_nonneg _ _ _)) (cylProb_nonneg _ _ _)
  have hterm4 : 0 ≤ (2 * p - 1) *
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) :=
    mul_nonneg (by linarith) hsum_nonneg
  have hm_rem0 : p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark])) = 0 := by
    linarith
  have hm_s0 : (2 * p - 1) *
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) = 0 := by
    linarith
  have hrem0 : pairCylProb μ 0 ![PairClass.starStar] -
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]) = 0 :=
    (mul_eq_zero.1 hm_rem0).resolve_left (pow_ne_zero 2 (by linarith))
  have hs0 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] = 0 :=
    (mul_eq_zero.1 hm_s0).resolve_left (by linarith)
  have hstar0 : pairCylProb μ 0 ![PairClass.starStar] = 0 := by linarith
  have hq0 : cylProb μ 0 ![EnvSymbol.qmark] = 0 := by
    have he := envPush_cylProb_even1 hp0 le_rfl (by linarith) μ EnvSymbol.qmark
    rw [hstat] at he
    simp only [PairClass.rule_zeroZero_qmark, zero_mul, PairClass.rule_starStar_qmark, sub_zero,
      PairClass.rule_oneStar_qmark, add_zero, hstar0, mul_zero] at he
    exact he
  have hqvec : ![EnvSymbol.qmark] = (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
    ext j; fin_cases j; rfl
  have hq0_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h0 := (cylProb_eq_zero_iff μ 0 ![EnvSymbol.qmark]).1 hq0
    rwa [hqvec] at h0
  have hq1_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h1 := hsym.cyl1_zero_eq_one EnvSymbol.qmark
    rw [hqvec] at h1
    rw [← h1]; exact hq0_meas
  intro x
  rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show (n + n : ℤ) = 0 + 2 * n by ring, hsym.shift_two_int 0 n]; exact hq0_meas
  · rw [show (2 * n + 1 : ℤ) = 1 + 2 * n by ring, hsym.shift_two_int 1 n]; exact hq1_meas

end WeightW0ToW2

/-! ### Weight Functions `w₃`–`w₅` and Case `q = 0, p ∈ (p₀, p₁)` -/

section WeightW3ToW5

/-- Third updated weight function `w₃(μ)` for `q = 0`. -/
noncomputable def w3ZeroQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w2ZeroQ μ +
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
    cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]

theorem w3ZeroQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w3ZeroQ μ = w2ZeroQ μ +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] := by rfl

/-- Sum of the ten simplified `5`-block odd-start cylinder probabilities in `w₄(μ)`. -/
noncomputable def w4ZeroQTailSum (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]

theorem w4ZeroQTailSum_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w4ZeroQTailSum μ =
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark,
        EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark,
        EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] := by
  rfl

/-- Fourth updated weight function `w₄(μ) = w₃(μ) - p (2 - p) w4ZeroQTailSum(μ)` for `q = 0`. -/
noncomputable def w4ZeroQ (p : ℝ) (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w3ZeroQ μ - p * (2 - p) * w4ZeroQTailSum μ

theorem w4ZeroQ_def (p : ℝ) (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w4ZeroQ p μ = w3ZeroQ μ - p * (2 - p) * w4ZeroQTailSum μ := by rfl

/-- Final updated weight function `w₅(μ) = w₄(μ) - μ(1?01)₀ - μ(1??1)₀` for `q = 0`. -/
noncomputable def w5ZeroQ (p : ℝ) (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w4ZeroQ p μ -
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] -
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]

theorem w5ZeroQ_def (p : ℝ) (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w5ZeroQ p μ = w4ZeroQ p μ -
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] -
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] := by rfl

theorem envPush_100q_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] =
      p ^ 2 * (1 - p) ^ 2 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
          PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar]) +
      (1 - p) ^ 2 *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] := by
  rw [envPush_cylProb_even4 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem envPush_10qq_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      p * (1 - p) ^ 3 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] := by
  rw [envPush_cylProb_even4 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem envPush_10q_1 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] := by
  rw [hsym.envPush_cylProb_odd3 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

private lemma pairCylProb_zeroZero_starStar_split {μ : ProbabilityMeasure (ℤ → EnvSymbol)} :
    pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] := by
  have h := pairCylProb_extend_right μ 0 ![PairClass.zeroZero, PairClass.starStar]
  simpa only [show Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.zeroZero =
      ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] from by
        ext j; fin_cases j <;> rfl,
    show Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.starStar =
      ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] from by
        ext j; fin_cases j <;> rfl,
    show Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.oneStar =
      ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] from by
        ext j; fin_cases j <;> rfl] using h

private lemma oneStar_starStar_split_tail {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] +
      w4ZeroQTailSum μ ≤ pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] := by
  have h24 : pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] =
      ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          (cylProb μ 1 ![EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] +
            cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, z₁.1, z₁.2] +
            cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, z₁.1, z₁.2])
        else 0 else 0 := by
    rw [pairCylProb_two_eq_sum_ite]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    split_ifs with h0
    · refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      split_ifs with h1
      · exact cylProb_extend_left_symm hsym 0 ![z₀.1, z₀.2, z₁.1, z₁.2]
      · rfl
    · rfl
  have h36 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] =
      ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2]
        else 0 else 0 := by
    rw [pairCylProb_three_eq_sum_ite,
      sum_pair2_zeroZero (fun a b ↦
        ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
          ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 0 ![a, b, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0)]
  have hle_zero : ∀ z₀ z₁ : EnvSymbol × EnvSymbol,
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] ≤
        cylProb μ 1 ![EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] := fun z₀ z₁ ↦
    cylProb_mono μ fun η hη j ↦ by
      fin_cases j <;> [exact hη 1; exact hη 2; exact hη 3; exact hη 4; exact hη 5]
  have hq_part : (∑ z₀ : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0) =
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] := by
    have hs : ∀ z₀ : EnvSymbol × EnvSymbol,
        (∑ z₁ : EnvSymbol × EnvSymbol,
          if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, z₁.1, z₁.2] else 0) =
          cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, EnvSymbol.zero, EnvSymbol.qmark] +
          cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.zero] +
          cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.qmark] := fun z₀ ↦
      sum_pair2_starStar (fun a b ↦ cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, a, b])
    simp_rw [hs]
    rw [sum_pair2_oneStar (fun a b ↦
      cylProb μ 1 ![EnvSymbol.qmark, a, b, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, a, b, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.qmark, a, b, EnvSymbol.qmark, EnvSymbol.qmark])]
    have zq1 : ∀ a b c : EnvSymbol,
        cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one, a, b, c] = 0 := fun a b c ↦
      cylProb_eq_zero_of_odd_pair hsym hq1 1 _ 0 0 (by decide) rfl rfl rfl
    have z1q : ∀ a b : EnvSymbol,
        cylProb μ 1 ![EnvSymbol.qmark, a, EnvSymbol.one, EnvSymbol.qmark, b] = 0 := fun a b ↦
      cylProb_eq_zero_of_odd_pair hsym h1q 1 _ 1 2 (by decide) rfl rfl rfl
    simp [zq1, z1q]
  have h1_part : (∑ z₀ : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0) =
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark,
        EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark,
        EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero,
        EnvSymbol.qmark] := by
    have hs : ∀ z₀ : EnvSymbol × EnvSymbol,
        (∑ z₁ : EnvSymbol × EnvSymbol,
          if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, z₁.1, z₁.2] else 0) =
          cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, EnvSymbol.zero, EnvSymbol.qmark] +
          cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.zero] +
          cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.qmark] := fun z₀ ↦
      sum_pair2_starStar (fun a b ↦ cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, a, b])
    simp_rw [hs]
    rw [sum_pair2_oneStar (fun a b ↦
      cylProb μ 1 ![EnvSymbol.one, a, b, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, a, b, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.one, a, b, EnvSymbol.qmark, EnvSymbol.qmark])]
    have z01q : ∀ a b : EnvSymbol,
        cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one, a, b] = 0 := fun a b ↦
      cylProb_eq_zero_of_odd_pair hsym h1q 1 _ 0 0 (by decide) rfl rfl rfl
    have z21q : ∀ a b c : EnvSymbol,
        cylProb μ 1 ![EnvSymbol.one, a, EnvSymbol.one, EnvSymbol.qmark, b] = 0 := fun a b _ ↦
      cylProb_eq_zero_of_odd_pair hsym h1q 1 _ 1 2 (by decide) rfl rfl rfl
    simp [z01q, z21q _ _ EnvSymbol.zero]; abel
  have hsum_split : (∑ z₀ : EnvSymbol × EnvSymbol,
      if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          (cylProb μ 1 ![EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] +
            cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, z₁.1, z₁.2] +
            cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, z₁.1, z₁.2]) else 0 else 0) =
      (∑ z₀ : EnvSymbol × EnvSymbol,
        if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
          ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 1 ![EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0) +
      (∑ z₀ : EnvSymbol × EnvSymbol,
        if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
          ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 1 ![EnvSymbol.qmark, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0) +
      (∑ z₀ : EnvSymbol × EnvSymbol,
        if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
          ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 1 ![EnvSymbol.one, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    by_cases h0 : PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar
    · simp only [h0, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      split_ifs <;> ring
    · simp [h0]
  have hle_zero_sum : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] ≤
      ∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = PairClass.oneStar then
        ∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
          cylProb μ 1 ![EnvSymbol.zero, z₀.1, z₀.2, z₁.1, z₁.2] else 0 else 0 := by
    rw [h36]
    refine Finset.sum_le_sum fun z₀ _ ↦ ?_
    split_ifs
    · refine Finset.sum_le_sum fun z₁ _ ↦ ?_
      split_ifs
      · exact hle_zero z₀ z₁
      · exact le_rfl
    · exact le_rfl
  rw [h24, hsum_split, hq_part, h1_part, w4ZeroQTailSum_def]
  linarith

theorem w3ZeroQ_diff_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    p ^ 2 * pairCylProb μ 0 ![PairClass.starStar] +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]) +
      p * (2 - p) * w4ZeroQTailSum μ -
      p ^ 2 * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
        PairClass.starStar] -
      2 * p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] -
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.zeroZero] -
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.oneStar] -
      (1 + 2 * p ^ 2 - 4 * p) * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar,
        PairClass.starStar] ≤
      w3ZeroQ μ - w3ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) := by
  have hw2 := w2ZeroQ_diff hp hp1 hsym h1q hq1
  have he100q := envPush_100q_0 hp hp1 μ
  have he10qq := envPush_10qq_0 hp hp1 μ
  have he10q := envPush_10q_1 hp hp1 hsym
  have hz0ss := pairCylProb_zeroZero_starStar_split (μ := μ)
  have hext1 := cylProb_extend_left μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark]
  simp only [show (1 : ℤ) - 1 = 0 by ring] at hext1
  change cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
    cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
    cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
    cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] at hext1
  have h1s_ss : pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] =
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] := by
    rw [pairCylProb_two_eq_sum_ite]
    have hs : ∀ z₀ : EnvSymbol × EnvSymbol,
        (∑ z₁ : EnvSymbol × EnvSymbol,
          if PairClass.ofPair z₁.1 z₁.2 = PairClass.starStar then
            cylProb μ 0 ![z₀.1, z₀.2, z₁.1, z₁.2] else 0) =
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.zero, EnvSymbol.qmark] +
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.zero] +
          cylProb μ 0 ![z₀.1, z₀.2, EnvSymbol.qmark, EnvSymbol.qmark] := fun z₀ ↦
      sum_pair2_starStar (fun a b ↦ cylProb μ 0 ![z₀.1, z₀.2, a, b])
    simp_rw [hs]
    rw [sum_pair2_oneStar (fun a b ↦
      cylProb μ 0 ![a, b, EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![a, b, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![a, b, EnvSymbol.qmark, EnvSymbol.qmark])]
    have z1 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z2 : cylProb μ 0 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z3 : cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z4 : cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z5 : cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    have z6 : cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] = 0 :=
      cylProb_eq_zero_of_odd_pair hsym h1q 0 _ 0 1 (by decide) rfl rfl rfl
    linarith
  have hsplit := oneStar_starStar_split_tail hsym h1q hq1
  have hp2_nonneg : 0 ≤ p * (2 - p) := mul_nonneg hp (by linarith)
  have hmul_le : p * (2 - p) * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar,
      PairClass.starStar] + p * (2 - p) * w4ZeroQTailSum μ ≤
      p * (2 - p) * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit hp2_nonneg
  have hdiff_eq : w3ZeroQ μ - w3ZeroQ (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) =
      p ^ 2 * pairCylProb μ 0 ![PairClass.starStar] +
      (cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] +
        cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one]) +
      p * (2 - p) * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] -
      (1 + 2 * p ^ 2 - 4 * p) * pairCylProb μ 0 ![PairClass.zeroZero,
        PairClass.oneStar, PairClass.starStar] -
      p * (2 - p) * pairCylProb μ 0 ![PairClass.zeroZero,
        PairClass.oneStar, PairClass.starStar] -
      p ^ 2 * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
        PairClass.starStar] -
      2 * p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] -
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.zeroZero] -
      p * (1 - p) ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.oneStar] := by
    rw [w3ZeroQ_def, w3ZeroQ_def]
    linear_combination hw2 - he100q - he10qq - he10q - p * (1 - p) ^ 2 * hz0ss -
      p * (2 - p) * h1s_ss + p * (2 - p) * hext1
  linarith

private lemma envPush_w4ZeroQTailSum_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    p * (1 - p) ^ 3 * (1 + p) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero, PairClass.starStar] +
      (1 - p) ^ 3 * (1 + p) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
      (1 - p) ^ 3 *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
      (1 - p) ^ 3 *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] ≤
      w4ZeroQTailSum (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) := by
  rw [w4ZeroQTailSum_def]
  have h01 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark] =
      p ^ 2 * (1 - p) ^ 3 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
          PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar]) +
      (1 - p) ^ 3 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h02 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] =
      p ^ 2 * (1 - p) ^ 3 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
          PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar]) +
      p * (1 - p) ^ 3 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.oneStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h03 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      p * (1 - p) ^ 4 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h04 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark] =
      p * (1 - p) ^ 4 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h05 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] =
      p * (1 - p) ^ 4 * (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
          PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar]) +
      (1 - p) ^ 4 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.oneStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h06 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] =
      (1 - p) ^ 5 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h07 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      p * (1 - p) ^ 4 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h08 : cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] =
      p ^ 2 * (1 - p) ^ 3 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero,
        PairClass.starStar] := by
    rw [hsym.envPush_cylProb_odd5 hp le_rfl (by linarith)]
    simp only [PairClass.sum_univ, PairClass.rule_def]; ring
  have h09 : 0 ≤ cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] :=
    cylProb_nonneg _ _ _
  have h10 : 0 ≤ cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 1
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark] :=
    cylProb_nonneg _ _ _
  have hx00 : 0 ≤ p * (1 - p) ^ 3 *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] :=
    mul_nonneg (mul_nonneg hp (pow_nonneg (by linarith) 3)) (pairCylProb_nonneg _ _ _)
  rw [h01, h02, h03, h04, h05, h06, h07, h08]
  linarith

theorem envPush_1q01_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.one] =
      p * (1 - p) ^ 3 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.zeroZero] := by
  rw [envPush_cylProb_even4 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

theorem envPush_1qq1_0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) 0
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] =
      (1 - p) ^ 4 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar,
        PairClass.zeroZero] := by
  rw [envPush_cylProb_even4 hp le_rfl (by linarith)]
  simp only [PairClass.sum_univ, PairClass.rule_def]
  ring

/-- Polynomial-coefficient drift lower bound for `w₅` at `q = 0`. -/
theorem w5ZeroQ_diff_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ)
    (h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] = 0)
    (hq1 : cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] = 0) :
    p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
      (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar])) +
      p ^ 2 * (1 - p) ^ 2 * (p ^ 3 - 2 * p ^ 2 - p + 1) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero, PairClass.starStar] +
      p ^ 4 * (p - 2) ^ 2 *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
      (1 - 4 * p + 6 * p ^ 2 - 2 * p ^ 3) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
      p * (p ^ 4 - 5 * p ^ 3 + 8 * p ^ 2 - 4 * p + 1) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
      (p ^ 5 - 5 * p ^ 4 + 9 * p ^ 3 - 8 * p ^ 2 + 6 * p - 1) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] ≤
      w5ZeroQ p μ - w5ZeroQ p (kernelPush (envKernel p 0 hp le_rfl (by linarith)) μ) := by
  have hw3 := w3ZeroQ_diff_ge hp hp1 hsym h1q hq1
  have htail := envPush_w4ZeroQTailSum_ge hp hp1 hsym
  have he1q01 := envPush_1q01_0 hp hp1 μ
  have he1qq1 := envPush_1qq1_0 hp hp1 μ
  have hp2_nonneg : 0 ≤ p * (2 - p) := mul_nonneg hp (by linarith)
  have hmul := mul_le_mul_of_nonneg_left htail hp2_nonneg
  rw [w5ZeroQ_def, w5ZeroQ_def, w4ZeroQ_def, w4ZeroQ_def]
  linarith

theorem qmark_zero_of_q_eq_zero_Ioo {p : ℝ} (hp0 : p0 < p) (hp1 : p < p1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p 0 (lt_trans p0_pos hp0).le le_rfl
      (by linarith [p1_mem_Icc.2])) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  have hp_pos : 0 < p := lt_trans p0_pos hp0
  have hp_lt_one : p < 1 := lt_of_lt_of_le hp1 p1_mem_Icc.2
  have h1q := stationary_q_zero_odd_one_qmark hp_pos.le hp_lt_one.le hstat hsym
  have hq1 := stationary_q_zero_odd_qmark_one hp_pos.le hp_lt_one.le hstat hsym
  have hdiff := w5ZeroQ_diff_ge hp_pos.le hp_lt_one.le hsym h1q hq1
  rw [hstat, sub_self] at hdiff
  have hc1 := part1_coeff1_pos hp0 hp1
  have hc2 := part1_coeff2_pos hp_pos hp_lt_one.le
  have hc3 := part1_coeff3_pos hp_pos.le hp_lt_one.le
  have hc4 := part1_coeff4_pos hp_pos
  have hc5 := part1_coeff5_pos hp0
  have hss_ge := hsym.pairCylProb_starStar_ge
  have ht0 : 0 ≤ p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
      (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar])) :=
    mul_nonneg (sq_nonneg p) (by linarith)
  have ht1 : 0 ≤ p ^ 2 * (1 - p) ^ 2 * (p ^ 3 - 2 * p ^ 2 - p + 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.zeroZero, PairClass.starStar] :=
    mul_nonneg hc1.le (pairCylProb_nonneg _ _ _)
  have ht2 : 0 ≤ p ^ 4 * (p - 2) ^ 2 *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] :=
    mul_nonneg hc2.le (pairCylProb_nonneg _ _ _)
  have ht3 : 0 ≤ (1 - 4 * p + 6 * p ^ 2 - 2 * p ^ 3) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] :=
    mul_nonneg hc3.le (pairCylProb_nonneg _ _ _)
  have ht4 : 0 ≤ p * (p ^ 4 - 5 * p ^ 3 + 8 * p ^ 2 - 4 * p + 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] :=
    mul_nonneg hc4.le (pairCylProb_nonneg _ _ _)
  have ht5 : 0 ≤ (p ^ 5 - 5 * p ^ 4 + 9 * p ^ 3 - 8 * p ^ 2 + 6 * p - 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] :=
    mul_nonneg hc5.le (pairCylProb_nonneg _ _ _)
  have hm0 : p ^ 2 * (pairCylProb μ 0 ![PairClass.starStar] -
      (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar])) = 0 := by
    linarith
  have hm2 : p ^ 4 * (p - 2) ^ 2 *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] = 0 := by
    linarith
  have hm3 : (1 - 4 * p + 6 * p ^ 2 - 2 * p ^ 3) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] = 0 := by
    linarith
  have hm4 : p * (p ^ 4 - 5 * p ^ 3 + 8 * p ^ 2 - 4 * p + 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] = 0 := by
    linarith
  have hm5 : (p ^ 5 - 5 * p ^ 4 + 9 * p ^ 3 - 8 * p ^ 2 + 6 * p - 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] = 0 := by
    linarith
  have hrem0 : pairCylProb μ 0 ![PairClass.starStar] -
      (pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar]) = 0 :=
    (mul_eq_zero.1 hm0).resolve_left (pow_ne_zero 2 hp_pos.ne')
  have hs2 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] = 0 :=
    (mul_eq_zero.1 hm2).resolve_left hc2.ne'
  have hs3 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] = 0 :=
    (mul_eq_zero.1 hm3).resolve_left hc3.ne'
  have hs4 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] = 0 :=
    (mul_eq_zero.1 hm4).resolve_left hc4.ne'
  have hs5 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] = 0 :=
    (mul_eq_zero.1 hm5).resolve_left hc5.ne'
  have hstar0 : pairCylProb μ 0 ![PairClass.starStar] = 0 := by linarith
  have hq0 : cylProb μ 0 ![EnvSymbol.qmark] = 0 := by
    have he := envPush_cylProb_even1 hp_pos.le le_rfl (by linarith) μ EnvSymbol.qmark
    rw [hstat] at he
    simp only [PairClass.rule_zeroZero_qmark, zero_mul, PairClass.rule_starStar_qmark, sub_zero,
      PairClass.rule_oneStar_qmark, add_zero, hstar0, mul_zero] at he
    exact he
  have hqvec : ![EnvSymbol.qmark] = (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
    ext j; fin_cases j; rfl
  have hq0_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h0 := (cylProb_eq_zero_iff μ 0 ![EnvSymbol.qmark]).1 hq0
    rwa [hqvec] at h0
  have hq1_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h1 := hsym.cyl1_zero_eq_one EnvSymbol.qmark
    rw [hqvec] at h1
    rw [← h1]; exact hq0_meas
  intro x
  rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show (n + n : ℤ) = 0 + 2 * n by ring, hsym.shift_two_int 0 n]; exact hq0_meas
  · rw [show (2 * n + 1 : ℤ) = 1 + 2 * n by ring, hsym.shift_two_int 1 n]; exact hq1_meas

/-- For `q = 0` and `p₀ < p ≤ 1`, no symmetric stationary distribution of `Ê_{p,0}` assigns
positive probability to `?` at any site. -/
theorem no_stationary_qmark_of_q_eq_zero {p : ℝ} (hp0 : p0 < p) (hp1 : p ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p 0 (lt_trans p0_pos hp0).le le_rfl (by linarith)) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  by_cases hlt : p < p1
  · exact qmark_zero_of_q_eq_zero_Ioo hp0 hlt hstat hsym
  · have hp_half : 1 / 2 < p := lt_of_lt_of_le half_lt_p1 (not_lt.1 hlt)
    exact qmark_zero_of_q_eq_zero_half_lt hp_half hp1 hstat hsym

end WeightW3ToW5

end Papers.arxiv_2212_01753
