module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.MeasureDuality

/-!
# Reversible Measure Evolution, Quantum Hamiltonians, and Infinite Witnesses

Formalization of the reversible measure-evolution theorem (`\ref{Theo:measure2}` in bounded-rate
uniformized form), Section 2.2 time-reversal/self-duality remarks (ll. 501–518, 603–616),
finite-state bridges to `PaperLib.Probability.MarkovProcess.ReverseDuality`, **Section 2.3**
(`main.tex` ll. 621–692: `\eref{scp}`, `\eref{revdef}`,
`\eref{dualityH}`, `\eref{revdualityH}`, `\eref{intdualityH}`, `\eref{measure3}`, and the
invariant-subspace remark), and positive/negative infinite `[Countable]` witnesses on `ℕ`.

## Main declarations (in `Papers.arxiv_2211_02844`)

* Bounded-rate uniformized `\ref{Theo:measure2}` and reversibility transfer:
  `isCountableReversibleMeasure_countableUnifSemigroup`, `theo_measure2_countable_unif`.
* Section 2.2 remarks (time-reversed duality & self-duality / similarity):
  `IsCountableDual`, `isCountableReverseDual_iff_isCountableDual_reversed`,
  `commute_of_isCountableReversibleMeasure_of_isCountableReverseDual`,
  `commute_of_isReversibleMeasure_of_isReverseDualOperator`,
  `similarity_of_isReversibleMeasure_of_isReverseDualOperator`.
* Finite-state bridges to `PaperLib.Probability.MarkovProcess.ReverseDuality`:
  `isBoundedMarkovGenerator_iff_isMarkovGenerator`,
  `exists_isBoundedMarkovGenerator_iff_isMarkovGenerator`,
  `countableUnifStep_eq_uniformizedChain`, `countableKernelPow_eq_pow`,
  `countableUnifSemigroup_eq_exp_smul`, `isCountableProbDist_iff_isProbDist`,
  `isCountableReverseDual_iff_isReverseDualOperator`,
  `isCountableReversibleMeasure_iff_isReversibleMeasure`,
  `countableEvolveMeasure_eq_vecMul`,
  `vecMul_exp_smul_eq_of_isReverseDualOperator_of_isMarkovGenerator`,
  `vecMul_exp_smul_eq_of_isReversibleMeasure_of_isMarkovGenerator`.
* Section 2.3 quantum Hamiltonians, Dirac inner product, and invariant subspaces:
  `diracInner`, `hamiltonianReversed`, `hamiltonianReversed_generatorHamiltonian`,
  `hamiltonianReversed_mulVec_eq_zero`,
  `hamiltonianReversed_generatorHamiltonian_mulVec_eq_zero`,
  `hamiltonianReversed_transpose_mulVec_one_eq_zero`, `isDualOperator_iff_hamiltonian`,
  `hamiltonian_intertwine_of_isReversibleMeasure_of_isReverseDualOperator`,
  `transitionProb_eq_exp_smul_generatorHamiltonian`,
  `ket_exp_neg_smul_eq_vecMul_exp_smul`,
  `ket_exp_neg_smul_eq_sum_of_isReversibleMeasure`,
  `exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_isReversibleMeasure`.
* Infinite `[Countable]` positive and negative witnesses on `ℕ`:
  `natWalkGen`, `isBoundedMarkovGenerator_natWalkGen`,
  `isCountableReversibleMeasure_natWalkGen`, `natWalkStep`,
  `isCountableProbDist_natWalkStep`, `isCountableReverseDual_natWalkGen`,
  `theo_measure1_natWalkGen`, `theo_measure2_natWalkGen`, `isCountableDual_natWalkGen`,
  `theo_measure1_semigroup_natWalkGen`, `theo_measure2_semigroup_natWalkGen`,
  `not_isCountableReverseDual_natWalkGen_zero`.

## Source correspondence

* `main.tex`:
  * `\eref{scp}` (Section 2.1 & Section 2.3): `diracInner`, `diracInner_real_eq_dotProduct`,
    `dotProduct_single_exp_smul_eq`.
  * `\label{Theo:measure2}`, `\eref{measure2}` (ll. 575–601): `theo_measure2_countable_unif`,
    `vecMul_exp_smul_eq_of_isReversibleMeasure_of_isMarkovGenerator`.
  * Remarks (ll. 501–518, 603–616): `isCountableReverseDual_iff_isCountableDual_reversed`,
    `commute_of_isCountableReversibleMeasure_of_isCountableReverseDual`,
    `commute_of_isReversibleMeasure_of_isReverseDualOperator`,
    `similarity_of_isReversibleMeasure_of_isReverseDualOperator`.
  * `\eref{revdef}` (ll. 645–650): `hamiltonianReversed`,
    `hamiltonianReversed_generatorHamiltonian`, `hamiltonianReversed_mulVec_eq_zero`,
    `hamiltonianReversed_generatorHamiltonian_mulVec_eq_zero`.
  * `\eref{dualityH}` (ll. 651–657): `isDualOperator_iff_hamiltonian`.
  * `\eref{revdualityH}`, `\eref{intdualityH}` (ll. 658–666):
    `ProbabilityTheory.isReverseDualOperator_iff_generatorHamiltonian`,
    `ProbabilityTheory.intertwine_iff_generatorHamiltonian`,
    `hamiltonian_intertwine_of_isReversibleMeasure_of_isReverseDualOperator`.
  * `\eref{measure3}` (ll. 668–687): `transitionProb_eq_exp_smul_generatorHamiltonian`,
    `ket_exp_neg_smul_eq_vecMul_exp_smul`, `ket_exp_neg_smul_eq_sum_of_isReversibleMeasure`.
  * Invariant-subspace remark (ll. 689–692):
    `Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine`,
    `Matrix.exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine`,
    `exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_isReversibleMeasure`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open scoped ENNReal Matrix

section PrivateHelpers

private lemma summable_single_right' {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    Summable fun x : α ↦ if x = a then c else 0 :=
  (hasSum_ite_eq a c).summable

private lemma summable_single_left' {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    Summable fun x : α ↦ if a = x then c else 0 :=
  (summable_single_right' a c).congr fun x ↦ by simp [eq_comm]

private lemma tsum_single_right' {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    (∑' x : α, if x = a then c else 0) = c :=
  tsum_ite_eq a fun _ ↦ c

private lemma tsum_single_left' {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    (∑' x : α, if a = x then c else 0) = c := by
  simp

private lemma summable_mul_of_le_one_right' {α : Type*} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Summable fun x ↦ f x * g x :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hf0 x) (hg0 x))
    (fun x ↦ mul_le_of_le_one_right (hf0 x) (hg1 x)) hf

private lemma real_eq_of_ofReal_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal a = ENNReal.ofReal b) : a = b := by
  have hto := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using hto

end PrivateHelpers

section UniformizedReversibleMeasure2

variable {S X Y : Type*}

private lemma isCountableReversibleMeasure_countableUnifStep [DecidableEq X]
    {Q : X → X → ℝ} {π : X → ℝ} (Λ : ℝ) (hrev : IsCountableReversibleMeasure Q π) :
    IsCountableReversibleMeasure (countableUnifStep Q Λ) π := by
  intro x x'
  simp only [countableUnifStep_apply]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp only [zero_add]
    calc π x * (Λ⁻¹ * Q x x') = Λ⁻¹ * (π x * Q x x') := by ring
      _ = Λ⁻¹ * (π x' * Q x' x) := by rw [hrev x x']
      _ = π x' * (Λ⁻¹ * Q x' x) := by ring

private lemma isCountableReversibleMeasure_countableKernelPow [DecidableEq X]
    {K : X → X → ℝ} {π : X → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1)
    (hrev : IsCountableReversibleMeasure K π) :
    ∀ n : ℕ, IsCountableReversibleMeasure (countableKernelPow K n) π
  | 0 => fun x x' ↦ by
    simp only [countableKernelPow_zero]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  | n + 1 => fun x x' ↦ by
    have ih := isCountableReversibleMeasure_countableKernelPow hK_nonneg hK_row hrev n
    rw [countableKernelPow_succ, countableKernelPow_succ_left hK_nonneg hK_row n x' x,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    calc π x * (countableKernelPow K n x z * K z x')
        = (π x * countableKernelPow K n x z) * K z x' := by ring
      _ = (π z * countableKernelPow K n z x) * K z x' := by rw [ih x z]
      _ = countableKernelPow K n z x * (π z * K z x') := by ring
      _ = countableKernelPow K n z x * (π x' * K x' z) := by rw [hrev z x']
      _ = π x' * (K x' z * countableKernelPow K n z x) := by ring

/-- Reversibility transfers from a bounded-rate generator `Q` to its uniformized semigroup. -/
theorem isCountableReversibleMeasure_countableUnifSemigroup [DecidableEq X]
    {Q : X → X → ℝ} {π : X → ℝ} {Λ : ℝ} (hQ : IsBoundedMarkovGenerator Q Λ)
    (hrev : IsCountableReversibleMeasure Q π) (t : ℝ) :
    IsCountableReversibleMeasure (countableUnifSemigroup Q Λ t) π := by
  intro x x'
  have hpow := isCountableReversibleMeasure_countableKernelPow (countableUnifStep_nonneg hQ)
    (fun a ↦ ⟨countableUnifStep_summable hQ a, countableUnifStep_tsum_eq_one hQ a⟩)
    (isCountableReversibleMeasure_countableUnifStep Λ hrev)
  have hmul (c : ℝ) (g : ℕ → ℝ) : c * ∑' n, g n = ∑' n, c * g n := tsum_mul_left.symm
  simp_rw [countableUnifSemigroup_apply]
  rw [mul_left_comm (π x), mul_left_comm (π x'), hmul (π x), hmul (π x')]
  congr 1
  refine tsum_congr fun n ↦ ?_
  calc π x * (((Λ * t) ^ n / n.factorial) * countableKernelPow (countableUnifStep Q Λ) n x x')
      = ((Λ * t) ^ n / n.factorial) * (π x * countableKernelPow (countableUnifStep Q Λ) n x x') :=
          by ring
    _ = ((Λ * t) ^ n / n.factorial) *
          (π x' * countableKernelPow (countableUnifStep Q Λ) n x' x) := by rw [hpow n x x']
    _ = π x' * (((Λ * t) ^ n / n.factorial) *
          countableKernelPow (countableUnifStep Q Λ) n x' x) := by ring

private lemma intertwine_countableKernelPow
    [DecidableEq X] [DecidableEq Y] {K_Q : X → X → ℝ} {K_W : Y → Y → ℝ} {μ : X → Y → ℝ}
    (hKQ_nonneg : ∀ x x', 0 ≤ K_Q x x')
    (hKQ_row : ∀ x, Summable (K_Q x) ∧ ∑' x', K_Q x x' = 1)
    (hKW_nonneg : ∀ y y', 0 ≤ K_W y y')
    (hKW_row : ∀ y, Summable (K_W y) ∧ ∑' y', K_W y y' = 1)
    (hμ : ∀ x, IsCountableProbDist (μ x))
    (hInt : ∀ x y', ∑' y, μ x y * K_W y y' = ∑' x', K_Q x x' * μ x' y') :
    ∀ n : ℕ, ∀ x y', ∑' y, μ x y * countableKernelPow K_W n y y' =
      ∑' x', countableKernelPow K_Q n x x' * μ x' y'
  | 0, x, y' => by
    have hsW (y : Y) : μ x y * countableKernelPow K_W 0 y y' = if y = y' then μ x y' else 0 := by
      simp only [countableKernelPow_zero]
      split_ifs with h
      · subst h; simp
      · simp
    have hsQ (x' : X) : countableKernelPow K_Q 0 x x' * μ x' y' =
        if x = x' then μ x y' else 0 := by
      simp only [countableKernelPow_zero]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hsW, hsQ, tsum_single_right', tsum_single_left']
  | n + 1, x, y' => by
    have ih := intertwine_countableKernelPow hKQ_nonneg hKQ_row hKW_nonneg hKW_row hμ hInt n
    have hKW_le (y w : Y) : K_W y w ≤ 1 := by
      have h := (hKW_row y).1.le_tsum w fun u _ ↦ hKW_nonneg y u; rwa [(hKW_row y).2] at h
    have hKWn_le (a b : Y) := countableKernelPow_le_one hKW_nonneg hKW_row n a b
    have hsum_L := summable_mul_of_le_one_right' (hμ x).1 (hμ x).2.1
      (countableKernelPow_nonneg hKW_nonneg (n + 1) · y')
      (countableKernelPow_le_one hKW_nonneg hKW_row (n + 1) · y')
    have hsum_R := summable_mul_of_le_one_right' (countableKernelPow_nonneg hKQ_nonneg (n + 1) x)
      (countableKernelPow_row hKQ_nonneg hKQ_row (n + 1) x).1 (fun x'' ↦ (hμ x'').1 y')
      (fun x'' ↦ (hμ x'').le_one y')
    refine real_eq_of_ofReal_eq' (tsum_nonneg fun y ↦ mul_nonneg ((hμ x).1 y)
        (countableKernelPow_nonneg hKW_nonneg (n + 1) y y'))
      (tsum_nonneg fun x'' ↦ mul_nonneg (countableKernelPow_nonneg hKQ_nonneg (n + 1) x x'')
        ((hμ x'').1 y')) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg ((hμ x).1 y)
        (countableKernelPow_nonneg hKW_nonneg (n + 1) y y')) hsum_L,
      ENNReal.ofReal_tsum_of_nonneg (fun x'' ↦ mul_nonneg
        (countableKernelPow_nonneg hKQ_nonneg (n + 1) x x'') ((hμ x'').1 y')) hsum_R]
    have h1 (y : Y) : ENNReal.ofReal (μ x y * countableKernelPow K_W (n + 1) y y') =
        ∑' z, ENNReal.ofReal (μ x y * countableKernelPow K_W n y z) *
          ENNReal.ofReal (K_W z y') := by
      have hsz := summable_mul_of_le_one_right' (countableKernelPow_nonneg hKW_nonneg n y)
        (countableKernelPow_row hKW_nonneg hKW_row n y).1 (hKW_nonneg · y') (hKW_le · y')
      rw [countableKernelPow_succ, ENNReal.ofReal_mul ((hμ x).1 y),
        ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg
          (countableKernelPow_nonneg hKW_nonneg n y z) (hKW_nonneg z y')) hsz,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z ↦ ?_
      rw [ENNReal.ofReal_mul (countableKernelPow_nonneg hKW_nonneg n y z), ← mul_assoc,
        ← ENNReal.ofReal_mul ((hμ x).1 y)]
    simp_rw [h1]; rw [tsum_comm]
    have h2 (z : Y) : (∑' y, ENNReal.ofReal (μ x y * countableKernelPow K_W n y z) *
        ENNReal.ofReal (K_W z y')) = ∑' x', ENNReal.ofReal (countableKernelPow K_Q n x x') *
          ENNReal.ofReal (μ x' z * K_W z y') := by
      have hsW := summable_mul_of_le_one_right' (hμ x).1 (hμ x).2.1
        (countableKernelPow_nonneg hKW_nonneg n · z) (hKWn_le · z)
      have hsQ := summable_mul_of_le_one_right' (countableKernelPow_nonneg hKQ_nonneg n x)
        (countableKernelPow_row hKQ_nonneg hKQ_row n x).1 (fun x' ↦ (hμ x').1 z)
        (fun x' ↦ (hμ x').le_one z)
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
          (fun y ↦ mul_nonneg ((hμ x).1 y) (countableKernelPow_nonneg hKW_nonneg n y z)) hsW,
        ih x z, ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg
          (countableKernelPow_nonneg hKQ_nonneg n x x') ((hμ x').1 z)) hsQ,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x' ↦ ?_
      rw [ENNReal.ofReal_mul (countableKernelPow_nonneg hKQ_nonneg n x x'),
        ENNReal.ofReal_mul ((hμ x').1 z), mul_assoc]
    simp_rw [h2]; rw [tsum_comm]
    have h3 (x' : X) : (∑' z, ENNReal.ofReal (countableKernelPow K_Q n x x') *
        ENNReal.ofReal (μ x' z * K_W z y')) =
        ∑' x'', ENNReal.ofReal (countableKernelPow K_Q n x x' * K_Q x' x'') *
          ENNReal.ofReal (μ x'' y') := by
      have hsW := summable_mul_of_le_one_right' (hμ x').1 (hμ x').2.1
        (hKW_nonneg · y') (hKW_le · y')
      have hsQ := summable_mul_of_le_one_right' (hKQ_nonneg x') (hKQ_row x').1
        (fun x'' ↦ (hμ x'').1 y') (fun x'' ↦ (hμ x'').le_one y')
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun z ↦ mul_nonneg ((hμ x').1 z) (hKW_nonneg z y')) hsW, hInt x' y',
        ENNReal.ofReal_tsum_of_nonneg (fun x'' ↦ mul_nonneg (hKQ_nonneg x' x'')
          ((hμ x'').1 y')) hsQ, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x'' ↦ ?_
      rw [ENNReal.ofReal_mul (hKQ_nonneg x' x''), ← mul_assoc,
        ← ENNReal.ofReal_mul (countableKernelPow_nonneg hKQ_nonneg n x x')]
    simp_rw [h3]; rw [tsum_comm]
    refine tsum_congr fun x'' ↦ ?_
    have hsx := summable_mul_of_le_one_right' (countableKernelPow_nonneg hKQ_nonneg n x)
      (countableKernelPow_row hKQ_nonneg hKQ_row n x).1 (hKQ_nonneg · x'') (fun x' ↦ by
        have h := (hKQ_row x').1.le_tsum x'' fun w _ ↦ hKQ_nonneg x' w; rwa [(hKQ_row x').2] at h)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg
        (countableKernelPow_nonneg hKQ_nonneg n x x') (hKQ_nonneg x' x'')) hsx,
      ← countableKernelPow_succ, ENNReal.ofReal_mul
        (countableKernelPow_nonneg hKQ_nonneg (n + 1) x x'')]

/-- Reversible uniformized measure evolution on countable state spaces: if a bounded-rate generator
`Q` is reversible w.r.t. nowhere-vanishing `π` and reverse dual to `W` w.r.t.
`(x, y) ↦ π x * μ x y`, then without any column-sum assumption on `Q`, evolving `μ x` under `W`
yields the convergent convex combination of `μ x'` weighted by the forward transition
probabilities of `Q` from `x` to `x'`. -/
theorem theo_measure2_countable_unif [DecidableEq X] [DecidableEq Y]
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {π : X → ℝ} {μ : X → Y → ℝ} {Λ_Q Λ_W : ℝ}
    (hQ : IsBoundedMarkovGenerator Q Λ_Q) (hW : IsBoundedMarkovGenerator W Λ_W)
    (hrev : IsCountableReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hμ : ∀ x, IsCountableProbDist (μ x))
    (hdual : IsCountableReverseDual Q W (fun x y ↦ π x * μ x y))
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (∀ y', countableEvolveMeasure (countableUnifSemigroup W Λ_W) t (μ x) y' =
      ∑' x', countableUnifSemigroup Q Λ_Q t x x' * μ x' y') ∧
    (∀ y', Summable fun x' ↦ countableUnifSemigroup Q Λ_Q t x x' * μ x' y') ∧
    IsCountableProbDist (countableEvolveMeasure (countableUnifSemigroup W Λ_W) t (μ x)) := by
  let Λ := max Λ_Q Λ_W
  have hQ' := hQ.mono (le_max_left Λ_Q Λ_W)
  have hW' := hW.mono (le_max_right Λ_Q Λ_W)
  have hPQ_eq := countableUnifSemigroup_clock_invariance hQ hQ' ht
  have hPW_eq := countableUnifSemigroup_clock_invariance hW hW' ht
  have hPQ_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hQ).toFamily
  have hPW_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hW).toFamily
  have hPQ'_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hQ').toFamily
  let K_Q := countableUnifStep Q Λ
  let K_W := countableUnifStep W Λ
  have hKQ_nonneg := countableUnifStep_nonneg hQ'
  have hKQ_row : ∀ a, Summable (K_Q a) ∧ ∑' b, K_Q a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hQ' a, countableUnifStep_tsum_eq_one hQ' a⟩
  have hKW_nonneg := countableUnifStep_nonneg hW'
  have hKW_row : ∀ a, Summable (K_W a) ∧ ∑' b, K_W a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW' a, countableUnifStep_tsum_eq_one hW' a⟩
  have hInt_gen :=
    intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual hrev hπ hdual
  have hInt_step (a : X) (b' : Y) : ∑' b, μ a b * K_W b b' = ∑' a', K_Q a a' * μ a' b' := by
    have hL : (∑' b, μ a b * K_W b b') = μ a b' + Λ⁻¹ * ∑' b, μ a b * W b b' := by
      have hs (b : Y) : μ a b * K_W b b' =
          (if b = b' then μ a b' else 0) + Λ⁻¹ * (μ a b * W b b') := by
        simp only [K_W, countableUnifStep_apply]; split_ifs with h <;> [subst h; skip] <;> ring
      simp_rw [hs]
      rw [(summable_single_right' b' (μ a b')).tsum_add ((hInt_gen a b').1.mul_left Λ⁻¹),
        tsum_single_right', tsum_mul_left]
    have hR : (∑' a', K_Q a a' * μ a' b') = μ a b' + Λ⁻¹ * ∑' a', Q a a' * μ a' b' := by
      have hs (a' : X) : K_Q a a' * μ a' b' =
          (if a = a' then μ a b' else 0) + Λ⁻¹ * (Q a a' * μ a' b') := by
        simp only [K_Q, countableUnifStep_apply]; split_ifs with h <;> [subst h; skip] <;> ring
      simp_rw [hs]
      rw [(summable_single_left' a (μ a b')).tsum_add ((hInt_gen a b').2.1.mul_left Λ⁻¹),
        tsum_single_left', tsum_mul_left]
    rw [hL, hR, (hInt_gen a b').2.2]
  have hInt_pow := intertwine_countableKernelPow hKQ_nonneg hKQ_row hKW_nonneg hKW_row hμ hInt_step
  have hcomm (y' : Y) := tsum_countableUnifSemigroup_eq hQ' hW' ht (hμ x)
    (fun x' ↦ (hμ x').1 y')
    (fun n x' ↦ countableKernelPow_nonneg hKQ_nonneg n x x')
    (fun n x' ↦ countableKernelPow_le_one hKQ_nonneg hKQ_row n x x')
    (fun x' ↦ hPQ'_fam.nonneg ht x x') (fun x' ↦ countableUnifSemigroup_apply Q Λ t x x') y'
    (fun n ↦ ⟨summable_mul_of_le_one_right' (countableKernelPow_nonneg hKQ_nonneg n x)
      (countableKernelPow_row hKQ_nonneg hKQ_row n x).1 (fun x' ↦ (hμ x').1 y')
      (fun x' ↦ (hμ x').le_one y'), hInt_pow n x y'⟩)
  exact ⟨fun y' ↦ by simpa [countableEvolveMeasure_apply, hPW_eq, hPQ_eq] using (hcomm y').1,
    fun y' ↦ summable_mul_of_le_one_right' (hPQ_fam.nonneg ht x) (hPQ_fam.summable ht x)
      (fun x' ↦ (hμ x').1 y') (fun x' ↦ (hμ x').le_one y'),
    isCountableProbDist_countableEvolveMeasure hPW_fam ht (hμ x)⟩

end UniformizedReversibleMeasure2

section Section22Remarks

variable {X Y : Type*}

/-- Conventional operator duality on countable state spaces (`W * D = D * Qᵀ` as convergent
series). -/
def IsCountableDual
    (W : Y → Y → ℝ) (Q : X → X → ℝ) (D : Y → X → ℝ) : Prop :=
  (∀ y x', Summable fun y' ↦ W y y' * D y' x') ∧
    (∀ y x', Summable fun x ↦ D y x * Q x' x) ∧
    ∀ y x', ∑' y', W y y' * D y' x' = ∑' x, D y x * Q x' x

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableDual`. -/
@[simp, grind =]
lemma isCountableDual_iff
    (W : Y → Y → ℝ) (Q : X → X → ℝ) (D : Y → X → ℝ) :
    IsCountableDual W Q D ↔
      (∀ y x', Summable fun y' ↦ W y y' * D y' x') ∧
        (∀ y x', Summable fun x ↦ D y x * Q x' x) ∧
        ∀ y x', ∑' y', W y y' * D y' x' = ∑' x, D y x * Q x' x :=
  Iff.rfl

private lemma reversed_left_term_eq {Y : Type*} {W : Y → Y → ℝ} {R_row : Y → ℝ} {π_W : Y → ℝ}
    (hπW : ∀ y, π_W y ≠ 0) (y y' : Y) (c : ℝ) :
    ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * R_row y' * c) =
      ((π_W y)⁻¹ * c) * (R_row y' * W y' y) := by
  calc ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * R_row y' * c)
      = ((π_W y)⁻¹ * c) * (R_row y' * W y' y) * (π_W y' * (π_W y')⁻¹) := by ring
    _ = ((π_W y)⁻¹ * c) * (R_row y' * W y' y) := by rw [mul_inv_cancel₀ (hπW y'), mul_one]

private lemma reversed_right_term_eq {X : Type*} {Q : X → X → ℝ} {R_col : X → ℝ} {π_Q : X → ℝ}
    (hπQ : ∀ x, π_Q x ≠ 0) (x x' : X) (c : ℝ) :
    (c * R_col x' * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x') =
      (c * (π_Q x)⁻¹) * (Q x' x * R_col x') := by
  calc (c * R_col x' * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x')
      = (c * (π_Q x)⁻¹) * (Q x' x * R_col x') * ((π_Q x')⁻¹ * π_Q x') := by ring
    _ = (c * (π_Q x)⁻¹) * (Q x' x * R_col x') := by rw [inv_mul_cancel₀ (hπQ x'), mul_one]

private lemma tsum_reversed_left {Y : Type*} {W : Y → Y → ℝ} {R_row : Y → ℝ} {π_W : Y → ℝ}
    (hπW : ∀ y, π_W y ≠ 0) (y : Y) (c : ℝ) :
    (∑' y', ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * R_row y' * c)) =
      (π_W y)⁻¹ * (∑' y', R_row y' * W y' y) * c := by
  simp_rw [reversed_left_term_eq hπW y _ c, tsum_mul_left]
  ring

private lemma tsum_reversed_right {X : Type*} {Q : X → X → ℝ} {R_col : X → ℝ} {π_Q : X → ℝ}
    (hπQ : ∀ x, π_Q x ≠ 0) (x : X) (c : ℝ) :
    (∑' x', (c * R_col x' * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x')) =
      c * (∑' x', Q x' x * R_col x') * (π_Q x)⁻¹ := by
  simp_rw [reversed_right_term_eq hπQ x _ c, tsum_mul_left]
  ring

/-- Time-reversal correspondence: for nowhere-vanishing reference weights `π_Q, π_W`, reverse
duality between `Q` and `W` w.r.t. `R` coincides with conventional duality between the
time-reversed operators `W_rev` and `Q_rev` w.r.t. `D y x = (π_W y)⁻¹ * R x y * (π_Q x)⁻¹`. -/
theorem isCountableReverseDual_iff_isCountableDual_reversed
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {R : X → Y → ℝ} {π_Q : X → ℝ} {π_W : Y → ℝ}
    (hπQ : ∀ x, π_Q x ≠ 0) (hπW : ∀ y, π_W y ≠ 0) :
    IsCountableReverseDual Q W R ↔
      IsCountableDual
        (fun y y' ↦ (π_W y)⁻¹ * W y' y * π_W y')
        (fun x x' ↦ (π_Q x)⁻¹ * Q x' x * π_Q x')
        (fun y x ↦ (π_W y)⁻¹ * R x y * (π_Q x)⁻¹) := by
  simp only [isCountableReverseDual_iff, isCountableDual_iff]
  constructor
  · rintro ⟨hsW, hsQ, heq⟩
    refine ⟨fun y x ↦ ?_, fun y x ↦ ?_, fun y x ↦ ?_⟩
    · simp_rw [reversed_left_term_eq hπW y _ (π_Q x)⁻¹]
      exact (hsW x y).mul_left _
    · refine ((hsQ x y).mul_left ((π_W y)⁻¹ * (π_Q x)⁻¹)).congr fun x' ↦ ?_
      exact (reversed_right_term_eq (Q := Q) (R_col := fun a ↦ R a y) hπQ x x' (π_W y)⁻¹).symm
    · rw [tsum_reversed_left hπW y (π_Q x)⁻¹, tsum_reversed_right hπQ x (π_W y)⁻¹, heq x y]
  · rintro ⟨hsL, hsR, heq⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := hsL y x
      simp_rw [reversed_left_term_eq hπW y _ (π_Q x)⁻¹] at h1
      have hc_ne : (π_W y)⁻¹ * (π_Q x)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (hπW y)) (inv_ne_zero (hπQ x))
      exact (h1.mul_left ((π_W y)⁻¹ * (π_Q x)⁻¹)⁻¹).congr fun y' ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    · have hc_ne : (π_W y)⁻¹ * (π_Q x)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (hπW y)) (inv_ne_zero (hπQ x))
      refine ((hsR y x).mul_left ((π_W y)⁻¹ * (π_Q x)⁻¹)⁻¹).congr fun x' ↦ ?_
      have hterm := reversed_right_term_eq (Q := Q) (R_col := fun a ↦ R a y) hπQ x x' (π_W y)⁻¹
      rw [hterm, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    · have hxy := heq y x
      rw [tsum_reversed_left hπW y (π_Q x)⁻¹, tsum_reversed_right hπQ x (π_W y)⁻¹] at hxy
      exact mul_left_cancel₀ (inv_ne_zero (hπW y)) (mul_right_cancel₀ (inv_ne_zero (hπQ x)) hxy)

/-- Self-duality symmetry on countable state spaces: when `W` has a nowhere-vanishing reversible
measure `π` and is reverse dual to itself w.r.t. `(x, y) ↦ π x * S x y`, `S` commutes with `W` as
convergent series. -/
theorem commute_of_isCountableReversibleMeasure_of_isCountableReverseDual
    {W S : X → X → ℝ} {π : X → ℝ}
    (hrev : IsCountableReversibleMeasure W π) (hπ : ∀ x, π x ≠ 0)
    (hR : IsCountableReverseDual W W (fun x y ↦ π x * S x y)) (x y' : X) :
    (Summable fun y ↦ S x y * W y y') ∧
      (Summable fun x' ↦ W x x' * S x' y') ∧
      ∑' y, S x y * W y y' = ∑' x', W x x' * S x' y' :=
  intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual hrev hπ hR x y'

/-- Finite-state self-duality symmetry: when `W` is reversible w.r.t. nowhere-vanishing `π` and
reverse dual to itself w.r.t. `(x, y) ↦ π x * S x y`, `S` and `W` commute (`Commute S W`). -/
theorem commute_of_isReversibleMeasure_of_isReverseDualOperator [Fintype X]
    {W S : Matrix X X ℝ} {π : X → ℝ}
    (hrev : ProbabilityTheory.IsReversibleMeasure W π) (hπ : ∀ x, π x ≠ 0)
    (hR : ProbabilityTheory.IsReverseDualOperator W W (Matrix.of fun x y ↦ π x * S x y)) :
    Commute S W :=
  ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrev hπ hR

/-- Similarity transformation from reversible reverse duality: when `Q` is reversible w.r.t.
nowhere-vanishing `π`, reverse dual to `W` w.r.t. `(x, y) ↦ π x * S x y`, and `S` is invertible,
`W` and `Q` are conjugate via `W = S⁻¹ * Q * S`. -/
theorem similarity_of_isReversibleMeasure_of_isReverseDualOperator [Fintype X] [DecidableEq X]
    {Q W S : Matrix X X ℝ} {π : X → ℝ}
    (hrev : ProbabilityTheory.IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hS : IsUnit S.det)
    (hR : ProbabilityTheory.IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * S x y)) :
    W = S⁻¹ * Q * S := by
  have hInt :=
    ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrev hπ hR
  calc W = 1 * W := (Matrix.one_mul W).symm
    _ = (S⁻¹ * S) * W := by rw [Matrix.nonsing_inv_mul S hS]
    _ = S⁻¹ * (S * W) := Matrix.mul_assoc S⁻¹ S W
    _ = S⁻¹ * (Q * S) := by rw [hInt]
    _ = S⁻¹ * Q * S := (Matrix.mul_assoc S⁻¹ Q S).symm

end Section22Remarks

section FiniteStateBridges

variable {S X Y : Type*}

/-- Equivalence of `IsBoundedMarkovGenerator` with `Matrix.IsMarkovGenerator` on `[Fintype S]`. -/
theorem isBoundedMarkovGenerator_iff_isMarkovGenerator [Fintype S] (W : Matrix S S ℝ) (Λ : ℝ) :
    IsBoundedMarkovGenerator W Λ ↔ 0 < Λ ∧ W.IsMarkovGenerator ∧ ∀ x, -W x x ≤ Λ := by
  have hiff := isBoundedMarkovGenerator_iff (fun x y ↦ W x y) Λ
  change IsBoundedMarkovGenerator (fun x y ↦ W x y) Λ ↔ _
  rw [hiff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  constructor
  · rintro ⟨hpos, hoff, _, hrow, hdiag⟩
    exact ⟨hpos, ⟨hoff, fun x ↦ by simpa [tsum_fintype] using hrow x⟩, hdiag⟩
  · rintro ⟨hpos, ⟨hoff, hrow⟩, hdiag⟩
    exact ⟨hpos, hoff, fun x ↦ Summable.of_finite, fun x ↦ by simpa [tsum_fintype] using hrow x,
      hdiag⟩

/-- On `[Fintype S]`, existence of a uniformization bound `Λ` for `IsBoundedMarkovGenerator W Λ`
is equivalent to `Matrix.IsMarkovGenerator W`. -/
theorem exists_isBoundedMarkovGenerator_iff_isMarkovGenerator [Fintype S] (W : Matrix S S ℝ) :
    (∃ Λ, IsBoundedMarkovGenerator W Λ) ↔ W.IsMarkovGenerator := by
  constructor
  · rintro ⟨Λ, hW⟩
    exact ((isBoundedMarkovGenerator_iff_isMarkovGenerator W Λ).mp hW).2.1
  · intro hW
    refine ⟨1 + ∑ x : S, |W x x|, (isBoundedMarkovGenerator_iff_isMarkovGenerator W _).mpr ?_⟩
    have hsum_nonneg : 0 ≤ ∑ x : S, |W x x| := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
    refine ⟨by linarith, hW, fun x ↦ ?_⟩
    have hle : |W x x| ≤ ∑ y : S, |W y y| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (W y y)) (Finset.mem_univ x)
    linarith [neg_le_abs (W x x)]

/-- On `[DecidableEq S]`, `countableUnifStep` agrees entrywise with `Matrix.uniformizedChain`. -/
lemma countableUnifStep_eq_uniformizedChain [DecidableEq S] (W : Matrix S S ℝ) (Λ : ℝ) (x y : S) :
    countableUnifStep W Λ x y = W.uniformizedChain Λ x y := by
  change countableUnifStep (fun a b ↦ W a b) Λ x y = _
  rw [countableUnifStep_apply]
  simp [Matrix.uniformizedChain_apply, Matrix.one_apply]

/-- On `[Fintype S] [DecidableEq S]`, `countableKernelPow` coincides with matrix powers `K ^ n`. -/
theorem countableKernelPow_eq_pow [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (n : ℕ)
    (x y : S) : countableKernelPow K n x y = (K ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    change countableKernelPow (fun a b ↦ K a b) 0 x y = _
    rw [countableKernelPow_zero]
    simp [Matrix.one_apply]
  | succ n ih =>
    change countableKernelPow (fun a b ↦ K a b) (n + 1) x y = _
    rw [countableKernelPow_succ, pow_succ, Matrix.mul_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z]

/-- On `[Fintype S] [DecidableEq S]`, `countableUnifSemigroup W Λ t` equals
`NormedSpace.exp (t • W)` for all `t : ℝ` whenever `Λ ≠ 0`. -/
theorem countableUnifSemigroup_eq_exp_smul [Fintype S] [DecidableEq S] (W : Matrix S S ℝ) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (t : ℝ) (x y : S) :
    countableUnifSemigroup W Λ t x y = NormedSpace.exp (t • W) x y := by
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply W hΛ t x y
  change countableUnifSemigroup (fun a b ↦ W a b) Λ t x y = _
  rw [countableUnifSemigroup_apply, ← tsum_mul_left, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hstep : countableUnifStep (fun a b ↦ W a b) Λ = W.uniformizedChain Λ := by
    ext a b; exact countableUnifStep_eq_uniformizedChain W Λ a b
  rw [hstep, countableKernelPow_eq_pow (W.uniformizedChain Λ) n x y, neg_mul]
  ring

/-- Equivalence of `IsCountableProbDist` with `ProbabilityTheory.IsProbDist` on `[Fintype S]`. -/
theorem isCountableProbDist_iff_isProbDist [Fintype S] (μ : S → ℝ) :
    IsCountableProbDist μ ↔ ProbabilityTheory.IsProbDist μ := by
  rw [isCountableProbDist_iff, ProbabilityTheory.isProbDist_iff]
  constructor
  · rintro ⟨h0, _, h1⟩
    exact ⟨h0, by simpa [tsum_fintype] using h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, Summable.of_finite, by simpa [tsum_fintype] using h1⟩

/-- Equivalence of `IsCountableReverseDual` with `ProbabilityTheory.IsReverseDualOperator` on
finite state spaces. -/
theorem isCountableReverseDual_iff_isReverseDualOperator [Fintype X] [Fintype Y]
    (Q : Matrix X X ℝ) (W : Matrix Y Y ℝ) (Rmat : Matrix X Y ℝ) :
    IsCountableReverseDual Q W Rmat ↔ ProbabilityTheory.IsReverseDualOperator Q W Rmat := by
  have hiff := isCountableReverseDual_iff (fun a b ↦ Q a b) (fun a b ↦ W a b) (fun a b ↦ Rmat a b)
  change IsCountableReverseDual (fun a b ↦ Q a b) (fun a b ↦ W a b) (fun a b ↦ Rmat a b) ↔ _
  rw [hiff, ProbabilityTheory.isReverseDualOperator_iff, ← Matrix.ext_iff]
  constructor
  · rintro ⟨_, _, h⟩
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, tsum_fintype] using h
  · intro h
    exact ⟨fun _ _ ↦ Summable.of_finite, fun _ _ ↦ Summable.of_finite,
      by simpa only [Matrix.mul_apply, Matrix.transpose_apply, tsum_fintype] using h⟩

/-- Definitional equivalence of `IsCountableReversibleMeasure` with
`ProbabilityTheory.IsReversibleMeasure`. -/
theorem isCountableReversibleMeasure_iff_isReversibleMeasure (Q : Matrix S S ℝ) (π : S → ℝ) :
    IsCountableReversibleMeasure Q π ↔ ProbabilityTheory.IsReversibleMeasure Q π :=
  Iff.rfl

/-- On `[Fintype S]`, `countableEvolveMeasure` agrees with row-vector multiplication `μ ᵥ* P t`. -/
lemma countableEvolveMeasure_eq_vecMul [Fintype S] (P : ℝ → Matrix S S ℝ) (t : ℝ)
    (μ : S → ℝ) (y : S) : countableEvolveMeasure P t μ y = (μ ᵥ* P t) y := by
  change countableEvolveMeasure (fun s a b ↦ P s a b) t μ y = _
  rw [countableEvolveMeasure_apply, tsum_fintype]
  rfl

/-- Bridge from `theo_measure1_countable_unif` on finite Markov generators (`t ≥ 0`) to matrix
exponential evolution. -/
theorem vecMul_exp_smul_eq_of_isReverseDualOperator_of_isMarkovGenerator [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ}
    {Rmat : Matrix X Y ℝ} (hQ : Q.IsMarkovGenerator) (hW : W.IsMarkovGenerator)
    (hR_prob : ∀ x, ProbabilityTheory.IsProbDist (Rmat x))
    (hR : ProbabilityTheory.IsReverseDualOperator Q W Rmat) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (Rmat x) ᵥ* NormedSpace.exp (t • W) =
      ∑ x' : X, NormedSpace.exp (t • Q) x' x • Rmat x' := by
  obtain ⟨Λ_Q, hQb⟩ := (exists_isBoundedMarkovGenerator_iff_isMarkovGenerator Q).mpr hQ
  obtain ⟨Λ_W, hWb⟩ := (exists_isBoundedMarkovGenerator_iff_isMarkovGenerator W).mpr hW
  have h1 := (theo_measure1_countable_unif hQb hWb
    (fun a ↦ (isCountableProbDist_iff_isProbDist (Rmat a)).mpr (hR_prob a))
    ((isCountableReverseDual_iff_isReverseDualOperator Q W Rmat).mpr hR) ht x).1
  ext y'
  have hy := h1 y'
  simp only [countableEvolveMeasure_apply,
    countableUnifSemigroup_eq_exp_smul W hWb.pos.ne' t,
    countableUnifSemigroup_eq_exp_smul Q hQb.pos.ne' t, tsum_fintype] at hy
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy

/-- Bridge from `theo_measure2_countable_unif` on finite Markov generators (`t ≥ 0`) to matrix
exponential evolution under reversibility. -/
theorem vecMul_exp_smul_eq_of_isReversibleMeasure_of_isMarkovGenerator [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ}
    {μ : Matrix X Y ℝ} (hQ : Q.IsMarkovGenerator) (hW : W.IsMarkovGenerator)
    (hrev : ProbabilityTheory.IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hμ : ∀ x, ProbabilityTheory.IsProbDist (μ x))
    (hR : ProbabilityTheory.IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y))
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (μ x) ᵥ* NormedSpace.exp (t • W) =
      ∑ x' : X, NormedSpace.exp (t • Q) x x' • μ x' := by
  obtain ⟨Λ_Q, hQb⟩ := (exists_isBoundedMarkovGenerator_iff_isMarkovGenerator Q).mpr hQ
  obtain ⟨Λ_W, hWb⟩ := (exists_isBoundedMarkovGenerator_iff_isMarkovGenerator W).mpr hW
  have h2 := (theo_measure2_countable_unif hQb hWb
    ((isCountableReversibleMeasure_iff_isReversibleMeasure Q π).mpr hrev) hπ
    (fun a ↦ (isCountableProbDist_iff_isProbDist (μ a)).mpr (hμ a))
    ((isCountableReverseDual_iff_isReverseDualOperator Q W _).mpr hR) ht x).1
  ext y'
  have hy := h2 y'
  simp only [countableEvolveMeasure_apply,
    countableUnifSemigroup_eq_exp_smul W hWb.pos.ne' t,
    countableUnifSemigroup_eq_exp_smul Q hQb.pos.ne' t, tsum_fintype] at hy
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy

end FiniteStateBridges

section QuantumHamiltonians

variable {S R X Y : Type*}

/-- Complex Dirac bra-ket scalar product `⟨φ | ψ⟩ = ∑ i, star (φ i) * ψ i`. -/
def diracInner [Fintype S] (φ ψ : S → ℂ) : ℂ :=
  ∑ i : S, star (φ i) * ψ i

/-- Definitional expansion of `Papers.arxiv_2211_02844.diracInner`. -/
lemma diracInner_def [Fintype S] (φ ψ : S → ℂ) :
    diracInner φ ψ = ∑ i : S, star (φ i) * ψ i := rfl

/-- On real-valued vectors embedded into `ℂ`, `diracInner` coincides with `dotProduct`. -/
theorem diracInner_real_eq_dotProduct [Fintype S] (u v : S → ℝ) :
    diracInner (fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ)) = ((dotProduct u v : ℝ) : ℂ) := by
  simp [diracInner_def, dotProduct]

/-- Time-reversed quantum Hamiltonian `H_rev = diag π * Hᵀ * diag (π⁻¹)`. -/
noncomputable def hamiltonianReversed [Fintype S] [DecidableEq S] (H : Matrix S S ℝ)
    (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal π * Hᵀ * Matrix.diagonal fun x ↦ (π x)⁻¹

/-- Definitional expansion of `Papers.arxiv_2211_02844.hamiltonianReversed`. -/
lemma hamiltonianReversed_def [Fintype S] [DecidableEq S] (H : Matrix S S ℝ) (π : S → ℝ) :
    hamiltonianReversed H π = Matrix.diagonal π * Hᵀ * Matrix.diagonal fun x ↦ (π x)⁻¹ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.hamiltonianReversed`. -/
@[simp, grind =]
lemma hamiltonianReversed_apply [Fintype S] [DecidableEq S] (H : Matrix S S ℝ) (π : S → ℝ)
    (i j : S) : hamiltonianReversed H π i j = π i * H j i * (π j)⁻¹ := by
  simp [hamiltonianReversed_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Consistency of time-reversal between Markov generators and quantum Hamiltonians:
`hamiltonianReversed W.generatorHamiltonian π = (W.reversedGenerator π).generatorHamiltonian`. -/
theorem hamiltonianReversed_generatorHamiltonian [Fintype S] [DecidableEq S]
    (W : Matrix S S ℝ) (π : S → ℝ) :
    hamiltonianReversed W.generatorHamiltonian π =
      (W.reversedGenerator π).generatorHamiltonian := by
  ext i j
  simp [hamiltonianReversed_apply, Matrix.generatorHamiltonian_apply,
    Matrix.reversedGenerator_apply]
  ring

/-- For any Hamiltonian `H` whose columns sum to zero (`Hᵀ *ᵥ 1 = 0`), `hamiltonianReversed H π`
annihilates `π` as a zero right-eigenvector whenever `π` is nowhere vanishing. -/
theorem hamiltonianReversed_mulVec_eq_zero [Fintype S] [DecidableEq S] {H : Matrix S S ℝ}
    (hcol : Hᵀ *ᵥ (fun _ ↦ 1) = 0) {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) :
    hamiltonianReversed H π *ᵥ π = 0 := by
  ext i
  have hcol_i : ∑ j : S, H j i = 0 := by
    have hi := congr_fun hcol i
    simpa [Matrix.mulVec, dotProduct] using hi
  calc (hamiltonianReversed H π *ᵥ π) i
      = ∑ j : S, (π i * H j i * (π j)⁻¹) * π j := by
          simp [Matrix.mulVec, dotProduct, hamiltonianReversed_apply]
    _ = π i * ∑ j : S, H j i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc (π i * H j i), inv_mul_cancel₀ (hπ j), mul_one]
    _ = 0 := by rw [hcol_i, mul_zero]

/-- For a Markov generator `W`, `hamiltonianReversed W.generatorHamiltonian π` annihilates any
nowhere-vanishing vector `π`. -/
theorem hamiltonianReversed_generatorHamiltonian_mulVec_eq_zero [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} (hW : W.IsMarkovGenerator) {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) :
    hamiltonianReversed W.generatorHamiltonian π *ᵥ π = 0 := by
  refine hamiltonianReversed_mulVec_eq_zero ?_ hπ
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.generatorHamiltonian_apply, hW.row_sum i]

/-- If `π` is a zero right-eigenvector of `H` (`H *ᵥ π = 0`), then
`(hamiltonianReversed H π)ᵀ *ᵥ 1 = 0` (its columns sum to zero). -/
theorem hamiltonianReversed_transpose_mulVec_one_eq_zero [Fintype S] [DecidableEq S]
    {H : Matrix S S ℝ} {π : S → ℝ} (hH : H *ᵥ π = 0) :
    (hamiltonianReversed H π)ᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  ext j
  have hHj : ∑ i : S, H j i * π i = 0 := by
    have hj := congr_fun hH j
    simpa [Matrix.mulVec, dotProduct] using hj
  calc ((hamiltonianReversed H π)ᵀ *ᵥ (fun _ ↦ 1)) j
      = ∑ i : S, (π i * H j i * (π j)⁻¹) * 1 := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hamiltonianReversed_apply]
    _ = (∑ i : S, H j i * π i) * (π j)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hHj, zero_mul]

/-- Hamiltonian form of conventional operator duality:
`IsDualOperator W Q D ↔ Dᵀ * W.generatorHamiltonian = (Q.generatorHamiltonian)ᵀ * Dᵀ`. -/
theorem isDualOperator_iff_hamiltonian [Fintype X] [Fintype Y] [CommRing R]
    (W : Matrix Y Y R) (Q : Matrix X X R) (D : Matrix Y X R) :
    ProbabilityTheory.IsDualOperator W Q D ↔
      Dᵀ * W.generatorHamiltonian = (Q.generatorHamiltonian)ᵀ * Dᵀ := by
  rw [ProbabilityTheory.isDualOperator_iff, Matrix.generatorHamiltonian_def,
    Matrix.generatorHamiltonian_def, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  constructor <;> intro h <;>
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h

/-- Under reversibility of `Q` w.r.t. nowhere-vanishing `π` and reverse duality `R W = Qᵀ R`,
`Sᵀ = Rᵀ * diag (π⁻¹)` intertwines the quantum Hamiltonians:
`W.generatorHamiltonian * (Rᵀ * diag π⁻¹) = (Rᵀ * diag π⁻¹) * Q.generatorHamiltonian`. -/
theorem hamiltonian_intertwine_of_isReversibleMeasure_of_isReverseDualOperator
    [Fintype X] [Fintype Y] [DecidableEq X]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ} {Rmat : Matrix X Y ℝ}
    (hrev : ProbabilityTheory.IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : ProbabilityTheory.IsReverseDualOperator Q W Rmat) :
    W.generatorHamiltonian * (Rmatᵀ * Matrix.diagonal fun x ↦ (π x)⁻¹) =
      (Rmatᵀ * Matrix.diagonal fun x ↦ (π x)⁻¹) * Q.generatorHamiltonian := by
  let μ : Matrix X Y ℝ := Matrix.of fun x y ↦ (π x)⁻¹ * Rmat x y
  have hRμ : ProbabilityTheory.IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y) := by
    convert hR using 2
    ext x y
    simp [μ, mul_inv_cancel_left₀ (hπ x)]
  have hInt := ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator
    hrev hπ hRμ
  have hHam := (ProbabilityTheory.intertwine_iff_generatorHamiltonian Q W μ).mp hInt
  have hμT : μᵀ = Rmatᵀ * Matrix.diagonal fun x ↦ (π x)⁻¹ := by
    ext y x
    simp [μ, Matrix.mul_diagonal, mul_comm]
  rwa [hμT] at hHam

/-- Entrywise transition-probability identity in Hamiltonian form:
`exp (t • W) η η' = exp (-t • W.generatorHamiltonian) η' η`. -/
theorem transitionProb_eq_exp_smul_generatorHamiltonian [Fintype S] [DecidableEq S]
    (W : Matrix S S ℝ) (t : ℝ) (η η' : S) :
    NormedSpace.exp (t • W) η η' =
      NormedSpace.exp (-t • W.generatorHamiltonian) η' η := by
  rw [Matrix.exp_neg_smul_generatorHamiltonian, Matrix.transpose_apply]

/-- Bra-ket transition-probability identity:
`⟨η | exp (t • W) | η'⟩ = ⟨η' | exp (-t • W.generatorHamiltonian) | η⟩ = exp (t • W) η η'`. -/
theorem dotProduct_single_exp_smul_eq [Fintype S] [DecidableEq S]
    (W : Matrix S S ℝ) (t : ℝ) (η η' : S) :
    dotProduct (Pi.single η (1 : ℝ)) (NormedSpace.exp (t • W) *ᵥ Pi.single η' (1 : ℝ)) =
      dotProduct (Pi.single η' (1 : ℝ))
        (NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ Pi.single η (1 : ℝ)) ∧
    dotProduct (Pi.single η (1 : ℝ)) (NormedSpace.exp (t • W) *ᵥ Pi.single η' (1 : ℝ)) =
      NormedSpace.exp (t • W) η η' := by
  have hL :
      dotProduct (Pi.single η (1 : ℝ)) (NormedSpace.exp (t • W) *ᵥ Pi.single η' (1 : ℝ)) =
        NormedSpace.exp (t • W) η η' := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hR :
      dotProduct (Pi.single η' (1 : ℝ))
          (NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ Pi.single η (1 : ℝ)) =
        NormedSpace.exp (-t • W.generatorHamiltonian) η' η := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hL, hR, transitionProb_eq_exp_smul_generatorHamiltonian]
  exact ⟨rfl, rfl⟩

/-- Ket evolution identity: `exp (-t • W.generatorHamiltonian) *ᵥ v = v ᵥ* exp (t • W)`. -/
theorem ket_exp_neg_smul_eq_vecMul_exp_smul [Fintype S] [DecidableEq S]
    (W : Matrix S S ℝ) (v : S → ℝ) (t : ℝ) :
    NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ v = v ᵥ* NormedSpace.exp (t • W) := by
  rw [Matrix.exp_neg_smul_generatorHamiltonian, Matrix.mulVec_transpose]

/-- Ket-vector form of reversible measure evolution:
`exp (-t • W.generatorHamiltonian) *ᵥ μ x = ∑ x', exp (t • Q) x x' • μ x'`. -/
theorem ket_exp_neg_smul_eq_sum_of_isReversibleMeasure [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ}
    {μ : Matrix X Y ℝ} (hrev : ProbabilityTheory.IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : ProbabilityTheory.IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y))
    (x : X) (t : ℝ) :
    NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ μ x =
      ∑ x' : X, NormedSpace.exp (t • Q) x x' • μ x' := by
  rw [ket_exp_neg_smul_eq_vecMul_exp_smul]
  exact ProbabilityTheory.vecMul_exp_smul_eq_of_isReversibleMeasure hrev hπ hR x t

/-- Invariant subspace theorem under reversibility and reverse duality. -/
theorem exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_isReversibleMeasure
    [Fintype X] [Fintype Y] [DecidableEq Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ} {μ : Matrix X Y ℝ}
    (hrev : ProbabilityTheory.IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : ProbabilityTheory.IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y))
    (t : ℝ) {v : Y → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range fun x : X ↦ μ x)) :
    W.generatorHamiltonian *ᵥ v ∈ Submodule.span ℝ (Set.range fun x : X ↦ μ x) ∧
      NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ v ∈
        Submodule.span ℝ (Set.range fun x : X ↦ μ x) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : X ↦ μ x)) ≤
        (Set.range fun x : X ↦ μ x).toFinset.card := by
  have hInt :=
    ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrev hπ hR
  have h := Matrix.exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine hInt t hv
  exact ⟨Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine hInt hv, h.1, h.2.1⟩

end QuantumHamiltonians

section NatWitnesses

/-- Reflecting symmetric continuous-time random walk generator on `ℕ` (jump rate `1/2` between
`n` and `n + 1`). -/
noncomputable def natWalkGen (m n : ℕ) : ℝ :=
  if m = 0 ∧ n = 0 then -(1 / 2 : ℝ)
  else if m + 1 = n ∨ n + 1 = m then 1 / 2
  else if m = n then -1 else 0

/-- Symmetry `natWalkGen m n = natWalkGen n m` of the reflecting random walk generator on `ℕ`. -/
lemma natWalkGen_symm (m n : ℕ) : natWalkGen m n = natWalkGen n m := by
  unfold natWalkGen
  simp only [and_comm, or_comm, eq_comm]

/-- Finite-range support of each row of `natWalkGen`: `natWalkGen m n = 0` for `n ≥ m + 2`. -/
lemma natWalkGen_eq_zero_of_not_mem (m : ℕ) {n : ℕ} (hn : n ∉ Finset.range (m + 2)) :
    natWalkGen m n = 0 := by
  rw [Finset.mem_range] at hn
  unfold natWalkGen
  split_ifs with h1 h2 h3
  · omega
  · rcases h2 with h2 | h2 <;> omega
  · omega
  · rfl

private lemma natWalkGen_succ_eq (m n : ℕ) :
    natWalkGen (m + 1) n = (if n = m then (1 / 2 : ℝ) else 0) +
      (if n = m + 1 then -1 else 0) + (if n = m + 2 then 1 / 2 else 0) := by
  unfold natWalkGen
  split_ifs <;> first | (norm_num; done) | omega | (exfalso; simp_all)

private lemma natWalkGen_zero_eq (n : ℕ) :
    natWalkGen 0 n = (if n = 0 then -(1 / 2 : ℝ) else 0) + (if n = 1 then 1 / 2 else 0) := by
  unfold natWalkGen
  split_ifs <;> first | (norm_num; done) | omega | (exfalso; simp_all)

/-- Positive infinite `[Countable]` witness: `natWalkGen` is a bounded Markov generator on `ℕ`
with uniformization bound `Λ = 1`. -/
theorem isBoundedMarkovGenerator_natWalkGen : IsBoundedMarkovGenerator natWalkGen 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    unfold natWalkGen
    by_cases h1 : m = 0 ∧ n = 0
    · exact absurd (h1.1.trans h1.2.symm) hmn
    · by_cases h2 : m + 1 = n ∨ n + 1 = m
      · simp [h1, h2]
      · simp [h1, h2, hmn]
  · intro m
    refine summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun n hn ↦ ?_
    rw [natWalkGen_eq_zero_of_not_mem m hn, abs_zero]
  · intro m
    rcases m with _ | m
    · simp_rw [natWalkGen_zero_eq]
      rw [(summable_single_right' 0 _).tsum_add (summable_single_right' 1 _),
        tsum_single_right', tsum_single_right']
      norm_num
    · simp_rw [natWalkGen_succ_eq]
      have h12 : Summable fun n ↦ (if n = m then (1 / 2 : ℝ) else 0) +
          (if n = m + 1 then -1 else 0) :=
        (summable_single_right' m _).add (summable_single_right' (m + 1) _)
      rw [h12.tsum_add (summable_single_right' (m + 2) _),
        (summable_single_right' m _).tsum_add (summable_single_right' (m + 1) _),
        tsum_single_right', tsum_single_right', tsum_single_right']
      norm_num
  · intro m
    unfold natWalkGen
    split_ifs <;> norm_num

/-- The constant counting measure `π _ = 1` is reversible for `natWalkGen` on `ℕ`. -/
theorem isCountableReversibleMeasure_natWalkGen :
    IsCountableReversibleMeasure natWalkGen (fun _ ↦ 1) := by
  intro m n
  rw [one_mul, one_mul, natWalkGen_symm]

/-- One-step uniformization distribution family `μ m n = countableUnifStep natWalkGen 1 m n` on
`ℕ`. -/
noncomputable def natWalkStep (m n : ℕ) : ℝ := countableUnifStep natWalkGen 1 m n

/-- Each row `natWalkStep m` is a countable probability distribution on `ℕ`. -/
lemma isCountableProbDist_natWalkStep (m : ℕ) : IsCountableProbDist (natWalkStep m) :=
  ⟨countableUnifStep_nonneg isBoundedMarkovGenerator_natWalkGen m,
    countableUnifStep_summable isBoundedMarkovGenerator_natWalkGen m,
    countableUnifStep_tsum_eq_one isBoundedMarkovGenerator_natWalkGen m⟩

/-- `natWalkGen` is reverse dual to itself on `ℕ` w.r.t. `(m, n) ↦ 1 * natWalkStep m n`. -/
theorem isCountableReverseDual_natWalkGen :
    IsCountableReverseDual natWalkGen natWalkGen (fun m n ↦ (1 : ℝ) * natWalkStep m n) := by
  have h1 (m n' n : ℕ) :
      ((1 : ℝ) * natWalkStep m n) * natWalkGen n n' =
        (if m = n then natWalkGen m n' else 0) + natWalkGen m n * natWalkGen n n' := by
    simp only [one_mul, natWalkStep, countableUnifStep_apply, inv_one]
    split_ifs with h <;> [subst h; skip] <;> ring
  have h2 (m n' m' : ℕ) :
      natWalkGen m' m * ((1 : ℝ) * natWalkStep m' n') =
        (if m' = n' then natWalkGen m n' else 0) + natWalkGen m m' * natWalkGen m' n' := by
    simp only [one_mul, natWalkStep, countableUnifStep_apply, inv_one]
    rw [natWalkGen_symm m' m]
    split_ifs with h <;> [subst h; skip] <;> ring
  have hs_prod (m n' : ℕ) : Summable fun n ↦ natWalkGen m n * natWalkGen n n' :=
    summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun n hn ↦ by
      rw [natWalkGen_eq_zero_of_not_mem m hn, zero_mul]
  refine ⟨fun m n' ↦ ?_, fun m n' ↦ ?_, fun m n' ↦ ?_⟩
  · simp_rw [h1 m n']
    exact (summable_single_left' m (natWalkGen m n')).add (hs_prod m n')
  · simp_rw [h2 m n']
    exact (summable_single_right' n' (natWalkGen m n')).add (hs_prod m n')
  · simp_rw [h1 m n', h2 m n']
    rw [(summable_single_left' m (natWalkGen m n')).tsum_add (hs_prod m n'), tsum_single_left',
      (summable_single_right' n' (natWalkGen m n')).tsum_add (hs_prod m n'), tsum_single_right']

/-- Positive infinite `[Countable]` witness on `ℕ`: uniformized measure evolution under reverse
duality for `natWalkStep` under `natWalkGen`. -/
theorem theo_measure1_natWalkGen {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∀ n', countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m) n' =
      ∑' m', countableUnifSemigroup natWalkGen 1 t m' m * natWalkStep m' n') ∧
    (∀ n', Summable fun m' ↦ countableUnifSemigroup natWalkGen 1 t m' m * natWalkStep m' n') ∧
    IsCountableProbDist
      (countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m)) :=
  theo_measure1_countable_unif isBoundedMarkovGenerator_natWalkGen
    isBoundedMarkovGenerator_natWalkGen isCountableProbDist_natWalkStep
    (by simpa only [one_mul] using isCountableReverseDual_natWalkGen) ht m

/-- Positive infinite `[Countable]` witness on `ℕ`: continuous-time measure evolution for
`natWalkStep` under `natWalkGen`. -/
theorem theo_measure2_natWalkGen {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∀ n', countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m) n' =
      ∑' m', countableUnifSemigroup natWalkGen 1 t m m' * natWalkStep m' n') ∧
    (∀ n', Summable fun m' ↦ countableUnifSemigroup natWalkGen 1 t m m' * natWalkStep m' n') ∧
    IsCountableProbDist
      (countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m)) :=
  theo_measure2_countable_unif isBoundedMarkovGenerator_natWalkGen
    isBoundedMarkovGenerator_natWalkGen isCountableReversibleMeasure_natWalkGen
    (fun _ ↦ one_ne_zero) isCountableProbDist_natWalkStep
    isCountableReverseDual_natWalkGen ht m

private lemma natWalkStep_symm (m n : ℕ) : natWalkStep m n = natWalkStep n m := by
  simp only [natWalkStep, countableUnifStep_apply]
  rw [natWalkGen_symm m n]
  by_cases h : m = n
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- Positive infinite `[Countable]` witness on `ℕ`: `natWalkGen` is conventionally self-dual
with respect to `natWalkStep` via time-reversal correspondence and generator symmetry. -/
theorem isCountableDual_natWalkGen : IsCountableDual natWalkGen natWalkGen natWalkStep := by
  have hrev := (isCountableReverseDual_iff_isCountableDual_reversed (Q := natWalkGen)
    (W := natWalkGen) (R := natWalkStep) (π_Q := fun _ ↦ (1 : ℝ)) (π_W := fun _ ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)).mp
    (by simpa only [one_mul] using isCountableReverseDual_natWalkGen)
  have hgen : (fun y y' ↦ (1 : ℝ)⁻¹ * natWalkGen y' y * 1) = natWalkGen := by
    ext y y'
    rw [inv_one, one_mul, mul_one, natWalkGen_symm]
  have hstep : (fun y x ↦ (1 : ℝ)⁻¹ * natWalkStep x y * (1 : ℝ)⁻¹) = natWalkStep := by
    ext y x
    rw [inv_one, one_mul, mul_one, natWalkStep_symm]
  rwa [hgen, hstep] at hrev

private lemma isCountableReverseDual_semigroup_natWalkGen {t : ℝ} (ht : 0 ≤ t) :
    IsCountableReverseDual (countableUnifSemigroup natWalkGen 1 t)
      (countableUnifSemigroup natWalkGen 1 t) natWalkStep := by
  have hfam :=
    (isCountableTransitionSemigroup_countableUnifSemigroup
      isBoundedMarkovGenerator_natWalkGen).toFamily
  refine ⟨fun m n' ↦ ?_, fun m n' ↦ (theo_measure1_natWalkGen ht m).2.1 n',
    fun m n' ↦ ?_⟩
  · exact summable_mul_of_le_one_right' (isCountableProbDist_natWalkStep m).1
      (isCountableProbDist_natWalkStep m).2.1 (hfam.nonneg ht · n') (hfam.le_one ht · n')
  · simpa only [countableEvolveMeasure_apply] using (theo_measure1_natWalkGen ht m).1 n'

/-- Positive infinite `[Countable]` witness on `ℕ`: semigroup measure evolution under reverse
duality for `countableUnifSemigroup natWalkGen 1` and `natWalkStep`. -/
theorem theo_measure1_semigroup_natWalkGen {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∀ n', countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m) n' =
      ∑' m', countableUnifSemigroup natWalkGen 1 t m' m * natWalkStep m' n') ∧
    (∀ n', Summable fun m' ↦ countableUnifSemigroup natWalkGen 1 t m' m * natWalkStep m' n') ∧
    (∀ m' n', 0 ≤ countableUnifSemigroup natWalkGen 1 t m' m * natWalkStep m' n') ∧
    IsCountableProbDist
      (countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m)) := by
  have hfam :=
    (isCountableTransitionSemigroup_countableUnifSemigroup
      isBoundedMarkovGenerator_natWalkGen).toFamily
  exact theo_measure1_countable_semigroup hfam hfam isCountableProbDist_natWalkStep ht
    (isCountableReverseDual_semigroup_natWalkGen ht) m

/-- Positive infinite `[Countable]` witness on `ℕ`: reversible semigroup measure evolution for
`countableUnifSemigroup natWalkGen 1`, constant measure `fun _ ↦ 1`, and `natWalkStep`. -/
theorem theo_measure2_semigroup_natWalkGen {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∀ n', countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m) n' =
      ∑' m', countableUnifSemigroup natWalkGen 1 t m m' * natWalkStep m' n') ∧
    (∀ n', Summable fun m' ↦ countableUnifSemigroup natWalkGen 1 t m m' * natWalkStep m' n') ∧
    IsCountableProbDist
      (countableEvolveMeasure (countableUnifSemigroup natWalkGen 1) t (natWalkStep m)) := by
  have hfam :=
    (isCountableTransitionSemigroup_countableUnifSemigroup
      isBoundedMarkovGenerator_natWalkGen).toFamily
  have hrev := isCountableReversibleMeasure_countableUnifSemigroup
    isBoundedMarkovGenerator_natWalkGen isCountableReversibleMeasure_natWalkGen t
  have hdual : IsCountableReverseDual (countableUnifSemigroup natWalkGen 1 t)
      (countableUnifSemigroup natWalkGen 1 t) (fun a b ↦ (1 : ℝ) * natWalkStep a b) := by
    simpa only [one_mul] using isCountableReverseDual_semigroup_natWalkGen ht
  exact theo_measure2_countable_semigroup hfam hfam ht hrev (fun _ ↦ one_ne_zero)
    isCountableProbDist_natWalkStep hdual m

/-- Negative infinite `[Countable]` witness on `ℕ`: `natWalkGen` and the zero generator are NOT
reverse dual with respect to the identity kernel `δ_{m, n}`. -/
theorem not_isCountableReverseDual_natWalkGen_zero :
    ¬ IsCountableReverseDual natWalkGen (fun _ _ ↦ 0) (fun m n ↦ if m = n then (1 : ℝ) else 0) := by
  intro h
  have h00 := h.2.2 0 0
  simp only [mul_zero, tsum_zero] at h00
  have hs (m' : ℕ) : natWalkGen m' 0 * (if m' = 0 then (1 : ℝ) else 0) =
      if m' = 0 then natWalkGen 0 0 else 0 := by
    split_ifs with hm <;> [subst hm; skip] <;> simp
  simp_rw [hs, tsum_single_right'] at h00
  have hval : natWalkGen 0 0 = -(1 / 2 : ℝ) := by simp [natWalkGen]
  linarith

end NatWitnesses

end Papers.arxiv_2211_02844
