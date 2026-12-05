module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05528.DoublyAndTriplyExtended
public import Papers.arxiv_2212_05528.NegativeResult

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# One-Weight Doubly and Triply Extended MSRD Codes (Section 7)

This module formalizes Section 7 ("One-weight codes", `main.tex:484-535`) of Umberto
Martínez-Peñas, *Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`), proved under
standard Lean axioms:

1. **Proposition 4 (`\label{prop one-weight characterization}`, `main.tex:488-507`)**:
   - `forall_exists_mul_pow_sub_one_iff_iUnion_eq_univ`: equivalence between the multiplicative
     covering condition $L^* = \bigcup_{i=1}^{q-1} \{ a_i x^{q - 1} \mid x \in \bigcup_u
     \mathcal{H}_u \setminus \{0\} \}$ and the subspace union condition
     $\bigcup_{u=1}^\mu \mathcal{H}_u = L$.
   - `linearIndependent_row_doublyExtendedMooreMatrix_two`, `finrank_doublyExtendedMooreCode_two`,
     `doublyExtendedMooreCode_two_ne_bot`, `isBlockExtendedMSRD_doublyExtendedMooreCode_two`,
     and `minWeight_doublyExtendedMooreCode_two`: unconditional rank-$2$, MSRD property, and
     minimum distance $n + 1$ for $2$-dimensional doubly extended Moore codes across all
     $1 \le \mu$ and $1 \le r$ (including the degenerate case $(q - 1) \mu r = 1$).
   - `isOneWeightCode_doublyExtendedMooreCode_two_iff`: $\mathcal{C}^e_2(\mathbf{a},
     \boldsymbol\beta)$ is a one-weight code for the extended sum-rank metric if and only if
     $\bigcup_{u=1}^\mu \mathcal{H}_u = L$.
   - `isOneWeightCode_doublyExtendedMooreCode_two_fieldReduction_iff` (`main.tex:509-511`):
     in the field-reduction setting over $K \subseteq M \subseteq L$, the code is a one-weight
     code if and only if $\mu = (q^m - 1) / (q^r - 1)$.
   - `isOneWeightCode_doublyExtendedMooreCode_two_lrs` (`main.tex:486, 511`): $2$-dimensional
     doubly extended linearized Reed–Solomon codes ($\mu = 1$, $r = [L : K]$) are one-weight codes.
2. **Proposition 5 (`main.tex:515-534`)**:
   - `exists_no_root_depressed_cubic_of_card_two`: over any finite extension $L$ of a
     $2$-element field $K$, there exists $\lambda \in L^*$ such that $x^3 + x + \lambda$ has
     no root in $L$.
   - `triplyExtendedMooreCode_isBlockExtendedMSRD_and_not_oneWeight`: for $|K| = 2$, odd
     $[L : K]$, and positive $\mu, r$, the triply extended code with $\mathbf{a} = (1)$ is MSRD
     for the extended sum-rank metric but is never a one-weight code.
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

/-! ### Part 1: Proposition 4 (`\label{prop one-weight characterization}`, `main.tex:488-507`) -/

section PropositionFour

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

/-- Algebraic union criterion (`main.tex:502-506`): for $a_1, \ldots, a_{q-1} \in L^*$ with
pairwise distinct relative norms and $1 \le \mu$, every nonzero $y \in L^*$ has the form
$y = a_i x^{q - 1}$ for some $i \in [q - 1]$, $u \in [\mu]$, and $x \in \mathcal{H}_u \setminus
\{0\}$ if and only if $\bigcup_{u=1}^\mu \mathcal{H}_u = L$. -/
theorem forall_exists_mul_pow_sub_one_iff_iUnion_eq_univ [Finite L] {μ r : ℕ} (hμ : 1 ≤ μ)
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} :
    (∀ y : L, y ≠ 0 → ∃ (i : Fin (Fintype.card K - 1)) (u : Fin μ) (x : L),
        x ∈ blockSubspace K L β u ∧ x ≠ 0 ∧ y = a i * x ^ (Fintype.card K - 1)) ↔
      ∀ x : L, ∃ u : Fin μ, x ∈ blockSubspace K L β u := by
  constructor
  · intro hcov x
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨⟨0, by omega⟩, Submodule.zero_mem _⟩
    · have hq_gt : 1 < Fintype.card K := Fintype.one_lt_card
      let i₀ : Fin (Fintype.card K - 1) := ⟨0, by omega⟩
      have hy_ne : a i₀ * x ^ (Fintype.card K - 1) ≠ 0 :=
        mul_ne_zero (ha_ne i₀) (pow_ne_zero _ hx0)
      obtain ⟨i, u, z, hz_u, hz0, heq⟩ := hcov (a i₀ * x ^ (Fintype.card K - 1)) hy_ne
      have hnorm_eq : fieldNorm K L (a i₀) = fieldNorm K L (a i) := by
        have h := congrArg (fieldNorm K L) heq
        rw [fieldNorm_mul, fieldNorm_mul, fieldNorm_pow_card_sub_one K L hx0,
          fieldNorm_pow_card_sub_one K L hz0, mul_one, mul_one] at h
        exact h
      have hi : i = i₀ := ha_norm hnorm_eq.symm
      subst hi
      have hpow_eq : x ^ (Fintype.card K - 1) = z ^ (Fintype.card K - 1) :=
        mul_left_cancel₀ (ha_ne i₀) heq
      have hdiv_pow : (x / z) ^ (Fintype.card K - 1) = 1 := by
        rw [div_pow, hpow_eq, div_self (pow_ne_zero _ hz0)]
      have hfix : (x / z) ^ Fintype.card K = x / z := by
        rw [show Fintype.card K = (Fintype.card K - 1) + 1 from
          (Nat.sub_add_cancel Fintype.card_pos).symm, pow_succ, hdiv_pow, one_mul]
      rcases (pow_card_eq_self_iff_mem_range_algebraMap K L (x / z)).mp hfix with ⟨c, hc⟩
      refine ⟨u, ?_⟩
      have hx_eq : x = c • z := by
        rw [Algebra.smul_def, hc, div_mul_cancel₀ x hz0]
      rw [hx_eq]
      exact Submodule.smul_mem _ c hz_u
  · intro hcov y hy
    obtain ⟨i, hi⟩ := fieldNorm_surjective_of_card_sub_one K L ha_ne ha_norm y hy
    obtain ⟨x, hx0, hxeq⟩ := exists_pow_sub_one_eq_of_fieldNorm_eq K L (ha_ne i) hy hi
    obtain ⟨u, hx_u⟩ := hcov x
    exact ⟨i, u, x, hx_u, hx0, hxeq.symm⟩

omit [Field K] [Algebra K L] in
/-- Left projection of `f ᵥ* doublyExtendedMooreMatrix K L 2 a β` is
`f ᵥ* extendedMooreMatrix K L 2 a β`. -/
private lemma vecMul_doublyExtendedMooreMatrix_two_inl {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (f : Fin 2 → L) :
    (f ᵥ* doublyExtendedMooreMatrix K L 2 a β) ∘ Sum.inl =
      f ᵥ* extendedMooreMatrix K L 2 a β := by
  ext p
  simp [Matrix.vecMul, dotProduct]

omit [Field K] [Algebra K L] in
/-- Right projection of `f ᵥ* doublyExtendedMooreMatrix K L 2 a β` is the message vector `f`. -/
private lemma vecMul_doublyExtendedMooreMatrix_two_inr {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (f : Fin 2 → L) :
    (f ᵥ* doublyExtendedMooreMatrix K L 2 a β) ∘ Sum.inr = f := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

omit [Field K] [Algebra K L] in
/-- Unconditional row linear independence of `doublyExtendedMooreMatrix K L 2 a β` (from the
$I_2$ extension block). -/
theorem linearIndependent_row_doublyExtendedMooreMatrix_two {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) :
    LinearIndependent L (doublyExtendedMooreMatrix K L 2 a β).row := by
  rw [Fintype.linearIndependent_iff]
  intro f hf s
  have h := congrFun hf (Sum.inr s)
  fin_cases s <;>
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Fin.sum_univ_two]
      using h

omit [Field K] [Algebra K L] in
/-- `doublyExtendedMooreCode K L 2 a β` unconditionally has $L$-dimension $2$. -/
theorem finrank_doublyExtendedMooreCode_two {ℓ μ r : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Module.finrank L (doublyExtendedMooreCode K L 2 a β) = 2 := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (doublyExtendedMooreMatrix K L 2 a β))
    (linearIndependent_row_doublyExtendedMooreMatrix_two K L a β)
  rw [doublyExtendedMooreCode_def, ← hcard, Fintype.card_fin]

omit [Field K] [Algebra K L] in
/-- `doublyExtendedMooreCode K L 2 a β` is unconditionally nonzero. -/
theorem doublyExtendedMooreCode_two_ne_bot {ℓ μ r : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    doublyExtendedMooreCode K L 2 a β ≠ ⊥ := by
  intro hbot
  have hdim := finrank_doublyExtendedMooreCode_two K L a β
  rw [hbot, finrank_bot] at hdim
  omega

/-- Row $0$ of $M_2(\mathbf{a}, \boldsymbol\beta)$ has block sum-rank weight $\ell \mu r$ whenever
every block subspace has dimension $r$. -/
private lemma blockSumRankWeight_row0_extendedMooreMatrix_two [FiniteDimensional K L] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) {β : Fin μ × Fin r → L}
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) :
    blockSumRankWeight K L ℓ μ r ((extendedMooreMatrix K L 2 a β).row 0) = ℓ * μ * r := by
  have hrow : (extendedMooreMatrix K L 2 a β).row 0 =
      (![1, 0] : Fin 2 → L) ᵥ* extendedMooreMatrix K L 2 a β := by
    ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hrow, blockSumRankWeight_vecMul_extendedMooreMatrix]
  have hker : ∀ i : Fin ℓ,
      LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, 0])) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    simp only [polyOfVec_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, LinearMap.add_apply, evalTwistedQPoly_monomial, qGeomSum_zero,
      pow_zero, pow_one, one_mul, mul_one, zero_mul, add_zero] at hx
    exact hx
  have hsum :
      ∑ i : Fin ℓ, ∑ u : Fin μ,
          (Module.finrank K (blockSubspace K L β u) -
            Module.finrank K
              ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, 0])) ⊓
                blockSubspace K L β u : Submodule K L))) =
        ∑ _i : Fin ℓ, ∑ _u : Fin μ, r :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [hker i, bot_inf_eq, finrank_bot, Nat.sub_zero, hdim u]
  rw [hsum]; simp [mul_assoc]

/-- Row $1$ of $M_2(\mathbf{a}, \boldsymbol\beta)$ has block sum-rank weight $\ell \mu r$ whenever
every $a_i \neq 0$ and every block subspace has dimension $r$. -/
private lemma blockSumRankWeight_row1_extendedMooreMatrix_two [FiniteDimensional K L] {ℓ μ r : ℕ}
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0) {β : Fin μ × Fin r → L}
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) :
    blockSumRankWeight K L ℓ μ r ((extendedMooreMatrix K L 2 a β).row 1) = ℓ * μ * r := by
  have hrow : (extendedMooreMatrix K L 2 a β).row 1 =
      (![0, 1] : Fin 2 → L) ᵥ* extendedMooreMatrix K L 2 a β := by
    ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hrow, blockSumRankWeight_vecMul_extendedMooreMatrix]
  have hker : ∀ i : Fin ℓ,
      LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![0, 1])) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    simp only [polyOfVec_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, LinearMap.add_apply, evalTwistedQPoly_monomial, qGeomSum_one,
      pow_one, zero_mul, zero_add, one_mul, mul_eq_zero, ha_ne i, false_or,
      pow_eq_zero_iff Fintype.card_ne_zero] at hx
    exact hx
  have hsum :
      ∑ i : Fin ℓ, ∑ u : Fin μ,
          (Module.finrank K (blockSubspace K L β u) -
            Module.finrank K
              ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![0, 1])) ⊓
                blockSubspace K L β u : Submodule K L))) =
        ∑ _i : Fin ℓ, ∑ _u : Fin μ, r :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [hker i, bot_inf_eq, finrank_bot, Nat.sub_zero, hdim u]
  rw [hsum]; simp [mul_assoc]

/-- The $2$-dimensional doubly extended Moore code $\mathcal{C}^e_2(\mathbf{a}, \boldsymbol\beta)$
is MSRD for the extended sum-rank metric for all $1 \le \mu$ and $1 \le r$ (including the
degenerate case $(q - 1) \mu r = 1$). -/
theorem isBlockExtendedMSRD_doublyExtendedMooreCode_two [Finite L] [DecidableEq L] {μ r : ℕ}
    (hμ : 1 ≤ μ) (hr : 1 ≤ r) {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β) :
    IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 2
      (doublyExtendedMooreCode K L 2 a β) := by
  have hℓ : 1 ≤ Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  by_cases h2 : 2 ≤ (Fintype.card K - 1) * μ * r
  · exact (isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions K L
      hℓ hμ hr le_rfl h2 ha_ne ha_norm).mpr hcond
  · have hn1 : (Fintype.card K - 1) * μ * r = 1 := by
      have hpos : 1 ≤ (Fintype.card K - 1) * μ * r := Nat.mul_pos (Nat.mul_pos hℓ hμ) hr
      omega
    let C := doublyExtendedMooreCode K L 2 a β
    let G := doublyExtendedMooreMatrix K L 2 a β
    let M := extendedMooreMatrix K L 2 a β
    let wt := extWeight (t := 2) (blockSumRankWeight K L (Fintype.card K - 1) μ r)
    have hne : C ≠ ⊥ := doublyExtendedMooreCode_two_ne_bot K L a β
    have hdim : Module.finrank L C = 2 := finrank_doublyExtendedMooreCode_two K L a β
    have hcard : Fintype.card (((Fin (Fintype.card K - 1) × Fin μ) × Fin r) ⊕ Fin 2) =
        (Fintype.card K - 1) * μ * r + 2 := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hsb := (satisfiesSingletonBound_extWeight (t := 2)
      (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r)
      (satisfiesSingletonBound_blockSumRankWeight K L (Fintype.card K - 1) μ r)).minWeight_le hne
    rw [hdim, hcard] at hsb
    have hmin_ge : 2 ≤ minWeight wt C := by
      rw [le_minWeight_iff hne]
      intro c hc hc0
      rw [show C = G.generatedBy from doublyExtendedMooreCode_def K L 2 a β,
        Matrix.mem_generatedBy_iff] at hc
      rcases hc with ⟨f, rfl⟩
      have hf : f ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
      rw [show wt (f ᵥ* G) = blockSumRankWeight K L (Fintype.card K - 1) μ r
          ((f ᵥ* G) ∘ Sum.inl) + hammingNorm ((f ᵥ* G) ∘ Sum.inr) from extWeight_apply _ _,
        vecMul_doublyExtendedMooreMatrix_two_inl, vecMul_doublyExtendedMooreMatrix_two_inr]
      have hham : hammingNorm f = (if f 0 ≠ 0 then 1 else 0) + (if f 1 ≠ 0 then 1 else 0) := by
        simp [hammingNorm, Finset.card_filter, Fin.sum_univ_two]
      by_cases hf0 : f 0 = 0
      · have hf1 : f 1 ≠ 0 := fun h1 ↦ hf (by ext s; fin_cases s <;> assumption)
        have hleft : f ᵥ* M = f 1 • M.row 1 := by
          ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hf0]
        rw [hleft,
          (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hf1,
          blockSumRankWeight_row1_extendedMooreMatrix_two K L ha_ne hcond.finrank_eq, hham]
        simp [hf0, hf1, hn1]
      · by_cases hf1 : f 1 = 0
        · have hleft : f ᵥ* M = f 0 • M.row 0 := by
            ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hf1]
          rw [hleft,
            (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hf0,
            blockSumRankWeight_row0_extendedMooreMatrix_two K L a hcond.finrank_eq, hham]
          simp [hf0, hf1, hn1]
        · rw [hham]
          simp [hf0, hf1]
    rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff, hdim, hcard]
    refine ⟨hne, ?_⟩
    dsimp only [wt, C] at hmin_ge hsb ⊢
    omega

/-- The minimum distance of the $2$-dimensional doubly extended Moore code
$\mathcal{C}^e_2(\mathbf{a}, \boldsymbol\beta)$ is $(q - 1) \mu r + 1$. -/
theorem minWeight_doublyExtendedMooreCode_two [Finite L] [DecidableEq L] {μ r : ℕ}
    (hμ : 1 ≤ μ) (hr : 1 ≤ r) {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β) :
    minWeight (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r))
        (doublyExtendedMooreCode K L 2 a β) =
      (Fintype.card K - 1) * μ * r + 1 := by
  have hmsrd := isBlockExtendedMSRD_doublyExtendedMooreCode_two K L hμ hr ha_ne ha_norm hcond
  rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff,
    finrank_doublyExtendedMooreCode_two] at hmsrd
  have hcard : Fintype.card (((Fin (Fintype.card K - 1) × Fin μ) × Fin r) ⊕ Fin 2) =
      (Fintype.card K - 1) * μ * r + 2 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hmsrd
  omega

/-- **Proposition 4** (`\label{prop one-weight characterization}`, `main.tex:488-507`): under
distinct relative norms for $a_1, \ldots, a_{q-1} \in L^*$ and Conditions 1–2 of Theorem 2 for
$k = 2$, the $2$-dimensional doubly extended MSRD code $\mathcal{C}^e_2(\mathbf{a},
\boldsymbol\beta)$ is a one-weight code for the extended sum-rank metric if and only if
$\bigcup_{u=1}^\mu \mathcal{H}_u = L$. -/
theorem isOneWeightCode_doublyExtendedMooreCode_two_iff [Finite L] [DecidableEq L] {μ r : ℕ}
    (hμ : 1 ≤ μ) (hr : 1 ≤ r) {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β) :
    IsOneWeightCode (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r))
        (doublyExtendedMooreCode K L 2 a β) ↔
      ∀ x : L, ∃ u : Fin μ, x ∈ blockSubspace K L β u := by
  let n := (Fintype.card K - 1) * μ * r
  let C := doublyExtendedMooreCode K L 2 a β
  let G := doublyExtendedMooreMatrix K L 2 a β
  let M := extendedMooreMatrix K L 2 a β
  let wt := extWeight (t := 2) (blockSumRankWeight K L (Fintype.card K - 1) μ r)
  have hne : C ≠ ⊥ := doublyExtendedMooreCode_two_ne_bot K L a β
  have hmin : minWeight wt C = n + 1 :=
    minWeight_doublyExtendedMooreCode_two K L hμ hr ha_ne ha_norm hcond
  have hvec_ne : ∀ f : Fin 2 → L, f ≠ 0 → f ᵥ* G ≠ 0 := fun f hf h0 ↦
    hf (by
      have hr' : (f ᵥ* G) ∘ Sum.inr = 0 := congrArg (fun v ↦ v ∘ Sum.inr) h0
      dsimp only [G] at hr'
      rwa [vecMul_doublyExtendedMooreMatrix_two_inr] at hr')
  have hcomb_wt : ∀ τ : L, τ ≠ 0 →
      wt ((![1, τ] : Fin 2 → L) ᵥ* G) =
        blockSumRankWeight K L (Fintype.card K - 1) μ r (M.row 0 + τ • M.row 1) + 2 := fun τ hτ ↦ by
    have hrow : (![1, τ] : Fin 2 → L) ᵥ* M = M.row 0 + τ • M.row 1 := by
      ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [show wt ((![1, τ] : Fin 2 → L) ᵥ* G) =
        blockSumRankWeight K L (Fintype.card K - 1) μ r (((![1, τ] : Fin 2 → L) ᵥ* G) ∘ Sum.inl) +
        hammingNorm (((![1, τ] : Fin 2 → L) ᵥ* G) ∘ Sum.inr) from extWeight_apply _ _,
      vecMul_doublyExtendedMooreMatrix_two_inl, vecMul_doublyExtendedMooreMatrix_two_inr, hrow]
    have hham : hammingNorm (![1, τ] : Fin 2 → L) = 2 := by
      simp [hammingNorm, Finset.card_filter, Fin.sum_univ_two, hτ]
    rw [hham]
  have hcomb_eq_iff : ∀ τ : L, τ ≠ 0 →
      (wt ((![1, τ] : Fin 2 → L) ᵥ* G) = n + 1 ↔
        blockSumRankWeight K L (Fintype.card K - 1) μ r (M.row 0 + τ • M.row 1) < n) := by
    intro τ hτ
    have hf : (![1, τ] : Fin 2 → L) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hmem : (![1, τ] : Fin 2 → L) ᵥ* G ∈ C := by
      rw [show C = G.generatedBy from doublyExtendedMooreCode_def K L 2 a β,
        Matrix.mem_generatedBy_iff]
      exact ⟨![1, τ], rfl⟩
    have hge : n + 1 ≤ wt ((![1, τ] : Fin 2 → L) ᵥ* G) := by
      rw [← hmin]; exact minWeight_le hmem (hvec_ne ![1, τ] hf)
    have hle : blockSumRankWeight K L (Fintype.card K - 1) μ r (M.row 0 + τ • M.row 1) ≤ n :=
      blockSumRankWeight_row0_add_smul_row1_le K L a β hcond.finrank_eq τ
    rw [hcomb_wt τ hτ] at hge ⊢
    omega
  rw [← forall_exists_mul_pow_sub_one_iff_iUnion_eq_univ K L hμ ha_ne ha_norm,
    show IsOneWeightCode (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r))
      (doublyExtendedMooreCode K L 2 a β) ↔ IsOneWeightCode wt C from Iff.rfl,
    isOneWeightCode_iff, and_iff_right hne, hmin]
  constructor
  · intro hall y hy
    let τ : L := -(y⁻¹)
    have hτ : τ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy)
    have hf : (![1, τ] : Fin 2 → L) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hmem : (![1, τ] : Fin 2 → L) ᵥ* G ∈ C := by
      rw [show C = G.generatedBy from doublyExtendedMooreCode_def K L 2 a β,
        Matrix.mem_generatedBy_iff]
      exact ⟨![1, τ], rfl⟩
    have hlt := (hcomb_eq_iff τ hτ).mp (hall _ hmem (hvec_ne ![1, τ] hf))
    have hex := (blockSumRankWeight_row0_add_smul_row1_lt_iff K L hcond.finrank_eq hτ).mp hlt
    have hy_eq : -(τ⁻¹) = y := by simp [τ]
    simpa [hy_eq] using hex
  · intro hex c hc hc0
    rw [show C = G.generatedBy from doublyExtendedMooreCode_def K L 2 a β,
      Matrix.mem_generatedBy_iff] at hc
    rcases hc with ⟨f, rfl⟩
    have hf : f ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
    have hwtFn : IsWeightFn wt := isWeightFn_extWeight (t := 2)
      (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r)
    by_cases hf0 : f 0 = 0
    · have hf1 : f 1 ≠ 0 := fun h1 ↦ hf (by ext s; fin_cases s <;> assumption)
      have hleft : f ᵥ* M = f 1 • M.row 1 := by
        ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hf0]
      rw [show wt (f ᵥ* G) = blockSumRankWeight K L (Fintype.card K - 1) μ r
          ((f ᵥ* G) ∘ Sum.inl) + hammingNorm ((f ᵥ* G) ∘ Sum.inr) from extWeight_apply _ _,
        vecMul_doublyExtendedMooreMatrix_two_inl, vecMul_doublyExtendedMooreMatrix_two_inr, hleft,
        (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hf1,
        blockSumRankWeight_row1_extendedMooreMatrix_two K L ha_ne hcond.finrank_eq]
      have hham : hammingNorm f = 1 := by
        simp [hammingNorm, Finset.card_filter, Fin.sum_univ_two, hf0, hf1]
      rw [hham]
    · by_cases hf1 : f 1 = 0
      · have hleft : f ᵥ* M = f 0 • M.row 0 := by
          ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hf1]
        rw [show wt (f ᵥ* G) = blockSumRankWeight K L (Fintype.card K - 1) μ r
            ((f ᵥ* G) ∘ Sum.inl) + hammingNorm ((f ᵥ* G) ∘ Sum.inr) from extWeight_apply _ _,
          vecMul_doublyExtendedMooreMatrix_two_inl, vecMul_doublyExtendedMooreMatrix_two_inr, hleft,
          (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hf0,
          blockSumRankWeight_row0_extendedMooreMatrix_two K L a hcond.finrank_eq]
        have hham : hammingNorm f = 1 := by
          simp [hammingNorm, Finset.card_filter, Fin.sum_univ_two, hf0, hf1]
        rw [hham]
      · let τ : L := (f 0)⁻¹ * f 1
        have hτ : τ ≠ 0 := mul_ne_zero (inv_ne_zero hf0) hf1
        have hscale : wt (f ᵥ* G) = wt ((![1, τ] : Fin 2 → L) ᵥ* G) := by
          have hsmul : (f 0)⁻¹ • (f ᵥ* G) = (![1, τ] : Fin 2 → L) ᵥ* G := by
            rw [← Matrix.smul_vecMul]
            congr 1; ext s; fin_cases s
            · simp [inv_mul_cancel₀ hf0]
            · simp [τ]
          rw [← hwtFn.smul_of_ne_zero (f 0)⁻¹ _ (inv_ne_zero hf0), hsmul]
        rw [hscale, hcomb_eq_iff τ hτ,
          blockSumRankWeight_row0_add_smul_row1_lt_iff K L hcond.finrank_eq hτ]
        exact hex (-(τ⁻¹)) (neg_ne_zero.mpr (inv_ne_zero hτ))

/-- Linearized Reed–Solomon specialization of Proposition 4 (`main.tex:486, 511`): for $\mu = 1$
and a $K$-basis $\beta_1, \ldots, \beta_m$ of $L$ ($m = [L : K]$), the $2$-dimensional doubly
extended linearized Reed–Solomon code $\mathcal{C}^e_2(\mathbf{a}, \boldsymbol\beta)$ is a
one-weight code for the extended sum-rank metric. -/
theorem isOneWeightCode_doublyExtendedMooreCode_two_lrs [Finite L] [DecidableEq L]
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin 1 × Fin (Module.finrank K L) → L}
    (hβ : LinearIndependent K fun v : Fin (Module.finrank K L) ↦ β (0, v)) :
    IsOneWeightCode
      (extWeight (blockSumRankWeight K L (Fintype.card K - 1) 1 (Module.finrank K L)))
      (doublyExtendedMooreCode K L 2 a β) := by
  have hspan_top : blockSubspace K L β 0 = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [blockSubspace_def, finrank_span_eq_card hβ, Fintype.card_fin]
  have hcond : MooreMSRDConditions K L 2 β :=
    { finrank_eq := fun u ↦ by
        rw [Fin.eq_zero u, blockSubspace_def, finrank_span_eq_card hβ, Fintype.card_fin]
      disjoint_sup := fun u Γ _ hcard ↦ by
        have hΓ : Γ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hΓ] }
  have hr : 1 ≤ Module.finrank K L := Module.finrank_pos (R := K) (M := L)
  rw [isOneWeightCode_doublyExtendedMooreCode_two_iff K L le_rfl hr ha_ne ha_norm hcond]
  intro x
  exact ⟨0, hspan_top.symm ▸ Submodule.mem_top⟩

end PropositionFour

section FieldReductionOneWeight

variable (K M L : Type*) [Field K] [Field M] [Field L] [Fintype K] [Finite M] [Finite L]
  [DecidableEq L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]

/-- Field-reduction corollary of Proposition 4 and Lemma 2 (`main.tex:509-511`): when
$\boldsymbol\beta$ is constructed by field reduction over $K \subseteq M \subseteq L$ from a
$K$-basis $\alpha$ of $M$ and pairwise $M$-linearly independent nonzero multipliers
$\gamma_1, \ldots, \gamma_\mu \in L^*$, the $2$-dimensional doubly extended MSRD code is a
one-weight code if and only if $\mu = (q^m - 1) / (q^r - 1)$ (in particular recovering both
linearized Reed–Solomon codes for $M = L$ and Hamming-based MSRD codes for $\mu = (q^m - 1) /
(q^r - 1)$). -/
theorem isOneWeightCode_doublyExtendedMooreCode_two_fieldReduction_iff {μ : ℕ} (hμ : 1 ≤ μ)
    {α : Fin (Module.finrank K M) → M} (hα : LinearIndependent K α)
    {γ : Fin μ → L} (hγ_ne : ∀ j, γ j ≠ 0)
    (hγ_indep : ∀ i j, i ≠ j → LinearIndependent M ![γ i, γ j])
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i)) :
    IsOneWeightCode
        (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ (Module.finrank K M)))
        (doublyExtendedMooreCode K L 2 a
          (fun p : Fin μ × Fin (Module.finrank K M) ↦ γ p.1 * algebraMap M L (α p.2))) ↔
      μ = (Fintype.card K ^ Module.finrank K L - 1) /
        (Fintype.card K ^ Module.finrank K M - 1) := by
  have hr : 1 ≤ Module.finrank K M := Module.finrank_pos (R := K) (M := M)
  have hcond := mooreMSRDConditions_two_of_fieldReduction K M L hα hγ_ne hγ_indep
  exact (isOneWeightCode_doublyExtendedMooreCode_two_iff K L hμ hr ha_ne ha_norm hcond).trans
    (iUnion_blockSubspace_eq_univ_iff_fieldReduction K M L hα hγ_ne hγ_indep)

end FieldReductionOneWeight

/-! ### Part 2: Proposition 5 (`main.tex:515-534`) -/

section PropositionFive

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L]

/-- Over any finite extension $L$ of a $2$-element field $K$, there exists $\lambda \in L^*$ such
that the depressed cubic $x^3 + x + \lambda$ has no root in $L$. -/
theorem exists_no_root_depressed_cubic_of_card_two (hq : Fintype.card K = 2) :
    ∃ lam : L, lam ≠ 0 ∧ ∀ x : L, x ^ 3 + x + lam ≠ 0 := by
  classical
  have htwo_K : (1 : K) + 1 = 0 := by
    have hS : ({0, 1} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hq])
    have hmem : (1 : K) + 1 ∈ ({0, 1} : Finset K) := hS.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · exact h0
    · exfalso
      have h1' : (1 : K) + 1 = 1 + 0 := by simpa using Finset.mem_singleton.mp h1
      exact one_ne_zero (add_left_cancel h1')
  have htwo_L : (1 : L) + 1 = 0 := by
    simpa [map_add, map_one] using congrArg (algebraMap K L) htwo_K
  have hadd_self : ∀ z : L, z + z = 0 := fun z ↦ by
    calc z + z = ((1 : L) + 1) * z := by ring
      _ = 0 := by rw [htwo_L, zero_mul]
  let φ : L → L := fun x ↦ x ^ 3 + x
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦ by
    have h01 : φ 0 = φ 1 := by simp [φ, htwo_L]
    exact zero_ne_one (hinj h01)
  have hnot_surj : ¬ Function.Surjective φ :=
    fun hsurj ↦ hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨lam, hlam⟩
  refine ⟨lam, fun h0 ↦ hlam 0 (by simp [φ, h0]), fun x hx ↦ hlam x ?_⟩
  calc φ x = (x ^ 3 + x + lam) + lam := by
        dsimp only [φ]
        rw [add_assoc, hadd_self lam, add_zero]
    _ = lam := by rw [hx, zero_add]

/-- **Proposition 5** (`main.tex:515-534`): for $|K| = 2$, odd $[L : K]$, positive $\mu$ and $r$,
and $\boldsymbol\beta$ satisfying Conditions 1–2 of Theorem 2 ($k = 3$), the triply extended code
with $\mathbf{a} = (1)$ is MSRD for the extended sum-rank metric but is never a one-weight code.
(The statement holds for every odd $[L : K] \ge 1$, subsuming the paper's $m \ge 3$ assumption.) -/
theorem triplyExtendedMooreCode_isBlockExtendedMSRD_and_not_oneWeight [DecidableEq L] {μ r : ℕ}
    (hq : Fintype.card K = 2) (hm : Odd (Module.finrank K L)) (hμ : 1 ≤ μ) (hr : 1 ≤ r)
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 3 β) :
    let a : Fin (Fintype.card K - 1) → L := fun _ ↦ 1
    IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3 (triplyExtendedMooreCode K L a β) ∧
      ¬ IsOneWeightCode (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r))
          (triplyExtendedMooreCode K L a β) := by
  intro a
  have ha_ne : ∀ i : Fin (Fintype.card K - 1), a i ≠ 0 := fun _ ↦ one_ne_zero
  have ha_norm : Function.Injective fun i : Fin (Fintype.card K - 1) ↦ fieldNorm K L (a i) := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  have heven : Even (Fintype.card K) := by rw [hq]; exact even_two
  have hmsrd : IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3
      (triplyExtendedMooreCode K L a β) :=
    isBlockExtendedMSRD_triplyExtendedMooreCode K L hm heven hμ hr ha_ne ha_norm hcond
  refine ⟨hmsrd, fun hone ↦ ?_⟩
  have hmin : minWeight (extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r))
      (triplyExtendedMooreCode K L a β) = (Fintype.card K - 1) * μ * r + 1 := by
    rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff,
      finrank_triplyExtendedMooreCode] at hmsrd
    have hcard : Fintype.card (((Fin (Fintype.card K - 1) × Fin μ) × Fin r) ⊕ Fin 3) =
        (Fintype.card K - 1) * μ * r + 3 := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hcard] at hmsrd
    omega
  obtain ⟨lam, hlam_ne, hlam_no_root⟩ := exists_no_root_depressed_cubic_of_card_two K L hq
  let f : Fin 3 → L := ![lam, 1, 1]
  let c := f ᵥ* triplyExtendedMooreMatrix K L a β
  have hc_mem : c ∈ triplyExtendedMooreCode K L a β := by
    rw [triplyExtendedMooreCode_def, Matrix.mem_generatedBy_iff]
    exact ⟨f, rfl⟩
  have hc_inl : c ∘ Sum.inl = f ᵥ* extendedMooreMatrix K L 3 a β := by
    ext p; simp [c, Matrix.vecMul, dotProduct]
  have hc_inr : c ∘ Sum.inr = f := by
    ext j; simp [c, Matrix.vecMul, dotProduct, triplyExtendedMooreMatrix_inr]
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h1 : f 1 = 0 := by
      have := congrFun h0 (Sum.inr 1)
      rwa [show c (Sum.inr 1) = f 1 from congrFun hc_inr 1] at this
    exact one_ne_zero h1
  have hker : ∀ i : Fin (Fintype.card K - 1),
      LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    have heval : evalTwistedQPoly K L (a i) (polyOfVec K L f) x = x * (x ^ 3 + x + lam) := by
      simp only [f, a, polyOfVec_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_add, LinearMap.add_apply, evalTwistedQPoly_monomial, one_pow,
        mul_one, one_mul, hq]
      ring
    rw [heval, mul_eq_zero] at hx
    rcases hx with rfl | hroot
    · exact Submodule.zero_mem _
    · exact (hlam_no_root x hroot).elim
  have hleft_wt : blockSumRankWeight K L (Fintype.card K - 1) μ r (c ∘ Sum.inl) =
      (Fintype.card K - 1) * μ * r := by
    rw [hc_inl, blockSumRankWeight_vecMul_extendedMooreMatrix]
    have hsum :
        ∑ i : Fin (Fintype.card K - 1), ∑ u : Fin μ,
            (Module.finrank K (blockSubspace K L β u) -
              Module.finrank K
                ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) ⊓
                  blockSubspace K L β u : Submodule K L))) =
          ∑ _i : Fin (Fintype.card K - 1), ∑ _u : Fin μ, r :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [hker i, bot_inf_eq, finrank_bot, Nat.sub_zero, hcond.finrank_eq u]
    rw [hsum]; simp [mul_assoc]
  have hright_wt : hammingNorm (c ∘ Sum.inr) = 3 := by
    rw [hc_inr]
    simp [hammingNorm, Finset.card_filter, Fin.sum_univ_three, f, hlam_ne]
  have hc_wt : extWeight (blockSumRankWeight K L (Fintype.card K - 1) μ r) c =
      (Fintype.card K - 1) * μ * r + 3 := by
    rw [extWeight_apply, hleft_wt, hright_wt]
  have heq := (isOneWeightCode_iff _ _).mp hone |>.2 c hc_mem hc_ne
  omega

end PropositionFive

end Papers.arxiv_2212_05528
