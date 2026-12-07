module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05528.ExtendedMoore

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdjoinRoot

/-!
# Negative Result for Rank-Metric Doubly Extended MSRD Codes and Field Reduction

Section 6 of Umberto Martínez-Peñas, *Doubly and triply extended MSRD codes*
(`arXiv:2212.05528v1`), proved under standard Lean axioms:

1. **Rank weight of pairs and 2-row extended Moore combinations**:
   `rankWeight_pair_le_two`, `rankWeight_pair_eq_zero_iff`,
   `rankWeight_pair_eq_two_iff_linearIndependent`,
   `exists_tau_not_linearIndependent_of_nonzero_rows_cols`,
   `blockSumRankWeight_row0_add_smul_row1_le`, `blockSumRankWeight_row0_add_smul_row1_ge`,
   and `blockSumRankWeight_row0_add_smul_row1_lt_iff`.
2. **Repaired Proposition 10 and unconditional impossibility**:
   `isRankExtendedMSRD_rankDoublyExtendedCode_iff`,
   `isRankExtendedMSRD_rankDoublyExtendedCode_iff_of_det_ne_zero`,
   `not_isRankExtendedMSRD_rankDoublyExtendedCode_of_iUnion_eq_univ`, and the concrete finite-field
   counterexample `counterexample_literal_prop3` over $\mathbb{F}_2 \subset \mathbb{F}_8$ showing
   that the determinant condition $a_0 d_0 - b_0 c_0 \neq 0$ is necessary for the equivalence.
3. **Lemma 11 (field reduction union criterion)**:
   `blockSubspace_fieldReduction_eq`, `mooreMSRDConditions_two_of_fieldReduction`,
   `pow_finrank_sub_one_dvd`, and `iUnion_blockSubspace_eq_univ_iff_fieldReduction`.
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

/-! ### Part 1: Rank Weight of Pairs and 2-Row Extended Moore Combinations -/

section RankPairAndTwoRow

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The rank weight of a length-$2$ vector `![x, y]` over $K$ is at most $2$. -/
theorem rankWeight_pair_le_two (x y : L) :
    RankMetric.rankWeight K L ![x, y] ≤ 2 := by
  classical
  refine (rankWeight_le_hammingNorm K L ![x, y]).trans ?_
  simpa [hammingNorm] using (Finset.card_filter_le (Finset.univ : Finset (Fin 2)) _)

/-- The rank weight of `![x, y]` vanishes if and only if $x = 0$ and $y = 0$. -/
theorem rankWeight_pair_eq_zero_iff (x y : L) :
    RankMetric.rankWeight K L ![x, y] = 0 ↔ x = 0 ∧ y = 0 := by
  rw [RankMetric.rankWeight_eq_zero_iff]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

/-- The rank weight of `![x, y]` equals $2$ if and only if $x$ and $y$ are $K$-linearly
independent. -/
theorem rankWeight_pair_eq_two_iff_linearIndependent (x y : L) :
    RankMetric.rankWeight K L ![x, y] = 2 ↔ LinearIndependent K ![x, y] := by
  rw [RankMetric.rankWeight_def, RankMetric.colSupport_def]
  constructor
  · intro h
    let V : Submodule K L := Submodule.span K (Set.range ![x, y])
    let w : Fin 2 → V := fun i ↦ ⟨![x, y] i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hspan : ⊤ ≤ Submodule.span K (Set.range w) := by
      intro z _
      have hz : (z : L) ∈ Submodule.span K (Set.range ![x, y]) := z.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hz ⊢
      rcases hz with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      simpa [w] using hc
    have hcard : Fintype.card (Fin 2) = Module.finrank K V := by
      rw [Fintype.card_fin]; exact h.symm
    have hli_w : LinearIndependent K w :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
    rw [Fintype.linearIndependent_iff] at hli_w ⊢
    intro g hg
    exact hli_w g (Subtype.ext (by simpa [w] using hg))
  · intro hli
    simpa [Fintype.card_fin] using finrank_span_eq_card hli

/-- A nonzero, $K$-linearly dependent pair `![x, y]` has rank weight $1$. -/
theorem rankWeight_pair_eq_one_of_not_linearIndependent {x y : L} (hne : (x, y) ≠ (0, 0))
    (hdep : ¬ LinearIndependent K ![x, y]) :
    RankMetric.rankWeight K L ![x, y] = 1 := by
  have hle : RankMetric.rankWeight K L ![x, y] ≤ 2 := rankWeight_pair_le_two K L x y
  have hne0 : RankMetric.rankWeight K L ![x, y] ≠ 0 := fun h0 ↦ by
    rcases (rankWeight_pair_eq_zero_iff K L x y).mp h0 with ⟨rfl, rfl⟩
    exact hne rfl
  have hne2 : RankMetric.rankWeight K L ![x, y] ≠ 2 := fun h2 ↦
    hdep ((rankWeight_pair_eq_two_iff_linearIndependent K L x y).mp h2)
  omega

/-- A pair with a zero coordinate is not $K$-linearly independent. -/
private lemma not_linearIndependent_pair_left_zero (y : L) :
    ¬ LinearIndependent K ![0, y] := by
  intro hli
  have h0 := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two]) 0
  exact one_ne_zero h0

/-- A pair with zero second coordinate is not $K$-linearly independent. -/
private lemma not_linearIndependent_pair_right_zero (x : L) :
    ¬ LinearIndependent K ![x, 0] := by
  intro hli
  have h1 := Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two]) 1
  exact one_ne_zero h1

/-- A pair with equal coordinates is not $K$-linearly independent. -/
private lemma not_linearIndependent_pair_diag (x : L) :
    ¬ LinearIndependent K ![x, x] := by
  intro hli
  have h0 := Fintype.linearIndependent_iff.mp hli ![1, -1] (by simp [Fin.sum_univ_two]) 0
  exact one_ne_zero h0

/-- If neither row of $\begin{pmatrix} a_0 & c_0 \\ b_0 & d_0 \end{pmatrix}$ is zero, then
there exists $\tau \in L^*$ such that $a_0 + \tau b_0$ and $c_0 + \tau d_0$ are $K$-linearly
dependent. -/
theorem exists_tau_not_linearIndependent_of_nonzero_rows_cols {a₀ b₀ c₀ d₀ : L}
    (hr0 : (a₀, c₀) ≠ (0, 0)) (hr1 : (b₀, d₀) ≠ (0, 0)) :
    ∃ τ : L, τ ≠ 0 ∧ ¬ LinearIndependent K ![a₀ + τ * b₀, c₀ + τ * d₀] := by
  by_cases hab0 : a₀ = 0 ∧ b₀ = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hab0.1, hab0.2, mul_zero, add_zero]
    exact not_linearIndependent_pair_left_zero K L _
  · by_cases hcd0 : c₀ = 0 ∧ d₀ = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hcd0.1, hcd0.2, mul_zero, add_zero]
      exact not_linearIndependent_pair_right_zero K L _
    · by_cases hab : a₀ ≠ 0 ∧ b₀ ≠ 0
      · refine ⟨-a₀ / b₀, div_ne_zero (neg_ne_zero.mpr hab.1) hab.2, ?_⟩
        have hzero : a₀ + -a₀ / b₀ * b₀ = 0 := by
          rw [div_mul_cancel₀ _ hab.2, add_neg_cancel]
        rw [hzero]
        exact not_linearIndependent_pair_left_zero K L _
      · by_cases hcd : c₀ ≠ 0 ∧ d₀ ≠ 0
        · refine ⟨-c₀ / d₀, div_ne_zero (neg_ne_zero.mpr hcd.1) hcd.2, ?_⟩
          have hzero : c₀ + -c₀ / d₀ * d₀ = 0 := by
            rw [div_mul_cancel₀ _ hcd.2, add_neg_cancel]
          rw [hzero]
          exact not_linearIndependent_pair_right_zero K L _
        · by_cases ha : a₀ = 0
          · have hb : b₀ ≠ 0 := fun hb0 ↦ hab0 ⟨ha, hb0⟩
            have hc : c₀ ≠ 0 := fun hc0' ↦ hr0 (Prod.ext ha hc0')
            have hd : d₀ = 0 := by by_contra hd0; exact hcd ⟨hc, hd0⟩
            refine ⟨c₀ / b₀, div_ne_zero hc hb, ?_⟩
            rw [ha, hd, zero_add, mul_zero, add_zero, div_mul_cancel₀ _ hb]
            exact not_linearIndependent_pair_diag K L c₀
          · have hb : b₀ = 0 := by by_contra hb0; exact hab ⟨ha, hb0⟩
            have hd : d₀ ≠ 0 := fun hd0 ↦ hr1 (Prod.ext hb hd0)
            have hc : c₀ = 0 := by by_contra hc0'; exact hcd ⟨hc0', hd⟩
            refine ⟨a₀ / d₀, div_ne_zero ha hd, ?_⟩
            rw [hb, hc, mul_zero, add_zero, zero_add, div_mul_cancel₀ _ hd]
            exact not_linearIndependent_pair_diag K L a₀

variable [Fintype K]

/-- Rewriting the combination `row 0 + τ • row 1` of a $2$-row matrix as `![1, τ] ᵥ* M`. -/
private lemma row0_add_smul_row1_eq_vecMul {ι : Type*} (M : Matrix (Fin 2) ι L) (τ : L) :
    M.row 0 + τ • M.row 1 = ![1, τ] ᵥ* M := by
  ext p
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Twisted evaluation of `polyOfVec K L ![1, τ]` at $x$ equals $x + \tau a x^q$. -/
private lemma evalTwistedQPoly_polyOfVec_one_tau (a τ x : L) :
    evalTwistedQPoly K L a (polyOfVec K L ![1, τ]) x = x + τ * a * x ^ Fintype.card K := by
  simp only [polyOfVec_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, LinearMap.add_apply, evalTwistedQPoly_monomial, qGeomSum_zero,
    qGeomSum_one, pow_zero, pow_one, one_mul, mul_one]

/-- Every codeword $f \cdot M_k(\mathbf{a}, \boldsymbol\beta)$ has block sum-rank weight at most
$\ell \mu r$ when each block subspace has dimension $r$. -/
private lemma blockSumRankWeight_vecMul_extendedMooreMatrix_le [FiniteDimensional K L]
    {ℓ μ r k : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) (f : Fin k → L) :
    blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L k a β) ≤ ℓ * μ * r := by
  rw [blockSumRankWeight_vecMul_extendedMooreMatrix]
  calc
    ∑ i : Fin ℓ, ∑ u : Fin μ,
        (Module.finrank K (blockSubspace K L β u) -
          Module.finrank K
            ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) ⊓
              blockSubspace K L β u : Submodule K L)))
      ≤ ∑ _i : Fin ℓ, ∑ _u : Fin μ, r :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun u _ ↦ by rw [hdim u]; omega
    _ = ℓ * μ * r := by simp [mul_assoc]

/-- The combination $\mathbf{g}_1 + \tau \mathbf{g}_2$ of the two rows of
$M_2(\mathbf{a}, \boldsymbol\beta)$ has block sum-rank weight at most $\ell \mu r$. -/
theorem blockSumRankWeight_row0_add_smul_row1_le [FiniteDimensional K L] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) (τ : L) :
    blockSumRankWeight K L ℓ μ r
        ((extendedMooreMatrix K L 2 a β).row 0 + τ • (extendedMooreMatrix K L 2 a β).row 1) ≤
      ℓ * μ * r := by
  rw [row0_add_smul_row1_eq_vecMul]
  exact blockSumRankWeight_vecMul_extendedMooreMatrix_le K L a β hdim ![1, τ]

/-- Row $0$ of $M_2(\mathbf{a}, \boldsymbol\beta)$ has full block sum-rank weight $\ell \mu r$. -/
private lemma blockSumRankWeight_row0_extendedMooreMatrix [FiniteDimensional K L] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) :
    blockSumRankWeight K L ℓ μ r ((extendedMooreMatrix K L 2 a β).row 0) = ℓ * μ * r := by
  have hrow : (extendedMooreMatrix K L 2 a β).row 0 =
      ![1, 0] ᵥ* extendedMooreMatrix K L 2 a β := by
    simpa using row0_add_smul_row1_eq_vecMul L (extendedMooreMatrix K L 2 a β) 0
  rw [hrow, blockSumRankWeight_vecMul_extendedMooreMatrix]
  have hker : ∀ i : Fin ℓ,
      LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, 0])) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, evalTwistedQPoly_polyOfVec_one_tau, zero_mul, zero_mul, add_zero] at hx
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

/-- Row $1$ of $M_2(\mathbf{a}, \boldsymbol\beta)$ has full block sum-rank weight $\ell \mu r$
when all $a_i$ are nonzero. -/
private lemma blockSumRankWeight_row1_extendedMooreMatrix [FiniteDimensional K L] {ℓ μ r : ℕ}
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0) (β : Fin μ × Fin r → L)
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) :
    blockSumRankWeight K L ℓ μ r ((extendedMooreMatrix K L 2 a β).row 1) = ℓ * μ * r := by
  have hrow : (extendedMooreMatrix K L 2 a β).row 1 =
      ![0, 1] ᵥ* extendedMooreMatrix K L 2 a β := by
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

/-- Under `MooreMSRDConditions K L 2 β`, `ha_ne`, `ha_norm`, and $2 \le \ell \mu r$, the
combination $\mathbf{g}_1 + \tau \mathbf{g}_2$ has block sum-rank weight at least
$\ell \mu r - 1$. -/
theorem blockSumRankWeight_row0_add_smul_row1_ge [Finite L] {ℓ μ r : ℕ}
    (h2 : 2 ≤ ℓ * μ * r) {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β) (τ : L) :
    ℓ * μ * r - 1 ≤
      blockSumRankWeight K L ℓ μ r
        ((extendedMooreMatrix K L 2 a β).row 0 + τ • (extendedMooreMatrix K L 2 a β).row 1) := by
  have hli := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L
    (by omega) h2 ha_ne ha_norm hcond
  have hdim := finrank_extendedMooreCode_of_mooreMSRDConditions K L
    (by omega) h2 ha_ne ha_norm hcond
  have hmsrd := isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L
    (by omega) h2 ha_ne ha_norm hcond
  rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim] at hmsrd
  have hcard : Fintype.card ((Fin ℓ × Fin μ) × Fin r) = ℓ * μ * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hmsrd
  have hmem : (extendedMooreMatrix K L 2 a β).row 0 + τ • (extendedMooreMatrix K L 2 a β).row 1 ∈
      extendedMooreCode K L 2 a β := by
    rw [row0_add_smul_row1_eq_vecMul, extendedMooreCode_def, Matrix.mem_generatedBy_iff]
    exact ⟨![1, τ], rfl⟩
  have hne : (extendedMooreMatrix K L 2 a β).row 0 +
      τ • (extendedMooreMatrix K L 2 a β).row 1 ≠ 0 := by
    intro h0
    have hlin : ∑ s : Fin 2, ![1, τ] s • (extendedMooreMatrix K L 2 a β).row s = 0 := by
      simpa [Fin.sum_univ_two] using h0
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, τ] hlin 0)
  have hmin := minWeight_le (wt := blockSumRankWeight K L ℓ μ r) hmem hne
  omega

/-- Strict drop criterion for $2$-row extended Moore combinations: for $\tau \in L^*$,
$\mathrm{wt}_{SR}(\mathbf{g}_1 + \tau \mathbf{g}_2) < \ell \mu r$ if and only if there exist
$i \in [\ell]$, $u \in [\mu]$, and $x \in \mathcal{H}_u \setminus \{0\}$ such that
$-\tau^{-1} = a_i x^{q - 1}$. -/
theorem blockSumRankWeight_row0_add_smul_row1_lt_iff [FiniteDimensional K L] {ℓ μ r : ℕ}
    {a : Fin ℓ → L} {β : Fin μ × Fin r → L}
    (hdim : ∀ u, Module.finrank K (blockSubspace K L β u) = r) {τ : L} (hτ : τ ≠ 0) :
    blockSumRankWeight K L ℓ μ r
        ((extendedMooreMatrix K L 2 a β).row 0 + τ • (extendedMooreMatrix K L 2 a β).row 1) <
        ℓ * μ * r ↔
      ∃ (i : Fin ℓ) (u : Fin μ) (x : L),
        x ∈ blockSubspace K L β u ∧ x ≠ 0 ∧ -(τ⁻¹) = a i * x ^ (Fintype.card K - 1) := by
  rw [row0_add_smul_row1_eq_vecMul, blockSumRankWeight_vecMul_extendedMooreMatrix]
  let d : Fin ℓ → Fin μ → ℕ := fun i u ↦
    Module.finrank K
      ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, τ])) ⊓
        blockSubspace K L β u : Submodule K L))
  have hle_r : ∀ i u, d i u ≤ r := fun i u ↦ by
    rw [← hdim u]; exact Submodule.finrank_mono inf_le_right
  have hsum_add : (∑ i : Fin ℓ, ∑ u : Fin μ, (r - d i u)) + (∑ i : Fin ℓ, ∑ u : Fin μ, d i u) =
      ℓ * μ * r := by
    rw [← Finset.sum_add_distrib]
    have hrow : ∀ i : Fin ℓ,
        (∑ u : Fin μ, (r - d i u)) + ∑ u : Fin μ, d i u = μ * r := fun i ↦ by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hle_r i u)]
      simp
    simp [hrow, mul_assoc]
  have hlt_iff :
      (∑ i : Fin ℓ, ∑ u : Fin μ, (Module.finrank K (blockSubspace K L β u) - d i u)) <
        ℓ * μ * r ↔ ∃ (i : Fin ℓ) (u : Fin μ), 0 < d i u := by
    have heq : (∑ i : Fin ℓ, ∑ u : Fin μ, (Module.finrank K (blockSubspace K L β u) - d i u)) =
        ∑ i : Fin ℓ, ∑ u : Fin μ, (r - d i u) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hdim u]
    rw [heq]
    constructor
    · intro hlt
      have hpos : 0 < ∑ i : Fin ℓ, ∑ u : Fin μ, d i u := by omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact ⟨i, u, Nat.pos_of_ne_zero hu⟩
    · rintro ⟨i, u, hpos⟩
      have hpos_u : 0 < ∑ v : Fin μ, d i v :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
      have hpos_sum : 0 < ∑ j : Fin ℓ, ∑ v : Fin μ, d j v :=
        lt_of_lt_of_le hpos_u
          (Finset.single_le_sum (f := fun j : Fin ℓ ↦ ∑ v : Fin μ, d j v)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      omega
  rw [hlt_iff]
  constructor
  · rintro ⟨i, u, hpos⟩
    have hne_bot : LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, τ])) ⊓
        blockSubspace K L β u ≠ ⊥ := fun hbot ↦ by
      dsimp only [d] at hpos; rw [hbot, finrank_bot] at hpos; omega
    obtain ⟨x, hx_mem, hx0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
    rcases Submodule.mem_inf.mp hx_mem with ⟨hx_ker, hx_u⟩
    rw [LinearMap.mem_ker, evalTwistedQPoly_polyOfVec_one_tau] at hx_ker
    refine ⟨i, u, x, hx_u, hx0, ?_⟩
    have hxq : x ^ Fintype.card K = x ^ (Fintype.card K - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    have h1 : τ * (a i * x ^ (Fintype.card K - 1)) * x = (-1) * x := by
      have hneg := eq_neg_of_add_eq_zero_right hx_ker
      rw [hxq] at hneg
      linear_combination hneg
    have h2 : τ * (a i * x ^ (Fintype.card K - 1)) = -1 := mul_right_cancel₀ hx0 h1
    have h3 := congrArg (τ⁻¹ * ·) h2
    rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul, mul_neg, mul_one] at h3
    exact h3.symm
  · rintro ⟨i, u, x, hx_u, hx0, heq⟩
    have hker : evalTwistedQPoly K L (a i) (polyOfVec K L ![1, τ]) x = 0 := by
      rw [evalTwistedQPoly_polyOfVec_one_tau]
      have hxq : x ^ Fintype.card K = x ^ (Fintype.card K - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
      rw [hxq, ← mul_assoc, mul_assoc τ, ← heq, mul_neg, mul_inv_cancel₀ hτ, neg_one_mul,
        add_neg_cancel]
    have hne_bot : LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L ![1, τ])) ⊓
        blockSubspace K L β u ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨x, ⟨LinearMap.mem_ker.mpr hker, hx_u⟩, hx0⟩
    exact ⟨i, u, Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)⟩

end RankPairAndTwoRow

/-! ### Part 2: Sharp Repaired Proposition 10, Unconditional Impossibility, and Counterexample -/

section PropositionThree

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

omit [Field K] [Algebra K L] in
/-- Left projection of `f ᵥ* rankDoublyExtendedMatrix` is `f ᵥ* extendedMooreMatrix`. -/
private lemma vecMul_rankDoublyExtendedMatrix_inl {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) (f : Fin 2 → L) :
    (f ᵥ* rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀) ∘ Sum.inl =
      f ᵥ* extendedMooreMatrix K L 2 a β := by
  ext p
  simp [Matrix.vecMul, dotProduct]

omit [Field K] [Algebra K L] in
/-- Right projection of `f ᵥ* rankDoublyExtendedMatrix` is the $2$-entry extension vector. -/
private lemma vecMul_rankDoublyExtendedMatrix_inr {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) (f : Fin 2 → L) :
    (f ᵥ* rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀) ∘ Sum.inr =
      ![f 0 * a₀ + f 1 * b₀, f 0 * c₀ + f 1 * d₀] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

omit [Field K] [Algebra K L] in
/-- The two rows of `rankDoublyExtendedMatrix` are $L$-linearly independent whenever the rows of
`extendedMooreMatrix K L 2 a β` are. -/
private lemma linearIndependent_row_rankDoublyExtendedMatrix {ℓ μ r : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L)
    (hli : LinearIndependent L (extendedMooreMatrix K L 2 a β).row) :
    LinearIndependent L (rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀).row := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro f hf
  refine hli f ?_
  ext p
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hf (Sum.inl p)

/-- Sharp characterization of when `rankDoublyExtendedCode` is MSRD for the rank-extended sum-rank
metric (`Proposition 10` repaired with the necessary invertibility condition
$a_0 d_0 - b_0 c_0 \neq 0$). -/
theorem isRankExtendedMSRD_rankDoublyExtendedCode_iff [Finite L] {ℓ μ r : ℕ}
    (h2 : 2 ≤ ℓ * μ * r) {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β) (a₀ b₀ c₀ d₀ : L) :
    IsRankExtendedMSRD K L ℓ μ r (rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀) ↔
      a₀ * d₀ - b₀ * c₀ ≠ 0 ∧
        ∀ τ : L, τ ≠ 0 → ¬ LinearIndependent K ![a₀ + τ * b₀, c₀ + τ * d₀] →
          ∀ (i : Fin ℓ) (u : Fin μ) (x : L),
            x ∈ blockSubspace K L β u → x ≠ 0 → -(τ⁻¹) ≠ a i * x ^ (Fintype.card K - 1) := by
  let M := extendedMooreMatrix K L 2 a β
  let G := rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀
  let C := rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀
  have hli_M : LinearIndependent L M.row :=
    linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L
      (by omega) h2 ha_ne ha_norm hcond
  have hli_G : LinearIndependent L G.row :=
    linearIndependent_row_rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀ hli_M
  have hdim_C : Module.finrank L C = 2 := by
    have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli_G
    rw [show C = G.generatedBy from rankDoublyExtendedCode_def K L a β a₀ b₀ c₀ d₀, ← hcard,
      Fintype.card_fin]
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_C; omega
  have hcard_amb : Fintype.card (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) = ℓ * μ * r + 2 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hvec_ne : ∀ f : Fin 2 → L, f ≠ 0 → f ᵥ* G ≠ 0 := fun f hf h0 ↦
    hf (funext fun s ↦ Fintype.linearIndependent_iff.mp hli_G f (by
      ext col
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun h0 col) s)
  have hmsrd_iff : IsRankExtendedMSRD K L ℓ μ r C ↔
      ∀ f : Fin 2 → L, f ≠ 0 → ℓ * μ * r + 1 ≤ rankExtWeight K L ℓ μ r (f ᵥ* G) := by
    have hsing := (satisfiesLinearSingletonBound_iff _).mp
      (satisfiesLinearSingletonBound_rankExtWeight K L ℓ μ r) C hC_ne
    rw [hdim_C, hcard_amb] at hsing
    rw [isRankExtendedMSRD_iff, attainsSingletonBound_iff, and_iff_right hC_ne, hdim_C, hcard_amb]
    constructor
    · intro heq f hf
      have hmem : f ᵥ* G ∈ C := by
        rw [show C = G.generatedBy from rankDoublyExtendedCode_def K L a β a₀ b₀ c₀ d₀,
          Matrix.mem_generatedBy_iff]
        exact ⟨f, rfl⟩
      have hmin := minWeight_le (wt := rankExtWeight K L ℓ μ r) hmem (hvec_ne f hf)
      omega
    · intro hlb
      have hmin_ge : ℓ * μ * r + 1 ≤ minWeight (rankExtWeight K L ℓ μ r) C := by
        rw [le_minWeight_iff hC_ne]
        intro c hc hc0
        rw [show C = G.generatedBy from rankDoublyExtendedCode_def K L a β a₀ b₀ c₀ d₀,
          Matrix.mem_generatedBy_iff] at hc
        rcases hc with ⟨f, rfl⟩
        exact hlb f fun hf0 ↦ hc0 (by simp [hf0])
      omega
  rw [show rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀ = C from rfl, hmsrd_iff]
  constructor
  · intro hlb
    have hdet : a₀ * d₀ - b₀ * c₀ ≠ 0 := by
      intro hdet0
      have hex : ∃ f : Fin 2 → L, f ≠ 0 ∧
          f 0 * a₀ + f 1 * b₀ = 0 ∧ f 0 * c₀ + f 1 * d₀ = 0 := by
        by_cases hb : b₀ ≠ 0
        · refine ⟨![b₀, -a₀], fun h0 ↦ hb (congrFun h0 0), by simp; ring, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hdet0
        · push Not at hb
          by_cases hd : d₀ ≠ 0
          · refine ⟨![d₀, -c₀], fun h0 ↦ hd (congrFun h0 0), ?_, by simp; ring⟩
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hdet0
          · push Not at hd
            exact ⟨![0, 1], fun h0 ↦ one_ne_zero (congrFun h0 1), by simp [hb], by simp [hd]⟩
      rcases hex with ⟨f, hf, h1, h2'⟩
      have hge := hlb f hf
      rw [rankExtWeight_apply, vecMul_rankDoublyExtendedMatrix_inl,
        vecMul_rankDoublyExtendedMatrix_inr, h1, h2'] at hge
      have hzr : RankMetric.rankWeight K L ![0, 0] = 0 :=
        (rankWeight_pair_eq_zero_iff K L 0 0).mpr ⟨rfl, rfl⟩
      have hle_M := blockSumRankWeight_vecMul_extendedMooreMatrix_le K L a β hcond.finrank_eq f
      omega
    refine ⟨hdet, fun τ hτ hdep i u x hx_u hx0 heq ↦ ?_⟩
    have hf : (![1, τ] : Fin 2 → L) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hge := hlb ![1, τ] hf
    rw [rankExtWeight_apply, vecMul_rankDoublyExtendedMatrix_inl,
      vecMul_rankDoublyExtendedMatrix_inr] at hge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hge
    rw [← row0_add_smul_row1_eq_vecMul] at hge
    have hrk_le : RankMetric.rankWeight K L ![a₀ + τ * b₀, c₀ + τ * d₀] ≤ 1 := by
      have hle2 := rankWeight_pair_le_two K L (a₀ + τ * b₀) (c₀ + τ * d₀)
      have hne2 : RankMetric.rankWeight K L ![a₀ + τ * b₀, c₀ + τ * d₀] ≠ 2 := fun h2' ↦
        hdep ((rankWeight_pair_eq_two_iff_linearIndependent K L _ _).mp h2')
      omega
    have hlt : blockSumRankWeight K L ℓ μ r (M.row 0 + τ • M.row 1) < ℓ * μ * r :=
      (blockSumRankWeight_row0_add_smul_row1_lt_iff K L hcond.finrank_eq hτ).mpr
        ⟨i, u, x, hx_u, hx0, heq⟩
    dsimp only [M] at hlt
    omega
  · rintro ⟨hdet, havoid⟩ f hf
    by_cases hf0 : f 0 = 0
    · have hf1 : f 1 ≠ 0 := fun h1 ↦ hf (by ext s; fin_cases s <;> assumption)
      have hscale : rankExtWeight K L ℓ μ r (f ᵥ* G) =
          rankExtWeight K L ℓ μ r ((![0, 1] : Fin 2 → L) ᵥ* G) := by
        have hsmul : (f 1)⁻¹ • (f ᵥ* G) = (![0, 1] : Fin 2 → L) ᵥ* G := by
          rw [← Matrix.smul_vecMul]
          congr 1; ext s; fin_cases s
          · simp [hf0]
          · simp [inv_mul_cancel₀ hf1]
        rw [← (isWeightFn_rankExtWeight K L ℓ μ r).smul_of_ne_zero (f 1)⁻¹ _ (inv_ne_zero hf1),
          hsmul]
      rw [hscale, rankExtWeight_apply, vecMul_rankDoublyExtendedMatrix_inl,
        vecMul_rankDoublyExtendedMatrix_inr]
      have hrow1 : (![0, 1] : Fin 2 → L) ᵥ* M = M.row 1 := by
        ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      have hwt1 : blockSumRankWeight K L ℓ μ r ((![0, 1] : Fin 2 → L) ᵥ* M) = ℓ * μ * r := by
        rw [hrow1]
        exact blockSumRankWeight_row1_extendedMooreMatrix K L ha_ne β hcond.finrank_eq
      have hbd_ne : (b₀, d₀) ≠ (0, 0) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp at hdet
      have hrk_pos : 1 ≤ RankMetric.rankWeight K L ![b₀, d₀] := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        rcases (rankWeight_pair_eq_zero_iff K L b₀ d₀).mp h0 with ⟨rfl, rfl⟩
        exact hbd_ne rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      dsimp only [M] at hwt1
      omega
    · let τ : L := (f 0)⁻¹ * f 1
      have hscale : rankExtWeight K L ℓ μ r (f ᵥ* G) =
          rankExtWeight K L ℓ μ r ((![1, τ] : Fin 2 → L) ᵥ* G) := by
        have hsmul : (f 0)⁻¹ • (f ᵥ* G) = (![1, τ] : Fin 2 → L) ᵥ* G := by
          rw [← Matrix.smul_vecMul]
          congr 1; ext s; fin_cases s
          · simp [inv_mul_cancel₀ hf0]
          · simp [τ]
        rw [← (isWeightFn_rankExtWeight K L ℓ μ r).smul_of_ne_zero (f 0)⁻¹ _ (inv_ne_zero hf0),
          hsmul]
      rw [hscale, rankExtWeight_apply, vecMul_rankDoublyExtendedMatrix_inl,
        vecMul_rankDoublyExtendedMatrix_inr]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      rw [← row0_add_smul_row1_eq_vecMul]
      by_cases hτ : τ = 0
      · rw [hτ]
        simp only [zero_smul, add_zero, zero_mul]
        have hwt0 := blockSumRankWeight_row0_extendedMooreMatrix K L a β hcond.finrank_eq
        have hac_ne : (a₀, c₀) ≠ (0, 0) := fun h ↦ by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp at hdet
        have hrk_pos : 1 ≤ RankMetric.rankWeight K L ![a₀, c₀] := by
          refine Nat.pos_of_ne_zero fun h0 ↦ ?_
          rcases (rankWeight_pair_eq_zero_iff K L a₀ c₀).mp h0 with ⟨rfl, rfl⟩
          exact hac_ne rfl
        omega
      · have hpair_ne : (a₀ + τ * b₀, c₀ + τ * d₀) ≠ (0, 0) := by
          intro h
          rcases Prod.mk.inj h with ⟨h1, h2'⟩
          apply hdet
          linear_combination d₀ * h1 - b₀ * h2'
        by_cases hli : LinearIndependent K ![a₀ + τ * b₀, c₀ + τ * d₀]
        · have hrk2 : RankMetric.rankWeight K L ![a₀ + τ * b₀, c₀ + τ * d₀] = 2 :=
            (rankWeight_pair_eq_two_iff_linearIndependent K L _ _).mpr hli
          have hge := blockSumRankWeight_row0_add_smul_row1_ge K L h2 ha_ne ha_norm hcond τ
          omega
        · have hrk1 : RankMetric.rankWeight K L ![a₀ + τ * b₀, c₀ + τ * d₀] = 1 :=
            rankWeight_pair_eq_one_of_not_linearIndependent K L hpair_ne hli
          have hnot_lt : ¬ blockSumRankWeight K L ℓ μ r
              (M.row 0 + τ • M.row 1) < ℓ * μ * r := by
            rw [blockSumRankWeight_row0_add_smul_row1_lt_iff K L hcond.finrank_eq hτ]
            rintro ⟨i, u, x, hx_u, hx0, heq⟩
            exact havoid τ hτ hli i u x hx_u hx0 heq
          dsimp only [M] at hnot_lt
          omega

/-- Direct repaired form of Proposition 10 under the determinant condition
$a_0 d_0 - b_0 c_0 \neq 0$. -/
theorem isRankExtendedMSRD_rankDoublyExtendedCode_iff_of_det_ne_zero [Finite L] {μ r : ℕ}
    (h2 : 2 ≤ (Fintype.card K - 1) * μ * r)
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β)
    {a₀ b₀ c₀ d₀ : L} (hdet : a₀ * d₀ - b₀ * c₀ ≠ 0) :
    IsRankExtendedMSRD K L (Fintype.card K - 1) μ r
        (rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀) ↔
      ∀ τ : L, τ ≠ 0 → ¬ LinearIndependent K ![a₀ + τ * b₀, c₀ + τ * d₀] →
        ∀ (i : Fin (Fintype.card K - 1)) (u : Fin μ) (x : L),
          x ∈ blockSubspace K L β u → x ≠ 0 → -(τ⁻¹) ≠ a i * x ^ (Fintype.card K - 1) := by
  rw [isRankExtendedMSRD_rankDoublyExtendedCode_iff K L h2 ha_ne ha_norm hcond,
    and_iff_right hdet]

/-- Unconditional second statement of Proposition 10: when $\bigcup_{u=1}^\mu \mathcal{H}_u = L$
and $\ell = q - 1$, `rankDoublyExtendedCode` is never MSRD for the rank-extended sum-rank metric,
for all $a_0, b_0, c_0, d_0 \in L$. -/
theorem not_isRankExtendedMSRD_rankDoublyExtendedCode_of_iUnion_eq_univ [Finite L] {μ r : ℕ}
    (h2 : 2 ≤ (Fintype.card K - 1) * μ * r)
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β)
    (hcov : ∀ x : L, ∃ u : Fin μ, x ∈ blockSubspace K L β u)
    (a₀ b₀ c₀ d₀ : L) :
    ¬ IsRankExtendedMSRD K L (Fintype.card K - 1) μ r
        (rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀) := by
  intro hmsrd
  rcases (isRankExtendedMSRD_rankDoublyExtendedCode_iff K L h2 ha_ne ha_norm hcond
    a₀ b₀ c₀ d₀).mp hmsrd with ⟨hdet, havoid⟩
  have hr0 : (a₀, c₀) ≠ (0, 0) := fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp at hdet
  have hr1 : (b₀, d₀) ≠ (0, 0) := fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp at hdet
  obtain ⟨τ, hτ, hdep⟩ :=
    exists_tau_not_linearIndependent_of_nonzero_rows_cols K L hr0 hr1
  have hb_ne : -(τ⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ)
  obtain ⟨i, hi⟩ := fieldNorm_surjective_of_card_sub_one K L ha_ne ha_norm (-(τ⁻¹)) hb_ne
  obtain ⟨x, hx0, hxeq⟩ := exists_pow_sub_one_eq_of_fieldNorm_eq K L (ha_ne i) hb_ne hi
  obtain ⟨u, hx_u⟩ := hcov x
  exact havoid τ hτ hdep i u x hx_u hx0 hxeq.symm

end PropositionThree

section CounterexampleProp3

/-- The irreducible cubic polynomial $X^3 + X + 1 \in \mathbb{F}_2[X]$. -/
private def f8Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- Degree of $X^3 + X + 1$ over $\mathbb{F}_2$. -/
private lemma natDegree_f8Poly : f8Poly.natDegree = 3 := by
  rw [f8Poly]
  have h1 : (Polynomial.X ^ 3 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

/-- A degree-$1$ polynomial over $\mathbb{F}_2$ has a root in $\mathbb{F}_2$. -/
private lemma exists_root_of_natDegree_eq_one {p : Polynomial (ZMod 2)} (hp : p.natDegree = 1) :
    ∃ x : ZMod 2, p.eval x = 0 := by
  let a0 := p.coeff 0
  let a1 := p.coeff 1
  have hp_eq : p = Polynomial.C a1 * Polynomial.X + Polynomial.C a0 := by
    ext n
    match n with
    | 0 => simp [a0]
    | 1 => simp [a1]
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h1 : a1 ≠ 0 := by
    have hlc : p.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hp
    simpa [a1, Polynomial.leadingCoeff, hp] using hlc
  refine ⟨-a0 * a1⁻¹, ?_⟩
  rw [hp_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm a1, mul_assoc, inv_mul_cancel₀ h1, mul_one, neg_add_cancel]

/-- $X^3 + X + 1$ has no root in $\mathbb{F}_2$. -/
private lemma f8Poly_eval_ne_zero (x : ZMod 2) : f8Poly.eval x ≠ 0 := by
  rw [f8Poly, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  fin_cases x <;> decide

/-- $X^3 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
private lemma irreducible_f8Poly : Irreducible f8Poly := by
  have hf8_ne : f8Poly ≠ 0 := fun h0 ↦ by
    have h := natDegree_f8Poly; rw [h0] at h; simp at h
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_f8Poly] at h0; omega
  · have hp0 : p ≠ 0 := fun h0 ↦ hf8_ne (by simp [hpq, h0])
    have hq0 : q ≠ 0 := fun h0 ↦ hf8_ne (by simp [hpq, h0])
    have hdeg : p.natDegree + q.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, natDegree_f8Poly]
    have hno1 : ∀ r : Polynomial (ZMod 2), r ∣ f8Poly → r.natDegree ≠ 1 := by
      rintro r ⟨s, hs⟩ hr1
      obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one hr1
      exact f8Poly_eval_ne_zero x (by rw [hs, Polynomial.eval_mul, hx, zero_mul])
    have hp1 : p.natDegree ≠ 1 := hno1 p ⟨q, hpq⟩
    have hq1 : q.natDegree ≠ 1 := hno1 q ⟨p, by rw [hpq, mul_comm]⟩
    have h0 : p.natDegree = 0 ∨ q.natDegree = 0 := by omega
    rcases h0 with hpz | hqz
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpz]
      exact Polynomial.isUnit_C.mpr
        (Ne.isUnit fun hc ↦ hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hpz, hc, map_zero]))
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqz]
      exact Polynomial.isUnit_C.mpr
        (Ne.isUnit fun hc ↦ hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqz, hc, map_zero]))

/-- Counterexample showing that the literal equivalence in Proposition 10 without
$a_0 d_0 - b_0 c_0 \neq 0$ fails: over $K = \mathbb{F}_2 \subset L = \mathbb{F}_2[\alpha]/
(\alpha^3 + \alpha + 1)$ with $\mu = 1$, $r = 2$, $a_1 = 1$, $\mathcal{H}_0 = \langle 1, \alpha
\rangle_{\mathbb{F}_2}$, and $(a_0, b_0, c_0, d_0) = (\alpha^2, 1, \alpha^3, \alpha)$, every
literal hypothesis and the avoidance condition of Proposition 10 hold, yet the code is not MSRD. -/
theorem counterexample_literal_prop3 :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L)
      (_ : Fintype K) (_ : Fintype L) (μ r : ℕ)
      (a : Fin (Fintype.card K - 1) → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L),
      1 ≤ μ ∧ 1 ≤ r ∧ 2 ≤ (Fintype.card K - 1) * μ * r ∧
      (∀ i, a i ≠ 0) ∧ (Function.Injective fun i ↦ fieldNorm K L (a i)) ∧
      MooreMSRDConditions K L 2 β ∧
      (a₀, c₀) ≠ (0, 0) ∧ (b₀, d₀) ≠ (0, 0) ∧ (a₀, b₀) ≠ (0, 0) ∧ (c₀, d₀) ≠ (0, 0) ∧
      (∀ τ : L, τ ≠ 0 → ¬ LinearIndependent K ![a₀ + τ * b₀, c₀ + τ * d₀] →
        ∀ (i : Fin (Fintype.card K - 1)) (u : Fin μ) (x : L),
          x ∈ blockSubspace K L β u → x ≠ 0 → -(τ⁻¹) ≠ a i * x ^ (Fintype.card K - 1)) ∧
      ¬ IsRankExtendedMSRD K L (Fintype.card K - 1) μ r
          (rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀) := by
  classical
  have : Fact (Irreducible f8Poly) := ⟨irreducible_f8Poly⟩
  let L := AdjoinRoot f8Poly
  have hf8_ne : f8Poly ≠ 0 := irreducible_f8Poly.ne_zero
  let pb : PowerBasis (ZMod 2) L := AdjoinRoot.powerBasis hf8_ne
  have hpb_dim : pb.dim = 3 := by
    change f8Poly.natDegree = 3; exact natDegree_f8Poly
  have hfin_dim : FiniteDimensional (ZMod 2) L := pb.finite
  have hfin_L : Finite L := Module.finite_of_finite (ZMod 2)
  let instFinL : Fintype L := Fintype.ofFinite L
  let α : L := AdjoinRoot.root f8Poly
  have hα_rel : α ^ 3 + α + 1 = 0 := by
    have h : Polynomial.aeval α f8Poly = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [f8Poly, map_add, map_pow, map_one, Polynomial.aeval_X] at h
    exact h
  have hchar2 : ∀ z : L, z + z = 0 := fun z ↦ by
    have h2 : (2 : L) = 0 := by
      have hmap : algebraMap (ZMod 2) L (2 : ZMod 2) = (2 : L) := map_ofNat _ 2
      rw [← hmap, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc z + z = (2 : L) * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg_eq : ∀ z : L, -z = z := fun z ↦
    (eq_neg_of_add_eq_zero_left (hchar2 z)).symm
  have hα3 : α ^ 3 = α + 1 := by
    have h := eq_neg_of_add_eq_zero_left (show α ^ 3 + (α + 1) = 0 by linear_combination hα_rel)
    rwa [hneg_eq] at h
  have hpb_li : LinearIndependent (ZMod 2) (fun i : Fin 3 ↦ α ^ (i : ℕ)) := by
    have hli := pb.basis.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    let g' : Fin pb.dim → ZMod 2 := fun j ↦ g ⟨(j : ℕ), by omega⟩
    have hg' : ∑ j : Fin pb.dim, g' j • pb.basis j = 0 := by
      have heq : (∑ j : Fin pb.dim, g' j • pb.basis j) =
          ∑ k : Fin 3, g k • α ^ (k : ℕ) := by
        refine Finset.sum_nbij (fun j : Fin pb.dim ↦ (⟨(j : ℕ), by omega⟩ : Fin 3))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨(k : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ ↦ ?_)
        rw [pb.basis_eq_pow j, AdjoinRoot.powerBasis_gen hf8_ne]
      rw [heq, hg]
    exact hli g' hg' ⟨(i : ℕ), by omega⟩
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα_rel; simp at hα_rel
  have h1α_li : LinearIndependent (ZMod 2) ![1, α] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h3 : ∑ i : Fin 3, ![g 0, g 1, 0] i • α ^ (i : ℕ) = 0 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg
    have hres := Fintype.linearIndependent_iff.mp hpb_li ![g 0, g 1, 0] h3
    fin_cases s
    · exact hres 0
    · exact hres 1
  have hfin1 : ∀ i j : Fin (Fintype.card (ZMod 2) - 1), i = j := fun i j ↦ by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    omega
  let β : Fin 1 × Fin 2 → L := fun ⟨_, v⟩ ↦ if v = 0 then 1 else α
  let a : Fin (Fintype.card (ZMod 2) - 1) → L := fun _ ↦ 1
  have hβ_eq : (fun v : Fin 2 ↦ β (0, v)) = ![1, α] := by
    ext v; fin_cases v <;> simp [β]
  have hcond : MooreMSRDConditions (ZMod 2) L 2 β := by
    refine ⟨fun u ↦ ?_, fun u Γ hu hcard ↦ ?_⟩
    · fin_cases u
      rw [blockSubspace_def, hβ_eq]
      simpa [Fintype.card_fin] using finrank_span_eq_card h1α_li
    · have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hΓ0, Finset.sup_empty, inf_bot_eq]
  refine ⟨ZMod 2, L, inferInstance, inferInstance, inferInstance, inferInstance, instFinL,
    1, 2, a, β, α ^ 2, 1, α ^ 3, α,
    by decide, by decide, by decide,
    fun _ ↦ one_ne_zero,
    fun i j _ ↦ hfin1 i j,
    hcond,
    fun h ↦ pow_ne_zero 2 hα_ne (congrArg Prod.fst h),
    fun h ↦ one_ne_zero (congrArg Prod.fst h),
    fun h ↦ pow_ne_zero 2 hα_ne (congrArg Prod.fst h),
    fun h ↦ hα_ne (congrArg Prod.snd h),
    ?_, ?_⟩
  · intro τ hτ hdep i u x hx_u _ heq
    have hτ_eq : τ = α ^ 2 := by
      by_contra hne
      have hw : α ^ 2 + τ ≠ 0 := by
        intro h0
        apply hne
        have h := eq_neg_of_add_eq_zero_right h0
        rwa [hneg_eq] at h
      apply hdep
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hfac : (g 0 • (1 : L) + g 1 • α) * (α ^ 2 + τ) = 0 := by
        have hg' : g 0 • (α ^ 2 + τ * 1) + g 1 • (α ^ 3 + τ * α) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        simp only [Algebra.smul_def] at hg' ⊢
        linear_combination hg'
      have hlin : ∑ s : Fin 2, g s • ![1, α] s = 0 := by
        simpa [Fin.sum_univ_two] using (mul_eq_zero.mp hfac).resolve_right hw
      exact Fintype.linearIndependent_iff.mp h1α_li g hlin
    have hinv : -(τ⁻¹) = α ^ 2 + α + 1 := by
      rw [hneg_eq, hτ_eq]
      refine inv_eq_of_mul_eq_one_right ?_
      calc α ^ 2 * (α ^ 2 + α + 1)
          = α * α ^ 3 + α ^ 3 + α ^ 2 := by ring
        _ = α * (α + 1) + (α + 1) + α ^ 2 := by rw [hα3]
        _ = (α ^ 2 + α ^ 2) + (α + α) + 1 := by ring
        _ = 1 := by rw [hchar2 (α ^ 2), hchar2 α, add_zero, zero_add]
    fin_cases u
    rw [blockSubspace_def, hβ_eq, Submodule.mem_span_range_iff_exists_fun] at hx_u
    rcases hx_u with ⟨c, rfl⟩
    have hpow : a i * (∑ j : Fin 2, c j • ![1, α] j) ^ (Fintype.card (ZMod 2) - 1) =
        c 0 • (1 : L) + c 1 • α := by
      simp [a, Fin.sum_univ_two]
    rw [hinv, hpow] at heq
    let d : Fin 3 → ZMod 2 := ![1 - c 0, 1 - c 1, 1]
    have hrel : ∑ j : Fin 3, d j • α ^ (j : ℕ) = 0 := by
      rw [Fin.sum_univ_three]
      change (1 - c 0) • (α ^ 0) + (1 - c 1) • (α ^ 1) + (1 : ZMod 2) • (α ^ 2) = 0
      rw [pow_zero, pow_one, sub_smul, sub_smul, one_smul, one_smul, one_smul]
      linear_combination heq
    have h1 : d 2 = 0 := Fintype.linearIndependent_iff.mp hpb_li d hrel 2
    exact one_ne_zero h1
  · rw [isRankExtendedMSRD_rankDoublyExtendedCode_iff (ZMod 2) L (by decide)
      (fun _ ↦ one_ne_zero) (fun i j _ ↦ hfin1 i j) hcond]
    rintro ⟨hdet, _⟩
    exact hdet (by ring)

end CounterexampleProp3

/-! ### Part 3: Lemma 11 -/

section FieldReduction

variable (K M L : Type*) [Field K] [Field M] [Field L]
  [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]

/-- In the field-reduction setting $\beta_{(j, k)} = \gamma_j \alpha_k$ with $\alpha$ a $K$-basis
of $M$, the block subspace $\mathcal{H}_j$ equals $\gamma_j \cdot M \subseteq L$. -/
theorem blockSubspace_fieldReduction_eq [FiniteDimensional K M] {μ : ℕ}
    {α : Fin (Module.finrank K M) → M} (hα : LinearIndependent K α) (γ : Fin μ → L)
    (j : Fin μ) (x : L) :
    x ∈ blockSubspace K L (fun p : Fin μ × Fin (Module.finrank K M) ↦
      γ p.1 * algebraMap M L (α p.2)) j ↔
      ∃ c : M, x = γ j * algebraMap M L c := by
  have hspan_top : Submodule.span K (Set.range α) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    simpa [Fintype.card_fin] using finrank_span_eq_card hα
  let φ : M →ₗ[K] L :=
    { toFun := fun c ↦ γ j * algebraMap M L c
      map_add' := fun c₁ c₂ ↦ by rw [map_add, mul_add]
      map_smul' := fun k c ↦ by
        simp only [Algebra.smul_def, RingHom.id_apply, map_mul, ← IsScalarTower.algebraMap_apply]
        ring }
  have hblock_eq : blockSubspace K L
      (fun p : Fin μ × Fin (Module.finrank K M) ↦ γ p.1 * algebraMap M L (α p.2)) j =
      LinearMap.range φ := by
    rw [blockSubspace_def, ← Submodule.map_top φ, ← hspan_top, Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [hblock_eq, LinearMap.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Field-reduction generators with pairwise $M$-linearly independent multipliers $\gamma_j$
satisfy `MooreMSRDConditions K L 2`. -/
theorem mooreMSRDConditions_two_of_fieldReduction [FiniteDimensional K M] {μ : ℕ}
    {α : Fin (Module.finrank K M) → M} (hα : LinearIndependent K α)
    {γ : Fin μ → L} (hγ_ne : ∀ j, γ j ≠ 0)
    (hγ_indep : ∀ i j, i ≠ j → LinearIndependent M ![γ i, γ j]) :
    MooreMSRDConditions K L 2
      (fun p : Fin μ × Fin (Module.finrank K M) ↦ γ p.1 * algebraMap M L (α p.2)) := by
  let β : Fin μ × Fin (Module.finrank K M) → L := fun p ↦ γ p.1 * algebraMap M L (α p.2)
  have hspan_top : Submodule.span K (Set.range α) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    simpa [Fintype.card_fin] using finrank_span_eq_card hα
  refine ⟨fun j ↦ ?_, fun u Γ hu hcard ↦ ?_⟩
  · let φ : M →ₗ[K] L :=
      { toFun := fun c ↦ γ j * algebraMap M L c
        map_add' := fun c₁ c₂ ↦ by rw [map_add, mul_add]
        map_smul' := fun k c ↦ by
          simp only [Algebra.smul_def, RingHom.id_apply, map_mul, ← IsScalarTower.algebraMap_apply]
          ring }
    have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦
      (algebraMap M L).injective (mul_left_cancel₀ (hγ_ne j) h)
    have hblock_eq : blockSubspace K L β j = LinearMap.range φ := by
      rw [blockSubspace_def, ← Submodule.map_top φ, ← hspan_top, Submodule.map_span,
        ← Set.range_comp]
      rfl
    rw [hblock_eq, LinearMap.finrank_range_of_inj hφ_inj]
  · rcases Γ.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [Finset.sup_empty, inf_bot_eq]
    · have hΓ_eq : Γ = {j} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun w hw ↦
          Finset.card_le_one.mp (show Γ.card ≤ 1 by omega) w hw j hj⟩
      have huj : u ≠ j := fun h ↦ hu (h ▸ hj)
      rw [hΓ_eq, Finset.sup_singleton, eq_bot_iff]
      intro x hx
      rcases Submodule.mem_inf.mp hx with ⟨hxu, hxj⟩
      rcases (blockSubspace_fieldReduction_eq K M L hα γ u x).mp hxu with ⟨c₁, hc₁⟩
      rcases (blockSubspace_fieldReduction_eq K M L hα γ j x).mp hxj with ⟨c₂, hc₂⟩
      have hlin : ∑ s : Fin 2, ![c₁, -c₂] s • ![γ u, γ j] s = 0 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
          map_neg, neg_mul]
        rw [mul_comm (algebraMap M L c₁), mul_comm (algebraMap M L c₂), ← hc₁, ← hc₂,
          add_neg_cancel]
      have hc1_zero : c₁ = 0 :=
        Fintype.linearIndependent_iff.mp (hγ_indep u j huj) ![c₁, -c₂] hlin 0
      rw [Submodule.mem_bot, hc₁, hc1_zero, map_zero, mul_zero]

/-- Divisibility $q^r - 1 \mid q^m - 1$ for a finite-field tower $K \subseteq M \subseteq L$
with $r = [M : K]$ and $m = [L : K]$. -/
theorem pow_finrank_sub_one_dvd [Fintype K] :
    (Fintype.card K ^ Module.finrank K M - 1) ∣ (Fintype.card K ^ Module.finrank K L - 1) := by
  refine ⟨qGeomSum (Fintype.card K ^ Module.finrank K M) (Module.finrank M L), ?_⟩
  rw [mul_qGeomSum_eq_pow_sub_one
    (Nat.one_le_pow (Module.finrank K M) (Fintype.card K) Fintype.card_pos),
    ← pow_mul, Module.finrank_mul_finrank K M L]

/-- **Lemma 11** (`main.tex:471-473`): in the field-reduction setting over
$K \subseteq M \subseteq L$ with $\alpha$ a $K$-basis of $M$ and pairwise $M$-linearly
independent nonzero multipliers $\gamma_1, \ldots, \gamma_\mu \in L^*$, the subspaces
$\mathcal{H}_j = \gamma_j M$ cover $L$ if and only if $\mu = (q^m - 1) / (q^r - 1)$. -/
theorem iUnion_blockSubspace_eq_univ_iff_fieldReduction [Fintype K] [Finite M] [Finite L] {μ : ℕ}
    {α : Fin (Module.finrank K M) → M} (hα : LinearIndependent K α)
    {γ : Fin μ → L} (hγ_ne : ∀ j, γ j ≠ 0)
    (hγ_indep : ∀ i j, i ≠ j → LinearIndependent M ![γ i, γ j]) :
    (∀ x : L, ∃ j : Fin μ,
      x ∈ blockSubspace K L
        (fun p : Fin μ × Fin (Module.finrank K M) ↦ γ p.1 * algebraMap M L (α p.2)) j) ↔
      μ = (Fintype.card K ^ Module.finrank K L - 1) /
        (Fintype.card K ^ Module.finrank K M - 1) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype L := Fintype.ofFinite L
  let q := Fintype.card K
  let r := Module.finrank K M
  let m := Module.finrank K L
  let ρ := Module.finrank M L
  have hq_gt : 1 < q := Fintype.one_lt_card (α := K)
  have hr_pos : 0 < r := Module.finrank_pos (R := K) (M := M)
  have hρ_pos : 0 < ρ := Module.finrank_pos (R := M) (M := L)
  have hqr_gt : 1 < q ^ r := one_lt_pow₀ hq_gt hr_pos.ne'
  have hqr_sub_pos : 0 < q ^ r - 1 := by omega
  have hcard_M : Fintype.card M = q ^ r := Module.card_eq_pow_finrank (K := K) (V := M)
  have hcard_L : Fintype.card L = q ^ m := Module.card_eq_pow_finrank (K := K) (V := L)
  have hdvd : (q ^ r - 1) ∣ (q ^ m - 1) := pow_finrank_sub_one_dvd K M L
  have hquot_pos : 0 < (q ^ m - 1) / (q ^ r - 1) := by
    have hm_eq : m = r * ρ := (Module.finrank_mul_finrank K M L).symm
    have hmul : (q ^ r - 1) * qGeomSum (q ^ r) ρ = q ^ m - 1 := by
      rw [mul_qGeomSum_eq_pow_sub_one (by omega), ← pow_mul, ← hm_eq]
    rw [← hmul, Nat.mul_div_right _ hqr_sub_pos]
    rw [← Nat.sub_add_cancel hρ_pos, qGeomSum_succ]
    exact Nat.succ_pos _
  by_cases hμ : μ = 0
  · subst hμ
    constructor
    · intro hcov
      rcases hcov 0 with ⟨j, _⟩
      exact Fin.elim0 j
    · intro h0
      exact (hquot_pos.ne h0).elim
  · have hμ_pos : 0 < μ := Nat.pos_of_ne_zero hμ
    let β : Fin μ × Fin r → L := fun p ↦ γ p.1 * algebraMap M L (α p.2)
    let S : Fin μ → Finset L := fun j ↦
      (Finset.univ.erase (0 : M)).image fun c ↦ γ j * algebraMap M L c
    have hmem_S : ∀ (j : Fin μ) (x : L),
        x ∈ S j ↔ x ∈ blockSubspace K L β j ∧ x ≠ 0 := fun j x ↦ by
      rw [blockSubspace_fieldReduction_eq K M L hα γ j x]
      simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨c, hc0, rfl⟩
        have hmap : algebraMap M L c ≠ 0 := by simpa using (map_ne_zero (algebraMap M L)).mpr hc0
        exact ⟨⟨c, rfl⟩, mul_ne_zero (hγ_ne j) hmap⟩
      · rintro ⟨⟨c, rfl⟩, hx0⟩
        refine ⟨c, fun hc0 ↦ hx0 (by simp [hc0]), rfl⟩
    have hcard_S : ∀ j : Fin μ, (S j).card = q ^ r - 1 := fun j ↦ by
      rw [Finset.card_image_of_injective _ fun c₁ c₂ h ↦
        (algebraMap M L).injective (mul_left_cancel₀ (hγ_ne j) h),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard_M]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin μ)) S := by
      intro i _ j _ hij
      change Disjoint (S i) (S j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases (hmem_S i x).mp hxi with ⟨hxi_H, hx0⟩
      rcases (hmem_S j x).mp hxj with ⟨hxj_H, _⟩
      rcases (blockSubspace_fieldReduction_eq K M L hα γ i x).mp hxi_H with ⟨c₁, hc₁⟩
      rcases (blockSubspace_fieldReduction_eq K M L hα γ j x).mp hxj_H with ⟨c₂, hc₂⟩
      have hlin : ∑ s : Fin 2, ![c₁, -c₂] s • ![γ i, γ j] s = 0 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
          map_neg, neg_mul]
        rw [mul_comm (algebraMap M L c₁), mul_comm (algebraMap M L c₂), ← hc₁, ← hc₂,
          add_neg_cancel]
      have hc1_zero : c₁ = 0 :=
        Fintype.linearIndependent_iff.mp (hγ_indep i j hij) ![c₁, -c₂] hlin 0
      exact hx0 (by rw [hc₁, hc1_zero, map_zero, mul_zero])
    let U : Finset L := Finset.univ.biUnion S
    have hU_sub : U ⊆ Finset.univ.erase (0 : L) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
      exact Finset.mem_erase.mpr ⟨((hmem_S j x).mp hxj).2, Finset.mem_univ x⟩
    have hU_card : U.card = μ * (q ^ r - 1) := by
      rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
      simp [hcard_S]
    have hL_card : (Finset.univ.erase (0 : L)).card = q ^ m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard_L]
    constructor
    · intro hcov
      have hU_eq : U = Finset.univ.erase (0 : L) := by
        refine Finset.Subset.antisymm hU_sub fun x hx ↦ ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        rcases hcov x with ⟨j, hxj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hmem_S j x).mpr ⟨hxj, hx0⟩⟩
      have hmul : μ * (q ^ r - 1) = q ^ m - 1 := by
        rw [← hU_card, ← hL_card, hU_eq]
      rw [← hmul, Nat.mul_div_cancel _ hqr_sub_pos]
    · intro hμ_eq x
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨⟨0, hμ_pos⟩, Submodule.zero_mem _⟩
      · have hU_eq : U = Finset.univ.erase (0 : L) := by
          refine Finset.eq_of_subset_of_card_le hU_sub ?_
          rw [hU_card, hL_card, hμ_eq, Nat.div_mul_cancel hdvd]
        have hxU : x ∈ U := hU_eq.symm ▸ Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
        rcases Finset.mem_biUnion.mp hxU with ⟨j, _, hxj⟩
        exact ⟨j, ((hmem_S j x).mp hxj).1⟩

end FieldReduction

end Papers.arxiv_2212_05528
