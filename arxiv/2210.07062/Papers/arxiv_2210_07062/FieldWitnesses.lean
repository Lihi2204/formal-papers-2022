module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.RingTheory.Valuation.RankOne
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Sum-of-Squares Ultrametric Condition and Non-Archimedean Field Witnesses (`arXiv:2210.07062v1`)

This module formalizes Equation `\eqref{FU}` and the valuation-theoretic field witnesses from
Section 2 (and the Abstract) of K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and
Non-Archimedean Zauner Conjecture"* (`arXiv:2210.07062v1`):

1. **Sum-of-squares ultrametric property `\eqref{FU}`**:
   `Papers.arxiv_2210_07062.HasSumSqNormEqMax` formalizes
   $\left|\sum_{j=1}^n \lambda_j^2\right| = \max_{1 \le j \le n} |\lambda_j|^2$ for $n \ge 1$.
   We deduce $\|N\| = 1$ for all $N \ge 1$ (`norm_natCast_eq_one_of_hasSumSqNormEqMax`),
   characteristic zero (`charZero_of_hasSumSqNormEqMax`), invertibility of $m!$
   (`isUnit_factorial_of_hasSumSqNormEqMax`), and the non-Archimedean Cauchy–Schwarz inequality
   $\|\sum_{k=1}^N \lambda_k\|^2 \le \|N\| \|\sum_{k=1}^N \lambda_k^2\|$
   (`norm_sum_sq_le_of_hasSumSqNormEqMax`).
2. **Existence witness and $p$-adic counterexample**:
   We equip real formal Laurent series $\mathbb{R}(\!(X)\!)$ (`LaurentSeries ℝ`) with its
   canonical rank-one ultrametric norm, prove `HasSumSqNormEqMax (LaurentSeries ℝ)`
   (`hasSumSqNormEqMax_laurentSeries_real`), establish
   `exists_complete_nontriviallyNormedField_ultrametric_hasSumSqNormEqMax`, and prove that no
   $p$-adic field $\mathbb{Q}_p$ satisfies `\eqref{FU}` (`not_hasSumSqNormEqMax_padic`).

## Main declarations

- `Papers.arxiv_2210_07062.HasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.hasSumSqNormEqMax_iff`
- `Papers.arxiv_2210_07062.norm_natCast_eq_one_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.natCast_ne_zero_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.charZero_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.isUnit_factorial_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.norm_sum_sq_le_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.instRankOneLaurentSeriesReal`
- `Papers.arxiv_2210_07062.hasSumSqNormEqMax_laurentSeries_real`
- `Papers.arxiv_2210_07062.exists_complete_nontriviallyNormedField_ultrametric_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.not_hasSumSqNormEqMax_padic`

## Source correspondence

- Equation `\eqref{FU}` (`WELCH.tex:83-85, 136-138`):
  `Papers.arxiv_2210_07062.HasSumSqNormEqMax`.
- Existence of complete non-Archimedean fields satisfying `\eqref{FU}` (`WELCH.tex:138`):
  `Papers.arxiv_2210_07062.hasSumSqNormEqMax_laurentSeries_real`,
  `Papers.arxiv_2210_07062.exists_complete_nontriviallyNormedField_ultrametric_hasSumSqNormEqMax`.
- Non-Archimedean Cauchy–Schwarz step (`WELCH.tex:162-166`):
  `Papers.arxiv_2210_07062.norm_sum_sq_le_of_hasSumSqNormEqMax`.
-/

@[expose] public section

open scoped NNReal Valued

namespace Papers.arxiv_2210_07062

/-! ### 1. Equation (FU) and Algebraic/Ultrametric Consequences -/

section EquationFU

/-- The sum-of-squares ultrametric norm identity `\eqref{FU}`: for every $n \ge 1$ and every
$\lambda_1, \dots, \lambda_n \in \mathbb{K}$,
$\|\sum_{j=1}^n \lambda_j^2\| = \max_{1 \le j \le n} \|\lambda_j\|^2$. -/
def HasSumSqNormEqMax (K : Type*) [NormedField K] : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → K),
    ‖∑ j : Fin n, lam j ^ 2‖ =
      (Finset.univ.image fun j : Fin n ↦ ‖lam j‖ ^ 2).max'
        ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)).image _)

/-- Definitional unfolding of `HasSumSqNormEqMax`. -/
theorem hasSumSqNormEqMax_iff (K : Type*) [NormedField K] :
    HasSumSqNormEqMax K ↔
      ∀ {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → K),
        ‖∑ j : Fin n, lam j ^ 2‖ =
          (Finset.univ.image fun j : Fin n ↦ ‖lam j‖ ^ 2).max'
            ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)).image _) :=
  Iff.rfl

/-- Under `HasSumSqNormEqMax K`, every positive natural number $N \ge 1$ has norm $1$ in $K$. -/
theorem norm_natCast_eq_one_of_hasSumSqNormEqMax {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : K)‖ = 1 := by
  have h := hFU hN (fun _ : Fin N ↦ (1 : K))
  have hlhs : ‖∑ _j : Fin N, (1 : K) ^ 2‖ = ‖(N : K)‖ := by simp
  have hne : (Finset.univ.image fun _j : Fin N ↦ ‖(1 : K)‖ ^ 2).Nonempty :=
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)).image _
  have hrhs : (Finset.univ.image fun _j : Fin N ↦ ‖(1 : K)‖ ^ 2).max' hne = 1 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      simp
    · obtain ⟨j₀, hj₀⟩ := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j₀, hj₀, by simp⟩)
  linarith

/-- Under `HasSumSqNormEqMax K`, every positive natural number $N \ge 1$ is nonzero in $K$. -/
theorem natCast_ne_zero_of_hasSumSqNormEqMax {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {N : ℕ} (hN : 1 ≤ N) :
    (N : K) ≠ 0 := by
  intro h0
  have h1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hN
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Any normed field satisfying `HasSumSqNormEqMax K` has characteristic zero. -/
theorem charZero_of_hasSumSqNormEqMax {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) : CharZero K :=
  ⟨fun m n hmn ↦ by
    by_contra hne
    wlog hlt : m < n
    · exact this hFU n m hmn.symm (Ne.symm hne) (by omega)
    have hsub : ((n - m : ℕ) : K) = 0 := by
      rw [Nat.cast_sub hlt.le, hmn, sub_self]
    exact natCast_ne_zero_of_hasSumSqNormEqMax hFU (by omega : 1 ≤ n - m) hsub⟩

/-- Under `HasSumSqNormEqMax K`, every factorial $(m! : K)$ is a unit in $K$. -/
theorem isUnit_factorial_of_hasSumSqNormEqMax {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) (m : ℕ) :
    IsUnit (m.factorial : K) :=
  IsUnit.mk0 _ (natCast_ne_zero_of_hasSumSqNormEqMax hFU (Nat.factorial_pos m))

private lemma norm_sum_le_of_nonneg {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Non-Archimedean Cauchy–Schwarz inequality for finite sums under `HasSumSqNormEqMax K`:
$\|\sum_{k=1}^N \lambda_k\|^2 \le \|N\| \|\sum_{k=1}^N \lambda_k^2\|$. -/
theorem norm_sum_sq_le_of_hasSumSqNormEqMax {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) (N : ℕ) (lam : Fin N → K) :
    ‖∑ k : Fin N, lam k‖ ^ 2 ≤ ‖(N : K)‖ * ‖∑ k : Fin N, lam k ^ 2‖ := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : Fin N ↦ ‖lam k‖) hne
    have hsum_le : ‖∑ k : Fin N, lam k‖ ≤ ‖lam k₀‖ :=
      norm_sum_le_of_nonneg (norm_nonneg _) fun k _ ↦ hk₀ k (Finset.mem_univ k)
    have hsq_le : ‖∑ k : Fin N, lam k‖ ^ 2 ≤ ‖lam k₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    have hmax_le : ‖lam k₀‖ ^ 2 ≤
        (Finset.univ.image fun k : Fin N ↦ ‖lam k‖ ^ 2).max' (hne.image _) :=
      Finset.le_max' (Finset.univ.image fun k : Fin N ↦ ‖lam k‖ ^ 2) (‖lam k₀‖ ^ 2)
        (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩)
    rw [hFU hN lam, norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hN, one_mul]
    exact hsq_le.trans hmax_le

end EquationFU

/-! ### 2. Real Formal Laurent Series Witness and p-adic Counterexample -/

section FieldWitnesses

/-- The canonical rank-one valuation instance on `ℝ⸨X⸩` induced by `WithZeroMulInt.toNNReal 2`,
scoped to `Papers.arxiv_2210_07062`. -/
noncomputable scoped instance instRankOneLaurentSeriesReal :
    Valuation.RankOne (Valued.v : Valuation (LaurentSeries ℝ) (WithZero (Multiplicative ℤ))) where
  hom' := (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial :=
    ⟨HahnSeries.single (1 : ℤ) (1 : ℝ), by simp [LaurentSeries.valuation_single_zpow]⟩

private lemma norm_sum_le_max'_fin {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 1 ≤ n) (f : Fin n → K) :
    ‖∑ j : Fin n, f j‖ ≤
      (Finset.univ.image fun j : Fin n ↦ ‖f j‖).max'
        ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)).image _) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖f j‖) hne
  refine (norm_sum_le_of_nonneg (norm_nonneg _) (fun j _ ↦ hj₀ j (Finset.mem_univ j))).trans ?_
  exact Finset.le_max' (Finset.univ.image fun j : Fin n ↦ ‖f j‖) (‖f j₀‖)
    (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩)

private lemma coeff_sq_two_mul_of_coeff_lt_zero {f : LaurentSeries ℝ} {D : ℤ}
    (hf : ∀ m : ℤ, m < D → f.coeff m = 0) :
    (f ^ 2).coeff (2 * D) = (f.coeff D) ^ 2 := by
  rw [sq, HahnSeries.coeff_mul]
  have hsubset :
      Finset.antidiagonal f.isPWO_support f.isPWO_support (2 * D) ⊆ {(D, D)} := by
    intro p hp
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at hp
    rcases hp with ⟨hp1, hp2, hsum⟩
    have ha : D ≤ p.1 := not_lt.mp fun hlt ↦ hp1 (hf p.1 hlt)
    have hb : D ≤ p.2 := not_lt.mp fun hlt ↦ hp2 (hf p.2 hlt)
    have h1 : p.1 = D := by omega
    have h2 : p.2 = D := by omega
    exact Finset.mem_singleton.mpr (Prod.ext h1 h2)
  by_cases hD : f.coeff D = 0
  · have hemp : Finset.antidiagonal f.isPWO_support f.isPWO_support (2 * D) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp_eq : p = (D, D) := Finset.mem_singleton.mp (hsubset hp)
      rw [hp_eq] at hp
      simp [Finset.mem_antidiagonal, HahnSeries.mem_support, hD] at hp
    simp [hemp, hD]
  · have hmem : (D, D) ∈ Finset.antidiagonal f.isPWO_support f.isPWO_support (2 * D) := by
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
      exact ⟨hD, hD, by omega⟩
    have heq : Finset.antidiagonal f.isPWO_support f.isPWO_support (2 * D) = {(D, D)} :=
      Finset.Subset.antisymm hsubset (Finset.singleton_subset_iff.mpr hmem)
    rw [heq, Finset.sum_singleton, sq]

/-- Real formal Laurent series $\mathbb{R}(\!(X)\!)$ (`LaurentSeries ℝ`) satisfy
`HasSumSqNormEqMax`. -/
theorem hasSumSqNormEqMax_laurentSeries_real :
    HasSumSqNormEqMax (LaurentSeries ℝ) := by
  intro n hn lam
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  refine le_antisymm ((norm_sum_le_max'_fin hn (fun j ↦ lam j ^ 2)).trans_eq ?_) ?_
  · congr 1
    ext x
    simp [norm_pow]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖lam j‖) hne
  have hmax_eq :
      (Finset.univ.image fun j : Fin n ↦ ‖lam j‖ ^ 2).max' (hne.image _) = ‖lam j₀‖ ^ 2 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
    · exact Finset.le_max' (Finset.univ.image fun j : Fin n ↦ ‖lam j‖ ^ 2) (‖lam j₀‖ ^ 2)
        (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩)
  rw [hmax_eq]
  rcases eq_or_ne (lam j₀) 0 with h0 | hnz
  · simp [h0]
  · have hv0 : Valued.v (lam j₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hnz
    set D : ℤ := -WithZero.log (Valued.v (lam j₀))
    have hv_eq : Valued.v (lam j₀) = WithZero.exp (-D) := by
      dsimp only [D]
      rw [neg_neg, WithZero.exp_log hv0]
    have hcoeff_lt : ∀ j : Fin n, ∀ m : ℤ, m < D → (lam j).coeff m = 0 := by
      intro j m hm
      have hle : Valued.v (lam j) ≤ WithZero.exp (-D) := by
        rw [← hv_eq, ← Valued.toNormedField.norm_le_iff]
        exact hj₀ j (Finset.mem_univ j)
      exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℝ).mp hle m hm
    have hcoeff_D_nz : (lam j₀).coeff D ≠ 0 := by
      intro hD0
      have hle' : Valued.v (lam j₀) ≤ WithZero.exp (-(D + 1)) := by
        rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
        intro m hm
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hm) with hlt | rfl
        · exact hcoeff_lt j₀ m hlt
        · exact hD0
      rw [hv_eq] at hle'
      have hlt_exp : WithZero.exp (-(D + 1)) < WithZero.exp (-D) :=
        WithZero.exp_lt_exp.mpr (by omega)
      exact not_lt_of_ge hle' hlt_exp
    have hsum_coeff :
        (∑ j : Fin n, lam j ^ 2).coeff (2 * D) = ∑ j : Fin n, ((lam j).coeff D) ^ 2 := by
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun j _ ↦ coeff_sq_two_mul_of_coeff_lt_zero (hcoeff_lt j)
    have hsum_coeff_nz : (∑ j : Fin n, lam j ^ 2).coeff (2 * D) ≠ 0 := by
      rw [hsum_coeff]
      have hpos : 0 < ((lam j₀).coeff D) ^ 2 := sq_pos_of_ne_zero hcoeff_D_nz
      have hle_sum : ((lam j₀).coeff D) ^ 2 ≤ ∑ j : Fin n, ((lam j).coeff D) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ ((lam j).coeff D) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      linarith
    have hnot_le : ¬ (Valued.v (∑ j : Fin n, lam j ^ 2) ≤ WithZero.exp (-(2 * D + 1))) := by
      intro hle
      exact hsum_coeff_nz
        ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℝ).mp hle (2 * D) (by omega))
    have hgt : WithZero.exp (-(2 * D + 1)) < Valued.v (∑ j : Fin n, lam j ^ 2) :=
      lt_of_not_ge hnot_le
    have hsum_nz : Valued.v (∑ j : Fin n, lam j ^ 2) ≠ 0 := by
      intro h0
      rw [h0] at hgt
      exact not_lt_zero hgt
    set k : ℤ := WithZero.log (Valued.v (∑ j : Fin n, lam j ^ 2))
    have hk_eq : Valued.v (∑ j : Fin n, lam j ^ 2) = WithZero.exp k :=
      (WithZero.exp_log hsum_nz).symm
    rw [hk_eq, WithZero.exp_lt_exp] at hgt
    have hge_exp : Valued.v (lam j₀ ^ 2) ≤ Valued.v (∑ j : Fin n, lam j ^ 2) := by
      rw [hk_eq, map_pow, hv_eq, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, Nat.cast_ofNat]
      exact WithZero.exp_le_exp.mpr (by omega)
    rw [← norm_pow]
    exact Valued.toNormedField.norm_le_iff.mpr hge_exp

/-- There exists a complete, nontrivially valued non-Archimedean (ultrametric) field satisfying
Equation `\eqref{FU}` (`WELCH.tex:138`). -/
theorem exists_complete_nontriviallyNormedField_ultrametric_hasSumSqNormEqMax :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K),
      HasSumSqNormEqMax K :=
  ⟨LaurentSeries ℝ, inferInstance, inferInstance, inferInstance,
    hasSumSqNormEqMax_laurentSeries_real⟩

/-- For every prime $p$, the $p$-adic field $\mathbb{Q}_p$ does not satisfy Equation `\eqref{FU}`
(taking $\lambda_1 = \dots = \lambda_p = 1$ gives
$\|\sum_{j=1}^p 1^2\|_p = \|p\|_p = p^{-1} < 1$). -/
theorem not_hasSumSqNormEqMax_padic (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ HasSumSqNormEqMax ℚ_[p] := by
  intro hFU
  have hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).one_lt.le
  have h1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hp_pos
  rw [Padic.norm_p] at h1
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  linarith

end FieldWitnesses

end Papers.arxiv_2210_07062
