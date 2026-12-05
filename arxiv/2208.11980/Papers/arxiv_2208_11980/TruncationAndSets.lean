module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lattice Lag Sets, Index Boxes, and Admissible Truncation Functions

Formalizes the lattice index sets $\Xi_{N, \mathbf{k}}$ (`xiSet`), lag sample counts
$N_{\mathbf{k}}$ (`lagCount`), truncation boxes $\Lambda_n$ (`lambdaBox`), frequency cube
$\mathbb{T}^d$ (`torusCube`), and the asymptotic admissibility condition
`IsAdmissibleTruncation` from Lucia Falconi, Augusto Ferrante, and Mattia Zorzi,
*Mean-square consistency of the $f$-truncated $\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`),
together with the binomial bias tail estimates and concrete admissible and non-admissible benchmark
truncation sequences.

## Main declarations

- `Papers.«arxiv-2208.11980».xiSet`, `Papers.«arxiv-2208.11980».lagCount`,
  `Papers.«arxiv-2208.11980».lambdaBox`, `Papers.«arxiv-2208.11980».torusCube`,
  `Papers.«arxiv-2208.11980».IsAdmissibleTruncation`.
- `Papers.«arxiv-2208.11980».mem_xiSet_iff_both_in_box`,
  `Papers.«arxiv-2208.11980».card_xiSet_eq_prod`,
  `Papers.«arxiv-2208.11980».lagCount_neg`,
  `Papers.«arxiv-2208.11980».pow_sub_le_lagCount`,
  `Papers.«arxiv-2208.11980».one_sub_lagCount_div_le_sum_choose`,
  `Papers.«arxiv-2208.11980».tendsto_binomial_tail_zero`,
  `Papers.«arxiv-2208.11980».tendsto_binomial_sum_from_zero`,
  `Papers.«arxiv-2208.11980».card_lambdaBox`.
- `Papers.«arxiv-2208.11980».IsAdmissibleTruncation.tendsto_card_lambdaBox_sq_div_pow`,
  `Papers.«arxiv-2208.11980».IsAdmissibleTruncation.tendsto_card_lambdaBox_sq_div_sub_pow`,
  `Papers.«arxiv-2208.11980».IsAdmissibleTruncation.tendsto_lambdaBox_sum_tail_zero`,
  `Papers.«arxiv-2208.11980».IsAdmissibleTruncation.tendsto_lambdaBox_sum`,
  and `IsAdmissibleTruncation.tendsto_binomial_sum_from_zero_mul_lambdaBox_sum`.
- `Papers.«arxiv-2208.11980».isAdmissibleTruncation_natFloor_rpow`,
  `Papers.«arxiv-2208.11980».isAdmissibleTruncation_cbrt`,
  `Papers.«arxiv-2208.11980».isAdmissibleTruncation_fourthRoot`,
  `Papers.«arxiv-2208.11980».isAdmissibleTruncation_rpow_48`,
  `Papers.«arxiv-2208.11980».not_isAdmissibleTruncation_linear`,
  `Papers.«arxiv-2208.11980».not_isAdmissibleTruncation_const`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - `\eqref{eq:n}`–`\eqref{eq:limit}`, `\eqref{eq:setXi}`–`\eqref{eq:periodogram}` (`xiSet`,
    `lagCount`, `lambdaBox`, `torusCube`, `IsAdmissibleTruncation`).
  - Proof of Theorem 2 (`\label{th:cons_unbias}`, lines 579–588):
    `IsAdmissibleTruncation.tendsto_lambdaBox_sum_tail_zero`,
    `IsAdmissibleTruncation.tendsto_lambdaBox_sum`,
    `IsAdmissibleTruncation.tendsto_card_lambdaBox_sq_div_sub_pow`.
  - Proof of Theorem 3 (`\label{th:cons_bias}`, lines 655–661):
    `one_sub_lagCount_div_le_sum_choose`, `tendsto_binomial_tail_zero`,
    `tendsto_binomial_sum_from_zero`,
    `IsAdmissibleTruncation.tendsto_binomial_sum_from_zero_mul_lambdaBox_sum`,
    `IsAdmissibleTruncation.tendsto_card_lambdaBox_sq_div_pow`.
  - Subsections `\label{sec:ETFE}`, `\label{sec:NET}`, `\label{sec:RAD}` and Section
    `\label{sec:conc}`: `isAdmissibleTruncation_cbrt`, `isAdmissibleTruncation_fourthRoot`,
    `isAdmissibleTruncation_rpow_48`, `not_isAdmissibleTruncation_linear`,
    `not_isAdmissibleTruncation_const`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Lattice boxes `\Xi_{N,k}`, `\Lambda_n`, and `\mathbb{T}^d` -/

section LatticeSets

/-- Multidimensional lag index set consisting of lattice points `t : Fin d → ℤ` satisfying
`1 ≤ t j ≤ N - k j` when `0 ≤ k j` and `-k j + 1 ≤ t j ≤ N` when `k j < 0` for every
coordinate `j : Fin d`. -/
def xiSet (d N : ℕ) (k : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦
    Finset.Icc (if 0 ≤ k j then (1 : ℤ) else -k j + 1) (if 0 ≤ k j then (N : ℤ) - k j else N)

/-- Definitional unfolding of `xiSet`. -/
theorem xiSet_def (d N : ℕ) (k : Fin d → ℤ) :
    xiSet d N k = Fintype.piFinset fun j ↦
      Finset.Icc (if 0 ≤ k j then (1 : ℤ) else -k j + 1) (if 0 ≤ k j then (N : ℤ) - k j else N) :=
  rfl

/-- Coordinatewise membership characterization for `xiSet`. -/
@[simp, grind =]
theorem mem_xiSet {d N : ℕ} {k t : Fin d → ℤ} :
    t ∈ xiSet d N k ↔ ∀ j,
      (if 0 ≤ k j then (1 : ℤ) else -k j + 1) ≤ t j ∧
        t j ≤ (if 0 ≤ k j then (N : ℤ) - k j else N) := by
  simp [xiSet_def]

/-- Symmetric box membership characterization for `xiSet`: a lattice point `t` belongs to
`xiSet d N k` if and only if both `t` and `t + k` have all coordinates in `[1, N]`. -/
theorem mem_xiSet_iff_both_in_box {d N : ℕ} {k t : Fin d → ℤ} :
    t ∈ xiSet d N k ↔ (∀ j, 1 ≤ t j ∧ t j ≤ N) ∧ (∀ j, 1 ≤ t j + k j ∧ t j + k j ≤ N) := by
  rw [mem_xiSet]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := h j
      split_ifs at hj with hkj <;> omega
    · have hj := h j
      split_ifs at hj with hkj <;> omega
  · rintro ⟨ht, htk⟩ j
    have h1 := ht j
    have h2 := htk j
    split_ifs with hkj <;> omega

/-- Translating `t` by `k` places `t + k` in `xiSet d N (-k)` if and only if `t` belongs to
`xiSet d N k`. -/
theorem add_mem_xiSet_neg_iff {d N : ℕ} {k t : Fin d → ℤ} :
    t + k ∈ xiSet d N (-k) ↔ t ∈ xiSet d N k := by
  rw [mem_xiSet_iff_both_in_box, mem_xiSet_iff_both_in_box]
  simp only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_right]
  exact and_comm

/-- The cardinality of `xiSet d N k` equals the coordinatewise product `∏ j, (N - (k j).natAbs)`
(with truncated natural subtraction). -/
theorem card_xiSet_eq_prod (d N : ℕ) (k : Fin d → ℤ) :
    (xiSet d N k).card = ∏ j : Fin d, (N - (k j).natAbs) := by
  rw [xiSet_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  by_cases hkj : 0 ≤ k j
  · simp only [hkj, ↓reduceIte]
    have habs : ((k j).natAbs : ℤ) = k j := Int.natAbs_of_nonneg hkj
    omega
  · simp only [hkj, ↓reduceIte]
    have habs : ((k j).natAbs : ℤ) = -k j := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hkj)
    omega

/-- Number of lattice index pairs `(xiSet d N k).card` available at sample size `N` and lag `k`. -/
def lagCount (d N : ℕ) (k : Fin d → ℤ) : ℕ := (xiSet d N k).card

/-- Definitional unfolding of `lagCount`. -/
theorem lagCount_def (d N : ℕ) (k : Fin d → ℤ) :
    lagCount d N k = (xiSet d N k).card := rfl

/-- Product formula `lagCount d N k = ∏ j, (N - (k j).natAbs)` (with truncated natural
subtraction). -/
theorem lagCount_eq_prod (d N : ℕ) (k : Fin d → ℤ) :
    lagCount d N k = ∏ j : Fin d, (N - (k j).natAbs) :=
  card_xiSet_eq_prod d N k

/-- At zero lag `k = 0`, `lagCount d N 0 = N ^ d`. -/
@[simp, grind =]
theorem lagCount_zero (d N : ℕ) : lagCount d N 0 = N ^ d := by
  simp [lagCount_eq_prod]

/-- Symmetry of `lagCount` under lag negation: `lagCount d N (-k) = lagCount d N k`. -/
@[simp, grind =]
theorem lagCount_neg (d N : ℕ) (k : Fin d → ℤ) :
    lagCount d N (-k) = lagCount d N k := by
  simp [lagCount_eq_prod, Int.natAbs_neg]

/-- Uniform upper bound `lagCount d N k ≤ N ^ d` for every lag `k`. -/
theorem lagCount_le_pow (d N : ℕ) (k : Fin d → ℤ) :
    lagCount d N k ≤ N ^ d := by
  rw [lagCount_eq_prod, show N ^ d = ∏ _j : Fin d, N by simp]
  exact Finset.prod_le_prod (s := Finset.univ)
    (fun j _ ↦ Nat.sub_le N (k j).natAbs)

/-- Symmetric integer hypercube of lags `k : Fin d → ℤ` satisfying `-n ≤ k j ≤ n` in every
coordinate `j : Fin d`. -/
def lambdaBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional unfolding of `lambdaBox`. -/
theorem lambdaBox_def (d n : ℕ) :
    lambdaBox d n = Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership characterization for `lambdaBox`. -/
@[simp, grind =]
theorem mem_lambdaBox {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ lambdaBox d n ↔ ∀ j, -(n : ℤ) ≤ k j ∧ k j ≤ (n : ℤ) := by
  simp [lambdaBox_def]

/-- Equivalent `natAbs` membership characterization for `lambdaBox`. -/
theorem mem_lambdaBox_iff_natAbs {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ lambdaBox d n ↔ ∀ j, (k j).natAbs ≤ n := by
  rw [mem_lambdaBox]
  exact forall_congr' fun j ↦ by omega

/-- Negation invariance of `lambdaBox d n`: `-k ∈ lambdaBox d n ↔ k ∈ lambdaBox d n`. -/
@[grind =]
theorem neg_mem_lambdaBox_iff {d n : ℕ} {k : Fin d → ℤ} :
    -k ∈ lambdaBox d n ↔ k ∈ lambdaBox d n := by
  rw [mem_lambdaBox_iff_natAbs, mem_lambdaBox_iff_natAbs]
  simp only [Pi.neg_apply, Int.natAbs_neg]

/-- Monotonicity of `lambdaBox d` with respect to the truncation radius: if `m ≤ n`, then
`lambdaBox d m ⊆ lambdaBox d n`. -/
theorem lambdaBox_mono {d m n : ℕ} (hmn : m ≤ n) :
    lambdaBox d m ⊆ lambdaBox d n := by
  intro k hk
  rw [mem_lambdaBox_iff_natAbs] at hk ⊢
  exact fun j ↦ (hk j).trans hmn

/-- Exact cardinality of the symmetric integer hypercube:
`(lambdaBox d n).card = (2 * n + 1) ^ d`. -/
@[simp, grind =]
theorem card_lambdaBox (d n : ℕ) :
    (lambdaBox d n).card = (2 * n + 1) ^ d := by
  rw [lambdaBox_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h1]

/-- Uniform lower bound `(N - n) ^ d ≤ lagCount d N k` for every lag `k ∈ lambdaBox d n`. -/
theorem pow_sub_le_lagCount {d N n : ℕ} {k : Fin d → ℤ} (hk : k ∈ lambdaBox d n) :
    (N - n) ^ d ≤ lagCount d N k := by
  rw [mem_lambdaBox_iff_natAbs] at hk
  rw [lagCount_eq_prod, show (N - n) ^ d = ∏ _j : Fin d, (N - n) by simp]
  exact Finset.prod_le_prod (s := Finset.univ) fun j _ ↦ Nat.sub_le_sub_left (hk j) N

/-- Strict positivity `0 < lagCount d N k` whenever `k ∈ lambdaBox d n` and `n < N`. -/
theorem lagCount_pos {d N n : ℕ} {k : Fin d → ℤ} (hk : k ∈ lambdaBox d n) (hnN : n < N) :
    0 < lagCount d N k :=
  lt_of_lt_of_le (pow_pos (Nat.sub_pos_of_lt hnN) d) (pow_sub_le_lagCount hk)

/-- The `d`-dimensional frequency cube `[0, 2π)^d` in `Fin d → ℝ`. -/
noncomputable def torusCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) (2 * Real.pi)

/-- Definitional unfolding of `torusCube`. -/
theorem torusCube_def (d : ℕ) :
    torusCube d = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) (2 * Real.pi) := rfl

/-- Membership characterization for `torusCube`. -/
@[simp, grind =]
theorem mem_torusCube {d : ℕ} {θ : Fin d → ℝ} :
    θ ∈ torusCube d ↔ ∀ j, 0 ≤ θ j ∧ θ j < 2 * Real.pi := by
  simp [torusCube_def]

end LatticeSets

/-! ### 2. Binomial tail estimate and admissible truncation functions -/

section Truncation

/-- Binomial upper bound on the relative sample-count deficit: for `0 < N`, `n ≤ N`, and
`k ∈ lambdaBox d n`, `1 - lagCount d N k / N ^ d ≤ ∑ j ∈ Icc 1 d, C(d, j) * (n / N) ^ j`. -/
theorem one_sub_lagCount_div_le_sum_choose {d N n : ℕ} (hN : 0 < N) (hnN : n ≤ N)
    {k : Fin d → ℤ} (hk : k ∈ lambdaBox d n) :
    1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d ≤
      ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * ((n : ℝ) / (N : ℝ)) ^ j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set x : ℝ := (n : ℝ) / (N : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hnN) hN_pos.le
  have hpow_le : (1 - x) ^ d ≤ (lagCount d N k : ℝ) / (N : ℝ) ^ d := by
    have hnat := pow_sub_le_lagCount (N := N) hk
    have hcast : ((N - n : ℕ) : ℝ) ^ d ≤ (lagCount d N k : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hnN
    rw [hsub] at hcast
    have h1x : 1 - x = ((N : ℝ) - (n : ℝ)) / (N : ℝ) := by
      dsimp [x]
      field_simp [hN_pos.ne']
    rw [h1x, div_pow]
    exact div_le_div_of_nonneg_right hcast (by positivity)
  have hbinom : 1 - (1 - x) ^ d =
      ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * (1 - x) ^ (d - j) * x ^ j := by
    have hsum := add_pow x (1 - x) d
    have h1 : (x + (1 - x) : ℝ) ^ d = 1 := by ring_nf
    rw [h1] at hsum
    rcases d with _ | d
    · simp
    · rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
        pow_zero, one_mul, mul_one, Nat.sub_zero] at hsum
      have heq : ∑ j ∈ Finset.range (d + 1),
          x ^ (j + 1) * (1 - x) ^ (d + 1 - (j + 1)) * (Nat.choose (d + 1) (j + 1) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (d + 1),
            (Nat.choose (d + 1) j : ℝ) * (1 - x) ^ (d + 1 - j) * x ^ j := by
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hj⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hb; omega), by
            have := Finset.mem_Icc.mp hb; omega⟩)
          (fun j _ ↦ by ring)
      linarith
  have hterm : ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * (1 - x) ^ (d - j) * x ^ j ≤
      ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * x ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow1 : (1 - x) ^ (d - j) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul : (Nat.choose d j : ℝ) * (1 - x) ^ (d - j) ≤ (Nat.choose d j : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hx0 j)
  linarith

/-- For any dimension `d : ℕ` and sequence `f : ℕ → ℕ` with `(f N : ℝ) / N → 0` as `N → ∞`, the
positive-index binomial sum `∑ j ∈ Icc 1 d, C(d, j) * (f N / N) ^ j` tends to `0`. -/
theorem tendsto_binomial_tail_zero (d : ℕ) {f : ℕ → ℕ}
    (hf : Tendsto (fun N ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.Icc 1 d,
      (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j) atTop (𝓝 0) := by
  have hterm : ∀ j ∈ Finset.Icc 1 d,
      Tendsto (fun N ↦ (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j) atTop (𝓝 0) := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hpow : Tendsto (fun N ↦ ((f N : ℝ) / (N : ℝ)) ^ j) atTop (𝓝 ((0 : ℝ) ^ j)) :=
      hf.pow j
    rw [zero_pow hj_pos.ne'] at hpow
    simpa only [mul_zero] using hpow.const_mul (Nat.choose d j : ℝ)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 1 d) hterm

/-- For any dimension `d : ℕ` and sequence `f : ℕ → ℕ` with `(f N : ℝ) / N → 0` as `N → ∞`, the
full binomial sum starting at `j = 0`, `∑ j ∈ Icc 0 d, C(d, j) * (f N / N) ^ j`, tends to `1`
rather than `0`. -/
theorem tendsto_binomial_sum_from_zero (d : ℕ) {f : ℕ → ℕ}
    (hf : Tendsto (fun N ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.Icc 0 d,
      (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j) atTop (𝓝 1) := by
  have hIcc : Finset.Icc 0 d = insert 0 (Finset.Icc 1 d) := by
    ext j
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
    omega
  have hsplit : ∀ N : ℕ,
      ∑ j ∈ Finset.Icc 0 d, (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j =
        1 + ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j := by
    intro N
    rw [hIcc, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  simp_rw [hsplit]
  simpa only [add_zero] using tendsto_const_nhds.add (tendsto_binomial_tail_zero d hf)

/-- Asymptotic admissibility of a periodogram truncation sequence `f : ℕ → ℕ`: `(f N : ℝ) → ∞`
and `(f N : ℝ) ^ 2 / N → 0` as `N → ∞`. -/
def IsAdmissibleTruncation (f : ℕ → ℕ) : Prop :=
  Tendsto (fun N ↦ (f N : ℝ)) atTop atTop ∧
    Tendsto (fun N ↦ (f N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `IsAdmissibleTruncation`. -/
theorem isAdmissibleTruncation_def (f : ℕ → ℕ) :
    IsAdmissibleTruncation f =
      (Tendsto (fun N ↦ (f N : ℝ)) atTop atTop ∧
        Tendsto (fun N ↦ (f N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0)) := rfl

/-- Characterization of `IsAdmissibleTruncation`. -/
@[simp, grind =]
theorem isAdmissibleTruncation_iff {f : ℕ → ℕ} :
    IsAdmissibleTruncation f ↔
      Tendsto (fun N ↦ (f N : ℝ)) atTop atTop ∧
        Tendsto (fun N ↦ (f N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0) := Iff.rfl

namespace IsAdmissibleTruncation

/-- An admissible truncation sequence diverges to infinity: `(f N : ℝ) → ∞` as `N → ∞`. -/
theorem tendsto_atTop {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    Tendsto (fun N ↦ (f N : ℝ)) atTop atTop := hf.1

/-- For an admissible truncation sequence, `(f N : ℝ) ^ 2 / N → 0` as `N → ∞`. -/
theorem tendsto_sq_div {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    Tendsto (fun N ↦ (f N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0) := hf.2

/-- For an admissible truncation sequence, `(f N : ℝ) / N → 0` as `N → ∞`. -/
theorem tendsto_div_zero {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    Tendsto (fun N ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hev_ge1 : ∀ᶠ N in atTop, (1 : ℝ) ≤ (f N : ℝ) :=
    hf.1.eventually_ge_atTop 1
  have hev_pos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.2 ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [hev_ge1, hev_pos] with N h1 _
    have hsq : (f N : ℝ) ≤ (f N : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg N)

/-- An admissible truncation sequence eventually satisfies `f N < N` for all sufficiently large
`N`. -/
theorem eventually_lt {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    ∀ᶠ N in atTop, f N < N := by
  have hlt := hf.tendsto_div_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlt, eventually_gt_atTop 0] with N hdiv hpos
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpos
  exact_mod_cast (div_lt_one hN).mp hdiv

/-- For an admissible truncation sequence `f` and positive dimension `0 < d`,
`(2 * f N + 1) ^ (2 * d) / N ^ d → 0` as `N → ∞`. -/
theorem tendsto_card_lambdaBox_sq_div_pow {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N ↦ ((2 * (f N : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ ((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) atTop (𝓝 0) := by
    have hrew : ∀ N : ℕ, ((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ) =
        4 * ((f N : ℝ) ^ 2 / (N : ℝ)) + 4 * ((f N : ℝ) / (N : ℝ)) + (N : ℝ)⁻¹ := fun N ↦ by
      ring
    simp_rw [hrew]
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using ((hf.tendsto_sq_div.const_mul 4).add
      (hf.tendsto_div_zero.const_mul 4)).add hinv
  have hpow : Tendsto (fun N ↦ (((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) ^ d) atTop (𝓝 ((0 : ℝ) ^ d)) :=
    h1.pow d
  rw [zero_pow hd.ne'] at hpow
  refine hpow.congr fun N ↦ ?_
  rw [div_pow, ← pow_mul, mul_comm 2 d]

/-- For an admissible truncation sequence `f` and positive dimension `0 < d`,
`(2 * f N + 1) ^ (2 * d) / (N - f N) ^ d → 0` as `N → ∞`. -/
theorem tendsto_card_lambdaBox_sq_div_sub_pow {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N ↦ ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d)
      atTop (𝓝 0) := by
  have hhalf : ∀ᶠ N : ℕ in atTop, (f N : ℝ) / (N : ℝ) ≤ (1 / 2 : ℝ) :=
    (hf.tendsto_div_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ le_of_lt h
  have hbound : ∀ᶠ N in atTop,
      ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d ≤
        (2 : ℝ) ^ d * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) := by
    filter_upwards [hhalf, eventually_gt_atTop 0] with N hdiv hpos
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpos
    have hfn : (f N : ℝ) ≤ (N : ℝ) / 2 := by
      have := (div_le_iff₀ hN).mp hdiv
      linarith
    have hsub : (N : ℝ) / 2 ≤ (N : ℝ) - (f N : ℝ) := by linarith
    have hpow : ((N : ℝ) / 2) ^ d ≤ ((N : ℝ) - (f N : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hsub d
    have hdiv_le : ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d ≤
        ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) / 2) ^ d :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    calc ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d
        ≤ ((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) / 2) ^ d := hdiv_le
      _ = (2 : ℝ) ^ d * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) := by
          rw [div_pow]; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hf.tendsto_card_lambdaBox_sq_div_pow hd).const_mul ((2 : ℝ) ^ d))
    ?_ hbound
  filter_upwards [hf.eventually_lt] with N hlt
  have hsub_pos : (0 : ℝ) < (N : ℝ) - (f N : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  positivity

private lemma tsum_compl_lambdaBox_eq {d M : ℕ} (a : (Fin d → ℤ) → ℝ) :
    (∑' k : ((lambdaBox d M : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), a k) =
      ∑' k : Fin d → ℤ, if k ∈ lambdaBox d M then 0 else a k := by
  rw [← tsum_subtype_eq_of_support_subset (s := ((lambdaBox d M : Set (Fin d → ℤ))ᶜ))]
  · refine tsum_congr fun k ↦ ?_
    have hnk : k.1 ∉ lambdaBox d M := k.2
    simp [hnk]
  · intro k hk
    simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hk ⊢
    intro hmem
    exact hk (by simp [hmem])

/-- For an admissible truncation sequence `f` and any summable nonnegative lattice family
`a : (Fin d → ℤ) → ℝ`, the tail series outside `lambdaBox d (f N)` tends to `0` as `N → ∞`. -/
theorem tendsto_lambdaBox_sum_tail_zero {d : ℕ} {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {a : (Fin d → ℤ) → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Tendsto (fun N ↦ ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else a k)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhas : HasSum a (∑' k, a k) := ha_sum.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (ε / 2) (half_pos hε))
  let M : ℕ := s.sup fun k : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  have hs_sub : s ⊆ lambdaBox d M := by
    intro k hk
    rw [mem_lambdaBox_iff_natAbs]
    intro j
    have h1 : (k j).natAbs ≤ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs :=
      Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) ≤ M :=
      Finset.le_sup (f := fun m : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (m i).natAbs) hk
    exact h1.trans h2
  have hM_bound : ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d M then 0 else a k) < ε := by
    have hsplit := ha_sum.sum_add_tsum_compl (s := lambdaBox d M)
    rw [tsum_compl_lambdaBox_eq] at hsplit
    have hlt := hs (lambdaBox d M) hs_sub
    rw [Real.dist_eq] at hlt
    have hdiff : ∑' (k : Fin d → ℤ), a k - ∑ k ∈ lambdaBox d M, a k < ε / 2 :=
      (le_abs_self _).trans_lt (abs_sub_comm (∑ k ∈ lambdaBox d M, a k) _ ▸ hlt)
    linarith
  filter_upwards [hf.tendsto_atTop.eventually_ge_atTop (M : ℝ)] with N hNM
  have hMN : M ≤ f N := Nat.cast_le.mp hNM
  have hsub : lambdaBox d M ⊆ lambdaBox d (f N) := lambdaBox_mono hMN
  have htail_le : ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d (f N) then 0 else a k) ≤
      ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d M then 0 else a k) := by
    have h1 : Summable fun k : Fin d → ℤ ↦ if k ∈ lambdaBox d (f N) then 0 else a k :=
      ha_sum.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
        (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
    have h2 : Summable fun k : Fin d → ℤ ↦ if k ∈ lambdaBox d M then 0 else a k :=
      ha_sum.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
        (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
    refine h1.tsum_le_tsum (fun k ↦ ?_) h2
    by_cases hfn : k ∈ lambdaBox d (f N) <;> by_cases hMmem : k ∈ lambdaBox d M
    · simp [hfn, hMmem]
    · simp [hfn, hMmem, ha_nonneg k]
    · exact absurd (hsub hMmem) hfn
    · simp [hfn, hMmem]
  have htail_nn : 0 ≤ ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else a k :=
    tsum_nonneg fun k ↦ by split_ifs <;> simp [ha_nonneg k]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn]
  exact htail_le.trans_lt hM_bound

/-- For an admissible truncation sequence `f` and any summable nonnegative lattice family
`a : (Fin d → ℤ) → ℝ`, the finite box sums `∑ k ∈ lambdaBox d (f N), a k` converge to the full
series `∑' k, a k` as `N → ∞`. -/
theorem tendsto_lambdaBox_sum {d : ℕ} {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {a : (Fin d → ℤ) → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Tendsto (fun N ↦ ∑ k ∈ lambdaBox d (f N), a k) atTop (𝓝 (∑' k, a k)) := by
  have hrew : ∀ N : ℕ, ∑ k ∈ lambdaBox d (f N), a k =
      (∑' k, a k) - ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else a k := by
    intro N
    have hsplit := ha_sum.sum_add_tsum_compl (s := lambdaBox d (f N))
    rw [tsum_compl_lambdaBox_eq] at hsplit
    linarith
  simp_rw [hrew]
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (hf.tendsto_lambdaBox_sum_tail_zero ha_nonneg ha_sum)

/-- For an admissible truncation sequence `f` and any summable nonnegative lattice family
`a : (Fin d → ℤ) → ℝ`, multiplying the full binomial sum from `j = 0` by the truncated box sum
`∑ k ∈ lambdaBox d (f N), a k` converges to the full series `∑' k, a k` (hence is nonzero
whenever `0 < ∑' k, a k`). -/
theorem tendsto_binomial_sum_from_zero_mul_lambdaBox_sum {d : ℕ} {f : ℕ → ℕ}
    (hf : IsAdmissibleTruncation f) {a : (Fin d → ℤ) → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Tendsto (fun N ↦ (∑ j ∈ Finset.Icc 0 d, (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j) *
      ∑ k ∈ lambdaBox d (f N), a k) atTop (𝓝 (∑' k, a k)) := by
  simpa only [one_mul] using
    (tendsto_binomial_sum_from_zero d hf.tendsto_div_zero).mul
      (hf.tendsto_lambdaBox_sum ha_nonneg ha_sum)

end IsAdmissibleTruncation

/-- Power-law truncation `N ↦ ⌊(N : ℝ) ^ α⌋₊` is admissible whenever `0 < α` and `α < 1 / 2`. -/
theorem isAdmissibleTruncation_natFloor_rpow {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    IsAdmissibleTruncation (fun N ↦ Nat.floor ((N : ℝ) ^ α)) := by
  refine ⟨?_, ?_⟩
  · have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun N ↦ ?_) (hrpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ α)
    linarith
  · have hpos : 0 < 1 - 2 * α := by linarith
    have hpow0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - 2 * α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
    · filter_upwards with N
      positivity
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hfl : (Nat.floor ((N : ℝ) ^ α) : ℝ) ≤ (N : ℝ) ^ α :=
        Nat.floor_le (by positivity)
      have hsq : (Nat.floor ((N : ℝ) ^ α) : ℝ) ^ 2 ≤ ((N : ℝ) ^ α) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      have h2a : ((N : ℝ) ^ α) ^ 2 / (N : ℝ) = (N : ℝ) ^ (-(1 - 2 * α)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat,
          mul_comm α 2, show -(1 - 2 * α) = 2 * α - 1 by ring, Real.rpow_sub hN_pos,
          Real.rpow_one]
      exact (div_le_div_of_nonneg_right hsq hN_pos.le).trans_eq h2a

/-- Cube-root truncation `N ↦ ⌊(N : ℝ) ^ (1 / 3)⌋₊` is an admissible truncation sequence. -/
theorem isAdmissibleTruncation_cbrt :
    IsAdmissibleTruncation (fun N ↦ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) :=
  isAdmissibleTruncation_natFloor_rpow (by norm_num) (by norm_num)

/-- Fourth-root truncation `N ↦ ⌊(N : ℝ) ^ (1 / 4)⌋₊` is an admissible truncation sequence. -/
theorem isAdmissibleTruncation_fourthRoot :
    IsAdmissibleTruncation (fun N ↦ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))) :=
  isAdmissibleTruncation_natFloor_rpow (by norm_num) (by norm_num)

/-- Power-law truncation `N ↦ ⌊(N : ℝ) ^ (48 / 100)⌋₊` is an admissible truncation sequence. -/
theorem isAdmissibleTruncation_rpow_48 :
    IsAdmissibleTruncation (fun N ↦ Nat.floor ((N : ℝ) ^ ((48 : ℝ) / 100))) :=
  isAdmissibleTruncation_natFloor_rpow (by norm_num) (by norm_num)

/-- Linear truncation `N ↦ ⌊c * N⌋₊` with `0 < c` is not an admissible truncation sequence,
since `⌊c * N⌋₊ ^ 2 / N` does not converge to `0`. -/
theorem not_isAdmissibleTruncation_linear {c : ℝ} (hc : 0 < c) :
    ¬ IsAdmissibleTruncation (fun N ↦ Nat.floor (c * (N : ℝ))) := by
  intro h
  have h1 : ∀ᶠ N : ℕ in atTop, (Nat.floor (c * (N : ℝ)) : ℝ) ^ 2 / (N : ℝ) < (1 : ℝ) :=
    h.tendsto_sq_div.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ N : ℕ in atTop, max (2 / c) (4 / c ^ 2) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / c) (4 / c ^ 2))
  obtain ⟨N, hN1, hN2, hNpos⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN_ge1 : 2 / c ≤ (N : ℝ) := (le_max_left _ _).trans hN2
  have hN_ge2 : 4 / c ^ 2 ≤ (N : ℝ) := (le_max_right _ _).trans hN2
  have hcN : 2 ≤ c * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN_ge1 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hfl : c * (N : ℝ) - 1 < (Nat.floor (c * (N : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor (c * (N : ℝ))
  have hge : c * (N : ℝ) / 2 ≤ (Nat.floor (c * (N : ℝ)) : ℝ) := by linarith
  have hsq : (c * (N : ℝ) / 2) ^ 2 / (N : ℝ) ≤
      (Nat.floor (c * (N : ℝ)) : ℝ) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hge 2) hN_pos.le
  have hc2N : 4 ≤ c ^ 2 * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN_ge2 (sq_nonneg c)
    rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')] at this
  have hge1 : 1 ≤ (c * (N : ℝ) / 2) ^ 2 / (N : ℝ) := by
    have heq : (c * (N : ℝ) / 2) ^ 2 / (N : ℝ) = (c ^ 2 * (N : ℝ)) / 4 := by
      field_simp [hN_pos.ne']
      norm_num
    rw [heq]
    linarith
  linarith

/-- Any constant truncation sequence `N ↦ c` is not an admissible truncation sequence, since it
does not diverge to infinity. -/
theorem not_isAdmissibleTruncation_const (c : ℕ) :
    ¬ IsAdmissibleTruncation (fun _ ↦ c) := by
  intro h
  obtain ⟨N, hN⟩ := (h.tendsto_atTop.eventually_ge_atTop ((c : ℝ) + 1)).exists
  linarith

end Truncation

end Papers.arxiv_2208_11980
