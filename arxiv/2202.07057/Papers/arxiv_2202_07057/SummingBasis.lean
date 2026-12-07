module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnconditionalBasisRigidity.Subsymmetric

import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Module.Bases.Basic
import TauCeti.Analysis.Normed.Module.Bases.Unconditional

/-!
# The Summing Basis of `C₀(ℕ, 𝕜)`

This module formalizes Remark 2.4 and the unnumbered Example of P. G. Casazza, *Bases equivalent
to the unit vector basis of $c_0$ or $\ell_p$* (`arXiv:2202.07057v1`, Section 2):
1. **The summing basis (`main.tex:284-291`)**: `summingBasis 𝕜 i` in `C₀(ℕ, 𝕜)`, given in 0-based
   indexing by `n ↦ if n ≤ i then 1 else 0`, with unit norm `‖summingBasis 𝕜 i‖ = 1`.
2. **Coordinate and norm formulas (`main.tex:293-297`)**:
   `(∑ i ∈ Finset.range N, a i • summingBasis 𝕜 i) n` equals `∑ i ∈ Finset.Ico n N, a i` for
   `n < N` and `0` otherwise, with sup-norm `sup_{n < N} ‖∑ i ∈ Finset.Ico n N, a i‖`.
3. **Failure of unconditionality (`main.tex:281`)**: `summingBasis_not_unconditional`, showing that
   `summingBasis 𝕜` cannot be realized as an `UnconditionalSchauderBasis ℕ 𝕜 C₀(ℕ, 𝕜)` via the
   alternating sign vectors `∑ i < 2 * N, (-1)^i • summingBasis 𝕜 i` of norm `1`.
4. **Every subsequence is `1`-complemented (`main.tex:298-307`)**: `summingSubseqProj 𝕜 φ hφ` and
   `summingBasis_subseq_isOneComplemented`, constructing an explicit norm-1 continuous linear
   projection onto the closed linear span of `{summingBasis 𝕜 (φ k) | k ∈ ℕ}` for every strictly
   increasing sequence `φ : ℕ → ℕ`.

## Main declarations

- `Papers.arxiv_2202_07057.summingBasis`, `Papers.arxiv_2202_07057.summingBasis_apply`,
  `Papers.arxiv_2202_07057.norm_summingBasis`
- `Papers.arxiv_2202_07057.sum_smul_summingBasis_apply`,
  `Papers.arxiv_2202_07057.norm_sum_smul_summingBasis`
- `Papers.arxiv_2202_07057.summingBasis_not_unconditional`
- `Papers.arxiv_2202_07057.summingSubseqIdx`,
  `Papers.arxiv_2202_07057.summingSubseqProj`,
  `Papers.arxiv_2202_07057.summingSubseqProj_apply`,
  `Papers.arxiv_2202_07057.norm_summingSubseqProj_le`,
  `Papers.arxiv_2202_07057.summingSubseqProj_comp_self`,
  `Papers.arxiv_2202_07057.summingSubseqProj_summingBasis`,
  `Papers.arxiv_2202_07057.range_summingSubseqProj`,
  `Papers.arxiv_2202_07057.summingBasis_subseq_isOneComplemented`

## Source correspondence

Corresponds to `main.tex`:
- Remark 2.4 at `main.tex:279-282`: `summingBasis_not_unconditional`.
- Unnumbered Example at `main.tex:283-307`: `summingBasis`, `sum_smul_summingBasis_apply`,
  `norm_sum_smul_summingBasis`, `summingSubseqProj`, `summingBasis_subseq_isOneComplemented`.
-/

namespace Papers.arxiv_2202_07057

open Filter Topology
open scoped ZeroAtInfty

public section

section SummingBasisDef

private lemma tendsto_summingBasis_cofinite (𝕜 : Type*) [RCLike 𝕜] (i : ℕ) :
    Tendsto (fun n : ℕ ↦ if n ≤ i then (1 : 𝕜) else 0) cofinite (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Set.finite_Iic i).compl_mem_cofinite] with n hn
  have hni : ¬ n ≤ i := by simpa [Set.mem_Iic] using hn
  simp [hni]

/-- The `i`-th element of the summing basis of `C₀(ℕ, 𝕜)`, taking value `1` on `{0, …, i}` and `0`
on `{i + 1, i + 2, …}` (`main.tex:284-291`). -/
def summingBasis (𝕜 : Type*) [RCLike 𝕜] (i : ℕ) : C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n : ℕ ↦ if n ≤ i then (1 : 𝕜) else 0)
    (tendsto_summingBasis_cofinite 𝕜 i)

@[simp]
theorem summingBasis_apply (𝕜 : Type*) [RCLike 𝕜] (i n : ℕ) :
    summingBasis 𝕜 i n = if n ≤ i then (1 : 𝕜) else 0 := by
  simp [summingBasis, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Every element of the summing basis has sup-norm `1` in `C₀(ℕ, 𝕜)`. -/
theorem norm_summingBasis (𝕜 : Type*) [RCLike 𝕜] (i : ℕ) :
    ‖summingBasis 𝕜 i‖ = 1 := by
  apply le_antisymm
  · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro n
    rw [summingBasis_apply]
    split_ifs <;> simp
  · calc (1 : ℝ) = ‖(1 : 𝕜)‖ := by simp
      _ = ‖summingBasis 𝕜 i 0‖ := by simp [summingBasis_apply]
      _ ≤ ‖summingBasis 𝕜 i‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ 0

end SummingBasisDef

section CoordinateAndNorm

/-- Coordinate formula for finite linear combinations of the summing basis (`main.tex:293-295`):
the `n`-th coordinate of `∑ i < N, a i • x_i` is the tail sum `∑_{i = n}^{N - 1} a i` for `n < N`
and `0` for `n ≥ N`. -/
theorem sum_smul_summingBasis_apply (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ Finset.range N, a i • summingBasis 𝕜 i) n =
      if n < N then ∑ i ∈ Finset.Ico n N, a i else 0 := by
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, summingBasis_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · have hfilter : (Finset.range N).filter (fun i ↦ n ≤ i) = Finset.Ico n N := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilter]
  · apply Finset.sum_eq_zero
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hni : ¬ n ≤ i := by omega
    simp [hni]

/-- Exact `C₀(ℕ, 𝕜)` norm formula for finite linear combinations of the summing basis
(`main.tex:296-297`): `‖∑ i < N, a i • x_i‖ = max_{n < N} ‖∑_{i = n}^{N - 1} a i‖` for `N ≥ 1`. -/
theorem norm_sum_smul_summingBasis (𝕜 : Type*) [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N) (a : ℕ → 𝕜) :
    ‖∑ i ∈ Finset.range N, a i • summingBasis 𝕜 i‖ =
      (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun n ↦ ‖∑ i ∈ Finset.Ico n N, a i‖) := by
  let hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let M : ℝ := (Finset.range N).sup' hne (fun n ↦ ‖∑ i ∈ Finset.Ico n N, a i‖)
  have hM : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun n ↦ ‖∑ i ∈ Finset.Ico n N, a i‖)
      (Finset.mem_range.mpr (by omega : 0 < N)))
  apply le_antisymm
  · rw [ZeroAtInftyContinuousMap.norm_le hM]
    intro n
    rw [sum_smul_summingBasis_apply]
    split_ifs with hn
    · exact Finset.le_sup' (fun k ↦ ‖∑ i ∈ Finset.Ico k N, a i‖) (Finset.mem_range.mpr hn)
    · simp [hM]
  · apply Finset.sup'_le
    intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    calc ‖∑ i ∈ Finset.Ico n N, a i‖
        = ‖(∑ i ∈ Finset.range N, a i • summingBasis 𝕜 i) n‖ := by
          rw [sum_smul_summingBasis_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnN h]
      _ ≤ ‖∑ i ∈ Finset.range N, a i • summingBasis 𝕜 i‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm _ n

end CoordinateAndNorm

section NotUnconditional

private lemma sum_neg_one_pow_Ico_eq (𝕜 : Type*) [Ring 𝕜] {n m : ℕ} (hnm : n ≤ m) :
    ∑ i ∈ Finset.Ico n m, (-1 : 𝕜) ^ i = if Even (m - n) then 0 else (-1 : 𝕜) ^ n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ih]
    by_cases hev : Even (m - n)
    · have hnot : ¬ Even (m + 1 - n) := by
        rcases hev with ⟨r, hr⟩
        have hdiff : m + 1 - n = 2 * r + 1 := by omega
        rw [hdiff]
        intro ⟨s, hs⟩
        omega
      simp only [hev, hnot, ↓reduceIte, zero_add]
      rcases hev with ⟨r, hr⟩
      have hm : m = n + 2 * r := by omega
      rw [hm, pow_add, pow_mul]
      norm_num
    · have hev' : Even (m + 1 - n) := by
        have hodd : (m - n) % 2 = 1 := Nat.two_dvd_ne_zero.mp fun h ↦ hev (even_iff_two_dvd.mpr h)
        refine ⟨(m + 1 - n) / 2, by omega⟩
      simp only [hev, hev', ↓reduceIte]
      have hodd : (m - n) % 2 = 1 := Nat.two_dvd_ne_zero.mp fun h ↦ hev (even_iff_two_dvd.mpr h)
      have hm : m = n + 2 * ((m - n) / 2) + 1 := by omega
      rw [hm, pow_add, pow_add, pow_mul]
      norm_num

private lemma norm_sum_neg_one_pow_Ico_le_one (𝕜 : Type*) [NormedRing 𝕜] [NormOneClass 𝕜]
    (n m : ℕ) : ‖∑ i ∈ Finset.Ico n m, (-1 : 𝕜) ^ i‖ ≤ 1 := by
  by_cases hnm : n ≤ m
  · rw [sum_neg_one_pow_Ico_eq 𝕜 hnm]
    split_ifs <;> simp
  · have hemp : Finset.Ico n m = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hemp]

/-- Remark 2.4 (`main.tex:279-282`): the summing basis of `C₀(ℕ, 𝕜)` is not an unconditional
Schauder basis. Indeed, `x = ∑_{i < 2 N} (-1)^i x_i` has `‖x‖ = 1`, whereas projecting onto the
even indices `{0, 2, …, 2 N - 2}` yields `∑_{k < N} x_{2 k}` of norm `N`. -/
theorem summingBasis_not_unconditional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ b : UnconditionalSchauderBasis ℕ 𝕜 C₀(ℕ, 𝕜), ∀ i, b i = summingBasis 𝕜 i := by
  rintro ⟨b, hb⟩
  let C : ℝ := (b.nnNormProjBound : ℝ)
  obtain ⟨N, hCN⟩ := exists_nat_gt C
  have hN1 : 1 ≤ N := by
    have hC0 : 0 ≤ C := NNReal.coe_nonneg _
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt hC0 hCN
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hNpos)
  let x : C₀(ℕ, 𝕜) := ∑ i ∈ Finset.range (2 * N), ((-1 : 𝕜) ^ i) • summingBasis 𝕜 i
  have hx_norm : ‖x‖ ≤ 1 := by
    rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro n
    dsimp only [x]
    rw [sum_smul_summingBasis_apply]
    split_ifs with hn
    · exact norm_sum_neg_one_pow_Ico_le_one 𝕜 n (2 * N)
    · simp
  let A : Finset ℕ := (Finset.range N).image (fun k ↦ 2 * k)
  have hproj_eq : b.proj A x = ∑ k ∈ Finset.range N, summingBasis 𝕜 (2 * k) := by
    have hx_b : x = ∑ i ∈ Finset.range (2 * N), ((-1 : 𝕜) ^ i) • b i := by
      simp only [x, hb]
    rw [GeneralSchauderBasis.proj_apply, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hmem : 2 * k ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
      rw [hx_b, b.coord_sum _ hmem, hb (2 * k), pow_mul]
      norm_num
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
  have hN_le_proj : (N : ℝ) ≤ ‖b.proj A x‖ := by
    have heval0 : (b.proj A x) 0 = (N : 𝕜) := by
      rw [hproj_eq, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      simp [summingBasis_apply]
    calc (N : ℝ) = ‖(N : 𝕜)‖ := by simp
      _ = ‖(b.proj A x) 0‖ := by rw [heval0]
      _ ≤ ‖b.proj A x‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ 0
  have hproj_le_C : ‖b.proj A x‖ ≤ C := by
    calc ‖b.proj A x‖ ≤ ‖b.proj A‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := mul_le_mul (b.norm_proj_le_nnNormProjBound A) hx_norm (norm_nonneg _)
          (NNReal.coe_nonneg _)
      _ = C := mul_one _
  linarith

end NotUnconditional

section SubsequenceProjection

private lemma exists_le_succ_of_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    ∃ k : ℕ, n ≤ φ (k + 1) :=
  ⟨n, le_trans (hφ.id_le n) (hφ.monotone (Nat.le_succ n))⟩

/-- Index-retraction map associated to a strictly increasing sequence `φ : ℕ → ℕ`:
sends `n ≤ φ 0` to `0`, and sends `n ∈ (φ k, φ (k + 1)]` to `φ k + 1` (`main.tex:301-305`). -/
noncomputable def summingSubseqIdx (φ : ℕ → ℕ) (hφ : StrictMono φ) (n : ℕ) : ℕ :=
  if n ≤ φ 0 then 0 else φ (Nat.find (exists_le_succ_of_strictMono hφ n)) + 1

private lemma summingSubseqIdx_of_le_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) {n : ℕ}
    (hn : n ≤ φ 0) : summingSubseqIdx φ hφ n = 0 := by
  simp [summingSubseqIdx, hn]

private lemma summingSubseqIdx_spec_of_gt_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) {n : ℕ}
    (hn : φ 0 < n) :
    ∃ k : ℕ, φ k < n ∧ n ≤ φ (k + 1) ∧ summingSubseqIdx φ hφ n = φ k + 1 := by
  have hnot : ¬ n ≤ φ 0 := Nat.not_le.mpr hn
  refine ⟨Nat.find (exists_le_succ_of_strictMono hφ n), ?_,
    Nat.find_spec (exists_le_succ_of_strictMono hφ n), ?_⟩
  · cases hk : Nat.find (exists_le_succ_of_strictMono hφ n) with
    | zero => exact hn
    | succ j =>
      have hj : ¬ n ≤ φ (j + 1) :=
        Nat.find_min (exists_le_succ_of_strictMono hφ n) (hk ▸ Nat.lt_succ_self j)
      exact Nat.lt_of_not_ge hj
  · simp [summingSubseqIdx, hnot]

private lemma exists_summingSubseqIdx_cases {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    (n ≤ φ 0 ∧ summingSubseqIdx φ hφ n = 0) ∨
      (∃ k : ℕ, φ k < n ∧ n ≤ φ (k + 1) ∧ summingSubseqIdx φ hφ n = φ k + 1) := by
  by_cases hn : n ≤ φ 0
  · exact Or.inl ⟨hn, summingSubseqIdx_of_le_zero hφ hn⟩
  · exact Or.inr (summingSubseqIdx_spec_of_gt_zero hφ (Nat.lt_of_not_ge hn))

private lemma summingSubseqIdx_of_mem_Ioc {φ : ℕ → ℕ} (hφ : StrictMono φ) {n k : ℕ}
    (hlo : φ k < n) (hhi : n ≤ φ (k + 1)) : summingSubseqIdx φ hφ n = φ k + 1 := by
  have h0 : φ 0 < n := lt_of_le_of_lt (hφ.monotone (Nat.zero_le k)) hlo
  obtain ⟨j, hj_lo, hj_hi, hj_eq⟩ := summingSubseqIdx_spec_of_gt_zero hφ h0
  have hjk : j = k := by
    by_contra hne
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have : φ (j + 1) ≤ φ k := hφ.monotone (Nat.succ_le_of_lt hlt)
      omega
    · exact hne rfl
    · have : φ (k + 1) ≤ φ j := hφ.monotone (Nat.succ_le_of_lt hgt)
      omega
  rw [hj_eq, hjk]

private lemma summingSubseqIdx_idemp {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    summingSubseqIdx φ hφ (summingSubseqIdx φ hφ n) = summingSubseqIdx φ hφ n := by
  rcases exists_summingSubseqIdx_cases hφ n with ⟨_, h0⟩ | ⟨k, _, _, hk⟩
  · rw [h0]
    exact summingSubseqIdx_of_le_zero hφ (Nat.zero_le _)
  · rw [hk]
    have hhi : φ k + 1 ≤ φ (k + 1) := Nat.succ_le_of_lt (hφ (Nat.lt_succ_self k))
    exact summingSubseqIdx_of_mem_Ioc hφ (Nat.lt_succ_self (φ k)) hhi

private lemma summingSubseqIdx_le_iff {φ : ℕ → ℕ} (hφ : StrictMono φ) (n k : ℕ) :
    summingSubseqIdx φ hφ n ≤ φ k ↔ n ≤ φ k := by
  rcases exists_summingSubseqIdx_cases hφ n with ⟨hn0, h0⟩ | ⟨j, hj_lo, hj_hi, hj_eq⟩
  · rw [h0]
    simp [le_trans hn0 (hφ.monotone (Nat.zero_le k))]
  · rw [hj_eq]
    by_cases hjk : j < k
    · have hle : φ (j + 1) ≤ φ k := hφ.monotone (Nat.succ_le_of_lt hjk)
      have h1 : φ j + 1 ≤ φ k := le_trans (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self j))) hle
      have h2 : n ≤ φ k := le_trans hj_hi hle
      simp [h1, h2]
    · have hkj : k ≤ j := Nat.not_lt.mp hjk
      have hle : φ k ≤ φ j := hφ.monotone hkj
      have h1 : ¬ φ j + 1 ≤ φ k := by omega
      have h2 : ¬ n ≤ φ k := by omega
      simp [h1, h2]

private lemma tendsto_summingSubseqIdx_cofinite {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (summingSubseqIdx φ hφ) cofinite cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs
  obtain ⟨B, hB⟩ := hs.bddAbove
  filter_upwards [(Set.finite_Iic (φ B)).compl_mem_cofinite] with n hn
  have hgt : φ B < n := by
    have : ¬ n ≤ φ B := by simpa [Set.mem_Iic] using hn
    omega
  have hgt0 : φ 0 < n := lt_of_le_of_lt (hφ.monotone (Nat.zero_le B)) hgt
  obtain ⟨k, _, hk_hi, hk_eq⟩ := summingSubseqIdx_spec_of_gt_zero hφ hgt0
  have hBk : B < k + 1 := hφ.lt_iff_lt.mp (lt_of_lt_of_le hgt hk_hi)
  have hle_idx : B + 1 ≤ summingSubseqIdx φ hφ n := by
    rw [hk_eq]
    have : B ≤ φ k := le_trans (hφ.id_le B) (hφ.monotone (Nat.lt_succ_iff.mp hBk))
    omega
  by_contra hnot_mem
  have := hB hnot_mem
  omega

private noncomputable def summingSubseqMap (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (f : C₀(ℕ, 𝕜)) : C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (summingSubseqIdx φ hφ n))
    (f.tendsto_cofinite.comp (tendsto_summingSubseqIdx_cofinite hφ))

private lemma summingSubseqMap_apply (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    summingSubseqMap 𝕜 φ hφ f n = f (summingSubseqIdx φ hφ n) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

/-- Explicit norm-1 continuous linear projection on `C₀(ℕ, 𝕜)` onto the closed linear span of
the subsequence `{summingBasis 𝕜 (φ k) | k ∈ ℕ}` (`main.tex:298-307`). -/
noncomputable def summingSubseqProj (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := summingSubseqMap 𝕜 φ hφ
      map_add' := fun f g ↦ by
        ext n
        simp [summingSubseqMap_apply]
      map_smul' := fun c f ↦ by
        ext n
        simp [summingSubseqMap_apply] }
    1
    (fun f ↦ by
      rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)]
      intro n
      change ‖summingSubseqMap 𝕜 φ hφ f n‖ ≤ ‖f‖
      rw [summingSubseqMap_apply]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f _)

@[simp]
theorem summingSubseqProj_apply (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    summingSubseqProj 𝕜 φ hφ f n = f (summingSubseqIdx φ hφ n) :=
  summingSubseqMap_apply 𝕜 φ hφ f n

/-- The projection `summingSubseqProj 𝕜 φ hφ` has operator norm at most `1` (`main.tex:307`). -/
theorem norm_summingSubseqProj_le (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ‖summingSubseqProj 𝕜 φ hφ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `summingSubseqProj 𝕜 φ hφ` is an idempotent linear operator (`main.tex:300`). -/
theorem summingSubseqProj_comp_self (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (summingSubseqProj 𝕜 φ hφ).comp (summingSubseqProj 𝕜 φ hφ) = summingSubseqProj 𝕜 φ hφ := by
  ext f n
  simp [summingSubseqIdx_idemp hφ]

/-- `summingSubseqProj 𝕜 φ hφ` fixes every element `summingBasis 𝕜 (φ k)` of the subsequence. -/
theorem summingSubseqProj_summingBasis (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (k : ℕ) :
    summingSubseqProj 𝕜 φ hφ (summingBasis 𝕜 (φ k)) = summingBasis 𝕜 (φ k) := by
  ext n
  simp [summingSubseqIdx_le_iff hφ]

private lemma sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (g : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    abel

/-- The range of `summingSubseqProj 𝕜 φ hφ` is the closed linear span of the subsequence
`{summingBasis 𝕜 (φ k) | k ∈ ℕ}` (`main.tex:299-305`). -/
theorem range_summingSubseqProj (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    LinearMap.range (summingSubseqProj 𝕜 φ hφ).toLinearMap =
      (Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k)))).topologicalClosure := by
  let S : Submodule 𝕜 C₀(ℕ, 𝕜) :=
    (Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k)))).topologicalClosure
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change summingSubseqProj 𝕜 φ hφ f ∈
      closure (Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k))))
    rw [Metric.mem_closure_iff]
    intro ε hε
    let g : ℕ → 𝕜 := fun k ↦ if k = 0 then f 0 else f (φ (k - 1) + 1)
    have hg_succ : ∀ k : ℕ, g (k + 1) = f (φ k + 1) := fun k ↦ by simp [g]
    have hcoeff_mem : ∀ K : ℕ,
        (∑ k ∈ Finset.range (K + 1), (g k - g (k + 1)) • summingBasis 𝕜 (φ k)) ∈
          Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k))) := fun K ↦
      Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    have hfin : {m : ℕ | ε / 2 ≤ ‖f m‖}.Finite := by
      have hev := f.tendsto_cofinite (Metric.ball_mem_nhds (0 : 𝕜) (half_pos hε))
      exact hev.subset fun m hm ↦ by simpa [dist_eq_norm] using hm
    obtain ⟨B, hB⟩ := hfin.bddAbove
    let sK : C₀(ℕ, 𝕜) :=
      ∑ k ∈ Finset.range (B + 1), (g k - g (k + 1)) • summingBasis 𝕜 (φ k)
    refine ⟨sK, hcoeff_mem B, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [ZeroAtInftyContinuousMap.norm_le (le_of_lt (half_pos hε))]
    intro n
    have hsK_eval : sK n =
        ∑ k ∈ Finset.range (B + 1), if n ≤ φ k then (g k - g (k + 1)) else 0 := by
      simp [sK, summingBasis_apply]
    have hdiff_tail : ∃ m : ℕ, φ B + 1 ≤ m ∧ (summingSubseqProj 𝕜 φ hφ f - sK) n = f m := by
      by_cases hnB : n ≤ φ B
      · have hsK_eq : sK n = summingSubseqProj 𝕜 φ hφ f n - f (φ B + 1) := by
          rcases exists_summingSubseqIdx_cases hφ n with ⟨hn0, hidx0⟩ | ⟨j, hj_lo, hj_hi, hidxj⟩
          · have hfilter : (Finset.range (B + 1)).filter (fun k ↦ n ≤ φ k) =
                Finset.Ico 0 (B + 1) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              refine ⟨fun ⟨hk, _⟩ ↦ ⟨Nat.zero_le k, hk⟩, fun ⟨_, hk⟩ ↦
                ⟨hk, le_trans hn0 (hφ.monotone (Nat.zero_le k))⟩⟩
            rw [hsK_eval, ← Finset.sum_filter, hfilter, sum_Ico_sub_succ g (Nat.zero_le _),
              hg_succ, summingSubseqProj_apply, hidx0]
            simp [g]
          · have hjB : j < B := hφ.lt_iff_lt.mp (lt_of_lt_of_le hj_lo hnB)
            have hfilter : (Finset.range (B + 1)).filter (fun k ↦ n ≤ φ k) =
                Finset.Ico (j + 1) (B + 1) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              refine ⟨fun ⟨hk, hnk⟩ ↦ ⟨?_, hk⟩, fun ⟨hjk, hk⟩ ↦
                ⟨hk, le_trans hj_hi (hφ.monotone hjk)⟩⟩
              by_contra hlt
              have : φ k ≤ φ j := hφ.monotone (by omega)
              omega
            rw [hsK_eval, ← Finset.sum_filter, hfilter,
              sum_Ico_sub_succ g (Nat.succ_le_succ (le_of_lt hjB)), hg_succ, hg_succ,
              summingSubseqProj_apply, hidxj]
        refine ⟨φ B + 1, le_rfl, ?_⟩
        simp [hsK_eq]
      · have hsK_zero : sK n = 0 := by
          rw [hsK_eval]
          apply Finset.sum_eq_zero
          intro k hk
          have hkB : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hnk : ¬ n ≤ φ k := fun h ↦ hnB (le_trans h (hφ.monotone hkB))
          simp [hnk]
        have hn0 : φ 0 < n := lt_of_le_of_lt (hφ.monotone (Nat.zero_le B)) (Nat.lt_of_not_ge hnB)
        obtain ⟨j, _, hj_hi, hidxj⟩ := summingSubseqIdx_spec_of_gt_zero hφ hn0
        have hBj : B ≤ j := by
          have : B < j + 1 := hφ.lt_iff_lt.mp (lt_of_lt_of_le (Nat.lt_of_not_ge hnB) hj_hi)
          omega
        refine ⟨φ j + 1, Nat.succ_le_succ (hφ.monotone hBj), ?_⟩
        simp [hsK_zero, summingSubseqProj_apply, hidxj]
    obtain ⟨m, hmB, hdiff_eq⟩ := hdiff_tail
    rw [hdiff_eq]
    by_contra hge
    push Not at hge
    have hm_le : m ≤ B := hB (le_of_lt hge)
    have hBm : B < φ B + 1 := Nat.lt_succ_of_le (hφ.id_le B)
    omega
  · intro y hy
    change y ∈ closure (Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k)))) at hy
    rw [mem_closure_iff_seq_limit] at hy
    obtain ⟨u, hu_mem, hu_lim⟩ := hy
    have hfix : ∀ z ∈ Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k))),
        summingSubseqProj 𝕜 φ hφ z = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k, rfl⟩
        exact summingSubseqProj_summingBasis 𝕜 φ hφ k
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, hx]
    have hPu : ∀ m : ℕ, summingSubseqProj 𝕜 φ hφ (u m) = u m := fun m ↦ hfix (u m) (hu_mem m)
    have hlim' : Tendsto (fun m ↦ summingSubseqProj 𝕜 φ hφ (u m)) atTop
        (𝓝 (summingSubseqProj 𝕜 φ hφ y)) :=
      (summingSubseqProj 𝕜 φ hφ).continuous.tendsto y |>.comp hu_lim
    simp_rw [hPu] at hlim'
    exact ⟨y, tendsto_nhds_unique hlim' hu_lim⟩

/-- Unnumbered Example (`main.tex:291-307`): every subsequence of the summing basis of
`C₀(ℕ, 𝕜)` is `1`-complemented in `C₀(ℕ, 𝕜)`. -/
theorem summingBasis_subseq_isOneComplemented (𝕜 : Type*) [RCLike 𝕜]
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (Submodule.span 𝕜 (Set.range (fun k ↦ summingBasis 𝕜 (φ k)))).topologicalClosure.IsKComplemented
      1 :=
  (Submodule.isKComplemented_def _ _).mpr
    ⟨summingSubseqProj 𝕜 φ hφ, range_summingSubseqProj 𝕜 φ hφ,
      summingSubseqProj_comp_self 𝕜 φ hφ, norm_summingSubseqProj_le 𝕜 φ hφ⟩

end SubsequenceProjection

end

end Papers.arxiv_2202_07057
