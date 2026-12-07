module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v2), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11407.EigenvalueStability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Figure 5 Continuous-Parameter $P = 2$ Eigenvalue Sweeps

This module upgrades the discrete rational witnesses in
`Papers.arxiv_2212_11407.EigenvalueStability` to continuous-parameter curve sweeps for the
$P = 2$ zero-neighbor amplification matrix over continuous $|\Delta t / \Delta x|$ intervals:
printed Figure 5 real-spectrum intervals, IVT branch-merging thresholds, and $\mathrm{cfl} \to 0^+$
lower-branch limits across $\omega \in [0, 3]$, plus $\omega = 1$ sweeps for the printed
complex-conjugate intervals and all repaired zero-neighbor regimes, matching Figure 5
(`Lambda1.pdf`–`Lambda4.pdf`) of `arXiv:2212.11407v2`.

## Main declarations

- **Figure 5 printed uniform continuous sweeps (`alpha = 1 / 4`, `a = 1`)**:
  `slPrintedZeroNeighborAmpMatrix_two_uniform_real_interval`,
  `slPrintedZeroNeighborAmpMatrix_two_uniform_complex_interval`,
  `slPrintedZeroNeighborAmpMatrix_two_uniform_merge_exists`,
  `slPrintedZeroNeighborAmpMatrix_two_uniform_lowerBranch_tendsto_neg_one`.
- **Figure 5 printed Chebyshev continuous sweeps (`chebyshevGaussCenteredNode 2`, `a = 1`)**:
  `slPrintedZeroNeighborAmpMatrix_two_chebyshev_real_interval`,
  `slPrintedZeroNeighborAmpMatrix_two_chebyshev_complex_interval`,
  `slPrintedZeroNeighborAmpMatrix_two_chebyshev_merge_exists`,
  `slPrintedZeroNeighborAmpMatrix_two_chebyshev_lowerBranch_tendsto_neg_one`.
- **Repaired zero-neighbor continuous sweeps (`omega = 1`, `a = 1`)**:
  `slZeroNeighborAmpMatrix_two_uniform_real_interval`,
  `slZeroNeighborAmpMatrix_two_uniform_complex_interval`,
  `slZeroNeighborAmpMatrix_two_uniform_merge_exists`,
  `slZeroNeighborAmpMatrix_two_uniform_unitBranch_tendsto_one`,
  `slZeroNeighborAmpMatrix_two_chebyshev_real_interval`,
  `slZeroNeighborAmpMatrix_two_chebyshev_complex_interval`,
  `slZeroNeighborAmpMatrix_two_chebyshev_merge_exists`,
  `slZeroNeighborAmpMatrix_two_chebyshev_unitBranch_tendsto_one`.

## Source correspondence

- `lf_generalspacing_Norder.tex` (`arXiv:2212.11407v2`, Sec. 3.3.3, lines 718–736, and Figure 5
  `Lambda1.pdf`–`Lambda4.pdf`): continuous $\mathrm{cfl}$ sweeps, uniform vs. Chebyshev branch
  merging, and $\mathrm{cfl} \to 0^+$ eigenvalue limits.
-/

public section

open scoped Matrix Polynomial
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section ContinuousP2Sweeps

private def cubicDisc (c2 c1 c0 : ℝ) : ℝ :=
  18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
    4 * c1 ^ 3 - 27 * (-c0) ^ 2

private lemma poly6_neg_of_Icc {Q : ℝ → ℝ} {a b b0 b1 b2 b3 b4 b5 b6 : ℝ} (_hab : a ≤ b)
    (hQ : ∀ x, Q x = b0 + b1 * (x - a) + b2 * (x - a) ^ 2 + b3 * (x - a) ^ 3 +
      b4 * (x - a) ^ 4 + b5 * (x - a) ^ 5 + b6 * (x - a) ^ 6)
    (hub : b0 + max 0 b1 * (b - a) + max 0 b2 * (b - a) ^ 2 + max 0 b3 * (b - a) ^ 3 +
      max 0 b4 * (b - a) ^ 4 + max 0 b5 * (b - a) ^ 5 + max 0 b6 * (b - a) ^ 6 < 0)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : Q x < 0 := by
  have ht0 : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have htb : x - a ≤ b - a := sub_le_sub_right hx.2 a
  have hpow : ∀ k : ℕ, (x - a) ^ k ≤ (b - a) ^ k := fun k ↦
    pow_le_pow_left₀ ht0 htb k
  have hterm : ∀ c : ℝ, ∀ k : ℕ, c * (x - a) ^ k ≤ max 0 c * (b - a) ^ k := fun c k ↦
    le_trans (mul_le_mul_of_nonneg_right (le_max_right 0 c) (pow_nonneg ht0 k))
      (mul_le_mul_of_nonneg_left (hpow k) (le_max_left 0 c))
  have ht1 : b1 * (x - a) ≤ max 0 b1 * (b - a) := by simpa using hterm b1 1
  have ht2 := hterm b2 2
  have ht3 := hterm b3 3
  have ht4 := hterm b4 4
  have ht5 := hterm b5 5
  have ht6 := hterm b6 6
  rw [hQ x]
  linarith

private lemma exists_root_in_Ioo_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℝ} {c2 c1 c0 lo hi : ℝ}
    (hcp : M.charpoly = Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X - Polynomial.C c0)
    (hlohi : lo < hi)
    (hlo : lo ^ 3 - c2 * lo ^ 2 + c1 * lo - c0 < 0)
    (hhi : 0 < hi ^ 3 - c2 * hi ^ 2 + c1 * hi - c0) :
    ∃ μ ∈ Set.Ioo lo hi, μ ∈ spectrum ℝ M := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - c2 * x ^ 2 + c1 * x - c0
  have hfc : ContinuousOn f (Set.Icc lo hi) := by dsimp [f]; fun_prop
  obtain ⟨μ, hmem, hz⟩ := intermediate_value_Icc hlohi.le hfc ⟨hlo.le, hhi.le⟩
  have hlt1 : lo < μ := lt_of_le_of_ne hmem.1 fun h ↦ by rw [← h] at hz; linarith
  have hlt2 : μ < hi := lt_of_le_of_ne hmem.2 fun h ↦ by rw [h] at hz; linarith
  refine ⟨μ, ⟨hlt1, hlt2⟩, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  exact hz

private lemma exists_branch_in_Ioo_tendsto {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {lo hi : ℝ → ℝ} {eps L : ℝ} (heps : 0 < eps)
    (hlo : Filter.Tendsto lo (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hhi : Filter.Tendsto hi (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hex : ∀ r ∈ Set.Ioo 0 eps, ∃ μ ∈ Set.Ioo (lo r) (hi r), μ ∈ spectrum ℝ (M r)) :
    ∃ μ : ℝ → ℝ, (∀ r ∈ Set.Ioo 0 eps, μ r ∈ Set.Ioo (lo r) (hi r) ∧ μ r ∈ spectrum ℝ (M r)) ∧
      Filter.Tendsto μ (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  classical
  let μ : ℝ → ℝ := fun r ↦ if hr : r ∈ Set.Ioo 0 eps then Classical.choose (hex r hr) else L
  have hμ : ∀ r (hr : r ∈ Set.Ioo 0 eps), μ r = Classical.choose (hex r hr) := fun r hr ↦ by
    dsimp [μ]; split_ifs; rfl
  refine ⟨μ, fun r hr ↦ ?_, ?_⟩
  · rw [hμ r hr]
    exact Classical.choose_spec (hex r hr)
  · have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ∈ Set.Ioo 0 eps := by
      rw [eventually_nhdsWithin_iff]
      exact Filter.eventually_of_mem (Iio_mem_nhds heps) fun r hr hpos ↦ ⟨hpos, hr⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev] with r hr
      rw [hμ r hr]
      exact (Classical.choose_spec (hex r hr)).1.1.le
    · filter_upwards [hev] with r hr
      rw [hμ r hr]
      exact (Classical.choose_spec (hex r hr)).1.2.le

private lemma tendsto_const_add_mul_sq (L c : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ L + c * r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have hc : ContinuousAt (fun r : ℝ ↦ L + c * r ^ 2) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_const_sub_mul_sq (L c : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ L - c * r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have hc : ContinuousAt (fun r : ℝ ↦ L - c * r ^ 2) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma sq_mem_Ioc_of_abs {r u : ℝ} (hr0 : 0 < |r|) (hr1 : |r| ≤ u) :
    0 < r ^ 2 ∧ r ^ 2 ≤ u ^ 2 := by
  have hr_ne : r ≠ 0 := abs_pos.mp hr0
  have hsq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  refine ⟨sq_pos_of_ne_zero hr_ne, ?_⟩
  rw [hsq]
  exact pow_le_pow_left₀ (abs_nonneg r) hr1 2

private lemma sq_mem_Icc_of_abs {r a b : ℝ} (ha : 0 ≤ a) (hr0 : a ≤ |r|) (hr1 : |r| ≤ b) :
    r ^ 2 ∈ Set.Icc (a ^ 2) (b ^ 2) := by
  rw [← sq_abs r]
  exact ⟨pow_le_pow_left₀ ha hr0 2, pow_le_pow_left₀ (ha.trans hr0) hr1 2⟩

/-! ### Figure 5 Printed Uniform Sweeps (`alpha = 1 / 4`, `a = 1`) -/

/-- **Figure 5 (`Lambda1`–`Lambda4`) Continuous Real-Spectrum Uniform Sweep**: for every weight
`omega ∈ [0, 3]`, `dx ≠ 0`, and `0 < |dt / dx| ≤ 1 / 5` (`0 < |cfl| ≤ 4 / 5`),
`slPrintedZeroNeighborAmpMatrix` has three distinct real eigenvalues strictly inside `(-1, 1)`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_uniform_real_interval
    {omega dt dx : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) (hdx : dx ≠ 0)
    (hr0 : 0 < |dt / dx|) (hr1 : |dt / dx| ≤ 1 / 5) :
    slThreeRealUnitDiskSpectrum
      (slPrintedZeroNeighborAmpMatrix omega 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]) := by
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform omega dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  obtain ⟨hs0, hs1⟩ := sq_mem_Ioc_of_abs hr0 hr1
  norm_num at hs1
  have hom_sq : omega ^ 2 ≤ 9 := by nlinarith
  have hs_om : s * omega ^ 2 ≤ 9 / 25 := by nlinarith
  have hs2_om : s ^ 2 * omega ^ 2 ≤ 9 / 625 := by nlinarith
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slPrintedZeroNeighborAmpMatrix omega 1 dt dx
      ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) * Polynomial.X ^ 2 +
        Polynomial.C (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s +
          34 / 175 * omega ^ 2 * s - 32 / 35 * omega ^ 2 * s ^ 2) * Polynomial.X -
        Polynomial.C (18 / 175 - 34 / 175 * omega ^ 2 * s) := by
    rw [hcp, hr4]
  refine slThreeRealUnitDiskSpectrum_of_cubic hcp' (t0 := -1) (t1 := -3 / 4) (t2 := 0)
    (t3 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
  · have h_id : (-1 : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) * (-1) ^ 2 +
        (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s + 34 / 175 * omega ^ 2 * s -
          32 / 35 * omega ^ 2 * s ^ 2) * (-1) - (18 / 175 - 34 / 175 * omega ^ 2 * s) =
        -(32 / 35 * s * (2 - s * omega ^ 2)) := by ring
    rw [h_id]
    nlinarith
  · have h_id : (-3 / 4 : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) * (-3 / 4) ^ 2 +
        (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s + 34 / 175 * omega ^ 2 * s -
          32 / 35 * omega ^ 2 * s ^ 2) * (-3 / 4) - (18 / 175 - 34 / 175 * omega ^ 2 * s) =
        627 / 11200 - 33 / 35 * s + 17 / 350 * s * (omega - 195 / 68) ^ 2 - 1521 / 3808 * s +
          24 / 35 * s ^ 2 * omega ^ 2 := by ring
    have hsq1 : 0 ≤ s * (omega - 195 / 68) ^ 2 := mul_nonneg hs0.le (sq_nonneg _)
    have hsq2 : 0 ≤ s ^ 2 * omega ^ 2 := by positivity
    rw [h_id]
    linarith
  · nlinarith
  · have h_id : (1 / 2 : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) * (1 / 2) ^ 2 +
        (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s + 34 / 175 * omega ^ 2 * s -
          32 / 35 * omega ^ 2 * s ^ 2) * (1 / 2) - (18 / 175 - 34 / 175 * omega ^ 2 * s) =
        639 / 1400 - 4 / 5 * s + 39 / 35 * s * omega + 51 / 175 * s * omega ^ 2 -
          16 / 35 * s ^ 2 * omega ^ 2 := by ring
    have h1 : 0 ≤ s * omega := mul_nonneg hs0.le hom0
    have h2 : 0 ≤ s * omega ^ 2 := mul_nonneg hs0.le (sq_nonneg _)
    rw [h_id]
    linarith

/-- **Figure 5 (`Lambda1`–`Lambda4`) Continuous Complex-Conjugate Uniform Sweep**: at `omega = 1`,
`a = 1`, `dx ≠ 0`, and `1 / 4 ≤ |dt / dx| ≤ 7 / 20` (`1 ≤ |cfl| ≤ 7 / 5`),
`slPrintedZeroNeighborAmpMatrix` has a non-real complex-conjugate eigenvalue pair and all
eigenvalues strictly inside the open unit disk `‖μ‖ < 1`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_uniform_complex_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 1 / 4 ≤ |dt / dx|) (hr1 : |dt / dx| ≤ 7 / 20) :
    slConjPairUnitDiskSpectrum
      (slPrintedZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]) := by
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hs_mem : s ∈ Set.Icc (1 / 16 : ℝ) (49 / 400) := by
    have h := sq_mem_Icc_of_abs (by norm_num) hr0 hr1; norm_num at h; exact h
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slPrintedZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (-46 / 35 + 4 / 5 * s) * Polynomial.X ^ 2 +
        Polynomial.C (37 / 175 + 214 / 175 * s - 32 / 35 * s ^ 2) * Polynomial.X -
        Polynomial.C (18 / 175 - 34 / 175 * s) := by
    rw [hcp, hr4, show (-46 / 35 + 16 / 7 * s - 52 / 35 * 1 * s) = -46 / 35 + 4 / 5 * s by ring,
      show (37 / 175 - 16 / 35 * s + 52 / 35 * 1 * s + 34 / 175 * 1 ^ 2 * s -
        32 / 35 * 1 ^ 2 * s ^ 2) = 37 / 175 + 214 / 175 * s - 32 / 35 * s ^ 2 by ring,
      show (18 / 175 - 34 / 175 * 1 ^ 2 * s) = 18 / 175 - 34 / 175 * s by ring]
  have hdisc : cubicDisc (-46 / 35 + 4 / 5 * s) (37 / 175 + 214 / 175 * s - 32 / 35 * s ^ 2)
      (18 / 175 - 34 / 175 * s) < 0 := by
    let Q : ℝ → ℝ := fun x ↦ cubicDisc (-46 / 35 + 4 / 5 * x)
      (37 / 175 + 214 / 175 * x - 32 / 35 * x ^ 2) (18 / 175 - 34 / 175 * x)
    exact poly6_neg_of_Icc (Q := Q) (a := 1 / 16) (b := 49 / 400) (b0 := -369772609 / 9604000000)
      (b1 := -248856471 / 85750000) (b2 := 206755541 / 30012500) (b3 := -495795728 / 37515625)
      (b4 := 730720384 / 37515625) (b5 := -15122432 / 1071875) (b6 := 770048 / 214375)
      (by norm_num) (fun x ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) hs_mem
  have hs_lo := hs_mem.1
  have hs_hi := hs_mem.2
  have hs2_lo : (1 / 16 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  have hs2_hi : s ^ 2 ≤ (49 / 400 : ℝ) ^ 2 := by nlinarith
  refine slConjPairUnitDiskSpectrum_of_cubic hcp' hdisc (a0 := 1 / 8) (a1 := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (fun x hx ↦ ?_)
  · nlinarith [hs_lo, hs_hi, hs2_lo]
  · nlinarith [hs_lo, hs_hi, hs2_hi]
  · exact ⟨by linarith [hx.1], (div_lt_one (by linarith [hx.1])).mpr (by linarith [hx.1, hs_lo])⟩

/-- **Figure 5 (`Lambda1`–`Lambda4`) Uniform Branch-Merging Threshold**: for every `omega ∈ [0, 3]`,
there exists `r ∈ (1 / 5, 3 / 10)` (`cfl = 4 * r ∈ (4 / 5, 6 / 5)`) where the cubic discriminant
of `slPrintedZeroNeighborAmpMatrix` (`alpha = 1 / 4`, `a = 1`) vanishes. -/
theorem slPrintedZeroNeighborAmpMatrix_two_uniform_merge_exists
    {omega : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) :
    ∃ r ∈ Set.Ioo (1 / 5 : ℝ) (3 / 10),
      let s := r ^ 2
      let c2 := -46 / 35 + 16 / 7 * s - 52 / 35 * omega * s
      let c1 := 37 / 175 - 16 / 35 * s + 52 / 35 * omega * s +
        34 / 175 * omega ^ 2 * s - 32 / 35 * omega ^ 2 * s ^ 2
      let c0 := 18 / 175 - 34 / 175 * omega ^ 2 * s
      18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
        4 * c1 ^ 3 - 27 * (-c0) ^ 2 = 0 := by
  let D : ℝ → ℝ := fun r ↦
    let s := r ^ 2
    cubicDisc (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s)
      (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s +
        34 / 175 * omega ^ 2 * s - 32 / 35 * omega ^ 2 * s ^ 2)
      (18 / 175 - 34 / 175 * omega ^ 2 * s)
  have hD_pos : 0 < D (1 / 5) := by
    let Q : ℝ → ℝ := fun w ↦ -cubicDisc
      (-46 / 35 + 16 / 7 * (1 / 25) - 52 / 35 * w * (1 / 25))
      (37 / 175 - 16 / 35 * (1 / 25) + 52 / 35 * w * (1 / 25) +
        34 / 175 * w ^ 2 * (1 / 25) - 32 / 35 * w ^ 2 * (1 / 25) ^ 2)
      (18 / 175 - 34 / 175 * w ^ 2 * (1 / 25))
    have hneg : Q omega < 0 := by
      rcases le_total omega (3 / 2) with hle | hge
      · exact poly6_neg_of_Icc (a := 0) (b := 3 / 2) (b0 := -1322096996 / 23447265625)
          (b1 := 3864476304 / 117236328125) (b2 := -62835912 / 11962890625)
          (b3 := -6942092144 / 2930908203125) (b4 := 1847265292 / 2930908203125)
          (b5 := -1902958304 / 73272705078125) (b6 := 316435104 / 366363525390625)
          (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hom0, hle⟩
      · exact poly6_neg_of_Icc (a := 3 / 2) (b := 3) (b0 := -710301310931 / 29907226562500)
          (b1 := 9728522982 / 1068115234375) (b2 := -85974610824 / 10467529296875)
          (b3 := 64992802264 / 73272705078125) (b4 := 4863625996 / 10467529296875)
          (b5 := -6666875584 / 366363525390625) (b6 := 316435104 / 366363525390625)
          (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hge, hom3⟩
    have hD_eq : D (1 / 5) = -Q omega := by dsimp [D, Q]; norm_num
    linarith
  have hD_neg : D (3 / 10) < 0 := by
    let Q : ℝ → ℝ := fun w ↦ cubicDisc
      (-46 / 35 + 16 / 7 * (9 / 100) - 52 / 35 * w * (9 / 100))
      (37 / 175 - 16 / 35 * (9 / 100) + 52 / 35 * w * (9 / 100) +
        34 / 175 * w ^ 2 * (9 / 100) - 32 / 35 * w ^ 2 * (9 / 100) ^ 2)
      (18 / 175 - 34 / 175 * w ^ 2 * (9 / 100))
    have hQ : Q omega < 0 := by
      rcases le_or_gt omega 1 with h1 | h1
      · exact poly6_neg_of_Icc (a := 0) (b := 1) (b0 := -1377603324 / 23447265625)
          (b1 := -11224110924 / 117236328125) (b2 := 18810355383 / 586181640625)
          (b3 := 38698142769 / 2930908203125) (b4 := -50821162479 / 11723632812500)
          (b5 := 25248708693 / 146545410156250) (b6 := -1391661 / 610351562500)
          (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hom0, h1⟩
      · rcases le_or_gt omega 2 with h2 | h2
        · exact poly6_neg_of_Icc (a := 1) (b := 2) (b0 := -83065067029503 / 732727050781250)
            (b1 := -3092647388679 / 366363525390625) (b2 := 13886396190027 / 293090820312500)
            (b3 := -180173327346 / 73272705078125) (b4 := -257016527307 / 73272705078125)
            (b5 := 58109704641 / 366363525390625) (b6 := -1391661 / 610351562500)
            (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨h1.le, h2⟩
        · rcases le_total omega (5 / 2) with h25 | h25
          · exact poly6_neg_of_Icc (a := 2) (b := 5 / 2) (b0 := -4199408654148 / 52337646484375)
              (b1 := 3437992726596 / 52337646484375) (b2 := 1502693277363 / 73272705078125)
              (b3 := -1095361405353 / 73272705078125) (b4 := -805651424847 / 293090820312500)
              (b5 := 106195275099 / 732727050781250) (b6 := -1391661 / 610351562500)
              (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨h2.le, h25⟩
          · exact poly6_neg_of_Icc (a := 5 / 2) (b := 3) (b0 := -7597689399 / 171500000000)
              (b1 := 884235123 / 12005000000) (b2 := -219827370339 / 37515625000000)
              (b3 := -471057910803 / 23447265625000) (b4 := -112313949327 / 46894531250000)
              (b5 := 40473283203 / 293090820312500) (b6 := -1391661 / 610351562500)
              (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨h25, hom3⟩
    have hD_eq : D (3 / 10) = Q omega := by dsimp [D, Q]; norm_num
    linarith
  have hDc : ContinuousOn D (Set.Icc (1 / 5) (3 / 10)) := by dsimp [D, cubicDisc]; fun_prop
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 5 : ℝ) ≤ 3 / 10) hDc
    ⟨hD_neg.le, hD_pos.le⟩
  have hr_lo : (1 / 5 : ℝ) < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_zero; linarith
  have hr_hi : r < (3 / 10 : ℝ) := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_zero; linarith
  exact ⟨r, ⟨hr_lo, hr_hi⟩, hr_zero⟩

/-- **Figure 5 (`Lambda1`–`Lambda4`) Uniform Lower-Branch Limit (`r → 0+`)**: for every
`omega ∈ [0, 3]` and `dx ≠ 0`, `slPrintedZeroNeighborAmpMatrix` (`alpha = 1 / 4`, `a = 1`) admits
an eigenvalue branch `μ r ∈ (-1, -1 + 4 * r ^ 2)` for `r ∈ (0, 1 / 10)` converging to `-1` as
`r → 0+`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_uniform_lowerBranch_tendsto_neg_one
    {omega : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) {dx : ℝ} (hdx : dx ≠ 0) :
    ∃ μ : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 10),
        μ r ∈ Set.Ioo (-1 : ℝ) (-1 + 4 * r ^ 2) ∧
          μ r ∈ spectrum ℝ
            (slPrintedZeroNeighborAmpMatrix omega 1 (r * dx) dx ![-1 / 4 * dx, 0, 1 / 4 * dx])) ∧
      Filter.Tendsto μ (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  refine exists_branch_in_Ioo_tendsto (by norm_num : (0 : ℝ) < 1 / 10)
    tendsto_const_nhds (tendsto_const_add_mul_sq (-1) 4) fun r ⟨hr0, hr1⟩ ↦ ?_
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform omega (r * dx) hdx
  dsimp only at hcp
  rw [show r * dx / dx = r by field_simp [hdx]] at hcp
  set s : ℝ := r ^ 2
  have hs0 : 0 < s := sq_pos_of_ne_zero hr0.ne'
  have hs1 : s < 1 / 100 := by dsimp [s]; nlinarith
  have hom_sq : omega ^ 2 ≤ 9 := by nlinarith
  have hs_om2 : s * omega ^ 2 < 9 / 100 := by nlinarith
  have hlo : (-1 : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * r ^ 2 - 52 / 35 * omega * r ^ 2) * (-1) ^ 2 +
      (37 / 175 - 16 / 35 * r ^ 2 + 52 / 35 * omega * r ^ 2 + 34 / 175 * omega ^ 2 * r ^ 2 -
        32 / 35 * omega ^ 2 * r ^ 4) * (-1) - (18 / 175 - 34 / 175 * omega ^ 2 * r ^ 2) < 0 := by
    have h_id : (-1 : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) * (-1) ^ 2 +
        (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s + 34 / 175 * omega ^ 2 * s -
          32 / 35 * omega ^ 2 * s ^ 2) * (-1) - (18 / 175 - 34 / 175 * omega ^ 2 * s) =
        -(32 / 35 * s * (2 - s * omega ^ 2)) := by ring
    rw [show r ^ 4 = s ^ 2 by dsimp [s]; ring, h_id]; nlinarith
  have hhi : 0 < (-1 + 4 * r ^ 2 : ℝ) ^ 3 -
      (-46 / 35 + 16 / 7 * r ^ 2 - 52 / 35 * omega * r ^ 2) * (-1 + 4 * r ^ 2) ^ 2 +
      (37 / 175 - 16 / 35 * r ^ 2 + 52 / 35 * omega * r ^ 2 + 34 / 175 * omega ^ 2 * r ^ 2 -
        32 / 35 * omega ^ 2 * r ^ 4) * (-1 + 4 * r ^ 2) -
      (18 / 175 - 34 / 175 * omega ^ 2 * r ^ 2) := by
    have h_id : (-1 + 4 * s : ℝ) ^ 3 - (-46 / 35 + 16 / 7 * s - 52 / 35 * omega * s) *
          (-1 + 4 * s) ^ 2 +
        (37 / 175 - 16 / 35 * s + 52 / 35 * omega * s + 34 / 175 * omega ^ 2 * s -
          32 / 35 * omega ^ 2 * s ^ 2) * (-1 + 4 * s) -
        (18 / 175 - 34 / 175 * omega ^ 2 * s) =
        s * (88 / 175 - 368 / 35 * s - 208 / 35 * s * omega + 296 / 175 * s * omega ^ 2 +
          192 / 7 * s ^ 2 + 832 / 35 * s ^ 2 * omega - 128 / 35 * s ^ 2 * omega ^ 2) := by ring
    have hs_om : s * omega ≤ 3 / 100 := by nlinarith
    have hs2_om2 : s ^ 2 * omega ^ 2 ≤ 9 / 10000 := by nlinarith
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2_om : 0 ≤ s ^ 2 * omega := by positivity
    have hpos_inner : 0 < 88 / 175 - 368 / 35 * s - 208 / 35 * s * omega +
        296 / 175 * s * omega ^ 2 + 192 / 7 * s ^ 2 + 832 / 35 * s ^ 2 * omega -
        128 / 35 * s ^ 2 * omega ^ 2 := by
      have hs_om2_nonneg : 0 ≤ s * omega ^ 2 := by positivity
      linarith
    rw [show r ^ 4 = s ^ 2 by dsimp [s]; ring, h_id]
    exact mul_pos hs0 hpos_inner
  exact exists_root_in_Ioo_of_charpoly hcp (by linarith) hlo hhi

/-! ### Figure 5 Printed Chebyshev Sweeps (`chebyshevGaussCenteredNode 2`, `a = 1`) -/

/-- **Figure 5 (`Lambda1`–`Lambda4`) Continuous Real-Spectrum Chebyshev Sweep**: for every
`omega ∈ [0, 3]`, `dx ≠ 0`, and `0 < |dt / dx| ≤ 1 / 10`,
`slPrintedZeroNeighborAmpMatrix` at `chebyshevGaussCenteredNode 2 dx` has three distinct real
eigenvalues strictly inside `(-1, 1)`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_chebyshev_real_interval
    {omega dt dx : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) (hdx : dx ≠ 0)
    (hr0 : 0 < |dt / dx|) (hr1 : |dt / dx| ≤ 1 / 10) :
    slThreeRealUnitDiskSpectrum
      (slPrintedZeroNeighborAmpMatrix omega 1 dt dx (chebyshevGaussCenteredNode 2 dx)) := by
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev omega dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  obtain ⟨hs0, hs1⟩ := sq_mem_Ioc_of_abs hr0 hr1
  norm_num at hs1
  have hom_sq : omega ^ 2 ≤ 9 := by nlinarith
  have hs_om : s * omega ^ 2 ≤ 9 / 100 := by nlinarith
  have hs2_om : s ^ 2 * omega ^ 2 ≤ 9 / 10000 := by nlinarith
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slPrintedZeroNeighborAmpMatrix omega 1 dt dx
      (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) * Polynomial.X ^ 2 +
        Polynomial.C (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s +
          2 / 21 * omega ^ 2 * s - 32 / 63 * omega ^ 2 * s ^ 2) * Polynomial.X -
        Polynomial.C (-2 / 21 - 2 / 21 * omega ^ 2 * s) := by
    rw [hcp, hr4]
  refine slThreeRealUnitDiskSpectrum_of_cubic hcp' (t0 := -1) (t1 := -4 / 5) (t2 := -1 / 2)
    (t3 := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · have h_id : (-1 : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) * (-1) ^ 2 +
        (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s + 2 / 21 * omega ^ 2 * s -
          32 / 63 * omega ^ 2 * s ^ 2) * (-1) - (-2 / 21 - 2 / 21 * omega ^ 2 * s) =
        -(32 / 63 * s * (4 - s * omega ^ 2)) := by ring
    rw [h_id]; nlinarith
  · have h_id : (-4 / 5 : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) * (-4 / 5) ^ 2 +
        (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s + 2 / 21 * omega ^ 2 * s -
          32 / 63 * omega ^ 2 * s ^ 2) * (-4 / 5) - (-2 / 21 - 2 / 21 * omega ^ 2 * s) =
        (46 / 2625 - 918 / 525 * s) + 2 / 105 * s * (3 - omega) ^ 2 +
          124 / 1575 * s * (3 - omega) + 128 / 315 * s ^ 2 * omega ^ 2 := by ring
    have hsq1 : 0 ≤ s * (3 - omega) ^ 2 := mul_nonneg hs0.le (sq_nonneg _)
    have hlin1 : 0 ≤ s * (3 - omega) := mul_nonneg hs0.le (sub_nonneg.mpr hom3)
    have hsq2 : 0 ≤ s ^ 2 * omega ^ 2 := by positivity
    rw [h_id]; linarith
  · have h_id : (-1 / 2 : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) * (-1 / 2) ^ 2 +
        (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s + 2 / 21 * omega ^ 2 * s -
          32 / 63 * omega ^ 2 * s ^ 2) * (-1 / 2) - (-2 / 21 - 2 / 21 * omega ^ 2 * s) =
        -5 / 168 - 4 / 7 * s - 19 / 63 * s * omega + 1 / 21 * s * omega ^ 2 +
          16 / 63 * s ^ 2 * omega ^ 2 := by ring
    have h1 : 0 ≤ s * omega := mul_nonneg hs0.le hom0
    rw [h_id]; linarith
  · have h1 : 0 ≤ s * omega ^ 2 := by positivity
    linarith

/-- **Figure 5 (`Lambda1`–`Lambda4`) Continuous Complex-Conjugate Chebyshev Sweep**: at `omega = 1`,
`a = 1`, `dx ≠ 0`, and `11 / 100 ≤ |dt / dx| ≤ 4 / 25`,
`slPrintedZeroNeighborAmpMatrix` at `chebyshevGaussCenteredNode 2 dx` has a non-real
complex-conjugate eigenvalue pair and all eigenvalues strictly inside `‖μ‖ < 1`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_chebyshev_complex_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 11 / 100 ≤ |dt / dx|) (hr1 : |dt / dx| ≤ 4 / 25) :
    slConjPairUnitDiskSpectrum
      (slPrintedZeroNeighborAmpMatrix 1 1 dt dx (chebyshevGaussCenteredNode 2 dx)) := by
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hs_mem : s ∈ Set.Icc (121 / 10000 : ℝ) (16 / 625) := by
    have h := sq_mem_Icc_of_abs (by norm_num) hr0 hr1; norm_num at h; exact h
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slPrintedZeroNeighborAmpMatrix 1 1 dt dx
      (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (-38 / 21 + 4 / 7 * s) * Polynomial.X ^ 2 +
        Polynomial.C (19 / 21 + 98 / 63 * s - 32 / 63 * s ^ 2) * Polynomial.X -
        Polynomial.C (-2 / 21 - 2 / 21 * s) := by
    rw [hcp, hr4, show (-38 / 21 + 16 / 9 * s - 76 / 63 * 1 * s) = -38 / 21 + 4 / 7 * s by ring,
      show (19 / 21 + 16 / 63 * s + 76 / 63 * 1 * s + 2 / 21 * 1 ^ 2 * s -
        32 / 63 * 1 ^ 2 * s ^ 2) = 19 / 21 + 98 / 63 * s - 32 / 63 * s ^ 2 by ring,
      show (-2 / 21 - 2 / 21 * 1 ^ 2 * s) = -2 / 21 - 2 / 21 * s by ring]
  have hdisc : cubicDisc (-38 / 21 + 4 / 7 * s) (19 / 21 + 98 / 63 * s - 32 / 63 * s ^ 2)
      (-2 / 21 - 2 / 21 * s) < 0 := by
    let Q : ℝ → ℝ := fun x ↦ cubicDisc (-38 / 21 + 4 / 7 * x)
      (19 / 21 + 98 / 63 * x - 32 / 63 * x ^ 2) (-2 / 21 - 2 / 21 * x)
    exact poly6_neg_of_Icc (Q := Q) (a := 121 / 10000) (b := 16 / 625)
      (b0 := -35581291984932687191 / 296754455566406250000000)
      (b1 := -2312197748159565913 / 1099090576171875000)
      (b2 := -861350213428306391 / 42732641601562500)
      (b3 := -130657333931312 / 17093056640625) (b4 := 458524375936 / 27348890625)
      (b5 := -424554496 / 72930375) (b6 := 1064960 / 1750329)
      (by norm_num) (fun x ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) hs_mem
  have hs_lo := hs_mem.1
  have hs_hi := hs_mem.2
  have hs2_lo : (121 / 10000 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  refine slConjPairUnitDiskSpectrum_of_cubic hcp' hdisc (a0 := -1 / 4) (a1 := -1 / 8)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (fun x hx ↦ ?_)
  · nlinarith [hs_lo, hs_hi, hs2_lo]
  · nlinarith [hs_lo, hs_hi, hs2_lo]
  · refine ⟨by linarith [hx.2], ?_⟩
    rw [div_lt_one_of_neg (by linarith [hx.2])]; linarith [hx.2, hs_hi]

/-- **Figure 5 (`Lambda1`–`Lambda4`) Chebyshev Branch-Merging Threshold**: for every
`omega ∈ [0, 3]`, there exists `r ∈ (1 / 10, 4 / 25)` where the cubic discriminant of
`slPrintedZeroNeighborAmpMatrix` (`chebyshevGaussCenteredNode 2`, `a = 1`) vanishes. -/
theorem slPrintedZeroNeighborAmpMatrix_two_chebyshev_merge_exists
    {omega : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) :
    ∃ r ∈ Set.Ioo (1 / 10 : ℝ) (4 / 25),
      let s := r ^ 2
      let c2 := -38 / 21 + 16 / 9 * s - 76 / 63 * omega * s
      let c1 := 19 / 21 + 16 / 63 * s + 76 / 63 * omega * s +
        2 / 21 * omega ^ 2 * s - 32 / 63 * omega ^ 2 * s ^ 2
      let c0 := -2 / 21 - 2 / 21 * omega ^ 2 * s
      18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
        4 * c1 ^ 3 - 27 * (-c0) ^ 2 = 0 := by
  let D : ℝ → ℝ := fun r ↦
    let s := r ^ 2
    cubicDisc (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s)
      (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s +
        2 / 21 * omega ^ 2 * s - 32 / 63 * omega ^ 2 * s ^ 2)
      (-2 / 21 - 2 / 21 * omega ^ 2 * s)
  have hD_pos : 0 < D (1 / 10) := by
    let Q : ℝ → ℝ := fun w ↦ -cubicDisc
      (-38 / 21 + 16 / 9 * (1 / 100) - 76 / 63 * w * (1 / 100))
      (19 / 21 + 16 / 63 * (1 / 100) + 76 / 63 * w * (1 / 100) +
        2 / 21 * w ^ 2 * (1 / 100) - 32 / 63 * w ^ 2 * (1 / 100) ^ 2)
      (-2 / 21 - 2 / 21 * w ^ 2 * (1 / 100))
    have hQ : Q omega < 0 := poly6_neg_of_Icc (a := 0) (b := 3)
      (b0 := -35990387044 / 6153500390625) (b1 := 3586822052 / 2051166796875)
      (b2 := -3749307077 / 51279169921875) (b3 := -1222039853 / 30767501953125)
      (b4 := 19986461377 / 5127916992187500) (b5 := -5253329 / 52325683593750)
      (b6 := 8655397 / 3076750195312500)
      (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hom0, hom3⟩
    have hD_eq : D (1 / 10) = -Q omega := by dsimp [D, Q]; norm_num
    linarith
  have hD_neg : D (4 / 25) < 0 := by
    let Q : ℝ → ℝ := fun w ↦ cubicDisc
      (-38 / 21 + 16 / 9 * (16 / 625) - 76 / 63 * w * (16 / 625))
      (19 / 21 + 16 / 63 * (16 / 625) + 76 / 63 * w * (16 / 625) +
        2 / 21 * w ^ 2 * (16 / 625) - 32 / 63 * w ^ 2 * (16 / 625) ^ 2)
      (-2 / 21 - 2 / 21 * w ^ 2 * (16 / 625))
    have hQ : Q omega < 0 := poly6_neg_of_Icc (a := 0) (b := 3)
      (b0 := -55732594422839996 / 2403711090087890625)
      (b1 := -8264409462309632 / 801237030029296875)
      (b2 := 489182678760773248 / 500773143768310546875)
      (b3 := 2176958707724288 / 6131916046142578125)
      (b4 := -14058761343527891968 / 312983214855194091796875)
      (b5 := 478995425237270528 / 312983214855194091796875)
      (b6 := -6214671575154688 / 187789928913116455078125)
      (by norm_num) (fun w ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hom0, hom3⟩
    have hD_eq : D (4 / 25) = Q omega := by dsimp [D, Q]; norm_num
    linarith
  have hDc : ContinuousOn D (Set.Icc (1 / 10) (4 / 25)) := by dsimp [D, cubicDisc]; fun_prop
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 4 / 25) hDc
    ⟨hD_neg.le, hD_pos.le⟩
  have hr_lo : (1 / 10 : ℝ) < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_zero; linarith
  have hr_hi : r < (4 / 25 : ℝ) := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_zero; linarith
  exact ⟨r, ⟨hr_lo, hr_hi⟩, hr_zero⟩

/-- **Figure 5 (`Lambda1`–`Lambda4`) Chebyshev Lower-Branch Limit (`r → 0+`)**: for every
`omega ∈ [0, 3]` and `dx ≠ 0`, `slPrintedZeroNeighborAmpMatrix` (`chebyshevGaussCenteredNode 2`,
`a = 1`) admits an eigenvalue branch `μ r ∈ (-1, -1 + 8 * r ^ 2)` for `r ∈ (0, 1 / 20)` converging
to `-1` as `r → 0+`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_chebyshev_lowerBranch_tendsto_neg_one
    {omega : ℝ} (hom0 : 0 ≤ omega) (hom3 : omega ≤ 3) {dx : ℝ} (hdx : dx ≠ 0) :
    ∃ μ : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 20),
        μ r ∈ Set.Ioo (-1 : ℝ) (-1 + 8 * r ^ 2) ∧
          μ r ∈ spectrum ℝ
            (slPrintedZeroNeighborAmpMatrix omega 1 (r * dx) dx
              (chebyshevGaussCenteredNode 2 dx))) ∧
      Filter.Tendsto μ (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  refine exists_branch_in_Ioo_tendsto (by norm_num : (0 : ℝ) < 1 / 20)
    tendsto_const_nhds (tendsto_const_add_mul_sq (-1) 8) fun r ⟨hr0, hr1⟩ ↦ ?_
  have hcp := charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev omega (r * dx) hdx
  dsimp only at hcp
  rw [show r * dx / dx = r by field_simp [hdx]] at hcp
  set s : ℝ := r ^ 2
  have hs0 : 0 < s := sq_pos_of_ne_zero hr0.ne'
  have hs1 : s < 1 / 400 := by dsimp [s]; nlinarith
  have hom_sq : omega ^ 2 ≤ 9 := by nlinarith
  have hs_om2 : s * omega ^ 2 < 9 / 400 := by nlinarith
  have hlo : (-1 : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * r ^ 2 - 76 / 63 * omega * r ^ 2) * (-1) ^ 2 +
      (19 / 21 + 16 / 63 * r ^ 2 + 76 / 63 * omega * r ^ 2 + 2 / 21 * omega ^ 2 * r ^ 2 -
        32 / 63 * omega ^ 2 * r ^ 4) * (-1) - (-2 / 21 - 2 / 21 * omega ^ 2 * r ^ 2) < 0 := by
    have h_id : (-1 : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) * (-1) ^ 2 +
        (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s + 2 / 21 * omega ^ 2 * s -
          32 / 63 * omega ^ 2 * s ^ 2) * (-1) - (-2 / 21 - 2 / 21 * omega ^ 2 * s) =
        -(32 / 63 * s * (4 - s * omega ^ 2)) := by ring
    rw [show r ^ 4 = s ^ 2 by dsimp [s]; ring, h_id]; nlinarith
  have hhi : 0 < (-1 + 8 * r ^ 2 : ℝ) ^ 3 -
      (-38 / 21 + 16 / 9 * r ^ 2 - 76 / 63 * omega * r ^ 2) * (-1 + 8 * r ^ 2) ^ 2 +
      (19 / 21 + 16 / 63 * r ^ 2 + 76 / 63 * omega * r ^ 2 + 2 / 21 * omega ^ 2 * r ^ 2 -
        32 / 63 * omega ^ 2 * r ^ 4) * (-1 + 8 * r ^ 2) -
      (-2 / 21 - 2 / 21 * omega ^ 2 * r ^ 2) := by
    have h_id : (-1 + 8 * s : ℝ) ^ 3 - (-38 / 21 + 16 / 9 * s - 76 / 63 * omega * s) *
          (-1 + 8 * s) ^ 2 +
        (19 / 21 + 16 / 63 * s + 76 / 63 * omega * s + 2 / 21 * omega ^ 2 * s -
          32 / 63 * omega ^ 2 * s ^ 2) * (-1 + 8 * s) -
        (-2 / 21 - 2 / 21 * omega ^ 2 * s) =
        s * (16 / 63 - 320 / 7 * s - 608 / 63 * s * omega + 80 / 63 * s * omega ^ 2 +
          3584 / 9 * s ^ 2 + 4864 / 63 * s ^ 2 * omega - 256 / 63 * s ^ 2 * omega ^ 2) := by ring
    have hs_om : s * omega ≤ 3 / 400 := by nlinarith
    have hs2_om2 : s ^ 2 * omega ^ 2 ≤ 9 / 160000 := by nlinarith
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2_om : 0 ≤ s ^ 2 * omega := by positivity
    have hpos_inner : 0 < 16 / 63 - 320 / 7 * s - 608 / 63 * s * omega +
        80 / 63 * s * omega ^ 2 + 3584 / 9 * s ^ 2 + 4864 / 63 * s ^ 2 * omega -
        256 / 63 * s ^ 2 * omega ^ 2 := by
      have hs_om2_nonneg : 0 ≤ s * omega ^ 2 := by positivity
      linarith
    rw [show r ^ 4 = s ^ 2 by dsimp [s]; ring, h_id]
    exact mul_pos hs0 hpos_inner
  exact exists_root_in_Ioo_of_charpoly hcp (by linarith) hlo hhi

/-! ### Repaired Zero-Neighbor Continuous Sweeps (`omega = 1`, `a = 1`) -/

/-- **Repaired Zero-Neighbor Continuous Real-Spectrum Uniform Sweep**: at `omega = 1`, `a = 1`,
`alpha = 1 / 4`, `dx ≠ 0`, and `0 < |dt / dx| ≤ 3 / 50`, `slZeroNeighborAmpMatrix` has three
distinct real eigenvalues strictly inside `(-1, 1)`. -/
theorem slZeroNeighborAmpMatrix_two_uniform_real_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 0 < |dt / dx|) (hr1 : |dt / dx| ≤ 3 / 50) :
    slThreeRealUnitDiskSpectrum
      (slZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]) := by
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_uniform 1 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hr_eq : 1 * dt / dx = r := by dsimp [r]; ring
  obtain ⟨hs0, hs1⟩ := sq_mem_Ioc_of_abs hr0 hr1
  norm_num at hs1
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (74 / 35 - 188 / 35 * s) * Polynomial.X ^ 2 +
        Polynomial.C (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * Polynomial.X -
        Polynomial.C (54 / 175 - 34 / 175 * s) := by
    rw [hcp, hr_eq, hr4,
      show (74 / 35 - 16 / 7 * s - 108 / 35 * 1 * s) = 74 / 35 - 188 / 35 * s by ring,
      show (249 / 175 + 48 / 35 * s - 108 / 35 * 1 * s - 34 / 175 * 1 ^ 2 * s +
        32 / 35 * 1 ^ 2 * s ^ 2) = 249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2 by ring,
      show (54 / 175 - 34 / 175 * 1 ^ 2 * s) = 54 / 175 - 34 / 175 * s by ring]
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs0
  have hs2_hi : s ^ 2 ≤ (9 / 2500 : ℝ) ^ 2 := by nlinarith
  refine slThreeRealUnitDiskSpectrum_of_cubic hcp' (t0 := 0) (t1 := 11 / 20) (t2 := 4 / 5) (t3 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Repaired Zero-Neighbor Continuous Complex-Conjugate Uniform Sweep**: at `omega = 1`,
`a = 1`, `alpha = 1 / 4`, `dx ≠ 0`, and `2 / 25 ≤ |dt / dx| ≤ 1 / 5`, `slZeroNeighborAmpMatrix`
has a non-real complex-conjugate eigenvalue pair and all eigenvalues strictly inside `‖μ‖ < 1`. -/
theorem slZeroNeighborAmpMatrix_two_uniform_complex_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 2 / 25 ≤ |dt / dx|) (hr1 : |dt / dx| ≤ 1 / 5) :
    slConjPairUnitDiskSpectrum
      (slZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]) := by
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_uniform 1 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hs_mem : s ∈ Set.Icc (4 / 625 : ℝ) (1 / 25) := by
    have h := sq_mem_Icc_of_abs (by norm_num) hr0 hr1
    norm_num at h
    exact h
  have hr_eq : 1 * dt / dx = r := by dsimp [r]; ring
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (74 / 35 - 188 / 35 * s) * Polynomial.X ^ 2 +
        Polynomial.C (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * Polynomial.X -
        Polynomial.C (54 / 175 - 34 / 175 * s) := by
    rw [hcp, hr_eq, hr4,
      show (74 / 35 - 16 / 7 * s - 108 / 35 * 1 * s) = 74 / 35 - 188 / 35 * s by ring,
      show (249 / 175 + 48 / 35 * s - 108 / 35 * 1 * s - 34 / 175 * 1 ^ 2 * s +
        32 / 35 * 1 ^ 2 * s ^ 2) = 249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2 by ring,
      show (54 / 175 - 34 / 175 * 1 ^ 2 * s) = 54 / 175 - 34 / 175 * s by ring]
  have hdisc : cubicDisc (74 / 35 - 188 / 35 * s) (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2)
      (54 / 175 - 34 / 175 * s) < 0 := by
    let Q : ℝ → ℝ := fun x ↦ cubicDisc (74 / 35 - 188 / 35 * x)
      (249 / 175 - 334 / 175 * x + 32 / 35 * x ^ 2) (54 / 175 - 34 / 175 * x)
    rcases le_total s (1 / 64) with hle | hge
    · exact poly6_neg_of_Icc (Q := Q) (a := 4 / 625) (b := 1 / 64)
        (b0 := -31644189650081450844 / 89444220066070556640625)
        (b1 := -8374757865533145288 / 20444393157958984375)
        (b2 := -2214153147886614252 / 45795440673828125)
        (b3 := 413920446999488 / 10467529296875) (b4 := 12012586475328 / 117236328125)
        (b5 := -93532174336 / 937890625) (b6 := 31604736 / 1500625)
        (by norm_num) (fun x ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hs_mem.1, hle⟩
    · exact poly6_neg_of_Icc (Q := Q) (a := 1 / 64) (b := 1 / 25)
        (b0 := -258542122779 / 31470387200000) (b1 := -317471561109 / 245862400000)
        (b2 := -1813345442721 / 38416000000) (b3 := 6488656201 / 150062500)
        (b4 := 3672469404 / 37515625) (b5 := -739510784 / 7503125) (b6 := 31604736 / 1500625)
        (by norm_num) (fun x ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) ⟨hge, hs_mem.2⟩
  have hs_lo := hs_mem.1
  have hs_hi := hs_mem.2
  have hs2_lo : (4 / 625 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  have hs2_hi : s ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by nlinarith
  refine slConjPairUnitDiskSpectrum_of_cubic hcp' hdisc (a0 := 2 / 5) (a1 := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (fun x hx ↦ ?_)
  · nlinarith [hs_lo, hs_hi, hs2_hi]
  · nlinarith [hs_lo, hs_hi, hs2_lo]
  · exact ⟨by linarith [hx.1], (div_lt_one (by linarith [hx.1])).mpr (by linarith [hx.1, hs_lo])⟩

/-- **Repaired Zero-Neighbor Uniform Branch-Merging Threshold**: at `omega = 1`, `a = 1`,
`alpha = 1 / 4`, there exists `r ∈ (3 / 50, 2 / 25)` where the cubic discriminant of
`slZeroNeighborAmpMatrix` vanishes. -/
theorem slZeroNeighborAmpMatrix_two_uniform_merge_exists :
    ∃ r ∈ Set.Ioo (3 / 50 : ℝ) (2 / 25),
      let s := r ^ 2
      let c2 := 74 / 35 - 188 / 35 * s
      let c1 := 249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2
      let c0 := 54 / 175 - 34 / 175 * s
      18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
        4 * c1 ^ 3 - 27 * (-c0) ^ 2 = 0 := by
  let D : ℝ → ℝ := fun r ↦
    let s := r ^ 2
    cubicDisc (74 / 35 - 188 / 35 * s) (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2)
      (54 / 175 - 34 / 175 * s)
  have hD_pos : 0 < D (3 / 50) := by dsimp [D, cubicDisc]; norm_num
  have hD_neg : D (2 / 25) < 0 := by dsimp [D, cubicDisc]; norm_num
  have hDc : ContinuousOn D (Set.Icc (3 / 50) (2 / 25)) := by dsimp [D, cubicDisc]; fun_prop
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (3 / 50 : ℝ) ≤ 2 / 25) hDc
    ⟨hD_neg.le, hD_pos.le⟩
  have hr_lo : (3 / 50 : ℝ) < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_zero; linarith
  have hr_hi : r < (2 / 25 : ℝ) := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_zero; linarith
  exact ⟨r, ⟨hr_lo, hr_hi⟩, hr_zero⟩

/-- **Repaired Zero-Neighbor Uniform Unit-Branch Limit (`r → 0+`)**: at `omega = 1`, `a = 1`,
`alpha = 1 / 4`, and `dx ≠ 0`, `slZeroNeighborAmpMatrix` admits an eigenvalue branch
`μ r ∈ (1 - 20 * r ^ 2, 1)` for `r ∈ (0, 1 / 50)` converging to `1` as `r → 0+`. -/
theorem slZeroNeighborAmpMatrix_two_uniform_unitBranch_tendsto_one {dx : ℝ} (hdx : dx ≠ 0) :
    ∃ μ : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 50),
        μ r ∈ Set.Ioo (1 - 20 * r ^ 2 : ℝ) 1 ∧
          μ r ∈ spectrum ℝ
            (slZeroNeighborAmpMatrix 1 1 (r * dx) dx ![-1 / 4 * dx, 0, 1 / 4 * dx])) ∧
      Filter.Tendsto μ (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine exists_branch_in_Ioo_tendsto (by norm_num : (0 : ℝ) < 1 / 50)
    (tendsto_const_sub_mul_sq 1 20) tendsto_const_nhds fun r ⟨hr0, hr1⟩ ↦ ?_
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_uniform 1 1 (r * dx) hdx
  dsimp only at hcp
  rw [show 1 * (r * dx) / dx = r by field_simp [hdx]] at hcp
  set s : ℝ := r ^ 2
  have hs0 : 0 < s := sq_pos_of_ne_zero hr0.ne'
  have hs1 : s < 1 / 2500 := by dsimp [s]; nlinarith
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 (r * dx) dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (74 / 35 - 188 / 35 * s) * Polynomial.X ^ 2 +
        Polynomial.C (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * Polynomial.X -
        Polynomial.C (54 / 175 - 34 / 175 * s) := by
    rw [hcp, hr4,
      show (74 / 35 - 16 / 7 * s - 108 / 35 * 1 * s) = 74 / 35 - 188 / 35 * s by ring,
      show (249 / 175 + 48 / 35 * s - 108 / 35 * 1 * s - 34 / 175 * 1 ^ 2 * s +
        32 / 35 * 1 ^ 2 * s ^ 2) = 249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2 by ring,
      show (54 / 175 - 34 / 175 * 1 ^ 2 * s) = 54 / 175 - 34 / 175 * s by ring]
  have hlo : (1 - 20 * s : ℝ) ^ 3 - (74 / 35 - 188 / 35 * s) * (1 - 20 * s) ^ 2 +
      (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * (1 - 20 * s) - (54 / 175 - 34 / 175 * s) <
      0 := by
    have h_id : (1 - 20 * s : ℝ) ^ 3 - (74 / 35 - 188 / 35 * s) * (1 - 20 * s) ^ 2 +
        (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * (1 - 20 * s) - (54 / 175 - 34 / 175 * s) =
        s * (-8 / 35 + 6248 / 35 * s - 41088 / 7 * s ^ 2) := by ring
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hneg_inner : -8 / 35 + 6248 / 35 * s - 41088 / 7 * s ^ 2 < 0 := by linarith
    rw [h_id]
    exact mul_neg_of_pos_of_neg hs0 hneg_inner
  have hhi : 0 < (1 : ℝ) ^ 3 - (74 / 35 - 188 / 35 * s) * (1) ^ 2 +
      (249 / 175 - 334 / 175 * s + 32 / 35 * s ^ 2) * 1 - (54 / 175 - 34 / 175 * s) := by
    nlinarith [sq_pos_of_pos hs0]
  exact exists_root_in_Ioo_of_charpoly hcp' (by linarith) hlo hhi

/-- **Repaired Zero-Neighbor Continuous Real-Spectrum Chebyshev Sweep**: at `omega = 1`, `a = 1`,
`chebyshevGaussCenteredNode 2 dx`, `dx ≠ 0`, and `0 < |dt / dx| ≤ 1 / 25`,
`slZeroNeighborAmpMatrix` has three distinct real eigenvalues strictly inside `(-1, 1)`. -/
theorem slZeroNeighborAmpMatrix_two_chebyshev_real_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 0 < |dt / dx|) (hr1 : |dt / dx| ≤ 1 / 25) :
    slThreeRealUnitDiskSpectrum
      (slZeroNeighborAmpMatrix 1 1 dt dx (chebyshevGaussCenteredNode 2 dx)) := by
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_chebyshev 1 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hr_eq : 1 * dt / dx = r := by dsimp [r]; ring
  obtain ⟨hs0, hs1⟩ := sq_mem_Ioc_of_abs hr0 hr1
  norm_num at hs1
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 dt dx (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (50 / 21 - 260 / 63 * s) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * Polynomial.X -
        Polynomial.C (10 / 21 - 2 / 21 * s) := by
    rw [hcp, hr_eq, hr4,
      show (50 / 21 - 16 / 9 * s - 148 / 63 * 1 * s) = 50 / 21 - 260 / 63 * s by ring,
      show (13 / 7 + 80 / 63 * s - 148 / 63 * 1 * s - 2 / 21 * 1 ^ 2 * s +
        32 / 63 * 1 ^ 2 * s ^ 2) = 13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2 by ring,
      show (10 / 21 - 2 / 21 * 1 ^ 2 * s) = 10 / 21 - 2 / 21 * s by ring]
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs0
  have hs2_hi : s ^ 2 ≤ (1 / 625 : ℝ) ^ 2 := by nlinarith
  refine slThreeRealUnitDiskSpectrum_of_cubic hcp' (t0 := 0) (t1 := 7 / 10) (t2 := 9 / 10) (t3 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Repaired Zero-Neighbor Continuous Complex-Conjugate Chebyshev Sweep**: at `omega = 1`,
`a = 1`, `chebyshevGaussCenteredNode 2 dx`, `dx ≠ 0`, and `3 / 50 ≤ |dt / dx| ≤ 3 / 20`,
`slZeroNeighborAmpMatrix` has a non-real complex-conjugate eigenvalue pair and all eigenvalues
strictly inside `‖μ‖ < 1`. -/
theorem slZeroNeighborAmpMatrix_two_chebyshev_complex_interval
    {dt dx : ℝ} (hdx : dx ≠ 0) (hr0 : 3 / 50 ≤ |dt / dx|) (hr1 : |dt / dx| ≤ 3 / 20) :
    slConjPairUnitDiskSpectrum
      (slZeroNeighborAmpMatrix 1 1 dt dx (chebyshevGaussCenteredNode 2 dx)) := by
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_chebyshev 1 1 dt hdx
  dsimp only at hcp
  set r : ℝ := dt / dx
  set s : ℝ := r ^ 2
  have hs_mem : s ∈ Set.Icc (9 / 2500 : ℝ) (9 / 400) := by
    have h := sq_mem_Icc_of_abs (by norm_num) hr0 hr1
    norm_num at h
    exact h
  have hr_eq : 1 * dt / dx = r := by dsimp [r]; ring
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 dt dx (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (50 / 21 - 260 / 63 * s) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * Polynomial.X -
        Polynomial.C (10 / 21 - 2 / 21 * s) := by
    rw [hcp, hr_eq, hr4,
      show (50 / 21 - 16 / 9 * s - 148 / 63 * 1 * s) = 50 / 21 - 260 / 63 * s by ring,
      show (13 / 7 + 80 / 63 * s - 148 / 63 * 1 * s - 2 / 21 * 1 ^ 2 * s +
        32 / 63 * 1 ^ 2 * s ^ 2) = 13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2 by ring,
      show (10 / 21 - 2 / 21 * 1 ^ 2 * s) = 10 / 21 - 2 / 21 * s by ring]
  have hdisc : cubicDisc (50 / 21 - 260 / 63 * s) (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2)
      (10 / 21 - 2 / 21 * s) < 0 := by
    let Q : ℝ → ℝ := fun x ↦ cubicDisc (50 / 21 - 260 / 63 * x)
      (13 / 7 - 74 / 63 * x + 32 / 63 * x ^ 2) (10 / 21 - 2 / 21 * x)
    exact poly6_neg_of_Icc (Q := Q) (a := 9 / 2500) (b := 9 / 400)
      (b0 := -11554873561932487777 / 23183941841125488281250)
      (b1 := -7837963735969258286 / 18547153472900390625)
      (b2 := -4123677778666961572 / 53415802001953125)
      (b3 := 164065731919744 / 4069775390625) (b4 := 52686874263872 / 1230700078125)
      (b5 := -213388814336 / 9845600625) (b6 := 60964864 / 15752961)
      (by norm_num) (fun x ↦ by dsimp [Q, cubicDisc]; ring) (by norm_num) hs_mem
  have hs_lo := hs_mem.1
  have hs_hi := hs_mem.2
  have hs2_lo : (9 / 2500 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  have hs2_hi : s ^ 2 ≤ (9 / 400 : ℝ) ^ 2 := by nlinarith
  refine slConjPairUnitDiskSpectrum_of_cubic hcp' hdisc (a0 := 1 / 2) (a1 := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (fun x hx ↦ ?_)
  · nlinarith [hs_lo, hs_hi, hs2_hi]
  · nlinarith [hs_lo, hs_hi, hs2_lo]
  · exact ⟨by linarith [hx.1], (div_lt_one (by linarith [hx.1])).mpr (by linarith [hx.1, hs_lo])⟩

/-- **Repaired Zero-Neighbor Chebyshev Branch-Merging Threshold**: at `omega = 1`, `a = 1`,
`chebyshevGaussCenteredNode 2`, there exists `r ∈ (1 / 25, 3 / 50)` where the cubic discriminant
of `slZeroNeighborAmpMatrix` vanishes. -/
theorem slZeroNeighborAmpMatrix_two_chebyshev_merge_exists :
    ∃ r ∈ Set.Ioo (1 / 25 : ℝ) (3 / 50),
      let s := r ^ 2
      let c2 := 50 / 21 - 260 / 63 * s
      let c1 := 13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2
      let c0 := 10 / 21 - 2 / 21 * s
      18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
        4 * c1 ^ 3 - 27 * (-c0) ^ 2 = 0 := by
  let D : ℝ → ℝ := fun r ↦
    let s := r ^ 2
    cubicDisc (50 / 21 - 260 / 63 * s) (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2)
      (10 / 21 - 2 / 21 * s)
  have hD_pos : 0 < D (1 / 25) := by dsimp [D, cubicDisc]; norm_num
  have hD_neg : D (3 / 50) < 0 := by dsimp [D, cubicDisc]; norm_num
  have hDc : ContinuousOn D (Set.Icc (1 / 25) (3 / 50)) := by dsimp [D, cubicDisc]; fun_prop
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 25 : ℝ) ≤ 3 / 50) hDc
    ⟨hD_neg.le, hD_pos.le⟩
  have hr_lo : (1 / 25 : ℝ) < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_zero; linarith
  have hr_hi : r < (3 / 50 : ℝ) := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_zero; linarith
  exact ⟨r, ⟨hr_lo, hr_hi⟩, hr_zero⟩

/-- **Repaired Zero-Neighbor Chebyshev Unit-Branch Limit (`r → 0+`)**: at `omega = 1`, `a = 1`,
`chebyshevGaussCenteredNode 2 dx`, and `dx ≠ 0`, `slZeroNeighborAmpMatrix` admits an eigenvalue
branch `μ r ∈ (1 - 35 * r ^ 2, 1)` for `r ∈ (0, 1 / 50)` converging to `1` as `r → 0+`. -/
theorem slZeroNeighborAmpMatrix_two_chebyshev_unitBranch_tendsto_one {dx : ℝ} (hdx : dx ≠ 0) :
    ∃ μ : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 50),
        μ r ∈ Set.Ioo (1 - 35 * r ^ 2 : ℝ) 1 ∧
          μ r ∈ spectrum ℝ
            (slZeroNeighborAmpMatrix 1 1 (r * dx) dx (chebyshevGaussCenteredNode 2 dx))) ∧
      Filter.Tendsto μ (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine exists_branch_in_Ioo_tendsto (by norm_num : (0 : ℝ) < 1 / 50)
    (tendsto_const_sub_mul_sq 1 35) tendsto_const_nhds fun r ⟨hr0, hr1⟩ ↦ ?_
  have hcp := charpoly_slZeroNeighborAmpMatrix_two_chebyshev 1 1 (r * dx) hdx
  dsimp only at hcp
  rw [show 1 * (r * dx) / dx = r by field_simp [hdx]] at hcp
  set s : ℝ := r ^ 2
  have hs0 : 0 < s := sq_pos_of_ne_zero hr0.ne'
  have hs1 : s < 1 / 2500 := by dsimp [s]; nlinarith
  have hr4 : r ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hcp' : (slZeroNeighborAmpMatrix 1 1 (r * dx) dx
      (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (50 / 21 - 260 / 63 * s) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * Polynomial.X -
        Polynomial.C (10 / 21 - 2 / 21 * s) := by
    rw [hcp, hr4,
      show (50 / 21 - 16 / 9 * s - 148 / 63 * 1 * s) = 50 / 21 - 260 / 63 * s by ring,
      show (13 / 7 + 80 / 63 * s - 148 / 63 * 1 * s - 2 / 21 * 1 ^ 2 * s +
        32 / 63 * 1 ^ 2 * s ^ 2) = 13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2 by ring,
      show (10 / 21 - 2 / 21 * 1 ^ 2 * s) = 10 / 21 - 2 / 21 * s by ring]
  have hlo : (1 - 35 * s : ℝ) ^ 3 - (50 / 21 - 260 / 63 * s) * (1 - 35 * s) ^ 2 +
      (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * (1 - 35 * s) - (10 / 21 - 2 / 21 * s) <
      0 := by
    have h_id : (1 - 35 * s : ℝ) ^ 3 - (50 / 21 - 260 / 63 * s) * (1 - 35 * s) ^ 2 +
        (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * (1 - 35 * s) - (10 / 21 - 2 / 21 * s) =
        s * (-2 / 7 + 32197 / 63 * s - 340535 / 9 * s ^ 2) := by ring
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hneg_inner : -2 / 7 + 32197 / 63 * s - 340535 / 9 * s ^ 2 < 0 := by linarith
    rw [h_id]
    exact mul_neg_of_pos_of_neg hs0 hneg_inner
  have hhi : 0 < (1 : ℝ) ^ 3 - (50 / 21 - 260 / 63 * s) * (1) ^ 2 +
      (13 / 7 - 74 / 63 * s + 32 / 63 * s ^ 2) * 1 - (10 / 21 - 2 / 21 * s) := by
    nlinarith [sq_pos_of_pos hs0]
  exact exists_root_in_Ioo_of_charpoly hcp' (by linarith) hlo hhi

end ContinuousP2Sweeps

end Papers.arxiv_2212_11407
end
