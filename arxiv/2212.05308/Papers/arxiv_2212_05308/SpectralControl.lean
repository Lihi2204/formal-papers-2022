/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05308.AutonomizedSystem
public import Papers.arxiv_2212_05308.SpectralBundles

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Spectral Characterization of Reachable and Controllable Sets

Formalizes Section 4 (up to the spectral sandwich theorem and `d`-period interior shift) of
Colonius, Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean axioms: subsequence
alignment of powers of complex numbers of modulus at least `1` with the real line, open-convex
subspace absorption, inclusion of center-unstable fibers in period-union reachable sets, uniform
boundedness and convexity of the stable and unstable core slices, the `d`-period propagator
interior shift on autonomized reachable and controllable sets, and the spectral Whitney-sum
sandwich characterization of `interior (autonomizedReachableFrom ...)` and
`interior (autonomizedControllableTo ...)`.

## Main declarations

- `Papers.arxiv_2212_05308.exists_subseq_mul_real_of_one_le_norm`,
  `Papers.arxiv_2212_05308.open_convex_add_submodule_eq_self`
- `Papers.arxiv_2212_05308.centerUnstableFiber_subset_reachablePeriodUnion`,
  `Papers.arxiv_2212_05308.centerStableFiber_subset_controllablePeriodUnion`
- `Papers.arxiv_2212_05308.dPeriodPropagator`, `Papers.arxiv_2212_05308.stableCoreSlice`,
  `Papers.arxiv_2212_05308.unstableCoreSlice`, `Papers.arxiv_2212_05308.stableCoreBundle`,
  `Papers.arxiv_2212_05308.unstableCoreBundle`,
  `Papers.arxiv_2212_05308.exists_norm_le_stableCoreSlice`,
  `Papers.arxiv_2212_05308.exists_norm_le_unstableCoreSlice`
- `Papers.arxiv_2212_05308.fiberwiseImage_dPeriodPropagator_subset_interior_reachable`,
  `Papers.arxiv_2212_05308.fiberwiseImage_dPeriodPropagator_symm_subset_interior_controllable`,
  `Papers.arxiv_2212_05308.autonomizedReachableFrom_spectral_sandwich`,
  `Papers.arxiv_2212_05308.autonomizedControllableTo_spectral_sandwich`,
  `Papers.arxiv_2212_05308.spectral_characterization_reachable_controllable`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Lemma 4.1 (, `lines 753–799`): `exists_subseq_mul_real_of_one_le_norm`.
  - Lemma 4.2 (, `lines 804–960`): `open_convex_add_submodule_eq_self`,
    `centerUnstableFiber_subset_reachablePeriodUnion`,
    `centerStableFiber_subset_controllablePeriodUnion`.
  - Theorem 4.3 (, `lines 977–1146`) and `d`-period interior shift
    (`lines 1037–1069`, `1258–1282`): `dPeriodPropagator`, `stableCoreSlice`, `unstableCoreSlice`,
    `stableCoreBundle`, `unstableCoreBundle`, `exists_norm_le_stableCoreSlice`,
    `exists_norm_le_unstableCoreSlice`,
    `fiberwiseImage_dPeriodPropagator_subset_interior_reachable`,
    `fiberwiseImage_dPeriodPropagator_symm_subset_interior_controllable`,
    `autonomizedReachableFrom_spectral_sandwich`, `autonomizedControllableTo_spectral_sandwich`,
    `spectral_characterization_reachable_controllable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Module Module.End Set Topology
open scoped ENNReal Pointwise TensorProduct Topology

/-! ### 1. Complex power alignment and open-convex subspace absorption -/

section ComplexAndConvex

private lemma exists_ge_pow_mul_eq_ofReal {δ : ℝ} (hδ : 0 < δ) {μ : ℂ} (hμ : 1 ≤ ‖μ‖)
    {m : ℕ} (_hm : 1 ≤ m) :
    ∃ (N : ℕ) (a : ℂ) (r : ℝ), m ≤ N ∧ ‖a‖ < δ ∧ μ ^ N * a = (r : ℂ) ∧ δ / 2 ≤ r := by
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le zero_lt_one hμ
  let u : ℂ := μ / (‖μ‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, div_self hμ_pos.ne']
  have hμ_eq : μ = (‖μ‖ : ℂ) * u := by
    dsimp only [u]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμ_pos.ne')]
  let g : ℕ → ℂ := fun j ↦ u ^ (m * j)
  have hg_mem : ∀ j : ℕ, g j ∈ Metric.sphere (0 : ℂ) 1 := fun j ↦ by simp [g, norm_pow, hu_norm]
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hg_mem
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tend (1 / 4) (by norm_num)
  let i : ℕ := φ N₀; let j : ℕ := φ (N₀ + 1)
  have hij : i < j := hφ_mono (Nat.lt_succ_self N₀)
  let N : ℕ := m * (j - i)
  have hN_ge : m ≤ N := le_mul_of_one_le_right (Nat.zero_le m) (Nat.sub_pos_of_lt hij)
  have hdist : ‖g j - g i‖ < 1 / 2 := by
    rw [← dist_eq_norm]
    calc dist (g j) (g i) ≤ dist (g j) x + dist x (g i) := dist_triangle (g j) x (g i)
      _ = dist (g (φ (N₀ + 1))) x + dist (g (φ N₀)) x := by rw [dist_comm x (g i)]
      _ < 1 / 4 + 1 / 4 := add_lt_add (hN₀ (N₀ + 1) (Nat.le_succ N₀)) (hN₀ N₀ le_rfl)
      _ = 1 / 2 := by norm_num
  have huN_sub : ‖u ^ N - 1‖ < 1 / 2 := by
    have hmul : (u ^ N - 1) * u ^ (m * i) = g j - g i := by
      dsimp only [g, N]; rw [sub_mul, one_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hij.le]
    calc ‖u ^ N - 1‖ = ‖u ^ N - 1‖ * ‖u ^ (m * i)‖ := by simp [norm_pow, hu_norm]
      _ = ‖g j - g i‖ := by rw [← norm_mul, hmul]
      _ < 1 / 2 := hdist
  have huN_re : 1 / 2 < (u ^ N).re := by
    have h1 := Complex.abs_re_le_norm (u ^ N - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1, huN_sub]
  have huN_im : |(u ^ N).im| < (u ^ N).re := by
    have h1 := Complex.abs_im_le_norm (u ^ N - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    exact (h1.trans_lt huN_sub).trans huN_re
  have huN_re_pos : 0 < (u ^ N).re := by linarith
  let t : ℝ := -(u ^ N).im / (u ^ N).re
  have ht_abs : |t| < 1 := by
    dsimp only [t]; rw [abs_div, abs_neg, abs_of_pos huN_re_pos]
    exact (div_lt_one huN_re_pos).mpr huN_im
  let a : ℂ := ((δ / 2 : ℝ) : ℂ) + (((δ / 2) * t : ℝ) : ℂ) * Complex.I
  have ha_re : a.re = δ / 2 := by simp [a]
  have ha_im : a.im = (δ / 2) * t := by simp [a]
  have ha_norm_lt : ‖a‖ < δ := by
    calc ‖a‖ ≤ ‖((δ / 2 : ℝ) : ℂ)‖ + ‖(((δ / 2) * t : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ / 2 + (δ / 2) * |t| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity)]
      _ < δ / 2 + (δ / 2) * 1 := by gcongr
      _ = δ := by ring
  have hua_im : (u ^ N * a).im = 0 := by
    rw [Complex.mul_im, ha_re, ha_im]; dsimp only [t]; field_simp [huN_re_pos.ne']; ring
  have hua_re_nn : 0 ≤ (u ^ N * a).re := by
    rw [Complex.mul_re, ha_re, ha_im]; dsimp only [t]
    have h2 : 0 ≤ -(u ^ N).im * (δ / 2 * (-(u ^ N).im / (u ^ N).re)) := by
      rw [show -(u ^ N).im * (δ / 2 * (-(u ^ N).im / (u ^ N).re)) =
        (δ / 2) * ((u ^ N).im ^ 2 / (u ^ N).re) by ring]; positivity
    linarith [show 0 ≤ (u ^ N).re * (δ / 2) by positivity]
  let r₀ : ℝ := (u ^ N * a).re
  have hua_eq : u ^ N * a = (r₀ : ℂ) := Complex.ext rfl (by simp [hua_im])
  have hua_ge : δ / 2 ≤ r₀ := by
    have hn : ‖u ^ N * a‖ = r₀ := by
      rw [hua_eq, Complex.norm_real, Real.norm_of_nonneg hua_re_nn]
    rw [← hn, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
    calc δ / 2 = |a.re| := by rw [ha_re, abs_of_pos (by positivity)]
      _ ≤ ‖a‖ := Complex.abs_re_le_norm a
  refine ⟨N, a, ‖μ‖ ^ N * r₀, hN_ge, ha_norm_lt, ?_, ?_⟩
  · calc μ ^ N * a = ((‖μ‖ : ℂ) * u) ^ N * a := by rw [← hμ_eq]
      _ = ((‖μ‖ ^ N : ℝ) : ℂ) * (u ^ N * a) := by rw [mul_pow, Complex.ofReal_pow, mul_assoc]
      _ = ((‖μ‖ ^ N * r₀ : ℝ) : ℂ) := by rw [hua_eq, Complex.ofReal_mul]
  · calc δ / 2 = 1 * (δ / 2) := (one_mul _).symm
      _ ≤ ‖μ‖ ^ N * r₀ := mul_le_mul (one_le_pow₀ hμ) hua_ge (by positivity)
          (pow_nonneg (norm_nonneg μ) N)

private lemma exists_gap_subseq_mul_eq_ofReal {δ : ℝ} (hδ : 0 < δ) {μ : ℂ} (hμ : 1 ≤ ‖μ‖)
    (step : ℕ) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℂ) (r : ℕ → ℝ), (∀ k : ℕ, n k + max step 1 ≤ n (k + 1)) ∧
      ∀ k : ℕ, ‖a k‖ < δ ∧ μ ^ n k * a k = (r k : ℂ) ∧ δ / 2 ≤ r k := by
  let next (m : ℕ) : ℕ × ℂ × ℝ :=
    let h := exists_ge_pow_mul_eq_ofReal hδ hμ (le_max_right m 1)
    (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  have hnext (m : ℕ) : max m 1 ≤ (next m).1 ∧ ‖(next m).2.1‖ < δ ∧
      μ ^ (next m).1 * (next m).2.1 = ((next m).2.2 : ℂ) ∧ δ / 2 ≤ (next m).2.2 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_ge_pow_mul_eq_ofReal hδ hμ (le_max_right m 1))))
  let seq : ℕ → ℕ × ℂ × ℝ := Nat.rec (next 1) fun _ p ↦ next (p.1 + max step 1)
  have hseq_eq (k : ℕ) : ∃ m : ℕ, seq k = next m := by
    cases k with | zero => exact ⟨1, rfl⟩ | succ k => exact ⟨(seq k).1 + max step 1, rfl⟩
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2,
    fun k ↦ (le_max_left ((seq k).1 + max step 1) 1).trans (hnext _).1, fun k ↦ ?_⟩
  obtain ⟨m, hm⟩ := hseq_eq k; dsimp only; rw [hm]
  exact ⟨(hnext m).2.1, (hnext m).2.2.1, (hnext m).2.2.2⟩

/-- For every `δ > 0` and `μ ∈ ℂ` with `1 ≤ ‖μ‖`, there exist a strictly increasing sequence
`n : ℕ → ℕ` and scalars `a : ℕ → ℂ` with `‖a k‖ < δ` such that `μ ^ n k * a k` has zero
imaginary part and norm at least `δ / 2` for all `k : ℕ`. -/
theorem exists_subseq_mul_real_of_one_le_norm {δ : ℝ} (hδ : 0 < δ) {μ : ℂ} (hμ : 1 ≤ ‖μ‖) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℂ), StrictMono n ∧
      ∀ k : ℕ, ‖a k‖ < δ ∧ (μ ^ n k * a k).im = 0 ∧ δ / 2 ≤ ‖μ ^ n k * a k‖ := by
  obtain ⟨n, a, r, hstep, hprop⟩ := exists_gap_subseq_mul_eq_ofReal hδ hμ 1
  refine ⟨n, a, strictMono_nat_of_lt_succ fun k ↦ by have hk := hstep k; omega, fun k ↦ ?_⟩
  obtain ⟨ha, hmul, hr⟩ := hprop k
  refine ⟨ha, by rw [hmul, Complex.ofReal_im], ?_⟩
  rwa [hmul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- If an open convex subset `C` of a topological real vector space contains a linear subspace `W`,
then `C` is invariant under translation by `W`, i.e., `C + (W : Set E) = C`. -/
theorem open_convex_add_submodule_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {C : Set E} {W : Submodule ℝ E}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hWC : (W : Set E) ⊆ C) :
    C + (W : Set E) = C := by
  refine Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 0, W.zero_mem, add_zero x⟩
  rintro _ ⟨x, hx, w, hw, rfl⟩
  have hcont : Continuous fun t : ℝ ↦ (1 + t) • x :=
    (continuous_const.add continuous_id).smul continuous_const
  have hmem : (fun t : ℝ ↦ (1 + t) • x) ⁻¹' C ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (hC_open.mem_nhds (by simpa only [add_zero, one_smul]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let t : ℝ := ε / 2; have ht_pos : 0 < t := half_pos hε; have h1t_pos : 0 < 1 + t := by linarith
  have htx : (1 + t) • x ∈ C := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]; exact half_lt_self hε)
  have hcomb := hC_conv htx (hWC (W.smul_mem ((1 + t) / t) hw)) (inv_nonneg.mpr h1t_pos.le)
    (div_nonneg ht_pos.le h1t_pos.le) (by field_simp [h1t_pos.ne'])
  have hcoeff : (t / (1 + t)) * ((1 + t) / t) = 1 := by field_simp [ht_pos.ne', h1t_pos.ne']
  rwa [smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul, smul_smul, hcoeff, one_smul] at hcomb

private lemma submodule_iSup_subset_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_zero : (0 : E) ∈ C)
    {ι : Sort*} {W : ι → Submodule ℝ E} (hW : ∀ i, (W i : Set E) ⊆ C) :
    ((⨆ i, W i : Submodule ℝ E) : Set E) ⊆ C := by
  let L : Submodule ℝ E :=
    { carrier := {x : E | ∀ t : ℝ, t • x ∈ C}
      zero_mem' := fun t ↦ by simp [hC_zero]
      add_mem' := fun {x y} hx hy t ↦ by
        simpa only [smul_smul, show (1 / 2 : ℝ) * (2 * t) = t by ring, ← smul_add] using
          hC_conv (hx (2 * t)) (hy (2 * t)) (a := 1 / 2) (b := 1 / 2)
            (by norm_num) (by norm_num) (by norm_num)
      smul_mem' := fun r x hx t ↦ by rw [smul_smul]; exact hx (t * r) }
  have hle : (⨆ i, W i) ≤ L := iSup_le fun i _ hy t ↦ hW i ((W i).smul_mem t hy)
  exact fun x hx ↦ by simpa only [one_smul] using hle hx 1

end ComplexAndConvex

/-! ### 2. Inclusion of center-unstable fibers in period-union reachable sets -/

section CenterUnstableInclusion

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

private lemma pow_sub_pow_smul_mem_genEigenspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℂ (ℂ ⊗[ℝ] E)) (μ : ℂ) (q : ℕ) {v : ℂ ⊗[ℝ] E}
    (hv : v ∈ genEigenspace f μ ((q + 1 : ℕ) : ℕ∞)) (n : ℕ) :
    (f ^ n) v - (μ ^ n) • v ∈ genEigenspace f μ (q : ℕ∞) := by
  have hv1 : f v - μ • v ∈ genEigenspace f μ (q : ℕ∞) := by
    rcases mem_genEigenspace.mp hv with ⟨k, hk, hvk⟩
    have hk' : k ≤ q + 1 := WithTop.coe_le_coe.mp hk
    have hq1 : ((f - μ • 1) ^ (q + 1)) v = 0 := by
      rw [show q + 1 = (q + 1 - k) + k by omega, pow_add, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hvk, map_zero]
    refine mem_genEigenspace.mpr ⟨q, le_rfl, LinearMap.mem_ker.mpr ?_⟩
    rwa [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hq1
  induction n with
  | zero => simp [(genEigenspace f μ (q : ℕ∞)).zero_mem]
  | succ n ih =>
    have hsplit : (f ^ (n + 1)) v - (μ ^ (n + 1)) • v =
        f ((f ^ n) v - (μ ^ n) • v) + (μ ^ n) • (f v - μ • v) := by
      rw [pow_succ', mul_apply_eq_comp, pow_succ', map_sub, LinearMap.map_smul, smul_sub,
        smul_smul, mul_comm μ (μ ^ n)]; abel
    rw [hsplit]
    exact Submodule.add_mem _ (mapsTo_genEigenspace_of_comm (Commute.refl f) μ (q : ℕ∞) ih)
      (Submodule.smul_mem _ (μ ^ n) hv1)

private lemma realPart_baseChange_pow {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (n : ℕ) (u : ℂ ⊗[ℝ] E) :
    TauCeti.realPart E (((f.baseChange ℂ) ^ n) u) = (f ^ n) (TauCeti.realPart E u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.realPart_baseChange, ih, pow_succ', mul_apply_eq_comp]

private lemma sum_monodromy_pow_mem_reachableSet
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (h0U : (0 : Euc m) ∈ U) (τ : ℝ) {n : ℕ → ℕ} {v : ℕ → Euc d}
    (hstep : ∀ k : ℕ, n k + d ≤ n (k + 1))
    (hv : ∀ k : ℕ, v k ∈ reachableSet A B U ((d : ℝ) * T + τ) τ 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (ODE.l1LinearPropagator A (T + τ) τ ^ n k) (v k) ∈
      reachableSet A B U (((n m + d : ℕ) : ℝ) * T + τ) τ 0 := by
  have hzero (q : ℕ) : (0 : Euc d) ∈ reachableSet A B U ((q : ℝ) * T + τ) τ 0 :=
    mem_reachableSet_iff.mpr ⟨0, zero_mem_admissibleControls h0U, by simp⟩
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    simpa only [zero_add] using
      (add_monodromy_pow_mem_reachableSet hA hB hAper hBper (hzero (n 0)) (hv 0)).2
  | succ m ih =>
    rw [Finset.sum_range_succ]
    let q : ℕ := n (m + 1) - (n m + d)
    have hq_eq : n m + d + q = n (m + 1) := Nat.add_sub_of_le (hstep m)
    have hy : (ODE.l1LinearPropagator A (T + τ) τ ^ q) (v (m + 1)) ∈
        reachableSet A B U (((q + d : ℕ) : ℝ) * T + τ) τ 0 := by
      simpa only [zero_add] using
        (add_monodromy_pow_mem_reachableSet hA hB hAper hBper (hzero q) (hv (m + 1))).2
    have hcomb := (add_monodromy_pow_mem_reachableSet hA hB hAper hBper ih hy).2
    have hpow : (ODE.l1LinearPropagator A (T + τ) τ ^ (n m + d))
        ((ODE.l1LinearPropagator A (T + τ) τ ^ q) (v (m + 1))) =
        (ODE.l1LinearPropagator A (T + τ) τ ^ n (m + 1)) (v (m + 1)) := by
      rw [← mul_apply_eq_comp, ← pow_add, hq_eq]
    rwa [hpow, show (n m + d) + (q + d) = n (m + 1) + d by omega] at hcomb

/-- For every real phase `τ : ℝ`, `centerUnstableFiber A hA T hAper (τ : AddCircle T)` is contained
in `reachablePeriodUnion A B U T τ τ` under unconstrained controllability, convex `U`, and
`0 ∈ interior U`. -/
theorem centerUnstableFiber_coe_subset_reachablePeriodUnion
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (τ : ℝ) :
    (centerUnstableFiber A hA T hAper (τ : AddCircle T) : Set (Euc d)) ⊆
      reachablePeriodUnion A B U T τ τ := by
  have hT : 0 < T := Fact.out; have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  let C : Set (Euc d) := reachablePeriodUnion A B U T τ τ
  have hC_open : IsOpen C := isOpen_reachablePeriodUnion_self hA hB hT hAper hBper hU_0 hctrl τ
  have hC_conv : Convex ℝ C := convex_reachablePeriodUnion_self hA hB hAper hBper hU_conv h0U τ
  have hC_zero : (0 : Euc d) ∈ C := mem_reachablePeriodUnion_iff.mpr
    ⟨0, mem_reachableSet_iff.mpr ⟨0, zero_mem_admissibleControls h0U, by simp⟩⟩
  obtain ⟨ε, hε, hball⟩ :=
    exists_uniform_ball_subset_reachableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  let M_clm : Euc d →L[ℝ] Euc d := ODE.l1LinearPropagator A (T + τ) τ
  let M : Module.End ℝ (Euc d) := (monodromyAt A hA T hAper (τ : AddCircle T) : Module.End ℝ _)
  have hM_pow (n : ℕ) (x : Euc d) : (M ^ n) x = (M_clm ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      change monodromyAt A hA T hAper (τ : AddCircle T) ((M_clm ^ n) x) = M_clm ((M_clm ^ n) x)
      rw [monodromyAt_coe, ODE.l1LinearPropagatorEquiv_apply]
  have hgen : ∀ (μ : ℂ), 1 ≤ ‖μ‖ → ∀ q : ℕ, (realGenEigenspace M μ (q : ℕ∞) : Set (Euc d)) ⊆ C := by
    intro μ hμ q
    induction q with
    | zero =>
      intro w₁ hw₁; obtain ⟨w, hw, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hw₁
      rcases mem_genEigenspace.mp hw with ⟨k, hk, hwk⟩
      rcases Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp hk) with rfl
      rw [pow_zero, LinearMap.mem_ker, one_apply_eq_self] at hwk
      simpa only [hwk, map_zero] using hC_zero
    | succ q ih =>
      intro w₁ hw₁; obtain ⟨w, hw, rfl⟩ := mem_realGenEigenspace_iff_exists_realPart.mp hw₁
      set w₁ := TauCeti.realPart (Euc d) w; let w₂ := TauCeti.imaginaryPart (Euc d) w
      let K : ℝ := 1 + ‖w₁‖ + ‖w₂‖; have hK_pos : 0 < K := by dsimp only [K]; positivity
      let δ : ℝ := ε / K; have hδ : 0 < δ := div_pos hε hK_pos
      obtain ⟨n, a, r, hstep_max, hprop⟩ := exists_gap_subseq_mul_eq_ofReal hδ hμ d
      have hstep (k : ℕ) : n k + d ≤ n (k + 1) :=
        (Nat.add_le_add_left (le_max_left d 1) (n k)).trans (hstep_max k)
      let v : ℕ → Euc d := fun k ↦ TauCeti.realPart (Euc d) (a k • w)
      have hv_reach (k : ℕ) : v k ∈ reachableSet A B U ((d : ℝ) * T + τ) τ 0 := by
        apply hball; rw [Metric.mem_ball, dist_zero_right]; dsimp only [v]
        rw [TauCeti.realPart_smul]
        calc ‖(a k).re • w₁ - (a k).im • w₂‖
            ≤ ‖(a k).re • w₁‖ + ‖(a k).im • w₂‖ := norm_sub_le _ _
          _ = |(a k).re| * ‖w₁‖ + |(a k).im| * ‖w₂‖ := by simp [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖a k‖ * ‖w₁‖ + ‖a k‖ * ‖w₂‖ := add_le_add
              (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (a k)) (norm_nonneg w₁))
              (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (a k)) (norm_nonneg w₂))
          _ ≤ ‖a k‖ * K := by dsimp only [K]; nlinarith [norm_nonneg (a k)]
          _ < δ * K := mul_lt_mul_of_pos_right (hprop k).1 hK_pos
          _ = ε := div_mul_cancel₀ ε hK_pos.ne'
      let F : Module.End ℂ (ℂ ⊗[ℝ] Euc d) := M.baseChange ℂ
      let z : ℕ → ℂ ⊗[ℝ] Euc d := fun k ↦ (F ^ n k) (a k • w) - (μ ^ n k) • (a k • w)
      have hz_mem (k : ℕ) : TauCeti.realPart (Euc d) (z k) ∈ realGenEigenspace M μ (q : ℕ∞) :=
        realPart_mem_realGenEigenspace (pow_sub_pow_smul_mem_genEigenspace F μ q
          (Submodule.smul_mem _ (a k) hw) (n k))
      have heq_k (k : ℕ) : r k • w₁ = (M_clm ^ n k) (v k) - TauCeti.realPart (Euc d) (z k) := by
        have h1 : (μ ^ n k) • (a k • w) = (r k : ℂ) • w := by rw [smul_smul, (hprop k).2.1]
        have h2 : TauCeti.realPart (Euc d) ((r k : ℂ) • w) = r k • w₁ := by
          rw [TauCeti.realPart_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
        have h3 : TauCeti.realPart (Euc d) ((F ^ n k) (a k • w)) = (M_clm ^ n k) (v k) := by
          rw [realPart_baseChange_pow M (n k) (a k • w), hM_pow]
        dsimp only [z]; rw [map_sub, h3, h1, h2, sub_sub_cancel]
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
      let ρ : ℝ := ∑ k ∈ Finset.range (m + 1), r k
      have hρ_gt : 1 < ρ := by
        have hsum_ge : (m + 1 : ℝ) * (δ / 2) ≤ ρ := by
          calc (m + 1 : ℝ) * (δ / 2)
              = ∑ _k ∈ Finset.range (m + 1), (δ / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ Finset.range (m + 1), r k := Finset.sum_le_sum fun k _ ↦ (hprop k).2.2
        have hm1 : 2 / δ < (m + 1 : ℝ) := hm.trans (by norm_num)
        calc (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
          _ < (m + 1 : ℝ) * (δ / 2) := mul_lt_mul_of_pos_right hm1 (half_pos hδ)
          _ ≤ ρ := hsum_ge
      have hρ_mem : ρ • w₁ ∈ C := by
        have hsum_eq : ρ • w₁ = (∑ k ∈ Finset.range (m + 1), (M_clm ^ n k) (v k)) +
            (-∑ k ∈ Finset.range (m + 1), TauCeti.realPart (Euc d) (z k)) := by
          dsimp only [ρ]; rw [Finset.sum_smul, Finset.sum_congr rfl fun k _ ↦ heq_k k,
            Finset.sum_sub_distrib, sub_eq_add_neg]
        have hreach_sum : ∑ k ∈ Finset.range (m + 1), (M_clm ^ n k) (v k) ∈ C :=
          mem_reachablePeriodUnion_iff.mpr
            ⟨n m + d, sum_monodromy_pow_mem_reachableSet hA hB hAper hBper h0U τ hstep hv_reach m⟩
        rw [hsum_eq, ← open_convex_add_submodule_eq_self hC_open hC_conv ih]
        exact ⟨_, hreach_sum, _, Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ hz_mem k), rfl⟩
      have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
      have hcomb := hC_conv hC_zero hρ_mem (sub_nonneg.mpr (inv_le_one_of_one_le₀ hρ_gt.le))
        (inv_nonneg.mpr hρ_pos.le) (sub_add_cancel 1 ρ⁻¹)
      simpa only [smul_zero, zero_add, inv_smul_smul₀ hρ_pos.ne'] using hcomb
  rw [centerUnstableFiber_def, centerUnstableSubspace_def, modulusSubspace_def]
  refine submodule_iSup_subset_of_convex hC_conv hC_zero fun μ ↦
    submodule_iSup_subset_of_convex hC_conv hC_zero fun hμ ↦ ?_
  rw [← realGenEigenspace_eq_top_nat]; exact hgen μ hμ (Module.finrank ℝ (Euc d))

/-- Under unconstrained controllability, convexity of `U`, and `0 ∈ interior U`, for every
`τ ∈ [0, T)` the center-unstable fiber `centerUnstableFiber A hA T hAper (τ : AddCircle T)` is
contained in `reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0)`. -/
theorem centerUnstableFiber_subset_reachablePeriodUnion
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {τ : ℝ} (hτ : τ ∈ Ico 0 T) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (centerUnstableFiber A hA T hAper (τ : AddCircle T) : Set (Euc d)) ⊆
        reachablePeriodUnion A B U T τ τ ∧
      reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0) :=
  ⟨centerUnstableFiber_coe_subset_reachablePeriodUnion hA hB hAper hBper hU_conv hU_0 hctrl τ,
    reachablePeriodUnion_subset_interior_zero hA hB Fact.out hAper hBper hτ.1 hU_0 hctrl⟩

/-- Extension of `centerUnstableFiber_subset_reachablePeriodUnion` to all `τ ∈ [0, T]`. -/
theorem centerUnstableFiber_subset_reachablePeriodUnion_Icc
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (centerUnstableFiber A hA T hAper (τ : AddCircle T) : Set (Euc d)) ⊆
        reachablePeriodUnion A B U T τ τ ∧
      reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0) :=
  ⟨centerUnstableFiber_coe_subset_reachablePeriodUnion hA hB hAper hBper hU_conv hU_0 hctrl τ,
    reachablePeriodUnion_subset_interior_zero hA hB Fact.out hAper hBper hτ.1 hU_0 hctrl⟩

private lemma centerUnstableFiber_reversedA_zero (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) (τ : AddCircle T) :
    centerUnstableFiber (reversedA 0 A) (locallyIntegrable_reversedA hA 0) T
      (periodic_reversedA hAper 0) τ = centerStableFiber A hA T hAper (-τ) := by
  have hEq : ∀ (A' : ℝ → Euc d →L[ℝ] Euc d) (_h : A' = timeReverse A)
      (hA' : LocallyIntegrable A' volume) (hper' : Function.Periodic A' T),
      centerUnstableFiber A' hA' T hper' τ =
        centerUnstableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T
          (periodic_timeReverse hAper) τ := by rintro _ rfl _ _; rfl
  rw [hEq (reversedA 0 A) (reversedA_zero_eq_timeReverse A), centerUnstableFiber_timeReverse]

/-- Time-reversed counterpart of `centerUnstableFiber_subset_reachablePeriodUnion_Icc`: for every
`τ ∈ [0, T]`, `centerStableFiber A hA T hAper (τ : AddCircle T)` is contained in
`controllablePeriodUnion A B U T τ τ ⊆ interior (controllablePeriodUnion A B U T τ 0)`. -/
theorem centerStableFiber_subset_controllablePeriodUnion
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (centerStableFiber A hA T hAper (τ : AddCircle T) : Set (Euc d)) ⊆
        controllablePeriodUnion A B U T τ τ ∧
      controllablePeriodUnion A B U T τ τ ⊆ interior (controllablePeriodUnion A B U T τ 0) := by
  have hT : 0 < T := Fact.out
  refine ⟨?_, controllablePeriodUnion_subset_interior_zero hA hB hT hAper hBper hτ hU_0 hctrl⟩
  rw [controllablePeriodUnion_self_eq_reversedZero hA hB hAper hBper U hT.le τ]
  have hcoe : ((T - τ : ℝ) : AddCircle T) = -(τ : AddCircle T) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  rw [show centerStableFiber A hA T hAper (τ : AddCircle T) =
      centerUnstableFiber (reversedA 0 A) (locallyIntegrable_reversedA hA 0) T
        (periodic_reversedA hAper 0) ((T - τ : ℝ) : AddCircle T) by
    rw [hcoe, centerUnstableFiber_reversedA_zero, neg_neg]]
  exact centerUnstableFiber_coe_subset_reachablePeriodUnion (locallyIntegrable_reversedA hA 0)
    (memLp_reversedB hB 0) (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hU_conv hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl) (T - τ)

end CenterUnstableInclusion

/-! ### 3. The `d`-period propagator, core slices, and uniform boundedness -/

section PropagatorAndCoreDefs

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section PropagatorDefs

variable (A : ℝ → Euc d →L[ℝ] Euc d) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hAper : Function.Periodic A T)
include A hA T hAper

/-- The `d`-period propagator `X(dT + τ, τ) : ℝ^d ≃L[ℝ] ℝ^d` on `AddCircle T`. -/
noncomputable def dPeriodPropagator (τ : AddCircle T) : Euc d ≃L[ℝ] Euc d :=
  propagatorAt A hA T hAper ((d : ℝ) * T) τ

theorem dPeriodPropagator_def (τ : AddCircle T) :
    dPeriodPropagator A hA T hAper τ = propagatorAt A hA T hAper ((d : ℝ) * T) τ := by rfl

@[simp] theorem dPeriodPropagator_coe (s : ℝ) :
    dPeriodPropagator A hA T hAper (s : AddCircle T) =
      ODE.l1LinearPropagatorEquiv A hA ((d : ℝ) * T + s) s := by
  rw [dPeriodPropagator_def, propagatorAt_coe]

/-- Power identity `dPeriodPropagator A hA T hAper τ = (monodromyAt A hA T hAper τ) ^ d`. -/
theorem dPeriodPropagator_eq_monodromyAt_pow (τ : AddCircle T) :
    dPeriodPropagator A hA T hAper τ = (monodromyAt A hA T hAper τ) ^ d := by
  simpa only [dPeriodPropagator_def, Int.cast_natCast, zpow_natCast] using
    propagatorAt_int_mul A hA T hAper (d : ℤ) τ

/-- Inversion identity `(dPeriodPropagator ... τ).symm = propagatorAt ... (-d * T) τ`. -/
theorem dPeriodPropagator_symm_eq_neg (τ : AddCircle T) :
    (dPeriodPropagator A hA T hAper τ).symm = propagatorAt A hA T hAper (-(d : ℝ) * T) τ := by
  induction τ using QuotientAddGroup.induction_on with | H s =>
    apply DFunLike.ext; intro x
    rw [dPeriodPropagator_coe, propagatorAt_coe, ODE.l1LinearPropagatorEquiv_symm_apply,
      ODE.l1LinearPropagatorEquiv_apply]
    have hshift := ODE.l1LinearPropagator_add_int_mul hA hAper (d : ℤ) (-(d : ℝ) * T + s) s
    exact DFunLike.congr_fun (by
      simpa only [Int.cast_natCast, show -(d : ℝ) * T + s + (d : ℝ) * T = s by ring,
        show s + (d : ℝ) * T = (d : ℝ) * T + s by ring] using hshift) x

/-- Continuity of `τ ↦ (dPeriodPropagator A hA T hAper τ : Euc d →L[ℝ] Euc d)`. -/
theorem continuous_dPeriodPropagator :
    Continuous fun τ : AddCircle T ↦ (dPeriodPropagator A hA T hAper τ : Euc d →L[ℝ] Euc d) :=
  (continuous_propagatorAt A hA T hAper).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `τ ↦ ((dPeriodPropagator A hA T hAper τ).symm : Euc d →L[ℝ] Euc d)`. -/
theorem continuous_dPeriodPropagator_symm :
    Continuous fun τ : AddCircle T ↦
      ((dPeriodPropagator A hA T hAper τ).symm : Euc d →L[ℝ] Euc d) :=
  (continuous_propagatorAt_symm A hA T hAper).comp (continuous_const.prodMk continuous_id)

/-- Invariance of `centerUnstableFiber` under `dPeriodPropagator`. -/
theorem dPeriodPropagator_map_centerUnstableFiber (τ : AddCircle T) :
    (centerUnstableFiber A hA T hAper τ).map
        (dPeriodPropagator A hA T hAper τ : Euc d →ₗ[ℝ] Euc d) =
      centerUnstableFiber A hA T hAper τ := by
  have h := propagatorAt_map_centerUnstableFiber A hA T hAper ((d : ℤ) * T) τ
  rwa [phaseShift_int_mul, Int.cast_natCast, ← dPeriodPropagator_def] at h

/-- Invariance of `centerStableFiber` under `(dPeriodPropagator ... τ).symm`. -/
theorem dPeriodPropagator_symm_map_centerStableFiber (τ : AddCircle T) :
    (centerStableFiber A hA T hAper τ).map
        ((dPeriodPropagator A hA T hAper τ).symm : Euc d →ₗ[ℝ] Euc d) =
      centerStableFiber A hA T hAper τ := by
  have h := propagatorAt_map_centerStableFiber A hA T hAper ((-(d : ℤ) : ℤ) * T) τ
  rw [phaseShift_int_mul, show ((-(d : ℤ) : ℤ) : ℝ) * T = -(d : ℝ) * T by push_cast; ring] at h
  rwa [dPeriodPropagator_symm_eq_neg]

end PropagatorDefs

private lemma dPeriodPropagator_reversedA_zero
    {A : ℝ → Euc d →L[ℝ] Euc d} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) (τ : AddCircle T) :
    dPeriodPropagator (reversedA 0 A) (locallyIntegrable_reversedA hA 0) T
      (periodic_reversedA hAper 0) τ = (dPeriodPropagator A hA T hAper (-τ)).symm := by
  induction τ using QuotientAddGroup.induction_on with | H s =>
    apply DFunLike.ext; intro x
    rw [← AddCircle.coe_neg, dPeriodPropagator_coe, dPeriodPropagator_symm_eq_neg,
      propagatorAt_coe, ODE.l1LinearPropagatorEquiv_apply, ODE.l1LinearPropagatorEquiv_apply,
      l1LinearPropagator_reversedA hA 0 ((d : ℝ) * T + s) s]
    exact DFunLike.congr_fun (by congr 1 <;> ring) x

section CoreDefs

variable (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d) (U : Set (Euc m))
  (hA : LocallyIntegrable A volume) (T : ℝ) [Fact (0 < T)] (hAper : Function.Periodic A T)

/-- The stable core slice `K_τ⁻ = interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) ∩ E_τ⁻`.
-/
noncomputable def stableCoreSlice (τ : AddCircle T) : Set (Euc d) :=
  interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) ∩ (stableFiber A hA T hAper τ : Set _)

theorem stableCoreSlice_def (τ : AddCircle T) : stableCoreSlice A B U hA T hAper τ =
    interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) ∩
      (stableFiber A hA T hAper τ : Set _) := by rfl

/-- The unstable core slice
`K_τ⁺ = interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) ∩ E_τ⁺`. -/
noncomputable def unstableCoreSlice (τ : AddCircle T) : Set (Euc d) :=
  interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) ∩
    (unstableFiber A hA T hAper τ : Set _)

theorem unstableCoreSlice_def (τ : AddCircle T) : unstableCoreSlice A B U hA T hAper τ =
    interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) ∩
      (unstableFiber A hA T hAper τ : Set _) := by rfl

/-- Total-space stable core bundle `𝒦⁻ = {(τ, x) | x ∈ K_τ⁻}` in `AddCircle T × ℝ^d`. -/
noncomputable def stableCoreBundle : Set (AddCircle T × Euc d) :=
  fiberBundleSet (stableCoreSlice A B U hA T hAper)

theorem stableCoreBundle_def :
    stableCoreBundle A B U hA T hAper = fiberBundleSet (stableCoreSlice A B U hA T hAper) := by rfl

/-- Total-space unstable core bundle `𝒦⁺ = {(τ, x) | x ∈ K_τ⁺}` in `AddCircle T × ℝ^d`. -/
noncomputable def unstableCoreBundle : Set (AddCircle T × Euc d) :=
  fiberBundleSet (unstableCoreSlice A B U hA T hAper)

theorem unstableCoreBundle_def :
    unstableCoreBundle A B U hA T hAper = fiberBundleSet (unstableCoreSlice A B U hA T hAper) := by
  rfl

end CoreDefs

section CoreMem

variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
  {hA : LocallyIntegrable A volume} {T : ℝ} [Fact (0 < T)] {hAper : Function.Periodic A T}

@[simp] theorem mem_stableCoreSlice_iff {τ : AddCircle T} {x : Euc d} :
    x ∈ stableCoreSlice A B U hA T hAper τ ↔
      x ∈ interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) ∧
        x ∈ stableFiber A hA T hAper τ := by rfl

@[simp] theorem mem_unstableCoreSlice_iff {τ : AddCircle T} {x : Euc d} :
    x ∈ unstableCoreSlice A B U hA T hAper τ ↔
      x ∈ interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) ∧
        x ∈ unstableFiber A hA T hAper τ := by rfl

@[simp] theorem mem_stableCoreBundle_iff {p : AddCircle T × Euc d} :
    p ∈ stableCoreBundle A B U hA T hAper ↔ p.2 ∈ stableCoreSlice A B U hA T hAper p.1 := by
  rw [stableCoreBundle_def, mem_fiberBundleSet_iff]

@[simp] theorem mem_unstableCoreBundle_iff {p : AddCircle T × Euc d} :
    p ∈ unstableCoreBundle A B U hA T hAper ↔ p.2 ∈ unstableCoreSlice A B U hA T hAper p.1 := by
  rw [unstableCoreBundle_def, mem_fiberBundleSet_iff]

/-- Inclusion `stableCoreBundle A B U hA T hAper ⊆ stableBundle A hA T hAper`. -/
theorem stableCoreBundle_subset_stableBundle :
    stableCoreBundle A B U hA T hAper ⊆ stableBundle A hA T hAper :=
  fun _ hp ↦
    mem_stableBundle_iff.mpr (mem_stableCoreSlice_iff.mp (mem_stableCoreBundle_iff.mp hp)).2

/-- Inclusion `unstableCoreBundle A B U hA T hAper ⊆ unstableBundle A hA T hAper`. -/
theorem unstableCoreBundle_subset_unstableBundle :
    unstableCoreBundle A B U hA T hAper ⊆ unstableBundle A hA T hAper :=
  fun _ hp ↦
    mem_unstableBundle_iff.mpr (mem_unstableCoreSlice_iff.mp (mem_unstableCoreBundle_iff.mp hp)).2

end CoreMem

end PropagatorAndCoreDefs

section CoreSliceProperties

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

/-- Time-reversal identity equating `controllablePeriodUnion A B U T (phaseRep T τ) 0` with
`reachablePeriodUnion (reversedA 0 A) (reversedB 0 B) U T (phaseRep T (-τ)) 0`. -/
theorem controllablePeriodUnion_phaseRep_zero_eq_reversed
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (h0 : (0 : Euc m) ∈ U) (τ : AddCircle T) :
    controllablePeriodUnion A B U T (phaseRep T τ) 0 =
      reachablePeriodUnion (reversedA 0 A) (reversedB 0 B) U T (phaseRep T (-τ)) 0 := by
  ext x
  have h1 : x ∈ controllablePeriodUnion A B U T (phaseRep T τ) 0 ↔
      (τ, x) ∈ autonomizedControllableTo A B U T (0, 0) := by
    rw [autonomizedControllableTo_zero_eq_controllablePeriodUnion hA hAper hBper h0]; rfl
  rw [h1, mem_autonomizedControllableTo_iff_neg_fst_mem_reversed hA hB hAper hBper U (0, 0) (τ, x),
    neg_zero, mem_autonomizedReachableFrom_zero_iff]

private lemma stableFiber_reversedA_zero (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (τ : AddCircle T) :
    stableFiber (reversedA 0 A) (locallyIntegrable_reversedA hA 0) T
      (periodic_reversedA hAper 0) τ = unstableFiber A hA T hAper (-τ) := by
  have hEq : ∀ (A' : ℝ → Euc d →L[ℝ] Euc d) (_h : A' = timeReverse A)
      (hA' : LocallyIntegrable A' volume) (hper' : Function.Periodic A' T),
      stableFiber A' hA' T hper' τ = stableFiber (timeReverse A) (locallyIntegrable_timeReverse hA)
        T (periodic_timeReverse hAper) τ := by rintro _ rfl _ _; rfl
  rw [hEq (reversedA 0 A) (reversedA_zero_eq_timeReverse A), stableFiber_timeReverse]

/-- Time-reversal duality `unstableCoreSlice ... τ = stableCoreSlice (reversedA 0 A) ... (-τ)`. -/
theorem unstableCoreSlice_eq_reversed_stableCoreSlice
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (h0 : (0 : Euc m) ∈ U) (τ : AddCircle T) :
    unstableCoreSlice A B U hA T hAper τ =
      stableCoreSlice (reversedA 0 A) (reversedB 0 B) U
        (locallyIntegrable_reversedA hA 0) T (periodic_reversedA hAper 0) (-τ) := by
  rw [unstableCoreSlice_def, stableCoreSlice_def,
    controllablePeriodUnion_phaseRep_zero_eq_reversed hA hB hAper hBper h0 τ,
    stableFiber_reversedA_zero hA hAper (-τ), neg_neg]

/-- Under unconstrained controllability and `0 ∈ interior U`, `0 ∈ stableCoreSlice ... τ`. -/
theorem zero_mem_stableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    (τ : AddCircle T) : (0 : Euc d) ∈ stableCoreSlice A B U hA T hAper τ :=
  mem_stableCoreSlice_iff.mpr ⟨reachablePeriodUnion_subset_interior_zero hA hB Fact.out hAper hBper
    (phaseRep_mem_Ico T τ).1 hU_0 hctrl (mem_reachablePeriodUnion_iff.mpr
      ⟨0, mem_reachableSet_iff.mpr ⟨0, zero_mem_admissibleControls (interior_subset hU_0),
        by simp⟩⟩), Submodule.zero_mem _⟩

/-- Under unconstrained controllability and `0 ∈ interior U`, `0 ∈ unstableCoreSlice ... τ`. -/
theorem zero_mem_unstableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    (τ : AddCircle T) : (0 : Euc d) ∈ unstableCoreSlice A B U hA T hAper τ := by
  rw [unstableCoreSlice_eq_reversed_stableCoreSlice hA hB hAper hBper (interior_subset hU_0) τ]
  exact zero_mem_stableCoreSlice (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0)
    (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper Fact.out 0).mpr hctrl) (-τ)

/-- Convexity of `stableCoreSlice A B U hA T hAper τ` when `U` is convex and `0 ∈ U`. -/
theorem convex_stableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (h0 : (0 : Euc m) ∈ U) (τ : AddCircle T) :
    Convex ℝ (stableCoreSlice A B U hA T hAper τ) :=
  (convex_interior_reachablePeriodUnion_zero hA hB hAper hBper (Fact.out : 0 < T).le
    (phaseRep_mem_Ico T τ).1 hU_conv h0).inter (stableFiber A hA T hAper τ).convex

/-- Convexity of `unstableCoreSlice A B U hA T hAper τ` when `U` is convex and `0 ∈ U`. -/
theorem convex_unstableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (h0 : (0 : Euc m) ∈ U) (τ : AddCircle T) :
    Convex ℝ (unstableCoreSlice A B U hA T hAper τ) :=
  (convex_interior_controllablePeriodUnion_zero hA hB hAper hBper Fact.out
    (phaseRep_mem_Icc T τ) hU_conv h0).inter (unstableFiber A hA T hAper τ).convex

private lemma ae_norm_le_lpNorm_top {G : Type*} [NormedAddCommGroup G]
    (w : Lp G ⊤ (volume : Measure ℝ)) : ∀ᵐ t ∂volume, ‖(w : ℝ → G) t‖ ≤ ‖w‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (w : ℝ → G)) (μ := volume)] with t ht
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg ((w : ℝ → G) t)), ofReal_norm]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_exponent_top (Lp.memLp w).aestronglyMeasurable ▸ ht)

private lemma controlTrajectory_zero_nat_mul_period_sum
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) {u : ℝ → Euc m} (hu : MemLp u ⊤ volume) (s : ℝ) (k : ℕ) :
    controlTrajectory A B s 0 u ((k : ℝ) * T + s) = ∑ j ∈ Finset.range k,
      (ODE.l1LinearPropagator A (T + s) s ^ (k - 1 - j))
        (controlTrajectory A B ((j : ℝ) * T + s) 0 u (((j + 1 : ℕ) : ℝ) * T + s)) := by
  have hBu := locallyIntegrable_clm_apply hB hu
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← controlTrajectory_comp hA hBu s ((k : ℝ) * T + s) 0 (((k + 1 : ℕ) : ℝ) * T + s),
      controlTrajectory_eq_propagator_add_zero, ih]
    have hstep : ODE.l1LinearPropagator A (((k + 1 : ℕ) : ℝ) * T + s) ((k : ℝ) * T + s) =
        ODE.l1LinearPropagator A (T + s) s := by
      simpa only [Int.cast_natCast, show T + s + (k : ℝ) * T = ((k + 1 : ℕ) : ℝ) * T + s by
          push_cast; ring, show s + (k : ℝ) * T = (k : ℝ) * T + s by ring] using
        ODE.l1LinearPropagator_add_int_mul hA hAper (k : ℤ) (T + s) s
    rw [hstep, map_sum, Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      rw [← mul_apply_eq_comp, ← pow_succ', show k - 1 - j + 1 = k + 1 - 1 - j by omega]
    · simp

/-- Uniform boundedness of `stableCoreSlice A B U hA T hAper τ` across all phases `τ : AddCircle T`
when `U` is bounded. -/
theorem exists_norm_le_stableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) :
    ∃ M > 0, ∀ (τ : AddCircle T) (x : Euc d),
      x ∈ stableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M := by
  have hT : 0 < T := Fact.out
  obtain ⟨R_U0, hRU0⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  let R_U : ℝ := max R_U0 0; have hRU_nn : 0 ≤ R_U := le_max_right R_U0 0
  have hRU (w : Euc m) (hw : w ∈ U) : ‖w‖ ≤ R_U := (hRU0 w hw).trans (le_max_left R_U0 0)
  let R_B : ℝ := ‖hB.toLp B‖; have hRB_nn : 0 ≤ R_B := norm_nonneg _
  have hRB_ae : ∀ᵐ t ∂volume, ‖B t‖ ≤ R_B := by
    filter_upwards [hB.coeFn_toLp, ae_norm_le_lpNorm_top (hB.toLp B)] with t h1 h2 using h1 ▸ h2
  obtain ⟨K_p0, hK_p0⟩ := (isCompact_Icc.prod isCompact_Icc
    (s := Icc (0 : ℝ) (2 * T)) (t := Icc (0 : ℝ) (2 * T))).exists_bound_of_continuousOn
    (ODE.continuous_l1LinearPropagator hA).continuousOn
  let K_p : ℝ := max K_p0 0; have hKp_nn : 0 ≤ K_p := le_max_right K_p0 0
  have hseg : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * T → ∀ {v : ℝ → Euc m},
      v ∈ admissibleControls U →
      ‖controlTrajectory A B t₁ 0 v t₂‖ ≤ (K_p * R_B * R_U) * (2 * T) := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂ v hv
    rw [controlTrajectory_eq_propagator_add_integral, map_zero, zero_add]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₁ t₂ →
        ‖ODE.l1LinearPropagator A t₂ s (B s (v s))‖ ≤ K_p * R_B * R_U := by
      filter_upwards [hRB_ae, (mem_admissibleControls_iff.mp hv).2] with s hBs hvs hs_mem
      rw [uIoc_of_le ht₁₂] at hs_mem
      have hps : ‖ODE.l1LinearPropagator A t₂ s‖ ≤ K_p :=
        (hK_p0 (t₂, s) ⟨⟨ht₁.trans ht₁₂, ht₂⟩, ⟨ht₁.trans hs_mem.1.le, hs_mem.2.trans ht₂⟩⟩).trans
          (le_max_left K_p0 0)
      calc ‖ODE.l1LinearPropagator A t₂ s (B s (v s))‖
          ≤ ‖ODE.l1LinearPropagator A t₂ s‖ * ‖B s (v s)‖ :=
            (ODE.l1LinearPropagator A t₂ s).le_opNorm _
        _ ≤ K_p * (‖B s‖ * ‖v s‖) := mul_le_mul hps ((B s).le_opNorm _) (norm_nonneg _) hKp_nn
        _ ≤ K_p * (R_B * R_U) := mul_le_mul_of_nonneg_left
            (mul_le_mul hBs (hRU (v s) hvs) (norm_nonneg _) hRB_nn) hKp_nn
        _ = K_p * R_B * R_U := (mul_assoc ..).symm
    exact (intervalIntegral.norm_integral_le_of_norm_le_const_ae hae).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr ht₁₂)]; linarith)
        (mul_nonneg (mul_nonneg hKp_nn hRB_nn) hRU_nn))
  obtain ⟨C, hC_ge, a, ⟨ha0, ha1⟩, hcontr⟩ := exists_uniform_contraction_stableFiber A hA T hAper
  obtain ⟨K_pr, hK_pr_pos, hpr_bd⟩ := exists_uniform_norm_proj_le A hA T hAper
  let M₀ : ℝ := K_pr * ((K_p * R_B * R_U) * (2 * T))
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg hK_pr_pos.le
    (mul_nonneg (mul_nonneg (mul_nonneg hKp_nn hRB_nn) hRU_nn) (by positivity))
  refine ⟨max 1 (C * M₀ * (1 + (1 - a)⁻¹)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun τ x hx_core ↦ ?_⟩
  obtain ⟨hx_int, hx_st⟩ := mem_stableCoreSlice_iff.mp hx_core
  rcases mem_reachablePeriodUnion_iff.mp (interior_subset hx_int) with ⟨k, hxk⟩
  rcases mem_reachableSet_iff.mp hxk with ⟨u, hu, rfl⟩
  let s : ℝ := phaseRep T τ; have hs_mem : s ∈ Ico 0 T := phaseRep_mem_Ico T τ
  have hs_coe : (s : AddCircle T) = τ := coe_phaseRep T τ
  have hBu := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1
  let M_τ : Euc d →L[ℝ] Euc d := (monodromyAt A hA T hAper τ : Euc d →L[ℝ] Euc d)
  have hM_τ_eq : M_τ = ODE.l1LinearPropagator A (T + s) s := by
    dsimp only [M_τ]
    rw [← hs_coe, monodromyAt_coe, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv]
  let π_τ : Euc d →L[ℝ] Euc d := stableProjAt A hA T hAper τ
  have hπ_comm (n : ℕ) (y : Euc d) : π_τ ((M_τ ^ n) y) = (M_τ ^ n) (π_τ y) := by
    simpa only [mul_apply_eq_comp] using
      DFunLike.congr_fun ((commute_stableProjAt_monodromyAt A hA T hAper τ).pow_left n).symm y
  let y₀ : Euc d := controlTrajectory A B 0 0 u s
  let stepResp (j : ℕ) : Euc d :=
    controlTrajectory A B ((j : ℝ) * T + s) 0 u (((j + 1 : ℕ) : ℝ) * T + s)
  have hx_proj : controlTrajectory A B 0 0 u ((k : ℝ) * T + s) =
      (M_τ ^ k) (π_τ y₀) + ∑ j ∈ Finset.range k, (M_τ ^ (k - 1 - j)) (π_τ (stepResp j)) := by
    have hfix : π_τ (controlTrajectory A B 0 0 u ((k : ℝ) * T + s)) =
        controlTrajectory A B 0 0 u ((k : ℝ) * T + s) := by
      have hker : centerUnstableProjAt A hA T hAper τ
          (controlTrajectory A B 0 0 u ((k : ℝ) * T + s)) = 0 :=
        LinearMap.mem_ker.mp (by rwa [ker_centerUnstableProjAt])
      have hsum := DFunLike.congr_fun (stableProjAt_add_centerUnstableProjAt A hA T hAper τ)
        (controlTrajectory A B 0 0 u ((k : ℝ) * T + s))
      simpa only [add_apply, ContinuousLinearMap.id_apply, hker, add_zero] using hsum
    conv_lhs => rw [← hfix, ← controlTrajectory_comp hA hBu 0 s 0 ((k : ℝ) * T + s),
      controlTrajectory_eq_propagator_add_zero, l1LinearPropagator_nat_mul_add hA hAper s k,
      ← hM_τ_eq, controlTrajectory_zero_nat_mul_period_sum hA hB hAper
        (mem_admissibleControls_iff.mp hu).1 s k]
    simp only [← hM_τ_eq, y₀, stepResp, map_add, hπ_comm, map_sum]
  have hy₀_norm : ‖π_τ y₀‖ ≤ M₀ := (π_τ.le_opNorm y₀).trans
    (mul_le_mul (hpr_bd τ).1 (hseg le_rfl hs_mem.1 (by linarith [hs_mem.2]) hu)
      (norm_nonneg _) hK_pr_pos.le)
  have hstep_norm (j : ℕ) : ‖π_τ (stepResp j)‖ ≤ M₀ := by
    have hshift : stepResp j =
        controlTrajectory A B s 0 (fun r ↦ u (r + (j : ℝ) * T)) (T + s) := by
      dsimp only [stepResp]; rw [show (j : ℝ) * T + s = s + (j : ℝ) * T by ring,
        show ((j + 1 : ℕ) : ℝ) * T + s = (T + s) + (j : ℝ) * T by push_cast; ring,
        controlTrajectory_add_nat_mul_period hA hAper hBper j s 0 u (T + s)]
    rw [hshift]; exact (π_τ.le_opNorm _).trans (mul_le_mul (hpr_bd τ).1
      (hseg hs_mem.1 (by linarith) (by linarith [hs_mem.2])
        (shift_mem_admissibleControls hu ((j : ℝ) * T))) (norm_nonneg _) hK_pr_pos.le)
  have hπ_mem (v : Euc d) : π_τ v ∈ stableFiber A hA T hAper τ :=
    range_stableProjAt A hA T hAper τ ▸ LinearMap.mem_range_self _ v
  have hC_nn : 0 ≤ C := by linarith
  have hterm0 : ‖(M_τ ^ k) (π_τ y₀)‖ ≤ C * M₀ :=
    (hcontr τ k (π_τ y₀) (hπ_mem y₀)).trans (by
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le ha1.le) hC_nn) hy₀_norm
        (norm_nonneg _) (mul_nonneg hC_nn zero_le_one))
  have hterms : ‖∑ j ∈ Finset.range k, (M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖ ≤
      C * M₀ * (1 - a)⁻¹ := by
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have hgeom : ∑ j ∈ Finset.range k, a ^ (k - 1 - j) ≤ (1 - a)⁻¹ := by
      rw [Finset.sum_range_reflect (fun j ↦ a ^ j) k, geom_sum_eq ha1.ne,
        show (a ^ k - 1) / (a - 1) = (1 - a ^ k) / (1 - a) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub],
        div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1a.le) (sub_le_self 1 (pow_nonneg ha0.le k))
    calc ‖∑ j ∈ Finset.range k, (M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖
        ≤ ∑ j ∈ Finset.range k, ‖(M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, C * M₀ * a ^ (k - 1 - j) := Finset.sum_le_sum fun j _ ↦ by
          calc ‖(M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖
              ≤ C * a ^ (k - 1 - j) * ‖π_τ (stepResp j)‖ :=
                hcontr τ (k - 1 - j) _ (hπ_mem (stepResp j))
            _ ≤ C * a ^ (k - 1 - j) * M₀ :=
                mul_le_mul_of_nonneg_left (hstep_norm j) (by positivity)
            _ = C * M₀ * a ^ (k - 1 - j) := by ring
      _ = C * M₀ * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) := (Finset.mul_sum ..).symm
      _ ≤ C * M₀ * (1 - a)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
  refine (le_of_eq_of_le (congrArg norm hx_proj) ?_).trans (le_max_right 1 _)
  calc ‖(M_τ ^ k) (π_τ y₀) + ∑ j ∈ Finset.range k, (M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖
      ≤ ‖(M_τ ^ k) (π_τ y₀)‖ + ‖∑ j ∈ Finset.range k, (M_τ ^ (k - 1 - j)) (π_τ (stepResp j))‖ :=
        norm_add_le _ _
    _ ≤ C * M₀ + C * M₀ * (1 - a)⁻¹ := add_le_add hterm0 hterms
    _ = C * M₀ * (1 + (1 - a)⁻¹) := by ring

/-- Uniform boundedness of `unstableCoreSlice A B U hA T hAper τ` across all phases
`τ : AddCircle T` when `U` is bounded and `0 ∈ U`. -/
theorem exists_norm_le_unstableCoreSlice (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (h0 : (0 : Euc m) ∈ U) :
    ∃ M > 0, ∀ (τ : AddCircle T) (x : Euc d),
      x ∈ unstableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_le_stableCoreSlice (locallyIntegrable_reversedA hA 0)
    (memLp_reversedB hB 0) (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hU_bdd
  exact ⟨M, hM_pos, fun τ x hx ↦
    hM (-τ) x (unstableCoreSlice_eq_reversed_stableCoreSlice hA hB hAper hBper h0 τ ▸ hx)⟩

/-- Boundedness of the state projection `Prod.snd '' stableCoreBundle A B U hA T hAper`. -/
theorem isBounded_snd_stableCoreBundle (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) :
    Bornology.IsBounded (Prod.snd '' stableCoreBundle A B U hA T hAper) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_stableCoreSlice hA hB hAper hBper hU_bdd
  exact isBounded_iff_forall_norm_le.mpr
    ⟨M, by rintro _ ⟨⟨τ, x⟩, hx, rfl⟩; exact hM τ x (mem_stableCoreBundle_iff.mp hx)⟩

/-- Boundedness of the state projection `Prod.snd '' unstableCoreBundle A B U hA T hAper`. -/
theorem isBounded_snd_unstableCoreBundle (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (h0 : (0 : Euc m) ∈ U) :
    Bornology.IsBounded (Prod.snd '' unstableCoreBundle A B U hA T hAper) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_unstableCoreSlice hA hB hAper hBper hU_bdd h0
  exact isBounded_iff_forall_norm_le.mpr
    ⟨M, by rintro _ ⟨⟨τ, x⟩, hx, rfl⟩; exact hM τ x (mem_unstableCoreBundle_iff.mp hx)⟩

end CoreSliceProperties

/-! ### 4. `d`-period interior shift and spectral sandwich theorem -/

section SpectralSandwich

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

private lemma continuous_controlTrajectory_time' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A' : ℝ → E →L[ℝ] E} {B' : ℝ → F →L[ℝ] E} {u : ℝ → F} (hA : LocallyIntegrable A' volume)
    (hBu : LocallyIntegrable (fun s ↦ B' s (u s)) volume) (t₀ : ℝ) (x₀ : E) :
    Continuous (controlTrajectory A' B' t₀ x₀ u) := by
  rw [show controlTrajectory A' B' t₀ x₀ u = ODE.l1VariationOfConstants A' (fun s ↦ B' s (u s))
    t₀ x₀ from funext (controlTrajectory_def A' B' t₀ x₀ u), continuous_iff_continuousAt]
  intro t
  have hcont := (ODE.absolutelyContinuousOnInterval_l1VariationOfConstants
    hA hBu t₀ x₀ (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at hcont
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Fiberwise application of `dPeriodPropagator` maps `autonomizedReachableFrom A B U T (0, 0)` into
`interior (autonomizedReachableFrom A B U T (0, 0))` under unconstrained controllability and
`0 ∈ interior U`. -/
theorem fiberwiseImage_dPeriodPropagator_subset_interior_reachable
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
      (autonomizedReachableFrom A B U T (0, 0)) ⊆
      interior (autonomizedReachableFrom A B U T (0, 0)) := by
  classical
  have hT : 0 < T := Fact.out; have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  obtain ⟨ε, hε, hball⟩ :=
    exists_uniform_ball_subset_reachableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  rintro ⟨τ₀, y₀⟩ hy₀
  obtain ⟨x₀, hx₀_mem, rfl⟩ : ∃ x₀, (τ₀, x₀) ∈ autonomizedReachableFrom A B U T (0, 0) ∧
      dPeriodPropagator A hA T hAper τ₀ x₀ = y₀ := mem_fiberwiseImage_iff.mp hy₀
  rcases mem_reachablePeriodUnion_iff.mp (mem_autonomizedReachableFrom_zero_iff.mp hx₀_mem) with
    ⟨k, hx₀_k⟩
  let s₀ : ℝ := phaseRep T τ₀ + T
  have hs₀_Ioo : s₀ ∈ Ioo 0 (2 * T) := ⟨by linarith [(phaseRep_mem_Ico T τ₀).1],
    by linarith [(phaseRep_mem_Ico T τ₀).2]⟩
  have hs₀_coe : (s₀ : AddCircle T) = τ₀ := by
    dsimp only [s₀]; rw [AddCircle.coe_add, coe_phaseRep, AddCircle.coe_period, add_zero]
  have hx₀_s₀ : x₀ ∈ reachableSet A B U ((k : ℝ) * T + s₀) 0 0 := by
    simpa only [s₀, add_assoc] using reachableSet_subset_add_period_zero hA hB hAper hBper hT.le h0U
      (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le) (phaseRep_mem_Ico T τ₀).1) hx₀_k
  rcases mem_reachableSet_iff.mp hx₀_s₀ with ⟨u₁, hu₁, hx₀_eq⟩
  have hBu₁ := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu₁).1
  let xs : ℝ → Euc d := fun s ↦ controlTrajectory A B 0 0 u₁ ((k : ℝ) * T + s)
  let g : ℝ → Euc d := fun s ↦ ODE.l1LinearPropagator A ((d : ℝ) * T + s) s (xs s)
  have hg_cont : Continuous g :=
    ((ODE.continuous_l1LinearPropagator hA).comp
      (((continuous_const (y := (d : ℝ) * T)).add continuous_id).prodMk continuous_id)).clm_apply
      ((continuous_controlTrajectory_time' hA hBu₁ 0 0).comp
        ((continuous_const (y := (k : ℝ) * T)).add continuous_id))
  have hg_s₀ : g s₀ = dPeriodPropagator A hA T hAper τ₀ x₀ := by
    rw [← hs₀_coe, dPeriodPropagator_coe, ODE.l1LinearPropagatorEquiv_apply]
    dsimp only [g, xs]; rw [hx₀_eq]
  have hreach_ball : ∀ {s : ℝ}, 0 < s → ∀ {v : Euc d}, v ∈ Metric.ball (0 : Euc d) ε →
      ((s : AddCircle T), g s + v) ∈ autonomizedReachableFrom A B U T (0, 0) := by
    intro s hs_pos v hv
    let t₁ : ℝ := (k : ℝ) * T + s; let t₂ : ℝ := ((k + d : ℕ) : ℝ) * T + s
    have ht₁_pos : 0 < t₁ := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) hT.le) hs_pos
    have ht₁₂ : t₁ ≤ t₂ := by
      dsimp only [t₁, t₂]; push_cast; linarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hT.le]
    have hv_reach : v ∈ reachableSet A B U t₂ t₁ 0 :=
      (show (d : ℝ) * T + t₁ = t₂ by dsimp only [t₁, t₂]; push_cast; ring) ▸ hball t₁ hv
    rcases mem_reachableSet_iff.mp hv_reach with ⟨u₂, hu₂, hv_eq⟩
    let w : ℝ → Euc m := (Iic t₁).piecewise u₁ u₂
    have hw : w ∈ admissibleControls U := piecewise_mem_admissibleControls measurableSet_Iic hu₁ hu₂
    have hBw := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hw).1
    have hw_t₁ : controlTrajectory A B 0 0 w t₁ = xs s := by
      refine controlTrajectory_congr_ae 0 ?_
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₁_pos.le]
      exact Filter.Eventually.of_forall fun _ hr ↦ Set.piecewise_eq_of_mem _ _ _ hr.2
    have hw_t₂ : controlTrajectory A B t₁ (xs s) w t₂ = g s + v := by
      have hcongr : controlTrajectory A B t₁ (xs s) w t₂ =
          controlTrajectory A B t₁ (xs s) u₂ t₂ := by
        refine controlTrajectory_congr_ae (xs s) ?_
        rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₁₂]
        exact Filter.Eventually.of_forall fun _ hr ↦
          Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr hr.1)
      have hprop_shift : ODE.l1LinearPropagator A t₂ t₁ =
          ODE.l1LinearPropagator A ((d : ℝ) * T + s) s := by
        simpa only [Int.cast_natCast,
          show (d : ℝ) * T + s + (k : ℝ) * T = t₂ by dsimp only [t₂]; push_cast; ring,
          show s + (k : ℝ) * T = t₁ by dsimp only [t₁]; ring] using
          ODE.l1LinearPropagator_add_int_mul hA hAper (k : ℤ) ((d : ℝ) * T + s) s
      rw [hcongr, controlTrajectory_eq_propagator_add_zero, hprop_shift, hv_eq]
    refine mem_autonomizedReachableFrom_iff.mpr ⟨t₂, ht₁_pos.le.trans ht₁₂, ?_⟩
    rw [autonomizedReachableSet_eq, mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rw [phaseShift_def, zero_add]; dsimp only [t₂]
      rw [AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period,
        smul_zero, zero_add]
    · rw [phaseRep_zero, zero_add]; exact mem_reachableSet_iff.mpr
        ⟨w, hw, (controlTrajectory_comp hA hBw 0 t₁ 0 t₂).symm.trans (hw_t₁.symm ▸ hw_t₂)⟩
  let y₀ := dPeriodPropagator A hA T hAper τ₀ x₀
  let W_s : Set ℝ := Ioo 0 (2 * T) ∩ g ⁻¹' Metric.ball y₀ (ε / 2)
  have hW_open : IsOpen W_s := isOpen_Ioo.inter (Metric.isOpen_ball.preimage hg_cont)
  have hs₀_W : s₀ ∈ W_s := ⟨hs₀_Ioo, by
    rw [mem_preimage, hg_s₀]; exact Metric.mem_ball_self (half_pos hε)⟩
  rw [mem_interior]
  refine ⟨(((↑) : ℝ → AddCircle T) '' W_s) ×ˢ Metric.ball y₀ (ε / 2), ?_,
    (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ hW_open).prod Metric.isOpen_ball,
    ⟨⟨s₀, hs₀_W, hs₀_coe⟩, Metric.mem_ball_self (half_pos hε)⟩⟩
  rintro ⟨_, y⟩ ⟨⟨s, ⟨hs_Ioo, hs_ball⟩, rfl⟩, hy_ball⟩
  have hv_ball : y - g s ∈ Metric.ball (0 : Euc d) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hs_ball
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    calc ‖y - g s‖ = ‖(y - y₀) - (g s - y₀)‖ := by congr 1; abel
      _ ≤ ‖y - y₀‖ + ‖g s - y₀‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy_ball hs_ball
      _ = ε := add_halves ε
  simpa only [add_sub_cancel] using hreach_ball hs_Ioo.1 hv_ball

/-- Fiberwise application of `dPeriodPropagator` maps
`closure (autonomizedReachableFrom A B U T (0, 0))` into
`closure (interior (autonomizedReachableFrom A B U T (0, 0)))` under unconstrained controllability
and `0 ∈ interior U`. -/
theorem fiberwiseImage_dPeriodPropagator_closure_subset_closure_interior_reachable
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
      (closure (autonomizedReachableFrom A B U T (0, 0))) ⊆
      closure (interior (autonomizedReachableFrom A B U T (0, 0))) := by
  let Φ : AddCircle T × Euc d → AddCircle T × Euc d :=
    fun p ↦ (p.1, dPeriodPropagator A hA T hAper p.1 p.2)
  have hΦ_cont : Continuous Φ := continuous_fst.prodMk
    (((continuous_dPeriodPropagator A hA T hAper).comp continuous_fst).clm_apply continuous_snd)
  have himg (S : Set (AddCircle T × Euc d)) :
      fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x) S = Φ '' S := by
    ext ⟨τ, y⟩; rw [mem_fiberwiseImage_iff, Set.mem_image]; dsimp only; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(τ, x), hx, rfl⟩
    · rintro ⟨⟨_, x⟩, hx, hEq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨x, hx, rfl⟩
  rw [himg]
  exact (image_closure_subset_closure_image hΦ_cont).trans (closure_mono
    (himg _ ▸ fiberwiseImage_dPeriodPropagator_subset_interior_reachable
      hA hB hAper hBper hU_0 hctrl))

/-- Fiberwise application of `(dPeriodPropagator ... τ).symm` maps
`autonomizedControllableTo A B U T (0, 0)` into
`interior (autonomizedControllableTo A B U T (0, 0))` under unconstrained controllability and
`0 ∈ interior U`. -/
theorem fiberwiseImage_dPeriodPropagator_symm_subset_interior_controllable
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
      (autonomizedControllableTo A B U T (0, 0)) ⊆
      interior (autonomizedControllableTo A B U T (0, 0)) := by
  rintro ⟨τ, y⟩ hy
  obtain ⟨x, hx_ctrl, rfl⟩ : ∃ x, (τ, x) ∈ autonomizedControllableTo A B U T (0, 0) ∧
      (dPeriodPropagator A hA T hAper τ).symm x = y := mem_fiberwiseImage_iff.mp hy
  rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (0, 0) (τ, _),
    neg_zero]
  apply fiberwiseImage_dPeriodPropagator_subset_interior_reachable
    (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) (periodic_reversedA hAper 0)
    (periodic_reversedB hBper 0) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper Fact.out 0).mpr hctrl)
  refine mem_fiberwiseImage_iff.mpr ⟨x, ?_, ?_⟩
  · simpa only [neg_zero] using (mem_autonomizedControllableTo_iff_neg_fst_mem_reversed
      hA hB hAper hBper U (0, 0) (τ, x)).mp hx_ctrl
  · rw [dPeriodPropagator_reversedA_zero hA hAper (-τ), neg_neg]

/-- Fiberwise decomposition `interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) =
stableCoreSlice ... τ + centerUnstableFiber ... τ` for every `τ : AddCircle T`. -/
theorem interior_reachablePeriodUnion_eq_stableCoreSlice_add_centerUnstable
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (τ : AddCircle T) :
    interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) =
      stableCoreSlice A B U hA T hAper τ +
        (centerUnstableFiber A hA T hAper τ : Set (Euc d)) := by
  let C : Set (Euc d) := interior (reachablePeriodUnion A B U T (phaseRep T τ) 0)
  have hC_conv : Convex ℝ C := convex_interior_reachablePeriodUnion_zero hA hB hAper hBper
    (Fact.out : 0 < T).le (phaseRep_mem_Ico T τ).1 hU_conv (interior_subset hU_0)
  have hCU_sub : (centerUnstableFiber A hA T hAper τ : Set (Euc d)) ⊆ C := by
    obtain ⟨h1, h2⟩ := centerUnstableFiber_subset_reachablePeriodUnion hA hB hAper hBper
      (phaseRep_mem_Ico T τ) hU_conv hU_0 hctrl
    rw [coe_phaseRep] at h1; exact h1.trans h2
  have habsorb : C + (centerUnstableFiber A hA T hAper τ : Set (Euc d)) = C :=
    open_convex_add_submodule_eq_self isOpen_interior hC_conv hCU_sub
  refine Subset.antisymm (fun x hx ↦ ?_)
    ((add_subset_add_right fun _ h ↦ (mem_stableCoreSlice_iff.mp h).1).trans_eq habsorb)
  let y : Euc d := stableProjAt A hA T hAper τ x
  let z : Euc d := centerUnstableProjAt A hA T hAper τ x
  have hy_st : y ∈ stableFiber A hA T hAper τ :=
    range_stableProjAt A hA T hAper τ ▸ LinearMap.mem_range_self _ x
  have hz_cu : z ∈ centerUnstableFiber A hA T hAper τ :=
    range_centerUnstableProjAt A hA T hAper τ ▸ LinearMap.mem_range_self _ x
  have hsum : y + z = x := by
    simpa only [add_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (stableProjAt_add_centerUnstableProjAt A hA T hAper τ) x
  have hy_C : y ∈ C := by
    rw [eq_add_neg_of_add_eq hsum, ← habsorb]
    exact ⟨x, hx, -z, Submodule.neg_mem _ hz_cu, rfl⟩
  exact ⟨y, mem_stableCoreSlice_iff.mpr ⟨hy_C, hy_st⟩, z, hz_cu, hsum⟩

/-- Dual fiberwise decomposition `interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) =
centerStableFiber ... τ + unstableCoreSlice ... τ` for every `τ : AddCircle T`. -/
theorem interior_controllablePeriodUnion_eq_centerStable_add_unstableCoreSlice
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (τ : AddCircle T) :
    interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) =
      (centerStableFiber A hA T hAper τ : Set (Euc d)) +
        unstableCoreSlice A B U hA T hAper τ := by
  have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  rw [controllablePeriodUnion_phaseRep_zero_eq_reversed hA hB hAper hBper h0U τ,
    interior_reachablePeriodUnion_eq_stableCoreSlice_add_centerUnstable
      (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) (periodic_reversedA hAper 0)
      (periodic_reversedB hBper 0) hU_conv hU_0
      ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper Fact.out 0).mpr hctrl) (-τ),
    ← unstableCoreSlice_eq_reversed_stableCoreSlice hA hB hAper hBper h0U τ,
    centerUnstableFiber_reversedA_zero hA hAper (-τ), neg_neg, add_comm]

/-- Spectral sandwich characterization of `autonomizedReachableFrom A B U T (0, 0)` on
`AddCircle T × ℝ^d` (`X(dT + ·, ·) 𝒦⁻ ⊕ ℰ⁺,⁰ ⊆ int R^a(0, 0) ⊆ 𝒦⁻ ⊕ ℰ⁺,⁰`) with uniformly bounded
convex core slices `K_τ⁻`. -/
theorem autonomizedReachableFrom_spectral_sandwich
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
        interior (autonomizedReachableFrom A B U T (0, 0)) ∧
      fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
            (stableCoreBundle A B U hA T hAper))
          (centerUnstableBundle A hA T hAper) ⊆
        interior (autonomizedReachableFrom A B U T (0, 0)) ∧
      interior (autonomizedReachableFrom A B U T (0, 0)) ⊆
        fiberwiseAdd (stableCoreBundle A B U hA T hAper) (centerUnstableBundle A hA T hAper) ∧
      centerUnstableBundle A hA T hAper ⊆ interior (autonomizedReachableFrom A B U T (0, 0)) ∧
      (∀ τ : AddCircle T, Convex ℝ (stableCoreSlice A B U hA T hAper τ)) ∧
      (∃ M > 0, ∀ (τ : AddCircle T) (x : Euc d),
        x ∈ stableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M) := by
  have hlower : fiberwiseAdd
      (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
        (stableCoreBundle A B U hA T hAper))
      (centerUnstableBundle A hA T hAper) ⊆
      interior (autonomizedReachableFrom A B U T (0, 0)) := by
    rintro ⟨τ, x⟩ hx
    rcases mem_fiberwiseAdd_iff.mp hx with ⟨y', z, hy', hz_cu_b, rfl⟩
    have hz_cu : z ∈ centerUnstableFiber A hA T hAper τ := mem_centerUnstableBundle_iff.mp hz_cu_b
    obtain ⟨y, hy_b, rfl⟩ : ∃ y, (τ, y) ∈ stableCoreBundle A B U hA T hAper ∧
        dPeriodPropagator A hA T hAper τ y = y' := mem_fiberwiseImage_iff.mp hy'
    have hy_core : y ∈ stableCoreSlice A B U hA T hAper τ := mem_stableCoreBundle_iff.mp hy_b
    let z' : Euc d := (dPeriodPropagator A hA T hAper τ).symm z
    have hz'_cu : z' ∈ centerUnstableFiber A hA T hAper τ := by
      rw [← dPeriodPropagator_map_centerUnstableFiber A hA T hAper τ, Submodule.mem_map] at hz_cu
      rcases hz_cu with ⟨w, hw, hw_eq⟩
      rwa [show z' = w by
        dsimp only [z']; rw [← hw_eq]; exact (dPeriodPropagator A hA T hAper τ).symm_apply_apply w]
    have hyz'_mem : y + z' ∈ interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) := by
      rw [interior_reachablePeriodUnion_eq_stableCoreSlice_add_centerUnstable
        hA hB hAper hBper hU_conv hU_0 hctrl τ]
      exact ⟨y, hy_core, z', hz'_cu, rfl⟩
    apply fiberwiseImage_dPeriodPropagator_subset_interior_reachable
      hA hB hAper hBper hU_0 hctrl
    refine mem_fiberwiseImage_iff.mpr
      ⟨y + z', mem_autonomizedReachableFrom_zero_iff.mpr (interior_subset hyz'_mem), ?_⟩
    rw [map_add, (dPeriodPropagator A hA T hAper τ).apply_symm_apply z]
  have hupper : interior (autonomizedReachableFrom A B U T (0, 0)) ⊆
      fiberwiseAdd (stableCoreBundle A B U hA T hAper) (centerUnstableBundle A hA T hAper) := by
    rintro ⟨τ, x⟩ hx
    let ι : Euc d → AddCircle T × Euc d := fun v ↦ (τ, v)
    have hpre : ι ⁻¹' autonomizedReachableFrom A B U T (0, 0) =
        reachablePeriodUnion A B U T (phaseRep T τ) 0 := by
      ext v; exact mem_autonomizedReachableFrom_zero_iff
    have hx_int : x ∈ interior (reachablePeriodUnion A B U T (phaseRep T τ) 0) :=
      hpre ▸ preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id) hx
    rw [interior_reachablePeriodUnion_eq_stableCoreSlice_add_centerUnstable
      hA hB hAper hBper hU_conv hU_0 hctrl τ] at hx_int
    rcases hx_int with ⟨y, hy, z, hz, rfl⟩
    exact mem_fiberwiseAdd_iff.mpr
      ⟨y, z, mem_stableCoreBundle_iff.mpr hy, mem_centerUnstableBundle_iff.mpr hz, rfl⟩
  have hcu : centerUnstableBundle A hA T hAper ⊆
      interior (autonomizedReachableFrom A B U T (0, 0)) := fun ⟨τ, z⟩ hz ↦
    hlower (mem_fiberwiseAdd_iff.mpr ⟨0, z, mem_fiberwiseImage_iff.mpr
      ⟨0, mem_stableCoreBundle_iff.mpr (zero_mem_stableCoreSlice hA hB hAper hBper hU_0 hctrl τ),
        map_zero _⟩, hz, zero_add z⟩)
  exact ⟨univ_prod_zero_subset_interior_autonomizedReachableFrom hA hB hAper hBper hU_0 hctrl 0,
    hlower, hupper, hcu, convex_stableCoreSlice hA hB hAper hBper hU_conv (interior_subset hU_0),
    exists_norm_le_stableCoreSlice hA hB hAper hBper hU_bdd⟩

/-- Spectral sandwich characterization of `autonomizedControllableTo A B U T (0, 0)` on
`AddCircle T × ℝ^d` (`ℰ⁻,⁰ ⊕ X(-dT + ·, ·) 𝒦⁺ ⊆ int C^a(0, 0) ⊆ ℰ⁻,⁰ ⊕ 𝒦⁺`) with uniformly bounded
convex core slices `K_τ⁺`. -/
theorem autonomizedControllableTo_spectral_sandwich
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
        interior (autonomizedControllableTo A B U T (0, 0)) ∧
      fiberwiseAdd
          (centerStableBundle A hA T hAper)
          (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
            (unstableCoreBundle A B U hA T hAper)) ⊆
        interior (autonomizedControllableTo A B U T (0, 0)) ∧
      interior (autonomizedControllableTo A B U T (0, 0)) ⊆
        fiberwiseAdd (centerStableBundle A hA T hAper) (unstableCoreBundle A B U hA T hAper) ∧
      centerStableBundle A hA T hAper ⊆ interior (autonomizedControllableTo A B U T (0, 0)) ∧
      (∀ τ : AddCircle T, Convex ℝ (unstableCoreSlice A B U hA T hAper τ)) ∧
      (∃ M > 0, ∀ (τ : AddCircle T) (x : Euc d),
        x ∈ unstableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M) := by
  have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  obtain ⟨_, hr1, hr2, hr3, _, _⟩ := autonomizedReachableFrom_spectral_sandwich
    (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) (periodic_reversedA hAper 0)
    (periodic_reversedB hBper 0) hU_bdd hU_conv hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper Fact.out 0).mpr hctrl)
  refine ⟨univ_prod_zero_subset_interior_autonomizedControllableTo hA hB hAper hBper hU_0 hctrl 0,
    ?_, ?_, ?_, convex_unstableCoreSlice hA hB hAper hBper hU_conv h0U,
    exists_norm_le_unstableCoreSlice hA hB hAper hBper hU_bdd h0U⟩
  · rintro ⟨τ, x⟩ hx
    rcases mem_fiberwiseAdd_iff.mp hx with ⟨z, y', hz_cs_b, hy', rfl⟩
    obtain ⟨y, hy_b, rfl⟩ : ∃ y, (τ, y) ∈ unstableCoreBundle A B U hA T hAper ∧
        (dPeriodPropagator A hA T hAper τ).symm y = y' := mem_fiberwiseImage_iff.mp hy'
    rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (0, 0), neg_zero]
    dsimp only
    refine hr1 (mem_fiberwiseAdd_iff.mpr
      ⟨dPeriodPropagator (reversedA 0 A) (locallyIntegrable_reversedA hA 0) T
          (periodic_reversedA hAper 0) (-τ) y,
        z, mem_fiberwiseImage_iff.mpr ⟨y, ?_, rfl⟩, ?_, ?_⟩)
    · exact mem_stableCoreBundle_iff.mpr (unstableCoreSlice_eq_reversed_stableCoreSlice
        hA hB hAper hBper h0U τ ▸ mem_unstableCoreBundle_iff.mp hy_b)
    · rw [mem_centerUnstableBundle_iff, centerUnstableFiber_reversedA_zero hA hAper, neg_neg]
      exact mem_centerStableBundle_iff.mp hz_cs_b
    · rw [dPeriodPropagator_reversedA_zero hA hAper (-τ), neg_neg, add_comm]
  · rintro ⟨τ, x⟩ hx
    rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (0, 0),
      neg_zero] at hx
    rcases mem_fiberwiseAdd_iff.mp (hr2 hx) with ⟨y, z, hy_b, hz_b, rfl⟩
    refine mem_fiberwiseAdd_iff.mpr ⟨z, y, ?_, ?_, add_comm z y⟩
    · rw [mem_centerStableBundle_iff, ← neg_neg τ, ← centerUnstableFiber_reversedA_zero hA hAper]
      exact mem_centerUnstableBundle_iff.mp hz_b
    · exact mem_unstableCoreBundle_iff.mpr (unstableCoreSlice_eq_reversed_stableCoreSlice
        hA hB hAper hBper h0U τ |>.symm ▸ mem_stableCoreBundle_iff.mp hy_b)
  · rintro ⟨τ, z⟩ hz
    rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (0, 0), neg_zero]
    apply hr3
    rw [mem_centerUnstableBundle_iff, centerUnstableFiber_reversedA_zero hA hAper, neg_neg]
    exact mem_centerStableBundle_iff.mp hz

/-- Combined spectral sandwich characterization of both `autonomizedReachableFrom A B U T (0, 0)`
and `autonomizedControllableTo A B U T (0, 0)` on `AddCircle T × ℝ^d`. -/
theorem spectral_characterization_reachable_controllable
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ((Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
        interior (autonomizedReachableFrom A B U T (0, 0)) ∧
      fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
            (stableCoreBundle A B U hA T hAper))
          (centerUnstableBundle A hA T hAper) ⊆
        interior (autonomizedReachableFrom A B U T (0, 0)) ∧
      interior (autonomizedReachableFrom A B U T (0, 0)) ⊆
        fiberwiseAdd (stableCoreBundle A B U hA T hAper) (centerUnstableBundle A hA T hAper)) ∧
    ((Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
        interior (autonomizedControllableTo A B U T (0, 0)) ∧
      fiberwiseAdd
          (centerStableBundle A hA T hAper)
          (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
            (unstableCoreBundle A B U hA T hAper)) ⊆
        interior (autonomizedControllableTo A B U T (0, 0)) ∧
      interior (autonomizedControllableTo A B U T (0, 0)) ⊆
        fiberwiseAdd (centerStableBundle A hA T hAper) (unstableCoreBundle A B U hA T hAper)) ∧
    (∀ τ : AddCircle T,
      Convex ℝ (stableCoreSlice A B U hA T hAper τ) ∧
        Convex ℝ (unstableCoreSlice A B U hA T hAper τ)) ∧
    (∃ M > 0, ∀ (τ : AddCircle T) (x : Euc d),
      (x ∈ stableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M) ∧
        (x ∈ unstableCoreSlice A B U hA T hAper τ → ‖x‖ ≤ M)) := by
  obtain ⟨hr0, hr1, hr2, _, hr_conv, M₁, hM₁_pos, hM₁⟩ :=
    autonomizedReachableFrom_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  obtain ⟨hc0, hc1, hc2, _, hc_conv, M₂, _hM₂_pos, hM₂⟩ :=
    autonomizedControllableTo_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  refine ⟨⟨hr0, hr1, hr2⟩, ⟨hc0, hc1, hc2⟩, fun τ ↦ ⟨hr_conv τ, hc_conv τ⟩,
    ⟨max M₁ M₂, lt_of_lt_of_le hM₁_pos (le_max_left M₁ M₂), fun τ x ↦
      ⟨fun hx ↦ (hM₁ τ x hx).trans (le_max_left M₁ M₂),
        fun hx ↦ (hM₂ τ x hx).trans (le_max_right M₁ M₂)⟩⟩⟩

end SpectralSandwich

end Papers.arxiv_2212_05308
