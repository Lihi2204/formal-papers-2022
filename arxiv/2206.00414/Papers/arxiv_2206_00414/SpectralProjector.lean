module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.SpectralFourier

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Wavenumber Shells, Leray Transverse Projector, and Spectral Transfers

This module formalizes the wavenumber shell decomposition, the Fourier-space Leray transverse
projector `\mathbf{P}(n)`, and the spectral energy transfer, source, and viscous dissipation
functionals of Section 6.2 of `arXiv:2206.00414v2` under standard Lean
axioms:

1. Integer-to-half-integer wavenumber separation `kMod n \ne k + 1/2`, disjoint covering shells
   `shellFinset d k`, modal and shell kinetic energy spectra `modeEnergy` and `shellEnergy`, and
   summation `\sum_{k=0}^\infty \mathcal{E}(k) = E_{tot}(u)`.
2. The Leray transverse projector `transverseProj n` (`P_{ij}(n) = \delta_{ij} - n_i n_j / |n|^2`
   for `n \ne 0`, `I` at `n = 0`), self-adjointness, idempotence, gradient annihilation, and
   invariance of Fourier modes of divergence-free vector fields.
3. Modal and shellwise advective transfers `modeAdvectiveTransfer` / `shellAdvectiveTransfer`,
   cubic damping `modeCubicDamping` / `shellCubicDamping`, activity source `shellActivitySource`,
   viscous dissipation `shellViscousDissipation`, and shell-enclosure inequalities `(k \pm 1/2)^2`.

## Main declarations

* `Papers.arxiv_2206_00414.kMod_ne_nat_add_half`, `Papers.arxiv_2206_00414.shellFinset`,
  `Papers.arxiv_2206_00414.hasSum_shellFinset_of_hasSum`,
  `Papers.arxiv_2206_00414.modeEnergy`, `Papers.arxiv_2206_00414.shellEnergy`,
  `Papers.arxiv_2206_00414.tsum_shellEnergy_eq_totalKineticEnergy`.
* `Papers.arxiv_2206_00414.transverseProj`,
  `Papers.arxiv_2206_00414.transverseProj_selfAdjoint`,
  `Papers.arxiv_2206_00414.transverseProj_idempotent`,
  `Papers.arxiv_2206_00414.transverseProj_gradient_eq_zero`,
  `Papers.arxiv_2206_00414.transverseProj_vecMFourierCoeff_eq_self`.
* `Papers.arxiv_2206_00414.modeAdvectiveTransfer`,
  `Papers.arxiv_2206_00414.shellAdvectiveTransfer`,
  `Papers.arxiv_2206_00414.modeCubicDamping`, `Papers.arxiv_2206_00414.shellCubicDamping`,
  `Papers.arxiv_2206_00414.shellActivitySource`,
  `Papers.arxiv_2206_00414.shellViscousDissipation`,
  `Papers.arxiv_2206_00414.shellViscousDissipation_le`,
  `Papers.arxiv_2206_00414.le_shellViscousDissipation`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:seb}`,
    `\label{Pdef}`.

## Formalization Notes

See `Papers/arxiv_2206_00414/SpectralBudget.lean` and `README.md#formalization-notes` for the
`\label{eq:enonlin}`
(`arxiv-2.tex:454`) sign error on `shellActivitySource`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 3. Wavenumber Shells and Energy Spectrum -/

/-- No integer wavevector `n \in \mathbb{Z}^d` has Euclidean modulus `k + 1/2` (`k \in \mathbb{N}`),
because `|n|^2 \in \mathbb{Z}` while `(k + 1/2)^2 = k^2 + k + 1/4 \notin \mathbb{Z}`. -/
theorem kMod_ne_nat_add_half {d : ℕ} (n : Fin d → ℤ) (k : ℕ) :
    kMod n ≠ (k : ℝ) + 1 / 2 := by
  intro h
  have hsq : kModSq n = ((k : ℝ) + 1 / 2) ^ 2 := by rw [← kMod_sq n, h]
  let S : ℤ := ∑ i : Fin d, (n i) ^ 2
  have hS : (4 * S : ℤ) = 4 * ((k : ℤ) ^ 2 + (k : ℤ)) + 1 := by
    have hr : ((4 * S : ℤ) : ℝ) = ((4 * ((k : ℤ) ^ 2 + (k : ℤ)) + 1 : ℤ) : ℝ) := by
      push_cast [S]
      have hS_real : (∑ i : Fin d, (n i : ℝ) ^ 2) = kModSq n := (kModSq_apply n).symm
      rw [hS_real, hsq]
      ring
    exact Int.cast_injective hr
  omega

/-- Finite set of wavevectors `n \in \mathbb{Z}^d` in the spherical shell
`k - 1/2 \le |n| \le k + 1/2`. -/
def shellFinset (d k : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k + 1 : ℤ)) (k + 1)).filter
    fun n ↦ (k : ℝ) - 1 / 2 ≤ kMod n ∧ kMod n ≤ (k : ℝ) + 1 / 2

theorem shellFinset_def (d k : ℕ) :
    shellFinset d k =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k + 1 : ℤ)) (k + 1)).filter
        fun n ↦ (k : ℝ) - 1 / 2 ≤ kMod n ∧ kMod n ≤ (k : ℝ) + 1 / 2 := by rfl

@[simp, grind =]
theorem mem_shellFinset_iff {d k : ℕ} {n : Fin d → ℤ} :
    n ∈ shellFinset d k ↔ (k : ℝ) - 1 / 2 ≤ kMod n ∧ kMod n ≤ (k : ℝ) + 1 / 2 := by
  rw [shellFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Finset.mem_Icc.mpr ?_, h1, h2⟩⟩
  have hsq : (n i : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
    have hle1 : (n i : ℝ) ^ 2 ≤ kModSq n := by
      rw [kModSq_apply]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
    have hle2 : kModSq n ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
      rw [← kMod_sq n]
      exact pow_le_pow_left₀ (kMod_nonneg n) h2 2
    have hlt3 : ((k : ℝ) + 1 / 2) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have habs := abs_lt_of_sq_lt_sq' hsq (by positivity)
  exact ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩

@[simp]
theorem shellFinset_zero (d : ℕ) : shellFinset d 0 = {0} := by
  ext n
  rw [mem_shellFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hle⟩
    have hsq : kModSq n ≤ (1 / 4 : ℝ) := by rw [← kMod_sq n]; nlinarith [kMod_nonneg n]
    have hZ : ∑ i : Fin d, (n i) ^ 2 ≤ 0 := by
      have hr : ((∑ i : Fin d, (n i) ^ 2 : ℤ) : ℝ) ≤ 1 / 4 := by
        simpa [kModSq_apply] using hsq
      have : (∑ i : Fin d, (n i) ^ 2 : ℤ) < 1 := by
        exact_mod_cast hr.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
      omega
    have h0 : ∑ i : Fin d, (n i) ^ 2 = 0 :=
      le_antisymm hZ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq0 : kModSq n = 0 := by rw [kModSq_apply]; exact_mod_cast h0
    exact kModSq_eq_zero_iff.mp hsq0
  · rintro rfl; norm_num

theorem mem_shellFinset_neg_iff {d k : ℕ} {n : Fin d → ℤ} :
    -n ∈ shellFinset d k ↔ n ∈ shellFinset d k := by
  simp [mem_shellFinset_iff]

theorem disjoint_shellFinset {d k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (shellFinset d k₁) (shellFinset d k₂) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [mem_shellFinset_iff] at h1 h2
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
  · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    exact kMod_ne_nat_add_half n k₁ (by linarith [h1.2, h2.1])
  · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
    exact kMod_ne_nat_add_half n k₂ (by linarith [h2.2, h1.1])

private lemma mem_shellFinset_floor {d : ℕ} (n : Fin d → ℤ) :
    n ∈ shellFinset d (Nat.floor (kMod n + 1 / 2)) := by
  rw [mem_shellFinset_iff]
  have hnn : 0 ≤ kMod n + 1 / 2 := by linarith [kMod_nonneg n]
  exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (kMod n + 1 / 2)]⟩

theorem existsUnique_mem_shellFinset {d : ℕ} (n : Fin d → ℤ) :
    ∃! k : ℕ, n ∈ shellFinset d k := by
  refine ⟨Nat.floor (kMod n + 1 / 2), mem_shellFinset_floor n, fun k hk ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_shellFinset hne) hk (mem_shellFinset_floor n)

/-- Re-summation of any summable wavevector series over disjoint spherical wavenumber shells. -/
theorem hasSum_shellFinset_of_hasSum {d : ℕ} {f : (Fin d → ℤ) → ℝ} {S : ℝ}
    (hf : HasSum f S) :
    HasSum (fun k : ℕ ↦ ∑ n ∈ shellFinset d k, f n) S := by
  let e : (Σ k : ℕ, {n : Fin d → ℤ // n ∈ shellFinset d k}) ≃ (Fin d → ℤ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun n ↦ ⟨Nat.floor (kMod n + 1 / 2), n, mem_shellFinset_floor n⟩
      left_inv := fun ⟨k, n, hn⟩ ↦ by
        have hfl : Nat.floor (kMod n + 1 / 2) = k :=
          (existsUnique_mem_shellFinset n).unique (mem_shellFinset_floor n) hn
        subst hfl; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : HasSum (fun p : Σ k : ℕ, {n : Fin d → ℤ // n ∈ shellFinset d k} ↦ f p.2.1) S :=
    e.hasSum_iff.mpr hf
  refine hsig.sigma fun k ↦ ?_
  simpa only [Finset.sum_coe_sort] using
    hasSum_fintype fun n : {n : Fin d → ℤ // n ∈ shellFinset d k} ↦ f n.1

/-- Modal kinetic energy `\frac{1}{2} \|\widetilde{u}(n)\|^2` at wavevector `n \in \mathbb{Z}^d`. -/
def modeEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ‖vecMFourierCoeff u n‖ ^ 2

theorem modeEnergy_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) :
    modeEnergy u n = (1 / 2 : ℝ) * ‖vecMFourierCoeff u n‖ ^ 2 := by rfl

@[simp, grind =]
theorem modeEnergy_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) :
    modeEnergy u n = (1 / 2 : ℝ) * ‖vecMFourierCoeff u n‖ ^ 2 := by rfl

theorem modeEnergy_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) : 0 ≤ modeEnergy u n := by
  rw [modeEnergy_apply]; positivity

/-- Representation of `modeEnergy u n` via `\widetilde{u}(n) \cdot \widetilde{u}(-n)`. -/
theorem modeEnergy_eq_re_sum {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    modeEnergy u n =
      (1 / 2 : ℝ) * (∑ i : Fin d, vecMFourierCoeff u n i * vecMFourierCoeff u (-n) i).re := by
  rw [modeEnergy_apply, EuclideanSpace.norm_sq_eq, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMFourierCoeff_neg, RCLike.star_def, mul_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Shell-averaged kinetic energy spectrum `\mathcal{E}(k)` on `k - 1/2 \le |n| \le k + 1/2`. -/
def shellEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  ∑ n ∈ shellFinset d k, modeEnergy u n

theorem shellEnergy_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    shellEnergy u k = ∑ n ∈ shellFinset d k, modeEnergy u n := by rfl

@[simp, grind =]
theorem shellEnergy_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    shellEnergy u k = ∑ n ∈ shellFinset d k, modeEnergy u n := by rfl

theorem shellEnergy_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : 0 ≤ shellEnergy u k :=
  Finset.sum_nonneg fun _ _ ↦ modeEnergy_nonneg u _

theorem shellEnergy_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    shellEnergy u 0 = modeEnergy u 0 := by
  simp [shellEnergy_apply]

/-- Parseval decomposition of total kinetic energy into wavenumber shells:
`\sum_{k=0}^\infty \mathcal{E}(k) = E_{tot}(u)`. -/
theorem tsum_shellEnergy_eq_totalKineticEnergy {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cont : Continuous u) :
    HasSum (shellEnergy u) (totalKineticEnergy u) := by
  have hmode : HasSum (modeEnergy u) (totalKineticEnergy u) := by
    rw [totalKineticEnergy_apply]
    exact ((hasSum_norm_sq_vecMFourierCoeff hu_per hu_cont).mul_left (1 / 2 : ℝ)).congr_fun
      fun n ↦ (modeEnergy_apply u n).symm
  exact (hasSum_shellFinset_of_hasSum hmode).congr_fun fun k ↦ (shellEnergy_apply u k).symm

/-! ### 4. Leray Transverse Projector -/

/-- Leray transverse projector `\mathbf{P}(n)` on `\mathbb{C}^d`, defined as `I` at `n = 0` and
`P_{ij}(n) = \delta_{ij} - n_i n_j / |n|^2` for `n \ne 0`. -/
def transverseProj {d : ℕ} (n : Fin d → ℤ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) -
    (((kModSq n : ℂ)⁻¹ • innerSL ℂ (waveVecℂ n)).smulRight (waveVecℂ n))

theorem transverseProj_def {d : ℕ} (n : Fin d → ℤ) :
    transverseProj n = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) -
      (((kModSq n : ℂ)⁻¹ • innerSL ℂ (waveVecℂ n)).smulRight (waveVecℂ n)) := by rfl

@[simp]
theorem transverseProj_zero {d : ℕ} :
    transverseProj (0 : Fin d → ℤ) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) := by
  rw [transverseProj_def, waveVecℂ_zero]
  ext v i
  simp

@[simp, grind =]
theorem transverseProj_apply {d : ℕ} (n : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin d)) :
    transverseProj n v = v - (⟪waveVecℂ n, v⟫_ℂ / (kModSq n : ℂ)) • waveVecℂ n := by
  rw [transverseProj_def]
  simp [div_eq_inv_mul]

/-- Explicit matrix representation
`(\mathbf{P}(n) v)_i = \sum_j (\delta_{ij} - n_i n_j / |n|^2) v_j`
for `n \ne 0`. -/
theorem transverseProj_apply_coord {d : ℕ} {n : Fin d → ℤ} (_hn : n ≠ 0)
    (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    transverseProj n v i =
      ∑ j : Fin d, ((if i = j then (1 : ℂ) else 0) -
        (n i : ℂ) * (n j : ℂ) / (kModSq n : ℂ)) * v j := by
  rw [transverseProj_apply, PiLp.sub_apply, PiLp.smul_apply, waveVecℂ_apply, PiLp.inner_apply]
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  congr 1
  simp only [waveVecℂ_apply, RCLike.inner_apply, map_intCast, smul_eq_mul,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inner-product self-adjointness
`\langle \mathbf{P}(n) u, v\rangle = \langle u, \mathbf{P}(n) v\rangle`. -/
theorem transverseProj_inner_left {d : ℕ} (n : Fin d → ℤ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪transverseProj n u, v⟫_ℂ = ⟪u, transverseProj n v⟫_ℂ := by
  rw [transverseProj_apply, transverseProj_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_div₀, RCLike.star_def,
    Complex.conj_ofReal, ← inner_conj_symm (waveVecℂ n) u, Complex.conj_conj]
  ring

/-- Self-adjointness of `transverseProj n` as a bounded linear operator on `\mathbb{C}^d`. -/
theorem transverseProj_selfAdjoint {d : ℕ} (n : Fin d → ℤ) :
    IsSelfAdjoint (transverseProj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact transverseProj_inner_left n u v

/-- Idempotence `\mathbf{P}(n)^2 = \mathbf{P}(n)` of the Leray transverse projector. -/
theorem transverseProj_idempotent {d : ℕ} (n : Fin d → ℤ) :
    transverseProj n ∘L transverseProj n = transverseProj n := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, transverseProj_apply, transverseProj_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnsq : (kModSq n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt kModSq_eq_zero_iff.mp hn)
    have hinner : ⟪waveVecℂ n, v - (⟪waveVecℂ n, v⟫_ℂ / (kModSq n : ℂ)) • waveVecℂ n⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_waveVecℂ_self, div_mul_cancel₀ _ hnsq, sub_self]
    rw [hinner, zero_div, zero_smul, sub_zero]

theorem transverseProj_transverseProj {d : ℕ} (n : Fin d → ℤ)
    (v : EuclideanSpace ℂ (Fin d)) :
    transverseProj n (transverseProj n v) = transverseProj n v :=
  DFunLike.congr_fun (transverseProj_idempotent n) v

/-- Annihilation of longitudinal wavevectors `\mathbf{P}(n) n_\mathbb{C} = 0`. -/
theorem transverseProj_waveVecℂ_eq_zero {d : ℕ} (n : Fin d → ℤ) :
    transverseProj n (waveVecℂ n) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnsq : (kModSq n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt kModSq_eq_zero_iff.mp hn)
    rw [transverseProj_apply, inner_waveVecℂ_self, div_self hnsq, one_smul, sub_self]

/-- Annihilation of Fourier-space pressure gradients `\mathbf{P}(n)\widetilde{\nabla p}(n) = 0`. -/
theorem transverseProj_gradient_eq_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_per : IsSpatiallyPeriodic 1 p) (hp_cd : ContDiff ℝ 1 p) (n : Fin d → ℤ) :
    transverseProj n (vecMFourierCoeff (∇ p) n) = 0 := by
  rw [vecMFourierCoeff_gradient hp_per hp_cd n, map_smul, transverseProj_waveVecℂ_eq_zero,
    smul_zero]

/-- Invariance of Fourier modes of divergence-free fields under `\mathbf{P}(n)`. -/
theorem transverseProj_vecMFourierCoeff_eq_self {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) (n : Fin d → ℤ) :
    transverseProj n (vecMFourierCoeff u n) = vecMFourierCoeff u n := by
  rw [transverseProj_apply, inner_waveVecℂ_vecMFourierCoeff_eq_zero hu_per hu_cd hdiv n,
    zero_div, zero_smul, sub_zero]

/-! ### 4b. Spectral Energy Transfers, Source, and Viscous Dissipation -/

/-- Modal advective energy transfer at wavevector `n \in \mathbb{Z}^d`. -/
def modeAdvectiveTransfer {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) : ℝ :=
  -(⟪vecMFourierCoeff u n,
      transverseProj n (vecMFourierCoeff (TauCeti.PDE.directionalConvection u u) n)⟫_ℂ).re

theorem modeAdvectiveTransfer_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    modeAdvectiveTransfer u n =
      -(⟪vecMFourierCoeff u n,
          transverseProj n (vecMFourierCoeff (TauCeti.PDE.directionalConvection u u) n)⟫_ℂ).re :=
  by rfl

@[simp, grind =]
theorem modeAdvectiveTransfer_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    modeAdvectiveTransfer u n =
      -(⟪vecMFourierCoeff u n,
          transverseProj n (vecMFourierCoeff (TauCeti.PDE.directionalConvection u u) n)⟫_ℂ).re :=
  by rfl

/-- Shell-averaged advective energy transfer `T(k)`. -/
def shellAdvectiveTransfer {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∑ n ∈ shellFinset d k, modeAdvectiveTransfer u n

theorem shellAdvectiveTransfer_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellAdvectiveTransfer u k = ∑ n ∈ shellFinset d k, modeAdvectiveTransfer u n := by rfl

@[simp, grind =]
theorem shellAdvectiveTransfer_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellAdvectiveTransfer u k = ∑ n ∈ shellFinset d k, modeAdvectiveTransfer u n := by rfl

/-- Modal cubic-friction transfer `T_{\beta}(n)` at wavevector `n \in \mathbb{Z}^d`. -/
def modeCubicDamping {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) : ℝ :=
  P.Re_β * (⟪vecMFourierCoeff u n,
      transverseProj n (vecMFourierCoeff (fun x ↦ ‖u x‖ ^ 2 • u x) n)⟫_ℂ).re

theorem modeCubicDamping_def {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    modeCubicDamping P u n =
      P.Re_β * (⟪vecMFourierCoeff u n,
          transverseProj n (vecMFourierCoeff (fun x ↦ ‖u x‖ ^ 2 • u x) n)⟫_ℂ).re := by rfl

@[simp, grind =]
theorem modeCubicDamping_apply {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    modeCubicDamping P u n =
      P.Re_β * (⟪vecMFourierCoeff u n,
          transverseProj n (vecMFourierCoeff (fun x ↦ ‖u x‖ ^ 2 • u x) n)⟫_ℂ).re := by rfl

/-- Shell-averaged cubic-friction transfer `T_\beta(k)`. -/
def shellCubicDamping {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∑ n ∈ shellFinset d k, modeCubicDamping P u n

theorem shellCubicDamping_def {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellCubicDamping P u k = ∑ n ∈ shellFinset d k, modeCubicDamping P u n := by rfl

@[simp, grind =]
theorem shellCubicDamping_apply {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellCubicDamping P u k = ∑ n ∈ shellFinset d k, modeCubicDamping P u n := by rfl

/-- Shell-averaged activity energy source `T_\alpha(k) = +2 \alpha_0 \mathcal{E}(k)`
(correcting the minus sign in `\label{eq:enonlin}`, `arxiv-2.tex:454`). -/
def shellActivitySource {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  2 * P.α₀ * shellEnergy u k

theorem shellActivitySource_def {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellActivitySource P u k = 2 * P.α₀ * shellEnergy u k := by rfl

@[simp, grind =]
theorem shellActivitySource_apply {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellActivitySource P u k = 2 * P.α₀ * shellEnergy u k := by rfl

/-- Shell-averaged viscous dissipation `D_\nu(k)` on `V_d = [0, 1]^d`. -/
def shellViscousDissipation {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * ∑ n ∈ shellFinset d k, kModSq n * modeEnergy u n

theorem shellViscousDissipation_def {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellViscousDissipation P u k =
      2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * ∑ n ∈ shellFinset d k, kModSq n * modeEnergy u n :=
  by rfl

@[simp, grind =]
theorem shellViscousDissipation_apply {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellViscousDissipation P u k =
      2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * ∑ n ∈ shellFinset d k, kModSq n * modeEnergy u n :=
  by rfl

theorem shellViscousDissipation_nonneg {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ shellViscousDissipation P u k := by
  have := P.Re_ν_pos
  rw [shellViscousDissipation_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg (kModSq_nonneg n) (modeEnergy_nonneg u n))

theorem shellViscousDissipation_zero {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    shellViscousDissipation P u 0 = 0 := by
  simp [shellViscousDissipation_apply]

/-- Upper shell-enclosure viscous dissipation bound using `(k + 1/2)^2`. -/
theorem shellViscousDissipation_le {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    shellViscousDissipation P u k ≤
      2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 * shellEnergy u k := by
  have := P.Re_ν_pos
  rw [shellViscousDissipation_apply, shellEnergy_apply,
    mul_assoc (2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2) (((k : ℝ) + 1 / 2) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hk_le : kModSq n ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
    rw [← kMod_sq n]
    exact pow_le_pow_left₀ (kMod_nonneg n) (mem_shellFinset_iff.mp hn).2 2
  exact mul_le_mul_of_nonneg_right hk_le (modeEnergy_nonneg u n)

/-- Lower shell-enclosure viscous dissipation bound using `(k - 1/2)^2` for `k \ge 1`. -/
theorem le_shellViscousDissipation {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * ((k : ℝ) - 1 / 2) ^ 2 * shellEnergy u k ≤
      shellViscousDissipation P u k := by
  have := P.Re_ν_pos
  rw [shellViscousDissipation_apply, shellEnergy_apply,
    mul_assoc (2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2) (((k : ℝ) - 1 / 2) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hle_k : ((k : ℝ) - 1 / 2) ^ 2 ≤ kModSq n := by
    rw [← kMod_sq n]
    exact pow_le_pow_left₀ hk_nn (mem_shellFinset_iff.mp hn).1 2
  exact mul_le_mul_of_nonneg_right hle_k (modeEnergy_nonneg u n)

end Papers.arxiv_2206_00414

end
