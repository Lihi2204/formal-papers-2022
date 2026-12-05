module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v2), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.KalmanDefiniteness

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Continuous-Time Spectral Stability, Hypocoercivity Equivalences, and Shifted Hypocoercivity

Continuous-time Lyapunov and asymptotic stability characterizations, non-semi-dissipative stable
matrix example, imaginary-axis eigenvalue characterization, Kalman/Gramian/PBH hypocoercivity
equivalences and index bounds, and shifted hypocoercivity theory from Section 2 of
`arXiv:2204.13033v2` (`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms. Linear
transformations, Lyapunov matrix inequalities, and matrix inversion are formalized in
`Papers.arxiv_2204_13033.ContinuousTransformations`.

- **Source correspondence**: Section 2 prose, `\label{cor:SHC:equivalence}`.
- **Source discrepancies**: None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology

/-! ### 1. Continuous-Time Spectral Stability Characterizations -/

section SpectralStability
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_mulVec_of_pow_eq_zero (Ac : Matrix n n ℂ) (μ : ℂ) {v : n → ℂ} {m : ℕ}
    (hv : ((Ac - μ • (1 : Matrix n n ℂ)) ^ m) *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp (t • Ac) *ᵥ v = Complex.exp (μ * t) • ∑ j ∈ Finset.range m,
      (((t : ℂ) ^ j / (j.factorial : ℂ)) • (((Ac - μ • (1 : Matrix n n ℂ)) ^ j) *ᵥ v)) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  set N : Matrix n n ℂ := Ac - μ • (1 : Matrix n n ℂ)
  have hsplit : t • Ac = (t : ℂ) • (μ • (1 : Matrix n n ℂ)) + (t : ℂ) • N := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t Ac, ← smul_add]; congr 1; simp [N]
  have hcomm : Commute ((t : ℂ) • (μ • (1 : Matrix n n ℂ))) ((t : ℂ) • N) :=
    (((Commute.one_left N).smul_left μ).smul_left (t : ℂ)).smul_right (t : ℂ)
  have hexp1 : NormedSpace.exp ((t : ℂ) • (μ • (1 : Matrix n n ℂ))) =
      Complex.exp (μ * t) • (1 : Matrix n n ℂ) := by
    rw [smul_smul, mul_comm (t : ℂ) μ, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  have hexpN : NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ j ∈ Finset.range m, (((t : ℂ) ^ j / (j.factorial : ℂ)) • ((N ^ j) *ᵥ v)) := by
    let φ : Matrix n n ℂ →L[ℂ] EuclideanSpace ℂ n := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ v)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; simp [add_mulVec]
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; simp [smul_mulVec] }
    have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N)).mapL φ
    have hfin : HasSum (fun j : ℕ ↦ φ (((j.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ j))
        (∑ j ∈ Finset.range m, φ (((j.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ j)) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hj))
        have hpow0 : (N ^ (m + d)) *ᵥ v = 0 := by
          rw [add_comm m d, pow_add, ← mulVec_mulVec, hv, mulVec_zero]
        apply WithLp.ofLp_injective 2; simp [φ, smul_pow, hpow0]
    have heq := congrArg (WithLp.ofLp (p := 2)) (hsum.unique hfin)
    simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_sum, smul_pow, smul_mulVec] at heq
    rw [heq]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul, mul_comm]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.smul_mul, Matrix.one_mul,
    smul_mulVec, hexpN]

/-- Every eigenvalue of a continuous-time Lyapunov-stable matrix has non-positive real part. -/
theorem re_nonpos_of_isLyapunovStableODE {Ac : Matrix n n ℂ} (hAc : IsLyapunovStableODE Ac)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ Ac) : μ.re ≤ 0 := by
  obtain ⟨C, hC⟩ := isLyapunovStableODE_iff_exists_norm_exp_le.mp hAc
  obtain ⟨v, hv_ne, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hv1 : ((Ac - μ • (1 : Matrix n n ℂ)) ^ 1) *ᵥ v = 0 := by simp [sub_mulVec, smul_mulVec, hAv]
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h0)
  by_contra hpos; push Not at hpos
  have hlim := Filter.Tendsto.atTop_mul_const hx_pos
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hpos))
  obtain ⟨t, htC, ht0⟩ := ((Filter.tendsto_atTop.mp hlim (max C 0 * ‖x‖ + 1)).and
    (Filter.eventually_ge_atTop (0 : ℝ))).exists
  have htraj : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x = Complex.exp (μ * t) • x := by
    apply WithLp.ofLp_injective 2; simpa [x] using exp_smul_mulVec_of_pow_eq_zero Ac μ hv1 t
  have hle := (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac))).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM, htraj, norm_smul, Complex.norm_exp,
    show (μ * (t : ℂ)).re = μ.re * t by simp] at hle
  have hnorm := hle.trans (mul_le_mul_of_nonneg_right (hC t ht0) hx_pos.le)
  dsimp only [Function.comp_apply, id_eq] at htC
  linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hx_pos.le]

private lemma ker_sq_eq_ker_of_isLyapunovStableODE_of_re_eq_zero {Ac : Matrix n n ℂ}
    (hAc : IsLyapunovStableODE Ac) {μ : ℂ} (hre : μ.re = 0) :
    LinearMap.ker (((Ac - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
      LinearMap.ker ((Ac - μ • (1 : Matrix n n ℂ)).mulVecLin) := by
  refine le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [LinearMap.mem_ker, coe_mulVecLin] at hv ⊢
    obtain ⟨C, hC⟩ := isLyapunovStableODE_iff_exists_norm_exp_le.mp hAc
    set w : n → ℂ := (Ac - μ • (1 : Matrix n n ℂ)) *ᵥ v
    by_contra hw_ne
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 v; let y : EuclideanSpace ℂ n := WithLp.toLp 2 w
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (congrArg (WithLp.ofLp (p := 2)) h0)
    have hlim := Filter.tendsto_atTop_add_const_right _ (-‖x‖)
      (Filter.Tendsto.atTop_mul_const hy_pos Filter.tendsto_id)
    obtain ⟨t, htC, ht0⟩ := ((Filter.tendsto_atTop.mp hlim (max C 0 * ‖x‖ + 1)).and
      (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have htraj : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x =
        Complex.exp (μ * t) • (x + (t : ℂ) • y) := WithLp.ofLp_injective 2
      (by simpa [Finset.sum_range_succ, x, y, w] using exp_smul_mulVec_of_pow_eq_zero Ac μ hv t)
    have hexp_norm : ‖Complex.exp (μ * t)‖ = 1 := by
      rw [Complex.norm_exp, show (μ * (t : ℂ)).re = μ.re * t by simp, hre, zero_mul, Real.exp_zero]
    have hle := (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac))).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM, htraj, norm_smul, hexp_norm, one_mul] at hle
    have htri : t * ‖y‖ - ‖x‖ ≤ ‖x + (t : ℂ) • y‖ := by
      simpa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0, sub_neg_eq_add, add_comm] using
        norm_sub_norm_le ((t : ℂ) • y) (-x)
    have hbound := htri.trans (hle.trans (mul_le_mul_of_nonneg_right (hC t ht0) (norm_nonneg x)))
    dsimp only [id_eq] at htC
    linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x)]
  · rw [LinearMap.mem_ker, coe_mulVecLin] at hv ⊢; rw [sq, ← mulVec_mulVec, hv, mulVec_zero]

/-- Purely imaginary eigenvalues of a continuous-time Lyapunov-stable matrix are semisimple. -/
theorem ker_sq_eq_ker_of_isLyapunovStableODE {Ac : Matrix n n ℂ} (hAc : IsLyapunovStableODE Ac) :
    ∀ μ ∈ spectrum ℂ Ac, μ.re = 0 →
      LinearMap.ker (((Ac - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
        LinearMap.ker ((Ac - μ • (1 : Matrix n n ℂ)).mulVecLin) :=
  fun _ _ hre ↦ ker_sq_eq_ker_of_isLyapunovStableODE_of_re_eq_zero hAc hre

/-- Membership in `maxGenEigenspace` of `Ac.mulVecLin` characterized by `(Ac - μ • 1) ^ |n|`. -/
theorem mem_maxGenEigenspace_mulVecLin_iff {Ac : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} :
    v ∈ Module.End.maxGenEigenspace (Ac.mulVecLin : Module.End ℂ (n → ℂ)) μ ↔
      ((Ac - μ • (1 : Matrix n n ℂ)) ^ Fintype.card n) *ᵥ v = 0 := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
    Module.finrank_pi, LinearMap.mem_ker]
  have hpow (k : ℕ) : (((Ac.mulVecLin : Module.End ℂ (n → ℂ)) -
        μ • (1 : Module.End ℂ (n → ℂ))) ^ k) = ((Ac - μ • (1 : Matrix n n ℂ)) ^ k).mulVecLin := by
    induction k with
    | zero => ext x; simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; ext x; simp
  rw [hpow, coe_mulVecLin]

private lemma tendsto_sum_zero {α ι E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) {g : ι → α → E} (hg : ∀ i ∈ s, Filter.Tendsto (g i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_smul_of_mem_maxGenEigenspace_neg {Ac : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ.re < 0) {u : n → ℂ}
    (hu : u ∈ Module.End.maxGenEigenspace (Ac.mulVecLin : Module.End ℂ (n → ℂ)) μ) :
    Filter.Tendsto
      (fun t : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) (WithLp.toLp 2 u))
      Filter.atTop (nhds 0) := by
  have hμ_pos : 0 < -μ.re := neg_pos.mpr hμ
  have hu_pow := mem_maxGenEigenspace_mulVecLin_iff.mp hu
  have hterm (j : ℕ) : Filter.Tendsto (fun t : ℝ ↦
      Complex.exp (μ * t) • (((t : ℂ) ^ j / (j.factorial : ℂ)) •
        WithLp.toLp 2 (((Ac - μ • (1 : Matrix n n ℂ)) ^ j) *ᵥ u))) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Filter.Tendsto (fun t : ℝ ↦ ((-μ.re * t) ^ j * Real.exp (-(-μ.re * t))) *
        (((-μ.re)⁻¹ ^ j * ‖((j.factorial : ℂ))⁻¹‖) *
          ‖WithLp.toLp 2 (((Ac - μ • (1 : Matrix n n ℂ)) ^ j) *ᵥ u)‖)) Filter.atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
        (Filter.tendsto_id.const_mul_atTop hμ_pos)).mul_const _
    refine hreal.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only; rw [norm_smul, norm_smul, Complex.norm_exp,
      show (μ * (t : ℂ)).re = μ.re * t by simp, div_eq_mul_inv, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ht, show -(-μ.re * t) = μ.re * t by ring]
    have hcancel : (-μ.re * t) ^ j * (-μ.re)⁻¹ ^ j = t ^ j := by
      rw [mul_pow, mul_comm ((-μ.re) ^ j), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hμ_pos.ne', one_pow, mul_one]
    linear_combination Real.exp (μ.re * t) * ‖((j.factorial : ℂ))⁻¹‖ *
      ‖WithLp.toLp 2 (((Ac - μ • (1 : Matrix n n ℂ)) ^ j) *ᵥ u)‖ * hcancel
  refine (tendsto_sum_zero (Finset.range (Fintype.card n)) fun j _ ↦ hterm j).congr fun t ↦ ?_
  apply WithLp.ofLp_injective 2
  simp [exp_smul_mulVec_of_pow_eq_zero Ac μ hu_pow t, Finset.smul_sum]

private lemma mem_spectrum_of_mem_maxGenEigenspace_ne_zero {Ac : Matrix n n ℂ} {μ : ℂ}
    {u : n → ℂ} (hu : u ∈ Module.End.maxGenEigenspace (Ac.mulVecLin : Module.End ℂ (n → ℂ)) μ)
    (hu_ne : u ≠ 0) : μ ∈ spectrum ℂ Ac := by
  classical
  have hpow := mem_maxGenEigenspace_mulVecLin_iff.mp hu
  set N : Matrix n n ℂ := Ac - μ • (1 : Matrix n n ℂ)
  have hex : ∃ k : ℕ, (N ^ k) *ᵥ u = 0 := ⟨Fintype.card n, hpow⟩
  let k : ℕ := Nat.find hex
  have hk0 : (N ^ k) *ᵥ u = 0 := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hu_ne (by simpa [h0] using hk0)
  let w : n → ℂ := (N ^ (k - 1)) *ᵥ u
  have hw_ne : w ≠ 0 := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
  have hNw : N *ᵥ w = 0 := by
    rw [show w = (N ^ (k - 1)) *ᵥ u from rfl, mulVec_mulVec, ← pow_succ',
      Nat.sub_add_cancel hk_pos]
    exact hk0
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨w, hw_ne, sub_eq_zero.mp (by rwa [sub_mulVec, smul_mulVec, one_mulVec] at hNw)⟩

/-- Continuous-time asymptotic stability of $x'(t) = A_c x(t)$ is equivalent to negative
hypocoercivity of `Ac`. -/
theorem isAsymptoticallyStableODE_iff_isNegHypocoercive {Ac : Matrix n n ℂ} :
    IsAsymptoticallyStableODE Ac ↔ IsNegHypocoercive Ac := by
  let f : Module.End ℂ (n → ℂ) := Ac.mulVecLin
  refine ⟨fun hAc μ hμ ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨v, hv_ne, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hv1 : ((Ac - μ • (1 : Matrix n n ℂ)) ^ 1) *ᵥ v = 0 := by
      simp [sub_mulVec, smul_mulVec, hAv]
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h0)
    have hlim := tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero _).mp
        (isAsymptoticallyStableODE_iff_tendsto_exp_zero.mp hAc) x)
    refine lt_of_le_of_ne (re_nonpos_of_isLyapunovStableODE hAc.1 hμ) fun hre0 ↦ ?_
    have hconst (t : ℝ) : ‖toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x‖ = ‖x‖ := by
      have htraj : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x =
          Complex.exp (μ * t) • x := WithLp.ofLp_injective 2
        (by simpa [x] using exp_smul_mulVec_of_pow_eq_zero Ac μ hv1 t)
      rw [htraj, norm_smul, Complex.norm_exp, show (μ * (t : ℂ)).re = μ.re * t by simp,
        hre0, zero_mul, Real.exp_zero, one_mul]
    simp_rw [hconst] at hlim; exact hx_pos.ne (tendsto_nhds_unique hlim tendsto_const_nhds)
  · rw [isAsymptoticallyStableODE_iff_tendsto_exp_zero,
      tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero]; intro x₀
    have htop : (x₀.ofLp : n → ℂ) ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    suffices ∀ v ∈ (⨆ μ : ℂ, f.maxGenEigenspace μ),
        Filter.Tendsto (fun t : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac))
          (WithLp.toLp 2 v)) Filter.atTop (nhds 0) by simpa using this x₀.ofLp htop
    intro v hv; induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add u w _ _ ihu ihw =>
      have hadd (t : ℝ) := map_add (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)))
        (WithLp.toLp 2 u) (WithLp.toLp 2 w)
      simp_rw [WithLp.toLp_add, hadd]; simpa using ihu.add ihw
    | mem μ u hu =>
      rcases eq_or_ne u 0 with rfl | hu_ne
      · simp
      · exact tendsto_exp_smul_of_mem_maxGenEigenspace_neg
          (hneg μ (mem_spectrum_of_mem_maxGenEigenspace_ne_zero hu hu_ne)) hu

/-- Kernel stabilization `ker (N ^ 2) = ker N` collapses higher powers `(N ^ k) *ᵥ v = 0` (`k ≥ 1`)
to `N *ᵥ v = 0`. -/
theorem pow_mulVec_eq_zero_of_ker_sq_eq_ker {N : Matrix n n ℂ}
    (hker : LinearMap.ker ((N ^ 2).mulVecLin) = LinearMap.ker N.mulVecLin) :
    ∀ k : ℕ, 1 ≤ k → ∀ v : n → ℂ, (N ^ k) *ᵥ v = 0 → N *ᵥ v = 0 := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro v hv; simpa using hv
  | succ k hk ih =>
    intro v hv
    have h2 : (N ^ 2) *ᵥ ((N ^ (k - 1)) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, ← pow_add, show 2 + (k - 1) = k + 1 by omega]; exact hv
    have hmem : (N ^ (k - 1)) *ᵥ v ∈ LinearMap.ker ((N ^ 2).mulVecLin) := h2
    rw [hker] at hmem; have h1 : N *ᵥ ((N ^ (k - 1)) *ᵥ v) = 0 := hmem
    rw [mulVec_mulVec, ← pow_succ', show k - 1 + 1 = k by omega] at h1; exact ih v h1

/-- Continuous-time Lyapunov stability of $x'(t) = A_c x(t)$ holds if and only if all eigenvalues
of `Ac` have non-positive real part and every purely imaginary eigenvalue is semisimple. -/
theorem isLyapunovStableODE_iff_re_nonpos_and_semisimple {Ac : Matrix n n ℂ} :
    IsLyapunovStableODE Ac ↔
      (∀ μ ∈ spectrum ℂ Ac, μ.re ≤ 0) ∧
        (∀ μ ∈ spectrum ℂ Ac, μ.re = 0 →
          LinearMap.ker (((Ac - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
            LinearMap.ker ((Ac - μ • (1 : Matrix n n ℂ)).mulVecLin)) := by
  let f : Module.End ℂ (n → ℂ) := Ac.mulVecLin
  refine ⟨fun hAc ↦ ⟨fun μ hμ ↦ re_nonpos_of_isLyapunovStableODE hAc hμ,
    ker_sq_eq_ker_of_isLyapunovStableODE hAc⟩, fun ⟨hre, hsemi⟩ ↦ ?_⟩
  rw [isLyapunovStableODE_iff_exists_norm_exp_le]
  have hex := exists_l2_opNorm_le_iff_forall_isBounded
    (fun t : Set.Ici (0 : ℝ) ↦ NormedSpace.exp (t.1 • Ac))
  refine (hex.mpr fun x₀ ↦ ?_).imp fun C hC t ht ↦ hC ⟨t, ht⟩
  have htop : (x₀.ofLp : n → ℂ) ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  suffices ∀ v ∈ (⨆ μ : ℂ, f.maxGenEigenspace μ),
      Bornology.IsBounded (Set.range fun t : Set.Ici (0 : ℝ) ↦
        toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t.1 • Ac)) (WithLp.toLp 2 v)) by
    simpa using this x₀.ofLp htop
  intro v hv; induction hv using Submodule.iSup_induction' with
  | zero => refine isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; simp
  | add u w _ _ ihu ihw =>
    obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp ihu
    obtain ⟨Cw, hCw⟩ := isBounded_iff_forall_norm_le.mp ihw
    refine isBounded_iff_forall_norm_le.mpr ⟨Cu + Cw, ?_⟩
    rintro _ ⟨t, rfl⟩; dsimp only; rw [WithLp.toLp_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hCu _ ⟨t, rfl⟩) (hCw _ ⟨t, rfl⟩))
  | mem μ u hu =>
    rcases eq_or_ne u 0 with rfl | hu_ne
    · refine isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; simp
    · have hμ_spec : μ ∈ spectrum ℂ Ac := mem_spectrum_of_mem_maxGenEigenspace_ne_zero hu hu_ne
      rcases lt_or_eq_of_le (hre μ hμ_spec) with hμ_neg | hμ_zero
      · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_exp_smul_of_mem_maxGenEigenspace_neg hμ_neg hu)) 1 zero_lt_one
        let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
        let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
        obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (f := fun t : ℝ ↦ ‖toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) (WithLp.toLp 2 u)‖)
          (s := Set.Icc (0 : ℝ) (max 0 T)) (fun t _ ↦
            (hasDerivAt_exp_smul_toEuclideanCLM Ac (WithLp.toLp 2 u)
              t).continuousAt.norm.continuousWithinAt)
        refine isBounded_iff_forall_norm_le.mpr ⟨max K 1, ?_⟩
        rintro _ ⟨⟨t, ht⟩, rfl⟩; dsimp only
        by_cases htM : t ≤ max 0 T
        · have hk := hK t ⟨ht, htM⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at hk
          exact hk.trans (le_max_left K 1)
        · have hdist := hT t ((le_max_right 0 T).trans (le_of_not_ge htM))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
          exact hdist.le.trans (le_max_right K 1)
      · have : Nonempty n := ⟨Classical.choose (Function.ne_iff.mp hu_ne)⟩
        have hu1 : ((Ac - μ • (1 : Matrix n n ℂ)) ^ 1) *ᵥ u = 0 := by
          rw [pow_one]; exact pow_mulVec_eq_zero_of_ker_sq_eq_ker (hsemi μ hμ_spec hμ_zero)
            (Fintype.card n) Fintype.card_pos u (mem_maxGenEigenspace_mulVecLin_iff.mp hu)
        refine isBounded_iff_forall_norm_le.mpr ⟨‖WithLp.toLp 2 u‖, ?_⟩
        rintro _ ⟨⟨t, _⟩, rfl⟩; dsimp only
        have htraj : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) (WithLp.toLp 2 u) =
            Complex.exp (μ * t) • WithLp.toLp 2 u := by
          apply WithLp.ofLp_injective 2; simpa using exp_smul_mulVec_of_pow_eq_zero Ac μ hu1 t
        rw [htraj, norm_smul, Complex.norm_exp, show (μ * (t : ℂ)).re = μ.re * t by simp,
          hμ_zero, zero_mul, Real.exp_zero, one_mul]

end SpectralStability

/-! ### 2. Asymptotically Stable Non-Semi-Dissipative Matrix Example -/

section NonCoerciveExample

/-- Concrete `2 × 2` matrix `B = !![3, 3; -3, -1]` whose negation `-B` is asymptotically stable
(and Lyapunov stable) while failing to be semi-dissipative. -/
def nonCoerciveExampleB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 3], ![-3, -1]]
/-- Explicit `2 × 2` matrix unfolding of `nonCoerciveExampleB`. -/
theorem nonCoerciveExampleB_def : nonCoerciveExampleB = Matrix.of ![![3, 3], ![-3, -1]] := rfl

/-- Characteristic-polynomial membership criterion for `spectrum ℂ M` on `2 × 2` matrices. -/
theorem mem_spectrum_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]; simp

/-- Exact spectrum `{-1 + I * √5, -1 - I * √5}` of `-nonCoerciveExampleB`. -/
theorem spectrum_neg_nonCoerciveExampleB :
    spectrum ℂ (-nonCoerciveExampleB) =
      {(-1 : ℂ) + Complex.I * Real.sqrt 5, (-1 : ℂ) - Complex.I * Real.sqrt 5} := by
  ext μ; rw [mem_spectrum_fin_two_iff]
  have hentries : (-nonCoerciveExampleB) 0 0 = -3 ∧ (-nonCoerciveExampleB) 1 1 = 1 ∧
      (-nonCoerciveExampleB) 0 1 = -3 ∧ (-nonCoerciveExampleB) 1 0 = 3 := by
    simp [nonCoerciveExampleB]
  rw [hentries.1, hentries.2.1, hentries.2.2.1, hentries.2.2.2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h5 : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hfac : (μ - -3) * (μ - 1) - -3 * 3 =
      (μ - (-1 + Complex.I * Real.sqrt 5)) * (μ - (-1 - Complex.I * Real.sqrt 5)) := by
    calc (μ - -3) * (μ - 1) - -3 * 3
        = (μ + 1) ^ 2 - (Complex.I * Real.sqrt 5) ^ 2 := by rw [mul_pow, Complex.I_sq, h5]; ring
      _ = (μ - (-1 + Complex.I * Real.sqrt 5)) * (μ - (-1 - Complex.I * Real.sqrt 5)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit eigenvalues `1` and `-3` of the Hermitian part of `-nonCoerciveExampleB`. -/
theorem eigenvalues_selfAdjointPart_neg_nonCoerciveExampleB :
    (isHermitian_selfAdjointPart (-nonCoerciveExampleB)).maxEigenvalue = 1 ∧
      (isHermitian_selfAdjointPart (-nonCoerciveExampleB)).minEigenvalue = -3 := by
  set hH := isHermitian_selfAdjointPart (-nonCoerciveExampleB)
  have hM : (selfAdjointPart ℝ (-nonCoerciveExampleB) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![-3, 1] := by
    ext i j; rw [selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [nonCoerciveExampleB, Complex.real_smul] <;> norm_num
  have htr : RCLike.re (selfAdjointPart ℝ (-nonCoerciveExampleB) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by rw [hM, trace_fin_two]; norm_num
  have hdet : RCLike.re (selfAdjointPart ℝ (-nonCoerciveExampleB) :
      Matrix (Fin 2) (Fin 2) ℂ).det = -3 := by rw [hM, det_fin_two]; norm_num
  have hsq : ((-2 : ℝ) ^ 2 - 4 * (-3)) = 4 ^ 2 := by norm_num
  exact ⟨by rw [hH.maxEigenvalue_fin_two, htr, hdet, hsq, Real.sqrt_sq (by norm_num)]; norm_num,
    by rw [hH.minEigenvalue_fin_two, htr, hdet, hsq, Real.sqrt_sq (by norm_num)]; norm_num⟩

/-- `-nonCoerciveExampleB` is asymptotically stable, Lyapunov stable, and not semi-dissipative. -/
theorem isAsymptoticallyStableODE_and_not_isSemiDissipative_neg_nonCoerciveExampleB :
    IsAsymptoticallyStableODE (-nonCoerciveExampleB) ∧
      IsLyapunovStableODE (-nonCoerciveExampleB) ∧ ¬ IsSemiDissipative (-nonCoerciveExampleB) := by
  have hasym : IsAsymptoticallyStableODE (-nonCoerciveExampleB) := by
    rw [isAsymptoticallyStableODE_iff_isNegHypocoercive, isNegHypocoercive_iff,
      spectrum_neg_nonCoerciveExampleB]; rintro μ (rfl | rfl) <;> simp
  refine ⟨hasym, hasym.1, ?_⟩
  rw [isSemiDissipative_iff_logarithmicNorm_nonpos,
    logarithmicNorm_eq_maxEigenvalue_selfAdjointPart,
    eigenvalues_selfAdjointPart_neg_nonCoerciveExampleB.1]; norm_num

end NonCoerciveExample

/-! ### 3. Purely Imaginary Eigenvalues, Hypocoercivity Equivalences & Index Bounds -/

section HypocoercivityEquivalences
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma re_nonneg_of_isAccretive_of_mem_spectrum {B : Matrix n n ℂ} (hB : B.IsAccretive)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : 0 ≤ μ.re := by
  obtain ⟨v, hv_ne, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact isAccretive_iff_forall_mem_numericalRange.mp hB μ
    (mem_numericalRange_of_mulVec_eq_smul hBv hv_ne)

private lemma star_dotProduct_mulVec_eq_inner (M : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ M *ᵥ v = ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

omit [DecidableEq n] in
/-- Identity `star v ⬝ᵥ v = (‖WithLp.toLp 2 v‖ : ℂ) ^ 2` for Euclidean norm squared. -/
theorem star_dotProduct_self_eq_norm_sq (v : n → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ : ℝ) : ℂ) ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h

/-- For an accretive matrix `B`, `B` has an eigenvalue on the imaginary axis if and only if some
eigenvector of its skew-Hermitian part lies in the kernel of its Hermitian part. -/
theorem prop_border {B : Matrix n n ℂ} (hB : B.IsAccretive) :
    (∃ μ ∈ spectrum ℂ B, μ.re = 0) ↔ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧
      (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = lam • v ∧
      (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
  have hpsd := isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have hadd := StarModule.selfAdjointPart_add_skewAdjointPart ℝ B
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, hre⟩
    obtain ⟨v, hv_ne, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hBHv : (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
      rw [← hpsd.dotProduct_mulVec_zero_iff]
      have hre_dot : Complex.re (star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v) = 0 := by
        rw [star_dotProduct_mulVec_eq_inner, re_inner_selfAdjointPart,
          ← star_dotProduct_mulVec_eq_inner, hBv, dotProduct_smul, smul_eq_mul,
          star_dotProduct_self_eq_norm_sq, ← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul,
          hre, mul_zero]
      have hconj : star (star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v) =
          star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v := by
        conv_lhs => rw [star_dotProduct, star_star, star_mulVec, conjTranspose_selfAdjointPart,
          ← dotProduct_mulVec]
      exact Complex.ext hre_dot (Complex.conj_eq_iff_im.mp hconj)
    refine ⟨μ, v, hv_ne, ?_, hBHv⟩
    have hsplit : B *ᵥ v = (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v +
        (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v := by conv_lhs => rw [← hadd, add_mulVec]
    rwa [hsplit, hBHv, zero_add] at hBv
  · rintro ⟨lam, v, hv_ne, hBSv, hBHv⟩
    have hBv : B *ᵥ v = lam • v := by
      conv_lhs => rw [← hadd]
      rw [add_mulVec, hBHv, hBSv, zero_add]
    refine ⟨lam, mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩, ?_⟩
    have hx_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := sq_pos_of_pos
      (norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h0))
    have h1 : Complex.re (star v ⬝ᵥ B *ᵥ v) = 0 := by
      rw [star_dotProduct_mulVec_eq_inner, ← re_inner_selfAdjointPart,
        ← star_dotProduct_mulVec_eq_inner, hBHv, dotProduct_zero, Complex.zero_re]
    rw [hBv, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq,
      ← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hx_pos.ne'

/-- An accretive matrix `B` is hypocoercive if and only if no eigenvector of its skew-Hermitian
part lies in the kernel of its Hermitian part. -/
theorem isHypocoercive_iff_no_eigenvector_in_ker_of_isAccretive {B : Matrix n n ℂ}
    (hB : B.IsAccretive) :
    IsHypocoercive B ↔ ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧
      (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = lam • v ∧
      (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
  rw [← prop_border hB, isHypocoercive_iff]
  exact ⟨fun h ⟨μ, hμ, hre⟩ ↦ (h μ hμ).ne' hre, fun h μ hμ ↦
    lt_of_le_of_ne (re_nonneg_of_isAccretive_of_mem_spectrum hB hμ) fun hre ↦ h ⟨μ, hμ, hre.symm⟩⟩

omit [DecidableEq n] in
private lemma no_eigenvector_skewAdjointPart_conjTranspose_iff (B : Matrix n n ℂ) :
    (¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ (skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ *ᵥ v = lam • v ∧
        (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0) ↔
      (¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = lam • v ∧
        (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0) := by
  rw [conjTranspose_skewAdjointPart]
  refine ⟨fun h ⟨lam, v, hv, hS, hH⟩ ↦ h ⟨-lam, v, hv, by rw [neg_mulVec, hS, neg_smul], hH⟩,
    fun h ⟨lam, v, hv, hS, hH⟩ ↦ h ⟨-lam, v, hv, ?_, hH⟩⟩
  rw [neg_mulVec] at hS; rw [neg_eq_iff_eq_neg.mp hS, ← neg_smul]

/-- Six-way Kalman, Gramian, and Popov-Belevitch-Hautus equivalence for hypocoercivity of an
accretive matrix `B`, together with coincidence of the minimal Kalman rank horizon and
`hypocoercivityIndex B`. -/
theorem lem_hc_equivalence {B : Matrix n n ℂ} (hB : B.IsAccretive) :
    List.TFAE
      [IsHypocoercive B,
       ∃ m : ℕ, (kalmanBlockMatrix (skewAdjointPart ℝ B : Matrix n n ℂ)
         (selfAdjointPart ℝ B : Matrix n n ℂ) m).rank = Fintype.card n,
       ∃ m : ℕ, (hypocoercivityGram B m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧
         (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = lam • v ∧
         (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0,
       ∀ lam : ℂ, (pbhBlockMatrix (skewAdjointPart ℝ B : Matrix n n ℂ)
         (selfAdjointPart ℝ B : Matrix n n ℂ) lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ (skewAdjointPart ℝ B : Matrix n n ℂ),
         (pbhBlockMatrix (skewAdjointPart ℝ B : Matrix n n ℂ)
           (selfAdjointPart ℝ B : Matrix n n ℂ) lam).rank = Fintype.card n] ∧
      sInf {m : ℕ | (kalmanBlockMatrix (skewAdjointPart ℝ B : Matrix n n ℂ)
        (selfAdjointPart ℝ B : Matrix n n ℂ) m).rank = Fintype.card n} = hypocoercivityIndex B := by
  classical
  have hD := isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have htfae := kalman_gramian_pbh_tfae (C := (skewAdjointPart ℝ B : Matrix n n ℂ)) hD
  refine ⟨?_, ?_⟩
  · tfae_have 1 ↔ 4 := isHypocoercive_iff_no_eigenvector_in_ker_of_isAccretive hB
    tfae_have 2 ↔ 3 := by simp_rw [hypocoercivityGram_eq_kalmanGramianSum]; exact htfae.out 1 2
    tfae_have 3 ↔ 4 := by
      simp_rw [hypocoercivityGram_eq_kalmanGramianSum,
        ← no_eigenvector_skewAdjointPart_conjTranspose_iff B]; exact htfae.out 2 3
    tfae_have 3 ↔ 5 := by simp_rw [hypocoercivityGram_eq_kalmanGramianSum]; exact htfae.out 2 4
    tfae_have 5 ↔ 6 := htfae.out 4 5
    tfae_finish
  · rw [(lem_definiteness (C := (skewAdjointPart ℝ B : Matrix n n ℂ)) hD).2,
      hypocoercivityIndex_def]; rfl

/-- Full-matrix Kalman, Gramian, and PBH equivalences for an accretive matrix `B`: horizon-by-
horizon equivalence of `(kalmanBlockMatrix B B_H m).rank = Fintype.card n`,
`(kalmanGramianSum B B_H m).PosDef`, and `(kalmanGramianSum Bᴴ B_H m).PosDef` with
`(hypocoercivityGram B m).PosDef`, seven-way `List.TFAE` with full-matrix eigenvector/PBH tests,
and equality of all minimal horizons with `hypocoercivityIndex B`. -/
theorem rem_fullB_equivalence {B : Matrix n n ℂ} (hB : B.IsAccretive) :
    (∀ m : ℕ,
      ((kalmanBlockMatrix B (selfAdjointPart ℝ B : Matrix n n ℂ) m).rank = Fintype.card n ↔
        (hypocoercivityGram B m).PosDef) ∧
      ((kalmanGramianSum B (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef ↔
        (hypocoercivityGram B m).PosDef) ∧
      ((kalmanGramianSum Bᴴ (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef ↔
        (hypocoercivityGram B m).PosDef)) ∧
    List.TFAE
      [IsHypocoercive B,
       ∃ m : ℕ, (kalmanBlockMatrix B (selfAdjointPart ℝ B : Matrix n n ℂ) m).rank = Fintype.card n,
       ∃ m : ℕ, (kalmanGramianSum B (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef,
       ∃ m : ℕ, (kalmanGramianSum Bᴴ (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ B *ᵥ v = lam • v ∧
         (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0,
       ∀ lam : ℂ, (pbhBlockMatrix B (selfAdjointPart ℝ B : Matrix n n ℂ) lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ B,
         (pbhBlockMatrix B (selfAdjointPart ℝ B : Matrix n n ℂ) lam).rank = Fintype.card n] ∧
    sInf {m : ℕ | (kalmanBlockMatrix B (selfAdjointPart ℝ B : Matrix n n ℂ) m).rank =
        Fintype.card n} = hypocoercivityIndex B ∧
    sInf {m : ℕ | (kalmanGramianSum B (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef} =
        hypocoercivityIndex B ∧
    sInf {m : ℕ | (kalmanGramianSum Bᴴ (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef} =
        hypocoercivityIndex B := by
  classical
  have hD := isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have hBconj : Bᴴ = (selfAdjointPart ℝ B : Matrix n n ℂ) -
      (skewAdjointPart ℝ B : Matrix n n ℂ) := by
    conv_lhs => rw [← StarModule.selfAdjointPart_add_skewAdjointPart ℝ B]
    rw [conjTranspose_add, conjTranspose_selfAdjointPart, conjTranspose_skewAdjointPart,
      sub_eq_add_neg]
  have hfilt_conj (m : ℕ) (v : n → ℂ) :
      (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ (((Bᴴ) ^ j) *ᵥ v) = 0) ↔
        (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
          ((((skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ) ^ j) *ᵥ v) = 0) :=
    ⟨forall_le_mulVec_pow_imp_of_mulVec_eq fun w hw ↦ by
        rw [conjTranspose_skewAdjointPart, neg_mulVec, hBconj, sub_mulVec, hw, zero_sub],
     forall_le_mulVec_pow_imp_of_mulVec_eq fun w hw ↦ by
        rw [hBconj, sub_mulVec, hw, zero_sub, conjTranspose_skewAdjointPart, neg_mulVec]⟩
  have hB2' (m : ℕ) : (kalmanGramianSum B (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef ↔
      (hypocoercivityGram B m).PosDef := by
    rw [posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD,
      hypocoercivityGram_eq_kalmanGramianSum,
      posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD]; simp_rw [hfilt_conj]
  have hB1' (m : ℕ) :=
    (rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum hD m).trans (hB2' m)
  have hB2'' (m : ℕ) : (kalmanGramianSum Bᴴ (selfAdjointPart ℝ B : Matrix n n ℂ) m).PosDef ↔
      (hypocoercivityGram B m).PosDef := by
    rw [posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD, conjTranspose_conjTranspose,
      posDef_hypocoercivityGram_iff_forall_pow hB]
  have htfaeB := kalman_gramian_pbh_tfae (C := B) hD
  have htfaeBconj := kalman_gramian_pbh_tfae (C := Bᴴ) hD
  refine ⟨fun m ↦ ⟨hB1' m, hB2' m, hB2'' m⟩, ?_, ?_, ?_, ?_⟩
  · tfae_have 1 ↔ 3 := by simp_rw [hB2']; exact (lem_hc_equivalence hB).1.out 1 3
    tfae_have 2 ↔ 3 := htfaeB.out 1 2
    tfae_have 3 ↔ 4 := by simp_rw [hB2', hB2'']
    tfae_have 4 ↔ 5 := by have h := htfaeBconj.out 2 3; rwa [conjTranspose_conjTranspose] at h
    tfae_have 3 ↔ 6 := htfaeB.out 2 4
    tfae_have 6 ↔ 7 := htfaeB.out 4 5
    tfae_finish
  · rw [hypocoercivityIndex_def]; exact congrArg sInf (Set.ext hB1')
  · rw [hypocoercivityIndex_def]; exact congrArg sInf (Set.ext hB2')
  · rw [hypocoercivityIndex_def]; exact congrArg sInf (Set.ext hB2'')

/-- For an accretive matrix `B`, `hypocoercivityIndex B` is bounded above by the nullity of its
Hermitian part `dim ker B_H`, and on a nonempty index type when `B` is hypocoercive one has
`dim ker B_H ≤ |n| - 1`. -/
theorem hypocoercivityIndex_le_finrank_ker {B : Matrix n n ℂ} (hB : B.IsAccretive) :
    hypocoercivityIndex B ≤
        Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) ∧
      (Nonempty n → IsHypocoercive B →
        Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) ≤
          Fintype.card n - 1) := by
  set BH : Matrix n n ℂ := (selfAdjointPart ℝ B : Matrix n n ℂ)
  let K : ℕ → Submodule ℂ (n → ℂ) := fun j ↦
    ⨅ (k : ℕ) (_ : k ≤ j), LinearMap.ker ((BH * B ^ k).mulVecLin)
  have hK_mem (j : ℕ) (v : n → ℂ) : v ∈ K j ↔ ∀ k ≤ j, BH *ᵥ ((B ^ k) *ᵥ v) = 0 := by
    simp [K, Submodule.mem_iInf, LinearMap.mem_ker, mulVec_mulVec]
  have hK_anti : Antitone K := fun i j hij v hv ↦
    (hK_mem i v).mpr fun k hk ↦ (hK_mem j v).mp hv k (hk.trans hij)
  have hK0 : K 0 = LinearMap.ker BH.mulVecLin := by ext v; simp [hK_mem]
  have hposDef_iff (m : ℕ) : (hypocoercivityGram B m).PosDef ↔ K m = ⊥ := by
    rw [posDef_hypocoercivityGram_iff_forall_pow hB, Submodule.eq_bot_iff]
    exact forall_congr' fun v ↦ imp_congr_left (hK_mem m v).symm
  have hK_stab {j : ℕ} (hstab : K (j + 1) = K j) : ∀ d : ℕ, K (j + d) = K j := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      refine le_antisymm (hK_anti (Nat.le_add_right j (d + 1))) fun v hv ↦ (hK_mem _ v).mpr ?_
      intro k hk; rcases eq_or_ne k 0 with rfl | hk0
      · simpa using (hK_mem j v).mp hv 0 (Nat.zero_le j)
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hBv_j : B *ᵥ v ∈ K j := (hK_mem j _).mpr fun r hr ↦ by
          have h := (hK_mem (j + 1) v).mp (hstab ▸ hv) (r + 1) (Nat.succ_le_succ hr)
          rwa [pow_succ, ← mulVec_mulVec] at h
        have h := (hK_mem (j + d) (B *ᵥ v)).mp (ih ▸ hBv_j) k' (by omega)
        rwa [mulVec_mulVec v (B ^ k') B, ← pow_succ] at h
  refine ⟨?_, fun hne hHC ↦ ?_⟩
  · by_cases hex : ∃ m : ℕ, (hypocoercivityGram B m).PosDef
    · set m := hypocoercivityIndex B
      obtain ⟨hm_pos, hm_min⟩ := (hypocoercivityIndex_eq_iff hex).mp rfl
      have hm_bot : K m = ⊥ := (hposDef_iff m).mp hm_pos
      have hstrict : ∀ j < m, K (j + 1) < K j := fun j hj ↦
        lt_of_le_of_ne (hK_anti (Nat.le_succ j)) fun heq ↦ hm_min j hj ((hposDef_iff j).mpr (by
          have := hK_stab heq (m - j)
          rw [show j + (m - j) = m by omega, hm_bot] at this; exact this.symm))
      have hchain : ∀ r ≤ m, r + Module.finrank ℂ (K r) ≤ Module.finrank ℂ (K 0) := fun r hr ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict r (Nat.lt_of_succ_le hr))
          have ih' := ih (Nat.le_of_succ_le hr); omega
      have hfin := hchain m le_rfl; rwa [hm_bot, finrank_bot, add_zero, hK0] at hfin
    · simp [hypocoercivityIndex_def, Set.eq_empty_of_forall_notMem
        (s := {m : ℕ | (hypocoercivityGram B m).PosDef}) fun m hm ↦ hex ⟨m, hm⟩]
  · have hne_top : LinearMap.ker BH.mulVecLin ≠ ⊤ := fun htop ↦ by
      have hBH0 : BH = 0 := by
        ext i j; simpa [mulVec_single] using congrFun
          (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top) : BH *ᵥ Pi.single j 1 = 0) i
      have : Nonempty n := hne; have : Nontrivial (n → ℂ) := Function.nontrivial
      obtain ⟨lam, hlam⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
        (skewAdjointPart ℝ B : Matrix n n ℂ)
      obtain ⟨v, hv_ne, hBSv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
      exact (isHypocoercive_iff_no_eigenvector_in_ker_of_isAccretive hB).mp hHC
        ⟨lam, v, hv_ne, hBSv, by simp [BH, hBH0] at *⟩
    have hlt := Submodule.finrank_lt hne_top; rw [Module.finrank_pi] at hlt; omega

/-- An accretive hypocoercive matrix `B` is strictly accretive (coercive) if and only if
`hypocoercivityIndex B = 0`. -/
theorem isStrictlyAccretive_iff_hypocoercivityIndex_eq_zero {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    B.IsStrictlyAccretive ↔ hypocoercivityIndex B = 0 := by
  have hex := ((lem_hc_equivalence hB).1.out 1 3).mp hHC
  rw [isStrictlyAccretive_iff_posDef_selfAdjointPart, hypocoercivityIndex_eq_iff hex,
    hypocoercivityGram_zero]
  exact ⟨fun h ↦ ⟨h, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩, fun h ↦ h.1⟩

end HypocoercivityEquivalences

/-! ### 4. Shifted Hypocoercivity Index for General Matrices -/

section ShiftedHypocoercivityTheory
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- For every matrix `B` on a nonempty index type, `shiftedMatrix B` is accretive, has positive
shifted hypocoercivity index whenever `shiftedMatrix B` is hypocoercive, and is hypocoercive if and
only if no eigenvector of `selfAdjointPart ℝ B` for its minimal eigenvalue is also an eigenvector
of `skewAdjointPart ℝ B`. -/
theorem lem_mB_decomp (B : Matrix n n ℂ) :
    (shiftedMatrix B).IsAccretive ∧
      (IsHypocoercive (shiftedMatrix B) → 0 < shiftedHypocoercivityIndex B) ∧
      (IsHypocoercive (shiftedMatrix B) ↔
        ¬ ∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧
          (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v =
            ((isHermitian_selfAdjointPart B).minEigenvalue : ℂ) • v ∧
          (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = μ • v) := by
  have hacc := isAccretive_shiftedMatrix B
  refine ⟨hacc, fun hHC ↦ ?_, ?_⟩
  · rw [shiftedHypocoercivityIndex_def]; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hpd := isStrictlyAccretive_iff_posDef_selfAdjointPart.mp
      ((isStrictlyAccretive_iff_hypocoercivityIndex_eq_zero hacc hHC).mpr h0)
    set hH := isHermitian_selfAdjointPart B
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    set u := hH.eigenvectorBasis i
    have hu_ne : u.ofLp ≠ 0 := fun h ↦ by
      have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      exact zero_ne_one (by rwa [show u = 0 from WithLp.ofLp_injective 2 h, norm_zero] at hu_norm)
    have hker : (selfAdjointPart ℝ (shiftedMatrix B) : Matrix n n ℂ) *ᵥ u.ofLp = 0 := by
      rw [selfAdjointPart_shiftedMatrix, sub_mulVec, smul_mulVec, one_mulVec, ← hi]
      have hsmul : hH.eigenvalues i • u.ofLp = (hH.eigenvalues i : ℂ) • u.ofLp := by
        ext k; simp [Complex.real_smul]
      rw [← hsmul, hH.mulVec_eigenvectorBasis i, sub_self]
    have hpos := (posDef_iff_dotProduct_mulVec.mp hpd).2 hu_ne
    rw [hker, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [isHypocoercive_iff_no_eigenvector_in_ker_of_isAccretive hacc]
    refine not_congr ⟨fun ⟨μ, v, hv_ne, hS, hH⟩ ↦ ?_, fun ⟨μ, v, hv_ne, hH, hS⟩ ↦ ?_⟩
    · rw [skewAdjointPart_shiftedMatrix] at hS
      rw [selfAdjointPart_shiftedMatrix, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hH
      exact ⟨μ, v, hv_ne, hH, hS⟩
    · exact ⟨μ, v, hv_ne, by rwa [skewAdjointPart_shiftedMatrix],
        by rw [selfAdjointPart_shiftedMatrix, sub_mulVec, smul_mulVec, one_mulVec, hH, sub_self]⟩

/-- Concrete `2 × 2` matrix `B = !![9, -3; 3, -1]` that is not hypocoercive (`0 ∈ spectrum ℂ B`)
yet has hypocoercive shifted matrix with `shiftedHypocoercivityIndex = 1`. -/
def unstableShiftedExampleB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![9, -3], ![3, -1]]
/-- Explicit `2 × 2` matrix unfolding of `unstableShiftedExampleB`. -/
theorem unstableShiftedExampleB_def :
    unstableShiftedExampleB = Matrix.of ![![9, -3], ![3, -1]] := rfl

/-- Spectral and shifted hypocoercivity properties of `unstableShiftedExampleB`:
`0 ∈ spectrum ℂ B`, `¬ IsHypocoercive B`, `minEigenvalue (B_H) = -1`,
`IsHypocoercive (shiftedMatrix B)`, and `shiftedHypocoercivityIndex B = 1`. -/
theorem ex_mSHC_unstable_properties :
    (0 : ℂ) ∈ spectrum ℂ unstableShiftedExampleB ∧ ¬ IsHypocoercive unstableShiftedExampleB ∧
      (isHermitian_selfAdjointPart unstableShiftedExampleB).minEigenvalue = -1 ∧
      IsHypocoercive (shiftedMatrix unstableShiftedExampleB) ∧
      shiftedHypocoercivityIndex unstableShiftedExampleB = 1 := by
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ unstableShiftedExampleB := by
    rw [mem_spectrum_fin_two_iff]; simp [unstableShiftedExampleB]; norm_num
  have hnot_hc : ¬ IsHypocoercive unstableShiftedExampleB := fun h ↦ by simpa using h 0 h0_spec
  have hBH : (selfAdjointPart ℝ unstableShiftedExampleB : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![9, -1] := by
    ext i j; rw [selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [unstableShiftedExampleB, Complex.real_smul] <;> norm_num
  have hmin : (isHermitian_selfAdjointPart unstableShiftedExampleB).minEigenvalue = -1 := by
    set hH := isHermitian_selfAdjointPart unstableShiftedExampleB
    have htr : RCLike.re (selfAdjointPart ℝ unstableShiftedExampleB :
        Matrix (Fin 2) (Fin 2) ℂ).trace = 8 := by rw [hBH, trace_fin_two]; norm_num
    have hdet : RCLike.re (selfAdjointPart ℝ unstableShiftedExampleB :
        Matrix (Fin 2) (Fin 2) ℂ).det = -9 := by rw [hBH, det_fin_two]; norm_num
    rw [hH.minEigenvalue_fin_two, htr, hdet, show ((8 : ℝ) ^ 2 - 4 * (-9)) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hshift : shiftedMatrix unstableShiftedExampleB = Matrix.of ![![10, -3], ![3, 0]] := by
    ext i j; rw [shiftedMatrix_def, hmin]
    fin_cases i <;> fin_cases j <;> simp [unstableShiftedExampleB]; norm_num
  have hhc_shift : IsHypocoercive (shiftedMatrix unstableShiftedExampleB) := fun μ hμ ↦ by
    rw [hshift, mem_spectrum_fin_two_iff] at hμ
    have hpoly : (μ - 10) * (μ - 0) - (-3) * 3 = 0 := by simpa using hμ
    have hfac : (μ - 1) * (μ - 9) = 0 := by linear_combination hpoly
    rcases (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp with rfl | rfl <;> norm_num
  have hshc_idx : shiftedHypocoercivityIndex unstableShiftedExampleB = 1 := by
    have hpos := (lem_mB_decomp unstableShiftedExampleB).2.1 hhc_shift
    have hcard := hypocoercivityIndex_le_finrank_ker
      (isAccretive_shiftedMatrix unstableShiftedExampleB)
    have hle := hcard.1.trans (by simpa using hcard.2 inferInstance hhc_shift)
    rw [shiftedHypocoercivityIndex_def] at hpos ⊢; omega
  exact ⟨h0_spec, hnot_hc, hmin, hhc_shift, hshc_idx⟩

/-- Five-way shifted Kalman, Gramian, and PBH equivalence for a Hermitian matrix `R` and
skew-Hermitian matrix `J` on a nonempty index type, together with coincidence of the minimal
horizons in the shifted Kalman rank and Gramian definiteness conditions. -/
theorem cor_shc_equivalence {R J : Matrix n n ℂ} (hR : R.IsHermitian) (hJ : Jᴴ = -J) :
    let lamMin : ℝ := hR.minEigenvalue
    let tR : Matrix n n ℂ := R - (lamMin : ℂ) • (1 : Matrix n n ℂ)
    List.TFAE
      [∃ m : ℕ, (kalmanBlockMatrix J R m - (lamMin : ℂ) • kalmanBlockMatrix J 1 m).rank =
         Fintype.card n,
       ∃ m : ℕ, (kalmanGramianSum J R m - (lamMin : ℂ) • kalmanGramianSum J 1 m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ J *ᵥ v = lam • v ∧ R *ᵥ v = (lamMin : ℂ) • v,
       ∀ lam : ℂ, (pbhBlockMatrix J tR lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ J, (pbhBlockMatrix J tR lam).rank = Fintype.card n] ∧
      sInf {m : ℕ | (kalmanBlockMatrix J R m - (lamMin : ℂ) • kalmanBlockMatrix J 1 m).rank =
        Fintype.card n} =
      sInf {m : ℕ | (kalmanGramianSum J R m - (lamMin : ℂ) • kalmanGramianSum J 1 m).PosDef} := by
  classical
  dsimp only; set lamMin : ℝ := hR.minEigenvalue
  set tR : Matrix n n ℂ := R - (lamMin : ℂ) • (1 : Matrix n n ℂ)
  have htR_sa : (selfAdjointPart ℝ R : Matrix n n ℂ) = R :=
    (isSelfAdjoint_iff.mpr hR).coe_selfAdjointPart_apply ℝ
  have hmin_eq := (isHermitian_selfAdjointPart R).minEigenvalue_congr htR_sa hR
  have htR_psd : tR.PosSemidef := by
    rw [show tR = (selfAdjointPart ℝ (shiftedMatrix R) : Matrix n n ℂ) by
      rw [selfAdjointPart_shiftedMatrix, hmin_eq, htR_sa]]
    exact isAccretive_iff_posSemidef_selfAdjointPart.mp (isAccretive_shiftedMatrix R)
  have hkalman_eq (m : ℕ) : kalmanBlockMatrix J R m - (lamMin : ℂ) • kalmanBlockMatrix J 1 m =
      kalmanBlockMatrix J tR m := by
    ext i jq; simp [Matrix.sub_apply, Matrix.smul_apply, kalmanBlockMatrix_apply, tR, mul_sub]
  have hgram_eq (m : ℕ) : kalmanGramianSum J R m - (lamMin : ℂ) • kalmanGramianSum J 1 m =
      kalmanGramianSum J tR m := by
    rw [kalmanGramianSum_def, kalmanGramianSum_def, kalmanGramianSum_def, Finset.smul_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have heig_iff : (¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ Jᴴ *ᵥ v = lam • v ∧ tR *ᵥ v = 0) ↔
      (¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ J *ᵥ v = lam • v ∧ R *ᵥ v = (lamMin : ℂ) • v) := by
    rw [hJ]; refine not_congr ⟨fun ⟨lam, v, hv, hJv, htRv⟩ ↦ ?_, fun ⟨lam, v, hv, hJv, hRv⟩ ↦ ?_⟩
    · rw [neg_mulVec] at hJv; rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at htRv
      exact ⟨-lam, v, hv, by rw [neg_eq_iff_eq_neg.mp hJv, ← neg_smul], htRv⟩
    · exact ⟨-lam, v, hv, by rw [neg_mulVec, hJv, neg_smul],
        by rw [sub_mulVec, smul_mulVec, one_mulVec, hRv, sub_self]⟩
  simp_rw [hkalman_eq, hgram_eq]; have htfae := kalman_gramian_pbh_tfae (C := J) htR_psd
  refine ⟨?_, (lem_definiteness (C := J) htR_psd).2⟩
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := (htfae.out 2 3).trans heig_iff
  tfae_have 2 ↔ 4 := htfae.out 2 4
  tfae_have 4 ↔ 5 := htfae.out 4 5
  tfae_finish

end ShiftedHypocoercivityTheory

end Papers.arxiv_2204_13033

end
