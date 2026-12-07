module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Papers.arxiv_2205_14142.OptimalClassical
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Approximately Optimal Measurements

This module formalizes Section 4 and Appendix C of *Only Classical Parameterised States have
Optimal Measurements under Least Squares Loss* (`arXiv:2205.14142`): approximately classical
parameterised states admit approximately optimal measurements under additive, multiplicative, and
local optimality criteria.

## Main results

* `exists_additivelyOptimal_of_traceNorm_le` (Lemma 4.1): if `‖ρ(θ) - σ(θ)‖₁ ≤ ε` for a
  classical state `σ` and loss diameter `d`, then there exists a `2 d ε`-additively optimal
  measurement.
* `maxRelativeEntropy_eq_log_sSup_effectRatio` and `maxRelativeEntropy_eq_top_iff`
  (Lemma C.1 / `lem:meaus_max_true`): operational characterization
  `D_max(ρ ‖ σ) = log sup_{0 ≤ M ≤ 1} Tr(M ρ) / Tr(M σ)` for density matrices `ρ, σ`, including
  divergence to `⊤` when `¬ SupportLE ρ σ`.
* `exists_multiplicativelyOptimal_of_maxRelativeEntropy` (Lemma 4.2): if
  `exp(D_max(ρ(θ) ‖ σ(θ)) + D_max(σ(θ) ‖ ρ(θ))) ≤ 1 + η` for a classical state `σ`, then there
  exists an `η`-multiplicatively optimal measurement.
* `exists_locallyOptimal_of_classical_on_subset` (Lemma 4.3): if `ρ` is classical on a measurable
  finite-measure subset `Γ ⊆ Θ`, then there exists a `(|Θ| - |Γ|)`-locally optimal measurement.
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Lemma 4.1: Additive approximate optimality from trace-norm closeness -/

private theorem abs_quantumRisk_sub_le_of_traceNorm {E A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ σ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {d ε : ℝ}
    (hL_nn : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, 0 ≤ L θ₁ θ₂)
    (hd_ge : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, L θ₁ θ₂ ≤ d)
    (hd_nn : 0 ≤ d)
    (G : POVM A ι) (est : A → E) (hest : ∀ a, est a ∈ Θ)
    {θ : E} (hθ : θ ∈ Θ) (hclose : (ρ θ - σ θ).traceNorm ≤ ε) :
    |quantumRisk ρ L G est θ - quantumRisk σ L G est θ| ≤ d * ε := by
  have hsub : quantumRisk ρ L G est θ - quantumRisk σ L G est θ =
      ∑ a, (G.densityProb (ρ θ) a - G.densityProb (σ θ) a) * L (est a) θ := by
    simp only [quantumRisk_eq_sum, ← Finset.sum_sub_distrib, ← sub_mul]
  have htv : ∑ a, |G.densityProb (ρ θ) a - G.densityProb (σ θ) a| ≤ (ρ θ - σ θ).traceNorm := by
    have hhalf := G.half_sum_abs_densityProb_sub_le_traceDistance (ρ θ) (σ θ)
    have htd : traceDistance (ρ θ) (σ θ) = (1 / 2 : ℝ) * (ρ θ - σ θ).traceNorm := by
      simp only [traceDistance]; ring
    linarith
  calc
    |quantumRisk ρ L G est θ - quantumRisk σ L G est θ|
        = |∑ a, (G.densityProb (ρ θ) a - G.densityProb (σ θ) a) * L (est a) θ| := by rw [hsub]
    _ ≤ ∑ a, |(G.densityProb (ρ θ) a - G.densityProb (σ θ) a) * L (est a) θ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |G.densityProb (ρ θ) a - G.densityProb (σ θ) a| * L (est a) θ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hL_nn (est a) (hest a) θ hθ)]
    _ ≤ ∑ a, |G.densityProb (ρ θ) a - G.densityProb (σ θ) a| * d := by
          refine Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hd_ge (est a) (hest a) θ hθ) (abs_nonneg _)
    _ = (∑ a, |G.densityProb (ρ θ) a - G.densityProb (σ θ) a|) * d :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ (ρ θ - σ θ).traceNorm * d := mul_le_mul_of_nonneg_right htv hd_nn
    _ ≤ ε * d := mul_le_mul_of_nonneg_right hclose hd_nn
    _ = d * ε := mul_comm ε d

/-- **Lemma 4.1 (Section 4 / Appendix C)**: if `σ` is a classical state on `Θ`, `L` is nonnegative
and convex in its first argument with finite diameter `d = lossDiameter Θ L`, and
`‖ρ(θ) - σ(θ)‖₁ ≤ ε` for all `θ ∈ Θ`, then there exists a `2 d ε`-additively optimal
measurement for `ρ`. -/
theorem exists_additivelyOptimal_of_traceNorm_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {ρ σ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {ε : ℝ}
    (hL_conv : ∀ θ ∈ Θ, ConvexOn ℝ Θ (fun x => L x θ))
    (hL_nn : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, 0 ≤ L θ₁ θ₂)
    (hL_bdd : BddAbove {r : ℝ | ∃ θ ∈ Θ, ∃ φ ∈ Θ, r = L θ φ})
    (hσ_clas : IsClassicalState σ Θ)
    (hclose : ∀ θ ∈ Θ, (ρ θ - σ θ).traceNorm ≤ ε) :
    ∃ M : POVM ι ι, IsAdditivelyOptimal ρ Θ L (2 * lossDiameter Θ L * ε) M := by
  obtain ⟨M, hM_opt⟩ := classical_state_has_optimal_measurement hL_conv hσ_clas
  refine ⟨M, fun n F estF hF => ?_⟩
  obtain ⟨estM, hM_mem, hle_σ⟩ := hM_opt n F estF hF
  refine ⟨estM, hM_mem, fun θ hθ => ?_⟩
  let d := lossDiameter Θ L
  have hd_ge : ∀ x ∈ Θ, ∀ y ∈ Θ, L x y ≤ d := fun x hx y hy =>
    le_csSup hL_bdd ⟨x, hx, y, hy, rfl⟩
  have hd_nn : 0 ≤ d := (hL_nn θ hθ θ hθ).trans (hd_ge θ hθ θ hθ)
  have h1 := (abs_le.mp (abs_quantumRisk_sub_le_of_traceNorm hL_nn hd_ge hd_nn M estM hM_mem hθ
    (hclose θ hθ))).2
  have h2 := (abs_le.mp (abs_quantumRisk_sub_le_of_traceNorm hL_nn hd_ge hd_nn F estF hF hθ
    (hclose θ hθ))).1
  have h3 := hle_σ θ hθ
  linarith

/-! ### Lemma C.1 (`lem:meaus_max_true`): Operational formula for `D_max` -/

/-- The set of effect-trace ratios `Tr(M ρ) / Tr(M σ)` over all quantum effects `0 ≤ M ≤ 1`
satisfying `Tr(M σ) > 0` (Lemma C.1 / `lem:meaus_max_true`). -/
@[expose] def effectRatioSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : Set ℝ :=
  {r : ℝ | ∃ M : Matrix ι ι ℂ, M.PosSemidef ∧ M ≤ 1 ∧
    0 < (M * σ).trace.re ∧ r = (M * ρ).trace.re / (M * σ).trace.re}

private theorem real_quad_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧ (star v ⬝ᵥ (A *ᵥ v)).im = 0 :=
  let h := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)
  ⟨h.1, h.2.symm⟩

private theorem hermitian_quad_im_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (A *ᵥ v)) = star (A *ᵥ v) ⬝ᵥ star (star v) := by
            rw [star_dotProduct, star_star, star_star]
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [star_star, Matrix.star_mulVec]
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hA.eq, ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

private theorem le_smul_iff_forall_quad {ι : Type*} [Fintype ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (c : ℝ) :
    ρ ≤ c • σ ↔ ∀ v : ι → ℂ, (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ c * (star v ⬝ᵥ (σ *ᵥ v)).re := by
  have hcσ : (c • σ).IsHermitian := by
    rw [show c • σ = (c : ℂ) • σ from by ext i j; simp [Complex.real_smul]]
    exact hσ.smul (by simp [IsSelfAdjoint])
  have hdiff : (c • σ - ρ).IsHermitian := hcσ.sub hρ
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ v
    have h0 := (Complex.nonneg_iff.mp (hpos v)).1
    have hre : (star v ⬝ᵥ ((c • σ - ρ) *ᵥ v)).re =
        c * (star v ⬝ᵥ (σ *ᵥ v)).re - (star v ⬝ᵥ (ρ *ᵥ v)).re := by
      simp only [sub_mulVec, dotProduct_sub, Complex.sub_re]
      congr 1
      have hsm : (c • σ) *ᵥ v = (c : ℂ) • (σ *ᵥ v) := by
        ext i; simp [mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
      rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  · intro hall
    refine ⟨hdiff, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    have hre : (star v ⬝ᵥ ((c • σ - ρ) *ᵥ v)).re =
        c * (star v ⬝ᵥ (σ *ᵥ v)).re - (star v ⬝ᵥ (ρ *ᵥ v)).re := by
      simp only [sub_mulVec, dotProduct_sub, Complex.sub_re]
      congr 1
      have hsm : (c • σ) *ᵥ v = (c : ℂ) • (σ *ᵥ v) := by
        ext i; simp [mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
      rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact ⟨by linarith [hall v], (hermitian_quad_im_eq_zero hdiff v).symm⟩

private theorem pureState_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    pureState v ≤ (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (posSemidef_pureState v).isHermitian, fun x => ?_⟩
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ x) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec, Complex.ofReal_pow]
    exact EuclideanSpace.star_dotProduct_self_eq_norm_sq w
  have h2 : star x ⬝ᵥ (pureState v *ᵥ x) = ((‖inner ℂ v w‖ ^ 2 : ℝ) : ℂ) := by
    have hp : pureState v *ᵥ x = (inner ℂ v w) • v.ofLp := by
      ext i
      simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul]
      have hin : inner ℂ v w = ∑ j : ι, star (v.ofLp j) * x j := by
        simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hin, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hp, dotProduct_smul, smul_eq_mul]
    have hst : star x ⬝ᵥ v.ofLp = star (inner ℂ v w) := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, star_sum]
    rw [hst, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [sub_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub]
  rw [Complex.zero_le_real]
  have hcs : ‖inner ℂ v w‖ ≤ ‖w‖ := by
    simpa [hv] using norm_inner_le_norm v w
  nlinarith [norm_nonneg (inner ℂ v w), norm_nonneg w]

private theorem trace_pureState_mul_re {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    (pureState v * A).trace.re = (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)).re := by
  have hp : pureState v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
    ext i j; exact pureState_apply v i j
  rw [hp, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm]
  congr 1
  simp only [dotProduct, mulVec, vecMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem densityMatrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ ≤ (1 : Matrix ι ι ℂ) := by
  have hH := hρ.posSemidef.isHermitian
  have heig_nn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.posSemidef.eigenvalues_nonneg i
  have hsum : ∑ i : ι, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  have heig_le : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => heig_nn j) (Finset.mem_univ i)
  rw [Matrix.le_iff]
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.prop
  have hspec : ρ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU]
  have hsub : (1 : Matrix ι ι ℂ) - ρ =
      U * diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [h1, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  have hdiag : (diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    linarith [heig_le i]
  exact hdiag.mul_mul_conjTranspose_same U

private theorem exists_le_exp_smul_of_supportLE {ι : Type*} [Fintype ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hsupp : SupportLE ρ σ) :
    ∃ γ : ℝ, ρ ≤ Real.exp γ • σ := by
  classical
  have hHσ := hσ.posSemidef.isHermitian
  have heig_nn : ∀ i, 0 ≤ hHσ.eigenvalues i := fun i => hσ.posSemidef.eigenvalues_nonneg i
  have hsumσ : ∑ i : ι, hHσ.eigenvalues i = 1 := by
    have htr := hHσ.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  let posSet : Finset ι := Finset.univ.filter fun i => 0 < hHσ.eigenvalues i
  have hpos_ne : posSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i : ι, hHσ.eigenvalues i = 0 := fun i => by
      have hni : i ∉ posSet := by simp [hemp]
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      exact le_antisymm hni (heig_nn i)
    have h0 : ∑ i : ι, hHσ.eigenvalues i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := posSet.exists_min_image hHσ.eigenvalues hpos_ne
  set lam : ℝ := hHσ.eigenvalues i₀
  have hlam_pos : 0 < lam := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨Real.log lam⁻¹, ?_⟩
  rw [Real.exp_log (inv_pos.mpr hlam_pos)]
  rw [le_smul_iff_forall_quad hρ.posSemidef.isHermitian hHσ]
  intro v
  let U : Matrix ι ι ℂ := hHσ.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hHσ.eigenvectorUnitary.prop
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hspecσ : σ = U * diagonal (fun i => (hHσ.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hHσ.spectral_theorem
  let w : ι → ℂ := Uᴴ *ᵥ v
  let wp : ι → ℂ := fun i => if 0 < hHσ.eigenvalues i then w i else 0
  let w0 : ι → ℂ := fun i => if 0 < hHσ.eigenvalues i then 0 else w i
  have hw_split : w = wp + w0 := by
    ext i; simp only [Pi.add_apply, wp, w0]; split_ifs <;> simp
  have hv_split : v = U *ᵥ wp + U *ᵥ w0 := by
    rw [← Matrix.mulVec_add, ← hw_split, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hσ_w0 : σ *ᵥ (U *ᵥ w0) = 0 := by
    rw [hspecσ, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _), hUU', Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hd0 : diagonal (fun i => (hHσ.eigenvalues i : ℂ)) *ᵥ w0 = 0 := by
      ext i
      simp only [mulVec_diagonal, Pi.zero_apply, w0]
      split_ifs with hi
      · simp
      · have h0 : hHσ.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (heig_nn i)
        simp [h0]
    rw [hd0, Matrix.mulVec_zero]
  have hρ_w0 : ρ *ᵥ (U *ᵥ w0) = 0 := hsupp (U *ᵥ w0) hσ_w0
  have hρ_quad : (star v ⬝ᵥ (ρ *ᵥ v)).re = (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp))).re := by
    have h1 : ρ *ᵥ v = ρ *ᵥ (U *ᵥ wp) := by
      rw [hv_split, Matrix.mulVec_add, hρ_w0, add_zero]
    rw [h1, hv_split, star_add, add_dotProduct]
    have h2 : star (U *ᵥ w0) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp)) = 0 := by
      have hHρ := hρ.posSemidef.isHermitian
      have h0 : star (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ w0))) = 0 := by
        rw [hρ_w0, dotProduct_zero, star_zero]
      have hconj : star (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ w0))) =
          star (U *ᵥ w0) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp)) := by
        calc
          star (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ w0)))
              = star (ρ *ᵥ (U *ᵥ w0)) ⬝ᵥ star (star (U *ᵥ wp)) := by
                  rw [star_dotProduct, star_star, star_star]
          _ = (star (U *ᵥ w0) ᵥ* ρᴴ) ⬝ᵥ (U *ᵥ wp) := by rw [star_star, Matrix.star_mulVec]
          _ = star (U *ᵥ w0) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp)) := by rw [hHρ.eq, ← Matrix.dotProduct_mulVec]
      exact hconj ▸ h0
    rw [h2, add_zero]
  have hρ_le_norm : (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp))).re ≤ ∑ i : ι, ‖wp i‖ ^ 2 := by
    have hle1 := (le_smul_iff_forall_quad hρ.posSemidef.isHermitian Matrix.isHermitian_one 1).mp
      (by simpa using densityMatrix_le_one hρ) (U *ᵥ wp)
    rw [one_mul, Matrix.one_mulVec] at hle1
    have hnorm : (star (U *ᵥ wp) ⬝ᵥ (U *ᵥ wp)).re = ∑ i : ι, ‖wp i‖ ^ 2 := by
      have hu : star (U *ᵥ wp) ⬝ᵥ (U *ᵥ wp) = star wp ⬝ᵥ wp := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU',
          Matrix.one_mulVec]
      rw [hu, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    linarith
  have hσ_quad : (star v ⬝ᵥ (σ *ᵥ v)).re = ∑ i : ι, hHσ.eigenvalues i * ‖wp i‖ ^ 2 := by
    have hu : star v ⬝ᵥ (σ *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun i => (hHσ.eigenvalues i : ℂ)) *ᵥ w) := by
      conv_lhs => rw [hspecσ]
      calc
        star v ⬝ᵥ ((U * diagonal (fun i => (hHσ.eigenvalues i : ℂ)) * Uᴴ) *ᵥ v)
            = star v ⬝ᵥ (U *ᵥ (diagonal (fun i => (hHσ.eigenvalues i : ℂ)) *ᵥ w)) := by
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* U) ⬝ᵥ (diagonal (fun i => (hHσ.eigenvalues i : ℂ)) *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ (diagonal (fun i => (hHσ.eigenvalues i : ℂ)) *ᵥ w) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hu, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec_diagonal, Pi.star_apply, wp]
    split_ifs with hi
    · rw [← mul_assoc, mul_comm (star (w i)), mul_assoc, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    · have h0 : hHσ.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (heig_nn i)
      simp [h0]
  have hσ_lb : lam * ∑ i : ι, ‖wp i‖ ^ 2 ≤ ∑ i : ι, hHσ.eigenvalues i * ‖wp i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : 0 < hHσ.eigenvalues i
    · have hle : lam ≤ hHσ.eigenvalues i :=
        hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · simp [wp, hi]
  rw [hρ_quad, hσ_quad]
  calc
    (star (U *ᵥ wp) ⬝ᵥ (ρ *ᵥ (U *ᵥ wp))).re ≤ ∑ i : ι, ‖wp i‖ ^ 2 := hρ_le_norm
    _ = lam⁻¹ * (lam * ∑ i : ι, ‖wp i‖ ^ 2) := by field_simp [hlam_pos.ne']
    _ ≤ lam⁻¹ * ∑ i : ι, hHσ.eigenvalues i * ‖wp i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hσ_lb (inv_nonneg.mpr hlam_pos.le)

/-- For density matrices `ρ, σ`, `D_max(ρ ‖ σ) = ⊤` if and only if `¬ SupportLE ρ σ`. -/
theorem maxRelativeEntropy_eq_top_iff {ι : Type*} [Fintype ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    maxRelativeEntropy ρ σ = ⊤ ↔ ¬ SupportLE ρ σ := by
  classical
  constructor
  · intro htop hsupp
    obtain ⟨γ, hγ⟩ := exists_le_exp_smul_of_supportLE hρ hσ hsupp
    have hle : maxRelativeEntropy ρ σ ≤ (γ : EReal) :=
      sInf_le ⟨γ, hγ, rfl⟩
    rw [htop] at hle
    exact (EReal.coe_lt_top γ).not_ge hle
  · intro hnsupp
    have hemp : {γ : ℝ | ρ ≤ Real.exp γ • σ} = ∅ := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hle
      have h1 : SupportLE ρ (Real.exp γ • σ) := SupportLE.of_le hρ.posSemidef hle
      apply hnsupp
      intro v hv
      apply h1 v
      rw [Matrix.smul_mulVec, hv, smul_zero]
    exact maxRelativeEntropy_eq_top_of_empty hemp

/-- For density matrices `ρ, σ`, `0 ≤ D_max(ρ ‖ σ)`. -/
theorem maxRelativeEntropy_nonneg {ι : Type*} [Fintype ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (0 : EReal) ≤ maxRelativeEntropy ρ σ := by
  refine le_sInf ?_
  rintro x ⟨γ, hγ, rfl⟩
  have htr : (0 : ℂ) ≤ (Real.exp γ • σ - ρ).trace :=
    (Matrix.le_iff.mp hγ).trace_nonneg
  have hre : 0 ≤ Real.exp γ - 1 := by
    have h0 := (Complex.nonneg_iff.mp htr).1
    rw [Matrix.trace_sub, Matrix.trace_smul, hσ.trace_eq_one, hρ.trace_eq_one, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.one_re, mul_one] at h0
    exact h0
  have hγ0 : 0 ≤ γ := by
    have : (1 : ℝ) ≤ Real.exp γ := by linarith
    rwa [← Real.exp_zero, Real.exp_le_exp] at this
  exact EReal.coe_nonneg.mpr hγ0

/-- When `D_max(ρ ‖ σ) = (γ : EReal)` is finite, the defining Loewner bound `ρ ≤ exp(γ) σ` is
attained at `γ`. -/
theorem le_exp_smul_of_maxRelativeEntropy_eq {ι : Type*} [Fintype ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {γ : ℝ} (hγ : maxRelativeEntropy ρ σ = (γ : EReal)) :
    ρ ≤ Real.exp γ • σ := by
  classical
  rw [le_smul_iff_forall_quad hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian]
  intro v
  have hσv : 0 ≤ (star v ⬝ᵥ (σ *ᵥ v)).re := (real_quad_nonneg_of_posSemidef hσ.posSemidef v).1
  by_contra hlt
  push Not at hlt
  have hgt : 0 < (star v ⬝ᵥ (ρ *ᵥ v)).re - Real.exp γ * (star v ⬝ᵥ (σ *ᵥ v)).re := by linarith
  by_cases hσ0 : (star v ⬝ᵥ (σ *ᵥ v)).re = 0
  · have hlt_top : maxRelativeEntropy ρ σ < ⊤ := by rw [hγ]; exact EReal.coe_lt_top γ
    have hsupp : SupportLE ρ σ := by
      by_contra hns
      exact hlt_top.ne ((maxRelativeEntropy_eq_top_iff hρ hσ).mpr hns)
    have hσv0 : σ *ᵥ v = 0 := hσ.posSemidef.dotProduct_mulVec_zero_iff.mp (by
      apply Complex.ext
      · simpa using hσ0
      · exact (real_quad_nonneg_of_posSemidef hσ.posSemidef v).2)
    have hρv0 : ρ *ᵥ v = 0 := hsupp v hσv0
    simp [hρv0, hσ0] at hgt
  · have hσpos : 0 < (star v ⬝ᵥ (σ *ᵥ v)).re := lt_of_le_of_ne hσv (Ne.symm hσ0)
    have hratio : Real.exp γ < (star v ⬝ᵥ (ρ *ᵥ v)).re / (star v ⬝ᵥ (σ *ᵥ v)).re := by
      rw [lt_div_iff₀ hσpos]; linarith
    have hγlt : γ < Real.log ((star v ⬝ᵥ (ρ *ᵥ v)).re / (star v ⬝ᵥ (σ *ᵥ v)).re) := by
      rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos γ) hratio)]
      exact hratio
    set γ₁ := Real.log ((star v ⬝ᵥ (ρ *ᵥ v)).re / (star v ⬝ᵥ (σ *ᵥ v)).re)
    have hlt_sInf : maxRelativeEntropy ρ σ < (γ₁ : EReal) := by
      rw [hγ]; exact EReal.coe_lt_coe_iff.mpr hγlt
    obtain ⟨x, ⟨γ', hγ', rfl⟩, hxlt⟩ := sInf_lt_iff.mp hlt_sInf
    have hγ'lt : γ' < γ₁ := EReal.coe_lt_coe_iff.mp hxlt
    have hexp_lt : Real.exp γ' < (star v ⬝ᵥ (ρ *ᵥ v)).re / (star v ⬝ᵥ (σ *ᵥ v)).re := by
      calc Real.exp γ' < Real.exp γ₁ := Real.exp_lt_exp.mpr hγ'lt
        _ = (star v ⬝ᵥ (ρ *ᵥ v)).re / (star v ⬝ᵥ (σ *ᵥ v)).re :=
              Real.exp_log (lt_trans (Real.exp_pos γ) hratio)
    have hbound := (le_smul_iff_forall_quad hρ.posSemidef.isHermitian
      hσ.posSemidef.isHermitian (Real.exp γ')).mp hγ' v
    have : Real.exp γ' * (star v ⬝ᵥ (σ *ᵥ v)).re < (star v ⬝ᵥ (ρ *ᵥ v)).re :=
      (lt_div_iff₀ hσpos).mp hexp_lt
    linarith

/-- **Lemma C.1 (`lem:meaus_max_true`, finite-support case)**: for density matrices `ρ, σ` with
`SupportLE ρ σ`, `D_max(ρ ‖ σ) = log sup_{0 ≤ M ≤ 1, Tr(M σ) > 0} Tr(M ρ) / Tr(M σ)`. -/
theorem maxRelativeEntropy_eq_log_sSup_effectRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hsupp : SupportLE ρ σ) :
    maxRelativeEntropy ρ σ = (Real.log (sSup (effectRatioSet ρ σ)) : EReal) := by
  have hne_top : maxRelativeEntropy ρ σ ≠ ⊤ :=
    mt (maxRelativeEntropy_eq_top_iff hρ hσ).mp (not_not.mpr hsupp)
  have hnn : (0 : EReal) ≤ maxRelativeEntropy ρ σ := maxRelativeEntropy_nonneg hρ hσ
  have hne_bot : maxRelativeEntropy ρ σ ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hnn
  set d : ℝ := (maxRelativeEntropy ρ σ).toReal
  have hd_eq : maxRelativeEntropy ρ σ = (d : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have hle_d : ρ ≤ Real.exp d • σ := le_exp_smul_of_maxRelativeEntropy_eq hρ hσ hd_eq
  have hne_set : (effectRatioSet ρ σ).Nonempty := by
    refine ⟨1, 1, Matrix.PosSemidef.one, le_rfl, ?_, ?_⟩
    · simp [hσ.trace_eq_one]
    · simp [hρ.trace_eq_one, hσ.trace_eq_one]
  have hbdd : BddAbove (effectRatioSet ρ σ) := by
    refine ⟨Real.exp d, ?_⟩
    rintro r ⟨M, hM_psd, _, hMσ_pos, rfl⟩
    rw [div_le_iff₀ hMσ_pos]
    have htr : (0 : ℂ) ≤ (M * (Real.exp d • σ - ρ)).trace :=
      hM_psd.trace_mul_nonneg (Matrix.le_iff.mp hle_d)
    have hre := (Complex.nonneg_iff.mp htr).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re] at hre
    have hsm : (Real.exp d • (M * σ).trace).re = Real.exp d * (M * σ).trace.re := by
      rw [Complex.real_smul, Complex.re_ofReal_mul]
    rw [hsm] at hre
    linarith
  set S : ℝ := sSup (effectRatioSet ρ σ)
  have h1_le_S : 1 ≤ S := by
    have h1_mem : (1 : ℝ) ∈ effectRatioSet ρ σ :=
      ⟨1, Matrix.PosSemidef.one, le_rfl, by simp [hσ.trace_eq_one],
        by simp [hρ.trace_eq_one, hσ.trace_eq_one]⟩
    exact le_csSup hbdd h1_mem
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one h1_le_S
  have hS_le : S ≤ Real.exp d := csSup_le hne_set fun r hr => by
    obtain ⟨M, hM_psd, _, hMσ_pos, rfl⟩ := hr
    rw [div_le_iff₀ hMσ_pos]
    have htr : (0 : ℂ) ≤ (M * (Real.exp d • σ - ρ)).trace :=
      hM_psd.trace_mul_nonneg (Matrix.le_iff.mp hle_d)
    have hre := (Complex.nonneg_iff.mp htr).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re] at hre
    have hsm : (Real.exp d • (M * σ).trace).re = Real.exp d * (M * σ).trace.re := by
      rw [Complex.real_smul, Complex.re_ofReal_mul]
    rw [hsm] at hre
    linarith
  have hρ_le_S : ρ ≤ S • σ := by
    rw [le_smul_iff_forall_quad hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian]
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    · let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
      have hw_pos : 0 < ‖w‖ :=
        norm_pos_iff.mpr (by intro h; apply hv0; exact congrArg WithLp.ofLp h)
      let u : EuclideanSpace ℂ ι := (‖w‖⁻¹ : ℂ) • w
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, hw_pos.ne']
      have hu_ofLp : u.ofLp = (‖w‖⁻¹ : ℂ) • v := rfl
      have hscale (A : Matrix ι ι ℂ) :
          (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)).re = (‖w‖ ^ 2)⁻¹ * (star v ⬝ᵥ (A *ᵥ v)).re := by
        rw [hu_ofLp, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]
        have hst : star ((‖w‖⁻¹ : ℂ)) = (‖w‖⁻¹ : ℂ) := by simp
        rw [hst, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← inv_pow,
          Complex.re_ofReal_mul]
        ring
      have hσ_nn : 0 ≤ (star u.ofLp ⬝ᵥ (σ *ᵥ u.ofLp)).re :=
        (real_quad_nonneg_of_posSemidef hσ.posSemidef u.ofLp).1
      have hquad_u : (star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp)).re ≤
          S * (star u.ofLp ⬝ᵥ (σ *ᵥ u.ofLp)).re := by
        by_cases hσu0 : (star u.ofLp ⬝ᵥ (σ *ᵥ u.ofLp)).re = 0
        · have hσv0 : σ *ᵥ u.ofLp = 0 := hσ.posSemidef.dotProduct_mulVec_zero_iff.mp (by
            apply Complex.ext
            · simpa using hσu0
            · exact (real_quad_nonneg_of_posSemidef hσ.posSemidef u.ofLp).2)
          have hρv0 : ρ *ᵥ u.ofLp = 0 := hsupp u.ofLp hσv0
          simp [hρv0, hσu0]
        · have hσu_pos : 0 < (star u.ofLp ⬝ᵥ (σ *ᵥ u.ofLp)).re :=
            lt_of_le_of_ne hσ_nn (Ne.symm hσu0)
          have hmem : (pureState u * ρ).trace.re / (pureState u * σ).trace.re ∈
              effectRatioSet ρ σ :=
            ⟨pureState u, posSemidef_pureState u, pureState_le_one hu_norm,
              by rwa [trace_pureState_mul_re], rfl⟩
          have hle := le_csSup hbdd hmem
          rw [trace_pureState_mul_re, trace_pureState_mul_re, div_le_iff₀ hσu_pos] at hle
          exact hle
      rw [hscale ρ, hscale σ] at hquad_u
      have hinv_pos : 0 < (‖w‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hw_pos)
      nlinarith
  have hd_le : d ≤ Real.log S := by
    have hmem : ρ ≤ Real.exp (Real.log S) • σ := by rwa [Real.exp_log hS_pos]
    have hinf : maxRelativeEntropy ρ σ ≤ (Real.log S : EReal) := sInf_le ⟨Real.log S, hmem, rfl⟩
    rw [hd_eq] at hinf
    exact EReal.coe_le_coe_iff.mp hinf
  have hlog_le : Real.log S ≤ d := (Real.log_le_iff_le_exp hS_pos).mpr hS_le
  rw [hd_eq, le_antisymm hd_le hlog_le]

/-- **Lemma C.1 (`lem:meaus_max_true`, infinite-divergence case)**: when `¬ SupportLE ρ σ`, the
effect ratios `Tr(M ρ) / Tr(M σ)` for `0 ≤ M ≤ 1` with `Tr(M σ) > 0` are unbounded above, matching
`D_max(ρ ‖ σ) = ⊤`. -/
theorem not_bddAbove_effectRatioSet_of_not_supportLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hnsupp : ¬ SupportLE ρ σ) :
    ¬ BddAbove (effectRatioSet ρ σ) := by
  intro ⟨B, hB⟩
  have hex : ∃ v : ι → ℂ, σ *ᵥ v = 0 ∧ ρ *ᵥ v ≠ 0 := by
    unfold SupportLE at hnsupp
    push Not at hnsupp
    exact hnsupp
  obtain ⟨v, hσv, hρv⟩ := hex
  have hv0 : v ≠ 0 := fun h => hρv (by simp [h])
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => hv0 (congrArg WithLp.ofLp h))
  let u : EuclideanSpace ℂ ι := (‖w‖⁻¹ : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hw_pos.ne']
  have hσu : σ *ᵥ u.ofLp = 0 := by
    change σ *ᵥ ((‖w‖⁻¹ : ℂ) • v) = 0
    rw [Matrix.mulVec_smul, hσv, smul_zero]
  have hρu_ne : ρ *ᵥ u.ofLp ≠ 0 := by
    intro h
    apply hρv
    change σ *ᵥ v = 0 at hσv
    have : (‖w‖ : ℂ) • (ρ *ᵥ u.ofLp) = ρ *ᵥ v := by
      change (‖w‖ : ℂ) • (ρ *ᵥ ((‖w‖⁻¹ : ℂ) • v)) = ρ *ᵥ v
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'),
        one_smul]
    rw [h, smul_zero] at this
    exact this.symm
  have hρu_pos : 0 < (star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp)).re := by
    have hnn := (real_quad_nonneg_of_posSemidef hρ.posSemidef u.ofLp).1
    refine lt_of_le_of_ne hnn fun heq => hρu_ne ?_
    exact hρ.posSemidef.dotProduct_mulVec_zero_iff.mp (Complex.ext (by simpa using heq.symm)
      (real_quad_nonneg_of_posSemidef hρ.posSemidef u.ofLp).2)
  set c := (star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp)).re
  set ε : ℝ := min (1 / 2) (c / (2 * (max B 0 + 1)))
  have hε_pos : 0 < ε := by
    have hden : 0 < 2 * (max B 0 + 1) := by positivity
    exact lt_min (by norm_num) (div_pos hρu_pos hden)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le1 : ε ≤ 1 := by linarith
  let M : Matrix ι ι ℂ := (1 - ε) • pureState u + ε • (1 : Matrix ι ι ℂ)
  have hM_psd : M.PosSemidef :=
    ((posSemidef_pureState u).smul (by linarith)).add (Matrix.PosSemidef.one.smul hε_pos.le)
  have hM_le1 : M ≤ (1 : Matrix ι ι ℂ) := by
    have hsub : (1 : Matrix ι ι ℂ) - M = (1 - ε) • ((1 : Matrix ι ι ℂ) - pureState u) := by
      dsimp only [M]
      module
    rw [Matrix.le_iff, hsub]
    exact (Matrix.le_iff.mp (pureState_le_one hu_norm)).smul (by linarith)
  have hMσ : (M * σ).trace.re = ε := by
    have hpuσ : (pureState u * σ).trace.re = 0 := by
      rw [trace_pureState_mul_re, hσu, dotProduct_zero, Complex.zero_re]
    dsimp only [M]
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hσ.trace_eq_one]
    simp [Complex.real_smul, hpuσ]
  have hMρ : (M * ρ).trace.re = (1 - ε) * c + ε := by
    dsimp only [M]
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hρ.trace_eq_one]
    have h1 : ((1 - ε) • (pureState u * ρ).trace).re = (1 - ε) * c := by
      simp [Complex.real_smul, trace_pureState_mul_re, c]
    have h2 : (ε • (1 : ℂ)).re = ε := by simp [Complex.real_smul]
    rw [h1, h2]
  have hmem : ((1 - ε) * c + ε) / ε ∈ effectRatioSet ρ σ :=
    ⟨M, hM_psd, hM_le1, by rw [hMσ]; exact hε_pos, by rw [hMρ, hMσ]⟩
  have hleB : ((1 - ε) * c + ε) / ε ≤ B := hB hmem
  have hleB' : (1 - ε) * c + ε ≤ B * ε := (div_le_iff₀ hε_pos).mp hleB
  have hε_bound : ε ≤ c / (2 * (max B 0 + 1)) := min_le_right _ _
  have hden_pos : 0 < 2 * (max B 0 + 1) := by positivity
  have hmul : ε * (2 * (max B 0 + 1)) ≤ c := (le_div_iff₀ hden_pos).mp hε_bound
  have h1m : 1 / 2 ≤ 1 - ε := by linarith
  have hBmax : B ≤ max B 0 := le_max_left B 0
  nlinarith

/-! ### Lemma 4.2: Multiplicative approximate optimality from max-relative entropy -/

private theorem quantumRisk_le_mul_of_le_smul {E A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {α β : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {c : ℝ}
    (hL_nn : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, 0 ≤ L θ₁ θ₂)
    (G : POVM A ι) (est : A → E) (hest : ∀ a, est a ∈ Θ)
    {θ : E} (hθ : θ ∈ Θ) (hle : α θ ≤ c • β θ) :
    quantumRisk α L G est θ ≤ c * quantumRisk β L G est θ := by
  simp only [quantumRisk_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have htr : (0 : ℂ) ≤ (G.effect a * (c • β θ - α θ)).trace :=
    (G.posSemidef a).trace_mul_nonneg (Matrix.le_iff.mp hle)
  have hre := (Complex.nonneg_iff.mp htr).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re] at hre
  have hsm : (c • (G.effect a * β θ).trace).re = c * (G.effect a * β θ).trace.re := by
    rw [Complex.real_smul, Complex.re_ofReal_mul]
  rw [hsm] at hre
  have hprob : G.densityProb (α θ) a ≤ c * G.densityProb (β θ) a := by
    simp only [POVM.densityProb]; linarith
  calc
    G.densityProb (α θ) a * L (est a) θ
        ≤ (c * G.densityProb (β θ) a) * L (est a) θ :=
          mul_le_mul_of_nonneg_right hprob (hL_nn (est a) (hest a) θ hθ)
    _ = c * (G.densityProb (β θ) a * L (est a) θ) := mul_assoc _ _ _

/-- **Lemma 4.2 (Section 4 / Appendix C)**: if `σ` is a classical state on `Θ`, `L` is nonnegative
and convex in its first argument, and
`D_max(ρ(θ) ‖ σ(θ)) + D_max(σ(θ) ‖ ρ(θ)) ≤ log(1 + η)` for all `θ ∈ Θ` (equivalently
`exp(D_max(ρ(θ) ‖ σ(θ)) + D_max(σ(θ) ‖ ρ(θ))) ≤ 1 + η`), then there exists an
`η`-multiplicatively optimal measurement for `ρ`. -/
theorem exists_multiplicativelyOptimal_of_maxRelativeEntropy {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {ρ σ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {η : ℝ}
    (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hσ : ∀ θ ∈ Θ, IsDensityMatrix (σ θ))
    (hL_conv : ∀ θ ∈ Θ, ConvexOn ℝ Θ (fun x => L x θ))
    (hL_nn : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, 0 ≤ L θ₁ θ₂)
    (hσ_clas : IsClassicalState σ Θ)
    (hη : 0 ≤ η)
    (hclose : ∀ θ ∈ Θ,
      maxRelativeEntropy (ρ θ) (σ θ) + maxRelativeEntropy (σ θ) (ρ θ) ≤
        (Real.log (1 + η) : EReal)) :
    ∃ M : POVM ι ι, IsMultiplicativelyOptimal ρ Θ L η M := by
  obtain ⟨M, hM_opt⟩ := classical_state_has_optimal_measurement hL_conv hσ_clas
  refine ⟨M, fun n F estF hF => ?_⟩
  obtain ⟨estM, hM_mem, hle_σ⟩ := hM_opt n F estF hF
  refine ⟨estM, hM_mem, fun θ hθ => ?_⟩
  have h1_nn := maxRelativeEntropy_nonneg (hρ θ hθ) (hσ θ hθ)
  have h2_nn := maxRelativeEntropy_nonneg (hσ θ hθ) (hρ θ hθ)
  have hsum_lt_top :
      maxRelativeEntropy (ρ θ) (σ θ) + maxRelativeEntropy (σ θ) (ρ θ) < ⊤ :=
    lt_of_le_of_lt (hclose θ hθ) (EReal.coe_lt_top _)
  have h1_ne_top : maxRelativeEntropy (ρ θ) (σ θ) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (by simp) h2_nn)] at hsum_lt_top
    exact lt_irrefl ⊤ hsum_lt_top
  have h2_ne_top : maxRelativeEntropy (σ θ) (ρ θ) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (by simp) h1_nn)] at hsum_lt_top
    exact lt_irrefl ⊤ hsum_lt_top
  have h1_ne_bot : maxRelativeEntropy (ρ θ) (σ θ) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) h1_nn
  have h2_ne_bot : maxRelativeEntropy (σ θ) (ρ θ) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) h2_nn
  set d₁ : ℝ := (maxRelativeEntropy (ρ θ) (σ θ)).toReal
  set d₂ : ℝ := (maxRelativeEntropy (σ θ) (ρ θ)).toReal
  have hd₁ : maxRelativeEntropy (ρ θ) (σ θ) = (d₁ : EReal) :=
    (EReal.coe_toReal h1_ne_top h1_ne_bot).symm
  have hd₂ : maxRelativeEntropy (σ θ) (ρ θ) = (d₂ : EReal) :=
    (EReal.coe_toReal h2_ne_top h2_ne_bot).symm
  have hρ_le : ρ θ ≤ Real.exp d₁ • σ θ :=
    le_exp_smul_of_maxRelativeEntropy_eq (hρ θ hθ) (hσ θ hθ) hd₁
  have hσ_le : σ θ ≤ Real.exp d₂ • ρ θ :=
    le_exp_smul_of_maxRelativeEntropy_eq (hσ θ hθ) (hρ θ hθ) hd₂
  have hexp_le : Real.exp d₁ * Real.exp d₂ ≤ 1 + η := by
    rw [← Real.exp_add]
    have hsum_le : d₁ + d₂ ≤ Real.log (1 + η) := by
      have hc := hclose θ hθ
      rw [hd₁, hd₂, ← EReal.coe_add] at hc
      exact EReal.coe_le_coe_iff.mp hc
    exact (Real.exp_le_exp.mpr hsum_le).trans_eq (Real.exp_log (by linarith))
  have hM_bound := quantumRisk_le_mul_of_le_smul hL_nn M estM hM_mem hθ hρ_le
  have hF_bound := quantumRisk_le_mul_of_le_smul hL_nn F estF hF hθ hσ_le
  have hF_nn : 0 ≤ quantumRisk ρ L F estF θ :=
    Finset.sum_nonneg fun b _ => mul_nonneg
      (F.densityProb_nonneg (hρ θ hθ).posSemidef b) (hL_nn (estF b) (hF b) θ hθ)
  calc
    quantumRisk ρ L M estM θ
        ≤ Real.exp d₁ * quantumRisk σ L M estM θ := hM_bound
    _ ≤ Real.exp d₁ * quantumRisk σ L F estF θ :=
          mul_le_mul_of_nonneg_left (hle_σ θ hθ) (Real.exp_pos d₁).le
    _ ≤ Real.exp d₁ * (Real.exp d₂ * quantumRisk ρ L F estF θ) :=
          mul_le_mul_of_nonneg_left hF_bound (Real.exp_pos d₁).le
    _ = (Real.exp d₁ * Real.exp d₂) * quantumRisk ρ L F estF θ := (mul_assoc _ _ _).symm
    _ ≤ (1 + η) * quantumRisk ρ L F estF θ := mul_le_mul_of_nonneg_right hexp_le hF_nn

/-! ### Lemma 4.3: Local approximate optimality on a classical subset -/

/-- **Lemma 4.3 (Section 4)**: if `ρ` is classical on a null-measurable finite-measure subset
`Γ ⊆ Θ ⊆ ℝ^p`, and `L(·, θ)` is convex on `Θ`, then there exists a
`(|Θ| - |Γ|)`-locally optimal measurement for `ρ` on `Θ`. -/
theorem exists_locallyOptimal_of_classical_on_subset {p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {ρ : EuclideanSpace ℝ (Fin p) → Matrix ι ι ℂ}
    {Θ Γ : Set (EuclideanSpace ℝ (Fin p))}
    {L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΓ_sub : Γ ⊆ Θ)
    (hΓ_meas : NullMeasurableSet Γ volume)
    (hΓ_fin : volume Γ ≠ ⊤)
    (hL_conv : ∀ θ ∈ Θ, ConvexOn ℝ Θ (fun x => L x θ))
    (hclas : IsClassicalState ρ Γ) :
    ∃ M : POVM ι ι, IsLocallyOptimal ρ Θ L (volume Θ - volume Γ) M := by
  obtain ⟨b, q, hq⟩ := hclas
  refine ⟨basisPOVM b, fun n F estF hF => ?_⟩
  let m : Fin n → ι → ℝ := fun k i => F.densityProb (pureState (b i)) k
  have hm_nn : ∀ k i, 0 ≤ m k i := fun k i =>
    F.densityProb_nonneg (posSemidef_pureState (b i)) k
  have hm_sum : ∀ i, ∑ k, m k i = 1 := fun i => by
    change ∑ k, F.densityProb (pureState (b i)) k = 1
    rw [F.sum_densityProb, trace_pureState, b.orthonormal.1 i, one_pow, Complex.ofReal_one,
      Complex.one_re]
  let estM : ι → EuclideanSpace ℝ (Fin p) := fun i => ∑ k, m k i • estF k
  have hM_mem : ∀ i, estM i ∈ Θ := fun i => by
    have hex : ∃ k : Fin n, m k i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ k, m k i = 0 := Finset.sum_eq_zero fun k _ => h k
      linarith [hm_sum i]
    obtain ⟨k₀, _⟩ := hex
    have hΘ : Convex ℝ Θ := (hL_conv (estF k₀) (hF k₀)).1
    exact hΘ.sum_mem (fun k _ => hm_nn k i) (hm_sum i) (fun k _ => hF k)
  refine ⟨estM, Θ \ Γ, hM_mem, Set.sdiff_subset, ?_, fun θ hθ => ?_⟩
  · rw [measure_sdiff hΓ_sub hΓ_meas hΓ_fin]
  · have hθΓ : θ ∈ Γ := by
      rw [Set.sdiff_sdiff_cancel_left hΓ_sub] at hθ
      exact hθ
    have hθΘ : θ ∈ Θ := hΓ_sub hθΓ
    obtain ⟨hq_nn, _, hρ_eq⟩ := hq θ hθΓ
    have hprob_M : ∀ i, (basisPOVM b).densityProb (ρ θ) i = q θ i := fun i => by
      rw [hρ_eq, basisPOVM_densityProb_sum_pureState]
    have hprob_F : ∀ k, F.densityProb (ρ θ) k = ∑ i, q θ i * m k i := fun k => by
      rw [hρ_eq]
      simp only [POVM.densityProb, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
      rfl
    calc
      quantumRisk ρ L (basisPOVM b) estM θ
          = ∑ i, q θ i * L (∑ k, m k i • estF k) θ := by
              simp only [quantumRisk_eq_sum, hprob_M, estM]
      _ ≤ ∑ i, q θ i * ∑ k, m k i * L (estF k) θ := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul_of_nonneg_left
                ((hL_conv θ hθΘ).map_sum_le (fun k _ => hm_nn k i) (hm_sum i) (fun k _ => hF k))
                (hq_nn i)
      _ = ∑ i, ∑ k, q θ i * (m k i * L (estF k) θ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ k, ∑ i, q θ i * (m k i * L (estF k) θ) := Finset.sum_comm
      _ = ∑ k, (∑ i, q θ i * m k i) * L (estF k) θ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = quantumRisk ρ L F estF θ := by
              simp only [quantumRisk_eq_sum, hprob_F]

/-- Nonzero evaluation witness for `lossDiameter`: `lossDiameter [0, 1] leastSquaresLoss = 1`. -/
theorem lossDiameter_Icc_witness :
    lossDiameter (Set.Icc (0 : ℝ) 1) leastSquaresLoss = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨1, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by
        rw [leastSquaresLoss_real]; norm_num⟩ ?_
    rintro r ⟨θ, hθ, φ, hφ, rfl⟩
    rw [leastSquaresLoss_real]
    nlinarith [hθ.1, hθ.2, hφ.1, hφ.2]
  · refine le_csSup ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by
        rw [leastSquaresLoss_real]; norm_num⟩
    refine ⟨1, ?_⟩
    rintro r ⟨θ, hθ, φ, hφ, rfl⟩
    rw [leastSquaresLoss_real]
    nlinarith [hθ.1, hθ.2, hφ.1, hφ.2]

/-- Nonzero finite evaluation witness for `maxRelativeEntropy` on diagonal qubit density
matrices: `D_max(diag(3/4, 1/4) ‖ diag(1/2, 1/2)) = log(3/2) ∈ (0, ⊤)`. -/
theorem maxRelativeEntropy_diagonal_witness :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]
    let σ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      maxRelativeEntropy ρ σ = (Real.log (3 / 2) : EReal) ∧
      (0 : EReal) < maxRelativeEntropy ρ σ ∧ maxRelativeEntropy ρ σ < ⊤ := by
  intro ρ σ
  have hρ : IsDensityMatrix ρ := by
    refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
    · simp only [ρ, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
  have hσ : IsDensityMatrix σ := by
    refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
    · simp only [σ, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
  have hle_log : maxRelativeEntropy ρ σ ≤ (Real.log (3 / 2) : EReal) := by
    refine sInf_le ⟨Real.log (3 / 2), ?_, rfl⟩
    change ρ ≤ Real.exp (Real.log (3 / 2)) • σ
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [Matrix.le_iff]
    rw [show (3 / 2 : ℝ) • σ - ρ = Matrix.diagonal ![((0 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [ρ, σ] <;> norm_num]
    exact Matrix.PosSemidef.diagonal fun i => by
      fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
  have hlog_le : (Real.log (3 / 2) : EReal) ≤ maxRelativeEntropy ρ σ := by
    refine le_sInf ?_
    rintro x ⟨γ, hγ, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hle_mat : ρ ≤ Real.exp γ • σ := hγ
    have hquad := (le_smul_iff_forall_quad hρ.posSemidef.isHermitian
      hσ.posSemidef.isHermitian (Real.exp γ)).mp hle_mat ![1, 0]
    simp only [ρ, σ, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hquad
    norm_num at hquad
    have hexp : (3 / 2 : ℝ) ≤ Real.exp γ := by linarith
    exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3 / 2)).mpr hexp
  have heq : maxRelativeEntropy ρ σ = (Real.log (3 / 2) : EReal) := le_antisymm hle_log hlog_le
  have hpos : (0 : EReal) < maxRelativeEntropy ρ σ := by
    rw [heq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact Real.log_pos (by norm_num)
  exact ⟨hρ, hσ, heq, hpos, by rw [heq]; exact EReal.coe_lt_top _⟩

end Papers.arxiv_2205_14142
