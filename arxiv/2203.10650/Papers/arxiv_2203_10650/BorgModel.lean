module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2203_10650.Basic
public import Papers.arxiv_2203_10650.PartialFractions
public import Papers.arxiv_2203_10650.SignedSquareRoot
public import Papers.arxiv_2203_10650.SpectralDefs
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Canonical `ℓ²` Borg Model and Spectral Cauchy Series

Canonical diagonal `ℓ²(ℕ, ℂ)` operator model `(W₀, W₁₀, p₀)`, compactness and simplicity of its
eigenvalues `λ_n^2` and `μ_k^2`, Hilbert-basis spectral diagonalization, and Cauchy-transform series
identities for Section 4 (, Sections 4.2.2–4.2.4) of Zhehui Liang and Sergei
Treil, *A dynamical system approach to the inverse spectral problem for Hankel operators: a model
case* (`arXiv:2203.10650v1`), proved under standard Lean axioms.

## Main declarations

* `borgDiagOp`, `borgVector`, `borgPerturbedOp`: canonical `ℓ²(ℕ, ℂ)` Borg triple `(W₀, W₁₀, p₀)`
  with `nonneg_borgDiagOp`, `isSelfAdjoint_borgDiagOp`, `isCompactOperator_borgDiagOp`,
  `ker_borgDiagOp_eq_bot`, `hasSimpleNonzeroEigenvalues_borgDiagOp`, and
  `hasSimpleNonzeroEigenvalues_borgPerturbedOp`.
* `isCompactOperator_rankOne_self`, `isSelfAdjoint_rankOne_self`,
  `spectrum_eq_borgSpectrumSet_of_borgTriple`, `exists_hilbertBasis_eigenvector_sq`,
  `operatorCauchyTransform_eq_tsum_of_hilbertBasis`, `tendsto_sub_mul_cauchySeries`,
  `hasDerivAt_cauchySeries_at_mu`.

## Source correspondence

* Section 4, Theorem 4.1, canonical diagonal construction and Sections
  4.2.2–4.2.4 Cauchy series and residue calculations: all results.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open Complex ContinuousLinearMap Filter InnerProductSpace Set
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Ring Topology lp

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Canonical `ℓ²` Borg model `(W₀, W₁₀, p₀)` -/

section CanonicalModel

/-- Canonical compact positive diagonal operator `W₀` on `ℓ²` with eigenvalues `lam n ^ 2`. -/
def borgDiagOp (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2)) : ℓ² →L[ℂ] ℓ² :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (c := fun n : ℕ ↦ ⟨lam n ^ 2, sq_nonneg (lam n)⟩)
    (fun _ _ h ↦ NNReal.coe_le_coe.mp (hanti h)))

theorem borgDiagOp_def (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2)) :
    borgDiagOp lam hanti =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (c := fun n : ℕ ↦ ⟨lam n ^ 2, sq_nonneg (lam n)⟩)
        (fun _ _ h ↦ NNReal.coe_le_coe.mp (hanti h))) := by rfl

@[simp, grind =]
theorem borgDiagOp_apply (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2))
    (x : ℓ²) (n : ℕ) : borgDiagOp lam hanti x n = ((lam n ^ 2 : ℝ) : ℂ) * x n := by
  rw [borgDiagOp_def, lp.diagonalCLM_apply]
  exact congrArg (· * x n) (lp.ofAntitone_apply ℂ (c := fun j : ℕ ↦ ⟨lam j ^ 2, sq_nonneg (lam j)⟩)
    (fun _ _ h ↦ NNReal.coe_le_coe.mp (hanti h)) n)

@[simp, grind =]
theorem borgDiagOp_stdBasisVec (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2)) (n : ℕ) :
    borgDiagOp lam hanti (stdBasisVec n) = ((lam n ^ 2 : ℝ) : ℂ) • stdBasisVec n := by
  ext m; rw [borgDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m = n
  · subst hm; simp
  · simp [stdBasisVec_apply_of_ne n hm]

/-- `borgDiagOp lam hanti` is nonnegative in the Loewner order. -/
theorem nonneg_borgDiagOp (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2)) :
    0 ≤ borgDiagOp lam hanti := by
  rw [borgDiagOp_def, nonneg_iff_isPositive, lp.isPositive_diagonalCLM_iff]
  exact lp.ofAntitone_apply_nonneg ℂ _

/-- `borgDiagOp lam hanti` is self-adjoint. -/
theorem isSelfAdjoint_borgDiagOp (lam : ℕ → ℝ) (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2)) :
    IsSelfAdjoint (borgDiagOp lam hanti) :=
  (nonneg_iff_isPositive.mp (nonneg_borgDiagOp lam hanti)).isSelfAdjoint

/-- `borgDiagOp lam hanti` is a compact operator whenever `lam k ^ 2 → 0`. -/
theorem isCompactOperator_borgDiagOp {lam : ℕ → ℝ} (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2))
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    IsCompactOperator (borgDiagOp lam hanti) := by
  rw [borgDiagOp_def]; refine lp.isCompactOperator_diagonalCLM _ ?_; rw [Nat.cofinite_eq_atTop]
  exact hlam.congr fun n ↦ (lp.norm_ofAntitone_apply ℂ
    (c := fun k : ℕ ↦ ⟨lam k ^ 2, sq_nonneg (lam k)⟩)
    (fun _ _ h ↦ NNReal.coe_le_coe.mp (hanti h)) n).symm

/-- If every `lam n ≠ 0`, `borgDiagOp lam hanti` has trivial kernel. -/
theorem ker_borgDiagOp_eq_bot {lam : ℕ → ℝ} (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2))
    (hne : ∀ n : ℕ, lam n ≠ 0) :
    LinearMap.ker (borgDiagOp lam hanti : ℓ² →ₗ[ℂ] ℓ²) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, coe_coe] at hx
  ext n; have hn : borgDiagOp lam hanti x n = 0 := by rw [hx, lp.coeFn_zero, Pi.zero_apply]
  rw [borgDiagOp_apply] at hn
  have hsq : ((lam n ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hne n))
  simpa only [lp.coeFn_zero, Pi.zero_apply] using (mul_eq_zero.mp hn).resolve_left hsq

/-- If `n ↦ lam n ^ 2` is injective, `borgDiagOp` has simple nonzero eigenvalues `lam n ^ 2`. -/
theorem hasSimpleNonzeroEigenvalues_borgDiagOp {lam : ℕ → ℝ}
    (hanti : Antitone (fun n : ℕ ↦ lam n ^ 2))
    (hinj : Function.Injective (fun n : ℕ ↦ lam n ^ 2)) :
    HasSimpleNonzeroEigenvalues (borgDiagOp lam hanti) (fun n : ℕ ↦ lam n ^ 2) := by
  have heig_space (k : ℕ) : Module.End.eigenspace (borgDiagOp lam hanti : Module.End ℂ ℓ²)
      ((lam k ^ 2 : ℝ) : ℂ) = Submodule.span ℂ {stdBasisVec k} := by
    refine le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr ⟨x k, ?_⟩) ?_
    · rw [Module.End.mem_eigenspace_iff] at hx; change borgDiagOp lam hanti x = _ at hx
      ext m; by_cases hm : m = k
      · subst hm; simp
      · have hm0 := congrArg (fun y : ℓ² ↦ y m) hx
        rw [borgDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hm0
        have hsub : (((lam m ^ 2 : ℝ) : ℂ) - ((lam k ^ 2 : ℝ) : ℂ)) * x m = 0 := by
          rw [sub_mul]; exact sub_eq_zero.mpr hm0
        have hne_c : ((lam m ^ 2 : ℝ) : ℂ) - ((lam k ^ 2 : ℝ) : ℂ) ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hm (hinj (Complex.ofReal_injective h))
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec_apply_of_ne k hm, mul_zero]
        exact ((mul_eq_zero.mp hsub).resolve_left hne_c).symm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_eigenspace_iff]
      exact borgDiagOp_stdBasisVec lam hanti k
  have hnz : HasNonzeroEigenvalues (borgDiagOp lam hanti) (fun n : ℕ ↦ lam n ^ 2) := by
    rw [hasNonzeroEigenvalues_iff]; intro z _hz; refine ⟨fun heig ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
      have hx_ne : ∃ n : ℕ, x n ≠ 0 := by
        by_contra! hall; exact hx0 (lp.ext (funext hall))
      obtain ⟨n, hn⟩ := hx_ne
      have hxn := congrArg (fun y : ℓ² ↦ y n) (Module.End.mem_eigenspace_iff.mp hx)
      change borgDiagOp lam hanti x n = (z • x) n at hxn
      rw [borgDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hxn
      exact ⟨n, (mul_right_cancel₀ hn hxn).symm⟩
    · rintro ⟨n, rfl⟩; rw [Module.End.hasEigenvalue_iff, heig_space n, Submodule.ne_bot_iff]
      exact ⟨stdBasisVec n, Submodule.mem_span_singleton_self _, stdBasisVec_ne_zero n⟩
  rw [hasSimpleNonzeroEigenvalues_iff]; refine ⟨hnz, fun z hz heig ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hnz z hz).mp heig
  rw [heig_space k]; exact finrank_span_singleton (stdBasisVec_ne_zero k)

/-- Square-summability of the canonical Borg perturbation weights `√(borgWeight lam μ n)`. -/
theorem memℓp_borgVector (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) :
    Memℓp (fun n : ℕ ↦ (Real.sqrt (borgWeight lam μ n) : ℂ)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  simpa only [h2, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    Real.sq_sqrt (borgWeight_pos hinter _).le] using summable_borgWeight hinter

/-- Canonical perturbation vector `p₀ ∈ ℓ²` with coordinates `p₀ n = √(borgWeight lam μ n)`. -/
def borgVector (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) : ℓ² :=
  ⟨fun n : ℕ ↦ (Real.sqrt (borgWeight lam μ n) : ℂ), memℓp_borgVector lam μ hinter⟩

theorem borgVector_def (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) :
    borgVector lam μ hinter =
      ⟨fun n : ℕ ↦ (Real.sqrt (borgWeight lam μ n) : ℂ), memℓp_borgVector lam μ hinter⟩ := by
  rfl

@[simp, grind =]
theorem borgVector_apply (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) (n : ℕ) :
    borgVector lam μ hinter n = (Real.sqrt (borgWeight lam μ n) : ℂ) := by rfl

/-- Canonical rank-one perturbed operator `W₁₀ = W₀ - p₀ p₀†` on `ℓ²`. -/
def borgPerturbedOp (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) : ℓ² →L[ℂ] ℓ² :=
  borgDiagOp lam hinter.strictAnti_sq_lam.antitone -
    InnerProductSpace.rankOne ℂ (borgVector lam μ hinter) (borgVector lam μ hinter)

theorem borgPerturbedOp_def (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) :
    borgPerturbedOp lam μ hinter =
      borgDiagOp lam hinter.strictAnti_sq_lam.antitone -
        InnerProductSpace.rankOne ℂ (borgVector lam μ hinter) (borgVector lam μ hinter) := by rfl

@[simp, grind =]
theorem borgPerturbedOp_apply (lam μ : ℕ → ℝ) (hinter : IsIntertwiningPair lam μ) (x : ℓ²) :
    borgPerturbedOp lam μ hinter x =
      borgDiagOp lam hinter.strictAnti_sq_lam.antitone x -
        ⟪borgVector lam μ hinter, x⟫_ℂ • borgVector lam μ hinter := by
  simp [borgPerturbedOp_def]

end CanonicalModel

/-! ### Rank-one helpers, spectral diagonalization, and Cauchy series -/

section HelpersAndSeries

/-- Any symmetric rank-one operator `rankOne ℂ p p` is compact. -/
theorem isCompactOperator_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (p : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ p p : H → H) := by
  have hcomp : ((InnerProductSpace.rankOne ℂ p p : H →L[ℂ] H) : H → H) =
      (fun z : ℂ ↦ z • p) ∘ innerSL ℂ p := by
    ext x; simp [InnerProductSpace.rankOne_apply]
  rw [hcomp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ p)).continuous_comp
    (continuous_id.smul continuous_const)

/-- Any symmetric rank-one operator `rankOne ℂ p p` is self-adjoint. -/
theorem isSelfAdjoint_rankOne_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : H) : IsSelfAdjoint (InnerProductSpace.rankOne ℂ p p) :=
  isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪⟪p, x⟫_ℂ • p, y⟫_ℂ = ⟪x, ⟪p, y⟫_ℂ • p⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm x p]; ring

private lemma orthonormality_stdBasisVec : Orthonormal ℂ stdBasisVec := by
  rw [orthonormal_iff_ite]; intro i j; rw [inner_stdBasisVec_left, stdBasisVec_apply]

private def stdHilbertBasis : HilbertBasis ℕ ℂ ℓ² :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormality_stdBasisVec <| by
    rw [Submodule.eq_bot_iff]; intro x hx; ext n
    exact ((inner_stdBasisVec_left n x).symm.trans
      ((Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨n, rfl⟩))).trans
      (congrFun (lp.coeFn_zero (fun _ : ℕ ↦ ℂ) 2) n).symm

private lemma stdHilbertBasis_apply (n : ℕ) : stdHilbertBasis n = stdBasisVec n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormality_stdBasisVec _) n

/-- Distance lower bound from any `z ∉ borgSpectrumSet lam` to `borgSpectrumSet lam`. -/
theorem infDist_borgSpectrumSet_pos_and_le {lam : ℕ → ℝ}
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) : 0 < Metric.infDist z (borgSpectrumSet lam) ∧
      ∀ n : ℕ, Metric.infDist z (borgSpectrumSet lam) ≤ ‖(lam n ^ 2 : ℂ) - z‖ :=
  ⟨((isClosed_borgSpectrumSet hlam).notMem_iff_infDist_pos
      ⟨0, zero_mem_borgSpectrumSet lam⟩).mp hz, fun n ↦ by
    rw [norm_sub_rev, ← Complex.dist_eq]
    exact Metric.infDist_le_dist_of_mem
      (by simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n)⟩

/-- Residue limit at `lam k ^ 2` for a Cauchy series with summable nonnegative weights `w`. -/
theorem tendsto_sub_mul_cauchySeries {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    {w : ℕ → ℝ} (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_sum : Summable w)
    {F : ℂ → ℂ} (hF : ∀ z ∈ (borgSpectrumSet lam)ᶜ,
      F z = ∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - z)) (k : ℕ) :
    Tendsto (fun z : ℂ ↦ ((lam k ^ 2 : ℂ) - z) * F z) (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 (w k : ℂ)) := by
  let z₀ : ℂ := (lam k ^ 2 : ℂ)
  obtain ⟨r, hr, hiso⟩ := exists_ball_borgSpectrumSet_isolates hinter k
  let f : ℂ → ℕ → ℂ := fun z n ↦ (z₀ - z) * ((w n : ℂ) / ((lam n ^ 2 : ℂ) - z))
  let g : ℕ → ℂ := fun n ↦ if n = k then (w k : ℂ) else 0
  have hne_lam : ∀ {n : ℕ}, n ≠ k → (lam n ^ 2 : ℂ) ≠ z₀ := fun {n} hnk heq ↦ hnk <| by
    change (lam n ^ 2 : ℂ) = (lam k ^ 2 : ℂ) at heq
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at heq
    exact hinter.injective_sq_lam (Complex.ofReal_injective heq)
  have ht_term : ∀ n : ℕ, Tendsto (fun z ↦ f z n) (𝓝[≠] z₀) (𝓝 (g n)) := fun n ↦ by
    by_cases hnk : n = k
    · subst hnk; simp only [g, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mul_div_cancel₀ (w n : ℂ) (sub_ne_zero.mpr (Ne.symm hz))).symm
    · simp only [g, hnk, ↓reduceIte]; rw [show (0 : ℂ) = f z₀ n by simp [f]]
      exact ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.div
        (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (hne_lam hnk)))).tendsto.mono_left nhdsWithin_le_nhds
  have h_ev : Metric.ball z₀ (r / 2) \ {z₀} ∈ 𝓝[≠] z₀ := mem_nhdsWithin.mpr
    ⟨Metric.ball z₀ (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr), Subset.rfl⟩
  have h_bd : ∀ᶠ z in 𝓝[≠] z₀, ∀ n : ℕ, ‖f z n‖ ≤ w n := by
    filter_upwards [h_ev] with z ⟨hzb, hzne⟩ n
    rw [Metric.mem_ball, Complex.dist_eq] at hzb
    by_cases hnk : n = k
    · subst hnk; change ‖(z₀ - z) * ((w n : ℂ) / (z₀ - z))‖ ≤ w n
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hzne)), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hw_nn n)]
    · have hnotin : (lam n ^ 2 : ℂ) ∉ Metric.ball z₀ r := fun hb ↦ hiso _ hb (hne_lam hnk)
        (by simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n)
      rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hnotin
      have hden : r / 2 ≤ ‖(lam n ^ 2 : ℂ) - z‖ := by
        have htri := norm_sub_norm_le ((lam n ^ 2 : ℂ) - z₀) (z - z₀)
        rw [show ((lam n ^ 2 : ℂ) - z₀) - (z - z₀) = (lam n ^ 2 : ℂ) - z by ring] at htri; linarith
      change ‖(z₀ - z) * ((w n : ℂ) / ((lam n ^ 2 : ℂ) - z))‖ ≤ w n
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n),
        norm_sub_rev z₀ z]
      exact (mul_le_mul hzb.le (div_le_div_of_nonneg_left (hw_nn n) (half_pos hr) hden)
        (div_nonneg (hw_nn n) (norm_nonneg _)) (half_pos hr).le).trans_eq
        (mul_div_cancel₀ _ (half_pos hr).ne')
  have ht_tsum := tendsto_tsum_of_dominated_convergence hw_sum ht_term h_bd
  rw [show (∑' n : ℕ, g n) = (w k : ℂ) from tsum_ite_eq k _] at ht_tsum
  refine ht_tsum.congr' ?_; filter_upwards [h_ev] with z ⟨hzb, hzne⟩
  have hzc : z ∈ (borgSpectrumSet lam)ᶜ := hiso z (Metric.ball_subset_ball (by linarith) hzb) hzne
  rw [hF z hzc, ← tsum_mul_left]

/-- Complex differentiability at `μ k ^ 2` of a Cauchy series with summable nonnegative weights. -/
theorem hasDerivAt_cauchySeries_at_mu {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {w : ℕ → ℝ}
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_sum : Summable w)
    {F : ℂ → ℂ} (hF : ∀ z ∈ (borgSpectrumSet lam)ᶜ,
      F z = ∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - z)) (k : ℕ) :
    HasDerivAt F (∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - (μ k ^ 2 : ℂ)) ^ 2) (μ k ^ 2 : ℂ) := by
  let z₀ : ℂ := ((μ k ^ 2 : ℝ) : ℂ)
  have hz₀_c : z₀ ∈ (borgSpectrumSet lam)ᶜ := sq_mu_notMem_borgSpectrumSet hinter k
  obtain ⟨hδ, hle⟩ := infDist_borgSpectrumSet_pos_and_le hlam hz₀_c
  let δ : ℝ := Metric.infDist z₀ (borgSpectrumSet lam)
  rw [← Complex.ofReal_pow, hasDerivAt_iff_tendsto_slope]
  have hball_c : ∀ z ∈ Metric.ball z₀ (δ / 2), z ∈ (borgSpectrumSet lam)ᶜ := fun z hz hm ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hinf : δ ≤ ‖z - z₀‖ := by
      rw [← Complex.dist_eq, dist_comm]; exact Metric.infDist_le_dist_of_mem hm
    linarith
  let g : ℂ → ℕ → ℂ := fun z n ↦ (w n : ℂ) / (((lam n ^ 2 : ℂ) - z) * ((lam n ^ 2 : ℂ) - z₀))
  have ht_term : ∀ n : ℕ, Tendsto (fun z ↦ g z n) (𝓝[≠] z₀)
      (𝓝 ((w n : ℂ) / ((lam n ^ 2 : ℂ) - z₀) ^ 2)) := fun n ↦ by
    have hne : (lam n ^ 2 : ℂ) - z₀ ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hinter.sq_lam_ne_sq_mu n k))
    have hcont : ContinuousAt (fun z : ℂ ↦
        (w n : ℂ) / (((lam n ^ 2 : ℂ) - z) * ((lam n ^ 2 : ℂ) - z₀))) z₀ :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
        (mul_ne_zero hne hne)
    simpa only [g, sq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_ev : Metric.ball z₀ (δ / 2) \ {z₀} ∈ 𝓝[≠] z₀ := mem_nhdsWithin.mpr
    ⟨Metric.ball z₀ (δ / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ), Subset.rfl⟩
  have h_bd : ∀ᶠ z in 𝓝[≠] z₀, ∀ n : ℕ, ‖g z n‖ ≤ (2 / δ ^ 2) * w n := by
    filter_upwards [h_ev] with z ⟨hzb, _⟩ n
    rw [Metric.mem_ball, Complex.dist_eq] at hzb
    have hden1 : δ / 2 ≤ ‖(lam n ^ 2 : ℂ) - z‖ := by
      have htri := norm_sub_norm_le ((lam n ^ 2 : ℂ) - z₀) (z - z₀)
      rw [show ((lam n ^ 2 : ℂ) - z₀) - (z - z₀) = (lam n ^ 2 : ℂ) - z by ring] at htri
      linarith [hle n]
    have hden_prod : δ ^ 2 / 2 ≤ ‖((lam n ^ 2 : ℂ) - z) * ((lam n ^ 2 : ℂ) - z₀)‖ := by
      rw [norm_mul]; nlinarith [hle n, hden1]
    dsimp [g]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n)]
    exact (div_le_div_of_nonneg_left (hw_nn n) (by positivity) hden_prod).trans_eq (by ring)
  have ht_tsum := tendsto_tsum_of_dominated_convergence (hw_sum.mul_left (2 / δ ^ 2)) ht_term h_bd
  refine ht_tsum.congr' ?_; filter_upwards [h_ev] with z ⟨hzb, hzne⟩
  have hzc := hball_c z hzb
  have hs_z : Summable fun n : ℕ ↦ (w n : ℂ) / ((lam n ^ 2 : ℂ) - z) :=
    Summable.of_norm_bounded (hw_sum.div_const (δ / 2)) fun n ↦ by
      have hden1 : δ / 2 ≤ ‖(lam n ^ 2 : ℂ) - z‖ := by
        rw [Metric.mem_ball, Complex.dist_eq] at hzb
        have htri := norm_sub_norm_le ((lam n ^ 2 : ℂ) - z₀) (z - z₀)
        rw [show ((lam n ^ 2 : ℂ) - z₀) - (z - z₀) = (lam n ^ 2 : ℂ) - z by ring] at htri
        linarith [hle n]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n)]
      exact div_le_div_of_nonneg_left (hw_nn n) (half_pos hδ) hden1
  have hs_z0 : Summable fun n : ℕ ↦ (w n : ℂ) / ((lam n ^ 2 : ℂ) - z₀) :=
    Summable.of_norm_bounded (hw_sum.div_const δ) fun n ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n)]
      exact div_le_div_of_nonneg_left (hw_nn n) hδ (hle n)
  rw [slope_def_field, hF z hzc, hF z₀ hz₀_c, ← hs_z.tsum_sub hs_z0, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have h1 : (lam n ^ 2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ hzc <| by
    rw [← heq]; simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n
  have h2 : (lam n ^ 2 : ℂ) - z₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz₀_c <| by
    rw [← heq]; simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam n
  have h3 : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  dsimp [g, z₀] at h2 h3 ⊢; field_simp [h1, h2, h3]; ring

section CompleteSpaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex spectrum of a compact operator `W` with `HasNonzeroEigenvalues W (lam ^ 2)`,
`lam n ≠ 0`, and `lam k ^ 2 → 0` equals `borgSpectrumSet lam`. -/
theorem spectrum_eq_borgSpectrumSet_of_borgTriple {W : H →L[ℂ] H} {lam : ℕ → ℝ}
    (hW_comp : IsCompactOperator W) (hW_eig : HasNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hne : ∀ k : ℕ, lam k ≠ 0) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    spectrum ℂ W = borgSpectrumSet lam := by
  ext z; by_cases hz : z = 0
  · subst hz; refine iff_of_true ?_ (zero_mem_borgSpectrumSet lam)
    by_contra h0; obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp h0
    let Winv : H →L[ℂ] H := ↑u⁻¹
    have hinv_b : ∀ k : ℕ, 1 ≤ ‖Winv‖ * lam k ^ 2 := fun k ↦ by
      have hne_k : ((lam k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hne k))
      have heig := (hasNonzeroEigenvalues_iff.mp hW_eig ((lam k ^ 2 : ℝ) : ℂ) hne_k).mpr ⟨k, rfl⟩
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
      have hWv : W v = ((lam k ^ 2 : ℝ) : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
      have hback : ‖Winv (W v)‖ = ‖v‖ := by
        have h1 : Winv (((u : H →L[ℂ] H)) v) = v := DFunLike.congr_fun u.inv_mul v
        rw [hu, sub_apply, ContinuousLinearMap.algebraMap_apply, zero_smul, zero_sub, map_neg,
          neg_eq_iff_eq_neg] at h1
        rw [h1, norm_neg]
      have hnorm : ‖v‖ ≤ ‖Winv‖ * lam k ^ 2 * ‖v‖ := by
        calc ‖v‖ = ‖Winv (W v)‖ := hback.symm
          _ = lam k ^ 2 * ‖Winv v‖ := by
              rw [hWv, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sq_nonneg _)]
          _ ≤ lam k ^ 2 * (‖Winv‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (Winv.le_opNorm v) (sq_nonneg _)
          _ = ‖Winv‖ * lam k ^ 2 * ‖v‖ := by ring
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      nlinarith
    have hlim : Tendsto (fun k : ℕ ↦ ‖Winv‖ * lam k ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlam.const_mul ‖Winv‖
    linarith [ge_of_tendsto hlim (Eventually.of_forall hinv_b)]
  · rw [(hW_comp.hasEigenvalue_iff_mem_spectrum hz).symm, hasNonzeroEigenvalues_iff.mp hW_eig z hz,
      mem_borgSpectrumSet_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ Or.inl ⟨k, hk.symm⟩, fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩)
      (fun h0 ↦ (hz h0).elim)⟩

/-- Any compact self-adjoint operator `W` with `ker W = ⊥` and `HasSimpleNonzeroEigenvalues W
(fun k ↦ lam k ^ 2)` (with `lam k ^ 2` injective and `lam k ≠ 0`) admits an orthonormal Hilbert
basis `b : HilbertBasis ℕ ℂ H` with `W (b n) = ((lam n ^ 2 : ℝ) : ℂ) • b n`. -/
theorem exists_hilbertBasis_eigenvector_sq {W : H →L[ℂ] H} {lam : ℕ → ℝ}
    (hW_sa : IsSelfAdjoint W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hinj : Function.Injective (fun k : ℕ ↦ lam k ^ 2)) (hne : ∀ k : ℕ, lam k ≠ 0)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2)) :
    ∃ b : HilbertBasis ℕ ℂ H, ∀ n : ℕ, W (b n) = ((lam n ^ 2 : ℝ) : ℂ) • b n := by
  obtain ⟨s, b₀, nu, hb₀_coe, hnu_ne, hnu⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hW_comp
      (isSelfAdjoint_iff_isSymmetric.mp hW_sa) hW_ker
  have hnu_ex : ∀ x : s, ∃ k : ℕ, nu x = ((lam k ^ 2 : ℝ) : ℂ) := fun x ↦
    (hasNonzeroEigenvalues_iff.mp hW_eig.hasNonzeroEigenvalues (nu x) (hnu_ne x)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector (hnu x))
  let idx : s → ℕ := fun x ↦ (hnu_ex x).choose
  have hW_x (x : s) : W (b₀ x) = ((lam (idx x) ^ 2 : ℝ) : ℂ) • b₀ x := by
    rw [congrFun hb₀_coe x]; exact ((hnu x).apply_eq_smul).trans ((hnu_ex x).choose_spec ▸ rfl)
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ by
    by_contra hne_xy
    have hlam_ne : ((lam (idx x) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hne (idx x)))
    have hx_mem : b₀ x ∈ Module.End.eigenspace (W : Module.End ℂ H) ((lam (idx x) ^ 2 : ℝ) : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (hW_x x)
    have hy_mem : b₀ y ∈ Module.End.eigenspace (W : Module.End ℂ H) ((lam (idx x) ^ 2 : ℝ) : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (by change W (b₀ y) = _; rw [hxy]; exact hW_x y)
    have heig := Module.End.hasEigenvalue_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨b₀ x, hx_mem, b₀.orthonormal.ne_zero x⟩)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨b₀ x, hx_mem⟩
      fun h0 ↦ b₀.orthonormal.ne_zero x (congrArg Subtype.val h0)).mp
      (hW_eig.finrank_eigenspace_eq_one hlam_ne heig) ⟨b₀ y, hy_mem⟩
    have hby : b₀ y = c • b₀ x := (congrArg Subtype.val hc).symm
    have h0 := b₀.orthonormal.2 hne_xy; dsimp only at h0
    rw [hby, inner_smul_right, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 x] at h0
    exact b₀.orthonormal.ne_zero y (by rw [hby, (by simpa using h0 : c = 0), zero_smul])
  have hidx_surj : Function.Surjective idx := fun k ↦ by
    have hlam_ne : ((lam k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hne k))
    have heig := (hasNonzeroEigenvalues_iff.mp hW_eig.hasNonzeroEigenvalues _ hlam_ne).mpr ⟨k, rfl⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
    have hWv : W v = ((lam k ^ 2 : ℝ) : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨x, hx⟩ : ∃ x : s, ⟪b₀ x, v⟫_ℂ ≠ 0 := by
      by_contra! hall
      have hvv0 : ⟪v, v⟫_ℂ = 0 := (b₀.hasSum_inner_mul_inner v v).unique <| by
        convert hasSum_zero (α := ℂ) (β := s) with j; rw [hall j, mul_zero]
      exact hv0 (inner_self_eq_zero.mp hvv0)
    have hin : ⟪W (b₀ x), v⟫_ℂ = ⟪b₀ x, W v⟫_ℂ := by rw [← adjoint_inner_left W, hW_sa.adjoint_eq]
    rw [hW_x x, hWv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hin
    exact ⟨x, hinj (Complex.ofReal_injective (mul_right_cancel₀ hx hin))⟩
  let e := Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
  let v : ℕ → H := fun n ↦ b₀ (e.symm n)
  have hv_ortho : Orthonormal ℂ v := b₀.orthonormal.comp e.symm e.symm.injective
  have hv_sp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    have h0 : ∀ y : s, ⟪b₀ y, x⟫_ℂ = 0 := fun y ↦ by
      have hxy := (Submodule.mem_orthogonal _ _).mp hx (v (e y)) (Submodule.subset_span ⟨e y, rfl⟩)
      simpa only [v, e.symm_apply_apply] using hxy
    exact inner_self_eq_zero.mp <| (b₀.hasSum_inner_mul_inner x x).unique <| by
      convert hasSum_zero (α := ℂ) (β := s) with y; rw [h0 y, mul_zero]
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_sp
  refine ⟨b, fun n ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h := hW_x (e.symm n)
  change W (v n) = ((lam (e (e.symm n)) ^ 2 : ℝ) : ℂ) • v n at h
  rwa [e.apply_symm_apply] at h

/-- Series expansion of `operatorCauchyTransform W p z` along any eigenvector Hilbert basis `b`. -/
theorem operatorCauchyTransform_eq_tsum_of_hilbertBasis {W : H →L[ℂ] H} {p : H} {lam : ℕ → ℝ}
    (hW_sa : IsSelfAdjoint W) (b : HilbertBasis ℕ ℂ H)
    (hb : ∀ n : ℕ, W (b n) = ((lam n ^ 2 : ℝ) : ℂ) • b n)
    {z : ℂ} (hzW : z ∉ spectrum ℂ W) :
    operatorCauchyTransform W p z =
      ∑' n : ℕ, ((‖⟪b n, p⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((lam n ^ 2 : ℂ) - z) := by
  let A := W - z • (1 : H →L[ℂ] H)
  have hu : IsUnit A := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hzW
    have hneg : IsUnit (-(z • (1 : H →L[ℂ] H) - W)) := hzW.neg
    simpa [A, neg_sub] using hneg
  rcases hu with ⟨u, hu_eq⟩
  let q : H := A⁻¹ʳ p
  have hAq : A q = p := by
    dsimp [q]; rw [← hu_eq, Ring.inverse_unit]; exact DFunLike.congr_fun u.mul_inv p
  have hne : ∀ n : ℕ, (lam n ^ 2 : ℂ) - z ≠ 0 := fun n heq ↦ b.orthonormal.ne_zero n <| by
    have hAn : A (b n) = 0 := by
      change W (b n) - z • b n = 0
      rw [hb n, Complex.ofReal_pow, ← sub_smul, heq, zero_smul]
    have h1 : (↑u⁻¹ : H →L[ℂ] H) (A (b n)) = b n := by
      rw [← hu_eq]; exact DFunLike.congr_fun u.inv_mul (b n)
    rw [hAn, map_zero] at h1; exact h1.symm
  have hcoord : ∀ n : ℕ, ⟪b n, q⟫_ℂ = ⟪b n, p⟫_ℂ / ((lam n ^ 2 : ℂ) - z) := fun n ↦ by
    refine eq_div_of_mul_eq (hne n) ?_
    have h1 : ⟪b n, W q - z • q⟫_ℂ = ⟪b n, p⟫_ℂ := congrArg (fun w ↦ ⟪b n, w⟫_ℂ) hAq
    rw [inner_sub_right, ← adjoint_inner_left W, hW_sa.adjoint_eq, hb n, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow, ← sub_mul] at h1
    rwa [mul_comm]
  rw [operatorCauchyTransform_apply, ← b.tsum_inner_mul_inner p q]
  refine tsum_congr fun n ↦ ?_
  rw [hcoord n, ← mul_div_assoc, ← inner_conj_symm (b n) p, mul_comm ⟪p, b n⟫_ℂ, Complex.conj_mul',
    Complex.ofReal_pow, RCLike.norm_conj]

end CompleteSpaceHelpers

/-- `borgPerturbedOp lam μ hinter` has simple nonzero eigenvalues `μ k ^ 2`, `ker ≤ 1`,
compactness, and self-adjointness. -/
theorem hasSimpleNonzeroEigenvalues_borgPerturbedOp {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    IsSelfAdjoint (borgPerturbedOp lam μ hinter) ∧
      IsCompactOperator (borgPerturbedOp lam μ hinter) ∧
      HasSimpleNonzeroEigenvalues (borgPerturbedOp lam μ hinter) (fun k : ℕ ↦ μ k ^ 2) ∧
      Module.finrank ℂ (LinearMap.ker ((borgPerturbedOp lam μ hinter) : ℓ² →ₗ[ℂ] ℓ²)) ≤ 1 := by
  let W₀ := borgDiagOp lam hinter.strictAnti_sq_lam.antitone
  let p₀ := borgVector lam μ hinter
  let W₁₀ := borgPerturbedOp lam μ hinter
  have hW₀_sa : IsSelfAdjoint W₀ := isSelfAdjoint_borgDiagOp lam _
  have hW₀_comp : IsCompactOperator W₀ := isCompactOperator_borgDiagOp _ hlam
  have hW₀_ker : LinearMap.ker (W₀ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ :=
    ker_borgDiagOp_eq_bot _ hinter.lam_ne_zero
  have hW₀_eig : HasSimpleNonzeroEigenvalues W₀ (fun n ↦ lam n ^ 2) :=
    hasSimpleNonzeroEigenvalues_borgDiagOp _ hinter.injective_sq_lam
  have hspec : spectrum ℂ W₀ = borgSpectrumSet lam :=
    spectrum_eq_borgSpectrumSet_of_borgTriple hW₀_comp hW₀_eig.hasNonzeroEigenvalues
      hinter.lam_ne_zero hlam
  have hcauchy : ∀ z ∈ (borgSpectrumSet lam)ᶜ,
      operatorCauchyTransform W₀ p₀ z = 1 - borgPhi lam μ z := fun z hz ↦ by
    have hzW : z ∉ spectrum ℂ W₀ := by rwa [hspec]
    have hseries := operatorCauchyTransform_eq_tsum_of_hilbertBasis (p := p₀) hW₀_sa
      stdHilbertBasis (fun n ↦ by rw [stdHilbertBasis_apply]; exact borgDiagOp_stdBasisVec lam _ n)
      hzW
    rw [borgPhi_eq_one_sub_tsum hinter hlam hz, sub_sub_cancel, hseries]
    refine tsum_congr fun n ↦ ?_
    rw [stdHilbertBasis_apply, inner_stdBasisVec_left, borgVector_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (borgWeight_pos hinter n).le]
  have hno_lam : ∀ n : ℕ,
      ¬ Module.End.HasEigenvalue (W₁₀ : Module.End ℂ ℓ²) ((lam n ^ 2 : ℝ) : ℂ) := by
    intro n heig
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
    have hW₁x : W₁₀ x = ((lam n ^ 2 : ℝ) : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
    have hin : ⟪stdBasisVec n, W₁₀ x⟫_ℂ = ⟪stdBasisVec n, ((lam n ^ 2 : ℝ) : ℂ) • x⟫_ℂ :=
      congrArg (fun w ↦ ⟪stdBasisVec n, w⟫_ℂ) hW₁x
    rw [borgPerturbedOp_apply, inner_sub_right, ← adjoint_inner_left W₀, hW₀_sa.adjoint_eq,
      borgDiagOp_stdBasisVec, inner_smul_left, Complex.conj_ofReal, inner_smul_right,
      inner_smul_right, inner_stdBasisVec_left, inner_stdBasisVec_left, borgVector_apply] at hin
    have hp₀x : ⟪p₀, x⟫_ℂ = 0 :=
      (mul_eq_zero.mp (sub_eq_zero.mp (by linear_combination -hin))).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (borgWeight_pos hinter n)).ne')
    have hW₀x : W₀ x = ((lam n ^ 2 : ℝ) : ℂ) • x := by
      have h1 : W₀ x - ⟪p₀, x⟫_ℂ • p₀ = ((lam n ^ 2 : ℝ) : ℂ) • x := hW₁x
      rwa [hp₀x, zero_smul, sub_zero] at h1
    have hxm : ∀ m : ℕ, m ≠ n → x m = 0 := fun m hmn ↦ by
      have hmn_eq := congrArg (fun y : ℓ² ↦ y m) hW₀x
      rw [borgDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hmn_eq
      have hne_c : ((lam m ^ 2 : ℝ) : ℂ) - ((lam n ^ 2 : ℝ) : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun hc ↦ hmn (hinter.injective_sq_lam (Complex.ofReal_injective hc))
      exact (mul_eq_zero.mp (by rw [sub_mul]; exact sub_eq_zero.mpr hmn_eq)).resolve_left hne_c
    have hxn_ne : x n ≠ 0 := fun h0 ↦ hx0 <| lp.ext (funext fun m ↦ by
      by_cases hm : m = n <;> [exact hm ▸ h0; exact hxm m hm])
    have h0_sum : ⟪p₀, x⟫_ℂ = starRingEnd ℂ (p₀ n) * x n := by
      rw [← inner_conj_symm p₀ x]
      have hs := stdHilbertBasis.tsum_inner_mul_inner x p₀
      rw [← hs, tsum_eq_single n]
      · simp [stdHilbertBasis_apply, inner_stdBasisVec_left, ← inner_conj_symm x (stdBasisVec n)]
        ring
      · intro m hm; simp [stdHilbertBasis_apply, inner_stdBasisVec_right, hxm m hm]
    rw [h0_sum] at hp₀x
    have hp₀_ne : starRingEnd ℂ (p₀ n) ≠ 0 := (map_ne_zero _).mpr <| by
      rw [borgVector_apply]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (borgWeight_pos hinter n)).ne'
    exact hxn_ne ((mul_eq_zero.mp hp₀x).resolve_left hp₀_ne)
  have hnz : HasNonzeroEigenvalues W₁₀ (fun k : ℕ ↦ μ k ^ 2) := by
    rw [hasNonzeroEigenvalues_iff]; intro z hz
    by_cases hzW : z ∈ spectrum ℂ W₀
    · rw [hspec, mem_borgSpectrumSet_iff] at hzW
      rcases hzW with ⟨n, rfl⟩ | rfl
      · refine iff_of_false (hno_lam n) ?_
        rintro ⟨k, hk⟩
        exact hinter.sq_lam_ne_sq_mu n k (Complex.ofReal_injective hk)
      · exact (hz rfl).elim
    · have hz_c : z ∈ (borgSpectrumSet lam)ᶜ := by rwa [← hspec]
      change Module.End.HasEigenvalue ((W₀ - InnerProductSpace.rankOne ℂ p₀ p₀) :
        Module.End ℂ ℓ²) z ↔ _
      have hphi :=
        (hasBorgPhiProperties_iff.mp (hasBorgPhiProperties_borgPhi hinter hlam)).2.2.1.2.1
      rw [hasEigenvalue_sub_rankOne_iff_of_notMem_spectrum hzW, hcauchy z hz_c]
      refine (sub_eq_self.trans (hphi z hz_c)).trans ?_
      exact exists_congr fun k ↦ by rw [Complex.ofReal_pow]
  refine ⟨hW₀_sa.sub (isSelfAdjoint_rankOne_self p₀),
    hW₀_comp.sub (isCompactOperator_rankOne_self p₀),
    hasSimpleNonzeroEigenvalues_iff.mpr ⟨hnz, fun z hz heig ↦ ?_⟩,
    finrank_ker_sub_rankOne_le_one p₀ hW₀_ker⟩
  obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hnz z hz).mp heig
  have hk_not : ((μ k ^ 2 : ℝ) : ℂ) ∉ spectrum ℂ W₀ := by
    rw [hspec]; exact sq_mu_notMem_borgSpectrumSet hinter k
  exact finrank_eigenspace_sub_rankOne_eq_one_of_notMem_spectrum hk_not heig

end HelpersAndSeries

end Papers.arxiv_2203_10650

end
