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

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2203_10650.Basic
public import Papers.arxiv_2203_10650.BorgModel
public import Papers.arxiv_2203_10650.PartialFractions
public import Papers.arxiv_2203_10650.SignedSquareRoot
public import Papers.arxiv_2203_10650.SpectralDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal

/-!
# The Abstract Borg Theorem for Rank-One Perturbations of Compact Positive Operators

Universe-polymorphic uniqueness up to unitary equivalence, eigenvalue simplicity (including at
`0`), positivity of `W₁`, cyclicity, and trivial-kernel characterizations for the abstract Borg
two-spectra theorem for pairs $(W, W_1 = W - p p^*)$ of compact positive operators on Hilbert
spaces, following Section 4 (, Sections 4.2.2–4.3) of Zhehui Liang and Sergei
Treil, *A dynamical system approach to the inverse spectral problem for Hankel operators: a model
case* (`arXiv:2203.10650v1`), proved under standard Lean axioms.

## Main declarations

* `operatorCauchyTransform_eq_one_sub_borgPhi`, `norm_inner_eigenvector_sq_eq_borgWeight`:
  identification of the Cauchy transform with `1 - borgPhi lam μ` and spectral weights `a_n`.
* `hasSimpleNonzeroEigenvalues_and_finrank_ker_le_one_of_borgTriple`,
  `nonneg_sub_rankOne_of_borgTriple`, `isCyclicVector_of_borgTriple`: automatic simplicity,
  nonnegativity of `W₁`, and cyclicity of `p`.
* `areTriplesUnitarilyEquivalent_borgModel`, `areTriplesUnitarilyEquivalent_of_borgTriple`:
  universe-polymorphic unitary equivalence of arbitrary Borg triples.
* `exists_posSqrt_apply_eq_of_borgTriple`, `exists_posSqrt_apply_eq_norm_one_iff_of_borgTriple`,
  `mem_range_iff_summable_borgWeight_div_pow_four_of_borgTriple`, `notMem_range_iff_of_borgTriple`,
  `exists_borgTriple`, `abstract_borg_theorem`: existence, uniqueness, and trivial-kernel
  characterizations (Theorem 4.1).

## Source correspondence

* Section 4, Theorem 4.1, Equations  and
  : `exists_borgTriple`,
  `areTriplesUnitarilyEquivalent_of_borgTriple`,
  `exists_posSqrt_apply_eq_norm_one_iff_of_borgTriple`, `notMem_range_iff_of_borgTriple`,
  `abstract_borg_theorem`.
* Section 4.2.2–4.2.4 (uniqueness of `F = 1 - Φ` and weights `a_n = ‖⟪b n, p⟫‖²`):
  `operatorCauchyTransform_eq_one_sub_borgPhi`, `norm_inner_eigenvector_sq_eq_borgWeight`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open Complex ContinuousLinearMap Filter InnerProductSpace Set
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Topology lp

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Cauchy transform uniqueness, weights, simplicity, positivity, and cyclicity -/

section UniquenessAndCriteria
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma inner_eigenvector_ne_zero_of_rankOne {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2))
    (hinter : IsIntertwiningPair lam μ) {n : ℕ} {v : H} (hv0 : v ≠ 0)
    (hv : W v = ((lam n ^ 2 : ℝ) : ℂ) • v) : ⟪v, p⟫_ℂ ≠ 0 := fun hvp ↦ by
  have hpv : ⟪p, v⟫_ℂ = 0 := inner_eq_zero_symm.mp hvp
  have hW₁v : W₁ v = ((lam n ^ 2 : ℝ) : ℂ) • v := by
    rw [hW₁_eq, sub_apply, InnerProductSpace.rankOne_apply, hpv, zero_smul, sub_zero, hv]
  have hnz : ((lam n ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hinter.sq_lam_pos n).ne'
  obtain ⟨m, hm⟩ := (hasNonzeroEigenvalues_iff.mp hW₁_eig _ hnz).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hW₁v, hv0⟩)
  exact hinter.sq_lam_ne_sq_mu n m (Complex.ofReal_injective hm)

/-- Any Borg triple `(W, W₁, p)` on `H` has `1 - operatorCauchyTransform W p` satisfying
`HasBorgPhiProperties lam μ`, hence `operatorCauchyTransform W p = 1 - borgPhi lam μ` off
`borgSpectrumSet lam`. -/
theorem operatorCauchyTransform_eq_one_sub_borgPhi {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    ∀ z ∈ (borgSpectrumSet lam)ᶜ, operatorCauchyTransform W p z = 1 - borgPhi lam μ z := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  obtain ⟨b, hb⟩ := exists_hilbertBasis_eigenvector_sq hW_sa hW_comp hW_ker
    hinter.injective_sq_lam hinter.lam_ne_zero hW_eig
  have hspec : spectrum ℂ W = borgSpectrumSet lam :=
    spectrum_eq_borgSpectrumSet_of_borgTriple hW_comp hW_eig.hasNonzeroEigenvalues
      hinter.lam_ne_zero hlam
  let w : ℕ → ℝ := fun n ↦ ‖⟪b n, p⟫_ℂ‖ ^ 2
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ sq_pos_of_ne_zero <| norm_ne_zero_iff.mpr <|
    inner_eigenvector_ne_zero_of_rankOne hW₁_eq hW₁_eig hinter (b.orthonormal.ne_zero n) (hb n)
  have hw_sum : Summable w := b.orthonormal.inner_products_summable p
  have hp_ne : p ≠ 0 := fun h0 ↦ (hw_pos 0).ne' (by simp [w, h0])
  have hF_ser : ∀ z ∈ (borgSpectrumSet lam)ᶜ,
      operatorCauchyTransform W p z = ∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - z) := fun z hz ↦
    operatorCauchyTransform_eq_tsum_of_hilbertBasis hW_sa b hb (by rwa [hspec])
  let Φ₁ : ℂ → ℂ := fun z ↦ 1 - operatorCauchyTransform W p z
  have hΦ₁ : HasBorgPhiProperties lam μ Φ₁ := by
    rw [hasBorgPhiProperties_iff]; refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
    · exact (differentiableOn_const 1).sub
        ((differentiableOn_operatorCauchyTransform W p).mono fun z hz ↦ by rwa [hspec])
    · intro z hz; have hc := (operatorCauchyTransform_conj hW_sa p (by rwa [hspec])).2
      simp only [Φ₁, map_sub, map_one, hc]
    · intro k
      have hres := tendsto_sub_mul_cauchySeries hinter (fun n ↦ (hw_pos n).le) hw_sum hF_ser k
      have hz0 : Tendsto (fun z : ℂ ↦ z - (lam k ^ 2 : ℂ)) (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 0) := by
        have h : Tendsto (fun z : ℂ ↦ z - (lam k ^ 2 : ℂ)) (𝓝 (lam k ^ 2 : ℂ)) (𝓝 0) := by
          rw [← sub_self (lam k ^ 2 : ℂ)]
          exact tendsto_id.sub tendsto_const_nhds
        exact h.mono_left nhdsWithin_le_nhds
      refine ⟨(w k : ℂ), Complex.ofReal_ne_zero.mpr (hw_pos k).ne', ?_⟩
      have hrew : (fun z : ℂ ↦ (z - (lam k ^ 2 : ℂ)) * Φ₁ z) =
          fun z : ℂ ↦ (z - (lam k ^ 2 : ℂ)) +
            ((lam k ^ 2 : ℂ) - z) * operatorCauchyTransform W p z := by
        ext z; dsimp [Φ₁]; ring
      rw [hrew]; simpa only [zero_add] using hz0.add hres
    · intro z hz; have hzW : z ∉ spectrum ℂ W := by rwa [hspec]
      have hne0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ zero_mem_borgSpectrumSet lam)
      have hW₁_eig_iff : Module.End.HasEigenvalue (W₁ : Module.End ℂ H) z ↔
          operatorCauchyTransform W p z = 1 := by
        rw [hW₁_eq]; exact hasEigenvalue_sub_rankOne_iff_of_notMem_spectrum hzW
      rw [show Φ₁ z = 0 ↔ operatorCauchyTransform W p z = 1 from sub_eq_zero.trans eq_comm,
        ← hW₁_eig_iff]
      exact (hasNonzeroEigenvalues_iff.mp hW₁_eig z hne0).trans
        (exists_congr fun k ↦ by rw [Complex.ofReal_pow])
    · intro k
      have hderivF := hasDerivAt_cauchySeries_at_mu hinter hlam (fun n ↦ (hw_pos n).le) hw_sum
        hF_ser k
      have hderivΦ := HasDerivAt.const_sub (1 : ℂ) hderivF
      dsimp only [Φ₁]; rw [hderivΦ.deriv, neg_ne_zero]
      let t : ℕ → ℝ := fun n ↦ w n / (lam n ^ 2 - μ k ^ 2) ^ 2
      have ht_nn : ∀ n : ℕ, 0 ≤ t n := fun n ↦ div_nonneg (hw_pos n).le (sq_nonneg _)
      have ht_pos : 0 < t 0 := div_pos (hw_pos 0)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (hinter.sq_lam_ne_sq_mu 0 k)))
      have ht_sum : Summable t := by
        let z₀ : ℂ := ((μ k ^ 2 : ℝ) : ℂ)
        obtain ⟨hr, hle⟩ :=
          infDist_borgSpectrumSet_pos_and_le hlam (sq_mu_notMem_borgSpectrumSet hinter k)
        let r : ℝ := Metric.infDist z₀ (borgSpectrumSet lam)
        refine Summable.of_nonneg_of_le ht_nn (fun n ↦ ?_) (hw_sum.div_const (r ^ 2))
        have hnr : r ^ 2 ≤ (lam n ^ 2 - μ k ^ 2) ^ 2 := by
          have h1 := hle n
          rw [← Complex.ofReal_pow (lam n) 2, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at h1
          simpa only [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_pos hr])
        exact div_le_div_of_nonneg_left (hw_pos n).le (sq_pos_of_pos hr) hnr
      have hre_pos : 0 < (∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - (μ k ^ 2 : ℂ)) ^ 2).re := by
        have hcast : (∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - (μ k ^ 2 : ℂ)) ^ 2) =
            ((∑' n : ℕ, t n : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by dsimp [t]; push_cast; rfl
        rw [hcast, Complex.ofReal_re]
        exact ht_pos.trans_le (ht_sum.le_tsum 0 fun _ _ ↦ ht_nn _)
      intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    · simpa only [Φ₁, sub_zero] using
        tendsto_const_nhds.sub (tendsto_operatorCauchyTransform_cobounded W p)
    · have hher := isHerglotzUpperHalfPlane_operatorCauchyTransform hW_sa p
      rw [isHerglotzUpperHalfPlane_iff] at hher ⊢
      refine ⟨(hher.1.sub (differentiableOn_const 1)).congr fun z _ ↦ by dsimp [Φ₁]; ring,
        fun z hz ↦ ?_⟩
      simpa [Φ₁] using hher.2 z hz
    · intro z hz; dsimp only [Φ₁]; rw [Complex.sub_im, Complex.one_im, zero_sub, neg_lt_zero]
      exact im_operatorCauchyTransform_pos hW_sa hp_ne hz
  intro z hz
  have hphi := eq_borgPhi_of_hasBorgPhiProperties hinter hlam hΦ₁ z hz
  change 1 - operatorCauchyTransform W p z = borgPhi lam μ z at hphi
  linear_combination -hphi

/-- For any Borg triple `(W, W₁, p)` and eigenvector Hilbert basis `b` of `W`,
`‖⟪b k, p⟫_ℂ‖ ^ 2 = borgWeight lam μ k` for every `k : ℕ`. -/
theorem norm_inner_eigenvector_sq_eq_borgWeight {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2))
    (b : HilbertBasis ℕ ℂ H) (hb : ∀ n : ℕ, W (b n) = ((lam n ^ 2 : ℝ) : ℂ) • b n) (k : ℕ) :
    ‖⟪b k, p⟫_ℂ‖ ^ 2 = borgWeight lam μ k := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  have hspec : spectrum ℂ W = borgSpectrumSet lam :=
    spectrum_eq_borgSpectrumSet_of_borgTriple hW_comp hW_eig.hasNonzeroEigenvalues
      hinter.lam_ne_zero hlam
  let w : ℕ → ℝ := fun n ↦ ‖⟪b n, p⟫_ℂ‖ ^ 2
  have hF_ser : ∀ z ∈ (borgSpectrumSet lam)ᶜ,
      operatorCauchyTransform W p z = ∑' n : ℕ, (w n : ℂ) / ((lam n ^ 2 : ℂ) - z) := fun z hz ↦
    operatorCauchyTransform_eq_tsum_of_hilbertBasis hW_sa b hb (by rwa [hspec])
  have hres₁ := tendsto_sub_mul_cauchySeries hinter (fun n ↦ sq_nonneg _)
    (b.orthonormal.inner_products_summable p) hF_ser k
  have hres₂ := tendsto_sub_mul_one_sub_borgPhi hinter hlam k
  have hcongr :
      (fun z : ℂ ↦ ((lam k ^ 2 : ℂ) - z) * operatorCauchyTransform W p z) =ᶠ[𝓝[≠] (lam k ^ 2 : ℂ)]
        fun z : ℂ ↦ ((lam k ^ 2 : ℂ) - z) * (1 - borgPhi lam μ z) := by
    obtain ⟨r, hr, hiso⟩ := exists_ball_borgSpectrumSet_isolates hinter k
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
      self_mem_nhdsWithin] with z hzb hzne
    rw [operatorCauchyTransform_eq_one_sub_borgPhi hinter hlam hW_pos hW_comp hW_ker hW_eig
      hW₁_eq hW₁_eig z (hiso z hzb hzne)]
  exact Complex.ofReal_injective (tendsto_nhds_unique (hres₁.congr' hcongr) hres₂)

/-- Any Borg triple `(W, W₁, p)` automatically has `IsSelfAdjoint W₁`, `IsCompactOperator W₁`,
`HasSimpleNonzeroEigenvalues W₁ (fun k ↦ μ k ^ 2)`, and `finrank (ker W₁) ≤ 1`. -/
theorem hasSimpleNonzeroEigenvalues_and_finrank_ker_le_one_of_borgTriple
    {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    IsSelfAdjoint W₁ ∧ IsCompactOperator W₁ ∧
      HasSimpleNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2) ∧
      Module.finrank ℂ (LinearMap.ker (W₁ : H →ₗ[ℂ] H)) ≤ 1 := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  have hspec : spectrum ℂ W = borgSpectrumSet lam :=
    spectrum_eq_borgSpectrumSet_of_borgTriple hW_comp hW_eig.hasNonzeroEigenvalues
      hinter.lam_ne_zero hlam
  refine ⟨hW₁_eq ▸ hW_sa.sub (isSelfAdjoint_rankOne_self p),
    hW₁_eq ▸ hW_comp.sub (isCompactOperator_rankOne_self p),
    hasSimpleNonzeroEigenvalues_iff.mpr ⟨hW₁_eig, fun z hz heig ↦ ?_⟩,
    hW₁_eq ▸ finrank_ker_sub_rankOne_le_one p hW_ker⟩
  obtain ⟨k, rfl⟩ := (hasNonzeroEigenvalues_iff.mp hW₁_eig z hz).mp heig
  have hk_not : ((μ k ^ 2 : ℝ) : ℂ) ∉ spectrum ℂ W := by
    rw [hspec]; exact sq_mu_notMem_borgSpectrumSet hinter k
  rw [hW₁_eq] at heig ⊢
  exact finrank_eigenspace_sub_rankOne_eq_one_of_notMem_spectrum hk_not heig

/-- Any Borg triple `(W, W₁, p)` automatically satisfies `0 ≤ W₁` in the Loewner order. -/
theorem nonneg_sub_rankOne_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) : 0 ≤ W₁ := by
  obtain ⟨hW₁_sa, hW₁_comp, _, _⟩ :=
    hasSimpleNonzeroEigenvalues_and_finrank_ker_le_one_of_borgTriple
      hinter hlam hW_pos hW_comp hW_ker hW_eig hW₁_eq hW₁_eig
  rw [nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]; intro x
  have him0 : (⟪W₁ x, x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
    rw [inner_conj_symm]; nth_rw 1 [← hW₁_sa.adjoint_eq]; exact adjoint_inner_right W₁ x x
  refine ⟨Complex.ext rfl (by simp [him0]), ?_⟩
  obtain ⟨s, b, nu, hb_coe, hnu⟩ :=
    IsStarNormal.exists_hilbertBasis_forall_hasEigenvector hW₁_sa.isStarNormal hW₁_comp
  have hnu_nn : ∀ i : s, 0 ≤ (nu i).re ∧ (nu i).im = 0 := fun i ↦ by
    by_cases hi0 : nu i = 0
    · simp [hi0]
    · obtain ⟨k, hk⟩ := (hasNonzeroEigenvalues_iff.mp hW₁_eig _ hi0).mp
        (Module.End.hasEigenvalue_of_hasEigenvector (hnu i))
      rw [hk, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨sq_nonneg _, rfl⟩
  have hhs : HasSum (fun i : s ↦ nu i * ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪W₁ x, x⟫_ℂ := by
    have hs := b.hasSum_inner_mul_inner (W₁ x) x
    refine hs.congr_fun fun i ↦ ?_
    have hbi : W₁ (b i) = nu i • b i := by rw [congrFun hb_coe i]; exact (hnu i).apply_eq_smul
    nth_rw 1 [← hW₁_sa.adjoint_eq]
    rw [adjoint_inner_left W₁, hbi, inner_smul_right, mul_assoc, ← inner_conj_symm x (b i),
      Complex.conj_mul', Complex.ofReal_pow]
  rw [← hhs.tsum_eq, RCLike.re_to_complex, Complex.re_tsum hhs.summable]
  refine tsum_nonneg fun i ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hnu_nn i).1 (sq_nonneg _)

/-- In any Borg triple `(W, W₁, p)`, the perturbation vector `p` is cyclic for `W`. -/
theorem isCyclicVector_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ)
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) : IsCyclicVector W p := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  obtain ⟨b, hb⟩ := exists_hilbertBasis_eigenvector_sq hW_sa hW_comp hW_ker
    hinter.injective_sq_lam hinter.lam_ne_zero hW_eig
  have hpow : ∀ (n k : ℕ), (W ^ n) (b k) = (((lam k ^ 2) ^ n : ℝ) : ℂ) • b k := fun n k ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hb k, smul_smul]
      congr 1; push_cast; ring
  have hpb_ne : ∀ k : ℕ, ⟪p, b k⟫_ℂ ≠ 0 := fun k h0 ↦
    inner_eigenvector_ne_zero_of_rankOne hW₁_eq hW₁_eig hinter (b.orthonormal.ne_zero k) (hb k)
      (inner_eq_zero_symm.mp h0)
  rw [isCyclicVector_iff_forall_inner_eq_zero]; intro x hx
  have hsum_g : Summable (fun i : ℕ ↦ ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (((b.orthonormal.inner_products_summable p).add
        (b.orthonormal.inner_products_summable x)).div_const 2)
    rw [norm_mul, ← inner_conj_symm p (b i), RCLike.norm_conj]
    linarith [sq_nonneg (‖⟪b i, p⟫_ℂ‖ - ‖⟪b i, x⟫_ℂ‖)]
  have hmain : ∀ k : ℕ, ⟪b k, x⟫_ℂ = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let r : ℝ := lam (k + 1) ^ 2 / lam k ^ 2
      have hlamk_pos : 0 < lam k ^ 2 := hinter.sq_lam_pos k
      have hr_nonneg : 0 ≤ r := div_nonneg (sq_nonneg _) hlamk_pos.le
      have hr_lt_one : r < 1 :=
        (div_lt_one hlamk_pos).mpr (hinter.strictAnti_sq_lam (Nat.lt_succ_self k))
      let M : ℝ := ∑' i : ℕ, ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖
      have hbound_n : ∀ n : ℕ, ‖⟪p, b k⟫_ℂ * ⟪b k, x⟫_ℂ‖ ≤ r ^ n * M := fun n ↦ by
        have hhs0 : HasSum (fun i : ℕ ↦ ⟪(W ^ n) p, b i⟫_ℂ * ⟪b i, x⟫_ℂ) 0 := by
          have h := b.hasSum_inner_mul_inner ((W ^ n) p) x; rwa [hx n] at h
        have hhs_sc : HasSum (fun i : ℕ ↦
            (((lam i ^ 2 / lam k ^ 2) ^ n : ℝ) : ℂ) * (⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) 0 := by
          have h1 := hhs0.mul_left ((((lam k ^ 2) ^ n)⁻¹ : ℝ) : ℂ)
          rw [mul_zero] at h1; refine h1.congr_fun fun i ↦ ?_
          rw [← adjoint_inner_right (W ^ n), (hW_sa.pow n).adjoint_eq, hpow n i, inner_smul_right]
          simp only [div_pow, Complex.ofReal_div, Complex.ofReal_inv]; ring
        classical
        let f : ℕ → ℂ := fun i ↦ (((lam i ^ 2 / lam k ^ 2) ^ n : ℝ) : ℂ) * (⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ)
        have hfk : f k = ⟪p, b k⟫_ℂ * ⟪b k, x⟫_ℂ := by
          simp only [f, div_self hlamk_pos.ne', one_pow, Complex.ofReal_one, one_mul]
        let f_tail : ℕ → ℂ := fun i ↦ f i - if i = k then f k else 0
        have hhs_tail : HasSum f_tail (-f k) := by
          simpa only [zero_sub] using hhs_sc.sub (hasSum_ite_eq k (f k))
        have htail_le : ∀ i : ℕ, ‖f_tail i‖ ≤ r ^ n * ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖ := fun i ↦ by
          by_cases hik : i = k
          · subst hik; simp only [f_tail, ↓reduceIte, sub_self, norm_zero]
            exact mul_nonneg (pow_nonneg hr_nonneg n) (norm_nonneg _)
          · simp only [f_tail, ite_eq_right_iff.mpr (fun h ↦ absurd h hik), sub_zero, f,
              norm_mul, Complex.norm_real]
            rcases lt_trichotomy i k with hlt | heq | hgt
            · rw [ih i hlt, norm_zero, mul_zero, mul_zero, mul_zero]
            · exact absurd heq hik
            · have hle_r : lam i ^ 2 / lam k ^ 2 ≤ r := div_le_div_of_nonneg_right
                (hinter.strictAnti_sq_lam.antitone (Nat.succ_le_of_lt hgt)) hlamk_pos.le
              have hnn : 0 ≤ lam i ^ 2 / lam k ^ 2 := div_nonneg (sq_nonneg _) hlamk_pos.le
              rw [Real.norm_of_nonneg (pow_nonneg hnn n)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle_r n)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hsum_tail_norm : Summable (fun i : ℕ ↦ ‖f_tail i‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le (hsum_g.mul_left (r ^ n))
        calc ‖⟪p, b k⟫_ℂ * ⟪b k, x⟫_ℂ‖ = ‖∑' i : ℕ, f_tail i‖ := by
              rw [← hfk, ← norm_neg, hhs_tail.tsum_eq]
          _ ≤ ∑' i : ℕ, ‖f_tail i‖ := norm_tsum_le_tsum_norm hsum_tail_norm
          _ ≤ ∑' i : ℕ, r ^ n * ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖ :=
              hsum_tail_norm.tsum_le_tsum htail_le (hsum_g.mul_left (r ^ n))
          _ = r ^ n * M := tsum_mul_left
      have hlim_rhs : Tendsto (fun n : ℕ ↦ r ^ n * M) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const M
      have hle0 : ‖⟪p, b k⟫_ℂ * ⟪b k, x⟫_ℂ‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hbound_n)
      exact (mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))).resolve_left
        (hpb_ne k)
  exact inner_self_eq_zero.mp <| (b.hasSum_inner_mul_inner x x).unique <| by
    convert hasSum_zero (α := ℂ) (β := ℕ) with i; rw [hmain i, mul_zero]

/-- Any Borg triple `(W, W₁, p)` on `H` is unitarily equivalent to the canonical `ℓ²` triple
`(borgDiagOp lam ..., borgPerturbedOp lam μ hinter, borgVector lam μ hinter)`. -/
theorem areTriplesUnitarilyEquivalent_borgModel {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    AreTriplesUnitarilyEquivalent W W₁ p
      (borgDiagOp lam hinter.strictAnti_sq_lam.antitone) (borgPerturbedOp lam μ hinter)
      (borgVector lam μ hinter) := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  obtain ⟨b₀, hb₀⟩ := exists_hilbertBasis_eigenvector_sq hW_sa hW_comp hW_ker
    hinter.injective_sq_lam hinter.lam_ne_zero hW_eig
  have hnorm_eq : ∀ n : ℕ, ‖⟪b₀ n, p⟫_ℂ‖ = Real.sqrt (borgWeight lam μ n) := fun n ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_inner_eigenvector_sq_eq_borgWeight hinter hlam
      hW_pos hW_comp hW_ker hW_eig hW₁_eq hW₁_eig b₀ hb₀ n]
  have hbp_ne : ∀ n : ℕ, ⟪b₀ n, p⟫_ℂ ≠ 0 := fun n h0 ↦
    (Real.sqrt_pos.mpr (borgWeight_pos hinter n)).ne' (by simpa [h0] using (hnorm_eq n).symm)
  let α : ℕ → ℂ := fun n ↦ ⟪b₀ n, p⟫_ℂ / (‖⟪b₀ n, p⟫_ℂ‖ : ℂ)
  have hα_norm : ∀ n : ℕ, ‖α n‖ = 1 := fun n ↦ by
    dsimp [α]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hbp_ne n))]
  let v : ℕ → H := fun n ↦ α n • b₀ n
  have hv_ortho : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j ↦ by
    simp only [v, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b₀.orthonormal i j]
    split_ifs with hij
    · subst hij; rw [mul_one, mul_comm, Complex.conj_mul', hα_norm i]; norm_num
    · simp
  have hv_sp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    have h0 : ∀ n : ℕ, ⟪b₀ n, x⟫_ℂ = 0 := fun n ↦ by
      have hvn := (Submodule.mem_orthogonal _ _).mp hx (v n) (Submodule.subset_span ⟨n, rfl⟩)
      simp only [v, inner_smul_left] at hvn
      exact (mul_eq_zero.mp hvn).resolve_left
        ((map_ne_zero _).mpr (norm_ne_zero_iff.mp (by rw [hα_norm n]; exact one_ne_zero)))
    exact inner_self_eq_zero.mp <| (b₀.hasSum_inner_mul_inner x x).unique <| by
      convert hasSum_zero (α := ℂ) (β := ℕ) with n; rw [h0 n, mul_zero]
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_sp
  have hb_coe : ∀ n : ℕ, b n = α n • b₀ n := fun n ↦
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_sp) n
  have hWb : ∀ n : ℕ, W (b n) = ((lam n ^ 2 : ℝ) : ℂ) • b n := fun n ↦ by
    rw [hb_coe n, map_smul, hb₀ n, smul_comm]
  let U : H ≃ₗᵢ[ℂ] ℓ² := b.repr
  have hUp : borgVector lam μ hinter = U p := by
    ext n; rw [borgVector_apply, HilbertBasis.repr_apply_apply, hb_coe n, inner_smul_left]
    simp only [α, map_div₀, Complex.conj_ofReal]
    have hne := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hbp_ne n))
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne, hnorm_eq n]
  have hUW : borgDiagOp lam hinter.strictAnti_sq_lam.antitone =
      (U : H →L[ℂ] ℓ²) ∘L W ∘L (U.symm : ℓ² →L[ℂ] H) := by
    refine ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun n ↦ ?_)
    rw [borgDiagOp_apply, comp_apply, comp_apply]
    change ((lam n ^ 2 : ℝ) : ℂ) * y n = U (W (U.symm y)) n
    rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left W, hW_sa.adjoint_eq, hWb n,
      inner_smul_left, Complex.conj_ofReal, ← HilbertBasis.repr_apply_apply]
    change ((lam n ^ 2 : ℝ) : ℂ) * y n = ((lam n ^ 2 : ℝ) : ℂ) * U (U.symm y) n
    rw [U.apply_symm_apply]
  have hUW₁ : borgPerturbedOp lam μ hinter =
      (U : H →L[ℂ] ℓ²) ∘L W₁ ∘L (U.symm : ℓ² →L[ℂ] H) := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hUp_clm : (U : H →L[ℂ] ℓ²) p = borgVector lam μ hinter := hUp.symm
    have hin : ⟪p, (U.symm : ℓ² →L[ℂ] H) y⟫_ℂ = ⟪borgVector lam μ hinter, y⟫_ℂ := by
      change ⟪p, U.symm y⟫_ℂ = ⟪borgVector lam μ hinter, y⟫_ℂ
      rw [hUp, ← U.inner_map_map p (U.symm y), U.apply_symm_apply]
    rw [borgPerturbedOp_apply, hW₁_eq, comp_apply, comp_apply, sub_apply, map_sub,
      InnerProductSpace.rankOne_apply, map_smul, hUp_clm, hin]
    change borgDiagOp lam _ y - _ = ((U : H →L[ℂ] ℓ²) ∘L W ∘L (U.symm : ℓ² →L[ℂ] H)) y - _
    rw [← hUW]
  exact areTriplesUnitarilyEquivalent_iff.mpr ⟨U, hUW, hUW₁, hUp⟩

/-- **Universe-polymorphic uniqueness in the Abstract Borg Theorem.** Any two Borg triples
`(W, W₁, p)` on `H : Type u` and `(W', W₁', p')` on `H' : Type v` with the same intertwining
spectral data `(lam, μ)` tending to `0` are unitarily equivalent. -/
theorem areTriplesUnitarilyEquivalent_of_borgTriple {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {W W₁ : H →L[ℂ] H} {p : H}
    {W' W₁' : H' →L[ℂ] H'} {p' : H'} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2))
    (hW'_pos : 0 ≤ W') (hW'_comp : IsCompactOperator W')
    (hW'_ker : LinearMap.ker (W' : H' →ₗ[ℂ] H') = ⊥)
    (hW'_eig : HasSimpleNonzeroEigenvalues W' (fun k : ℕ ↦ lam k ^ 2))
    (hW₁'_eq : W₁' = W' - InnerProductSpace.rankOne ℂ p' p')
    (hW₁'_eig : HasNonzeroEigenvalues W₁' (fun k : ℕ ↦ μ k ^ 2)) :
    AreTriplesUnitarilyEquivalent W W₁ p W' W₁' p' :=
  (areTriplesUnitarilyEquivalent_borgModel hinter hlam hW_pos hW_comp hW_ker hW_eig hW₁_eq
    hW₁_eig).trans (areTriplesUnitarilyEquivalent_borgModel hinter hlam hW'_pos hW'_comp hW'_ker
    hW'_eig hW₁'_eq hW₁'_eig).symm

private lemma posSqrt_apply_of_sq_eigenspace_borg {W : H →L[ℂ] H} (hW_pos : 0 ≤ W) {s : ℝ}
    (hs : 0 ≤ s) {x : H} (hx : W x = ((s ^ 2 : ℝ) : ℂ) • x) : W.posSqrt x = (s : ℂ) • x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hx0 : x ∈ W.ker := by simpa [LinearMap.mem_ker] using hx
    rw [← ker_posSqrt hW_pos] at hx0; simpa using hx0
  · let y : H := W.posSqrt x - (s : ℂ) • x
    have hy_eig : W.posSqrt y = -((s : ℂ) • y) := eq_neg_of_add_eq_zero_left <| by
      rw [show y = W.posSqrt x - (s : ℂ) • x from rfl, map_sub, map_smul,
        posSqrt_posSqrt_apply hW_pos, smul_sub, smul_smul, ← Complex.ofReal_mul, ← sq, hx]; abel
    have hin : RCLike.re ⟪W.posSqrt y, y⟫_ℂ = -(s * ‖y‖ ^ 2) := by
      rw [hy_eig, inner_neg_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, sq, ← Complex.ofReal_mul]; simp [sq]
    have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm
      (by nlinarith [(isPositive_posSqrt W).re_inner_nonneg_left y, sq_nonneg ‖y‖]) (sq_nonneg ‖y‖)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0))

/-- In any Borg triple `(W, W₁, p)` on `H`, `p` always lies in `range W.posSqrt` with unique
preimage `q₀` satisfying `‖q₀‖² = ∑' n, borgWeight lam μ n / lam n ^ 2 ≤ 1`. -/
theorem exists_posSqrt_apply_eq_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    ∃! q₀ : H, W.posSqrt q₀ = p ∧
      ‖q₀‖ ^ 2 = ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 ∧ ‖q₀‖ ≤ 1 := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  obtain ⟨b, hb⟩ := exists_hilbertBasis_eigenvector_sq hW_sa hW_comp hW_ker
    hinter.injective_sq_lam hinter.lam_ne_zero hW_eig
  have hwt : ∀ n : ℕ, ‖⟪b n, p⟫_ℂ‖ ^ 2 = borgWeight lam μ n :=
    norm_inner_eigenvector_sq_eq_borgWeight hinter hlam hW_pos hW_comp hW_ker hW_eig hW₁_eq
      hW₁_eig b hb
  let f : ℕ → ℂ := fun n ↦ ⟪b n, p⟫_ℂ / ((|lam n| : ℝ) : ℂ)
  have hfnorm : ∀ n : ℕ, ‖f n‖ ^ 2 = borgWeight lam μ n / lam n ^ 2 := fun n ↦ by
    dsimp [f]; rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_abs, sq_abs, hwt n]
  have hf_mem : Memℓp f 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    simpa only [h2, Real.rpow_two, hfnorm] using summable_borgWeight_div_sq_lam hinter
  let q₀ : H := b.repr.symm ⟨f, hf_mem⟩
  have hsqrt_b (n : ℕ) : W.posSqrt (b n) = ((|lam n| : ℝ) : ℂ) • b n :=
    posSqrt_apply_of_sq_eigenspace_borg hW_pos (abs_nonneg (lam n)) <| by
      rw [sq_abs]; exact hb n
  have hq₀_eq : W.posSqrt q₀ = p := b.repr.injective <| lp.ext (funext fun n ↦ by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      ← adjoint_inner_left W.posSqrt, adjoint_posSqrt, hsqrt_b n, inner_smul_left,
      Complex.conj_ofReal, ← HilbertBasis.repr_apply_apply]
    change ((|lam n| : ℝ) : ℂ) * (b.repr (b.repr.symm ⟨f, hf_mem⟩) n) = ⟪b n, p⟫_ℂ
    rw [b.repr.apply_symm_apply]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (abs_pos.mpr (hinter.lam_ne_zero n)).ne'))
  have hq₀_sq : ‖q₀‖ ^ 2 = ∑' n : ℕ, borgWeight lam μ n / lam n ^ 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (⟨f, hf_mem⟩ : ℓ²)
    rw [h2, Real.rpow_two] at hn; simp_rw [Real.rpow_two, hfnorm] at hn
    dsimp only [q₀]; rw [b.repr.symm.norm_map]; exact hn
  have hq₀_le : ‖q₀‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg q₀)).mp
    (hq₀_sq.symm ▸ tsum_borgWeight_div_sq_lam_le_one hinter)
  refine ⟨q₀, ⟨hq₀_eq, hq₀_sq, hq₀_le⟩, fun q' ⟨hq', _, _⟩ ↦ ?_⟩
  have hker_s : LinearMap.ker (W.posSqrt : H →ₗ[ℂ] H) = ⊥ := by rwa [ker_posSqrt hW_pos]
  exact (LinearMap.ker_eq_bot.mp hker_s) (hq'.trans hq₀_eq.symm)

/-- First trivial-kernel characterization in the Abstract Borg Theorem:
`‖W^{-1/2} p‖ = 1` holds iff `∑_{j=0}^∞ (1 - μ_j^2 / λ_j^2) = ∞`. -/
theorem exists_posSqrt_apply_eq_norm_one_iff_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H}
    {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    (∃ q₀ : H, W.posSqrt q₀ = p ∧ ‖q₀‖ = 1) ↔
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop := by
  obtain ⟨q₀, ⟨hq₀_eq, hq₀_sq, _⟩, hq₀_uniq⟩ := exists_posSqrt_apply_eq_of_borgTriple hinter hlam
    hW_pos hW_comp hW_ker hW_eig hW₁_eq hW₁_eig
  rw [← tsum_borgWeight_div_sq_lam_eq_one_iff hinter hlam]
  refine ⟨fun ⟨q, hq, hqn⟩ ↦ ?_, fun hsum1 ↦ ⟨q₀, hq₀_eq, ?_⟩⟩
  · have hqq₀ : q = q₀ := by
      have hker_s : LinearMap.ker (W.posSqrt : H →ₗ[ℂ] H) = ⊥ := by rwa [ker_posSqrt hW_pos]
      exact (LinearMap.ker_eq_bot.mp hker_s) (hq.trans hq₀_eq.symm)
    rw [← hq₀_sq, ← hqq₀, hqn, one_pow]
  · exact (sq_eq_sq₀ (norm_nonneg q₀) zero_le_one).mp (by simpa using hq₀_sq.trans hsum1)

/-- Spectral characterization of `p ∈ range W`: `p ∈ ran W` iff `∑ a_n / λ_n^4 < ∞`. -/
theorem mem_range_iff_summable_borgWeight_div_pow_four_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H}
    {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2)) :
    p ∈ LinearMap.range (W : H →ₗ[ℂ] H) ↔
      Summable (fun n : ℕ ↦ borgWeight lam μ n / lam n ^ 4) := by
  have hW_sa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW_pos).isSelfAdjoint
  obtain ⟨b, hb⟩ := exists_hilbertBasis_eigenvector_sq hW_sa hW_comp hW_ker
    hinter.injective_sq_lam hinter.lam_ne_zero hW_eig
  have hwt : ∀ n : ℕ, ‖⟪b n, p⟫_ℂ‖ ^ 2 = borgWeight lam μ n :=
    norm_inner_eigenvector_sq_eq_borgWeight hinter hlam hW_pos hW_comp hW_ker hW_eig hW₁_eq
      hW₁_eig b hb
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hsum4 ↦ ?_⟩
  · change W f = p at hf
    have hcoord (n : ℕ) : ⟪b n, f⟫_ℂ = ⟪b n, p⟫_ℂ / ((lam n ^ 2 : ℝ) : ℂ) := by
      refine eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (hinter.sq_lam_pos n).ne') ?_
      rw [mul_comm, ← Complex.conj_ofReal (lam n ^ 2), ← inner_smul_left, ← hb n]
      nth_rw 1 [← hW_sa.adjoint_eq]; rw [adjoint_inner_left W]
      exact congrArg (fun w ↦ ⟪b n, w⟫_ℂ) hf
    have hnorm4 (n : ℕ) : ‖⟪b n, f⟫_ℂ‖ ^ 2 = borgWeight lam μ n / lam n ^ 4 := by
      rw [hcoord n, norm_div, div_pow, hwt n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simpa only [hnorm4] using b.orthonormal.inner_products_summable f
  · let g : ℕ → ℂ := fun n ↦ ⟪b n, p⟫_ℂ / ((lam n ^ 2 : ℝ) : ℂ)
    have hgnorm (n : ℕ) : ‖g n‖ ^ 2 = borgWeight lam μ n / lam n ^ 4 := by
      dsimp [g]; rw [norm_div, div_pow, hwt n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hg_mem : Memℓp g 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      simpa only [h2, Real.rpow_two, hgnorm] using hsum4
    let f : H := b.repr.symm ⟨g, hg_mem⟩
    refine ⟨f, b.repr.injective <| lp.ext (funext fun n ↦ ?_)⟩
    change b.repr (W f) n = b.repr p n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← adjoint_inner_left W,
      hW_sa.adjoint_eq, hb n, inner_smul_left, Complex.conj_ofReal, ← HilbertBasis.repr_apply_apply]
    change ((lam n ^ 2 : ℝ) : ℂ) * b.repr (b.repr.symm ⟨g, hg_mem⟩) n = ⟪b n, p⟫_ℂ
    rw [b.repr.apply_symm_apply]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hinter.sq_lam_pos n).ne')

/-- Second trivial-kernel characterization in the Abstract Borg Theorem: assuming
`∑_{j=0}^∞ (1 - μ_j^2 / λ_j^2) = ∞`, `p ∉ ran W` (`‖W⁻¹ p‖ = ∞`) holds iff
`∑_{j=0}^∞ (μ_j^2 / λ_{j+1}^2 - 1) = ∞`. -/
theorem notMem_range_iff_of_borgTriple {W W₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    (hW_pos : 0 ≤ W) (hW_comp : IsCompactOperator W)
    (hW_ker : LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥)
    (hW_eig : HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2))
    (hW₁_eq : W₁ = W - InnerProductSpace.rankOne ℂ p p)
    (hW₁_eig : HasNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2))
    (hker1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop) :
    p ∉ LinearMap.range (W : H →ₗ[ℂ] H) ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1)) atTop atTop := by
  rw [mem_range_iff_summable_borgWeight_div_pow_four_of_borgTriple hinter hlam hW_pos hW_comp
    hW_ker hW_eig hW₁_eq hW₁_eig]
  exact not_summable_borgWeight_div_pow_four_iff hinter hlam hker1

end UniquenessAndCriteria

/-- **Existence of a canonical Borg triple on `ℓ²(ℕ, ℂ)`** with all spectral, compactness,
positivity, and simplicity properties (Theorem 4.1(1)–(2)). -/
theorem exists_borgTriple {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    ∃ (W W₁ : ℓ² →L[ℂ] ℓ²) (p : ℓ²),
      0 ≤ W ∧ IsSelfAdjoint W ∧ LinearMap.ker (W : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ∧
      IsCompactOperator W ∧ HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2) ∧
      W₁ = W - InnerProductSpace.rankOne ℂ p p ∧ 0 ≤ W₁ ∧ IsSelfAdjoint W₁ ∧
      IsCompactOperator W₁ ∧ HasSimpleNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2) ∧
      Module.finrank ℂ (LinearMap.ker (W₁ : ℓ² →ₗ[ℂ] ℓ²)) ≤ 1 := by
  let W₀ := borgDiagOp lam hinter.strictAnti_sq_lam.antitone
  let p₀ := borgVector lam μ hinter
  let W₁₀ := borgPerturbedOp lam μ hinter
  obtain ⟨hsa₁, hcomp₁, heig₁, hker₁⟩ := hasSimpleNonzeroEigenvalues_borgPerturbedOp hinter hlam
  have hpos₀ : 0 ≤ W₀ := nonneg_borgDiagOp lam _
  have hcomp₀ : IsCompactOperator W₀ := isCompactOperator_borgDiagOp _ hlam
  have hker₀ : LinearMap.ker (W₀ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ :=
    ker_borgDiagOp_eq_bot _ hinter.lam_ne_zero
  have heig₀ : HasSimpleNonzeroEigenvalues W₀ (fun k : ℕ ↦ lam k ^ 2) :=
    hasSimpleNonzeroEigenvalues_borgDiagOp _ hinter.injective_sq_lam
  have hpos₁ : 0 ≤ W₁₀ := nonneg_sub_rankOne_of_borgTriple hinter hlam hpos₀ hcomp₀ hker₀ heig₀
    (borgPerturbedOp_def lam μ hinter) heig₁.hasNonzeroEigenvalues
  exact ⟨W₀, W₁₀, p₀, hpos₀, isSelfAdjoint_borgDiagOp lam _, hker₀, hcomp₀, heig₀,
    borgPerturbedOp_def lam μ hinter, hpos₁, hsa₁, hcomp₁, heig₁, hker₁⟩

/-- **Abstract Borg's Theorem (Theorem 4.1, ).** Given intertwining squares
`lam ^ 2`, `μ ^ 2` with `lam k ^ 2 → 0`, there exists a Borg triple `(W, W₁, p)` on `ℓ²` (unique
up to unitary equivalence across arbitrary Hilbert spaces `H : Type u`), any realization on
`H : Type u` has simple eigenvalues (with `dim ker W₁ ≤ 1`) and `0 ≤ W₁`, and the two
trivial-kernel characterizations hold for it. -/
theorem abstract_borg_theorem {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    ∃ (W W₁ : ℓ² →L[ℂ] ℓ²) (p : ℓ²),
      (0 ≤ W ∧ IsSelfAdjoint W ∧ LinearMap.ker (W : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ∧
        IsCompactOperator W ∧ HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2) ∧
        W₁ = W - InnerProductSpace.rankOne ℂ p p ∧ 0 ≤ W₁ ∧ IsSelfAdjoint W₁ ∧
        IsCompactOperator W₁ ∧ HasSimpleNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2) ∧
        Module.finrank ℂ (LinearMap.ker (W₁ : ℓ² →ₗ[ℂ] ℓ²)) ≤ 1) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {W' W₁' : H →L[ℂ] H} {p' : H},
        0 ≤ W' → IsCompactOperator W' → LinearMap.ker (W' : H →ₗ[ℂ] H) = ⊥ →
        HasSimpleNonzeroEigenvalues W' (fun k : ℕ ↦ lam k ^ 2) →
        W₁' = W' - InnerProductSpace.rankOne ℂ p' p' →
        HasNonzeroEigenvalues W₁' (fun k : ℕ ↦ μ k ^ 2) →
        AreTriplesUnitarilyEquivalent W W₁ p W' W₁' p' ∧
        (0 ≤ W₁' ∧ IsSelfAdjoint W₁' ∧ IsCompactOperator W₁' ∧
          HasSimpleNonzeroEigenvalues W₁' (fun k : ℕ ↦ μ k ^ 2) ∧
          Module.finrank ℂ (LinearMap.ker (W₁' : H →ₗ[ℂ] H)) ≤ 1) ∧
        ((∃ q₀ : H, W'.posSqrt q₀ = p' ∧ ‖q₀‖ = 1) ↔
          Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop) ∧
        (Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop →
          (p' ∉ LinearMap.range (W' : H →ₗ[ℂ] H) ↔
            Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (μ k ^ 2 / lam (k + 1) ^ 2 - 1))
              atTop atTop))) := by
  obtain ⟨W, W₁, p, hpos, hsa, hker, hcomp, heig, hdiff, hpos₁, hsa₁, hcomp₁, heig₁, hker₁⟩ :=
    exists_borgTriple hinter hlam
  refine ⟨W, W₁, p, ⟨hpos, hsa, hker, hcomp, heig, hdiff, hpos₁, hsa₁, hcomp₁, heig₁, hker₁⟩, ?_⟩
  intro H _ _ _ W' W₁' p' hpos' hcomp' hker' heig' hdiff' heig₁'
  obtain ⟨hsa₁', hcomp₁', heig₁_s', hker₁'⟩ :=
    hasSimpleNonzeroEigenvalues_and_finrank_ker_le_one_of_borgTriple hinter hlam hpos' hcomp' hker'
      heig' hdiff' heig₁'
  have hpos₁' := nonneg_sub_rankOne_of_borgTriple hinter hlam hpos' hcomp' hker' heig' hdiff' heig₁'
  exact ⟨areTriplesUnitarilyEquivalent_of_borgTriple hinter hlam hpos hcomp hker heig hdiff
      heig₁.hasNonzeroEigenvalues hpos' hcomp' hker' heig' hdiff' heig₁',
    ⟨hpos₁', hsa₁', hcomp₁', heig₁_s', hker₁'⟩,
    exists_posSqrt_apply_eq_norm_one_iff_of_borgTriple hinter hlam hpos' hcomp' hker' heig' hdiff'
      heig₁',
    notMem_range_iff_of_borgTriple hinter hlam hpos' hcomp' hker' heig' hdiff' heig₁'⟩

end Papers.arxiv_2203_10650

end
