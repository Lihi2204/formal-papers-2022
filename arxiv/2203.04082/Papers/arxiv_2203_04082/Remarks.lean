module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Zawalski, "A concise formula for
   the Hessian determinant of a function parameterising a quadratic hypersurface",
   arXiv:2203.04082 (v1), https://arxiv.org/abs/2203.04082. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04082.MainTheorem

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Remarks: Degenerate Locus, Even-Dimension Branch Independence, and Complex Case

Formalizes the three remarks following Theorem 1 in Bartłomiej Zawalski's paper
(`paper.tex`, lines 203–213):

1. **Singular locus and identical vanishing of `det H_y`** (Remark 1): if `det H_y` or `Δ_y`
   vanishes at some point of `Ω`, then `det (Q + Qᵀ) = 0`; provided `Δ_y` does not vanish
   identically on `Ω`, `det H_y` vanishes identically on `Ω`. Includes a concrete counterexample
   (`Q = 0`, `y(x) = sin x₀`) showing why `Δ_y ≢ 0` is required when `Q + Qᵀ = 0`.
2. **Branch-sign independence in even dimensions** (Remark 2): when `n` is even,
   `det (∓ H_y(x)) = det H_y(x)` regardless of the branch sign.
3. **Complex holomorphic analogue** (Remark 3): for a holomorphic function `y : Ω → ℂ` on an
   open set `Ω ⊆ ℂⁿ` satisfying `v(z)ᵀ Q v(z) = 0` (without conjugation),
   `det (-H_y(z)) * w ^ (n + 2) = -det (Q + Qᵀ)` where `w = 2 d y(z) + 2(bᵀ z + e)` satisfies
   `w ^ 2 = Δ_y(z)`.

## Main declarations

* `Papers.arxiv_2203_04082.det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero`:
  if `det H_y(x₀) = 0` or `Δ_y(x₀) = 0` at some `x₀ ∈ Ω`, then `det (Q + Qᵀ) = 0`.
* `Papers.arxiv_2203_04082.det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero`:
  under `Δ_y(x₁) ≠ 0` at some `x₁ ∈ Ω`, vanishing of `det H_y` or `Δ_y` at one point forces
  `det H_y ≡ 0` on `Ω`.
* `Papers.arxiv_2203_04082.exists_zero_discriminant_nonzero_hessian_det`: counterexample
  (`Q = 0`, `y(x) = sin x₀`) when `Δ_y ≡ 0` on `Ω`.
* `Papers.arxiv_2203_04082.det_neg_hessianMatrix_eq_of_even`,
  `det_branch_hessianMatrix_eq_of_even`: independence of the branch sign `∓` for even `n`.
* `Papers.arxiv_2203_04082.complex_det_hessianMatrix_mul_branch_pow`: complex holomorphic
  version of Theorem 1.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2203.04082v1`):
* Lines 203–205 (Remark 1): `det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero`,
  `det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero`,
  `exists_zero_discriminant_nonzero_hessian_det`.
* Lines 207–209 (Remark 2): `det_neg_hessianMatrix_eq_of_even`,
  `det_branch_hessianMatrix_eq_of_even`.
* Lines 211–213 (Remark 3): `complex_det_hessianMatrix_mul_branch_pow`.

## Formalization Notes

In Remark 1 (`paper.tex:203–205`), the text states without a non-degeneracy assumption that if
`Δ_y` vanishes identically then `Q` has rank one and `y` is affine with `|H_y| = 0`. When
`Q + Qᵀ = 0` (rank `0`), `Δ_y ≡ 0` holds for any `C²` function `y : Ω → ℝ` (for instance
`y(x) = sin x₀`), whose Hessian determinant `-sin x₀` does not vanish identically.
`det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero` includes the hypothesis
`∃ x₁ ∈ Ω, hypersurfaceDiscriminant Q x₁ ≠ 0`, and `exists_zero_discriminant_nonzero_hessian_det`
witnesses the `Q = 0` boundary case.
-/

public section

namespace Papers.arxiv_2203_04082

open Filter Matrix Set Topology

/-! ### 1. Remark 1: Singular Locus and Identical Vanishing of `det H_y` -/

section RemarkOne

/-- **Remark 1 (singularity of `Q + Qᵀ`)**: if `det H_y(x₀) = 0` or `Δ_y(x₀) = 0` at some point
`x₀ ∈ Ω`, then `det (Q + Qᵀ) = 0`. -/
theorem det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {y : (Fin n → ℝ) → ℝ} (hy : ContDiffOn ℝ 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    (hex : ∃ x₀ ∈ Ω, (hessianMatrix ℝ y x₀).det = 0 ∨ hypersurfaceDiscriminant Q x₀ = 0) :
    (Q + Qᵀ).det = 0 := by
  obtain ⟨x₀, hx₀, hzero⟩ := hex
  have hmain := det_hessianMatrix_mul_discriminant_rpow Q hΩ hy hQ hx₀
  rcases hzero with hH | hΔ
  · rw [Matrix.det_smul, hH, mul_zero, zero_mul] at hmain
    exact neg_eq_zero.mp hmain.symm
  · have hexp : (n : ℝ) / 2 + 1 ≠ 0 := by positivity
    rw [hΔ, Real.zero_rpow hexp, mul_zero] at hmain
    exact neg_eq_zero.mp hmain.symm

private lemma hasFDerivAt_dotProduct_const_real {n : ℕ} (v : Fin n → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ dotProduct v z)
      (∑ k : Fin n,
        v k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) x := by
  convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ)
      k).hasFDerivAt.const_mul (v k) using 1
  funext z
  simp [dotProduct]

private lemma hypersurfaceDiscriminant_eq_zero_of_nhds {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) {z₀ : Fin n → ℝ}
    (hnhds : ∀ᶠ z in 𝓝 z₀, hypersurfaceDiscriminant Q z = 0) :
    ∀ x : Fin n → ℝ, hypersurfaceDiscriminant Q x = 0 := by
  have hΛ_symm : (discLambda Q).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, discLambda_apply]
    have hA := congrFun (congrFun (symPartA_isSymm Q) a) b
    simp only [Matrix.transpose_apply] at hA
    rw [hA]
    ring
  have hgrad_ev : ∀ᶠ x in 𝓝 z₀,
      (2 : ℝ) • mulVec (discLambda Q) x - (2 : ℝ) • discMu Q = 0 := by
    filter_upwards [hnhds.eventually_nhds] with x hx_nhds
    ext i
    have hfd : fderiv ℝ (hypersurfaceDiscriminant Q) x (Pi.single i 1) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hx_nhds]
      simp
    have hdisc_fd :
        HasFDerivAt (hypersurfaceDiscriminant Q)
          ((-4 : ℝ) • ∑ k : Fin n, ((2 : ℝ) * mulVec (discLambda Q) x k) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k +
            (8 : ℝ) • ∑ k : Fin n, discMu Q k •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) x := by
      have hq : HasFDerivAt (fun z : Fin n → ℝ ↦ dotProduct z (mulVec (discLambda Q) z))
          (∑ k : Fin n, ((2 : ℝ) * mulVec (discLambda Q) x k) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) x := by
        have hsum_eq : (fun z : Fin n → ℝ ↦ dotProduct z (mulVec (discLambda Q) z)) =
            fun z ↦ ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * (z k * z l) := by
          funext z
          simp only [dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsum_eq]
        have hterm : ∀ k l : Fin n,
            HasFDerivAt (fun z : Fin n → ℝ ↦ discLambda Q k l * (z k * z l))
              ((discLambda Q k l * x l) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) k +
                (discLambda Q k l * x k) •
                  ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) l) x := by
          intro k l
          have hk :
              HasFDerivAt (fun z : Fin n → ℝ ↦ z k)
                (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
                  (φ := fun _ : Fin n ↦ ℝ) k) x :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
              (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt
          have hl :
              HasFDerivAt (fun z : Fin n → ℝ ↦ z l)
                (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
                  (φ := fun _ : Fin n ↦ ℝ) l) x :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
              (φ := fun _ : Fin n ↦ ℝ) l).hasFDerivAt
          convert (hk.mul hl).const_mul (discLambda Q k l) using 1
          ext u
          simp only [smul_apply, add_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          ring
        have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
          HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm k l
        have hsum_fn :
            (fun z : Fin n → ℝ ↦ ∑ k, ∑ l, discLambda Q k l * (z k * z l)) =
              ∑ k : Fin n, ∑ l : Fin n, fun z : Fin n → ℝ ↦ discLambda Q k l * (z k * z l) := by
          ext z
          simp
        rw [hsum_fn]
        refine hsum.congr_fderiv ?_
        ext u
        simp only [sum_apply, add_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hswap :
            ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * x k * u l =
              ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * x l * u k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          have hs : discLambda Q l k = discLambda Q k l :=
            congrFun (congrFun hΛ_symm k) l
          rw [hs]
        simp only [Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hm : HasFDerivAt (fun z : Fin n → ℝ ↦ dotProduct (discMu Q) z)
          (∑ k : Fin n, discMu Q k • ContinuousLinearMap.proj k) x :=
        hasFDerivAt_dotProduct_const_real (discMu Q) x
      have heq_fn : hypersurfaceDiscriminant Q =
          fun z ↦ -4 * dotProduct z (mulVec (discLambda Q) z) +
            8 * dotProduct (discMu Q) z - 4 * discNu Q :=
        funext (hypersurfaceDiscriminant_eq_quad Q)
      rw [heq_fn]
      simpa only [sub_eq_add_neg, Pi.add_apply] using
        ((hq.const_mul (-4)).add (hm.const_mul 8)).add_const (-(4 * discNu Q))
    rw [hdisc_fd.fderiv] at hfd
    simp only [add_apply, smul_apply,
      sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hfd ⊢
    linear_combination -(4 : ℝ)⁻¹ * hfd
  have hΛ_zero : discLambda Q = 0 := by
    ext i j
    have hcomp : ∀ᶠ z in 𝓝 z₀,
        ((2 : ℝ) • mulVec (discLambda Q) z - (2 : ℝ) • discMu Q) i = 0 := by
      filter_upwards [hgrad_ev] with z hz
      exact congrFun hz i
    have hfd : fderiv ℝ (fun z : Fin n → ℝ ↦
        ((2 : ℝ) • mulVec (discLambda Q) z - (2 : ℝ) • discMu Q) i) z₀ (Pi.single j 1) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hcomp]
      simp
    have hlin : HasFDerivAt (fun z : Fin n → ℝ ↦
        ((2 : ℝ) • mulVec (discLambda Q) z - (2 : ℝ) • discMu Q) i)
        ((2 : ℝ) • ∑ k : Fin n, discLambda Q i k •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) z₀ := by
      have hΛ_lin : HasFDerivAt (fun z : Fin n → ℝ ↦ mulVec (discLambda Q) z i)
          (∑ k : Fin n, discLambda Q i k •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) z₀ := by
        simpa only [mulVec, dotProduct] using
          hasFDerivAt_dotProduct_const_real (fun k ↦ discLambda Q i k) z₀
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
        (hΛ_lin.const_mul 2).sub_const ((2 : ℝ) • discMu Q i)
    rw [hlin.fderiv] at hfd
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hfd
    exact (mul_eq_zero.mp hfd).resolve_left two_ne_zero
  have hμ_zero : discMu Q = 0 := by
    have h0 := hgrad_ev.self_of_nhds
    ext i
    have hi := congrFun h0 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hΛ_zero, Matrix.zero_mulVec,
      smul_eq_mul, mul_zero, zero_sub, neg_eq_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left two_ne_zero
  have hν_zero : discNu Q = 0 := by
    have h0 := hnhds.self_of_nhds
    rw [hypersurfaceDiscriminant_eq_quad] at h0
    simp only [hΛ_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero, hμ_zero,
      zero_dotProduct, add_zero, zero_sub, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left four_ne_zero
  intro x
  rw [hypersurfaceDiscriminant_eq_quad]
  simp [hΛ_zero, hμ_zero, hν_zero]

/-- **Remark 1 (identical vanishing of `det H_y` on `Ω`)**: if `det H_y` or `Δ_y` vanishes at some
point `x₀ ∈ Ω` and `Δ_y` does not vanish identically on `Ω` (`∃ x₁ ∈ Ω, Δ_y(x₁) ≠ 0`), then
`det H_y(x) = 0` for all `x ∈ Ω`. -/
theorem det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {y : (Fin n → ℝ) → ℝ} (hy : ContDiffOn ℝ 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    (hex : ∃ x₀ ∈ Ω, (hessianMatrix ℝ y x₀).det = 0 ∨ hypersurfaceDiscriminant Q x₀ = 0)
    (hne : ∃ x₁ ∈ Ω, hypersurfaceDiscriminant Q x₁ ≠ 0) :
    ∀ x ∈ Ω, (hessianMatrix ℝ y x).det = 0 := by
  have hQdet := det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero Q hΩ hy hQ hex
  let S : Set (Fin n → ℝ) := {z ∈ Ω | hypersurfaceDiscriminant Q z ≠ 0}
  have hS_eq : ∀ z ∈ S, (hessianMatrix ℝ y z).det = 0 := by
    intro z hz
    have hmain := det_hessianMatrix_mul_discriminant_rpow Q hΩ hy hQ hz.1
    rw [hQdet, neg_zero, Matrix.det_smul, Fintype.card_fin] at hmain
    have hdisc_pos : 0 < hypersurfaceDiscriminant Q z :=
      lt_of_le_of_ne (hypersurfaceDiscriminant_nonneg (hQ z hz.1)) (Ne.symm hz.2)
    have hrpow_ne : (hypersurfaceDiscriminant Q z) ^ ((n : ℝ) / 2 + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hdisc_pos _).ne'
    have hs_ne : branchOppSign Q (y z) z ^ n ≠ 0 := by
      rcases branchOppSign_mem Q (y z) z with hs | hs <;> simp [hs]
    have hmul0 := (mul_eq_zero.mp hmain).resolve_right hrpow_ne
    exact (mul_eq_zero.mp hmul0).resolve_left hs_ne
  intro x hx
  have hx_cl : x ∈ closure S := by
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hnhds : ∀ᶠ z in 𝓝 x, hypersurfaceDiscriminant Q z = 0 := by
      filter_upwards [hΩ.mem_nhds hx, hU] with z hzΩ hzU
      by_contra hne_z
      have hmem : z ∈ U ∩ S := ⟨hzU, ⟨hzΩ, hne_z⟩⟩
      rw [hdisj] at hmem
      exact hmem
    obtain ⟨x₁, _, hx₁⟩ := hne
    exact hx₁ (hypersurfaceDiscriminant_eq_zero_of_nhds Q hnhds x₁)
  have hy₂ : ContDiffAt ℝ 2 y x := hy.contDiffAt (hΩ.mem_nhds hx)
  have hcont_H : ContinuousAt (fun z ↦ (hessianMatrix ℝ y z).det) x := by
    have h2c : ContinuousAt (fderiv ℝ (fderiv ℝ y)) x :=
      ((hy₂.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
        (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    have hentry : ∀ i j : Fin n, ContinuousAt (fun z ↦ (hessianMatrix ℝ y z) i j) x := by
      intro i j
      have h1 : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ y) z (Pi.single i 1)) x :=
        (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ)
          (Pi.single i 1)).continuous.continuousAt.comp h2c
      have h2 :
          ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ y) z (Pi.single i 1) (Pi.single j 1)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.continuousAt.comp h1
      have heq_entry : (fun z ↦ (hessianMatrix ℝ y z) i j) =
          fun z ↦ fderiv ℝ (fderiv ℝ y) z (Pi.single i 1) (Pi.single j 1) := by
        funext z
        rw [hessianMatrix_apply]
      rw [heq_entry]
      exact h2
    simp only [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        ContinuousAt
          (fun z ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (hessianMatrix ℝ y z) (σ i) i) x := by
      intro σ
      refine ContinuousAt.const_smul ?_ _
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
      · simp only [Finset.prod_empty]
        exact continuousAt_const
      · intro i s hi ih
        simp only [Finset.prod_insert hi]
        exact (hentry (σ i) i).mul ih
    refine Finset.induction_on (Finset.univ : Finset (Equiv.Perm (Fin n))) ?_ ?_
    · simp only [Finset.sum_empty]
      exact continuousAt_const
    · intro σ s hσ ih
      simp only [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  have hlim_zero : Tendsto (fun z ↦ (hessianMatrix ℝ y z).det) (𝓝[S] x) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hS_eq z hz).symm
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique (hcont_H.tendsto.mono_left nhdsWithin_le_nhds) hlim_zero

/-- **Counterexample for the `Δ_y ≡ 0` degenerate case of Remark 1**: for `n = 1`, `Q = 0`,
`Ω = Set.univ`, and `y(x) = sin (x₀)`, the quadratic equation `v(x)ᵀ Q v(x) = 0` and
`Δ_y ≡ 0` hold everywhere on `Ω`, yet `(hessianMatrix ℝ y x).det = -1 ≠ 0` at `x₀ = π / 2`. -/
theorem exists_zero_discriminant_nonzero_hessian_det :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 0
    let y : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.sin (x 0)
    let x₀ : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
    ContDiffOn ℝ 2 y Set.univ ∧
      (∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
        dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0) ∧
      (∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), hypersurfaceDiscriminant Q x = 0) ∧
      (hessianMatrix ℝ y x₀).det ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_sin (n := 2)).comp
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 ↦ ℝ) (i := (0 : Fin 1)))).contDiffOn
  · intro x _
    simp
  · intro x _
    rw [hypersurfaceDiscriminant_def, quadDiscriminant_def, quadCoeffB_def, quadCoeffC_def,
      symPartD_def, symPartE_def, symPartF_def]
    simp [dotProduct, symPartB_apply]
  · rw [Matrix.det_unique, Fin.default_eq_zero, hessianMatrix_apply]
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
    have h1 : fderiv ℝ (fun z : Fin 1 → ℝ ↦ Real.sin (z 0)) =
        fun z ↦ Real.cos (z 0) • p0 := by
      funext z
      have hd : HasFDerivAt (fun w : Fin 1 → ℝ ↦ Real.sin (w 0))
          (Real.cos (z 0) • p0) z := by
        simpa only [Function.comp_def, p0, ContinuousLinearMap.proj_apply] using
          (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z p0.hasFDerivAt
      exact hd.fderiv
    rw [h1]
    have hcos : HasFDerivAt (fun z : Fin 1 → ℝ ↦ Real.cos (z 0))
        ((-Real.sin (Real.pi / 2)) • p0) (fun _ : Fin 1 ↦ Real.pi / 2) := by
      simpa only [Function.comp_def, p0, ContinuousLinearMap.proj_apply] using
        (Real.hasDerivAt_cos (Real.pi / 2)).comp_hasFDerivAt
          (fun _ : Fin 1 ↦ Real.pi / 2) p0.hasFDerivAt
    rw [(hcos.smul_const p0).fderiv]
    simp [p0]

end RemarkOne

/-! ### 2. Remark 2: Branch-Sign Independence in Even Dimensions -/

section RemarkTwo

/-- **Remark 2 (negation invariance of `det H_y` for even `n`)**: when `n` is even,
`det (-H_y(x)) = det (H_y(x))`. -/
theorem det_neg_hessianMatrix_eq_of_even {n : ℕ} (hn : Even n)
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] (y : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) :
    (-hessianMatrix 𝕜 y x).det = (hessianMatrix 𝕜 y x).det := by
  rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, one_mul]

/-- **Remark 2 (branch-sign independence for even `n`)**: when `n` is even,
`det (∓ H_y(x)) = det (H_y(x))` for any branch choice. -/
theorem det_branch_hessianMatrix_eq_of_even {n : ℕ} (hn : Even n)
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (y : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ((branchOppSign Q (y x) x) • hessianMatrix ℝ y x).det = (hessianMatrix ℝ y x).det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  rcases branchOppSign_mem Q (y x) x with hs | hs
  · rw [hs, hn.neg_one_pow, one_mul]
  · rw [hs, one_pow, one_mul]

end RemarkTwo

/-! ### 3. Remark 3: Complex Holomorphic Analogue -/

section RemarkThree

/-- **Remark 3 (complex holomorphic analogue of Theorem 1)**: let `y : (Fin n → ℂ) → ℂ` be
complex-differentiable (`DifferentiableOn ℂ y Ω`) on an open subset `Ω ⊆ ℂⁿ`, satisfying the
holomorphic quadratic equation `v(z)ᵀ Q v(z) = 0` (with matrix transpose, without conjugation)
for all `z ∈ Ω`. Then at every `z ∈ Ω`, for `w = 2 d y(z) + 2 (bᵀ z + e)` (which satisfies
`w ^ 2 = Δ_y(z)`),
`det (-H_y(z)) * w ^ (n + 2) = -det (Q + Qᵀ)`. -/
theorem complex_det_hessianMatrix_mul_branch_pow {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {y : (Fin n → ℂ) → ℂ} (hy : DifferentiableOn ℂ y Ω)
    (hQ : ∀ z ∈ Ω, dotProduct (augmentedVec z (y z)) (mulVec Q (augmentedVec z (y z))) = 0)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    (-hessianMatrix ℂ y z).det * quadBranchDeriv Q (y z) z ^ (n + 2) = -(Q + Qᵀ).det := by
  have hy2 : ContDiffOn ℂ 2 y Ω := hy.contDiffOn_of_finiteDimensional hΩ
  exact det_neg_hessianMatrix_mul_pow_eq Q hΩ hy2 hQ hz

end RemarkThree

end Papers.arxiv_2203_04082
