module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.HeatEquation1D
public import Papers.arxiv_2203_09871.FeedbackStateDerived
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unitary Neumann Cosine Isomorphism $L^2(a, b; \mathbb{C}) \simeq \ell^2(\mathbb{N}; \mathbb{C})$

Formalization of the unitary spectral correspondence underlying the 1D Neumann heat equation in
Section 5 (`lines 771, 799–800`) of Paunonen and Humaloja (2022) (`arXiv:2203.09871v2`):

- Physical Hilbert space
  `HeatL2Space1D a b := MeasureTheory.Lp ℂ 2 (volume.restrict (Ioo a b))`.
- Embedding `neumannBasisLp a b k` of the Neumann cosine eigenfunctions
  $\phi_0(\xi) = (b - a)^{-1/2}$ and $\phi_k(\xi) = \sqrt{2 / (b - a)} \cos(k\pi(\xi - a)/(b - a))$
  ($k \ge 1$) into $L^2(a, b; \mathbb{C})$, proof of orthonormality (`orthonormal_neumannBasisLp`),
  and completeness via even reflection and Parseval's identity on `(2 * a - b, b]`
  (`neumannBasisLp_orthogonal_eq_bot`), yielding `neumannCosineHilbertBasis1D` and the explicit
  unitary equivalence `heatSpectralEquiv1D : HeatL2Space1D a b ≃ₗᵢ[ℂ] HeatState1D`.
- Unitary transport along any `e : X' ≃ₗᵢ[ℂ] X` for $C_0$-semigroups (`conjSemigroupEquiv`),
  generators, adjoints, resolvents, `AdmissibleControlOperator`, `RegularLinearSystem`,
  `PlantWithDisturbance`, `FeedbackStabilizable`, transfer functions $P_K(\lambda)$,
  $P_{KI}(\lambda)$, and `NoTransmissionZeros`.

## Main declarations

- `HeatL2Space1D`, `neumannBasisLp`, `orthonormal_neumannBasisLp`,
  `neumannBasisLp_orthogonal_eq_bot`, `neumannCosineHilbertBasis1D`, `heatSpectralEquiv1D`.
- `conjSemigroupEquiv`, `AdmissibleControlOperator.conjIsometry`,
  `RegularLinearSystem.conjIsometry`, `PlantWithDisturbance.conjIsometry`,
  `FeedbackStabilizable.conjIsometry`, `noTransmissionZeros_conjIsometry`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Section 5 (`lines 771, 799–800`): Unitary equivalence between the physical PDE space
  $L^2(a, b; \mathbb{C})$ with Neumann cosine eigenfunctions $\{\phi_k\}_{k \in \mathbb{N}}$ and
  the diagonal spectral space $\ell^2(\mathbb{N}; \mathbb{C})$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

section FourierCosineBasis

/-- Physical complex Hilbert state space $L^2(a, b; \mathbb{C})$ on $\Omega = (a, b)$
(`lines 768, 799–800`). -/
abbrev HeatL2Space1D (a b : ℝ) :=
  MeasureTheory.Lp ℂ 2 (volume.restrict (Ioo a b))

private theorem neumannEigenfunction_zero_eq (a b ξ : ℝ) :
    neumannEigenfunction a b 0 ξ = (Real.sqrt (b - a))⁻¹ :=
  neumannEigenfunction_zero a b ξ

private theorem neumannEigenfunction_ne_zero_eq (a b : ℝ) {k : ℕ} (hk : k ≠ 0) (ξ : ℝ) :
    neumannEigenfunction a b k ξ =
      Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) :=
  neumannEigenfunction_ne_zero a b hk ξ

private theorem neumannEigenfunction_memLp (a b : ℝ) (k : ℕ) :
    MemLp (fun ξ : ℝ ↦ (neumannEigenfunction a b k ξ : ℂ)) 2 (volume.restrict (Ioo a b)) := by
  have hcont : Continuous (fun ξ : ℝ ↦ (neumannEigenfunction a b k ξ : ℂ)) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp_rw [neumannEigenfunction_zero_eq]
      exact continuous_const
    · simp_rw [neumannEigenfunction_ne_zero_eq a b hk]
      exact Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_cos.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)))
  have hfin : volume.restrict (Ioo a b) Set.univ < ∞ := by
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨hfin⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hcont.norm.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ ↦ hC ⟨ξ, Ioo_subset_Icc_self hξ, rfl⟩)

/-- The $k$-th orthonormal Neumann cosine eigenfunction $\phi_k$ viewed as an element of
$L^2(a, b; \mathbb{C})$. -/
def neumannBasisLp (a b : ℝ) (k : ℕ) : HeatL2Space1D a b :=
  (neumannEigenfunction_memLp a b k).toLp

theorem coeFn_neumannBasisLp (a b : ℝ) (k : ℕ) :
    (neumannBasisLp a b k : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun ξ ↦ (neumannEigenfunction a b k ξ : ℂ) :=
  MemLp.coeFn_toLp (neumannEigenfunction_memLp a b k)

private theorem inner_neumannBasisLp_eq_intervalIntegral {a b : ℝ} (hab : a < b) (k m : ℕ) :
    ⟪neumannBasisLp a b k, neumannBasisLp a b m⟫_ℂ =
      ((∫ ξ in a..b, neumannEigenfunction a b k ξ * neumannEigenfunction a b m ξ : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun ξ ↦ ⟪(neumannBasisLp a b k : ℝ → ℂ) ξ,
        (neumannBasisLp a b m : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun ξ ↦ ((neumannEigenfunction a b k ξ * neumannEigenfunction a b m ξ : ℝ) : ℂ) := by
    filter_upwards [coeFn_neumannBasisLp a b k, coeFn_neumannBasisLp a b m] with ξ hk hm
    rw [hk, hm, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_ofReal]

private theorem integral_cos_mul_pi_div {d : ℝ} (hd : 0 < d) (n : ℕ) (hn : n ≠ 0) (a : ℝ) :
    ∫ ξ in a..a + d, Real.cos ((n : ℝ) * Real.pi * (ξ - a) / d) = 0 := by
  let c : ℝ := (n : ℝ) * Real.pi / d
  have hc : c ≠ 0 := by
    dsimp [c]; exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero) hd.ne'
  let F : ℝ → ℝ := fun ξ ↦ Real.sin (c * (ξ - a)) / c
  have hderiv : ∀ ξ ∈ Set.uIcc a (a + d),
      HasDerivAt F (Real.cos ((n : ℝ) * Real.pi * (ξ - a) / d)) ξ := by
    intro ξ _
    have hd1 : HasDerivAt (fun x : ℝ ↦ c * (x - a)) c ξ := by
      have h := ((hasDerivAt_id ξ).sub_const a).const_mul c
      rwa [mul_one] at h
    have hd2 : HasDerivAt F (Real.cos (c * (ξ - a)) * c / c) ξ :=
      (hd1.sin).div_const c
    convert hd2 using 1
    rw [mul_div_cancel_right₀ _ hc]; dsimp [c]; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      Real.cos ((n : ℝ) * Real.pi * (ξ - a) / d)).intervalIntegrable a (a + d))]
  have hsin_b : Real.sin (c * d) = 0 := by
    have heq : c * d = (n : ℝ) * Real.pi := by
      dsimp [c]; field_simp [hd.ne']
    rw [heq]; exact Real.sin_nat_mul_pi n
  simp [F, hsin_b]

/-- **Orthonormality of the Neumann cosine eigenfunctions** $\{\phi_k\}_{k \in \mathbb{N}}$ in
$L^2(a, b; \mathbb{C})$ for $a < b$. -/
theorem orthonormal_neumannBasisLp {a b : ℝ} (hab : a < b) :
    Orthonormal ℂ (neumannBasisLp a b) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hba_eq : a + (b - a) = b := by ring
  rw [orthonormal_iff_ite]
  intro k m
  rw [inner_neumannBasisLp_eq_intervalIntegral hab k m]
  split_ifs with hkm
  · subst hkm
    rcases eq_or_ne k 0 with rfl | hk
    · have hint : (∫ ξ in a..b, neumannEigenfunction a b 0 ξ * neumannEigenfunction a b 0 ξ) =
          1 := by
        have heq : ∀ ξ, neumannEigenfunction a b 0 ξ * neumannEigenfunction a b 0 ξ =
            (b - a)⁻¹ := fun ξ ↦ by
          rw [neumannEigenfunction_zero_eq, ← mul_inv, ← Real.sqrt_mul hd.le,
            Real.sqrt_mul_self hd.le]
        simp_rw [heq, intervalIntegral.integral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hd.ne'
      simp [hint]
    · have hint : (∫ ξ in a..b, neumannEigenfunction a b k ξ * neumannEigenfunction a b k ξ) =
          1 := by
        have heq : ∀ ξ, neumannEigenfunction a b k ξ * neumannEigenfunction a b k ξ =
            (1 / (b - a)) * (1 + Real.cos ((2 * k : ℕ) * Real.pi * (ξ - a) / (b - a))) :=
          fun ξ ↦ by
            rw [neumannEigenfunction_ne_zero_eq a b hk]
            have hsq : Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) = 2 / (b - a) :=
              Real.mul_self_sqrt (by positivity)
            have hcos2 : 2 * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) ^ 2 =
                1 + Real.cos ((2 * k : ℕ) * Real.pi * (ξ - a) / (b - a)) := by
              have h2 := Real.cos_two_mul ((k : ℝ) * Real.pi * (ξ - a) / (b - a))
              have harg : 2 * ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) =
                  ((2 * k : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a) := by
                push_cast; ring
              linarith [harg ▸ h2]
            calc Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) *
                  (Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)))
                = (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a))) *
                    Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) ^ 2 := by ring
              _ = (1 / (b - a)) * (2 * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) ^ 2) := by
                    rw [hsq]; ring
              _ = _ := by rw [hcos2]
        simp_rw [heq, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous fun ξ : ℝ ↦
            Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a))).intervalIntegrable a b)]
        have hcos_zero : (∫ ξ in a..b,
            Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a))) = 0 := by
          simpa only [hba_eq] using integral_cos_mul_pi_div hd (2 * k) (by omega) a
        rw [hcos_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        exact one_div_mul_cancel hd.ne'
      simp [hint]
  · have hint : (∫ ξ in a..b, neumannEigenfunction a b k ξ * neumannEigenfunction a b m ξ) = 0 := by
      rcases eq_or_ne k 0 with rfl | hk <;> rcases eq_or_ne m 0 with rfl | hm
      · exact absurd rfl hkm
      · have heq : ∀ ξ, neumannEigenfunction a b 0 ξ * neumannEigenfunction a b m ξ =
            ((Real.sqrt (b - a))⁻¹ * Real.sqrt (2 / (b - a))) *
              Real.cos ((m : ℝ) * Real.pi * (ξ - a) / (b - a)) := fun ξ ↦ by
          rw [neumannEigenfunction_zero_eq, neumannEigenfunction_ne_zero_eq a b hm]; ring
        simp_rw [heq, intervalIntegral.integral_const_mul]
        have hcos_zero := integral_cos_mul_pi_div hd m hm a
        rw [hba_eq] at hcos_zero
        rw [hcos_zero, mul_zero]
      · have heq : ∀ ξ, neumannEigenfunction a b k ξ * neumannEigenfunction a b 0 ξ =
            (Real.sqrt (2 / (b - a)) * (Real.sqrt (b - a))⁻¹) *
              Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) := fun ξ ↦ by
          rw [neumannEigenfunction_ne_zero_eq a b hk, neumannEigenfunction_zero_eq]; ring
        simp_rw [heq, intervalIntegral.integral_const_mul]
        have hcos_zero := integral_cos_mul_pi_div hd k hk a
        rw [hba_eq] at hcos_zero
        rw [hcos_zero, mul_zero]
      · have heq : ∀ ξ, neumannEigenfunction a b k ξ * neumannEigenfunction a b m ξ =
            (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) / 2) *
              (Real.cos (((k + m : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a)) +
                Real.cos (((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ) *
                  Real.pi * (ξ - a) / (b - a))) := fun ξ ↦ by
          rw [neumannEigenfunction_ne_zero_eq a b hk, neumannEigenfunction_ne_zero_eq a b hm]
          have hcos_sum : 2 * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) *
              Real.cos ((m : ℝ) * Real.pi * (ξ - a) / (b - a)) =
              Real.cos (((k + m : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a)) +
                Real.cos (((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ) *
                  Real.pi * (ξ - a) / (b - a)) := by
            have hadd := Real.cos_add ((k : ℝ) * Real.pi * (ξ - a) / (b - a))
              ((m : ℝ) * Real.pi * (ξ - a) / (b - a))
            have hsub := Real.cos_sub ((k : ℝ) * Real.pi * (ξ - a) / (b - a))
              ((m : ℝ) * Real.pi * (ξ - a) / (b - a))
            have h1 : (k : ℝ) * Real.pi * (ξ - a) / (b - a) +
                  (m : ℝ) * Real.pi * (ξ - a) / (b - a) =
                ((k + m : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a) := by
              push_cast; ring
            have h2 : Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a) -
                  (m : ℝ) * Real.pi * (ξ - a) / (b - a)) =
                Real.cos (((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ) *
                  Real.pi * (ξ - a) / (b - a)) := by
              rcases le_total k m with hle | hge
              · have h_abs : (Int.natAbs ((k : ℤ) - m) : ℝ) = (m : ℝ) - k := by
                  have := Int.ofNat_natAbs_of_nonpos (show (k : ℤ) - m ≤ 0 by omega)
                  exact_mod_cast (by linarith : ((Int.natAbs ((k : ℤ) - m) : ℕ) : ℤ) = (m : ℤ) - k)
                rw [h_abs, ← Real.cos_neg]; congr 1; ring
              · have h_abs : (Int.natAbs ((k : ℤ) - m) : ℝ) = (k : ℝ) - m := by
                  have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) - m by omega)
                  exact_mod_cast (by linarith : ((Int.natAbs ((k : ℤ) - m) : ℕ) : ℤ) = (k : ℤ) - m)
                rw [h_abs]; congr 1; ring
            rw [← h1, ← h2]; linarith [hadd, hsub]
          calc Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) *
                (Real.sqrt (2 / (b - a)) * Real.cos ((m : ℝ) * Real.pi * (ξ - a) / (b - a)))
              = (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) / 2) *
                  (2 * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) *
                    Real.cos ((m : ℝ) * Real.pi * (ξ - a) / (b - a))) := by ring
            _ = _ := by rw [hcos_sum]
        simp_rw [heq, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun ξ : ℝ ↦
            Real.cos (((k + m : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a))).intervalIntegrable a b)
          ((by fun_prop : Continuous fun ξ : ℝ ↦ Real.cos (((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ)
            * Real.pi * (ξ - a) / (b - a))).intervalIntegrable a b)]
        have h1 : (∫ ξ in a..b,
            Real.cos (((k + m : ℕ) : ℝ) * Real.pi * (ξ - a) / (b - a))) = 0 := by
          simpa only [hba_eq] using integral_cos_mul_pi_div hd (k + m) (by omega) a
        have hne_diff : Int.natAbs ((k : ℤ) - m) ≠ 0 := fun _ ↦ hkm (by omega)
        have h2 : (∫ ξ in a..b, Real.cos (((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ) *
            Real.pi * (ξ - a) / (b - a))) = 0 := by
          simpa only [hba_eq] using integral_cos_mul_pi_div hd _ hne_diff a
        rw [h1, h2, add_zero, mul_zero]
    simp [hint]

theorem inner_neumannBasisLp_left {a b : ℝ} (hab : a < b) (k : ℕ) (f : HeatL2Space1D a b) :
    ⟪neumannBasisLp a b k, f⟫_ℂ =
      ∫ ξ in a..b, (neumannEigenfunction a b k ξ : ℂ) * (f : ℝ → ℂ) ξ := by
  rw [L2.inner_def]
  have hae : (fun ξ ↦ ⟪(neumannBasisLp a b k : ℝ → ℂ) ξ, (f : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[
        volume.restrict (Ioo a b)]
      fun ξ ↦ (neumannEigenfunction a b k ξ : ℂ) * (f : ℝ → ℂ) ξ := by
    filter_upwards [coeFn_neumannBasisLp a b k] with ξ hk
    rw [hk, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- **Completeness of the Neumann cosine eigenbasis** in $L^2(a, b; \mathbb{C})$: any
function orthogonal to every `neumannBasisLp a b k` vanishes in $L^2(a, b; \mathbb{C})$. -/
theorem neumannBasisLp_orthogonal_eq_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℂ (Set.range (neumannBasisLp a b)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ k : ℕ, ⟪neumannBasisLp a b k, f⟫_ℂ = 0 := fun k ↦ by
    have hmem : neumannBasisLp a b k ∈ Submodule.span ℂ (Set.range (neumannBasisLp a b)) :=
      Submodule.subset_span ⟨k, rfl⟩
    exact (Submodule.mem_orthogonal _ f).mp hf _ hmem
  let c : ℝ := 2 * a - b
  have hd : 0 < b - a := sub_pos.mpr hab
  have hcb : c < b := by dsimp [c]; linarith
  have hbc_eq : b - c = 2 * (b - a) := by dsimp [c]; ring
  let fExt : ℝ → ℂ := Set.indicator (Ioo a b) (f : ℝ → ℂ)
  let fEven : ℝ → ℂ := fun ξ ↦ fExt ξ + fExt (2 * a - ξ)
  have hfExt_mem : MemLp fExt 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp f)
  have hmp_sub : MeasurePreserving (fun ξ : ℝ ↦ 2 * a - ξ) volume volume :=
    volume.measurePreserving_sub_left (2 * a)
  have hfExt_ref_mem : MemLp (fun ξ ↦ fExt (2 * a - ξ)) 2 volume :=
    hfExt_mem.comp_measurePreserving hmp_sub
  have hfEven_mem : MemLp fEven 2 (volume.restrict (Ioc c b)) :=
    (hfExt_mem.add hfExt_ref_mem).restrict (Ioc c b)
  have hfin_cb : volume.restrict (Ioc c b) Set.univ < ∞ := by
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioc c b)) := ⟨hfin_cb⟩
  have hfExt_int_cb : IntegrableOn fExt (Ioc c b) volume :=
    (hfExt_mem.restrict (Ioc c b)).integrable one_le_two
  have hfRef_int_cb : IntegrableOn (fun ξ ↦ fExt (2 * a - ξ)) (Ioc c b) volume :=
    (hfExt_ref_mem.restrict (Ioc c b)).integrable one_le_two
  have hfc_zero : ∀ n : ℤ, fourierCoeffOn hcb fEven n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    let φ : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (-n) * ξ / (b - c))
    have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
    have hφ_eq : ∀ ξ : ℝ,
        fourier (-n) (ξ : AddCircle (b - c)) = φ ξ := fun ξ ↦ by
      rw [fourier_coe_apply]
      push_cast
      rfl
    simp_rw [hφ_eq, smul_eq_mul]
    have h_bdd : ∃ C : ℝ, ∀ ξ ∈ Ioc c b, ‖φ ξ‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := b)).bddAbove_image
        hφ_cont.norm.continuousOn
      exact ⟨C, fun ξ hξ ↦ hC ⟨ξ, Ioc_subset_Icc_self hξ, rfl⟩⟩
    obtain ⟨C, hC⟩ := h_bdd
    have hi1 : IntervalIntegrable (fun ξ ↦ φ ξ * fExt ξ) volume c b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le]
      refine (hfExt_int_cb.norm.const_mul C).mono'
        (hφ_cont.aestronglyMeasurable.mul hfExt_int_cb.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)
    have hi2 : IntervalIntegrable (fun ξ ↦ φ ξ * fExt (2 * a - ξ)) volume c b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le]
      refine (hfRef_int_cb.norm.const_mul C).mono'
        (hφ_cont.aestronglyMeasurable.mul hfRef_int_cb.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)
    have hsum_int : (∫ ξ in c..b, φ ξ * fEven ξ) =
        (∫ ξ in c..b, φ ξ * fExt ξ) + ∫ ξ in c..b, φ ξ * fExt (2 * a - ξ) := by
      simp_rw [show ∀ ξ, φ ξ * fEven ξ = φ ξ * fExt ξ + φ ξ * fExt (2 * a - ξ) from
        fun ξ ↦ mul_add _ _ _]
      exact intervalIntegral.integral_add hi1 hi2
    have h_sub_ref : (∫ ξ in c..b, φ ξ * fExt (2 * a - ξ)) =
        ∫ η in c..b, φ (2 * a - η) * fExt η := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun η ↦ φ (2 * a - η) * fExt η)
        (2 * a) (a := c) (b := b)
      have hsub_c : 2 * a - b = c := rfl
      have hsub_b : 2 * a - c = b := by dsimp [c]; ring
      rw [hsub_c, hsub_b] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by
        simp only [show 2 * a - (2 * a - ξ) = ξ by ring]
    have hi2_ref : IntervalIntegrable (fun η ↦ φ (2 * a - η) * fExt η) volume c b := by
      have h_bdd2 : ∃ C2 : ℝ, ∀ η ∈ Ioc c b, ‖φ (2 * a - η)‖ ≤ C2 := by
        obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := c) (b := b)).bddAbove_image
          (hφ_cont.comp (continuous_const.sub continuous_id)).norm.continuousOn
        exact ⟨C2, fun η hη ↦ hC2 ⟨η, Ioc_subset_Icc_self hη, rfl⟩⟩
      obtain ⟨C2, hC2⟩ := h_bdd2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le]
      refine (hfExt_int_cb.norm.const_mul C2).mono'
        ((hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hfExt_int_cb.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC2 η hη) (norm_nonneg _)
    have h_comb : (∫ ξ in c..b, φ ξ * fEven ξ) =
        ∫ η in c..b, (φ η + φ (2 * a - η)) * fExt η := by
      rw [hsum_int, h_sub_ref, ← intervalIntegral.integral_add hi1 hi2_ref]
      refine intervalIntegral.integral_congr fun η _ ↦ by ring
    have h_ind : (∫ η in c..b, (φ η + φ (2 * a - η)) * fExt η) =
        ∫ η in a..b, (φ η + φ (2 * a - η)) * (f : ℝ → ℂ) η := by
      rw [intervalIntegral.integral_of_le hcb.le, intervalIntegral.integral_of_le hab.le]
      have heq_ind : (fun η ↦ (φ η + φ (2 * a - η)) * fExt η) =
          Set.indicator (Ioo a b) (fun η ↦ (φ η + φ (2 * a - η)) * (f : ℝ → ℂ) η) := by
        ext η; dsimp [fExt]
        by_cases hη : η ∈ Ioo a b <;> simp [Set.indicator, hη]
      have hca : c < a := by dsimp [c]; linarith
      rw [heq_ind, setIntegral_indicator measurableSet_Ioo,
        show Ioc c b ∩ Ioo a b = Ioo a b from inter_eq_right.mpr
          (fun η hη ↦ ⟨lt_trans hca hη.1, hη.2.le⟩),
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hφ_sum : ∀ η : ℝ, φ η + φ (2 * a - η) =
        (2 * Complex.exp (-((n : ℂ) * Real.pi * Complex.I * a / (b - a)))) *
          (Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) : ℂ) := fun η ↦ by
      let θ : ℂ := ((n : ℂ) * Real.pi * (η - a) / (b - a))
      have hne_d : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hab.ne')
      have hbc_eqC : (b : ℂ) - c = 2 * ((b : ℂ) - a) := by
        dsimp [c]; push_cast; ring
      have harg1 : 2 * Real.pi * Complex.I * (-n) * η / ((b : ℂ) - c) =
          -((n : ℂ) * Real.pi * Complex.I * a / (b - a)) + (-θ) * Complex.I := by
        rw [hbc_eqC]; dsimp [θ]; field_simp [hne_d]; ring
      have harg2 : 2 * Real.pi * Complex.I * (-n) * ((2 * a - η : ℝ) : ℂ) / ((b : ℂ) - c) =
          -((n : ℂ) * Real.pi * Complex.I * a / (b - a)) + θ * Complex.I := by
        rw [hbc_eqC]; dsimp [θ]; push_cast; field_simp [hne_d]; ring
      dsimp only [φ]
      rw [harg1, harg2, Complex.exp_add, Complex.exp_add, ← mul_add,
        Complex.exp_mul_I (-θ), Complex.exp_mul_I θ, Complex.cos_neg, Complex.sin_neg]
      have hcos_real : Complex.cos θ = (Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) : ℂ) := by
        dsimp [θ]; push_cast; rfl
      rw [hcos_real]; ring
    have h_zero_ab : (∫ η in a..b, (φ η + φ (2 * a - η)) * (f : ℝ → ℂ) η) = 0 := by
      have hpull : ∀ η : ℝ, (φ η + φ (2 * a - η)) * (f : ℝ → ℂ) η =
          (2 * Complex.exp (-((n : ℂ) * Real.pi * Complex.I * a / (b - a)))) *
            ((Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) : ℂ) * (f : ℝ → ℂ) η) := fun η ↦ by
        rw [hφ_sum, mul_assoc]
      simp_rw [hpull, intervalIntegral.integral_const_mul]
      have h_cos_zero : (∫ η in a..b,
          (Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) : ℂ) * (f : ℝ → ℂ) η) = 0 := by
        rcases eq_or_ne n.natAbs 0 with hk0 | hk
        · have hn0 : n = 0 := Int.natAbs_eq_zero.mp hk0
          rw [hn0]; simp only [Int.cast_zero, zero_mul, zero_div, Real.cos_zero, Complex.ofReal_one]
          have h1 : ∀ η, (1 : ℂ) * (f : ℝ → ℂ) η =
              (Real.sqrt (b - a) : ℂ) * ((neumannEigenfunction a b 0 η : ℂ) * (f : ℝ → ℂ) η) :=
            fun η ↦ by
              rw [neumannEigenfunction_zero_eq, Complex.ofReal_inv]
              have hs : (Real.sqrt (b - a) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hd)
              rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          simp_rw [h1, intervalIntegral.integral_const_mul, ← inner_neumannBasisLp_left hab 0 f,
            horth 0, mul_zero]
        · have h_cos_nat : ∀ η, Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) =
              Real.cos ((n.natAbs : ℝ) * Real.pi * (η - a) / (b - a)) := fun η ↦ by
            rcases Int.natAbs_eq n with hn | hn
            · conv_lhs => rw [hn, Int.cast_natCast]
            · conv_lhs => rw [hn, Int.cast_neg, Int.cast_natCast]
              rw [neg_mul, neg_mul, neg_div, Real.cos_neg]
          have h1 : ∀ η, (Real.cos ((n : ℝ) * Real.pi * (η - a) / (b - a)) : ℂ) * (f : ℝ → ℂ) η =
              ((Real.sqrt (2 / (b - a)))⁻¹ : ℂ) *
                ((neumannEigenfunction a b n.natAbs η : ℂ) * (f : ℝ → ℂ) η) := fun η ↦ by
            rw [h_cos_nat, neumannEigenfunction_ne_zero_eq a b hk, Complex.ofReal_mul]
            have hs : (Real.sqrt (2 / (b - a)) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
          simp_rw [h1, intervalIntegral.integral_const_mul,
            ← inner_neumannBasisLp_left hab n.natAbs f, horth n.natAbs, mul_zero]
      rw [h_cos_zero, mul_zero]
    rw [h_comb, h_ind, h_zero_ab, smul_zero]
  -- Apply Parseval's identity `hasSum_sq_fourierCoeffOn`:
  have hparseval := hasSum_sq_fourierCoeffOn hcb hfEven_mem
  have hsum_zero : (fun _ : ℤ ↦ (0 : ℝ)) = fun i : ℤ ↦ ‖fourierCoeffOn hcb fEven i‖ ^ 2 :=
    funext fun i ↦ by rw [hfc_zero i, norm_zero, sq, mul_zero]
  rw [← hsum_zero] at hparseval
  have h_tot_zero : (b - c)⁻¹ • ∫ ξ in c..b, ‖fEven ξ‖ ^ 2 = 0 :=
    (hasSum_zero.unique hparseval).symm
  have h_int_cb_zero : ∫ ξ in c..b, ‖fEven ξ‖ ^ 2 = 0 := by
    rw [smul_eq_mul, mul_eq_zero] at h_tot_zero
    exact h_tot_zero.resolve_left (inv_ne_zero (sub_pos.mpr hcb).ne')
  have h_int_ab_nonpos : ∫ ξ in Ioo a b, ‖(f : ℝ → ℂ) ξ‖ ^ 2 ≤ 0 := by
    have h_ae_ab : (fun ξ ↦ ‖(f : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)]
        fun ξ ↦ ‖fEven ξ‖ ^ 2 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ ↦ ?_
      have hnotin : 2 * a - ξ ∉ Ioo a b := fun h ↦ by linarith [h.1, hξ.1]
      dsimp [fEven, fExt]
      rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem hnotin, add_zero]
    have h_int_fEven_cb : IntegrableOn (fun ξ ↦ ‖fEven ξ‖ ^ 2) (Ioc c b) volume := by
      have hi : Integrable (fun ξ ↦ ‖fEven ξ‖ ^ 2) (volume.restrict (Ioc c b)) := by
        simpa using hfEven_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      exact hi
    rw [integral_congr_ae h_ae_ab, ← h_int_cb_zero, intervalIntegral.integral_of_le hcb.le]
    exact setIntegral_mono_set h_int_fEven_cb (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun ξ hξ ↦ ⟨by dsimp [c]; linarith [hξ.1, hab], hξ.2.le⟩)
  have h_norm_sq : ‖f‖ ^ 2 = 0 := by
    have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := norm_sq_eq_re_inner f
    have hre_inner : RCLike.re ⟪f, f⟫_ℂ = ∫ ξ in Ioo a b, ‖(f : ℝ → ℂ) ξ‖ ^ 2 := by
      change Complex.re ⟪f, f⟫_ℂ = _
      rw [L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Complex.reCLM_apply]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((f : ℝ → ℂ) ξ)).symm
    rw [hre_inner] at hre
    exact le_antisymm (hre ▸ h_int_ab_nonpos) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm_sq)

/-- Countable Hilbert basis $\{\phi_k\}_{k \in \mathbb{N}}$ of $L^2(a, b; \mathbb{C})$ formed by
the orthonormal Neumann cosine eigenfunctions (`lines 799–800`). -/
@[expose] def neumannCosineHilbertBasis1D (a b : ℝ) (hab : a < b) :
    HilbertBasis ℕ ℂ (HeatL2Space1D a b) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_neumannBasisLp hab)
    (neumannBasisLp_orthogonal_eq_bot hab)

@[simp] theorem neumannCosineHilbertBasis1D_coe (a b : ℝ) (hab : a < b) (k : ℕ) :
    neumannCosineHilbertBasis1D a b hab k = neumannBasisLp a b k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_neumannBasisLp hab)
    (neumannBasisLp_orthogonal_eq_bot hab)) k

/-- Explicit unitary isomorphism $U : L^2(a, b; \mathbb{C}) \xrightarrow{\sim}
\ell^2(\mathbb{N}; \mathbb{C})$ given by the Neumann cosine eigenbasis expansion
$(U f)_k = \langle \phi_k, f \rangle_{L^2(a, b)}$ (`Section 5`, `lines 771, 799–800`). -/
@[expose] def heatSpectralEquiv1D (a b : ℝ) (hab : a < b) :
    HeatL2Space1D a b ≃ₗᵢ[ℂ] HeatState1D :=
  (neumannCosineHilbertBasis1D a b hab).repr

theorem heatSpectralEquiv1D_apply_coord (a b : ℝ) (hab : a < b) (f : HeatL2Space1D a b) (k : ℕ) :
    heatSpectralEquiv1D a b hab f k = ⟪neumannBasisLp a b k, f⟫_ℂ := by
  rw [heatSpectralEquiv1D, HilbertBasis.repr_apply_apply, neumannCosineHilbertBasis1D_coe]

theorem heatSpectralEquiv1D_basis (a b : ℝ) (hab : a < b) (k : ℕ) :
    heatSpectralEquiv1D a b hab (neumannBasisLp a b k) = heatBasis1D k := by
  ext j; rw [heatSpectralEquiv1D_apply_coord, heatBasis1D_apply]
  exact (orthonormal_iff_ite.mp (orthonormal_neumannBasisLp hab)) j k

theorem heatSpectralEquiv1D_symm_basis (a b : ℝ) (hab : a < b) (k : ℕ) :
    (heatSpectralEquiv1D a b hab).symm (heatBasis1D k) = neumannBasisLp a b k := by
  rw [← heatSpectralEquiv1D_basis a b hab k]; exact (heatSpectralEquiv1D a b hab).symm_apply_apply _

end FourierCosineBasis

section UnitaryTransport

variable {X X' U U_d Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Semigroup conjugated across two Hilbert spaces by a unitary equivalence
`e : X' ≃ₗᵢ[ℂ] X`: $S'(t) x' = e^{-1}(S(t)(e x'))$. -/
@[expose] def conjSemigroupEquiv (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (e : X' ≃ₗᵢ[ℂ] X) : TauCeti.Semigroups.StronglyContinuousSemigroup X' where
  toFun t := ((e.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (S t)).comp (e.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  map_zero' := by ext x'; simp [S.map_zero]
  map_add' s t := by ext x'; simp [S.map_add]
  continuousAt_zero' x' := by
    change ContinuousAt (fun t : ℝ≥0 ↦ e.symm (S t (e x'))) 0
    exact (e.symm.continuous.tendsto (S 0 (e x'))).comp (S.continuousAt_zero (e x'))

omit [CompleteSpace X] [CompleteSpace X'] in
@[simp] theorem conjSemigroupEquiv_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (e : X' ≃ₗᵢ[ℂ] X) (t : ℝ≥0) (x' : X') :
    conjSemigroupEquiv S e t x' = e.symm (S t (e x')) := rfl

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_realOperator (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (e : X' ≃ₗᵢ[ℂ] X) (t : ℝ) (x' : X') :
    (conjSemigroupEquiv S e).realOperator t x' = e.symm (S.realOperator t (e x')) := by
  simp [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_isComplexLinear
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) : (conjSemigroupEquiv S e).IsComplexLinear :=
  (conjSemigroupEquiv S e).isComplexLinear_iff.mpr fun t z x' ↦ by
    simp only [conjSemigroupEquiv_apply, map_smul]
    exact (congrArg e.symm (hS.map_smul t z (e x'))).trans (e.symm.map_smul z (S t (e x')))

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_isExponentiallyStable_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (e : X' ≃ₗᵢ[ℂ] X) :
    IsExponentiallyStable (conjSemigroupEquiv S e) ↔ IsExponentiallyStable S := by
  constructor
  · rintro ⟨M, ω, hM, hω, hb⟩
    refine ⟨M, ω, hM, hω,
      TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
    have heq : S.realOperator t x = e ((conjSemigroupEquiv S e).realOperator t (e.symm x)) := by
      rw [conjSemigroupEquiv_realOperator]; simp
    rw [heq, e.norm_map]
    exact ((conjSemigroupEquiv S e).realOperator t).le_opNorm (e.symm x) |>.trans
      (by rw [e.symm.norm_map]; exact mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))
  · rintro ⟨M, ω, hM, hω, hb⟩
    refine ⟨M, ω, hM, hω,
      TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_⟩
    rw [conjSemigroupEquiv_realOperator, e.symm.norm_map]
    exact (S.realOperator t).le_opNorm (e x') |>.trans
      (by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x'))

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_complexGenerator_domain_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) (x' : X') :
    x' ∈ ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)).domain ↔
      e x' ∈ (S.complexGenerator hS).domain := by
  rw [(conjSemigroupEquiv S e).complexGenerator_domain, S.complexGenerator_domain,
    (conjSemigroupEquiv S e).mem_complexDomain_iff, S.mem_complexDomain_iff,
    (conjSemigroupEquiv S e).mem_domain_iff_tendsto, S.mem_domain_iff_tendsto]
  constructor
  · rintro ⟨y', hy'⟩
    refine ⟨e y', ?_⟩
    have ht : (fun t : ℝ ↦ (1 / t) • (S.realOperator t (e x') - e x')) =
        e ∘ (fun t : ℝ ↦ (1 / t) • ((conjSemigroupEquiv S e).realOperator t x' - x')) := by
      ext t
      have hsm : e ((1 / t) • ((conjSemigroupEquiv S e).realOperator t x' - x')) =
          (1 / t) • e ((conjSemigroupEquiv S e).realOperator t x' - x') :=
        (e.toLinearMap.restrictScalars ℝ).map_smul (1 / t) _
      rw [Function.comp_apply, hsm, conjSemigroupEquiv_realOperator, map_sub, e.apply_symm_apply]
    rw [ht]
    exact (e.isometry.continuous.tendsto y').comp hy'
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    have ht : (fun t : ℝ ↦ (1 / t) • ((conjSemigroupEquiv S e).realOperator t x' - x')) =
        e.symm ∘ (fun t : ℝ ↦ (1 / t) • (S.realOperator t (e x') - e x')) := by
      ext t
      have hsm : e.symm ((1 / t) • (S.realOperator t (e x') - e x')) =
          (1 / t) • e.symm (S.realOperator t (e x') - e x') :=
        (e.symm.toLinearMap.restrictScalars ℝ).map_smul (1 / t) _
      rw [Function.comp_apply, hsm, conjSemigroupEquiv_realOperator, map_sub, e.symm_apply_apply]
    rw [ht]
    exact (e.symm.isometry.continuous.tendsto y).comp hy

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_complexGenerator_apply
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X)
    (x' : ((conjSemigroupEquiv S e).complexGenerator
      (conjSemigroupEquiv_isComplexLinear hS e)).domain) :
    (((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)) x' : X') =
      e.symm ((S.complexGenerator hS) ⟨e (x' : X'),
        (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property⟩) := by
  let hS' := conjSemigroupEquiv_isComplexLinear hS e
  have hxDom : (x' : X') ∈ (conjSemigroupEquiv S e).complexDomain hS' := by
    rw [← (conjSemigroupEquiv S e).complexGenerator_domain hS']; exact x'.property
  have hxR : (x' : X') ∈ (conjSemigroupEquiv S e).domain :=
    ((conjSemigroupEquiv S e).mem_complexDomain_iff hS' _).mp hxDom
  have heDom : e (x' : X') ∈ S.complexDomain hS := by
    rw [← S.complexGenerator_domain hS]
    exact (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property
  have heR : e (x' : X') ∈ S.domain := (S.mem_complexDomain_iff hS _).mp heDom
  have h1 := (e.isometry.continuous.tendsto _).comp
    ((conjSemigroupEquiv S e).generator_tendsto ⟨(x' : X'), hxR⟩)
  have h2 : Tendsto
      (fun t : ℝ ↦ (1 / t) • (S.realOperator t (e (x' : X')) - e (x' : X')))
      (nhdsWithin 0 (Ioi 0))
      (nhds (e (((conjSemigroupEquiv S e).complexGenerator hS') x'))) := by
    rw [(conjSemigroupEquiv S e).complexGenerator_apply hS' x']
    refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    have hsm : e ((1 / t) • ((conjSemigroupEquiv S e).realOperator t (x' : X') - (x' : X'))) =
        (1 / t) • e ((conjSemigroupEquiv S e).realOperator t (x' : X') - (x' : X')) :=
      (e.toLinearMap.restrictScalars ℝ).map_smul (1 / t) _
    rw [hsm, conjSemigroupEquiv_realOperator, map_sub, e.apply_symm_apply]
  have heq := S.generator_eq_of_tendsto heR h2
  rw [S.complexGenerator_apply hS ⟨e (x' : X'), _⟩]
  exact ((congrArg e.symm heq).trans (e.symm_apply_apply _)).symm

theorem conjSemigroupEquiv_adjoint_domain_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) (y' : X') :
    y' ∈ ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)).adjoint.domain ↔
      e y' ∈ (S.complexGenerator hS).adjoint.domain := by
  let A := S.complexGenerator hS
  let A' := (conjSemigroupEquiv S e).complexGenerator (conjSemigroupEquiv_isComplexLinear hS e)
  have hdA : Dense (A.domain : Set X) := by
    dsimp [A]; rw [S.complexGenerator_domain]; exact S.dense_complexDomain hS
  have hdA' : Dense (A'.domain : Set X') := by
    dsimp [A']; rw [(conjSemigroupEquiv S e).complexGenerator_domain]
    exact (conjSemigroupEquiv S e).dense_complexDomain (conjSemigroupEquiv_isComplexLinear hS e)
  constructor
  · intro hy'
    refine LinearPMap.mem_adjoint_domain_of_exists (e y') ⟨e (A'.adjoint ⟨y', hy'⟩), fun x ↦ ?_⟩
    have hx' : e.symm (x : X) ∈ A'.domain := by
      rw [conjSemigroupEquiv_complexGenerator_domain_iff hS e, e.apply_symm_apply]; exact x.property
    have hfa := LinearPMap.adjoint_isFormalAdjoint hdA' ⟨y', hy'⟩ ⟨e.symm (x : X), hx'⟩
    rw [e.inner_map_eq_flip, hfa,
      conjSemigroupEquiv_complexGenerator_apply hS e ⟨e.symm (x : X), hx'⟩, ← e.inner_map_eq_flip]
    congr 2; exact Subtype.ext (e.apply_symm_apply (x : X))
  · intro hy
    refine LinearPMap.mem_adjoint_domain_of_exists y'
      ⟨e.symm (A.adjoint ⟨e y', hy⟩), fun x' ↦ ?_⟩
    have hx : e (x' : X') ∈ A.domain :=
      (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property
    have hfa := LinearPMap.adjoint_isFormalAdjoint hdA ⟨e y', hy⟩ ⟨e (x' : X'), hx⟩
    rw [e.symm.inner_map_eq_flip, e.symm_symm, hfa, e.inner_map_eq_flip,
      conjSemigroupEquiv_complexGenerator_apply hS e x']

theorem conjSemigroupEquiv_adjoint_apply
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X)
    (y' : ((conjSemigroupEquiv S e).complexGenerator
      (conjSemigroupEquiv_isComplexLinear hS e)).adjoint.domain) :
    (((conjSemigroupEquiv S e).complexGenerator
      (conjSemigroupEquiv_isComplexLinear hS e)).adjoint y' : X') =
      e.symm ((S.complexGenerator hS).adjoint ⟨e (y' : X'),
        (conjSemigroupEquiv_adjoint_domain_iff hS e (y' : X')).mp y'.property⟩) := by
  let A := S.complexGenerator hS
  let A' := (conjSemigroupEquiv S e).complexGenerator (conjSemigroupEquiv_isComplexLinear hS e)
  have hdA : Dense (A.domain : Set X) := by
    dsimp [A]; rw [S.complexGenerator_domain]; exact S.dense_complexDomain hS
  have hdA' : Dense (A'.domain : Set X') := by
    dsimp [A']; rw [(conjSemigroupEquiv S e).complexGenerator_domain]
    exact (conjSemigroupEquiv S e).dense_complexDomain (conjSemigroupEquiv_isComplexLinear hS e)
  refine LinearPMap.adjoint_apply_eq hdA' y' fun x' ↦ ?_
  have hx : e (x' : X') ∈ A.domain :=
    (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property
  have hfa := LinearPMap.adjoint_isFormalAdjoint hdA
    ⟨e (y' : X'), (conjSemigroupEquiv_adjoint_domain_iff hS e (y' : X')).mp y'.property⟩
    ⟨e (x' : X'), hx⟩
  rw [e.symm.inner_map_eq_flip, e.symm_symm, hfa, e.inner_map_eq_flip,
    conjSemigroupEquiv_complexGenerator_apply hS e x']

omit [CompleteSpace X] [CompleteSpace X'] in
private theorem conjSemigroupEquiv_isResolventAt
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) {lam : ℂ} {R : X →L[ℂ] X}
    (hR : LinearPMap.IsResolventAt (S.complexGenerator hS) lam R) :
    LinearPMap.IsResolventAt
      ((conjSemigroupEquiv S e).complexGenerator (conjSemigroupEquiv_isComplexLinear hS e)) lam
      ((e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (R.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) where
  mem_domain y' := by
    rw [conjSemigroupEquiv_complexGenerator_domain_iff hS e]
    change e (e.symm (R (e y'))) ∈ (S.complexGenerator hS).domain
    rw [e.apply_symm_apply]; exact hR.mem_domain (e y')
  smul_sub_apply y' := by
    let x' := e.symm (R (e y'))
    have hx'_dom : x' ∈ ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)).domain := by
      rw [conjSemigroupEquiv_complexGenerator_domain_iff hS e]
      simp only [x', LinearIsometryEquiv.apply_symm_apply]; exact hR.mem_domain (e y')
    change lam • x' - ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)) ⟨x', hx'_dom⟩ = y'
    rw [conjSemigroupEquiv_complexGenerator_apply hS e ⟨x', hx'_dom⟩]
    have h1 : lam • x' - e.symm ((S.complexGenerator hS) ⟨e x',
          (conjSemigroupEquiv_complexGenerator_domain_iff hS e x').mp hx'_dom⟩) =
        e.symm (lam • (R (e y')) - (S.complexGenerator hS) ⟨R (e y'), hR.mem_domain (e y')⟩) := by
      rw [map_sub, map_smul]; congr 1; congr 1
      exact congrArg (S.complexGenerator hS) (Subtype.ext (e.apply_symm_apply _))
    rw [h1, hR.smul_sub_apply (e y'), e.symm_apply_apply]
  apply_smul_sub x' := by
    have hx_dom : e (x' : X') ∈ (S.complexGenerator hS).domain :=
      (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property
    have he1 := conjSemigroupEquiv_complexGenerator_apply hS e x'
    change e.symm (R (e (lam • (x' : X') -
        ((conjSemigroupEquiv S e).complexGenerator
          (conjSemigroupEquiv_isComplexLinear hS e)) x'))) = (x' : X')
    rw [he1, map_sub, map_smul, e.apply_symm_apply]
    have hsub : (⟨e (x' : X'),
        (conjSemigroupEquiv_complexGenerator_domain_iff hS e (x' : X')).mp x'.property⟩ :
        (S.complexGenerator hS).domain) = ⟨e (x' : X'), hx_dom⟩ := rfl
    rw [hsub, hR.apply_smul_sub ⟨e (x' : X'), hx_dom⟩, e.symm_apply_apply]

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_resolventSet
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) (lam : ℂ) :
    lam ∈ ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)).resolventSet ↔
      lam ∈ (S.complexGenerator hS).resolventSet := by
  let S' := conjSemigroupEquiv S e
  let hS' := conjSemigroupEquiv_isComplexLinear hS e
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  constructor
  · rintro ⟨R', hR'⟩
    refine ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (R'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap), ⟨fun y ↦ ?_, fun y ↦ ?_,
        fun x ↦ ?_⟩⟩
    · have hdom := hR'.mem_domain (e.symm y)
      rw [conjSemigroupEquiv_complexGenerator_domain_iff hS e] at hdom; simpa using hdom
    · have hs := hR'.smul_sub_apply (e.symm y)
      have he_eq : e (lam • R' (e.symm y) - (S'.complexGenerator hS')
          ⟨R' (e.symm y), hR'.mem_domain (e.symm y)⟩) = y := by rw [hs, e.apply_symm_apply]
      rw [map_sub, map_smul, conjSemigroupEquiv_complexGenerator_apply hS e,
        e.apply_symm_apply] at he_eq; exact he_eq
    · have hx' : e.symm (x : X) ∈ (S'.complexGenerator hS').domain := by
        rw [conjSemigroupEquiv_complexGenerator_domain_iff hS e, e.apply_symm_apply]
        exact x.property
      have ha := hR'.apply_smul_sub ⟨e.symm (x : X), hx'⟩
      rw [conjSemigroupEquiv_complexGenerator_apply hS e ⟨e.symm (x : X), hx'⟩] at ha
      have ha2 : e (R' (lam • e.symm (x : X) - e.symm ((S.complexGenerator hS)
          ⟨e (e.symm (x : X)),
            (conjSemigroupEquiv_complexGenerator_domain_iff hS e _).mp hx'⟩))) =
          (x : X) := by rw [ha, e.apply_symm_apply]
      have hsub : (⟨e (e.symm (x : X)),
          (conjSemigroupEquiv_complexGenerator_domain_iff hS e _).mp hx'⟩ :
          (S.complexGenerator hS).domain) = x := Subtype.ext (e.apply_symm_apply (x : X))
      rw [hsub] at ha2
      change e (R' (e.symm (lam • (x : X) - (S.complexGenerator hS) x))) = (x : X)
      simpa only [map_sub, map_smul] using ha2
  · rintro ⟨R, hR⟩; exact ⟨_, conjSemigroupEquiv_isResolventAt hS e hR⟩

omit [CompleteSpace X] [CompleteSpace X'] in
theorem conjSemigroupEquiv_resolvent_apply
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) {lam : ℂ}
    (hlam : lam ∈ (S.complexGenerator hS).resolventSet) (y' : X') :
    LinearPMap.resolvent
        ((conjSemigroupEquiv S e).complexGenerator (conjSemigroupEquiv_isComplexLinear hS e))
        lam y' =
      e.symm (LinearPMap.resolvent (S.complexGenerator hS) lam (e y')) := by
  have hR := LinearPMap.isResolventAt_resolvent hlam
  have heq := LinearPMap.resolvent_eq_of_isResolventAt (conjSemigroupEquiv_isResolventAt hS e hR)
  exact congrArg (fun f ↦ f y') heq

/-- Unitary transport of a partial linear observation map `obsLambda : X →ₗ.[ℂ] Y` along
`e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def conjObsLambda (e : X' ≃ₗᵢ[ℂ] X) (obsLambda : X →ₗ.[ℂ] Y) : X' →ₗ.[ℂ] Y where
  domain := obsLambda.domain.comap e.toLinearMap
  toFun :=
    { toFun := fun x' ↦ obsLambda ⟨e (x' : X'), x'.property⟩
      map_add' := fun x1 x2 ↦ by
        have h1 : (⟨e ((x1 + x2 : obsLambda.domain.comap e.toLinearMap) : X'),
            (x1 + x2).property⟩ : obsLambda.domain) =
            ⟨e (x1 : X'), x1.property⟩ + ⟨e (x2 : X'), x2.property⟩ :=
          Subtype.ext (e.map_add _ _)
        rw [h1, obsLambda.map_add]
      map_smul' := fun c x1 ↦ by
        have h1 : (⟨e ((c • x1 : obsLambda.domain.comap e.toLinearMap) : X'),
            (c • x1).property⟩ : obsLambda.domain) =
            c • ⟨e (x1 : X'), x1.property⟩ :=
          Subtype.ext (e.map_smul c _)
        rw [h1, obsLambda.map_smul]; rfl }

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] in
@[simp] theorem conjObsLambda_mem_domain_iff (e : X' ≃ₗᵢ[ℂ] X) (obsLambda : X →ₗ.[ℂ] Y) (x' : X') :
    x' ∈ (conjObsLambda e obsLambda).domain ↔ e x' ∈ obsLambda.domain := Iff.rfl

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] in
@[simp] theorem conjObsLambda_apply (e : X' ≃ₗᵢ[ℂ] X) (obsLambda : X →ₗ.[ℂ] Y)
    (x' : (conjObsLambda e obsLambda).domain) :
    conjObsLambda e obsLambda x' = obsLambda ⟨e (x' : X'), x'.property⟩ := rfl

/-- Transport map on adjoint generator domains induced by a unitary equivalence
`e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def conjAdjDomainMap
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X' ≃ₗᵢ[ℂ] X) :
    ((conjSemigroupEquiv S e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear hS e)).adjoint.domain →ₗ[ℂ]
      (S.complexGenerator hS).adjoint.domain where
  toFun phi' := ⟨e (phi' : X'),
    (conjSemigroupEquiv_adjoint_domain_iff hS e (phi' : X')).mp phi'.property⟩
  map_add' _ _ := Subtype.ext (e.map_add _ _)
  map_smul' c _ := Subtype.ext (e.map_smul c _)

/-- Unitary transport of an `AdmissibleControlOperator` from $X$ to $X'$ along
`e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def AdmissibleControlOperator.conjIsometry
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {obsLambda : X →ₗ.[ℂ] Y} (ch : AdmissibleControlOperator S hS obsLambda U)
    (e : X' ≃ₗᵢ[ℂ] X) :
    AdmissibleControlOperator (conjSemigroupEquiv S e) (conjSemigroupEquiv_isComplexLinear hS e)
      (conjObsLambda e obsLambda) U where
  controlAdj := ch.controlAdj.comp (conjAdjDomainMap hS e)
  feedthrough := ch.feedthrough
  inputMap t u := e.symm (ch.inputMap t u)
  inputMap_nonpos u ht := by rw [ch.inputMap_nonpos u ht, map_zero]
  inputMap_congr ht hae := by rw [ch.inputMap_congr ht hae]
  inputMap_add t {_ _} hu1 hu2 := by rw [ch.inputMap_add t hu1 hu2, map_add]
  inputMap_smul t c {_} hu := by rw [ch.inputMap_smul t c hu, map_smul]
  inputMap_cocycle hs ht hu := by
    rw [ch.inputMap_cocycle hs ht hu, map_add, conjSemigroupEquiv_realOperator, e.apply_symm_apply]
  inputMap_bound_unit := by
    obtain ⟨C_in, hC_nn, hbound⟩ := ch.inputMap_bound_unit
    exact ⟨C_in, hC_nn, fun {t u} ht ht1 hu ↦ by rw [e.symm.norm_map]; exact hbound ht ht1 hu⟩
  inputMap_weak {u} hu t phi' ht := by
    let phi : (S.complexGenerator hS).adjoint.domain := conjAdjDomainMap hS e phi'
    have hw := ch.inputMap_weak hu t phi ht
    have hlhs : ⟪e.symm (ch.inputMap t u), (phi' : X')⟫_ℂ = ⟪ch.inputMap t u, (phi : X)⟫_ℂ := by
      have h1 : (phi' : X') = e.symm (phi : X) := (e.symm_apply_apply (phi' : X')).symm
      rw [h1, e.symm.inner_map_map]
    rw [hlhs, hw]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hadj := conjSemigroupEquiv_adjoint_apply hS e phi'
    have hctl : (ch.controlAdj.comp (conjAdjDomainMap hS e)) phi' = ch.controlAdj phi := rfl
    rw [hadj, e.symm.inner_map_map, hctl]; rfl
  traj_obs_l2 := by
    obtain ⟨C_io, hC_nn, hio⟩ := ch.traj_obs_l2
    refine ⟨C_io, hC_nn, fun {u} hu ↦ ?_⟩
    obtain ⟨y, hy_l2, hy_ae, hy_b⟩ := hio hu
    refine ⟨y, hy_l2, ?_, hy_b⟩
    filter_upwards [hy_ae] with t ⟨hx, hyt⟩
    have hx' : e.symm (ch.inputMap t u) ∈ (conjObsLambda e obsLambda).domain := by
      rw [conjObsLambda_mem_domain_iff, e.apply_symm_apply]; exact hx
    refine ⟨hx', ?_⟩
    rw [hyt, conjObsLambda_apply]
    have hsub : (⟨e (e.symm (ch.inputMap t u)), hx'⟩ : obsLambda.domain) =
        ⟨ch.inputMap t u, hx⟩ := Subtype.ext (e.apply_symm_apply _)
    rw [hsub]

/-- Unitary transport of a `RegularLinearSystem` along `e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def RegularLinearSystem.conjIsometry (sys : RegularLinearSystem X U Y)
    (e : X' ≃ₗᵢ[ℂ] X) : RegularLinearSystem X' U Y where
  semigroup := conjSemigroupEquiv sys.semigroup e
  isComplexLinear := conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e
  controlAdj := sys.controlAdj.comp (conjAdjDomainMap sys.isComplexLinear e)
  controlAdj_bound {lambda} hlam := by
    have hlam' : lambda ∈ LinearPMap.resolventSet (sys.semigroup.complexGenerator
        sys.isComplexLinear) :=
      (conjSemigroupEquiv_resolventSet sys.isComplexLinear e lambda).mp hlam
    obtain ⟨C_b, hCb_nn, hb⟩ := sys.controlAdj_bound hlam'
    refine ⟨C_b, hCb_nn, fun u phi' ↦ ?_⟩
    let phi : (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain :=
      conjAdjDomainMap sys.isComplexLinear e phi'
    have hadj : ((conjSemigroupEquiv sys.semigroup e).complexGenerator
          (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint phi' =
        e.symm ((sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi) :=
      conjSemigroupEquiv_adjoint_apply sys.isComplexLinear e phi'
    have hphi_eq : e.symm (phi : X) = (phi' : X') := e.symm_apply_apply (phi' : X')
    have hnorm : ‖starRingEnd ℂ lambda • (phi' : X') -
          ((conjSemigroupEquiv sys.semigroup e).complexGenerator
            (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint phi'‖ =
        ‖starRingEnd ℂ lambda • (phi : X) -
          (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi‖ := by
      rw [hadj, ← hphi_eq, ← map_smul, ← map_sub, e.symm.norm_map]
    rw [hnorm]; exact hb u phi
  obsLambda := conjObsLambda e sys.obsLambda
  domain_le_obsLambda x' hx' := by
    rw [conjSemigroupEquiv_complexGenerator_domain_iff sys.isComplexLinear e] at hx'
    rw [conjObsLambda_mem_domain_iff]; exact sys.domain_le_obsLambda hx'
  feedthrough := sys.feedthrough
  controlChannel := sys.controlChannel.conjIsometry e
  controlChannel_adj_eq :=
    congrArg (·.comp (conjAdjDomainMap sys.isComplexLinear e)) sys.controlChannel_adj_eq
  controlChannel_feedthrough_eq := sys.controlChannel_feedthrough_eq
  unforced_obs_l2 := by
    obtain ⟨C_obs, hC_nn, hobs⟩ := sys.unforced_obs_l2
    refine ⟨C_obs, hC_nn, fun x0' ↦ ?_⟩
    obtain ⟨y, hy_l2, hy_ae, hy_b⟩ := hobs (e x0')
    refine ⟨y, hy_l2, ?_, ?_⟩
    · filter_upwards [hy_ae] with t ⟨hx, hyt⟩
      have hx' : (conjSemigroupEquiv sys.semigroup e).realOperator t x0' ∈
          (conjObsLambda e sys.obsLambda).domain := by
        rw [conjObsLambda_mem_domain_iff, conjSemigroupEquiv_realOperator, e.apply_symm_apply]
        exact hx
      refine ⟨hx', ?_⟩
      rw [hyt, conjObsLambda_apply]
      have hsub : (⟨e ((conjSemigroupEquiv sys.semigroup e).realOperator t x0'), hx'⟩ :
          sys.obsLambda.domain) = ⟨sys.semigroup.realOperator t (e x0'), hx⟩ :=
        Subtype.ext (by simp [conjSemigroupEquiv_realOperator])
      rw [hsub]
    · simpa only [e.norm_map] using hy_b
  stateInput_obs_l2 := by
    obtain ⟨C_sio, hC_nn, hsio⟩ := sys.stateInput_obs_l2
    refine ⟨C_sio, hC_nn, fun {f'} hf' ↦ ?_⟩
    let f : ℝ → X := fun s ↦ e (f' s)
    have hf : MemL2Loc f := hf'.comp_clm e.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨yf, hyf_l2, hyf_ae, hyf_b⟩ := hsio hf
    refine ⟨yf, hyf_l2, ?_, ?_⟩
    · filter_upwards [hyf_ae] with t ⟨hx, hyt⟩
      have hint_eq : (∫ s in Ioc 0 t,
            (conjSemigroupEquiv sys.semigroup e).realOperator (t - s) (f' s)) =
          e.symm (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s)) := by
        have hfun : (fun s ↦ (conjSemigroupEquiv sys.semigroup e).realOperator (t - s) (f' s)) =
            fun s ↦ e.symm (sys.semigroup.realOperator (t - s) (f s)) := by
          ext s; rw [conjSemigroupEquiv_realOperator]
        rw [hfun]
        exact e.symm.toLinearIsometry.integral_comp_comm _
      have hx' : (∫ s in Ioc 0 t,
            (conjSemigroupEquiv sys.semigroup e).realOperator (t - s) (f' s)) ∈
          (conjObsLambda e sys.obsLambda).domain := by
        rw [conjObsLambda_mem_domain_iff, hint_eq, e.apply_symm_apply]; exact hx
      refine ⟨hx', ?_⟩
      have hval : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s)) =
          e (∫ s in Ioc 0 t,
            (conjSemigroupEquiv sys.semigroup e).realOperator (t - s) (f' s)) := by
        rw [hint_eq, e.apply_symm_apply]
      have hsub : (⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s), hx⟩ :
          sys.obsLambda.domain) =
          ⟨e (∫ s in Ioc 0 t,
            (conjSemigroupEquiv sys.semigroup e).realOperator (t - s) (f' s)),
            (conjObsLambda_mem_domain_iff e sys.obsLambda _).mp hx'⟩ :=
        Subtype.ext hval
      exact hyt.trans ((congrArg sys.obsLambda hsub).trans
        (conjObsLambda_apply e sys.obsLambda ⟨_, hx'⟩).symm)
    · have hnorm_f : ∫ t in Ioc 0 1, ‖f t‖ ^ 2 = ∫ t in Ioc 0 1, ‖f' t‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        dsimp [f]; rw [e.norm_map]
      rw [← hnorm_f]; exact hyf_b
  transferOp := sys.transferOp
  transferOp_spec {lambda} hlam u x_lam' hweak' := by
    have hlam' : lambda ∈ LinearPMap.resolventSet (sys.semigroup.complexGenerator
        sys.isComplexLinear) :=
      (conjSemigroupEquiv_resolventSet sys.isComplexLinear e lambda).mp hlam
    have hweak : ∀ phi : (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain,
        starRingEnd ℂ lambda * ⟪e x_lam', (phi : X)⟫_ℂ =
          ⟪e x_lam', (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ +
            ⟪u, sys.controlAdj phi⟫_ℂ := fun phi ↦ by
      let phi' : ((conjSemigroupEquiv sys.semigroup e).complexGenerator
          (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint.domain :=
        ⟨e.symm (phi : X), by
          rw [conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e, e.apply_symm_apply]
          exact phi.property⟩
      have hw := hweak' phi'
      have hadj : ((conjSemigroupEquiv sys.semigroup e).complexGenerator
            (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint phi' =
          e.symm ((sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi) := by
        have h1 := conjSemigroupEquiv_adjoint_apply sys.isComplexLinear e phi'
        convert h1 using 2
        exact congrArg _ (Subtype.ext (e.apply_symm_apply (phi : X)).symm)
      have hctl : sys.controlAdj ⟨e (phi' : X'),
            (conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e (phi' : X')).mp
              phi'.property⟩ = sys.controlAdj phi :=
        congrArg sys.controlAdj (Subtype.ext (e.apply_symm_apply (phi : X)))
      change starRingEnd ℂ lambda * ⟪x_lam', e.symm (phi : X)⟫_ℂ =
        ⟪x_lam', _⟫_ℂ + ⟪u, _⟫_ℂ at hw
      rw [hadj] at hw
      have hw' : starRingEnd ℂ lambda * ⟪x_lam', e.symm (phi : X)⟫_ℂ =
          ⟪x_lam', e.symm ((sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi)⟫_ℂ +
            ⟪u, sys.controlAdj phi⟫_ℂ := by
        convert hw using 2; rw [← hctl]; rfl
      simpa only [e.inner_map_eq_flip] using hw'
    obtain ⟨hx, hspec⟩ := sys.transferOp_spec hlam' u (e x_lam') hweak
    exact ⟨hx, hspec⟩
  obsResolvent lam := (sys.obsResolvent lam).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obsResolvent_spec {lambda} hlam x' := by
    have hlam' : lambda ∈ LinearPMap.resolventSet (sys.semigroup.complexGenerator
        sys.isComplexLinear) :=
      (conjSemigroupEquiv_resolventSet sys.isComplexLinear e lambda).mp hlam
    have hspec := sys.obsResolvent_spec hlam' (e x')
    change sys.obsResolvent lambda (e x') = _
    rw [hspec, conjObsLambda_apply]
    have hval : LinearPMap.resolvent
          (sys.semigroup.complexGenerator sys.isComplexLinear) lambda (e x') =
        e (LinearPMap.resolvent ((conjSemigroupEquiv sys.semigroup e).complexGenerator
          (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)) lambda x') := by
      rw [conjSemigroupEquiv_resolvent_apply sys.isComplexLinear e hlam' x', e.apply_symm_apply]
    have hsub : (⟨LinearPMap.resolvent
          (sys.semigroup.complexGenerator sys.isComplexLinear) lambda (e x'),
        sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam' (e x'))⟩ :
        sys.obsLambda.domain) =
        ⟨e (LinearPMap.resolvent ((conjSemigroupEquiv sys.semigroup e).complexGenerator
          (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)) lambda x'),
        sys.domain_le_obsLambda ((conjSemigroupEquiv_complexGenerator_domain_iff
          sys.isComplexLinear e _).mp (LinearPMap.resolvent_mem_domain hlam x'))⟩ :=
      Subtype.ext hval
    exact congrArg sys.obsLambda hsub
  obsLambda_tendsto x' := by
    have ht := sys.obsLambda_tendsto ⟨e (x' : X'), x'.property⟩
    refine ht.congr fun r ↦ ?_
    change sys.obsResolvent (r : ℂ) ((r : ℂ) • e (x' : X')) =
      sys.obsResolvent (r : ℂ) (e ((r : ℂ) • (x' : X')))
    rw [e.map_smul]
  transferOp_tendsto := sys.transferOp_tendsto
  traj_obs_integral {x0' u f' y t} ht hu hf' hy hae hX' := by
    let f : ℝ → X := fun s ↦ e (f' s)
    have hf : MemL2Loc f := hf'.comp_clm e.toContinuousLinearEquiv.toContinuousLinearMap
    have hint_s : ∀ s : ℝ,
        (conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            (∫ r in Ioc 0 s, (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)) =
          e.symm (sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)) := fun s ↦ by
      have hfun : (fun r ↦ (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)) =
          fun r ↦ e.symm (sys.semigroup.realOperator (s - r) (f r)) := by
        ext r; rw [conjSemigroupEquiv_realOperator]
      have hic := e.symm.toLinearIsometry.integral_comp_comm
        (μ := volume.restrict (Ioc 0 s)) (fun r ↦ sys.semigroup.realOperator (s - r) (f r))
      have hsub : (conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            (∫ r in Ioc 0 s, (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)) =
          e.symm (sys.semigroup.realOperator s (e x0')) +
            e.symm (sys.controlChannel.inputMap s u) +
            e.symm (∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)) := by
        rw [conjSemigroupEquiv_realOperator, hfun]
        exact congrArg (_ + _ + ·) hic
      rw [hsub, ← e.symm.map_add, ← e.symm.map_add]
    have hae' : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : (sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)) ∈ sys.obsLambda.domain,
          y s = sys.obsLambda ⟨sys.semigroup.realOperator s (e x0') +
              sys.controlChannel.inputMap s u +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r), hx⟩ +
            sys.feedthrough (u s) := by
      filter_upwards [hae] with s ⟨hx, hys⟩
      have hxs : (sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)) ∈ sys.obsLambda.domain := by
        have hx1 : e ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)) ∈
            sys.obsLambda.domain := hx
        rwa [hint_s s, e.apply_symm_apply] at hx1
      refine ⟨hxs, ?_⟩
      have hval : e ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)) =
          sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r) := by
        rw [hint_s s, e.apply_symm_apply]
      have hsub : (⟨e ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)),
            (conjObsLambda_mem_domain_iff e sys.obsLambda _).mp hx⟩ :
          sys.obsLambda.domain) =
          ⟨sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r), hxs⟩ :=
        Subtype.ext hval
      exact hys.trans (congrArg (· + sys.feedthrough (u s))
        ((conjObsLambda_apply e sys.obsLambda ⟨_, hx⟩).trans (congrArg sys.obsLambda hsub)))
    have hint_t : (∫ s in Ioc 0 t,
          ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r))) =
        e.symm (∫ s in Ioc 0 t,
          (sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r))) := by
      simp_rw [hint_s]
      exact e.symm.toLinearIsometry.integral_comp_comm _
    have hX : (∫ s in Ioc 0 t,
          (sys.semigroup.realOperator s (e x0') + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r))) ∈
        sys.obsLambda.domain := by
      have hX1 : e (∫ s in Ioc 0 t,
          ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r))) ∈
          sys.obsLambda.domain := hX'
      rwa [hint_t, e.apply_symm_apply] at hX1
    have hres := sys.traj_obs_integral ht hu hf hy hae' hX
    have hval_t : e (∫ s in Ioc 0 t,
          ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r))) =
        ∫ s in Ioc 0 t, (sys.semigroup.realOperator s (e x0') +
          sys.controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)) := by
      rw [hint_t, e.apply_symm_apply]
    have hsub : (⟨e (∫ s in Ioc 0 t,
          ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r))),
          (conjObsLambda_mem_domain_iff e sys.obsLambda _).mp hX'⟩ :
        sys.obsLambda.domain) =
        ⟨∫ s in Ioc 0 t, (sys.semigroup.realOperator s (e x0') +
          sys.controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)), hX⟩ :=
      Subtype.ext hval_t
    have hobs : conjObsLambda e sys.obsLambda ⟨∫ s in Ioc 0 t,
          ((conjSemigroupEquiv sys.semigroup e).realOperator s x0' +
            e.symm (sys.controlChannel.inputMap s u) +
            ∫ r in Ioc 0 s,
              (conjSemigroupEquiv sys.semigroup e).realOperator (s - r) (f' r)), hX'⟩ =
        sys.obsLambda ⟨∫ s in Ioc 0 t, (sys.semigroup.realOperator s (e x0') +
          sys.controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (f r)), hX⟩ :=
      (conjObsLambda_apply e sys.obsLambda ⟨_, hX'⟩).trans (congrArg sys.obsLambda hsub)
    exact (congrArg (· + sys.feedthrough (∫ s in Ioc 0 t, u s)) hobs).trans hres

private theorem linearPMap_apply_congr {E F : Type*}
    [NormedAddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    {T₁ T₂ : E →ₗ.[ℂ] F} (h : T₁ = T₂) (x₁ : T₁.domain) (x₂ : T₂.domain)
    (hx : (x₁ : E) = (x₂ : E)) : T₁ x₁ = T₂ x₂ := by
  subst h
  exact congrArg T₁ (Subtype.ext hx)

private theorem linearPMap_adjoint_apply_congr {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T₁ T₂ : E →ₗ.[ℂ] E} (h : T₁ = T₂) (x₁ : T₁.adjoint.domain) (x₂ : T₂.adjoint.domain)
    (hx : (x₁ : E) = (x₂ : E)) : (T₁.adjoint x₁ : E) = (T₂.adjoint x₂ : E) := by
  subst h
  cases x₁; cases x₂
  simp only at hx
  subst hx
  rfl

private theorem linearPMap_resolvent_congr {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T₁ T₂ : E →ₗ.[ℂ] E} (h : T₁ = T₂) (lam : ℂ) (x : E) :
    T₁.resolvent lam x = T₂.resolvent lam x := by subst h; rfl

/-- Unitary transport of a `PlantWithDisturbance` along `e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def PlantWithDisturbance.conjIsometry (plant : PlantWithDisturbance X U U_d Y)
    (e : X' ≃ₗᵢ[ℂ] X) : PlantWithDisturbance X' U U_d Y where
  toRegularLinearSystem := plant.toRegularLinearSystem.conjIsometry e
  distControlAdj := plant.distControlAdj.comp (conjAdjDomainMap plant.isComplexLinear e)
  distFeedthrough := plant.distFeedthrough
  distChannel := plant.distChannel.conjIsometry e
  distChannel_adj_eq :=
    congrArg (·.comp (conjAdjDomainMap plant.isComplexLinear e)) plant.distChannel_adj_eq
  distChannel_feedthrough_eq := plant.distChannel_feedthrough_eq

private theorem conjIsometry_generator_eq (sys : RegularLinearSystem X U Y) (e : X' ≃ₗᵢ[ℂ] X) :
    (sys.conjIsometry e).generator = (conjSemigroupEquiv sys.semigroup e).complexGenerator
      (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e) := rfl

private theorem conjIsometry_obsLambda (sys : RegularLinearSystem X U Y) (e : X' ≃ₗᵢ[ℂ] X) :
    (sys.conjIsometry e).obsLambda = conjObsLambda e sys.obsLambda := rfl

private theorem conjIsometry_feedthrough (sys : RegularLinearSystem X U Y) (e : X' ≃ₗᵢ[ℂ] X) :
    (sys.conjIsometry e).feedthrough = sys.feedthrough := rfl

/-- Unitary transport of `FeedbackStabilizable` along `e : X' ≃ₗᵢ[ℂ] X`. -/
@[expose] def FeedbackStabilizable.conjIsometry {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (e : X' ≃ₗᵢ[ℂ] X) :
    FeedbackStabilizable (sys.conjIsometry e) where
  K0 := stab.K0.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp stab.L
  stateFeedbackSemigroup := conjSemigroupEquiv stab.stateFeedbackSemigroup e
  stateFeedback_isComplexLinear :=
    conjSemigroupEquiv_isComplexLinear stab.stateFeedback_isComplexLinear e
  stateFeedback_stable :=
    (conjSemigroupEquiv_isExponentiallyStable_iff e).mpr stab.stateFeedback_stable
  stateFeedback_generator_weak x' phi' := by
    have hxK : e (x' : X') ∈
        (stab.stateFeedbackSemigroup.complexGenerator
          stab.stateFeedback_isComplexLinear).domain :=
      (conjSemigroupEquiv_complexGenerator_domain_iff stab.stateFeedback_isComplexLinear e
        (x' : X')).mp x'.property
    have hphi_dom : (phi' : X') ∈ ((conjSemigroupEquiv sys.semigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint.domain := by
      simpa only [conjIsometry_generator_eq] using phi'.property
    let psi' : ((conjSemigroupEquiv sys.semigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint.domain :=
      ⟨(phi' : X'), hphi_dom⟩
    have hphi : e (phi' : X') ∈ sys.generator.adjoint.domain := by
      rw [sys.generator_def]
      exact (conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e (phi' : X')).mp hphi_dom
    have hphi_cg : e (phi' : X') ∈
        (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain := by
      simpa only [sys.generator_def] using hphi
    have hw := stab.stateFeedback_generator_weak ⟨e (x' : X'), hxK⟩ ⟨e (phi' : X'), hphi⟩
    rw [conjSemigroupEquiv_complexGenerator_apply stab.stateFeedback_isComplexLinear e x',
      e.symm.inner_map_eq_flip, e.symm_symm, hw]
    change ⟪e (x' : X'), sys.generator.adjoint ⟨e (phi' : X'), hphi⟩⟫_ℂ +
        ⟪stab.K0 (e (x' : X')), sys.controlAdj ⟨e (phi' : X'), hphi⟩⟫_ℂ =
      ⟪(x' : X'), (sys.conjIsometry e).generator.adjoint phi'⟫_ℂ +
        ⟪stab.K0 (e (x' : X')), (sys.conjIsometry e).controlAdj phi'⟫_ℂ
    have hadj : ((sys.conjIsometry e).generator.adjoint phi' : X') =
        e.symm (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩) := by
      have h1 := linearPMap_adjoint_apply_congr (conjIsometry_generator_eq sys e) phi' psi' rfl
      have h2 := conjSemigroupEquiv_adjoint_apply sys.isComplexLinear e psi'
      have h3 : (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩ : X) =
          ((sys.semigroup.complexGenerator sys.isComplexLinear).adjoint
            ⟨e (psi' : X'), hphi_cg⟩ : X) :=
        linearPMap_adjoint_apply_congr sys.generator_def _ _ rfl
      rw [h1, h2, ← h3]
    have hctl : (sys.conjIsometry e).controlAdj phi' =
        sys.controlAdj ⟨e (phi' : X'), hphi⟩ := by
      have hsub : (⟨e (phi' : X'), (conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e
          (phi' : X')).mp phi'.property⟩ :
          (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain) =
          ⟨e (phi' : X'), hphi⟩ := Subtype.ext rfl
      exact congrArg sys.controlAdj hsub
    have hinner : ⟪(x' : X'), e.symm (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩ : X)⟫_ℂ =
        ⟪e (x' : X'), (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩ : X)⟫_ℂ :=
      (e.inner_map_map _ _).symm.trans (congrArg (⟪e (x' : X'), ·⟫_ℂ) (e.apply_symm_apply _))
    rw [hadj, hctl, hinner]
  outputInjectionSemigroup := conjSemigroupEquiv stab.outputInjectionSemigroup e
  outputInjection_isComplexLinear :=
    conjSemigroupEquiv_isComplexLinear stab.outputInjection_isComplexLinear e
  outputInjection_stable :=
    (conjSemigroupEquiv_isExponentiallyStable_iff e).mpr stab.outputInjection_stable
  outputInjection_domain_le_generator x' hx' := by
    rw [conjSemigroupEquiv_complexGenerator_domain_iff
      stab.outputInjection_isComplexLinear e] at hx'
    rw [conjIsometry_generator_eq]
    rw [conjSemigroupEquiv_complexGenerator_domain_iff sys.isComplexLinear e]
    exact stab.outputInjection_domain_le_generator hx'
  outputInjection_generator_apply x' := by
    have hx' : (x' : X') ∈ ((conjSemigroupEquiv sys.semigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).domain := by
      simpa only [conjIsometry_generator_eq] using x'.property
    have hx : e (x' : X') ∈ sys.generator.domain := by
      rw [sys.generator_def]
      exact (conjSemigroupEquiv_complexGenerator_domain_iff sys.isComplexLinear e (x' : X')).mp hx'
    obtain ⟨hxL, happ⟩ := stab.outputInjection_generator_apply ⟨e (x' : X'), hx⟩
    have hxL' : (x' : X') ∈ ((conjSemigroupEquiv stab.outputInjectionSemigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear stab.outputInjection_isComplexLinear e)).domain := by
      rw [conjSemigroupEquiv_complexGenerator_domain_iff stab.outputInjection_isComplexLinear e]
      exact hxL
    refine ⟨hxL', ?_⟩
    rw [conjSemigroupEquiv_complexGenerator_apply stab.outputInjection_isComplexLinear e
      ⟨(x' : X'), hxL'⟩]
    have hsub : (⟨e (x' : X'), (conjSemigroupEquiv_complexGenerator_domain_iff
        stab.outputInjection_isComplexLinear e (x' : X')).mp hxL'⟩ :
        (stab.outputInjectionSemigroup.complexGenerator
          stab.outputInjection_isComplexLinear).domain) = ⟨e (x' : X'), hxL⟩ := rfl
    rw [hsub, happ, map_add]
    have hgen' : e.symm (sys.generator ⟨e (x' : X'), hx⟩) =
        (sys.conjIsometry e).generator x' := by
      rw [linearPMap_apply_congr (conjIsometry_generator_eq sys e) x' ⟨(x' : X'), hx'⟩ rfl,
        conjSemigroupEquiv_complexGenerator_apply sys.isComplexLinear e ⟨(x' : X'), hx'⟩]
      exact congrArg e.symm (linearPMap_apply_congr sys.generator_def _ _ rfl)
    have hobs' : e.symm (stab.L (sys.obsLambda ⟨e (x' : X'), sys.domain_le_obsLambda hx⟩)) =
        (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp stab.L)
          ((sys.conjIsometry e).obsLambda
            ⟨(x' : X'), (sys.conjIsometry e).domain_le_obsLambda x'.property⟩) := by
      have hmem : (x' : X') ∈ (conjObsLambda e sys.obsLambda).domain := by
        simpa only [conjIsometry_obsLambda] using
          (sys.conjIsometry e).domain_le_obsLambda x'.property
      have h1 : (sys.conjIsometry e).obsLambda
            ⟨(x' : X'), (sys.conjIsometry e).domain_le_obsLambda x'.property⟩ =
          conjObsLambda e sys.obsLambda ⟨(x' : X'), hmem⟩ :=
        linearPMap_apply_congr (conjIsometry_obsLambda sys e) _ _ rfl
      rw [h1, conjObsLambda_apply]
      have hsub2 : (⟨e (x' : X'), hmem⟩ : sys.obsLambda.domain) =
          ⟨e (x' : X'), sys.domain_le_obsLambda hx⟩ := Subtype.ext rfl
      rw [hsub2]; rfl
    rw [hgen', hobs']

private theorem conjIsometry_stateFeedbackGenerator_eq {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (e : X' ≃ₗᵢ[ℂ] X) :
    (stab.conjIsometry e).stateFeedbackGenerator =
      (conjSemigroupEquiv stab.stateFeedbackSemigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear stab.stateFeedback_isComplexLinear e) := rfl

private theorem conjIsometry_K0 {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (e : X' ≃ₗᵢ[ℂ] X) (x' : X') :
    (stab.conjIsometry e).K0 x' = stab.K0 (e x') := rfl

theorem transferFunPKI_conjIsometry {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (e : X' ≃ₗᵢ[ℂ] X) {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (x' : X') :
    (stab.conjIsometry e).transferFunPKI lambda x' = stab.transferFunPKI lambda (e x') := by
  have hAK' : lambda ∈ LinearPMap.resolventSet (stab.conjIsometry e).stateFeedbackGenerator := by
    rw [conjIsometry_stateFeedbackGenerator_eq]
    exact (conjSemigroupEquiv_resolventSet stab.stateFeedback_isComplexLinear e lambda).mpr hAK
  have hspec' := (stab.conjIsometry e).transferFunPKI_spec hAK' x'
  have hspec := stab.transferFunPKI_spec hAK (e x')
  have hres : LinearPMap.resolvent (stab.conjIsometry e).stateFeedbackGenerator lambda x' =
      e.symm (LinearPMap.resolvent stab.stateFeedbackGenerator lambda (e x')) := by
    rw [linearPMap_resolvent_congr (conjIsometry_stateFeedbackGenerator_eq stab e)]
    exact conjSemigroupEquiv_resolvent_apply stab.stateFeedback_isComplexLinear e hAK x'
  rw [hspec', hspec]
  have hobs : (sys.conjIsometry e).obsLambda ⟨LinearPMap.resolvent
        (stab.conjIsometry e).stateFeedbackGenerator lambda x',
      (stab.conjIsometry e).stateFeedback_domain_le_obsLambda
        (LinearPMap.resolvent_mem_domain hAK' x')⟩ =
      sys.obsLambda ⟨LinearPMap.resolvent stab.stateFeedbackGenerator lambda (e x'),
        stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hAK (e x'))⟩ := by
    have hmem : LinearPMap.resolvent (stab.conjIsometry e).stateFeedbackGenerator lambda x' ∈
        (conjObsLambda e sys.obsLambda).domain := by
      simpa only [conjIsometry_obsLambda] using
        (stab.conjIsometry e).stateFeedback_domain_le_obsLambda
          (LinearPMap.resolvent_mem_domain hAK' x')
    have h1 := linearPMap_apply_congr (conjIsometry_obsLambda sys e)
      ⟨_, (stab.conjIsometry e).stateFeedback_domain_le_obsLambda
        (LinearPMap.resolvent_mem_domain hAK' x')⟩ ⟨_, hmem⟩ rfl
    rw [h1, conjObsLambda_apply]
    have hval : e (LinearPMap.resolvent (stab.conjIsometry e).stateFeedbackGenerator lambda x') =
        LinearPMap.resolvent stab.stateFeedbackGenerator lambda (e x') := by
      rw [hres, e.apply_symm_apply]
    exact congrArg sys.obsLambda (Subtype.ext hval)
  have hK0 : (stab.conjIsometry e).K0 (LinearPMap.resolvent
        (stab.conjIsometry e).stateFeedbackGenerator lambda x') =
      stab.K0 (LinearPMap.resolvent stab.stateFeedbackGenerator lambda (e x')) := by
    rw [conjIsometry_K0, hres, e.apply_symm_apply]
  rw [hobs, hK0, conjIsometry_feedthrough]

theorem transferFunPK_conjIsometry {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (e : X' ≃ₗᵢ[ℂ] X) {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (u0 : U) :
    (stab.conjIsometry e).transferFunPK lambda u0 = stab.transferFunPK lambda u0 := by
  have hAK' : lambda ∈ LinearPMap.resolventSet (stab.conjIsometry e).stateFeedbackGenerator := by
    rw [conjIsometry_stateFeedbackGenerator_eq]
    exact (conjSemigroupEquiv_resolventSet stab.stateFeedback_isComplexLinear e lambda).mpr hAK
  obtain ⟨r0, _, hr0A, hr0AK⟩ := exists_real_mem_resolventSet_inter_stateFeedback stab
  let v : U := (oneSubTransferFunGKEquiv stab hr0A hr0AK).symm u0
  have hv_eq : u0 + stab.K0 (sys.inputResolvent hr0A v) = v := by
    have h1 := (oneSubTransferFunGKEquiv stab hr0A hr0AK).apply_symm_apply u0
    rw [oneSubTransferFunGKEquiv_apply, sub_apply, one_apply_eq_self, transferFunGK_apply] at h1
    rw [← h1]; abel
  let xr0 : X := sys.inputResolvent hr0A v
  let q : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda xr0
  let x_lam : X := xr0 + ((r0 : ℂ) - lambda) • q
  have hweak_q : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪q, (phi : X)⟫_ℂ =
        ⟪q, sys.generator.adjoint phi⟫_ℂ + ⟪stab.K0 q, sys.controlAdj phi⟫_ℂ +
          ⟪xr0, (phi : X)⟫_ℂ := fun phi ↦ by
    have hq_dom_sg : q ∈ stab.stateFeedbackGenerator.domain :=
      LinearPMap.resolvent_mem_domain hAK xr0
    have hq_dom : q ∈ (stab.stateFeedbackSemigroup.complexGenerator
        stab.stateFeedback_isComplexLinear).domain := by
      simpa only [stab.stateFeedbackGenerator_def] using hq_dom_sg
    have hsm := congrArg (fun w ↦ ⟪w, (phi : X)⟫_ℂ)
      (LinearPMap.smul_sub_apply_resolvent hAK xr0)
    have hgen_eq : (stab.stateFeedbackGenerator ⟨q, hq_dom_sg⟩ : X) =
        (stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear)
          ⟨q, hq_dom⟩ :=
      linearPMap_apply_congr stab.stateFeedbackGenerator_def _ _ rfl
    rw [inner_sub_left, inner_smul_left] at hsm
    change starRingEnd ℂ lambda * ⟪q, (phi : X)⟫_ℂ -
        ⟪(stab.stateFeedbackGenerator ⟨q, hq_dom_sg⟩ : X), (phi : X)⟫_ℂ =
      ⟪xr0, (phi : X)⟫_ℂ at hsm
    rw [hgen_eq, stab.stateFeedback_generator_weak ⟨q, hq_dom⟩ phi] at hsm
    linear_combination hsm
  have hweak_x : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ +
          ⟪u0 + stab.K0 x_lam, sys.controlAdj phi⟫_ℂ := fun phi ↦ by
    have hw_r0 := sys.inputResolvent_weak hr0A v phi
    rw [Complex.conj_ofReal] at hw_r0
    change (r0 : ℂ) * ⟪xr0, (phi : X)⟫_ℂ =
      ⟪xr0, sys.generator.adjoint phi⟫_ℂ + ⟪v, sys.controlAdj phi⟫_ℂ at hw_r0
    have hv_eq' : u0 + stab.K0 xr0 = v := hv_eq
    rw [← hv_eq', inner_add_left] at hw_r0
    have hq_phi := hweak_q phi
    simp only [x_lam, inner_add_left, inner_smul_left, map_sub, Complex.conj_ofReal,
      map_add, map_smul]
    linear_combination hw_r0 + ((r0 : ℂ) - starRingEnd ℂ lambda) * hq_phi
  have hweak_x' : ∀ phi' : (sys.conjIsometry e).generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪e.symm x_lam, (phi' : X')⟫_ℂ =
        ⟪e.symm x_lam, (sys.conjIsometry e).generator.adjoint phi'⟫_ℂ +
          ⟪u0 + (stab.conjIsometry e).K0 (e.symm x_lam),
            (sys.conjIsometry e).controlAdj phi'⟫_ℂ := fun phi' ↦ by
    have hphi_dom : (phi' : X') ∈ ((conjSemigroupEquiv sys.semigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint.domain := by
      simpa only [conjIsometry_generator_eq] using phi'.property
    let psi' : ((conjSemigroupEquiv sys.semigroup e).complexGenerator
        (conjSemigroupEquiv_isComplexLinear sys.isComplexLinear e)).adjoint.domain :=
      ⟨(phi' : X'), hphi_dom⟩
    have hphi : e (phi' : X') ∈ sys.generator.adjoint.domain := by
      rw [sys.generator_def]
      exact (conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e (phi' : X')).mp hphi_dom
    have hphi_cg : e (phi' : X') ∈
        (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain := by
      simpa only [sys.generator_def] using hphi
    have hw := hweak_x ⟨e (phi' : X'), hphi⟩
    have hadj : ((sys.conjIsometry e).generator.adjoint phi' : X') =
        e.symm (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩) := by
      have h1 := linearPMap_adjoint_apply_congr (conjIsometry_generator_eq sys e) phi' psi' rfl
      have h2 := conjSemigroupEquiv_adjoint_apply sys.isComplexLinear e psi'
      have h3 : (sys.generator.adjoint ⟨e (phi' : X'), hphi⟩ : X) =
          ((sys.semigroup.complexGenerator sys.isComplexLinear).adjoint
            ⟨e (psi' : X'), hphi_cg⟩ : X) :=
        linearPMap_adjoint_apply_congr sys.generator_def _ _ rfl
      rw [h1, h2, ← h3]
    have hctl : (sys.conjIsometry e).controlAdj phi' = sys.controlAdj ⟨e (phi' : X'), hphi⟩ := by
      have hsub : (⟨e (phi' : X'), (conjSemigroupEquiv_adjoint_domain_iff sys.isComplexLinear e
          (phi' : X')).mp phi'.property⟩ :
          (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain) =
          ⟨e (phi' : X'), hphi⟩ := Subtype.ext rfl
      exact congrArg sys.controlAdj hsub
    rw [e.symm.inner_map_eq_flip, e.symm_symm, hadj, e.symm.inner_map_map, hctl, hw]
    rw [conjIsometry_K0, e.apply_symm_apply]; rfl
  obtain ⟨hx_obs, hPK⟩ := stab.transferFunPK_spec hAK u0 x_lam hweak_x
  obtain ⟨hx_obs', hPK'⟩ :=
    (stab.conjIsometry e).transferFunPK_spec hAK' u0 (e.symm x_lam) hweak_x'
  rw [hPK', hPK]
  have hobs : (sys.conjIsometry e).obsLambda ⟨e.symm x_lam, hx_obs'⟩ =
      sys.obsLambda ⟨x_lam, hx_obs⟩ := by
    have hmem : e.symm x_lam ∈ (conjObsLambda e sys.obsLambda).domain := by
      simpa only [conjIsometry_obsLambda] using hx_obs'
    have h1 := linearPMap_apply_congr (conjIsometry_obsLambda sys e)
      ⟨e.symm x_lam, hx_obs'⟩ ⟨e.symm x_lam, hmem⟩ rfl
    rw [h1, conjObsLambda_apply]
    exact congrArg sys.obsLambda (Subtype.ext (e.apply_symm_apply x_lam))
  have hK0 : (stab.conjIsometry e).K0 (e.symm x_lam) = stab.K0 x_lam := by
    rw [conjIsometry_K0, e.apply_symm_apply]
  rw [hobs, hK0, conjIsometry_feedthrough]

theorem noTransmissionZeros_conjIsometry {m p q : ℕ}
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    {stab : FeedbackStabilizable sys} {ω : ExosystemFrequencies q}
    (htz : NoTransmissionZeros stab ω) (e : X' ≃ₗᵢ[ℂ] X) :
    NoTransmissionZeros (stab.conjIsometry e) ω where
  outputs_le_inputs := htz.outputs_le_inputs
  surjective_pos k := by
    have heq : (stab.conjIsometry e).transferFunPK ((ω.freq k : ℂ) * Complex.I) =
        stab.transferFunPK ((ω.freq k : ℂ) * Complex.I) := by
      ext1 u0
      exact transferFunPK_conjIsometry stab e
        (stab.imaginary_mem_resolventSet_stateFeedback (ω.freq k)) u0
    rw [heq]; exact htz.surjective_pos k
  surjective_neg k := by
    have him := stab.imaginary_mem_resolventSet_stateFeedback (-(ω.freq k))
    have hcast : (((-(ω.freq k) : ℝ) : ℂ) * Complex.I) = -((ω.freq k : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcast] at him
    have heq : (stab.conjIsometry e).transferFunPK (-((ω.freq k : ℂ) * Complex.I)) =
        stab.transferFunPK (-((ω.freq k : ℂ) * Complex.I)) := by
      ext1 u0; exact transferFunPK_conjIsometry stab e him u0
    rw [heq]; exact htz.surjective_neg k

end UnitaryTransport

end Papers.arxiv_2203_09871
