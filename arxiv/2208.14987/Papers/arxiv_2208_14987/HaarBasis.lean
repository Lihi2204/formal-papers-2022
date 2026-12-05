module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2208_14987.Defs

import PaperLib.Statistics.Estimation.Elicitability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Orthonormal Haar Wavelet Basis of `L²(ℝ)`

Constructs an explicit countable orthonormal Haar wavelet Hilbert basis `haarHilbertBasis` of
$L^2(\mathbb{R})$ indexed by `ℕ`, together with its concrete `HaarIndex` decomposition into
unit-cell scaling functions and dyadic wavelets.

## Main declarations

* `HaarIndex`, `haarEquiv`, `haarFun`, `haarLp`, `haarHilbertBasis`: explicit orthonormal Haar
  wavelet basis of $L^2(\mathbb{R})$ and closed-form basis functions for Lévy–Ciesielski
  Brownian construction.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Haar wavelet orthonormal basis supporting the Lévy–Ciesielski two-sided Brownian motion in
    `WienerNonVacuity.lean` (Sections 1–2).
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

section HaarWaveletBasis

/-- Index set for the two-sided Haar wavelet orthonormal basis of $L^2(\mathbb{R})$: integer-shift
scaling functions $\phi_k = \mathbf{1}_{(k, k+1]}$ and dyadic wavelets $\psi_{k,j,m}$ on
$(k + m 2^{-j}, k + (m+1) 2^{-j}]$. -/
inductive HaarIndex : Type where
  | scaling (k : ℤ) : HaarIndex
  | wavelet (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) : HaarIndex
  deriving DecidableEq

/-- Explicit bijection between `ℕ` and `HaarIndex`. -/
noncomputable def haarEquiv : ℕ ≃ HaarIndex := by
  let eSum : HaarIndex ≃ ℤ ⊕ (Σ p : ℤ × ℕ, Fin (2 ^ p.2)) :=
    { toFun := fun idx ↦ match idx with
        | .scaling k => Sum.inl k
        | .wavelet k j m => Sum.inr ⟨(k, j), m⟩
      invFun := fun s ↦ match s with
        | Sum.inl k => .scaling k
        | Sum.inr ⟨(k, j), m⟩ => .wavelet k j m
      left_inv := fun idx ↦ by cases idx <;> rfl
      right_inv := fun s ↦ by rcases s with k | ⟨⟨k, j⟩, m⟩ <;> rfl }
  let _ : Countable HaarIndex := Countable.of_equiv _ eSum.symm
  let _ : Encodable HaarIndex := Encodable.ofCountable HaarIndex
  exact Nonempty.some (Function.Embedding.antisymm
    ⟨fun n : ℕ ↦ .scaling n, fun _ _ h ↦ by injection h with h; exact Int.ofNat.inj h⟩
    (Encodable.encode' HaarIndex))

/-- Left dyadic endpoint $k + m 2^{-j}$. -/
@[expose] noncomputable def dyadicLeft (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) : ℝ :=
  (k : ℝ) + (m : ℝ) / (2 : ℝ) ^ j

/-- Midpoint dyadic endpoint $k + (m + 1/2) 2^{-j}$. -/
@[expose] noncomputable def dyadicMid (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) : ℝ :=
  (k : ℝ) + ((m : ℝ) + 1 / 2) / (2 : ℝ) ^ j

/-- Right dyadic endpoint $k + (m + 1) 2^{-j}$. -/
@[expose] noncomputable def dyadicRight (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) : ℝ :=
  (k : ℝ) + ((m : ℝ) + 1) / (2 : ℝ) ^ j

/-- Definitional expansion of `dyadicLeft`. -/
lemma dyadicLeft_def (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicLeft k j m = (k : ℝ) + (m : ℝ) / (2 : ℝ) ^ j := rfl

/-- Definitional expansion of `dyadicMid`. -/
lemma dyadicMid_def (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicMid k j m = (k : ℝ) + ((m : ℝ) + 1 / 2) / (2 : ℝ) ^ j := rfl

/-- Definitional expansion of `dyadicRight`. -/
lemma dyadicRight_def (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicRight k j m = (k : ℝ) + ((m : ℝ) + 1) / (2 : ℝ) ^ j := rfl

lemma dyadicLeft_lt_dyadicMid (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicLeft k j m < dyadicMid k j m := by
  unfold dyadicLeft dyadicMid
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  gcongr; linarith

lemma dyadicMid_lt_dyadicRight (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicMid k j m < dyadicRight k j m := by
  unfold dyadicMid dyadicRight
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  gcongr; linarith

lemma dyadicLeft_lt_dyadicRight (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicLeft k j m < dyadicRight k j m :=
  (dyadicLeft_lt_dyadicMid k j m).trans (dyadicMid_lt_dyadicRight k j m)

lemma int_le_dyadicLeft (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    (k : ℝ) ≤ dyadicLeft k j m := by
  unfold dyadicLeft
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ j := by positivity
  linarith

lemma dyadicRight_le_int_add_one (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    dyadicRight k j m ≤ (k : ℝ) + 1 := by
  unfold dyadicRight
  have hm : (m : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast m.2
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hdiv : ((m : ℝ) + 1) / (2 : ℝ) ^ j ≤ 1 := (div_le_one h2).mpr hm
  linarith

/-- Real-valued Haar scaling and wavelet functions on $\mathbb{R}$. -/
noncomputable def haarFun : HaarIndex → ℝ → ℝ
  | .scaling k, u => (Set.Ioc (k : ℝ) (k + 1)).indicator 1 u
  | .wavelet k j m, u =>
      (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator 1 u -
          (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator 1 u)

/-- Evaluation of `haarFun` on a scaling index. -/
@[simp] lemma haarFun_scaling (k : ℤ) (u : ℝ) :
    haarFun (.scaling k) u = (Set.Ioc (k : ℝ) (k + 1)).indicator 1 u := by
  unfold haarFun; rfl

/-- Evaluation of `haarFun` on a wavelet index. -/
@[simp] lemma haarFun_wavelet (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) (u : ℝ) :
    haarFun (.wavelet k j m) u =
      (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator 1 u -
          (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator 1 u) := by
  unfold haarFun; rfl

lemma measurable_haarFun (idx : HaarIndex) : Measurable (haarFun idx) := by
  cases idx with
  | scaling k => exact measurable_const.indicator measurableSet_Ioc
  | wavelet k j m =>
    exact measurable_const.mul
      ((measurable_const.indicator measurableSet_Ioc).sub
        (measurable_const.indicator measurableSet_Ioc))

private def haarCell : HaarIndex → ℤ
  | .scaling k => k
  | .wavelet k _ _ => k

private lemma haarFun_eq_zero_of_notMem_Ioc (idx : HaarIndex) {u : ℝ}
    (hu : u ∉ Set.Ioc ((haarCell idx : ℝ)) ((haarCell idx : ℝ) + 1)) :
    haarFun idx u = 0 := by
  cases idx with
  | scaling k =>
    have hu' : u ∉ Set.Ioc (k : ℝ) (k + 1) := hu
    simp [haarFun, hu']
  | wavelet k j m =>
    simp only [haarCell] at hu
    have hsub₁ : Set.Ioc (dyadicLeft k j m) (dyadicMid k j m) ⊆ Set.Ioc (k : ℝ) (k + 1) :=
      Set.Ioc_subset_Ioc (int_le_dyadicLeft k j m)
        ((dyadicMid_lt_dyadicRight k j m).le.trans (dyadicRight_le_int_add_one k j m))
    have hsub₂ : Set.Ioc (dyadicMid k j m) (dyadicRight k j m) ⊆ Set.Ioc (k : ℝ) (k + 1) :=
      Set.Ioc_subset_Ioc
        ((int_le_dyadicLeft k j m).trans (dyadicLeft_lt_dyadicMid k j m).le)
        (dyadicRight_le_int_add_one k j m)
    simp [haarFun, Set.indicator_of_notMem (fun h ↦ hu (hsub₁ h)),
      Set.indicator_of_notMem (fun h ↦ hu (hsub₂ h))]

/-- `haarFun idx` lies in $L^2(\mathbb{R})$. -/
lemma memLp_haarFun (idx : HaarIndex) : MemLp (haarFun idx) 2 (volume : Measure ℝ) := by
  cases idx with
  | scaling k =>
    exact memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr measure_Ioc_lt_top.ne)
  | wavelet k j m =>
    have h1 : MemLp
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        2 volume :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
        (Or.inr measure_Ioc_lt_top.ne)
    have h2 : MemLp
        ((Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        2 volume :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
        (Or.inr measure_Ioc_lt_top.ne)
    exact (h1.sub h2).const_smul ((2 : ℝ) ^ ((j : ℝ) / 2))

/-- $L^2(\mathbb{R})$ class of the Haar basis function `haarFun idx`. -/
noncomputable def haarLp (idx : HaarIndex) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_haarFun idx).toLp (haarFun idx)

lemma coeFn_haarLp (idx : HaarIndex) :
    (⇑(haarLp idx) : ℝ → ℝ) =ᵐ[volume] haarFun idx :=
  (memLp_haarFun idx).coeFn_toLp

private lemma integral_haarWavelet (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    (∫ u : ℝ, haarFun (.wavelet k j m) u) = 0 := by
  have h1 : Integrable
      ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable
      ((Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hpi : (fun u : ℝ ↦ haarFun (.wavelet k j m) u) =
      fun u : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ ↦ (1 : ℝ)) u -
          (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ ↦ (1 : ℝ)) u) := rfl
  rw [hpi, integral_const_mul, integral_sub h1 h2,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicLeft_lt_dyadicMid k j m).le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicMid_lt_dyadicRight k j m).le)]
  unfold dyadicLeft dyadicMid dyadicRight
  ring

private lemma inner_haarLp_self (idx : HaarIndex) :
    inner ℝ (haarLp idx) (haarLp idx) = 1 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp idx u) (haarLp idx u)) =ᵐ[volume]
      fun u : ℝ ↦ haarFun idx u * haarFun idx u := by
    filter_upwards [coeFn_haarLp idx] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr]
  cases idx with
  | scaling k =>
    have hpt : (fun u : ℝ ↦ haarFun (.scaling k) u * haarFun (.scaling k) u) =
        (Set.Ioc (k : ℝ) (k + 1)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases hu : u ∈ Set.Ioc (k : ℝ) (k + 1) <;> simp [haarFun, hu]
    rw [hpt, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  | wavelet k j m =>
    have hdisj : Disjoint (Set.Ioc (dyadicLeft k j m) (dyadicMid k j m))
        (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hpow : (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = (2 : ℝ) ^ (j : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]
    have hpt : (fun u : ℝ ↦ haarFun (.wavelet k j m) u * haarFun (.wavelet k j m) u) =
        fun u : ℝ ↦ (2 : ℝ) ^ (j : ℝ) *
          ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ ↦ (1 : ℝ)) u +
            (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ ↦ (1 : ℝ)) u) := by
      ext u
      by_cases h1 : u ∈ Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)
      · have h2 : u ∉ Set.Ioc (dyadicMid k j m) (dyadicRight k j m) :=
          Set.disjoint_left.mp hdisj h1
        simp only [haarFun, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply,
          sub_zero, add_zero, mul_one]
        exact hpow
      · by_cases h2 : u ∈ Set.Ioc (dyadicMid k j m) (dyadicRight k j m)
        · simp only [haarFun, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply,
            zero_sub, zero_add]
          rw [mul_neg, mul_one, neg_mul_neg, mul_one]
          exact hpow
        · simp [haarFun, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hi1 : Integrable ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator
        (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    have hi2 : Integrable ((Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator
        (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    rw [hpt, integral_const_mul, integral_add hi1 hi2,
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicLeft_lt_dyadicMid k j m).le),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicMid_lt_dyadicRight k j m).le)]
    have hdiff : (dyadicMid k j m - dyadicLeft k j m) + (dyadicRight k j m - dyadicMid k j m) =
        ((2 : ℝ) ^ (j : ℝ))⁻¹ := by
      unfold dyadicLeft dyadicMid dyadicRight
      rw [Real.rpow_natCast]
      have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2]; ring
    rw [hdiff, mul_inv_cancel₀ (by positivity)]

private lemma inner_haarLp_scaling_wavelet (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    inner ℝ (haarLp (.scaling k)) (haarLp (.wavelet k j m)) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp (.scaling k) u) (haarLp (.wavelet k j m) u)) =ᵐ[volume]
      fun u : ℝ ↦ haarFun (.scaling k) u * haarFun (.wavelet k j m) u := by
    filter_upwards [coeFn_haarLp (.scaling k), coeFn_haarLp (.wavelet k j m)] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, mul_comm]
  have hpt : (fun u : ℝ ↦ haarFun (.scaling k) u * haarFun (.wavelet k j m) u) =
      haarFun (.wavelet k j m) := by
    ext u
    by_cases hu : u ∈ Set.Ioc (k : ℝ) (k + 1)
    · simp [haarFun, Set.indicator_of_mem hu]
    · have hz := haarFun_eq_zero_of_notMem_Ioc (.wavelet k j m) (by simpa [haarCell] using hu)
      simp [hz]
  rw [integral_congr_ae hcongr, hpt, integral_haarWavelet]

private lemma inner_haarLp_wavelet_of_lt {k : ℤ} {j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (m₁ : Fin (2 ^ j₁)) (m₂ : Fin (2 ^ j₂)) :
    inner ℝ (haarLp (.wavelet k j₁ m₁)) (haarLp (.wavelet k j₂ m₂)) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun u : ℝ ↦
      inner ℝ (haarLp (.wavelet k j₁ m₁) u) (haarLp (.wavelet k j₂ m₂) u)) =ᵐ[volume]
      fun u : ℝ ↦ haarFun (.wavelet k j₁ m₁) u * haarFun (.wavelet k j₂ m₂) u := by
    filter_upwards [coeFn_haarLp (.wavelet k j₁ m₁),
      coeFn_haarLp (.wavelet k j₂ m₂)] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr]
  let d : ℕ := 2 ^ (j₂ - (j₁ + 1))
  have hd_pos : 0 < d := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ j₂ = (2 : ℝ) ^ j₁ * (2 * (d : ℝ)) := by
    have hnat : 2 ^ j₂ = 2 ^ j₁ * (2 * d) := by
      have : j₂ = j₁ + 1 + (j₂ - (j₁ + 1)) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
      ring
    exact_mod_cast hnat
  have h2j₂ : (0 : ℝ) < (2 : ℝ) ^ j₂ := by positivity
  by_cases hleft : 2 * m₁.1 * d ≤ m₂.1 ∧ m₂.1 + 1 ≤ (2 * m₁.1 + 1) * d
  · have hsub : Set.Ioc (dyadicLeft k j₂ m₂) (dyadicRight k j₂ m₂) ⊆
        Set.Ioc (dyadicLeft k j₁ m₁) (dyadicMid k j₁ m₁) := by
      refine Set.Ioc_subset_Ioc ?_ ?_
      · unfold dyadicLeft
        have h1 : (2 * m₁.1 * d : ℝ) ≤ (m₂.1 : ℝ) := by exact_mod_cast hleft.1
        have h2 : (m₁.1 : ℝ) / (2 : ℝ) ^ j₁ = (2 * m₁.1 * d : ℝ) / (2 : ℝ) ^ j₂ := by
          rw [hpow]
          field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
        linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
      · unfold dyadicRight dyadicMid
        have h1 : (m₂.1 : ℝ) + 1 ≤ ((2 * m₁.1 + 1) * d : ℝ) := by exact_mod_cast hleft.2
        have h2 : ((m₁.1 : ℝ) + 1 / 2) / (2 : ℝ) ^ j₁ =
            ((2 * m₁.1 + 1) * d : ℝ) / (2 : ℝ) ^ j₂ := by
          rw [hpow]
          field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
        linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
    have hpt : (fun u : ℝ ↦ haarFun (.wavelet k j₁ m₁) u * haarFun (.wavelet k j₂ m₂) u) =
        fun u : ℝ ↦ (2 : ℝ) ^ ((j₁ : ℝ) / 2) * haarFun (.wavelet k j₂ m₂) u := by
      ext u
      by_cases hu : u ∈ Set.Ioc (dyadicLeft k j₂ m₂) (dyadicRight k j₂ m₂)
      · have hu1 := hsub hu
        have hu2 : u ∉ Set.Ioc (dyadicMid k j₁ m₁) (dyadicRight k j₁ m₁) :=
          Set.disjoint_left.mp (Set.Ioc_disjoint_Ioc_of_le le_rfl) hu1
        simp [haarFun, Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2]
      · have hnot1 : u ∉ Set.Ioc (dyadicLeft k j₂ m₂) (dyadicMid k j₂ m₂) :=
          fun h ↦ hu (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j₂ m₂).le h)
        have hnot2 : u ∉ Set.Ioc (dyadicMid k j₂ m₂) (dyadicRight k j₂ m₂) :=
          fun h ↦ hu (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j₂ m₂).le h)
        simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    rw [hpt, integral_const_mul, integral_haarWavelet, mul_zero]
  · by_cases hright : (2 * m₁.1 + 1) * d ≤ m₂.1 ∧ m₂.1 + 1 ≤ (2 * m₁.1 + 2) * d
    · have hsub : Set.Ioc (dyadicLeft k j₂ m₂) (dyadicRight k j₂ m₂) ⊆
          Set.Ioc (dyadicMid k j₁ m₁) (dyadicRight k j₁ m₁) := by
        refine Set.Ioc_subset_Ioc ?_ ?_
        · unfold dyadicLeft dyadicMid
          have h1 : ((2 * m₁.1 + 1) * d : ℝ) ≤ (m₂.1 : ℝ) := by exact_mod_cast hright.1
          have h2 : ((m₁.1 : ℝ) + 1 / 2) / (2 : ℝ) ^ j₁ =
              ((2 * m₁.1 + 1) * d : ℝ) / (2 : ℝ) ^ j₂ := by
            rw [hpow]
            field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
          linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
        · unfold dyadicRight
          have h1 : (m₂.1 : ℝ) + 1 ≤ ((2 * m₁.1 + 2) * d : ℝ) := by exact_mod_cast hright.2
          have h2 : ((m₁.1 : ℝ) + 1) / (2 : ℝ) ^ j₁ =
              ((2 * m₁.1 + 2) * d : ℝ) / (2 : ℝ) ^ j₂ := by
            rw [hpow]
            field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
          linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
      have hpt : (fun u : ℝ ↦ haarFun (.wavelet k j₁ m₁) u * haarFun (.wavelet k j₂ m₂) u) =
          fun u : ℝ ↦ -((2 : ℝ) ^ ((j₁ : ℝ) / 2)) * haarFun (.wavelet k j₂ m₂) u := by
        ext u
        by_cases hu : u ∈ Set.Ioc (dyadicLeft k j₂ m₂) (dyadicRight k j₂ m₂)
        · have hu2 := hsub hu
          have hu1 : u ∉ Set.Ioc (dyadicLeft k j₁ m₁) (dyadicMid k j₁ m₁) :=
            Set.disjoint_right.mp (Set.Ioc_disjoint_Ioc_of_le le_rfl) hu2
          simp [haarFun, Set.indicator_of_notMem hu1, Set.indicator_of_mem hu2]
        · have hnot1 : u ∉ Set.Ioc (dyadicLeft k j₂ m₂) (dyadicMid k j₂ m₂) :=
            fun h ↦ hu (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j₂ m₂).le h)
          have hnot2 : u ∉ Set.Ioc (dyadicMid k j₂ m₂) (dyadicRight k j₂ m₂) :=
            fun h ↦ hu (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j₂ m₂).le h)
          simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      rw [hpt, integral_const_mul, integral_haarWavelet, mul_zero]
    · have hcases : m₂.1 + 1 ≤ 2 * m₁.1 * d ∨ (2 * m₁.1 + 2) * d ≤ m₂.1 := by omega
      have hdisj : Disjoint (Set.Ioc (dyadicLeft k j₁ m₁) (dyadicRight k j₁ m₁))
          (Set.Ioc (dyadicLeft k j₂ m₂) (dyadicRight k j₂ m₂)) := by
        rcases hcases with hle | hge
        · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
          unfold dyadicRight dyadicLeft
          have h1 : (m₂.1 : ℝ) + 1 ≤ (2 * m₁.1 * d : ℝ) := by exact_mod_cast hle
          have h2 : (m₁.1 : ℝ) / (2 : ℝ) ^ j₁ = (2 * m₁.1 * d : ℝ) / (2 : ℝ) ^ j₂ := by
            rw [hpow]
            field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
          linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
        · refine Set.Ioc_disjoint_Ioc_of_le ?_
          unfold dyadicRight dyadicLeft
          have h1 : ((2 * m₁.1 + 2) * d : ℝ) ≤ (m₂.1 : ℝ) := by exact_mod_cast hge
          have h2 : ((m₁.1 : ℝ) + 1) / (2 : ℝ) ^ j₁ =
              ((2 * m₁.1 + 2) * d : ℝ) / (2 : ℝ) ^ j₂ := by
            rw [hpow]
            field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]
          linarith [div_le_div_of_nonneg_right h1 h2j₂.le]
      have hpt : (fun u : ℝ ↦ haarFun (.wavelet k j₁ m₁) u * haarFun (.wavelet k j₂ m₂) u) =
          fun _ ↦ (0 : ℝ) := by
        ext u
        by_cases hu : u ∈ Set.Ioc (dyadicLeft k j₁ m₁) (dyadicRight k j₁ m₁)
        · have hu' := Set.disjoint_left.mp hdisj hu
          have hnot1 : u ∉ Set.Ioc (dyadicLeft k j₂ m₂) (dyadicMid k j₂ m₂) :=
            fun h ↦ hu' (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j₂ m₂).le h)
          have hnot2 : u ∉ Set.Ioc (dyadicMid k j₂ m₂) (dyadicRight k j₂ m₂) :=
            fun h ↦ hu' (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j₂ m₂).le h)
          simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        · have hnot1 : u ∉ Set.Ioc (dyadicLeft k j₁ m₁) (dyadicMid k j₁ m₁) :=
            fun h ↦ hu (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j₁ m₁).le h)
          have hnot2 : u ∉ Set.Ioc (dyadicMid k j₁ m₁) (dyadicRight k j₁ m₁) :=
            fun h ↦ hu (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j₁ m₁).le h)
          simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      rw [hpt, integral_zero]

private lemma orthonormal_haarLp : Orthonormal ℝ haarLp := by
  rw [orthonormal_iff_ite]
  intro idx₁ idx₂
  split_ifs with heq
  · subst heq; exact inner_haarLp_self idx₁
  · by_cases hcell : haarCell idx₁ = haarCell idx₂
    · cases idx₁ with
      | scaling k₁ =>
        cases idx₂ with
        | scaling k₂ =>
          simp only [haarCell] at hcell; exact (heq (by subst hcell; rfl)).elim
        | wavelet k₂ j₂ m₂ =>
          simp only [haarCell] at hcell; subst hcell
          exact inner_haarLp_scaling_wavelet k₁ j₂ m₂
      | wavelet k₁ j₁ m₁ =>
        cases idx₂ with
        | scaling k₂ =>
          simp only [haarCell] at hcell; subst hcell
          rw [real_inner_comm]
          exact inner_haarLp_scaling_wavelet k₁ j₁ m₁
        | wavelet k₂ j₂ m₂ =>
          simp only [haarCell] at hcell; subst hcell
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact inner_haarLp_wavelet_of_lt hlt m₁ m₂
          · have hm : m₁ ≠ m₂ := fun h ↦ heq (by subst h; rfl)
            rw [MeasureTheory.L2.inner_def]
            have hcongr : (fun u : ℝ ↦
                inner ℝ (haarLp (.wavelet k₁ j₁ m₁) u) (haarLp (.wavelet k₁ j₁ m₂) u)) =ᵐ[volume]
                fun u : ℝ ↦ haarFun (.wavelet k₁ j₁ m₁) u * haarFun (.wavelet k₁ j₁ m₂) u := by
              filter_upwards [coeFn_haarLp (.wavelet k₁ j₁ m₁),
                coeFn_haarLp (.wavelet k₁ j₁ m₂)] with u hu₁ hu₂
              rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, mul_comm]
            have hdisj : Disjoint (Set.Ioc (dyadicLeft k₁ j₁ m₁) (dyadicRight k₁ j₁ m₁))
                (Set.Ioc (dyadicLeft k₁ j₁ m₂) (dyadicRight k₁ j₁ m₂)) := by
              have hne : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hm
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · refine Set.Ioc_disjoint_Ioc_of_le ?_
                unfold dyadicRight dyadicLeft
                have : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt'
                have h2 : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
                linarith [div_le_div_of_nonneg_right this h2.le]
              · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
                unfold dyadicRight dyadicLeft
                have : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hgt'
                have h2 : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
                linarith [div_le_div_of_nonneg_right this h2.le]
            have hpt : (fun u : ℝ ↦
                haarFun (.wavelet k₁ j₁ m₁) u * haarFun (.wavelet k₁ j₁ m₂) u) =
                fun _ ↦ (0 : ℝ) := by
              ext u
              by_cases hu : u ∈ Set.Ioc (dyadicLeft k₁ j₁ m₁) (dyadicRight k₁ j₁ m₁)
              · have hu' := Set.disjoint_left.mp hdisj hu
                have hnot1 : u ∉ Set.Ioc (dyadicLeft k₁ j₁ m₂) (dyadicMid k₁ j₁ m₂) :=
                  fun h ↦ hu' (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k₁ j₁ m₂).le h)
                have hnot2 : u ∉ Set.Ioc (dyadicMid k₁ j₁ m₂) (dyadicRight k₁ j₁ m₂) :=
                  fun h ↦ hu' (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k₁ j₁ m₂).le h)
                simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
              · have hnot1 : u ∉ Set.Ioc (dyadicLeft k₁ j₁ m₁) (dyadicMid k₁ j₁ m₁) :=
                  fun h ↦ hu (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k₁ j₁ m₁).le h)
                have hnot2 : u ∉ Set.Ioc (dyadicMid k₁ j₁ m₁) (dyadicRight k₁ j₁ m₁) :=
                  fun h ↦ hu (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k₁ j₁ m₁).le h)
                simp [haarFun, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
            rw [integral_congr_ae hcongr, hpt, integral_zero]
          · rw [real_inner_comm]; exact inner_haarLp_wavelet_of_lt hgt m₂ m₁
    · rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp idx₁ u) (haarLp idx₂ u)) =ᵐ[volume]
          fun u : ℝ ↦ haarFun idx₁ u * haarFun idx₂ u := by
        filter_upwards [coeFn_haarLp idx₁, coeFn_haarLp idx₂] with u hu₁ hu₂
        rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, mul_comm]
      have hdisj : Disjoint (Set.Ioc ((haarCell idx₁ : ℝ)) ((haarCell idx₁ : ℝ) + 1))
          (Set.Ioc ((haarCell idx₂ : ℝ)) ((haarCell idx₂ : ℝ) + 1)) := by
        rcases lt_or_gt_of_ne hcell with hlt | hgt
        · refine Set.Ioc_disjoint_Ioc_of_le ?_
          have : (haarCell idx₁ : ℝ) + 1 ≤ (haarCell idx₂ : ℝ) := by exact_mod_cast hlt
          linarith
        · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
          have : (haarCell idx₂ : ℝ) + 1 ≤ (haarCell idx₁ : ℝ) := by exact_mod_cast hgt
          linarith
      have hpt : (fun u : ℝ ↦ haarFun idx₁ u * haarFun idx₂ u) = fun _ ↦ (0 : ℝ) := by
        ext u
        by_cases hu : u ∈ Set.Ioc ((haarCell idx₁ : ℝ)) ((haarCell idx₁ : ℝ) + 1)
        · rw [haarFun_eq_zero_of_notMem_Ioc idx₂ (Set.disjoint_left.mp hdisj hu), mul_zero]
        · rw [haarFun_eq_zero_of_notMem_Ioc idx₁ hu, zero_mul]
      rw [integral_congr_ae hcongr, hpt, integral_zero]

private lemma orthogonal_span_haarLp_eq_bot :
    (Submodule.span ℝ (Set.range haarLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have horth : ∀ idx : HaarIndex, inner ℝ (haarLp idx) f = 0 :=
    fun idx ↦ hf (haarLp idx) (Submodule.subset_span ⟨idx, rfl⟩)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    rw [intervalIntegrable_iff]
    have h_int : IntegrableOn f (Set.uIcc a b) volume :=
      ((Lp.memLp f).restrict (Set.uIcc a b)).integrable one_le_two
    exact h_int.mono_set Set.uIoc_subset_uIcc
  have hdyadic_cell : ∀ (j : ℕ) (k : ℤ) (m : Fin (2 ^ j)),
      (∫ u in Set.Ioc (dyadicLeft k j m) (dyadicRight k j m), f u) = 0 := by
    intro j
    induction j with
    | zero =>
      intro k m
      have hm0 : m.1 = 0 := by
        have hlt : m.1 < 2 ^ 0 := m.2
        omega
      have hl : dyadicLeft k 0 m = (k : ℝ) := by unfold dyadicLeft; rw [hm0]; simp
      have hr : dyadicRight k 0 m = (k : ℝ) + 1 := by unfold dyadicRight; rw [hm0]; simp
      rw [hl, hr, ← integral_indicator measurableSet_Ioc]
      have h0 := horth (.scaling k)
      rw [MeasureTheory.L2.inner_def] at h0
      have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp (.scaling k) u) (f u)) =ᵐ[volume]
          (Set.Ioc (k : ℝ) (k + 1)).indicator (⇑f) := by
        filter_upwards [coeFn_haarLp (.scaling k)] with u hu
        rw [hu, RCLike.inner_apply, conj_trivial]
        by_cases hmem : u ∈ Set.Ioc (k : ℝ) (k + 1) <;> simp [haarFun, hmem]
      rwa [integral_congr_ae hcongr] at h0
    | succ j ih =>
      intro k m'
      let m : Fin (2 ^ j) := ⟨m'.1 / 2, Nat.div_lt_of_lt_mul (by
        calc m'.1 < 2 ^ (j + 1) := m'.2
          _ = 2 * 2 ^ j := by rw [pow_succ'])⟩
      have hint_on : IntegrableOn f (Set.Ioc (dyadicLeft k j m) (dyadicRight k j m)) volume := by
        have hi := (hf_int (dyadicLeft k j m) (dyadicRight k j m)).def'
        rw [Set.uIoc_of_le (dyadicLeft_lt_dyadicRight k j m).le] at hi
        exact hi
      have hunion : Set.Ioc (dyadicLeft k j m) (dyadicRight k j m) =
          Set.Ioc (dyadicLeft k j m) (dyadicMid k j m) ∪
            Set.Ioc (dyadicMid k j m) (dyadicRight k j m) :=
        (Set.Ioc_union_Ioc_eq_Ioc (dyadicLeft_lt_dyadicMid k j m).le
          (dyadicMid_lt_dyadicRight k j m).le).symm
      have hsum : (∫ u in Set.Ioc (dyadicLeft k j m) (dyadicMid k j m), f u) +
          (∫ u in Set.Ioc (dyadicMid k j m) (dyadicRight k j m), f u) = 0 := by
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_on.mono_set (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j m).le))
          (hint_on.mono_set (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j m).le)),
          ← hunion]
        exact ih k m
      have h0 := horth (.wavelet k j m)
      rw [MeasureTheory.L2.inner_def] at h0
      have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp (.wavelet k j m) u) (f u)) =ᵐ[volume]
          fun u : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) *
            ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (⇑f) u -
              (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (⇑f) u) := by
        filter_upwards [coeFn_haarLp (.wavelet k j m)] with u hu
        rw [hu, RCLike.inner_apply, conj_trivial]
        by_cases h1 : u ∈ Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)
        · have h2 : u ∉ Set.Ioc (dyadicMid k j m) (dyadicRight k j m) :=
            Set.disjoint_left.mp (Set.Ioc_disjoint_Ioc_of_le le_rfl) h1
          simp [haarFun, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; ring
        · by_cases h2 : u ∈ Set.Ioc (dyadicMid k j m) (dyadicRight k j m)
          · simp [haarFun, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; ring
          · simp [haarFun, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [integral_congr_ae hcongr, integral_const_mul,
        integral_sub
          ((hint_on.mono_set (Set.Ioc_subset_Ioc_right
            (dyadicMid_lt_dyadicRight k j m).le)).integrable_indicator measurableSet_Ioc)
          ((hint_on.mono_set (Set.Ioc_subset_Ioc_left
            (dyadicLeft_lt_dyadicMid k j m).le)).integrable_indicator measurableSet_Ioc),
        integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
        mul_eq_zero] at h0
      have hdiff : (∫ u in Set.Ioc (dyadicLeft k j m) (dyadicMid k j m), f u) -
          (∫ u in Set.Ioc (dyadicMid k j m) (dyadicRight k j m), f u) = 0 :=
        h0.resolve_left (by positivity)
      rcases Nat.even_or_odd' m'.1 with ⟨r, hr | hr⟩
      · have hm_eq : (m : ℕ) = r := by dsimp [m]; omega
        have hl : dyadicLeft k (j + 1) m' = dyadicLeft k j m := by
          unfold dyadicLeft; rw [hr, hm_eq, pow_succ]; push_cast
          have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2]
        have hrr : dyadicRight k (j + 1) m' = dyadicMid k j m := by
          unfold dyadicRight dyadicMid; rw [hr, hm_eq, pow_succ]; push_cast
          have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2]
        rw [hl, hrr]; linarith
      · have hm_eq : (m : ℕ) = r := by dsimp [m]; omega
        have hl : dyadicLeft k (j + 1) m' = dyadicMid k j m := by
          unfold dyadicLeft dyadicMid; rw [hr, hm_eq, pow_succ]; push_cast
          have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2]
        have hrr : dyadicRight k (j + 1) m' = dyadicRight k j m := by
          unfold dyadicRight; rw [hr, hm_eq, pow_succ]; push_cast
          have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2]; ring
        rw [hl, hrr]; linarith
  have hdyadic_step : ∀ (j : ℕ) (n : ℤ),
      (∫ u in ((n : ℝ) / (2 : ℝ) ^ j)..(((n + 1 : ℤ) : ℝ) / (2 : ℝ) ^ j), f u) = 0 := by
    intro j n
    let k : ℤ := n / (2 ^ j : ℕ)
    let r : ℕ := (n % (2 ^ j : ℕ)).toNat
    have hpow_pos : (0 : ℤ) < (2 ^ j : ℕ) := by positivity
    have hr_nonneg : 0 ≤ n % (2 ^ j : ℕ) := Int.emod_nonneg _ hpow_pos.ne'
    have hr_lt : r < 2 ^ j := by
      have hlt := Int.emod_lt_of_pos n hpow_pos
      omega
    have hn_eq : n = k * (2 ^ j : ℕ) + (r : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod n (2 ^ j : ℕ)
      have hr' : ((r : ℤ)) = n % (2 ^ j : ℕ) := Int.toNat_of_nonneg hr_nonneg
      change n = (n / (2 ^ j : ℕ)) * (2 ^ j : ℕ) + (r : ℤ)
      linarith
    let m : Fin (2 ^ j) := ⟨r, hr_lt⟩
    have hl : ((n : ℝ) / (2 : ℝ) ^ j) = dyadicLeft k j m := by
      unfold dyadicLeft; rw [hn_eq]; push_cast
      have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2]; ring
    have hrr : (((n + 1 : ℤ) : ℝ) / (2 : ℝ) ^ j) = dyadicRight k j m := by
      unfold dyadicRight; rw [hn_eq]; push_cast
      have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2]; ring
    rw [hl, hrr, intervalIntegral.integral_of_le (dyadicLeft_lt_dyadicRight k j m).le]
    exact hdyadic_cell j k m
  let D : Set ℝ := {x : ℝ | ∃ (n : ℤ) (j : ℕ), x = (n : ℝ) / (2 : ℝ) ^ j}
  have hD : Dense D := by
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hx⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    let n : ℤ := ⌊x * (2 : ℝ) ^ j⌋ + 1
    refine ⟨(n : ℝ) / (2 : ℝ) ^ j, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hfloor₁ : (n : ℝ) - 1 ≤ x * (2 : ℝ) ^ j := by
        dsimp [n]; push_cast; linarith [Int.floor_le (x * (2 : ℝ) ^ j)]
      have hfloor₂ : x * (2 : ℝ) ^ j < (n : ℝ) := by
        dsimp [n]; push_cast; exact Int.lt_floor_add_one _
      have hstep : (1 : ℝ) / (2 : ℝ) ^ j < ε / 2 := by
        rw [div_lt_div_iff₀ h2j (by norm_num : (0 : ℝ) < 2), one_mul]
        have hj' : 2 < (2 : ℝ) ^ j * ε := (div_lt_iff₀ hε).mp hj
        linarith
      constructor
      · have hpos_diff : 0 < (n : ℝ) / (2 : ℝ) ^ j - x := by
          rw [div_sub' h2j.ne', div_pos_iff_of_pos_right h2j]; linarith
        linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ j by positivity]
      · have : (n : ℝ) / (2 : ℝ) ^ j - x ≤ 1 / (2 : ℝ) ^ j := by
          rw [div_sub' h2j.ne', div_le_div_iff_of_pos_right h2j]; linarith
        linarith), ⟨n, j, rfl⟩⟩
  have hD_zero : ∀ c ∈ D, ∀ d ∈ D, c < d → (∫ u in c..d, f u) = 0 := by
    rintro _ ⟨n₁, j₁, rfl⟩ _ ⟨n₂, j₂, rfl⟩ hlt
    let J := max j₁ j₂
    let a₁ : ℤ := n₁ * (2 ^ (J - j₁) : ℕ)
    let a₂ : ℤ := n₂ * (2 ^ (J - j₂) : ℕ)
    have hc : (n₁ : ℝ) / (2 : ℝ) ^ j₁ = (a₁ : ℝ) / (2 : ℝ) ^ J := by
      dsimp [a₁]; push_cast
      have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ j₁ * (2 : ℝ) ^ (J - j₁) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_max_left j₁ j₂)]
      rw [hpow]; field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity,
        show (2 : ℝ) ^ (J - j₁) ≠ 0 by positivity]
    have hd : (n₂ : ℝ) / (2 : ℝ) ^ j₂ = (a₂ : ℝ) / (2 : ℝ) ^ J := by
      dsimp [a₂]; push_cast
      have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ j₂ * (2 : ℝ) ^ (J - j₂) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_max_right j₁ j₂)]
      rw [hpow]; field_simp [show (2 : ℝ) ^ j₂ ≠ 0 by positivity,
        show (2 : ℝ) ^ (J - j₂) ≠ 0 by positivity]
    rw [hc, hd] at hlt ⊢
    have ha_lt : a₁ < a₂ := by
      have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      exact_mod_cast (div_lt_div_iff_of_pos_right h2J).mp hlt
    have htele : ∀ (m : ℕ), (∫ u in ((a₁ : ℝ) / (2 : ℝ) ^ J)..
        (((a₁ + (m : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ J), f u) = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _), ih,
          zero_add]
        have heq : (a₁ + ((m + 1 : ℕ) : ℤ)) = (a₁ + (m : ℤ)) + 1 := by push_cast; ring
        rw [heq]
        exact hdyadic_step J (a₁ + (m : ℤ))
    have ha₂ : a₂ = a₁ + ((a₂ - a₁).toNat : ℤ) := by omega
    rw [ha₂]
    exact htele (a₂ - a₁).toNat
  have hF_zero : ∀ x : ℝ, (∫ u in (0 : ℝ)..x, f u) = 0 := by
    let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
    have hF_cont : Continuous F := intervalIntegral.continuous_primitive hf_int 0
    obtain ⟨c₀, hc₀, _⟩ := hD.exists_mem_open isOpen_univ Set.univ_nonempty
    have hF_const_D : ∀ c ∈ D, F c = F c₀ := by
      intro c hc
      rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      · have hsub := intervalIntegral.integral_interval_sub_left (hf_int 0 c₀) (hf_int 0 c)
        rw [hD_zero c hc c₀ hc₀ hlt] at hsub
        exact (sub_eq_zero.mp hsub).symm
      · rfl
      · have hsub := intervalIntegral.integral_interval_sub_left (hf_int 0 c) (hf_int 0 c₀)
        rw [hD_zero c₀ hc₀ c hc hgt] at hsub
        exact sub_eq_zero.mp hsub
    have hsub_closed : Set.univ ⊆ {x : ℝ | F x = F c₀} := by
      rw [← hD.closure_eq]
      exact closure_minimal hF_const_D (isClosed_eq hF_cont continuous_const)
    have hF_eq : ∀ x : ℝ, F x = F c₀ := fun x ↦ hsub_closed (Set.mem_univ x)
    have hF0 : F 0 = 0 := by simp [F]
    intro x
    rw [show (∫ u in (0 : ℝ)..x, f u) = F x from rfl, hF_eq x, ← hF_eq 0, hF0]
  have hIoc_zero : ∀ a b : ℝ, ∫ u in Set.Ioc a b, f u = 0 := by
    intro a b
    rcases le_or_gt a b with hab | hba
    · rw [← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_interval_sub_left (hf_int 0 b) (hf_int 0 a),
        hF_zero b, hF_zero a, sub_self]
    · rw [Set.Ioc_eq_empty (not_lt.mpr hba.le), setIntegral_empty]
  let C : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Set.Ioc a b}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ -
    refine ⟨max a₁ a₂, min b₁ b₂, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]; tauto
  have hC_gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ)]
      refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      have hs_eq : s = ⋃ (q : ℚ × ℚ) (_ : Set.Ioc (q.1 : ℝ) (q.2 : ℝ) ⊆ s),
          Set.Ioc (q.1 : ℝ) (q.2 : ℝ) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨fun hx ↦ ?_, fun ⟨q, hqs, hxq⟩ ↦ hqs hxq⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
        obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : x - ε < x)
        obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : x < x + ε)
        refine ⟨(q₁, q₂), fun y hy ↦ hball ?_, ⟨hq₁_hi, hq₂_lo.le⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hs_eq]
      exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨q.1, q.2, rfl⟩
    · rintro _ ⟨a, b, rfl⟩
      exact measurableSet_Ioc
  have hae_zero : (⇑f : ℝ → ℝ) =ᵐ[volume] 0 := by
    have h_iUnion : (⋃ N : ℕ, Set.Ioc (-(N : ℝ)) (N : ℝ)) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_gt |u|
      rw [abs_lt] at hN
      exact ⟨N, hN.1, hN.2.le⟩
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {u : ℝ | f u ≠ 0} ⊆ ⋃ N : ℕ, {u : ℝ | u ∈ Set.Ioc (-(N : ℝ)) (N : ℝ) ∧
        f u ≠ 0} := by
      intro u hu
      have hu' : u ∈ Set.univ := Set.mem_univ u
      rw [← h_iUnion, Set.mem_iUnion] at hu'
      obtain ⟨N, hN⟩ := hu'
      exact Set.mem_iUnion.mpr ⟨N, hN, hu⟩
    refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
    let I : Set ℝ := Set.Ioc (-(N : ℝ)) (N : ℝ)
    have : IsFiniteMeasure (volume.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hf_I : IntegrableOn f I volume :=
      ((Lp.memLp f).restrict I).integrable one_le_two
    have h_all : ∀ s : Set ℝ, MeasurableSet s → ∫ u in s ∩ I, f u = 0 := by
      intro s hs
      induction s, hs using MeasurableSpace.induction_on_inter hC_gen hC_pi with
      | empty => simp
      | basic s hsC =>
        rcases hsC with ⟨a, b, rfl⟩
        rw [show Set.Ioc a b ∩ I = Set.Ioc (max a (-(N : ℝ))) (min b (N : ℝ)) by
          ext x; simp only [I, Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]; tauto]
        exact hIoc_zero _ _
      | compl s hs ih =>
        have hdisj : Disjoint (s ∩ I) (sᶜ ∩ I) :=
          disjoint_iff_inter_eq_empty.mpr (by ext x; simp; tauto)
        have hunion : (s ∩ I) ∪ (sᶜ ∩ I) = I := by ext x; simp; tauto
        have hadd := setIntegral_union hdisj (hs.compl.inter measurableSet_Ioc)
          (hf_I.mono_set Set.inter_subset_right) (hf_I.mono_set Set.inter_subset_right)
        rw [hunion, hIoc_zero _ _, ih, zero_add] at hadd
        exact hadd.symm
      | iUnion s hdisj hs ih =>
        rw [Set.iUnion_inter]
        rw [integral_iUnion (fun i ↦ (hs i).inter measurableSet_Ioc)
          (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
          (hf_I.mono_set (Set.iUnion_subset fun i ↦ Set.inter_subset_right))]
        rw [tsum_congr ih, tsum_zero]
    have hf_meas : Measurable (⇑f : ℝ → ℝ) := (Lp.stronglyMeasurable f).measurable
    let s₁ : Set ℝ := {u : ℝ | 0 ≤ f u}
    let s₂ : Set ℝ := {u : ℝ | f u ≤ 0}
    have hs₁ : MeasurableSet s₁ := measurableSet_le measurable_const hf_meas
    have hs₂ : MeasurableSet s₂ := measurableSet_le hf_meas measurable_const
    have hz₁ : (⇑f : ℝ → ℝ) =ᵐ[volume.restrict (s₁ ∩ I)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hs₁.inter measurableSet_Ioc) fun _ hu ↦ hu.1)
        (hf_I.mono_set Set.inter_subset_right)).mp (h_all s₁ hs₁)
    have hz₂ : (⇑f : ℝ → ℝ) =ᵐ[volume.restrict (s₂ ∩ I)] 0 := by
      have hneg := (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hs₂.inter measurableSet_Ioc) fun _ hu ↦ neg_nonneg.mpr hu.1)
        (hf_I.mono_set Set.inter_subset_right).neg).mp (by
          rw [integral_neg, h_all s₂ hs₂, neg_zero])
      filter_upwards [hneg] with u hu
      exact neg_eq_zero.mp hu
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' (hs₁.inter measurableSet_Ioc)] at hz₁
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' (hs₂.inter measurableSet_Ioc)] at hz₂
    have hsub_N : {u : ℝ | u ∈ I ∧ f u ≠ 0} ⊆
        ({a : ℝ | ¬ f a = (0 : ℝ → ℝ) a} ∩ (s₁ ∩ I)) ∪
          ({a : ℝ | ¬ f a = (0 : ℝ → ℝ) a} ∩ (s₂ ∩ I)) := by
      intro u ⟨huI, hfu⟩
      rcases le_total 0 (f u) with h | h
      · exact Or.inl ⟨hfu, h, huI⟩
      · exact Or.inr ⟨hfu, h, huI⟩
    exact measure_mono_null hsub_N (measure_union_null hz₁ hz₂)
  apply Lp.ext
  filter_upwards [hae_zero, Lp.coeFn_zero ℝ 2 volume] with u hu hz
  rw [hu, hz, Pi.zero_apply]

/-- Explicit orthonormal Haar wavelet Hilbert basis of $L^2(\mathbb{R})$ indexed by `ℕ`. -/
noncomputable def haarHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_haarLp.comp haarEquiv haarEquiv.injective)
    (by
      change (Submodule.span ℝ (Set.range (haarLp ∘ haarEquiv)))ᗮ = ⊥
      rw [Set.range_comp, haarEquiv.range_eq_univ, Set.image_univ]
      exact orthogonal_span_haarLp_eq_bot)

/-- Value of `haarHilbertBasis n` coincides with `haarLp (haarEquiv n)`. -/
@[simp] lemma haarHilbertBasis_apply (n : ℕ) :
    haarHilbertBasis n = haarLp (haarEquiv n) := by
  simp [haarHilbertBasis]

end HaarWaveletBasis

end Papers.arxiv_2208_14987
