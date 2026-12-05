module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Signal Model and Notation for Line Spectral Estimation (`arXiv:2210.10302v1`)

This module formalizes the mathematical notation and problem setup (Notation and Section II) of
Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line Spectral
Estimation and Detection* (`arXiv:2210.10302v1`).

## Main declarations

- `Papers.arxiv_2210_10302.wrapAroundDist`: wrap-around frequency distance on
  $\mathbb{R} / 2\pi\mathbb{Z}$, with attainment (`exists_int_eq_wrapAroundDist`), metric
  properties (`wrapAroundDist_nonneg`, `wrapAroundDist_le_pi`, `wrapAroundDist_self`,
  `wrapAroundDist_symm`, `wrapAroundDist_triangle`), $2\pi$-periodicity
  (`wrapAroundDist_add_two_pi_left`, `wrapAroundDist_add_two_pi_right`), zero characterization
  (`wrapAroundDist_eq_zero_iff`), and principal-interval reduction
  (`wrapAroundDist_eq_abs_of_abs_le_pi`).
- `Papers.arxiv_2210_10302.steeringVec`: 1D array steering vector
  $\mathbf{a}_P(\omega) \in \mathbb{C}^P$, with `normSq_steeringVec`, `inner_steeringVec_self`,
  and `inner_steeringVec_eq_sum`.
- `Papers.arxiv_2210_10302.SignalTensor`, `Papers.arxiv_2210_10302.steeringTensor`, and
  `Papers.arxiv_2210_10302.lineSpectralTensor`: $D$-dimensional complex signal tensor space,
  outer-product steering tensor $\mathcal{A}(\boldsymbol{\omega})$, and noiseless $K$-component
  line spectral tensor $\mathcal{Z}$, with `normSq_steeringTensor` and
  `inner_steeringTensor_eq_prod`.
- `Papers.arxiv_2210_10302.tensorIndexEquiv`, `Papers.arxiv_2210_10302.vectorizeTensor`,
  `Papers.arxiv_2210_10302.kronSteeringVec`, and `Papers.arxiv_2210_10302.steeringMatrix`:
  column-major tensor vectorization and Kronecker-product steering representation, with
  `vectorizeTensor_steeringTensor_eq_kron` and `vectorizeTensor_lineSpectralTensor_eq_mulVec`.
- `Papers.arxiv_2210_10302.integratedSNR` and `Papers.arxiv_2210_10302.perSampleSNR`:
  integrated and per-sample signal-to-noise ratios in decibels, with
  `integratedSNR_eq_perSampleSNR_add`.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`):
  - Notation: `wrapAroundDist` and its metric/periodicity API.
  - `\label{Problem Setup}`:
    - `\label{outprodmodel}`, `\label{simple multiple tensor model}`: `SignalTensor`,
      `steeringTensor`, `lineSpectralTensor`, `normSq_steeringTensor`,
      `inner_steeringTensor_eq_prod`.
    - `\label{the definition of line spectrum}`: `steeringVec`, `normSq_steeringVec`,
      `inner_steeringVec_self`, `inner_steeringVec_eq_sum`.
    - `\label{multiple vector model}`, `\label{defineaNomega}`: `tensorIndexEquiv`,
      `vectorizeTensor`, `kronSteeringVec`, `vectorizeTensor_steeringTensor_eq_kron`.
    - `\label{defineA}`, `\label{receive model}`: `steeringMatrix`,
      `vectorizeTensor_lineSpectralTensor_eq_mulVec`.
    - `\label{defofSNR}`: `integratedSNR`, `perSampleSNR`, `integratedSNR_eq_perSampleSNR_add`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open scoped Matrix Kronecker

section WrapAroundDist

/-- Wrap-around distance between two angular frequencies $\omega_1, \omega_2 \in \mathbb{R}$,
defined as $\inf_{a \in \mathbb{Z}} |\omega_2 - \omega_1 + 2\pi a|$. -/
noncomputable def wrapAroundDist (ω₁ ω₂ : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ a : ℤ, d = |ω₂ - ω₁ + 2 * Real.pi * a| }

theorem wrapAroundDist_def (ω₁ ω₂ : ℝ) :
    wrapAroundDist ω₁ ω₂ = sInf { d : ℝ | ∃ a : ℤ, d = |ω₂ - ω₁ + 2 * Real.pi * a| } :=
  rfl

theorem wrapAroundDist_le_abs_add_two_pi_mul (ω₁ ω₂ : ℝ) (a : ℤ) :
    wrapAroundDist ω₁ ω₂ ≤ |ω₂ - ω₁ + 2 * Real.pi * a| :=
  csInf_le ⟨0, fun _ ⟨_, hk⟩ ↦ hk ▸ abs_nonneg _⟩ ⟨a, rfl⟩

theorem wrapAroundDist_nonneg (ω₁ ω₂ : ℝ) : 0 ≤ wrapAroundDist ω₁ ω₂ :=
  Real.sInf_nonneg fun _ ⟨_, ha⟩ ↦ ha ▸ abs_nonneg _

private lemma abs_le_abs_add_two_pi_mul {r : ℝ} (hr : |r| ≤ Real.pi) (b : ℤ) :
    |r| ≤ |r + 2 * Real.pi * b| := by
  have hr_bounds : -Real.pi ≤ r ∧ r ≤ Real.pi := abs_le.mp hr
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · have hb_le : (b : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hb_neg
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : r + 2 * Real.pi * b ≤ -Real.pi := by nlinarith
    exact le_trans hr (le_trans (by linarith) (neg_le_abs _))
  · simp
  · have hb_ge : (1 : ℝ) ≤ b := by exact_mod_cast Int.add_one_le_of_lt hb_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.pi ≤ r + 2 * Real.pi * b := by nlinarith
    exact le_trans hr (le_trans h1 (le_abs_self _))

private lemma exists_int_abs_le_pi_and_le (x : ℝ) :
    ∃ a : ℤ, |x + 2 * Real.pi * a| ≤ Real.pi ∧
      ∀ b : ℤ, |x + 2 * Real.pi * a| ≤ |x + 2 * Real.pi * b| := by
  have ht : 0 < 2 * Real.pi := by positivity
  set m : ℤ := Int.floor ((x + Real.pi) / (2 * Real.pi))
  have hm_le : (m : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hlt_m : (x + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (m : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ ht).mp hm_le
  have h2 : x + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ ht).mp hlt_m
  have ha_pi : |x + 2 * Real.pi * ((-m : ℤ) : ℝ)| ≤ Real.pi := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine ⟨-m, ha_pi, fun b ↦ ?_⟩
  have hrewrite : x + 2 * Real.pi * (b : ℝ) =
      (x + 2 * Real.pi * ((-m : ℤ) : ℝ)) + 2 * Real.pi * ((b - (-m) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hrewrite]
  exact abs_le_abs_add_two_pi_mul ha_pi (b - (-m))

/-- The infimum defining `wrapAroundDist ω₁ ω₂` is attained by an integer shift. -/
theorem exists_int_eq_wrapAroundDist (ω₁ ω₂ : ℝ) :
    ∃ a : ℤ, wrapAroundDist ω₁ ω₂ = |ω₂ - ω₁ + 2 * Real.pi * a| := by
  obtain ⟨a, _, ha⟩ := exists_int_abs_le_pi_and_le (ω₂ - ω₁)
  refine ⟨a, le_antisymm (wrapAroundDist_le_abs_add_two_pi_mul ω₁ ω₂ a) ?_⟩
  exact le_csInf ⟨|ω₂ - ω₁ + 2 * Real.pi * a|, a, rfl⟩ fun _ ⟨b, hb⟩ ↦ hb ▸ ha b

/-- The wrap-around distance between any two real frequencies is at most $\pi$. -/
theorem wrapAroundDist_le_pi (ω₁ ω₂ : ℝ) : wrapAroundDist ω₁ ω₂ ≤ Real.pi := by
  obtain ⟨a, ha_pi, _⟩ := exists_int_abs_le_pi_and_le (ω₂ - ω₁)
  exact (wrapAroundDist_le_abs_add_two_pi_mul ω₁ ω₂ a).trans ha_pi

@[simp]
theorem wrapAroundDist_self (ω : ℝ) : wrapAroundDist ω ω = 0 := by
  refine le_antisymm ?_ (wrapAroundDist_nonneg ω ω)
  simpa using wrapAroundDist_le_abs_add_two_pi_mul ω ω 0

/-- Symmetry of the wrap-around distance: `wrapAroundDist ω₁ ω₂ = wrapAroundDist ω₂ ω₁`. -/
theorem wrapAroundDist_symm (ω₁ ω₂ : ℝ) :
    wrapAroundDist ω₁ ω₂ = wrapAroundDist ω₂ ω₁ := by
  rw [wrapAroundDist_def, wrapAroundDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    push_cast
    rw [← abs_neg]
    ring_nf
  · rintro ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    push_cast
    rw [← abs_neg]
    ring_nf

/-- Triangle inequality for the wrap-around distance. -/
theorem wrapAroundDist_triangle (ω₁ ω₂ ω₃ : ℝ) :
    wrapAroundDist ω₁ ω₃ ≤ wrapAroundDist ω₁ ω₂ + wrapAroundDist ω₂ ω₃ := by
  obtain ⟨a₁, ha₁⟩ := exists_int_eq_wrapAroundDist ω₁ ω₂
  obtain ⟨a₂, ha₂⟩ := exists_int_eq_wrapAroundDist ω₂ ω₃
  rw [ha₁, ha₂]
  calc
    wrapAroundDist ω₁ ω₃
        ≤ |ω₃ - ω₁ + 2 * Real.pi * ((a₁ + a₂ : ℤ) : ℝ)| :=
          wrapAroundDist_le_abs_add_two_pi_mul ω₁ ω₃ (a₁ + a₂)
    _ = |(ω₂ - ω₁ + 2 * Real.pi * a₁) + (ω₃ - ω₂ + 2 * Real.pi * a₂)| := by
          push_cast
          ring_nf
    _ ≤ |ω₂ - ω₁ + 2 * Real.pi * a₁| + |ω₃ - ω₂ + 2 * Real.pi * a₂| :=
          abs_add_le _ _

@[simp]
theorem wrapAroundDist_add_two_pi_left (ω₁ ω₂ : ℝ) (k : ℤ) :
    wrapAroundDist (ω₁ + 2 * Real.pi * k) ω₂ = wrapAroundDist ω₁ ω₂ := by
  rw [wrapAroundDist_def, wrapAroundDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a - k, ?_⟩
    push_cast
    ring_nf
  · rintro ⟨a, rfl⟩
    refine ⟨a + k, ?_⟩
    push_cast
    ring_nf

@[simp]
theorem wrapAroundDist_add_two_pi_right (ω₁ ω₂ : ℝ) (k : ℤ) :
    wrapAroundDist ω₁ (ω₂ + 2 * Real.pi * k) = wrapAroundDist ω₁ ω₂ := by
  rw [wrapAroundDist_symm, wrapAroundDist_add_two_pi_left, wrapAroundDist_symm]

/-- Two frequencies have zero wrap-around distance if and only if they differ by an integer
multiple of $2\pi$. -/
theorem wrapAroundDist_eq_zero_iff (ω₁ ω₂ : ℝ) :
    wrapAroundDist ω₁ ω₂ = 0 ↔ ∃ k : ℤ, ω₂ - ω₁ = 2 * Real.pi * k := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_int_eq_wrapAroundDist ω₁ ω₂
    rw [h, eq_comm, abs_eq_zero] at ha
    refine ⟨-a, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine le_antisymm ?_ (wrapAroundDist_nonneg ω₁ ω₂)
    have hle := wrapAroundDist_le_abs_add_two_pi_mul ω₁ ω₂ (-k)
    have hzero : ω₂ - ω₁ + 2 * Real.pi * ((-k : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    rw [hzero, abs_zero] at hle
    exact hle

/-- When $|\omega_2 - \omega_1| \le \pi$, the wrap-around distance reduces to the Euclidean
absolute difference $|\omega_2 - \omega_1|$. -/
theorem wrapAroundDist_eq_abs_of_abs_le_pi {ω₁ ω₂ : ℝ} (h : |ω₂ - ω₁| ≤ Real.pi) :
    wrapAroundDist ω₁ ω₂ = |ω₂ - ω₁| := by
  refine le_antisymm ?_ ?_
  · simpa using wrapAroundDist_le_abs_add_two_pi_mul ω₁ ω₂ 0
  · exact le_csInf ⟨|ω₂ - ω₁|, 0, by simp⟩ fun _ ⟨b, hb⟩ ↦ hb ▸ abs_le_abs_add_two_pi_mul h b

end WrapAroundDist

section SteeringVec

/-- One-dimensional array steering vector
$\mathbf{a}_P(\omega) = [1, e^{\mathrm{j}\omega}, \dots, e^{\mathrm{j}(P-1)\omega}]^{\mathrm{T}}$
in `EuclideanSpace ℂ (Fin P)`. -/
noncomputable def steeringVec (P : ℕ) (ω : ℝ) : EuclideanSpace ℂ (Fin P) :=
  WithLp.toLp 2 fun p : Fin P ↦ Complex.exp (Complex.I * (p : ℂ) * (ω : ℂ))

theorem steeringVec_def (P : ℕ) (ω : ℝ) :
    steeringVec P ω =
      WithLp.toLp 2 fun p : Fin P ↦ Complex.exp (Complex.I * (p : ℂ) * (ω : ℂ)) :=
  rfl

@[simp, grind =]
theorem steeringVec_apply (P : ℕ) (ω : ℝ) (p : Fin P) :
    steeringVec P ω p = Complex.exp (Complex.I * (p : ℂ) * (ω : ℂ)) :=
  rfl

/-- Every entry of the 1D array steering vector $\mathbf{a}_P(\omega)$ has unit modulus. -/
theorem norm_steeringVec_apply (P : ℕ) (ω : ℝ) (p : Fin P) :
    ‖steeringVec P ω p‖ = 1 := by
  rw [steeringVec_apply]
  have hmul : Complex.I * (p : ℂ) * (ω : ℂ) = (((p : ℝ) * ω : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-- Squared Euclidean norm of the 1D array steering vector: $\|\mathbf{a}_P(\omega)\|_2^2 = P$. -/
theorem normSq_steeringVec (P : ℕ) (ω : ℝ) :
    ‖steeringVec P ω‖ ^ 2 = (P : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [norm_steeringVec_apply]
  simp

/-- Self inner product of the 1D array steering vector:
$\langle \mathbf{a}_P(\omega), \mathbf{a}_P(\omega) \rangle = P$. -/
theorem inner_steeringVec_self (P : ℕ) (ω : ℝ) :
    inner ℂ (steeringVec P ω) (steeringVec P ω) = (P : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, normSq_steeringVec, map_natCast]

/-- Inner product of two 1D array steering vectors expressed as an exponential sum:
$\langle \mathbf{a}_P(\omega_1), \mathbf{a}_P(\omega_2) \rangle =
\sum_{p=0}^{P-1} e^{\mathrm{j} p (\omega_2 - \omega_1)}$. -/
theorem inner_steeringVec_eq_sum (P : ℕ) (ω₁ ω₂ : ℝ) :
    inner ℂ (steeringVec P ω₁) (steeringVec P ω₂) =
      ∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * ((ω₂ : ℂ) - (ω₁ : ℂ))) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, steeringVec_apply, steeringVec_apply, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * (p : ℂ) * (ω₁ : ℂ)) =
      -Complex.I * (p : ℂ) * (ω₁ : ℂ) := by
    simp [mul_assoc]
  rw [hconj, mul_comm, ← Complex.exp_add]
  congr 1
  ring

end SteeringVec

section SignalTensor

/-- Space of $D$-dimensional complex signal tensors of dimensions
$N_0 \times \cdots \times N_{D-1}$, equipped with the Euclidean ($\ell^2$ / Frobenius) inner
product and norm. -/
abbrev SignalTensor (D : ℕ) (N : Fin D → ℕ) : Type :=
  EuclideanSpace ℂ (∀ d : Fin D, Fin (N d))

/-- Multidimensional outer-product steering tensor
$\mathcal{A}(\boldsymbol{\omega}) = \mathbf{a}_{N_0}(\omega_0) \circ \cdots \circ
\mathbf{a}_{N_{D-1}}(\omega_{D-1})$ in `SignalTensor D N`. -/
noncomputable def steeringTensor (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ) :
    SignalTensor D N :=
  WithLp.toLp 2 fun n : ∀ d : Fin D, Fin (N d) ↦
    ∏ d : Fin D, steeringVec (N d) (ω d) (n d)

theorem steeringTensor_def (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ) :
    steeringTensor D N ω =
      WithLp.toLp 2 fun n : ∀ d : Fin D, Fin (N d) ↦
        ∏ d : Fin D, steeringVec (N d) (ω d) (n d) :=
  rfl

@[simp, grind =]
theorem steeringTensor_apply (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ)
    (n : ∀ d : Fin D, Fin (N d)) :
    steeringTensor D N ω n = ∏ d : Fin D, steeringVec (N d) (ω d) (n d) :=
  rfl

/-- Noiseless $K$-component multidimensional line spectral tensor
$\mathcal{Z} = \sum_{k=0}^{K-1} x_k \mathcal{A}(\boldsymbol{\omega}_k)$. -/
noncomputable def lineSpectralTensor (D : ℕ) (N : Fin D → ℕ) (K : ℕ)
    (x : Fin K → ℂ) (ω : Fin K → Fin D → ℝ) : SignalTensor D N :=
  ∑ k : Fin K, x k • steeringTensor D N (ω k)

theorem lineSpectralTensor_def (D : ℕ) (N : Fin D → ℕ) (K : ℕ)
    (x : Fin K → ℂ) (ω : Fin K → Fin D → ℝ) :
    lineSpectralTensor D N K x ω = ∑ k : Fin K, x k • steeringTensor D N (ω k) :=
  rfl

@[simp, grind =]
theorem lineSpectralTensor_apply (D : ℕ) (N : Fin D → ℕ) (K : ℕ)
    (x : Fin K → ℂ) (ω : Fin K → Fin D → ℝ) (n : ∀ d : Fin D, Fin (N d)) :
    lineSpectralTensor D N K x ω n =
      ∑ k : Fin K, x k * steeringTensor D N (ω k) n := by
  simp [lineSpectralTensor]

/-- Squared Frobenius norm of the $D$-dimensional outer-product steering tensor:
$\|\mathcal{A}(\boldsymbol{\omega})\|_F^2 = \prod_{d=0}^{D-1} N_d$. -/
theorem normSq_steeringTensor (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ) :
    ‖steeringTensor D N ω‖ ^ 2 = ((∏ d : Fin D, N d : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [steeringTensor_apply, norm_prod, norm_steeringVec_apply]
  simp

/-- Inner product of two $D$-dimensional outer-product steering tensors factors as the product of
the 1D steering vector inner products across all dimensions. -/
theorem inner_steeringTensor_eq_prod (D : ℕ) (N : Fin D → ℕ) (ω₁ ω₂ : Fin D → ℝ) :
    inner ℂ (steeringTensor D N ω₁) (steeringTensor D N ω₂) =
      ∏ d : Fin D, inner ℂ (steeringVec (N d) (ω₁ d)) (steeringVec (N d) (ω₂ d)) := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, steeringTensor_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun d p ↦
    steeringVec (N d) (ω₂ d) p * starRingEnd ℂ (steeringVec (N d) (ω₁ d) p)).symm

end SignalTensor

section VectorizationAndKronecker

/-- Canonical column-major equivalence between multi-indices `(∀ d : Fin D, Fin (N d))` and
linear indices `Fin (∏ d : Fin D, N d)`. -/
def tensorIndexEquiv :
    (D : ℕ) → (N : Fin D → ℕ) → (∀ d : Fin D, Fin (N d)) ≃ Fin (∏ d : Fin D, N d)
  | 0, N =>
      { toFun := fun _ ↦ ⟨0, by rw [Fin.prod_univ_zero]; exact Nat.zero_lt_one⟩
        invFun := fun _ d ↦ Fin.elim0 d
        left_inv := fun n ↦ by ext d; exact Fin.elim0 d
        right_inv := fun i ↦ Fin.ext (by
          have hi : (i : ℕ) < 1 := by simpa using i.isLt
          lia) }
  | d + 1, N =>
      have hprod : N (Fin.last d) * ∏ j : Fin d, N j.castSucc =
          ∏ j : Fin (d + 1), N j := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      let splitLast :
          (∀ j : Fin (d + 1), Fin (N j)) ≃
            Fin (N (Fin.last d)) × (∀ j : Fin d, Fin (N j.castSucc)) :=
        { toFun := fun f ↦ (f (Fin.last d), fun j ↦ f j.castSucc)
          invFun := fun p ↦ Fin.snoc p.2 p.1
          left_inv := Fin.snoc_init_self
          right_inv := fun p ↦ by ext <;> simp }
      splitLast.trans
        ((Equiv.prodCongr (Equiv.refl _) (tensorIndexEquiv d fun j ↦ N j.castSucc)).trans
          (finProdFinEquiv.trans (finCongr hprod)))

theorem tensorIndexEquiv_zero (N : Fin 0 → ℕ) (n : ∀ d : Fin 0, Fin (N d)) :
    (tensorIndexEquiv 0 N n : ℕ) = 0 :=
  rfl

theorem tensorIndexEquiv_succ (d : ℕ) (N : Fin (d + 1) → ℕ)
    (n : ∀ j : Fin (d + 1), Fin (N j))
    (hprod : N (Fin.last d) * ∏ j : Fin d, N j.castSucc = ∏ j : Fin (d + 1), N j) :
    tensorIndexEquiv (d + 1) N n =
      finCongr hprod (finProdFinEquiv (n (Fin.last d),
        tensorIndexEquiv d (fun j ↦ N j.castSucc) (fun j ↦ n j.castSucc))) := by
  ext
  rfl

/-- Column-major vectorization linear isometry equivalence mapping a $D$-dimensional signal tensor
in `SignalTensor D N` to a vector in `EuclideanSpace ℂ (Fin (∏ d : Fin D, N d))`. -/
noncomputable def vectorizeTensor (D : ℕ) (N : Fin D → ℕ) :
    SignalTensor D N ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (∏ d : Fin D, N d)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tensorIndexEquiv D N)

@[simp, grind =]
theorem vectorizeTensor_apply (D : ℕ) (N : Fin D → ℕ) (Y : SignalTensor D N)
    (i : Fin (∏ d : Fin D, N d)) :
    vectorizeTensor D N Y i = Y ((tensorIndexEquiv D N).symm i) :=
  rfl

theorem vectorizeTensor_apply_tensorIndexEquiv (D : ℕ) (N : Fin D → ℕ) (Y : SignalTensor D N)
    (n : ∀ d : Fin D, Fin (N d)) :
    vectorizeTensor D N Y (tensorIndexEquiv D N n) = Y n := by
  simp

@[simp, grind =]
theorem vectorizeTensor_symm_apply (D : ℕ) (N : Fin D → ℕ)
    (y : EuclideanSpace ℂ (Fin (∏ d : Fin D, N d))) (n : ∀ d : Fin D, Fin (N d)) :
    (vectorizeTensor D N).symm y n = y (tensorIndexEquiv D N n) := by
  rw [vectorizeTensor, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- Kronecker-product steering vector
$\mathbf{a}_N(\boldsymbol{\omega}) = \mathbf{a}_{N_{D-1}}(\omega_{D-1}) \otimes \cdots \otimes
\mathbf{a}_{N_0}(\omega_0)$ in `EuclideanSpace ℂ (Fin (∏ d : Fin D, N d))`. -/
noncomputable def kronSteeringVec :
    (D : ℕ) → (N : Fin D → ℕ) → (ω : Fin D → ℝ) →
      EuclideanSpace ℂ (Fin (∏ d : Fin D, N d))
  | 0, _, _ => WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  | d + 1, N, ω =>
      have hprod : N (Fin.last d) * ∏ j : Fin d, N j.castSucc =
          ∏ j : Fin (d + 1), N j := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      let U : Matrix (Fin (N (Fin.last d))) (Fin 1) ℂ :=
        Matrix.of fun i _ ↦ steeringVec (N (Fin.last d)) (ω (Fin.last d)) i
      let V : Matrix (Fin (∏ j : Fin d, N j.castSucc)) (Fin 1) ℂ :=
        Matrix.of fun j _ ↦ kronSteeringVec d (fun k ↦ N k.castSucc) (fun k ↦ ω k.castSucc) j
      let K : Matrix (Fin (∏ j : Fin (d + 1), N j)) (Fin (1 * 1)) ℂ :=
        Matrix.reindex (finProdFinEquiv.trans (finCongr hprod)) finProdFinEquiv (U ⊗ₖ V)
      WithLp.toLp 2 fun idx ↦ K idx ⟨0, Nat.one_pos⟩

theorem kronSteeringVec_succ (d : ℕ) (N : Fin (d + 1) → ℕ) (ω : Fin (d + 1) → ℝ)
    (hprod : N (Fin.last d) * ∏ j : Fin d, N j.castSucc = ∏ j : Fin (d + 1), N j) :
    kronSteeringVec (d + 1) N ω =
      WithLp.toLp 2 fun idx ↦
        (Matrix.reindex (finProdFinEquiv.trans (finCongr hprod)) finProdFinEquiv
          ((Matrix.of fun i (_ : Fin 1) ↦ steeringVec (N (Fin.last d)) (ω (Fin.last d)) i) ⊗ₖ
            (Matrix.of fun j (_ : Fin 1) ↦
              kronSteeringVec d (fun k ↦ N k.castSucc) (fun k ↦ ω k.castSucc) j)))
          idx ⟨0, Nat.one_pos⟩ :=
  rfl

@[simp]
theorem kronSteeringVec_apply_tensorIndexEquiv (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ)
    (n : ∀ d : Fin D, Fin (N d)) :
    kronSteeringVec D N ω (tensorIndexEquiv D N n) =
      ∏ d : Fin D, steeringVec (N d) (ω d) (n d) := by
  induction D with
  | zero =>
    simp [kronSteeringVec]
  | succ d ih =>
    have hprod : N (Fin.last d) * ∏ j : Fin d, N j.castSucc =
        ∏ j : Fin (d + 1), N j := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    rw [tensorIndexEquiv_succ d N n hprod, kronSteeringVec_succ d N ω hprod]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin (1 * 1)) = finProdFinEquiv (0, 0) := rfl
    rw [← Equiv.trans_apply finProdFinEquiv (finCongr hprod), h0]
    simp [ih (fun j ↦ N j.castSucc) (fun j ↦ ω j.castSucc) (fun j ↦ n j.castSucc),
      Fin.prod_univ_castSucc, mul_comm]

/-- Array manifold steering matrix
$\mathbf{A} = [\mathbf{a}_N(\boldsymbol{\omega}_0), \dots, \mathbf{a}_N(\boldsymbol{\omega}_{K-1})]$
with columns given by `kronSteeringVec D N (ω k)`. -/
noncomputable def steeringMatrix (D : ℕ) (N : Fin D → ℕ) (K : ℕ)
    (ω : Fin K → Fin D → ℝ) : Matrix (Fin (∏ d : Fin D, N d)) (Fin K) ℂ :=
  Matrix.of fun i k ↦ kronSteeringVec D N (ω k) i

theorem steeringMatrix_def (D : ℕ) (N : Fin D → ℕ) (K : ℕ) (ω : Fin K → Fin D → ℝ) :
    steeringMatrix D N K ω = Matrix.of fun i k ↦ kronSteeringVec D N (ω k) i :=
  rfl

@[simp, grind =]
theorem steeringMatrix_apply (D : ℕ) (N : Fin D → ℕ) (K : ℕ) (ω : Fin K → Fin D → ℝ)
    (i : Fin (∏ d : Fin D, N d)) (k : Fin K) :
    steeringMatrix D N K ω i k = kronSteeringVec D N (ω k) i :=
  rfl

/-- Vectorizing the outer-product steering tensor `steeringTensor D N ω` yields the
Kronecker-product steering vector `kronSteeringVec D N ω`. -/
theorem vectorizeTensor_steeringTensor_eq_kron (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ) :
    vectorizeTensor D N (steeringTensor D N ω) = kronSteeringVec D N ω := by
  ext idx
  obtain ⟨n, rfl⟩ := (tensorIndexEquiv D N).surjective idx
  simp

/-- Squared Euclidean norm of the Kronecker-product steering vector:
$\|\mathbf{a}_N(\boldsymbol{\omega})\|_2^2 = \prod_{d=0}^{D-1} N_d$. -/
theorem normSq_kronSteeringVec (D : ℕ) (N : Fin D → ℕ) (ω : Fin D → ℝ) :
    ‖kronSteeringVec D N ω‖ ^ 2 = ((∏ d : Fin D, N d : ℕ) : ℝ) := by
  rw [← vectorizeTensor_steeringTensor_eq_kron, LinearIsometryEquiv.norm_map,
    normSq_steeringTensor]

/-- Inner product of two Kronecker-product steering vectors factors as the product of the 1D
steering vector inner products across all dimensions. -/
theorem inner_kronSteeringVec_eq_prod (D : ℕ) (N : Fin D → ℕ) (ω₁ ω₂ : Fin D → ℝ) :
    inner ℂ (kronSteeringVec D N ω₁) (kronSteeringVec D N ω₂) =
      ∏ d : Fin D, inner ℂ (steeringVec (N d) (ω₁ d)) (steeringVec (N d) (ω₂ d)) := by
  rw [← vectorizeTensor_steeringTensor_eq_kron, ← vectorizeTensor_steeringTensor_eq_kron,
    LinearIsometryEquiv.inner_map_map, inner_steeringTensor_eq_prod]

/-- Vectorizing the $K$-component line spectral tensor `lineSpectralTensor D N K x ω` yields
the matrix-vector product `(steeringMatrix D N K ω) *ᵥ x`. -/
theorem vectorizeTensor_lineSpectralTensor_eq_mulVec (D : ℕ) (N : Fin D → ℕ) (K : ℕ)
    (x : Fin K → ℂ) (ω : Fin K → Fin D → ℝ) :
    vectorizeTensor D N (lineSpectralTensor D N K x ω) =
      WithLp.toLp 2 ((steeringMatrix D N K ω) *ᵥ x) := by
  ext idx
  simp [lineSpectralTensor, map_sum, map_smul, vectorizeTensor_steeringTensor_eq_kron,
    Matrix.mulVec, dotProduct, mul_comm]

end VectorizationAndKronecker

section SNR

/-- Integrated signal-to-noise ratio in decibels for a target of amplitude $x$, total sample
count $N = \prod_{d=0}^{D-1} N_d$, and noise variance $\sigma^2$, defined as
$10 \log_{10}(N |x|^2 / \sigma^2)$. -/
noncomputable def integratedSNR (N : ℕ) (x : ℂ) (σSq : ℝ) : ℝ :=
  10 * Real.logb 10 ((N : ℝ) * ‖x‖ ^ 2 / σSq)

theorem integratedSNR_def (N : ℕ) (x : ℂ) (σSq : ℝ) :
    integratedSNR N x σSq = 10 * Real.logb 10 ((N : ℝ) * ‖x‖ ^ 2 / σSq) :=
  rfl

/-- Per-sample signal-to-noise ratio in decibels for a target of amplitude $x$ and noise
variance $\sigma^2$, defined as $10 \log_{10}(|x|^2 / \sigma^2)$. -/
noncomputable def perSampleSNR (x : ℂ) (σSq : ℝ) : ℝ :=
  10 * Real.logb 10 (‖x‖ ^ 2 / σSq)

theorem perSampleSNR_def (x : ℂ) (σSq : ℝ) :
    perSampleSNR x σSq = 10 * Real.logb 10 (‖x‖ ^ 2 / σSq) :=
  rfl

/-- Integrated SNR equals per-sample SNR plus the coherent integration gain $10 \log_{10}(N)$
whenever $N > 0$, $x \neq 0$, and $\sigma^2 > 0$. -/
theorem integratedSNR_eq_perSampleSNR_add {N : ℕ} {x : ℂ} {σSq : ℝ}
    (hN : 0 < N) (hx : x ≠ 0) (hσ : 0 < σSq) :
    integratedSNR N x σSq = perSampleSNR x σSq + 10 * Real.logb 10 N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hx_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  have hdiv_ne : ‖x‖ ^ 2 / σSq ≠ 0 := div_ne_zero hx_ne hσ_ne
  rw [integratedSNR_def, perSampleSNR_def, mul_div_assoc, Real.logb_mul hN_ne hdiv_ne]
  ring

end SNR

end Papers.arxiv_2210_10302
