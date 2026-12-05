module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2209_06763.WelchBounds
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.NumberTheory.Padics.Basic

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.TensorPower.Pairing
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.Hensel

/-!
# p-adic Welch Bounds

Formalization of Section 2 of K. Mahesh Krishna, *"p-adic Welch Bounds and p-adic Zauner
Conjecture"* (`arXiv:2209.06763`):

- The standard bilinear pairing `padicInner a b = ∑ j, a j * b j` on `Fin d → K` over any
  characteristic-zero ultrametric normed field `K` (and specifically `ℚ_[p]`).
- First-order `p`-adic Welch bound (general trace/diagonal frame operator version and
  `⟨τ_j, τ_j⟩ = 1` specialization) over `ℚ_[p]` and over general ultrametric normed fields of
  characteristic `0`.
- Symmetric `m`-tensor dimension formula `Module.finrank K (Sym[K]^m V) = C(d + m - 1, m)`
  and `Module.finrank K (TensorPower.symmetricTensors K V m) = C(d + m - 1, m)`.
- The canonical induced bilinear pairing `tensorDotPairing` on `⨂[K]^m (Fin d → K)` and its
  restriction `symTensorInner` to `TensorPower.symmetricTensors K (Fin d → K) m`, satisfying
  `symTensorInner (pureSymTensor τ_j) (pureSymTensor τ_k) = padicInner τ_j τ_k ^ m`.
- Higher-order `p`-adic Welch bound over `ℚ_[p]` and over general ultrametric normed fields of
  characteristic `0`, together with the structural characterization of its bilinear symmetric-tensor
  frame hypothesis and non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2209.06763».padicInner`: coordinate dot product `∑ j, a j * b j` on `Fin d → K`.
- `Papers.«arxiv-2209.06763».maxDiagOffDiag`: `max (|diag|) (max_{j ≠ k} |offDiag j k|)`.
- `Papers.«arxiv-2209.06763».nonarchimedean_welch_first_bound`: general ultrametric first-order
  Welch bound.
- `Papers.«arxiv-2209.06763».padic_welch_first_bound`,
  `Papers.«arxiv-2209.06763».padic_welch_first_bound_unit`: first-order `p`-adic Welch bounds.
- `Papers.«arxiv-2209.06763».finrank_symmetricPower_eq_choose`,
  `Papers.«arxiv-2209.06763».finrank_symmetricTensors_eq_choose`: symmetric tensor dimension.
- `Papers.«arxiv-2209.06763».pureSymTensor`, `Papers.«arxiv-2209.06763».symTensorInner`,
  `Papers.«arxiv-2209.06763».nonarchimedean_welch_higher_bound`,
  `Papers.«arxiv-2209.06763».padic_welch_higher_bound`,
  `Papers.«arxiv-2209.06763».padic_welch_higher_bound_unit`: higher-order `p`-adic Welch bounds.
- `Papers.«arxiv-2209.06763».eq_zero_of_symTensor_frame_eq_smul`,
  `Papers.«arxiv-2209.06763».card_eq_zero_of_symTensor_frame_eq_smul_unit`: frame characterization
  for `2 ≤ d` and `2 ≤ m`.
- `Papers.«arxiv-2209.06763».symTensor_frame_witness_dim_one`,
  `Papers.«arxiv-2209.06763».symTensor_frame_witness_order_one`,
  `Papers.«arxiv-2209.06763».symTensor_frame_witness_five`: non-vacuity witnesses for the
  higher-order frame hypothesis.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Section 2 (`\langle a, b \rangle`): `Papers.«arxiv-2209.06763».padicInner`.
  - Theorem 2.1 (`\label{WELCHNON1}`): `Papers.«arxiv-2209.06763».padic_welch_first_bound`,
    `Papers.«arxiv-2209.06763».padic_welch_first_bound_unit`.
  - Theorem 2.2 (`\label{SYMMETRICTENSORDIMENSION}`):
    `Papers.«arxiv-2209.06763».finrank_symmetricPower_eq_choose`,
    `Papers.«arxiv-2209.06763».finrank_symmetricTensors_eq_choose`.
  - Theorem 2.3 (`\label{WELCHNON2}`): `Papers.«arxiv-2209.06763».padic_welch_higher_bound`,
    `Papers.«arxiv-2209.06763».padic_welch_higher_bound_unit`, and frame characterization
    `eq_zero_of_symTensor_frame_eq_smul`, `card_eq_zero_of_symTensor_frame_eq_smul_unit`.
  - Remark 2.4 (frame operator `S_τ = b • id` diagonalizability hypothesis on symmetric
    `m`-tensors): captured directly by the hypothesis `hframe` in `padic_welch_higher_bound` and
    `nonarchimedean_welch_higher_bound`.
  - Remark 2.5 (arbitrary non-Archimedean valued field):
    `Papers.«arxiv-2209.06763».nonarchimedean_welch_first_bound`,
    `Papers.«arxiv-2209.06763».nonarchimedean_welch_higher_bound`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2209_06763

section PadicInner

variable {K : Type*} [CommSemiring K] {d : ℕ}

/-- Standard bilinear coordinate pairing `∑ j, a j * b j` on `Fin d → K`. -/
def padicInner (a b : Fin d → K) : K :=
  ∑ j : Fin d, a j * b j

/-- Definitional unfolding of `padicInner`. -/
theorem padicInner_def (a b : Fin d → K) : padicInner a b = ∑ j : Fin d, a j * b j := rfl

/-- `padicInner` agrees with `Matrix.dotProduct`. -/
@[simp, grind =]
theorem padicInner_eq_dotProduct (a b : Fin d → K) : padicInner a b = dotProduct a b := rfl

/-- Symmetry of `padicInner`. -/
theorem padicInner_comm (a b : Fin d → K) : padicInner a b = padicInner b a := by
  simp only [padicInner_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (a j) (b j)

/-- First-argument linearity of `padicInner`. -/
def padicInnerLinear (y : Fin d → K) :
    (Fin d → K) →ₗ[K] K where
  toFun x := padicInner x y
  map_add' x₁ x₂ := by
    simp only [padicInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [padicInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

@[simp, grind =]
theorem padicInnerLinear_apply (y x : Fin d → K) :
    padicInnerLinear y x = padicInner x y := rfl

end PadicInner

section MaxDiagOffDiag

/-- Maximum of a diagonal term `diag` and all off-diagonal terms `offDiag j k` (`j ≠ k` in
`Fin n`). Implemented as `Finset.max'` over `{diag} ∪ {offDiag j k | j ≠ k}` so it is nonempty
and total-value-free even for `n = 0, 1`. -/
noncomputable def maxDiagOffDiag {n : ℕ} (diag : ℝ) (offDiag : Fin n → Fin n → ℝ) : ℝ :=
  (insert diag
    ((Finset.univ : Finset (Fin n)).offDiag.image
      fun p : Fin n × Fin n ↦ offDiag p.1 p.2)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `maxDiagOffDiag`. -/
theorem maxDiagOffDiag_def {n : ℕ} (diag : ℝ) (offDiag : Fin n → Fin n → ℝ) :
    maxDiagOffDiag diag offDiag =
      (insert diag
        ((Finset.univ : Finset (Fin n)).offDiag.image
          fun p : Fin n × Fin n ↦ offDiag p.1 p.2)).max'
        (Finset.insert_nonempty _ _) := rfl

/-- The diagonal term is at most `maxDiagOffDiag`. -/
theorem le_maxDiagOffDiag_left {n : ℕ} (diag : ℝ) (offDiag : Fin n → Fin n → ℝ) :
    diag ≤ maxDiagOffDiag diag offDiag :=
  Finset.le_max' _ _ (Finset.mem_insert_self diag _)

/-- Every off-diagonal entry (`j ≠ k`) is at most `maxDiagOffDiag`. -/
theorem le_maxDiagOffDiag_right {n : ℕ} (diag : ℝ) (offDiag : Fin n → Fin n → ℝ)
    {j k : Fin n} (hjk : j ≠ k) :
    offDiag j k ≤ maxDiagOffDiag diag offDiag :=
  Finset.le_max'
    (insert diag
      ((Finset.univ : Finset (Fin n)).offDiag.image
        fun p : Fin n × Fin n ↦ offDiag p.1 p.2))
    (offDiag j k)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(j, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩, rfl⟩))

/-- `maxDiagOffDiag` equals `max diag (maxOffDiag offDiag)` whenever `1 < n`. -/
theorem maxDiagOffDiag_eq_max_maxOffDiag {n : ℕ} (hn : 1 < n) (diag : ℝ)
    (offDiag : Fin n → Fin n → ℝ) :
    maxDiagOffDiag diag offDiag = max diag (maxOffDiag offDiag) := by
  refine le_antisymm ?_ (max_le (le_maxDiagOffDiag_left diag offDiag) ?_)
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_left _ _
    · rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (le_maxOffDiag offDiag (Finset.mem_offDiag.mp hp).2.2).trans (le_max_right _ _)
  · obtain ⟨j, k, hjk, heq⟩ := exists_ne_maxOffDiag_eq hn offDiag
    rw [← heq]
    exact le_maxDiagOffDiag_right diag offDiag hjk

end MaxDiagOffDiag

section NonarchimedeanHelpers

private lemma norm_sum_le_finset_max {K ι : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_add_offDiag_sq_le {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (a : K) (f : Fin n → Fin n → K) :
    ‖a + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 ^ 2‖ ≤
      maxDiagOffDiag ‖a‖ (fun j k ↦ ‖f j k‖ ^ 2) := by
  refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans
    (max_le (le_maxDiagOffDiag_left _ _) ?_)
  refine norm_sum_le_finset_max _ _ (le_trans (norm_nonneg a) (le_maxDiagOffDiag_left _ _))
    fun p hp ↦ ?_
  have hle : ‖f p.1 p.2‖ ^ 2 ≤ maxDiagOffDiag ‖a‖ (fun j k ↦ ‖f j k‖ ^ 2) :=
    le_maxDiagOffDiag_right ‖a‖ (fun j k ↦ ‖f j k‖ ^ 2) (Finset.mem_offDiag.mp hp).2.2
  simpa [norm_pow] using hle

private lemma trace_smulRight_comp_smulRight {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (f g : V →ₗ[K] K) (u v : V) :
    LinearMap.trace K V ((f.smulRight u).comp (g.smulRight v)) = f v * g u := by
  have hcomp : (f.smulRight u).comp (g.smulRight v) = ((f v • g).smulRight u) := by
    ext x
    simp [LinearMap.smulRight_apply, mul_comm]
  rw [hcomp, LinearMap.trace_smulRight, LinearMap.smul_apply, smul_eq_mul]

private lemma sum_smulRight_trace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n : ℕ} {f : Fin n → V →ₗ[K] K} {v : Fin n → V} {b : K}
    (h : ∑ j : Fin n, (f j).smulRight (v j) = b • LinearMap.id) :
    b * (Module.finrank K V : K) = ∑ j : Fin n, f j (v j) := by
  have ht := congrArg (LinearMap.trace K V) h
  rw [map_sum, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  rw [← ht]
  exact Finset.sum_congr rfl fun j _ ↦ LinearMap.trace_smulRight (f j) (v j)

private lemma sum_smulRight_sq_trace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n : ℕ} {f : Fin n → V →ₗ[K] K} {v : Fin n → V} {b : K}
    (h : ∑ j : Fin n, (f j).smulRight (v j) = b • LinearMap.id) :
    b ^ 2 * (Module.finrank K V : K) = ∑ j : Fin n, ∑ k : Fin n, f j (v k) * f k (v j) := by
  let S : Module.End K V := ∑ j : Fin n, (f j).smulRight (v j)
  have hS2 : S.comp S = b ^ 2 • LinearMap.id := by
    rw [show S = b • LinearMap.id from h]
    ext x
    simp [smul_smul, sq]
  have ht := congrArg (LinearMap.trace K V) hS2
  rw [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  rw [← ht]
  have hcomp_sum : S.comp S =
      ∑ j : Fin n, ∑ k : Fin n, ((f j).smulRight (v j)).comp ((f k).smulRight (v k)) := by
    change S * S = _
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [hcomp_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ trace_smulRight_comp_smulRight (f j) (f k) (v j) (v k)

private lemma ultrametric_trace_welch_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n D : ℕ} (hD : (D : K) ≠ 0) {c : Fin n → Fin n → K}
    (hsym : ∀ j k, c j k = c k j) {b : K}
    (ht1 : b * (D : K) = ∑ j : Fin n, c j j)
    (ht2 : b ^ 2 * (D : K) = ∑ j : Fin n, ∑ k : Fin n, c j k * c k j) :
    (‖(D : K)‖)⁻¹ * ‖∑ j : Fin n, c j j‖ ^ 2 ≤
      maxDiagOffDiag ‖∑ l : Fin n, c l l ^ 2‖ (fun j k ↦ ‖c j k‖ ^ 2) := by
  have hD_pos : 0 < ‖(D : K)‖ := norm_pos_iff.mpr hD
  have hsplit : (∑ j : Fin n, ∑ k : Fin n, c j k * c k j) =
      (∑ l : Fin n, c l l ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, c p.1 p.2 ^ 2 := by
    rw [← Fintype.sum_prod_type',
      show (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) from
          Finset.univ_product_univ.symm,
      ← Finset.diag_union_offDiag (Finset.univ : Finset (Fin n)),
      Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    congr 1
    · rw [Finset.sum_diag]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [sq]
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [hsym p.2 p.1, sq]
  have hnorm_sq : ‖∑ j : Fin n, c j j‖ ^ 2 = ‖(D : K)‖ * ‖b ^ 2 * (D : K)‖ := by
    rw [← ht1, norm_mul, mul_pow, norm_mul, norm_pow]
    ring
  rw [inv_mul_le_iff₀ hD_pos]
  calc
    ‖∑ j : Fin n, c j j‖ ^ 2
      = ‖(D : K)‖ * ‖∑ j : Fin n, ∑ k : Fin n, c j k * c k j‖ := by rw [hnorm_sq, ht2]
    _ = ‖(D : K)‖ * ‖(∑ l : Fin n, c l l ^ 2) +
          ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, c p.1 p.2 ^ 2‖ := by rw [hsplit]
    _ ≤ ‖(D : K)‖ * maxDiagOffDiag ‖∑ l : Fin n, c l l ^ 2‖ (fun j k ↦ ‖c j k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_add_offDiag_sq_le _ _) hD_pos.le

end NonarchimedeanHelpers

section FirstOrderPadicWelch

/-- **Non-Archimedean first-order Welch bound** (general trace/frame version over any
characteristic-zero ultrametric normed field `K` and `0 < d`). -/
theorem nonarchimedean_welch_first_bound {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] {n d : ℕ} (hd : 0 < d) (τ : Fin n → Fin d → K) {b : K}
    (hframe : ∀ x : Fin d → K, (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) :
    (‖(d : K)‖)⁻¹ * ‖∑ j : Fin n, padicInner (τ j) (τ j)‖ ^ 2 ≤
      maxDiagOffDiag ‖∑ l : Fin n, padicInner (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) := by
  have hS : (∑ j : Fin n, (padicInnerLinear (τ j)).smulRight (τ j)) =
      b • (LinearMap.id : Module.End K (Fin d → K)) := by
    refine LinearMap.ext fun x ↦ ?_
    simpa [LinearMap.sum_apply, LinearMap.smulRight_apply] using hframe x
  have ht1 := sum_smulRight_trace hS
  have ht2 := sum_smulRight_sq_trace hS
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, smul_eq_mul, mul_one] at ht1 ht2
  simp only [padicInnerLinear_apply] at ht1 ht2
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    mul_comm (padicInner (τ k) (τ j)) (padicInner (τ j) (τ k))] at ht2
  exact ultrametric_trace_welch_bound (Nat.cast_ne_zero.mpr hd.ne')
    (fun j k ↦ padicInner_comm (τ j) (τ k)) ht1 ht2

/-- **First-order `p`-adic Welch bound** (general diagonal values): for any prime `p`, `0 < d`, and
vectors `τ₁, …, τₙ ∈ ℚ_[p]^d` satisfying `∑ j, ⟨x, τ_j⟩ τ_j = b • x`,
`max_{j ≠ k} { ‖∑ l, ⟨τ_l, τ_l⟩^2‖, ‖⟨τ_j, τ_k⟩‖^2 } ≥ ‖∑ j, ⟨τ_j, τ_j⟩‖^2 / ‖d‖`. -/
theorem padic_welch_first_bound {p : ℕ} [Fact p.Prime] {n d : ℕ} (hd : 0 < d)
    (τ : Fin n → Fin d → ℚ_[p]) {b : ℚ_[p]}
    (hframe : ∀ x : Fin d → ℚ_[p], (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) :
    (‖(d : ℚ_[p])‖)⁻¹ * ‖∑ j : Fin n, padicInner (τ j) (τ j)‖ ^ 2 ≤
      maxDiagOffDiag ‖∑ l : Fin n, padicInner (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) :=
  nonarchimedean_welch_first_bound hd τ hframe

/-- **First-order `p`-adic Welch bound** (`⟨τ_j, τ_j⟩ = 1` specialization):
`max_{j ≠ k} { ‖n‖, ‖⟨τ_j, τ_k⟩‖^2 } ≥ ‖n‖^2 / ‖d‖`. -/
theorem padic_welch_first_bound_unit {p : ℕ} [Fact p.Prime] {n d : ℕ} (hd : 0 < d)
    (τ : Fin n → Fin d → ℚ_[p]) (hdiag : ∀ j : Fin n, padicInner (τ j) (τ j) = 1) {b : ℚ_[p]}
    (hframe : ∀ x : Fin d → ℚ_[p], (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) :
    ‖(n : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖ ≤
      maxDiagOffDiag ‖(n : ℚ_[p])‖ (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) := by
  have h := padic_welch_first_bound hd τ hframe
  simp only [hdiag, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rwa [div_eq_mul_inv, mul_comm]

end FirstOrderPadicWelch

section SymmetricTensorDimension

/-- **Dimension of the symmetric `m`-power of a `d`-dimensional vector space**:
`Module.finrank K (Sym[K]^m V) = Nat.choose (d + m - 1) m` for any field `K : Type` and
`m : ℕ`. -/
theorem finrank_symmetricPower_eq_choose {K : Type} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {d : ℕ} (hdim : Module.finrank K V = d) (m : ℕ) :
    Module.finrank K (Sym[K]^m V) = Nat.choose (d + m - 1) m := by
  rw [Module.finrank_eq_nat_card_basis ((Module.finBasisOfFinrankEq K V hdim).symmetricPower m),
    Sym.natCard_sym_eq_choose, Nat.card_fin]

private noncomputable def symmetricTensorsEquivSymFun {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {d : ℕ} (hdim : Module.finrank K V = d) (m : ℕ) :
    TensorPower.symmetricTensors K V m ≃ₗ[K] (Sym (Fin d) m → K) :=
  let b := Module.finBasisOfFinrankEq K V hdim
  let B := Basis.piTensorProduct fun _ : Fin m ↦ b
  let orderOfSym : Sym (Fin d) m → (Fin m → Fin d) := Function.surjInv Sym.ofFn_surjective
  { toFun := fun x s ↦ B.equivFun x.1 (orderOfSym s)
    map_add' := fun x y ↦ funext fun s ↦ by
      simp [map_add]
    map_smul' := fun c x ↦ funext fun s ↦ by
      simp [map_smul]
    invFun := fun g ↦
      ⟨B.equivFun.symm (fun w ↦ g (Sym.ofFn w)), by
        rw [TensorPower.mem_symmetricTensors_iff_repr b]
        intro σ w
        change B.equivFun (B.equivFun.symm (fun u ↦ g (Sym.ofFn u))) (w ∘ σ) =
          B.equivFun (B.equivFun.symm (fun u ↦ g (Sym.ofFn u))) w
        rw [B.equivFun.apply_symm_apply]
        exact congrArg g (Sym.ofFn_comp_perm σ w)⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      apply B.equivFun.injective
      rw [B.equivFun.apply_symm_apply]
      funext w
      have hsym := (TensorPower.mem_symmetricTensors_iff_repr b).mp x.2
      have hord : Sym.ofFn (orderOfSym (Sym.ofFn w)) = Sym.ofFn w :=
        Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn w)
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hord
      change B.repr x.1 (orderOfSym (Sym.ofFn w)) = B.repr x.1 w
      calc
        B.repr x.1 (orderOfSym (Sym.ofFn w))
          = B.repr x.1 (orderOfSym (Sym.ofFn w) ∘ σ) := (hsym σ (orderOfSym (Sym.ofFn w))).symm
        _ = B.repr x.1 w := congrArg (B.repr x.1) hσ
    right_inv := fun g ↦ by
      funext s
      change B.equivFun (B.equivFun.symm (fun w ↦ g (Sym.ofFn w))) (orderOfSym s) = g s
      rw [B.equivFun.apply_symm_apply, Function.surjInv_eq Sym.ofFn_surjective s] }

/-- **Dimension of the space of invariant symmetric `m`-tensors**:
`Module.finrank K (TensorPower.symmetricTensors K V m) = Nat.choose (d + m - 1) m` for any field
`K` and `d`-dimensional `K`-vector space `V`. -/
theorem finrank_symmetricTensors_eq_choose {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {d : ℕ} (hdim : Module.finrank K V = d) (m : ℕ) :
    Module.finrank K (TensorPower.symmetricTensors K V m) = Nat.choose (d + m - 1) m := by
  rw [(symmetricTensorsEquivSymFun hdim m).finrank_eq, Module.finrank_pi, Fintype.card_eq_nat_card,
    Sym.natCard_sym_eq_choose, Nat.card_fin]

end SymmetricTensorDimension

section HigherOrderPadicWelch

/-- The `m`-fold symmetric tensor power `τ^{⊗ m}` viewed inside
`TensorPower.symmetricTensors K (Fin d → K) m`. -/
noncomputable def pureSymTensor (K : Type*) [CommSemiring K] {d : ℕ} (m : ℕ) (τ : Fin d → K) :
    TensorPower.symmetricTensors K (Fin d → K) m :=
  ⟨PiTensorProduct.tprod K fun _ : Fin m ↦ τ, TensorPower.tprod_const_mem_symmetricTensors τ⟩

@[simp, grind =]
theorem coe_pureSymTensor (K : Type*) [CommSemiring K] {d : ℕ} (m : ℕ) (τ : Fin d → K) :
    (pureSymTensor K m τ : ⨂[K]^m (Fin d → K)) = PiTensorProduct.tprod K fun _ : Fin m ↦ τ := rfl

/-- Canonical linear identification `(Fin d → K) →ₗ[K] Module.Dual K (Fin d → K)` via
`padicInnerLinear`. -/
noncomputable def padicDualMap (K : Type*) [CommRing K] (d : ℕ) :
    (Fin d → K) →ₗ[K] Module.Dual K (Fin d → K) where
  toFun := padicInnerLinear
  map_add' y₁ y₂ := LinearMap.ext fun x ↦ by
    simp only [padicInnerLinear_apply, padicInner_def, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c y := LinearMap.ext fun x ↦ by
    simp only [padicInnerLinear_apply, padicInner_def, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum, RingHom.id_apply, LinearMap.smul_apply]

@[simp, grind =]
theorem padicDualMap_apply (K : Type*) [CommRing K] (d : ℕ) (y x : Fin d → K) :
    padicDualMap K d y x = padicInner x y := rfl

/-- Canonical symmetric bilinear pairing on `⨂[K]^m (Fin d → K)`. -/
noncomputable def tensorDotPairing (K : Type*) [CommRing K] (d m : ℕ) :
    (⨂[K]^m (Fin d → K)) →ₗ[K] (⨂[K]^m (Fin d → K)) →ₗ[K] K :=
  (TensorPower.pairingDual K (Fin d → K) m).comp
    (PiTensorProduct.map (fun _ ↦ padicDualMap K d))

/-- Definitional unfolding of `tensorDotPairing`. -/
theorem tensorDotPairing_def (K : Type*) [CommRing K] (d m : ℕ) :
    tensorDotPairing K d m =
      (TensorPower.pairingDual K (Fin d → K) m).comp
        (PiTensorProduct.map (fun _ ↦ padicDualMap K d)) := rfl

/-- Evaluation of `tensorDotPairing` on pure tensors `PiTensorProduct.tprod`. -/
@[simp, grind =]
theorem tensorDotPairing_tprod (K : Type*) [CommRing K] (d m : ℕ)
    (u v : Fin m → Fin d → K) :
    tensorDotPairing K d m (PiTensorProduct.tprod K u) (PiTensorProduct.tprod K v) =
      ∏ i : Fin m, padicInner (v i) (u i) := by
  simp only [tensorDotPairing_def, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    TensorPower.pairingDual_tprod_tprod, padicDualMap_apply]

/-- Canonical symmetric bilinear pairing on `TensorPower.symmetricTensors K (Fin d → K) m`
satisfying `symTensorInner K (pureSymTensor K m u) (pureSymTensor K m v) = padicInner u v ^ m`. -/
noncomputable def symTensorInner (K : Type*) [CommRing K] {d m : ℕ}
    (x y : TensorPower.symmetricTensors K (Fin d → K) m) : K :=
  tensorDotPairing K d m x.1 y.1

theorem symTensorInner_def (K : Type*) [CommRing K] {d m : ℕ}
    (x y : TensorPower.symmetricTensors K (Fin d → K) m) :
    symTensorInner K x y = tensorDotPairing K d m x.1 y.1 := rfl

/-- First-argument `K`-linear functional `x ↦ symTensorInner K x y` on symmetric `m`-tensors. -/
noncomputable def symTensorInnerLinear (K : Type*) [CommRing K] {d m : ℕ}
    (y : TensorPower.symmetricTensors K (Fin d → K) m) :
    TensorPower.symmetricTensors K (Fin d → K) m →ₗ[K] K :=
  ((tensorDotPairing K d m).flip y.1).comp
    (TensorPower.symmetricTensors K (Fin d → K) m).subtype

@[simp, grind =]
theorem symTensorInnerLinear_apply (K : Type*) [CommRing K] {d m : ℕ}
    (y x : TensorPower.symmetricTensors K (Fin d → K) m) :
    symTensorInnerLinear K y x = symTensorInner K x y := rfl

/-- On pure symmetric tensors, `symTensorInner K (pureSymTensor u) (pureSymTensor v)` evaluates to
`padicInner u v ^ m`. -/
@[simp, grind =]
theorem symTensorInner_pureSymTensor (K : Type*) [CommRing K] {d m : ℕ}
    (u v : Fin d → K) :
    symTensorInner K (pureSymTensor K m u) (pureSymTensor K m v) = padicInner u v ^ m := by
  rw [symTensorInner_def, coe_pureSymTensor, coe_pureSymTensor, tensorDotPairing_tprod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, padicInner_comm v u]

private lemma symTensorInner_comm {K : Type*} [CommRing K] {d m : ℕ}
    (x y : TensorPower.symmetricTensors K (Fin d → K) m) :
    symTensorInner K x y = symTensorInner K y x := by
  have hsym : tensorDotPairing K d m = (tensorDotPairing K d m).flip := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦
      PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.flip_apply]
    rw [tensorDotPairing_tprod, tensorDotPairing_tprod]
    exact Finset.prod_congr rfl fun i _ ↦ padicInner_comm (v i) (u i)
  rw [symTensorInner_def, symTensorInner_def]
  exact LinearMap.congr_fun₂ hsym x.1 y.1

/-- **Non-Archimedean higher-order Welch bound** (general trace/frame version over any
characteristic-zero ultrametric normed field `K` and `0 < d`). -/
theorem nonarchimedean_welch_higher_bound {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] {n d m : ℕ} (hd : 0 < d) (τ : Fin n → Fin d → K) {b : K}
    (hframe : ∀ x : TensorPower.symmetricTensors K (Fin d → K) m,
      (∑ j : Fin n, symTensorInner K x (pureSymTensor K m (τ j)) • pureSymTensor K m (τ j)) =
        b • x) :
    (‖(Nat.choose (d + m - 1) m : K)‖)⁻¹ *
        ‖∑ j : Fin n, padicInner (τ j) (τ j) ^ m‖ ^ 2 ≤
      maxDiagOffDiag ‖∑ l : Fin n, padicInner (τ l) (τ l) ^ (2 * m)‖
        (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ (2 * m)) := by
  have hS : (∑ j : Fin n, (symTensorInnerLinear K (pureSymTensor K m (τ j))).smulRight
      (pureSymTensor K m (τ j))) =
      b • (LinearMap.id : Module.End K (TensorPower.symmetricTensors K (Fin d → K) m)) := by
    ext x
    simpa [LinearMap.sum_apply, LinearMap.smulRight_apply] using congrArg Subtype.val (hframe x)
  have hdim_V : Module.finrank K (Fin d → K) = d := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]
  have hfin_tens : Module.Finite K (⨂[K]^m (Fin d → K)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin m ↦ Pi.basisFun K (Fin d))
  have hfin : Module.Finite K (TensorPower.symmetricTensors K (Fin d → K) m) := inferInstance
  have hdim_S : Module.finrank K (TensorPower.symmetricTensors K (Fin d → K) m) =
      Nat.choose (d + m - 1) m := finrank_symmetricTensors_eq_choose hdim_V m
  have ht1 := sum_smulRight_trace hS
  have ht2 := sum_smulRight_sq_trace hS
  rw [hdim_S] at ht1 ht2
  have hch_ne : (Nat.choose (d + m - 1) m : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hbound := ultrametric_trace_welch_bound hch_ne
    (fun j k ↦ by simp only [symTensorInnerLinear_apply]; exact symTensorInner_comm _ _)
    ht1 ht2
  simp only [symTensorInnerLinear_apply, symTensorInner_pureSymTensor, ← pow_mul,
    mul_comm m 2, norm_pow] at hbound
  refine hbound.trans_eq (congrArg (maxDiagOffDiag _) (funext fun j ↦ funext fun k ↦ ?_))
  rw [padicInner_comm (τ k) (τ j)]

/-- **Higher-order `p`-adic Welch bound** (general diagonal values): for any prime `p`, `0 < d`,
`m : ℕ`, and `τ₁, …, τₙ ∈ ℚ_[p]^d` satisfying `∑ j, ⟨x, τ_j^{⊗ m}⟩ τ_j^{⊗ m} = b • x` on
`Sym^m(ℚ_[p]^d)`,
`max_{j ≠ k} { ‖∑ l, ⟨τ_l, τ_l⟩^{2m}‖, ‖⟨τ_j, τ_k⟩‖^{2m} } ≥ ‖∑ j, ⟨τ_j, τ_j⟩^m‖^2 / ‖C(d+m-1,m)‖`.
-/
theorem padic_welch_higher_bound {p : ℕ} [Fact p.Prime] {n d m : ℕ} (hd : 0 < d)
    (τ : Fin n → Fin d → ℚ_[p]) {b : ℚ_[p]}
    (hframe : ∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin d → ℚ_[p]) m,
      (∑ j : Fin n, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] m (τ j)) •
        pureSymTensor ℚ_[p] m (τ j)) = b • x) :
    (‖(Nat.choose (d + m - 1) m : ℚ_[p])‖)⁻¹ *
        ‖∑ j : Fin n, padicInner (τ j) (τ j) ^ m‖ ^ 2 ≤
      maxDiagOffDiag ‖∑ l : Fin n, padicInner (τ l) (τ l) ^ (2 * m)‖
        (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ (2 * m)) :=
  nonarchimedean_welch_higher_bound hd τ hframe

/-- **Higher-order `p`-adic Welch bound** (`⟨τ_j, τ_j⟩ = 1` specialization):
`max_{j ≠ k} { ‖n‖, ‖⟨τ_j, τ_k⟩‖^{2m} } ≥ ‖n‖^2 / ‖C(d+m-1, m)‖`. -/
theorem padic_welch_higher_bound_unit {p : ℕ} [Fact p.Prime] {n d m : ℕ} (hd : 0 < d)
    (τ : Fin n → Fin d → ℚ_[p]) (hdiag : ∀ j : Fin n, padicInner (τ j) (τ j) = 1) {b : ℚ_[p]}
    (hframe : ∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin d → ℚ_[p]) m,
      (∑ j : Fin n, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] m (τ j)) •
        pureSymTensor ℚ_[p] m (τ j)) = b • x) :
    ‖(n : ℚ_[p])‖ ^ 2 / ‖(Nat.choose (d + m - 1) m : ℚ_[p])‖ ≤
      maxDiagOffDiag ‖(n : ℚ_[p])‖ (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ (2 * m)) := by
  have h := padic_welch_higher_bound hd τ hframe
  simp only [hdiag, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rwa [div_eq_mul_inv, mul_comm]

end HigherOrderPadicWelch

section HigherOrderFrameCharacterization

private lemma symTensorInner_smul_right {K : Type*} [CommRing K] {d m : ℕ} (c : K)
    (x y : TensorPower.symmetricTensors K (Fin d → K) m) :
    symTensorInner K x (c • y) = c * symTensorInner K x y := by
  rw [symTensorInner_def, SetLike.val_smul, map_smul, smul_eq_mul, symTensorInner_def]

private noncomputable def tensorCoordFun (K : Type*) [CommRing K] {d m : ℕ}
    (f : Fin m → Fin d) : (⨂[K]^m (Fin d → K)) →ₗ[K] K :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun k ↦ LinearMap.proj (f k))

private lemma tensorCoordFun_tprod (K : Type*) [CommRing K] {d m : ℕ}
    (f : Fin m → Fin d) (v : Fin m → Fin d → K) :
    tensorCoordFun K f (PiTensorProduct.tprod K v) = ∏ k : Fin m, v k (f k) := by
  simp [tensorCoordFun]

private lemma padicInner_single_one {K : Type*} [CommRing K] {d : ℕ} (i : Fin d)
    (u : Fin d → K) :
    padicInner (Pi.single i (1 : K)) u = u i := by
  classical
  rw [padicInner_def]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp

/-- Structural characterization of the higher-order bilinear symmetric-tensor frame hypothesis:
over any commutative ring `K`, if `2 ≤ d` and `2 ≤ m`, any family `τ : Fin n → Fin d → K`
satisfying `∑ j, symTensorInner K x (τ_j^{⊗ m}) • τ_j^{⊗ m} = b • x` for all
`x ∈ symmetricTensors K (Fin d → K) m` forces `b = 0`. -/
theorem eq_zero_of_symTensor_frame_eq_smul {K : Type*} [CommRing K] {n d m : ℕ}
    (hd : 2 ≤ d) (hm : 2 ≤ m) (τ : Fin n → Fin d → K) {b : K}
    (hframe : ∀ x : TensorPower.symmetricTensors K (Fin d → K) m,
      (∑ j : Fin n, symTensorInner K x (pureSymTensor K m (τ j)) • pureSymTensor K m (τ j)) =
        b • x) :
    b = 0 := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let m₀ : Fin m := ⟨0, by omega⟩
  let m₁ : Fin m := ⟨1, by omega⟩
  have hm₀₁ : m₀ ≠ m₁ := by simp [m₀, m₁, Fin.ext_iff]
  let e₀ : Fin d → K := Pi.single i₀ 1
  let e₁ : Fin d → K := Pi.single i₁ 1
  have he₀_i₁ : e₀ i₁ = 0 := by simp [e₀, hi₀₁.symm]
  have he₀_i₀ : e₀ i₀ = 1 := Pi.single_eq_same i₀ 1
  have he₁_i₁ : e₁ i₁ = 1 := Pi.single_eq_same i₁ 1
  let f₁ : Fin m → Fin d := fun k ↦ if k = m₀ ∨ k = m₁ then i₁ else i₀
  let x₁ : TensorPower.symmetricTensors K (Fin d → K) m := pureSymTensor K m e₀
  have hx₁_inner : ∀ j : Fin n,
      symTensorInner K x₁ (pureSymTensor K m (τ j)) = (τ j i₀) ^ m := fun j ↦ by
    rw [symTensorInner_pureSymTensor, padicInner_single_one]
  have hx₁_coord : tensorCoordFun K f₁ x₁.1 = 0 := by
    rw [coe_pureSymTensor, tensorCoordFun_tprod]
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    simp [f₁, he₀_i₁]
  have h1_sum : ∑ j : Fin n, (τ j i₀) ^ m * ∏ k : Fin m, τ j (f₁ k) = 0 := by
    have hval := congrArg (fun z : TensorPower.symmetricTensors K (Fin d → K) m ↦
      tensorCoordFun K f₁ z.1) (hframe x₁)
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, smul_eq_mul,
      coe_pureSymTensor, tensorCoordFun_tprod, hx₁_inner, hx₁_coord, mul_zero] at hval
    exact hval
  let x₂Val : ⨂[K]^m (Fin d → K) :=
    ∑ r : Fin m, PiTensorProduct.tprod K fun k : Fin m ↦ if k = r then e₁ else e₀
  have hx₂_mem : x₂Val ∈ TensorPower.symmetricTensors K (Fin d → K) m := by
    rw [TensorPower.mem_symmetricTensors]
    intro σ
    rw [map_sum]
    simp_rw [PiTensorProduct.reindex_tprod]
    refine Fintype.sum_bijective σ (Equiv.bijective σ) _ _ fun r ↦ ?_
    exact congrArg (PiTensorProduct.tprod K)
      (funext fun k ↦ by simp only [Equiv.symm_apply_eq])
  let x₂ : TensorPower.symmetricTensors K (Fin d → K) m := ⟨x₂Val, hx₂_mem⟩
  let T : Fin n → K := fun j ↦ ∏ k : Fin m, (if k = m₀ then τ j i₁ else τ j i₀)
  have hx₂_inner : ∀ j : Fin n,
      symTensorInner K x₂ (pureSymTensor K m (τ j)) = (m : K) * T j := fun j ↦ by
    rw [symTensorInner_def, coe_pureSymTensor]
    dsimp [x₂, x₂Val]
    rw [map_sum]
    simp_rw [LinearMap.sum_apply, tensorDotPairing_tprod]
    have hterm : ∀ r : Fin m,
        (∏ k : Fin m, padicInner (τ j) (if k = r then e₁ else e₀)) = T j := fun r ↦ by
      refine Fintype.prod_bijective (Equiv.swap m₀ r) (Equiv.bijective _) _ _ fun k ↦ ?_
      have hpad : ∀ i : Fin d, padicInner (τ j) (Pi.single i (1 : K)) = τ j i := fun i ↦
        (padicInner_comm (τ j) _).trans (padicInner_single_one i (τ j))
      by_cases hkr : Equiv.swap m₀ r k = m₀
      · have hk : k = r := (Equiv.swap_apply_eq_iff.mp hkr).trans (Equiv.swap_apply_left _ _)
        subst hk
        simp only [Equiv.swap_apply_right, ↓reduceIte]
        exact hpad i₁
      · have hkne : k ≠ r := fun h ↦ by
          subst h; exact hkr (Equiv.swap_apply_right m₀ k)
        simp only [hkr, hkne, ↓reduceIte]
        exact hpad i₀
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let f₂ : Fin m → Fin d := fun k ↦ if k = m₀ then i₁ else i₀
  have hx₂_coord : tensorCoordFun K f₂ x₂.1 = 1 := by
    dsimp [x₂, x₂Val]
    rw [map_sum]
    rw [Finset.sum_eq_single m₀ ?_ (fun hm₀ ↦ False.elim (hm₀ (Finset.mem_univ m₀)))]
    · rw [tensorCoordFun_tprod]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      by_cases hk : k = m₀ <;> simp [f₂, hk, he₁_i₁, he₀_i₀]
    · intro r _ hrm₀
      rw [tensorCoordFun_tprod]
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
      simp [f₂, hrm₀.symm, he₀_i₁]
  have h2_sum : (m : K) * ∑ j : Fin n, T j * T j = b := by
    have hval := congrArg (fun z : TensorPower.symmetricTensors K (Fin d → K) m ↦
      tensorCoordFun K f₂ z.1) (hframe x₂)
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, smul_eq_mul,
      coe_pureSymTensor, tensorCoordFun_tprod, hx₂_inner, hx₂_coord, mul_one] at hval
    have hT_eq : ∀ j : Fin n, ∏ k : Fin m, τ j (f₂ k) = T j := fun j ↦
      Finset.prod_congr rfl fun k _ ↦ by by_cases hk : k = m₀ <;> simp [f₂, hk]
    simp_rw [hT_eq] at hval
    rw [← hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_eq : ∀ j : Fin n, (τ j i₀) ^ m * (∏ k : Fin m, τ j (f₁ k)) = T j * T j := fun j ↦ by
    let S₂ : Finset (Fin m) := (Finset.univ.erase m₀).erase m₁
    have hm₁_mem : m₁ ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm₀₁.symm, Finset.mem_univ _⟩
    have hpow : (τ j i₀) ^ m =
        τ j i₀ * τ j i₀ * ∏ _k ∈ S₂, τ j i₀ := by
      have hprod_const : (τ j i₀) ^ m = ∏ _k : Fin m, τ j i₀ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_const, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
        ← Finset.mul_prod_erase (Finset.univ.erase m₀) _ hm₁_mem]
      ring
    have hf₁_prod : (∏ k : Fin m, τ j (f₁ k)) =
        τ j i₁ * τ j i₁ * ∏ _k ∈ S₂, τ j i₀ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
        ← Finset.mul_prod_erase (Finset.univ.erase m₀) _ hm₁_mem]
      have hf₁0 : τ j (f₁ m₀) = τ j i₁ := by simp [f₁]
      have hf₁1 : τ j (f₁ m₁) = τ j i₁ := by simp [f₁]
      have hf₁_rest : ∏ k ∈ S₂, τ j (f₁ k) = ∏ _k ∈ S₂, τ j i₀ := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkm1 : k ≠ m₁ := (Finset.mem_erase.mp hk).1
        have hkm0 : k ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [f₁, hkm0, hkm1]
      rw [hf₁0, hf₁1, hf₁_rest]
      ring
    have hT_prod : T j = τ j i₁ * τ j i₀ * ∏ _k ∈ S₂, τ j i₀ := by
      dsimp [T]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
        ← Finset.mul_prod_erase (Finset.univ.erase m₀) _ hm₁_mem]
      simp only [↓reduceIte, hm₀₁.symm]
      have hrest : ∏ k ∈ S₂, (if k = m₀ then τ j i₁ else τ j i₀) = ∏ _k ∈ S₂, τ j i₀ := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkm0 : k ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hkm0]
      rw [hrest]
      ring
    rw [hpow, hf₁_prod, hT_prod]
    ring
  simp_rw [hprod_eq] at h1_sum
  rw [← h2_sum, h1_sum, mul_zero]

/-- Under `⟨τ_j, τ_j⟩ = 1` for all `j`, the higher-order bilinear symmetric-tensor frame
condition over any characteristic-zero field `K` forces `n = 0` whenever `2 ≤ d` and `2 ≤ m`. -/
theorem card_eq_zero_of_symTensor_frame_eq_smul_unit {K : Type*} [Field K] [CharZero K]
    {n d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (τ : Fin n → Fin d → K)
    (hdiag : ∀ j : Fin n, padicInner (τ j) (τ j) = 1) {b : K}
    (hframe : ∀ x : TensorPower.symmetricTensors K (Fin d → K) m,
      (∑ j : Fin n, symTensorInner K x (pureSymTensor K m (τ j)) • pureSymTensor K m (τ j)) =
        b • x) :
    n = 0 := by
  have hb : b = 0 := eq_zero_of_symTensor_frame_eq_smul hd hm τ hframe
  have hS : (∑ j : Fin n, (symTensorInnerLinear K (pureSymTensor K m (τ j))).smulRight
      (pureSymTensor K m (τ j))) =
      b • (LinearMap.id : Module.End K (TensorPower.symmetricTensors K (Fin d → K) m)) := by
    ext x
    simpa [LinearMap.sum_apply, LinearMap.smulRight_apply] using congrArg Subtype.val (hframe x)
  have hfin_tens : Module.Finite K (⨂[K]^m (Fin d → K)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin m ↦ Pi.basisFun K (Fin d))
  have hfin : Module.Finite K (TensorPower.symmetricTensors K (Fin d → K) m) := inferInstance
  have ht := sum_smulRight_trace hS
  simp only [hb, zero_mul, symTensorInnerLinear_apply, symTensorInner_pureSymTensor, hdiag,
    one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  simpa using ht.symm

/-- Non-vacuity witness for `padic_welch_higher_bound_unit` in dimension `d = 1` for arbitrary
prime `p`, order `m`, and positive size `n > 0`: the constant family `τ j = ![1]` satisfies
`⟨τ_j, τ_j⟩ = 1` and `S_τ = n • id` with nonzero frame scalar `(n : ℚ_[p]) ≠ 0` on
`TensorPower.symmetricTensors ℚ_[p] (Fin 1 → ℚ_[p]) m`. -/
theorem symTensor_frame_witness_dim_one (p n m : ℕ) [Fact p.Prime] (hn : 0 < n) :
    let τ : Fin n → Fin 1 → ℚ_[p] := fun _ _ ↦ 1
    (n : ℚ_[p]) ≠ 0 ∧
      (∀ j : Fin n, padicInner (τ j) (τ j) = 1) ∧
      ∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin 1 → ℚ_[p]) m,
        (∑ j : Fin n, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] m (τ j)) •
          pureSymTensor ℚ_[p] m (τ j)) = (n : ℚ_[p]) • x := by
  dsimp only
  let u : Fin 1 → ℚ_[p] := fun _ ↦ 1
  refine ⟨Nat.cast_ne_zero.mpr hn.ne', fun _ ↦ by rw [padicInner_def]; simp, fun x ↦ ?_⟩
  have h1_span : ∀ y : ⨂[ℚ_[p]]^m (Fin 1 → ℚ_[p]),
      y = (tensorDotPairing ℚ_[p] 1 m y (pureSymTensor ℚ_[p] m u).1) •
        (pureSymTensor ℚ_[p] m u).1 := by
    intro y
    refine PiTensorProduct.induction_on y ?_ ?_
    · intro r v
      have hv_eq : v = fun i ↦ v i 0 • u := funext fun i ↦ funext fun a ↦ by
        fin_cases a; simp [u]
      have htp : PiTensorProduct.tprod ℚ_[p] v =
          (∏ i : Fin m, v i 0) • (pureSymTensor ℚ_[p] m u).1 := by
        conv_lhs => rw [hv_eq]
        rw [(PiTensorProduct.tprod ℚ_[p]).map_smul_univ (fun i ↦ v i 0) (fun _ ↦ u)]
        rfl
      have hdot : (∏ _i : Fin m, padicInner u u) = 1 := by
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        rw [padicInner_def]; simp [u]
      rw [htp, map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, coe_pureSymTensor, tensorDotPairing_tprod, hdot, mul_one, smul_smul]
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply, add_smul]
      conv_lhs => rw [ha, hb]
  have hx_eq : x = symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] m u) •
      pureSymTensor ℚ_[p] m u := by
    apply Subtype.ext
    simpa [symTensorInner_def] using h1_span x.1
  change (∑ _j : Fin n, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] m u) •
      pureSymTensor ℚ_[p] m u) = (n : ℚ_[p]) • x
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
  conv_rhs => rw [hx_eq]

/-- Non-vacuity witness for `padic_welch_higher_bound_unit` at order `m = 1` in dimension `d = 2`
with `n = 4` vectors for any prime `p`. -/
theorem symTensor_frame_witness_order_one (p : ℕ) [Fact p.Prime] :
    let τ : Fin 4 → Fin 2 → ℚ_[p] := ![ ![1, 0], ![0, 1], ![1, 0], ![0, 1] ]
    (∀ j : Fin 4, padicInner (τ j) (τ j) = 1) ∧
      ∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin 2 → ℚ_[p]) 1,
        (∑ j : Fin 4, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] 1 (τ j)) •
          pureSymTensor ℚ_[p] 1 (τ j)) = (2 : ℚ_[p]) • x := by
  let τ : Fin 4 → Fin 2 → ℚ_[p] := ![ ![1, 0], ![0, 1], ![1, 0], ![0, 1] ]
  change (∀ j : Fin 4, padicInner (τ j) (τ j) = 1) ∧
    ∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin 2 → ℚ_[p]) 1,
      (∑ j : Fin 4, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] 1 (τ j)) •
        pureSymTensor ℚ_[p] 1 (τ j)) = (2 : ℚ_[p]) • x
  refine ⟨fun j ↦ by fin_cases j <;> (rw [padicInner_def, Fin.sum_univ_two]; simp [τ]), fun x ↦ ?_⟩
  apply Subtype.ext
  have h1 : ∀ y : ⨂[ℚ_[p]]^1 (Fin 2 → ℚ_[p]),
      (∑ j : Fin 4, tensorDotPairing ℚ_[p] 2 1 y (pureSymTensor ℚ_[p] 1 (τ j)).1 •
        (pureSymTensor ℚ_[p] 1 (τ j)).1) = (2 : ℚ_[p]) • y := by
    intro y
    refine PiTensorProduct.induction_on y ?_ ?_
    · intro r v
      have hterm : ∀ j : Fin 4,
          tensorDotPairing ℚ_[p] 2 1 (r • PiTensorProduct.tprod ℚ_[p] v)
              (pureSymTensor ℚ_[p] 1 (τ j)).1 • (pureSymTensor ℚ_[p] 1 (τ j)).1 =
            r • PiTensorProduct.tprod ℚ_[p] fun _ : Fin 1 ↦ padicInner (v 0) (τ j) • τ j :=
        fun j ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, coe_pureSymTensor,
            tensorDotPairing_tprod, Fin.prod_univ_one, padicInner_comm (τ j) (v 0), ← smul_smul]
          congr 1
          rw [(PiTensorProduct.tprod ℚ_[p]).map_smul_univ (fun _ : Fin 1 ↦ padicInner (v 0) (τ j))
            (fun _ : Fin 1 ↦ τ j), Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
          rfl
      simp_rw [hterm]
      rw [← Finset.smul_sum, smul_comm (2 : ℚ_[p]) r]
      congr 1
      have hvec : (∑ j : Fin 4, padicInner (v 0) (τ j) • τ j) = (2 : ℚ_[p]) • v 0 := by
        ext i
        fin_cases i
        · simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            padicInner_def, Fin.sum_univ_two, τ, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.zero_eta, Fin.isValue]
          ring
        · simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            padicInner_def, Fin.sum_univ_two, τ, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.mk_one, Fin.isValue]
          ring
      have hlin : (∑ j : Fin 4, PiTensorProduct.tprod ℚ_[p]
            fun _ : Fin 1 ↦ padicInner (v 0) (τ j) • τ j) =
          PiTensorProduct.tprod ℚ_[p] fun _ : Fin 1 ↦
            ∑ j : Fin 4, padicInner (v 0) (τ j) • τ j := by
        have hupd : ∀ w : Fin 2 → ℚ_[p],
            Function.update (fun _ : Fin 1 ↦ (0 : Fin 2 → ℚ_[p])) 0 w = fun _ ↦ w :=
          fun w ↦ funext fun i ↦ by fin_cases i; rfl
        have hadd : ∀ a b : Fin 2 → ℚ_[p],
            PiTensorProduct.tprod ℚ_[p] (fun _ : Fin 1 ↦ a + b) =
              PiTensorProduct.tprod ℚ_[p] (fun _ : Fin 1 ↦ a) +
                PiTensorProduct.tprod ℚ_[p] (fun _ : Fin 1 ↦ b) := fun a b ↦ by
          simpa [hupd] using
            (PiTensorProduct.tprod ℚ_[p]).map_update_add'
              (fun _ : Fin 1 ↦ (0 : Fin 2 → ℚ_[p])) (0 : Fin 1) a b
        simp only [Fin.sum_univ_four, hadd, add_assoc]
      rw [hlin, hvec]
      have hsm : (PiTensorProduct.tprod ℚ_[p] fun _ : Fin 1 ↦ (2 : ℚ_[p]) • v 0) =
          (2 : ℚ_[p]) • PiTensorProduct.tprod ℚ_[p] fun _ : Fin 1 ↦ v 0 := by
        rw [(PiTensorProduct.tprod ℚ_[p]).map_smul_univ (fun _ : Fin 1 ↦ (2 : ℚ_[p]))
          (fun _ : Fin 1 ↦ v 0), Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
        rfl
      rw [hsm]
      congr 1
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun i ↦ by fin_cases i; rfl)
    · intro a b ha hb
      simp_rw [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      rw [ha, hb, smul_add]
  simpa [symTensorInner_def] using h1 x.1

/-- Non-vacuity witness for `padic_welch_higher_bound` with `2 ≤ d` and `2 ≤ m` (`b = 0`):
for `p = 5`, two nonzero unit-norm vectors `τ 0 = ![1, 0]` and `τ 1 = ![i, 0]` (`i^2 = -1`) in
`ℚ_[5]^2` satisfy the order-`3` frame operator equation with `b = 0`. -/
theorem symTensor_frame_witness_five {p : ℕ} [Fact p.Prime] (hp : p = 5) :
    ∃ τ : Fin 2 → Fin 2 → ℚ_[p],
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      (∀ x : TensorPower.symmetricTensors ℚ_[p] (Fin 2 → ℚ_[p]) 3,
        (∑ j : Fin 2, symTensorInner ℚ_[p] x (pureSymTensor ℚ_[p] 3 (τ j)) •
          pureSymTensor ℚ_[p] 3 (τ j)) = (0 : ℚ_[p]) • x) := by
  subst hp
  have hz : ∃ z : ℤ_[5], z ^ 2 + 1 = 0 := by
    let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
    have hF : Polynomial.aeval (2 : ℤ_[5]) F = 5 := by simp [F]; norm_num
    have hF' : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F) = 4 := by
      simp [F]; norm_num
    have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
      rw [← PadicInt.norm_coe]
      exact_mod_cast Padic.norm_p (p := 5)
    have h4 : (4 / 5 : ℝ) ≤ ‖(4 : ℤ_[5])‖ := by
      have htri : ‖(1 : ℤ_[5])‖ ≤ ‖(5 : ℤ_[5])‖ + ‖(4 : ℤ_[5])‖ := by
        have h1 : (1 : ℤ_[5]) = 5 - 4 := by norm_num
        rw [h1]
        exact norm_sub_le (5 : ℤ_[5]) 4
      rw [norm_one, h5] at htri
      linarith
    have hnorm : ‖Polynomial.aeval (2 : ℤ_[5]) F‖ <
        ‖Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := by
      rw [hF, hF', h5]
      nlinarith
    obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
    exact ⟨z, by simpa [F] using hz⟩
  obtain ⟨z, hz⟩ := hz
  let i : ℚ_[5] := (z : ℚ_[5])
  have hi_sq : i ^ 2 = -1 := by
    have h := congrArg (PadicInt.Coe.ringHom (p := 5)) hz
    simp only [map_add, map_pow, map_one, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let τ : Fin 2 → Fin 2 → ℚ_[5] := ![ ![1, 0], ![i, 0] ]
  have hi_norm : ‖i‖ = 1 := by
    have hsq : ‖i‖ ^ 2 = 1 := by
      rw [← norm_pow, hi_sq, norm_neg, norm_one]
    nlinarith [norm_nonneg i]
  refine ⟨τ, fun j ↦ ?_, fun x ↦ ?_⟩
  · rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun a : Fin 2 ↦ ‖τ j a‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
      · fin_cases j <;> fin_cases a
        · simp [τ]
        · simp [τ]
        · exact_mod_cast hi_norm.le
        · simp [τ]
      · fin_cases j
        · exact (le_of_eq (by simp [τ] : (1 : NNReal) = ‖τ 0 0‖₊)).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 0 a‖₊) (Finset.mem_univ (0 : Fin 2)))
        · have hi_nn : (1 : NNReal) = ‖τ 1 0‖₊ := by
            ext
            simpa [τ] using hi_norm.symm
          exact (le_of_eq hi_nn).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 1 a‖₊) (Finset.mem_univ (0 : Fin 2)))
    rw [hsup, NNReal.coe_one]
  · have htau1 : pureSymTensor ℚ_[5] 3 (τ 1) = (i ^ 3) • pureSymTensor ℚ_[5] 3 (τ 0) := by
      apply Subtype.ext
      have hv : τ 1 = i • τ 0 := by
        ext a; fin_cases a <;> simp [τ]
      rw [coe_pureSymTensor, SetLike.val_smul, coe_pureSymTensor, hv]
      have hsm := (PiTensorProduct.tprod ℚ_[5]).map_smul_univ
        (fun _ : Fin 3 ↦ i) (fun _ : Fin 3 ↦ τ 0)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hsm
    have hi6 : i ^ 3 * i ^ 3 = (-1 : ℚ_[5]) := by
      calc i ^ 3 * i ^ 3 = (i ^ 2) ^ 3 := by ring
        _ = (-1 : ℚ_[5]) ^ 3 := by rw [hi_sq]
        _ = -1 := by norm_num
    rw [Fin.sum_univ_two, htau1, symTensorInner_smul_right, smul_smul]
    rw [show i ^ 3 * symTensorInner ℚ_[5] x (pureSymTensor ℚ_[5] 3 (τ 0)) * i ^ 3 =
        (i ^ 3 * i ^ 3) * symTensorInner ℚ_[5] x (pureSymTensor ℚ_[5] 3 (τ 0)) by ring,
      hi6, neg_one_mul, neg_smul, add_neg_cancel, zero_smul]

end HigherOrderFrameCharacterization

end Papers.arxiv_2209_06763
