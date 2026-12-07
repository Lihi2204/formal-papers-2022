module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Compact Linear Operators on Real Hilbert Spaces and Tensor Products

Hilbert-space characterizations of compact bounded linear operators, operator-product compactness
equivalences, and completed Hilbert tensor-product cross-norm and compactness properties used in
Marcin Wnuk's study of compact embeddings of reproducing kernel Hilbert spaces into `L²`
(`arXiv:2206.07432v1`):

1. **Weak-zero convergence and Hilbert weak sequential compactness**:
   `TendstoWeakZero`, its Riesz inner-product characterization
   `tendstoWeakZero_iff_forall_inner`, uniform norm boundedness
   `isBounded_range_of_tendstoWeakZero`, Bessel weak-zero decay of orthonormal sequences
   `tendstoWeakZero_of_orthonormal`, and general weak sequential compactness of bounded sequences
   in real Hilbert spaces without separability assumptions
   (`exists_subseq_tendsto_inner_of_isBounded`,
   `exists_subseq_tendstoWeakZero_sub_of_isBounded`).
2. **Equivalent characterizations of compact operators between real Hilbert spaces**:
   precompactness of the unit-ball image
   `isCompactOperator_iff_isCompact_closure_image_closedBall`, sequential compactness on bounded
   sequences `isCompactOperator_iff_forall_bounded_exists_subseq`, weak-to-strong null continuity
   `isCompactOperator_iff_forall_tendstoWeakZero`, Hilbert-adjoint compactness
   (imported from `TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint` as
   `isCompactOperator_adjoint_iff`), and their five-way equivalence
   `isCompactOperator_hilbert_tfae`.
3. **Adjoint-product compactness equivalences**:
   `isCompactOperator_adjoint_comp_self_iff` (`S* S`),
   `isCompactOperator_self_comp_adjoint_iff` (`S S*`), and
   `isCompactOperator_self_comp_adjoint_comp_self_iff` (`S S* S`).
4. **Finite-rank projection approximation and completed Hilbert tensor products**:
   `exists_finiteDimensional_starProjection_approx`, multiplicative operator norm
   `norm_completion_tensorProduct_mapL`, and tensor-product compactness
   `isCompactOperator_completion_tensorProduct_mapL`.

## Main declarations

* `TendstoWeakZero`, `tendstoWeakZero_def`, `tendstoWeakZero_iff_forall_inner`,
  `isBounded_range_of_tendstoWeakZero`, `TendstoWeakZero.map`, `tendstoWeakZero_of_orthonormal`
* `exists_subseq_tendsto_inner_of_isBounded`, `exists_subseq_tendstoWeakZero_sub_of_isBounded`
* `isCompactOperator_iff_isCompact_closure_image_closedBall`,
  `isCompactOperator_iff_forall_bounded_exists_subseq`,
  `isCompactOperator_iff_forall_tendstoWeakZero`, `isCompactOperator_hilbert_tfae`
* `isCompactOperator_adjoint_comp_self_iff`, `isCompactOperator_self_comp_adjoint_iff`,
  `isCompactOperator_self_comp_adjoint_comp_self_iff`
* `exists_finiteDimensional_starProjection_approx`, `norm_completion_tensorProduct_mapL`,
  `isCompactOperator_completion_tensorProduct_mapL`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 1.1, Proposition 1.1 (lines 184–192): `TendstoWeakZero`,
    `isCompactOperator_iff_isCompact_closure_image_closedBall`,
    `isCompactOperator_iff_forall_bounded_exists_subseq`,
    `isCompactOperator_iff_forall_tendstoWeakZero`, `isCompactOperator_hilbert_tfae`
    (together with `TauCeti`'s `isCompactOperator_adjoint_iff`).
  - Section 1.1, Theorem 1.2 proof, step `(1) ⇔ (2)` (lines 253–265):
    `isCompactOperator_adjoint_comp_self_iff`, `isCompactOperator_self_comp_adjoint_iff`,
    `isCompactOperator_self_comp_adjoint_comp_self_iff`.
  - Section 2, Theorem 2.1 proof (lines 601–619): `tendstoWeakZero_of_orthonormal`,
    `norm_completion_tensorProduct_mapL`, `isCompactOperator_completion_tensorProduct_mapL`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter Metric Set UniformSpace
open scoped InnerProductSpace Topology TensorProduct

/-! ### 1. Weak-Zero Convergence and Hilbert Weak Sequential Compactness -/

section WeakZero

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Weak convergence to `0` of a sequence `x : ℕ → X` in a real inner product space `X`:
for every continuous linear functional `φ : X →L[ℝ] ℝ`, `φ (x n) → 0` as `n → ∞`. -/
def TendstoWeakZero (x : ℕ → X) : Prop :=
  ∀ φ : X →L[ℝ] ℝ, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoWeakZero`. -/
theorem tendstoWeakZero_def (x : ℕ → X) :
    TendstoWeakZero x ↔
      ∀ φ : X →L[ℝ] ℝ, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0) := by
  rfl

@[simp]
theorem tendstoWeakZero_const_zero : TendstoWeakZero (fun _ : ℕ ↦ (0 : X)) :=
  fun φ ↦ by simp

/-- Continuous linear maps preserve weak convergence to `0`. -/
theorem TendstoWeakZero.map (C : X →L[ℝ] Y) {x : ℕ → X} (hx : TendstoWeakZero x) :
    TendstoWeakZero (fun n ↦ C (x n)) :=
  fun φ ↦ hx (φ ∘L C)

/-- Passing to a subsequence tending to infinity preserves weak convergence to `0`. -/
theorem TendstoWeakZero.comp_tendsto {x : ℕ → X} (hx : TendstoWeakZero x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendstoWeakZero (fun k ↦ x (φ k)) :=
  fun ψ ↦ (hx ψ).comp hφ

private lemma tendsto_zero_of_norm_sq_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (h : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Riesz-representation characterization of weak-zero convergence in a real Hilbert space:
`x` converges weakly to `0` if and only if `⟪x n, z⟫_ℝ → 0` for every `z : X`. -/
theorem tendstoWeakZero_iff_forall_inner [CompleteSpace X] (x : ℕ → X) :
    TendstoWeakZero x ↔ ∀ z : X, Tendsto (fun n ↦ ⟪x n, z⟫_ℝ) atTop (𝓝 0) := by
  rw [tendstoWeakZero_def]
  refine ⟨fun hx z ↦ ?_, fun hx φ ↦ ?_⟩
  · simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hx (InnerProductSpace.toDual ℝ X z)
  · refine (hx ((InnerProductSpace.toDual ℝ X).symm φ)).congr fun n ↦ ?_
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Every weakly null sequence in a real Hilbert space has norm-bounded range, by the
Banach–Steinhaus uniform boundedness principle applied to Riesz dual functionals. -/
theorem isBounded_range_of_tendstoWeakZero [CompleteSpace X] {x : ℕ → X}
    (hx : TendstoWeakZero x) : IsBounded (range x) := by
  have hinner := (tendstoWeakZero_iff_forall_inner x).mp hx
  have hpointwise : ∀ z : X, ∃ C : ℝ, ∀ n : ℕ, ‖InnerProductSpace.toDual ℝ X (x n) z‖ ≤ C := by
    intro z
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hinner z).cauchySeq.isBounded_range
    exact ⟨C, fun n ↦ by
      simpa only [InnerProductSpace.toDual_apply_apply] using hC _ (mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpointwise
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa only [LinearIsometryEquiv.norm_map] using hC n

/-- Every orthonormal sequence in a real Hilbert space converges weakly to `0`. -/
theorem tendstoWeakZero_of_orthonormal [CompleteSpace X] {e : ℕ → X} (he : Orthonormal ℝ e) :
    TendstoWeakZero e := by
  rw [tendstoWeakZero_iff_forall_inner]
  intro z
  have hsum : Summable (fun n : ℕ ↦ ‖⟪e n, z⟫_ℝ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ Orthonormal.sum_inner_products_le (s := s) z he
  exact tendsto_zero_of_norm_sq_tendsto_zero hsum.tendsto_atTop_zero

/-- **Hilbert weak sequential compactness**: every norm-bounded sequence in a real Hilbert space
admits a subsequence converging weakly in inner product against all vectors of the space, without
any separability assumption. -/
theorem exists_subseq_tendsto_inner_of_isBounded [CompleteSpace X] {x : ℕ → X}
    (hbdd : IsBounded (range x)) :
    ∃ (x₀ : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z : X, Tendsto (fun k ↦ ⟪x (φ k), z⟫_ℝ) atTop (𝓝 ⟪x₀, z⟫_ℝ) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hxR : ∀ n : ℕ, ‖x n‖ ≤ R := fun n ↦ (hR₀ _ (mem_range_self n)).trans (le_max_left R₀ 0)
  let K : Set (ℕ → ℝ) := Set.univ.pi fun _ ↦ closedBall (0 : ℝ) (R ^ 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℝ) (R ^ 2)
  have hF : ∀ m : ℕ, (fun n : ℕ ↦ ⟪x m, x n⟫_ℝ) ∈ K := fun m n _ ↦ by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    calc
      |⟪x m, x n⟫_ℝ| ≤ ‖x m‖ * ‖x n‖ := abs_real_inner_le_norm _ _
      _ ≤ R * R := mul_le_mul (hxR m) (hxR n) (norm_nonneg _) hR_nonneg
      _ = R ^ 2 := (sq R).symm
  obtain ⟨g, -, φ, hφ, hlim⟩ := hK.isSeqCompact hF
  have hlim_n : ∀ n : ℕ, Tendsto (fun k ↦ ⟪x (φ k), x n⟫_ℝ) atTop (𝓝 (g n)) :=
    fun n ↦ ((continuous_apply n).tendsto g).comp hlim
  let S : Submodule ℝ X :=
    { carrier := {z : X | ∃ l : ℝ, Tendsto (fun k ↦ ⟪x (φ k), z⟫_ℝ) atTop (𝓝 l)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨la, ha⟩ ⟨lb, hb⟩
        exact ⟨la + lb, (ha.add hb).congr fun k ↦ (inner_add_right _ _ _).symm⟩
      smul_mem' := by
        rintro c a ⟨la, ha⟩
        exact ⟨c * la, (ha.const_mul c).congr fun k ↦ (inner_smul_right _ _ _).symm⟩ }
  have hS_closed : IsClosed (S : Set X) := by
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    change ∃ l : ℝ, Tendsto (fun k ↦ ⟪x (φ k), z⟫_ℝ) atTop (𝓝 l)
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    by_cases hR0 : R = 0
    · refine ⟨0, fun k _ j _ ↦ ?_⟩
      have hk0 : x (φ k) = 0 := norm_le_zero_iff.mp (hR0 ▸ hxR (φ k))
      have hj0 : x (φ j) = 0 := norm_le_zero_iff.mp (hR0 ▸ hxR (φ j))
      simpa [hk0, hj0] using hε
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      obtain ⟨w, hwS, hdist⟩ := Metric.mem_closure_iff.mp hz (ε / (3 * R)) (by positivity)
      rw [dist_eq_norm] at hdist
      obtain ⟨lw, hlw⟩ := hwS
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlw.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |⟪x (φ k), z - w⟫_ℝ| < ε / 3 := calc
        |⟪x (φ k), z - w⟫_ℝ| ≤ ‖x (φ k)‖ * ‖z - w‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖z - w‖ := mul_le_mul_of_nonneg_right (hxR (φ k)) (norm_nonneg _)
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hdist hR_pos
        _ = ε / 3 := by field_simp
      have h2 : |⟪x (φ k), w⟫_ℝ - ⟪x (φ j), w⟫_ℝ| < ε / 3 := by
        simpa only [Real.dist_eq] using hN k hk j hj
      have h3 : |⟪x (φ j), w - z⟫_ℝ| < ε / 3 := calc
        |⟪x (φ j), w - z⟫_ℝ| ≤ ‖x (φ j)‖ * ‖w - z‖ := abs_real_inner_le_norm _ _
        _ = ‖x (φ j)‖ * ‖z - w‖ := by rw [norm_sub_rev]
        _ ≤ R * ‖z - w‖ := mul_le_mul_of_nonneg_right (hxR (φ j)) (norm_nonneg _)
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hdist hR_pos
        _ = ε / 3 := by field_simp
      have hsplit : ⟪x (φ k), z⟫_ℝ - ⟪x (φ j), z⟫_ℝ =
          ⟪x (φ k), z - w⟫_ℝ + (⟪x (φ k), w⟫_ℝ - ⟪x (φ j), w⟫_ℝ) + ⟪x (φ j), w - z⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]
        ring
      calc
        |⟪x (φ k), z⟫_ℝ - ⟪x (φ j), z⟫_ℝ|
          = |⟪x (φ k), z - w⟫_ℝ + (⟪x (φ k), w⟫_ℝ - ⟪x (φ j), w⟫_ℝ) + ⟪x (φ j), w - z⟫_ℝ| := by
            rw [hsplit]
        _ ≤ |⟪x (φ k), z - w⟫_ℝ + (⟪x (φ k), w⟫_ℝ - ⟪x (φ j), w⟫_ℝ)| + |⟪x (φ j), w - z⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ |⟪x (φ k), z - w⟫_ℝ| + |⟪x (φ k), w⟫_ℝ - ⟪x (φ j), w⟫_ℝ| + |⟪x (φ j), w - z⟫_ℝ| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
        _ = ε := by ring
  let V : Submodule ℝ X := (Submodule.span ℝ (range x)).topologicalClosure
  have hV_le : V ≤ S := by
    rw [← hS_closed.submodule_topologicalClosure_eq]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨g n, hlim_n n⟩
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hall_conv : ∀ z : X, ∃ l : ℝ, Tendsto (fun k ↦ ⟪x (φ k), z⟫_ℝ) atTop (𝓝 l) := by
    intro z
    let p : X := (V.orthogonalProjectionOnto z : X)
    have hp_mem : p ∈ V := (V.orthogonalProjectionOnto z).2
    have hp_eq : p = V.starProjection z := rfl
    have hdist : ‖z - p‖ = Metric.infDist z (V : Set X) := by
      rw [← dist_eq_norm, hp_eq, Submodule.dist_starProjection_eq_infDist]
    have horth : ∀ v ∈ V, ⟪z - p, v⟫_ℝ = 0 := by
      intro v hv
      let c : ℝ := ⟪z - p, v⟫_ℝ
      let t : ℝ := c / (‖v‖ ^ 2 + 1)
      have hmem : p + t • v ∈ (V : Set X) := V.add_mem hp_mem (V.smul_mem t hv)
      have hle : ‖z - p‖ ^ 2 ≤ ‖(z - p) - t • v‖ ^ 2 := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
        rw [hdist, show (z - p) - t • v = z - (p + t • v) by abel, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hmem
      rw [norm_sub_sq_real (z - p) (t • v), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right] at hle
      have hquad : 2 * t * c ≤ t ^ 2 * ‖v‖ ^ 2 := by linarith
      have hpos : 0 < ‖v‖ ^ 2 + 1 := by positivity
      have hmul : 2 * (c / (‖v‖ ^ 2 + 1)) * c * (‖v‖ ^ 2 + 1) ^ 2 ≤
          ((c / (‖v‖ ^ 2 + 1)) ^ 2 * ‖v‖ ^ 2) * (‖v‖ ^ 2 + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
      have hne : ‖v‖ ^ 2 + 1 ≠ 0 := hpos.ne'
      have hsimp1 : 2 * (c / (‖v‖ ^ 2 + 1)) * c * (‖v‖ ^ 2 + 1) ^ 2 =
          2 * c ^ 2 * (‖v‖ ^ 2 + 1) := by field_simp
      have hsimp2 : ((c / (‖v‖ ^ 2 + 1)) ^ 2 * ‖v‖ ^ 2) * (‖v‖ ^ 2 + 1) ^ 2 =
          c ^ 2 * ‖v‖ ^ 2 := by field_simp
      rw [hsimp1, hsimp2] at hmul
      have hc2 : c ^ 2 * (‖v‖ ^ 2 + 2) ≤ 0 := by linarith
      have hc0 : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hc2 (by positivity)
      exact sq_eq_zero_iff.mp (le_antisymm hc0 (sq_nonneg c))
    obtain ⟨lp, hlp⟩ := hV_le hp_mem
    refine ⟨lp, hlp.congr fun k ↦ ?_⟩
    have hxk_mem : x (φ k) ∈ V :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (φ k)))
    have hzp0 : ⟪x (φ k), z - p⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact horth (x (φ k)) hxk_mem
    have hadd : ⟪x (φ k), p⟫_ℝ + ⟪x (φ k), z - p⟫_ℝ = ⟪x (φ k), z⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith
  choose L hL using hall_conv
  let Φₗ : X →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun a b ↦ tendsto_nhds_unique (hL (a + b))
        (((hL a).add (hL b)).congr fun k ↦ (inner_add_right _ _ _).symm)
      map_smul' := fun c a ↦ tendsto_nhds_unique (hL (c • a))
        (((hL a).const_mul c).congr fun k ↦ (inner_smul_right _ _ _).symm) }
  let Φ : StrongDual ℝ X := Φₗ.mkContinuous R fun z ↦ by
    refine le_of_tendsto (hL z).norm (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (x (φ k)) z).trans
      (mul_le_mul_of_nonneg_right (hxR (φ k)) (norm_nonneg z))
  refine ⟨(InnerProductSpace.toDual ℝ X).symm Φ, φ, hφ, fun z ↦ ?_⟩
  have heq : ⟪(InnerProductSpace.toDual ℝ X).symm Φ, z⟫_ℝ = L z := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq]
  exact hL z

/-- Every norm-bounded sequence in a real Hilbert space admits a subsequence `x ∘ φ` and a weak
limit `x₀` such that `fun k ↦ x (φ k) - x₀` converges weakly to `0`. -/
theorem exists_subseq_tendstoWeakZero_sub_of_isBounded [CompleteSpace X] {x : ℕ → X}
    (hbdd : IsBounded (range x)) :
    ∃ (x₀ : X) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoWeakZero (fun k ↦ x (φ k) - x₀) := by
  obtain ⟨x₀, φ, hφ, hinner⟩ := exists_subseq_tendsto_inner_of_isBounded hbdd
  refine ⟨x₀, φ, hφ, (tendstoWeakZero_iff_forall_inner _).mpr fun z ↦ ?_⟩
  have hsub := (hinner z).sub (tendsto_const_nhds (x := ⟪x₀, z⟫_ℝ))
  rw [sub_self] at hsub
  exact hsub.congr fun k ↦ (inner_sub_left _ _ _).symm

end WeakZero

/-! ### 2. Equivalent Characterizations of Compact Operators on Real Hilbert Spaces -/

section Characterizations

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A bounded linear operator between real inner product spaces is compact if and only if the
closure of the image of the closed unit ball is compact. -/
theorem isCompactOperator_iff_isCompact_closure_image_closedBall {C : X →L[ℝ] Y} :
    IsCompactOperator C ↔ IsCompact (closure (C '' closedBall 0 1)) :=
  _root_.isCompactOperator_iff_isCompact_closure_image_closedBall C.toLinearMap zero_lt_one

/-- Sequential characterization of compact operators between real inner product spaces:
`C` is compact if and only if every norm-bounded sequence in `X` has a subsequence whose image
under `C` converges strongly in `Y`. -/
theorem isCompactOperator_iff_forall_bounded_exists_subseq {C : X →L[ℝ] Y} :
    IsCompactOperator C ↔
      ∀ x : ℕ → X, IsBounded (range x) →
        ∃ (y : Y) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun k ↦ C (x (φ k))) atTop (𝓝 y) := by
  constructor
  · intro hC x hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact hC.exists_subseq_tendsto (K := C.toLinearMap) fun n ↦ hR _ (mem_range_self n)
  · intro hseq
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall, isCompact_iff_isSeqCompact]
    intro z hz
    have hex : ∀ n : ℕ, ∃ x ∈ closedBall (0 : X) 1, dist (z n) (C x) < 1 / (n + 1 : ℝ) := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp (hz n) _ hpos
      exact ⟨x, hx, hw⟩
    choose x hx_ball hx_dist using hex
    have hbdd : IsBounded (range x) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      simpa only [mem_closedBall_zero_iff] using hx_ball n
    obtain ⟨y, φ, hφ, hlim⟩ := hseq x hbdd
    have hdiff : Tendsto (fun k ↦ dist (z (φ k)) (C (x (φ k)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hx_dist (φ k)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hzlim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 y) := by
      rw [Metric.tendsto_nhds] at hlim ⊢
      intro ε hε
      filter_upwards [hdiff (Iio_mem_nhds (half_pos hε)), hlim (ε / 2) (half_pos hε)] with k hk₁ hk₂
      calc
        dist (z (φ k)) y ≤ dist (z (φ k)) (C (x (φ k))) + dist (C (x (φ k))) y :=
          dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hk₁ hk₂
        _ = ε := add_halves ε
    exact ⟨y, isClosed_closure.mem_of_tendsto hzlim (Eventually.of_forall fun k ↦ hz (φ k)),
      φ, hφ, hzlim⟩

/-- Weak-to-strong sequential characterization of compact operators from a real Hilbert space:
`C` is compact if and only if it maps every weakly null sequence in `X` to a strongly null
sequence in `Y`. -/
theorem isCompactOperator_iff_forall_tendstoWeakZero [CompleteSpace X] {C : X →L[ℝ] Y} :
    IsCompactOperator C ↔
      ∀ x : ℕ → X, TendstoWeakZero x → Tendsto (fun n ↦ C (x n)) atTop (𝓝 0) := by
  constructor
  · intro hC x hx
    refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
    have hbdd_sub : IsBounded (range fun k ↦ x (ψ k)) :=
      (isBounded_range_of_tendstoWeakZero hx).subset (range_comp_subset_range ψ x)
    obtain ⟨y, τ, hτ, hlim⟩ :=
      (isCompactOperator_iff_forall_bounded_exists_subseq.mp hC) (fun k ↦ x (ψ k)) hbdd_sub
    have hw : TendstoWeakZero (fun k ↦ C (x (ψ (τ k)))) :=
      ((hx.comp_tendsto hψ).comp_tendsto hτ.tendsto_atTop).map C
    have h1 : Tendsto (fun k ↦ (innerSL ℝ y) (C (x (ψ (τ k))))) atTop (𝓝 0) := hw (innerSL ℝ y)
    have h2 : Tendsto (fun k ↦ (innerSL ℝ y) (C (x (ψ (τ k))))) atTop (𝓝 ((innerSL ℝ y) y)) :=
      ((innerSL ℝ y).continuous.tendsto y).comp hlim
    have hy0 : y = 0 := by
      have hsq : ⟪y, y⟫_ℝ = 0 := tendsto_nhds_unique h2 h1
      exact inner_self_eq_zero.mp hsq
    exact ⟨τ, hy0 ▸ hlim⟩
  · intro hw
    rw [isCompactOperator_iff_forall_bounded_exists_subseq]
    intro x hbdd
    obtain ⟨x₀, φ, hφ, hsub⟩ := exists_subseq_tendstoWeakZero_sub_of_isBounded hbdd
    refine ⟨C x₀, φ, hφ, ?_⟩
    have hzero : Tendsto (fun k ↦ C (x (φ k)) - C x₀) atTop (𝓝 0) := by
      simpa only [map_sub] using hw (fun k ↦ x (φ k) - x₀) hsub
    have hadd := hzero.add (tendsto_const_nhds (x := C x₀))
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ sub_add_cancel _ _

private lemma tendsto_zero_adjoint_of_tendstoWeakZero [CompleteSpace X] [CompleteSpace Y]
    {C : X →L[ℝ] Y}
    (hC : ∀ x : ℕ → X, TendstoWeakZero x → Tendsto (fun n ↦ C (x n)) atTop (𝓝 0))
    {y : ℕ → Y} (hy : TendstoWeakZero y) :
    Tendsto (fun n ↦ C.adjoint (y n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendstoWeakZero hy)
  let B : ℝ := max M 0
  have hyB : ∀ n, ‖y n‖ ≤ B := fun n ↦ (hM _ (mem_range_self n)).trans (le_max_left M 0)
  have hCC : Tendsto (fun n ↦ ‖C (C.adjoint (y n))‖ * B) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using (hC _ (hy.map C.adjoint)).norm.mul_const B
  refine tendsto_zero_of_norm_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hCC)
  calc
    ‖C.adjoint (y n)‖ ^ 2 = ⟪C.adjoint (y n), C.adjoint (y n)⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪C (C.adjoint (y n)), y n⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
    _ ≤ ‖C (C.adjoint (y n))‖ * ‖y n‖ := real_inner_le_norm _ _
    _ ≤ ‖C (C.adjoint (y n))‖ * B :=
      mul_le_mul_of_nonneg_left (hyB n) (norm_nonneg _)

/-- **Five-way equivalence for compact operators between real Hilbert spaces**:
compactness, unit-ball image precompactness, subsequential convergence on bounded sequences,
weak-to-strong convergence at `0`, and compactness of the Hilbert adjoint are all equivalent. -/
theorem isCompactOperator_hilbert_tfae [CompleteSpace X] [CompleteSpace Y] (C : X →L[ℝ] Y) :
    List.TFAE
      [IsCompactOperator C,
       IsCompact (closure (C '' closedBall 0 1)),
       ∀ x : ℕ → X, IsBounded (range x) →
         ∃ (y : Y) (φ : ℕ → ℕ), StrictMono φ ∧
           Tendsto (fun k ↦ C (x (φ k))) atTop (𝓝 y),
       ∀ x : ℕ → X, TendstoWeakZero x → Tendsto (fun n ↦ C (x n)) atTop (𝓝 0),
       IsCompactOperator C.adjoint] := by
  tfae_have 1 ↔ 2 := isCompactOperator_iff_isCompact_closure_image_closedBall
  tfae_have 1 ↔ 3 := isCompactOperator_iff_forall_bounded_exists_subseq
  tfae_have 1 ↔ 4 := isCompactOperator_iff_forall_tendstoWeakZero
  tfae_have 4 → 5 := fun h4 ↦
    isCompactOperator_iff_forall_tendstoWeakZero.mpr fun _ hy ↦
      tendsto_zero_adjoint_of_tendstoWeakZero h4 hy
  tfae_have 5 → 4 := fun h5 ↦ by
    have h5' := isCompactOperator_iff_forall_tendstoWeakZero.mp h5
    intro x hx
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      tendsto_zero_adjoint_of_tendstoWeakZero h5' hx
  tfae_finish

end Characterizations

/-! ### 3. Operator-Product Compactness Equivalences -/

section OperatorProducts

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For a bounded linear operator `S : X →L[ℝ] Y` between real Hilbert spaces, `S.adjoint ∘L S` is
compact if and only if `S` is compact. -/
theorem isCompactOperator_adjoint_comp_self_iff {S : X →L[ℝ] Y} :
    IsCompactOperator (S.adjoint ∘L S) ↔ IsCompactOperator S := by
  refine ⟨fun h ↦ isCompactOperator_iff_forall_tendstoWeakZero.mpr fun x hx ↦ ?_,
    fun hS ↦ hS.clm_comp S.adjoint⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendstoWeakZero hx)
  let B : ℝ := max M 0
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n ↦ (hM _ (mem_range_self n)).trans (le_max_left M 0)
  have hSS : Tendsto (fun n ↦ ‖(S.adjoint ∘L S) (x n)‖ * B) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      ((isCompactOperator_iff_forall_tendstoWeakZero.mp h) x hx).norm.mul_const B
  refine tendsto_zero_of_norm_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hSS)
  calc
    ‖S (x n)‖ ^ 2 = ⟪S (x n), S (x n)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪(S.adjoint ∘L S) (x n), x n⟫_ℝ := by
      rw [comp_apply, ContinuousLinearMap.adjoint_inner_left]
    _ ≤ ‖(S.adjoint ∘L S) (x n)‖ * ‖x n‖ := real_inner_le_norm _ _
    _ ≤ ‖(S.adjoint ∘L S) (x n)‖ * B :=
      mul_le_mul_of_nonneg_left (hxB n) (norm_nonneg _)

/-- For a bounded linear operator `S : X →L[ℝ] Y` between real Hilbert spaces, `S ∘L S.adjoint` is
compact if and only if `S` is compact. -/
theorem isCompactOperator_self_comp_adjoint_iff {S : X →L[ℝ] Y} :
    IsCompactOperator (S ∘L S.adjoint) ↔ IsCompactOperator S := by
  have h := isCompactOperator_adjoint_comp_self_iff (S := S.adjoint)
  rwa [ContinuousLinearMap.adjoint_adjoint, isCompactOperator_adjoint_iff] at h

/-- For a bounded linear operator `S : X →L[ℝ] Y` between real Hilbert spaces,
`S ∘L S.adjoint ∘L S` is compact if and only if `S` is compact. -/
theorem isCompactOperator_self_comp_adjoint_comp_self_iff {S : X →L[ℝ] Y} :
    IsCompactOperator (S ∘L S.adjoint ∘L S) ↔ IsCompactOperator S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ (hS.clm_comp S.adjoint).clm_comp S⟩
  let A : X →L[ℝ] X := S.adjoint ∘L S
  have hAadj : A.adjoint = A := by
    simp [A, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hAA : IsCompactOperator (A.adjoint ∘L A) := by
    have hcomp : A.adjoint ∘L A = S.adjoint ∘L (S ∘L S.adjoint ∘L S) := by
      rw [hAadj]
      rfl
    rw [hcomp]
    exact h.clm_comp S.adjoint
  exact isCompactOperator_adjoint_comp_self_iff.mp
    (isCompactOperator_adjoint_comp_self_iff.mp hAA)

end OperatorProducts

/-! ### 4. Finite-Rank Projection Approximation and Completed Hilbert Tensor Products -/

section TensorProducts

variable {E₁ E₂ F₁ F₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- Finite-rank orthogonal-projection approximation of a compact operator into a real Hilbert
space: for any `ε > 0`, there exists a finite-dimensional closed subspace `W` of `F₁` such that
`‖T₁ - W.starProjection ∘L T₁‖ ≤ ε`. -/
theorem exists_finiteDimensional_starProjection_approx [CompleteSpace F₁]
    {T₁ : E₁ →L[ℝ] F₁} (hT₁ : IsCompactOperator T₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ClosedSubmodule ℝ F₁, FiniteDimensional ℝ W ∧
      ‖T₁ - (W : Submodule ℝ F₁).starProjection ∘L T₁‖ ≤ ε := by
  obtain ⟨K, hK, hTK⟩ := hT₁.image_closedBall_subset_compact 1
  obtain ⟨s, -, hs, hcover⟩ := hK.finite_cover_balls hε
  let W₀ : Submodule ℝ F₁ := Submodule.span ℝ s
  have hW₀_fin : FiniteDimensional ℝ W₀ := FiniteDimensional.span_of_finite ℝ hs
  let W : ClosedSubmodule ℝ F₁ := ⟨W₀, W₀.isClosed_of_finiteDimensional⟩
  refine ⟨W, hW₀_fin, opNorm_le_of_unit_norm hε.le fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (hTK ⟨x, by simp [hx], rfl⟩))
  have hyW : y ∈ (W : Submodule ℝ F₁) := Submodule.subset_span hy
  calc
    ‖(T₁ - (W : Submodule ℝ F₁).starProjection ∘L T₁) x‖
      = Metric.infDist (T₁ x) (W : Submodule ℝ F₁) := by
        simp [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    _ ≤ dist (T₁ x) y := Metric.infDist_le_dist_of_mem hyW
    _ ≤ ε := (mem_ball.mp hxy).le

/-- **Multiplicativity of the operator norm on completed Hilbert tensor products**:
`‖(TensorProduct.mapL T₁ T₂).completion‖ = ‖T₁‖ * ‖T₂‖`. -/
theorem norm_completion_tensorProduct_mapL (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) :
    ‖(TensorProduct.mapL T₁ T₂).completion‖ = ‖T₁‖ * ‖T₂‖ := by
  refine le_antisymm ((norm_completion _).trans_le (TensorProduct.norm_mapL_le T₁ T₂)) ?_
  have hpt : ∀ (x₁ : E₁) (x₂ : E₂),
      ‖T₁ x₁‖ * ‖T₂ x₂‖ ≤ ‖(TensorProduct.mapL T₁ T₂).completion‖ * ‖x₁‖ * ‖x₂‖ := by
    intro x₁ x₂
    have h1 := (TensorProduct.mapL T₁ T₂).completion.le_opNorm
      ((x₁ ⊗ₜ[ℝ] x₂ : E₁ ⊗[ℝ] E₂) : Completion (E₁ ⊗[ℝ] E₂))
    rw [completion_apply_coe, TensorProduct.mapL_tmul, Completion.norm_coe,
      Completion.norm_coe, TensorProduct.norm_tmul, TensorProduct.norm_tmul, ← mul_assoc] at h1
    exact h1
  have hstep1 : ∀ x₂ : E₂, ‖T₁‖ * ‖T₂ x₂‖ ≤ ‖(TensorProduct.mapL T₁ T₂).completion‖ * ‖x₂‖ := by
    intro x₂
    by_cases hy : ‖T₂ x₂‖ = 0
    · rw [hy, mul_zero]
      positivity
    · have hypos : 0 < ‖T₂ x₂‖ := (norm_nonneg _).lt_of_ne' hy
      rw [← le_div_iff₀ hypos]
      refine T₁.opNorm_le_bound (by positivity) fun x₁ ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hypos]
      simpa only [mul_right_comm] using hpt x₁ x₂
  by_cases hT₁ : ‖T₁‖ = 0
  · rw [hT₁, zero_mul]
    exact norm_nonneg _
  · have hT₁pos : 0 < ‖T₁‖ := (norm_nonneg _).lt_of_ne' hT₁
    rw [← le_div_iff₀' hT₁pos]
    refine T₂.opNorm_le_bound (by positivity) fun x₂ ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hT₁pos]
    exact hstep1 x₂

private lemma completion_comp_clm {A B C : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [SeminormedAddCommGroup C] [NormedSpace ℝ C]
    (f : B →L[ℝ] C) (g : A →L[ℝ] B) :
    (f ∘L g).completion = f.completion ∘L g.completion := by
  refine DFunLike.coe_injective <|
    Completion.ext (f ∘L g).completion.continuous (f.completion ∘L g.completion).continuous
      fun x ↦ ?_
  simp

private lemma completion_add_clm {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (f g : A →L[ℝ] B) :
    (f + g).completion = f.completion + g.completion := by
  refine DFunLike.coe_injective <|
    Completion.ext (f + g).completion.continuous (f.completion + g.completion).continuous
      fun x ↦ ?_
  simp [Completion.coe_add]

private lemma completion_sub_clm {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (f g : A →L[ℝ] B) :
    (f - g).completion = f.completion - g.completion := by
  refine DFunLike.coe_injective <|
    Completion.ext (f - g).completion.continuous (f.completion - g.completion).continuous
      fun x ↦ ?_
  simp [Completion.coe_sub]

private lemma locallyCompactSpace_completion_of_finiteDimensional {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] :
    LocallyCompactSpace (Completion M) := by
  have : CompleteSpace M := FiniteDimensional.completeSpace ℝ M
  let ι : M →ₗᵢ[ℝ] Completion M := Completion.toComplₗᵢ
  have hclosed : IsClosed (range ((↑) : M → Completion M)) := by
    rw [← Completion.coe_toComplₗᵢ (𝕜 := ℝ) (E := M)]
    exact ι.isometry.isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective ι.toLinearMap := by
    intro z
    have hmem : z ∈ range ((↑) : M → Completion M) := by
      rw [← hclosed.closure_eq, Completion.denseRange_coe.closure_eq]
      exact mem_univ z
    obtain ⟨m, rfl⟩ := hmem
    exact ⟨m, rfl⟩
  have : FiniteDimensional ℝ (Completion M) := Module.Finite.of_surjective ι.toLinearMap hsurj
  exact LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (Completion M)

/-- **Compactness of the completed Hilbert tensor product of compact operators**:
if `T₁ : E₁ →L[ℝ] F₁` and `T₂ : E₂ →L[ℝ] F₂` are compact operators into real Hilbert spaces, then
`(TensorProduct.mapL T₁ T₂).completion` is a compact operator between the completed tensor
products. -/
theorem isCompactOperator_completion_tensorProduct_mapL [CompleteSpace F₁] [CompleteSpace F₂]
    {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}
    (h₁ : IsCompactOperator T₁) (h₂ : IsCompactOperator T₂) :
    IsCompactOperator (TensorProduct.mapL T₁ T₂).completion := by
  have hex₁ : ∀ n : ℕ, ∃ W : ClosedSubmodule ℝ F₁, FiniteDimensional ℝ W ∧
      ‖T₁ - (W : Submodule ℝ F₁).starProjection ∘L T₁‖ ≤ 1 / (n + 1 : ℝ) :=
    fun n ↦ exists_finiteDimensional_starProjection_approx h₁ (by positivity)
  have hex₂ : ∀ n : ℕ, ∃ V : ClosedSubmodule ℝ F₂, FiniteDimensional ℝ V ∧
      ‖T₂ - (V : Submodule ℝ F₂).starProjection ∘L T₂‖ ≤ 1 / (n + 1 : ℝ) :=
    fun n ↦ exists_finiteDimensional_starProjection_approx h₂ (by positivity)
  choose W hW_fin hW_err using hex₁
  choose V hV_fin hV_err using hex₂
  let A : ℕ → E₁ →L[ℝ] F₁ := fun n ↦ (W n : Submodule ℝ F₁).starProjection ∘L T₁
  let B : ℕ → E₂ →L[ℝ] F₂ := fun n ↦ (V n : Submodule ℝ F₂).starProjection ∘L T₂
  have hcpt : ∀ n : ℕ, IsCompactOperator (TensorProduct.mapL (A n) (B n)).completion := by
    intro n
    have : FiniteDimensional ℝ (W n) := hW_fin n
    have : FiniteDimensional ℝ (V n) := hV_fin n
    have : LocallyCompactSpace (Completion (↥(W n) ⊗[ℝ] ↥(V n))) :=
      locallyCompactSpace_completion_of_finiteDimensional
    let P₁ : E₁ →L[ℝ] ↥(W n) := (W n : Submodule ℝ F₁).orthogonalProjectionOnto ∘L T₁
    let P₂ : E₂ →L[ℝ] ↥(V n) := (V n : Submodule ℝ F₂).orthogonalProjectionOnto ∘L T₂
    let ι₁ : ↥(W n) →L[ℝ] F₁ := (W n : Submodule ℝ F₁).subtypeL
    let ι₂ : ↥(V n) →L[ℝ] F₂ := (V n : Submodule ℝ F₂).subtypeL
    have hAn : A n = ι₁ ∘L P₁ := rfl
    have hBn : B n = ι₂ ∘L P₂ := rfl
    have hfac : (TensorProduct.mapL (A n) (B n)).completion =
        (TensorProduct.mapL ι₁ ι₂).completion ∘L (TensorProduct.mapL P₁ P₂).completion := by
      rw [hAn, hBn, TensorProduct.mapL_comp, completion_comp_clm]
    rw [hfac, coe_comp]
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (TensorProduct.mapL P₁ P₂).completion).clm_comp (TensorProduct.mapL ι₁ ι₂).completion
  have hA_norm : ∀ n : ℕ, ‖A n‖ ≤ ‖T₁‖ := fun n ↦
    (opNorm_comp_le _ T₁).trans (mul_le_of_le_one_left (norm_nonneg _)
      (W n : Submodule ℝ F₁).starProjection_norm_le)
  have hlim : Tendsto (fun n : ℕ ↦ (TensorProduct.mapL (A n) (B n)).completion)
      atTop (𝓝 (TensorProduct.mapL T₁ T₂).completion) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n : ℕ,
        ‖(TensorProduct.mapL (A n) (B n)).completion - (TensorProduct.mapL T₁ T₂).completion‖ ≤
          (1 / (n + 1 : ℝ)) * ‖T₂‖ + ‖T₁‖ * (1 / (n + 1 : ℝ)) := by
      intro n
      rw [norm_sub_rev]
      have hdecomp :
          (TensorProduct.mapL T₁ T₂).completion - (TensorProduct.mapL (A n) (B n)).completion =
            (TensorProduct.mapL (T₁ - A n) T₂).completion +
              (TensorProduct.mapL (A n) (T₂ - B n)).completion := by
        rw [← completion_sub_clm, ← completion_add_clm]
        congr 1
        have h1 : TensorProduct.mapL T₁ T₂ =
            TensorProduct.mapL (T₁ - A n) T₂ + TensorProduct.mapL (A n) T₂ := by
          rw [← TensorProduct.mapL_add_left, sub_add_cancel]
        have h2 : TensorProduct.mapL (A n) T₂ =
            TensorProduct.mapL (A n) (T₂ - B n) + TensorProduct.mapL (A n) (B n) := by
          rw [← TensorProduct.mapL_add_right, sub_add_cancel]
        rw [h1, h2, ← add_assoc, add_sub_cancel_right]
      rw [hdecomp]
      calc
        ‖(TensorProduct.mapL (T₁ - A n) T₂).completion +
            (TensorProduct.mapL (A n) (T₂ - B n)).completion‖
          ≤ ‖(TensorProduct.mapL (T₁ - A n) T₂).completion‖ +
              ‖(TensorProduct.mapL (A n) (T₂ - B n)).completion‖ := norm_add_le _ _
        _ = ‖T₁ - A n‖ * ‖T₂‖ + ‖A n‖ * ‖T₂ - B n‖ := by
          rw [norm_completion_tensorProduct_mapL, norm_completion_tensorProduct_mapL]
        _ ≤ (1 / (n + 1 : ℝ)) * ‖T₂‖ + ‖T₁‖ * (1 / (n + 1 : ℝ)) := by
          gcongr
          · exact hW_err n
          · exact hA_norm n
          · exact hV_err n
    have hrhs : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ‖T₂‖ + ‖T₁‖ * (1 / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (h0.mul_const ‖T₂‖).add (h0.const_mul ‖T₁‖)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hcpt)

end TensorProducts

end Papers.arxiv_2206_07432
