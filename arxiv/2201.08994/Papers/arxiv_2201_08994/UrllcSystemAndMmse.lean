module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiwen He, Shaowen Xiong, Zhenyu An, Wei
   Zhang, Yongming Huang, Yaoxue Zhang, "An Unsupervised Deep Unrolling Framework for
   Constrained Optimization Problems in Wireless Networks", arXiv:2201.08994 (v1),
   https://arxiv.org/abs/2201.08994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_08994.PocsAndUpgdNet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiuser uRLLC Weighted Sum Rate Maximization and MMSE Beamforming

Formalizes the finite-blocklength multiuser ultra-reliable low latency communication (uRLLC)
weighted sum-rate maximization (WSRMax) formulation, the reformulated uplink power allocation
problem with its decoupled/coupled constraint partition, and the closed-form minimum mean square
error (MMSE) beamforming receiver update from Section III.A of He et al. (`arXiv:2201.08994v1`).

## Main declarations

- `Papers.arxiv_2201_08994.channelDispersion`: finite-blocklength channel dispersion `V(γ)`.
- `Papers.arxiv_2201_08994.finiteBlocklengthRate`: finite-blocklength achievable rate `R←(γ)`.
- `Papers.arxiv_2201_08994.uplinkSinr`: uplink dual SINR `γ←_k`.
- `Papers.arxiv_2201_08994.weightedSumRate`: weighted sum-rate objective.
- `Papers.arxiv_2201_08994.mmseGramMatrix`: MMSE interference-plus-noise covariance matrix.
- `Papers.arxiv_2201_08994.posDef_mmseGramMatrix`: positive definiteness of `mmseGramMatrix`.
- `Papers.arxiv_2201_08994.mmseBeamformer`: closed-form normalized MMSE receiver `w_k^*`.
- `Papers.arxiv_2201_08994.normSq_mmseBeamformer_eq_one`: unit Euclidean norm of `w_k^*`.
- `Papers.arxiv_2201_08994.mmseBeamformerMatrix_perm_equivariant`: permutation equivariance of
  the MMSE beamforming matrix (Eq. (16)).
- `Papers.arxiv_2201_08994.IsDecoupledConvexFeasible`: constraint set `\mathcal{C}_1`.
- `Papers.arxiv_2201_08994.IsCoupledFeasible`: constraint set `\mathcal{C}_2`.
- `Papers.arxiv_2201_08994.projectWsrMaxDecoupled_box_and_budget_feasible`: feasibility of the
  five single-pass decoupled box/budget constraints.
- `Papers.arxiv_2201_08994.projectWsrMaxDecoupled_isDecoupledConvexFeasible_iff`: sharp
  necessary-and-sufficient condition for full `\mathcal{C}_1` feasibility.
- `Papers.arxiv_2201_08994.counterexample_single_pass_pocs_not_feasible`: counterexample showing
  single-pass clamp-then-sum POCS can yield negative `q_k`.
- `Papers.arxiv_2201_08994.counterexample_sum_then_clamp_pocs_not_feasible`: counterexample showing
  single-pass sum-then-clamp POCS can violate `∑ q_k ≤ P`.

## Source correspondence

- `uRLLCUnfolding-v16-_OneColumn_.tex`: Equations (7), (8), (9), (10), and (16)
  (`arXiv:2201.08994v1`).

## Formalization Notes

See `README.md#formalization-notes` for the limitation of single-pass sequential POCS on the
coupled power constraints `(10f)`–`(10g)`, illustrated by
`counterexample_single_pass_pocs_not_feasible` and
`counterexample_sum_then_clamp_pocs_not_feasible`.
-/

public section

namespace Papers.arxiv_2201_08994

open Finset Matrix
open scoped ComplexOrder

/-- Finite-blocklength channel dispersion `V(γ) = 1 - 1 / (1 + γ)^2` (Section III.A). -/
@[expose] noncomputable def channelDispersion (γ : ℝ) : ℝ :=
  1 - 1 / (1 + γ) ^ 2

lemma channelDispersion_def (γ : ℝ) :
    channelDispersion γ = 1 - 1 / (1 + γ) ^ 2 := rfl

lemma channelDispersion_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ channelDispersion γ := by
  rw [channelDispersion_def]
  have h1 : (1 : ℝ) ≤ (1 + γ) ^ 2 := by nlinarith
  have hdiv : 1 / (1 + γ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  linarith

lemma channelDispersion_lt_one {γ : ℝ} (hγ : 0 ≤ γ) : channelDispersion γ < 1 := by
  rw [channelDispersion_def]
  have hpos : 0 < 1 / (1 + γ) ^ 2 := by positivity
  linarith

/-- Finite-blocklength achievable rate `R←(γ) = ln(1 + γ) - ϑ √(V(γ))` where
`ϑ = Q⁻¹(ε) / √n` (Section III.A). -/
@[expose] noncomputable def finiteBlocklengthRate (ϑ γ : ℝ) : ℝ :=
  Real.log (1 + γ) - ϑ * Real.sqrt (channelDispersion γ)

lemma finiteBlocklengthRate_def (ϑ γ : ℝ) :
    finiteBlocklengthRate ϑ γ = Real.log (1 + γ) - ϑ * Real.sqrt (channelDispersion γ) := rfl

/-- Noise-normalized channel matrix `H̄` with `k`-th row `h̄_k^H = h_k^H / σ_k`. -/
@[expose] noncomputable def normalizedChannelMatrix {K Nt : ℕ} (H : Matrix (Fin K) (Fin Nt) ℂ)
    (σ : Fin K → ℝ) : Matrix (Fin K) (Fin Nt) ℂ :=
  Matrix.of fun k m ↦ H k m / (σ k : ℂ)

/-- Uplink dual SINR `γ←_k`, where row `l` of `Hbar` is `h̄_l^H` and row `k` of `W` is `w_k^T`, so
`h̄_l^H w_k = (Hbar * Wᵀ) l k`. -/
@[expose] noncomputable def uplinkSinr {K Nt : ℕ} (Hbar W : Matrix (Fin K) (Fin Nt) ℂ)
    (q : Fin K → ℝ) (k : Fin K) : ℝ :=
  (q k * ‖(Hbar * Wᵀ) k k‖ ^ 2) /
    ((∑ l ∈ Finset.univ.erase k, q l * ‖(Hbar * Wᵀ) l k‖ ^ 2) + 1)

lemma uplinkSinr_nonneg {K Nt : ℕ} (Hbar W : Matrix (Fin K) (Fin Nt) ℂ)
    {q : Fin K → ℝ} (hq : ∀ l, 0 ≤ q l) (k : Fin K) :
    0 ≤ uplinkSinr Hbar W q k := by
  dsimp [uplinkSinr]
  have hnum : 0 ≤ q k * ‖(Hbar * Wᵀ) k k‖ ^ 2 := mul_nonneg (hq k) (sq_nonneg _)
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.erase k, q l * ‖(Hbar * Wᵀ) l k‖ ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hq l) (sq_nonneg _)
  exact div_nonneg hnum (by linarith)

/-- Weighted sum-rate objective `∑_{k ∈ K} α_k R←(γ←_k)`. -/
@[expose] noncomputable def weightedSumRate {K Nt : ℕ} (α : Fin K → ℝ) (ϑ : ℝ)
    (Hbar W : Matrix (Fin K) (Fin Nt) ℂ) (q : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, α k * finiteBlocklengthRate ϑ (uplinkSinr Hbar W q k)

/-- Column vector `h̄_k ∈ ℂ^{N_t}` extracted from the `k`-th row `h̄_k^H` of `Hbar`. -/
@[expose] def hbarCol {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ) (k : Fin K) : Fin Nt → ℂ :=
  fun m ↦ star (Hbar k m)

/-- MMSE interference-plus-noise covariance matrix `I_{N_t} + ∑_{l ∈ K} q_l h̄_l h̄_l^H`. -/
@[expose] noncomputable def mmseGramMatrix {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (q : Fin K → ℝ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  1 + ∑ l : Fin K, (q l : ℂ) • Matrix.vecMulVec (hbarCol Hbar l) (Hbar l)

private lemma posSemidef_rankOne_star {Nt : ℕ} (v : Fin Nt → ℂ) :
    (Matrix.vecMulVec (fun m ↦ star (v m)) v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.vecMulVec_apply, Finsupp.sum]
    have hfactor :
        ∑ i ∈ x.support, ∑ j ∈ x.support,
          star (x i) * (star (v i) * v j) * x j =
        star (∑ i ∈ x.support, v i * x i) * (∑ j ∈ x.support, v j * x j) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_mul']
      ring
    rw [hfactor]
    exact star_mul_self_nonneg _

/-- When all transmit powers `q_l` are nonnegative, `mmseGramMatrix Hbar q` is Hermitian
positive definite. -/
theorem posDef_mmseGramMatrix {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    {q : Fin K → ℝ} (hq : ∀ l, 0 ≤ q l) :
    (mmseGramMatrix Hbar q).PosDef := by
  have hsum :
      (∑ l : Fin K, (q l : ℂ) • Matrix.vecMulVec (hbarCol Hbar l) (Hbar l)).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin Nt) (Fin Nt) ℂ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun l _ ↦ ?_
    exact (posSemidef_rankOne_star (Hbar l)).smul (by simpa using hq l)
  exact Matrix.PosDef.one.add_posSemidef hsum

/-- Nonsingularity (`IsUnit`) of `mmseGramMatrix Hbar q` for nonnegative powers `q`. -/
theorem isUnit_mmseGramMatrix {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    {q : Fin K → ℝ} (hq : ∀ l, 0 ≤ q l) :
    IsUnit (mmseGramMatrix Hbar q) :=
  (posDef_mmseGramMatrix Hbar hq).isUnit

/-- Unnormalized MMSE receiver direction `(I_{N_t} + ∑_l q_l h̄_l h̄_l^H)⁻¹ h̄_k`. -/
@[expose] noncomputable def mmseDirection {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (q : Fin K → ℝ) (k : Fin K) : Fin Nt → ℂ :=
  (mmseGramMatrix Hbar q)⁻¹ *ᵥ hbarCol Hbar k

/-- Normalized MMSE beamforming vector `w_k^*`. -/
@[expose] noncomputable def mmseBeamformer {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (q : Fin K → ℝ) (k : Fin K) : Fin Nt → ℂ :=
  let d := mmseDirection Hbar q k
  ((1 / Real.sqrt (∑ m : Fin Nt, ‖d m‖ ^ 2) : ℝ) : ℂ) • d

/-- Matrix `W^* = [(w_1^*)^T; ⋯; (w_K^*)^T] ∈ ℂ^{K × N_t}` of normalized MMSE beamformers. -/
@[expose] noncomputable def mmseBeamformerMatrix {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (q : Fin K → ℝ) : Matrix (Fin K) (Fin Nt) ℂ :=
  Matrix.of fun k m ↦ mmseBeamformer Hbar q k m

/-- For `q ≥ 0` and nonzero channel `Hbar k ≠ 0`, the unnormalized MMSE direction is nonzero. -/
theorem mmseDirection_ne_zero {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    {q : Fin K → ℝ} (hq : ∀ l, 0 ≤ q l) {k : Fin K} (hk : Hbar k ≠ 0) :
    mmseDirection Hbar q k ≠ 0 := by
  intro hzero
  have hu : IsUnit (mmseGramMatrix Hbar q) := isUnit_mmseGramMatrix Hbar hq
  have hcol : hbarCol Hbar k = 0 := by
    calc
      hbarCol Hbar k =
          (mmseGramMatrix Hbar q * (mmseGramMatrix Hbar q)⁻¹) *ᵥ hbarCol Hbar k := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
      _ = (mmseGramMatrix Hbar q) *ᵥ mmseDirection Hbar q k := by
        rw [mmseDirection, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  apply hk
  ext m
  have hm : star (Hbar k m) = 0 := congr_fun hcol m
  exact star_eq_zero.mp hm

/-- Unit Euclidean norm `‖w_k^*‖₂² = 1` of the normalized MMSE beamformer. -/
theorem normSq_mmseBeamformer_eq_one {K Nt : ℕ} (Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    {q : Fin K → ℝ} (hq : ∀ l, 0 ≤ q l) {k : Fin K} (hk : Hbar k ≠ 0) :
    ∑ m : Fin Nt, ‖mmseBeamformer Hbar q k m‖ ^ 2 = 1 := by
  have hd : mmseDirection Hbar q k ≠ 0 := mmseDirection_ne_zero Hbar hq hk
  set S : ℝ := ∑ m : Fin Nt, ‖mmseDirection Hbar q k m‖ ^ 2
  have hSpos : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm ?_)
    intro hS0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hS0
    apply hd
    ext m
    have hm : ‖mmseDirection Hbar q k m‖ ^ 2 = 0 := hS0 m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (le_of_lt hSpos)
  dsimp [mmseBeamformer]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hSpos)), one_div, inv_pow, hsq,
    inv_mul_cancel₀ (ne_of_gt hSpos)]

lemma permMatrix_transpose_mul_apply {K n : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin K)) (M : Matrix (Fin K) (Fin n) R) (k : Fin K) (j : Fin n) :
    ((τ.permMatrix R)ᵀ * M) k j = M (τ.symm k) j := by
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply]
  have hrow : ∀ l : Fin K, (τ⁻¹.permMatrix R) k l = if l = τ.symm k then 1 else 0 := by
    intro l
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  simp_rw [hrow, ite_mul, one_mul, zero_mul]
  simp

lemma permMatrix_transpose_mulVec_apply {K : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin K)) (v : Fin K → R) (k : Fin K) :
    ((τ.permMatrix R)ᵀ *ᵥ v) k = v (τ.symm k) := by
  rw [Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  rfl

/-- Permutation invariance of the MMSE Gram matrix `I_{N_t} + ∑_l q_l h̄_l h̄_l^H` under
simultaneous UE permutation `τ`. -/
theorem mmseGramMatrix_perm_invariant {K Nt : ℕ} (τ : Equiv.Perm (Fin K))
    (Hbar : Matrix (Fin K) (Fin Nt) ℂ) (q : Fin K → ℝ) :
    mmseGramMatrix ((τ.permMatrix ℂ)ᵀ * Hbar) ((τ.permMatrix ℝ)ᵀ *ᵥ q) =
      mmseGramMatrix Hbar q := by
  simp only [mmseGramMatrix, add_right_inj]
  have hterm :
      ∀ l : Fin K,
        ((((τ.permMatrix ℝ)ᵀ *ᵥ q) l : ℂ) •
          Matrix.vecMulVec (hbarCol ((τ.permMatrix ℂ)ᵀ * Hbar) l)
            (((τ.permMatrix ℂ)ᵀ * Hbar) l)) =
        (q (τ.symm l) : ℂ) • Matrix.vecMulVec (hbarCol Hbar (τ.symm l)) (Hbar (τ.symm l)) := by
    intro l
    rw [permMatrix_transpose_mulVec_apply]
    congr 1
    ext i j
    dsimp only [hbarCol, Matrix.vecMulVec_apply]
    rw [permMatrix_transpose_mul_apply, permMatrix_transpose_mul_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp τ.symm (fun l ↦ (q l : ℂ) • Matrix.vecMulVec (hbarCol Hbar l) (Hbar l))

/-- Permutation equivariance of the normalized MMSE beamforming matrix:
`W^*(Ξᵀ H̄, Ξᵀ q) = Ξᵀ W^*(H̄, q)`. -/
theorem mmseBeamformerMatrix_perm_equivariant {K Nt : ℕ} (τ : Equiv.Perm (Fin K))
    (Hbar : Matrix (Fin K) (Fin Nt) ℂ) (q : Fin K → ℝ) :
    mmseBeamformerMatrix ((τ.permMatrix ℂ)ᵀ * Hbar) ((τ.permMatrix ℝ)ᵀ *ᵥ q) =
      (τ.permMatrix ℂ)ᵀ * mmseBeamformerMatrix Hbar q := by
  ext k m
  rw [permMatrix_transpose_mul_apply]
  simp only [mmseBeamformerMatrix, Matrix.of_apply, mmseBeamformer, mmseDirection,
    mmseGramMatrix_perm_invariant]
  have hcol : hbarCol ((τ.permMatrix ℂ)ᵀ * Hbar) k = hbarCol Hbar (τ.symm k) := by
    ext j
    dsimp only [hbarCol]
    rw [permMatrix_transpose_mul_apply]
  rw [hcol]

/-- Permuting UEs permutes the uplink SINRs:
`γ←_k(Ξᵀ H̄, Ξᵀ W, Ξᵀ q) = γ←_{τ⁻¹ k}(H̄, W, q)`. -/
theorem uplinkSinr_perm_equivariant {K Nt : ℕ} (τ : Equiv.Perm (Fin K))
    (Hbar W : Matrix (Fin K) (Fin Nt) ℂ) (q : Fin K → ℝ) (k : Fin K) :
    uplinkSinr ((τ.permMatrix ℂ)ᵀ * Hbar) ((τ.permMatrix ℂ)ᵀ * W)
      ((τ.permMatrix ℝ)ᵀ *ᵥ q) k =
    uplinkSinr Hbar W q (τ.symm k) := by
  have hprod :
      ∀ i j : Fin K,
        (((τ.permMatrix ℂ)ᵀ * Hbar) * ((τ.permMatrix ℂ)ᵀ * W)ᵀ) i j =
          (Hbar * Wᵀ) (τ.symm i) (τ.symm j) := by
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [Matrix.transpose_apply]
    rw [permMatrix_transpose_mul_apply, permMatrix_transpose_mul_apply]
  dsimp [uplinkSinr]
  rw [permMatrix_transpose_mulVec_apply, hprod k k]
  congr 2
  have hsum :
      ∑ l ∈ Finset.univ.erase k, ((τ.permMatrix ℝ)ᵀ *ᵥ q) l *
        ‖(((τ.permMatrix ℂ)ᵀ * Hbar) * ((τ.permMatrix ℂ)ᵀ * W)ᵀ) l k‖ ^ 2 =
      ∑ l ∈ Finset.univ.erase (τ.symm k), q l * ‖(Hbar * Wᵀ) l (τ.symm k)‖ ^ 2 := by
    refine Finset.sum_bij (fun l _ ↦ τ.symm l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_erase] at hl ⊢
      exact ⟨τ.symm.injective.ne hl.1, Finset.mem_univ _⟩
    · intro l₁ _ l₂ _ h
      exact τ.symm.injective h
    · intro m hm
      rw [Finset.mem_erase] at hm
      refine ⟨τ m, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, τ.symm_apply_apply m⟩
      intro hsym
      apply hm.1
      rw [← τ.symm_apply_apply m, hsym]
    · intro l _
      rw [permMatrix_transpose_mulVec_apply, hprod l k]
  rw [hsum]

/-- Weighted sum rate is invariant under simultaneous UE permutation of weights, channels,
beamformers, and powers. -/
theorem weightedSumRate_perm_invariant {K Nt : ℕ} (τ : Equiv.Perm (Fin K))
    (α : Fin K → ℝ) (ϑ : ℝ) (Hbar W : Matrix (Fin K) (Fin Nt) ℂ) (q : Fin K → ℝ) :
    weightedSumRate (α ∘ τ.symm) ϑ ((τ.permMatrix ℂ)ᵀ * Hbar) ((τ.permMatrix ℂ)ᵀ * W)
      ((τ.permMatrix ℝ)ᵀ *ᵥ q) =
    weightedSumRate α ϑ Hbar W q := by
  simp only [weightedSumRate, Function.comp_apply, uplinkSinr_perm_equivariant]
  exact Equiv.sum_comp τ.symm (fun k ↦ α k * finiteBlocklengthRate ϑ (uplinkSinr Hbar W q k))

/-- Canonical block index `(c, k) ↦ c * K + k` embedding `Fin 5 × Fin K` into `Fin (5 * K)`,
representing `x = [q; φ; ϕ; ψ; θ] ∈ ℝ^{5K}`. -/
@[expose] def blockIdx {K : ℕ} (c : Fin 5) (k : Fin K) : Fin (5 * K) :=
  ⟨c.1 * K + k.1, by
    have hc : c.1 ≤ 4 := Nat.lt_succ_iff.mp c.2
    have hmul : c.1 * K ≤ 4 * K := Nat.mul_le_mul_right K hc
    omega⟩

lemma blockIdx_injective {K : ℕ} {c₁ c₂ : Fin 5} {k₁ k₂ : Fin K}
    (h : blockIdx c₁ k₁ = blockIdx c₂ k₂) : c₁ = c₂ ∧ k₁ = k₂ := by
  have hval : c₁.1 * K + k₁.1 = c₂.1 * K + k₂.1 := congrArg Fin.val h
  have hk₁ : k₁.1 < K := k₁.2
  have hk₂ : k₂.1 < K := k₂.2
  have hc : c₁.1 = c₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (c₁.1 + 1) * K ≤ c₂.1 * K := Nat.mul_le_mul_right K hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (c₂.1 + 1) * K ≤ c₁.1 * K := Nat.mul_le_mul_right K hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  have hk : k₁.1 = k₂.1 := by
    rw [hc] at hval
    omega
  exact ⟨Fin.ext hc, Fin.ext hk⟩

/-- Extract block `c : Fin 5` (`0 = q`, `1 = φ`, `2 = ϕ`, `3 = ψ`, `4 = θ`) from
`x : Fin (5 * K) → ℝ`. -/
@[expose] def extractBlock {K : ℕ} (c : Fin 5) (x : Fin (5 * K) → ℝ) : Fin K → ℝ :=
  fun k ↦ x (blockIdx c k)

@[simp]
lemma blockIdx_val {K : ℕ} (c : Fin 5) (k : Fin K) :
    (blockIdx c k).1 = c.1 * K + k.1 := rfl

@[simp]
lemma extractBlock_apply {K : ℕ} (c : Fin 5) (x : Fin (5 * K) → ℝ) (k : Fin K) :
    extractBlock c x k = x (blockIdx c k) := rfl

/-- Decoupled convex constraint set `\mathcal{C}_1` (`ν₃ ≤ φ_k`, `ϕ_k ≤ γ̃_k`,
`V(ν₃) ≤ ψ_k ≤ V(γ̃_k)`, `∑ q_k ≤ P`, `0 ≤ q_k`) of the reformulated WSRMax problem. -/
@[expose] def IsDecoupledConvexFeasible {K : ℕ} (ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (x : Fin (5 * K) → ℝ) : Prop :=
  let q := extractBlock 0 x
  let varphi := extractBlock 1 x
  let phi := extractBlock 2 x
  let psi := extractBlock 3 x
  (∀ k : Fin K, ν3 ≤ varphi k) ∧
  (∀ k : Fin K, phi k ≤ γTilde k) ∧
  (∀ k : Fin K, channelDispersion ν3 ≤ psi k) ∧
  (∀ k : Fin K, psi k ≤ channelDispersion (γTilde k)) ∧
  (∑ k : Fin K, q k ≤ P) ∧
  (∀ k : Fin K, 0 ≤ q k)

/-- Coupled/non-convex constraint set `\mathcal{C}_2` (`φ_k ≤ γ←_k ≤ ϕ_k`, `V(ϕ_k) ≤ ψ_k`,
`√ψ_k ≤ θ_k`) of the reformulated WSRMax problem. -/
@[expose] noncomputable def IsCoupledFeasible {K Nt : ℕ} (Hbar W : Matrix (Fin K) (Fin Nt) ℂ)
    (x : Fin (5 * K) → ℝ) : Prop :=
  let q := extractBlock 0 x
  let varphi := extractBlock 1 x
  let phi := extractBlock 2 x
  let psi := extractBlock 3 x
  let theta := extractBlock 4 x
  (∀ k : Fin K, varphi k ≤ uplinkSinr Hbar W q k) ∧
  (∀ k : Fin K, uplinkSinr Hbar W q k ≤ phi k) ∧
  (∀ k : Fin K, channelDispersion (phi k) ≤ psi k) ∧
  (∀ k : Fin K, Real.sqrt (psi k) ≤ theta k)

/-- Coordinatewise box and budget POCS projection enforcing the decoupled convex constraints:
clamps `q` to `[0, ∞)` and projects onto `∑ q_k ≤ P`, clamps `φ_k` to `[ν₃, ∞)`, clamps `ϕ_k` to
`(-∞, γ̃_k]`, and clamps `ψ_k` to `[V(ν₃), V(γ̃_k)]`. -/
@[expose] noncomputable def projectWsrMaxDecoupled {K : ℕ} (ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (x : Fin (5 * K) → ℝ) : Fin (5 * K) → ℝ :=
  let qNonneg : Fin K → ℝ := fun k ↦ max (extractBlock 0 x k) 0
  let qProj : Fin K → ℝ := pocsHalfspaceProj (fun _ ↦ 1) P qNonneg
  fun i ↦
    let c : Fin 5 := ⟨i.1 / K, Nat.div_lt_of_lt_mul (by omega)⟩
    let k : Fin K := ⟨i.1 % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro hK
      rw [hK, mul_zero] at i
      exact Fin.elim0 i))⟩
    if c = 0 then qProj k
    else if c = 1 then max (extractBlock 1 x k) ν3
    else if c = 2 then min (extractBlock 2 x k) (γTilde k)
    else if c = 3 then min (max (extractBlock 3 x k) (channelDispersion ν3))
      (channelDispersion (γTilde k))
    else extractBlock 4 x k

lemma projectWsrMaxDecoupled_blockIdx {K : ℕ} (ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (x : Fin (5 * K) → ℝ) (c : Fin 5) (k : Fin K) :
    projectWsrMaxDecoupled ν3 γTilde P x (blockIdx c k) =
      if c = 0 then pocsHalfspaceProj (fun _ ↦ 1) P (fun j ↦ max (extractBlock 0 x j) 0) k
      else if c = 1 then max (extractBlock 1 x k) ν3
      else if c = 2 then min (extractBlock 2 x k) (γTilde k)
      else if c = 3 then min (max (extractBlock 3 x k) (channelDispersion ν3))
        (channelDispersion (γTilde k))
      else extractBlock 4 x k := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0] at k; exact Fin.elim0 k)
  have hc_eq : (⟨(c.1 * K + k.1) / K, Nat.div_lt_of_lt_mul (by
      have hc : c.1 ≤ 4 := Nat.lt_succ_iff.mp c.2
      have hmul : c.1 * K ≤ 4 * K := Nat.mul_le_mul_right K hc
      omega)⟩ : Fin 5) = c := by
    ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.2, zero_add]
  have hk_eq : (⟨(c.1 * K + k.1) % K, Nat.mod_lt _ hK⟩ : Fin K) = k := by
    ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  dsimp only [projectWsrMaxDecoupled, blockIdx]
  rw [hc_eq, hk_eq]

/-- Whenever `V(ν₃) ≤ V(γ̃_k)` for all `k`, `projectWsrMaxDecoupled` produces a point satisfying
the decoupled upper/lower box constraints and the total power budget constraint `∑ q_k ≤ P`. -/
theorem projectWsrMaxDecoupled_box_and_budget_feasible {K : ℕ} [NeZero K] {ν3 : ℝ}
    {γTilde : Fin K → ℝ} {P : ℝ}
    (hV : ∀ k : Fin K, channelDispersion ν3 ≤ channelDispersion (γTilde k))
    (x : Fin (5 * K) → ℝ) :
    let y := projectWsrMaxDecoupled ν3 γTilde P x
    (∀ k : Fin K, ν3 ≤ extractBlock 1 y k) ∧
    (∀ k : Fin K, extractBlock 2 y k ≤ γTilde k) ∧
    (∀ k : Fin K, channelDispersion ν3 ≤ extractBlock 3 y k) ∧
    (∀ k : Fin K, extractBlock 3 y k ≤ channelDispersion (γTilde k)) ∧
    (∑ k : Fin K, extractBlock 0 y k ≤ P) := by
  have h1 : (fun _ : Fin K ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    exact one_ne_zero (congr_fun h0 ⟨0, NeZero.pos K⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp [extractBlock, projectWsrMaxDecoupled_blockIdx]
  · intro k
    simp [extractBlock, projectWsrMaxDecoupled_blockIdx]
  · intro k
    simp [extractBlock, projectWsrMaxDecoupled_blockIdx, hV k]
  · intro k
    simp [extractBlock, projectWsrMaxDecoupled_blockIdx]
  · have hq : extractBlock 0 (projectWsrMaxDecoupled ν3 γTilde P x) =
        pocsHalfspaceProj (fun _ ↦ 1) P (fun j ↦ max (extractBlock 0 x j) 0) := by
      ext k
      simp [extractBlock, projectWsrMaxDecoupled_blockIdx]
    rw [hq]
    have hfeas := pocsHalfspaceProj_feasible h1 P (fun k ↦ max (extractBlock 0 x k) 0)
    simpa [dotProduct] using hfeas

/-- Sharp necessary-and-sufficient condition for single-pass POCS `projectWsrMaxDecoupled` to
satisfy all six constraints of `IsDecoupledConvexFeasible` (in particular `0 ≤ q_k`). -/
theorem projectWsrMaxDecoupled_isDecoupledConvexFeasible_iff {K : ℕ} [NeZero K] {ν3 : ℝ}
    {γTilde : Fin K → ℝ} {P : ℝ}
    (hV : ∀ k : Fin K, channelDispersion ν3 ≤ channelDispersion (γTilde k))
    (x : Fin (5 * K) → ℝ) :
    IsDecoupledConvexFeasible ν3 γTilde P (projectWsrMaxDecoupled ν3 γTilde P x) ↔
      (∑ k : Fin K, max (extractBlock 0 x k) 0 ≤ P) ∨
        (∀ k : Fin K,
          (∑ j : Fin K, max (extractBlock 0 x j) 0 - P) / (K : ℝ) ≤
            max (extractBlock 0 x k) 0) := by
  have hfive := projectWsrMaxDecoupled_box_and_budget_feasible hV (P := P) x
  dsimp only at hfive
  have hq :
      extractBlock 0 (projectWsrMaxDecoupled ν3 γTilde P x) =
        pocsHalfspaceProj (fun _ ↦ 1) P (fun j ↦ max (extractBlock 0 x j) 0) := by
    ext k
    simp [extractBlock, projectWsrMaxDecoupled_blockIdx]
  set q0 : Fin K → ℝ := fun j ↦ max (extractBlock 0 x j) 0
  have hnonneg_iff :
      (∀ k : Fin K, 0 ≤ extractBlock 0 (projectWsrMaxDecoupled ν3 γTilde P x) k) ↔
        (∑ k : Fin K, q0 k ≤ P) ∨
          (∀ k : Fin K, (∑ j : Fin K, q0 j - P) / (K : ℝ) ≤ q0 k) := by
    rw [hq]
    by_cases hS : ∑ j : Fin K, q0 j ≤ P
    · constructor
      · intro _
        exact Or.inl hS
      · intro _ k
        simp only [pocsHalfspaceProj_sumUpper, hS, ↓reduceIte]
        exact le_max_right _ _
    · constructor
      · intro hpos
        refine Or.inr fun k ↦ ?_
        have hk := hpos k
        simp only [pocsHalfspaceProj_sumUpper, hS, ↓reduceIte] at hk
        linarith [show (P - ∑ i : Fin K, q0 i) / (K : ℝ) =
            -((∑ i : Fin K, q0 i - P) / (K : ℝ)) by ring]
      · rintro (hbad | hcond) k
        · exact absurd hbad hS
        · simp only [pocsHalfspaceProj_sumUpper, hS, ↓reduceIte]
          have hk := hcond k
          linarith [show (P - ∑ i : Fin K, q0 i) / (K : ℝ) =
              -((∑ i : Fin K, q0 i - P) / (K : ℝ)) by ring]
  constructor
  · intro hfeas
    exact hnonneg_iff.mp hfeas.2.2.2.2.2
  · intro hcond
    exact ⟨hfive.1, hfive.2.1, hfive.2.2.1, hfive.2.2.2.1, hfive.2.2.2.2,
      hnonneg_iff.mpr hcond⟩

/-- Counterexample showing that single-pass POCS (`0 ≤ q_k` clamping followed by `∑ q_k ≤ P`
half-space projection) does not in general satisfy `IsDecoupledConvexFeasible`: for `K = 2`,
`P = 1`, and `q = (4, 0)`, the projected second coordinate is `-3 / 2 < 0`. -/
theorem counterexample_single_pass_pocs_not_feasible :
    let γTilde : Fin 2 → ℝ := fun _ ↦ 1
    let x : Fin (5 * 2) → ℝ := fun i ↦ if i.1 = 0 then 4 else 0
    ¬ IsDecoupledConvexFeasible 0 γTilde 1 (projectWsrMaxDecoupled 0 γTilde 1 x) := by
  intro γTilde x hfeas
  have hq1 : 0 ≤ extractBlock 0 (projectWsrMaxDecoupled 0 γTilde 1 x) 1 := hfeas.2.2.2.2.2 1
  have hq0_eq : (fun j : Fin 2 ↦ max (x (blockIdx 0 j)) 0) = fun j ↦ if j = 0 then 4 else 0 := by
    ext j
    fin_cases j <;> simp [x, blockIdx]
  have hval : extractBlock 0 (projectWsrMaxDecoupled 0 γTilde 1 x) 1 = (-3 / 2 : ℝ) := by
    simp only [extractBlock_apply, projectWsrMaxDecoupled_blockIdx, ↓reduceIte]
    rw [hq0_eq, pocsHalfspaceProj_sumUpper]
    have hsum : (∑ i : Fin 2, (if i = 0 then (4 : ℝ) else 0)) = 4 := by
      simp
    rw [hsum]
    norm_num
  rw [hval] at hq1
  norm_num at hq1

/-- Counterexample showing that reversing the single-pass POCS order (`∑ q_k ≤ P` half-space
projection followed by `0 ≤ q_k` clamping) also fails feasibility: for `K = 2`, `P = 1`, and
`q = (4, -2)`, the clamped vector `(7 / 2, 0)` violates `∑ q_k ≤ 1`. -/
theorem counterexample_sum_then_clamp_pocs_not_feasible :
    let q : Fin 2 → ℝ := fun k ↦ if k = 0 then 4 else -2
    let qProj : Fin 2 → ℝ := fun k ↦ max (pocsHalfspaceProj (fun _ ↦ 1) 1 q k) 0
    ¬ (∑ k : Fin 2, qProj k ≤ 1) := by
  intro q qProj hle
  have hsum : ∑ k : Fin 2, q k = 2 := by
    simp [q, Fin.sum_univ_two]
    norm_num
  have h0 : qProj 0 = (7 / 2 : ℝ) := by
    dsimp [qProj]
    rw [pocsHalfspaceProj_sumUpper, hsum]
    simp [q]
    norm_num
  have h1 : qProj 1 = 0 := by
    dsimp [qProj]
    rw [pocsHalfspaceProj_sumUpper, hsum]
    simp [q]
    norm_num
  have htotal : ∑ k : Fin 2, qProj k = (7 / 2 : ℝ) := by
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  rw [htotal] at hle
  norm_num at hle

/-- Non-vacuity witness: `IsDecoupledConvexFeasible` and `IsCoupledFeasible` are jointly
satisfiable and `normSq_mmseBeamformer_eq_one` is non-vacuous. -/
private example :
    let Hbar : Matrix (Fin 1) (Fin 1) ℂ := 1
    let W : Matrix (Fin 1) (Fin 1) ℂ := 1
    let γTilde : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin (5 * 1) → ℝ := fun i ↦
      if i.1 = 0 then 1
      else if i.1 = 1 then 1
      else if i.1 = 2 then 1
      else if i.1 = 3 then channelDispersion 1
      else Real.sqrt (channelDispersion 1)
    IsDecoupledConvexFeasible 0 γTilde 1 x ∧
      IsCoupledFeasible Hbar W x ∧
      ∑ m : Fin 1, ‖mmseBeamformer Hbar (extractBlock 0 x) 0 m‖ ^ 2 = 1 := by
  intro Hbar W γTilde x
  have hx0 : x (blockIdx 0 0) = 1 := by simp [x, blockIdx]
  have hx1 : x (blockIdx 1 0) = 1 := by simp [x, blockIdx]
  have hx2 : x (blockIdx 2 0) = 1 := by simp [x, blockIdx]
  have hx3 : x (blockIdx 3 0) = channelDispersion 1 := by simp [x, blockIdx]
  have hx4 : x (blockIdx 4 0) = Real.sqrt (channelDispersion 1) := by simp [x, blockIdx]
  have hsinr : uplinkSinr Hbar W (extractBlock 0 x) 0 = 1 := by
    simp [uplinkSinr, hx0, Hbar, W]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k; simp [hx1]
    · intro k; fin_cases k; simp [hx2, γTilde]
    · intro k; fin_cases k; simp [hx3, channelDispersion]; norm_num
    · intro k; fin_cases k; simp [hx3, γTilde]
    · simp [hx0]
    · intro k; fin_cases k; simp [hx0]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k; simp [hx1, hsinr]
    · intro k; fin_cases k; simp [hx2, hsinr]
    · intro k; fin_cases k; simp [hx2, hx3]
    · intro k; fin_cases k; simp [hx3, hx4]
  · refine normSq_mmseBeamformer_eq_one Hbar (fun k ↦ by fin_cases k; simp [hx0]) ?_
    intro hzero
    have h00 := congr_fun hzero 0
    simp [Hbar] at h00

end Papers.arxiv_2201_08994
