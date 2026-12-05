module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng
   Mu, Xiaojun Jing, Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC
   Systems: MSE Lower Bound and DoF Completion", arXiv:2203.06409 (v1),
   https://arxiv.org/abs/2203.06409. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2203_06409.SystemModel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MMSE Waveform Designs via DoF Completion

Formalization of Section V (MMSE Waveform Designs via DoF completion) of Yuanhao Cui, Fan Liu,
Weijie Yuan, Junsheng Mu, Xiaojun Jing, and Derrick Wing Kwan Ng, "Optimal Precoding Design for
Monostatic ISAC Systems: MSE Lower Bound and DoF Completion" (`arXiv:2203.06409v1`), in Lean with
standard axioms.

## Main declarations

* **Non-convex precoder optimization**: `totalAugmentedCov`, `posSemidef_totalAugmentedCov`,
  `IsPrecoderFeasible`.
* **Semidefinite relaxation (SDR)**: `sdrTotalCov`, `posSemidef_sdrTotalCov`,
  `sdrUserSinrConstraint`, `IsSdrFeasible`, `sinr_ge_iff_trace_ge`, `precoderToSdrCov`,
  `precoderFeasible_to_sdrFeasible`, `precoderFeasible_to_sdrFeasible_of_lt`,
  `precoderFeasible_to_sdrFeasible_sub`.
* **Constructive rank-one recovery and zero relaxation gap**: `sdrQuadForm`,
  `sdrQuadForm_eq_re_dotProduct`, `sdrQuadForm_nonneg`, `sdrQuadForm_pos_of_feasible`,
  `reconstructedUserBeamformer`, `reconstructedCommPrecoder`, `reconstructedRankOne_posSemidef_le`,
  `rank_reconstructedRankOne_eq_one`, `reconstructedSignalPower_eq`,
  `reconstructedInterferencePower_le`, `reconstructed_sinr_ge`, `reconstructedResidualCov`,
  `posSemidef_reconstructedResidualCov`, `reconstructedAuxPrecoder`,
  `reconstructedAuxPrecoder_mul_conjTranspose`, `reconstructed_totalCov_eq`,
  `reconstructed_precoderFeasible`, `reconstructed_normalizedMse_eq`,
  `reconstructed_sensingMse_eq`, `reconstructed_sdr_global_optimal`,
  `reconstructed_sdr_global_optimal_of_lt`, `reconstructed_sdr_global_optimal_sub`, and
  `reconstructedResidualCov_eq_tail_of_rank_one`.

## Source correspondence

Corresponds to Section V (`arXiv:2203.06409v1`, Eqs. 24-31):
* Eqs. (24)-(26): `totalAugmentedCov`, `IsPrecoderFeasible`.
* Eqs. (27)-(29): `sdrTotalCov`, `sdrUserSinrConstraint` (with `Q_j` inside the interference sum
  over `j ≠ k`), `IsSdrFeasible`, `sinr_ge_iff_trace_ge`, `precoderFeasible_to_sdrFeasible`.
* Eq. (30): `sdrQuadForm`, `reconstructedUserBeamformer`, `reconstructedCommPrecoder`,
  `reconstructedRankOne_posSemidef_le`, `rank_reconstructedRankOne_eq_one`,
  `reconstructedSignalPower_eq`, `reconstructedInterferencePower_le`, `reconstructed_sinr_ge`.
* Eq. (31): `reconstructedResidualCov` (`sdrTotalCov Q - P * Pᴴ`, generalizing Eq. 31 beyond
  rank-1 SDR optima), `posSemidef_reconstructedResidualCov`, `reconstructedAuxPrecoder`,
  `reconstructedAuxPrecoder_mul_conjTranspose`, `reconstructed_totalCov_eq`,
  `reconstructed_precoderFeasible`, `reconstructed_normalizedMse_eq`,
  `reconstructed_sensingMse_eq`, `reconstructed_sdr_global_optimal`,
  `reconstructedResidualCov_eq_tail_of_rank_one`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06409

open scoped Matrix MatrixOrder ComplexOrder

private lemma userSinr_eq {K N_T : Nat} (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (noiseVar : Real) :
    userSinr h k P noiseVar = userSignalPower h k P / (userInterferencePower h k P + noiseVar) :=
  rfl

/-! ### 1. Non-Convex Precoder Feasibility and Augmented Covariance -/

section PrecoderOptimization

/-- Total augmented transmit covariance matrix `R_P̂ = P * Pᴴ + P_A * P_Aᴴ` combining the
communication precoder `P` and auxiliary sensing precoder `P_A`. -/
def totalAugmentedCov {N_T K M : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin M) Complex) : Matrix (Fin N_T) (Fin N_T) Complex :=
  P * Pᴴ + P_A * P_Aᴴ

/-- Definitional expansion of `totalAugmentedCov`. -/
theorem totalAugmentedCov_def {N_T K M : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin M) Complex) :
    totalAugmentedCov P P_A = P * Pᴴ + P_A * P_Aᴴ :=
  rfl

/-- Positive semidefiniteness of the total augmented transmit covariance `P * Pᴴ + P_A * P_Aᴴ`. -/
theorem posSemidef_totalAugmentedCov {N_T K M : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin M) Complex) :
    (totalAugmentedCov P P_A).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose P).add
    (Matrix.posSemidef_self_mul_conjTranspose P_A)

/-- Feasibility predicate for the joint communication-sensing precoder optimization problem:
every communication user `k` achieves SINR at least `γ_0` under noise variance `δ_C_sq`, and the
total transmit power `Re(Tr(P * Pᴴ + P_A * P_Aᴴ))` does not exceed `P_T`. -/
noncomputable def IsPrecoderFeasible {N_T K M : Nat}
    (h : Fin K → Fin N_T → Complex) (γ_0 δ_C_sq P_T : Real)
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin M) Complex) : Prop :=
  (∀ k : Fin K, γ_0 ≤ userSinr h k P δ_C_sq) ∧
    Complex.re ((totalAugmentedCov P P_A).trace) ≤ P_T

/-- Definitional characterization of `IsPrecoderFeasible`. -/
theorem isPrecoderFeasible_def {N_T K M : Nat}
    (h : Fin K → Fin N_T → Complex) (γ_0 δ_C_sq P_T : Real)
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin M) Complex) :
    IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A ↔
      (∀ k : Fin K, γ_0 ≤ userSinr h k P δ_C_sq) ∧
        Complex.re ((totalAugmentedCov P P_A).trace) ≤ P_T :=
  Iff.rfl

end PrecoderOptimization

/-! ### 2. Semidefinite Relaxation (SDR) Formulation -/

section SemidefiniteRelaxation

/-- Total SDR transmit covariance `∑ k : Fin N_T, Q k`. -/
def sdrTotalCov {N_T : Nat} (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) :
    Matrix (Fin N_T) (Fin N_T) Complex :=
  ∑ k : Fin N_T, Q k

/-- Definitional expansion of `sdrTotalCov`. -/
theorem sdrTotalCov_def {N_T : Nat} (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) :
    sdrTotalCov Q = ∑ k : Fin N_T, Q k :=
  rfl

/-- If each matrix `Q k` is positive semidefinite, then `sdrTotalCov Q` is positive
semidefinite. -/
theorem posSemidef_sdrTotalCov {N_T : Nat} {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ k : Fin N_T, (Q k).PosSemidef) : (sdrTotalCov Q).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ hQ k

/-- Linearized semidefinite relaxation (SDR) SINR constraint for communication user `k`:
`γ_0 * (∑ j ≠ k, Re(Tr(H_k Q_j)) + δ_C_sq) ≤ Re(Tr(H_k Q_k))`, where `H_k = rankOneOuter (h k)`
and `Q_j` is indexed via `Fin.castLE hK`. -/
noncomputable def sdrUserSinrConstraint {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T) (γ_0 δ_C_sq : Real)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) (k : Fin K) : Prop :=
  γ_0 * (∑ j ∈ Finset.univ.erase k,
    Complex.re ((rankOneOuter (h k) * Q (j.castLE hK)).trace) + δ_C_sq) ≤
    Complex.re ((rankOneOuter (h k) * Q (k.castLE hK)).trace)

/-- Definitional expansion of `sdrUserSinrConstraint`. -/
theorem sdrUserSinrConstraint_def {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T) (γ_0 δ_C_sq : Real)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) (k : Fin K) :
    sdrUserSinrConstraint h hK γ_0 δ_C_sq Q k ↔
      γ_0 * (∑ j ∈ Finset.univ.erase k,
        Complex.re ((rankOneOuter (h k) * Q (j.castLE hK)).trace) + δ_C_sq) ≤
        Complex.re ((rankOneOuter (h k) * Q (k.castLE hK)).trace) :=
  Iff.rfl

/-- Feasibility predicate for the semidefinite relaxation (SDR) problem: every `Q k` is positive
semidefinite, every user `k : Fin K` satisfies `sdrUserSinrConstraint`, and the total transmit power
`Re(Tr(sdrTotalCov Q))` does not exceed `P_T`. -/
noncomputable def IsSdrFeasible {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T) (γ_0 δ_C_sq P_T : Real)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) : Prop :=
  (∀ k : Fin N_T, (Q k).PosSemidef) ∧
    (∀ k : Fin K, sdrUserSinrConstraint h hK γ_0 δ_C_sq Q k) ∧
    Complex.re ((sdrTotalCov Q).trace) ≤ P_T

/-- Definitional characterization of `IsSdrFeasible`. -/
theorem isSdrFeasible_def {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T) (γ_0 δ_C_sq P_T : Real)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) :
    IsSdrFeasible h hK γ_0 δ_C_sq P_T Q ↔
      (∀ k : Fin N_T, (Q k).PosSemidef) ∧
        (∀ k : Fin K, sdrUserSinrConstraint h hK γ_0 δ_C_sq Q k) ∧
        Complex.re ((sdrTotalCov Q).trace) ≤ P_T :=
  Iff.rfl

/-- Exact equivalence between the fractional per-user SINR constraint `γ_0 ≤ userSinr h k P δ_C_sq`
and the linearized matrix-trace inequality in terms of the rank-one column outer products
`Q_j = p_j * p_jᴴ` when `0 < δ_C_sq`. -/
theorem sinr_ge_iff_trace_ge {N_T K : Nat} (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (γ_0 : Real) {δ_C_sq : Real} (hδ : 0 < δ_C_sq) :
    γ_0 ≤ userSinr h k P δ_C_sq ↔
      γ_0 * (∑ j ∈ Finset.univ.erase k,
        Complex.re ((rankOneOuter (h k) *
          (Matrix.replicateCol (Fin 1) (Matrix.col P j) *
            (Matrix.replicateCol (Fin 1) (Matrix.col P j))ᴴ)).trace) + δ_C_sq) ≤
        Complex.re ((rankOneOuter (h k) *
          (Matrix.replicateCol (Fin 1) (Matrix.col P k) *
            (Matrix.replicateCol (Fin 1) (Matrix.col P k))ᴴ)).trace) := by
  have hden : 0 < userInterferencePower h k P + δ_C_sq :=
    add_pos_of_nonneg_of_pos (userInterferencePower_nonneg h k P) hδ
  have hint :
      userInterferencePower h k P =
        ∑ j ∈ Finset.univ.erase k,
          Complex.re ((rankOneOuter (h k) *
            (Matrix.replicateCol (Fin 1) (Matrix.col P j) *
              (Matrix.replicateCol (Fin 1) (Matrix.col P j))ᴴ)).trace) := by
    rw [userInterferencePower_eq_re_trace_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← rankOneOuter_eq_replicateCol_mul_conjTranspose]
  rw [userSinr_eq, le_div_iff₀ hden, ← userSignalPower_eq_re_trace, ← hint]

/-- Explicit lifting of a precoder pair `(P, P_A)` to an `N_T`-tuple of `N_T × N_T` covariance
matrices: the first `K` matrices are the rank-one communication outer products `p_k * p_kᴴ`, and
the `K`-th matrix (when `K < N_T`) absorbs `P_A * P_Aᴴ`. -/
noncomputable def precoderToSdrCov {N_T K M : Nat} (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin M) Complex) : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex :=
  fun i ↦
    (if hi : i.val < K then rankOneOuter (Matrix.col P ⟨i.val, hi⟩) else 0) +
      (if i.val = K then P_A * P_Aᴴ else 0)

private lemma precoderToSdrCov_castLE {N_T K M : Nat} (hK : K ≤ N_T)
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin M) Complex) (k : Fin K) :
    precoderToSdrCov P P_A (k.castLE hK) = rankOneOuter (Matrix.col P k) := by
  have hk : (k.castLE hK).val < K := k.isLt
  have hne : (k.castLE hK).val ≠ K := Nat.ne_of_lt hk
  change (if hi : (k.castLE hK).val < K then
      rankOneOuter (Matrix.col P ⟨(k.castLE hK).val, hi⟩) else 0) +
    (if (k.castLE hK).val = K then P_A * P_Aᴴ else 0) = rankOneOuter (Matrix.col P k)
  split_ifs
  rw [add_zero]
  congr 1

private lemma sdrTotalCov_precoderToSdrCov_eq {N_T K M : Nat} (hK : K ≤ N_T)
    (P : Matrix (Fin N_T) (Fin K) Complex) (P_A : Matrix (Fin N_T) (Fin M) Complex)
    (hKM : K < N_T ∨ P_A * P_Aᴴ = 0) :
    sdrTotalCov (precoderToSdrCov P P_A) = totalAugmentedCov P P_A := by
  rw [sdrTotalCov_def]
  simp only [precoderToSdrCov, Finset.sum_add_distrib]
  have hcomm :
      (∑ x : Fin N_T, if hi : x.val < K then rankOneOuter (P.col ⟨x.val, hi⟩) else 0) =
        P * Pᴴ := by
    have hfilt :
        (∑ x : Fin N_T, if hi : x.val < K then rankOneOuter (P.col ⟨x.val, hi⟩) else 0) =
          ∑ x ∈ Finset.univ.filter (fun i : Fin N_T ↦ i.val < K),
            if hi : x.val < K then rankOneOuter (P.col ⟨x.val, hi⟩) else 0 := by
      refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
      by_contra hnot
      exact hx (by split_ifs; rfl)
    rw [hfilt, precoderCov_eq_sum_col]
    symm
    refine Finset.sum_bij (fun (k : Fin K) _ ↦ k.castLE hK)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hK h)
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    split_ifs with h1
    · rw [← rankOneOuter_eq_replicateCol_mul_conjTranspose]
      congr 1
    · exact (h1 k.isLt).elim
  have haux : (∑ x : Fin N_T, if x.val = K then P_A * P_Aᴴ else 0) = P_A * P_Aᴴ := by
    rcases hKM with hlt | hzero
    · let i0 : Fin N_T := ⟨K, hlt⟩
      have hcond : ∀ x : Fin N_T, (x.val = K) ↔ (x = i0) := fun x ↦ by simp [Fin.ext_iff, i0]
      simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hzero, ite_self, Finset.sum_const_zero]
  rw [hcomm, haux, totalAugmentedCov_def]

/-- Embedding of any feasible precoder pair `(P, P_A)` (when `K < N_T`, or more generally when
`K < N_T ∨ P_A * P_Aᴴ = 0`) into an SDR-feasible family `Q = precoderToSdrCov P P_A` with
identical total covariance, transmit power, and sensing MSE. -/
theorem precoderFeasible_to_sdrFeasible {N_T K M : Nat} (hK : K ≤ N_T)
    {h : Fin K → Fin N_T → Complex} {γ_0 δ_C_sq P_T : Real} (hδ : 0 < δ_C_sq)
    {P : Matrix (Fin N_T) (Fin K) Complex} {P_A : Matrix (Fin N_T) (Fin M) Complex}
    (hFeas : IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A) (hKM : K < N_T ∨ P_A * P_Aᴴ = 0) :
    IsSdrFeasible h hK γ_0 δ_C_sq P_T (precoderToSdrCov P P_A) ∧
      sdrTotalCov (precoderToSdrCov P P_A) = totalAugmentedCov P P_A ∧
      Complex.re ((sdrTotalCov (precoderToSdrCov P P_A)).trace) =
        Complex.re ((totalAugmentedCov P P_A).trace) ∧
      (∀ {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real},
        normalizedMse (sdrTotalCov (precoderToSdrCov P P_A)) R_gT δ_S =
          normalizedMse (totalAugmentedCov P P_A) R_gT δ_S) ∧
      (∀ {N_R : Nat} {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real},
        sensingMse N_R (sdrTotalCov (precoderToSdrCov P P_A)) R_gT δ_S =
          sensingMse N_R (totalAugmentedCov P P_A) R_gT δ_S) := by
  have hcov : sdrTotalCov (precoderToSdrCov P P_A) = totalAugmentedCov P P_A :=
    sdrTotalCov_precoderToSdrCov_eq hK P P_A hKM
  have hpsd : ∀ i : Fin N_T, (precoderToSdrCov P P_A i).PosSemidef := by
    intro i
    change ((if hi : i.val < K then rankOneOuter (Matrix.col P ⟨i.val, hi⟩) else 0) +
      (if i.val = K then P_A * P_Aᴴ else 0)).PosSemidef
    refine Matrix.PosSemidef.add ?_ ?_
    · split_ifs
      · exact posSemidef_rankOneOuter _
      · exact Matrix.PosSemidef.zero
    · split_ifs
      · exact Matrix.posSemidef_self_mul_conjTranspose P_A
      · exact Matrix.PosSemidef.zero
  have hsinr : ∀ k : Fin K, sdrUserSinrConstraint h hK γ_0 δ_C_sq (precoderToSdrCov P P_A) k := by
    intro k
    rw [sdrUserSinrConstraint_def]
    simp_rw [precoderToSdrCov_castLE hK]
    have hsinr0 := (sinr_ge_iff_trace_ge h k P γ_0 hδ).mp (hFeas.1 k)
    simp_rw [← rankOneOuter_eq_replicateCol_mul_conjTranspose] at hsinr0
    exact hsinr0
  have hpow : Complex.re ((sdrTotalCov (precoderToSdrCov P P_A)).trace) ≤ P_T := by
    rw [hcov]; exact hFeas.2
  refine ⟨⟨hpsd, hsinr, hpow⟩, hcov, by rw [hcov], ?_, ?_⟩
  · intro R_gT δ_S; rw [hcov]
  · intro N_R R_gT δ_S; rw [hcov]

/-- When `K < N_T`, any feasible precoder pair `(P, P_A)` across an arbitrary auxiliary column
dimension `M` maps to an SDR-feasible family with identical total covariance and sensing MSE. -/
theorem precoderFeasible_to_sdrFeasible_of_lt {N_T K M : Nat} (hK : K < N_T)
    {h : Fin K → Fin N_T → Complex} {γ_0 δ_C_sq P_T : Real} (hδ : 0 < δ_C_sq)
    {P : Matrix (Fin N_T) (Fin K) Complex} {P_A : Matrix (Fin N_T) (Fin M) Complex}
    (hFeas : IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A) :
    IsSdrFeasible h hK.le γ_0 δ_C_sq P_T (precoderToSdrCov P P_A) ∧
      sdrTotalCov (precoderToSdrCov P P_A) = totalAugmentedCov P P_A :=
  let hres := precoderFeasible_to_sdrFeasible hK.le hδ hFeas (Or.inl hK)
  ⟨hres.1, hres.2.1⟩

/-- For the canonical DoF-completion dimension `M = N_T - K` with `K ≤ N_T`, any feasible precoder
pair `(P, P_A)` maps to an SDR-feasible family with identical total covariance and sensing MSE. -/
theorem precoderFeasible_to_sdrFeasible_sub {N_T K : Nat} (hK : K ≤ N_T)
    {h : Fin K → Fin N_T → Complex} {γ_0 δ_C_sq P_T : Real} (hδ : 0 < δ_C_sq)
    {P : Matrix (Fin N_T) (Fin K) Complex} {P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex}
    (hFeas : IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A) :
    IsSdrFeasible h hK γ_0 δ_C_sq P_T (precoderToSdrCov P P_A) ∧
      sdrTotalCov (precoderToSdrCov P P_A) = totalAugmentedCov P P_A := by
  rcases lt_or_eq_of_le hK with hlt | rfl
  · exact precoderFeasible_to_sdrFeasible_of_lt hlt hδ hFeas
  · have hzero : P_A * P_Aᴴ = 0 := by ext i j; simp [Matrix.mul_apply]
    let hres := precoderFeasible_to_sdrFeasible le_rfl hδ hFeas (Or.inr hzero)
    exact ⟨hres.1, hres.2.1⟩

end SemidefiniteRelaxation

/-! ### 3. Constructive Rank-One Recovery and Global Optimality -/

section ConstructiveRecovery

/-- Quadratic trace form `Re(Tr((v * vᴴ) * Q))` associated with an SDR matrix `Q` and vector
`v`. -/
noncomputable def sdrQuadForm {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) : Real :=
  Complex.re ((rankOneOuter v * Q).trace)

/-- Definitional expansion of `sdrQuadForm`. -/
theorem sdrQuadForm_def {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) :
    sdrQuadForm Q v = Complex.re ((rankOneOuter v * Q).trace) :=
  rfl

private lemma trace_rankOneOuter_mul_eq_dotProduct {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) :
    (rankOneOuter v * Q).trace = star v ⬝ᵥ (Q *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneOuter_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Equivalence between `sdrQuadForm Q v` and the real part of the quadratic form `vᴴ Q v`. -/
theorem sdrQuadForm_eq_re_dotProduct {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) :
    sdrQuadForm Q v = Complex.re (star v ⬝ᵥ (Q *ᵥ v)) :=
  congrArg Complex.re (trace_rankOneOuter_mul_eq_dotProduct Q v)

/-- Nonnegativity of `sdrQuadForm Q v` for any positive semidefinite matrix `Q`. -/
theorem sdrQuadForm_nonneg {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.PosSemidef) (v : Fin N_T → Complex) :
    0 ≤ sdrQuadForm Q v := by
  rw [sdrQuadForm_eq_re_dotProduct]; exact hQ.re_dotProduct_nonneg v

/-- Strict positivity of `h_kᴴ Q_k h_k` for every communication user `k : Fin K` whenever `Q`
is SDR-feasible with `0 < γ_0` and `0 < δ_C_sq`. -/
theorem sdrQuadForm_pos_of_feasible {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq) (k : Fin K) :
    0 < sdrQuadForm (Q (k.castLE hK)) (h k) := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, sdrQuadForm (Q (j.castLE hK)) (h k) :=
    Finset.sum_nonneg fun j _ ↦ sdrQuadForm_nonneg (hFeas.1 (j.castLE hK)) (h k)
  have hcon := hFeas.2.1 k
  rw [sdrUserSinrConstraint_def] at hcon
  exact lt_of_lt_of_le (mul_pos hγ (add_pos_of_nonneg_of_pos hsum_nn hδ)) hcon

/-- Constructive rank-one communication beamformer `p_k = (h_kᴴ Q_k h_k)^(-1/2) * Q_k h_k`
recovered from an SDR covariance matrix `Q` and channel vector `v`. -/
noncomputable def reconstructedUserBeamformer {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) : Fin N_T → Complex :=
  (((Real.sqrt (sdrQuadForm Q v))⁻¹ : Real) : Complex) • (Q *ᵥ v)

/-- Definitional expansion of `reconstructedUserBeamformer`. -/
theorem reconstructedUserBeamformer_def {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex) :
    reconstructedUserBeamformer Q v =
      (((Real.sqrt (sdrQuadForm Q v))⁻¹ : Real) : Complex) • (Q *ᵥ v) :=
  rfl

/-- Reconstructed communication precoder matrix `P` whose `k`-th column is
`reconstructedUserBeamformer (Q (k.castLE hK)) (h k)`. -/
noncomputable def reconstructedCommPrecoder {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) : Matrix (Fin N_T) (Fin K) Complex :=
  Matrix.of fun i k ↦ reconstructedUserBeamformer (Q (k.castLE hK)) (h k) i

/-- Column evaluation of `reconstructedCommPrecoder`. -/
@[simp, grind =]
theorem col_reconstructedCommPrecoder {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) (k : Fin K) :
    Matrix.col (reconstructedCommPrecoder h hK Q) k =
      reconstructedUserBeamformer (Q (k.castLE hK)) (h k) :=
  rfl

private lemma star_dotProduct_eq {N_T : Nat} (x y : Fin N_T → Complex) :
    star (x ⬝ᵥ y) = star x ⬝ᵥ star y := by
  simp [dotProduct]

private lemma star_mulVec_eq {N_T : Nat} (A : Matrix (Fin N_T) (Fin N_T) Complex)
    (x : Fin N_T → Complex) : star (A *ᵥ x) = star x ᵥ* Aᴴ := by
  ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

private lemma dotProduct_mulVec_eq_re_of_isHermitian {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.IsHermitian) (z : Fin N_T → Complex) :
    star z ⬝ᵥ (Q *ᵥ z) = ((Complex.re (star z ⬝ᵥ (Q *ᵥ z)) : Real) : Complex) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have hstar : star (star z ⬝ᵥ (Q *ᵥ z)) = star z ⬝ᵥ (Q *ᵥ z) := by
      rw [star_dotProduct_eq, star_mulVec_eq, star_star, dotProduct_comm,
        ← Matrix.dotProduct_mulVec, hQ.eq]
    exact Complex.conj_eq_iff_im.mp hstar

private lemma cauchySchwarz_posSemidef {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.PosSemidef) (z v : Fin N_T → Complex) :
    ‖star z ⬝ᵥ (Q *ᵥ v)‖ ^ 2 ≤
      Complex.re (star z ⬝ᵥ (Q *ᵥ z)) * Complex.re (star v ⬝ᵥ (Q *ᵥ v)) := by
  let S : Matrix (Fin N_T) (Fin N_T) Complex := CFC.sqrt Q
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hbilin : ∀ x y : Fin N_T → Complex,
      star x ⬝ᵥ (Q *ᵥ y) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ y) := by
    intro x y; rw [← hSS, ← Matrix.mulVec_mulVec, star_mulVec_eq, hS.eq, Matrix.dotProduct_mulVec]
  let e := (WithLp.equiv 2 (Fin N_T → Complex)).symm
  let xz : EuclideanSpace Complex (Fin N_T) := e (S *ᵥ z)
  let xv : EuclideanSpace Complex (Fin N_T) := e (S *ᵥ v)
  have hinner : ∀ x y : Fin N_T → Complex,
      inner Complex (e (S *ᵥ x)) (e (S *ᵥ y)) = star x ⬝ᵥ (Q *ᵥ y) := by
    intro x y
    rw [hbilin x y, PiLp.inner_apply]
    simp only [e, RCLike.inner_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcs : ‖inner Complex xz xv‖ ^ 2 ≤ ‖xz‖ ^ 2 * ‖xv‖ ^ 2 := by
    have h2 : ‖inner Complex xz xv‖ ^ 2 ≤ (‖xz‖ * ‖xv‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := Complex) xz xv) 2
    simpa [mul_pow] using h2
  have hnorm_sq : ∀ x : Fin N_T → Complex,
      ‖(e (S *ᵥ x) : EuclideanSpace Complex (Fin N_T))‖ ^ 2 =
        Complex.re (star x ⬝ᵥ (Q *ᵥ x)) := by
    intro x
    let y : EuclideanSpace Complex (Fin N_T) := e (S *ᵥ x)
    have hnorm : ‖y‖ ^ 2 = ∑ i : Fin N_T, ‖y i‖ ^ 2 := EuclideanSpace.norm_sq_eq y
    change ‖y‖ ^ 2 = Complex.re (star x ⬝ᵥ (Q *ᵥ x))
    rw [hnorm, ← hinner x x, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [y, ← Complex.ofReal_pow]
  rw [hinner z v, hnorm_sq z, hnorm_sq v] at hcs
  exact hcs

private lemma dotProduct_rankOneOuter_mulVec {N_T : Nat} (u z : Fin N_T → Complex) :
    star z ⬝ᵥ (rankOneOuter u *ᵥ z) = ((‖star z ⬝ᵥ u‖ ^ 2 : Real) : Complex) := by
  have h1 : star z ⬝ᵥ (rankOneOuter u *ᵥ z) = (star z ⬝ᵥ u) * star (star z ⬝ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, rankOneOuter_apply, Pi.star_apply, star_sum,
      star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma reconstructedRankOne_posSemidef_aux {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.PosSemidef) (v : Fin N_T → Complex) :
    (Q - rankOneOuter (reconstructedUserBeamformer Q v)).PosSemidef := by
  let p := reconstructedUserBeamformer Q v
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ.isHermitian.sub (posSemidef_rankOneOuter p).isHermitian, fun z ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_eq_re_of_isHermitian hQ.isHermitian z,
    dotProduct_rankOneOuter_mulVec p z, ← Complex.ofReal_sub, Complex.nonneg_iff]
  refine ⟨sub_nonneg.mpr ?_, rfl⟩
  have hnorm_p : ‖star z ⬝ᵥ p‖ ^ 2 =
      ((Real.sqrt (sdrQuadForm Q v))⁻¹) ^ 2 * ‖star z ⬝ᵥ (Q *ᵥ v)‖ ^ 2 := by
    have hdot : star z ⬝ᵥ p =
        (((Real.sqrt (sdrQuadForm Q v))⁻¹ : Real) : Complex) * (star z ⬝ᵥ (Q *ᵥ v)) := by
      simp [p, reconstructedUserBeamformer, dotProduct_smul, smul_eq_mul]
    rw [hdot, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_p]
  rcases eq_or_lt_of_le (sdrQuadForm_nonneg hQ v) with h0 | hpos
  · rw [← h0, Real.sqrt_zero, inv_zero, zero_pow two_ne_zero, zero_mul]
    exact hQ.re_dotProduct_nonneg z
  · have hcs := cauchySchwarz_posSemidef hQ z v
    rw [← sdrQuadForm_eq_re_dotProduct Q v] at hcs
    have hinv_sq : ((Real.sqrt (sdrQuadForm Q v))⁻¹) ^ 2 = (sdrQuadForm Q v)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    rw [hinv_sq]
    calc
      (sdrQuadForm Q v)⁻¹ * ‖star z ⬝ᵥ (Q *ᵥ v)‖ ^ 2
          ≤ (sdrQuadForm Q v)⁻¹ * (Complex.re (star z ⬝ᵥ (Q *ᵥ z)) * sdrQuadForm Q v) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
      _ = Complex.re (star z ⬝ᵥ (Q *ᵥ z)) := by field_simp [hpos.ne']

/-- Positive semidefiniteness of `Q - p * pᴴ` for any positive semidefinite matrix `Q` and
vector `v` with `0 < sdrQuadForm Q v`. -/
theorem reconstructedRankOne_posSemidef_le {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.PosSemidef) (v : Fin N_T → Complex)
    (_hv : 0 < sdrQuadForm Q v) :
    (Q - rankOneOuter (reconstructedUserBeamformer Q v)).PosSemidef :=
  reconstructedRankOne_posSemidef_aux hQ v

private lemma re_dotProduct_reconstructedUserBeamformer {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex)
    (hnn : 0 ≤ sdrQuadForm Q v) :
    Complex.re (star v ⬝ᵥ reconstructedUserBeamformer Q v) = Real.sqrt (sdrQuadForm Q v) := by
  have hdot : star v ⬝ᵥ reconstructedUserBeamformer Q v =
      (((Real.sqrt (sdrQuadForm Q v))⁻¹ : Real) : Complex) * (star v ⬝ᵥ (Q *ᵥ v)) := by
    simp [reconstructedUserBeamformer, dotProduct_smul, smul_eq_mul]
  rw [hdot, Complex.re_ofReal_mul, ← sdrQuadForm_eq_re_dotProduct]
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · simp [← h0]
  · have hsq : Real.sqrt (sdrQuadForm Q v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc
      (Real.sqrt (sdrQuadForm Q v))⁻¹ * sdrQuadForm Q v
          = (Real.sqrt (sdrQuadForm Q v))⁻¹ *
              (Real.sqrt (sdrQuadForm Q v) * Real.sqrt (sdrQuadForm Q v)) := by
            rw [Real.mul_self_sqrt hnn]
      _ = Real.sqrt (sdrQuadForm Q v) := by field_simp [hsq]

private lemma dotProduct_reconstructedUserBeamformer_of_isHermitian {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.IsHermitian) (v : Fin N_T → Complex)
    (hnn : 0 ≤ sdrQuadForm Q v) :
    star v ⬝ᵥ reconstructedUserBeamformer Q v =
      ((Real.sqrt (sdrQuadForm Q v) : Real) : Complex) := by
  apply Complex.ext
  · simpa using re_dotProduct_reconstructedUserBeamformer Q v hnn
  · rw [reconstructedUserBeamformer, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_eq_re_of_isHermitian hQ v, ← Complex.ofReal_mul, Complex.ofReal_im]
    simp

private lemma rank_rankOneOuter_of_ne_zero {N_T : Nat} {u : Fin N_T → Complex} (hu : u ≠ 0) :
    (rankOneOuter u).rank = 1 := by
  rw [rankOneOuter_eq_replicateCol_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
  have hle : (Matrix.replicateCol (Fin 1) u).rank ≤ 1 := by
    simpa using Matrix.rank_le_width (Matrix.replicateCol (Fin 1) u)
  have hmem : u ∈ (Matrix.replicateCol (Fin 1) u).mulVecLin.range :=
    ⟨fun _ ↦ 1, by ext i; simp [Matrix.mulVec, dotProduct]⟩
  have hnt : Nontrivial ↥(Matrix.replicateCol (Fin 1) u).mulVecLin.range :=
    ⟨⟨⟨u, hmem⟩, 0, fun h ↦ hu (Subtype.ext_iff.mp h)⟩⟩
  have hpos : 0 < (Matrix.replicateCol (Fin 1) u).rank := Module.finrank_pos_iff.mpr hnt
  omega

/-- The outer product of `reconstructedUserBeamformer Q v` has matrix rank `1` whenever
`0 < sdrQuadForm Q v`. -/
theorem rank_reconstructedRankOne_eq_one {N_T : Nat}
    (Q : Matrix (Fin N_T) (Fin N_T) Complex) (v : Fin N_T → Complex)
    (hv : 0 < sdrQuadForm Q v) :
    (rankOneOuter (reconstructedUserBeamformer Q v)).rank = 1 := by
  refine rank_rankOneOuter_of_ne_zero fun hzero ↦ ?_
  have hre := re_dotProduct_reconstructedUserBeamformer Q v hv.le
  rw [hzero, dotProduct_zero, Complex.zero_re] at hre
  exact (Real.sqrt_pos.mpr hv).ne hre

/-- Exact signal power preservation: for every user `k : Fin K`, the desired signal power under
`reconstructedCommPrecoder h hK Q` equals `Re(Tr(H_k Q_k))`. -/
theorem reconstructedSignalPower_eq {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ k : Fin K, (Q (k.castLE hK)).PosSemidef) (k : Fin K) :
    userSignalPower h k (reconstructedCommPrecoder h hK Q) =
      Complex.re ((rankOneOuter (h k) * Q (k.castLE hK)).trace) := by
  rw [userSignalPower_eq_normSq_dotProduct, col_reconstructedCommPrecoder,
    dotProduct_reconstructedUserBeamformer_of_isHermitian (hQ k).isHermitian (h k)
      (sdrQuadForm_nonneg (hQ k) (h k)),
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sdrQuadForm_nonneg (hQ k) (h k)), sdrQuadForm_def]

/-- Interference non-increase: for every user `k : Fin K`, the multi-user interference power under
`reconstructedCommPrecoder h hK Q` is at most `∑ j ≠ k, Re(Tr(H_k Q_j))`. -/
theorem reconstructedInterferencePower_le {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ k : Fin K, (Q (k.castLE hK)).PosSemidef) (k : Fin K) :
    userInterferencePower h k (reconstructedCommPrecoder h hK Q) ≤
      ∑ j ∈ Finset.univ.erase k, Complex.re ((rankOneOuter (h k) * Q (j.castLE hK)).trace) := by
  rw [userInterferencePower_eq_re_trace_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [col_reconstructedCommPrecoder]
  have hquad : 0 ≤ sdrQuadForm
      (Q (j.castLE hK) - rankOneOuter (reconstructedUserBeamformer (Q (j.castLE hK)) (h j)))
      (h k) :=
    sdrQuadForm_nonneg (reconstructedRankOne_posSemidef_aux (hQ j) (h j)) (h k)
  rw [sdrQuadForm_def, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hquad
  exact hquad

/-- Automatic satisfaction of all per-user SINR constraints: for any SDR-feasible `Q` with
`0 ≤ γ_0` and `0 < δ_C_sq`, every user `k : Fin K` achieves `γ_0 ≤ userSinr h k P δ_C_sq`. -/
theorem reconstructed_sinr_ge {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 ≤ γ_0) (hδ : 0 < δ_C_sq) (k : Fin K) :
    γ_0 ≤ userSinr h k (reconstructedCommPrecoder h hK Q) δ_C_sq := by
  let P := reconstructedCommPrecoder h hK Q
  have hQ : ∀ j : Fin K, (Q (j.castLE hK)).PosSemidef := fun j ↦ hFeas.1 (j.castLE hK)
  have hden : 0 < userInterferencePower h k P + δ_C_sq :=
    add_pos_of_nonneg_of_pos (userInterferencePower_nonneg h k P) hδ
  rw [userSinr_eq, le_div_iff₀ hden, reconstructedSignalPower_eq h hK hQ k]
  calc
    γ_0 * (userInterferencePower h k P + δ_C_sq)
        ≤ γ_0 * (∑ j ∈ Finset.univ.erase k,
            Complex.re ((rankOneOuter (h k) * Q (j.castLE hK)).trace) + δ_C_sq) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left (reconstructedInterferencePower_le h hK hQ k) δ_C_sq) hγ
    _ ≤ Complex.re ((rankOneOuter (h k) * Q (k.castLE hK)).trace) := hFeas.2.1 k

/-- Residual transmit covariance `sdrTotalCov Q - P * Pᴴ` remaining for the auxiliary sensing
precoder after extracting `P = reconstructedCommPrecoder h hK Q`. -/
noncomputable def reconstructedResidualCov {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) : Matrix (Fin N_T) (Fin N_T) Complex :=
  sdrTotalCov Q - (reconstructedCommPrecoder h hK Q) * (reconstructedCommPrecoder h hK Q)ᴴ

/-- Definitional expansion of `reconstructedResidualCov`. -/
theorem reconstructedResidualCov_def {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) :
    reconstructedResidualCov h hK Q =
      sdrTotalCov Q - (reconstructedCommPrecoder h hK Q) * (reconstructedCommPrecoder h hK Q)ᴴ :=
  rfl

/-- Positive semidefiniteness of the residual covariance matrix `reconstructedResidualCov h hK Q`
whenever every `Q i` is positive semidefinite. -/
theorem posSemidef_reconstructedResidualCov {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ i : Fin N_T, (Q i).PosSemidef) :
    (reconstructedResidualCov h hK Q).PosSemidef := by
  let e : Fin K ⊕ Fin (N_T - K) ≃ Fin N_T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hK))
  have hsdr : sdrTotalCov Q =
      (∑ k : Fin K, Q (k.castLE hK)) + ∑ r : Fin (N_T - K), Q (e (Sum.inr r)) := by
    rw [sdrTotalCov, ← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1
  have hPP : (reconstructedCommPrecoder h hK Q) * (reconstructedCommPrecoder h hK Q)ᴴ =
      ∑ k : Fin K, rankOneOuter (reconstructedUserBeamformer (Q (k.castLE hK)) (h k)) := by
    rw [precoderCov_eq_sum_col]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [col_reconstructedCommPrecoder, rankOneOuter_eq_replicateCol_mul_conjTranspose]
  have hdecomp : reconstructedResidualCov h hK Q =
      (∑ k : Fin K,
        (Q (k.castLE hK) - rankOneOuter (reconstructedUserBeamformer (Q (k.castLE hK)) (h k)))) +
        ∑ r : Fin (N_T - K), Q (e (Sum.inr r)) := by
    rw [reconstructedResidualCov_def, hsdr, hPP, add_sub_right_comm, ← Finset.sum_sub_distrib]
  rw [hdecomp]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    reconstructedRankOne_posSemidef_aux (hQ (k.castLE hK)) (h k)).add
    (Matrix.posSemidef_sum Finset.univ fun r _ ↦ hQ (e (Sum.inr r)))

/-- Constructive auxiliary sensing precoder `P_A = CFC.sqrt (sdrTotalCov Q - P * Pᴴ)` via the
matrix square root of the positive semidefinite residual covariance. -/
noncomputable def reconstructedAuxPrecoder {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    (Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex) : Matrix (Fin N_T) (Fin N_T) Complex :=
  CFC.sqrt (reconstructedResidualCov h hK Q)

/-- Exact covariance factorization `P_A * P_Aᴴ = reconstructedResidualCov h hK Q` for the
reconstructed auxiliary sensing precoder. -/
theorem reconstructedAuxPrecoder_mul_conjTranspose {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ i : Fin N_T, (Q i).PosSemidef) :
    reconstructedAuxPrecoder h hK Q * (reconstructedAuxPrecoder h hK Q)ᴴ =
      reconstructedResidualCov h hK Q := by
  have hres : (reconstructedResidualCov h hK Q).PosSemidef :=
    posSemidef_reconstructedResidualCov h hK hQ
  have hh : (CFC.sqrt (reconstructedResidualCov h hK Q)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (reconstructedResidualCov h hK Q))).isHermitian
  rw [reconstructedAuxPrecoder, hh.eq,
    CFC.sqrt_mul_sqrt_self (reconstructedResidualCov h hK Q) hres.nonneg]

/-- Exact total covariance preservation `totalAugmentedCov P P_A = sdrTotalCov Q` between the
reconstructed precoder pair `(P, P_A)` and the SDR solution `Q`. -/
theorem reconstructed_totalCov_eq {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ i : Fin N_T, (Q i).PosSemidef) :
    totalAugmentedCov (reconstructedCommPrecoder h hK Q) (reconstructedAuxPrecoder h hK Q) =
      sdrTotalCov Q := by
  rw [totalAugmentedCov_def, reconstructedAuxPrecoder_mul_conjTranspose h hK hQ,
    reconstructedResidualCov_def, add_sub_cancel]

/-- Feasibility preservation: for any SDR-feasible `Q` with `0 < γ_0` and `0 < δ_C_sq`, the
reconstructed precoder pair `(P, P_A)` satisfies `IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A`. -/
theorem reconstructed_precoderFeasible {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq) :
    IsPrecoderFeasible h γ_0 δ_C_sq P_T
      (reconstructedCommPrecoder h hK Q) (reconstructedAuxPrecoder h hK Q) := by
  refine ⟨fun k ↦ reconstructed_sinr_ge hFeas hγ.le hδ k, ?_⟩
  rw [reconstructed_totalCov_eq h hK hFeas.1]
  exact hFeas.2.2

/-- Exact equality of normalized sensing MSE between the reconstructed precoder pair and the SDR
solution `Q`. -/
theorem reconstructed_normalizedMse_eq {N_T K : Nat} (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex} (hQ : ∀ i : Fin N_T, (Q i).PosSemidef)
    (R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) :
    normalizedMse (totalAugmentedCov (reconstructedCommPrecoder h hK Q)
      (reconstructedAuxPrecoder h hK Q)) R_gT δ_S = normalizedMse (sdrTotalCov Q) R_gT δ_S := by
  rw [reconstructed_totalCov_eq h hK hQ]

/-- Exact equality of total Kronecker sensing MSE between the reconstructed precoder pair and the
SDR solution `Q`. -/
theorem reconstructed_sensingMse_eq (N_R : Nat) {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex} (hQ : ∀ i : Fin N_T, (Q i).PosSemidef)
    (R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) :
    sensingMse N_R (totalAugmentedCov (reconstructedCommPrecoder h hK Q)
      (reconstructedAuxPrecoder h hK Q)) R_gT δ_S = sensingMse N_R (sdrTotalCov Q) R_gT δ_S := by
  rw [reconstructed_totalCov_eq h hK hQ]

private lemma reconstructed_mse_le_of_precoderFeasible {N_T K M : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hδ : 0 < δ_C_sq)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real}
    (hOpt : ∀ Q' : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex,
      IsSdrFeasible h hK γ_0 δ_C_sq P_T Q' →
        normalizedMse (sdrTotalCov Q) R_gT δ_S ≤ normalizedMse (sdrTotalCov Q') R_gT δ_S)
    {P' : Matrix (Fin N_T) (Fin K) Complex} {P_A' : Matrix (Fin N_T) (Fin M) Complex}
    (hFeas' : IsPrecoderFeasible h γ_0 δ_C_sq P_T P' P_A') (hKM : K < N_T ∨ P_A' * P_A'ᴴ = 0) :
    normalizedMse (totalAugmentedCov (reconstructedCommPrecoder h hK Q)
      (reconstructedAuxPrecoder h hK Q)) R_gT δ_S ≤
      normalizedMse (totalAugmentedCov P' P_A') R_gT δ_S ∧
    ∀ N_R : Nat, sensingMse N_R (totalAugmentedCov (reconstructedCommPrecoder h hK Q)
      (reconstructedAuxPrecoder h hK Q)) R_gT δ_S ≤
      sensingMse N_R (totalAugmentedCov P' P_A') R_gT δ_S := by
  obtain ⟨hSdr', _, _, hNorm', _⟩ := precoderFeasible_to_sdrFeasible hK hδ hFeas' hKM
  have hle : normalizedMse (totalAugmentedCov (reconstructedCommPrecoder h hK Q)
      (reconstructedAuxPrecoder h hK Q)) R_gT δ_S ≤
      normalizedMse (totalAugmentedCov P' P_A') R_gT δ_S := by
    rw [reconstructed_normalizedMse_eq h hK hFeas.1 R_gT δ_S, ← hNorm']
    exact hOpt (precoderToSdrCov P' P_A') hSdr'
  refine ⟨hle, fun N_R ↦ ?_⟩
  rw [sensingMse_eq_mul_normalizedMse, sensingMse_eq_mul_normalizedMse]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N_R)

/-- Zero relaxation gap and global optimality of the reconstructed precoders `(P, P_A)`: if `Q`
globally minimizes `normalizedMse (sdrTotalCov Q') R_gT δ_S` over all SDR-feasible tuples `Q'`,
then `(P, P_A)` is precoder-feasible and achieves both the minimum `normalizedMse` and minimum
`sensingMse` over all feasible precoder pairs `(P', P_A')` (whenever `K < N_T` or
`P_A' * P_A'ᴴ = 0`). -/
theorem reconstructed_sdr_global_optimal {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real}
    (hOpt : ∀ Q' : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex,
      IsSdrFeasible h hK γ_0 δ_C_sq P_T Q' →
        normalizedMse (sdrTotalCov Q) R_gT δ_S ≤ normalizedMse (sdrTotalCov Q') R_gT δ_S) :
    let P := reconstructedCommPrecoder h hK Q
    let P_A := reconstructedAuxPrecoder h hK Q
    IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A ∧
      ∀ (M : Nat) (P' : Matrix (Fin N_T) (Fin K) Complex)
        (P_A' : Matrix (Fin N_T) (Fin M) Complex),
        IsPrecoderFeasible h γ_0 δ_C_sq P_T P' P_A' → (K < N_T ∨ P_A' * P_A'ᴴ = 0) →
        normalizedMse (totalAugmentedCov P P_A) R_gT δ_S ≤
          normalizedMse (totalAugmentedCov P' P_A') R_gT δ_S ∧
        ∀ N_R : Nat, sensingMse N_R (totalAugmentedCov P P_A) R_gT δ_S ≤
          sensingMse N_R (totalAugmentedCov P' P_A') R_gT δ_S :=
  ⟨reconstructed_precoderFeasible hFeas hγ hδ, fun _ _ _ hFeas' hKM ↦
    reconstructed_mse_le_of_precoderFeasible hFeas hδ hOpt hFeas' hKM⟩

/-- Global optimality across ALL auxiliary column dimensions `M : Nat` when `K < N_T`. -/
theorem reconstructed_sdr_global_optimal_of_lt {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} (hK : K < N_T) {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK.le γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real}
    (hOpt : ∀ Q' : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex,
      IsSdrFeasible h hK.le γ_0 δ_C_sq P_T Q' →
        normalizedMse (sdrTotalCov Q) R_gT δ_S ≤ normalizedMse (sdrTotalCov Q') R_gT δ_S) :
    let P := reconstructedCommPrecoder h hK.le Q
    let P_A := reconstructedAuxPrecoder h hK.le Q
    IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A ∧
      ∀ (M : Nat) (P' : Matrix (Fin N_T) (Fin K) Complex)
        (P_A' : Matrix (Fin N_T) (Fin M) Complex),
        IsPrecoderFeasible h γ_0 δ_C_sq P_T P' P_A' →
        normalizedMse (totalAugmentedCov P P_A) R_gT δ_S ≤
          normalizedMse (totalAugmentedCov P' P_A') R_gT δ_S ∧
        ∀ N_R : Nat, sensingMse N_R (totalAugmentedCov P P_A) R_gT δ_S ≤
          sensingMse N_R (totalAugmentedCov P' P_A') R_gT δ_S :=
  ⟨reconstructed_precoderFeasible hFeas hγ hδ, fun _ _ _ hFeas' ↦
    reconstructed_mse_le_of_precoderFeasible hFeas hδ hOpt hFeas' (Or.inl hK)⟩

/-- Global optimality over all feasible precoders of the canonical DoF-completion dimension
`M = N_T - K` for any `K ≤ N_T`. -/
theorem reconstructed_sdr_global_optimal_sub {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} (hK : K ≤ N_T) {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} {δ_S : Real}
    (hOpt : ∀ Q' : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex,
      IsSdrFeasible h hK γ_0 δ_C_sq P_T Q' →
        normalizedMse (sdrTotalCov Q) R_gT δ_S ≤ normalizedMse (sdrTotalCov Q') R_gT δ_S) :
    let P := reconstructedCommPrecoder h hK Q
    let P_A := reconstructedAuxPrecoder h hK Q
    IsPrecoderFeasible h γ_0 δ_C_sq P_T P P_A ∧
      ∀ (P' : Matrix (Fin N_T) (Fin K) Complex)
        (P_A' : Matrix (Fin N_T) (Fin (N_T - K)) Complex),
        IsPrecoderFeasible h γ_0 δ_C_sq P_T P' P_A' →
        normalizedMse (totalAugmentedCov P P_A) R_gT δ_S ≤
          normalizedMse (totalAugmentedCov P' P_A') R_gT δ_S ∧
        ∀ N_R : Nat, sensingMse N_R (totalAugmentedCov P P_A) R_gT δ_S ≤
          sensingMse N_R (totalAugmentedCov P' P_A') R_gT δ_S := by
  refine ⟨reconstructed_precoderFeasible hFeas hγ hδ, fun P' P_A' hFeas' ↦
    reconstructed_mse_le_of_precoderFeasible hFeas hδ hOpt hFeas' ?_⟩
  rcases lt_or_eq_of_le hK with hlt | rfl
  · exact Or.inl hlt
  · refine Or.inr ?_; ext i j; simp [Matrix.mul_apply]

private lemma rankOneOuter_reconstructedUserBeamformer_eq_of_rank_le_one {N_T : Nat}
    {Q : Matrix (Fin N_T) (Fin N_T) Complex} (hQ : Q.PosSemidef) (hrank : Q.rank ≤ 1)
    {v : Fin N_T → Complex} (hv : 0 < sdrQuadForm Q v) :
    rankOneOuter (reconstructedUserBeamformer Q v) = Q := by
  let p := reconstructedUserBeamformer Q v
  let R := rankOneOuter p
  let Δ := Q - R
  have hp_ne : p ≠ 0 := by
    intro hzero
    have hr := rank_reconstructedRankOne_eq_one Q v hv
    have hR0 : rankOneOuter p = 0 := by ext i j; simp [p, hzero]
    rw [show rankOneOuter (reconstructedUserBeamformer Q v) = rankOneOuter p from rfl, hR0,
      Matrix.rank_zero] at hr
    exact zero_ne_one hr
  have hvp_eq : star v ⬝ᵥ p = ((Real.sqrt (sdrQuadForm Q v) : Real) : Complex) :=
    dotProduct_reconstructedUserBeamformer_of_isHermitian hQ.isHermitian v hv.le
  have hvp_ne : star v ⬝ᵥ p ≠ 0 := by
    rw [hvp_eq]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
  have hpv_eq : star p ⬝ᵥ v = ((Real.sqrt (sdrQuadForm Q v) : Real) : Complex) := by
    have hswap : star p ⬝ᵥ v = star (star v ⬝ᵥ p) := by simp [dotProduct, mul_comm]
    rw [hswap, hvp_eq, Complex.star_def, Complex.conj_ofReal]
  have hpv_ne : star p ⬝ᵥ v ≠ 0 := by
    rw [hpv_eq]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
  have hR_mul : ∀ u : Fin N_T → Complex, R *ᵥ u = (star p ⬝ᵥ u) • p := by
    intro u; ext i
    simp only [R, Matrix.mulVec, rankOneOuter_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Pi.star_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hRv : R *ᵥ v = Q *ᵥ v := by
    rw [hR_mul v, hpv_eq]
    change ((Real.sqrt (sdrQuadForm Q v) : Real) : Complex) •
      ((((Real.sqrt (sdrQuadForm Q v))⁻¹ : Real) : Complex) • (Q *ᵥ v)) = Q *ᵥ v
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hv).ne',
      Complex.ofReal_one, one_smul]
  have hΔv : Δ *ᵥ v = 0 := by rw [Matrix.sub_mulVec, hRv, sub_self]
  have hΔ_herm : Δ.IsHermitian := hQ.isHermitian.sub (posSemidef_rankOneOuter p).isHermitian
  have hΔ_orth : ∀ w : Fin N_T → Complex, star v ⬝ᵥ (Δ *ᵥ w) = 0 := fun w ↦ by
    rw [Matrix.dotProduct_mulVec (star v) Δ w, ← hΔ_herm.eq, ← star_mulVec_eq, hΔv,
      star_zero, zero_dotProduct]
  let colSpace : Submodule Complex (Fin N_T → Complex) := Submodule.span Complex (Set.range Q.col)
  have hmem_mulVec : ∀ x : Fin N_T → Complex, Q *ᵥ x ∈ colSpace := by
    intro x
    have hsum : Q *ᵥ x = ∑ j : Fin N_T, x j • Q.col j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hp_mem : p ∈ colSpace := by
    have h1 : (star p ⬝ᵥ v) • p = Q *ᵥ v := (hR_mul v).symm.trans hRv
    have h2 := Submodule.smul_mem colSpace (star p ⬝ᵥ v)⁻¹ (h1 ▸ hmem_mulVec v)
    rwa [smul_smul, inv_mul_cancel₀ hpv_ne, one_smul] at h2
  have hspan_eq : Submodule.span Complex ({p} : Set (Fin N_T → Complex)) = colSpace := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)) ?_
    rw [finrank_span_singleton hp_ne, ← Matrix.rank_eq_finrank_span_cols]; exact hrank
  have hΔ_zero : Δ = 0 := by
    have hmul_zero : ∀ w : Fin N_T → Complex, Δ *ᵥ w = 0 := by
      intro w
      have hΔw_mem : Δ *ᵥ w ∈ colSpace := by
        rw [Matrix.sub_mulVec, hR_mul w]
        exact Submodule.sub_mem _ (hmem_mulVec w) (Submodule.smul_mem _ _ hp_mem)
      rw [← hspan_eq, Submodule.mem_span_singleton] at hΔw_mem
      obtain ⟨c, hc⟩ := hΔw_mem
      have hc0 : c * (star v ⬝ᵥ p) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, hc, hΔ_orth w]
      rw [← hc, (mul_eq_zero.mp hc0).resolve_right hvp_ne, zero_smul]
    ext i j; simpa [Matrix.mulVec_single_one] using congr_fun (hmul_zero (Pi.single j 1)) i
  exact (sub_eq_zero.mp hΔ_zero).symm

/-- Tail-sum identity under rank-one SDR solutions: when `(Q (k.castLE hK)).rank ≤ 1` and
`0 < sdrQuadForm (Q (k.castLE hK)) (h k)` for all `k : Fin K`, each `Q (k.castLE hK)` coincides
with `p_k * p_kᴴ` and
`reconstructedResidualCov h hK Q = sdrTotalCov Q - ∑ k : Fin K, Q (k.castLE hK)`. -/
theorem reconstructedResidualCov_eq_tail_of_rank_one {N_T K : Nat}
    (h : Fin K → Fin N_T → Complex) (hK : K ≤ N_T)
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hQ : ∀ k : Fin K, (Q (k.castLE hK)).PosSemidef)
    (hpos : ∀ k : Fin K, 0 < sdrQuadForm (Q (k.castLE hK)) (h k))
    (hrank : ∀ k : Fin K, (Q (k.castLE hK)).rank ≤ 1) :
    (∀ k : Fin K,
      Q (k.castLE hK) =
        Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k) *
          (Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k))ᴴ) ∧
      reconstructedResidualCov h hK Q = sdrTotalCov Q - ∑ k : Fin K, Q (k.castLE hK) := by
  have hcol : ∀ k : Fin K, Q (k.castLE hK) =
      Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k) *
        (Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k))ᴴ := by
    intro k
    rw [col_reconstructedCommPrecoder, ← rankOneOuter_eq_replicateCol_mul_conjTranspose]
    exact (rankOneOuter_reconstructedUserBeamformer_eq_of_rank_le_one
      (hQ k) (hrank k) (hpos k)).symm
  refine ⟨hcol, ?_⟩
  rw [reconstructedResidualCov_def, precoderCov_eq_sum_col]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hcol k).symm

/-- Tail-sum identity for SDR-feasible rank-one solutions with `0 < γ_0` and `0 < δ_C_sq`. -/
theorem reconstructedResidualCov_eq_tail_of_feasible_rank_one {N_T K : Nat}
    {h : Fin K → Fin N_T → Complex} {hK : K ≤ N_T} {γ_0 δ_C_sq P_T : Real}
    {Q : Fin N_T → Matrix (Fin N_T) (Fin N_T) Complex}
    (hFeas : IsSdrFeasible h hK γ_0 δ_C_sq P_T Q) (hγ : 0 < γ_0) (hδ : 0 < δ_C_sq)
    (hrank : ∀ k : Fin K, (Q (k.castLE hK)).rank ≤ 1) :
    (∀ k : Fin K, Q (k.castLE hK) =
      Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k) *
        (Matrix.replicateCol (Fin 1) (Matrix.col (reconstructedCommPrecoder h hK Q) k))ᴴ) ∧
      reconstructedResidualCov h hK Q = sdrTotalCov Q - ∑ k : Fin K, Q (k.castLE hK) :=
  reconstructedResidualCov_eq_tail_of_rank_one h hK (fun k ↦ hFeas.1 (k.castLE hK))
    (sdrQuadForm_pos_of_feasible hFeas hγ hδ) hrank

end ConstructiveRecovery

end Papers.arxiv_2203_06409

end
